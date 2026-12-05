module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import PaperLib.Dynamics.NonautonomousDichotomy.Discrete

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Discrete-Time Nonautonomous Linear Systems, Hyers–Ulam Stability, and Dichotomies

This module develops the discrete-time foundational definitions, remarks, auxiliary lemmas, and
separating counterexample for nonautonomous linear difference equations $x_{n+1} = A_n x_n$ indexed
by $n \in \mathbb{Z}$ on a real normed space $E$.

## Main declarations

- **Two-sided discrete linear cocycle**: `IsDiscreteLinearSol`, `discreteCocycle`,
  `discreteCocycle_self`, `discreteCocycle_succ_left`, `discreteCocycle_succ_self`,
  `discreteCocycle_comp`, `discreteCocycle_succ_right`,
  `IsDiscreteLinearSol.eq_discreteCocycle_apply`.
- **Hyers–Ulam stability & uniqueness**: `IsDiscreteHyersUlamStableWith`,
  `IsDiscreteHyersUlamStable`, `IsDiscreteHyersUlamStableUniqueWith`,
  `IsDiscreteHyersUlamStableUnique`, `bddAbove_and_ciSup_norm_le_iff_forall_norm_le`,
  `IsDiscreteHyersUlamStableUniqueWith.isDiscreteHyersUlamStableWith`,
  `IsDiscreteHyersUlamStableUnique.isDiscreteHyersUlamStable`,
  `eq_zero_of_isDiscreteHyersUlamStableUnique_of_bounded`, `HasUniqueBackwardBoundedZero`,
  `hasUniqueBackwardBoundedZero_of_isDiscreteHyersUlamStableUnique`,
  `hasUniqueBackwardBoundedZero_of_injective`.
- **Exponential dichotomy on $\mathbb{Z}$, $\mathbb{Z}^+$, $\mathbb{Z}^-$ and trichotomy**:
  `discreteCocycleBack`, `HasDiscreteExpDichotomyOnWith`, `HasDiscreteExpDichotomyOn`,
  `AdmitsDiscreteExpDichotomyOn`, `HasDiscreteExpTrichotomy`, `AdmitsDiscreteExpTrichotomy`,
  `AdmitsDiscreteExpDichotomyOn.admitsDiscreteExpTrichotomy`,
  `HasDiscreteExpTrichotomy.hasDiscreteExpDichotomyOn_univ`,
  `HasDiscreteExpDichotomyOn.range_proj_eq_boundedForward`,
  `HasDiscreteExpDichotomyOn.ker_proj_eq_boundedBackward`.
- **Stable and unstable subspaces and auxiliary lemmas**: `discreteStableSubspace`,
  `discreteUnstableSubspace`, `exists_inhomogeneous_ge_neg_of_hyersUlam`,
  `exists_inhomogeneous_ge_neg_ciSup_of_hyersUlam`, `exists_bounded_inhomogeneous_of_hyersUlam`,
  `exists_bounded_inhomogeneous_ciSup_of_hyersUlam`,
  `discreteStableSubspace_sup_discreteUnstableSubspace_eq_top`.
- **Separating example**: `example1Op`, `example1Gamma`, `norm_example1Gamma_le`,
  `example1Gamma_step`, `isDiscreteHyersUlamStableWith_example1Op`,
  `isDiscreteHyersUlamStable_example1Op`, `not_hasUniqueBackwardBoundedZero_example1Op`,
  `not_admitsDiscreteExpDichotomyOn_Iic_example1Op`,
  `not_admitsDiscreteExpTrichotomy_example1Op`.

## Source correspondence

Corresponds to Section 2 (`\label{lde}`, Remark 1, Remark 2, Remark 3) of
Davor Dragičević, *Hyers-Ulam stability for finite-dimensional nonautonomous dynamics*
(`arXiv:2401.04516v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_04516

open Dynamics Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Two-sided discrete linear difference equations and cocycle -/

section DiscreteCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence `x : ℤ → E` is a solution of the two-sided discrete linear difference equation
`x_{n+1} = A_n x_n` if `x (n + 1) = A n (x n)` for every `n : ℤ`. -/
def IsDiscreteLinearSol (A : ℤ → E →L[ℝ] E) (x : ℤ → E) : Prop :=
  ∀ n : ℤ, x (n + 1) = A n (x n)

lemma isDiscreteLinearSol_def (A : ℤ → E →L[ℝ] E) (x : ℤ → E) :
    IsDiscreteLinearSol A x ↔ ∀ n : ℤ, x (n + 1) = A n (x n) := Iff.rfl

@[simp, grind =]
lemma isDiscreteLinearSol_iff {A : ℤ → E →L[ℝ] E} {x : ℤ → E} :
    IsDiscreteLinearSol A x ↔ ∀ n : ℤ, x (n + 1) = A n (x n) := Iff.rfl

/-- Helper recursion defining `A_{n+d-1} ∘ ⋯ ∘ A_n` for `n : ℤ` and `d : ℕ`. -/
def discreteCocycleAux (A : ℤ → E →L[ℝ] E) (n : ℤ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | d + 1 => (A (n + d)).comp (discreteCocycleAux A n d)

/-- The forward two-sided discrete linear cocycle `𝒜(m, n) = A_{m-1} ∘ ⋯ ∘ A_n` for `m ≥ n`,
equal to `id` at `m = n` (and defaulting to `id` when `m < n`). -/
def discreteCocycle (A : ℤ → E →L[ℝ] E) (m n : ℤ) : E →L[ℝ] E :=
  discreteCocycleAux A n (m - n).toNat

lemma discreteCocycle_def (A : ℤ → E →L[ℝ] E) (m n : ℤ) :
    discreteCocycle A m n = discreteCocycleAux A n (m - n).toNat := rfl

@[simp, grind =]
lemma discreteCocycle_self (A : ℤ → E →L[ℝ] E) (n : ℤ) :
    discreteCocycle A n n = ContinuousLinearMap.id ℝ E := by
  simp [discreteCocycle, discreteCocycleAux]

/-- Left step relation for the discrete cocycle: for `n ≤ m`,
`𝒜(m + 1, n) = A_m ∘ 𝒜(m, n)`. -/
@[simp, grind =]
lemma discreteCocycle_succ_left (A : ℤ → E →L[ℝ] E) {m n : ℤ} (hnm : n ≤ m) :
    discreteCocycle A (m + 1) n = (A m).comp (discreteCocycle A m n) := by
  have hsub : (m + 1 - n).toNat = (m - n).toNat + 1 := by omega
  have hadd : n + ((m - n).toNat : ℤ) = m := by omega
  simp only [discreteCocycle, hsub, discreteCocycleAux, hadd]

@[grind =]
lemma discreteCocycle_succ_self (A : ℤ → E →L[ℝ] E) (n : ℤ) :
    discreteCocycle A (n + 1) n = A n := by
  rw [discreteCocycle_succ_left A le_rfl, discreteCocycle_self, ContinuousLinearMap.comp_id]

/-- Semigroup (cocycle) law: for `n ≤ k ≤ m`, `𝒜(m, k) ∘ 𝒜(k, n) = 𝒜(m, n)`. -/
theorem discreteCocycle_comp (A : ℤ → E →L[ℝ] E) {m k n : ℤ}
    (hkm : k ≤ m) (hnk : n ≤ k) :
    (discreteCocycle A m k).comp (discreteCocycle A k n) = discreteCocycle A m n := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hkm)
  have hm : m = k + d := by omega
  subst hm
  clear hkm hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k ≤ k + d := by omega
    have hnd : n ≤ k + d := le_trans hnk hkd
    have hassoc : k + ((d + 1 : ℕ) : ℤ) = (k + d) + 1 := by push_cast; ring
    rw [hassoc, discreteCocycle_succ_left A hkd, discreteCocycle_succ_left A hnd,
      ContinuousLinearMap.comp_assoc, ih]

/-- Right step relation for the discrete cocycle: for `n + 1 ≤ m`,
`𝒜(m, n + 1) ∘ A_n = 𝒜(m, n)`. -/
lemma discreteCocycle_succ_right (A : ℤ → E →L[ℝ] E) {m n : ℤ} (hnm : n + 1 ≤ m) :
    (discreteCocycle A m (n + 1)).comp (A n) = discreteCocycle A m n := by
  rw [← discreteCocycle_succ_self A n, discreteCocycle_comp A hnm (by omega)]

/-- A sequence satisfying `x (k + 1) = A k (x k)` on `[n, m)` propagates via `discreteCocycle`. -/
lemma discreteCocycle_apply_eq_of_step {A : ℤ → E →L[ℝ] E} {x : ℤ → E} {m n : ℤ}
    (hstep : ∀ k : ℤ, n ≤ k → k < m → x (k + 1) = A k (x k)) (hnm : n ≤ m) :
    x m = discreteCocycle A m n (x n) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
  have hm : m = n + d := by omega
  subst hm
  clear hnm hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := by omega
    have hassoc : n + ((d + 1 : ℕ) : ℤ) = (n + d) + 1 := by push_cast; ring
    rw [hassoc, hstep (n + d) hnd (by omega),
      ih (fun k hk1 _ ↦ hstep k hk1 (by omega)),
      discreteCocycle_succ_left A hnd, ContinuousLinearMap.comp_apply]

/-- Any solution `x` of `x_{n+1} = A_n x_n` propagates via the cocycle:
for `n ≤ m`, `x m = 𝒜(m, n) (x n)`. -/
theorem IsDiscreteLinearSol.eq_discreteCocycle_apply {A : ℤ → E →L[ℝ] E} {x : ℤ → E}
    (hx : IsDiscreteLinearSol A x) {m n : ℤ} (hnm : n ≤ m) :
    x m = discreteCocycle A m n (x n) :=
  discreteCocycle_apply_eq_of_step (fun k _ _ ↦ hx k) hnm

end DiscreteCocycle

/-! ### 2. Hyers–Ulam stability and Hyers–Ulam stability with uniqueness -/

/-- Equivalence between a guarded `ciSup` norm bound and a pointwise norm bound on `ℤ`. -/
lemma bddAbove_and_ciSup_norm_le_iff_forall_norm_le {E : Type*} [NormedAddCommGroup E]
    (f : ℤ → E) (C : ℝ) :
    (BddAbove (Set.range fun n : ℤ ↦ ‖f n‖) ∧ ⨆ n : ℤ, ‖f n‖ ≤ C) ↔
      ∀ n : ℤ, ‖f n‖ ≤ C :=
  ⟨fun ⟨hbdd, hsup⟩ n ↦ (le_ciSup hbdd n).trans hsup,
    fun h ↦ ⟨⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ h n⟩, ciSup_le h⟩⟩

section HyersUlam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit-constant Hyers–Ulam stability for `x_{n+1} = A_n x_n`: `L > 0` and every
`δ`-pseudo-orbit (`δ > 0`) is `L * δ`-shadowed by an exact solution on `ℤ`. -/
def IsDiscreteHyersUlamStableWith (A : ℤ → E →L[ℝ] E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ y : ℤ → E,
    (∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ δ) →
    ∃ x : ℤ → E, IsDiscreteLinearSol A x ∧ ∀ n : ℤ, ‖x n - y n‖ ≤ L * δ

lemma isDiscreteHyersUlamStableWith_def (A : ℤ → E →L[ℝ] E) (L : ℝ) :
    IsDiscreteHyersUlamStableWith A L ↔ 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ y : ℤ → E,
      (∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ δ) →
      ∃ x : ℤ → E, IsDiscreteLinearSol A x ∧ ∀ n : ℤ, ‖x n - y n‖ ≤ L * δ := Iff.rfl

@[simp, grind =]
lemma isDiscreteHyersUlamStableWith_iff {A : ℤ → E →L[ℝ] E} {L : ℝ} :
    IsDiscreteHyersUlamStableWith A L ↔ 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ y : ℤ → E,
      (∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ δ) →
      ∃ x : ℤ → E, IsDiscreteLinearSol A x ∧ ∀ n : ℤ, ‖x n - y n‖ ≤ L * δ := Iff.rfl

/-- Hyers–Ulam stability for `x_{n+1} = A_n x_n`. -/
def IsDiscreteHyersUlamStable (A : ℤ → E →L[ℝ] E) : Prop :=
  ∃ L : ℝ, IsDiscreteHyersUlamStableWith A L

lemma isDiscreteHyersUlamStable_def (A : ℤ → E →L[ℝ] E) :
    IsDiscreteHyersUlamStable A ↔ ∃ L : ℝ, IsDiscreteHyersUlamStableWith A L := Iff.rfl

@[simp, grind =]
lemma isDiscreteHyersUlamStable_iff {A : ℤ → E →L[ℝ] E} :
    IsDiscreteHyersUlamStable A ↔ ∃ L : ℝ, IsDiscreteHyersUlamStableWith A L := Iff.rfl

/-- Explicit-constant Hyers–Ulam stability with uniqueness for `x_{n+1} = A_n x_n`: `L > 0` and
every `δ`-pseudo-orbit (`δ > 0`) is uniquely `L * δ`-shadowed by an exact solution on `ℤ`. -/
def IsDiscreteHyersUlamStableUniqueWith (A : ℤ → E →L[ℝ] E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ y : ℤ → E,
    (∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ δ) →
    ∃! x : ℤ → E, IsDiscreteLinearSol A x ∧ ∀ n : ℤ, ‖x n - y n‖ ≤ L * δ

lemma isDiscreteHyersUlamStableUniqueWith_def (A : ℤ → E →L[ℝ] E) (L : ℝ) :
    IsDiscreteHyersUlamStableUniqueWith A L ↔ 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ y : ℤ → E,
      (∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ δ) →
      ∃! x : ℤ → E, IsDiscreteLinearSol A x ∧ ∀ n : ℤ, ‖x n - y n‖ ≤ L * δ := Iff.rfl

@[simp, grind =]
lemma isDiscreteHyersUlamStableUniqueWith_iff {A : ℤ → E →L[ℝ] E} {L : ℝ} :
    IsDiscreteHyersUlamStableUniqueWith A L ↔ 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ y : ℤ → E,
      (∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ δ) →
      ∃! x : ℤ → E, IsDiscreteLinearSol A x ∧ ∀ n : ℤ, ‖x n - y n‖ ≤ L * δ := Iff.rfl

/-- Hyers–Ulam stability with uniqueness for `x_{n+1} = A_n x_n`. -/
def IsDiscreteHyersUlamStableUnique (A : ℤ → E →L[ℝ] E) : Prop :=
  ∃ L : ℝ, IsDiscreteHyersUlamStableUniqueWith A L

lemma isDiscreteHyersUlamStableUnique_def (A : ℤ → E →L[ℝ] E) :
    IsDiscreteHyersUlamStableUnique A ↔ ∃ L : ℝ, IsDiscreteHyersUlamStableUniqueWith A L := Iff.rfl

@[simp, grind =]
lemma isDiscreteHyersUlamStableUnique_iff {A : ℤ → E →L[ℝ] E} :
    IsDiscreteHyersUlamStableUnique A ↔ ∃ L : ℝ, IsDiscreteHyersUlamStableUniqueWith A L := Iff.rfl

/-- Hyers–Ulam stability with uniqueness implies Hyers–Ulam stability with the same constant `L`. -/
lemma IsDiscreteHyersUlamStableUniqueWith.isDiscreteHyersUlamStableWith
    {A : ℤ → E →L[ℝ] E} {L : ℝ} (h : IsDiscreteHyersUlamStableUniqueWith A L) :
    IsDiscreteHyersUlamStableWith A L :=
  ⟨h.1, fun δ hδ y hy ↦ (h.2 δ hδ y hy).exists⟩

/-- Hyers–Ulam stability with uniqueness implies Hyers–Ulam stability. -/
theorem IsDiscreteHyersUlamStableUnique.isDiscreteHyersUlamStable
    {A : ℤ → E →L[ℝ] E} (h : IsDiscreteHyersUlamStableUnique A) :
    IsDiscreteHyersUlamStable A :=
  let ⟨L, hL⟩ := h
  ⟨L, hL.isDiscreteHyersUlamStableWith⟩

/-- If `x_{n+1} = A_n x_n` is Hyers–Ulam stable with uniqueness, then the only bounded global
solution on `ℤ` is `0`. -/
theorem eq_zero_of_isDiscreteHyersUlamStableUnique_of_bounded {A : ℤ → E →L[ℝ] E}
    (hHU : IsDiscreteHyersUlamStableUnique A) {x : ℤ → E} (hx : IsDiscreteLinearSol A x)
    (hb : ∃ C : ℝ, ∀ n : ℤ, ‖x n‖ ≤ C) :
    x = 0 := by
  rcases hHU with ⟨L, hL, huniq⟩
  rcases hb with ⟨C, hC⟩
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let c : ℝ := L / M
  let y : ℤ → E := fun n ↦ c • x n
  have hy_sol : IsDiscreteLinearSol A y := fun n ↦ by simp only [y, hx n, map_smul]
  have hy_pse : ∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ 1 := fun n ↦ by
    rw [hy_sol n, sub_self, norm_zero]; exact zero_le_one
  have hy_bd_self : ∀ n : ℤ, ‖y n - y n‖ ≤ L * 1 := fun n ↦ by
    rw [sub_self, norm_zero, mul_one]; exact hL.le
  have hy_bd_zero : ∀ n : ℤ, ‖(0 : ℤ → E) n - y n‖ ≤ L * 1 := fun n ↦ by
    simp only [Pi.zero_apply, zero_sub, norm_neg, y, norm_smul, Real.norm_eq_abs, mul_one]
    have hc_nonneg : 0 ≤ c := div_nonneg hL.le hM.le
    rw [abs_of_nonneg hc_nonneg]
    calc (L / M) * ‖x n‖ ≤ (L / M) * M :=
          mul_le_mul_of_nonneg_left (le_trans (hC n) (le_max_left C 1)) hc_nonneg
      _ = L := div_mul_cancel₀ L hM.ne'
  have h0_sol : IsDiscreteLinearSol A (0 : ℤ → E) := fun _ ↦ by simp
  have hy_eq : y = 0 := (huniq 1 zero_lt_one y hy_pse).unique ⟨hy_sol, hy_bd_self⟩
    ⟨h0_sol, hy_bd_zero⟩
  have hc_ne : c ≠ 0 := div_ne_zero hL.ne' hM.ne'
  ext n
  exact (smul_eq_zero.mp (congrFun hy_eq n)).resolve_left hc_ne

/-- Backward bounded zero-uniqueness condition: the only bounded sequence `(x_n)_{n ≤ 0}` with
`x_0 = 0` and `x_{n+1} = A_n x_n` for `n ≤ -1` is the zero sequence on `n ≤ 0`. -/
def HasUniqueBackwardBoundedZero (A : ℤ → E →L[ℝ] E) : Prop :=
  ∀ x : ℤ → E, x 0 = 0 → (∀ n : ℤ, n ≤ -1 → x (n + 1) = A n (x n)) →
    (∃ C : ℝ, ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ C) → ∀ n : ℤ, n ≤ 0 → x n = 0

lemma hasUniqueBackwardBoundedZero_def (A : ℤ → E →L[ℝ] E) :
    HasUniqueBackwardBoundedZero A ↔
      ∀ x : ℤ → E, x 0 = 0 → (∀ n : ℤ, n ≤ -1 → x (n + 1) = A n (x n)) →
        (∃ C : ℝ, ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ C) → ∀ n : ℤ, n ≤ 0 → x n = 0 := Iff.rfl

@[simp, grind =]
lemma hasUniqueBackwardBoundedZero_iff {A : ℤ → E →L[ℝ] E} :
    HasUniqueBackwardBoundedZero A ↔
      ∀ x : ℤ → E, x 0 = 0 → (∀ n : ℤ, n ≤ -1 → x (n + 1) = A n (x n)) →
        (∃ C : ℝ, ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ C) → ∀ n : ℤ, n ≤ 0 → x n = 0 := Iff.rfl

/-- Hyers–Ulam stability with uniqueness implies `HasUniqueBackwardBoundedZero`. -/
theorem hasUniqueBackwardBoundedZero_of_isDiscreteHyersUlamStableUnique
    {A : ℤ → E →L[ℝ] E} (hHU : IsDiscreteHyersUlamStableUnique A) :
    HasUniqueBackwardBoundedZero A := by
  intro x hx0 hxstep ⟨C, hC⟩ n hn
  let xExt : ℤ → E := fun k ↦ if k ≤ 0 then x k else 0
  have hxExt_sol : IsDiscreteLinearSol A xExt := fun k ↦ by
    by_cases hk : k ≤ -1
    · simp only [xExt, show k + 1 ≤ 0 by omega, show k ≤ 0 by omega, ↓reduceIte, hxstep k hk]
    · by_cases hk0 : k ≤ 0
      · obtain rfl : k = 0 := by omega
        simp only [xExt, show ¬ ((0 : ℤ) + 1 ≤ 0) by omega, ↓reduceIte, le_refl, hx0, map_zero]
      · simp only [xExt, show ¬ (k + 1 ≤ 0) by omega, hk0, ↓reduceIte, map_zero]
  have hxExt_bd : ∃ C' : ℝ, ∀ k : ℤ, ‖xExt k‖ ≤ C' := ⟨max C 0, fun k ↦ by
    by_cases hk : k ≤ 0
    · simp only [xExt, hk, ↓reduceIte]; exact le_trans (hC k hk) (le_max_left C 0)
    · simp only [xExt, hk, ↓reduceIte, norm_zero]; exact le_max_right C 0⟩
  have hxExt_zero : xExt = 0 :=
    eq_zero_of_isDiscreteHyersUlamStableUnique_of_bounded hHU hxExt_sol hxExt_bd
  simpa [xExt, hn] using congrFun hxExt_zero n

/-- If `A n` is injective for every `n ≤ -1` (in particular when every `A n` is invertible), then
`HasUniqueBackwardBoundedZero A` holds unconditionally. -/
theorem hasUniqueBackwardBoundedZero_of_injective {A : ℤ → E →L[ℝ] E}
    (hinj : ∀ n : ℤ, n ≤ -1 → Function.Injective (A n)) :
    HasUniqueBackwardBoundedZero A := by
  intro x hx0 hxstep _hb n hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn)
  have hnk : n = -(k : ℤ) := by omega
  subst hnk; clear hn hk
  induction k with
  | zero => simpa using hx0
  | succ k ih =>
    have hk_le : -((k + 1 : ℕ) : ℤ) ≤ -1 := by omega
    have hstep := hxstep (-((k + 1 : ℕ) : ℤ)) hk_le
    have hsucc : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
    rw [hsucc, ih] at hstep
    exact hinj (-((k + 1 : ℕ) : ℤ)) hk_le (by simpa [map_zero] using hstep.symm)

end HyersUlam

/-! ### 3. Exponential dichotomy on `J ∈ {ℤ, ℤ⁺, ℤ⁻}`, Remark 2, and exponential trichotomy -/

section ExponentialDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isIdempotentElem_clm_apply {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (x : E) :
    P (P x) = P x :=
  DFunLike.congr_fun hP x

private lemma sub_proj_mem_ker {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (x : E) :
    (ContinuousLinearMap.id ℝ E - P) x ∈ LinearMap.ker (P : E →ₗ[ℝ] E) := by
  rw [LinearMap.mem_ker]
  change P (x - P x) = 0
  rw [map_sub, isIdempotentElem_clm_apply hP x, sub_self]

/-- The backward cocycle operator `𝒜(m, n) (Id - P_n)` for `m ≤ n`, obtained by inverting the
kernel restriction `𝒜(n, m)|_{ker P_m} : ker P_m ≃L[ℝ] ker P_n` on the range `ker P_n` of
`Id - P_n` (and defaulting to `0` when the hypotheses fail). -/
noncomputable def discreteCocycleBack (A P : ℤ → E →L[ℝ] E) (m n : ℤ) : E →L[ℝ] E := by
  classical
  exact
    if h : m ≤ n ∧ IsIdempotentElem (P n) ∧ IsKerIsomorphism (discreteCocycle A n m) (P m) (P n)
    then
      let e := Classical.choose h.2.2
      let q : E →L[ℝ] LinearMap.ker (P n : E →ₗ[ℝ] E) :=
        (ContinuousLinearMap.id ℝ E - P n).codRestrict (LinearMap.ker (P n : E →ₗ[ℝ] E))
          fun x ↦ by
            rw [LinearMap.mem_ker]
            change P n (x - P n x) = 0
            have hidem : P n (P n x) = P n x := DFunLike.congr_fun h.2.1 x
            rw [map_sub, hidem, sub_self]
      ((LinearMap.ker (P m : E →ₗ[ℝ] E)).subtypeL.comp (e.symm : _ →L[ℝ] _)).comp q
    else 0

/-- For `m ≤ n`, idempotent `P n`, and a kernel-restriction isomorphism
`𝒜(n, m)|_{ker P_m} : ker P_m ≃L[ℝ] ker P_n`, `discreteCocycleBack A P m n x` lies in `ker P_m`. -/
lemma discreteCocycleBack_apply_mem_ker {A P : ℤ → E →L[ℝ] E} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n)) (x : E) :
    discreteCocycleBack A P m n x ∈ LinearMap.ker (P m : E →ₗ[ℝ] E) := by
  classical
  have h : m ≤ n ∧ IsIdempotentElem (P n) ∧
      IsKerIsomorphism (discreteCocycle A n m) (P m) (P n) := ⟨hmn, hPn, hiso⟩
  rw [discreteCocycleBack, dite_eq_left_of_eq_true (eq_true h)]
  exact Submodule.coe_mem _

/-- Left-inverse relation: `𝒜(n, m) ∘ discreteCocycleBack A P m n = Id - P_n`. -/
theorem discreteCocycle_comp_discreteCocycleBack {A P : ℤ → E →L[ℝ] E} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n)) :
    (discreteCocycle A n m).comp (discreteCocycleBack A P m n) =
      ContinuousLinearMap.id ℝ E - P n := by
  classical
  have h : m ≤ n ∧ IsIdempotentElem (P n) ∧
      IsKerIsomorphism (discreteCocycle A n m) (P m) (P n) := ⟨hmn, hPn, hiso⟩
  ext x
  rw [ContinuousLinearMap.comp_apply, discreteCocycleBack, dite_eq_left_of_eq_true (eq_true h)]
  set e := Classical.choose h.2.2
  have he : ∀ v : LinearMap.ker (P m : E →ₗ[ℝ] E), (e v : E) = discreteCocycle A n m v :=
    Classical.choose_spec h.2.2
  let w : LinearMap.ker (P n : E →ₗ[ℝ] E) :=
    ⟨(ContinuousLinearMap.id ℝ E - P n) x, sub_proj_mem_ker hPn x⟩
  change discreteCocycle A n m (e.symm w : E) = (ContinuousLinearMap.id ℝ E - P n) x
  rw [← he (e.symm w), e.apply_symm_apply]

/-- Uniqueness of `discreteCocycleBack A P m n`: any continuous linear map landing in `ker P_m`
whose postcomposition with `𝒜(n, m)` equals `Id - P_n` must equal `discreteCocycleBack A P m n`. -/
theorem eq_discreteCocycleBack_of_comp {A P : ℤ → E →L[ℝ] E} {m n : ℤ} {B : E →L[ℝ] E}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n))
    (hker : ∀ x : E, B x ∈ LinearMap.ker (P m : E →ₗ[ℝ] E))
    (hcomp : (discreteCocycle A n m).comp B = ContinuousLinearMap.id ℝ E - P n) :
    B = discreteCocycleBack A P m n := by
  rcases hiso with ⟨e, he⟩
  have hcomp_back := discreteCocycle_comp_discreteCocycleBack hmn hPn ⟨e, he⟩
  ext x
  have hBker : B x ∈ LinearMap.ker (P m : E →ₗ[ℝ] E) := hker x
  have hBackker : discreteCocycleBack A P m n x ∈ LinearMap.ker (P m : E →ₗ[ℝ] E) :=
    discreteCocycleBack_apply_mem_ker hmn hPn ⟨e, he⟩ x
  have heq : (e ⟨B x, hBker⟩ : E) = (e ⟨discreteCocycleBack A P m n x, hBackker⟩ : E) := by
    rw [he, he]
    exact (DFunLike.congr_fun hcomp x).trans (DFunLike.congr_fun hcomp_back x).symm
  exact congrArg Subtype.val (e.injective (Subtype.ext heq))

lemma proj_comp_discreteCocycleBack {A P : ℤ → E →L[ℝ] E} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n)) :
    (P m).comp (discreteCocycleBack A P m n) = 0 := by
  ext x
  exact discreteCocycleBack_apply_mem_ker hmn hPn hiso x

lemma discreteCocycleBack_comp_proj {A P : ℤ → E →L[ℝ] E} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n)) :
    (discreteCocycleBack A P m n).comp (P n) = 0 := by
  rcases hiso with ⟨e, he⟩
  have hcomp_back := discreteCocycle_comp_discreteCocycleBack hmn hPn ⟨e, he⟩
  ext x
  have hker : discreteCocycleBack A P m n (P n x) ∈ LinearMap.ker (P m : E →ₗ[ℝ] E) :=
    discreteCocycleBack_apply_mem_ker hmn hPn ⟨e, he⟩ (P n x)
  have hzero : (e ⟨discreteCocycleBack A P m n (P n x), hker⟩ : E) = (e 0 : E) := by
    rw [map_zero, Submodule.coe_zero, he]
    have h1 := DFunLike.congr_fun hcomp_back (P n x)
    change discreteCocycle A n m (discreteCocycleBack A P m n (P n x)) = P n x - P n (P n x) at h1
    rw [h1, isIdempotentElem_clm_apply hPn x, sub_self]
  exact congrArg Subtype.val (e.injective (Subtype.ext hzero))

lemma discreteCocycleBack_comp_id_sub_proj {A P : ℤ → E →L[ℝ] E} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n)) :
    (discreteCocycleBack A P m n).comp (ContinuousLinearMap.id ℝ E - P n) =
      discreteCocycleBack A P m n := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    discreteCocycleBack_comp_proj hmn hPn hiso, sub_zero]

@[simp, grind =]
lemma discreteCocycleBack_self {A P : ℤ → E →L[ℝ] E} {n : ℤ} (hPn : IsIdempotentElem (P n)) :
    discreteCocycleBack A P n n = ContinuousLinearMap.id ℝ E - P n := by
  symm
  refine eq_discreteCocycleBack_of_comp le_rfl hPn (by simpa using isKerIsomorphism_id (P n)) ?_ ?_
  · exact sub_proj_mem_ker hPn
  · simp

/-- Backward cocycle law: for `m ≤ k ≤ n`, idempotent `P k, P n`, and kernel isomorphisms on
`(k, m)` and `(n, k)`, `discreteCocycleBack A P m k ∘ discreteCocycleBack A P k n =
discreteCocycleBack A P m n`. -/
theorem discreteCocycleBack_comp {A P : ℤ → E →L[ℝ] E} {m k n : ℤ}
    (hmk : m ≤ k) (hkn : k ≤ n)
    (hPk : IsIdempotentElem (P k)) (hPn : IsIdempotentElem (P n))
    (hiso₁ : IsKerIsomorphism (discreteCocycle A k m) (P m) (P k))
    (hiso₂ : IsKerIsomorphism (discreteCocycle A n k) (P k) (P n)) :
    (discreteCocycleBack A P m k).comp (discreteCocycleBack A P k n) =
      discreteCocycleBack A P m n := by
  have hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n) := by
    rw [← discreteCocycle_comp A hkn hmk]
    exact hiso₂.comp hiso₁
  refine eq_discreteCocycleBack_of_comp (le_trans hmk hkn) hPn hiso ?_ ?_
  · intro x
    exact discreteCocycleBack_apply_mem_ker hmk hPk hiso₁ _
  · rw [← discreteCocycle_comp A hkn hmk, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (discreteCocycle A k m),
      discreteCocycle_comp_discreteCocycleBack hmk hPk hiso₁,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
      proj_comp_discreteCocycleBack hkn hPn hiso₂, sub_zero,
      discreteCocycle_comp_discreteCocycleBack hkn hPn hiso₂]

/-- Right inverse on `ker P_m`: for `m ≤ n`, `v ∈ ker P_m`, idempotent `P n`, and kernel
isomorphism on `(n, m)`, `discreteCocycleBack A P m n (𝒜(n, m) v) = v`. -/
lemma discreteCocycleBack_apply_discreteCocycle_of_mem_ker {A P : ℤ → E →L[ℝ] E} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsKerIsomorphism (discreteCocycle A n m) (P m) (P n))
    (hcomm : (P n).comp (discreteCocycle A n m) = (discreteCocycle A n m).comp (P m))
    {v : E} (hv : v ∈ LinearMap.ker (P m : E →ₗ[ℝ] E)) :
    discreteCocycleBack A P m n (discreteCocycle A n m v) = v := by
  rcases hiso with ⟨e, he⟩
  have hcomp := discreteCocycle_comp_discreteCocycleBack hmn hPn ⟨e, he⟩
  have hker_back : discreteCocycleBack A P m n (discreteCocycle A n m v) ∈
      LinearMap.ker (P m : E →ₗ[ℝ] E) :=
    discreteCocycleBack_apply_mem_ker hmn hPn ⟨e, he⟩ _
  have hPmv : P m v = 0 := hv
  have hPn_Av : P n (discreteCocycle A n m v) = 0 := by
    have h1 := DFunLike.congr_fun hcomm v
    change P n (discreteCocycle A n m v) = discreteCocycle A n m (P m v) at h1
    rw [h1, hPmv, map_zero]
  have heq : (e ⟨discreteCocycleBack A P m n (discreteCocycle A n m v), hker_back⟩ : E) =
      (e ⟨v, hv⟩ : E) := by
    rw [he, he]
    have h1 := DFunLike.congr_fun hcomp (discreteCocycle A n m v)
    change discreteCocycle A n m (discreteCocycleBack A P m n (discreteCocycle A n m v)) =
      discreteCocycle A n m v - P n (discreteCocycle A n m v) at h1
    rw [h1, hPn_Av, sub_zero]
  exact congrArg Subtype.val (e.injective (Subtype.ext heq))

/-- Explicit-constant exponential dichotomy on `J : Set ℤ` for `x_{n+1} = A_n x_n` relative to
projections `P`, with constants `D, λ > 0`. -/
def HasDiscreteExpDichotomyOnWith (J : Set ℤ) (A P : ℤ → E →L[ℝ] E) (D lam : ℝ) : Prop :=
  0 < D ∧ 0 < lam ∧
  (∀ n ∈ J, IsIdempotentElem (P n)) ∧
  (∀ n ∈ J, n + 1 ∈ J →
    (P (n + 1)).comp (A n) = (A n).comp (P n) ∧ IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
  (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
    ‖(discreteCocycle A m n).comp (P n)‖ ≤ D * Real.exp (-lam * ((m - n : ℤ) : ℝ))) ∧
  (∀ m ∈ J, ∀ n ∈ J, m ≤ n →
    ‖discreteCocycleBack A P m n‖ ≤ D * Real.exp (-lam * ((n - m : ℤ) : ℝ)))

lemma hasDiscreteExpDichotomyOnWith_def (J : Set ℤ) (A P : ℤ → E →L[ℝ] E) (D lam : ℝ) :
    HasDiscreteExpDichotomyOnWith J A P D lam ↔ 0 < D ∧ 0 < lam ∧
      (∀ n ∈ J, IsIdempotentElem (P n)) ∧ (∀ n ∈ J, n + 1 ∈ J →
        (P (n + 1)).comp (A n) = (A n).comp (P n) ∧ IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
      (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
        ‖(discreteCocycle A m n).comp (P n)‖ ≤ D * Real.exp (-lam * ((m - n : ℤ) : ℝ))) ∧
      (∀ m ∈ J, ∀ n ∈ J, m ≤ n →
        ‖discreteCocycleBack A P m n‖ ≤ D * Real.exp (-lam * ((n - m : ℤ) : ℝ))) := Iff.rfl

@[simp, grind =]
lemma hasDiscreteExpDichotomyOnWith_iff {J : Set ℤ} {A P : ℤ → E →L[ℝ] E} {D lam : ℝ} :
    HasDiscreteExpDichotomyOnWith J A P D lam ↔ 0 < D ∧ 0 < lam ∧
      (∀ n ∈ J, IsIdempotentElem (P n)) ∧ (∀ n ∈ J, n + 1 ∈ J →
        (P (n + 1)).comp (A n) = (A n).comp (P n) ∧ IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
      (∀ m ∈ J, ∀ n ∈ J, n ≤ m →
        ‖(discreteCocycle A m n).comp (P n)‖ ≤ D * Real.exp (-lam * ((m - n : ℤ) : ℝ))) ∧
      (∀ m ∈ J, ∀ n ∈ J, m ≤ n →
        ‖discreteCocycleBack A P m n‖ ≤ D * Real.exp (-lam * ((n - m : ℤ) : ℝ))) := Iff.rfl

/-- Exponential dichotomy on `J : Set ℤ` for `x_{n+1} = A_n x_n` relative to a fixed projection
family `P`. -/
def HasDiscreteExpDichotomyOn (J : Set ℤ) (A P : ℤ → E →L[ℝ] E) : Prop :=
  ∃ D lam : ℝ, HasDiscreteExpDichotomyOnWith J A P D lam

lemma hasDiscreteExpDichotomyOn_def (J : Set ℤ) (A P : ℤ → E →L[ℝ] E) :
    HasDiscreteExpDichotomyOn J A P ↔
      ∃ D lam : ℝ, HasDiscreteExpDichotomyOnWith J A P D lam := Iff.rfl

@[simp, grind =]
lemma hasDiscreteExpDichotomyOn_iff {J : Set ℤ} {A P : ℤ → E →L[ℝ] E} :
    HasDiscreteExpDichotomyOn J A P ↔
      ∃ D lam : ℝ, HasDiscreteExpDichotomyOnWith J A P D lam := Iff.rfl

/-- Existence of an exponential dichotomy on `J : Set ℤ` for `x_{n+1} = A_n x_n`, quantifying
over the projection family `P`. -/
def AdmitsDiscreteExpDichotomyOn (J : Set ℤ) (A : ℤ → E →L[ℝ] E) : Prop :=
  ∃ P : ℤ → E →L[ℝ] E, HasDiscreteExpDichotomyOn J A P

lemma admitsDiscreteExpDichotomyOn_def (J : Set ℤ) (A : ℤ → E →L[ℝ] E) :
    AdmitsDiscreteExpDichotomyOn J A ↔ ∃ P : ℤ → E →L[ℝ] E, HasDiscreteExpDichotomyOn J A P :=
  Iff.rfl

@[simp, grind =]
lemma admitsDiscreteExpDichotomyOn_iff {J : Set ℤ} {A : ℤ → E →L[ℝ] E} :
    AdmitsDiscreteExpDichotomyOn J A ↔ ∃ P : ℤ → E →L[ℝ] E, HasDiscreteExpDichotomyOn J A P :=
  Iff.rfl

section OrdConnectedPropagation

/-- On an order-connected integer interval `J` (`OrdConnected J`), one-step projection invariance
propagates to `P_m ∘ 𝒜(m, n) = 𝒜(m, n) ∘ P_n` for all `n ≤ m` in `J`. -/
theorem discreteCocycle_commute_proj_of_ordConnected {J : Set ℤ} [hJ : J.OrdConnected]
    {A P : ℤ → E →L[ℝ] E}
    (hcomm : ∀ k ∈ J, k + 1 ∈ J → (P (k + 1)).comp (A k) = (A k).comp (P k))
    {m n : ℤ} (hn : n ∈ J) (hm : m ∈ J) (hnm : n ≤ m) :
    (P m).comp (discreteCocycle A m n) = (discreteCocycle A m n).comp (P n) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
  have hmeq : m = n + d := by omega
  subst hmeq; clear hnm hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := by omega
    have hnd_mem : n + d ∈ J := hJ.out hn hm ⟨by omega, by omega⟩
    have hnd1_mem : n + d + 1 ∈ J := by simpa [add_assoc] using hm
    have hassoc : n + ((d + 1 : ℕ) : ℤ) = (n + d) + 1 := by push_cast; ring
    rw [hassoc, discreteCocycle_succ_left A hnd, ← ContinuousLinearMap.comp_assoc,
      hcomm (n + d) hnd_mem hnd1_mem, ContinuousLinearMap.comp_assoc, ih hnd_mem,
      ← ContinuousLinearMap.comp_assoc]

/-- On an order-connected integer interval `J` (`OrdConnected J`), one-step kernel-restriction
isomorphisms propagate to `IsKerIsomorphism (𝒜(m, n)) (P n) (P m)` for all `n ≤ m` in `J`. -/
theorem discreteCocycle_isKerIsomorphism_of_ordConnected {J : Set ℤ} [hJ : J.OrdConnected]
    {A P : ℤ → E →L[ℝ] E}
    (hiso : ∀ k ∈ J, k + 1 ∈ J → IsKerIsomorphism (A k) (P k) (P (k + 1)))
    {m n : ℤ} (hn : n ∈ J) (hm : m ∈ J) (hnm : n ≤ m) :
    IsKerIsomorphism (discreteCocycle A m n) (P n) (P m) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
  have hmeq : m = n + d := by omega
  subst hmeq; clear hnm hd
  induction d with
  | zero => simpa using isKerIsomorphism_id (P n)
  | succ d ih =>
    have hnd : n ≤ n + d := by omega
    have hnd_mem : n + d ∈ J := hJ.out hn hm ⟨by omega, by omega⟩
    have hnd1_mem : n + d + 1 ∈ J := by simpa [add_assoc] using hm
    have hassoc : n + ((d + 1 : ℕ) : ℤ) = (n + d) + 1 := by push_cast; ring
    rw [hassoc, discreteCocycle_succ_left A hnd]
    exact (hiso (n + d) hnd_mem hnd1_mem).comp (ih hnd_mem)

lemma HasDiscreteExpDichotomyOnWith.commute_cocycle {J : Set ℤ} [J.OrdConnected]
    {A P : ℤ → E →L[ℝ] E} {D lam : ℝ} (h : HasDiscreteExpDichotomyOnWith J A P D lam)
    {m n : ℤ} (hn : n ∈ J) (hm : m ∈ J) (hnm : n ≤ m) :
    (P m).comp (discreteCocycle A m n) = (discreteCocycle A m n).comp (P n) :=
  discreteCocycle_commute_proj_of_ordConnected (fun k hk hk1 ↦ (h.2.2.2.1 k hk hk1).1) hn hm hnm

lemma HasDiscreteExpDichotomyOnWith.isKerIsomorphism_cocycle {J : Set ℤ} [J.OrdConnected]
    {A P : ℤ → E →L[ℝ] E} {D lam : ℝ} (h : HasDiscreteExpDichotomyOnWith J A P D lam)
    {m n : ℤ} (hn : n ∈ J) (hm : m ∈ J) (hnm : n ≤ m) :
    IsKerIsomorphism (discreteCocycle A m n) (P n) (P m) :=
  discreteCocycle_isKerIsomorphism_of_ordConnected
    (fun k hk hk1 ↦ (h.2.2.2.1 k hk hk1).2) hn hm hnm

end OrdConnectedPropagation

/-- If `x_{n+1} = A_n x_n` admits an exponential dichotomy on `ℤ⁺ = Ici 0` with respect to
projections `P`, then for every `n ≥ 0`, `range (P n)` consists precisely of those `v : E` with
bounded forward orbit `{𝒜(m, n) v | m ≥ n}`. -/
theorem HasDiscreteExpDichotomyOn.range_proj_eq_boundedForward {A P : ℤ → E →L[ℝ] E}
    (h : HasDiscreteExpDichotomyOn (Set.Ici 0) A P) {n : ℤ} (hn : 0 ≤ n) :
    (LinearMap.range (P n : E →ₗ[ℝ] E) : Set E) =
      {v : E | ∃ C : ℝ, ∀ m : ℤ, n ≤ m → ‖discreteCocycle A m n v‖ ≤ C} := by
  rcases h with ⟨D, lam, hD, hlam, hidem, hstep, hfwd, hbwd⟩
  have hdic : HasDiscreteExpDichotomyOnWith (Set.Ici 0) A P D lam :=
    ⟨hD, hlam, hidem, hstep, hfwd, hbwd⟩
  ext v
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨D * ‖w‖, fun m hm ↦ ?_⟩
    have hm_mem : m ∈ Set.Ici (0 : ℤ) := le_trans hn hm
    have hPv : P n v = v := hw ▸ isIdempotentElem_clm_apply (hidem n hn) w
    have h1 : ‖discreteCocycle A m n v‖ = ‖((discreteCocycle A m n).comp (P n)) w‖ := by
      rw [← hPv, ContinuousLinearMap.comp_apply, ← hw, isIdempotentElem_clm_apply (hidem n hn) w]
    have hmn0 : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr hm)
    have hexp : Real.exp (-lam * ((m - n : ℤ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : ‖(discreteCocycle A m n).comp (P n)‖ ≤ D :=
      (hfwd m hm_mem n hn hm).trans ((mul_le_mul_of_nonneg_left hexp hD.le).trans_eq (mul_one D))
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg w))
  · rintro ⟨C, hC⟩
    have hsub_zero : (ContinuousLinearMap.id ℝ E - P n) v = 0 := by
      have hbound : ∀ d : ℕ,
          ‖(ContinuousLinearMap.id ℝ E - P n) v‖ ≤ D * C * Real.exp (-lam * (d : ℝ)) := by
        intro d
        let m : ℤ := n + d
        have hm : n ≤ m := by omega
        have hm_mem : m ∈ Set.Ici (0 : ℤ) := le_trans hn hm
        have hiso := hdic.isKerIsomorphism_cocycle hn hm_mem hm
        have hcomm := hdic.commute_cocycle hn hm_mem hm
        have hback1 := discreteCocycleBack_apply_discreteCocycle_of_mem_ker hm
          (hidem m hm_mem) hiso hcomm (sub_proj_mem_ker (hidem n hn) v)
        have hPmv : discreteCocycleBack A P n m (P m (discreteCocycle A m n v)) = 0 :=
          DFunLike.congr_fun (discreteCocycleBack_comp_proj hm (hidem m hm_mem) hiso)
            (discreteCocycle A m n v)
        have hcomm_apply : discreteCocycle A m n (P n v) = P m (discreteCocycle A m n v) :=
          (DFunLike.congr_fun hcomm v).symm
        have hback2 : discreteCocycleBack A P n m (discreteCocycle A m n v) =
            (ContinuousLinearMap.id ℝ E - P n) v := by
          calc discreteCocycleBack A P n m (discreteCocycle A m n v)
              = discreteCocycleBack A P n m
                  (discreteCocycle A m n v - P m (discreteCocycle A m n v)) := by
                rw [map_sub, hPmv, sub_zero]
            _ = discreteCocycleBack A P n m
                  (discreteCocycle A m n ((ContinuousLinearMap.id ℝ E - P n) v)) := by
                rw [← hcomm_apply]; simp [map_sub]
            _ = (ContinuousLinearMap.id ℝ E - P n) v := hback1
        have hsub_d : ((m - n : ℤ) : ℝ) = (d : ℝ) := by simp [m]
        rw [← hback2]
        calc ‖discreteCocycleBack A P n m (discreteCocycle A m n v)‖
            ≤ ‖discreteCocycleBack A P n m‖ * ‖discreteCocycle A m n v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (D * Real.exp (-lam * ((m - n : ℤ) : ℝ))) * C :=
              mul_le_mul (hbwd n hn m hm_mem hm) (hC m hm) (norm_nonneg _) (by positivity)
          _ = D * C * Real.exp (-lam * (d : ℝ)) := by rw [hsub_d]; ring
      have htend : Tendsto (fun d : ℕ ↦ D * C * Real.exp (-lam * (d : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ ↦ -lam * (d : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_natCast_atTop_atTop
        have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (D * C)
        rw [mul_zero] at h2
        exact h2
      exact norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound))
    exact ⟨v, (sub_eq_zero.mp (by simpa using hsub_zero : v - P n v = 0)).symm⟩

/-- If `x_{n+1} = A_n x_n` admits an exponential dichotomy on `ℤ⁻ = Iic 0` with respect to
projections `P`, then for every `n ≤ 0`, `ker (P n)` consists precisely of those `v : E` admitting
a bounded backward trajectory `(x_m)_{m ≤ n}` with `x_n = v` and `x_m = A_{m-1} x_{m-1}` for all
`m ≤ n`. -/
theorem HasDiscreteExpDichotomyOn.ker_proj_eq_boundedBackward {A P : ℤ → E →L[ℝ] E}
    (h : HasDiscreteExpDichotomyOn (Set.Iic 0) A P) {n : ℤ} (hn : n ≤ 0) :
    (LinearMap.ker (P n : E →ₗ[ℝ] E) : Set E) =
      {v : E | ∃ x : ℤ → E, x n = v ∧ (∀ m : ℤ, m ≤ n → x m = A (m - 1) (x (m - 1))) ∧
        ∃ C : ℝ, ∀ m : ℤ, m ≤ n → ‖x m‖ ≤ C} := by
  rcases h with ⟨D, lam, hD, hlam, hidem, hstep, hfwd, hbwd⟩
  have hdic : HasDiscreteExpDichotomyOnWith (Set.Iic 0) A P D lam :=
    ⟨hD, hlam, hidem, hstep, hfwd, hbwd⟩
  ext v
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    let x : ℤ → E := fun m ↦ if m ≤ n then discreteCocycleBack A P m n v else 0
    refine ⟨x, by simp [x, discreteCocycleBack_self (hidem n hn), hv], ?_, D * ‖v‖, ?_⟩
    · intro m hm
      have hm1 : m - 1 ≤ n := by omega
      have hm_mem : m ∈ Set.Iic (0 : ℤ) := le_trans hm hn
      have hm1_mem : m - 1 ∈ Set.Iic (0 : ℤ) := le_trans hm1 hn
      simp only [x, hm, hm1, ↓reduceIte]
      have hiso1 := hdic.isKerIsomorphism_cocycle hm1_mem hm_mem (by omega)
      have hiso2 := hdic.isKerIsomorphism_cocycle hm_mem hn hm
      have hback_comp :=
        discreteCocycleBack_comp (by omega) hm (hidem m hm_mem) (hidem n hn) hiso1 hiso2
      have hAm : discreteCocycle A m (m - 1) = A (m - 1) := by
        nth_rw 1 [show m = (m - 1) + 1 by omega]; exact discreteCocycle_succ_self A (m - 1)
      have hleft := discreteCocycle_comp_discreteCocycleBack (by omega) (hidem m hm_mem) hiso1
      have hP_back : P m (discreteCocycleBack A P m n v) = 0 :=
        discreteCocycleBack_apply_mem_ker hm (hidem n hn) hiso2 v
      have h1 := DFunLike.congr_fun hleft (discreteCocycleBack A P m n v)
      change discreteCocycle A m (m - 1)
          (discreteCocycleBack A P (m - 1) m (discreteCocycleBack A P m n v)) =
        discreteCocycleBack A P m n v - P m (discreteCocycleBack A P m n v) at h1
      rw [hP_back, sub_zero, hAm] at h1
      have h2 := DFunLike.congr_fun hback_comp v
      change discreteCocycleBack A P (m - 1) m (discreteCocycleBack A P m n v) =
        discreteCocycleBack A P (m - 1) n v at h2
      rw [h2] at h1; exact h1.symm
    · intro m hm
      have hm_mem : m ∈ Set.Iic (0 : ℤ) := le_trans hm hn
      simp only [x, hm, ↓reduceIte]
      have hnm0 : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) := Int.cast_nonneg (sub_nonneg.mpr hm)
      have hexp : Real.exp (-lam * ((n - m : ℤ) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hb1 : ‖discreteCocycleBack A P m n‖ ≤ D :=
        (hbwd m hm_mem n hn hm).trans ((mul_le_mul_of_nonneg_left hexp hD.le).trans_eq (mul_one D))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hb1 (norm_nonneg v))
  · rintro ⟨x, hxn, hxstep, C, hC⟩
    have hPnv_le : ∀ d : ℕ, ‖P n v‖ ≤ D * C * Real.exp (-lam * (d : ℝ)) := by
      intro d
      let m : ℤ := n - d
      have hm : m ≤ n := by omega
      have hm_mem : m ∈ Set.Iic (0 : ℤ) := le_trans hm hn
      have hxm_eq : v = discreteCocycle A n m (x m) := by
        rw [← hxn]
        refine discreteCocycle_apply_eq_of_step (fun k _ hk2 ↦ ?_) hm
        simpa [add_sub_cancel_right] using hxstep (k + 1) (by omega)
      have hcomm := hdic.commute_cocycle hm_mem hn hm
      have hPnv : P n v = ((discreteCocycle A n m).comp (P m)) (x m) := by
        rw [hxm_eq, ← ContinuousLinearMap.comp_apply, hcomm, ContinuousLinearMap.comp_apply]
      have hsub_d : ((n - m : ℤ) : ℝ) = (d : ℝ) := by simp [m]
      rw [hPnv]
      calc ‖((discreteCocycle A n m).comp (P m)) (x m)‖
          ≤ ‖(discreteCocycle A n m).comp (P m)‖ * ‖x m‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D * Real.exp (-lam * ((n - m : ℤ) : ℝ))) * C :=
          mul_le_mul (hfwd n hn m hm_mem hm) (hC m hm) (norm_nonneg _) (by positivity)
        _ = D * C * Real.exp (-lam * (d : ℝ)) := by rw [hsub_d]; ring
    have htend : Tendsto (fun d : ℕ ↦ D * C * Real.exp (-lam * (d : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ ↦ -lam * (d : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_natCast_atTop_atTop
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (D * C)
      rw [mul_zero] at h2
      exact h2
    exact norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hPnv_le))

/-- Explicit projection-family exponential trichotomy: `x_{n+1} = A_n x_n` admits an exponential
dichotomy on `ℤ⁺ = Ici 0` with projections `P_pos`, an exponential dichotomy on `ℤ⁻ = Iic 0` with
projections `P_neg`, and `P_neg 0 = P_neg 0 ∘ P_pos 0 = P_pos 0 ∘ P_neg 0`. -/
def HasDiscreteExpTrichotomy (A P_pos P_neg : ℤ → E →L[ℝ] E) : Prop :=
  HasDiscreteExpDichotomyOn (Set.Ici 0) A P_pos ∧
  HasDiscreteExpDichotomyOn (Set.Iic 0) A P_neg ∧
  P_neg 0 = (P_neg 0).comp (P_pos 0) ∧
  (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0)

lemma hasDiscreteExpTrichotomy_def (A P_pos P_neg : ℤ → E →L[ℝ] E) :
    HasDiscreteExpTrichotomy A P_pos P_neg ↔
      HasDiscreteExpDichotomyOn (Set.Ici 0) A P_pos ∧
      HasDiscreteExpDichotomyOn (Set.Iic 0) A P_neg ∧
      P_neg 0 = (P_neg 0).comp (P_pos 0) ∧
      (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0) := Iff.rfl

@[simp, grind =]
lemma hasDiscreteExpTrichotomy_iff {A P_pos P_neg : ℤ → E →L[ℝ] E} :
    HasDiscreteExpTrichotomy A P_pos P_neg ↔
      HasDiscreteExpDichotomyOn (Set.Ici 0) A P_pos ∧
      HasDiscreteExpDichotomyOn (Set.Iic 0) A P_neg ∧
      P_neg 0 = (P_neg 0).comp (P_pos 0) ∧
      (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0) := Iff.rfl

/-- Existence of an exponential trichotomy for `x_{n+1} = A_n x_n`. -/
def AdmitsDiscreteExpTrichotomy (A : ℤ → E →L[ℝ] E) : Prop :=
  ∃ P_pos P_neg : ℤ → E →L[ℝ] E, HasDiscreteExpTrichotomy A P_pos P_neg

lemma admitsDiscreteExpTrichotomy_def (A : ℤ → E →L[ℝ] E) :
    AdmitsDiscreteExpTrichotomy A ↔
      ∃ P_pos P_neg : ℤ → E →L[ℝ] E, HasDiscreteExpTrichotomy A P_pos P_neg := Iff.rfl

@[simp, grind =]
lemma admitsDiscreteExpTrichotomy_iff {A : ℤ → E →L[ℝ] E} :
    AdmitsDiscreteExpTrichotomy A ↔
      ∃ P_pos P_neg : ℤ → E →L[ℝ] E, HasDiscreteExpTrichotomy A P_pos P_neg := Iff.rfl

/-- Restricting an exponential dichotomy from `J` to a subset `J' ⊆ J` preserves
`HasDiscreteExpDichotomyOnWith`. -/
lemma HasDiscreteExpDichotomyOnWith.mono {J J' : Set ℤ} (hsub : J' ⊆ J)
    {A P : ℤ → E →L[ℝ] E} {D lam : ℝ} (h : HasDiscreteExpDichotomyOnWith J A P D lam) :
    HasDiscreteExpDichotomyOnWith J' A P D lam :=
  ⟨h.1, h.2.1, fun n hn ↦ h.2.2.1 n (hsub hn),
    fun n hn hn1 ↦ h.2.2.2.1 n (hsub hn) (hsub hn1),
    fun m hm n hn hnm ↦ h.2.2.2.2.1 m (hsub hm) n (hsub hn) hnm,
    fun m hm n hn hmn ↦ h.2.2.2.2.2 m (hsub hm) n (hsub hn) hmn⟩

/-- An exponential dichotomy on `ℤ` restricts to an exponential trichotomy with
`P_pos = P_neg = P`. -/
theorem HasDiscreteExpDichotomyOn.hasDiscreteExpTrichotomy {A P : ℤ → E →L[ℝ] E}
    (h : HasDiscreteExpDichotomyOn Set.univ A P) :
    HasDiscreteExpTrichotomy A P P := by
  rcases h with ⟨D, lam, hdic⟩
  refine ⟨⟨D, lam, hdic.mono (Set.subset_univ _)⟩, ⟨D, lam, hdic.mono (Set.subset_univ _)⟩, ?_, rfl⟩
  ext x
  exact (isIdempotentElem_clm_apply (hdic.2.2.1 0 (Set.mem_univ 0)) x).symm

/-- An equation admitting an exponential dichotomy on `ℤ` admits an exponential trichotomy. -/
theorem AdmitsDiscreteExpDichotomyOn.admitsDiscreteExpTrichotomy {A : ℤ → E →L[ℝ] E}
    (h : AdmitsDiscreteExpDichotomyOn Set.univ A) :
    AdmitsDiscreteExpTrichotomy A :=
  let ⟨P, hP⟩ := h
  ⟨P, P, hP.hasDiscreteExpTrichotomy⟩

private lemma exp_decay_mono {lam lam' : ℝ} (hle : lam ≤ lam') {k : ℤ} (hk : 0 ≤ k) :
    Real.exp (-lam' * (k : ℝ)) ≤ Real.exp (-lam * (k : ℝ)) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg hk
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Gluing an exponential trichotomy whose projections agree at `0` (`P_pos 0 = P_neg 0`) yields an
exponential dichotomy on `ℤ`. -/
theorem HasDiscreteExpTrichotomy.hasDiscreteExpDichotomyOn_univ {A P_pos P_neg : ℤ → E →L[ℝ] E}
    (h : HasDiscreteExpTrichotomy A P_pos P_neg) (h0 : P_pos 0 = P_neg 0) :
    HasDiscreteExpDichotomyOn Set.univ A (fun n ↦ if 0 ≤ n then P_pos n else P_neg n) := by
  rcases h with ⟨⟨D₁, lam₁, h₁⟩, ⟨D₂, lam₂, h₂⟩, _⟩
  let D : ℝ := max (max D₁ D₂) (D₁ * D₂)
  let lam : ℝ := min lam₁ lam₂
  have hDpos : 0 < D := lt_of_lt_of_le h₁.1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlam_pos : 0 < lam := lt_min h₁.2.1 h₂.2.1
  have hlam₁ : lam ≤ lam₁ := min_le_left _ _
  have hlam₂ : lam ≤ lam₂ := min_le_right _ _
  have hD1_le : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD2_le : D₂ ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hD12_le : D₁ * D₂ ≤ D := le_max_right _ _
  let P : ℤ → E →L[ℝ] E := fun n ↦ if 0 ≤ n then P_pos n else P_neg n
  have hP_pos : ∀ n : ℤ, 0 ≤ n → P n = P_pos n := fun n hn ↦ by simp [P, hn]
  have hP_neg : ∀ n : ℤ, n ≤ 0 → P n = P_neg n := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp [P, h0]
    · simp [P, not_le.mpr hlt]
  have h0_pos : (0 : ℤ) ∈ Set.Ici (0 : ℤ) := Set.mem_Ici.mpr le_rfl
  have h0_neg : (0 : ℤ) ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr le_rfl
  have hidem : ∀ n : ℤ, IsIdempotentElem (P n) := fun n ↦ by
    by_cases hn : 0 ≤ n
    · rw [hP_pos n hn]; exact h₁.2.2.1 n hn
    · rw [hP_neg n (le_of_not_ge hn)]; exact h₂.2.2.1 n (le_of_not_ge hn)
  have hstep : ∀ n : ℤ,
      (P (n + 1)).comp (A n) = (A n).comp (P n) ∧ IsKerIsomorphism (A n) (P n) (P (n + 1)) := by
    intro n
    by_cases hn : 0 ≤ n
    · have hn1 : (0 : ℤ) ≤ n + 1 := by omega
      rw [hP_pos n hn, hP_pos (n + 1) hn1]
      exact h₁.2.2.2.1 n hn hn1
    · have hn0 : n ≤ 0 := by omega
      have hn1 : n + 1 ≤ 0 := by omega
      rw [hP_neg n hn0, hP_neg (n + 1) hn1]
      exact h₂.2.2.2.1 n hn0 hn1
  have hcomm_all : ∀ m n : ℤ, n ≤ m →
      (P m).comp (discreteCocycle A m n) = (discreteCocycle A m n).comp (P n) :=
    fun m n hnm ↦ discreteCocycle_commute_proj_of_ordConnected
      (fun k _ _ ↦ (hstep k).1) (Set.mem_univ n) (Set.mem_univ m) hnm
  have hiso_all : ∀ m n : ℤ, n ≤ m → IsKerIsomorphism (discreteCocycle A m n) (P n) (P m) :=
    fun m n hnm ↦ discreteCocycle_isKerIsomorphism_of_ordConnected
      (fun k _ _ ↦ (hstep k).2) (Set.mem_univ n) (Set.mem_univ m) hnm
  have hback_pos : ∀ m n : ℤ, 0 ≤ m → m ≤ n →
      discreteCocycleBack A P m n = discreteCocycleBack A P_pos m n := fun m n hm hmn ↦
    eq_discreteCocycleBack_of_comp hmn (h₁.2.2.1 n (le_trans hm hmn))
      (h₁.isKerIsomorphism_cocycle hm (le_trans hm hmn) hmn)
      (fun x ↦ hP_pos m hm ▸ discreteCocycleBack_apply_mem_ker hmn (hidem n) (hiso_all n m hmn) x)
      (by rw [discreteCocycle_comp_discreteCocycleBack hmn (hidem n) (hiso_all n m hmn),
        hP_pos n (le_trans hm hmn)])
  have hback_neg : ∀ m n : ℤ, m ≤ n → n ≤ 0 →
      discreteCocycleBack A P m n = discreteCocycleBack A P_neg m n := fun m n hmn hn ↦
    eq_discreteCocycleBack_of_comp hmn (h₂.2.2.1 n hn)
      (h₂.isKerIsomorphism_cocycle (le_trans hmn hn) hn hmn)
      (fun x ↦ hP_neg m (le_trans hmn hn) ▸
        discreteCocycleBack_apply_mem_ker hmn (hidem n) (hiso_all n m hmn) x)
      (by rw [discreteCocycle_comp_discreteCocycleBack hmn (hidem n) (hiso_all n m hmn),
        hP_neg n hn])
  change HasDiscreteExpDichotomyOn Set.univ A P
  refine ⟨D, lam, hDpos, hlam_pos, fun n _ ↦ hidem n, fun n _ _ ↦ hstep n, ?_, ?_⟩
  · intro m _ n _ hnm
    by_cases hn0 : 0 ≤ n
    · rw [hP_pos n hn0]
      exact (h₁.2.2.2.2.1 m (le_trans hn0 hnm) n hn0 hnm).trans
        ((mul_le_mul_of_nonneg_left (exp_decay_mono hlam₁ (sub_nonneg.mpr hnm)) h₁.1.le).trans
          (mul_le_mul_of_nonneg_right hD1_le (Real.exp_pos _).le))
    · have hn_le : n ≤ 0 := le_of_not_ge hn0
      by_cases hm0 : m ≤ 0
      · rw [hP_neg n hn_le]
        exact (h₂.2.2.2.2.1 m hm0 n hn_le hnm).trans
          ((mul_le_mul_of_nonneg_left (exp_decay_mono hlam₂ (sub_nonneg.mpr hnm)) h₂.1.le).trans
            (mul_le_mul_of_nonneg_right hD2_le (Real.exp_pos _).le))
      · have hm_ge : 0 ≤ m := le_of_not_ge hm0
        have hsplit : (discreteCocycle A m n).comp (P n) =
            ((discreteCocycle A m 0).comp (P_pos 0)).comp
              ((discreteCocycle A 0 n).comp (P_neg n)) := by
          ext x
          have h1 := DFunLike.congr_fun (hcomm_all 0 n hn_le) (P n x)
          change P 0 (discreteCocycle A 0 n (P n x)) =
            discreteCocycle A 0 n (P n (P n x)) at h1
          rw [isIdempotentElem_clm_apply (hidem n) x] at h1
          simp only [ContinuousLinearMap.comp_apply,
            (discreteCocycle_comp A hm_ge hn_le).symm, ← hP_pos 0 le_rfl, ← hP_neg n hn_le]
          rw [← h1, isIdempotentElem_clm_apply (hidem 0)]
        rw [hsplit]
        have hb1 := (h₁.2.2.2.2.1 m hm_ge 0 h0_pos hm_ge).trans
          (mul_le_mul_of_nonneg_left (exp_decay_mono hlam₁ (by omega)) h₁.1.le)
        have hb2 := (h₂.2.2.2.2.1 0 h0_neg n hn_le hn_le).trans
          (mul_le_mul_of_nonneg_left (exp_decay_mono hlam₂ (by omega)) h₂.1.le)
        calc ‖((discreteCocycle A m 0).comp (P_pos 0)).comp
                ((discreteCocycle A 0 n).comp (P_neg n))‖
            ≤ ‖(discreteCocycle A m 0).comp (P_pos 0)‖ *
                ‖(discreteCocycle A 0 n).comp (P_neg n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (D₁ * Real.exp (-lam * ((m - 0 : ℤ) : ℝ))) *
                (D₂ * Real.exp (-lam * ((0 - n : ℤ) : ℝ))) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg h₁.1.le (Real.exp_pos _).le)
          _ = (D₁ * D₂) * Real.exp (-lam * ((m - n : ℤ) : ℝ)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; push_cast; ring
          _ ≤ D * Real.exp (-lam * ((m - n : ℤ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hD12_le (Real.exp_pos _).le
  · intro m _ n _ hmn
    by_cases hn0 : n ≤ 0
    · rw [hback_neg m n hmn hn0]
      exact (h₂.2.2.2.2.2 m (le_trans hmn hn0) n hn0 hmn).trans
        ((mul_le_mul_of_nonneg_left (exp_decay_mono hlam₂ (sub_nonneg.mpr hmn)) h₂.1.le).trans
          (mul_le_mul_of_nonneg_right hD2_le (Real.exp_pos _).le))
    · have hn_ge : 0 ≤ n := le_of_not_ge hn0
      by_cases hm0 : 0 ≤ m
      · rw [hback_pos m n hm0 hmn]
        exact (h₁.2.2.2.2.2 m hm0 n hn_ge hmn).trans
          ((mul_le_mul_of_nonneg_left (exp_decay_mono hlam₁ (sub_nonneg.mpr hmn)) h₁.1.le).trans
            (mul_le_mul_of_nonneg_right hD1_le (Real.exp_pos _).le))
      · have hm_le : m ≤ 0 := le_of_not_ge hm0
        have hcomp : discreteCocycleBack A P m n =
            (discreteCocycleBack A P_neg m 0).comp (discreteCocycleBack A P_pos 0 n) := by
          rw [← hback_neg m 0 hm_le le_rfl, ← hback_pos 0 n le_rfl hn_ge]
          exact (discreteCocycleBack_comp hm_le hn_ge (hidem 0) (hidem n)
            (hiso_all 0 m hm_le) (hiso_all n 0 hn_ge)).symm
        rw [hcomp]
        have hb1 := (h₂.2.2.2.2.2 m hm_le 0 h0_neg hm_le).trans
          (mul_le_mul_of_nonneg_left (exp_decay_mono hlam₂ (by omega)) h₂.1.le)
        have hb2 := (h₁.2.2.2.2.2 0 h0_pos n hn_ge hn_ge).trans
          (mul_le_mul_of_nonneg_left (exp_decay_mono hlam₁ (by omega)) h₁.1.le)
        calc ‖(discreteCocycleBack A P_neg m 0).comp (discreteCocycleBack A P_pos 0 n)‖
            ≤ ‖discreteCocycleBack A P_neg m 0‖ * ‖discreteCocycleBack A P_pos 0 n‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (D₂ * Real.exp (-lam * ((0 - m : ℤ) : ℝ))) *
                (D₁ * Real.exp (-lam * ((n - 0 : ℤ) : ℝ))) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg h₂.1.le (Real.exp_pos _).le)
          _ = (D₁ * D₂) * Real.exp (-lam * ((n - m : ℤ) : ℝ)) := by
            rw [mul_comm D₁ D₂, mul_mul_mul_comm, ← Real.exp_add]; congr 2; push_cast; ring
          _ ≤ D * Real.exp (-lam * ((n - m : ℤ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hD12_le (Real.exp_pos _).le

end ExponentialDichotomy

/-! ### 4. Stable and unstable subspaces and Lemmas 1, 2, 3 -/

section SubspacesAndLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The stable subspace `𝒮` of `x_{n+1} = A_n x_n`: vectors `v : E` whose forward cocycle orbit
`n ↦ 𝒜(n, 0) v` (`n ≥ 0`) is bounded. -/
def discreteStableSubspace (A : ℤ → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ n : ℤ, 0 ≤ n → ‖discreteCocycle A n 0 v‖ ≤ C}
  add_mem' := by
    rintro u v ⟨Cu, hCu⟩ ⟨Cv, hCv⟩
    exact ⟨Cu + Cv, fun n hn ↦ by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hCu n hn) (hCv n hn))⟩
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c v ⟨C, hC⟩
    exact ⟨‖c‖ * C, fun n hn ↦ by
      rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg c)⟩

@[simp, grind =]
lemma mem_discreteStableSubspace_iff {A : ℤ → E →L[ℝ] E} {v : E} :
    v ∈ discreteStableSubspace A ↔ ∃ C : ℝ, ∀ n : ℤ, 0 ≤ n → ‖discreteCocycle A n 0 v‖ ≤ C :=
  Iff.rfl

/-- The unstable subspace `𝒰` of `x_{n+1} = A_n x_n`: vectors `v : E` admitting a bounded
backward trajectory `(x_n)_{n ≤ 0}` with `x_0 = v` and `x_{n+1} = A_n x_n` for `n ≤ -1`. -/
def discreteUnstableSubspace (A : ℤ → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {v : E | ∃ x : ℤ → E, x 0 = v ∧
    (∀ n : ℤ, n ≤ -1 → x (n + 1) = A n (x n)) ∧ ∃ C : ℝ, ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ C}
  add_mem' := by
    rintro u v ⟨xu, hxu0, hxustep, Cu, hCu⟩ ⟨xv, hxv0, hxvstep, Cv, hCv⟩
    refine ⟨fun n ↦ xu n + xv n, by simp [hxu0, hxv0], fun n hn ↦ ?_, Cu + Cv, fun n hn ↦ ?_⟩
    · simp only [hxustep n hn, hxvstep n hn, map_add]
    · exact (norm_add_le _ _).trans (add_le_add (hCu n hn) (hCv n hn))
  zero_mem' := ⟨fun _ ↦ 0, rfl, fun _ _ ↦ by simp, 0, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c v ⟨x, hx0, hxstep, C, hC⟩
    refine ⟨fun n ↦ c • x n, by simp [hx0], fun n hn ↦ by simp [hxstep n hn], ‖c‖ * C,
      fun n hn ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg c)⟩

@[simp, grind =]
lemma mem_discreteUnstableSubspace_iff {A : ℤ → E →L[ℝ] E} {v : E} :
    v ∈ discreteUnstableSubspace A ↔ ∃ x : ℤ → E, x 0 = v ∧
      (∀ n : ℤ, n ≤ -1 → x (n + 1) = A n (x n)) ∧ ∃ C : ℝ, ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ C :=
  Iff.rfl

private def inhomogFwdAux (A : ℤ → E →L[ℝ] E) (w : ℤ → E) (m : ℕ) : ℕ → E
  | 0 => 0
  | k + 1 => A (-(m : ℤ) + k) (inhomogFwdAux A w m k) + w (-(m : ℤ) + k)

/-- Under `IsDiscreteHyersUlamStableWith A L`, for any `m : ℕ` and sequence `w : ℤ → E` bounded by
`M ≥ 0` on `{n | -(m : ℤ) ≤ n}`, there exists `z : ℤ → E` satisfying
`z (n + 1) = A n (z n) + w n` for `n ≥ -m` and `‖z n‖ ≤ L * M` for all `n : ℤ`. -/
theorem exists_inhomogeneous_ge_neg_of_hyersUlam {A : ℤ → E →L[ℝ] E} {L : ℝ}
    (hHU : IsDiscreteHyersUlamStableWith A L) (m : ℕ) {w : ℤ → E} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ n : ℤ, -(m : ℤ) ≤ n → ‖w n‖ ≤ M) :
    ∃ z : ℤ → E, (∀ n : ℤ, -(m : ℤ) ≤ n → z (n + 1) = A n (z n) + w n) ∧
      ∀ n : ℤ, ‖z n‖ ≤ L * M := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · refine ⟨0, fun n hn ↦ ?_, fun _ ↦ by simp⟩
    have hwn0 : w n = 0 := norm_le_zero_iff.mp (hw n hn)
    simp [hwn0]
  · let y : ℤ → E := fun n ↦ if -(m : ℤ) ≤ n then inhomogFwdAux A w m (n + m).toNat else 0
    have hy_le : ∀ n : ℤ, n ≤ -(m : ℤ) → y n = 0 := fun n hn ↦ by
      rcases lt_or_eq_of_le hn with hlt | rfl
      · simp [y, not_le.mpr hlt]
      · simp [y, inhomogFwdAux]
    have hy_step : ∀ n : ℤ, -(m : ℤ) ≤ n → y (n + 1) = A n (y n) + w n := fun n hn ↦ by
      have htoNat : (n + 1 + (m : ℤ)).toNat = (n + (m : ℤ)).toNat + 1 := by omega
      have hadd : -(m : ℤ) + ((n + (m : ℤ)).toNat : ℤ) = n := by omega
      simp only [y, hn, show -(m : ℤ) ≤ n + 1 by omega, ↓reduceIte, htoNat, inhomogFwdAux, hadd]
    have hy_pse : ∀ n : ℤ, ‖y (n + 1) - A n (y n)‖ ≤ M := fun n ↦ by
      by_cases hn : -(m : ℤ) ≤ n
      · rw [hy_step n hn, add_sub_cancel_left]; exact hw n hn
      · rw [hy_le (n + 1) (by omega), hy_le n (by omega), map_zero, sub_self, norm_zero]
        exact hMpos.le
    obtain ⟨x, hx_sol, hx_bd⟩ := hHU.2 M hMpos y hy_pse
    refine ⟨fun n ↦ y n - x n, fun n hn ↦ ?_, fun n ↦ ?_⟩
    · dsimp only; rw [hy_step n hn, hx_sol n, map_sub]; abel
    · dsimp only; rw [norm_sub_rev]; exact hx_bd n

/-- Under `IsDiscreteHyersUlamStableWith A L`, for `m : ℕ` and `w : ℤ → E` bounded above on
`{n // -(m : ℤ) ≤ n}`, there exists `z : ℤ → E` satisfying `z (n + 1) = A n (z n) + w n` for
`n ≥ -m` and `‖z n‖ ≤ L * ⨆ n : {k : ℤ // -(m : ℤ) ≤ k}, ‖w n‖`. -/
theorem exists_inhomogeneous_ge_neg_ciSup_of_hyersUlam {A : ℤ → E →L[ℝ] E} {L : ℝ}
    (hHU : IsDiscreteHyersUlamStableWith A L) (m : ℕ) {w : ℤ → E}
    (hbdd : BddAbove (Set.range fun n : {k : ℤ // -(m : ℤ) ≤ k} ↦ ‖w n‖)) :
    ∃ z : ℤ → E, (∀ n : ℤ, -(m : ℤ) ≤ n → z (n + 1) = A n (z n) + w n) ∧
      ∀ n : ℤ, ‖z n‖ ≤ L * ⨆ k : {k : ℤ // -(m : ℤ) ≤ k}, ‖w k‖ :=
  exists_inhomogeneous_ge_neg_of_hyersUlam hHU m
    ((norm_nonneg (w (-(m : ℤ)))).trans (le_ciSup hbdd ⟨-(m : ℤ), le_rfl⟩))
    (fun n hn ↦ le_ciSup hbdd ⟨n, hn⟩)

/-- In a finite-dimensional real normed space, under `IsDiscreteHyersUlamStableWith A L`, for every
`w : ℤ → E` bounded by `M ≥ 0` on `ℤ`, there exists `z : ℤ → E` satisfying
`z (n + 1) = A n (z n) + w n` and `‖z n‖ ≤ L * M` for all `n : ℤ`. -/
theorem exists_bounded_inhomogeneous_of_hyersUlam [FiniteDimensional ℝ E]
    {A : ℤ → E →L[ℝ] E} {L : ℝ} (hHU : IsDiscreteHyersUlamStableWith A L)
    {w : ℤ → E} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ n : ℤ, ‖w n‖ ≤ M) :
    ∃ z : ℤ → E, (∀ n : ℤ, z (n + 1) = A n (z n) + w n) ∧ ∀ n : ℤ, ‖z n‖ ≤ L * M := by
  choose z_seq hz_step hz_bd using fun m : ℕ ↦
    exists_inhomogeneous_ge_neg_of_hyersUlam hHU m hM (fun n _ ↦ hw n)
  let K : Set (ℤ → E) := {f : ℤ → E | ∀ n : ℤ, f n ∈ Metric.closedBall (0 : E) (L * M)}
  have hK_compact : IsCompact K :=
    isCompact_pi_infinite fun _ ↦ isCompact_closedBall (0 : E) (L * M)
  have hz_mem : ∀ m : ℕ, z_seq m ∈ K := fun m n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz_bd m n
  obtain ⟨z, hzK, hzCluster⟩ :=
    hK_compact.exists_mapClusterPt (f := atTop)
      (Filter.tendsto_principal.mpr (Eventually.of_forall hz_mem))
  refine ⟨z, fun n ↦ ?_, fun n ↦ ?_⟩
  · let F : (ℤ → E) → E := fun f ↦ f (n + 1) - (A n (f n) + w n)
    have hF_cont : Continuous F :=
      (continuous_apply (n + 1)).sub
        (((A n).continuous.comp (continuous_apply n)).add continuous_const)
    have hF_cluster : MapClusterPt (F z) atTop (F ∘ z_seq) :=
      hzCluster.continuousAt_comp hF_cont.continuousAt
    have hF_ev0 : ∀ᶠ m : ℕ in atTop, (F ∘ z_seq) m = 0 :=
      (eventually_ge_atTop (-n).toNat).mono fun m hm ↦ by
        simp only [Function.comp_apply, F, hz_step m n (by omega), sub_self]
    have hF_tend0 : Tendsto (F ∘ z_seq) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hF_ev0.mono fun _ h ↦ h.symm)
    exact sub_eq_zero.mp (eq_of_nhds_neBot (hF_cluster.clusterPt.mono hF_tend0))
  · simpa [Metric.mem_closedBall, dist_zero_right] using hzK n

/-- In a finite-dimensional real normed space, under `IsDiscreteHyersUlamStableWith A L`, for every
bounded sequence `w : ℤ → E`, there exists `z : ℤ → E` satisfying `z (n + 1) = A n (z n) + w n` and
`‖z n‖ ≤ L * ⨆ k : ℤ, ‖w k‖` for all `n : ℤ`. -/
theorem exists_bounded_inhomogeneous_ciSup_of_hyersUlam [FiniteDimensional ℝ E]
    {A : ℤ → E →L[ℝ] E} {L : ℝ} (hHU : IsDiscreteHyersUlamStableWith A L) {w : ℤ → E}
    (hbdd : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    ∃ z : ℤ → E, (∀ n : ℤ, z (n + 1) = A n (z n) + w n) ∧
      ∀ n : ℤ, ‖z n‖ ≤ L * ⨆ k : ℤ, ‖w k‖ :=
  exists_bounded_inhomogeneous_of_hyersUlam hHU
    ((norm_nonneg (w 0)).trans (le_ciSup hbdd 0)) (fun n ↦ le_ciSup hbdd n)

/-- In a finite-dimensional real normed space, if `x_{n+1} = A_n x_n` is Hyers–Ulam stable, then
`discreteStableSubspace A ⊔ discreteUnstableSubspace A = ⊤`. -/
theorem discreteStableSubspace_sup_discreteUnstableSubspace_eq_top [FiniteDimensional ℝ E]
    {A : ℤ → E →L[ℝ] E} (hHU : IsDiscreteHyersUlamStable A) :
    discreteStableSubspace A ⊔ discreteUnstableSubspace A = ⊤ := by
  rcases hHU with ⟨L, hL⟩
  rw [eq_top_iff]
  intro v _
  let w : ℤ → E := fun n ↦ if n = -1 then v else 0
  have hw_bd : ∀ n : ℤ, ‖w n‖ ≤ ‖v‖ := fun n ↦ by
    by_cases hn : n = -1 <;> simp [w, hn]
  obtain ⟨z, hz_step, hz_bd⟩ :=
    exists_bounded_inhomogeneous_of_hyersUlam hL (norm_nonneg v) hw_bd
  have hz0_sub : z 0 - A (-1) (z (-1)) = v := by
    have h1 := hz_step (-1)
    simp only [show (-1 : ℤ) + 1 = 0 by omega, w, ↓reduceIte] at h1
    rw [h1, add_sub_cancel_left]
  have hz_hom : ∀ n : ℤ, n ≠ -1 → z (n + 1) = A n (z n) := fun n hn ↦ by
    simpa [w, hn] using hz_step n
  have hz0_S : z 0 ∈ discreteStableSubspace A := ⟨L * ‖v‖, fun n hn ↦ by
    rw [← discreteCocycle_apply_eq_of_step (fun k hk1 _ ↦ hz_hom k (by omega)) hn]
    exact hz_bd n⟩
  have hAz_U : A (-1) (z (-1)) ∈ discreteUnstableSubspace A := by
    let x : ℤ → E := fun n ↦ if n < 0 then z n else A (-1) (z (-1))
    refine ⟨x, by simp [x], fun n hn ↦ ?_, max (L * ‖v‖) ‖A (-1) (z (-1))‖, fun n _ ↦ ?_⟩
    · by_cases hn1 : n = -1
      · subst hn1; simp [x]
      · simp only [x, show n < 0 by omega, show n + 1 < 0 by omega, ↓reduceIte, hz_hom n hn1]
    · by_cases hn_lt : n < 0
      · simp only [x, hn_lt, ↓reduceIte]; exact (hz_bd n).trans (le_max_left _ _)
      · simp only [x, hn_lt, ↓reduceIte]; exact le_max_right _ _
  rw [show v = z 0 + -(A (-1) (z (-1))) by rw [← hz0_sub, sub_eq_add_neg]]
  exact Submodule.add_mem_sup hz0_S (Submodule.neg_mem _ hAz_U)

end SubspacesAndLemmas

/-! ### 5. Example 1: Hyers–Ulam stability without backward zero-uniqueness or trichotomy -/

section Example1

/-- Scalar operator sequence `A_n = 0` for `n ≥ -1` and `A_n = 2 • id` for `n < -1` on `ℝ`,
separating Hyers–Ulam stability from exponential trichotomy when backward bounded zero-uniqueness
fails. -/
def example1Op (n : ℤ) : ℝ →L[ℝ] ℝ :=
  if -1 ≤ n then 0 else (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

lemma example1Op_def (n : ℤ) :
    example1Op n = if -1 ≤ n then 0 else (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
lemma example1Op_of_ge_neg_one {n : ℤ} (hn : -1 ≤ n) : example1Op n = 0 := by
  simp [example1Op, hn]

@[simp, grind =]
lemma example1Op_of_lt_neg_one {n : ℤ} (hn : n < -1) :
    example1Op n = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  simp [example1Op, not_le.mpr hn]

/-- Pointwise formula for the right-inverse operator `Γ` associated to `example1Op`. -/
noncomputable def example1GammaFun (w : ℤ → ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then w (n - 1)
  else if n = -1 then 0
  else - ∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat, (1 / 2 : ℝ) ^ i * w (n + (i : ℤ) - 1)

private lemma sum_half_pow_Icc_eq (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ i = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
    ring

private lemma sum_half_pow_Icc_le_one (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ i ≤ 1 := by
  rw [sum_half_pow_Icc_eq]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

lemma norm_example1GammaFun_le {w : ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ n : ℤ, ‖w n‖ ≤ M) (n : ℤ) :
    ‖example1GammaFun w n‖ ≤ M := by
  unfold example1GammaFun
  split_ifs
  · exact hw (n - 1)
  · simpa using hM
  · rw [norm_neg]
    calc ‖∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat, (1 / 2 : ℝ) ^ i * w (n + (i : ℤ) - 1)‖
        ≤ ∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat,
            ‖(1 / 2 : ℝ) ^ i * w (n + (i : ℤ) - 1)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat,
            (1 / 2 : ℝ) ^ i * ‖w (n + (i : ℤ) - 1)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat, (1 / 2 : ℝ) ^ i * M :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw _) (by positivity)
      _ = (∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat, (1 / 2 : ℝ) ^ i) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (sum_half_pow_Icc_le_one _) hM
      _ = M := one_mul M

/-- Bounded linear right-inverse operator `Γ : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)` for `example1Op`. -/
noncomputable def example1Gamma : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (example1GammaFun w) ‖w‖ (norm_example1GammaFun_le (norm_nonneg w) w.norm_coe_le_norm)
      map_add' := fun u v ↦ by
        ext n
        change example1GammaFun (u + v) n = example1GammaFun u n + example1GammaFun v n
        unfold example1GammaFun
        split_ifs
        · simp
        · simp
        · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c u ↦ by
        ext n
        change example1GammaFun (c • u) n = c * example1GammaFun u n
        unfold example1GammaFun
        split_ifs
        · simp
        · simp
        · simp only [Pi.smul_apply, smul_eq_mul]
          have hsum : ∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat,
              (1 / 2 : ℝ) ^ i * (c * u (n + (i : ℤ) - 1)) =
              c * ∑ i ∈ Finset.Icc 1 (-(n + 1)).toNat,
                (1 / 2 : ℝ) ^ i * u (n + (i : ℤ) - 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum]; ring }
    1
    (fun w ↦ by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
        continuous_of_discreteTopology (norm_nonneg w)
        (norm_example1GammaFun_le (norm_nonneg w) w.norm_coe_le_norm))

@[simp, grind =]
lemma example1Gamma_apply (w : ℤ →ᵇ ℝ) (n : ℤ) :
    example1Gamma w n = example1GammaFun w n := rfl

/-- Norm bound `‖example1Gamma w‖ ≤ ‖w‖`. -/
theorem norm_example1Gamma_le (w : ℤ →ᵇ ℝ) : ‖example1Gamma w‖ ≤ ‖w‖ := by
  simpa using ContinuousLinearMap.le_of_opNorm_le example1Gamma
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) w

/-- Inhomogeneous step identity
`example1Gamma w (n + 1) = example1Op n (example1Gamma w n) + w n`. -/
theorem example1Gamma_step (w : ℤ →ᵇ ℝ) (n : ℤ) :
    example1Gamma w (n + 1) = example1Op n (example1Gamma w n) + w n := by
  simp only [example1Gamma_apply]
  by_cases hn1 : -1 ≤ n
  · rw [example1Op_of_ge_neg_one hn1, zero_apply, zero_add]
    simp [example1GammaFun, show 0 ≤ n + 1 by omega]
  · have hn_lt : n < -1 := not_le.mp hn1
    rw [example1Op_of_lt_neg_one hn_lt]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    by_cases hn2 : n = -2
    · subst hn2
      have hgamma1 : example1GammaFun w ((-2 : ℤ) + 1) = 0 := by simp [example1GammaFun]
      have hgamma2 : example1GammaFun w (-2) = - ((1 / 2 : ℝ) ^ 1 * w (-2)) := by
        simp [example1GammaFun]
      rw [hgamma1, hgamma2]; ring
    · let k : ℕ := (-(n + 2)).toNat
      have hN1 : (-(n + 1 + 1)).toNat = k := by omega
      have hN0 : (-(n + 1)).toNat = k + 1 := by omega
      have hgamma_n1 : example1GammaFun w (n + 1) =
          - ∑ i ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ i * w (n + 1 + (i : ℤ) - 1) := by
        simp only [example1GammaFun, show ¬ (0 ≤ n + 1) by omega, ↓reduceIte,
          show n + 1 ≠ -1 by omega, hN1]
      have hgamma_n : example1GammaFun w n =
          - ∑ i ∈ Finset.Icc 1 (k + 1), (1 / 2 : ℝ) ^ i * w (n + (i : ℤ) - 1) := by
        simp only [example1GammaFun, show ¬ (0 ≤ n) by omega, ↓reduceIte,
          show n ≠ -1 by omega, hN0]
      rw [hgamma_n1, hgamma_n]
      have hIcc1 : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmap : Finset.Icc 2 (k + 1) = (Finset.Icc 1 k).image (fun j ↦ j + 1) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨_, ⟨_, _⟩, _⟩ ↦ by omega⟩
      have hsplit : ∑ i ∈ Finset.Icc 1 (k + 1), (1 / 2 : ℝ) ^ i * w (n + (i : ℤ) - 1) =
          (1 / 2 : ℝ) * w n +
            ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ (j + 1) * w (n + 1 + (j : ℤ) - 1) := by
        rw [hIcc1, Finset.sum_insert (by simp), hmap, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show n + ((j + 1 : ℕ) : ℤ) - 1 = n + 1 + (j : ℤ) - 1 by push_cast; ring]
      have hmul2 : 2 * ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ (j + 1) * w (n + 1 + (j : ℤ) - 1) =
          ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ j * w (n + 1 + (j : ℤ) - 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
      rw [hsplit]; linarith

/-- The equation `x_{n+1} = example1Op n x_n` is Hyers–Ulam stable with constant `1`. -/
theorem isDiscreteHyersUlamStableWith_example1Op :
    IsDiscreteHyersUlamStableWith example1Op 1 := by
  refine ⟨zero_lt_one, fun δ hδ y hy ↦ ?_⟩
  let w : ℤ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ y (n + 1) - example1Op n (y n)) δ hy
  have hw_norm : ‖w‖ ≤ δ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hδ.le hy
  refine ⟨fun n ↦ y n - example1Gamma w n, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hstep := example1Gamma_step w n
    change y (n + 1) - example1Gamma w (n + 1) = example1Op n (y n - example1Gamma w n)
    rw [hstep, map_sub]
    change y (n + 1) - (example1Op n (example1Gamma w n) + (y (n + 1) - example1Op n (y n))) = _
    ring
  · rw [one_mul, show (y n - example1Gamma w n) - y n = -(example1Gamma w n) by ring, norm_neg]
    exact ((example1Gamma w).norm_coe_le_norm n).trans ((norm_example1Gamma_le w).trans hw_norm)

/-- The equation `x_{n+1} = example1Op n x_n` is Hyers–Ulam stable. -/
theorem isDiscreteHyersUlamStable_example1Op :
    IsDiscreteHyersUlamStable example1Op :=
  ⟨1, isDiscreteHyersUlamStableWith_example1Op⟩

/-- `example1Op` fails the backward bounded zero-uniqueness property
`HasUniqueBackwardBoundedZero`. -/
theorem not_hasUniqueBackwardBoundedZero_example1Op :
    ¬ HasUniqueBackwardBoundedZero example1Op := by
  intro huniq
  let x : ℤ → ℝ := fun n ↦ if 0 ≤ n then 0 else (2 : ℝ) ^ (n + 1)
  have hxstep : ∀ n : ℤ, n ≤ -1 → x (n + 1) = example1Op n (x n) := fun n hn ↦ by
    by_cases hn1 : n = -1
    · subst hn1; simp [x, example1Op]
    · simp only [x, show ¬ (0 ≤ n) by omega, show ¬ (0 ≤ n + 1) by omega, ↓reduceIte,
        example1Op_of_lt_neg_one (show n < -1 by omega), smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [zpow_add_one₀ (by norm_num)]; ring
  have hxbd : ∃ C : ℝ, ∀ n : ℤ, n ≤ 0 → ‖x n‖ ≤ C := ⟨1, fun n hn ↦ by
    by_cases hn0 : 0 ≤ n
    · simp [x, hn0]
    · simp only [x, hn0, ↓reduceIte]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := zpow_nonneg (by norm_num) (n + 1)
      rw [Real.norm_of_nonneg hpos]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)⟩
  have hx_neg1 : x (-1) = 0 := huniq x (by simp [x]) hxstep hxbd (-1) (by omega)
  have hx_neg1_eq : x (-1) = 1 := by simp [x]
  linarith

private lemma idempotent_clm_real_eq_zero_or_id {P : ℝ →L[ℝ] ℝ} (hP : IsIdempotentElem P) :
    P = 0 ∨ P = ContinuousLinearMap.id ℝ ℝ := by
  have h1 : P (P 1 • (1 : ℝ)) = P 1 := by simpa using isIdempotentElem_clm_apply hP 1
  rw [map_smul, smul_eq_mul] at h1
  rcases mul_eq_zero.mp (show P 1 * (P 1 - 1) = 0 by linarith) with h0 | h1'
  · left; refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [show x = x • (1 : ℝ) by simp, map_smul, h0, smul_zero, zero_apply]
  · right; refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [show x = x • (1 : ℝ) by simp, map_smul, sub_eq_zero.mp h1', smul_eq_mul, mul_one,
      ContinuousLinearMap.id_apply]

private lemma discreteCocycle_example1Op_neg_one (d : ℕ) :
    discreteCocycle example1Op (-1) (-1 - (d : ℤ)) =
      ((2 : ℝ) ^ d) • ContinuousLinearMap.id ℝ ℝ := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : discreteCocycle example1Op (-1) (-1 - ((k + 1 : ℕ) : ℤ)) =
        (discreteCocycle example1Op (-1) (-1 - (k : ℤ))).comp
          (example1Op (-1 - ((k + 1 : ℕ) : ℤ))) := by
      rw [← show -1 - ((k + 1 : ℕ) : ℤ) + 1 = -1 - (k : ℤ) by push_cast; ring]
      exact (discreteCocycle_succ_right example1Op (by omega)).symm
    rw [hstep, ih, example1Op_of_lt_neg_one (by omega)]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, pow_succ]
    ring

/-- The equation `x_{n+1} = example1Op n x_n` does not admit an exponential dichotomy on
`ℤ⁻ = Iic 0`. -/
theorem not_admitsDiscreteExpDichotomyOn_Iic_example1Op :
    ¬ AdmitsDiscreteExpDichotomyOn (Set.Iic 0) example1Op := by
  rintro ⟨P, D, lam, hD, hlam, hidem, hstep, hfwd, _hbwd⟩
  have hid_ne_zero : ContinuousLinearMap.id ℝ ℝ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using DFunLike.congr_fun h (1 : ℝ))
  have hstep_same : ∀ n : ℤ, n ≤ -1 → (P n = 0 ↔ P (n + 1) = 0) := by
    intro n hn
    have hn_mem : n ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr (by omega)
    have hn1_mem : n + 1 ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr (by omega)
    rcases (hstep n hn_mem hn1_mem).2 with ⟨e, _he⟩
    rcases idempotent_clm_real_eq_zero_or_id (hidem n hn_mem) with hPn0 | hPn1 <;>
      rcases idempotent_clm_real_eq_zero_or_id (hidem (n + 1) hn1_mem) with hPn1_0 | hPn1_1
    · simp [hPn0, hPn1_0]
    · exfalso; rw [hPn0, hPn1_1] at e
      have h1 : (1 : ℝ) ∈ LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) := by simp
      have he0 : ((e ⟨1, h1⟩ : _) : ℝ) = 0 := (e ⟨1, h1⟩).2
      have hsub : (⟨1, h1⟩ : LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ)) = 0 :=
        e.injective (Subtype.ext (by rw [he0, map_zero]; rfl))
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val hsub)
    · exfalso; rw [hPn1, hPn1_0] at e
      have h1 : (1 : ℝ) ∈ LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) := by simp
      have he0 : ((e.symm ⟨1, h1⟩ : _) : ℝ) = 0 := (e.symm ⟨1, h1⟩).2
      have hsub : (⟨1, h1⟩ : LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ)) = 0 :=
        e.symm.injective (Subtype.ext (by rw [he0, map_zero]; rfl))
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val hsub)
    · simp [hPn1, hPn1_1, hid_ne_zero]
  have h0_mem : (0 : ℤ) ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr le_rfl
  have hneg1_mem : (-1 : ℤ) ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr (by omega)
  rcases idempotent_clm_real_eq_zero_or_id (hidem 0 h0_mem) with hP0 | hP0
  · have hP_neg1 : P (-1) = 0 := (hstep_same (-1) le_rfl).mpr (by simpa using hP0)
    rcases (hstep (-1) hneg1_mem h0_mem).2 with ⟨e, he⟩
    have h1 : (1 : ℝ) ∈ LinearMap.ker (P (-1) : ℝ →ₗ[ℝ] ℝ) := by simp [hP_neg1]
    have he1 : ((e ⟨1, h1⟩ : _) : ℝ) = 0 := by simpa using he ⟨1, h1⟩
    have hsub : (⟨1, h1⟩ : LinearMap.ker (P (-1) : ℝ →ₗ[ℝ] ℝ)) = 0 :=
      e.injective (Subtype.ext (by rw [he1, map_zero]; rfl))
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val hsub)
  · have hP_id : ∀ d : ℕ, P (-1 - (d : ℤ)) = ContinuousLinearMap.id ℝ ℝ := fun d ↦ by
      induction d with
      | zero =>
        rcases idempotent_clm_real_eq_zero_or_id (hidem (-1) hneg1_mem) with h0' | hid'
        · exact False.elim (hid_ne_zero (hP0 ▸ by simpa using (hstep_same (-1) le_rfl).mp h0'))
        · simpa using hid'
      | succ k ih =>
        have hk_mem : (-1 - ((k + 1 : ℕ) : ℤ)) ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr (by omega)
        rcases idempotent_clm_real_eq_zero_or_id (hidem _ hk_mem) with h0' | hid'
        · have hk0 : P (-1 - (k : ℤ)) = 0 := by
            rw [← show -1 - ((k + 1 : ℕ) : ℤ) + 1 = -1 - (k : ℤ) by push_cast; ring]
            exact (hstep_same (-1 - ((k + 1 : ℕ) : ℤ)) (by omega)).mp h0'
          exact False.elim (hid_ne_zero (ih ▸ hk0))
        · exact hid'
    have hbound : ∀ d : ℕ, (2 : ℝ) ^ d ≤ D := fun d ↦ by
      have hd_mem : (-1 - (d : ℤ)) ∈ Set.Iic (0 : ℤ) := Set.mem_Iic.mpr (by omega)
      have hbd := hfwd (-1) hneg1_mem (-1 - (d : ℤ)) hd_mem (by omega)
      rw [hP_id d, ContinuousLinearMap.comp_id, discreteCocycle_example1Op_neg_one d,
        norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_of_nonneg (pow_nonneg (by norm_num) d)] at hbd
      have hd0 : (0 : ℝ) ≤ (((-1 : ℤ) - (-1 - (d : ℤ)) : ℤ) : ℝ) := Int.cast_nonneg (by omega)
      have hexp : Real.exp (-lam * (((-1 : ℤ) - (-1 - (d : ℤ)) : ℤ) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      exact hbd.trans ((mul_le_mul_of_nonneg_left hexp hD.le).trans_eq (mul_one D))
    obtain ⟨d, hd⟩ := (tendsto_atTop_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) (D + 1)
    linarith [hbound d, hd d le_rfl]

/-- The equation `x_{n+1} = example1Op n x_n` does not admit an exponential trichotomy. -/
theorem not_admitsDiscreteExpTrichotomy_example1Op :
    ¬ AdmitsDiscreteExpTrichotomy example1Op := by
  rintro ⟨_P_pos, P_neg, _hpos, hneg, _⟩
  exact not_admitsDiscreteExpDichotomyOn_Iic_example1Op ⟨P_neg, hneg⟩

end Example1

end Papers.arxiv_2401_04516
