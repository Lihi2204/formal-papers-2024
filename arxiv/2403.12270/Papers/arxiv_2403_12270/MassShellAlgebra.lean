module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.CartanMassShellForms
public import Papers.arxiv_2403_12270.HyperbolicLaplacianIBP
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

import Mathlib.Data.Nat.Choose.Basic

/-!
# Mass-Shell Exterior Algebra, Tautological & Symplectic Forms (`U^m M`)

This module develops the exterior algebra helpers (`interiorAlternating`, `wedgeOne`, `wedgeTwo`,
`interleavePair`, `blockPair`), mass-shell geometry (`oneParticlePhaseSpace_iff_exists_massShell`,
`IsMassShellTangent`), Lemma 10 fiber volume form (`massShellFiberVolumeForm`), and the
tautological, symplectic, Sasaki, and Cartan forms (`tautologicalOneForm`,
`canonicalSymplecticTwoForm`, `symplecticPowForm`, `sasakiVolumeForm`, `massShellVolumeForm`,
`massShellCartanForm`) for Section 3.1 of Basquens, Lasanta, Mompó, Varo, and Villaseñor
(`arXiv:2403.12270v2`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix

namespace Papers.arxiv_2403_12270

section ExteriorAlgebraHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Interior product `X ⌟ η` of a vector `X ∈ V` with an alternating `(m + 1)`-form `η`. -/
@[expose] def interiorAlternating {m : ℕ}
    (X : V) (η : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) : V [⋀^Fin m]→ₗ[ℝ] ℝ :=
  η.curryLeft X

@[simp]
theorem interiorAlternating_apply {m : ℕ}
    (X : V) (η : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (w : Fin m → V) :
    interiorAlternating X η w = η (Matrix.vecCons X w) :=
  rfl

@[simp]
theorem interiorAlternating_zero_left {m : ℕ} (η : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    interiorAlternating (0 : V) η = 0 :=
  map_zero η.curryLeft

theorem interiorAlternating_add_left {m : ℕ}
    (X Y : V) (η : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    interiorAlternating (X + Y) η = interiorAlternating X η + interiorAlternating Y η :=
  η.curryLeft.map_add X Y

theorem interiorAlternating_smul_left {m : ℕ}
    (r : ℝ) (X : V) (η : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    interiorAlternating (r • X) η = r • interiorAlternating X η :=
  η.curryLeft.map_smul r X

@[simp]
theorem interiorAlternating_zero_right {m : ℕ} (X : V) :
    interiorAlternating X (0 : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) = 0 :=
  rfl

theorem interiorAlternating_add_right {m : ℕ}
    (X : V) (η₁ η₂ : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    interiorAlternating X (η₁ + η₂) = interiorAlternating X η₁ + interiorAlternating X η₂ :=
  rfl

theorem interiorAlternating_smul_right {m : ℕ}
    (X : V) (r : ℝ) (η : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    interiorAlternating X (r • η) = r • interiorAlternating X η :=
  rfl

@[simp]
theorem interiorAlternating_same {m : ℕ}
    (X : V) (η : V [⋀^Fin (m + 2)]→ₗ[ℝ] ℝ) :
    interiorAlternating X (interiorAlternating X η) = 0 :=
  η.curryLeft_same X

private def wedgeOneKernel {m : ℕ}
    (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V [⋀^Fin m]→ₗ[ℝ] ℝ where
  toFun x := α (fun _ ↦ x) • β
  map_add' x y := by
    have hvec : (fun _ : Fin 1 ↦ x + y) = Function.update (fun _ : Fin 1 ↦ x) 0 (x + y) := by
      ext i; fin_cases i; rfl
    have hx : Function.update (fun _ : Fin 1 ↦ x) 0 x = fun _ : Fin 1 ↦ x := by
      ext i; fin_cases i; rfl
    have hy : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ : Fin 1 ↦ y := by
      ext i; fin_cases i; rfl
    rw [hvec, α.map_update_add, hx, hy, add_smul]
  map_smul' r x := by
    have hvec : (fun _ : Fin 1 ↦ r • x) = Function.update (fun _ : Fin 1 ↦ x) 0 (r • x) := by
      ext i; fin_cases i; rfl
    have hx : Function.update (fun _ : Fin 1 ↦ x) 0 x = fun _ : Fin 1 ↦ x := by
      ext i; fin_cases i; rfl
    rw [hvec, α.map_update_smul, hx, smul_eq_mul, RingHom.id_apply, mul_smul]

/-- Exterior product `α ∧ β` of a 1-form `α` with an `m`-form `β`:
`(α ∧ β)(w_0, ..., w_m) = ∑_{i=0}^m (-1)^i α(w_i) β(w_0, ..., \hat{w}_i, ..., w_m)`. -/
def wedgeOne {m : ℕ}
    (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ :=
  AlternatingMap.alternatizeUncurryFin (wedgeOneKernel α β)

@[simp]
theorem wedgeOne_apply {m : ℕ}
    (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) (w : Fin (m + 1) → V) :
    wedgeOne α β w =
      ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * α (fun _ ↦ w i) * β (Fin.removeNth i w) := by
  simp [wedgeOne, AlternatingMap.alternatizeUncurryFin_apply, wedgeOneKernel, mul_assoc]

@[simp]
theorem wedgeOne_zero_left {m : ℕ} (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeOne (0 : V [⋀^Fin 1]→ₗ[ℝ] ℝ) β = 0 := by
  ext w; simp

theorem wedgeOne_add_left {m : ℕ}
    (α₁ α₂ : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeOne (α₁ + α₂) β = wedgeOne α₁ β + wedgeOne α₂ β := by
  ext w
  simp only [wedgeOne_apply, add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem wedgeOne_smul_left {m : ℕ}
    (r : ℝ) (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeOne (r • α) β = r • wedgeOne α β := by
  ext w
  simp only [wedgeOne_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem wedgeOne_zero_right {m : ℕ} (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) :
    wedgeOne α (0 : V [⋀^Fin m]→ₗ[ℝ] ℝ) = 0 := by
  ext w; simp

theorem wedgeOne_add_right {m : ℕ}
    (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β₁ β₂ : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeOne α (β₁ + β₂) = wedgeOne α β₁ + wedgeOne α β₂ := by
  ext w
  simp only [wedgeOne_apply, add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem wedgeOne_smul_right {m : ℕ}
    (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (r : ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeOne α (r • β) = r • wedgeOne α β := by
  ext w
  simp only [wedgeOne_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem wedgeOne_constOfIsEmpty_one (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) :
    wedgeOne α (AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1) = α := by
  ext w
  rw [wedgeOne_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, AlternatingMap.constOfIsEmpty_apply,
    Function.const_apply, mul_one]
  congr 1; ext i; fin_cases i; rfl

/-- Interior-product graded Leibniz rule for a 1-form `α` and an `(m + 1)`-form `β`:
`X ⌟ (α ∧ β) = α(X) • β - α ∧ (X ⌟ β)`. -/
theorem interiorAlternating_wedgeOne {m : ℕ}
    (X : V) (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    interiorAlternating X (wedgeOne α β) =
      α (fun _ ↦ X) • β - wedgeOne α (interiorAlternating X β) := by
  ext w
  rw [interiorAlternating_apply, wedgeOne_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, Fin.removeNth_zero,
    sub_apply, smul_apply, smul_eq_mul, wedgeOne_apply, Fin.val_succ, Matrix.cons_val_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrem : Fin.removeNth k.succ (Matrix.vecCons X w) =
      Matrix.vecCons X (Fin.removeNth k w) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro r
      simp only [Matrix.cons_val_succ, Fin.removeNth, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs
      · rw [Fin.castSucc_succ]; rfl
      · rfl
  rw [hrem, interiorAlternating_apply, pow_succ]; ring

private theorem wedgeOne_sub_right {m : ℕ}
    (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β₁ β₂ : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeOne α (β₁ - β₂) = wedgeOne α β₁ - wedgeOne α β₂ := by
  rw [sub_eq_add_neg, wedgeOne_add_right, ← neg_one_smul ℝ β₂, wedgeOne_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

private theorem wedgeOne_wedgeOne_anticomm {m : ℕ}
    (α₁ α₂ : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeOne α₁ (wedgeOne α₂ β) = -wedgeOne α₂ (wedgeOne α₁ β) := by
  induction m with
  | zero =>
    ext w
    rw [wedgeOne_apply, neg_apply, wedgeOne_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [wedgeOne_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    have h00 : Fin.removeNth (0 : Fin 2) w 0 = w 1 := rfl
    have h10 : Fin.removeNth (1 : Fin 2) w 0 = w 0 := rfl
    have hrem_eq : Fin.removeNth (0 : Fin 1) (Fin.removeNth (0 : Fin 2) w) =
        Fin.removeNth (0 : Fin 1) (Fin.removeNth (1 : Fin 2) w) := by
      ext j; exact Fin.elim0 j
    simp only [Fin.val_zero, pow_zero, one_mul, h00, h10, hrem_eq]; ring
  | succ m ih =>
    ext w
    let u : Fin (m + 2) → V := fun i ↦ w i.succ
    have hw : w = Matrix.vecCons (w 0) u := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp [u]
    rw [hw]
    change interiorAlternating (w 0) (wedgeOne α₁ (wedgeOne α₂ β)) u =
      -interiorAlternating (w 0) (wedgeOne α₂ (wedgeOne α₁ β)) u
    rw [interiorAlternating_wedgeOne, interiorAlternating_wedgeOne,
      interiorAlternating_wedgeOne, interiorAlternating_wedgeOne,
      wedgeOne_sub_right, wedgeOne_smul_right, wedgeOne_sub_right, wedgeOne_smul_right, ih]
    simp only [sub_apply, smul_apply, neg_apply, smul_eq_mul]; ring

private theorem curryLeft_add_apply {m : ℕ}
    (η₁ η₂ : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (x : V) :
    (η₁ + η₂).curryLeft x = η₁.curryLeft x + η₂.curryLeft x := by
  ext v; rfl

private theorem curryLeft_smul_apply {m : ℕ}
    (r : ℝ) (η : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (x : V) :
    (r • η).curryLeft x = r • η.curryLeft x := by
  ext v; rfl

private def wedgeTwoKernel {m : ℕ}
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ where
  toFun x := wedgeOne (Ω.curryLeft x) β
  map_add' x y := by rw [map_add, wedgeOne_add_left]
  map_smul' r x := by rw [map_smul, wedgeOne_smul_left, RingHom.id_apply]

/-- Exterior product `Ω ∧ β` of a 2-form `Ω` with an `m`-form `β`:
`(Ω ∧ β)(w) = (1 / 2) ∑_{i=0}^{m+1} (-1)^i ((w_i ⌟ Ω) ∧ β)(w_0, ..., \hat{w}_i, ..., w_{m+1})`. -/
def wedgeTwo {m : ℕ}
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    V [⋀^Fin (m + 2)]→ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • AlternatingMap.alternatizeUncurryFin (wedgeTwoKernel Ω β)

theorem wedgeTwo_apply {m : ℕ}
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) (w : Fin (m + 2) → V) :
    wedgeTwo Ω β w =
      (1 / 2 : ℝ) * ∑ i : Fin (m + 2),
        (-1 : ℝ) ^ (i : ℕ) * wedgeOne (Ω.curryLeft (w i)) β (Fin.removeNth i w) := by
  simp [wedgeTwo, AlternatingMap.alternatizeUncurryFin_apply, wedgeTwoKernel]

@[simp]
theorem wedgeTwo_zero_left {m : ℕ} (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeTwo (0 : V [⋀^Fin 2]→ₗ[ℝ] ℝ) β = 0 := by
  ext w; simp [wedgeTwo_apply]

theorem wedgeTwo_add_left {m : ℕ}
    (Ω₁ Ω₂ : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeTwo (Ω₁ + Ω₂) β = wedgeTwo Ω₁ β + wedgeTwo Ω₂ β := by
  ext w
  simp only [wedgeTwo_apply, curryLeft_add_apply, wedgeOne_add_left,
    add_apply, mul_add, Finset.sum_add_distrib]

theorem wedgeTwo_smul_left {m : ℕ}
    (r : ℝ) (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeTwo (r • Ω) β = r • wedgeTwo Ω β := by
  ext w
  simp only [wedgeTwo_apply, curryLeft_smul_apply, wedgeOne_smul_left,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem wedgeTwo_zero_right {m : ℕ} (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    wedgeTwo Ω (0 : V [⋀^Fin m]→ₗ[ℝ] ℝ) = 0 := by
  ext w; simp [wedgeTwo_apply]

theorem wedgeTwo_add_right {m : ℕ}
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β₁ β₂ : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeTwo Ω (β₁ + β₂) = wedgeTwo Ω β₁ + wedgeTwo Ω β₂ := by
  ext w
  simp only [wedgeTwo_apply, wedgeOne_add_right, add_apply, mul_add, Finset.sum_add_distrib]

theorem wedgeTwo_smul_right {m : ℕ}
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (r : ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeTwo Ω (r • β) = r • wedgeTwo Ω β := by
  ext w
  simp only [wedgeTwo_apply, wedgeOne_smul_right, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem wedgeTwo_sub_right {m : ℕ}
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β₁ β₂ : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeTwo Ω (β₁ - β₂) = wedgeTwo Ω β₁ - wedgeTwo Ω β₂ := by
  rw [sub_eq_add_neg, wedgeTwo_add_right, ← neg_one_smul ℝ β₂, wedgeTwo_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

@[simp]
theorem wedgeTwo_constOfIsEmpty_one (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    wedgeTwo Ω (AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1) = Ω := by
  ext w
  rw [wedgeTwo_apply, Fin.sum_univ_two]
  simp only [wedgeOne_constOfIsEmpty_one, AlternatingMap.curryLeft_apply_apply,
    Fin.val_zero, Fin.val_one]
  have hw0 : Matrix.vecCons (w 0) (Fin.removeNth (0 : Fin 2) w) = w := by
    ext j; fin_cases j <;> rfl
  have hw1 : Matrix.vecCons (w 1) (Fin.removeNth (1 : Fin 2) w) = w ∘ Equiv.swap 0 1 := by
    ext j; fin_cases j <;> rfl
  rw [hw0, hw1, Ω.map_perm]
  simp only [Equiv.Perm.sign_swap (zero_ne_one : (0 : Fin 2) ≠ 1), Units.smul_def,
    Units.val_neg, Units.val_one, neg_smul, one_smul]
  ring

private theorem alternating_two_swap (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (a b : V) :
    Ω (Matrix.vecCons b (fun _ : Fin 1 ↦ a)) = -Ω (Matrix.vecCons a (fun _ : Fin 1 ↦ b)) := by
  have hperm : Matrix.vecCons b (fun _ : Fin 1 ↦ a) =
      (Matrix.vecCons a (fun _ : Fin 1 ↦ b)) ∘ Equiv.swap 0 1 := by
    ext j; fin_cases j <;> rfl
  rw [hperm, Ω.map_perm]
  simp

/-- Interior-product graded Leibniz rule for a 2-form `Ω` and an `(m + 1)`-form `β`:
`X ⌟ (Ω ∧ β) = (X ⌟ Ω) ∧ β + Ω ∧ (X ⌟ β)`. -/
theorem interiorAlternating_wedgeTwo {m : ℕ}
    (X : V) (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (β : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    interiorAlternating X (wedgeTwo Ω β) =
      wedgeOne (interiorAlternating X Ω) β + wedgeTwo Ω (interiorAlternating X β) := by
  ext w
  rw [interiorAlternating_apply, wedgeTwo_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero, add_apply, Fin.val_succ,
    wedgeTwo_apply]
  have hcons0 : Matrix.vecCons X w 0 = X := rfl
  have htail : Fin.tail (Matrix.vecCons X w) = w := rfl
  rw [hcons0, htail]
  have hstep : ∀ k : Fin (m + 2),
      (-1 : ℝ) ^ (k.val + 1) *
        wedgeOne (Ω.curryLeft (Matrix.vecCons X w k.succ)) β
          (Fin.removeNth k.succ (Matrix.vecCons X w)) =
      (-1 : ℝ) ^ k.val * (Ω.curryLeft X (fun _ ↦ w k)) * β (Fin.removeNth k w) +
        (-1 : ℝ) ^ k.val *
          wedgeOne (Ω.curryLeft (w k)) (interiorAlternating X β) (Fin.removeNth k w) := by
    intro k
    have hconsk : Matrix.vecCons X w k.succ = w k := rfl
    have hrem : Fin.removeNth k.succ (Matrix.vecCons X w) =
        Matrix.vecCons X (Fin.removeNth k w) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro r
        simp only [Matrix.cons_val_succ, Fin.removeNth, Fin.succAbove, Fin.lt_def,
          Fin.val_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right]
        split_ifs
        · rw [Fin.castSucc_succ]; rfl
        · rfl
    have hinner := congrFun (congrArg DFunLike.coe
      (interiorAlternating_wedgeOne X (Ω.curryLeft (w k)) β)) (Fin.removeNth k w)
    simp only [interiorAlternating_apply, sub_apply, smul_apply, smul_eq_mul,
      AlternatingMap.curryLeft_apply_apply] at hinner
    have hcurry : (Ω.curryLeft X) (fun _ ↦ w k) = Ω (Matrix.vecCons X fun _ ↦ w k) := rfl
    rw [hconsk, hrem, hinner, hcurry, alternating_two_swap Ω X (w k), pow_succ]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hstep k, Finset.sum_add_distrib]
  have hfirst :
      (∑ k : Fin (m + 2),
        (-1 : ℝ) ^ k.val * (Ω.curryLeft X (fun _ ↦ w k)) * β (Fin.removeNth k w)) =
      wedgeOne (interiorAlternating X Ω) β w := by
    rw [wedgeOne_apply]; rfl
  have h0 : wedgeOne (Ω.curryLeft X) β w = wedgeOne (interiorAlternating X Ω) β w := rfl
  rw [hfirst, h0]; ring

omit [AddCommGroup V] [Module ℝ V] in
private theorem removeNth_two_zero (a b : V) :
    Fin.removeNth (0 : Fin 2) (Matrix.vecCons a (fun _ : Fin 1 ↦ b)) = fun _ : Fin 1 ↦ b := by
  ext j; fin_cases j; rfl

omit [AddCommGroup V] [Module ℝ V] in
private theorem removeNth_two_one (a b : V) :
    Fin.removeNth (1 : Fin 2) (Matrix.vecCons a (fun _ : Fin 1 ↦ b)) = fun _ : Fin 1 ↦ a := by
  ext j; fin_cases j; rfl

private theorem wedgeTwo_oneForm (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : V [⋀^Fin 1]→ₗ[ℝ] ℝ) :
    wedgeTwo Ω γ = wedgeOne γ Ω := by
  ext w
  rw [wedgeTwo_apply, wedgeOne_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [wedgeOne_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
    AlternatingMap.curryLeft_apply_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one]
  have hrem0 : Fin.removeNth (0 : Fin 3) w = Matrix.vecCons (w 1) (fun _ ↦ w 2) := by
    ext j; fin_cases j <;> rfl
  have hrem1 : Fin.removeNth (1 : Fin 3) w = Matrix.vecCons (w 0) (fun _ ↦ w 2) := by
    ext j; fin_cases j <;> rfl
  have hrem2 : Fin.removeNth (2 : Fin 3) w = Matrix.vecCons (w 0) (fun _ ↦ w 1) := by
    ext j; fin_cases j <;> rfl
  rw [hrem0, hrem1, hrem2, removeNth_two_zero, removeNth_two_one,
    removeNth_two_zero, removeNth_two_one, removeNth_two_zero, removeNth_two_one]
  change (1 / 2 : ℝ) *
      ((Ω (Matrix.vecCons (w 0) (fun _ ↦ w 1)) * γ (fun _ ↦ w 2) +
          (-1 : ℝ) ^ (1 : ℕ) * Ω (Matrix.vecCons (w 0) (fun _ ↦ w 2)) * γ (fun _ ↦ w 1)) +
        (-1 : ℝ) ^ (1 : ℕ) *
          (Ω (Matrix.vecCons (w 1) (fun _ ↦ w 0)) * γ (fun _ ↦ w 2) +
            (-1 : ℝ) ^ (1 : ℕ) * Ω (Matrix.vecCons (w 1) (fun _ ↦ w 2)) * γ (fun _ ↦ w 0)) +
        (-1 : ℝ) ^ (2 : ℕ) *
          (Ω (Matrix.vecCons (w 2) (fun _ ↦ w 0)) * γ (fun _ ↦ w 1) +
            (-1 : ℝ) ^ (1 : ℕ) * Ω (Matrix.vecCons (w 2) (fun _ ↦ w 1)) * γ (fun _ ↦ w 0))) =
    (γ (fun _ ↦ w 0) * Ω (Matrix.vecCons (w 1) (fun _ ↦ w 2)) +
      (-1 : ℝ) ^ (1 : ℕ) * γ (fun _ ↦ w 1) * Ω (Matrix.vecCons (w 0) (fun _ ↦ w 2)) +
      (-1 : ℝ) ^ (2 : ℕ) * γ (fun _ ↦ w 2) * Ω (Matrix.vecCons (w 0) (fun _ ↦ w 1)))
  rw [alternating_two_swap Ω (w 0) (w 1), alternating_two_swap Ω (w 0) (w 2),
    alternating_two_swap Ω (w 1) (w 2)]
  ring

private theorem wedgeTwo_wedgeOne_comm {m : ℕ}
    (Ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) :
    wedgeTwo Ω (wedgeOne γ β) = wedgeOne γ (wedgeTwo Ω β) := by
  induction m with
  | zero =>
    have hβ : β = (β ![]) • AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1 := by
      ext u; simp [Subsingleton.elim u ![]]
    rw [hβ, wedgeOne_smul_right, wedgeOne_constOfIsEmpty_one, wedgeTwo_smul_right,
      wedgeTwo_smul_right, wedgeTwo_constOfIsEmpty_one, wedgeTwo_oneForm, wedgeOne_smul_right]
  | succ m ih =>
    ext w
    let u : Fin (m + 3) → V := fun i ↦ w i.succ
    have hw : w = Matrix.vecCons (w 0) u := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp [u]
    rw [hw]
    change interiorAlternating (w 0) (wedgeTwo Ω (wedgeOne γ β)) u =
      interiorAlternating (w 0) (wedgeOne γ (wedgeTwo Ω β)) u
    rw [interiorAlternating_wedgeTwo, interiorAlternating_wedgeOne,
      wedgeTwo_sub_right, wedgeTwo_smul_right,
      interiorAlternating_wedgeOne, interiorAlternating_wedgeTwo,
      wedgeOne_add_right, ih, wedgeOne_wedgeOne_anticomm]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring

/-- Interleaved tuple `(P 0, Q 0, P 1, Q 1, ...)` in `Fin (2 * k) → V`. -/
@[expose] def interleavePair : ∀ {k : ℕ}, (Fin k → V) → (Fin k → V) → Fin (2 * k) → V
  | 0, _, _ => Fin.elim0
  | _ + 1, P, Q =>
    Matrix.vecCons (P 0) (Matrix.vecCons (Q 0) (interleavePair (P ∘ Fin.succ) (Q ∘ Fin.succ)))

omit [AddCommGroup V] [Module ℝ V] in
theorem forall_interleavePair {k : ℕ} {p : V → Prop} {P Q : Fin k → V}
    (hP : ∀ i, p (P i)) (hQ : ∀ i, p (Q i)) :
    ∀ r : Fin (2 * k), p (interleavePair P Q r) := by
  induction k with
  | zero => intro r; exact Fin.elim0 r
  | succ k ih =>
    intro r
    refine Fin.cases (hP 0) (fun r' ↦ ?_) r
    refine Fin.cases (hQ 0) (fun r'' ↦ ih (fun i ↦ hP i.succ) (fun i ↦ hQ i.succ) r'') r'

/-- Block-concatenated tuple `(P 0, ..., P (k-1), Q 0, ..., Q (k-1))` in `Fin (2 * k) → V`. -/
@[expose] def blockPair {k : ℕ} (P Q : Fin k → V) : Fin (2 * k) → V :=
  fun r ↦ if h : r.1 < k then P ⟨r.1, h⟩ else Q ⟨r.1 - k, by omega⟩

omit [AddCommGroup V] [Module ℝ V] in
theorem blockPair_apply {k : ℕ} (P Q : Fin k → V) (r : Fin (2 * k)) :
    blockPair P Q r = if h : r.1 < k then P ⟨r.1, h⟩ else Q ⟨r.1 - k, by omega⟩ := rfl

/-- Reordering `blockPair P Q` into `interleavePair P Q` introduces the exact shuffle sign
`(-1)^{\binom{k}{2}}` for every alternating `(2 * k)`-form. -/
theorem alternating_blockPair_eq {k : ℕ} (η : V [⋀^Fin (2 * k)]→ₗ[ℝ] ℝ)
    (P Q : Fin k → V) :
    η (blockPair P Q) = (-1 : ℝ) ^ (Nat.choose k 2) * η (interleavePair P Q) := by
  induction k with
  | zero =>
    have heq : blockPair P Q = interleavePair P Q := by ext r; exact Fin.elim0 r
    rw [heq]; simp
  | succ k ih =>
    let p_ins : Fin (2 * k + 1) := ⟨k, by omega⟩
    let P' : Fin k → V := P ∘ Fin.succ
    let Q' : Fin k → V := Q ∘ Fin.succ
    have hblk : blockPair P Q =
        Matrix.vecCons (P 0) (p_ins.insertNth (Q 0) (blockPair P' Q')) := by
      ext r
      refine Fin.cases ?_ (fun j ↦ ?_) r
      · simp [blockPair]
      · simp only [Matrix.cons_val_succ]
        induction j using p_ins.succAboveCases with
        | x =>
          rw [Fin.insertNth_apply_same (α := fun _ : Fin (2 * k + 1) ↦ V)]
          simp [blockPair, p_ins]
        | p m =>
          rw [Fin.insertNth_apply_succAbove (α := fun _ : Fin (2 * k + 1) ↦ V)]
          by_cases hlt : m.1 < k
          · have hcast : m.castSucc < p_ins := by exact hlt
            rw [Fin.succAbove_of_castSucc_lt p_ins m hcast]
            simp [blockPair, hlt, P']
          · have hle : p_ins ≤ m.castSucc := by exact Nat.le_of_not_lt hlt
            rw [Fin.succAbove_of_le_castSucc p_ins m hle]
            have hnot1 : ¬ ((m.succ.succ : Fin (2 * (k + 1))).1 < k + 1) := by
              change ¬ (m.1 + 2 < k + 1); omega
            simp only [blockPair, hnot1, hlt, dite_false, Q', Function.comp_apply]
            congr 1; ext; change (m.1 + 2) - (k + 1) = (m.1 - k) + 1; omega
    rw [hblk]
    change (η.curryLeft (P 0)) (p_ins.insertNth (Q 0) (blockPair P' Q')) = _
    rw [(η.curryLeft (P 0)).map_insertNth, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    change ((-1 : ℝ) ^ k) * ((η.curryLeft (P 0)).curryLeft (Q 0)) (blockPair P' Q') = _
    rw [ih ((η.curryLeft (P 0)).curryLeft (Q 0)) P' Q']
    have hchoose : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.add_comm]
    rw [hchoose, pow_add]
    change (-1 : ℝ) ^ k * ((-1 : ℝ) ^ Nat.choose k 2 * η (interleavePair P Q)) = _
    ring

end ExteriorAlgebraHelpers

section MassShellGeometry

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {τ_or : TimeOrientation g}

open scoped Papers.arxiv_2403_12270

/-! ### 1. One-Particle Phase Space `𝒫` and Mass-Shell Bundles `U^m M` (`m > 0`) -/

/-- Foliation `𝒫 = ⋃_{m > 0} U^m M` (Section 3.1, line 557). -/
theorem oneParticlePhaseSpace_iff_exists_massShell
    (v : TotalSpace E (TangentSpace I (M := M))) :
    IsOneParticlePhaseSpace τ_or v ↔ ∃ m : ℝ, 0 < m ∧ IsMassShellObserver τ_or m v := by
  constructor
  · rintro ⟨hneg, hfut⟩
    refine ⟨Real.sqrt (-g v.1 v.2 v.2), Real.sqrt_pos.mpr (neg_pos.mpr hneg), ?_, hfut⟩
    rw [Real.sq_sqrt (le_of_lt (neg_pos.mpr hneg)), neg_neg]
  · rintro ⟨m, hm, hnorm, hfut⟩
    refine ⟨?_, hfut⟩
    rw [hnorm]
    exact neg_lt_zero.mpr (sq_pos_of_pos hm)

/-- For `m = 1`, `U^1 M` coincides with the unit future observer bundle `UM`. -/
theorem isMassShellObserver_one_iff (v : TotalSpace E (TangentSpace I (M := M))) :
    IsMassShellObserver τ_or 1 v ↔ IsUnitFutureObserver τ_or v := by
  rw [isUnitFutureObserver_def]
  simp [isMassShellObserver_def]

/-- Tangency of a double tangent vector `W ∈ T_v TM` to `U^m M`:
`d(g(v, v) + m²)_v(W) = 2 g(v, i_v K_v W) = 0`. -/
@[expose] def IsMassShellTangent (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1) : Prop :=
  g v.1 v.2 W.connVec = 0

/-- The geodesic spray `L` is tangent to `U^m M` (`L_m`), with `\mathsf{g}(L_m, L_m) = -m²`. -/
theorem geodesicSprayVec_isMassShellTangent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    IsMassShellTangent g v (geodesicSprayVec v) := by
  rw [geodesicSprayVec_def]
  simp [IsMassShellTangent]

theorem sasakiMetric_geodesicSpray_on_massShell {m : ℝ}
    (v : MassShellBundle τ_or m) :
    sasakiMetric g v.1.1 (geodesicSprayVec v.1) (geodesicSprayVec v.1) = -(m ^ 2) := by
  rw [sasakiMetric_geodesicSpray_self, v.2.1]

/-- The Liouville vector field `A` is Sasaki-orthogonal to `T_v U^m M`, with
`\mathsf{g}(A, A) = -m²` on `U^m M`, so `m⁻¹ A` is the unit normal to `U^m M`. -/
theorem liouvilleVec_sasaki_ortho_massShell
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1)
    (hW : IsMassShellTangent g v W) :
    sasakiMetric g v.1 (liouvilleVec v) W = 0 := by
  rw [sasakiMetric_def, liouvilleVec_def]
  change g v.1 0 W.baseVec + g v.1 v.2 W.connVec = 0
  have h0 : g v.1 (0 : TangentSpace I v.1) W.baseVec = 0 := by simp
  rw [h0, zero_add]
  exact hW

theorem sasakiMetric_liouville_on_massShell {m : ℝ}
    (v : MassShellBundle τ_or m) :
    sasakiMetric g v.1.1 (liouvilleVec v.1) (liouvilleVec v.1) = -(m ^ 2) := by
  rw [sasakiMetric_liouville_self, v.2.1]

/-! ### 2. Lemma 10: Hyperbolic Fiber Volume Form `σ^m_x` -/

/-- Prepend a transverse vector `w ∈ T_x M` to an `n`-tuple `b : Fin n → T_x M` to obtain a
`(1 + n)`-tuple in `T_x M`. -/
@[expose] def prependFrameVec {x : M} (w : TangentSpace I x) (b : Fin n → TangentSpace I x) :
    Fin (1 + n) → TangentSpace I x :=
  fun k ↦ Fin.cases w b (finCongr (Nat.add_comm 1 n) k)

omit [IsManifold I ∞ M] in
/-- Prepending `e 0` to `(e 1, ..., e n)` recovers the coordinate frame `e`. -/
theorem prependFrameVec_coord_eq {x : M} (e : Fin (1 + n) → TangentSpace I x) :
    prependFrameVec (e 0) (fun i ↦ e (Fin.natAdd 1 i)) = e := by
  ext k
  rcases k with ⟨_ | i, hk⟩
  · rfl
  · have hi : i < n := by omega
    have hcong : finCongr (Nat.add_comm 1 n) ⟨i + 1, hk⟩ = Fin.succ ⟨i, hi⟩ := by ext; simp
    simp only [prependFrameVec, hcong, Fin.cases_succ]
    congr 1; ext; simp [Nat.add_comm]

/-- **Lemma 10 (fiber volume form `σ^m_x`, Section 3.1, eq. on line 582)**:
Given the Lorentzian volume `(1 + n)`-form `volForm` on `T_x M`, a point `v ∈ U^m_x M`, and any
transverse vector `w ∈ T_x M` with `g_x(w, v) ≠ 0`, the fiber volume `n`-form on `U^m_x M` is
`σ^m_x(v)(b_1, ..., b_n) = -m · volForm(w, b_1, ..., b_n) / g_x(w, v)`. -/
@[expose] def massShellFiberVolumeForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (volForm : TangentSpace I x [⋀^Fin (1 + n)]→ₗ[ℝ] ℝ)
    (m : ℝ) (v w : TangentSpace I x)
    (b : Fin n → TangentSpace I x) : ℝ :=
  -m * volForm (prependFrameVec w b) / g x w v

/-- **Lemma 10 (coordinate specialization `w = ∂/∂v^0`, line 586)**:
Evaluating `σ^m_x(v)` on the spatial legs `(e_1, ..., e_n)` of a coordinate frame
`e = (e_0, e_1, ..., e_n)` with transverse vector `w = e_0` yields
`σ^m_x(v)(e_1, ..., e_n) = -m · volForm(e) / g_x(e_0, v)`. -/
theorem massShellFiberVolumeForm_coord_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (volForm : TangentSpace I x [⋀^Fin (1 + n)]→ₗ[ℝ] ℝ)
    (m : ℝ) (v : TangentSpace I x) (e : Fin (1 + n) → TangentSpace I x) :
    massShellFiberVolumeForm g volForm m v (e 0) (fun i ↦ e (Fin.natAdd 1 i)) =
      -m * volForm e / g x (e 0) v := by
  rw [massShellFiberVolumeForm, prependFrameVec_coord_eq]

/-- **Lemma 10 (independence of the transverse vector `w`, lines 596–600)**:
If `volForm` is an alternating `(1 + n)`-form on `T_x M` and `b_1, ..., b_n ∈ v^{⊥_{g_x}}` span a
hyperplane with `T_x M = ℝ · v ⊕ span(b_1, ..., b_n)`, then
`-m · volForm(w, b_1, ..., b_n) / g_x(w, v)` is independent of `w` whenever `g_x(w, v) ≠ 0`. -/
theorem massShellFiberVolumeForm_indep
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (volForm : TangentSpace I x [⋀^Fin (1 + n)]→ₗ[ℝ] ℝ)
    {m : ℝ} {v w₁ w₂ : TangentSpace I x}
    (hv_norm : g x v v = -(m ^ 2)) (hm : m ≠ 0)
    (hw₁ : g x w₁ v ≠ 0) (hw₂ : g x w₂ v ≠ 0)
    (b : Fin n → TangentSpace I x)
    (hb_ortho : ∀ i : Fin n, g x (b i) v = 0)
    (hw₁_decomp : ∃ (c : ℝ) (u : Fin n → ℝ), w₁ = c • v + ∑ i : Fin n, u i • b i)
    (hw₂_decomp : ∃ (c : ℝ) (u : Fin n → ℝ), w₂ = c • v + ∑ i : Fin n, u i • b i) :
    massShellFiberVolumeForm g volForm m v w₁ b =
      massShellFiberVolumeForm g volForm m v w₂ b := by
  have hcong0 : finCongr (Nat.add_comm 1 n) 0 = 0 := Fin.ext rfl
  have heval : ∀ (w : TangentSpace I x) (c : ℝ) (u : Fin n → ℝ),
      w = c • v + ∑ i : Fin n, u i • b i →
      g x w v = c * -(m ^ 2) ∧
        volForm (prependFrameVec w b) = c * volForm (prependFrameVec v b) := by
    intro w c u hw
    refine ⟨?_, ?_⟩
    · rw [hw, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hv_norm,
        map_sum, sum_apply]
      have hzero : ∑ i : Fin n, (fun z ↦ g x z v) (u i • b i) = 0 := by
        apply Finset.sum_eq_zero; intro i _; dsimp only
        rw [map_smul, smul_apply, smul_eq_mul, hb_ortho i, mul_zero]
      rw [hzero, add_zero]
    · have hupd : prependFrameVec w b = Function.update (prependFrameVec v b) 0 w := by
        ext k; by_cases hk : k = 0
        · subst hk; simp [prependFrameVec, hcong0]
        · have hk' : finCongr (Nat.add_comm 1 n) k ≠ 0 := fun h0 ↦
            hk ((finCongr (Nat.add_comm 1 n)).injective (h0.trans hcong0.symm))
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hk'
          simp [prependFrameVec, hk, ← hj]
      rw [hupd, hw, volForm.map_update_add, volForm.map_update_smul, volForm.map_update_sum]
      have hvb : Function.update (prependFrameVec v b) 0 v = prependFrameVec v b := by
        ext k; by_cases hk : k = 0
        · subst hk; simp [prependFrameVec, hcong0]
        · simp [hk]
      have hsum0 :
          ∑ i : Fin n, volForm (Function.update (prependFrameVec v b) 0 (u i • b i)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        let idx : Fin (1 + n) := (finCongr (Nat.add_comm 1 n)).symm i.succ
        have hidx0 : (0 : Fin (1 + n)) ≠ idx := fun h0 ↦ by
          have h1 := congrArg (finCongr (Nat.add_comm 1 n)) h0
          simp [hcong0, idx] at h1
          exact Fin.succ_ne_zero i h1.symm
        have hval : Function.update (prependFrameVec v b) 0 (b i) 0 =
            Function.update (prependFrameVec v b) 0 (b i) idx := by
          simp [prependFrameVec, idx]
        rw [volForm.map_update_smul, volForm.map_eq_zero_of_eq _ hval hidx0, smul_zero]
      rw [hvb, hsum0, add_zero, smul_eq_mul]
  rcases hw₁_decomp with ⟨c₁, u₁, hw₁_eq⟩
  rcases hw₂_decomp with ⟨c₂, u₂, hw₂_eq⟩
  obtain ⟨hg₁, hω₁⟩ := heval w₁ c₁ u₁ hw₁_eq
  obtain ⟨hg₂, hω₂⟩ := heval w₂ c₂ u₂ hw₂_eq
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hw₁ (by rw [h0, zero_mul] at hg₁; exact hg₁)
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ hw₂ (by rw [h0, zero_mul] at hg₂; exact hg₂)
  have hm2 : -(m ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hm)
  simp only [massShellFiberVolumeForm, hg₁, hg₂, hω₁, hω₂]
  field_simp [hc₁, hc₂, hm2]

/-! ### 3. Tautological 1-Form `α`, Symplectic 2-Form `dα`, and Exterior Powers -/

/-- The tautological 1-form `α ∈ Ω^1(TM)` pulled back via `g : TM ≃ T^*M`:
`α_v(V) = g(v, Tp(V))` for `V ∈ T_v TM` (Section 3.1, eq. on line 607). -/
@[expose] def tautologicalForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (V : DoubleTangentVec (I := I) v.1) : ℝ :=
  g v.1 v.2 V.baseVec

omit [IsManifold I ∞ M] in
theorem doubleTangentVec_add_baseVec {x : M} (W₁ W₂ : DoubleTangentVec (I := I) x) :
    (W₁ + W₂).baseVec = W₁.baseVec + W₂.baseVec := rfl

omit [IsManifold I ∞ M] in
theorem doubleTangentVec_add_connVec {x : M} (W₁ W₂ : DoubleTangentVec (I := I) x) :
    (W₁ + W₂).connVec = W₁.connVec + W₂.connVec := rfl

omit [IsManifold I ∞ M] in
theorem doubleTangentVec_smul_baseVec {x : M} (r : ℝ) (W : DoubleTangentVec (I := I) x) :
    (r • W).baseVec = r • W.baseVec := rfl

omit [IsManifold I ∞ M] in
theorem doubleTangentVec_smul_connVec {x : M} (r : ℝ) (W : DoubleTangentVec (I := I) x) :
    (r • W).connVec = r • W.connVec := rfl

/-- The tautological 1-form `α_v ∈ Λ^1(T_v TM)` as an alternating 1-form on
`DoubleTangentVec v.1`: `α_v(W) = g(v, Tp(W 0))` (Section 3.1, eq. on line 607). -/
@[expose] def tautologicalOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    DoubleTangentVec (I := I) v.1 [⋀^Fin 1]→ₗ[ℝ] ℝ where
  toFun W := tautologicalForm g v (W 0)
  map_update_add' := fun _ i W₁ W₂ ↦ by
    fin_cases i; dsimp; simp [tautologicalForm, doubleTangentVec_add_baseVec]
  map_update_smul' := fun _ i r W ↦ by
    fin_cases i; dsimp; simp [tautologicalForm, doubleTangentVec_smul_baseVec]
  map_eq_zero_of_eq' := fun _ i j _ hij ↦ by
    fin_cases i; fin_cases j; exact absurd rfl hij

@[simp]
theorem tautologicalOneForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M)))
    (W : Fin 1 → DoubleTangentVec (I := I) v.1) :
    tautologicalOneForm g v W = tautologicalForm g v (W 0) :=
  rfl

/-- The kinetic energy function `E(v) = (1 / 2) g(v, v)` on `TM` (line 615). -/
@[expose] def kineticEnergy (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) : ℝ :=
  (1 / 2) * g v.1 v.2 v.2

/-- `α(L) = 2 E` along the geodesic spray `L` (line 615). -/
theorem tautologicalForm_geodesicSpray
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    tautologicalForm g v (geodesicSprayVec v) = 2 * kineticEnergy g v := by
  rw [geodesicSprayVec_def]
  simp only [tautologicalForm, kineticEnergy]
  ring

/-- Along `U^m M` (`g(v, v) = -m²`), `α_m(L_m) = -m²` and `E = -m² / 2`. -/
theorem tautologicalForm_geodesicSpray_on_massShell {m : ℝ}
    (v : MassShellBundle τ_or m) :
    tautologicalForm g v.1 (geodesicSprayVec v.1) = -(m ^ 2) := by
  rw [geodesicSprayVec_def]
  simp [tautologicalForm, v.2.1]

/-- Exterior derivative `dE_v(W) = g(v, i_v K_v W)` of the kinetic energy `E(v) = g(v, v) / 2`. -/
@[expose] def kineticEnergyDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1) : ℝ :=
  g v.1 v.2 W.connVec

/-- `dE_v(W) = 0` for every tangent vector `W ∈ T_v U^m M`. -/
theorem kineticEnergyDiff_eq_zero_of_isMassShellTangent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {v : TotalSpace E (TangentSpace I (M := M))} {W : DoubleTangentVec (I := I) v.1}
    (hW : IsMassShellTangent g v W) :
    kineticEnergyDiff g v W = 0 :=
  hW

/-- The canonical Sasaki symplectic 2-form `dα` on `TTM = HTM ⊕ VTM`:
`(dα)_v(V, W) = g(i_v K_v V, Tp W) - g(i_v K_v W, Tp V)`. -/
@[expose] def canonicalSymplecticForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (V W : DoubleTangentVec (I := I) x) : ℝ :=
  g x V.connVec W.baseVec - g x W.connVec V.baseVec

theorem canonicalSymplecticForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (V W : DoubleTangentVec (I := I) x) :
    canonicalSymplecticForm g x V W = g x V.connVec W.baseVec - g x W.connVec V.baseVec := rfl

/-- The canonical Sasaki symplectic 2-form `(dα)_x ∈ Λ^2(T_v TM)` as an alternating 2-form on
`DoubleTangentVec x`: `(dα)_x(W) = g(i_v K_v W 0, Tp W 1) - g(i_v K_v W 1, Tp W 0)`. -/
@[expose] def canonicalSymplecticTwoForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) : DoubleTangentVec (I := I) x [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun W := canonicalSymplecticForm g x (W 0) (W 1)
  map_update_add' := fun _ i W₁ W₂ ↦ by
    fin_cases i <;> dsimp <;>
      simp [canonicalSymplecticForm, doubleTangentVec_add_baseVec,
        doubleTangentVec_add_connVec] <;> ring
  map_update_smul' := fun _ i r W ↦ by
    fin_cases i <;> dsimp <;>
      simp [canonicalSymplecticForm, doubleTangentVec_smul_baseVec,
        doubleTangentVec_smul_connVec] <;> ring
  map_eq_zero_of_eq' := fun W i j hv hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hv ⊢
    · exact absurd rfl hij
    · simp only [canonicalSymplecticForm]; rw [hv, sub_self]
    · simp only [canonicalSymplecticForm]; rw [hv, sub_self]
    · exact absurd rfl hij

@[simp]
theorem canonicalSymplecticTwoForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (W : Fin 2 → DoubleTangentVec (I := I) x) :
    canonicalSymplecticTwoForm g x W = canonicalSymplecticForm g x (W 0) (W 1) :=
  rfl

theorem canonicalSymplecticForm_skew
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (V W : DoubleTangentVec (I := I) x) :
    canonicalSymplecticForm g x V W = -canonicalSymplecticForm g x W V := by
  simp only [canonicalSymplecticForm]; ring

/-- Interior product identity `L ⌟ dα = -dE` (Section 3.1, eq. on line 611). -/
theorem interior_geodesicSpray_symplectic
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1) :
    canonicalSymplecticForm g v.1 (geodesicSprayVec v) W = -kineticEnergyDiff g v W := by
  rw [geodesicSprayVec_def]
  simp only [canonicalSymplecticForm, kineticEnergyDiff]
  have h0 : g v.1 (0 : TangentSpace I v.1) W.baseVec = 0 := by simp
  rw [h0, zero_sub, neg_inj]
  exact g.apply_comm v.1 W.connVec v.2

/-- Interior product identity `A ⌟ dα = α` for the Liouville field `A` (line 650). -/
theorem interior_liouville_symplectic
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1) :
    canonicalSymplecticForm g v.1 (liouvilleVec v) W = tautologicalForm g v W := by
  rw [liouvilleVec_def]
  simp [canonicalSymplecticForm, tautologicalForm]

theorem interior_liouville_symplecticTwoForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    interiorAlternating (liouvilleVec v) (canonicalSymplecticTwoForm g v.1) =
      tautologicalOneForm g v := by
  ext W; exact interior_liouville_symplectic g v (W 0)

/-- Cartan's magic formula `𝓛_L α = L ⌟ dα + d(L ⌟ α) = -dE + d(2E) = dE` (line 685), which
vanishes on `T_v U^m M` (`𝓛_{L_m} α_m = 0`). -/
theorem lieDeriv_geodesicSpray_tautological
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) (W : DoubleTangentVec (I := I) v.1) :
    canonicalSymplecticForm g v.1 (geodesicSprayVec v) W + 2 * kineticEnergyDiff g v W =
      kineticEnergyDiff g v W := by
  rw [interior_geodesicSpray_symplectic]; ring

theorem lieDeriv_geodesicSpray_tautological_on_massShell
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {v : TotalSpace E (TangentSpace I (M := M))} {W : DoubleTangentVec (I := I) v.1}
    (hW : IsMassShellTangent g v W) :
    canonicalSymplecticForm g v.1 (geodesicSprayVec v) W + 2 * kineticEnergyDiff g v W = 0 := by
  rw [lieDeriv_geodesicSpray_tautological, kineticEnergyDiff_eq_zero_of_isMassShellTangent g hW]

/-- Exterior power `(dα)^k ∈ Λ^{2k}(T_v TM)` of the canonical symplectic 2-form `dα`, defined
inductively by `(dα)^0 = 1` and `(dα)^{k+1} = dα ∧ (dα)^k`. -/
@[expose] def symplecticPowForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (k : ℕ) → DoubleTangentVec (I := I) x [⋀^Fin (2 * k)]→ₗ[ℝ] ℝ
  | 0 => AlternatingMap.constOfIsEmpty ℝ (DoubleTangentVec (I := I) x) (Fin 0) 1
  | k + 1 => wedgeTwo (canonicalSymplecticTwoForm g x) (symplecticPowForm g x k)

@[simp]
theorem symplecticPowForm_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    symplecticPowForm g x 0 =
      AlternatingMap.constOfIsEmpty ℝ (DoubleTangentVec (I := I) x) (Fin 0) 1 :=
  rfl

@[simp]
theorem symplecticPowForm_succ (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (k : ℕ) :
    symplecticPowForm g x (k + 1) =
      wedgeTwo (canonicalSymplecticTwoForm g x) (symplecticPowForm g x k) :=
  rfl

theorem symplecticPowForm_one (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    symplecticPowForm g x 1 = canonicalSymplecticTwoForm g x :=
  wedgeTwo_constOfIsEmpty_one _

private theorem symplecticPowForm_congr_idx
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {a b : ℕ} (hab : a = b) :
    (symplecticPowForm g x a).domDomCongr (finCongr (by rw [hab])) =
      symplecticPowForm g x b := by
  subst hab; ext w; rfl

/-- Interior-product power rule `X ⌟ (dα)^{k+1} = (k + 1) (X ⌟ dα) ∧ (dα)^k`
(Proposition 11, line 646). -/
theorem interiorAlternating_symplecticPowForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (X : DoubleTangentVec (I := I) x) (k : ℕ) :
    interiorAlternating X (symplecticPowForm g x (k + 1)) =
      ((k : ℝ) + 1) •
        wedgeOne (interiorAlternating X (canonicalSymplecticTwoForm g x))
          (symplecticPowForm g x k) := by
  induction k with
  | zero =>
    rw [symplecticPowForm_succ, symplecticPowForm_zero, wedgeTwo_constOfIsEmpty_one,
      wedgeOne_constOfIsEmpty_one, Nat.cast_zero, zero_add, one_smul]
  | succ k ih =>
    rw [symplecticPowForm_succ, interiorAlternating_wedgeTwo, ih, wedgeTwo_smul_right,
      wedgeTwo_wedgeOne_comm, ← symplecticPowForm_succ]
    nth_rw 1 [← one_smul ℝ (wedgeOne (interiorAlternating X (canonicalSymplecticTwoForm g x))
      (symplecticPowForm g x (k + 1)))]
    rw [← add_smul]
    congr 1; push_cast; ring

/-- Evaluating `(dα)^k` on an interleaved Darboux pair `(P_0, Q_0, ..., P_{k-1}, Q_{k-1})` with
`dα(P_i, P_j) = 0`, `dα(Q_i, Q_j) = 0`, and `dα(P_i, Q_j) = δ_{ij}` yields `k!`. -/
theorem symplecticPowForm_interleavePair_darboux
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {k : ℕ} (P Q : Fin k → DoubleTangentVec (I := I) x)
    (hPP : ∀ i j, canonicalSymplecticForm g x (P i) (P j) = 0)
    (hQQ : ∀ i j, canonicalSymplecticForm g x (Q i) (Q j) = 0)
    (hPQ : ∀ i j, canonicalSymplecticForm g x (P i) (Q j) = if i = j then 1 else 0) :
    symplecticPowForm g x k (interleavePair P Q) = (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp [symplecticPowForm_zero]
  | succ k ih =>
    let P' : Fin k → DoubleTangentVec (I := I) x := P ∘ Fin.succ
    let Q' : Fin k → DoubleTangentVec (I := I) x := Q ∘ Fin.succ
    change interiorAlternating (P 0) (symplecticPowForm g x (k + 1))
        (Matrix.vecCons (Q 0) (interleavePair P' Q')) = _
    rw [interiorAlternating_symplecticPowForm, smul_apply, smul_eq_mul,
      wedgeOne_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, Fin.removeNth_zero,
      Matrix.cons_val_succ]
    have hP0Q0 :
        interiorAlternating (P 0) (canonicalSymplecticTwoForm g x) (fun _ ↦ Q 0) = 1 := by
      change canonicalSymplecticForm g x (P 0) (Q 0) = 1
      simp [hPQ 0 0]
    have hvanish :
        (∑ r : Fin (2 * k),
          (-1 : ℝ) ^ (r.succ : ℕ) *
            interiorAlternating (P 0) (canonicalSymplecticTwoForm g x)
              (fun _ ↦ interleavePair P' Q' r) *
            symplecticPowForm g x k
              (Fin.removeNth r.succ (Matrix.vecCons (Q 0) (interleavePair P' Q')))) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have hz :
          interiorAlternating (P 0) (canonicalSymplecticTwoForm g x)
            (fun _ ↦ interleavePair P' Q' r) = 0 := by
        refine forall_interleavePair
          (p := fun W ↦ canonicalSymplecticForm g x (P 0) W = 0)
          (fun i ↦ hPP 0 i.succ) (fun i ↦ ?_) r
        dsimp only [Q', Function.comp_apply]
        rw [hPQ 0 i.succ, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero i)]
      rw [hz, mul_zero, zero_mul]
    have htail_id : Fin.tail (Matrix.vecCons (Q 0) (interleavePair P' Q')) =
        interleavePair P' Q' := rfl
    have hrec : symplecticPowForm g x k (interleavePair P' Q') = (Nat.factorial k : ℝ) :=
      ih P' Q' (fun i j ↦ hPP i.succ j.succ) (fun i j ↦ hQQ i.succ j.succ) fun i j ↦ by
        simp [P', Q', hPQ i.succ j.succ, Fin.succ_inj]
    rw [htail_id, hP0Q0, hrec, hvanish, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

/-! ### 4. Proposition 11 (`main.tex:624–640`), Metric Determinants & Corollary 12 -/

/-- Normalization constant `c = (-1)^{\binom{1+n}{2}} / (1 + n)!` in
`vol_{\mathsf{g}} = c (dα)^{1+n}` (Proposition 11, line 633). -/
@[expose] def sasakiVolumeConst (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (Nat.choose (1 + n) 2) / (Nat.factorial (1 + n) : ℝ)

theorem sasakiVolumeConst_def (n : ℕ) :
    sasakiVolumeConst n = (-1 : ℝ) ^ (Nat.choose (1 + n) 2) / (Nat.factorial (1 + n) : ℝ) := rfl

/-- Relation `c_m = c (1 + n) / m` arising from contracting `vol_{\mathsf{g}} = c (dα)^{1+n}`
with the unit normal `m⁻¹ A` (`A ⌟ (dα)^{1+n} = (1 + n) α ∧ (dα)^n`, line 646). -/
theorem massShellVolumeConst_eq (n : ℕ) {m : ℝ} (hm : m ≠ 0) :
    massShellVolumeConst n m = sasakiVolumeConst n * ((1 + n : ℕ) : ℝ) / m := by
  have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
  have hfac : (Nat.factorial (1 + n) : ℝ) = ((1 + n : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [h1n, Nat.factorial_succ, Nat.cast_mul]
  have hne1 : ((1 + n : ℕ) : ℝ) ≠ 0 := by
    rw [h1n]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hne2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [massShellVolumeConst_def, sasakiVolumeConst, hfac]
  field_simp [hm, hne1, hne2]

/-- **Corollary 12 (`ω_m = L_m ⌟ vol_m = -m² c_m (dα_m)^n`, line 670)**:
Since `vol_m = c_m α_m ∧ (dα_m)^n`, `α_m(L_m) = -m²`, and `L_m ⌟ dα_m = -dE|_{U^m M} = 0`, the
coefficient of `(dα_m)^n` in `ω_m = L_m ⌟ vol_m` is `-m² c_m = (-1)^{\binom{1+n}{2} + 1} m / n!`. -/
theorem massShellCartanCoeff_eq (n : ℕ) {m : ℝ} (hm : m ≠ 0) :
    -(m ^ 2) * massShellVolumeConst n m =
      (-1 : ℝ) ^ (Nat.choose (1 + n) 2 + 1) * m / (Nat.factorial n : ℝ) := by
  have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [massShellVolumeConst_def, pow_succ]
  field_simp [hm, hne]

/-- The Sasaki volume `(2 + 2n)`-form `vol_{\mathsf{g}} = c (dα)^{1+n}` on `TTM`
(Proposition 11, line 627). -/
@[expose] def sasakiVolumeForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    DoubleTangentVec (I := I) x [⋀^Fin (2 * (1 + n))]→ₗ[ℝ] ℝ :=
  sasakiVolumeConst n • symplecticPowForm g x (1 + n)

theorem sasakiVolumeForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    sasakiVolumeForm (n := n) g x = sasakiVolumeConst n • symplecticPowForm g x (1 + n) := rfl

/-- The mass-shell volume `(2n + 1)`-form `vol_m = c_m α_m ∧ (dα_m)^n` on `U^m M`
(Proposition 11, line 629). -/
@[expose] def massShellVolumeForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m : ℝ) (v : TotalSpace E (TangentSpace I (M := M))) :
    DoubleTangentVec (I := I) v.1 [⋀^Fin (2 * n + 1)]→ₗ[ℝ] ℝ :=
  massShellVolumeConst n m • wedgeOne (tautologicalOneForm g v) (symplecticPowForm g v.1 n)

theorem massShellVolumeForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m : ℝ) (v : TotalSpace E (TangentSpace I (M := M))) :
    massShellVolumeForm (n := n) g m v =
      massShellVolumeConst n m • wedgeOne (tautologicalOneForm g v) (symplecticPowForm g v.1 n) :=
  rfl

/-- The canonical mass-shell Cartan `2n`-form `ω_m := L_m ⌟ vol_m` on `U^m M`
(Section 3.1, line 661). -/
@[expose] def massShellCartanForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m : ℝ) (v : TotalSpace E (TangentSpace I (M := M))) :
    DoubleTangentVec (I := I) v.1 [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ :=
  interiorAlternating (geodesicSprayVec v) (massShellVolumeForm g m v)

/-- **Proposition 11 (`m⁻¹ A ⌟ vol_{\mathsf{g}} = (c (1 + n) / m) α ∧ (dα)^n = vol_m`,
lines 645–655)**:
Contracting the Sasaki volume form `vol_{\mathsf{g}} = c (dα)^{1+n}` with the unit normal
`m⁻¹ A` yields `vol_m = c_m α ∧ (dα)^n`. -/
theorem interior_unitLiouville_sasakiVolumeForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {m : ℝ} (hm : m ≠ 0) (v : TotalSpace E (TangentSpace I (M := M))) :
    interiorAlternating (m⁻¹ • liouvilleVec v)
      ((sasakiVolumeForm (n := n) g v.1).domDomCongr
        (finCongr (by omega : 2 * (1 + n) = (2 * n + 1) + 1))) =
      massShellVolumeForm g m v := by
  have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
  have hpow := symplecticPowForm_congr_idx g v.1 h1n
  ext W
  simp only [sasakiVolumeForm, AlternatingMap.domDomCongr_smul, hpow,
    interiorAlternating_smul_right, interiorAlternating_smul_left,
    interiorAlternating_symplecticPowForm, interior_liouville_symplecticTwoForm,
    massShellVolumeForm, smul_apply, smul_eq_mul]
  rw [massShellVolumeConst_eq n hm]
  have hcast : ((1 + n : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [h1n, Nat.cast_add, Nat.cast_one]
  rw [hcast]; ring

/-- **Corollary 12 (`ω_m = L_m ⌟ vol_m = -m² c_m (dα_m)^n`, line 670)**:
When `v` lies on the `m`-mass shell (`g(v, v) = -m²`) and `W_0, ..., W_{2n-1}` are tangent to
`U^m M`, `ω_m(W) = (-m² c_m) (dα_m)^n(W)`. -/
theorem massShellCartanForm_eq_on_massShell
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {m : ℝ} {v : TotalSpace E (TangentSpace I (M := M))}
    (hv_norm : g v.1 v.2 v.2 = -(m ^ 2))
    (W : Fin (2 * n) → DoubleTangentVec (I := I) v.1)
    (hW : ∀ i : Fin (2 * n), IsMassShellTangent g v (W i)) :
    massShellCartanForm g m v W =
      (-(m ^ 2) * massShellVolumeConst n m) * symplecticPowForm g v.1 n W := by
  cases n with
  | zero =>
    simp only [massShellCartanForm, massShellVolumeForm, interiorAlternating_smul_right,
      interiorAlternating_apply, wedgeOne_apply, smul_apply, smul_eq_mul]
    have hsum1 :
        (∑ i : Fin 1,
          (-1 : ℝ) ^ (i : ℕ) *
            tautologicalOneForm g v (fun _ ↦ Matrix.vecCons (geodesicSprayVec v) W i) *
            symplecticPowForm g v.1 0 (Fin.removeNth i (Matrix.vecCons (geodesicSprayVec v) W))) =
        tautologicalForm g v (geodesicSprayVec v) := by
      simp
    change massShellVolumeConst 0 m *
        (∑ i : Fin 1,
          (-1 : ℝ) ^ (i : ℕ) *
            tautologicalOneForm g v (fun _ ↦ Matrix.vecCons (geodesicSprayVec v) W i) *
            symplecticPowForm g v.1 0 (Fin.removeNth i (Matrix.vecCons (geodesicSprayVec v) W))) =
      (-(m ^ 2) * massShellVolumeConst 0 m) * 1
    rw [hsum1, tautologicalForm_geodesicSpray]
    simp only [kineticEnergy, hv_norm]; ring
  | succ k =>
    simp only [massShellCartanForm, massShellVolumeForm, interiorAlternating_smul_right,
      interiorAlternating_wedgeOne, interiorAlternating_symplecticPowForm,
      smul_apply, sub_apply, smul_eq_mul]
    have hL_alpha : tautologicalOneForm g v (fun _ ↦ geodesicSprayVec v) = -(m ^ 2) := by
      change tautologicalForm g v (geodesicSprayVec v) = -(m ^ 2)
      rw [tautologicalForm_geodesicSpray]
      simp only [kineticEnergy, hv_norm]; ring
    have hvanish :
        wedgeOne (tautologicalOneForm g v)
          (((k : ℝ) + 1) •
            wedgeOne (interiorAlternating (geodesicSprayVec v) (canonicalSymplecticTwoForm g v.1))
              (symplecticPowForm g v.1 k)) W = 0 := by
      simp only [wedgeOne_smul_right, smul_apply, smul_eq_mul, wedgeOne_apply, mul_eq_zero]
      right
      apply Finset.sum_eq_zero
      intro i _
      have hinner0 :
          (∑ j : Fin (2 * k + 1),
            (-1 : ℝ) ^ (j : ℕ) *
              interiorAlternating (geodesicSprayVec v) (canonicalSymplecticTwoForm g v.1)
                (fun _ ↦ Fin.removeNth i W j) *
              symplecticPowForm g v.1 k (Fin.removeNth j (Fin.removeNth i W))) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hdE :
            interiorAlternating (geodesicSprayVec v) (canonicalSymplecticTwoForm g v.1)
              (fun _ ↦ Fin.removeNth i W j) = 0 := by
          change canonicalSymplecticForm g v.1 (geodesicSprayVec v) (Fin.removeNth i W j) = 0
          rw [interior_geodesicSpray_symplectic]
          exact neg_eq_zero.mpr
            (kineticEnergyDiff_eq_zero_of_isMassShellTangent g (hW (i.succAbove j)))
        rw [hdE, mul_zero, zero_mul]
      rw [hinner0, mul_zero]
    rw [hL_alpha, hvanish, sub_zero]; ring

/-- **Corollary 12 (`L_m ⌟ ω_m = L_m ⌟ (L_m ⌟ vol_m) = 0`, line 673)**:
Contracting the mass-shell Cartan `2(k + 1)`-form `ω_m = L_m ⌟ vol_m` a second time with `L_m`
vanishes identically by skew-symmetry (`AlternatingMap.curryLeft_same`). -/
theorem interior_geodesicSpray_massShellCartanForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m : ℝ) (v : TotalSpace E (TangentSpace I (M := M))) (k : ℕ) :
    interiorAlternating (geodesicSprayVec v)
      (massShellCartanForm (n := k + 1) g m v) = 0 :=
  (massShellVolumeForm (n := k + 1) g m v).curryLeft_same (geodesicSprayVec v)

/-- The tangent submodule `T_v U^m M = {W ∈ T_v TM | g(v, i_v K_v W) = 0}` of double tangent
vectors tangent to the mass-shell bundle `U^m M` (Section 3.1, line 570). -/
@[expose] def massShellTangentSubmodule
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (v : TotalSpace E (TangentSpace I (M := M))) :
    Submodule ℝ (DoubleTangentVec (I := I) v.1) where
  carrier := {W | IsMassShellTangent g v W}
  zero_mem' := by
    change g v.1 v.2 (0 : TangentSpace I v.1) = 0
    simp
  add_mem' {W₁ W₂} h₁ h₂ := by
    change g v.1 v.2 (W₁ + W₂).connVec = 0
    rw [doubleTangentVec_add_connVec, map_add, h₁, h₂, add_zero]
  smul_mem' r {W} hW := by
    change g v.1 v.2 (r • W).connVec = 0
    rw [doubleTangentVec_smul_connVec, map_smul, smul_eq_mul]
    exact mul_eq_zero.mpr (Or.inr hW)

/-- The geodesic spray `L_m` as a tangent vector field on `U^m M` (`L_m(v) ∈ T_v U^m M`). -/
@[expose] def geodesicSprayMassShellVec
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℝ}
    (v : MassShellBundle τ_or m) : massShellTangentSubmodule g v.1 :=
  ⟨geodesicSprayVec v.1, geodesicSprayVec_isMassShellTangent g v.1⟩

/-- An `r`-form field on the mass-shell bundle `U^m M`, assigning to each `v ∈ U^m M` an
alternating `r`-form on `T_v U^m M`. -/
abbrev MassShellFormField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_or : TimeOrientation g) (m : ℝ) (r : ℕ) : Type _ :=
  ∀ v : MassShellBundle τ_or m, massShellTangentSubmodule g v.1 [⋀^Fin r]→ₗ[ℝ] ℝ

/-- Pointwise interior product `X ⌟ η` of a vector field `X` with an `(r + 1)`-form field `η` on
`U^m M`. -/
@[expose] def interiorMassShellForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ_or : TimeOrientation g} {m : ℝ} {r : ℕ}
    (X : ∀ v : MassShellBundle τ_or m, massShellTangentSubmodule g v.1)
    (η : MassShellFormField g τ_or m (r + 1)) : MassShellFormField g τ_or m r :=
  fun v ↦ interiorAlternating (X v) (η v)

/-- Pullback `α_m` of the tautological `1`-form `α` to `U^m M` (Section 3.1, line 629). -/
@[expose] def tautologicalMassShellOneFormField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_or : TimeOrientation g) (m : ℝ) : MassShellFormField g τ_or m 1 :=
  fun v ↦ (tautologicalOneForm g v.1).compLinearMap (massShellTangentSubmodule g v.1).subtype

/-- Pullback `dα_m` of the canonical symplectic `2`-form `dα` to `U^m M` (line 629). -/
@[expose] def symplecticMassShellTwoFormField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_or : TimeOrientation g) (m : ℝ) : MassShellFormField g τ_or m 2 :=
  fun v ↦ (canonicalSymplecticTwoForm g v.1.1).compLinearMap
    (massShellTangentSubmodule g v.1).subtype

/-- Exterior power `(dα_m)^r` on `U^m M`. -/
@[expose] def symplecticMassShellPowFormField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_or : TimeOrientation g) (m : ℝ) (r : ℕ) : MassShellFormField g τ_or m (2 * r) :=
  fun v ↦ (symplecticPowForm g v.1.1 r).compLinearMap (massShellTangentSubmodule g v.1).subtype

/-- On `T(U^m M)`, `L_m ⌟ dα_m = -dE|_{T(U^m M)} = 0` (`main.tex:670`). -/
theorem interior_geodesicSpray_symplecticMassShellTwoFormField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_or : TimeOrientation g) (m : ℝ) :
    interiorMassShellForm (geodesicSprayMassShellVec g)
      (symplecticMassShellTwoFormField g τ_or m) = 0 := by
  ext v W
  change canonicalSymplecticForm g v.1.1 (geodesicSprayVec v.1) (W 0).1 = 0
  rw [interior_geodesicSpray_symplectic,
    kineticEnergyDiff_eq_zero_of_isMassShellTangent g (W 0).2, neg_zero]

/-- The mass-shell volume `(2n + 1)`-form field `vol_m = c_m α_m ∧ (dα_m)^n` on `U^m M`
(Proposition 11, line 629). -/
@[expose] def massShellVolumeFormField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_or : TimeOrientation g) (m : ℝ) : MassShellFormField g τ_or m (2 * n + 1) :=
  fun v ↦ (massShellVolumeForm g m v.1).compLinearMap (massShellTangentSubmodule g v.1).subtype

/-- The mass-shell Cartan `2n`-form field `ω_m = L_m ⌟ vol_m` on `U^m M`
(Section 3.1, line 661). -/
@[expose] def massShellCartanFormField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ_or : TimeOrientation g) (m : ℝ) : MassShellFormField g τ_or m (2 * n) :=
  interiorMassShellForm (geodesicSprayMassShellVec g) (massShellVolumeFormField g τ_or m)


end MassShellGeometry

end Papers.arxiv_2403_12270
