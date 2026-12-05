module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "When are
   Lossy Energy Storage Optimization Models Convex?", arXiv:2403.14010 (v2),
   https://arxiv.org/abs/2403.14010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2403_14010.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Lossy Energy Storage Dynamics, Invertibility, and Convexity Properties

Formalization of the discrete-time lossy energy storage system dynamics, the explicit matrix
inverse identity $A^{-1} = \frac{1}{\Delta}(I - \lambda L)$, the equivalence between recursive
and matrix-vector state-of-charge evolutions, the concavity and invertibility of the power-to-energy
mapping $\phi$ together with the explicit formula and convexity of $\phi^{-1}$, and the convexity
special cases and nonconvexity counterexample for the feasible power profile set $\mathbb{U}$.

## Main declarations

* `Papers.«arxiv-2403.14010».storageMatrix_mul_inv`,
  `Papers.«arxiv-2403.14010».storageMatrixInv_mul_self`,
  `Papers.«arxiv-2403.14010».isUnit_storageMatrix`,
  `Papers.«arxiv-2403.14010».inv_storageMatrix`,
  `Papers.«arxiv-2403.14010».storageMatrix_nonneg`: invertibility, explicit inverse, and
  entrywise nonnegativity of the accumulation matrix $A$.
* `Papers.«arxiv-2403.14010».stateTrajectory_succ_eq_powerToEnergy`: equivalence of the recursive
  dynamics and closed-form power-to-energy mapping $\phi$.
* `Papers.«arxiv-2403.14010».concaveOn_powerEfficiencyMap`,
  `Papers.«arxiv-2403.14010».convexOn_powerEfficiencyInv`,
  `Papers.«arxiv-2403.14010».powerEfficiencyInv_left_inv`,
  `Papers.«arxiv-2403.14010».powerEfficiencyInv_right_inv`: concavity, convexity, and mutual
  invertibility of the coordinate-wise efficiency maps $f$ and $g$.
* `Papers.«arxiv-2403.14010».concaveOn_powerToEnergy`,
  `Papers.«arxiv-2403.14010».energyToPower_left_inv`,
  `Papers.«arxiv-2403.14010».energyToPower_right_inv`,
  `Papers.«arxiv-2403.14010».powerEnergyEquiv`,
  `Papers.«arxiv-2403.14010».convexOn_energyToPower`: concavity and bijectivity of $\phi$ and
  convexity of $\phi^{-1}$.
* `Papers.«arxiv-2403.14010».convex_feasiblePowerSet_of_lossless`,
  `Papers.«arxiv-2403.14010».convex_feasiblePowerSet_nonneg`,
  `Papers.«arxiv-2403.14010».convex_feasiblePowerSet_nonpos`,
  `Papers.«arxiv-2403.14010».not_convex_feasiblePowerSet_fig1`: convexity of $\mathbb{U}$ under
  lossless, charging-only, or discharging-only operation, and nonconvexity in general.

## Source correspondence

* Source: Feras Al Taha and Eilyan Bitar, *When are Lossy Energy Storage Optimization Models
  Convex?*, `arXiv:2403.14010v2`, Sections II–III (`Formulation.tex`, `Reformulation.tex`).
* Equations `(1)`–`(3)` and `(6)`, Section II convexity remarks and Figure 1, and Theorem 1
  (`lem:phi`).
-/

public section

namespace Papers.arxiv_2403_14010

open scoped Matrix

noncomputable section

/-! ### Storage accumulation matrix inversion and entrywise nonnegativity -/

/-- Entrywise nonnegativity of the storage accumulation matrix $A_{ij} = \Delta \lambda^{i-j}$
for $\Delta \ge 0$ and $\lambda \ge 0$. -/
theorem storageMatrix_nonneg {T : ℕ} {Δ lam : ℝ} (hΔ : 0 ≤ Δ) (hlam : 0 ≤ lam) (i j : Fin T) :
    0 ≤ storageMatrix T Δ lam i j := by
  rw [storageMatrix_apply]
  split_ifs with hji
  · exact mul_nonneg hΔ (pow_nonneg hlam _)
  · exact le_rfl

/-- Right inverse identity $A A^{-1} = I$ for the storage accumulation matrix $A$ and
$A^{-1} = \frac{1}{\Delta}(I - \lambda L)$ when $\Delta \neq 0$. -/
theorem storageMatrix_mul_inv {T : ℕ} {Δ lam : ℝ} (hΔ : Δ ≠ 0) :
    storageMatrix T Δ lam * storageMatrixInv T Δ lam = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ k : Fin T, storageMatrix T Δ lam i k * storageMatrixInv T Δ lam k j) =
        (1 / Δ) * (storageMatrix T Δ lam i j -
          lam * ∑ k : Fin T,
            storageMatrix T Δ lam i k * (if (k : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0)) := by
    have hterm : ∀ k : Fin T,
        storageMatrix T Δ lam i k * storageMatrixInv T Δ lam k j =
          (1 / Δ) * (storageMatrix T Δ lam i k * (if k = j then (1 : ℝ) else 0) -
            lam * (storageMatrix T Δ lam i k *
              (if (k : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0))) := by
      intro k
      rw [storageMatrixInv_apply]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]
  by_cases hj1 : (j : ℕ) + 1 < T
  · let j1 : Fin T := ⟨(j : ℕ) + 1, hj1⟩
    have hj1_val : (j1 : ℕ) = (j : ℕ) + 1 := rfl
    have hshift :
        (∑ k : Fin T, storageMatrix T Δ lam i k * (if (k : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0)) =
          storageMatrix T Δ lam i j1 := by
      have heq : ∀ k : Fin T, ((k : ℕ) = (j : ℕ) + 1) ↔ k = j1 := by
        intro k
        simp only [Fin.ext_iff, hj1_val]
      simp_rw [heq, mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hshift]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
    · have h1 : ¬ j ≤ i := not_le.mpr hij
      have h2 : ¬ j1 ≤ i := not_le.mpr (by rw [Fin.lt_def, hj1_val]; omega)
      have hne : i ≠ j := fun h ↦ by simp [h] at hij
      simp only [storageMatrix_apply, h1, h2, hne, ite_false, mul_zero, sub_zero]
    · have heq : i = j := Fin.ext hij
      have h2 : ¬ j1 ≤ j := not_le.mpr (by rw [Fin.lt_def, hj1_val]; omega)
      subst heq
      simp only [storageMatrix_apply, le_rfl, h2, ite_true, ite_false, Nat.sub_self, pow_zero,
        mul_one, mul_zero, sub_zero]
      exact one_div_mul_cancel hΔ
    · have h1 : j ≤ i := le_of_lt hji
      have h2 : j1 ≤ i := by rw [Fin.le_def, hj1_val]; omega
      have hne : i ≠ j := fun h ↦ by simp [h] at hji
      have hexp : (i : ℕ) - (j : ℕ) = ((i : ℕ) - (j1 : ℕ)) + 1 := by
        rw [hj1_val]; omega
      simp only [storageMatrix_apply, h1, h2, ite_true, ite_false, hne]
      rw [hexp, pow_succ']
      ring
  · have hshift :
        (∑ k : Fin T, storageMatrix T Δ lam i k * (if (k : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0)) =
          0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [hne]
    rw [hshift]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
    · have h1 : ¬ j ≤ i := not_le.mpr hij
      have hne : i ≠ j := fun h ↦ by simp [h] at hij
      simp only [storageMatrix_apply, h1, hne, ite_false, mul_zero, sub_zero]
    · have heq : i = j := Fin.ext hij
      subst heq
      simp only [storageMatrix_apply, le_rfl, ite_true, Nat.sub_self, pow_zero, mul_one,
        mul_zero, sub_zero]
      exact one_div_mul_cancel hΔ
    · exfalso
      have : (i : ℕ) < T := i.isLt
      omega

/-- Left inverse identity $A^{-1} A = I$ for the storage accumulation matrix $A$ and
$A^{-1} = \frac{1}{\Delta}(I - \lambda L)$ when $\Delta \neq 0$. -/
theorem storageMatrixInv_mul_self {T : ℕ} {Δ lam : ℝ} (hΔ : Δ ≠ 0) :
    storageMatrixInv T Δ lam * storageMatrix T Δ lam = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ k : Fin T, storageMatrixInv T Δ lam i k * storageMatrix T Δ lam k j) =
        (1 / Δ) * (storageMatrix T Δ lam i j -
          lam * ∑ k : Fin T,
            (if (i : ℕ) = (k : ℕ) + 1 then (1 : ℝ) else 0) * storageMatrix T Δ lam k j) := by
    have hterm : ∀ k : Fin T,
        storageMatrixInv T Δ lam i k * storageMatrix T Δ lam k j =
          (1 / Δ) * ((if i = k then (1 : ℝ) else 0) * storageMatrix T Δ lam k j -
            lam * ((if (i : ℕ) = (k : ℕ) + 1 then (1 : ℝ) else 0) *
              storageMatrix T Δ lam k j)) := by
      intro k
      rw [storageMatrixInv_apply]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      boole_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum]
  by_cases hi0 : 0 < (i : ℕ)
  · let i0 : Fin T := ⟨(i : ℕ) - 1, by omega⟩
    have hi0_val : (i0 : ℕ) = (i : ℕ) - 1 := rfl
    have hshift :
        (∑ k : Fin T, (if (i : ℕ) = (k : ℕ) + 1 then (1 : ℝ) else 0) * storageMatrix T Δ lam k j) =
          storageMatrix T Δ lam i0 j := by
      have heq : ∀ k : Fin T, ((i : ℕ) = (k : ℕ) + 1) ↔ k = i0 := by
        intro k
        simp only [Fin.ext_iff, hi0_val]
        omega
      simp_rw [heq, boole_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hshift]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
    · have h1 : ¬ j ≤ i := not_le.mpr hij
      have h2 : ¬ j ≤ i0 := not_le.mpr (by rw [Fin.lt_def, hi0_val]; omega)
      have hne : i ≠ j := fun h ↦ by simp [h] at hij
      simp only [storageMatrix_apply, h1, h2, hne, ite_false, mul_zero, sub_zero]
    · have heq : i = j := Fin.ext hij
      have h2 : ¬ j ≤ i0 := not_le.mpr (by rw [Fin.lt_def, hi0_val]; omega)
      subst heq
      simp only [storageMatrix_apply, le_rfl, h2, ite_true, ite_false, Nat.sub_self, pow_zero,
        mul_one, mul_zero, sub_zero]
      exact one_div_mul_cancel hΔ
    · have h1 : j ≤ i := le_of_lt hji
      have h2 : j ≤ i0 := by rw [Fin.le_def, hi0_val]; omega
      have hne : i ≠ j := fun h ↦ by simp [h] at hji
      have hexp : (i : ℕ) - (j : ℕ) = ((i0 : ℕ) - (j : ℕ)) + 1 := by
        rw [hi0_val]; omega
      simp only [storageMatrix_apply, h1, h2, ite_true, ite_false, hne]
      rw [hexp, pow_succ']
      ring
  · have hshift :
        (∑ k : Fin T, (if (i : ℕ) = (k : ℕ) + 1 then (1 : ℝ) else 0) * storageMatrix T Δ lam k j) =
          0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
      simp [hne]
    rw [hshift]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
    · have h1 : ¬ j ≤ i := not_le.mpr hij
      have hne : i ≠ j := fun h ↦ by simp [h] at hij
      simp only [storageMatrix_apply, h1, hne, ite_false, mul_zero, sub_zero]
    · have heq : i = j := Fin.ext hij
      subst heq
      simp only [storageMatrix_apply, le_rfl, ite_true, Nat.sub_self, pow_zero, mul_one,
        mul_zero, sub_zero]
      exact one_div_mul_cancel hΔ
    · omega

/-- The storage accumulation matrix $A$ is a unit whenever $\Delta \neq 0$. -/
theorem isUnit_storageMatrix {T : ℕ} {Δ lam : ℝ} (hΔ : Δ ≠ 0) :
    IsUnit (storageMatrix T Δ lam) :=
  ⟨⟨storageMatrix T Δ lam, storageMatrixInv T Δ lam,
    storageMatrix_mul_inv hΔ, storageMatrixInv_mul_self hΔ⟩, rfl⟩

/-- The matrix inverse of the storage accumulation matrix $A$ equals
$A^{-1} = \frac{1}{\Delta}(I - \lambda L)$ when $\Delta \neq 0$. -/
theorem inv_storageMatrix {T : ℕ} {Δ lam : ℝ} (hΔ : Δ ≠ 0) :
    (storageMatrix T Δ lam)⁻¹ = storageMatrixInv T Δ lam :=
  Matrix.inv_eq_right_inv (storageMatrix_mul_inv hΔ)

/-! ### Equivalence of recursive dynamics and power-to-energy map -/

private theorem stateTrajectory_nat_succ_eq_powerToEnergy {T : ℕ}
    (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) :
    ∀ (n : ℕ) (hn : n < T),
      stateTrajectory Δ ηc ηd lam x0 u (⟨n, hn⟩ : Fin T).succ =
        powerToEnergy Δ ηc ηd lam x0 u ⟨n, hn⟩
  | 0, h0 => by
    let t0 : Fin T := ⟨0, h0⟩
    change stateTrajectory Δ ηc ηd lam x0 u t0.succ = powerToEnergy Δ ηc ηd lam x0 u t0
    have ht0_val : (t0 : ℕ) = 0 := rfl
    have hcast : t0.castSucc = (0 : Fin (T + 1)) := rfl
    rw [stateTrajectory_succ, hcast, stateTrajectory_zero, powerToEnergy_apply,
      Matrix.mulVec, dotProduct]
    have hsum :
        (∑ j : Fin T, storageMatrix T Δ lam t0 j * powerEfficiencyMap ηc ηd u j) =
          Δ * powerEfficiencyMap ηc ηd u t0 := by
      have hterm : ∀ j : Fin T,
          storageMatrix T Δ lam t0 j * powerEfficiencyMap ηc ηd u j =
            if j = t0 then Δ * powerEfficiencyMap ηc ηd u t0 else 0 := by
        intro j
        by_cases hj : j = t0
        · subst hj
          simp [storageMatrix_apply]
        · have hnle : ¬ j ≤ t0 := by
            intro hle
            apply hj
            ext
            rw [ht0_val]
            exact Nat.le_zero.mp hle
          simp [hj, storageMatrix_apply, hnle]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, powerEfficiencyMap_apply, ht0_val]
    simp only [zero_add, pow_one]
    ring
  | k + 1, hk1 => by
    have hk : k < T := Nat.lt_of_succ_lt hk1
    let t : Fin T := ⟨k + 1, hk1⟩
    let t' : Fin T := ⟨k, hk⟩
    change stateTrajectory Δ ηc ηd lam x0 u t.succ = powerToEnergy Δ ηc ηd lam x0 u t
    have ht_val : (t : ℕ) = k + 1 := rfl
    have ht'_val : (t' : ℕ) = k := rfl
    have hcast : t.castSucc = t'.succ := rfl
    rw [stateTrajectory_succ, hcast,
      stateTrajectory_nat_succ_eq_powerToEnergy Δ ηc ηd lam x0 u k hk,
      powerToEnergy_apply, powerToEnergy_apply, Matrix.mulVec, dotProduct, Matrix.mulVec,
      dotProduct]
    have hsum_split :
        (∑ j : Fin T, storageMatrix T Δ lam t j * powerEfficiencyMap ηc ηd u j) =
          lam * (∑ j : Fin T, storageMatrix T Δ lam t' j * powerEfficiencyMap ηc ηd u j) +
            Δ * powerEfficiencyMap ηc ηd u t := by
      have hsplit : ∀ j : Fin T,
          storageMatrix T Δ lam t j * powerEfficiencyMap ηc ηd u j =
            lam * (storageMatrix T Δ lam t' j * powerEfficiencyMap ηc ηd u j) +
              (if j = t then Δ * powerEfficiencyMap ηc ηd u t else 0) := by
        intro j
        by_cases hjt : j = t
        · subst hjt
          have hnle : ¬ t ≤ t' := not_le.mpr (by rw [Fin.lt_def, ht_val, ht'_val]; omega)
          simp only [storageMatrix_apply, le_rfl, hnle, ite_true, ite_false, Nat.sub_self, pow_zero,
            mul_one]
          ring
        · have hj_iff : j ≤ t ↔ j ≤ t' := by
            simp only [Fin.le_def, ht_val, ht'_val]
            have : (j : ℕ) ≠ k + 1 := fun h ↦ hjt (Fin.ext (h.trans ht_val.symm))
            omega
          by_cases hle : j ≤ t'
          · have hle' : j ≤ t := hj_iff.mpr hle
            have hexp : (t : ℕ) - (j : ℕ) = ((t' : ℕ) - (j : ℕ)) + 1 := by
              rw [ht_val, ht'_val]
              omega
            simp only [storageMatrix_apply, hle, hle', ite_true, ite_false, hjt]
            rw [hexp, pow_succ']
            ring
          · have hle' : ¬ j ≤ t := fun h ↦ hle (hj_iff.mp h)
            simp [storageMatrix_apply, hle, hle', hjt]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [hsum_split, powerEfficiencyMap_apply, ht_val, ht'_val, pow_succ']
    ring

/-- Equivalence of the recursive state-of-charge trajectory $x_{t+1}$ and the closed-form
matrix-vector power-to-energy mapping $\phi(u)_t$. -/
theorem stateTrajectory_succ_eq_powerToEnergy {T : ℕ}
    (Δ ηc ηd lam x0 : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    stateTrajectory Δ ηc ηd lam x0 u t.succ = powerToEnergy Δ ηc ηd lam x0 u t :=
  stateTrajectory_nat_succ_eq_powerToEnergy Δ ηc ηd lam x0 u t.1 t.2

/-! ### Concavity, convexity, and invertibility of efficiency maps and $\phi$ -/

private def scalarEff (ηc ηd x : ℝ) : ℝ :=
  ηc * max 0 x + (1 / ηd) * min 0 x

private def scalarEffInv (ηc ηd y : ℝ) : ℝ :=
  (1 / ηc) * max 0 y + ηd * min 0 y

private theorem scalarEff_eq_min {ηc ηd : ℝ} (hη : ηc ≤ 1 / ηd) (x : ℝ) :
    scalarEff ηc ηd x = min (ηc * x) ((1 / ηd) * x) := by
  unfold scalarEff
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, min_eq_left hx, mul_zero, add_zero, min_eq_left]
    exact mul_le_mul_of_nonneg_right hη hx
  · rw [max_eq_left hx, min_eq_right hx, mul_zero, zero_add, min_eq_right]
    exact mul_le_mul_of_nonpos_right hη hx

private theorem scalarEffInv_eq_max {ηc ηd : ℝ} (hη : ηd ≤ 1 / ηc) (y : ℝ) :
    scalarEffInv ηc ηd y = max ((1 / ηc) * y) (ηd * y) := by
  unfold scalarEffInv
  rcases le_total 0 y with hy | hy
  · rw [max_eq_right hy, min_eq_left hy, mul_zero, add_zero, max_eq_left]
    exact mul_le_mul_of_nonneg_right hη hy
  · rw [max_eq_left hy, min_eq_right hy, mul_zero, zero_add, max_eq_right]
    exact mul_le_mul_of_nonpos_right hη hy

private theorem scalarEffInv_left_inv {ηc ηd : ℝ} (hηc : 0 < ηc) (hηd : 0 < ηd) (x : ℝ) :
    scalarEffInv ηc ηd (scalarEff ηc ηd x) = x := by
  unfold scalarEff scalarEffInv
  rcases le_total 0 x with hx | hx
  · have hmul : 0 ≤ ηc * x := mul_nonneg hηc.le hx
    rw [max_eq_right hx, min_eq_left hx, mul_zero, add_zero, max_eq_right hmul, min_eq_left hmul,
      mul_zero, add_zero, ← mul_assoc, one_div_mul_cancel hηc.ne', one_mul]
  · have hmul : (1 / ηd) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hηd.le) hx
    rw [max_eq_left hx, min_eq_right hx, mul_zero, zero_add, max_eq_left hmul, min_eq_right hmul,
      mul_zero, zero_add, ← mul_assoc, mul_one_div_cancel hηd.ne', one_mul]

private theorem scalarEffInv_right_inv {ηc ηd : ℝ} (hηc : 0 < ηc) (hηd : 0 < ηd) (y : ℝ) :
    scalarEff ηc ηd (scalarEffInv ηc ηd y) = y := by
  unfold scalarEff scalarEffInv
  rcases le_total 0 y with hy | hy
  · have hmul : 0 ≤ (1 / ηc) * y := mul_nonneg (one_div_nonneg.mpr hηc.le) hy
    rw [max_eq_right hy, min_eq_left hy, mul_zero, add_zero, max_eq_right hmul, min_eq_left hmul,
      mul_zero, add_zero, ← mul_assoc, mul_one_div_cancel hηc.ne', one_mul]
  · have hmul : ηd * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hηd.le hy
    rw [max_eq_left hy, min_eq_right hy, mul_zero, zero_add, max_eq_left hmul, min_eq_right hmul,
      mul_zero, zero_add, ← mul_assoc, one_div_mul_cancel hηd.ne', one_mul]

/-- Coordinate-wise concavity of the nonlinear efficiency map
$f(u) = \eta^c u^+ + (1 / \eta^d) u^-$ when $0 < \eta^c \le 1 / \eta^d$. -/
theorem concaveOn_powerEfficiencyMap {ι : Type*} {ηc ηd : ℝ}
    (_hηc : 0 < ηc) (_hηd : 0 < ηd) (hη : ηc ≤ 1 / ηd) :
    ConcaveOn ℝ Set.univ (powerEfficiencyMap (ι := ι) ηc ηd) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, powerEfficiencyMap_apply]
  change a * scalarEff ηc ηd (u i) + b * scalarEff ηc ηd (v i) ≤
    scalarEff ηc ηd (a * u i + b * v i)
  have htarget :
      scalarEff ηc ηd (a * u i + b * v i) =
        min (ηc * (a * u i + b * v i)) ((1 / ηd) * (a * u i + b * v i)) :=
    scalarEff_eq_min hη _
  rw [htarget]
  apply le_min
  · have hu : scalarEff ηc ηd (u i) ≤ ηc * u i := by
      rw [scalarEff_eq_min hη]; exact min_le_left _ _
    have hv : scalarEff ηc ηd (v i) ≤ ηc * v i := by
      rw [scalarEff_eq_min hη]; exact min_le_left _ _
    nlinarith
  · have hu : scalarEff ηc ηd (u i) ≤ (1 / ηd) * u i := by
      rw [scalarEff_eq_min hη]; exact min_le_right _ _
    have hv : scalarEff ηc ηd (v i) ≤ (1 / ηd) * v i := by
      rw [scalarEff_eq_min hη]; exact min_le_right _ _
    nlinarith

/-- Coordinate-wise convexity of the inverse efficiency map
$g(v) = (1 / \eta^c) v^+ + \eta^d v^-$ when $0 < \eta^d \le 1 / \eta^c$. -/
theorem convexOn_powerEfficiencyInv {ι : Type*} {ηc ηd : ℝ}
    (_hηc : 0 < ηc) (_hηd : 0 < ηd) (hη : ηd ≤ 1 / ηc) :
    ConvexOn ℝ Set.univ (powerEfficiencyInv (ι := ι) ηc ηd) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, powerEfficiencyInv_apply]
  change scalarEffInv ηc ηd (a * u i + b * v i) ≤
    a * scalarEffInv ηc ηd (u i) + b * scalarEffInv ηc ηd (v i)
  have htarget :
      scalarEffInv ηc ηd (a * u i + b * v i) =
        max ((1 / ηc) * (a * u i + b * v i)) (ηd * (a * u i + b * v i)) :=
    scalarEffInv_eq_max hη _
  rw [htarget]
  apply max_le
  · have hu : (1 / ηc) * u i ≤ scalarEffInv ηc ηd (u i) := by
      rw [scalarEffInv_eq_max hη]; exact le_max_left _ _
    have hv : (1 / ηc) * v i ≤ scalarEffInv ηc ηd (v i) := by
      rw [scalarEffInv_eq_max hη]; exact le_max_left _ _
    nlinarith
  · have hu : ηd * u i ≤ scalarEffInv ηc ηd (u i) := by
      rw [scalarEffInv_eq_max hη]; exact le_max_right _ _
    have hv : ηd * v i ≤ scalarEffInv ηc ηd (v i) := by
      rw [scalarEffInv_eq_max hη]; exact le_max_right _ _
    nlinarith

/-- Left inverse identity $g(f(u)) = u$ for the efficiency maps when $\eta^c, \eta^d > 0$. -/
theorem powerEfficiencyInv_left_inv {ι : Type*} {ηc ηd : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (u : ι → ℝ) :
    powerEfficiencyInv ηc ηd (powerEfficiencyMap ηc ηd u) = u := by
  ext i
  simp only [powerEfficiencyInv_apply, powerEfficiencyMap_apply]
  exact scalarEffInv_left_inv hηc hηd (u i)

/-- Right inverse identity $f(g(v)) = v$ for the efficiency maps when $\eta^c, \eta^d > 0$. -/
theorem powerEfficiencyInv_right_inv {ι : Type*} {ηc ηd : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (v : ι → ℝ) :
    powerEfficiencyMap ηc ηd (powerEfficiencyInv ηc ηd v) = v := by
  ext i
  simp only [powerEfficiencyMap_apply, powerEfficiencyInv_apply]
  exact scalarEffInv_right_inv hηc hηd (v i)

/-- Coordinate-wise concavity of the power-to-energy profile mapping
$\phi(u) = A f(u) + b$ for $\Delta \ge 0$, $\lambda \ge 0$, and $0 < \eta^c \le 1 / \eta^d$. -/
theorem concaveOn_powerToEnergy {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : 0 ≤ Δ) (hlam : 0 ≤ lam) (hηc : 0 < ηc) (hηd : 0 < ηd) (hη : ηc ≤ 1 / ηd) :
    ConcaveOn ℝ Set.univ (powerToEnergy (T := T) Δ ηc ηd lam x0) := by
  have hf := concaveOn_powerEfficiencyMap (ι := Fin T) hηc hηd hη
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, powerToEnergy_apply, Matrix.mulVec,
    dotProduct]
  have hsum :
      a * (∑ j : Fin T, storageMatrix T Δ lam i j * powerEfficiencyMap ηc ηd u j) +
        b * (∑ j : Fin T, storageMatrix T Δ lam i j * powerEfficiencyMap ηc ηd v j) ≤
        ∑ j : Fin T, storageMatrix T Δ lam i j * powerEfficiencyMap ηc ηd (a • u + b • v) j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hA : 0 ≤ storageMatrix T Δ lam i j := storageMatrix_nonneg hΔ hlam i j
    have hfj := hf.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfj
    calc
      a * (storageMatrix T Δ lam i j * powerEfficiencyMap ηc ηd u j) +
          b * (storageMatrix T Δ lam i j * powerEfficiencyMap ηc ηd v j) =
        storageMatrix T Δ lam i j *
          (a * powerEfficiencyMap ηc ηd u j + b * powerEfficiencyMap ηc ηd v j) := by ring
      _ ≤ storageMatrix T Δ lam i j * powerEfficiencyMap ηc ηd (a • u + b • v) j :=
        mul_le_mul_of_nonneg_left hfj hA
  have hoff :
      a * (lam ^ ((i : ℕ) + 1) * x0) + b * (lam ^ ((i : ℕ) + 1) * x0) =
        lam ^ ((i : ℕ) + 1) * x0 := by
    linear_combination lam ^ ((i : ℕ) + 1) * x0 * hab
  linarith

/-- Left inverse identity $\phi^{-1}(\phi(u)) = u$ when $\Delta \neq 0$ and
$\eta^c, \eta^d > 0$. -/
theorem energyToPower_left_inv {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (u : Fin T → ℝ) :
    energyToPower Δ ηc ηd lam x0 (powerToEnergy Δ ηc ηd lam x0 u) = u := by
  rw [energyToPower_def, powerToEnergy_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
    storageMatrixInv_mul_self hΔ, Matrix.one_mulVec, powerEfficiencyInv_left_inv hηc hηd]

/-- Right inverse identity $\phi(\phi^{-1}(x)) = x$ when $\Delta \neq 0$ and
$\eta^c, \eta^d > 0$. -/
theorem energyToPower_right_inv {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (x : Fin T → ℝ) :
    powerToEnergy Δ ηc ηd lam x0 (energyToPower Δ ηc ηd lam x0 x) = x := by
  rw [powerToEnergy_def, energyToPower_def, powerEfficiencyInv_right_inv hηc hηd,
    Matrix.mulVec_mulVec, storageMatrix_mul_inv hΔ, Matrix.one_mulVec, sub_add_cancel]

/-- Bijection $\phi : \mathbb{R}^T \simeq \mathbb{R}^T$ between power profiles and energy
profiles when $\Delta \neq 0$ and $\eta^c, \eta^d > 0$. -/
def powerEnergyEquiv {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) :
    (Fin T → ℝ) ≃ (Fin T → ℝ) where
  toFun := powerToEnergy Δ ηc ηd lam x0
  invFun := energyToPower Δ ηc ηd lam x0
  left_inv := energyToPower_left_inv hΔ hηc hηd
  right_inv := energyToPower_right_inv hΔ hηc hηd

@[simp]
theorem powerEnergyEquiv_apply {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (u : Fin T → ℝ) :
    powerEnergyEquiv (lam := lam) (x0 := x0) hΔ hηc hηd u =
      powerToEnergy Δ ηc ηd lam x0 u := by
  simp [powerEnergyEquiv]

@[simp]
theorem powerEnergyEquiv_symm_apply {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (x : Fin T → ℝ) :
    (powerEnergyEquiv (lam := lam) (x0 := x0) hΔ hηc hηd).symm x =
      energyToPower Δ ηc ηd lam x0 x := by
  simp [powerEnergyEquiv]

/-- Coordinate-wise convexity of the energy-to-power inverse mapping
$\phi^{-1}(x) = g(A^{-1}(x - b))$ when $\Delta \neq 0$ and $0 < \eta^d \le 1 / \eta^c$. -/
theorem convexOn_energyToPower {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (_hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (hη : ηd ≤ 1 / ηc) :
    ConvexOn ℝ Set.univ (energyToPower (T := T) Δ ηc ηd lam x0) := by
  have hg := convexOn_powerEfficiencyInv (ι := Fin T) hηc hηd hη
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [energyToPower_def, energyToPower_def, energyToPower_def]
  have haff :
      storageMatrixInv T Δ lam *ᵥ (a • x + b • y - storageOffset T lam x0) =
        a • (storageMatrixInv T Δ lam *ᵥ (x - storageOffset T lam x0)) +
          b • (storageMatrixInv T Δ lam *ᵥ (y - storageOffset T lam x0)) := by
    have hvec :
        a • x + b • y - storageOffset T lam x0 =
          a • (x - storageOffset T lam x0) + b • (y - storageOffset T lam x0) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination storageOffset T lam x0 i * hab
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [haff]
  exact hg.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-! ### Convexity special cases and nonconvexity counterexample for $\mathbb{U}$ -/

/-- Affine reduction of $\phi(u)$ for a lossless energy storage system ($\eta^c = \eta^d = 1$). -/
theorem powerToEnergy_of_lossless {T : ℕ} (Δ lam x0 : ℝ) (u : Fin T → ℝ) :
    powerToEnergy Δ 1 1 lam x0 u = storageMatrix T Δ lam *ᵥ u + storageOffset T lam x0 := by
  rw [powerToEnergy_def, powerEfficiencyMap_def]
  simp [vecPosPart_add_vecNegPart]

/-- Affine reduction of $\phi(u)$ for charging-only power profiles ($u \ge 0$). -/
theorem powerToEnergy_of_nonneg {T : ℕ} (Δ ηc ηd lam x0 : ℝ) {u : Fin T → ℝ} (hu : 0 ≤ u) :
    powerToEnergy Δ ηc ηd lam x0 u =
      storageMatrix T Δ lam *ᵥ (ηc • u) + storageOffset T lam x0 := by
  rw [powerToEnergy_def, powerEfficiencyMap_def, vecPosPart_of_nonneg hu, vecNegPart_of_nonneg hu]
  simp

/-- Affine reduction of $\phi(u)$ for discharging-only power profiles ($u \le 0$). -/
theorem powerToEnergy_of_nonpos {T : ℕ} (Δ ηc ηd lam x0 : ℝ) {u : Fin T → ℝ} (hu : u ≤ 0) :
    powerToEnergy Δ ηc ηd lam x0 u =
      storageMatrix T Δ lam *ᵥ ((1 / ηd) • u) + storageOffset T lam x0 := by
  rw [powerToEnergy_def, powerEfficiencyMap_def, vecPosPart_of_nonpos hu, vecNegPart_of_nonpos hu]
  simp

private theorem convex_box_bounds {T : ℕ} (lo hi : Fin T → ℝ) :
    Convex ℝ {u : Fin T → ℝ | lo ≤ u ∧ u ≤ hi} := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlo : a * lo i + b * lo i ≤ a * u i + b * v i :=
      add_le_add (mul_le_mul_of_nonneg_left (hu.1 i) ha) (mul_le_mul_of_nonneg_left (hv.1 i) hb)
    have hid : a * lo i + b * lo i = lo i := by linear_combination lo i * hab
    simpa [hid] using hlo
  · have hhi : a * u i + b * v i ≤ a * hi i + b * hi i :=
      add_le_add (mul_le_mul_of_nonneg_left (hu.2 i) ha) (mul_le_mul_of_nonneg_left (hv.2 i) hb)
    have hid : a * hi i + b * hi i = hi i := by linear_combination hi i * hab
    simpa [hid] using hhi

/-- Convexity of the feasible power profile set $\mathbb{U}$ when the storage system is lossless
($\eta^c = \eta^d = 1$). -/
theorem convex_feasiblePowerSet_of_lossless {T : ℕ} (Δ lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) :
    Convex ℝ (feasiblePowerSet Δ 1 1 lam x0 xMin xMax uMin uMax) := by
  intro u hu v hv a b ha hb hab
  rw [mem_feasiblePowerSet_iff] at hu hv ⊢
  have hu_box := convex_box_bounds (-uMin) uMax ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ ha hb hab
  have hx_box := convex_box_bounds xMin xMax hu.2.2 hv.2.2 ha hb hab
  have hphi :
      powerToEnergy Δ 1 1 lam x0 (a • u + b • v) =
        a • powerToEnergy Δ 1 1 lam x0 u + b • powerToEnergy Δ 1 1 lam x0 v := by
    rw [powerToEnergy_of_lossless, powerToEnergy_of_lossless, powerToEnergy_of_lossless]
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -storageOffset T lam x0 i * hab
  rw [hphi]
  exact ⟨hu_box.1, hu_box.2, hx_box.1, hx_box.2⟩

/-- Convexity of the feasible power profile set $\mathbb{U}$ when restricted to charging-only
profiles ($u \ge 0$). -/
theorem convex_feasiblePowerSet_nonneg {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) :
    Convex ℝ (feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax ∩ {u | 0 ≤ u}) := by
  rintro u ⟨hu, hu0⟩ v ⟨hv, hv0⟩ a b ha hb hab
  rw [mem_feasiblePowerSet_iff] at hu hv
  have hnonneg : 0 ≤ a • u + b • v := fun i ↦
    add_nonneg (mul_nonneg ha (hu0 i)) (mul_nonneg hb (hv0 i))
  refine ⟨?_, hnonneg⟩
  rw [mem_feasiblePowerSet_iff]
  have hu_box := convex_box_bounds (-uMin) uMax ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ ha hb hab
  have hx_box := convex_box_bounds xMin xMax hu.2.2 hv.2.2 ha hb hab
  have hphi :
      powerToEnergy Δ ηc ηd lam x0 (a • u + b • v) =
        a • powerToEnergy Δ ηc ηd lam x0 u + b • powerToEnergy Δ ηc ηd lam x0 v := by
    rw [powerToEnergy_of_nonneg Δ ηc ηd lam x0 hnonneg,
      powerToEnergy_of_nonneg Δ ηc ηd lam x0 hu0,
      powerToEnergy_of_nonneg Δ ηc ηd lam x0 hv0,
      smul_add, smul_comm ηc a u, smul_comm ηc b v]
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -storageOffset T lam x0 i * hab
  rw [hphi]
  exact ⟨hu_box.1, hu_box.2, hx_box.1, hx_box.2⟩

/-- Convexity of the feasible power profile set $\mathbb{U}$ when restricted to discharging-only
profiles ($u \le 0$). -/
theorem convex_feasiblePowerSet_nonpos {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) :
    Convex ℝ (feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax ∩ {u | u ≤ 0}) := by
  rintro u ⟨hu, hu0⟩ v ⟨hv, hv0⟩ a b ha hb hab
  rw [mem_feasiblePowerSet_iff] at hu hv
  have hnonpos : a • u + b • v ≤ 0 := fun i ↦
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu0 i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv0 i))
  refine ⟨?_, hnonpos⟩
  rw [mem_feasiblePowerSet_iff]
  have hu_box := convex_box_bounds (-uMin) uMax ⟨hu.1, hu.2.1⟩ ⟨hv.1, hv.2.1⟩ ha hb hab
  have hx_box := convex_box_bounds xMin xMax hu.2.2 hv.2.2 ha hb hab
  have hphi :
      powerToEnergy Δ ηc ηd lam x0 (a • u + b • v) =
        a • powerToEnergy Δ ηc ηd lam x0 u + b • powerToEnergy Δ ηc ηd lam x0 v := by
    rw [powerToEnergy_of_nonpos Δ ηc ηd lam x0 hnonpos,
      powerToEnergy_of_nonpos Δ ηc ηd lam x0 hu0,
      powerToEnergy_of_nonpos Δ ηc ηd lam x0 hv0,
      smul_add, smul_comm (1 / ηd) a u, smul_comm (1 / ηd) b v]
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -storageOffset T lam x0 i * hab
  rw [hphi]
  exact ⟨hu_box.1, hu_box.2, hx_box.1, hx_box.2⟩

/-- Nonconvexity of the feasible power profile set $\mathbb{U}$ for the two-period lossy
storage system with $\Delta = 1$, $\eta^c = \eta^d = 1/2$, $\lambda = 1$, $x_0 = 3/4$,
$\underline{x} = (0, 0)$, $\overline{x} = (1, 1)$, and $\underline{u} = \overline{u} = (1, 1)$. -/
theorem not_convex_feasiblePowerSet_fig1 :
    ¬ Convex ℝ (feasiblePowerSet 1 (1 / 2) (1 / 2) 1 (3 / 4)
      (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)) := by
  intro hconv
  let u1 : Fin 2 → ℝ := ![1 / 2, 0]
  let u2 : Fin 2 → ℝ := ![-1 / 8, 1]
  have hu1 : u1 ∈ feasiblePowerSet 1 (1 / 2) (1 / 2) 1 (3 / 4)
      (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) := by
    rw [mem_feasiblePowerSet_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;>
      simp [u1, powerToEnergy_apply, Matrix.mulVec, storageMatrix_apply,
        powerEfficiencyMap_apply] <;>
      norm_num
  have hu2 : u2 ∈ feasiblePowerSet 1 (1 / 2) (1 / 2) 1 (3 / 4)
      (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) := by
    rw [mem_feasiblePowerSet_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;>
      simp [u2, powerToEnergy_apply, Matrix.mulVec, storageMatrix_apply,
        powerEfficiencyMap_apply] <;>
      norm_num
  have hmid := hconv hu1 hu2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [mem_feasiblePowerSet_iff] at hmid
  have hviol := hmid.2.2.2 1
  simp [u1, u2, powerToEnergy_apply, Matrix.mulVec, storageMatrix_apply,
    powerEfficiencyMap_apply] at hviol
  norm_num at hviol

end

end Papers.arxiv_2403_14010
