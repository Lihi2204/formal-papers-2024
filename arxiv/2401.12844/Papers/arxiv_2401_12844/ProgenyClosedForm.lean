module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LagrangeFormula
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Closed-Form Subset-Sum Expansion and Real-Analyticity of Progeny Probabilities

Formalization of the subset-sum Poisson factorization of $\mathbb{P}_t(\mathbf{T}^{(i)} =
\mathbf{n})$ (`arXiv:2401.12844v1`, Section 3.4 eqs. (3.28)–(3.36), lines 476–520), real-analyticity
in $t \in \mathbb{R}$, and linear-in-$\lvert \mathbf{n} \rvert$ derivative bounds.

## Main declarations

* `Papers.«arxiv-2401.12844».coagColRate`, `Papers.«arxiv-2401.12844».coagJacSubsetCoeff`:
  column offspring rates $\sigma_l(\mathbf{n}) = \sum_{k=1}^m n_k A_{kl} p_l$ and subset
  determinant coefficients $c_I(t)$ of Good's Jacobian $\det J_\Phi(\mathbf{X})$.
* `Papers.«arxiv-2401.12844».coagProgenyClosedForm`,
  `Papers.«arxiv-2401.12844».coagProgenyProb_eq_closedForm`: closed-form subset-sum expansion
  over $I \subseteq \{0, \ldots, m-1\}$ in terms of Poisson probabilities.
* `Papers.«arxiv-2401.12844».analyticOnNhd_coagProgenyClosedForm`,
  `Papers.«arxiv-2401.12844».abs_deriv_coagProgenyClosedForm_le`: real-analyticity in
  $t \in \mathbb{R}$ and linear-in-$\lvert \mathbf{n} \rvert$ derivative bounds.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 3.4 (proofs of Corollaries 2.4–2.6).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix Nat NNReal Topology

namespace Papers.arxiv_2401_12844

section ClosedForm

/-- Column offspring rate $\sigma_l(\mathbf{n}) = \sum_{k=1}^m n_k A_{kl} p_l$ for cluster vector
$\mathbf{n} \in \mathbb{N}_0^m$. -/
def coagColRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (n : Fin m → ℕ) (l : Fin m) : ℝ :=
  ∑ k : Fin m, (n k : ℝ) * A k l * p l

theorem coagColRate_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (n : Fin m → ℕ) (l : Fin m) :
    coagColRate A p n l = ∑ k : Fin m, (n k : ℝ) * A k l * p l := (rfl)

theorem coagColRate_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i) (n : Fin m → ℕ) (l : Fin m) :
    0 ≤ coagColRate A p n l :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k l)) (hp l)

/-- Subset coefficient $c_I(t)$ in the expansion $\det J_\Phi(\mathbf{X}) =
\sum_{I \subseteq [m]} c_I(t) \prod_{k \in I} X_k$. -/
def coagJacSubsetCoeff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (I : Finset (Fin m)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m),
    if ∀ k ∉ I, σ k = k then
      (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ I.card * ∏ k ∈ I, (t * A k (σ k) * p (σ k))
    else 0

theorem coagJacSubsetCoeff_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (I : Finset (Fin m)) :
    coagJacSubsetCoeff A p t I =
      ∑ σ : Equiv.Perm (Fin m),
        if ∀ k ∉ I, σ k = k then
          (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ I.card * ∏ k ∈ I, (t * A k (σ k) * p (σ k))
        else 0 := (rfl)

/-- Closed-form subset-sum expression for $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$,
extended smoothly to all $t \in \mathbb{R}$. -/
def coagProgenyClosedForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (n : Fin m → ℕ) : ℝ :=
  ∑ I : Finset (Fin m),
    if ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l then
      coagJacSubsetCoeff A p t I *
        ∏ l : Fin m,
          let d := n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))
          Real.exp (-(t * coagColRate A p n l)) * (t * coagColRate A p n l) ^ d / (d)!
    else 0

theorem coagProgenyClosedForm_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (n : Fin m → ℕ) :
    coagProgenyClosedForm A p t i n =
      ∑ I : Finset (Fin m),
        if ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l then
          coagJacSubsetCoeff A p t I *
            ∏ l : Fin m,
              let d := n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))
              Real.exp (-(t * coagColRate A p n l)) * (t * coagColRate A p n l) ^ d / (d)!
        else 0 := (rfl)

private lemma pderiv_coagOffspringSeries {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (k j : Fin m) :
    MvPowerSeries.pderiv j (coagOffspringSeries A p t k) =
      MvPowerSeries.C (t * A k j * p j) * coagOffspringSeries A p t k := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C_mul,
    coeff_coagOffspringSeries, coeff_coagOffspringSeries]
  rw [coagOffspringPMF_apply ht hA hp, coagOffspringPMF_apply ht hA hp]
  have hsplit : (∏ l : Fin m,
      Real.exp (-(t * A k l * p l)) *
        (t * A k l * p l) ^ ((α + Finsupp.single j 1 : Fin m →₀ ℕ) l) /
        ((α + Finsupp.single j 1 : Fin m →₀ ℕ) l)!) =
      (Real.exp (-(t * A k j * p j)) * (t * A k j * p j) ^ (α j + 1) / (α j + 1)!) *
      ∏ l ∈ Finset.univ.erase j,
        Real.exp (-(t * A k l * p l)) * (t * A k l * p l) ^ (α l) / (α l)! := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [hlj]
  have hsplit2 : (∏ l : Fin m,
      Real.exp (-(t * A k l * p l)) * (t * A k l * p l) ^ (α l) / (α l)!) =
      (Real.exp (-(t * A k j * p j)) * (t * A k j * p j) ^ (α j) / (α j)!) *
      ∏ l ∈ Finset.univ.erase j,
        Real.exp (-(t * A k l * p l)) * (t * A k l * p l) ^ (α l) / (α l)! :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hsplit, hsplit2]
  have hne : ((α j : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ((α j + 1)! : ℝ) = ((α j : ℝ) + 1) * ((α j)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  calc
    (Real.exp (-(t * A k j * p j)) * (t * A k j * p j) ^ (α j + 1) / (α j + 1)!) *
        (∏ l ∈ Finset.univ.erase j,
          Real.exp (-(t * A k l * p l)) * (t * A k l * p l) ^ (α l) / (α l)!) *
        ((α j : ℝ) + 1)
      = (Real.exp (-(t * A k j * p j)) * ((t * A k j * p j) ^ (α j) * (t * A k j * p j)) /
            (((α j : ℝ) + 1) * ((α j)! : ℝ))) *
          ((α j : ℝ) + 1) *
          ∏ l ∈ Finset.univ.erase j,
            Real.exp (-(t * A k l * p l)) * (t * A k l * p l) ^ (α l) / (α l)! := by
            rw [pow_succ, hfac]; ring
    _ = t * A k j * p j *
          ((Real.exp (-(t * A k j * p j)) * (t * A k j * p j) ^ (α j) / (α j)!) *
            ∏ l ∈ Finset.univ.erase j,
              Real.exp (-(t * A k l * p l)) * (t * A k l * p l) ^ (α l) / (α l)!) := by
            field_simp [hne]

private lemma det_goodJacobian_coagOffspringSeries {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i) :
    (MvPowerSeries.goodJacobian (coagOffspringSeries A p t)
      (fun k ↦ isUnit_constantCoeff_coagOffspringSeries ht hA hp k)).det =
      ∑ I : Finset (Fin m),
        MvPowerSeries.C (coagJacSubsetCoeff A p t I) * ∏ k ∈ I, MvPowerSeries.X k := by
  let hΦ : ∀ k, IsUnit (MvPowerSeries.constantCoeff (coagOffspringSeries A p t k)) :=
    fun k ↦ isUnit_constantCoeff_coagOffspringSeries ht hA hp k
  let J := MvPowerSeries.goodJacobian (coagOffspringSeries A p t) hΦ
  have hentry : ∀ k j : Fin m,
      J k j = (-(MvPowerSeries.C (t * A k j * p j) * MvPowerSeries.X k)) +
        (if k = j then 1 else 0) := by
    intro k j
    dsimp only [J]
    rw [MvPowerSeries.goodJacobian_apply, pderiv_coagOffspringSeries ht hA hp k j]
    let U : (MvPowerSeries (Fin m) ℝ)ˣ := (MvPowerSeries.isUnit_iff_constantCoeff.2 (hΦ k)).unit
    have hU : (U : MvPowerSeries (Fin m) ℝ) = coagOffspringSeries A p t k :=
      IsUnit.unit_spec (MvPowerSeries.isUnit_iff_constantCoeff.2 (hΦ k))
    have hUinv : (↑U⁻¹ : MvPowerSeries (Fin m) ℝ) * coagOffspringSeries A p t k = 1 := by
      rw [← hU]; exact U.inv_mul
    have hmul : MvPowerSeries.X k * (↑U⁻¹ : MvPowerSeries (Fin m) ℝ) *
        (MvPowerSeries.C (t * A k j * p j) * coagOffspringSeries A p t k) =
        MvPowerSeries.C (t * A k j * p j) * MvPowerSeries.X k := by
      calc
        MvPowerSeries.X k * (↑U⁻¹ : MvPowerSeries (Fin m) ℝ) *
            (MvPowerSeries.C (t * A k j * p j) * coagOffspringSeries A p t k)
          = MvPowerSeries.C (t * A k j * p j) * MvPowerSeries.X k *
              ((↑U⁻¹ : MvPowerSeries (Fin m) ℝ) * coagOffspringSeries A p t k) := by ring
        _ = MvPowerSeries.C (t * A k j * p j) * MvPowerSeries.X k := by rw [hUinv, mul_one]
    change (if k = j then 1 else 0) -
      MvPowerSeries.X k * (↑U⁻¹ : MvPowerSeries (Fin m) ℝ) *
        (MvPowerSeries.C (t * A k j * p j) * coagOffspringSeries A p t k) = _
    rw [hmul, sub_eq_add_neg, add_comm]
  change J.det = _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  have hdet_eq :
      (∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : MvPowerSeries (Fin m) ℝ) * ∏ k : Fin m, Jᵀ (σ k) k) =
      ∑ σ : Equiv.Perm (Fin m), ∑ I : Finset (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : MvPowerSeries (Fin m) ℝ) *
          ((∏ k ∈ I, -(MvPowerSeries.C (t * A k (σ k) * p (σ k)) * MvPowerSeries.X k)) *
            ∏ k ∈ Finset.univ \ I,
              (if k = σ k then (1 : MvPowerSeries (Fin m) ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hp_eq :
        (∏ k : Fin m, Jᵀ (σ k) k) =
        ∏ k : Fin m,
          ((-(MvPowerSeries.C (t * A k (σ k) * p (σ k)) * MvPowerSeries.X k)) +
            (if k = σ k then (1 : MvPowerSeries (Fin m) ℝ) else 0)) :=
      Finset.prod_congr rfl fun k _ ↦ hentry k (σ k)
    rw [hp_eq, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
  rw [hdet_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [coagJacSubsetCoeff_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : ∀ k ∉ I, σ k = k
  · rw [ite_eq_left hσ]
    have hdiag : (∏ k ∈ Finset.univ \ I,
        (if k = σ k then (1 : MvPowerSeries (Fin m) ℝ) else 0)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      exact ite_eq_left (hσ k (Finset.mem_sdiff.mp hk).2).symm
    have hoff : (∏ k ∈ I, -(MvPowerSeries.C (t * A k (σ k) * p (σ k)) * MvPowerSeries.X k)) =
        MvPowerSeries.C ((-1 : ℝ) ^ I.card * ∏ k ∈ I, (t * A k (σ k) * p (σ k))) *
          ∏ k ∈ I, MvPowerSeries.X k := by
      rw [Finset.prod_neg, Finset.prod_mul_distrib, map_mul, map_pow, map_neg, map_one,
        map_prod]
      ring
    rw [hdiag, mul_one, hoff, map_mul, map_mul, map_mul, map_intCast]
    ring
  · rw [ite_eq_right hσ, map_zero, zero_mul]
    push Not at hσ
    obtain ⟨k₀, hk₀I, hk₀ne⟩ := hσ
    have hdiag0 : (∏ k ∈ Finset.univ \ I,
        (if k = σ k then (1 : MvPowerSeries (Fin m) ℝ) else 0)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₀, hk₀I⟩) ?_
      exact ite_eq_right (Ne.symm hk₀ne)
    rw [hdiag0, mul_zero, mul_zero]

private def coagProdOffspringSeries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (n : Fin m → ℕ) : MvPowerSeries (Fin m) ℝ :=
  fun β : Fin m →₀ ℕ ↦
    ∏ l : Fin m,
      Real.exp (-(t * coagColRate A p n l)) * (t * coagColRate A p n l) ^ (β l) / (β l)!

private lemma prod_coagOffspringSeries_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (n : Fin m → ℕ) :
    (∏ k : Fin m, coagOffspringSeries A p t k ^ n k) = coagProdOffspringSeries A p t n := by
  let P := ∏ k : Fin m, coagOffspringSeries A p t k ^ n k
  let Q := coagProdOffspringSeries A p t n
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hP_nn : ∀ β, 0 ≤ MvPowerSeries.coeff β P := by
    intro β
    have hprod_nn : ∀ (u : Finset (Fin m)) (γ : Fin m →₀ ℕ),
        0 ≤ MvPowerSeries.coeff γ (∏ k ∈ u, coagOffspringSeries A p t k ^ n k) := by
      intro u
      induction u using Finset.induction_on with
      | empty =>
        intro γ; simp only [Finset.prod_empty, MvPowerSeries.coeff_one]; split_ifs <;> positivity
      | @insert a u ha ih =>
        intro γ
        rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
        have hpow_nn : ∀ (c : ℕ) (δ : Fin m →₀ ℕ),
            0 ≤ MvPowerSeries.coeff δ (coagOffspringSeries A p t a ^ c) := by
          intro c
          induction c with
          | zero =>
            intro δ; simp only [pow_zero, MvPowerSeries.coeff_one]; split_ifs <;> positivity
          | succ c ihc =>
            intro δ
            rw [pow_succ, MvPowerSeries.coeff_mul]
            exact Finset.sum_nonneg fun r _ ↦
              mul_nonneg (ihc r.1) (coeff_coagOffspringSeries_nonneg A p t a r.2)
        exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hpow_nn (n a) q.1) (ih q.2)
    exact hprod_nn Finset.univ β
  have hQ_nn : ∀ β, 0 ≤ MvPowerSeries.coeff β Q := by
    intro β
    change 0 ≤ ∏ l : Fin m,
      Real.exp (-(t * coagColRate A p n l)) * (t * coagColRate A p n l) ^ (β l) / (β l)!
    refine Finset.prod_nonneg fun l _ ↦ ?_
    have hσ := coagColRate_nonneg hA hp n l
    positivity
  have hQ_eval : ∀ s : Fin m → ℝ, (∀ l : Fin m, s l ∈ Set.Icc (0 : ℝ) 1) →
      Summable (fun β : Fin m →₀ ℕ ↦ MvPowerSeries.coeff β Q * ∏ l : Fin m, s l ^ β l) ∧
      (∑' β : Fin m →₀ ℕ, MvPowerSeries.coeff β Q * ∏ l : Fin m, s l ^ β l) =
        ∏ l : Fin m, Real.exp (t * coagColRate A p n l * (s l - 1)) := by
    intro s hs
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hhas := hasSum_unique
        (fun β : Fin 0 →₀ ℕ ↦ MvPowerSeries.coeff β Q * ∏ l : Fin 0, s l ^ β l)
      refine ⟨hhas.summable, hhas.tsum_eq.trans ?_⟩
      rw [MvPowerSeries.coeff_apply]
      simp [Q, coagProdOffspringSeries]
    · let i₀ : Fin m := ⟨0, hm⟩
      let rate : Fin m → Fin m → ℝ≥0 := fun _ l ↦ Real.toNNReal (t * coagColRate A p n l)
      have hrate_coe : ∀ l : Fin m, (rate i₀ l : ℝ) = t * coagColRate A p n l := fun l ↦
        Real.coe_toNNReal _ (mul_nonneg ht (coagColRate_nonneg hA hp n l))
      have hQ_pmf : ∀ y : Fin m → ℕ,
          MvPowerSeries.coeff (e y) Q = ((poissonOffspringPMF rate i₀) y).toReal := by
        intro y
        rw [poissonOffspringPMF_apply]
        change (∏ l : Fin m, Real.exp (-(t * coagColRate A p n l)) *
            (t * coagColRate A p n l) ^ ((e y) l) / ((e y) l)!) = _
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hey : (e y) l = y l := rfl
        rw [hey, hrate_coe l]
      have hQ_sum :
          Summable (fun β : Fin m →₀ ℕ ↦ MvPowerSeries.coeff β Q * ∏ l : Fin m, s l ^ β l) := by
        rw [← e.summable_iff]
        refine (ENNReal.summable_toReal
          (PMF.tsum_coe_ne_top (poissonOffspringPMF rate i₀))).of_nonneg_of_le
          (fun y ↦ mul_nonneg (hQ_nn (e y)) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _))
          fun y ↦ ?_
        change MvPowerSeries.coeff (e y) Q * ∏ l : Fin m, s l ^ (e y) l ≤ _
        rw [hQ_pmf y]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hs l).1 _)
            fun l _ ↦ pow_le_one₀ (hs l).1 (hs l).2)
      refine ⟨hQ_sum, ?_⟩
      rw [← e.tsum_eq]
      have htsum : (∑' y : Fin m → ℕ, MvPowerSeries.coeff (e y) Q * ∏ l : Fin m, s l ^ (e y) l) =
          multitypeOffspringPGF (poissonOffspringPMF rate) i₀ s := by
        rw [multitypeOffspringPGF_def]
        refine tsum_congr fun y ↦ ?_
        rw [hQ_pmf y]
        rfl
      rw [htsum, multitypeOffspringPGF_poissonOffspringPMF, Real.exp_sum]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [hrate_coe l]
  have hP_eval : ∀ s : Fin m → ℝ, (∀ l : Fin m, s l ∈ Set.Icc (0 : ℝ) 1) →
      Summable (fun β : Fin m →₀ ℕ ↦ MvPowerSeries.coeff β P * ∏ l : Fin m, s l ^ β l) ∧
      (∑' β : Fin m →₀ ℕ, MvPowerSeries.coeff β P * ∏ l : Fin m, s l ^ β l) =
        ∏ l : Fin m, Real.exp (t * coagColRate A p n l * (s l - 1)) := by
    intro s hs
    have hF_sum : ∀ k : Fin m, Summable (fun α : Fin m →₀ ℕ ↦
        MvPowerSeries.coeff α (coagOffspringSeries A p t k) * ∏ l : Fin m, s l ^ α l) := by
      intro k
      rw [← e.summable_iff]
      refine (ENNReal.summable_toReal
        (PMF.tsum_coe_ne_top (coagOffspringPMF A p t k))).of_nonneg_of_le
        (fun y ↦ mul_nonneg (coeff_coagOffspringSeries_nonneg A p t k (e y))
          (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _))
        fun y ↦ ?_
      dsimp only [Function.comp_apply]
      rw [coeff_coagOffspringSeries]
      change ((coagOffspringPMF A p t k) y).toReal * ∏ l : Fin m, s l ^ y l ≤
        ((coagOffspringPMF A p t k) y).toReal
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hs l).1 _)
          fun l _ ↦ pow_le_one₀ (hs l).1 (hs l).2)
    have hF_eval : ∀ k : Fin m,
        (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (coagOffspringSeries A p t k) *
          ∏ l : Fin m, s l ^ α l) =
          ∏ l : Fin m, Real.exp (t * A k l * p l * (s l - 1)) := by
      intro k
      rw [← e.tsum_eq, ← multitypeOffspringPGF_coagOffspringPMF ht hA hp k s,
        multitypeOffspringPGF_def]
      refine tsum_congr fun y ↦ ?_
      rw [coeff_coagOffspringSeries]
      rfl
    let approxP : ℕ → MvPowerSeries (Fin m) ℝ := fun N ↦
      ∏ k : Fin m, ((coagOffspringSeries A p t k).truncTotal N).toMvPowerSeries ^ n k
    have happroxP_poly : ∀ N : ℕ,
        approxP N =
          (∏ k : Fin m, (coagOffspringSeries A p t k).truncTotal N ^ n k).toMvPowerSeries := by
      intro N
      dsimp only [approxP]
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
      simp
    have happroxP_nn_le : ∀ N β,
        0 ≤ MvPowerSeries.coeff β (approxP N) ∧
          MvPowerSeries.coeff β (approxP N) ≤ MvPowerSeries.coeff β P := by
      intro N β
      have hle_u : ∀ (u : Finset (Fin m)) (γ : Fin m →₀ ℕ),
          0 ≤ MvPowerSeries.coeff γ
            (∏ k ∈ u, ((coagOffspringSeries A p t k).truncTotal N).toMvPowerSeries ^ n k) ∧
          MvPowerSeries.coeff γ
            (∏ k ∈ u, ((coagOffspringSeries A p t k).truncTotal N).toMvPowerSeries ^ n k) ≤
            MvPowerSeries.coeff γ (∏ k ∈ u, coagOffspringSeries A p t k ^ n k) := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro γ
          simp only [Finset.prod_empty, MvPowerSeries.coeff_one]
          split_ifs <;> exact ⟨by positivity, le_rfl⟩
        | @insert a u ha ih =>
          intro γ
          rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.coeff_mul,
            MvPowerSeries.coeff_mul]
          have hpow : ∀ (c : ℕ) (δ : Fin m →₀ ℕ),
              0 ≤ MvPowerSeries.coeff δ
                (((coagOffspringSeries A p t a).truncTotal N).toMvPowerSeries ^ c) ∧
              MvPowerSeries.coeff δ
                (((coagOffspringSeries A p t a).truncTotal N).toMvPowerSeries ^ c) ≤
                MvPowerSeries.coeff δ (coagOffspringSeries A p t a ^ c) := by
            intro c
            induction c with
            | zero =>
              intro δ
              simp only [pow_zero, MvPowerSeries.coeff_one]
              split_ifs <;> exact ⟨by positivity, le_rfl⟩
            | succ c ihc =>
              intro δ
              rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
              refine ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (ihc r.1).1 (by
                rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
                split_ifs
                · exact coeff_coagOffspringSeries_nonneg A p t a r.2
                · exact le_rfl),
                Finset.sum_le_sum fun r _ ↦ mul_le_mul (ihc r.1).2 (by
                  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
                  split_ifs
                  · exact le_rfl
                  · exact coeff_coagOffspringSeries_nonneg A p t a r.2)
                  (by
                    rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
                    split_ifs
                    · exact coeff_coagOffspringSeries_nonneg A p t a r.2
                    · exact le_rfl)
                  ((ihc r.1).1.trans (ihc r.1).2)⟩
          refine ⟨Finset.sum_nonneg fun q _ ↦ mul_nonneg (hpow (n a) q.1).1 (ih q.2).1,
            Finset.sum_le_sum fun q _ ↦ mul_le_mul (hpow (n a) q.1).2 (ih q.2).2
              (ih q.2).1 ((hpow (n a) q.1).1.trans (hpow (n a) q.1).2)⟩
      exact hle_u Finset.univ β
    have happroxP_eq_of_deg : ∀ {N : ℕ} {β : Fin m →₀ ℕ},
        β.degree < N → MvPowerSeries.coeff β (approxP N) = MvPowerSeries.coeff β P := by
      intro N β hβ
      have heq_u : ∀ (u : Finset (Fin m)) (γ : Fin m →₀ ℕ),
          γ.degree < N →
          MvPowerSeries.coeff γ
            (∏ k ∈ u, ((coagOffspringSeries A p t k).truncTotal N).toMvPowerSeries ^ n k) =
          MvPowerSeries.coeff γ (∏ k ∈ u, coagOffspringSeries A p t k ^ n k) := by
        intro u
        induction u using Finset.induction_on with
        | empty => intro γ _; rfl
        | @insert a u ha ih =>
          intro γ hγ
          rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.coeff_mul,
            MvPowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq12 : q.1 + q.2 = γ := Finset.mem_antidiagonal.mp hq
          have hq1 : q.1.degree < N := by
            have : q.1.degree ≤ γ.degree := by rw [← hq12, map_add]; exact Nat.le_add_right _ _
            exact lt_of_le_of_lt this hγ
          have hq2 : q.2.degree < N := by
            have : q.2.degree ≤ γ.degree := by rw [← hq12, map_add]; exact Nat.le_add_left _ _
            exact lt_of_le_of_lt this hγ
          have hpow_eq : ∀ (c : ℕ) (δ : Fin m →₀ ℕ), δ.degree < N →
              MvPowerSeries.coeff δ
                (((coagOffspringSeries A p t a).truncTotal N).toMvPowerSeries ^ c) =
              MvPowerSeries.coeff δ (coagOffspringSeries A p t a ^ c) := by
            intro c
            induction c with
            | zero => intro δ _; rfl
            | succ c ihc =>
              intro δ hδ
              rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hr12 : r.1 + r.2 = δ := Finset.mem_antidiagonal.mp hr
              have hr1 : r.1.degree < N :=
                lt_of_le_of_lt (by rw [← hr12, map_add]; exact Nat.le_add_right _ _) hδ
              have hr2 : r.2.degree < N :=
                lt_of_le_of_lt (by rw [← hr12, map_add]; exact Nat.le_add_left _ _) hδ
              rw [ihc r.1 hr1, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hr2]
          rw [hpow_eq (n a) q.1 hq1, ih q.2 hq2]
      exact heq_u Finset.univ β hβ
    have hprod_target :
        (∏ k : Fin m, (∏ l : Fin m, Real.exp (t * A k l * p l * (s l - 1))) ^ n k) =
          ∏ l : Fin m, Real.exp (t * coagColRate A p n l * (s l - 1)) := by
      have h1 : (∏ k : Fin m, (∏ l : Fin m, Real.exp (t * A k l * p l * (s l - 1))) ^ n k) =
          ∏ k : Fin m, ∏ l : Fin m, Real.exp ((n k : ℝ) * (t * A k l * p l * (s l - 1))) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun l _ ↦ (Real.exp_nat_mul _ _).symm
      rw [h1, Finset.prod_comm]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← Real.exp_sum]
      congr 1
      rw [coagColRate_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hsum_K_le : ∀ K : Finset (Fin m →₀ ℕ),
        ∑ β ∈ K, MvPowerSeries.coeff β P * ∏ l : Fin m, s l ^ β l ≤
          ∏ k : Fin m, (∏ l : Fin m, Real.exp (t * A k l * p l * (s l - 1))) ^ n k := by
      intro K
      let N : ℕ := K.sup Finsupp.degree + 1
      let Rpoly : MvPolynomial (Fin m) ℝ :=
        ∏ k : Fin m, (coagOffspringSeries A p t k).truncTotal N ^ n k
      have hK_eq : ∑ β ∈ K, MvPowerSeries.coeff β P * ∏ l : Fin m, s l ^ β l =
          ∑ β ∈ K, MvPowerSeries.coeff β (approxP N) * ∏ l : Fin m, s l ^ β l := by
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hdeg : β.degree < N := Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) hβ)
        rw [happroxP_eq_of_deg hdeg]
      rw [hK_eq]
      have hle_poly : ∑ β ∈ K, MvPowerSeries.coeff β (approxP N) * ∏ l : Fin m, s l ^ β l ≤
          MvPolynomial.eval s Rpoly := by
        have hrew : ∀ β ∈ K, MvPowerSeries.coeff β (approxP N) * ∏ l : Fin m, s l ^ β l =
            Rpoly.coeff β * ∏ l : Fin m, s l ^ β l := by
          intro β _
          rw [← MvPolynomial.coeff_coe, ← happroxP_poly N]
        classical
        rw [Finset.sum_congr rfl hrew, MvPolynomial.eval_eq', ← Finset.sum_filter_ne_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun β hβ ↦ ?_) fun β _ _ ↦ ?_
        · rw [Finset.mem_filter] at hβ
          exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hβ.2)
        · rw [← MvPolynomial.coeff_coe, ← happroxP_poly N]
          exact mul_nonneg (happroxP_nn_le N β).1
            (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
      refine hle_poly.trans ?_
      have heval_Rpoly : MvPolynomial.eval s Rpoly =
          ∏ k : Fin m, MvPolynomial.eval s ((coagOffspringSeries A p t k).truncTotal N) ^ n k := by
        dsimp only [Rpoly]
        rw [map_prod]
        exact Finset.prod_congr rfl fun k _ ↦ map_pow _ _ _
      rw [heval_Rpoly]
      have heval_nn : ∀ k : Fin m,
          0 ≤ MvPolynomial.eval s ((coagOffspringSeries A p t k).truncTotal N) := fun k ↦ by
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_nonneg fun α _ ↦ ?_
        rw [MvPowerSeries.coeff_truncTotal_eq_ite]
        split_ifs
        · exact mul_nonneg (coeff_coagOffspringSeries_nonneg A p t k α)
            (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
        · exact (zero_mul _).symm.le
      refine Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (heval_nn k) _) fun k _ ↦
        pow_le_pow_left₀ (heval_nn k) ?_ _
      calc
        MvPolynomial.eval s ((coagOffspringSeries A p t k).truncTotal N)
          = ∑ α ∈ ((coagOffspringSeries A p t k).truncTotal N).support,
              ((coagOffspringSeries A p t k).truncTotal N).coeff α *
                ∏ l : Fin m, s l ^ α l := MvPolynomial.eval_eq' _ _
        _ ≤ ∑ α ∈ ((coagOffspringSeries A p t k).truncTotal N).support,
              MvPowerSeries.coeff α (coagOffspringSeries A p t k) *
                ∏ l : Fin m, s l ^ α l := by
            refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right ?_
              (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
            rw [MvPowerSeries.coeff_truncTotal_eq_ite]
            split_ifs
            · exact le_rfl
            · exact coeff_coagOffspringSeries_nonneg A p t k α
        _ ≤ ∑' α : Fin m →₀ ℕ,
              MvPowerSeries.coeff α (coagOffspringSeries A p t k) *
                ∏ l : Fin m, s l ^ α l :=
            (hF_sum k).sum_le_tsum _ fun α _ ↦
              mul_nonneg (coeff_coagOffspringSeries_nonneg A p t k α)
                (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
        _ = ∏ l : Fin m, Real.exp (t * A k l * p l * (s l - 1)) := hF_eval k
    have hP_sum :
        Summable (fun β : Fin m →₀ ℕ ↦ MvPowerSeries.coeff β P * ∏ l : Fin m, s l ^ β l) :=
      summable_of_sum_le
        (fun β ↦ mul_nonneg (hP_nn β) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _))
        hsum_K_le
    refine ⟨hP_sum, ?_⟩
    rw [← hprod_target]
    apply le_antisymm
    · exact hP_sum.tsum_le_of_sum_le hsum_K_le
    · have hlim : Tendsto (fun N : ℕ ↦
          ∏ k : Fin m, MvPolynomial.eval s ((coagOffspringSeries A p t k).truncTotal N) ^ n k)
          atTop
          (𝓝 (∏ k : Fin m, (∏ l : Fin m, Real.exp (t * A k l * p l * (s l - 1))) ^ n k)) := by
        refine tendsto_finsetProd Finset.univ fun k _ ↦ ?_
        rw [← hF_eval k]
        exact (tendsto_eval_truncTotal (coeff_coagOffspringSeries_nonneg A p t k)
          (fun l ↦ (hs l).1) (hF_sum k)).pow (n k)
      refine le_of_tendsto' hlim fun N ↦ ?_
      let Rpoly : MvPolynomial (Fin m) ℝ :=
        ∏ k : Fin m, (coagOffspringSeries A p t k).truncTotal N ^ n k
      have heval_eq : (∏ k : Fin m,
          MvPolynomial.eval s ((coagOffspringSeries A p t k).truncTotal N) ^ n k) =
          ∑ β ∈ Rpoly.support,
            MvPowerSeries.coeff β (approxP N) * ∏ l : Fin m, s l ^ β l := by
        have h1 : (∏ k : Fin m,
            MvPolynomial.eval s ((coagOffspringSeries A p t k).truncTotal N) ^ n k) =
            MvPolynomial.eval s Rpoly := by
          dsimp only [Rpoly]
          rw [map_prod]
          exact (Finset.prod_congr rfl fun k _ ↦ map_pow _ _ _).symm
        rw [h1, MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [happroxP_poly N, MvPolynomial.coeff_coe]
      rw [heval_eq]
      calc
        ∑ β ∈ Rpoly.support, MvPowerSeries.coeff β (approxP N) * ∏ l : Fin m, s l ^ β l
          ≤ ∑ β ∈ Rpoly.support, MvPowerSeries.coeff β P * ∏ l : Fin m, s l ^ β l :=
              Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_right (happroxP_nn_le N β).2
                (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
        _ ≤ ∑' β : Fin m →₀ ℕ, MvPowerSeries.coeff β P * ∏ l : Fin m, s l ^ β l :=
              hP_sum.sum_le_tsum _ fun β _ ↦
                mul_nonneg (hP_nn β) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
  refine eq_of_nonneg_coeff_eval_eq_on_Icc hP_nn hQ_nn ?_ ?_ fun s hs ↦ ?_
  · simpa using (hP_eval (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).1
  · simpa using (hQ_eval (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).1
  · rw [(hP_eval s hs).2, (hQ_eval s hs).2]

/-- Closed-form subset-sum formula for $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$. -/
theorem coagProgenyProb_eq_closedForm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (i : Fin m) (n : Fin m → ℕ) :
    coagProgenyProb A p t i n = coagProgenyClosedForm A p t i n := by
  rw [coagProgenyProb_eq_coeff_lagrange ht hA hp i n,
    det_goodJacobian_coagOffspringSeries ht hA hp,
    prod_coagOffspringSeries_eq ht hA hp n,
    Finset.mul_sum, Finset.sum_mul, map_sum, coagProgenyClosedForm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let μ : Fin m →₀ ℕ := Finsupp.single i 1 + ∑ k ∈ I, Finsupp.single k 1
  have hprodX : ∀ s : Finset (Fin m),
      (∏ k ∈ s, (MvPowerSeries.X k : MvPowerSeries (Fin m) ℝ)) =
        MvPowerSeries.monomial (∑ k ∈ s, Finsupp.single k 1) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha, ih, MvPowerSeries.X_def,
        MvPowerSeries.monomial_mul_monomial, one_mul, Finset.sum_insert ha]
  have hmon : MvPowerSeries.X i * (MvPowerSeries.C (coagJacSubsetCoeff A p t I) *
      ∏ k ∈ I, MvPowerSeries.X k) =
      MvPowerSeries.C (coagJacSubsetCoeff A p t I) * MvPowerSeries.monomial μ 1 := by
    rw [hprodX I, MvPowerSeries.X_def]
    calc
      MvPowerSeries.monomial (Finsupp.single i 1) (1 : ℝ) *
          (MvPowerSeries.C (coagJacSubsetCoeff A p t I) *
            MvPowerSeries.monomial (∑ k ∈ I, Finsupp.single k 1) 1)
        = MvPowerSeries.C (coagJacSubsetCoeff A p t I) *
            (MvPowerSeries.monomial (Finsupp.single i 1) 1 *
              MvPowerSeries.monomial (∑ k ∈ I, Finsupp.single k 1) 1) := by ring
      _ = MvPowerSeries.C (coagJacSubsetCoeff A p t I) * MvPowerSeries.monomial μ 1 := by
            rw [MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [hmon, mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_mul]
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hμ_apply : ∀ l : Fin m, μ l = (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) := by
    intro l
    dsimp only [μ]
    rw [Finsupp.add_apply, Finsupp.single_apply, Finset.sum_apply']
    have hsum_ite : (∑ k ∈ I, (Finsupp.single k 1 : Fin m →₀ ℕ) l) = if l ∈ I then 1 else 0 := by
      simp_rw [Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
    rw [hsum_ite]
    simp [eq_comm]
  have hle_iff : μ ≤ e n ↔
      ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l := by
    rw [Finsupp.le_def]
    refine forall_congr' fun l ↦ ?_
    have hel : e n l = n l := rfl
    rw [hμ_apply l, hel]
  by_cases hle : μ ≤ e n
  · rw [ite_eq_left hle, ite_eq_left (hle_iff.mp hle), one_mul]
    congr 1
    change (∏ l : Fin m, Real.exp (-(t * coagColRate A p n l)) *
        (t * coagColRate A p n l) ^ ((e n - μ) l) / ((e n - μ) l)!) = _
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hsub : (e n - μ) l = n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0)) := by
      rw [Finsupp.tsub_apply, hμ_apply l]
      rfl
    rw [hsub]
  · rw [ite_eq_right hle, ite_eq_right (fun h ↦ hle (hle_iff.mpr h)), mul_zero]

/-- Real-analyticity of $t \mapsto \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ (via its
closed-form subset-sum representation) on all of $\mathbb{R}$. -/
theorem analyticOnNhd_coagProgenyClosedForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (i : Fin m) (n : Fin m → ℕ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ coagProgenyClosedForm A p t i n) Set.univ := by
  intro t _
  unfold coagProgenyClosedForm
  refine Finset.analyticAt_fun_sum Finset.univ fun I _ ↦ ?_
  split_ifs
  · refine AnalyticAt.mul ?_ ?_
    · unfold coagJacSubsetCoeff
      refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
      split_ifs
      · refine analyticAt_const.mul ?_
        refine Finset.analyticAt_fun_prod I fun k _ ↦ ?_
        exact (analyticAt_id.mul analyticAt_const).mul analyticAt_const
      · exact analyticAt_const
    · refine Finset.analyticAt_fun_prod Finset.univ fun l _ ↦ ?_
      simp only [div_eq_mul_inv]
      refine (AnalyticAt.mul ?_ ?_).mul analyticAt_const
      · exact ((analyticAt_id.mul analyticAt_const).neg).rexp'
      · exact (analyticAt_id.mul analyticAt_const).pow _
  · exact analyticAt_const

private lemma exp_neg_mul_pow_div_factorial_le_one {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    Real.exp (-x) * x ^ d / (d)! ≤ 1 := by
  have h1 : x ^ d / ((d)! : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (fun k _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans
      (Real.sum_le_exp_of_nonneg hx (d + 1))
  calc
    Real.exp (-x) * x ^ d / ((d)! : ℝ) = Real.exp (-x) * (x ^ d / ((d)! : ℝ)) := by ring
    _ ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Linear-in-cluster-size derivative bound for
$t \mapsto \mathrm{coagProgenyClosedForm}(A, p, t, i, \mathbf{n})$ on any compact interval
$[0, T]$ ($T \ge 0$), enabling term-by-term time differentiation of the generating function
series. -/
theorem abs_deriv_coagProgenyClosedForm_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin m) (n : Fin m → ℕ) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) T →
      |deriv (fun s : ℝ ↦ coagProgenyClosedForm A p s i n) t| ≤ C * (clusterSize n : ℝ) := by
  let M : ℝ := ∑ k : Fin m, ∑ l : Fin m, A k l * p l
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (hA k l) (hp l)
  let B₀ : ℝ := ∑ I : Finset (Fin m), ∑ σ : Equiv.Perm (Fin m),
    ∏ k ∈ I, (T * A k (σ k) * p (σ k))
  let B₁ : ℝ := ∑ I : Finset (Fin m), ∑ σ : Equiv.Perm (Fin m),
    ∑ k ∈ I, (A k (σ k) * p (σ k)) * ∏ r ∈ I.erase k, (T * A r (σ r) * p (σ r))
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun I _ ↦ Finset.sum_nonneg fun σ _ ↦
    Finset.prod_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hT (hA k (σ k))) (hp (σ k))
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun I _ ↦ Finset.sum_nonneg fun σ _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hA k (σ k)) (hp (σ k)))
      (Finset.prod_nonneg fun r _ ↦ mul_nonneg (mul_nonneg hT (hA r (σ r))) (hp (σ r)))
  refine ⟨B₁ + B₀ * (2 * (m : ℝ) * M), by positivity, fun i n t ht ↦ ?_⟩
  by_cases hn0 : clusterSize n = 0
  · have hzero : (fun s : ℝ ↦ coagProgenyClosedForm A p s i n) = fun _ ↦ 0 := by
      ext s
      unfold coagProgenyClosedForm
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      refine ite_eq_right fun hall ↦ ?_
      have hi := hall i
      simp only [↓reduceIte] at hi
      have hni : n i ≤ clusterSize n := by
        rw [clusterSize_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [hzero, deriv_const', abs_zero, hn0, Nat.cast_zero, mul_zero]
  have hn_pos : (1 : ℝ) ≤ (clusterSize n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hσ_le : ∀ l : Fin m, coagColRate A p n l ≤ M * (clusterSize n : ℝ) := by
    intro l
    rw [coagColRate_def]
    calc
      ∑ k : Fin m, (n k : ℝ) * A k l * p l
        ≤ ∑ k : Fin m, (clusterSize n : ℝ) * (A k l * p l) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hnk : (n k : ℝ) ≤ (clusterSize n : ℝ) := by
              rw [clusterSize_apply, Nat.cast_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ k)
            calc
              (n k : ℝ) * A k l * p l = (n k : ℝ) * (A k l * p l) := by ring
              _ ≤ (clusterSize n : ℝ) * (A k l * p l) :=
                  mul_le_mul_of_nonneg_right hnk (mul_nonneg (hA k l) (hp l))
      _ = (∑ k : Fin m, A k l * p l) * (clusterSize n : ℝ) := by
            rw [← Finset.mul_sum, mul_comm]
      _ ≤ M * (clusterSize n : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            dsimp only [M]
            rw [Finset.sum_comm]
            exact Finset.single_le_sum (fun l' _ ↦ Finset.sum_nonneg fun k _ ↦
              mul_nonneg (hA k l') (hp l')) (Finset.mem_univ l)
  let gI : Finset (Fin m) → ℝ → ℝ := fun I s ↦
    if ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l then
      coagJacSubsetCoeff A p s I *
        ∏ l : Fin m,
          let d := n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))
          Real.exp (-(s * coagColRate A p n l)) * (s * coagColRate A p n l) ^ d / (d)!
    else 0
  have hdiff_I : ∀ I ∈ (Finset.univ : Finset (Finset (Fin m))),
      DifferentiableAt ℝ (gI I) t := fun I _ ↦ by
    dsimp only [gI]
    split_ifs
    · refine DifferentiableAt.mul ?_ ?_
      · unfold coagJacSubsetCoeff
        refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
        split_ifs
        · refine DifferentiableAt.const_mul ?_ _
          refine DifferentiableAt.fun_finsetProd fun k _ ↦ ?_
          exact (differentiableAt_id.mul_const _).mul_const _
        · exact differentiableAt_const 0
      · refine DifferentiableAt.fun_finsetProd fun l _ ↦ ?_
        refine (DifferentiableAt.mul ?_ ?_).div_const _
        · exact ((differentiableAt_id.mul_const _).neg).exp
        · exact (differentiableAt_id.mul_const _).pow _
    · exact differentiableAt_const 0
  have hsum_fn : (fun s : ℝ ↦ coagProgenyClosedForm A p s i n) =
      fun s ↦ ∑ I : Finset (Fin m), gI I s := rfl
  rw [hsum_fn, deriv_fun_sum hdiff_I]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsign_abs : ∀ σ : Equiv.Perm (Fin m), |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := fun σ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hterm_bound : ∀ I : Finset (Fin m),
      |deriv (gI I) t| ≤
        (∑ σ : Equiv.Perm (Fin m), ∑ k ∈ I,
          (A k (σ k) * p (σ k)) * ∏ r ∈ I.erase k, (T * A r (σ r) * p (σ r))) *
          (clusterSize n : ℝ) +
        (∑ σ : Equiv.Perm (Fin m), ∏ k ∈ I, (T * A k (σ k) * p (σ k))) *
          (2 * (m : ℝ) * M) * (clusterSize n : ℝ) := by
    intro I
    have hc1_nn : 0 ≤ ∑ σ : Equiv.Perm (Fin m), ∑ k ∈ I,
        (A k (σ k) * p (σ k)) * ∏ r ∈ I.erase k, (T * A r (σ r) * p (σ r)) :=
      Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (hA k (σ k)) (hp (σ k)))
          (Finset.prod_nonneg fun r _ ↦ mul_nonneg (mul_nonneg hT (hA r (σ r))) (hp (σ r)))
    have hc0_nn : 0 ≤ ∑ σ : Equiv.Perm (Fin m), ∏ k ∈ I, (T * A k (σ k) * p (σ k)) :=
      Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg hT (hA k (σ k))) (hp (σ k))
    dsimp only [gI]
    by_cases hcond : ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l
    · simp only [ite_eq_left hcond]
      let cFun : ℝ → ℝ := fun s ↦ coagJacSubsetCoeff A p s I
      let pFun : ℝ → ℝ := fun s ↦ ∏ l : Fin m,
        let d := n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))
        Real.exp (-(s * coagColRate A p n l)) * (s * coagColRate A p n l) ^ d / (d)!
      have hc_diff : DifferentiableAt ℝ cFun t := by
        dsimp only [cFun, coagJacSubsetCoeff]
        refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
        split_ifs
        · refine DifferentiableAt.const_mul ?_ _
          refine DifferentiableAt.fun_finsetProd fun k _ ↦
            (differentiableAt_id.mul_const _).mul_const _
        · exact differentiableAt_const 0
      have hp_diff : DifferentiableAt ℝ pFun t := by
        dsimp only [pFun]
        refine DifferentiableAt.fun_finsetProd fun l _ ↦ ?_
        refine (DifferentiableAt.mul ?_ ?_).div_const _
        · exact ((differentiableAt_id.mul_const _).neg).exp
        · exact (differentiableAt_id.mul_const _).pow _
      have hderiv_mul : deriv (fun s ↦ cFun s * pFun s) t =
          deriv cFun t * pFun t + cFun t * deriv pFun t :=
        deriv_mul hc_diff hp_diff
      rw [hderiv_mul]
      have hc_abs : |cFun t| ≤ ∑ σ : Equiv.Perm (Fin m), ∏ k ∈ I, (T * A k (σ k) * p (σ k)) := by
        dsimp only [cFun, coagJacSubsetCoeff]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
        split_ifs
        · rw [abs_mul, abs_mul, hsign_abs σ, one_mul,
            abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ ?_
          have hnn : 0 ≤ t * A k (σ k) * p (σ k) :=
            mul_nonneg (mul_nonneg ht.1 (hA k (σ k))) (hp (σ k))
          rw [abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht.2 (hA k (σ k))) (hp (σ k))
        · rw [abs_zero]
          exact Finset.prod_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hT (hA k (σ k))) (hp (σ k))
      have hdc_abs : |deriv cFun t| ≤
          ∑ σ : Equiv.Perm (Fin m), ∑ k ∈ I,
            (A k (σ k) * p (σ k)) * ∏ r ∈ I.erase k, (T * A r (σ r) * p (σ r)) := by
        dsimp only [cFun, coagJacSubsetCoeff]
        rw [deriv_fun_sum fun σ _ ↦ by
          split_ifs
          · refine DifferentiableAt.const_mul ?_ _
            refine DifferentiableAt.fun_finsetProd fun k _ ↦
              (differentiableAt_id.mul_const _).mul_const _
          · exact differentiableAt_const 0]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
        by_cases hσ : ∀ k ∉ I, σ k = k
        · simp only [ite_eq_left hσ]
          rw [deriv_const_mul _ (DifferentiableAt.fun_finsetProd fun k _ ↦
            (differentiableAt_id.mul_const _).mul_const _),
            deriv_fun_finsetProd fun k _ ↦ (differentiableAt_id.mul_const _).mul_const _,
            abs_mul, abs_mul, hsign_abs σ, one_mul,
            abs_pow, abs_neg, abs_one, one_pow, one_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          have hdk : deriv (fun s : ℝ ↦ s * A k (σ k) * p (σ k)) t = A k (σ k) * p (σ k) := by
            have hd1 :
                HasDerivAt (fun s : ℝ ↦ s * A k (σ k) * p (σ k)) (1 * A k (σ k) * p (σ k)) t :=
              ((hasDerivAt_id t).mul_const _).mul_const _
            simpa only [one_mul] using hd1.deriv
          rw [smul_eq_mul, mul_comm, hdk, abs_mul,
            abs_of_nonneg (mul_nonneg (hA k (σ k)) (hp (σ k))), Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun r _ ↦ abs_nonneg _) fun r _ ↦ ?_)
            (mul_nonneg (hA k (σ k)) (hp (σ k)))
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg ht.1 (hA r (σ r))) (hp (σ r)))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht.2 (hA r (σ r))) (hp (σ r))
        · simp only [ite_eq_right hσ, deriv_const', abs_zero]
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hA k (σ k)) (hp (σ k)))
            (Finset.prod_nonneg fun r _ ↦ mul_nonneg (mul_nonneg hT (hA r (σ r))) (hp (σ r)))
      let fFac : Fin m → ℝ → ℝ := fun l s ↦
        let d := n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))
        Real.exp (-(s * coagColRate A p n l)) * (s * coagColRate A p n l) ^ d / (d)!
      have hfFac_le_one : ∀ l : Fin m, |fFac l t| ≤ 1 := by
        intro l
        dsimp only [fFac]
        have hx : 0 ≤ t * coagColRate A p n l := mul_nonneg ht.1 (coagColRate_nonneg hA hp n l)
        rw [abs_of_nonneg (by positivity)]
        exact exp_neg_mul_pow_div_factorial_le_one hx _
      have hp_abs : |pFun t| ≤ 1 := by
        dsimp only [pFun]
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ hfFac_le_one l
      have hdfFac_abs : ∀ l : Fin m, |deriv (fFac l) t| ≤ 2 * M * (clusterSize n : ℝ) := by
        intro l
        let σl := coagColRate A p n l
        let d := n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))
        have hx : 0 ≤ t * σl := mul_nonneg ht.1 (coagColRate_nonneg hA hp n l)
        have hσ_nn : 0 ≤ σl := coagColRate_nonneg hA hp n l
        cases hd : d with
        | zero =>
          have hfn0 : fFac l = fun s : ℝ ↦ Real.exp (-(s * σl)) := by
            ext s; simp [fFac, σl, d, hd]
          rw [hfn0]
          have hderiv0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * σl)))
              (Real.exp (-(t * σl)) * (-σl)) t := by
            simpa using (((hasDerivAt_id t).mul_const σl).neg).exp
          rw [hderiv0.deriv, abs_mul, abs_neg, abs_of_nonneg (Real.exp_pos _).le,
            abs_of_nonneg hσ_nn]
          have hexp1 : Real.exp (-(t * σl)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          calc
            Real.exp (-(t * σl)) * σl ≤ 1 * σl := mul_le_mul_of_nonneg_right hexp1 hσ_nn
            _ = σl := one_mul _
            _ ≤ M * (clusterSize n : ℝ) := hσ_le l
            _ ≤ 2 * M * (clusterSize n : ℝ) := by
                have : 0 ≤ M * (clusterSize n : ℝ) := mul_nonneg hM (Nat.cast_nonneg _)
                linarith
        | succ d' =>
          have hfnS : fFac l = fun s : ℝ ↦
              Real.exp (-(s * σl)) * (s * σl) ^ (d' + 1) / (d' + 1)! := by
            ext s; simp [fFac, σl, d, hd]
          rw [hfnS]
          have hderivS : HasDerivAt
              (fun s : ℝ ↦ Real.exp (-(s * σl)) * (s * σl) ^ (d' + 1) / (d' + 1)!)
              (σl * (Real.exp (-(t * σl)) * (t * σl) ^ d' / (d')! -
                Real.exp (-(t * σl)) * (t * σl) ^ (d' + 1) / (d' + 1)!)) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * σl)))
                (Real.exp (-(t * σl)) * (-σl)) t := by
              simpa using (((hasDerivAt_id t).mul_const σl).neg).exp
            have h2 : HasDerivAt (fun s : ℝ ↦ (s * σl) ^ (d' + 1))
                (((d' + 1 : ℕ) : ℝ) * (t * σl) ^ d' * (1 * σl)) t :=
              (((hasDerivAt_id t).mul_const σl).pow (d' + 1))
            have hmul := (h1.mul h2).div_const (((d' + 1)! : ℝ))
            convert hmul using 1
            have hne : ((d' : ℝ) + 1) ≠ 0 := by positivity
            have hfac : ((d' + 1)! : ℝ) = ((d' : ℝ) + 1) * ((d')! : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
            rw [hfac, Nat.cast_succ]
            field_simp [hne]
            ring
          rw [hderivS.deriv, abs_mul, abs_of_nonneg hσ_nn]
          have hsub_abs : |Real.exp (-(t * σl)) * (t * σl) ^ d' / (d')! -
              Real.exp (-(t * σl)) * (t * σl) ^ (d' + 1) / (d' + 1)!| ≤ 2 := by
            calc
              |Real.exp (-(t * σl)) * (t * σl) ^ d' / (d')! -
                  Real.exp (-(t * σl)) * (t * σl) ^ (d' + 1) / (d' + 1)!|
                ≤ |Real.exp (-(t * σl)) * (t * σl) ^ d' / (d')!| +
                  |Real.exp (-(t * σl)) * (t * σl) ^ (d' + 1) / (d' + 1)!| := abs_sub _ _
              _ = Real.exp (-(t * σl)) * (t * σl) ^ d' / (d')! +
                  Real.exp (-(t * σl)) * (t * σl) ^ (d' + 1) / (d' + 1)! := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
              _ ≤ 1 + 1 := add_le_add
                  (exp_neg_mul_pow_div_factorial_le_one hx d')
                  (exp_neg_mul_pow_div_factorial_le_one hx (d' + 1))
              _ = 2 := by norm_num
          calc
            σl * |Real.exp (-(t * σl)) * (t * σl) ^ d' / (d')! -
                Real.exp (-(t * σl)) * (t * σl) ^ (d' + 1) / (d' + 1)!|
              ≤ σl * 2 := mul_le_mul_of_nonneg_left hsub_abs hσ_nn
            _ ≤ (M * (clusterSize n : ℝ)) * 2 := mul_le_mul_of_nonneg_right (hσ_le l) (by norm_num)
            _ = 2 * M * (clusterSize n : ℝ) := by ring
      have hdp_abs : |deriv pFun t| ≤ (2 * (m : ℝ) * M) * (clusterSize n : ℝ) := by
        have hp_eq : pFun = fun s ↦ ∏ l : Fin m, fFac l s := rfl
        rw [hp_eq, deriv_fun_finsetProd fun l _ ↦ by
          dsimp only [fFac]
          refine (DifferentiableAt.mul ?_ ?_).div_const _
          · exact ((differentiableAt_id.mul_const _).neg).exp
          · exact (differentiableAt_id.mul_const _).pow _]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ l : Fin m, |(∏ r ∈ Finset.univ.erase l, fFac r t) • deriv (fFac l) t|
            ≤ ∑ l : Fin m, (2 * M * (clusterSize n : ℝ)) := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                rw [smul_eq_mul, mul_comm, abs_mul, Finset.abs_prod]
                have hrest : (∏ r ∈ Finset.univ.erase l, |fFac r t|) ≤ 1 :=
                  Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hfFac_le_one r
                calc
                  |deriv (fFac l) t| * ∏ r ∈ Finset.univ.erase l, |fFac r t|
                    ≤ (2 * M * (clusterSize n : ℝ)) * 1 :=
                        mul_le_mul (hdfFac_abs l) hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                          (by positivity)
                  _ = 2 * M * (clusterSize n : ℝ) := mul_one _
          _ = (2 * (m : ℝ) * M) * (clusterSize n : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      calc
        |deriv cFun t * pFun t + cFun t * deriv pFun t|
          ≤ |deriv cFun t * pFun t| + |cFun t * deriv pFun t| := abs_add_le _ _
        _ = |deriv cFun t| * |pFun t| + |cFun t| * |deriv pFun t| := by rw [abs_mul, abs_mul]
        _ ≤ (∑ σ : Equiv.Perm (Fin m), ∑ k ∈ I,
              (A k (σ k) * p (σ k)) * ∏ r ∈ I.erase k, (T * A r (σ r) * p (σ r))) * 1 +
            (∑ σ : Equiv.Perm (Fin m), ∏ k ∈ I, (T * A k (σ k) * p (σ k))) *
              ((2 * (m : ℝ) * M) * (clusterSize n : ℝ)) :=
              add_le_add (mul_le_mul hdc_abs hp_abs (abs_nonneg _) hc1_nn)
                (mul_le_mul hc_abs hdp_abs (abs_nonneg _) hc0_nn)
        _ ≤ (∑ σ : Equiv.Perm (Fin m), ∑ k ∈ I,
              (A k (σ k) * p (σ k)) * ∏ r ∈ I.erase k, (T * A r (σ r) * p (σ r))) *
              (clusterSize n : ℝ) +
            (∑ σ : Equiv.Perm (Fin m), ∏ k ∈ I, (T * A k (σ k) * p (σ k))) *
              (2 * (m : ℝ) * M) * (clusterSize n : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hn_pos hc1_nn
              linarith
    · simp only [ite_eq_right hcond, deriv_const', abs_zero]
      exact add_nonneg (mul_nonneg hc1_nn (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg hc0_nn (by positivity)) (Nat.cast_nonneg _))
  calc
    ∑ I : Finset (Fin m), |deriv (gI I) t|
      ≤ ∑ I : Finset (Fin m),
          ((∑ σ : Equiv.Perm (Fin m), ∑ k ∈ I,
            (A k (σ k) * p (σ k)) * ∏ r ∈ I.erase k, (T * A r (σ r) * p (σ r))) *
            (clusterSize n : ℝ) +
          (∑ σ : Equiv.Perm (Fin m), ∏ k ∈ I, (T * A k (σ k) * p (σ k))) *
            (2 * (m : ℝ) * M) * (clusterSize n : ℝ)) := Finset.sum_le_sum fun I _ ↦ hterm_bound I
    _ = (B₁ + B₀ * (2 * (m : ℝ) * M)) * (clusterSize n : ℝ) := by
          dsimp only [B₁, B₀]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
          ring

end ClosedForm

end Papers.arxiv_2401_12844
