module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Real.FewnomialCircuit.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2409_01651.WronskianRecursion

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort

/-!
# Bivariate Fewnomial System Reduction, Monomial Diffeomorphism, and Cubic Upper Bounds

Formalizes the reduction of positive-quadrant solutions of a real bivariate system `f(u, v) =
g(u, v) = 0` (`f` having at most `t` terms and `g` having at most `3` terms) to roots of a real
beta-monomial sum `F(x) = ∑ i, c_i * x ^ k_i * (1 - x) ^ l_i` on `(0, 1)`, together with the
collinear Newton polytope bound `2 * t - 2`, the `MvPolynomial (Fin 2) ℝ` support bridge, and the
cubic upper bound `t ^ 3 / 3 - 3 * t ^ 2 / 2 + 25 * t / 6 - 3` from `arXiv:2409.01651v1` under
standard Lean axioms.

## Main declarations and source correspondence (`trinomial_t-nomial.tex`, 126–177, 214–231)

* **Univariate generalized Descartes / Rolle bound on `(0, ∞)`**: `evalUnivariateGenPoly`,
  `finite_and_ncard_posRoots_le`.
* **Bivariate generalized polynomials & collinear trinomial bound** (`\label{Main_Poly}`,
  218–221): `bivariateGenPoly`, `bivariateGenPoly_eq_sum_realMonomial`, `posSolSetGen`,
  `ncard_posSolSetGen_one_le`, `ncard_posSolSetGen_two_le`,
  `ncard_posSolSetGen_of_exists_zero_coeff_le`, `ncard_posSolSetGen_collinear_le`.
* **Triangular Newton polytope monomial diffeomorphism & `betaSum` reduction**
  (`\label{Main.poly.modif}`, 220–231): `exists_opposite_sign_trinomial`,
  `monomialCoordEquiv`, `posSimplexEquivIoo`, `exists_betaSum_equiv_of_triangle`,
  `exists_betaSum_ncard_eq_of_triangle`, `ncard_posSolSetGen_le_or_exists_betaSum`,
  `multiplicitySumOnIoo_betaSum_le_of_le_two`, `ncard_zeros_betaSum_le_of_le_two`.
* **`MvPolynomial (Fin 2) ℝ` support bridge & cubic upper bound formula** (`\label{eq:sys1}`,
  127–176): `posSolSetMvPoly`,
  `exists_isPositiveVec_eval_ne_zero`, `exists_bivariateGenPoly_eq_mvPoly_eval`,
  `exists_posSolSetGen_eq_posSolSetMvPoly`, `fewnomialUpperBound`, `fewnomialUpperBoundNat`,
  `cast_fewnomialUpperBoundNat`, `fewnomialUpperBoundNat_eq_recursion_bound`,
  `fewnomialUpperBoundNat_mono`, `two_mul_sub_two_le_fewnomialUpperBoundNat`,
  `fewnomialUpperBoundNat_three`, `fewnomialUpperBoundNat_four`, `fewnomialUpperBoundNat_five`,
  `fewnomialUpperBoundNat_six`, `fewnomialUpperBoundNat_ten`,
  `fewnomialUpperBound_lt_mullerRegensburger`, `fewnomialUpperBound_le_mullerRegensburger`,
  `fewnomialUpperBound_lt_koiranPortierTavenas`, `fewnomialUpperBound_le_liRojasWang`,
  `fewnomialUpperBound_lt_liRojasWang`, `liRojasWangBound_three`, `liRojasWangBound_four`,
  `liRojasWangBound_five`, `liRojasWangBound_six`, `liRojasWangBound_ten`,
  `koiranPortierTavenasBound_three`, `koiranPortierTavenasBound_four`,
  `koiranPortierTavenasBound_five`, `koiranPortierTavenasBound_six`,
  `koiranPortierTavenasBound_ten`, `mullerRegensburgerBound_three`, `mullerRegensburgerBound_four`,
  `mullerRegensburgerBound_five`, `mullerRegensburgerBound_six`, `mullerRegensburgerBound_ten`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01651

open Set
open scoped Topology

/-! ### 1. Univariate Generalized Polynomials and Rolle Root Bound on `(0, ∞)` -/

/-- Univariate generalized polynomial `∑ i : Fin t, c i * u ^ a i` with real coefficients and real
exponents evaluated at `u : ℝ`. -/
noncomputable def evalUnivariateGenPoly {t : ℕ} (c a : Fin t → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin t, c i * u ^ a i

theorem evalUnivariateGenPoly_def {t : ℕ} (c a : Fin t → ℝ) :
    evalUnivariateGenPoly c a = fun u ↦ ∑ i : Fin t, c i * u ^ a i := rfl

@[simp, grind =]
theorem evalUnivariateGenPoly_apply {t : ℕ} (c a : Fin t → ℝ) (u : ℝ) :
    evalUnivariateGenPoly c a u = ∑ i : Fin t, c i * u ^ a i := rfl

private lemma card_finset_posRoots_le_of_hasDerivAt {h h' : ℝ → ℝ}
    (hderiv : ∀ u > 0, HasDerivAt h (h' u) u)
    {Z' : Set ℝ} (hZ'_eq : Z' = {u : ℝ | 0 < u ∧ h' u = 0}) (hZ'_fin : Z'.Finite)
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ {u : ℝ | 0 < u ∧ h u = 0}) :
    S.card ≤ Z'.ncard + 1 := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hcard0 | hpos
  · omega
  · obtain ⟨r, hr⟩ : ∃ r, S.card = r + 1 := ⟨S.card - 1, (Nat.sub_add_cancel hpos).symm⟩
    let e : Fin (r + 1) ↪o ℝ := S.orderEmbOfFin hr
    have he_mem : ∀ k : Fin (r + 1), 0 < e k ∧ h (e k) = 0 := fun k ↦ hS (S.orderEmbOfFin_mem hr k)
    have hex : ∀ j : Fin r, ∃ ξ ∈ Set.Ioo (e j.castSucc) (e j.succ), h' ξ = 0 := fun j ↦ by
      have hlt : e j.castSucc < e j.succ := e.strictMono Fin.castSucc_lt_succ
      have hu₁ : 0 < e j.castSucc := (he_mem j.castSucc).1
      have hcont : ContinuousOn h (Set.Icc (e j.castSucc) (e j.succ)) := fun y hy ↦
        (hderiv y (lt_of_lt_of_le hu₁ hy.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_zero hlt hcont
        ((he_mem j.castSucc).2.trans (he_mem j.succ).2.symm)
      rw [(hderiv ξ (lt_trans hu₁ hξ.1)).deriv] at hdξ
      exact ⟨ξ, hξ, hdξ⟩
    choose ξ hξ_mem hξ_zero using hex
    have hξ_strict : StrictMono ξ := fun i j hij ↦ by
      have hle : e i.succ ≤ e j.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      exact lt_trans (hξ_mem i).2 (lt_of_le_of_lt hle (hξ_mem j).1)
    have hξ_in : ∀ j : Fin r, ξ j ∈ hZ'_fin.toFinset := fun j ↦ by
      rw [hZ'_fin.mem_toFinset, hZ'_eq]
      exact ⟨lt_trans (he_mem j.castSucc).1 (hξ_mem j).1, hξ_zero j⟩
    have hsub : Finset.univ.image ξ ⊆ hZ'_fin.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
      exact hξ_in j
    have hcard_le : r ≤ Z'.ncard := by
      rw [Set.ncard_eq_toFinset_card Z' hZ'_fin]
      calc r = (Finset.univ : Finset (Fin r)).card := by simp
        _ = (Finset.univ.image ξ).card :=
          (Finset.card_image_of_injective _ hξ_strict.injective).symm
        _ ≤ hZ'_fin.toFinset.card := Finset.card_le_card hsub
    omega

private lemma finite_and_ncard_posRoots_le_of_hasDerivAt {h h' : ℝ → ℝ}
    (hderiv : ∀ u > 0, HasDerivAt h (h' u) u)
    (hZ'_fin : {u : ℝ | 0 < u ∧ h' u = 0}.Finite) :
    {u : ℝ | 0 < u ∧ h u = 0}.Finite ∧
      {u : ℝ | 0 < u ∧ h u = 0}.ncard ≤ {u : ℝ | 0 < u ∧ h' u = 0}.ncard + 1 := by
  let Z := {u : ℝ | 0 < u ∧ h u = 0}
  have hZ_fin : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ :=
      Set.Infinite.exists_subset_card_eq hinf ({u : ℝ | 0 < u ∧ h' u = 0}.ncard + 2)
    have hle := card_finset_posRoots_le_of_hasDerivAt hderiv rfl hZ'_fin hS_sub
    omega
  refine ⟨hZ_fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hZ_fin]
  exact card_finset_posRoots_le_of_hasDerivAt hderiv rfl hZ'_fin
    (fun _ hx ↦ hZ_fin.mem_toFinset.mp hx)

/-- Any univariate generalized polynomial `∑ i : Fin t, c i * u ^ a i` (`1 ≤ t`) that is not
identically zero on `(0, ∞)` has a finite set of positive roots of cardinality at most `t - 1`. -/
theorem finite_and_ncard_posRoots_le {t : ℕ} (ht : 1 ≤ t) {c a : Fin t → ℝ}
    (hNeZero : ∃ u > 0, evalUnivariateGenPoly c a u ≠ 0) :
    {u : ℝ | 0 < u ∧ evalUnivariateGenPoly c a u = 0}.Finite ∧
      {u : ℝ | 0 < u ∧ evalUnivariateGenPoly c a u = 0}.ncard ≤ t - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  clear ht
  induction m with
  | zero =>
    rcases hNeZero with ⟨u₀, _, hne₀⟩
    rw [evalUnivariateGenPoly_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hne₀
    have hc0 : c 0 ≠ 0 := left_ne_zero_of_mul hne₀
    have hempty : {u : ℝ | 0 < u ∧ evalUnivariateGenPoly c a u = 0} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, evalUnivariateGenPoly_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero, mem_empty_iff_false, iff_false, not_and]
      intro hu
      exact mul_ne_zero hc0 (Real.rpow_pos_of_pos hu (a 0)).ne'
    rw [hempty]
    exact ⟨finite_empty, by simp⟩
  | succ m ih =>
    let h : ℝ → ℝ := fun u ↦ c 0 + ∑ i : Fin (m + 1), c i.succ * u ^ (a i.succ - a 0)
    have hfac : ∀ u > 0, evalUnivariateGenPoly c a u = u ^ a 0 * h u := fun u hu ↦ by
      rw [evalUnivariateGenPoly_apply, Fin.sum_univ_succ]
      dsimp only [h]
      rw [mul_add, Finset.mul_sum, mul_comm (u ^ a 0) (c 0)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (u ^ a 0) (c i.succ), mul_assoc, ← Real.rpow_add hu]
      ring_nf
    have hset : {u : ℝ | 0 < u ∧ evalUnivariateGenPoly c a u = 0} =
        {u : ℝ | 0 < u ∧ h u = 0} := by
      ext u
      simp only [mem_ofPred_eq]
      refine and_congr_right fun hu ↦ ?_
      rw [hfac u hu, mul_eq_zero_iff_left (Real.rpow_pos_of_pos hu (a 0)).ne']
    let c' : Fin (m + 1) → ℝ := fun i ↦ c i.succ * (a i.succ - a 0)
    let a' : Fin (m + 1) → ℝ := fun i ↦ a i.succ - a 0
    have hderiv : ∀ u > 0, HasDerivAt h (u⁻¹ * evalUnivariateGenPoly c' a' u) u := fun u hu ↦ by
      have hsum : HasDerivAt (fun y ↦ ∑ i : Fin (m + 1), c i.succ * y ^ (a i.succ - a 0))
          (∑ i : Fin (m + 1), c i.succ * ((a i.succ - a 0) * u ^ (a i.succ - a 0 - 1))) u :=
        HasDerivAt.fun_sum fun i _ ↦
          (Real.hasDerivAt_rpow_const (p := a i.succ - a 0) (Or.inl hu.ne')).const_mul (c i.succ)
      have hconst := (hasDerivAt_const u (c 0)).add hsum
      refine hconst.congr_deriv ?_
      rw [zero_add, evalUnivariateGenPoly_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrpow : u ^ (a i.succ - a 0 - 1) = u ^ (a i.succ - a 0) * u⁻¹ := by
        rw [Real.rpow_sub hu, Real.rpow_one, div_eq_mul_inv]
      dsimp only [c', a']
      rw [hrpow]
      ring
    rw [hset]
    by_cases hne' : ∃ u > 0, evalUnivariateGenPoly c' a' u ≠ 0
    · obtain ⟨hfin', hncard'⟩ := ih hne'
      have hZ'_eq : {u : ℝ | 0 < u ∧ u⁻¹ * evalUnivariateGenPoly c' a' u = 0} =
          {u : ℝ | 0 < u ∧ evalUnivariateGenPoly c' a' u = 0} := by
        ext u
        simp only [mem_ofPred_eq]
        exact and_congr_right fun hu ↦ mul_eq_zero_iff_left (inv_ne_zero hu.ne')
      rw [← hZ'_eq] at hfin' hncard'
      obtain ⟨hfin_h, hncard_h⟩ := finite_and_ncard_posRoots_le_of_hasDerivAt hderiv hfin'
      exact ⟨hfin_h, by omega⟩
    · push Not at hne'
      have hderiv0 : ∀ u > 0, HasDerivAt h 0 u := fun u hu ↦ by
        have hd := hderiv u hu
        rwa [hne' u hu, mul_zero] at hd
      have hslope : ∀ {u v : ℝ}, 0 < u → u < v → h u = h v := fun {u v} hu huv ↦ by
        obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope h huv
          (fun z hz ↦ (hderiv0 z (lt_of_lt_of_le hu hz.1)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hderiv0 z (lt_trans hu hz.1)).differentiableAt.differentiableWithinAt)
        rw [(hderiv0 ξ (lt_trans hu hξ.1)).deriv, eq_comm, div_eq_zero_iff] at hsl
        linarith [hsl.resolve_right (sub_ne_zero.mpr huv.ne')]
      rcases hNeZero with ⟨u₀, hu₀, hne₀⟩
      have hhu₀ : h u₀ ≠ 0 := fun hh0 ↦ hne₀ (by rw [hfac u₀ hu₀, hh0, mul_zero])
      have hempty : {u : ℝ | 0 < u ∧ h u = 0} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hu hhu
        apply hhu₀
        rcases lt_trichotomy u u₀ with hlt | rfl | hgt
        · exact (hslope hu hlt).symm.trans hhu
        · exact hhu
        · exact (hslope hu₀ hgt).trans hhu
      rw [hempty]
      exact ⟨finite_empty, by simp⟩

/-! ### 2. Bivariate Generalized Polynomials and Collinear Newton Polytope Bound -/

/-- Bivariate generalized polynomial `∑ i : Fin k, c i * z 0 ^ α i * z 1 ^ β i` evaluated at
`z : Fin 2 → ℝ`. -/
noncomputable def bivariateGenPoly {k : ℕ} (c α β : Fin k → ℝ) (z : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin k, c i * z 0 ^ α i * z 1 ^ β i

theorem bivariateGenPoly_def {k : ℕ} (c α β : Fin k → ℝ) :
    bivariateGenPoly c α β = fun z ↦ ∑ i : Fin k, c i * z 0 ^ α i * z 1 ^ β i := rfl

@[simp, grind =]
theorem bivariateGenPoly_apply {k : ℕ} (c α β : Fin k → ℝ) (z : Fin 2 → ℝ) :
    bivariateGenPoly c α β z = ∑ i : Fin k, c i * z 0 ^ α i * z 1 ^ β i := rfl

/-- Bridge rewriting `bivariateGenPoly c α β z` as a sum of `Fewnomial.realMonomial ![α i, β i] z`
terms. -/
theorem bivariateGenPoly_eq_sum_realMonomial {k : ℕ} (c α β : Fin k → ℝ) (z : Fin 2 → ℝ) :
    bivariateGenPoly c α β z = ∑ i : Fin k, c i * Fewnomial.realMonomial ![α i, β i] z := by
  rw [bivariateGenPoly_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fewnomial.realMonomial_def, Fin.prod_univ_two]
  simp [mul_assoc]

/-- Positive-quadrant common zero set `{z ∈ ℝ_{>0}^2 | f(z) = 0 ∧ g(z) = 0}` of a `t`-term and a
`k`-term bivariate generalized polynomial. -/
def posSolSetGen {t k : ℕ} (a α β : Fin t → ℝ) (b γ δ : Fin k → ℝ) : Set (Fin 2 → ℝ) :=
  {z | Fewnomial.IsPositiveVec z ∧ bivariateGenPoly a α β z = 0 ∧ bivariateGenPoly b γ δ z = 0}

theorem posSolSetGen_def {t k : ℕ} (a α β : Fin t → ℝ) (b γ δ : Fin k → ℝ) :
    posSolSetGen a α β b γ δ =
      {z | Fewnomial.IsPositiveVec z ∧
        bivariateGenPoly a α β z = 0 ∧ bivariateGenPoly b γ δ z = 0} := rfl

@[simp, grind =]
theorem mem_posSolSetGen_iff {t k : ℕ} {a α β : Fin t → ℝ} {b γ δ : Fin k → ℝ}
    {z : Fin 2 → ℝ} :
    z ∈ posSolSetGen a α β b γ δ ↔
      Fewnomial.IsPositiveVec z ∧
        bivariateGenPoly a α β z = 0 ∧ bivariateGenPoly b γ δ z = 0 := Iff.rfl

/-- Bridge expressing `posSolSetGen` via `Fewnomial.evalSystem` on the disjoint sum `Fin t ⊕ Fin k`
of exponent vectors. -/
theorem posSolSetGen_eq_evalSystem {t k : ℕ} (a α β : Fin t → ℝ) (b γ δ : Fin k → ℝ) :
    posSolSetGen a α β b γ δ =
      {z : Fin 2 → ℝ | Fewnomial.IsPositiveVec z ∧
        Fewnomial.evalSystem
          ![Sum.elim a (fun _ ↦ 0), Sum.elim (fun _ ↦ 0) b]
          (Sum.elim (fun i ↦ ![α i, β i]) (fun j ↦ ![γ j, δ j])) z = 0} := by
  ext z
  simp only [mem_posSolSetGen_iff, mem_ofPred_eq, funext_iff, Fin.forall_fin_two,
    Fewnomial.evalSystem_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.zero_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, bivariateGenPoly_eq_sum_realMonomial]

private lemma ncard_fiber_le_of_d1_ne_zero {t k : ℕ} (ht : 1 ≤ t)
    {a α β : Fin t → ℝ} {b γ δ : Fin k → ℝ}
    (hFin : (posSolSetGen a α β b γ δ).Finite)
    {d₀ d₁ s : ℝ} (hd₁ : d₁ ≠ 0) (hs : 0 < s)
    (hg_on_fiber : ∀ z : Fin 2 → ℝ, Fewnomial.IsPositiveVec z → z 0 ^ d₀ * z 1 ^ d₁ = s →
      bivariateGenPoly b γ δ z = 0) :
    {z ∈ posSolSetGen a α β b γ δ | z 0 ^ d₀ * z 1 ^ d₁ = s}.ncard ≤ t - 1 := by
  let φ : ℝ → Fin 2 → ℝ := fun u ↦ ![u, s ^ d₁⁻¹ * u ^ (-d₀ / d₁)]
  have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ by simpa [φ] using congrFun h 0
  have hφ_pos : ∀ u > 0, Fewnomial.IsPositiveVec (φ u) := fun u hu j ↦ by
    fin_cases j
    · simpa [φ] using hu
    · simp only [Fin.mk_one, φ, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_pos (Real.rpow_pos_of_pos hs d₁⁻¹) (Real.rpow_pos_of_pos hu (-d₀ / d₁))
  have hφ_rel : ∀ u > 0, (φ u 0) ^ d₀ * (φ u 1) ^ d₁ = s := fun u hu ↦ by
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hs.le, inv_mul_cancel₀ hd₁, Real.rpow_one,
      ← Real.rpow_mul hu.le, div_mul_cancel₀ (-d₀) hd₁,
      mul_left_comm (u ^ d₀) s (u ^ (-d₀)), ← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero,
      mul_one]
  let a' : Fin t → ℝ := fun i ↦ a i * (s ^ d₁⁻¹) ^ β i
  let ν : Fin t → ℝ := fun i ↦ α i + (-d₀ / d₁) * β i
  have hφ_f : ∀ u > 0, bivariateGenPoly a α β (φ u) = evalUnivariateGenPoly a' ν u := fun u hu ↦ by
    simp only [bivariateGenPoly_apply, evalUnivariateGenPoly_apply, φ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, a', ν]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hu.le]
    calc a i * u ^ α i * ((s ^ d₁⁻¹) ^ β i * u ^ (-d₀ / d₁ * β i))
        = a i * (s ^ d₁⁻¹) ^ β i * (u ^ α i * u ^ (-d₀ / d₁ * β i)) := by ring
      _ = a i * (s ^ d₁⁻¹) ^ β i * u ^ (α i + -d₀ / d₁ * β i) := by rw [← Real.rpow_add hu]
  have hNeZero_a' : ∃ u > 0, evalUnivariateGenPoly a' ν u ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : φ '' Set.Ioi (0 : ℝ) ⊆ posSolSetGen a α β b γ δ := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hφ_pos u hu, (hφ_f u hu).trans (hall u hu),
        hg_on_fiber (φ u) (hφ_pos u hu) (hφ_rel u hu)⟩
    exact ((Set.Ioi_infinite (0 : ℝ)).image hφ_inj.injOn) (hFin.subset hsub)
  obtain ⟨hU_fin, hU_ncard⟩ := finite_and_ncard_posRoots_le ht hNeZero_a'
  have hfib_sub : {z ∈ posSolSetGen a α β b γ δ | z 0 ^ d₀ * z 1 ^ d₁ = s} ⊆
      φ '' {u : ℝ | 0 < u ∧ evalUnivariateGenPoly a' ν u = 0} := by
    rintro z ⟨⟨hz_pos, hzf, _⟩, hzs⟩
    have hz0 : 0 < z 0 := hz_pos 0
    have hz1 : 0 < z 1 := hz_pos 1
    have hφz : φ (z 0) = z := by
      ext j
      fin_cases j
      · simp [φ]
      · simp only [Fin.mk_one, φ, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hz1_pow : z 1 ^ d₁ = s * (z 0) ^ (-d₀) := by
          rw [Real.rpow_neg hz0.le, ← div_eq_mul_inv, eq_div_iff (Real.rpow_pos_of_pos hz0 d₀).ne',
            mul_comm, hzs]
        calc s ^ d₁⁻¹ * z 0 ^ (-d₀ / d₁)
            = s ^ d₁⁻¹ * (z 0 ^ (-d₀)) ^ d₁⁻¹ := by
              rw [← Real.rpow_mul hz0.le, div_eq_mul_inv]
          _ = (s * z 0 ^ (-d₀)) ^ d₁⁻¹ :=
              (Real.mul_rpow hs.le (Real.rpow_nonneg hz0.le _)).symm
          _ = (z 1 ^ d₁) ^ d₁⁻¹ := by rw [hz1_pow]
          _ = z 1 := by rw [← Real.rpow_mul hz1.le, mul_inv_cancel₀ hd₁, Real.rpow_one]
    exact ⟨z 0, ⟨hz0, by rw [← hφ_f (z 0) hz0, hφz, hzf]⟩, hφz⟩
  exact (Set.ncard_le_ncard hfib_sub (hU_fin.image φ)).trans
    ((Set.ncard_image_le hU_fin).trans hU_ncard)

private lemma ncard_posSolSetGen_of_collinear_dir_le {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    {a α β : Fin t → ℝ} {b γ δ : Fin k → ℝ}
    (hNeZero : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0)
    {γ₀ δ₀ d₀ d₁ : ℝ} {μ : Fin k → ℝ}
    (hγ : ∀ j : Fin k, γ j = γ₀ + μ j * d₀)
    (hδ : ∀ j : Fin k, δ j = δ₀ + μ j * d₁)
    (hFin : (posSolSetGen a α β b γ δ).Finite) :
    (posSolSetGen a α β b γ δ).ncard ≤ (k - 1) * (t - 1) := by
  have hg_fac : ∀ z : Fin 2 → ℝ, Fewnomial.IsPositiveVec z →
      bivariateGenPoly b γ δ z =
        (z 0 ^ γ₀ * z 1 ^ δ₀) * evalUnivariateGenPoly b μ (z 0 ^ d₀ * z 1 ^ d₁) := fun z hz ↦ by
    have hz0 : 0 < z 0 := hz 0
    have hz1 : 0 < z 1 := hz 1
    rw [bivariateGenPoly_apply, evalUnivariateGenPoly_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hγ j, hδ j, Real.rpow_add hz0, Real.rpow_add hz1,
      mul_comm (μ j) d₀, mul_comm (μ j) d₁, Real.rpow_mul hz0.le, Real.rpow_mul hz1.le,
      Real.mul_rpow (Real.rpow_nonneg hz0.le _) (Real.rpow_nonneg hz1.le _)]
    ring
  by_cases hd : d₀ = 0 ∧ d₁ = 0
  · rcases hd with ⟨rfl, rfl⟩
    rcases hNeZero with ⟨z₀, hz₀, hne₀⟩
    have h1_ne : evalUnivariateGenPoly b μ 1 ≠ 0 := fun h0 ↦
      hne₀ (by rw [hg_fac z₀ hz₀, Real.rpow_zero, Real.rpow_zero, mul_one, h0, mul_zero])
    have hempty : posSolSetGen a α β b γ δ = ∅ := by
      ext z
      simp only [mem_posSolSetGen_iff, mem_empty_iff_false, iff_false, not_and]
      intro hz _ hgz
      rw [hg_fac z hz, Real.rpow_zero, Real.rpow_zero, mul_one] at hgz
      exact mul_ne_zero
        (mul_ne_zero (Real.rpow_pos_of_pos (hz 0) γ₀).ne' (Real.rpow_pos_of_pos (hz 1) δ₀).ne')
        h1_ne hgz
    rw [hempty]
    simp
  · have hNeZero_g : ∃ s > 0, evalUnivariateGenPoly b μ s ≠ 0 := by
      rcases hNeZero with ⟨z₀, hz₀, hne₀⟩
      refine ⟨z₀ 0 ^ d₀ * z₀ 1 ^ d₁,
        mul_pos (Real.rpow_pos_of_pos (hz₀ 0) d₀) (Real.rpow_pos_of_pos (hz₀ 1) d₁), ?_⟩
      intro hs0
      exact hne₀ (by rw [hg_fac z₀ hz₀, hs0, mul_zero])
    obtain ⟨hRg_fin, hRg_ncard⟩ := finite_and_ncard_posRoots_le hk hNeZero_g
    have hfib_le : ∀ s ∈ {s : ℝ | 0 < s ∧ evalUnivariateGenPoly b μ s = 0},
        {z ∈ posSolSetGen a α β b γ δ | z 0 ^ d₀ * z 1 ^ d₁ = s}.ncard ≤ t - 1 := by
      rintro s ⟨hs_pos, hs_zero⟩
      by_cases hd₁ : d₁ ≠ 0
      · refine ncard_fiber_le_of_d1_ne_zero ht hFin hd₁ hs_pos fun z hz hzs ↦ ?_
        rw [hg_fac z hz, hzs, hs_zero, mul_zero]
      · push Not at hd₁
        have hd₀ : d₀ ≠ 0 := fun hd₀ ↦ hd ⟨hd₀, hd₁⟩
        let swapEquiv : (Fin 2 → ℝ) ≃ (Fin 2 → ℝ) :=
          { toFun := fun z ↦ ![z 1, z 0]
            invFun := fun z ↦ ![z 1, z 0]
            left_inv := fun z ↦ by ext j; fin_cases j <;> simp
            right_inv := fun z ↦ by ext j; fin_cases j <;> simp }
        have hswap_poly : ∀ {m : ℕ} (c p q : Fin m → ℝ) (z : Fin 2 → ℝ),
            bivariateGenPoly c q p (swapEquiv z) = bivariateGenPoly c p q z := fun c p q z ↦ by
          simp only [bivariateGenPoly_apply, swapEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hswap_pos : ∀ z : Fin 2 → ℝ,
            Fewnomial.IsPositiveVec (swapEquiv z) ↔ Fewnomial.IsPositiveVec z := fun z ↦
          ⟨fun h j ↦ by fin_cases j <;> [exact h 1; exact h 0],
            fun h j ↦ by fin_cases j <;> [exact h 1; exact h 0]⟩
        have hFin_sw : (posSolSetGen a β α b δ γ).Finite := by
          refine (hFin.image swapEquiv).subset fun w hw ↦ ?_
          refine ⟨swapEquiv w, ?_, swapEquiv.left_inv w⟩
          rw [mem_posSolSetGen_iff] at hw ⊢
          rwa [hswap_pos, hswap_poly, hswap_poly]
        have hsw_fib : {z ∈ posSolSetGen a α β b γ δ | z 0 ^ d₀ * z 1 ^ d₁ = s}.ncard =
            {w ∈ posSolSetGen a β α b δ γ | w 0 ^ d₁ * w 1 ^ d₀ = s}.ncard := by
          refine Fewnomial.ncard_eq_of_subtype_equiv
            { toFun := fun z ↦ ⟨swapEquiv z.1, ?_⟩
              invFun := fun w ↦ ⟨swapEquiv w.1, ?_⟩
              left_inv := fun z ↦ Subtype.ext (swapEquiv.left_inv z.1)
              right_inv := fun w ↦ Subtype.ext (swapEquiv.right_inv w.1) }
          · rcases z with ⟨z, ⟨hzp, hzf, hzg⟩, hzs⟩
            refine ⟨⟨(hswap_pos z).mpr hzp, by rwa [hswap_poly], by rwa [hswap_poly]⟩, ?_⟩
            simpa [swapEquiv, mul_comm] using hzs
          · rcases w with ⟨w, ⟨hwp, hwf, hwg⟩, hws⟩
            refine ⟨⟨(hswap_pos w).mpr hwp, by rwa [hswap_poly], by rwa [hswap_poly]⟩, ?_⟩
            simpa [swapEquiv, mul_comm] using hws
        rw [hsw_fib]
        refine ncard_fiber_le_of_d1_ne_zero ht hFin_sw hd₀ hs_pos fun w hw hws ↦ ?_
        have hzp : Fewnomial.IsPositiveVec (swapEquiv w) := (hswap_pos w).mpr hw
        have hzs : (swapEquiv w) 0 ^ d₀ * (swapEquiv w) 1 ^ d₁ = s := by
          simpa [swapEquiv, mul_comm] using hws
        rw [← hswap_poly b δ γ w, hg_fac (swapEquiv w) hzp, hzs, hs_zero, mul_zero]
    classical
    let S := hFin.toFinset
    let T := hRg_fin.toFinset
    let proj : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 ^ d₀ * z 1 ^ d₁
    have hS_sub : S ⊆ T.biUnion (fun s ↦ S.filter (fun z ↦ proj z = s)) := by
      intro z hz
      rcases hFin.mem_toFinset.mp hz with ⟨hz_pos, _, hzg⟩
      have hproj_mem : proj z ∈ T := by
        rw [hRg_fin.mem_toFinset]
        refine ⟨mul_pos (Real.rpow_pos_of_pos (hz_pos 0) d₀) (Real.rpow_pos_of_pos (hz_pos 1) d₁),
          ?_⟩
        rw [hg_fac z hz_pos] at hzg
        exact (mul_eq_zero.mp hzg).resolve_left
          (mul_ne_zero (Real.rpow_pos_of_pos (hz_pos 0) γ₀).ne'
            (Real.rpow_pos_of_pos (hz_pos 1) δ₀).ne')
      exact Finset.mem_biUnion.mpr ⟨proj z, hproj_mem, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
    have hfilter_le : ∀ s ∈ T, (S.filter (fun z ↦ proj z = s)).card ≤ t - 1 := fun s hs ↦ by
      have hfin_fib : {z ∈ posSolSetGen a α β b γ δ | z 0 ^ d₀ * z 1 ^ d₁ = s}.Finite :=
        hFin.subset fun _ h ↦ h.1
      have heq_finset : S.filter (fun z ↦ proj z = s) = hfin_fib.toFinset := by
        ext z
        simp [S, proj, hFin.mem_toFinset]
      rw [heq_finset, ← Set.ncard_eq_toFinset_card _ hfin_fib]
      exact hfib_le s (hRg_fin.mem_toFinset.mp hs)
    rw [Set.ncard_eq_toFinset_card _ hFin]
    calc S.card
        ≤ (T.biUnion (fun s ↦ S.filter (fun z ↦ proj z = s))).card := Finset.card_le_card hS_sub
      _ ≤ ∑ s ∈ T, (S.filter (fun z ↦ proj z = s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ T, (t - 1) := Finset.sum_le_sum hfilter_le
      _ = T.card * (t - 1) := by simp
      _ = {s : ℝ | 0 < s ∧ evalUnivariateGenPoly b μ s = 0}.ncard * (t - 1) := by
          rw [Set.ncard_eq_toFinset_card _ hRg_fin]
      _ ≤ (k - 1) * (t - 1) := Nat.mul_le_mul_right (t - 1) hRg_ncard

/-- When `g` is a `1`-term bivariate generalized polynomial that is not identically zero on the
positive quadrant, `posSolSetGen a α β b γ δ` is empty and has `ncard = 0`. -/
theorem ncard_posSolSetGen_one_le {t : ℕ} {a α β : Fin t → ℝ}
    {b γ δ : Fin 1 → ℝ}
    (hNeZero : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0) :
    (posSolSetGen a α β b γ δ).Finite ∧ (posSolSetGen a α β b γ δ).ncard = 0 := by
  rcases hNeZero with ⟨z₀, _, hne₀⟩
  simp only [bivariateGenPoly_apply, Fin.sum_univ_one] at hne₀
  have hb0 : b 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne₀)
  have hempty : posSolSetGen a α β b γ δ = ∅ := by
    ext z
    simp only [mem_posSolSetGen_iff, bivariateGenPoly_apply, Fin.sum_univ_one,
      mem_empty_iff_false, iff_false, not_and]
    intro hz _
    exact mul_ne_zero (mul_ne_zero hb0 (Real.rpow_pos_of_pos (hz 0) (γ 0)).ne')
      (Real.rpow_pos_of_pos (hz 1) (δ 0)).ne'
  rw [hempty]
  exact ⟨finite_empty, Set.ncard_empty _⟩

/-- When `g` is a `2`-term bivariate generalized polynomial that is not identically zero on the
positive quadrant and `posSolSetGen a α β b γ δ` is finite, its cardinality is at most `t - 1`. -/
theorem ncard_posSolSetGen_two_le {t : ℕ} (ht : 1 ≤ t) {a α β : Fin t → ℝ}
    {b γ δ : Fin 2 → ℝ}
    (hNeZero : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0)
    (hFin : (posSolSetGen a α β b γ δ).Finite) :
    (posSolSetGen a α β b γ δ).ncard ≤ t - 1 := by
  have hle := ncard_posSolSetGen_of_collinear_dir_le ht (by norm_num : 1 ≤ 2) hNeZero
    (γ₀ := γ 0) (δ₀ := δ 0) (d₀ := γ 1 - γ 0) (d₁ := δ 1 - δ 0) (μ := ![0, 1])
    (fun j ↦ by fin_cases j <;> simp)
    (fun j ↦ by fin_cases j <;> simp) hFin
  simpa using hle

/-- When a `3`-term bivariate generalized polynomial `g` has at least one zero coefficient, is not
identically zero on the positive quadrant, and `posSolSetGen a α β b γ δ` is finite, its
cardinality is at most `t - 1`. -/
theorem ncard_posSolSetGen_of_exists_zero_coeff_le {t : ℕ} (ht : 1 ≤ t)
    {a α β : Fin t → ℝ} {b γ δ : Fin 3 → ℝ}
    (hZero : ∃ j : Fin 3, b j = 0)
    (hNeZero : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0)
    (hFin : (posSolSetGen a α β b γ δ).Finite) :
    (posSolSetGen a α β b γ δ).ncard ≤ t - 1 := by
  rcases hZero with ⟨j₀, hj₀⟩
  let b' : Fin 2 → ℝ := fun i ↦ b (j₀.succAbove i)
  let γ' : Fin 2 → ℝ := fun i ↦ γ (j₀.succAbove i)
  let δ' : Fin 2 → ℝ := fun i ↦ δ (j₀.succAbove i)
  have hg_eq : ∀ z : Fin 2 → ℝ, bivariateGenPoly b γ δ z = bivariateGenPoly b' γ' δ' z := fun z ↦ by
    rw [bivariateGenPoly_apply, Fin.sum_univ_succAbove _ j₀, hj₀, zero_mul, zero_mul, zero_add,
      bivariateGenPoly_apply]
  have hset_eq : posSolSetGen a α β b γ δ = posSolSetGen a α β b' γ' δ' := by
    ext z
    simp only [mem_posSolSetGen_iff, hg_eq z]
  rw [hset_eq] at hFin ⊢
  refine ncard_posSolSetGen_two_le ht ?_ hFin
  rcases hNeZero with ⟨z₀, hz₀, hne₀⟩
  exact ⟨z₀, hz₀, by rwa [← hg_eq z₀]⟩

/-- Collinear Newton polytope upper bound: if `1 ≤ t`, the `3`-term generalized polynomial `g` is
not identically zero on the positive quadrant, its exponent vectors `(γ j, δ j)` are collinear, and
`posSolSetGen a α β b γ δ` is finite, then `(posSolSetGen a α β b γ δ).ncard ≤ 2 * t - 2`. -/
theorem ncard_posSolSetGen_collinear_le {t : ℕ} (ht : 1 ≤ t)
    {a α β : Fin t → ℝ} {b γ δ : Fin 3 → ℝ}
    (hNeZero : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0)
    (hCollinear : (γ 1 - γ 0) * (δ 2 - δ 0) - (γ 2 - γ 0) * (δ 1 - δ 0) = 0)
    (hFin : (posSolSetGen a α β b γ δ).Finite) :
    (posSolSetGen a α β b γ δ).ncard ≤ 2 * t - 2 := by
  have h2t : (3 - 1) * (t - 1) = 2 * t - 2 := by omega
  rw [← h2t]
  by_cases h1 : γ 1 - γ 0 ≠ 0
  · let lam₂ : ℝ := (γ 2 - γ 0) / (γ 1 - γ 0)
    refine ncard_posSolSetGen_of_collinear_dir_le ht (by norm_num) hNeZero
      (γ₀ := γ 0) (δ₀ := δ 0) (d₀ := γ 1 - γ 0) (d₁ := δ 1 - δ 0) (μ := ![0, 1, lam₂])
      (fun j ↦ by
        fin_cases j
        · simp
        · simp
        · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, lam₂]
          rw [div_mul_cancel₀ _ h1]; ring)
      (fun j ↦ by
        fin_cases j
        · simp
        · simp
        · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, lam₂]
          apply mul_right_cancel₀ h1
          calc δ 2 * (γ 1 - γ 0)
              = δ 0 * (γ 1 - γ 0) + (γ 2 - γ 0) * (δ 1 - δ 0) := by linarith
            _ = (δ 0 + (γ 2 - γ 0) / (γ 1 - γ 0) * (δ 1 - δ 0)) * (γ 1 - γ 0) := by
                rw [add_mul, mul_right_comm _ (δ 1 - δ 0), div_mul_cancel₀ _ h1]) hFin
  · push Not at h1
    by_cases h1' : δ 1 - δ 0 ≠ 0
    · have h2 : γ 2 - γ 0 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at hCollinear
        exact (mul_eq_zero.mp hCollinear).resolve_right h1'
      let lam₂ : ℝ := (δ 2 - δ 0) / (δ 1 - δ 0)
      refine ncard_posSolSetGen_of_collinear_dir_le ht (by norm_num) hNeZero
        (γ₀ := γ 0) (δ₀ := δ 0) (d₀ := 0) (d₁ := δ 1 - δ 0) (μ := ![0, 1, lam₂])
        (fun j ↦ by
          fin_cases j
          · simp
          · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
              add_zero]; linarith
          · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, mul_zero, add_zero]; linarith)
        (fun j ↦ by
          fin_cases j
          · simp
          · simp
          · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, lam₂]
            rw [div_mul_cancel₀ _ h1']; ring) hFin
    · push Not at h1'
      refine ncard_posSolSetGen_of_collinear_dir_le ht (by norm_num) hNeZero
        (γ₀ := γ 0) (δ₀ := δ 0) (d₀ := γ 2 - γ 0) (d₁ := δ 2 - δ 0) (μ := ![0, 0, 1])
        (fun j ↦ by
          fin_cases j
          · simp
          · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul,
              add_zero]; linarith
          · simp)
        (fun j ↦ by
          fin_cases j
          · simp
          · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul,
              add_zero]; linarith
          · simp) hFin

/-! ### 3. Triangular Newton Polytope Monomial Diffeomorphism and `betaSum` Reduction -/

/-- If a `3`-term generalized polynomial `g` with triangular Newton polytope and nonzero
coefficients admits a positive root, there is a cyclic reordering `(j₀, j₁, j₂)` of `(0, 1, 2)`
whose ratios `b j₁ / (-b j₀)` and `b j₂ / (-b j₀)` are both strictly positive. -/
theorem exists_opposite_sign_trinomial {b γ δ : Fin 3 → ℝ}
    (hTri : (γ 1 - γ 0) * (δ 2 - δ 0) - (γ 2 - γ 0) * (δ 1 - δ 0) ≠ 0)
    (hb : ∀ j : Fin 3, b j ≠ 0)
    (hSol : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z = 0) :
    ∃ j₀ j₁ j₂ : Fin 3,
      0 < b j₁ / (-b j₀) ∧ 0 < b j₂ / (-b j₀) ∧
      (γ j₁ - γ j₀) * (δ j₂ - δ j₀) - (γ j₂ - γ j₀) * (δ j₁ - δ j₀) ≠ 0 ∧
      ∀ z : Fin 2 → ℝ, Fewnomial.IsPositiveVec z →
        (bivariateGenPoly b γ δ z = 0 ↔
          -1 + (b j₁ / (-b j₀)) * z 0 ^ (γ j₁ - γ j₀) * z 1 ^ (δ j₁ - δ j₀) +
            (b j₂ / (-b j₀)) * z 0 ^ (γ j₂ - γ j₀) * z 1 ^ (δ j₂ - δ j₀) = 0) := by
  rcases hSol with ⟨z₀, hz₀, hgz₀⟩
  let w : Fin 3 → ℝ := fun j ↦ z₀ 0 ^ γ j * z₀ 1 ^ δ j
  have hw_pos : ∀ j : Fin 3, 0 < w j := fun j ↦
    mul_pos (Real.rpow_pos_of_pos (hz₀ 0) (γ j)) (Real.rpow_pos_of_pos (hz₀ 1) (δ j))
  have hsum0 : b 0 * w 0 + b 1 * w 1 + b 2 * w 2 = 0 := by
    simpa [bivariateGenPoly_apply, Fin.sum_univ_three, w, mul_assoc] using hgz₀
  have hnot_same : ¬ (0 < b 0 * b 1 ∧ 0 < b 1 * b 2) := by
    rintro ⟨h01, h12⟩
    rcases lt_or_gt_of_ne (hb 1) with hb1_neg | hb1_pos
    · have hb0_neg : b 0 < 0 := by nlinarith
      have hb2_neg : b 2 < 0 := by nlinarith
      nlinarith [hw_pos 0, hw_pos 1, hw_pos 2]
    · have hb0_pos : 0 < b 0 := by nlinarith
      have hb2_pos : 0 < b 2 := by nlinarith
      nlinarith [hw_pos 0, hw_pos 1, hw_pos 2]
  have hratio_pos : ∀ {x y : ℝ}, x * y < 0 → 0 < y / (-x) := fun {x y} hxy ↦ by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hxy.ne) with hx_neg | hx_pos
    · exact div_pos (by nlinarith) (neg_pos.mpr hx_neg)
    · exact div_pos_of_neg_of_neg (by nlinarith) (neg_neg_of_pos hx_pos)
  have hnorm_iff : ∀ (j₀ j₁ j₂ : Fin 3),
      (∀ z : Fin 2 → ℝ, bivariateGenPoly b γ δ z =
        b j₀ * z 0 ^ γ j₀ * z 1 ^ δ j₀ + b j₁ * z 0 ^ γ j₁ * z 1 ^ δ j₁ +
          b j₂ * z 0 ^ γ j₂ * z 1 ^ δ j₂) →
      ∀ z : Fin 2 → ℝ, Fewnomial.IsPositiveVec z →
        (bivariateGenPoly b γ δ z = 0 ↔
          -1 + (b j₁ / (-b j₀)) * z 0 ^ (γ j₁ - γ j₀) * z 1 ^ (δ j₁ - δ j₀) +
            (b j₂ / (-b j₀)) * z 0 ^ (γ j₂ - γ j₀) * z 1 ^ (δ j₂ - δ j₀) = 0) :=
    fun j₀ j₁ j₂ hperm z hz ↦ by
      have hz0 : 0 < z 0 := hz 0
      have hz1 : 0 < z 1 := hz 1
      have hbj₀ : b j₀ ≠ 0 := hb j₀
      have hfac_ne : -b j₀ * z 0 ^ γ j₀ * z 1 ^ δ j₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hbj₀) (Real.rpow_pos_of_pos hz0 _).ne')
          (Real.rpow_pos_of_pos hz1 _).ne'
      have hid : bivariateGenPoly b γ δ z = (-b j₀ * z 0 ^ γ j₀ * z 1 ^ δ j₀) *
          (-1 + (b j₁ / (-b j₀)) * z 0 ^ (γ j₁ - γ j₀) * z 1 ^ (δ j₁ - δ j₀) +
            (b j₂ / (-b j₀)) * z 0 ^ (γ j₂ - γ j₀) * z 1 ^ (δ j₂ - δ j₀)) := by
        rw [hperm z, Real.rpow_sub hz0, Real.rpow_sub hz1, Real.rpow_sub hz0, Real.rpow_sub hz1]
        have hp0 : z 0 ^ γ j₀ ≠ 0 := (Real.rpow_pos_of_pos hz0 _).ne'
        have hp1 : z 1 ^ δ j₀ ≠ 0 := (Real.rpow_pos_of_pos hz1 _).ne'
        field_simp [hbj₀, hp0, hp1]
        ring
      rw [hid, mul_eq_zero_iff_left hfac_ne]
  by_cases h12 : 0 < b 1 * b 2
  · have h01_le : b 0 * b 1 ≤ 0 := le_of_not_gt fun h01 ↦ hnot_same ⟨h01, h12⟩
    have h01 : b 0 * b 1 < 0 := lt_of_le_of_ne h01_le (mul_ne_zero (hb 0) (hb 1))
    have h02 : b 0 * b 2 < 0 := by
      have hsq : 0 < b 1 ^ 2 := sq_pos_of_ne_zero (hb 1)
      nlinarith
    exact ⟨0, 1, 2, hratio_pos h01, hratio_pos h02, hTri,
      hnorm_iff 0 1 2 (fun z ↦ by simp [bivariateGenPoly_apply, Fin.sum_univ_three])⟩
  · have h12_lt : b 1 * b 2 < 0 := lt_of_le_of_ne (le_of_not_gt h12) (mul_ne_zero (hb 1) (hb 2))
    by_cases h20 : 0 < b 2 * b 0
    · have h10 : b 1 * b 0 < 0 := by
        have hsq : 0 < b 2 ^ 2 := sq_pos_of_ne_zero (hb 2)
        nlinarith
      refine ⟨1, 2, 0, hratio_pos h12_lt, hratio_pos h10, ?_,
        hnorm_iff 1 2 0 (fun z ↦ by simp [bivariateGenPoly_apply, Fin.sum_univ_three]; ring)⟩
      intro h0
      exact hTri (by linarith)
    · have h20_lt : b 2 * b 0 < 0 := lt_of_le_of_ne (le_of_not_gt h20) (mul_ne_zero (hb 2) (hb 0))
      have h21_lt : b 2 * b 1 < 0 := by linarith
      refine ⟨2, 0, 1, hratio_pos h20_lt, hratio_pos h21_lt, ?_,
        hnorm_iff 2 0 1 (fun z ↦ by simp [bivariateGenPoly_apply, Fin.sum_univ_three]; ring)⟩
      intro h0
      exact hTri (by linarith)

/-- Explicit monomial diffeomorphism on the positive quadrant `ℝ_{>0}^2` sending
`z ↦ ![b₁ * z 0 ^ γ₁ * z 1 ^ δ₁, b₂ * z 0 ^ γ₂ * z 1 ^ δ₂]` whenever `b₁ > 0`, `b₂ > 0`, and
`γ₁ * δ₂ - γ₂ * δ₁ ≠ 0`, inverted via `Fewnomial.logVec` and `Fewnomial.expVec`. -/
noncomputable def monomialCoordEquiv {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {γ₁ δ₁ γ₂ δ₂ : ℝ} (hdet : γ₁ * δ₂ - γ₂ * δ₁ ≠ 0) :
    {z : Fin 2 → ℝ // Fewnomial.IsPositiveVec z} ≃
      {w : Fin 2 → ℝ // Fewnomial.IsPositiveVec w} where
  toFun z := ⟨![b₁ * z.1 0 ^ γ₁ * z.1 1 ^ δ₁, b₂ * z.1 0 ^ γ₂ * z.1 1 ^ δ₂], fun j ↦ by
    fin_cases j
    · exact mul_pos (mul_pos hb₁ (Real.rpow_pos_of_pos (z.2 0) γ₁))
        (Real.rpow_pos_of_pos (z.2 1) δ₁)
    · exact mul_pos (mul_pos hb₂ (Real.rpow_pos_of_pos (z.2 0) γ₂))
        (Real.rpow_pos_of_pos (z.2 1) δ₂)⟩
  invFun w := ⟨Fewnomial.expVec
    ![(δ₂ * (Fewnomial.logVec w.1 0 - Real.log b₁) -
        δ₁ * (Fewnomial.logVec w.1 1 - Real.log b₂)) / (γ₁ * δ₂ - γ₂ * δ₁),
      (-γ₂ * (Fewnomial.logVec w.1 0 - Real.log b₁) +
        γ₁ * (Fewnomial.logVec w.1 1 - Real.log b₂)) / (γ₁ * δ₂ - γ₂ * δ₁)],
    Fewnomial.isPositiveVec_expVec _⟩
  left_inv z := Subtype.ext <| by
    have hz0 : 0 < z.1 0 := z.2 0
    have hz1 : 0 < z.1 1 := z.2 1
    have hlog0 : Real.log (b₁ * z.1 0 ^ γ₁ * z.1 1 ^ δ₁) =
        Real.log b₁ + γ₁ * Real.log (z.1 0) + δ₁ * Real.log (z.1 1) := by
      rw [Real.log_mul (mul_pos hb₁ (Real.rpow_pos_of_pos hz0 γ₁)).ne'
          (Real.rpow_pos_of_pos hz1 δ₁).ne',
        Real.log_mul hb₁.ne' (Real.rpow_pos_of_pos hz0 γ₁).ne',
        Real.log_rpow hz0, Real.log_rpow hz1]
    have hlog1 : Real.log (b₂ * z.1 0 ^ γ₂ * z.1 1 ^ δ₂) =
        Real.log b₂ + γ₂ * Real.log (z.1 0) + δ₂ * Real.log (z.1 1) := by
      rw [Real.log_mul (mul_pos hb₂ (Real.rpow_pos_of_pos hz0 γ₂)).ne'
          (Real.rpow_pos_of_pos hz1 δ₂).ne',
        Real.log_mul hb₂.ne' (Real.rpow_pos_of_pos hz0 γ₂).ne',
        Real.log_rpow hz0, Real.log_rpow hz1]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fewnomial.expVec_apply, Fewnomial.logVec_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hlog0, hlog1]
      have hlin : (δ₂ * (Real.log b₁ + γ₁ * Real.log (z.1 0) + δ₁ * Real.log (z.1 1) -
            Real.log b₁) -
          δ₁ * (Real.log b₂ + γ₂ * Real.log (z.1 0) + δ₂ * Real.log (z.1 1) - Real.log b₂)) /
          (γ₁ * δ₂ - γ₂ * δ₁) = Real.log (z.1 0) :=
        (div_eq_iff hdet).mpr (by ring)
      rw [hlin, Real.exp_log hz0]
    · simp only [Fin.mk_one, Fewnomial.expVec_apply, Fewnomial.logVec_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hlog0, hlog1]
      have hlin : (-γ₂ * (Real.log b₁ + γ₁ * Real.log (z.1 0) + δ₁ * Real.log (z.1 1) -
            Real.log b₁) +
          γ₁ * (Real.log b₂ + γ₂ * Real.log (z.1 0) + δ₂ * Real.log (z.1 1) - Real.log b₂)) /
          (γ₁ * δ₂ - γ₂ * δ₁) = Real.log (z.1 1) :=
        (div_eq_iff hdet).mpr (by ring)
      rw [hlin, Real.exp_log hz1]
  right_inv w := Subtype.ext <| by
    have hw0 : 0 < w.1 0 := w.2 0
    have hw1 : 0 < w.1 1 := w.2 1
    let det : ℝ := γ₁ * δ₂ - γ₂ * δ₁
    let A₀ : ℝ := δ₂ * (Real.log (w.1 0) - Real.log b₁) - δ₁ * (Real.log (w.1 1) - Real.log b₂)
    let A₁ : ℝ := -γ₂ * (Real.log (w.1 0) - Real.log b₁) + γ₁ * (Real.log (w.1 1) - Real.log b₂)
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fewnomial.expVec_apply, Fewnomial.logVec_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change b₁ * Real.exp (A₀ / det) ^ γ₁ * Real.exp (A₁ / det) ^ δ₁ = w.1 0
      rw [← Real.exp_log hb₁, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
      have hlin : Real.log b₁ + A₀ / det * γ₁ + A₁ / det * δ₁ = Real.log (w.1 0) := by
        apply mul_right_cancel₀ hdet
        calc (Real.log b₁ + A₀ / det * γ₁ + A₁ / det * δ₁) * det
            = Real.log b₁ * det + A₀ / det * det * γ₁ + A₁ / det * det * δ₁ := by ring
          _ = Real.log b₁ * det + A₀ * γ₁ + A₁ * δ₁ := by
              rw [div_mul_cancel₀ A₀ hdet, div_mul_cancel₀ A₁ hdet]
          _ = Real.log (w.1 0) * det := by dsimp only [A₀, A₁, det]; ring
      rw [hlin, Real.exp_log hw0]
    · simp only [Fin.mk_one, Fewnomial.expVec_apply, Fewnomial.logVec_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change b₂ * Real.exp (A₀ / det) ^ γ₂ * Real.exp (A₁ / det) ^ δ₂ = w.1 1
      rw [← Real.exp_log hb₂, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
      have hlin : Real.log b₂ + A₀ / det * γ₂ + A₁ / det * δ₂ = Real.log (w.1 1) := by
        apply mul_right_cancel₀ hdet
        calc (Real.log b₂ + A₀ / det * γ₂ + A₁ / det * δ₂) * det
            = Real.log b₂ * det + A₀ / det * det * γ₂ + A₁ / det * det * δ₂ := by ring
          _ = Real.log b₂ * det + A₀ * γ₂ + A₁ * δ₂ := by
              rw [div_mul_cancel₀ A₀ hdet, div_mul_cancel₀ A₁ hdet]
          _ = Real.log (w.1 1) * det := by dsimp only [A₀, A₁, det]; ring
      rw [hlin, Real.exp_log hw1]

@[simp]
theorem coe_monomialCoordEquiv_apply {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {γ₁ δ₁ γ₂ δ₂ : ℝ} (hdet : γ₁ * δ₂ - γ₂ * δ₁ ≠ 0)
    (z : {z : Fin 2 → ℝ // Fewnomial.IsPositiveVec z}) :
    (monomialCoordEquiv hb₁ hb₂ hdet z : Fin 2 → ℝ) =
      ![b₁ * z.1 0 ^ γ₁ * z.1 1 ^ δ₁, b₂ * z.1 0 ^ γ₂ * z.1 1 ^ δ₂] := rfl

@[simp]
theorem coe_monomialCoordEquiv_symm_apply {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {γ₁ δ₁ γ₂ δ₂ : ℝ} (hdet : γ₁ * δ₂ - γ₂ * δ₁ ≠ 0)
    (w : {w : Fin 2 → ℝ // Fewnomial.IsPositiveVec w}) :
    ((monomialCoordEquiv hb₁ hb₂ hdet).symm w : Fin 2 → ℝ) =
      Fewnomial.expVec
        ![(δ₂ * (Fewnomial.logVec w.1 0 - Real.log b₁) -
            δ₁ * (Fewnomial.logVec w.1 1 - Real.log b₂)) / (γ₁ * δ₂ - γ₂ * δ₁),
          (-γ₂ * (Fewnomial.logVec w.1 0 - Real.log b₁) +
            γ₁ * (Fewnomial.logVec w.1 1 - Real.log b₂)) / (γ₁ * δ₂ - γ₂ * δ₁)] := rfl

private lemma bivariateGenPoly_monomialCoordEquiv_symm {t : ℕ} (a α β : Fin t → ℝ)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {γ₁ δ₁ γ₂ δ₂ : ℝ} (hdet : γ₁ * δ₂ - γ₂ * δ₁ ≠ 0)
    (w : {w : Fin 2 → ℝ // Fewnomial.IsPositiveVec w}) :
    let det := γ₁ * δ₂ - γ₂ * δ₁
    let k : Fin t → ℝ := fun i ↦ (α i * δ₂ - β i * γ₂) / det
    let l : Fin t → ℝ := fun i ↦ (-α i * δ₁ + β i * γ₁) / det
    let c : Fin t → ℝ := fun i ↦ a i * b₁ ^ (-k i) * b₂ ^ (-l i)
    bivariateGenPoly a α β ((monomialCoordEquiv hb₁ hb₂ hdet).symm w).1 =
      bivariateGenPoly c k l w.1 := by
  intro det k l c
  have hw0 : 0 < w.1 0 := w.2 0
  have hw1 : 0 < w.1 1 := w.2 1
  let A₀ : ℝ := δ₂ * (Real.log (w.1 0) - Real.log b₁) - δ₁ * (Real.log (w.1 1) - Real.log b₂)
  let A₁ : ℝ := -γ₂ * (Real.log (w.1 0) - Real.log b₁) + γ₁ * (Real.log (w.1 1) - Real.log b₂)
  simp only [bivariateGenPoly_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz_eq : ((monomialCoordEquiv hb₁ hb₂ hdet).symm w).1 0 ^ α i *
      ((monomialCoordEquiv hb₁ hb₂ hdet).symm w).1 1 ^ β i =
      b₁ ^ (-k i) * b₂ ^ (-l i) * w.1 0 ^ k i * w.1 1 ^ l i := by
    change Real.exp (A₀ / det) ^ α i * Real.exp (A₁ / det) ^ β i = _
    rw [Real.rpow_def_of_pos hb₁, Real.rpow_def_of_pos hb₂,
      Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos hw1,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    let K : ℝ := α i * δ₂ - β i * γ₂
    let L : ℝ := -α i * δ₁ + β i * γ₁
    change A₀ / det * α i + A₁ / det * β i =
      Real.log b₁ * -(K / det) + Real.log b₂ * -(L / det) +
        Real.log (w.1 0) * (K / det) + Real.log (w.1 1) * (L / det)
    apply mul_right_cancel₀ hdet
    calc (A₀ / det * α i + A₁ / det * β i) * det
        = A₀ / det * det * α i + A₁ / det * det * β i := by ring
      _ = A₀ * α i + A₁ * β i := by
          rw [div_mul_cancel₀ A₀ hdet, div_mul_cancel₀ A₁ hdet]
      _ = (Real.log (w.1 0) - Real.log b₁) * K + (Real.log (w.1 1) - Real.log b₂) * L := by
          dsimp only [A₀, A₁, K, L]; ring
      _ = (Real.log (w.1 0) - Real.log b₁) * (K / det * det) +
            (Real.log (w.1 1) - Real.log b₂) * (L / det * det) := by
          rw [div_mul_cancel₀ K hdet, div_mul_cancel₀ L hdet]
      _ = (Real.log b₁ * -(K / det) + Real.log b₂ * -(L / det) +
            Real.log (w.1 0) * (K / det) + Real.log (w.1 1) * (L / det)) * det := by ring
  dsimp only [c]
  calc a i * ((monomialCoordEquiv hb₁ hb₂ hdet).symm w).1 0 ^ α i *
        ((monomialCoordEquiv hb₁ hb₂ hdet).symm w).1 1 ^ β i
      = a i * (((monomialCoordEquiv hb₁ hb₂ hdet).symm w).1 0 ^ α i *
          ((monomialCoordEquiv hb₁ hb₂ hdet).symm w).1 1 ^ β i) := by ring
    _ = a i * (b₁ ^ (-k i) * b₂ ^ (-l i) * w.1 0 ^ k i * w.1 1 ^ l i) := by rw [hz_eq]
    _ = a i * b₁ ^ (-k i) * b₂ ^ (-l i) * w.1 0 ^ k i * w.1 1 ^ l i := by ring

/-- Equivalence between the open simplex `{w ∈ ℝ_{>0}^2 | -1 + w 0 + w 1 = 0}` and `Set.Ioo 0 1`
given by `w ↦ w 0` with inverse `x ↦ ![x, 1 - x]`. -/
def posSimplexEquivIoo :
    {w : Fin 2 → ℝ // Fewnomial.IsPositiveVec w ∧ -1 + w 0 + w 1 = 0} ≃ Set.Ioo (0 : ℝ) 1 where
  toFun w := ⟨w.1 0, w.2.1 0, by linarith [w.2.1 1, w.2.2]⟩
  invFun x := ⟨![x.1, 1 - x.1],
    ⟨fun j ↦ by fin_cases j <;> simp [x.2.1, sub_pos.mpr x.2.2], by simp⟩⟩
  left_inv w := Subtype.ext <| funext fun j ↦ by
    fin_cases j
    · simp
    · simp; linarith [w.2.2]
  right_inv x := Subtype.ext rfl

@[simp]
theorem coe_posSimplexEquivIoo_apply
    (w : {w : Fin 2 → ℝ // Fewnomial.IsPositiveVec w ∧ -1 + w 0 + w 1 = 0}) :
    (posSimplexEquivIoo w : ℝ) = w.1 0 := rfl

@[simp]
theorem coe_posSimplexEquivIoo_symm_apply (x : Set.Ioo (0 : ℝ) 1) :
    ((posSimplexEquivIoo.symm x :
      {w : Fin 2 → ℝ // Fewnomial.IsPositiveVec w ∧ -1 + w 0 + w 1 = 0}) : Fin 2 → ℝ) =
      ![x.1, 1 - x.1] := rfl

/-- Triangular Newton polytope coordinate reduction: if `(γ 1 - γ 0) * (δ 2 - δ 0) - (γ 2 - γ 0) *
(δ 1 - δ 0) ≠ 0`, `∀ j, b j ≠ 0`, and `posSolSetGen a α β b γ δ` is nonempty, there exist real
parameters `c k l : Fin t → ℝ` and an equivalence between `posSolSetGen a α β b γ δ` and
`{x : ℝ | x ∈ Set.Ioo 0 1 ∧ betaSum c k l x = 0}`. -/
theorem exists_betaSum_equiv_of_triangle {t : ℕ} {a α β : Fin t → ℝ} {b γ δ : Fin 3 → ℝ}
    (hTri : (γ 1 - γ 0) * (δ 2 - δ 0) - (γ 2 - γ 0) * (δ 1 - δ 0) ≠ 0)
    (hb : ∀ j : Fin 3, b j ≠ 0)
    (hNonempty : (posSolSetGen a α β b γ δ).Nonempty) :
    ∃ c k l : Fin t → ℝ,
      Nonempty (posSolSetGen a α β b γ δ ≃
        {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ betaSum c k l x = 0}) := by
  have hSol_g : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z = 0 := by
    rcases hNonempty with ⟨z₀, hz₀, _, hgz₀⟩
    exact ⟨z₀, hz₀, hgz₀⟩
  obtain ⟨j₀, j₁, j₂, hb₁, hb₂, hdet, hnorm⟩ := exists_opposite_sign_trinomial hTri hb hSol_g
  let b₁ := b j₁ / (-b j₀)
  let b₂ := b j₂ / (-b j₀)
  let γ₁ := γ j₁ - γ j₀
  let δ₁ := δ j₁ - δ j₀
  let γ₂ := γ j₂ - γ j₀
  let δ₂ := δ j₂ - δ j₀
  let det := γ₁ * δ₂ - γ₂ * δ₁
  let k : Fin t → ℝ := fun i ↦ (α i * δ₂ - β i * γ₂) / det
  let l : Fin t → ℝ := fun i ↦ (-α i * δ₁ + β i * γ₁) / det
  let c : Fin t → ℝ := fun i ↦ a i * b₁ ^ (-k i) * b₂ ^ (-l i)
  let eM := monomialCoordEquiv hb₁ hb₂ hdet
  refine ⟨c, k, l, ⟨?_⟩⟩
  have hbeta_eq : ∀ x : ℝ, bivariateGenPoly c k l ![x, 1 - x] = betaSum c k l x := fun x ↦ by
    simp [bivariateGenPoly_apply, betaSum_apply, betaTerm_apply]
  exact
    { toFun := fun z ↦
        let w := eM ⟨z.1, z.2.1⟩
        have hw_line : -1 + w.1 0 + w.1 1 = 0 := (hnorm z.1 z.2.1).mp z.2.2.2
        let x := posSimplexEquivIoo ⟨w.1, w.2, hw_line⟩
        ⟨x.1, x.2, by
          have hw_sym : ![x.1, 1 - x.1] = w.1 :=
            congrArg Subtype.val (posSimplexEquivIoo.left_inv ⟨w.1, w.2, hw_line⟩)
          have hf_w : bivariateGenPoly c k l w.1 = 0 := by
            have h := bivariateGenPoly_monomialCoordEquiv_symm a α β hb₁ hb₂ hdet w
            dsimp only at h
            have heM_symm : (monomialCoordEquiv hb₁ hb₂ hdet).symm w = ⟨z.1, z.2.1⟩ :=
              eM.symm_apply_apply ⟨z.1, z.2.1⟩
            rw [heM_symm] at h
            exact h.symm.trans z.2.2.1
          rw [← hbeta_eq x.1, hw_sym, hf_w]⟩
      invFun := fun x ↦
        let w_sub := posSimplexEquivIoo.symm ⟨x.1, x.2.1⟩
        let z_sub := eM.symm ⟨w_sub.1, w_sub.2.1⟩
        ⟨z_sub.1, z_sub.2, by
          have h := bivariateGenPoly_monomialCoordEquiv_symm a α β hb₁ hb₂ hdet ⟨w_sub.1, w_sub.2.1⟩
          dsimp only at h
          rw [h, coe_posSimplexEquivIoo_symm_apply, hbeta_eq x.1]
          exact x.2.2,
        by
          rw [hnorm z_sub.1 z_sub.2]
          have hw_app : eM z_sub = ⟨w_sub.1, w_sub.2.1⟩ := eM.right_inv ⟨w_sub.1, w_sub.2.1⟩
          have hw0 : b₁ * z_sub.1 0 ^ γ₁ * z_sub.1 1 ^ δ₁ = w_sub.1 0 :=
            congrFun (congrArg Subtype.val hw_app) 0
          have hw1 : b₂ * z_sub.1 0 ^ γ₂ * z_sub.1 1 ^ δ₂ = w_sub.1 1 :=
            congrFun (congrArg Subtype.val hw_app) 1
          rw [hw0, hw1]
          exact w_sub.2.2⟩
      left_inv := fun z ↦ Subtype.ext <| by
        let w := eM ⟨z.1, z.2.1⟩
        have hw_line : -1 + w.1 0 + w.1 1 = 0 := (hnorm z.1 z.2.1).mp z.2.2.2
        have hw_vec : ![w.1 0, 1 - w.1 0] = w.1 := by
          ext j
          fin_cases j
          · simp
          · simp; linarith [hw_line]
        let x := posSimplexEquivIoo ⟨w.1, w.2, hw_line⟩
        let w_sub := posSimplexEquivIoo.symm ⟨x.1, x.2⟩
        have hw_sub_eq : (⟨w_sub.1, w_sub.2.1⟩ :
            {u : Fin 2 → ℝ // Fewnomial.IsPositiveVec u}) = w := Subtype.ext hw_vec
        change (eM.symm ⟨w_sub.1, w_sub.2.1⟩).1 = z.1
        rw [hw_sub_eq]
        exact congrArg Subtype.val (eM.left_inv ⟨z.1, z.2.1⟩)
      right_inv := fun x ↦ Subtype.ext <| by
        let w_sub := posSimplexEquivIoo.symm ⟨x.1, x.2.1⟩
        have h1 : eM (eM.symm ⟨w_sub.1, w_sub.2.1⟩) = ⟨w_sub.1, w_sub.2.1⟩ :=
          eM.right_inv ⟨w_sub.1, w_sub.2.1⟩
        exact congrFun (congrArg Subtype.val h1) 0 }

/-- When `posSolSetGen a α β b γ δ` is finite and nonempty with triangular Newton polytope and
nonzero trinomial coefficients, the reduced `betaSum c k l` is not identically zero on
`Set.Ioo 0 1`, has finitely many zeros in `Set.Ioo 0 1`, and matches `(posSolSetGen ...).ncard`. -/
theorem exists_betaSum_ncard_eq_of_triangle {t : ℕ} {a α β : Fin t → ℝ} {b γ δ : Fin 3 → ℝ}
    (hTri : (γ 1 - γ 0) * (δ 2 - δ 0) - (γ 2 - γ 0) * (δ 1 - δ 0) ≠ 0)
    (hb : ∀ j : Fin 3, b j ≠ 0)
    (hNonempty : (posSolSetGen a α β b γ δ).Nonempty)
    (hFin : (posSolSetGen a α β b γ δ).Finite) :
    ∃ c k l : Fin t → ℝ,
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, betaSum c k l x ≠ 0) ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
      (posSolSetGen a α β b γ δ).ncard =
        {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.ncard := by
  obtain ⟨c, k, l, ⟨e⟩⟩ := exists_betaSum_equiv_of_triangle hTri hb hNonempty
  have hFin_beta : {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite :=
    Fewnomial.finite_of_subtype_equiv e.symm hFin
  have hNeZero_beta : ∃ x ∈ Set.Ioo (0 : ℝ) 1, betaSum c k l x ≠ 0 := by
    by_contra hall
    push Not at hall
    have heq : {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0} = Set.Ioo (0 : ℝ) 1 := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hall x hx⟩⟩
    rw [heq] at hFin_beta
    exact Set.Ioo_infinite zero_lt_one hFin_beta
  exact ⟨c, k, l, hNeZero_beta, hFin_beta, Fewnomial.ncard_eq_of_subtype_equiv e⟩

/-- Complete case dichotomy for any finite positive-quadrant zero set of a `t`-term and a
non-identically-zero `3`-term generalized polynomial: either `(posSolSetGen ...).ncard ≤ 2 * t - 2`
(empty, zero-coefficient, or collinear cases) or `ncard` equals the root count of a
non-identically-zero `t`-term `betaSum` on `Set.Ioo 0 1`. -/
theorem ncard_posSolSetGen_le_or_exists_betaSum {t : ℕ} (ht : 1 ≤ t)
    {a α β : Fin t → ℝ} {b γ δ : Fin 3 → ℝ}
    (hNeZero : ∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0)
    (hFin : (posSolSetGen a α β b γ δ).Finite) :
    (posSolSetGen a α β b γ δ).ncard ≤ 2 * t - 2 ∨
      ∃ c k l : Fin t → ℝ,
        (∃ x ∈ Set.Ioo (0 : ℝ) 1, betaSum c k l x ≠ 0) ∧
        {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
        (posSolSetGen a α β b γ δ).ncard =
          {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.ncard := by
  by_cases hne : (posSolSetGen a α β b γ δ).Nonempty
  · by_cases hCol : (γ 1 - γ 0) * (δ 2 - δ 0) - (γ 2 - γ 0) * (δ 1 - δ 0) = 0
    · exact Or.inl (ncard_posSolSetGen_collinear_le ht hNeZero hCol hFin)
    · by_cases hZero : ∃ j : Fin 3, b j = 0
      · have hle := ncard_posSolSetGen_of_exists_zero_coeff_le ht hZero hNeZero hFin
        exact Or.inl (by omega)
      · push Not at hZero
        exact Or.inr (exists_betaSum_ncard_eq_of_triangle hCol hZero hne hFin)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Or.inl (Nat.zero_le _)

/-- For `1 ≤ s ≤ 2`, a linearly independent `s`-term `betaSum` on `Set.Ioo 0 1` has finite zero
set and `multiplicitySumOnIoo (betaSum c k l) ≤ 2 * s - 2`. -/
theorem multiplicitySumOnIoo_betaSum_le_of_le_two {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    {c k l : Fin s → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin s) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x)) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
      multiplicitySumOnIoo (betaSum c k l) ≤ 2 * s - 2 := by
  have hR1 : wronskianR c k l 1 le_rfl hs1 = betaSum c k l :=
    funext fun x ↦ wronskianR_one c k l hs1 x
  have hfin : {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite := by
    rw [← hR1]
    exact finite_zeros_wronskianR hlin 1 le_rfl hs1
  refine ⟨hfin, ?_⟩
  have hs_cases : s = 1 ∨ s = 2 := by omega
  rcases hs_cases with rfl | rfl
  · have hcongr : Set.EqOn (fun x ↦ analyticOrderNatAt (betaSum c k l) x)
        (fun x ↦ analyticOrderNatAt (wronskianW c k l 1 le_rfl) x) (Set.Ioo (0 : ℝ) 1) :=
      fun x hx ↦ by
        have hev : betaSum c k l =ᶠ[𝓝 x] wronskianW c k l 1 le_rfl :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
            (wronskianR_one c k l le_rfl y).symm.trans (wronskianR_last c k l le_rfl hy)
        simp [analyticOrderNatAt, analyticOrderAt_congr hev]
    rw [multiplicitySumOnIoo_def, finsum_mem_congr rfl hcongr, ← multiplicitySumOnIoo_def]
    exact (multiplicitySumOnIoo_wronskianW_le (exists_wronskianW_ne_zero hlin 1 le_rfl)).trans
      (by decide)
  · have hrec := multiplicitySumOnIoo_wronskianR_le hlin 1 le_rfl le_rfl
    rw [hR1, multiplicitySumOnIoo_wronskianW_zero] at hrec
    have hR2_eq : Set.EqOn
        (fun x ↦ analyticOrderNatAt (wronskianR c k l (1 + 1) (by omega) le_rfl) x)
        (fun x ↦ analyticOrderNatAt (wronskianW c k l 2 le_rfl) x) (Set.Ioo (0 : ℝ) 1) :=
      fun x hx ↦ by
        have hev : wronskianR c k l (1 + 1) (by omega) le_rfl =ᶠ[𝓝 x]
            wronskianW c k l 2 le_rfl :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
            wronskianR_last c k l (by omega) hy
        simp [analyticOrderNatAt, analyticOrderAt_congr hev]
    have hR2_le : multiplicitySumOnIoo (wronskianR c k l (1 + 1) (by omega) le_rfl) ≤ 1 := by
      rw [multiplicitySumOnIoo_def, finsum_mem_congr rfl hR2_eq, ← multiplicitySumOnIoo_def]
      exact (multiplicitySumOnIoo_wronskianW_le (exists_wronskianW_ne_zero hlin 2 le_rfl)).trans
        (by decide)
    have hW1_le : multiplicitySumOnIoo (wronskianW c k l 1 (by omega)) ≤ 0 :=
      (multiplicitySumOnIoo_wronskianW_le (exists_wronskianW_ne_zero hlin 1 (by omega))).trans
        (by decide)
    omega

/-- Distinct zeros in `Set.Ioo 0 1` of a linearly independent `s`-term `betaSum` (`1 ≤ s ≤ 2`) do
not exceed `2 * s - 2`. -/
theorem ncard_zeros_betaSum_le_of_le_two {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    {c k l : Fin s → ℝ}
    (hlin : LinearIndependent ℝ
      (fun (i : Fin s) (x : Set.Ioo (0 : ℝ) 1) ↦ betaTerm (c i) (k i) (l i) x)) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | betaSum c k l x = 0}.ncard ≤ 2 * s - 2 := by
  obtain ⟨hfin, hmult⟩ := multiplicitySumOnIoo_betaSum_le_of_le_two hs1 hs2 hlin
  have hne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, betaSum c k l x ≠ 0 := by
    obtain ⟨x, hx, hRx⟩ := exists_wronskianR_ne_zero hlin 1 le_rfl hs1
    exact ⟨x, hx, by rwa [wronskianR_one] at hRx⟩
  exact ⟨hfin, (ncard_zeros_le_multiplicitySumOnIoo (analyticOnNhd_betaSum c k l) hne hfin).trans
    hmult⟩

/-! ### 4. `MvPolynomial (Fin 2) ℝ` Support Bridge and Cubic Upper Bound Formula -/

/-- Positive-quadrant common zero set `{z ∈ ℝ_{>0}^2 | f(z) = 0 ∧ g(z) = 0}` of two real
bivariate polynomials `f, g : MvPolynomial (Fin 2) ℝ`. -/
def posSolSetMvPoly (f g : MvPolynomial (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {z | Fewnomial.IsPositiveVec z ∧ MvPolynomial.eval z f = 0 ∧ MvPolynomial.eval z g = 0}

theorem posSolSetMvPoly_def (f g : MvPolynomial (Fin 2) ℝ) :
    posSolSetMvPoly f g =
      {z | Fewnomial.IsPositiveVec z ∧ MvPolynomial.eval z f = 0 ∧ MvPolynomial.eval z g = 0} := rfl

@[simp, grind =]
theorem mem_posSolSetMvPoly_iff {f g : MvPolynomial (Fin 2) ℝ} {z : Fin 2 → ℝ} :
    z ∈ posSolSetMvPoly f g ↔
      Fewnomial.IsPositiveVec z ∧ MvPolynomial.eval z f = 0 ∧ MvPolynomial.eval z g = 0 := Iff.rfl

/-- Every nonzero real multivariate polynomial `g : MvPolynomial (Fin n) ℝ` takes a nonzero value
at some point `z` of the open positive orthant `ℝ_{>0}^n`. -/
theorem exists_isPositiveVec_eval_ne_zero {n : ℕ} {g : MvPolynomial (Fin n) ℝ} (hg : g ≠ 0) :
    ∃ z : Fin n → ℝ, Fewnomial.IsPositiveVec z ∧ MvPolynomial.eval z g ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_⟩
    have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg <| MvPolynomial.ext g 0 fun m ↦ by
      rw [Subsingleton.elim m 0, h0]
      rfl
    have hsup : g.support = {0} := by
      ext e
      simp [Subsingleton.elim e 0, MvPolynomial.mem_support_iff.mpr hc0]
    rw [MvPolynomial.eval_eq', hsup]
    simpa using hc0
  | succ n ih =>
    let P : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n g
    have hP_ne : P ≠ 0 := fun h0 ↦
      hg ((MvPolynomial.finSuccEquiv ℝ n).injective (h0.trans (map_zero _).symm))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, P.coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP_ne (by ext m; simp [hall m])
    obtain ⟨z', hz'_pos, hz'_ne⟩ := ih hm
    let q : Polynomial ℝ := P.map (MvPolynomial.eval z')
    have hq_ne : q ≠ 0 := fun hq0 ↦ hz'_ne (by
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff m) hq0
      simpa [q, Polynomial.coeff_map] using hc)
    obtain ⟨x₀, hx₀⟩ :=
      ((Set.Ioi_infinite (0 : ℝ)).sdiff q.roots.toFinset.finite_toSet).nonempty
    rcases hx₀ with ⟨hx₀_pos, hx₀_not_root⟩
    have hq_eval : q.eval x₀ ≠ 0 := fun hev0 ↦
      hx₀_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hev0))
    refine ⟨Fin.cons x₀ z', fun j ↦ Fin.cases hx₀_pos hz'_pos j, ?_⟩
    rwa [MvPolynomial.eval_eq_eval_mv_eval']

/-- Any bivariate real polynomial `f : MvPolynomial (Fin 2) ℝ` with `f.support.card ≤ t` agrees
everywhere on `ℝ^2` with a `t`-term `bivariateGenPoly a α β`. -/
theorem exists_bivariateGenPoly_eq_mvPoly_eval {t : ℕ} (f : MvPolynomial (Fin 2) ℝ)
    (hf : f.support.card ≤ t) :
    ∃ a α β : Fin t → ℝ, ∀ z : Fin 2 → ℝ, MvPolynomial.eval z f = bivariateGenPoly a α β z := by
  classical
  let m := f.support.card
  let e : Fin m ≃ f.support := f.support.equivFin.symm
  let a : Fin t → ℝ := fun i ↦ if h : i.1 < m then f.coeff (e ⟨i.1, h⟩).1 else 0
  let α : Fin t → ℝ := fun i ↦ if h : i.1 < m then ((e ⟨i.1, h⟩).1 0 : ℝ) else 0
  let β : Fin t → ℝ := fun i ↦ if h : i.1 < m then ((e ⟨i.1, h⟩).1 1 : ℝ) else 0
  refine ⟨a, α, β, fun z ↦ ?_⟩
  rw [MvPolynomial.eval_eq', bivariateGenPoly_apply]
  have hsum_sub : (∑ d ∈ f.support, f.coeff d * ∏ j : Fin 2, z j ^ d j) =
      ∑ k : Fin m, f.coeff (e k).1 * (z 0 ^ (e k).1 0 * z 1 ^ (e k).1 1) := by
    rw [← Finset.sum_attach f.support]
    refine (Equiv.sum_comp e (fun x : f.support ↦
      f.coeff x.1 * ∏ j : Fin 2, z j ^ x.1 j)).symm.trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.prod_univ_two]
  rw [hsum_sub]
  let termNat : ℕ → ℝ := fun n ↦
    if h : n < m then
      f.coeff (e ⟨n, h⟩).1 * (z 0 ^ (e ⟨n, h⟩).1 0 * z 1 ^ (e ⟨n, h⟩).1 1)
    else 0
  have h1 : (∑ k : Fin m, f.coeff (e k).1 * (z 0 ^ (e k).1 0 * z 1 ^ (e k).1 1)) =
      ∑ n ∈ Finset.range m, termNat n := by
    rw [← Fin.sum_univ_eq_sum_range termNat m]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [termNat, k.isLt]
  have h2 : (∑ i : Fin t, a i * z 0 ^ α i * z 1 ^ β i) = ∑ n ∈ Finset.range t, termNat n := by
    rw [← Fin.sum_univ_eq_sum_range termNat t]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.1 < m
    · simp [a, α, β, termNat, h, Real.rpow_natCast, mul_assoc]
    · simp [a, α, β, termNat, h]
  rw [h1, h2]
  exact Finset.sum_subset (Finset.range_mono hf) fun n _ hn ↦ by
    simp [termNat, Finset.mem_range.not.mp hn]

/-- Bridge from sparse bivariate `MvPolynomial (Fin 2) ℝ` systems (`f.support.card ≤ t`, `g ≠ 0`,
`g.support.card ≤ 3`) to `posSolSetGen a α β b γ δ` with non-identically-zero `g` on the positive
quadrant. -/
theorem exists_posSolSetGen_eq_posSolSetMvPoly {t : ℕ} {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.support.card ≤ t) (hg_ne : g ≠ 0) (hg_card : g.support.card ≤ 3) :
    ∃ (a α β : Fin t → ℝ) (b γ δ : Fin 3 → ℝ),
      (∃ z, Fewnomial.IsPositiveVec z ∧ bivariateGenPoly b γ δ z ≠ 0) ∧
      posSolSetMvPoly f g = posSolSetGen a α β b γ δ := by
  obtain ⟨a, α, β, hfeq⟩ := exists_bivariateGenPoly_eq_mvPoly_eval f hf
  obtain ⟨b, γ, δ, hgeq⟩ := exists_bivariateGenPoly_eq_mvPoly_eval g hg_card
  obtain ⟨z₀, hz₀, hgz₀⟩ := exists_isPositiveVec_eval_ne_zero hg_ne
  refine ⟨a, α, β, b, γ, δ, ⟨z₀, hz₀, by rwa [← hgeq z₀]⟩, ?_⟩
  ext z
  simp [mem_posSolSetMvPoly_iff, mem_posSolSetGen_iff, hfeq z, hgeq z]

/-- Real cubic fewnomial upper bound `t ^ 3 / 3 - 3 * t ^ 2 / 2 + 25 * t / 6 - 3`. -/
noncomputable def fewnomialUpperBound (t : ℕ) : ℝ :=
  (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3

@[grind =]
theorem fewnomialUpperBound_def (t : ℕ) :
    fewnomialUpperBound t = (t : ℝ) ^ 3 / 3 - 3 * (t : ℝ) ^ 2 / 2 + 25 * (t : ℝ) / 6 - 3 := rfl

/-- Exact natural-number cubic fewnomial upper bound
`(2 * t ^ 3 + 25 * t - 9 * t ^ 2 - 18) / 6`. -/
def fewnomialUpperBoundNat (t : ℕ) : ℕ :=
  (2 * t ^ 3 + 25 * t - 9 * t ^ 2 - 18) / 6

@[grind =]
theorem fewnomialUpperBoundNat_def (t : ℕ) :
    fewnomialUpperBoundNat t = (2 * t ^ 3 + 25 * t - 9 * t ^ 2 - 18) / 6 := rfl

private def fewnomialStepSeq : ℕ → ℕ
  | 0 => 0
  | d + 1 => fewnomialStepSeq d + d ^ 2 + 2

private lemma six_mul_fewnomialStepSeq (d : ℕ) :
    6 * fewnomialStepSeq d + 9 * (d + 1) ^ 2 + 18 = 2 * (d + 1) ^ 3 + 25 * (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [fewnomialStepSeq]
    linarith [ih]

private lemma fewnomialUpperBoundNat_succ_eq_stepSeq (d : ℕ) :
    fewnomialUpperBoundNat (d + 1) = fewnomialStepSeq d := by
  rw [fewnomialUpperBoundNat_def]
  have hid := six_mul_fewnomialStepSeq d
  have hsub : 2 * (d + 1) ^ 3 + 25 * (d + 1) - 9 * (d + 1) ^ 2 - 18 =
      6 * fewnomialStepSeq d := by omega
  rw [hsub]
  exact Nat.mul_div_right (fewnomialStepSeq d) (by norm_num)

/-- At `t = 1`, `fewnomialUpperBound 1 = 0`. -/
theorem fewnomialUpperBound_one : fewnomialUpperBound 1 = 0 := by
  norm_num [fewnomialUpperBound_def]

/-- Forward difference identity `fewnomialUpperBound (s + 1) - fewnomialUpperBound s =
(s - 1) ^ 2 + 2`. -/
theorem fewnomialUpperBound_sub_step (s : ℕ) :
    fewnomialUpperBound (s + 1) - fewnomialUpperBound s = ((s : ℝ) - 1) ^ 2 + 2 := by
  simp only [fewnomialUpperBound_def, Nat.cast_add, Nat.cast_one]
  ring

/-- At `t = 1`, `fewnomialUpperBoundNat 1 = 0`. -/
theorem fewnomialUpperBoundNat_one : fewnomialUpperBoundNat 1 = 0 := rfl

/-- At `t = 2`, `fewnomialUpperBoundNat 2 = 2`. -/
theorem fewnomialUpperBoundNat_two : fewnomialUpperBoundNat 2 = 2 := rfl

/-- Forward step identity `fewnomialUpperBoundNat (s + 1) = fewnomialUpperBoundNat s +
(s - 1) ^ 2 + 2` for `1 ≤ s`. -/
theorem fewnomialUpperBoundNat_succ {s : ℕ} (hs : 1 ≤ s) :
    fewnomialUpperBoundNat (s + 1) = fewnomialUpperBoundNat s + (s - 1) ^ 2 + 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  rw [fewnomialUpperBoundNat_succ_eq_stepSeq (d + 1), fewnomialUpperBoundNat_succ_eq_stepSeq d,
    Nat.add_sub_cancel]
  rfl

/-- For every `t ≥ 1`, `(fewnomialUpperBoundNat t : ℝ) = fewnomialUpperBound t`, showing that
`t ^ 3 / 3 - 3 * t ^ 2 / 2 + 25 * t / 6 - 3` is always a nonnegative integer for `t ≥ 1`. -/
theorem cast_fewnomialUpperBoundNat {t : ℕ} (ht : 1 ≤ t) :
    (fewnomialUpperBoundNat t : ℝ) = fewnomialUpperBound t := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [fewnomialUpperBoundNat_succ_eq_stepSeq d, fewnomialUpperBound_def]
  have hid : (6 : ℝ) * (fewnomialStepSeq d : ℝ) + 9 * ((d : ℝ) + 1) ^ 2 + 18 =
      2 * ((d : ℝ) + 1) ^ 3 + 25 * ((d : ℝ) + 1) := by
    exact_mod_cast six_mul_fewnomialStepSeq d
  push_cast
  linarith

/-- For `t ≥ 3`, `fewnomialUpperBoundNat t` equals the Wronskian recursion sum
`(t - 1) * (t - 2) + 2 + (t - 2).choose 2 + 2 * (t - 2).choose 3 + (t - 2)`. -/
theorem fewnomialUpperBoundNat_eq_recursion_bound {t : ℕ} (ht : 3 ≤ t) :
    fewnomialUpperBoundNat t =
      (t - 1) * (t - 2) + 2 + (t - 2).choose 2 + 2 * (t - 2).choose 3 + (t - 2) := by
  apply Nat.cast_injective (R := ℝ)
  rw [cast_fewnomialUpperBoundNat (by omega), fewnomialUpperBound_def, recursion_bound_eq_cubic ht]

/-- Monotonicity of `fewnomialUpperBoundNat` for `1 ≤ s ≤ t`. -/
theorem fewnomialUpperBoundNat_mono {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    fewnomialUpperBoundNat s ≤ fewnomialUpperBoundNat t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih (by omega)
    have hsucc := fewnomialUpperBoundNat_succ (s := s + k) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- For every `t ≥ 1`, the collinear bound `2 * t - 2` is dominated by
`fewnomialUpperBoundNat t`. -/
theorem two_mul_sub_two_le_fewnomialUpperBoundNat {t : ℕ} (ht : 1 ≤ t) :
    2 * t - 2 ≤ fewnomialUpperBoundNat t := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [fewnomialUpperBoundNat_succ_eq_stepSeq d, show 2 * (d + 1) - 2 = 2 * d by omega]
  induction d with
  | zero => simp [fewnomialStepSeq]
  | succ d ih =>
    simp only [fewnomialStepSeq]
    omega

/-- Evaluation `fewnomialUpperBoundNat 3 = 5` (recovering the sharp Haas / Li–Rojas–Wang bound for
two trinomials). -/
theorem fewnomialUpperBoundNat_three : fewnomialUpperBoundNat 3 = 5 := rfl

/-- Evaluation `fewnomialUpperBound 3 = 5`. -/
theorem fewnomialUpperBound_three : fewnomialUpperBound 3 = 5 := by
  norm_num [fewnomialUpperBound_def]

/-- Evaluation `fewnomialUpperBoundNat 4 = 11`. -/
theorem fewnomialUpperBoundNat_four : fewnomialUpperBoundNat 4 = 11 := rfl

/-- Evaluation `fewnomialUpperBound 4 = 11`. -/
theorem fewnomialUpperBound_four : fewnomialUpperBound 4 = 11 := by
  norm_num [fewnomialUpperBound_def]

/-- Evaluation `fewnomialUpperBoundNat 5 = 22`. -/
theorem fewnomialUpperBoundNat_five : fewnomialUpperBoundNat 5 = 22 := rfl

/-- Evaluation `fewnomialUpperBound 5 = 22`. -/
theorem fewnomialUpperBound_five : fewnomialUpperBound 5 = 22 := by
  norm_num [fewnomialUpperBound_def]

/-- Evaluation `fewnomialUpperBoundNat 6 = 40`. -/
theorem fewnomialUpperBoundNat_six : fewnomialUpperBoundNat 6 = 40 := rfl

/-- Evaluation `fewnomialUpperBound 6 = 40`. -/
theorem fewnomialUpperBound_six : fewnomialUpperBound 6 = 40 := by
  norm_num [fewnomialUpperBound_def]

/-- Evaluation `fewnomialUpperBoundNat 10 = 222`. -/
theorem fewnomialUpperBoundNat_ten : fewnomialUpperBoundNat 10 = 222 := rfl

/-- Evaluation `fewnomialUpperBound 10 = 222`. -/
theorem fewnomialUpperBound_ten : fewnomialUpperBound 10 = 222 := by
  norm_num [fewnomialUpperBound_def]

/-- Strict improvement over the Müller–Regensburger bound `t ^ 3 / 3 - t ^ 2 + 8 * t / 3 - 2` for
every `t ≥ 3`. -/
theorem fewnomialUpperBound_lt_mullerRegensburger {t : ℕ} (ht : 3 ≤ t) :
    fewnomialUpperBound t < (t : ℝ) ^ 3 / 3 - (t : ℝ) ^ 2 + 8 * (t : ℝ) / 3 - 2 := by
  have ht_real : (3 : ℝ) ≤ (t : ℝ) := mod_cast ht
  have hdiff : ((t : ℝ) ^ 3 / 3 - (t : ℝ) ^ 2 + 8 * (t : ℝ) / 3 - 2) - fewnomialUpperBound t =
      ((t : ℝ) - 1) * ((t : ℝ) - 2) / 2 := by
    rw [fewnomialUpperBound_def]
    ring
  have hpos : 0 < ((t : ℝ) - 1) * ((t : ℝ) - 2) / 2 := by nlinarith
  linarith

/-- Non-strict improvement over the Müller–Regensburger bound `t ^ 3 / 3 - t ^ 2 + 8 * t / 3 - 2`
for every `t ≥ 1` (with equality at `t = 1, 2`). -/
theorem fewnomialUpperBound_le_mullerRegensburger {t : ℕ} (ht : 1 ≤ t) :
    fewnomialUpperBound t ≤ (t : ℝ) ^ 3 / 3 - (t : ℝ) ^ 2 + 8 * (t : ℝ) / 3 - 2 := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · norm_num [fewnomialUpperBound_def]
  · have ht_real : (2 : ℝ) ≤ (t : ℝ) := mod_cast ht2
    have hdiff : ((t : ℝ) ^ 3 / 3 - (t : ℝ) ^ 2 + 8 * (t : ℝ) / 3 - 2) - fewnomialUpperBound t =
        ((t : ℝ) - 1) * ((t : ℝ) - 2) / 2 := by
      rw [fewnomialUpperBound_def]
      ring
    have hnonneg : 0 ≤ ((t : ℝ) - 1) * ((t : ℝ) - 2) / 2 := by nlinarith
    linarith

/-- Strict improvement over the Koiran–Portier–Tavenas bound `2 * t ^ 3 / 3 + 5 * t` for every
`t ≥ 1`. -/
theorem fewnomialUpperBound_lt_koiranPortierTavenas {t : ℕ} (ht : 1 ≤ t) :
    fewnomialUpperBound t < 2 * (t : ℝ) ^ 3 / 3 + 5 * (t : ℝ) := by
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := mod_cast ht
  have hdiff : (2 * (t : ℝ) ^ 3 / 3 + 5 * (t : ℝ)) - fewnomialUpperBound t =
      (t : ℝ) ^ 3 / 3 + 3 * (t : ℝ) ^ 2 / 2 + 5 * (t : ℝ) / 6 + 3 := by
    rw [fewnomialUpperBound_def]
    ring
  have hcube : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
  have hsq : (0 : ℝ) ≤ (t : ℝ) ^ 2 := by positivity
  linarith

private lemma sq_add_two_le_two_pow_succ (d : ℕ) :
    d ^ 2 + 2 ≤ 2 ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : (d + 1) ^ 2 + 2 ≤ 2 * (d ^ 2 + 2) := by
      zify
      nlinarith
    have hpow : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
    omega

/-- Non-strict improvement over the Li–Rojas–Wang bound `2 ^ t - 2` for every `t ≥ 1` (with
equality at `t = 1, 2`). -/
theorem fewnomialUpperBound_le_liRojasWang {t : ℕ} (ht : 1 ≤ t) :
    fewnomialUpperBound t ≤ (2 : ℝ) ^ t - 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  induction d with
  | zero => norm_num [fewnomialUpperBound_def]
  | succ d ih =>
    have hsub := fewnomialUpperBound_sub_step (d + 1)
    have hpow : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
    rw [hpow] at hsub
    have hreal : ((d : ℝ) ^ 2 + 2) ≤ (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast sq_add_two_le_two_pow_succ d
    have hih := ih (by omega)
    have h2 : (2 : ℝ) ^ ((d + 1) + 1) = (2 : ℝ) ^ (d + 1) + (2 : ℝ) ^ (d + 1) := by ring
    have hid : d + 1 + 1 = (d + 1) + 1 := rfl
    rw [hid]
    linarith

/-- Strict improvement over the Li–Rojas–Wang bound `2 ^ t - 2` for every `t ≥ 3`. -/
theorem fewnomialUpperBound_lt_liRojasWang {t : ℕ} (ht : 3 ≤ t) :
    fewnomialUpperBound t < (2 : ℝ) ^ t - 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + 3 := ⟨t - 3, (Nat.sub_add_cancel ht).symm⟩
  induction d with
  | zero => norm_num [fewnomialUpperBound_def]
  | succ d ih =>
    have hsub := fewnomialUpperBound_sub_step (d + 3)
    have hreal : (((d + 3 : ℕ) : ℝ) - 1) ^ 2 + 2 ≤ (2 : ℝ) ^ (d + 3) := by
      have hid : (((d + 3 : ℕ) : ℝ) - 1) ^ 2 + 2 = (((d + 2) ^ 2 + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hid]
      exact_mod_cast sq_add_two_le_two_pow_succ (d + 2)
    have hih := ih (by omega)
    have h2 : (2 : ℝ) ^ ((d + 3) + 1) = (2 : ℝ) ^ (d + 3) + (2 : ℝ) ^ (d + 3) := by ring
    have hid2 : d + 1 + 3 = (d + 3) + 1 := by ring
    rw [hid2]
    linarith

/-- Table 1 (`[LRW03]`) evaluation `2 ^ 3 - 2 = 6`. -/
theorem liRojasWangBound_three : (2 : ℝ) ^ 3 - 2 = 6 := by norm_num

/-- Table 1 (`[LRW03]`) evaluation `2 ^ 4 - 2 = 14`. -/
theorem liRojasWangBound_four : (2 : ℝ) ^ 4 - 2 = 14 := by norm_num

/-- Table 1 (`[LRW03]`) evaluation `2 ^ 5 - 2 = 30`. -/
theorem liRojasWangBound_five : (2 : ℝ) ^ 5 - 2 = 30 := by norm_num

/-- Table 1 (`[LRW03]`) evaluation `2 ^ 6 - 2 = 62`. -/
theorem liRojasWangBound_six : (2 : ℝ) ^ 6 - 2 = 62 := by norm_num

/-- Table 1 (`[LRW03]`) evaluation `2 ^ 10 - 2 = 1022`. -/
theorem liRojasWangBound_ten : (2 : ℝ) ^ 10 - 2 = 1022 := by norm_num

/-- Table 1 (`[KPT15]`) floored evaluation `⌊2 * 3 ^ 3 / 3 + 5 * 3⌋ = 33`. -/
theorem koiranPortierTavenasBound_three :
    Int.floor (2 * (3 : ℝ) ^ 3 / 3 + 5 * (3 : ℝ)) = 33 := by
  exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Table 1 (`[KPT15]`) floored evaluation `⌊2 * 4 ^ 3 / 3 + 5 * 4⌋ = 62`. -/
theorem koiranPortierTavenasBound_four :
    Int.floor (2 * (4 : ℝ) ^ 3 / 3 + 5 * (4 : ℝ)) = 62 := by
  exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Table 1 (`[KPT15]`) floored evaluation `⌊2 * 5 ^ 3 / 3 + 5 * 5⌋ = 108`. -/
theorem koiranPortierTavenasBound_five :
    Int.floor (2 * (5 : ℝ) ^ 3 / 3 + 5 * (5 : ℝ)) = 108 := by
  exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Table 1 (`[KPT15]`) floored evaluation `⌊2 * 6 ^ 3 / 3 + 5 * 6⌋ = 174`. -/
theorem koiranPortierTavenasBound_six :
    Int.floor (2 * (6 : ℝ) ^ 3 / 3 + 5 * (6 : ℝ)) = 174 := by
  exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Table 1 (`[KPT15]`) floored evaluation `⌊2 * 10 ^ 3 / 3 + 5 * 10⌋ = 716`. -/
theorem koiranPortierTavenasBound_ten :
    Int.floor (2 * (10 : ℝ) ^ 3 / 3 + 5 * (10 : ℝ)) = 716 := by
  exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Table 1 (`[MR23]`) evaluation `3 ^ 3 / 3 - 3 ^ 2 + 8 * 3 / 3 - 2 = 6`. -/
theorem mullerRegensburgerBound_three :
    (3 : ℝ) ^ 3 / 3 - (3 : ℝ) ^ 2 + 8 * (3 : ℝ) / 3 - 2 = 6 := by norm_num

/-- Table 1 (`[MR23]`) evaluation `4 ^ 3 / 3 - 4 ^ 2 + 8 * 4 / 3 - 2 = 14`. -/
theorem mullerRegensburgerBound_four :
    (4 : ℝ) ^ 3 / 3 - (4 : ℝ) ^ 2 + 8 * (4 : ℝ) / 3 - 2 = 14 := by norm_num

/-- Table 1 (`[MR23]`) evaluation `5 ^ 3 / 3 - 5 ^ 2 + 8 * 5 / 3 - 2 = 28`. -/
theorem mullerRegensburgerBound_five :
    (5 : ℝ) ^ 3 / 3 - (5 : ℝ) ^ 2 + 8 * (5 : ℝ) / 3 - 2 = 28 := by norm_num

/-- Table 1 (`[MR23]`) evaluation `6 ^ 3 / 3 - 6 ^ 2 + 8 * 6 / 3 - 2 = 50`. -/
theorem mullerRegensburgerBound_six :
    (6 : ℝ) ^ 3 / 3 - (6 : ℝ) ^ 2 + 8 * (6 : ℝ) / 3 - 2 = 50 := by norm_num

/-- Table 1 (`[MR23]`) evaluation `10 ^ 3 / 3 - 10 ^ 2 + 8 * 10 / 3 - 2 = 258`. -/
theorem mullerRegensburgerBound_ten :
    (10 : ℝ) ^ 3 / 3 - (10 : ℝ) ^ 2 + 8 * (10 : ℝ) / 3 - 2 = 258 := by norm_num

/-- Non-vacuity witness on a concrete `3`-term bivariate trinomial system `z 0 ^ 2 + z 1 ^ 2 -
1 / 2 = -1 + z 0 + z 1 = 0` demonstrating joint satisfiability of the triangular Newton polytope,
nonzero-coefficient, and nonempty positive-solution hypotheses of
`exists_betaSum_equiv_of_triangle`. -/
theorem exists_triangle_posSolSetGen_witness :
    ∃ (a α β b γ δ : Fin 3 → ℝ),
      (γ 1 - γ 0) * (δ 2 - δ 0) - (γ 2 - γ 0) * (δ 1 - δ 0) ≠ 0 ∧
      (∀ j : Fin 3, b j ≠ 0) ∧
      (posSolSetGen a α β b γ δ).Nonempty := by
  let a : Fin 3 → ℝ := ![1, 1, -(1 / 2 : ℝ)]
  let α : Fin 3 → ℝ := ![2, 0, 0]
  let β : Fin 3 → ℝ := ![0, 2, 0]
  let b : Fin 3 → ℝ := ![-1, 1, 1]
  let γ : Fin 3 → ℝ := ![0, 1, 0]
  let δ : Fin 3 → ℝ := ![0, 0, 1]
  refine ⟨a, α, β, b, γ, δ, by norm_num [γ, δ], fun j ↦ by fin_cases j <;> norm_num [b],
    ⟨![(1 / 2 : ℝ), (1 / 2 : ℝ)], fun j ↦ by fin_cases j <;> norm_num, ?_, ?_⟩⟩
  · norm_num [bivariateGenPoly_apply, Fin.sum_univ_three, a, α, β]
  · norm_num [bivariateGenPoly_apply, Fin.sum_univ_three, b, γ, δ]

end Papers.arxiv_2409_01651
