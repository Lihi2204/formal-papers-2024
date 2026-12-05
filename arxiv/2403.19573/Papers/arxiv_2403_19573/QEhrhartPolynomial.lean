module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.Combinatorics.OrderPolytope.Basic
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.QEhrhartOrderPolytope

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19573.MobiusAndUniqueness

/-!
# $q$-Ehrhart Series, $q$-Ehrhart Polynomials, and Chapoton Reciprocity

This module formalizes the $q$-Ehrhart formal power series `qOrderEhrSeries` and
`openQOrderEhrSeries`, rationality of `qOrderEhrSeries` over extreme points of $\mathcal{O}(P)$
and the Kim–Stanton rational generating function (`eq:qehrseries`, `eq:kimstanton`), the
$q$-inversion automorphism `invQ : RatFunc ℚ ≃+* RatFunc ℚ`, the explicit partial-fraction
construction of `qOrderEhrPoly` and `openQOrderEhrPoly` (`eq:chapotonqehr`), and Chapoton
reciprocity (`eq:qehrrec`). Integrality (`lem:ehrpolcoeff`) is in `QEhrhartIntegrality.lean`.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - Section 2 (`eq:chapotonqehr`, `eq:qehrseries`, `eq:qehrrec`, `eq:kimstanton`,
    lines 290–351).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section QEhrhartSeries

/-- The closed order-polytope $q$-Ehrhart series
$\mathrm{Ehr}_{\mathcal{O}(P)}^\lambda(q, z) = \sum_{n \ge 0}
\mathrm{ehr}_{\mathcal{O}(P)}^\lambda(q, n) z^n$ (`eq:qehrseries`). -/
noncomputable def qOrderEhrSeries (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun n ↦ qOrderEhrCount P lam ratFuncQ n

/-- Definitional unfolding of `qOrderEhrSeries`. -/
theorem qOrderEhrSeries_def (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    qOrderEhrSeries P lam = PowerSeries.mk fun n ↦ qOrderEhrCount P lam ratFuncQ n := by
  unfold qOrderEhrSeries; rfl

/-- The $n$-th coefficient of `qOrderEhrSeries` is `qOrderEhrCount P lam ratFuncQ n`. -/
@[simp, grind =] theorem coeff_qOrderEhrSeries (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) (n : ℕ) :
    PowerSeries.coeff n (qOrderEhrSeries P lam) = qOrderEhrCount P lam ratFuncQ n := by
  rw [qOrderEhrSeries_def, PowerSeries.coeff_mk]

/-- The open order-polytope $q$-Ehrhart series
$\mathrm{Ehr}_{\mathcal{O}(P)^\circ}^\lambda(q, z) = \sum_{n \ge 0}
\mathrm{ehr}_{\mathcal{O}(P)^\circ}^\lambda(q, n) z^n$. -/
noncomputable def openQOrderEhrSeries (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun n ↦ openQOrderEhrCount P lam ratFuncQ n

/-- Definitional unfolding of `openQOrderEhrSeries`. -/
theorem openQOrderEhrSeries_def (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    openQOrderEhrSeries P lam = PowerSeries.mk fun n ↦ openQOrderEhrCount P lam ratFuncQ n := by
  unfold openQOrderEhrSeries; rfl

/-- The $n$-th coefficient of `openQOrderEhrSeries` is `openQOrderEhrCount P lam ratFuncQ n`. -/
@[simp, grind =] theorem coeff_openQOrderEhrSeries (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) (n : ℕ) :
    PowerSeries.coeff n (openQOrderEhrSeries P lam) = openQOrderEhrCount P lam ratFuncQ n := by
  rw [openQOrderEhrSeries_def, PowerSeries.coeff_mk]

/-- For a finite partial order $P$, the set of extreme points of $\mathcal{O}(P)$ is finite. -/
theorem finite_extremePoints_orderPolytope (P : Type*) [PartialOrder P] [Finite P] :
    ((Order.orderPolytope P).extremePoints ℝ).Finite := by
  classical
  have := Fintype.ofFinite P
  have hfinU : Finite (UpperSet P) := Finite.of_injective
    (fun U : UpperSet P ↦ Finset.univ.filter fun p : P ↦ p ∈ U) fun U V hUV ↦ by
      ext p; simpa using Finset.ext_iff.mp hUV p
  rw [Order.extremePoints_orderPolytope]
  exact Set.finite_range (UpperSet.charVec (P := P))

private lemma one_sub_C_X_mul_geomSeries {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun m ↦ a ^ m) = 1 := by
  ext m; rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  cases m with
  | zero => rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']; simp
  | succ m => rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']; simp [pow_succ']

private lemma prod_geomSeries_eq_antidiagonalTuple {R : Type*} [CommRing R] :
    ∀ (K : ℕ) (a : Fin K → R),
      (∏ k : Fin K, PowerSeries.mk (fun m ↦ a k ^ m)) =
        PowerSeries.mk fun m ↦
          ∑ g ∈ Finset.Nat.antidiagonalTuple K m, ∏ k : Fin K, a k ^ g k
  | 0, _ => by
    ext m; rw [Fintype.prod_empty, PowerSeries.coeff_mk]
    cases m <;>
      simp [Finset.Nat.antidiagonalTuple_zero_zero, Finset.Nat.antidiagonalTuple_zero_succ]
  | K + 1, a => by
    rw [Fin.prod_univ_castSucc, prod_geomSeries_eq_antidiagonalTuple K (fun k ↦ a k.castSucc)]
    ext m; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]; simp only [PowerSeries.coeff_mk]
    have hsigma :
        (∑ p ∈ Finset.antidiagonal m,
          (∑ g ∈ Finset.Nat.antidiagonalTuple K p.1, ∏ k : Fin K, a k.castSucc ^ g k) *
            a (Fin.last K) ^ p.2) =
          ∑ p ∈ (Finset.antidiagonal m).sigma fun p ↦ Finset.Nat.antidiagonalTuple K p.1,
            (∏ k : Fin K, a k.castSucc ^ p.2 k) * a (Fin.last K) ^ p.1.2 := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma']
    rw [hsigma]; symm
    refine Finset.sum_bij (fun (g : Fin (K + 1) → ℕ) _ ↦
        (⟨(∑ k : Fin K, g k.castSucc, g (Fin.last K)), Fin.init g⟩ : Σ _ : ℕ × ℕ, Fin K → ℕ))
      (fun g hg ↦ by
        rw [Finset.Nat.mem_antidiagonalTuple] at hg
        rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple,
          ← Fin.sum_univ_castSucc]; exact ⟨hg, rfl⟩)
      (fun g₁ _ g₂ _ hEq ↦ by
        ext i; exact Fin.lastCases (congrArg (fun p ↦ p.1.2) hEq)
          (fun k ↦ congrFun (congrArg Sigma.snd hEq) k) i)
      (fun ⟨⟨p1, p2⟩, h⟩ hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hp
        let g : Fin (K + 1) → ℕ := Fin.snoc h p2
        refine ⟨g, Finset.Nat.mem_antidiagonalTuple.mpr
          (by rw [Fin.sum_univ_castSucc]; simp [g, hp.1, hp.2]), ?_⟩
        refine Sigma.ext (Prod.ext ?_ ?_) (heq_of_eq ?_)
        · simpa [g, Fin.snoc_castSucc] using hp.2
        · simp [g]
        · ext k; simp [g, Fin.init])
      (fun g _ ↦ by rw [Fin.prod_univ_castSucc]; rfl)

private lemma prod_one_sub_C_mul_antidiagonalTuple_series {R : Type*} [CommRing R]
    (K : ℕ) (a : Fin K → R) :
    (∏ k : Fin K, (1 - PowerSeries.C (a k) * PowerSeries.X)) *
        (PowerSeries.mk fun m ↦
          ∑ g ∈ Finset.Nat.antidiagonalTuple K m, ∏ k : Fin K, a k ^ g k) = 1 := by
  rw [← prod_geomSeries_eq_antidiagonalTuple, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ ↦ one_sub_C_X_mul_geomSeries (a k)

private lemma sum_antidiagonalTuple_permWeightTail {P : Type*} {d : ℕ} (ω : P ≃ Fin d)
    (lam : P → ℕ) (σ : Equiv.Perm (Fin d)) {R : Type*} [CommSemiring R] (q : R) (m : ℕ) :
    (∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) m,
        ∏ k : Fin (d + 1), (q ^ permWeightTail ω lam σ (k : ℕ)) ^ g k) =
      ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) m,
        q ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ j) := by
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Fin.prod_univ_castSucc, Fin.val_last, permWeightTail_self, pow_zero, one_pow, mul_one]
  simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
  exact congrArg (q ^ ·) (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_castSucc, mul_comm])

/-- Rationality of `qOrderEhrSeries` with denominator factors $1 - q^{\lambda(v)} z$ over the
extreme points $v$ of $\mathcal{O}(P)$ (`eq:qehrseries`, L314–316, L330). -/
theorem qOrderEhrSeries_eq_rational_extremePoints (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) :
    ∃ num : Polynomial (RatFunc ℚ),
      (∏ v ∈ (finite_extremePoints_orderPolytope P).toFinset,
          (1 - PowerSeries.C (ratFuncQ ^ (∑ p : P, if v p = 1 then lam p else 0)) *
            PowerSeries.X)) * qOrderEhrSeries P lam =
        (num : PowerSeries (RatFunc ℚ)) := by
  classical
  let d := Fintype.card P
  let ω := Order.naturalLabeling P
  let V := (finite_extremePoints_orderPolytope P).toFinset
  let f : (P → ℝ) → Polynomial (RatFunc ℚ) := fun v ↦
    1 - Polynomial.C (ratFuncQ ^ (∑ p : P, if v p = 1 then lam p else 0)) * Polynomial.X
  have hf_coe (v : P → ℝ) : ((f v : Polynomial (RatFunc ℚ)) : PowerSeries (RatFunc ℚ)) =
      1 - PowerSeries.C (ratFuncQ ^ (∑ p : P, if v p = 1 then lam p else 0)) * PowerSeries.X := by
    simp [f]
  let S : Equiv.Perm (Fin d) → PowerSeries (RatFunc ℚ) := fun σ ↦
    PowerSeries.mk fun n ↦ if σ.descentCount ≤ n then
      ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) (n - σ.descentCount),
        ratFuncQ ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ j) else 0
  have hS_split (σ : Equiv.Perm (Fin d)) : S σ = PowerSeries.X ^ σ.descentCount *
      PowerSeries.mk fun m ↦ ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) m,
        ∏ k : Fin (d + 1), (ratFuncQ ^ permWeightTail ω lam σ (k : ℕ)) ^ g k := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [PowerSeries.coeff_mk]
      exact (sum_antidiagonalTuple_permWeightTail ω lam σ ratFuncQ (n - σ.descentCount)).symm
    · rfl
  have hEhr : qOrderEhrSeries P lam = ∑ σ ∈ Order.jordanHolderSet P ω,
      PowerSeries.C (ratFuncQ ^ weightedComaj ω lam σ) * S σ := by
    ext n; rw [coeff_qOrderEhrSeries, qOrderEhrCount_eq_sum_jordanHolder
      (Order.isNaturalLabeling_naturalLabeling P) lam ratFuncQ n, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hterm : ∀ σ ∈ Order.jordanHolderSet P ω, ∃ pσ : Polynomial (RatFunc ℚ),
      (∏ v ∈ V, (f v : PowerSeries (RatFunc ℚ))) *
          (PowerSeries.C (ratFuncQ ^ weightedComaj ω lam σ) * S σ) =
        (pσ : PowerSeries (RatFunc ℚ)) := by
    intro σ hσ
    let U : Fin (d + 1) → UpperSet P := fun k ↦
      ⟨{p : P | (k : ℕ) ≤ (σ.symm (ω p) : ℕ)}, fun p q hpq hp ↦
        (eq_or_lt_of_le hpq).elim (fun h ↦ h ▸ hp) fun hlt ↦ by
          change (k : ℕ) ≤ _ at hp ⊢
          exact le_trans hp (Order.mem_jordanHolderSet.mp hσ hlt).le⟩
    have hlt_ne : ∀ {a b : Fin (d + 1)}, a < b → (U a).charVec ≠ (U b).charVec := by
      intro a b hab hEq
      let p := ω.symm (σ ⟨a, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩)
      have hp1 : p ∈ U a := by change (a : ℕ) ≤ (σ.symm (ω p) : ℕ); simp [p]
      have hp2 : p ∉ U b := by
        change ¬ (b : ℕ) ≤ (σ.symm (ω p) : ℕ)
        simp only [p, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        exact not_le_of_gt (Fin.lt_def.mp hab)
      have h1 := congrFun hEq p
      rw [UpperSet.charVec_apply_of_mem hp1, UpperSet.charVec_apply_of_notMem hp2] at h1
      exact one_ne_zero h1
    let emb : Fin (d + 1) ↪ (P → ℝ) := ⟨fun k ↦ (U k).charVec, fun _ _ hEq ↦ by
      by_contra hne; exact (lt_or_gt_of_ne hne).elim (hlt_ne · hEq) (hlt_ne · hEq.symm)⟩
    have himg : Finset.univ.image emb ⊆ V := fun v hv ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact (Set.Finite.mem_toFinset _).mpr (U k).charVec_mem_extremePoints_orderPolytope
    have hsum_lam (k : Fin (d + 1)) :
        (∑ p : P, if emb k p = 1 then lam p else 0) = permWeightTail ω lam σ k := by
      have hfilter : (∑ p : P, if emb k p = 1 then lam p else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ U k), lam p := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        change (if (U k).charVec p = 1 then lam p else 0) = if p ∈ U k then lam p else 0
        by_cases hp : p ∈ U k
        · rw [UpperSet.charVec_apply_of_mem hp]; simp [hp]
        · rw [UpperSet.charVec_apply_of_notMem hp]; simp [hp]
      rw [hfilter, permWeightTail_def]
      refine Finset.sum_bij (fun p _ ↦ σ.symm (ω p))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ ω.injective (σ.symm.injective h))
        (fun i hi ↦ ⟨ω.symm (σ i), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          change (k : ℕ) ≤ (σ.symm (ω (ω.symm (σ i))) : ℕ); simpa using hi, by simp⟩)
        (fun _ _ ↦ by simp)
    have hV_split : ∏ v ∈ V, (f v : PowerSeries (RatFunc ℚ)) =
        (∏ v ∈ V \ Finset.univ.image emb, (f v : PowerSeries (RatFunc ℚ))) *
          ∏ k : Fin (d + 1),
            (1 - PowerSeries.C (ratFuncQ ^ permWeightTail ω lam σ k) * PowerSeries.X) := by
      rw [← Finset.prod_sdiff himg, Finset.prod_image (fun a _ b _ h ↦ emb.injective h)]
      exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by rw [hf_coe, hsum_lam k])
    refine ⟨(∏ v ∈ V \ Finset.univ.image emb, f v) *
        (Polynomial.C (ratFuncQ ^ weightedComaj ω lam σ) * Polynomial.X ^ σ.descentCount), ?_⟩
    rw [hV_split, hS_split, mul_assoc, mul_left_comm (∏ k : Fin (d + 1), _),
      mul_left_comm (∏ k : Fin (d + 1), _), prod_one_sub_C_mul_antidiagonalTuple_series, mul_one,
      Polynomial.coe_mul, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_prod Polynomial.coeToPowerSeries.ringHom, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    simp_rw [Polynomial.coeToPowerSeries.ringHom_apply]
  choose pσ hpσ using hterm
  refine ⟨∑ σ ∈ (Order.jordanHolderSet P ω).attach, pσ σ.1 σ.2, ?_⟩
  rw [hEhr, Finset.mul_sum, ← Finset.sum_attach (Order.jordanHolderSet P ω),
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum Polynomial.coeToPowerSeries.ringHom]
  simp_rw [Polynomial.coeToPowerSeries.ringHom_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by have h := hpσ σ.1 σ.2; simp_rw [hf_coe] at h; exact h

/-- Universal $q$-binomial generating function identity over any commutative ring $R$:
$\bigl(\prod_{j = 0}^d (1 - q^j z)\bigr) \sum_{m \ge 0} \binom{m + d}{d}_q z^m = 1$. -/
theorem prod_one_sub_C_pow_mul_qBinom_series {R : Type*} [CommRing R] (q : R) (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1), (1 - PowerSeries.C (q ^ j) * PowerSeries.X)) *
        (PowerSeries.mk fun m ↦ QAnalogue.qBinom q (m + d) d) = 1 := by
  have h1 :
      (∏ j ∈ Finset.range (d + 1), (1 - PowerSeries.C (q ^ j) * PowerSeries.X)) =
        ∏ k : Fin (d + 1), (1 - PowerSeries.C (q ^ (d - (k : ℕ))) * PowerSeries.X) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact (Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ by simp [Fin.val_rev]).symm
  have h2 : (PowerSeries.mk fun m ↦ QAnalogue.qBinom q (m + d) d) = PowerSeries.mk fun m ↦
      ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) m,
        ∏ k : Fin (d + 1), (q ^ (d - (k : ℕ))) ^ g k := by
    ext m; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← sum_antidiagonalTuple_qBinom]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Fin.prod_univ_castSucc, Fin.val_last, Nat.sub_self, pow_zero, one_pow, mul_one]
    simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
    exact congrArg (q ^ ·) (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_castSucc, mul_comm])
  rw [h1, h2]
  exact prod_one_sub_C_mul_antidiagonalTuple_series (d + 1) (fun k ↦ q ^ (d - (k : ℕ)))

/-- Kim–Stanton rational generating function for $\mathrm{Ehr}_{\mathcal{O}(P)}^{\mathbf{1}}(q, z)$
(L342–344). -/
theorem qOrderEhrSeries_one_eq_kimStanton {P : Type*} [PartialOrder P] [Fintype P]
    {d : ℕ} {ω : P ≃ Fin d} (hω : Order.IsNaturalLabeling ω) :
    (∏ j ∈ Finset.range (d + 1), (1 - PowerSeries.C (ratFuncQ ^ j) * PowerSeries.X)) *
        qOrderEhrSeries P (fun _ ↦ 1) =
      ((∑ σ ∈ Order.jordanHolderSet P ω,
          Polynomial.C (ratFuncQ ^ comajIndex σ) * Polynomial.X ^ σ.descentCount :
          Polynomial (RatFunc ℚ)) : PowerSeries (RatFunc ℚ)) := by
  have hseries : qOrderEhrSeries P (fun _ ↦ 1) =
      ∑ σ ∈ Order.jordanHolderSet P ω,
        PowerSeries.C (ratFuncQ ^ comajIndex σ) * PowerSeries.X ^ σ.descentCount *
          (PowerSeries.mk fun m ↦ QAnalogue.qBinom ratFuncQ (m + d) d) := by
    ext n; rw [coeff_qOrderEhrSeries, qOrderEhrCount_one_eq_sum_qBinom hω ratFuncQ n, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [PowerSeries.coeff_mk, show n - σ.descentCount + d = n + d - σ.descentCount by omega]
    · have hlt : n + d - σ.descentCount < d := by
        rcases Nat.eq_zero_or_pos d with rfl | _ <;> [simp at hle; omega]
      rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero]
  rw [hseries, Finset.mul_sum, ← Polynomial.coeToPowerSeries.ringHom_apply,
    map_sum Polynomial.coeToPowerSeries.ringHom]
  simp_rw [Polynomial.coeToPowerSeries.ringHom_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    mul_left_comm (∏ j ∈ Finset.range (d + 1), _), prod_one_sub_C_pow_mul_qBinom_series, mul_one]

end QEhrhartSeries

section InvQ

private lemma eval₂_castHom_ratFuncQ (q : ℚ[X]) :
    Polynomial.eval₂ (Rat.castHom (RatFunc ℚ)) ratFuncQ q = algebraMap ℚ[X] (RatFunc ℚ) q := by
  conv_rhs => rw [← q.eval₂_C_X]
  rw [Polynomial.hom_eval₂, ratFuncQ_def,
    show (algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C = Rat.castHom (RatFunc ℚ) from
      RingHom.ext fun r ↦ by simp]

private noncomputable def eval₂RatFuncQInv : ℚ[X] →+* RatFunc ℚ :=
  Polynomial.eval₂RingHom (Rat.castHom (RatFunc ℚ)) (ratFuncQ⁻¹ : RatFunc ℚ)

private lemma eval₂RatFuncQInv_injective : Function.Injective eval₂RatFuncQInv := by
  rw [injective_iff_map_eq_zero]; intro p hp
  have h : Polynomial.eval₂ (Rat.castHom (RatFunc ℚ)) ratFuncQ⁻¹ p = 0 := by
    simpa [eval₂RatFuncQInv, Polynomial.coe_eval₂RingHom] using hp
  have : Invertible (ratFuncQ⁻¹ : RatFunc ℚ) := invertibleOfNonzero (inv_ne_zero ratFuncQ_ne_zero)
  have hrev := Polynomial.eval₂_reverse_mul_pow (Rat.castHom (RatFunc ℚ)) ratFuncQ⁻¹ p
  rw [show ⅟(ratFuncQ⁻¹ : RatFunc ℚ) = ratFuncQ by rw [invOf_eq_inv, inv_inv], h] at hrev
  have hzero := (mul_eq_zero.mp hrev).resolve_right (pow_ne_zero _ (inv_ne_zero ratFuncQ_ne_zero))
  rw [eval₂_castHom_ratFuncQ, ← map_zero (algebraMap ℚ[X] (RatFunc ℚ))] at hzero
  exact Polynomial.reverse_eq_zero.mp (RatFunc.algebraMap_injective ℚ hzero)

private noncomputable def invQHom : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift eval₂RatFuncQInv_injective

private lemma invQHom_algebraMap (p : ℚ[X]) :
    invQHom (algebraMap ℚ[X] (RatFunc ℚ) p) =
      Polynomial.eval₂ (Rat.castHom (RatFunc ℚ)) ratFuncQ⁻¹ p := by
  rw [invQHom, IsFractionRing.lift_algebraMap]; rfl

private lemma invQHom_invQHom (r : RatFunc ℚ) : invQHom (invQHom r) = r := by
  have halg (p : ℚ[X]) : invQHom (invQHom (algebraMap ℚ[X] (RatFunc ℚ) p)) =
      algebraMap ℚ[X] (RatFunc ℚ) p := by
    have hq : invQHom ratFuncQ = ratFuncQ⁻¹ := by
      conv_lhs => rw [ratFuncQ_def, invQHom_algebraMap, Polynomial.eval₂_X]
    rw [invQHom_algebraMap, Polynomial.hom_eval₂,
      show invQHom.comp (Rat.castHom (RatFunc ℚ)) = Rat.castHom (RatFunc ℚ) from
        RingHom.ext fun x ↦ map_ratCast invQHom x,
      map_inv₀, hq, inv_inv, eval₂_castHom_ratFuncQ]
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, halg r.num, halg r.denom]

/-- The involutive field automorphism $q \mapsto q^{-1}$ of
$\mathbb{Q}(q) = \mathrm{RatFunc}\,\mathbb{Q}$. -/
noncomputable def invQ : RatFunc ℚ ≃+* RatFunc ℚ :=
  { toFun := invQHom, invFun := invQHom, left_inv := invQHom_invQHom,
    right_inv := invQHom_invQHom, map_mul' := invQHom.map_mul, map_add' := invQHom.map_add }

/-- Definitional characterization of `invQ` on `ratFuncQ`: $\mathrm{invQ}(q) = q^{-1}$. -/
@[simp, grind =] theorem invQ_ratFuncQ : invQ ratFuncQ = ratFuncQ⁻¹ := by
  change invQHom ratFuncQ = _; conv_lhs => rw [ratFuncQ_def, invQHom_algebraMap, Polynomial.eval₂_X]

/-- `invQ` fixes rational constants $c \in \mathbb{Q}$. -/
theorem invQ_ratCast (c : ℚ) : invQ (c : RatFunc ℚ) = c :=
  map_ratCast invQ.toRingHom c

/-- `invQ` is an involution: `invQ.symm = invQ`. -/
@[simp, grind =] theorem invQ_symm : invQ.symm = invQ := by ext r; unfold invQ; rfl

/-- `invQ (invQ r) = r` for all $r \in \mathbb{Q}(q)$. -/
@[simp, grind =] theorem invQ_invQ (r : RatFunc ℚ) : invQ (invQ r) = r := invQHom_invQHom r

/-- Evaluating `invQ` on $[n]_q$ gives $[n]_{q^{-1}}$. -/
theorem invQ_qInt (n : ℕ) : invQ (ratFuncQInt n) = QAnalogue.qInt ratFuncQ⁻¹ n := by
  rw [ratFuncQInt_def]
  change invQ.toRingHom (QAnalogue.qInt ratFuncQ n) = _
  rw [QAnalogue.map_qInt]; exact congrArg (QAnalogue.qInt · n) invQ_ratFuncQ

/-- Identity $-q^{-1} \mathrm{invQ}([n]_q) = [-n]_q$ for all $n \in \mathbb{N}$. -/
theorem neg_ratFuncQ_inv_mul_invQ_qInt (n : ℕ) :
    -ratFuncQ⁻¹ * invQ (ratFuncQInt n) =
      QAnalogue.signedQInt (Units.mk0 ratFuncQ ratFuncQ_ne_zero) (-n) := by
  apply mul_left_cancel₀ (by simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos)
  rw [invQ_qInt]
  have h1 := QAnalogue.one_sub_mul_qInt ratFuncQ⁻¹ n
  have h2 := QAnalogue.one_sub_mul_signedQInt (Units.mk0 ratFuncQ ratFuncQ_ne_zero) (-n)
  simp only [Units.val_mk0, Units.val_zpow_eq_zpow_val] at h2
  have hcoeff : (1 - ratFuncQ) * (-ratFuncQ⁻¹) = 1 - ratFuncQ⁻¹ := by
    calc (1 - ratFuncQ) * (-ratFuncQ⁻¹) = -ratFuncQ⁻¹ + ratFuncQ * ratFuncQ⁻¹ := by ring
      _ = 1 - ratFuncQ⁻¹ := by rw [mul_inv_cancel₀ ratFuncQ_ne_zero]; ring
  rw [← mul_assoc, hcoeff, h1, h2]
  simp [zpow_neg, zpow_natCast, inv_pow]

end InvQ

section PartialFractions

/-- Applying `invQ` to $q^z$ gives $q^{-z}$ for every $z \in \mathbb{Z}$. -/
theorem invQ_zpow (z : ℤ) : invQ (ratFuncQ ^ z) = ratFuncQ ^ (-z) := by
  change invQ.toRingHom (ratFuncQ ^ z) = _; rw [map_zpow₀]
  change (invQ ratFuncQ) ^ z = _; rw [invQ_ratFuncQ, inv_zpow, zpow_neg]

/-- `invQ.toRingHom` composed with itself is the identity ring homomorphism. -/
theorem invQ_comp_invQ :
    invQ.toRingHom.comp invQ.toRingHom = RingHom.id (RatFunc ℚ) := by
  ext r; exact invQ_invQ r

/-- `invQ` commutes with polynomial evaluation by mapping coefficients via `invQ`. -/
theorem invQ_eval (p : Polynomial (RatFunc ℚ)) (x : RatFunc ℚ) :
    invQ (p.eval x) = (p.map invQ.toRingHom).eval (invQ x) := by
  change invQ.toRingHom (Polynomial.eval x p) = _
  rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval_map]; rfl

/-- Product of powers $a^{f(i)}$ over a finite set equals $a^{\sum_i f(i)}$ for $a \ne 0$. -/
theorem prod_zpow_eq_zpow_sum {ι G₀ : Type*} [Field G₀]
    (s : Finset ι) {a : G₀} (ha : a ≠ 0) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

private lemma ratFuncQ_pow_injective : Function.Injective (fun n : ℕ ↦ ratFuncQ ^ n) := by
  have hlt : ∀ {x y : ℕ}, x < y → ratFuncQ ^ x ≠ ratFuncQ ^ y := fun {x y} hxy heq ↦ by
    have hmul : ratFuncQ ^ x * (1 - ratFuncQ ^ (y - x)) = 0 := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hxy.le, heq, sub_self]
    exact (mul_eq_zero.mp hmul).elim (absurd · (pow_ne_zero x ratFuncQ_ne_zero))
      (absurd · (one_sub_ratFuncQ_pow_ne_zero (Nat.sub_pos_of_lt hxy)))
  intro m n h; rcases lt_trichotomy m n with h1 | rfl | h2
  · exact absurd h (hlt h1)
  · rfl
  · exact absurd h.symm (hlt h2)

/-- For every nonzero integer $z$, $1 - q^z \ne 0$ in $\mathbb{Q}(q)$. -/
theorem one_sub_ratFuncQ_zpow_ne_zero {z : ℤ} (hz : z ≠ 0) :
    (1 : RatFunc ℚ) - ratFuncQ ^ z ≠ 0 := by
  intro h; have h1 : ratFuncQ ^ z = 1 := (sub_eq_zero.mp h).symm
  have hpos : ∀ {n : ℤ}, 0 < n → ratFuncQ ^ n = 1 → False := fun hn hq ↦ by
    rw [← Int.toNat_of_nonneg hn.le, zpow_natCast] at hq
    exact one_sub_ratFuncQ_pow_ne_zero (by omega) (sub_eq_zero.mpr hq.symm)
  rcases lt_or_gt_of_ne hz with hneg | hpos'
  · exact hpos (neg_pos.mpr hneg) (by rw [zpow_neg, h1, inv_one])
  · exact hpos hpos' h1

private lemma one_add_ratFuncQ_sub_one_mul_qInt (n : ℕ) :
    1 + (ratFuncQ - 1) * ratFuncQInt n = ratFuncQ ^ n := by
  have h1 := QAnalogue.one_sub_mul_qInt ratFuncQ n; rw [ratFuncQInt_def]; linear_combination -h1

/-- Partial-fraction coefficient $\prod_{j \ne k} (1 - q^{a_j - a_k})^{-1} \in \mathbb{Q}(q)$
for a finite tuple $a : \mathrm{Fin}\,(d + 1) \to \mathbb{N}$. -/
noncomputable def partialFracCoeff {d : ℕ} (a : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    RatFunc ℚ :=
  ∏ j ∈ Finset.univ.erase k, (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹

/-- Definitional unfolding of `partialFracCoeff`. -/
theorem partialFracCoeff_def {d : ℕ} (a : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    partialFracCoeff a k =
      ∏ j ∈ Finset.univ.erase k, (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹ := by
  unfold partialFracCoeff; rfl

/-- Partial-fraction expansion of the complete homogeneous symmetric sum in $q^{a_k}$:
for strictly decreasing $a$, $\sum_{g_0 + \dots + g_d = m} \prod_k (q^{a_k})^{g_k} =
\sum_k \mathrm{partialFracCoeff}(a, k)\, (q^{a_k})^m$ for all $m \in \mathbb{N}$. -/
theorem sum_partialFracCoeff_mul_pow {d : ℕ} {a : Fin (d + 1) → ℕ} (ha : StrictAnti a) (m : ℕ) :
    (∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) m,
        ∏ k : Fin (d + 1), (ratFuncQ ^ a k) ^ g k) =
      ∑ k : Fin (d + 1), partialFracCoeff a k * (ratFuncQ ^ a k) ^ m := by
  classical
  let t : Fin (d + 1) → RatFunc ℚ := fun k ↦ ratFuncQ ^ a k
  have ht_ne : ∀ k, t k ≠ 0 := fun k ↦ pow_ne_zero _ ratFuncQ_ne_zero
  have ht_inj : Function.Injective t := ratFuncQ_pow_injective.comp ha.injective
  let Q : Polynomial (RatFunc ℚ) := ∑ k : Fin (d + 1),
    Polynomial.C (partialFracCoeff a k) *
      ∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (t j) * Polynomial.X)
  have hQ_deg : Q.degree < ↑(Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt
      (Finset.sup_lt_iff (WithBot.bot_lt_coe (d + 1)) |>.mpr fun k _ ↦ ?_)
    have h1 (j : Fin (d + 1)) :
        (1 - Polynomial.C (t j) * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.degree_mul_le _ _).trans (by
          have hc : (Polynomial.C (t j)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
          have hx : (Polynomial.X : Polynomial (RatFunc ℚ)).degree ≤ (1 : WithBot ℕ) :=
            Polynomial.degree_X_le
          simpa using add_le_add hc hx)))
    have hprod : (∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (t j) * Polynomial.X)).degree ≤
        (d : WithBot ℕ) := (Polynomial.degree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
      h1 j).trans (by simp [Finset.card_erase_of_mem (Finset.mem_univ k)]))
    have hmul := (Polynomial.degree_mul_le (Polynomial.C (partialFracCoeff a k)) _).trans
      (add_le_add (Polynomial.degree_C_le : _ ≤ (0 : WithBot ℕ)) hprod)
    exact (hmul.trans_eq (zero_add (d : WithBot ℕ))).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  have h1_deg :
      (1 : Polynomial (RatFunc ℚ)).degree < ↑(Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_one, Nat.cast_withBot,
      ← WithBot.coe_zero, WithBot.coe_lt_coe]; exact Nat.succ_pos d
  have hQ_eq : Q = 1 := Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
    ((inv_injective.comp ht_inj).injOn) hQ_deg h1_deg fun i _ ↦ by
      dsimp only [Function.comp_apply]; rw [Polynomial.eval_one]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
      · rw [partialFracCoeff_def, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hsub : t j * (t i)⁻¹ = ratFuncQ ^ ((a j : ℤ) - (a i : ℤ)) := by
          dsimp only [t]; rw [← zpow_natCast, ← zpow_natCast, ← div_eq_mul_inv,
            ← zpow_sub₀ ratFuncQ_ne_zero]
        rw [hsub]; exact inv_mul_cancel₀ (one_sub_ratFuncQ_zpow_ne_zero (sub_ne_zero.mpr
          (Nat.cast_injective.ne (ha.injective.ne (Finset.mem_erase.mp hj).1))))
      · intro k _ hki
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
          (by rw [mul_inv_cancel₀ (ht_ne i), sub_self]), mul_zero]
  let P : PowerSeries (RatFunc ℚ) := ∏ j : Fin (d + 1), (1 - PowerSeries.C (t j) * PowerSeries.X)
  let A : PowerSeries (RatFunc ℚ) :=
    PowerSeries.mk fun n ↦ ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) n, ∏ k, (t k) ^ g k
  let B : PowerSeries (RatFunc ℚ) :=
    ∑ k : Fin (d + 1), PowerSeries.C (partialFracCoeff a k) * PowerSeries.mk fun n ↦ (t k) ^ n
  have hPA : P * A = 1 := prod_one_sub_C_mul_antidiagonalTuple_series (d + 1) t
  have hPB : P * B = 1 := by
    have hmul : P * B = (Q : PowerSeries (RatFunc ℚ)) := by
      rw [Finset.mul_sum, ← Polynomial.coeToPowerSeries.ringHom_apply]
      dsimp only [Q]
      rw [map_sum Polynomial.coeToPowerSeries.ringHom]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hP : P = (∏ j ∈ Finset.univ.erase k, (1 - PowerSeries.C (t j) * PowerSeries.X)) *
          (1 - PowerSeries.C (t k) * PowerSeries.X) := by
        dsimp only [P]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      rw [hP, mul_assoc, mul_left_comm (1 - PowerSeries.C (t k) * PowerSeries.X),
        one_sub_C_X_mul_geomSeries, mul_one, mul_comm _ (PowerSeries.C (partialFracCoeff a k)),
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod Polynomial.coeToPowerSeries.ringHom]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
        rw [Polynomial.coeToPowerSeries.ringHom_apply]; simp)
    rw [hmul, hQ_eq, Polynomial.coe_one]
  have hAB : A = B := by rw [← mul_one A, ← hPB, ← mul_assoc, mul_comm A P, hPA, one_mul]
  simpa [A, B, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] using
    congrArg (PowerSeries.coeff m) hAB

/-- Vanishing of negative partial-fraction moments: for strictly decreasing $a$ and
$-d \le m < 0$, $\sum_k \mathrm{partialFracCoeff}(a, k)\, (q^{a_k})^m = 0$. -/
theorem sum_partialFracCoeff_mul_zpow_neg {d : ℕ} {a : Fin (d + 1) → ℕ} (ha : StrictAnti a)
    {m : ℤ} (hm1 : -(d : ℤ) ≤ m) (hm2 : m < 0) :
    ∑ k : Fin (d + 1), partialFracCoeff a k * (ratFuncQ ^ a k) ^ m = 0 := by
  classical
  let r : ℕ := ((d : ℤ) + m).toNat
  have hr_lt : r < d := by omega
  let t : Fin (d + 1) → RatFunc ℚ := fun k ↦ ratFuncQ ^ a k
  have ht_ne : ∀ k, t k ≠ 0 := fun k ↦ pow_ne_zero _ ratFuncQ_ne_zero
  have ht_inj : Function.Injective t := ratFuncQ_pow_injective.comp ha.injective
  have hterm (k : Fin (d + 1)) :
      partialFracCoeff a k * (ratFuncQ ^ a k) ^ m =
        (t k) ^ r * (Lagrange.basis Finset.univ t k).coeff d := by
    have hdeg : (Lagrange.basis Finset.univ t k).natDegree = d := by
      simpa using Lagrange.natDegree_basis (s := Finset.univ) ht_inj.injOn (Finset.mem_univ k)
    have hbasis : (Lagrange.basis Finset.univ t k).coeff d =
        (∏ j ∈ Finset.univ.erase k, (t k - t j))⁻¹ := by
      have h := Lagrange.leadingCoeff_basis ht_inj.injOn (Finset.mem_univ k)
      rwa [Polynomial.leadingCoeff, hdeg] at h
    have hfac (j : Fin (d + 1)) (_ : j ∈ Finset.univ.erase k) :
        (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹ = t k * (t k - t j)⁻¹ := by
      have hsub : 1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)) = (t k - t j) * (t k)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ (ht_ne k)]
        dsimp only [t]
        rw [← zpow_natCast, ← zpow_natCast, ← div_eq_mul_inv, zpow_sub₀ ratFuncQ_ne_zero]
      rw [hsub, mul_inv, inv_inv, mul_comm]
    have hpfc : partialFracCoeff a k = (t k) ^ d * (∏ j ∈ Finset.univ.erase k, (t k - t j))⁻¹ := by
      rw [partialFracCoeff_def, Finset.prod_congr rfl hfac, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, Nat.succ_sub_one, Finset.prod_inv_distrib]
    change partialFracCoeff a k * (t k) ^ m = _
    rw [hpfc, hbasis, mul_right_comm, ← zpow_natCast (t k) d, ← zpow_add₀ (ht_ne k),
      show (d : ℤ) + m = (r : ℤ) by omega, zpow_natCast]
  simp_rw [hterm]
  have hinterp : (Lagrange.interpolate Finset.univ t fun k ↦ (t k) ^ r) = Polynomial.X ^ r := by
    symm; refine Lagrange.eq_interpolate_of_eval_eq _ ht_inj.injOn ?_ fun k _ ↦ by simp
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (lt_trans hr_lt (Nat.lt_succ_self d))
  calc
    ∑ k : Fin (d + 1), (t k) ^ r * (Lagrange.basis Finset.univ t k).coeff d
        = (∑ k : Fin (d + 1), Polynomial.C ((t k) ^ r) * Lagrange.basis Finset.univ t k).coeff d :=
          by rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul]
    _ = (Lagrange.interpolate Finset.univ t fun k ↦ (t k) ^ r).coeff d := by
          rw [Lagrange.interpolate_apply]
    _ = 0 := by rw [hinterp, Polynomial.coeff_X_pow, ite_eq_right hr_lt.ne']

private lemma invQ_partialFracCoeff {d : ℕ} (a : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    invQ (partialFracCoeff a k) =
      (-1 : RatFunc ℚ) ^ d * ratFuncQ ^ (∑ j : Fin (d + 1), ((a j : ℤ) - (a k : ℤ))) *
        partialFracCoeff a k := by
  rw [partialFracCoeff_def]
  change invQ.toRingHom (∏ j ∈ Finset.univ.erase k, (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) = _
  rw [map_prod]
  have hfac (j : Fin (d + 1)) (_ : j ∈ Finset.univ.erase k) :
      invQ.toRingHom ((1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹) =
        (-1 : RatFunc ℚ) * ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)) *
          (1 - ratFuncQ ^ ((a j : ℤ) - (a k : ℤ)))⁻¹ := by
    rw [map_inv₀, map_sub, map_one]
    change (1 - invQ (ratFuncQ ^ ((a j : ℤ) - (a k : ℤ))))⁻¹ = _; rw [invQ_zpow]
    set z : ℤ := (a j : ℤ) - (a k : ℤ)
    by_cases hz : (1 : RatFunc ℚ) - ratFuncQ ^ z = 0
    · have h1 : ratFuncQ ^ z = 1 := (sub_eq_zero.mp hz).symm
      rw [hz, zpow_neg, h1, inv_one, sub_self, inv_zero, mul_zero]
    · apply inv_eq_of_mul_eq_one_right
      calc (1 - ratFuncQ ^ (-z)) * ((-1 : RatFunc ℚ) * ratFuncQ ^ z * (1 - ratFuncQ ^ z)⁻¹)
            = ((ratFuncQ ^ z - ratFuncQ ^ (-z) * ratFuncQ ^ z) * (-1 : RatFunc ℚ)) *
                (1 - ratFuncQ ^ z)⁻¹ := by ring
        _ = (1 - ratFuncQ ^ z) * (1 - ratFuncQ ^ z)⁻¹ := by
              rw [← zpow_add₀ ratFuncQ_ne_zero, neg_add_cancel, zpow_zero]; ring
        _ = 1 := mul_inv_cancel₀ hz
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin, Nat.succ_sub_one, prod_zpow_eq_zpow_sum _ ratFuncQ_ne_zero,
    ← partialFracCoeff_def]
  have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin (d + 1) ↦ (a j : ℤ) - (a k : ℤ))
    (Finset.mem_univ k)
  simp only [sub_self, zero_add] at hadd; rw [hadd]

end PartialFractions

section QEhrhartPolynomials

/-- The closed order-polytope $q$-Ehrhart polynomial
$\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, x) \in \mathbb{Q}(q)[x]$ (`eq:chapotonqehr`),
constructed explicitly via the $P$-partition partial-fraction expansion. -/
noncomputable def qOrderEhrPoly (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    Polynomial (RatFunc ℚ) :=
  let d := Fintype.card P
  let ω := Order.naturalLabeling P
  ∑ σ ∈ Order.jordanHolderSet P ω,
    Polynomial.C (ratFuncQ ^ weightedComaj ω lam σ) *
      ∑ k : Fin (d + 1),
        Polynomial.C
            (partialFracCoeff (fun j : Fin (d + 1) ↦ permWeightTail ω lam σ (j : ℕ)) k *
              ratFuncQ ^ (-((σ.descentCount : ℤ) * (permWeightTail ω lam σ (k : ℕ) : ℤ)))) *
          (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X) ^ permWeightTail ω lam σ (k : ℕ)

/-- Definitional unfolding of `qOrderEhrPoly`. -/
theorem qOrderEhrPoly_def (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    qOrderEhrPoly P lam =
      let d := Fintype.card P
      let ω := Order.naturalLabeling P
      ∑ σ ∈ Order.jordanHolderSet P ω,
        Polynomial.C (ratFuncQ ^ weightedComaj ω lam σ) *
          ∑ k : Fin (d + 1),
            Polynomial.C
                (partialFracCoeff (fun j : Fin (d + 1) ↦ permWeightTail ω lam σ (j : ℕ)) k *
                  ratFuncQ ^
                    (-((σ.descentCount : ℤ) * (permWeightTail ω lam σ (k : ℕ) : ℤ)))) *
              (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X) ^
                permWeightTail ω lam σ (k : ℕ) := by
  unfold qOrderEhrPoly; rfl

/-- The open order-polytope $q$-Ehrhart polynomial
$\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q, x) \in \mathbb{Q}(q)[x]$,
defined by Chapoton reciprocity from `qOrderEhrPoly`. -/
noncomputable def openQOrderEhrPoly (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    Polynomial (RatFunc ℚ) :=
  Polynomial.C ((-1 : RatFunc ℚ) ^ Fintype.card P) *
    ((qOrderEhrPoly P lam).map invQ.toRingHom).comp (-Polynomial.C ratFuncQ * Polynomial.X)

/-- Definitional unfolding of `openQOrderEhrPoly`. -/
theorem openQOrderEhrPoly_def (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    openQOrderEhrPoly P lam =
      Polynomial.C ((-1 : RatFunc ℚ) ^ Fintype.card P) *
        ((qOrderEhrPoly P lam).map invQ.toRingHom).comp
          (-Polynomial.C ratFuncQ * Polynomial.X) := by
  unfold openQOrderEhrPoly; rfl

/-- For an empty poset $P$, `qOrderEhrPoly P lam = 1`. -/
@[simp, grind =] theorem qOrderEhrPoly_isEmpty (P : Type*) [PartialOrder P] [Fintype P]
    [IsEmpty P] (lam : P → ℕ) :
    qOrderEhrPoly P lam = 1 := by
  rw [qOrderEhrPoly_def]; dsimp only
  have hcard : Fintype.card P = 0 := Fintype.card_eq_zero
  let ω := Order.naturalLabeling P
  have : Subsingleton (Equiv.Perm (Fin (Fintype.card P))) := by rw [hcard]; infer_instance
  have : IsEmpty (Fin (Fintype.card P)) := by rw [hcard]; infer_instance
  have hJ : Order.jordanHolderSet P ω = {1} := by
    ext σ; simp only [Order.mem_jordanHolderSet, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim σ 1, fun _ i _ _ ↦ IsEmpty.elim ‹IsEmpty P› i⟩
  have huniq (k : Fin (Fintype.card P + 1)) : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by omega)
  have hfin : (Finset.univ : Finset (Fin (Fintype.card P + 1))) = {⟨0, Nat.succ_pos _⟩} := by
    ext k; simp [huniq k]
  have herase : (Finset.univ : Finset (Fin (Fintype.card P + 1))).erase ⟨0, Nat.succ_pos _⟩ = ∅ :=
    by ext j; simp [huniq j]
  rw [hJ, Finset.sum_singleton, show weightedComaj ω lam 1 = 0 by simp [weightedComaj_def],
    show (1 : Equiv.Perm (Fin (Fintype.card P))).descentCount = 0 by
      simp [Equiv.Perm.descentCount_def],
    pow_zero, Polynomial.C_1, one_mul, hfin, Finset.sum_singleton, partialFracCoeff_def,
    herase, Finset.prod_empty, one_mul]
  simp [permWeightTail_def]

/-- For an empty poset $P$, `openQOrderEhrPoly P lam = 1`. -/
@[simp, grind =] theorem openQOrderEhrPoly_isEmpty (P : Type*) [PartialOrder P] [Fintype P]
    [IsEmpty P] (lam : P → ℕ) :
    openQOrderEhrPoly P lam = 1 := by
  rw [openQOrderEhrPoly_def, qOrderEhrPoly_isEmpty, Fintype.card_eq_zero, pow_zero, Polynomial.C_1,
    one_mul, Polynomial.map_one, Polynomial.one_comp]

/-- Every `permWeightTail` entry is at most the total vertex weight $\sum_p \lambda_p$. -/
theorem permWeightTail_le_sum {P : Type*} [Fintype P] {d : ℕ} (ω : P ≃ Fin d)
    (lam : P → ℕ) (σ : Equiv.Perm (Fin d)) (j : ℕ) :
    permWeightTail ω lam σ j ≤ ∑ p : P, lam p := by
  rw [← permWeightTail_zero ω lam σ, permWeightTail_def, permWeightTail_def]
  exact Finset.sum_le_sum_of_subset fun i _ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Nat.zero_le _⟩

/-- Degree bound $\deg \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, x) \le \Lambda$. -/
theorem qOrderEhrPoly_natDegree_le (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    (qOrderEhrPoly P lam).natDegree ≤ ∑ p : P, lam p := by
  rw [qOrderEhrPoly_def]; dsimp only
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans ?_)
  have hC : (Polynomial.C ratFuncQ - 1).natDegree = 0 := by
    rw [← Polynomial.C_1, ← Polynomial.C_sub, Polynomial.natDegree_C]
  have hlin : (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le).trans (by rw [hC, zero_add]; exact Polynomial.natDegree_X_le)))
  exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by
    simpa only [mul_one] using permWeightTail_le_sum (Order.naturalLabeling P) lam σ _))

/-- Degree bound
$\deg \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q, x) \le \Lambda$. -/
theorem openQOrderEhrPoly_natDegree_le (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    (openQOrderEhrPoly P lam).natDegree ≤ ∑ p : P, lam p := by
  rw [openQOrderEhrPoly_def]
  have hlin : (-Polynomial.C ratFuncQ * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul Polynomial.natDegree_map_le hlin).trans (by
      simpa only [mul_one] using qOrderEhrPoly_natDegree_le P lam)))

private lemma eval_partialFracSum_qInt {P : Type*} {d : ℕ} (ω : P ≃ Fin d)
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) (σ : Equiv.Perm (Fin d))
    (c n : ℕ) (hcn : ¬ c ≤ n → (c : ℤ) - (n : ℤ) ≤ d) :
    (∑ k : Fin (d + 1),
        Polynomial.C
            (partialFracCoeff (fun j : Fin (d + 1) ↦ permWeightTail ω lam σ (j : ℕ)) k *
              ratFuncQ ^ (-((c : ℤ) * (permWeightTail ω lam σ (k : ℕ) : ℤ)))) *
          (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X) ^
            permWeightTail ω lam σ (k : ℕ)).eval (ratFuncQInt n) =
      if c ≤ n then
        ∑ g ∈ Finset.Nat.antidiagonalTuple (d + 1) (n - c),
          ratFuncQ ^ (∑ j : Fin d, g j.castSucc * permWeightTail ω lam σ j)
      else 0 := by
  let a : Fin (d + 1) → ℕ := fun j ↦ permWeightTail ω lam σ (j : ℕ)
  have ha : StrictAnti a := fun i j hij ↦
    permWeightTail_strictAnti ω hlam σ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij
  have hterm (k : Fin (d + 1)) :
      (Polynomial.C (partialFracCoeff a k * ratFuncQ ^ (-((c : ℤ) * (a k : ℤ)))) *
          (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X) ^ a k).eval (ratFuncQInt n) =
        partialFracCoeff a k * (ratFuncQ ^ a k) ^ ((n : ℤ) - (c : ℤ)) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X]
    rw [one_add_ratFuncQ_sub_one_mul_qInt, ← pow_mul, mul_comm n (a k), pow_mul,
      show ratFuncQ ^ (-((c : ℤ) * (a k : ℤ))) = (ratFuncQ ^ a k) ^ (-(c : ℤ)) by
        rw [← zpow_natCast ratFuncQ (a k), ← zpow_mul ratFuncQ, mul_comm (a k : ℤ)]; congr 1; ring,
      ← zpow_natCast (ratFuncQ ^ a k) n, mul_assoc, ← zpow_add₀ (pow_ne_zero _ ratFuncQ_ne_zero),
      ← sub_eq_neg_add]
  rw [Polynomial.eval_finsetSum, Finset.sum_congr rfl fun k _ ↦ hterm k]
  split_ifs with hle
  · simp_rw [show (n : ℤ) - (c : ℤ) = ((n - c : ℕ) : ℤ) by omega, zpow_natCast]
    rw [← sum_partialFracCoeff_mul_pow ha (n - c)]
    exact sum_antidiagonalTuple_permWeightTail ω lam σ ratFuncQ (n - c)
  · exact sum_partialFracCoeff_mul_zpow_neg ha (by have := hcn hle; omega) (by omega)

/-- Evaluation of `qOrderEhrPoly` at $[n]_q$ reproduces `qOrderEhrCount P lam ratFuncQ n` for all
$n \in \mathbb{N}$ whenever $\lambda > 0$ (`eq:chapotonqehr`). -/
theorem qOrderEhrPoly_eval_ratFuncQInt (P : Type*) [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) (n : ℕ) :
    (qOrderEhrPoly P lam).eval (ratFuncQInt n) = qOrderEhrCount P lam ratFuncQ n := by
  let ω := Order.naturalLabeling P
  rw [qOrderEhrPoly_def, qOrderEhrCount_eq_sum_jordanHolder
    (Order.isNaturalLabeling_naturalLabeling P) lam ratFuncQ n]; dsimp only
  rw [Polynomial.eval_finsetSum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]; congr 1
  refine eval_partialFracSum_qInt ω hlam σ σ.descentCount n fun _ ↦ ?_
  have hdes : σ.descentCount ≤ Fintype.card P := by
    rw [Equiv.Perm.descentCount_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

/-- Constant term of `qOrderEhrPoly` is $1$ whenever $\lambda > 0$. -/
@[simp, grind =] theorem qOrderEhrPoly_eval_zero (P : Type*) [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    (qOrderEhrPoly P lam).eval 0 = 1 := by
  simpa [ratFuncQInt_def] using qOrderEhrPoly_eval_ratFuncQInt P hlam 0

private lemma sum_permWeightTail {P : Type*} [Fintype P] {d : ℕ} (ω : P ≃ Fin d) (lam : P → ℕ)
    (σ : Equiv.Perm (Fin d)) :
    (∑ j : Fin (d + 1), permWeightTail ω lam σ (j : ℕ)) =
      ∑ p : P, lam p + weightedComaj ω lam σ + weightedCoasc ω lam σ := by
  rw [Fin.sum_univ_castSucc, Fin.val_last, permWeightTail_self, add_zero]
  simp only [Fin.val_castSucc, permWeightTail_def, Finset.sum_filter]; rw [Finset.sum_comm]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, if (j : ℕ) ≤ (i : ℕ) then lam (ω.symm (σ i)) else 0) =
      ∑ i : Fin d, ((i : ℕ) + 1) * lam (ω.symm (σ i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have himg : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) ≤ (i : ℕ)).image Fin.val =
        Finset.range ((i : ℕ) + 1) := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ Nat.lt_succ_of_le hj,
        fun hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le hm i.isLt⟩, Nat.lt_succ_iff.mp hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  rw [hsum]; simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have heq : ∑ i : Fin d, lam (ω.symm (σ i)) = ∑ p : P, lam p :=
    Fintype.sum_equiv (σ.trans ω.symm) _ _ fun _ ↦ rfl
  rw [heq, add_comm (∑ p : P, lam p), ← weightedComaj_add_weightedCoasc ω lam σ]; abel

/-- Explicit Jordan–Hölder partial-fraction formula for `openQOrderEhrPoly` when $P$ is
nonempty. -/
theorem openQOrderEhrPoly_eq_sum_jordanHolder (P : Type*) [PartialOrder P] [Fintype P]
    [Nonempty P] (lam : P → ℕ) :
    openQOrderEhrPoly P lam =
      let d := Fintype.card P
      let ω := Order.naturalLabeling P
      ∑ σ ∈ Order.jordanHolderSet P ω,
        Polynomial.C (ratFuncQ ^ (∑ p : P, lam p + weightedCoasc ω lam σ)) *
          ∑ k : Fin (d + 1),
            Polynomial.C
                (partialFracCoeff (fun j : Fin (d + 1) ↦ permWeightTail ω lam σ (j : ℕ)) k *
                  ratFuncQ ^ (-(((2 + σ.ascentCount : ℕ) : ℤ) *
                    (permWeightTail ω lam σ (k : ℕ) : ℤ)))) *
              (1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X) ^
                permWeightTail ω lam σ (k : ℕ) := by
  let d := Fintype.card P; let ω := Order.naturalLabeling P
  rw [openQOrderEhrPoly_def, qOrderEhrPoly_def]; dsimp only
  rw [Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.map_sum, Polynomial.sum_comp, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : ((1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X).map invQ.toRingHom).comp
      (-Polynomial.C ratFuncQ * Polynomial.X) = 1 + (Polynomial.C ratFuncQ - 1) * Polynomial.X := by
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, Polynomial.add_comp, Polynomial.one_comp,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    change 1 + (Polynomial.C (invQ ratFuncQ) - 1) * (-Polynomial.C ratFuncQ * Polynomial.X) = _
    simp only [invQ_ratFuncQ, sub_mul, one_mul, mul_neg, neg_mul,
      ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ratFuncQ_ne_zero, Polynomial.C_1]; ring
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.map_pow, Polynomial.pow_comp, hlin]
  simp_rw [← mul_assoc, ← Polynomial.C_mul]; congr 2
  let a : Fin (d + 1) → ℕ := fun j ↦ permWeightTail ω lam σ (j : ℕ)
  have hinv_w : invQ.toRingHom (ratFuncQ ^ weightedComaj ω lam σ) =
      ratFuncQ ^ (-(weightedComaj ω lam σ : ℤ)) := by
    change invQ (ratFuncQ ^ weightedComaj ω lam σ) = _
    rw [← zpow_natCast, invQ_zpow]
  have hinv_c : invQ.toRingHom (partialFracCoeff a k *
      ratFuncQ ^ (-((σ.descentCount : ℤ) * (a k : ℤ)))) =
      (-1 : RatFunc ℚ) ^ d * ratFuncQ ^ (∑ j : Fin (d + 1), ((a j : ℤ) - (a k : ℤ))) *
        partialFracCoeff a k * ratFuncQ ^ ((σ.descentCount : ℤ) * (a k : ℤ)) := by
    rw [map_mul]; change invQ (partialFracCoeff a k) * invQ _ = _
    rw [invQ_partialFracCoeff, invQ_zpow, neg_neg]
  have hsign : (-1 : RatFunc ℚ) ^ d * (-1 : RatFunc ℚ) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hd_pos : 0 < d := Fintype.card_pos
  have hasc : σ.descentCount + σ.ascentCount = d - 1 := Equiv.Perm.descentCount_add_ascentCount σ
  have hexp_sum : (∑ j : Fin (d + 1), ((a j : ℤ) - (a k : ℤ))) =
      ((∑ p : P, lam p + weightedComaj ω lam σ + weightedCoasc ω lam σ : ℕ) : ℤ) -
        ((d + 1 : ℕ) : ℤ) * (a k : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Nat.cast_sum, sum_permWeightTail]
  have hexp_eq : -(weightedComaj ω lam σ : ℤ) +
      (((∑ p : P, lam p + weightedComaj ω lam σ + weightedCoasc ω lam σ : ℕ) : ℤ) -
        ((d + 1 : ℕ) : ℤ) * (a k : ℤ)) + (σ.descentCount : ℤ) * (a k : ℤ) =
      ((∑ p : P, lam p + weightedCoasc ω lam σ : ℕ) : ℤ) +
        -(((2 + σ.ascentCount : ℕ) : ℤ) * (a k : ℤ)) := by
    push_cast; have hdas : (σ.descentCount : ℤ) + (σ.ascentCount : ℤ) = (d : ℤ) - 1 := by omega
    linear_combination (a k : ℤ) * hdas
  rw [hinv_w, hinv_c]
  calc (-1 : RatFunc ℚ) ^ d * ratFuncQ ^ (-(weightedComaj ω lam σ : ℤ)) *
        ((-1 : RatFunc ℚ) ^ d * ratFuncQ ^ (∑ j : Fin (d + 1), ((a j : ℤ) - (a k : ℤ))) *
          partialFracCoeff a k * ratFuncQ ^ ((σ.descentCount : ℤ) * (a k : ℤ)))
        = ((-1 : RatFunc ℚ) ^ d * (-1 : RatFunc ℚ) ^ d) * partialFracCoeff a k *
            (ratFuncQ ^ (-(weightedComaj ω lam σ : ℤ)) *
              ratFuncQ ^ (∑ j : Fin (d + 1), ((a j : ℤ) - (a k : ℤ))) *
              ratFuncQ ^ ((σ.descentCount : ℤ) * (a k : ℤ))) := by ring
    _ = ratFuncQ ^ (∑ p : P, lam p + weightedCoasc ω lam σ) *
          (partialFracCoeff a k * ratFuncQ ^ (-(((2 + σ.ascentCount : ℕ) : ℤ) * (a k : ℤ)))) := by
          rw [hsign, one_mul, ← zpow_add₀ ratFuncQ_ne_zero, ← zpow_add₀ ratFuncQ_ne_zero,
            hexp_sum, hexp_eq, zpow_add₀ ratFuncQ_ne_zero, zpow_natCast]; ring

/-- Evaluation of `openQOrderEhrPoly` at $[n]_q$ reproduces `openQOrderEhrCount P lam ratFuncQ n`
for every $n \ge 1$ whenever $\lambda > 0$. (Note: for nonempty $P$ at $n = 0$,
`openQOrderEhrPoly.eval 0 = (-1)^{|P|} \ne 0 = openQOrderEhrCount P lam q 0`.) -/
theorem openQOrderEhrPoly_eval_ratFuncQInt (P : Type*) [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) {n : ℕ} (hn : 1 ≤ n) :
    (openQOrderEhrPoly P lam).eval (ratFuncQInt n) = openQOrderEhrCount P lam ratFuncQ n := by
  rcases isEmpty_or_nonempty P with hEmpty | hNonempty
  · rw [openQOrderEhrPoly_isEmpty, Polynomial.eval_one, openQOrderEhrCount_isEmpty]
  · let ω := Order.naturalLabeling P
    rw [openQOrderEhrPoly_eq_sum_jordanHolder P lam, openQOrderEhrCount_eq_sum_jordanHolder
      (Order.isNaturalLabeling_naturalLabeling P) lam ratFuncQ n]; dsimp only
    rw [Polynomial.eval_finsetSum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]; congr 1
    refine eval_partialFracSum_qInt ω hlam σ (2 + σ.ascentCount) n fun _ ↦ ?_
    have hasc := Equiv.Perm.ascentCount_le_pred σ
    have hd_pos : 0 < Fintype.card P := Fintype.card_pos
    omega

/-- Constant term of `openQOrderEhrPoly` is $(-1)^{|P|}$ whenever $\lambda > 0$. -/
@[simp, grind =] theorem openQOrderEhrPoly_eval_zero (P : Type*) [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    (openQOrderEhrPoly P lam).eval 0 = (-1 : RatFunc ℚ) ^ Fintype.card P := by
  rw [openQOrderEhrPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero]
  have h0' : ((qOrderEhrPoly P lam).map invQ.toRingHom).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, qOrderEhrPoly_eval_zero P hlam, map_one]
  rw [h0', mul_one]

/-- Existence and uniqueness of the closed $q$-Ehrhart polynomial
$\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, x) \in \mathbb{Q}(q)[x]$ (`eq:chapotonqehr`).
-/
theorem existsUnique_qOrderEhrPoly (P : Type*) [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    ∃! f : Polynomial (RatFunc ℚ),
      ∀ n : ℕ, 0 < n → f.eval (ratFuncQInt n) = qOrderEhrCount P lam ratFuncQ n :=
  ⟨qOrderEhrPoly P lam, fun n _ ↦ qOrderEhrPoly_eval_ratFuncQInt P hlam n, fun _ hf ↦
    eq_of_eval_ratFuncQInt_eq fun n hn ↦
      (hf n hn).trans (qOrderEhrPoly_eval_ratFuncQInt P hlam n).symm⟩

/-- Existence and uniqueness of the closed $q$-Ehrhart polynomial from evaluations at $[n]_q$ for
all $n \in \mathbb{N}$. -/
theorem existsUnique_qOrderEhrPoly_nat (P : Type*) [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    ∃! f : Polynomial (RatFunc ℚ),
      ∀ n : ℕ, f.eval (ratFuncQInt n) = qOrderEhrCount P lam ratFuncQ n :=
  ⟨qOrderEhrPoly P lam, qOrderEhrPoly_eval_ratFuncQInt P hlam, fun _ hf ↦
    eq_of_eval_ratFuncQInt_eq_nat fun n ↦
      (hf n).trans (qOrderEhrPoly_eval_ratFuncQInt P hlam n).symm⟩

/-- Existence and uniqueness of the open $q$-Ehrhart polynomial
$\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q, x) \in \mathbb{Q}(q)[x]$ from
evaluations at $[n]_q$ for all $n \ge 1$. -/
theorem existsUnique_openQOrderEhrPoly (P : Type*) [PartialOrder P] [Fintype P]
    {lam : P → ℕ} (hlam : ∀ p : P, 0 < lam p) :
    ∃! f : Polynomial (RatFunc ℚ),
      ∀ n : ℕ, 0 < n → f.eval (ratFuncQInt n) = openQOrderEhrCount P lam ratFuncQ n :=
  ⟨openQOrderEhrPoly P lam, fun _ hn ↦ openQOrderEhrPoly_eval_ratFuncQInt P hlam hn, fun _ hf ↦
    eq_of_eval_ratFuncQInt_eq fun n hn ↦
      (hf n hn).trans (openQOrderEhrPoly_eval_ratFuncQInt P hlam hn).symm⟩

end QEhrhartPolynomials

section ChapotonReciprocity

/-- Polynomial Chapoton reciprocity (`eq:qehrrec`, polynomial form):
$(-1)^{|P|} \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, -q^{-1} x) =
\mathrm{invQ}(\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda)(q, x)$. -/
theorem qOrderEhrPoly_reciprocity_poly (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ) :
    Polynomial.C ((-1 : RatFunc ℚ) ^ Fintype.card P) *
        (qOrderEhrPoly P lam).comp (-Polynomial.C ratFuncQ⁻¹ * Polynomial.X) =
      (openQOrderEhrPoly P lam).map invQ.toRingHom := by
  rw [openQOrderEhrPoly_def, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp,
    Polynomial.map_map, invQ_comp_invQ, Polynomial.map_id]
  simp only [map_pow, map_neg, map_one, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C,
    Polynomial.map_X]
  change _ = _ * (qOrderEhrPoly P lam).comp (-Polynomial.C (invQ ratFuncQ) * Polynomial.X)
  rw [invQ_ratFuncQ]

/-- Inverse polynomial Chapoton reciprocity (`eq:qehrrec`, swapped open-to-closed form):
$(-1)^{|P|} \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q, -q^{-1} x) =
\mathrm{invQ}(\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda)(q, x)$. -/
theorem openQOrderEhrPoly_reciprocity_poly (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) :
    Polynomial.C ((-1 : RatFunc ℚ) ^ Fintype.card P) *
        (openQOrderEhrPoly P lam).comp (-Polynomial.C ratFuncQ⁻¹ * Polynomial.X) =
      (qOrderEhrPoly P lam).map invQ.toRingHom := by
  have hcomp :
      (-Polynomial.C ratFuncQ * Polynomial.X).comp (-Polynomial.C ratFuncQ⁻¹ * Polynomial.X) =
        Polynomial.X := by
    rw [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, neg_mul_neg, ← Polynomial.C_mul, mul_inv_cancel₀ ratFuncQ_ne_zero,
      Polynomial.C_1, one_mul]
  rw [openQOrderEhrPoly_def, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
    ← mul_assoc, ← Polynomial.C_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    Polynomial.C_1, one_mul, hcomp, Polynomial.comp_X]

private lemma eval_comp_neg_invQ_mul_X_qInt (f : Polynomial (RatFunc ℚ)) (n : ℕ) :
    (f.comp (-Polynomial.C ratFuncQ⁻¹ * Polynomial.X)).eval (QAnalogue.qInt ratFuncQ⁻¹ n) =
      f.eval (QAnalogue.signedQInt (Units.mk0 ratFuncQ ratFuncQ_ne_zero) (-n)) := by
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_X, ← invQ_qInt n, neg_ratFuncQ_inv_mul_invQ_qInt n]

/-- Chapoton reciprocity at $q$-integers (`eq:qehrrec`, L318–320):
$(-1)^{|P|} \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, [-n]_q) =
\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q^{-1}, [n]_{q^{-1}})$. -/
theorem qOrderEhrPoly_reciprocity_eval (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ)
    (n : ℕ) :
    (-1 : RatFunc ℚ) ^ Fintype.card P *
        (qOrderEhrPoly P lam).eval
          (QAnalogue.signedQInt (Units.mk0 ratFuncQ ratFuncQ_ne_zero) (-n)) =
      ((openQOrderEhrPoly P lam).map invQ.toRingHom).eval (QAnalogue.qInt ratFuncQ⁻¹ n) := by
  have h := congrArg (Polynomial.eval (QAnalogue.qInt ratFuncQ⁻¹ n))
    (qOrderEhrPoly_reciprocity_poly P lam)
  rwa [Polynomial.eval_mul, Polynomial.eval_C, eval_comp_neg_invQ_mul_X_qInt] at h

/-- Swapped Chapoton reciprocity at $q$-integers (used for `thm:qchromrec`):
$(-1)^{|P|} \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q, [-n]_q) =
\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q^{-1}, [n]_{q^{-1}})$. -/
theorem openQOrderEhrPoly_reciprocity_eval (P : Type*) [PartialOrder P] [Fintype P] (lam : P → ℕ)
    (n : ℕ) :
    (-1 : RatFunc ℚ) ^ Fintype.card P *
        (openQOrderEhrPoly P lam).eval
          (QAnalogue.signedQInt (Units.mk0 ratFuncQ ratFuncQ_ne_zero) (-n)) =
      ((qOrderEhrPoly P lam).map invQ.toRingHom).eval (QAnalogue.qInt ratFuncQ⁻¹ n) := by
  have h := congrArg (Polynomial.eval (QAnalogue.qInt ratFuncQ⁻¹ n))
    (openQOrderEhrPoly_reciprocity_poly P lam)
  rwa [Polynomial.eval_mul, Polynomial.eval_C, eval_comp_neg_invQ_mul_X_qInt] at h

/-- $q$-inverted evaluation form of Chapoton reciprocity (`eq:almostdone`):
$(-1)^{|P|} \widetilde{\mathrm{ehr}}_{\mathcal{O}(P)^\circ}^\lambda(q^{-1}, [-n]_{q^{-1}}) =
\widetilde{\mathrm{ehr}}_{\mathcal{O}(P)}^\lambda(q, [n]_q)$. -/
theorem openQOrderEhrPoly_map_invQ_reciprocity_eval (P : Type*) [PartialOrder P] [Fintype P]
    (lam : P → ℕ) (n : ℕ) :
    (-1 : RatFunc ℚ) ^ Fintype.card P *
        ((openQOrderEhrPoly P lam).map invQ.toRingHom).eval
          (QAnalogue.signedQInt (Units.mk0 ratFuncQ⁻¹ (inv_ne_zero ratFuncQ_ne_zero)) (-n)) =
      (qOrderEhrPoly P lam).eval (ratFuncQInt n) := by
  have h := congrArg invQ (openQOrderEhrPoly_reciprocity_eval P lam n)
  rw [map_mul, map_pow, map_neg, map_one, invQ_eval, invQ_eval, Polynomial.map_map,
    invQ_comp_invQ, Polynomial.map_id] at h
  change _ * _ = (qOrderEhrPoly P lam).eval (invQ (QAnalogue.qInt ratFuncQ⁻¹ n)) at h
  have harg : invQ (QAnalogue.signedQInt (Units.mk0 ratFuncQ ratFuncQ_ne_zero) (-n)) =
      QAnalogue.signedQInt (Units.mk0 ratFuncQ⁻¹ (inv_ne_zero ratFuncQ_ne_zero)) (-n) := by
    change invQ.toRingHom _ = _; rw [QAnalogue.map_signedQInt]; congr 1; ext; exact invQ_ratFuncQ
  have hrhs : invQ (QAnalogue.qInt ratFuncQ⁻¹ n) = ratFuncQInt n := by
    rw [← invQ_qInt n, invQ_invQ]
  rwa [harg, hrhs] at h

end ChapotonReciprocity

end Papers.arxiv_2403_19573

