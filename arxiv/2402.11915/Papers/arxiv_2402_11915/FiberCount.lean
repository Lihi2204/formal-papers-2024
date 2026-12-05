module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.Defs

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_11915.Bertinian
import Papers.arxiv_2402_11915.FiberCountHensel
import Papers.arxiv_2402_11915.HypothesisH
import Papers.arxiv_2402_11915.IndecIrred
import Papers.arxiv_2402_11915.Lecerf
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Reducible-Fiber Bound for Bivariate Indecomposable Polynomials (`arXiv:2402.11915` §2)

This module proves an all-characteristic effective bound (`card_reducible_fibers_le`) on the
number of scalars $b \in \mathbb{K}$ for which $f(x, y) - b$ is reducible over an algebraically
closed field $\mathbb{K}$ when $f \in \mathbb{K}[x, y]$ is indecomposable of total degree $d$:
any finite set of such reducible fiber values has cardinality at most $3 d^4$.

## Main results

* `card_reducible_fibers_le`: over any algebraically closed field $\mathbb{K}$ (in arbitrary
  characteristic), an indecomposable bivariate polynomial $f \in \mathbb{K}[x, y]$ of total
  degree $d$ has at most $3 d^4$ reducible fibers $f - b$.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 3. Irreducibility of `f₁(X, Y) - q(u)` Over `K(u)` -/

/-- If `f₁ ∈ K[X, Y]` is indecomposable over algebraically closed `K` and `q = evalZeroY f₁` has
degree `d ≥ 1`, then `f₁(X, Y) - q(u)` is irreducible over `RatFunc K`. -/
private lemma irreducible_sub_evalZeroY_ratFunc {K : Type*} [Field K] [IsAlgClosed K]
    {f₁ : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d) (hdeg : f₁.totalDegree = d)
    (hind : IsIndecomposable f₁) (hq_deg : (evalZeroY f₁).natDegree = d) :
    Irreducible (MvPolynomial.map (algebraMap K (RatFunc K)) f₁ -
      MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) (evalZeroY f₁))) := by
  classical
  let q : Polynomial K := evalZeroY f₁
  let E := AlgebraicClosure (RatFunc K)
  let t : E := algebraMap (RatFunc K) E RatFunc.X
  -- Find a root `u_bar ∈ E` of `q(Y) - t = 0`!
  let qt : Polynomial E := q.map (toRatFuncAlgClosure K) - Polynomial.C t
  have hqt_deg : qt.natDegree = d := by
    dsimp [qt]
    rw [Polynomial.natDegree_sub_C,
      Polynomial.natDegree_map_eq_of_injective (toRatFuncAlgClosure K).injective, hq_deg]
  have hqt_deg_ne0 : qt.degree ≠ 0 := by
    have hne : qt ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hqt_deg; omega
    rw [Polynomial.degree_eq_natDegree hne, hqt_deg]; exact_mod_cast (by omega : d ≠ 0)
  obtain ⟨u_bar, hu_bar⟩ := IsAlgClosed.exists_root qt hqt_deg_ne0
  have hq_u : (q.map (toRatFuncAlgClosure K)).eval u_bar = t :=
    sub_eq_zero.mp (by simpa [qt, Polynomial.IsRoot] using hu_bar)
  -- `u_bar` is transcendental over `K` (otherwise `t = q(u_bar)` would be algebraic over `K`).
  let embPoly : Polynomial K →+* E := Polynomial.eval₂RingHom (toRatFuncAlgClosure K) u_bar
  have hemb_inj : Function.Injective embPoly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    let _ : Algebra K E := (toRatFuncAlgClosure K).toAlgebra
    have hu_alg : IsAlgebraic K u_bar := ⟨p, hp_ne, by rw [Polynomial.aeval_def]; exact hp⟩
    have hu_int : IsIntegral K u_bar := hu_alg.isIntegral
    have ht_int : IsIntegral K t := by
      have h1 : t = Polynomial.aeval u_bar q := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hq_u.symm
      rw [h1, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact IsIntegral.sum _ fun i _ ↦ isIntegral_algebraMap.mul (hu_int.pow i)
    obtain ⟨r, hr_ne, hr_root⟩ := ht_int.isAlgebraic
    have hr0 : algebraMap (Polynomial K) (RatFunc K) r = 0 := by
      apply (algebraMap (RatFunc K) E).injective
      rw [map_zero]
      have hr_aev : ∀ s : Polynomial K,
          algebraMap (Polynomial K) (RatFunc K) s = Polynomial.aeval RatFunc.X s := fun s ↦ by
        induction s using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          rfl
      have heq : Polynomial.aeval t r =
          algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) r) := by
        rw [hr_aev r, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
          Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow]; rfl
      rw [← heq, hr_root]
    exact hr_ne (RatFunc.algebraMap_injective K (hr0.trans (map_zero _).symm))
  let ψ : RatFunc K →+* E :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (S := RatFunc K) (g := embPoly)
      fun y ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero y.2
        (hemb_inj (h0.trans (map_zero _).symm))
  have hψ_comp : ψ.comp (algebraMap K (RatFunc K)) = toRatFuncAlgClosure K := by
    ext c
    change ψ (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c)) = toRatFuncAlgClosure K c
    rw [IsLocalization.lift_eq]; simp [embPoly]
  have hψ_q : ψ (algebraMap (Polynomial K) (RatFunc K) q) = t := by
    rw [IsLocalization.lift_eq]
    change Polynomial.eval₂ (toRatFuncAlgClosure K) u_bar q = t
    rw [Polynomial.eval₂_eq_eval_map]; exact hq_u
  have hmap_eq : MvPolynomial.map ψ (MvPolynomial.map (algebraMap K (RatFunc K)) f₁ -
      MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) q)) = subTransc f₁ := by
    rw [map_sub, MvPolynomial.map_map, hψ_comp, MvPolynomial.map_C, hψ_q]; rfl
  have hirr_sub : Irreducible (subTransc f₁) := (lem_indec2irred_algClosed (hdeg.symm ▸ hd)).mp hind
  -- Pull back irreducibility along the injective field homomorphism `ψ : RatFunc K →+* E`!
  refine ⟨fun hu ↦ hirr_sub.not_isUnit (hmap_eq ▸ hu.map (MvPolynomial.map ψ)), fun a b hab ↦ ?_⟩
  have hmap_ab : subTransc f₁ = MvPolynomial.map ψ a * MvPolynomial.map ψ b := by
    rw [← hmap_eq, hab, map_mul]
  have hdeg_map : ∀ p : MvPolynomial (Fin 2) (RatFunc K),
      (MvPolynomial.map ψ p).totalDegree = p.totalDegree := fun p ↦ by
    have hsupp : (MvPolynomial.map ψ p).support = p.support := by
      ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    unfold MvPolynomial.totalDegree; rw [hsupp]
  rcases hirr_sub.isUnit_or_isUnit hmap_ab with hu | hu
  · obtain ⟨hne, h0⟩ := isUnit_mvPolynomial_iff.mp hu
    exact Or.inl (isUnit_mvPolynomial_iff.mpr
      ⟨fun ha0 ↦ hne (by rw [ha0, map_zero]), hdeg_map a ▸ h0⟩)
  · obtain ⟨hne, h0⟩ := isUnit_mvPolynomial_iff.mp hu
    exact Or.inr (isUnit_mvPolynomial_iff.mpr
      ⟨fun hb0 ↦ hne (by rw [hb0, map_zero]), hdeg_map b ▸ h0⟩)

/-! ### 4. Main All-Characteristic Reducible-Fiber Bound (`card_reducible_fibers_le`) -/

/-- Evaluation formula for the `(m, (j, k))` entry of the scaled Hensel power-series matrix along
any `(φ : K →+* E, u₀ : E)` with `(q'.map φ).eval u₀ ≠ 0`. -/
private lemma eval_fiberMatrixEntry {K E : Type*} [Field K] [Field E]
    (f₁ : MvPolynomial (Fin 2) K) (d : ℕ) (φ : K →+* E) (u₀ : E)
    (hq'E : (((evalZeroY f₁).derivative).map φ).eval u₀ ≠ 0) (m j k : ℕ) :
    ((if j ≤ m then
        (evalZeroY f₁).derivative ^ (2 * j) *
          ∑ a ∈ tupleSumSet k (m - j), ∏ t : Fin k, henselScaled f₁ d (a t)
      else 0).map φ).eval u₀ =
      (((evalZeroY f₁).derivative).map φ).eval u₀ ^ (2 * m) *
        PowerSeries.coeff m (PowerSeries.X ^ j * (henselSpecSeries f₁ d φ u₀) ^ k) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_pow_powerSeries, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_pow,
      Polynomial.eval_pow, Polynomial.map_sum,
      show (∑ a ∈ tupleSumSet k (m - j),
          (∏ t : Fin k, henselScaled f₁ d (a t)).map φ).eval u₀ =
        ∑ a ∈ tupleSumSet k (m - j),
          ((∏ t : Fin k, henselScaled f₁ d (a t)).map φ).eval u₀ from
        map_sum (Polynomial.evalRingHom u₀) _ _,
      show 2 * m = 2 * j + 2 * (m - j) by omega,
      pow_add, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    have hpow_a : ((((evalZeroY f₁).derivative).map φ).eval u₀) ^ (2 * (m - j)) =
        ∏ t : Fin k, ((((evalZeroY f₁).derivative).map φ).eval u₀) ^ (2 * a t) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_eq_of_mem_tupleSumSet ha]
    rw [hpow_a, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦
      (coeff_henselSpecSeries_mul_pow f₁ d φ u₀ hq'E (a t)).symm
  · simp

/-- **Effective Reducible-Fiber Bound** (all characteristics): over any algebraically closed field
$\mathbb{K}$ (of arbitrary characteristic), if $f \in \mathbb{K}[x, y]$ is indecomposable of total
degree $d$, then any finite set $S \subseteq \mathbb{K}$ of scalars $b$ for which $f(x, y) - b$ is
reducible satisfies $|S| \le 3 d^4$. -/
theorem card_reducible_fibers_le {K : Type*} [Field K] [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hdeg : f.totalDegree = d)
    (hind : IsIndecomposable f) (S : Finset K)
    (hS : ∀ b ∈ S, ¬ Irreducible (f - MvPolynomial.C b)) :
    S.card ≤ 3 * d ^ 4 := by
  classical
  have hd1 : 1 ≤ d := hdeg ▸ hind.1
  by_cases hd_eq1 : d = 1
  · -- Degree `1`: every `f - C b` has total degree `1`, hence is irreducible, so `S = ∅`.
    have hS_empty : S = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb
      apply hS b hb
      have hdeg_b : (f - MvPolynomial.C b).totalDegree = 1 := by
        rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
        · omega
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega
      refine ⟨fun hu ↦ by have := (isUnit_mvPolynomial_iff.mp hu).2; omega, fun p q hpq ↦ ?_⟩
      have hne : f - MvPolynomial.C b ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_b
      have hp_ne : p ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, zero_mul])
      have hq_ne : q ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, mul_zero])
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hp_ne hq_ne
      rw [← hpq, hdeg_b] at hsum
      rcases Nat.eq_zero_or_pos p.totalDegree with hp0 | hppos
      · exact Or.inl (isUnit_mvPolynomial_iff.mpr ⟨hp_ne, hp0⟩)
      · exact Or.inr (isUnit_mvPolynomial_iff.mpr ⟨hq_ne, by omega⟩)
    rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _
  have hd2 : 2 ≤ d := by omega
  -- Step 1: Normalize `f` to `f₁` monic in `Y` of degree `d` with `q' = (evalZeroY f₁)' ≠ 0`.
  obtain ⟨f₁, S₁, hS₁_card, hf₁_deg, hf₁_ind, hf₁_mon, hf₁_degy, hq'_ne, hS₁⟩ :=
    normalize_biv_indecomposable hd2 hdeg hind S hS
  rw [← hS₁_card]
  let q : Polynomial K := evalZeroY f₁
  let q' : Polynomial K := q.derivative
  have hq_mon : q.Monic := hf₁_mon.map _
  have hq_deg : q.natDegree = d := by
    rw [show q = (finLastEquiv K 1 f₁).map (MvPolynomial.eval 0) from rfl,
      hf₁_mon.natDegree_map, natDegree_finLastEquiv, hf₁_degy]
  have hq'_deg : q'.natDegree ≤ d - 1 := (Polynomial.natDegree_derivative_le q).trans (by omega)
  -- Step 2: Build the `(M + 1) × N` matrix `A(u)` over `Polynomial K`.
  let M : ℕ := d * (d - 1)
  let monSet : Finset (ℕ × ℕ) :=
    (Finset.range d ×ˢ Finset.range d).filter fun p ↦ p.1 + p.2 < d
  let N : ℕ := monSet.card
  let eMon : Fin N ≃ monSet := (Fintype.equivFinOfCardEq (Fintype.card_coe monSet)).symm
  have hN_le : N ≤ d ^ 2 := by
    calc N = monSet.card := rfl
      _ ≤ (Finset.range d ×ˢ Finset.range d).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = d ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
  let A : Fin (M + 1) → Fin N → Polynomial K := fun m idx ↦
    if (eMon idx).1.1 ≤ m.1 then
      q' ^ (2 * (eMon idx).1.1) *
        ∑ a ∈ tupleSumSet (eMon idx).1.2 (m.1 - (eMon idx).1.1),
          ∏ t : Fin (eMon idx).1.2, henselScaled f₁ d (a t)
    else 0
  -- Degree bound for every entry of `A`: `natDegree (A m idx) ≤ 2 * d ^ 3`.
  have hA_deg : ∀ (m : Fin (M + 1)) (idx : Fin N), (A m idx).natDegree ≤ 2 * d ^ 3 := by
    intro m idx
    dsimp [A]
    split_ifs with hle
    · have hjk : (eMon idx).1.1 + (eMon idx).1.2 < d := (Finset.mem_filter.mp (eMon idx).2).2
      refine Polynomial.natDegree_mul_le.trans ?_
      have hdeg1 : (q' ^ (2 * (eMon idx).1.1)).natDegree ≤ (2 * (eMon idx).1.1) * (d - 1) :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq'_deg)
      have hdeg2 : (∑ a ∈ tupleSumSet (eMon idx).1.2 (m.1 - (eMon idx).1.1),
          ∏ t : Fin (eMon idx).1.2, henselScaled f₁ d (a t)).natDegree ≤
          2 * (m.1 - (eMon idx).1.1) * d + (eMon idx).1.2 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun a ha ↦ (Polynomial.natDegree_prod_le _ _).trans ?_⟩
        calc ∑ t : Fin (eMon idx).1.2, (henselScaled f₁ d (a t)).natDegree
            ≤ ∑ t : Fin (eMon idx).1.2, (2 * a t * d + 1) :=
              Finset.sum_le_sum fun t _ ↦ natDegree_henselScaled_le hd2 hf₁_deg (a t)
          _ = 2 * (∑ t : Fin (eMon idx).1.2, a t) * d + (eMon idx).1.2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
          _ = 2 * (m.1 - (eMon idx).1.1) * d + (eMon idx).1.2 := by
              rw [sum_eq_of_mem_tupleSumSet ha]
      have hm_le : m.1 ≤ M := Nat.lt_succ_iff.mp m.2
      have htot : 2 * (eMon idx).1.1 * (d - 1) +
          (2 * (m.1 - (eMon idx).1.1) * d + (eMon idx).1.2) ≤ 2 * d ^ 3 := by
        zify [hle, show 1 ≤ d by omega]
        have hM' : (M : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by dsimp [M]; zify [show 1 ≤ d by omega]
        nlinarith [show (m.1 : ℤ) ≤ (M : ℤ) from by exact_mod_cast hm_le,
          show ((eMon idx).1.1 : ℤ) + ((eMon idx).1.2 : ℤ) + 1 ≤ (d : ℤ) from by omega,
          show (2 : ℤ) ≤ (d : ℤ) from by exact_mod_cast hd2]
      exact (Nat.add_le_add hdeg1 hdeg2).trans htot
    · simp
  -- Step 3: Generic kernel of `A` over `RatFunc K` is `{0}`!
  let KF := RatFunc K
  let ι : Polynomial K →+* KF := algebraMap (Polynomial K) KF
  have hker0 : Module.finrank KF (LinearMap.ker (matrixMulVecLin ι A)) ≤ 0 := by
    rw [Nat.le_zero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv_ne
    let pF : MvPolynomial (Fin 2) KF :=
      ∑ idx : Fin N, MvPolynomial.C (v idx) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.1 *
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.2
    have hpF_ne : pF ≠ 0 := by
      obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hv_ne
      intro h0
      let mon₀ : Fin 2 →₀ ℕ :=
        Finsupp.single 0 (eMon idx₀).1.1 + Finsupp.single 1 (eMon idx₀).1.2
      have hc := congr_arg (fun r : MvPolynomial (Fin 2) KF ↦ r.coeff mon₀) h0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hc
      have hterm : ∀ idx : Fin N,
          (MvPolynomial.C (v idx) *
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.1 *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.2).coeff mon₀ =
          if idx = idx₀ then v idx else 0 := fun idx ↦ by
        have hm : MvPolynomial.C (v idx) *
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.1 *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.2 =
            MvPolynomial.monomial
              (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
                Finsupp.single 1 (eMon idx).1.2) (v idx) := by
          rw [MvPolynomial.monomial_eq,
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index, mul_assoc]
        rw [hm, MvPolynomial.coeff_monomial]
        have hiff : (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
            Finsupp.single 1 (eMon idx).1.2 = mon₀) ↔ idx = idx₀ := by
          constructor
          · intro h
            have h0' := congr_arg (fun s : Fin 2 →₀ ℕ ↦ s 0) h
            have h1' := congr_arg (fun s : Fin 2 →₀ ℕ ↦ s 1) h
            simp only [mon₀, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
              ↓reduceIte, zero_ne_one, add_zero, one_ne_zero, zero_add] at h0' h1'
            exact eMon.injective (Subtype.ext (Prod.ext h0' h1'))
          · rintro rfl; rfl
        by_cases h : idx = idx₀
        · subst h; simp [mon₀]
        · have hne : Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
              Finsupp.single 1 (eMon idx).1.2 ≠ mon₀ := fun heq ↦ h (hiff.mp heq)
          simp [h, hne]
      rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx, Finset.sum_ite_eq'] at hc
      simp only [Finset.mem_univ, ↓reduceIte] at hc
      exact hidx₀ hc
    have hpF_deg : pF.totalDegree ≤ d - 1 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun idx _ ↦ ?_)
      have hlt : (eMon idx).1.1 + (eMon idx).1.2 < d := (Finset.mem_filter.mp (eMon idx).2).2
      have h1 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KF) ^
          (eMon idx).1.1).totalDegree ≤ (eMon idx).1.1 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
      have h2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) KF) ^
          (eMon idx).1.2).totalDegree ≤ (eMon idx).1.2 :=
        (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
      have hmul1 := MvPolynomial.totalDegree_mul
        (MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.1)
        ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.2)
      have hmul0 := MvPolynomial.totalDegree_mul (MvPolynomial.C (v idx))
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.1)
      rw [MvPolynomial.totalDegree_C, zero_add] at hmul0
      omega
    let φK : K →+* KF := algebraMap K KF
    have hmap_eval_rat : ∀ P : Polynomial K, (P.map φK).eval (RatFunc.X : KF) = ι P := fun P ↦ by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      conv_rhs => rw [P.as_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]; rfl
    have hq'KF : (q'.map φK).eval (RatFunc.X : KF) ≠ 0 := by
      rw [hmap_eval_rat]
      exact (map_ne_zero_iff ι (RatFunc.algebraMap_injective K)).mpr hq'_ne
    let μKF : PowerSeries KF := henselSpecSeries f₁ d φK RatFunc.X
    -- `(bivToPS pF).eval μKF` has zero coefficients for all `m ≤ M`.
    have heval_pF_zero : ∀ m : ℕ, m ≤ M → PowerSeries.coeff m ((bivToPS pF).eval μKF) = 0 := by
      intro m hm
      have hsum_ps : bivToPS pF = ∑ idx : Fin N,
          Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
            Polynomial.X ^ (eMon idx).1.2 := by
        dsimp [pF]
        rw [bivToPS_eq_map, bivToPolyXY_sum, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        change bivToPS (MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.1 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) KF) ^ (eMon idx).1.2) = _
        rw [bivToPS_eq_finLast, map_mul, map_mul, map_pow, map_pow, Polynomial.map_mul,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
          show (1 : Fin 2) = Fin.last 1 from rfl, finLastEquiv_X_last, Polynomial.map_X,
          show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, finLastEquiv_X_castSucc,
          Polynomial.map_C]
        have hC : finLastEquiv KF 1 (MvPolynomial.C (v idx)) =
            Polynomial.C (MvPolynomial.C (v idx)) := by
          have hcomm := AlgEquiv.commutes (finLastEquiv KF 1) (v idx)
          rw [IsScalarTower.algebraMap_apply KF (MvPolynomial (Fin 1) KF)
            (Polynomial (MvPolynomial (Fin 1) KF))] at hcomm
          simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
        rw [hC, Polynomial.map_C]; simp [Polynomial.C_mul]
      apply mul_left_cancel₀ (pow_ne_zero (2 * m) hq'KF)
      have hev_pF : (bivToPS pF).eval μKF = ∑ idx : Fin N,
          (Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
            Polynomial.X ^ (eMon idx).1.2).eval μKF := by
        rw [hsum_ps]
        exact map_sum (Polynomial.evalRingHom μKF) _ _
      rw [mul_zero, hev_pF, map_sum (PowerSeries.coeff m), Finset.mul_sum]
      have hrow0 : ∑ idx : Fin N, ι (A ⟨m, Nat.lt_succ_of_le hm⟩ idx) * v idx = 0 :=
        congr_fun hv ⟨m, Nat.lt_succ_of_le hm⟩
      rw [← hrow0]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_assoc, PowerSeries.coeff_C_mul, ← hmap_eval_rat]
      have hev := eval_fiberMatrixEntry f₁ d φK RatFunc.X hq'KF m (eMon idx).1.1 (eMon idx).1.2
      change _ = ((A ⟨m, Nat.lt_succ_of_le hm⟩ idx).map φK).eval RatFunc.X * v idx
      rw [hev]
      ring
    -- Yet `f_u = f₁ - q(u)` is irreducible of degree `d` over `KF`, so `Res_Y(f_u, pF) ≠ 0`
    -- with `X`-degree `≤ M`, yet divisible by `(bivToPS pF).eval μKF` — contradiction!
    let f_u : MvPolynomial (Fin 2) KF := MvPolynomial.map φK f₁ - MvPolynomial.C (ι q)
    have hfu_irr : Irreducible f_u :=
      irreducible_sub_evalZeroY_ratFunc (by omega) hf₁_deg hf₁_ind hq_deg
    have hfu_deg : f_u.totalDegree = d := by
      have hmap_deg : (MvPolynomial.map φK f₁).totalDegree = d := by
        have hsupp : (MvPolynomial.map φK f₁).support = f₁.support := by
          ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        rw [← hf₁_deg]; unfold MvPolynomial.totalDegree; rw [hsupp]
      dsimp [f_u]
      rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
      · exact hmap_deg
      · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega
    have hfin_fu : finLastEquiv KF 1 f_u =
        (finLastEquiv K 1 f₁).map (MvPolynomial.map φK) -
          Polynomial.C (MvPolynomial.C (ι q)) := by
      have hC_iq : finLastEquiv KF 1 (MvPolynomial.C (ι q)) =
          Polynomial.C (MvPolynomial.C (ι q)) := by
        have hcomm := AlgEquiv.commutes (finLastEquiv KF 1) (ι q)
        rw [IsScalarTower.algebraMap_apply KF (MvPolynomial (Fin 1) KF)
          (Polynomial (MvPolynomial (Fin 1) KF))] at hcomm
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      dsimp [f_u]; rw [map_sub, hC_iq]
      congr 1
      have hfin_all : ∀ g : MvPolynomial (Fin 2) K,
          finLastEquiv KF 1 (MvPolynomial.map φK g) =
            (finLastEquiv K 1 g).map (MvPolynomial.map φK) := fun g ↦ by
        induction g using MvPolynomial.induction_on with
        | C r =>
          have h1 : finLastEquiv K 1 (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
            have hcomm := AlgEquiv.commutes (finLastEquiv K 1) r
            rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
              (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
            simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
          have h2 : finLastEquiv KF 1 (MvPolynomial.C (φK r)) =
              Polynomial.C (MvPolynomial.C (φK r)) := by
            have hcomm := AlgEquiv.commutes (finLastEquiv KF 1) (φK r)
            rw [IsScalarTower.algebraMap_apply KF (MvPolynomial (Fin 1) KF)
              (Polynomial (MvPolynomial (Fin 1) KF))] at hcomm
            simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
          rw [MvPolynomial.map_C, h1, h2, Polynomial.map_C, MvPolynomial.map_C]
        | add a b ha hb => rw [map_add, map_add, map_add, Polynomial.map_add, ha, hb]
        | mul_X a j ha =>
          rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, Polynomial.map_mul, ha]
          congr 1
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · rw [finLastEquiv_X_last, finLastEquiv_X_last, Polynomial.map_X]
          · rw [finLastEquiv_X_castSucc, finLastEquiv_X_castSucc, Polynomial.map_C,
              MvPolynomial.map_X]
      exact hfin_all f₁
    have hfu_fin_mon : (finLastEquiv KF 1 f_u).Monic := by
      rw [hfin_fu]
      have hm1 : ((finLastEquiv K 1 f₁).map (MvPolynomial.map φK)).Monic := hf₁_mon.map _
      have hdeg1 : ((finLastEquiv K 1 f₁).map (MvPolynomial.map φK)).natDegree = d := by
        rw [hf₁_mon.natDegree_map, natDegree_finLastEquiv, hf₁_degy]
      exact hm1.sub_of_left (by
        rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hdeg1]
        exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast (by omega : 0 < d)))
    have hfu_mon : (bivToPolyXY f_u).Monic := hfu_fin_mon.map _
    have hfu_ydeg : (bivToPolyXY f_u).natDegree = d := by
      rw [bivToPolyXY_eq_map, hfu_fin_mon.natDegree_map, hfin_fu, Polynomial.natDegree_sub_C,
        hf₁_mon.natDegree_map, natDegree_finLastEquiv, hf₁_degy]
    let hXY := bivToPolyXY f_u
    let pXY := bivToPolyXY pF
    let ResPoly : Polynomial KF := hXY.resultant pXY d (d - 1)
    have hRes_deg : ResPoly.natDegree ≤ M :=
      natDegree_resultant_weighted_le
        (fun k hk ↦ (totalDegree_coeff_bivToPolyXY_le f_u k hk).trans hfu_deg.le)
        (fun k hk ↦ (totalDegree_coeff_bivToPolyXY_le pF k hk).trans hpF_deg)
    have hRes_ne : ResPoly ≠ 0 := by
      have hpXY_ne : pXY ≠ 0 :=
        fun h0 ↦ hpF_ne (bivToPolyXY_injective (h0.trans (by simp [bivToPolyXY_eq_map])))
      have hpXY_deg : pXY.natDegree ≤ d - 1 := by
        have hlc : pXY.coeff pXY.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpXY_ne
        have h1 := totalDegree_coeff_bivToPolyXY_le pF pXY.natDegree hlc
        omega
      have hres_eq : ResPoly = hXY.resultant pXY d pXY.natDegree := by
        dsimp [ResPoly]
        rw [show d - 1 = pXY.natDegree + (d - 1 - pXY.natDegree) by omega,
          Polynomial.resultant_add_right_deg hXY pXY d pXY.natDegree (d - 1 - pXY.natDegree) le_rfl,
          show hXY.coeff d = 1 from by rw [← hfu_ydeg]; exact hfu_mon.leadingCoeff,
          one_pow, one_mul]
      rw [hres_eq]
      intro hres0
      have hirr_XY : Irreducible hXY :=
        (MulEquiv.irreducible_iff bivRingEquiv.toMulEquiv).mpr hfu_irr
      have hirr_rat : Irreducible (hXY.map (algebraMap (Polynomial KF) (RatFunc KF))) :=
        (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
          hfu_mon.isPrimitive).mp hirr_XY
      have hres_rat : (hXY.map (algebraMap (Polynomial KF) (RatFunc KF))).resultant
          (pXY.map (algebraMap (Polynomial KF) (RatFunc KF))) = 0 := by
        have hd1' : (hXY.map (algebraMap (Polynomial KF) (RatFunc KF))).natDegree = d :=
          (hfu_mon.natDegree_map _).trans hfu_ydeg
        have hd2' : (pXY.map (algebraMap (Polynomial KF) (RatFunc KF))).natDegree = pXY.natDegree :=
          Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective KF) pXY
        change Polynomial.resultant _ _ _ _ = 0
        rw [hd1', hd2', Polynomial.resultant_map_map, hres0, map_zero]
      have hnot_cop : ¬ IsCoprime (hXY.map (algebraMap (Polynomial KF) (RatFunc KF)))
          (pXY.map (algebraMap (Polynomial KF) (RatFunc KF))) := by
        rw [← Polynomial.isUnit_resultant_iff_isCoprime (hfu_mon.map _), hres_rat]
        exact not_isUnit_zero
      have hp_rat_ne : pXY.map (algebraMap (Polynomial KF) (RatFunc KF)) ≠ 0 :=
        fun h0 ↦ hpXY_ne (Polynomial.map_injective _ (RatFunc.algebraMap_injective KF)
          (h0.trans (Polynomial.map_zero _).symm))
      let hRat := hXY.map (algebraMap (Polynomial KF) (RatFunc KF))
      let pRat := pXY.map (algebraMap (Polynomial KF) (RatFunc KF))
      let g := EuclideanDomain.gcd hRat pRat
      have hg_nu : ¬ IsUnit g := fun hu ↦ hnot_cop (by
        obtain ⟨u, hu_eq⟩ := hu
        refine ⟨(u⁻¹ : (Polynomial (RatFunc KF))ˣ) * EuclideanDomain.gcdA hRat pRat,
          (u⁻¹ : (Polynomial (RatFunc KF))ˣ) * EuclideanDomain.gcdB hRat pRat, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab hRat pRat
        calc (u⁻¹ : (Polynomial (RatFunc KF))ˣ) * EuclideanDomain.gcdA hRat pRat * hRat +
              (u⁻¹ : (Polynomial (RatFunc KF))ˣ) * EuclideanDomain.gcdB hRat pRat * pRat
            = (u⁻¹ : (Polynomial (RatFunc KF))ˣ) * (hRat * EuclideanDomain.gcdA hRat pRat +
                pRat * EuclideanDomain.gcdB hRat pRat) := by ring
          _ = (u⁻¹ : (Polynomial (RatFunc KF))ˣ) * (u : Polynomial (RatFunc KF)) := by
              rw [← hbez]; exact congrArg _ hu_eq.symm
          _ = 1 := Units.inv_mul u)
      obtain ⟨t', ht'⟩ := EuclideanDomain.gcd_dvd_left hRat pRat
      obtain ⟨u, hu⟩ := (hirr_rat.isUnit_or_isUnit ht').resolve_left hg_nu
      have hdvd_g : hRat ∣ g :=
        ⟨(u⁻¹ : (Polynomial (RatFunc KF))ˣ), by
          rw [ht', mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
      have hdvd_rat : hRat ∣ pRat :=
        hdvd_g.trans (EuclideanDomain.gcd_dvd_right hRat pRat)
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rat hp_rat_ne
      rw [(hfu_mon.natDegree_map _).trans hfu_ydeg,
        Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective KF) pXY] at hle
      omega
    -- Factor `(Polynomial.X - Polynomial.C μKF) ∣ bivToPS f_u` and deduce `ResPoly = 0`!
    have hfu_root : (bivToPS f_u).eval μKF = 0 := by
      have h1 := eval_henselSpecSeries_eq_zero hf₁_deg φK RatFunc.X hq'KF
      rwa [hmap_eval_rat] at h1
    obtain ⟨Q_ps, hQ_ps⟩ := Polynomial.dvd_iff_isRoot.mpr hfu_root
    have hQ_ps_deg : Q_ps.natDegree ≤ d - 1 := by
      have hmon_fu : (bivToPS f_u).Monic := hfu_mon.map _
      have hdeg_fu : (bivToPS f_u).natDegree = d := (hfu_mon.natDegree_map _).trans hfu_ydeg
      have hQ_ne : Q_ps ≠ 0 := fun h0 ↦ hmon_fu.ne_zero (by rw [hQ_ps, h0, mul_zero])
      have hmul := (Polynomial.monic_X_sub_C μKF).natDegree_mul' hQ_ne
      rw [← hQ_ps, hdeg_fu, Polynomial.natDegree_X_sub_C] at hmul; omega
    have hdeg_p : (bivToPS pF).natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_map_le.trans ?_
      by_cases h0 : bivToPolyXY pF = 0
      · simp [h0]
      · have := totalDegree_coeff_bivToPolyXY_le pF (bivToPolyXY pF).natDegree
          (Polynomial.leadingCoeff_ne_zero.mpr h0)
        omega
    have hRes_ps : (ResPoly : PowerSeries KF) =
        ((bivToPS pF).eval μKF) * Q_ps.resultant (bivToPS pF) (d - 1) (d - 1) := by
      change Polynomial.coeToPowerSeries.ringHom ResPoly = _
      have hRes_eq : Polynomial.coeToPowerSeries.ringHom ResPoly =
          ((Polynomial.X - Polynomial.C μKF) * Q_ps).resultant
            (bivToPS pF) (1 + (d - 1)) (d - 1) := by
        rw [show (1 + (d - 1) : ℕ) = d by omega, ← hQ_ps]
        exact (Polynomial.resultant_map_map _ _ _ _ _).symm
      rw [hRes_eq,
        Polynomial.resultant_mul_left_of_natDegree_le (Polynomial.natDegree_X_sub_C _).le
          hQ_ps_deg hdeg_p,
        Polynomial.resultant_X_sub_C_left _ _ μKF hdeg_p]
    have hRes0 : ResPoly = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m ≤ M
      · rw [← Polynomial.coeff_coe ResPoly m, hRes_ps, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have h1 : ab.1 ≤ M := (Finset.mem_antidiagonal.mp hab ▸ Nat.le_add_right ab.1 ab.2).trans hm
        rw [heval_pF_zero ab.1 h1, zero_mul]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hRes_deg.trans_lt (by omega))
    exact hRes_ne hRes0
  -- Step 4: Extract a nonvanishing `N × N` minor `Δ : Polynomial K` with `Δ.natDegree ≤ 2 * d ^ 5`.
  obtain ⟨r, c, _, hdet_ne, hspec_ker⟩ :=
    exists_nonvanishing_minor_of_finrank_ker_le ι (Nat.zero_le N) A hker0
  let M_mat : Matrix (Fin (N - 0)) (Fin (N - 0)) (Polynomial K) := fun i j ↦ A (r i) (c j)
  let Δ : Polynomial K := M_mat.det
  have hΔ_ne : Δ ≠ 0 := hdet_ne
  have hΔ_deg : Δ.natDegree ≤ 2 * d ^ 5 := by
    dsimp [Δ]
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
    have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin (N - 0), M_mat (σ i) i).natDegree ≤
        (∏ i : Fin (N - 0), M_mat (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
      · rw [h1, one_smul]
      · rw [hneg, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
          Polynomial.natDegree_neg]
    refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ i : Fin (N - 0), (M_mat (σ i) i).natDegree
        ≤ ∑ _i : Fin (N - 0), (2 * d ^ 3) := Finset.sum_le_sum fun i _ ↦ hA_deg _ _
      _ = N * (2 * d ^ 3) := by simp
      _ ≤ d ^ 2 * (2 * d ^ 3) := Nat.mul_le_mul_right _ hN_le
      _ = 2 * d ^ 5 := by ring
  -- Step 5: Split `S₁` into critical values (`≤ d - 1`) and non-critical values `S_good`.
  let Crit : Finset K := q'.roots.toFinset.image fun u ↦ q.eval u
  have hCrit_card : Crit.card ≤ d - 1 :=
    (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' q').trans hq'_deg))
  let S_good : Finset K := S₁ \ Crit
  -- Every `b ∈ S_good` has `d` distinct roots `u` of `q(u) = b`, each a root of `Δ`.
  let rootFib : K → Finset K := fun b ↦ (q - Polynomial.C b).roots.toFinset
  have hfib_card : ∀ b ∈ S_good, (rootFib b).card = d := by
    intro b hb
    have hqb_mon : (q - Polynomial.C b).Monic :=
      hq_mon.sub_of_left (by
        rw [Polynomial.degree_eq_natDegree hq_mon.ne_zero, hq_deg]
        exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < d)))
    have hqb_deg : (q - Polynomial.C b).natDegree = d := by
      rw [Polynomial.natDegree_sub_C, hq_deg]
    have hqb_sep : (q - Polynomial.C b).Separable := by
      by_contra hnot_sep
      have hnot_cop : ¬ IsCoprime (q - Polynomial.C b) (q - Polynomial.C b).derivative := hnot_sep
      let g := EuclideanDomain.gcd (q - Polynomial.C b) (q - Polynomial.C b).derivative
      have hg_nu : ¬ IsUnit g := fun hu ↦ hnot_cop (by
        obtain ⟨u, hu_eq⟩ := hu
        refine ⟨(u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA (q - Polynomial.C b)
            (q - Polynomial.C b).derivative,
          (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB (q - Polynomial.C b)
            (q - Polynomial.C b).derivative, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (q - Polynomial.C b)
          (q - Polynomial.C b).derivative
        calc (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA _ _ * (q - Polynomial.C b) +
              (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB _ _ * (q - Polynomial.C b).derivative
            = (u⁻¹ : (Polynomial K)ˣ) * ((q - Polynomial.C b) * EuclideanDomain.gcdA _ _ +
                (q - Polynomial.C b).derivative * EuclideanDomain.gcdB _ _) := by ring
          _ = (u⁻¹ : (Polynomial K)ˣ) * (u : Polynomial K) := by
              rw [← hbez]; exact congrArg _ hu_eq.symm
          _ = 1 := Units.inv_mul u)
      have hg_ne : g ≠ 0 := fun h0 ↦ hqb_mon.ne_zero
        (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hg_deg_ne0 : g.degree ≠ 0 := fun h0 ↦ hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_root g hg_deg_ne0
      have hu_qb : (q - Polynomial.C b).IsRoot u := by
        obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_left (q - Polynomial.C b)
          (q - Polynomial.C b).derivative
        rw [Polynomial.IsRoot, ht, Polynomial.eval_mul, hu, zero_mul]
      have hu_q' : q'.IsRoot u := by
        obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_right (q - Polynomial.C b)
          (q - Polynomial.C b).derivative
        have hder : (q - Polynomial.C b).derivative = q' := by simp [q']
        rw [Polynomial.IsRoot, ← hder, ht, Polynomial.eval_mul, hu, zero_mul]
      apply (Finset.mem_sdiff.mp hb).2
      refine Finset.mem_image.mpr ⟨u, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hq'_ne).mpr hu_q'), ?_⟩
      exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hu_qb)
    have hnodup : (q - Polynomial.C b).roots.Nodup := Polynomial.nodup_roots hqb_sep
    rw [Multiset.toFinset_card_of_nodup hnodup,
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _), hqb_deg]
  have hfib_sub : ∀ b ∈ S_good, rootFib b ⊆ Δ.roots.toFinset := by
    intro b hb u hu
    have hb_S₁ : b ∈ S₁ := (Finset.mem_sdiff.mp hb).1
    have hb_nCrit : b ∉ Crit := (Finset.mem_sdiff.mp hb).2
    have hqb_ne : q - Polynomial.C b ≠ 0 := by
      intro h0
      have := congr_arg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, hq_deg, Polynomial.natDegree_zero] at this; omega
    have hqu : q.eval u = b :=
      sub_eq_zero.mp (by
        have hroot := (Polynomial.mem_roots hqb_ne).mp (Multiset.mem_toFinset.mp hu)
        simpa [Polynomial.IsRoot] using hroot)
    have hq'u : q'.eval u ≠ 0 := fun h0 ↦ hb_nCrit
      (Finset.mem_image.mpr ⟨u, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq'_ne).mpr h0),
        hqu⟩)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hΔ_ne, Polynomial.IsRoot]
    by_contra hΔu
    have hker_u := hspec_ker (Polynomial.evalRingHom u) (by simpa [Δ, M_mat] using hΔu)
    -- Factor `f₁ - C b = g * h` (`1 ≤ deg g, deg h ≤ d - 1`).
    have hfb_deg : (f₁ - MvPolynomial.C b).totalDegree = d := by
      rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
      · exact hf₁_deg
      · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega
    have hfb_ne : f₁ - MvPolynomial.C b ≠ 0 := fun h0 ↦ by simp [h0] at hfb_deg; omega
    have hfb_nu : ¬ IsUnit (f₁ - MvPolynomial.C b) := fun hu' ↦ by
      have := (isUnit_mvPolynomial_iff.mp hu').2; omega
    obtain ⟨g, h, hgh, hgnu, hhnu⟩ : ∃ g h : MvPolynomial (Fin 2) K,
        f₁ - MvPolynomial.C b = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
      by_contra hno
      push Not at hno
      apply hS₁ b hb_S₁
      refine ⟨hfb_nu, fun g h' hgh' ↦ ?_⟩
      by_contra hnor
      exact (not_or.mp hnor).2 (hno g h' hgh' (not_or.mp hnor).1)
    have hg_ne : g ≠ 0 := fun h0 ↦ hfb_ne (by rw [hgh, h0, zero_mul])
    have hh_ne : h ≠ 0 := fun h0 ↦ hfb_ne (by rw [hgh, h0, mul_zero])
    have hsum_deg := MvPolynomial.totalDegree_mul_of_isDomain hg_ne hh_ne
    rw [← hgh, hfb_deg] at hsum_deg
    have hg_pos : 1 ≤ g.totalDegree := by
      by_contra h0; exact hgnu (isUnit_mvPolynomial_iff.mpr ⟨hg_ne, by omega⟩)
    have hh_pos : 1 ≤ h.totalDegree := by
      by_contra h0; exact hhnu (isUnit_mvPolynomial_iff.mpr ⟨hh_ne, by omega⟩)
    let μu : PowerSeries K := henselSpecSeries f₁ d (RingHom.id K) u
    have hfb_root : (bivToPS (f₁ - MvPolynomial.C b)).eval μu = 0 := by
      have h1 := eval_henselSpecSeries_eq_zero hf₁_deg (RingHom.id K) u (by simpa using hq'u)
      rw [MvPolynomial.map_id, Polynomial.map_id] at h1
      rwa [show (evalZeroY f₁).eval u = b from hqu] at h1
    rw [hgh, bivToPS_mul, Polynomial.eval_mul] at hfb_root
    -- One of `g`, `h` vanishes at `μu`!
    obtain ⟨p, hp_ne, hp_deg, hp_root⟩ : ∃ p : MvPolynomial (Fin 2) K,
        p ≠ 0 ∧ p.totalDegree ≤ d - 1 ∧ (bivToPS p).eval μu = 0 := by
      rcases mul_eq_zero.mp hfb_root with hgr | hhr
      · exact ⟨g, hg_ne, by omega, hgr⟩
      · exact ⟨h, hh_ne, by omega, hhr⟩
    -- Extract the nonzero coefficient vector `v : Fin N → K` of `p` in `ker(A(u))`!
    let v : Fin N → K := fun idx ↦
      p.coeff (Finsupp.single 0 (eMon idx).1.1 + Finsupp.single 1 (eMon idx).1.2)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hp_ne
      apply MvPolynomial.ext; intro s
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases hs : s 0 + s 1 < d
      · let idx₀ : Fin N := eMon.symm ⟨(s 0, s 1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, hs⟩⟩
        have h1 := congr_fun hv0 idx₀
        dsimp [v, idx₀] at h1
        rw [Equiv.apply_symm_apply] at h1
        simpa [show Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 1) = s by
          ext t; fin_cases t <;> simp] using h1
      · by_contra hne
        have hle : s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
          Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
            (MvPolynomial.mem_support_iff.mpr hne)
        have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        omega
    have hp_eq : p = ∑ idx : Fin N, MvPolynomial.C (v idx) *
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2 := by
      apply MvPolynomial.ext; intro s
      rw [MvPolynomial.coeff_sum]
      by_cases hs : s 0 + s 1 < d
      · let idx₀ : Fin N := eMon.symm ⟨(s 0, s 1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, hs⟩⟩
        rw [Finset.sum_eq_single idx₀]
        · have hm : MvPolynomial.C (v idx₀) *
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx₀).1.1 *
              (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx₀).1.2 =
              MvPolynomial.monomial s (p.coeff s) := by
            have hseq : Finsupp.single (0 : Fin 2) (eMon idx₀).1.1 +
                Finsupp.single 1 (eMon idx₀).1.2 = s := by
              ext t; fin_cases t <;> simp [idx₀]
            rw [MvPolynomial.monomial_eq, ← hseq,
              Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            simp [Finsupp.prod_single_index, mul_assoc, v, hseq]
          rw [hm, MvPolynomial.coeff_monomial]; simp
        · intro idx _ hne
          have hm : MvPolynomial.C (v idx) *
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
              (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2 =
              MvPolynomial.monomial
                (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
                  Finsupp.single 1 (eMon idx).1.2) (v idx) := by
            rw [MvPolynomial.monomial_eq,
              Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            simp [Finsupp.prod_single_index, mul_assoc]
          rw [hm, MvPolynomial.coeff_monomial]
          have hneq : Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
              Finsupp.single 1 (eMon idx).1.2 ≠ s := fun heq ↦ hne (by
            have h0' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 0) heq
            have h1' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 1) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one, add_zero,
              one_ne_zero, zero_add] at h0' h1'
            exact eMon.injective (Subtype.ext (Prod.ext (by simpa [idx₀] using h0')
              (by simpa [idx₀] using h1'))))
          simp [hneq]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · have hs0 : p.coeff s = 0 := by
          by_contra hne
          have hle : s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
            Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
              (MvPolynomial.mem_support_iff.mpr hne)
          have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          omega
        rw [hs0]; symm
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        have hm : MvPolynomial.C (v idx) *
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2 =
            MvPolynomial.monomial
              (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
                Finsupp.single 1 (eMon idx).1.2) (v idx) := by
          rw [MvPolynomial.monomial_eq,
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index, mul_assoc]
        rw [hm, MvPolynomial.coeff_monomial]
        have hneq : Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
            Finsupp.single 1 (eMon idx).1.2 ≠ s := fun heq ↦ by
          have h0' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 0) heq
          have h1' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 1) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one, add_zero,
            one_ne_zero, zero_add] at h0' h1'
          have hlt := (Finset.mem_filter.mp (eMon idx).2).2
          omega
        simp [hneq]
    have hv_ker : ∀ m : Fin (M + 1),
        ∑ idx : Fin N, Polynomial.evalRingHom u (A m idx) * v idx = 0 := by
      intro m
      have hc0 := congr_arg (PowerSeries.coeff m.1) hp_root
      rw [map_zero] at hc0
      have hsum_ps : bivToPS p = ∑ idx : Fin N,
          Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
            Polynomial.X ^ (eMon idx).1.2 := by
        conv_lhs => rw [hp_eq]
        rw [bivToPS_eq_map, bivToPolyXY_sum, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        change bivToPS (MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2) = _
        rw [bivToPS_eq_finLast, map_mul, map_mul, map_pow, map_pow, Polynomial.map_mul,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
          show (1 : Fin 2) = Fin.last 1 from rfl, finLastEquiv_X_last, Polynomial.map_X,
          show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, finLastEquiv_X_castSucc,
          Polynomial.map_C]
        have hC : finLastEquiv K 1 (MvPolynomial.C (v idx)) =
            Polynomial.C (MvPolynomial.C (v idx)) := by
          have hcomm := AlgEquiv.commutes (finLastEquiv K 1) (v idx)
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)
            (Polynomial (MvPolynomial (Fin 1) K))] at hcomm
          simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
        rw [hC, Polynomial.map_C]; simp [Polynomial.C_mul]
      have hev_sum : (bivToPS p).eval μu = ∑ idx : Fin N,
          (Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
            Polynomial.X ^ (eMon idx).1.2).eval μu := by
        rw [hsum_ps]
        exact map_sum (Polynomial.evalRingHom μu) _ _
      rw [hev_sum, map_sum (PowerSeries.coeff m.1)] at hc0
      have hmul0 : (q'.eval u) ^ (2 * m.1) * ∑ idx : Fin N,
          PowerSeries.coeff m.1 ((Polynomial.C (PowerSeries.C (v idx) *
            PowerSeries.X ^ (eMon idx).1.1) * Polynomial.X ^ (eMon idx).1.2).eval μu) = 0 := by
        rw [hc0, mul_zero]
      rw [Finset.mul_sum] at hmul0
      rw [← hmul0]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_assoc, PowerSeries.coeff_C_mul]
      have hevA := eval_fiberMatrixEntry f₁ d (RingHom.id K) u (by simpa using hq'u) m.1
        (eMon idx).1.1 (eMon idx).1.2
      simp only [Polynomial.map_id] at hevA
      change (A m idx).eval u * v idx = _
      rw [hevA]; ring
    rw [Nat.le_zero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at hker_u
    exact hv_ne (hker_u v (by ext m; exact hv_ker m))
  -- Disjointness of `rootFib b` across distinct `b ∈ S_good` yields `d * S_good.card ≤ 2 * d ^ 5`!
  have hdisj : (S_good : Set K).PairwiseDisjoint rootFib := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have hqb₁ : q - Polynomial.C b₁ ≠ 0 := fun h0 ↦ by
      have := congr_arg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, hq_deg, Polynomial.natDegree_zero] at this; omega
    have hqb₂ : q - Polynomial.C b₂ ≠ 0 := fun h0 ↦ by
      have := congr_arg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_C, hq_deg, Polynomial.natDegree_zero] at this; omega
    have e1 : q.eval u = b₁ :=
      sub_eq_zero.mp (by
        have hroot := (Polynomial.mem_roots hqb₁).mp (Multiset.mem_toFinset.mp hu₁)
        simpa [Polynomial.IsRoot] using hroot)
    have e2 : q.eval u = b₂ :=
      sub_eq_zero.mp (by
        have hroot := (Polynomial.mem_roots hqb₂).mp (Multiset.mem_toFinset.mp hu₂)
        simpa [Polynomial.IsRoot] using hroot)
    exact hne (e1.symm.trans e2)
  have hgood_bound : d * S_good.card ≤ 2 * d ^ 5 := by
    calc d * S_good.card
        = ∑ _b ∈ S_good, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ b ∈ S_good, (rootFib b).card := (Finset.sum_congr rfl hfib_card).symm
      _ = (S_good.biUnion rootFib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Δ.roots.toFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr hfib_sub)
      _ ≤ Δ.roots.card := Multiset.toFinset_card_le _
      _ ≤ Δ.natDegree := Polynomial.card_roots' Δ
      _ ≤ 2 * d ^ 5 := hΔ_deg
  have hgood_le : S_good.card ≤ 2 * d ^ 4 := by
    have : d * S_good.card ≤ d * (2 * d ^ 4) := by
      calc d * S_good.card ≤ 2 * d ^ 5 := hgood_bound
        _ = d * (2 * d ^ 4) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hS₁_le : S₁.card ≤ S_good.card + Crit.card := by
    have hsub : S₁ ⊆ S_good ∪ Crit := fun b hb ↦ by
      by_cases h : b ∈ Crit
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hd_le_pow : d - 1 ≤ d ^ 4 := by
    have h1 : d ≤ d ^ 4 := le_self_pow₀ (by omega) (by omega)
    omega
  omega

end Papers.arxiv_2402_11915
