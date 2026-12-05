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

public import Papers.arxiv_2402_11915.Bertinian

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_11915.HypothesisH
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Characteristic-Free Effective Bertini Theorem (`arXiv:2402.11915` §2/§4)

This module proves `exists_poly_cover_bad_all_char`: over an algebraically closed field of
arbitrary characteristic, the Bertinian bad points of an irreducible polynomial $f$ of degree $d$
satisfying Hypothesis (H) lie in the zero locus of a single nonzero polynomial of degree
at most $\binom{d+1}{2} d(d-1) < d^4$.

## Main results

* `exists_poly_cover_bad_all_char`: characteristic-free effective Bertini covering polynomial.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. Combinatorial and Bivariate-Resultant Helpers -/

/-- Total degree of the `m`-th coefficient of `(substRay s) ^ k` is at most `m`. -/
private lemma totalDegree_coeff_substRay_pow_le {K : Type*} [CommRing K] {n : ℕ}
    (s : MvPowerSeries (Fin n) K) (k m : ℕ) :
    (PowerSeries.coeff m (substRay s ^ k)).totalDegree ≤ m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ab hab ↦ ?_)
    have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    calc (PowerSeries.coeff ab.1 (substRay s ^ k) * PowerSeries.coeff ab.2 (substRay s)).totalDegree
        ≤ (PowerSeries.coeff ab.1 (substRay s ^ k)).totalDegree +
            (PowerSeries.coeff ab.2 (substRay s)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ ab.1 + ab.2 := add_le_add (ih ab.1) (totalDegree_coeff_substRay_le s ab.2)
      _ = m := hsum

/-- The set of bivariate exponent pairs `(j, k)` with `j + k < d` has cardinality `d(d+1)/2`. -/
private lemma card_monFinset (d : ℕ) :
    ((Finset.range d ×ˢ Finset.range d).filter fun p : ℕ × ℕ ↦ p.1 + p.2 < d).card =
      d * (d + 1) / 2 := by
  have hbi : ((Finset.range d ×ˢ Finset.range d).filter fun p : ℕ × ℕ ↦ p.1 + p.2 < d) =
      (Finset.range d).biUnion fun k ↦ (Finset.range (d - k)).image fun j ↦ (j, k) := by
    ext ⟨j, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro ⟨⟨_, hk⟩, hjk⟩; exact ⟨k, hk, j, by omega, rfl, rfl⟩
    · rintro ⟨k', hk', j', hj', rfl, rfl⟩; exact ⟨⟨by omega, hk'⟩, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · have hsum : ∑ k ∈ Finset.range d, ((Finset.range (d - k)).image fun j ↦ (j, k)).card =
        ∑ k ∈ Finset.range d, (d - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_range]
    rw [hsum]
    clear hsum hbi
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have hstep : ∑ k ∈ Finset.range m, (m + 1 - (k + 1)) = ∑ k ∈ Finset.range m, (m - k) :=
        Finset.sum_congr rfl fun k _ ↦ by omega
      rw [hstep, ih, Nat.sub_zero]
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self m
      have h2 : (m + 1) * (m + 1 + 1) = 2 * (r + (m + 1)) := by linarith
      omega
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
    exact hne (Prod.mk.inj heq).2.symm

/-- If a bivariate polynomial `h ∈ L[x, y]` satisfies Hypothesis (H) and has total degree `d`,
then `bivToPolyXY h` is monic in `y` of `natDegree = d`. -/
private lemma bivToPolyXY_monic_and_natDegree_of_hypH {L : Type*} [Field L]
    {h : MvPolynomial (Fin 2) L} {d : ℕ} (hH : SatisfiesHypH h) (hdeg : h.totalDegree = d) :
    (bivToPolyXY h).Monic ∧ (bivToPolyXY h).natDegree = d := by
  have hfin_mon : (finLastEquiv L 1 h).Monic := hH.monic_y
  have hfin_deg : (finLastEquiv L 1 h).natDegree = d := by
    rw [natDegree_finLastEquiv, hH.degreeOf_y_eq_totalDegree, hdeg]
  exact ⟨hfin_mon.map _, by rw [bivToPolyXY_eq_map, hfin_mon.natDegree_map, hfin_deg]⟩

/-- For an irreducible bivariate polynomial `h ∈ L[x, y]` that is monic in `y` of `y`-degree `d`
and any nonzero `p ∈ L[x, y]` of total degree `≤ d - 1`, the `(d, d - 1)` `y`-resultant of `h`
and `p` is nonzero in `L[x]`. -/
private lemma resultant_bivToPolyXY_ne_zero {L : Type*} [Field L]
    {h p : MvPolynomial (Fin 2) L} {d : ℕ} (hd2 : 2 ≤ d)
    (hirr : Irreducible h) (hmon : (bivToPolyXY h).Monic) (hydeg : (bivToPolyXY h).natDegree = d)
    (hp_ne : p ≠ 0) (hp_deg : p.totalDegree ≤ d - 1) :
    (bivToPolyXY h).resultant (bivToPolyXY p) d (d - 1) ≠ 0 := by
  classical
  let pXY := bivToPolyXY p
  let hXY := bivToPolyXY h
  have hpXY_ne : pXY ≠ 0 :=
    fun h0 ↦ hp_ne (bivToPolyXY_injective (h0.trans (by simp [bivToPolyXY_eq_map])))
  have hpXY_deg : pXY.natDegree ≤ d - 1 := by
    have hlc : pXY.coeff pXY.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpXY_ne
    have h1 := totalDegree_coeff_bivToPolyXY_le p pXY.natDegree hlc
    omega
  have hres_eq : hXY.resultant pXY d (d - 1) = hXY.resultant pXY d pXY.natDegree := by
    rw [show d - 1 = pXY.natDegree + (d - 1 - pXY.natDegree) by omega,
      Polynomial.resultant_add_right_deg hXY pXY d pXY.natDegree
        (d - 1 - pXY.natDegree) le_rfl,
      show hXY.coeff d = 1 from by rw [← hydeg]; exact hmon.leadingCoeff,
      one_pow, one_mul]
  rw [hres_eq]
  intro hres0
  have hirr_XY : Irreducible hXY :=
    (MulEquiv.irreducible_iff bivRingEquiv.toMulEquiv).mpr hirr
  have hirr_rat : Irreducible (hXY.map (algebraMap (Polynomial L) (RatFunc L))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      hmon.isPrimitive).mp hirr_XY
  have hres_rat : (hXY.map (algebraMap (Polynomial L) (RatFunc L))).resultant
      (pXY.map (algebraMap (Polynomial L) (RatFunc L))) = 0 := by
    have hd1' : (hXY.map (algebraMap (Polynomial L) (RatFunc L))).natDegree = d :=
      (hmon.natDegree_map _).trans hydeg
    have hd2' : (pXY.map (algebraMap (Polynomial L) (RatFunc L))).natDegree = pXY.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective L) pXY
    change Polynomial.resultant _ _ _ _ = 0
    rw [hd1', hd2', Polynomial.resultant_map_map, hres0, map_zero]
  have hnot_cop : ¬ IsCoprime (hXY.map (algebraMap (Polynomial L) (RatFunc L)))
      (pXY.map (algebraMap (Polynomial L) (RatFunc L))) := by
    rw [← Polynomial.isUnit_resultant_iff_isCoprime (hmon.map _), hres_rat]
    exact not_isUnit_zero
  have hp_rat_ne : pXY.map (algebraMap (Polynomial L) (RatFunc L)) ≠ 0 :=
    fun h0 ↦ hpXY_ne (Polynomial.map_injective _ (RatFunc.algebraMap_injective L)
      (h0.trans (Polynomial.map_zero _).symm))
  let hRat := hXY.map (algebraMap (Polynomial L) (RatFunc L))
  let pRat := pXY.map (algebraMap (Polynomial L) (RatFunc L))
  let g := EuclideanDomain.gcd hRat pRat
  have hg_not_u : ¬ IsUnit g := by
    intro hu; apply hnot_cop
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨(u⁻¹ : (Polynomial (RatFunc L))ˣ) * EuclideanDomain.gcdA hRat pRat,
      (u⁻¹ : (Polynomial (RatFunc L))ˣ) * EuclideanDomain.gcdB hRat pRat, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab hRat pRat
    calc (u⁻¹ : (Polynomial (RatFunc L))ˣ) * EuclideanDomain.gcdA hRat pRat * hRat +
          (u⁻¹ : (Polynomial (RatFunc L))ˣ) * EuclideanDomain.gcdB hRat pRat * pRat
        = (u⁻¹ : (Polynomial (RatFunc L))ˣ) * (hRat * EuclideanDomain.gcdA hRat pRat +
            pRat * EuclideanDomain.gcdB hRat pRat) := by ring
      _ = (u⁻¹ : (Polynomial (RatFunc L))ˣ) * (u : Polynomial (RatFunc L)) := by
          rw [← hbez]; exact congrArg _ hu_eq.symm
      _ = 1 := Units.inv_mul u
  obtain ⟨t', ht'⟩ := EuclideanDomain.gcd_dvd_left hRat pRat
  have ht'_u : IsUnit t' := (hirr_rat.isUnit_or_isUnit ht').resolve_left hg_not_u
  have hdvd_rat : hRat ∣ pRat := by
    obtain ⟨u, hu⟩ := ht'_u
    have hdvd_g : hRat ∣ g :=
      ⟨(u⁻¹ : (Polynomial (RatFunc L))ˣ), by rw [ht', mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
    exact hdvd_g.trans (EuclideanDomain.gcd_dvd_right hRat pRat)
  have hle := Polynomial.natDegree_le_of_dvd hdvd_rat hp_rat_ne
  rw [(hmon.natDegree_map _).trans hydeg,
    Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective L) pXY] at hle
  omega

/-- Auxiliary: over an abstract field `L` with compatible embeddings `ιK : K →+* L` and
`ιZ : K[z] →+* L` such that the generic ray restriction `hGen = restrictLine (ιZ ∘ X) (map ιK f)`
is irreducible, no nonzero vector `v : Fin N → L` lies in the kernel of the ray-power matrix `A`
evaluated via `ιZ` (isolated on opaque `L` to prevent `whnf` blowup on `AlgebraicClosure Kz`). -/
private lemma rayMatrix_mulVec_ne_zero_of_irreducible_ray
    {K L : Type*} [Field K] [Field L] {n d : ℕ} (hd2 : 2 ≤ d)
    {f : MvPolynomial (Fin (n + 1)) K} (hdeg : f.totalDegree = d) (hH : SatisfiesHypH f)
    {lam : Fin d → MvPowerSeries (Fin n) K}
    (hlam_fac : toMvPowerSeriesPoly f = ∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i)))
    (i₀ : Fin d)
    {MonFinset : Finset (ℕ × ℕ)}
    {N : ℕ} (eMon : Fin N ≃ MonFinset)
    (hMon_lt : ∀ idx : Fin N, (eMon idx).1.1 + (eMon idx).1.2 < d)
    (ιK : K →+* L) (ιZ : MvPolynomial (Fin n) K →+* L)
    (hι_comp : ∀ r : K, ιZ (MvPolynomial.C r) = ιK r)
    (hhGen_irr : Irreducible (restrictLine (fun i : Fin n ↦ ιZ (MvPolynomial.X i))
      (MvPolynomial.map ιK f)))
    {v : Fin N → L} (hv_ne : v ≠ 0)
    (hv_ker : ∀ m : Fin (d * (d - 1) + 1),
      ∑ idx : Fin N,
        ιZ (if (eMon idx).1.1 ≤ m.1 then
              PowerSeries.coeff (m.1 - (eMon idx).1.1) (substRay (lam i₀) ^ (eMon idx).1.2)
            else 0) * v idx = 0) :
    False := by
  classical
  let M : ℕ := d * (d - 1)
  let aGen : Fin n → L := fun i ↦ ιZ (MvPolynomial.X i)
  let fL := MvPolynomial.map ιK f
  let hGen := restrictLine aGen fL
  let μ₁ : PowerSeries (MvPolynomial (Fin n) K) := substRay (lam i₀)
  let μL : PowerSeries L := PowerSeries.map ιZ μ₁
  let pL : MvPolynomial (Fin 2) L :=
    ∑ idx : Fin N, MvPolynomial.C (v idx) *
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1 *
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2
  have hpL_ne : pL ≠ 0 := by
    obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hv_ne
    intro h0
    let mon₀ : Fin 2 →₀ ℕ :=
      Finsupp.single 0 (eMon idx₀).1.1 + Finsupp.single 1 (eMon idx₀).1.2
    have hc := congr_arg (fun q : MvPolynomial (Fin 2) L ↦ q.coeff mon₀) h0
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hc
    have hterm : ∀ idx : Fin N,
        (MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2).coeff mon₀ =
        if idx = idx₀ then v idx else 0 := by
      intro idx
      have hmon_eq : MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2 =
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
              Finsupp.single (1 : Fin 2) (eMon idx).1.2) (v idx) := by
        rw [MvPolynomial.monomial_eq,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index, mul_assoc]
      rw [hmon_eq, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
          Finsupp.single (1 : Fin 2) (eMon idx).1.2 = mon₀) ↔ idx = idx₀ := by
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
            Finsupp.single (1 : Fin 2) (eMon idx).1.2 ≠ mon₀ := fun heq ↦ h (hiff.mp heq)
        simp [h, hne]
    rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx, Finset.sum_ite_eq'] at hc
    simp only [Finset.mem_univ, ↓reduceIte] at hc
    exact hidx₀ hc
  have hpL_deg : pL.totalDegree ≤ d - 1 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun idx _ ↦ ?_)
    have hlt : (eMon idx).1.1 + (eMon idx).1.2 < d := hMon_lt idx
    calc (MvPolynomial.C (v idx) *
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1 *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2).totalDegree
        ≤ (MvPolynomial.C (v idx) *
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1).totalDegree +
            ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (v idx)).totalDegree +
            ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1).totalDegree) +
            ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2).totalDegree :=
          Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ (0 + (eMon idx).1.1 *
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L).totalDegree) +
            (eMon idx).1.2 *
              (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L).totalDegree := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add (Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) 0)
            (MvPolynomial.totalDegree_pow _ _)
      _ ≤ d - 1 := by simp [MvPolynomial.totalDegree_X]; omega
  have heval_zero : ∀ m : ℕ, m ≤ M → PowerSeries.coeff m ((bivToPS pL).eval μL) = 0 := by
    intro m hm
    have hterm_ps : ∀ idx : Fin N,
        bivToPS (MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2) =
        Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
          Polynomial.X ^ (eMon idx).1.2 := by
      intro idx
      rw [bivToPS_eq_finLast, map_mul, map_mul, map_pow, map_pow, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        show (1 : Fin 2) = Fin.last 1 from rfl, finLastEquiv_X_last, Polynomial.map_X,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, finLastEquiv_X_castSucc,
        Polynomial.map_C]
      have hC : finLastEquiv L 1 (MvPolynomial.C (v idx)) =
          Polynomial.C (MvPolynomial.C (v idx)) := by
        have hcomm := AlgEquiv.commutes (finLastEquiv L 1) (v idx)
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 1) L)
          (Polynomial (MvPolynomial (Fin 1) L))] at hcomm
        simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm
      rw [hC, Polynomial.map_C]
      simp [Polynomial.C_mul]
    have hsum_ps : bivToPS pL = ∑ idx : Fin N,
        Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
          Polynomial.X ^ (eMon idx).1.2 := by
      have hmap : bivToPS pL = ∑ idx : Fin N, bivToPS (MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.1 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) L) ^ (eMon idx).1.2) :=
        map_sum (RingHom.comp (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom)
          bivRingEquiv.toRingHom) _ _
      rw [hmap]; exact Finset.sum_congr rfl fun idx _ ↦ hterm_ps idx
    have heval_sum : (bivToPS pL).eval μL = ∑ idx : Fin N,
        (Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
          Polynomial.X ^ (eMon idx).1.2).eval μL := by
      rw [hsum_ps]
      exact map_sum (Polynomial.evalRingHom μL) _ _
    rw [heval_sum, map_sum (PowerSeries.coeff m)]
    rw [← hv_ker ⟨m, Nat.lt_succ_of_le hm⟩]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [mul_comm, show PowerSeries.coeff (m - (eMon idx).1.1) (μL ^ (eMon idx).1.2) =
          ιZ (PowerSeries.coeff (m - (eMon idx).1.1) (μ₁ ^ (eMon idx).1.2)) from by
        rw [show μL ^ (eMon idx).1.2 = PowerSeries.map ιZ (μ₁ ^ (eMon idx).1.2) from
          (map_pow (PowerSeries.map ιZ) μ₁ _).symm, PowerSeries.coeff_map]]
    · simp
  have hH_fL : SatisfiesHypH fL := hH.map ιK
  have ⟨hH_hGen, hhGen_deg⟩ := satisfiesHypH_restrictLine hH_fL aGen
  have hfL_deg : fL.totalDegree = d := by
    have hsupp : fL.support = f.support := by
      ext m; simp [fL, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    rw [← hdeg]
    unfold MvPolynomial.totalDegree
    rw [hsupp]
  rw [hfL_deg] at hhGen_deg
  have ⟨hhGen_mon, hhGen_ydeg⟩ := bivToPolyXY_monic_and_natDegree_of_hypH hH_hGen hhGen_deg
  let ResPoly : Polynomial L := (bivToPolyXY hGen).resultant (bivToPolyXY pL) d (d - 1)
  have hRes_deg : ResPoly.natDegree ≤ M := by
    refine natDegree_resultant_weighted_le (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · exact (totalDegree_coeff_bivToPolyXY_le hGen k hk).trans hhGen_deg.le
    · exact (totalDegree_coeff_bivToPolyXY_le pL k hk).trans hpL_deg
  have hRes_ne : ResPoly ≠ 0 :=
    resultant_bivToPolyXY_ne_zero hd2 hhGen_irr hhGen_mon hhGen_ydeg hpL_ne hpL_deg
  have hRes_ps : (ResPoly : PowerSeries L) =
      ((bivToPS pL).eval μL) *
        (∏ j ∈ Finset.univ.erase i₀,
          (Polynomial.X - Polynomial.C (PowerSeries.map ιZ (substRay (lam j))))).resultant
            (bivToPS pL) (d - 1) (d - 1) := by
    have hhGen_ps : bivToPS hGen =
        (Polynomial.X - Polynomial.C μL) *
          ∏ j ∈ Finset.univ.erase i₀,
            (Polynomial.X - Polynomial.C (PowerSeries.map ιZ (substRay (lam j)))) := by
      have hcomp : ∀ s : PowerSeries (MvPolynomial (Fin n) K),
          evalRay aGen (PowerSeries.map (MvPolynomial.map ιK) s) = PowerSeries.map ιZ s := by
        intro s; apply PowerSeries.ext; intro m
        simp only [evalRay_eq_map, PowerSeries.coeff_map]
        have hring : (MvPolynomial.eval aGen).comp (MvPolynomial.map ιK) = ιZ := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [hι_comp r]
          · intro i; simp [aGen]
        exact congr_fun (congr_arg DFunLike.coe hring) _
      have hlamL : toMvPowerSeriesPoly fL =
          ∏ i : Fin d, (Polynomial.X - Polynomial.C (MvPowerSeries.map ιK (lam i))) := by
        have h1 : toMvPowerSeriesPoly fL =
            (toMvPowerSeriesPoly f).map (MvPowerSeries.map ιK) := by
          simp only [toMvPowerSeriesPoly_eq_map, fL]
          have hfin : ∀ g : MvPolynomial (Fin (n + 1)) K,
              finLastEquiv L n (MvPolynomial.map ιK g) =
                (finLastEquiv K n g).map (MvPolynomial.map ιK) := fun g ↦ by
            induction g using MvPolynomial.induction_on with
            | C r =>
              have hcomm1 := AlgEquiv.commutes (finLastEquiv K n) r
              have hcomm2 := AlgEquiv.commutes (finLastEquiv L n) (ιK r)
              rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
                (Polynomial (MvPolynomial (Fin n) K))] at hcomm1
              rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L)
                (Polynomial (MvPolynomial (Fin n) L))] at hcomm2
              simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] at hcomm1 hcomm2
              rw [MvPolynomial.map_C, hcomm1, hcomm2, Polynomial.map_C, MvPolynomial.map_C]
            | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
            | mul_X p j hp =>
              simp only [map_mul, Polynomial.map_mul, MvPolynomial.map_X, hp]
              congr 1
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [finLastEquiv_X_last, finLastEquiv_X_last, Polynomial.map_X]
              · rw [finLastEquiv_X_castSucc, finLastEquiv_X_castSucc, Polynomial.map_C,
                  MvPolynomial.map_X]
          rw [hfin f, Polynomial.map_map, Polynomial.map_map]
          rfl
        rw [h1, hlam_fac, Polynomial.map_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by simp
      have hsubst_map : ∀ i : Fin d,
          evalRay aGen (substRay (MvPowerSeries.map ιK (lam i))) =
            PowerSeries.map ιZ (substRay (lam i)) := by
        intro i
        rw [show substRay (MvPowerSeries.map ιK (lam i)) =
            PowerSeries.map (MvPolynomial.map ιK) (substRay (lam i)) from by
          apply PowerSeries.ext; intro m
          rw [PowerSeries.coeff_map]
          ext s
          simp only [coeff_coeff_substRay, MvPolynomial.coeff_map, MvPowerSeries.coeff_map]
          split_ifs <;> simp, hcomp]
      rw [bivToPS_eq_finLast, ← map_evalRay_rayPoly, rayPoly_eq_map, hlamL, Polynomial.map_prod,
        Polynomial.map_prod]
      have hprod_eq : (∏ i : Fin d, (Polynomial.X -
          Polynomial.C (evalRay aGen (substRay (MvPowerSeries.map ιK (lam i)))))) =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (PowerSeries.map ιZ (substRay (lam i)))) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hsubst_map i]
      rw [show (∏ x : Fin d, Polynomial.map (evalRay aGen)
          (Polynomial.map substRay (Polynomial.X -
            Polynomial.C (MvPowerSeries.map ιK (lam x))))) =
        ∏ i : Fin d, (Polynomial.X -
          Polynomial.C (evalRay aGen (substRay (MvPowerSeries.map ιK (lam i))))) from
          Finset.prod_congr rfl fun i _ ↦ by simp, hprod_eq,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hdeg_q : (∏ j ∈ Finset.univ.erase i₀,
        (Polynomial.X - Polynomial.C (PowerSeries.map ιZ (substRay (lam j))))).natDegree ≤
          d - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hdeg_p : (bivToPS pL).natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_map_le.trans ?_
      by_cases h0 : bivToPolyXY pL = 0
      · simp [h0]
      · have := totalDegree_coeff_bivToPolyXY_le pL (bivToPolyXY pL).natDegree
          (Polynomial.leadingCoeff_ne_zero.mpr h0)
        omega
    change Polynomial.coeToPowerSeries.ringHom ResPoly = _
    have hRes_eq : Polynomial.coeToPowerSeries.ringHom ResPoly =
        ((Polynomial.X - Polynomial.C μL) *
          ∏ j ∈ Finset.univ.erase i₀,
            (Polynomial.X - Polynomial.C (PowerSeries.map ιZ (substRay (lam j))))).resultant
              (bivToPS pL) (1 + (d - 1)) (d - 1) := by
      rw [show (1 + (d - 1) : ℕ) = d from by omega, ← hhGen_ps]
      exact (Polynomial.resultant_map_map _ _ _ _ _).symm
    rw [hRes_eq,
      Polynomial.resultant_mul_left_of_natDegree_le (Polynomial.natDegree_X_sub_C _).le
        hdeg_q hdeg_p,
      Polynomial.resultant_X_sub_C_left _ _ μL hdeg_p]
  have hRes0 : ResPoly = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    change ResPoly.coeff m = (0 : Polynomial L).coeff m
    rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ M
    · rw [← Polynomial.coeff_coe, hRes_ps, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hab' : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      rw [heval_zero ab.1 (by omega), zero_mul]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact hRes_ne hRes0

/-! ### 2. Characteristic-Free Effective Bertini (`deg Q < d^4`, All Characteristics) -/

/-- Characteristic-free Effective Bertini theorem: over ANY algebraically closed field `K` (of
arbitrary characteristic), for any irreducible `f ∈ K[x, y]` of degree `d ≥ 1` satisfying
Hypothesis (H), there exists a nonzero polynomial `Q ∈ K[z]` of total degree `< d ^ 4` (in fact
`≤ (d * (d + 1) / 2) * (d * (d - 1))`) that vanishes at every Bertinian bad point `a ∈ K^n`. -/
theorem exists_poly_cover_bad_all_char {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hirr : Irreducible f) (hdeg : f.totalDegree = d)
    (hH : SatisfiesHypH f) :
    ∃ Q : MvPolynomial (Fin n) K,
      Q ≠ 0 ∧ Q.totalDegree ≤ (d * (d + 1) / 2) * (d * (d - 1)) ∧
      ∀ a : Fin n → K, IsBertinianBad f a → MvPolynomial.eval a Q = 0 := by
  classical
  have hd1 : 1 ≤ d := hdeg ▸ hH.one_le_totalDegree
  by_cases hd_eq1 : d = 1
  · refine ⟨1, one_ne_zero, by simp, fun a ha_bad ↦ absurd ?_ ha_bad⟩
    rw [isBertinianGood_iff_of_irreducible hirr]
    have ⟨_, hdega⟩ := satisfiesHypH_restrictLine hH a
    rw [hdeg, hd_eq1] at hdega
    refine ⟨fun hu ↦ by have := (isUnit_mvPolynomial_iff.mp hu).2; omega, fun p q hpq ↦ ?_⟩
    have hne : restrictLine a f ≠ 0 := by intro h0; simp [h0] at hdega
    have hp_ne : p ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, zero_mul])
    have hq_ne : q ≠ 0 := fun h0 ↦ hne (by rw [hpq, h0, mul_zero])
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hp_ne hq_ne
    rw [← hpq, hdega] at hsum
    rcases Nat.eq_zero_or_pos p.totalDegree with hp0 | hppos
    · exact Or.inl (isUnit_mvPolynomial_iff.mpr ⟨hp_ne, hp0⟩)
    · exact Or.inr (isUnit_mvPolynomial_iff.mpr ⟨hq_ne, by omega⟩)
  have hd2 : 2 ≤ d := by omega
  obtain ⟨lam, hlam_inj, hlam_fac⟩ := exists_henselFactorization hdeg hH
  let i₀ : Fin d := ⟨0, by omega⟩
  let μ₁ : PowerSeries (MvPolynomial (Fin n) K) := substRay (lam i₀)
  let M : ℕ := d * (d - 1)
  let MonFinset : Finset (ℕ × ℕ) :=
    (Finset.range d ×ˢ Finset.range d).filter fun p ↦ p.1 + p.2 < d
  have hMon_card : MonFinset.card = d * (d + 1) / 2 := card_monFinset d
  let N := d * (d + 1) / 2
  let eMon : Fin N ≃ MonFinset := (Fintype.equivFinOfCardEq (by simpa [N] using hMon_card)).symm
  let R := MvPolynomial (Fin n) K
  let Kz := FractionRing R
  let ι : R →+* Kz := algebraMap R Kz
  let A : Fin (M + 1) → Fin N → R := fun m idx ↦
    let jk := (eMon idx).1
    if jk.1 ≤ m.1 then PowerSeries.coeff (m.1 - jk.1) (μ₁ ^ jk.2) else 0
  have hA_deg : ∀ (m : Fin (M + 1)) (idx : Fin N), (A m idx).totalDegree ≤ M := by
    intro m idx
    dsimp only [A]
    split_ifs with h
    · exact (totalDegree_coeff_substRay_pow_le (lam i₀) (eMon idx).1.2 (m.1 - (eMon idx).1.1)).trans
        (by omega)
    · simp
  -- Step 1: The kernel of `A` over `Kz` is `{0}`.
  have hker0 : Module.finrank Kz (LinearMap.ker (matrixMulVecLin ι A)) ≤ 0 := by
    rw [Nat.le_zero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv_ne
    let L := AlgebraicClosure Kz
    let ιK : K →+* L := (algebraMap Kz L).comp (algebraMap K Kz)
    let ιZ : R →+* L := (algebraMap Kz L).comp ι
    have hvL_ne : (fun idx ↦ algebraMap Kz L (v idx)) ≠ 0 := by
      intro h0
      apply hv_ne
      ext idx
      exact (algebraMap Kz L).injective ((congr_fun h0 idx).trans (map_zero _).symm)
    have hvL_ker : ∀ m : Fin (d * (d - 1) + 1),
        ∑ idx : Fin N,
          ιZ (if (eMon idx).1.1 ≤ m.1 then
                PowerSeries.coeff (m.1 - (eMon idx).1.1) (substRay (lam i₀) ^ (eMon idx).1.2)
              else 0) * algebraMap Kz L (v idx) = 0 := by
      intro m
      have hrow0 := congr_arg (algebraMap Kz L) (congr_fun hv m)
      simp only [Pi.zero_apply, map_zero] at hrow0
      simpa only [matrixMulVecLin_apply, map_sum, map_mul, A, μ₁, ιZ,
        RingHom.comp_apply] using hrow0
    have hhGen_irr : Irreducible (restrictLine (fun i : Fin n ↦ ιZ (MvPolynomial.X i))
        (MvPolynomial.map ιK f)) :=
      irreducible_generic_ray_of_irreducible hdeg hH hirr hlam_inj hlam_fac
    exact rayMatrix_mulVec_ne_zero_of_irreducible_ray hd2 hdeg hH hlam_fac i₀ eMon
      (fun idx ↦ (Finset.mem_filter.mp (eMon idx).2).2)
      ιK ιZ (fun r ↦ by
        simp only [ιZ, ιK, ι, RingHom.comp_apply, IsScalarTower.algebraMap_apply K R Kz]
        rfl)
      hhGen_irr hvL_ne hvL_ker
  -- Step 2: Extract an `N × N` nonsingular minor `Q ∈ R` of degree `≤ N * M`.
  obtain ⟨r, c, _, hdet_ne, hspec_ker⟩ :=
    exists_nonvanishing_minor_of_finrank_ker_le ι (Nat.zero_le N) A hker0
  let M_mat : Matrix (Fin (N - 0)) (Fin (N - 0)) R := fun i j ↦ A (r i) (c j)
  let Q : R := M_mat.det
  refine ⟨Q, hdet_ne, ?_, ?_⟩
  · dsimp only [Q]
    rw [Matrix.det_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin (N - 0), M_mat (σ i) i).totalDegree ≤
        (∏ i : Fin (N - 0), M_mat (σ i) i).totalDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
      · rw [h1, one_smul]
      · rw [hneg, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
          MvPolynomial.totalDegree_neg]
    refine hsmul.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i : Fin (N - 0), (M_mat (σ i) i).totalDegree
        ≤ ∑ _i : Fin (N - 0), M := Finset.sum_le_sum fun i _ ↦ hA_deg _ _
      _ = N * M := by simp
  · -- Step 3: Every Bertinian bad `a ∈ K^n` makes `Q(a) = 0`.
    intro a ha_bad
    by_contra hQa_ne
    have hker_a := hspec_ker (MvPolynomial.eval a) hQa_ne
    have hnot_irr : ¬ Irreducible (restrictLine a f) := by
      rwa [isBertinianBad_iff, isBertinianGood_iff_of_irreducible hirr] at ha_bad
    have ⟨hHa, hdega⟩ := satisfiesHypH_restrictLine hH a
    rw [hdeg] at hdega
    have hfa_ne : restrictLine a f ≠ 0 := by
      intro h0; have := hHa.one_le_totalDegree; simp [h0] at this
    have hfa_nu : ¬ IsUnit (restrictLine a f) := by
      intro hu; have := (isUnit_mvPolynomial_iff.mp hu).2; have := hHa.one_le_totalDegree; omega
    obtain ⟨s, fs, _, hfs_irr, hfs_prod⟩ := exists_fin_irreducible_prod hfa_ne hfa_nu
    have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs_eq : s = 1 := by omega
      subst hs_eq; rw [Fin.prod_univ_one] at hfs_prod
      exact hnot_irr (hfs_prod ▸ hfs_irr 0)
    let μa : PowerSeries K := evalRay a μ₁
    have hex_r0 : ∃ r₀ : Fin s, (Polynomial.X - Polynomial.C μa) ∣ bivToPS (fs r₀) := by
      have hprod_ps : (∏ r' : Fin s, bivToPS (fs r')) =
          ∏ i : Fin d, (Polynomial.X - Polynomial.C (evalRay a (substRay (lam i)))) := by
        have hμ_fac : bivToPS (restrictLine a f) =
            ∏ i : Fin d, (Polynomial.X - Polynomial.C (evalRay a (substRay (lam i)))) := by
          rw [bivToPS_eq_finLast, ← map_evalRay_rayPoly, rayPoly_eq_map, hlam_fac,
            Polynomial.map_prod, Polynomial.map_prod]
          refine Finset.prod_congr rfl fun i _ ↦ by simp
        rw [← hμ_fac, hfs_prod]
        exact (map_prod (RingHom.comp (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom)
          bivRingEquiv.toRingHom) fs Finset.univ).symm
      have hdvd : (Polynomial.X - Polynomial.C μa) ∣ ∏ r' : Fin s, bivToPS (fs r') := by
        rw [hprod_ps]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
      have hroot : (∏ r' : Fin s, bivToPS (fs r')).eval μa = 0 :=
        Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.eval_prod] at hroot
      obtain ⟨r₀, _, hr₀⟩ := Finset.prod_eq_zero_iff.mp hroot
      exact ⟨r₀, Polynomial.dvd_iff_isRoot.mpr hr₀⟩
    obtain ⟨r₀, hr₀_dvd⟩ := hex_r0
    let p_a := fs r₀
    have hp_a_ne : p_a ≠ 0 := (hfs_irr r₀).ne_zero
    have hp_a_deg : p_a.totalDegree ≤ d - 1 := by
      have hdvd : p_a ∣ restrictLine a f := by
        rw [hfs_prod]; exact Finset.dvd_prod_of_mem fs (Finset.mem_univ r₀)
      obtain ⟨q_a, hqa⟩ := hdvd
      have hqa_nu : ¬ IsUnit q_a := by
        intro hu
        obtain ⟨r₁, hr₁⟩ : ∃ r₁ : Fin s, r₁ ≠ r₀ := by
          by_cases h0 : (⟨0, by omega⟩ : Fin s) = r₀
          · exact ⟨⟨1, by omega⟩, fun h ↦ by
              have := congr_arg Fin.val (h.trans h0.symm); simp at this⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
        have hq_eq : q_a = ∏ r' ∈ Finset.univ.erase r₀, fs r' := by
          have h1 : p_a * q_a = p_a * ∏ r' ∈ Finset.univ.erase r₀, fs r' := by
            rw [← hqa, hfs_prod, Finset.mul_prod_erase Finset.univ fs (Finset.mem_univ r₀)]
          exact mul_left_cancel₀ hp_a_ne h1
        have hdvd1 : fs r₁ ∣ q_a := by
          rw [hq_eq]; exact Finset.dvd_prod_of_mem fs (Finset.mem_erase.mpr ⟨hr₁,
            Finset.mem_univ _⟩)
        exact (hfs_irr r₁).not_isUnit (isUnit_of_dvd_unit hdvd1 hu)
      have hqa_ne : q_a ≠ 0 := fun h0 ↦ hfa_ne (by rw [hqa, h0, mul_zero])
      have hqa_pos : 1 ≤ q_a.totalDegree := by
        by_contra h0
        exact hqa_nu (isUnit_mvPolynomial_iff.mpr ⟨hqa_ne, by omega⟩)
      have hsum := MvPolynomial.totalDegree_mul_of_isDomain hp_a_ne hqa_ne
      rw [← hqa, hdega] at hsum; omega
    let v : Fin N → K := fun idx ↦
      p_a.coeff (Finsupp.single 0 (eMon idx).1.1 + Finsupp.single 1 (eMon idx).1.2)
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hp_a_ne
      ext s
      rw [AddMonoidAlgebra.coeff_zero]
      by_cases hs : s 0 + s 1 < d
      · have hmem : (s 0, s 1) ∈ MonFinset := by
          simp only [MonFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, hs⟩
        let idx := eMon.symm ⟨(s 0, s 1), hmem⟩
        have h1 := congr_fun h0 idx
        have hseq : Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
            Finsupp.single 1 (eMon idx).1.2 = s := by
          ext j
          fin_cases j <;> simp [idx]
        simpa [v, hseq] using h1
      · by_contra hne
        have hsupp : s ∈ p_a.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : s.sum (fun _ e ↦ e) ≤ p_a.totalDegree :=
          Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) hsupp
        have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        omega
    have hv_ker : ∀ m : Fin (M + 1), ∑ idx : Fin N, MvPolynomial.eval a (A m idx) * v idx = 0 := by
      intro m
      have hp_root : (bivToPS p_a).eval μa = 0 := Polynomial.dvd_iff_isRoot.mp hr₀_dvd
      have hp_eq : p_a = ∑ idx : Fin N, MvPolynomial.C (v idx) *
          (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2 := by
        ext s
        rw [MvPolynomial.coeff_sum]
        by_cases hs : s 0 + s 1 < d
        · have hmem : (s 0, s 1) ∈ MonFinset := by
            simp only [MonFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨by omega, by omega⟩, hs⟩
          let idx₀ := eMon.symm ⟨(s 0, s 1), hmem⟩
          rw [Finset.sum_eq_single idx₀]
          · have hmon : MvPolynomial.C (v idx₀) *
                (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx₀).1.1 *
                (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx₀).1.2 =
                MvPolynomial.monomial s (p_a.coeff s) := by
              have hseq : Finsupp.single (0 : Fin 2) (eMon idx₀).1.1 +
                  Finsupp.single 1 (eMon idx₀).1.2 = s := by
                ext j; fin_cases j <;> simp [idx₀]
              rw [MvPolynomial.monomial_eq, ← hseq,
                Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              simp [Finsupp.prod_single_index, mul_assoc, v, hseq]
            rw [hmon, MvPolynomial.coeff_monomial]; simp
          · intro idx _ hne
            have hmon : MvPolynomial.C (v idx) *
                (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
                (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2 =
                MvPolynomial.monomial
                  (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
                    Finsupp.single 1 (eMon idx).1.2) (v idx) := by
              rw [MvPolynomial.monomial_eq,
                Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
              simp [Finsupp.prod_single_index, mul_assoc]
            rw [hmon, MvPolynomial.coeff_monomial]
            have hneq : Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
                Finsupp.single 1 (eMon idx).1.2 ≠ s := by
              intro heq
              apply hne
              have h0' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 0) heq
              have h1' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 1) heq
              simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one,
                add_zero, one_ne_zero, zero_add] at h0' h1'
              exact eMon.injective (Subtype.ext (Prod.ext (by simpa [idx₀] using h0')
                (by simpa [idx₀] using h1')))
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hs0 : p_a.coeff s = 0 := by
            by_contra hne
            have hle : s.sum (fun _ e ↦ e) ≤ p_a.totalDegree :=
              Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
                (MvPolynomial.mem_support_iff.mpr hne)
            have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
            omega
          rw [hs0]
          symm
          refine Finset.sum_eq_zero fun idx _ ↦ ?_
          have hmon : MvPolynomial.C (v idx) *
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
              (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2 =
              MvPolynomial.monomial
                (Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
                  Finsupp.single 1 (eMon idx).1.2) (v idx) := by
            rw [MvPolynomial.monomial_eq,
              Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            simp [Finsupp.prod_single_index, mul_assoc]
          rw [hmon, MvPolynomial.coeff_monomial]
          have hneq : Finsupp.single (0 : Fin 2) (eMon idx).1.1 +
              Finsupp.single 1 (eMon idx).1.2 ≠ s := by
            intro heq
            have h0' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 0) heq
            have h1' := congr_arg (fun t : Fin 2 →₀ ℕ ↦ t 1) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, zero_ne_one,
              add_zero, one_ne_zero, zero_add] at h0' h1'
            have hlt := (Finset.mem_filter.mp (eMon idx).2).2
            omega
          simp [hneq]
      have hc0 := congr_arg (PowerSeries.coeff m.1) hp_root
      rw [map_zero] at hc0
      have hsum_ps : bivToPS p_a = ∑ idx : Fin N,
          Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
            Polynomial.X ^ (eMon idx).1.2 := by
        conv_lhs => rw [hp_eq]
        rw [show bivToPS (∑ idx : Fin N, MvPolynomial.C (v idx) *
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2) =
          ∑ idx : Fin N, bivToPS (MvPolynomial.C (v idx) *
            (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.1 *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ (eMon idx).1.2) from by
          rw [bivToPS_eq_map, bivToPolyXY_sum]
          exact map_sum (Polynomial.mapRingHom Polynomial.coeToPowerSeries.ringHom) _ _]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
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
        rw [hC, Polynomial.map_C]
        simp [Polynomial.C_mul]
      have hev_sum : (bivToPS p_a).eval μa = ∑ idx : Fin N,
          (Polynomial.C (PowerSeries.C (v idx) * PowerSeries.X ^ (eMon idx).1.1) *
            Polynomial.X ^ (eMon idx).1.2).eval μa := by
        rw [hsum_ps]
        exact map_sum (Polynomial.evalRingHom μa) _ _
      rw [hev_sum, map_sum (PowerSeries.coeff m.1)] at hc0
      rw [← hc0]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      dsimp only [A]
      split_ifs with hle
      · rw [mul_comm, show PowerSeries.coeff (m.1 - (eMon idx).1.1) (μa ^ (eMon idx).1.2) =
            MvPolynomial.eval a (PowerSeries.coeff (m.1 -
              (eMon idx).1.1) (μ₁ ^ (eMon idx).1.2)) from by
          rw [show μa ^ (eMon idx).1.2 = evalRay a (μ₁ ^ (eMon idx).1.2) from
            (map_pow (evalRay a) μ₁ _).symm, evalRay_eq_map, PowerSeries.coeff_map]]
      · simp
    rw [Nat.le_zero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at hker_a
    exact hv_ne (hker_a v (by ext m; exact hv_ker m))

end Papers.arxiv_2402_11915
