module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Zariski Density Criterion (`arXiv:2409.12867`)

This module proves the main Zariski-density criterion from Sections 1 and 3.1 of Vahagn Aslanyan,
*Complex solutions of polynomial equations on the unit circle* (`arXiv:2409.12867`, CC BY 4.0):

1. **Kronecker product-of-roots elimination and global factor selection**: avoiding the
   non-simply-connectedness pitfall of `𝕊₁^d \ R` at `tori.tex:431`, we apply
   `exists_separable_fiber_parametrization` and a companion-matrix Kronecker product elimination
   polynomial `T_l`, factor `T_l` in the `WfDvdMonoid` `(MvPolynomial (Fin d) ℂ)[X]`, avoid all
   nonzero constant-coefficient factors at a chosen basepoint `(z₀, w₀) ∈ V ∩ 𝕊₁^n`, and pass to
   the `starTuple`-invariant connected component `U` of `B ∩ starSet B`.
2. **Repaired Theorem 1.3 (`theorem_1_3_star`, `theorem_1_3_conj_inv`)**: necessary and sufficient
   analytic-algebraic criterion for Zariski density of `V ∩ 𝕊₁^n` in an irreducible `d`-variety
   `V`, requiring `(U ∩ unitTorus d).Nonempty` inside the equivalence, together with algebraicity
   (`isAlgebraicMap_of_graph_subset`).
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry Filter Metric Set Topology

/-! ### Helper infrastructure: Kronecker elimination & conjugate-reciprocal polynomials -/

section KroneckerElimination

private noncomputable def rescaleMonic {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial R :=
  Polynomial.X ^ p.natDegree +
    ∑ i ∈ Finset.range p.natDegree,
      Polynomial.C (p.coeff i * p.leadingCoeff ^ (p.natDegree - 1 - i)) * Polynomial.X ^ i

private lemma rescaleMonic_degree_tail_lt {R : Type*} [CommRing R] (p : Polynomial R) :
    (∑ i ∈ Finset.range p.natDegree,
      Polynomial.C (p.coeff i * p.leadingCoeff ^ (p.natDegree - 1 - i)) *
        Polynomial.X ^ i).degree < (p.natDegree : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe p.natDegree)).2 fun i hi ↦ ?_
  have hik : i < p.natDegree := Finset.mem_range.1 hi
  exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.2 hik)

private lemma rescaleMonic_monic {R : Type*} [CommRing R] (p : Polynomial R) :
    (rescaleMonic p).Monic := by
  rw [rescaleMonic]
  exact Polynomial.monic_X_pow_add (rescaleMonic_degree_tail_lt p)

private lemma rescaleMonic_natDegree {R : Type*} [CommRing R] [Nontrivial R] (p : Polynomial R) :
    (rescaleMonic p).natDegree = p.natDegree := by
  rw [rescaleMonic, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact rescaleMonic_degree_tail_lt p

private lemma eval_rescaleMonic_map {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (p : Polynomial R) (hp : 1 ≤ p.natDegree) (α : K) :
    ((rescaleMonic p).map φ).eval (φ p.leadingCoeff * α) =
      φ p.leadingCoeff ^ (p.natDegree - 1) * (p.map φ).eval α := by
  rw [rescaleMonic, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  change (φ p.leadingCoeff * α) ^ p.natDegree +
      Polynomial.evalRingHom (φ p.leadingCoeff * α)
        (∑ i ∈ Finset.range p.natDegree, _) = _
  rw [map_sum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range p.natDegree) :
      Polynomial.evalRingHom (φ p.leadingCoeff * α)
        (Polynomial.map φ
          (Polynomial.C (p.coeff i * p.leadingCoeff ^ (p.natDegree - 1 - i)) *
            Polynomial.X ^ i)) =
        φ p.leadingCoeff ^ (p.natDegree - 1) * (φ (p.coeff i) * α ^ i) := by
    have hik : i < p.natDegree := Finset.mem_range.1 hi
    simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_C, Polynomial.eval_X, map_mul, map_pow, mul_pow]
    have hpow : p.natDegree - 1 - i + i = p.natDegree - 1 := by omega
    calc φ (p.coeff i) * φ p.leadingCoeff ^ (p.natDegree - 1 - i) *
          (φ p.leadingCoeff ^ i * α ^ i)
        = (φ p.leadingCoeff ^ (p.natDegree - 1 - i) * φ p.leadingCoeff ^ i) *
            (φ (p.coeff i) * α ^ i) := by ring
      _ = φ p.leadingCoeff ^ (p.natDegree - 1 - i + i) * (φ (p.coeff i) * α ^ i) := by
            rw [← pow_add]
      _ = φ p.leadingCoeff ^ (p.natDegree - 1) * (φ (p.coeff i) * α ^ i) := by rw [hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hlead :
      (φ p.leadingCoeff * α) ^ p.natDegree =
        φ p.leadingCoeff ^ (p.natDegree - 1) * (φ p.leadingCoeff * α ^ p.natDegree) := by
    rw [mul_pow]
    have hpow : p.natDegree - 1 + 1 = p.natDegree := by omega
    calc φ p.leadingCoeff ^ p.natDegree * α ^ p.natDegree
        = φ p.leadingCoeff ^ (p.natDegree - 1 + 1) * α ^ p.natDegree := by rw [hpow]
      _ = φ p.leadingCoeff ^ (p.natDegree - 1) * (φ p.leadingCoeff * α ^ p.natDegree) := by
            rw [pow_succ]; ring
  rw [hlead, ← mul_add, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ]
  congr 1
  simp only [Polynomial.leadingCoeff, add_comm]

private lemma exists_eigenvector_of_charpoly_eval_eq_zero {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) {μ : K} (hμ : A.charpoly.eval μ = 0) :
    ∃ v : Fin m → K, v ≠ 0 ∧ A.mulVec v = μ • v := by
  rw [Matrix.eval_charpoly] at hμ
  obtain ⟨v, hv0, hv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.scalar (Fin m) μ - A)).2 hμ
  refine ⟨v, hv0, funext fun i ↦ ?_⟩
  have hi := congrFun hv i
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
    Pi.zero_apply, sub_eq_zero] at hi
  simpa using hi.symm

private lemma exists_prod_root_poly {R : Type*} [CommRing R] [IsDomain R]
    (p q : Polynomial R) (hp : 1 ≤ p.natDegree) (hq : 1 ≤ q.natDegree) :
    ∃ S : Polynomial R, S ≠ 0 ∧
      ∀ (K : Type*) [Field K] (φ : R →+* K) (α β : K),
        (p.map φ).eval α = 0 → (q.map φ).eval β = 0 → (S.map φ).eval (α * β) = 0 := by
  let p' := rescaleMonic p
  let q' := rescaleMonic q
  have hp'_mon : p'.Monic := rescaleMonic_monic p
  have hq'_mon : q'.Monic := rescaleMonic_monic q
  have hp'_deg : p'.degree = (p.natDegree : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp'_mon.ne_zero, rescaleMonic_natDegree p]
  have hq'_deg : q'.degree = (q.natDegree : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq'_mon.ne_zero, rescaleMonic_natDegree q]
  let M₁ : Matrix (Fin p.natDegree) (Fin p.natDegree) R := PaperLib.Matrix.companion p.natDegree p'
  let M₂ : Matrix (Fin q.natDegree) (Fin q.natDegree) R := PaperLib.Matrix.companion q.natDegree q'
  let P : Polynomial R := (Matrix.kronecker M₁ M₂).charpoly
  have hP_deg : P.natDegree = p.natDegree * q.natDegree := by
    simp [P, Matrix.charpoly_natDegree_eq_dim]
  let c : R := p.leadingCoeff * q.leadingCoeff
  have hc0 : c ≠ 0 := mul_ne_zero
    (Polynomial.leadingCoeff_ne_zero.2 fun h0 ↦ by simp [h0] at hp)
    (Polynomial.leadingCoeff_ne_zero.2 fun h0 ↦ by simp [h0] at hq)
  let S : Polynomial R := P.comp (Polynomial.C c * Polynomial.X)
  refine ⟨S, ?_, ?_⟩
  · have hcx_deg : (Polynomial.C c * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X c hc0
    have hS_deg : S.natDegree = p.natDegree * q.natDegree := by
      dsimp only [S]
      rw [Polynomial.natDegree_comp, hP_deg, hcx_deg, mul_one]
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hS_deg
    have hpos : 0 < p.natDegree * q.natDegree := Nat.mul_pos hp hq
    omega
  · intro K _ φ α β hα hβ
    dsimp only [S]
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hPmap : P.map φ = (Matrix.kronecker (M₁.map φ) (M₂.map φ)).charpoly := by
      dsimp only [P]
      rw [← Matrix.charpoly_map]
      congr 1
      ext i j
      simp [Matrix.kroneckerMap_apply]
    rw [hPmap]
    have hM₁_cp : (M₁.map φ).charpoly = p'.map φ := by
      rw [Matrix.charpoly_map, PaperLib.Matrix.charpoly_companion hp'_mon hp'_deg]
    have hM₂_cp : (M₂.map φ).charpoly = q'.map φ := by
      rw [Matrix.charpoly_map, PaperLib.Matrix.charpoly_companion hq'_mon hq'_deg]
    have hα' : (M₁.map φ).charpoly.eval (φ p.leadingCoeff * α) = 0 := by
      rw [hM₁_cp, eval_rescaleMonic_map φ p hp α, hα, mul_zero]
    have hβ' : (M₂.map φ).charpoly.eval (φ q.leadingCoeff * β) = 0 := by
      rw [hM₂_cp, eval_rescaleMonic_map φ q hq β, hβ, mul_zero]
    obtain ⟨v₁, hv₁0, hv₁⟩ := exists_eigenvector_of_charpoly_eval_eq_zero (M₁.map φ) hα'
    obtain ⟨v₂, hv₂0, hv₂⟩ := exists_eigenvector_of_charpoly_eval_eq_zero (M₂.map φ) hβ'
    let w : Fin p.natDegree × Fin q.natDegree → K := fun ij ↦ v₁ ij.1 * v₂ ij.2
    have hw0 : w ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv₁0
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv₂0
      exact Function.ne_iff.2 ⟨(i₀, j₀), mul_ne_zero hi₀ hj₀⟩
    have hw_eig : (Matrix.kronecker (M₁.map φ) (M₂.map φ)).mulVec w =
        (φ c * (α * β)) • w := by
      have hmul := Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hv₁ hv₂
      have hsc : (φ p.leadingCoeff * α) * (φ q.leadingCoeff * β) = φ c * (α * β) := by
        simp only [c, map_mul]; ring
      simpa [w, hsc] using hmul
    rw [Matrix.eval_charpoly]
    refine (Matrix.exists_mulVec_eq_zero_iff
      (M := Matrix.scalar (Fin p.natDegree × Fin q.natDegree) (φ c * (α * β)) -
        Matrix.kronecker (M₁.map φ) (M₂.map φ))).1 ⟨w, hw0, ?_⟩
    rw [Matrix.sub_mulVec, hw_eig]
    ext ij
    simp [Matrix.scalar_apply]

end KroneckerElimination

/-! ### Conjugate-reciprocal denominator clearing and analytic zero-product lemmas -/

section ConjRecipAndAnalytic

private lemma coordProj_append {n d : ℕ} (hd : d ≤ n) (z : Fin d → ℂ) (w : Fin (n - d) → ℂ) :
    coordProj (Fin.castLE hd)
      (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) = z := by
  ext i
  rw [coordProj_apply]
  have hcast :
      ((Fin.castLE hd i).cast (Nat.add_sub_of_le hd).symm) = Fin.castAdd (n - d) i := by
    ext; simp
  rw [hcast, Fin.append_left]

private lemma append_mem_unitTorus_iff {n d : ℕ} (hd : d ≤ n) (z : Fin d → ℂ)
    (w : Fin (n - d) → ℂ) :
    (fun j : Fin n ↦ (Fin.append z w) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ unitTorus n ↔
      z ∈ unitTorus d ∧ w ∈ unitTorus (n - d) := by
  rw [mem_unitTorus_iff, mem_unitTorus_iff, mem_unitTorus_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun l ↦ ?_⟩
    · have hi := h (Fin.castLE hd i)
      have hcast :
          ((Fin.castLE hd i).cast (Nat.add_sub_of_le hd).symm) = Fin.castAdd (n - d) i := by
        ext; simp
      rwa [hcast, Fin.append_left] at hi
    · have hl := h ⟨d + l.1, by omega⟩
      have hcast :
          ((⟨d + l.1, by omega⟩ : Fin n).cast (Nat.add_sub_of_le hd).symm) =
            Fin.natAdd d l := by
        ext; simp
      rwa [hcast, Fin.append_right] at hl
  · rintro ⟨hz, hw⟩ j
    by_cases hj : j.1 < d
    · have hcast :
          (j.cast (Nat.add_sub_of_le hd).symm) = Fin.castAdd (n - d) ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hcast, Fin.append_left]
      exact hz ⟨j.1, hj⟩
    · have hcast :
          (j.cast (Nat.add_sub_of_le hd).symm) = Fin.natAdd d ⟨j.1 - d, by omega⟩ := by
        ext; simp; omega
      rw [hcast, Fin.append_right]
      exact hw ⟨j.1 - d, by omega⟩

private noncomputable def conjMvPolyHom {σ : Type*} :
    MvPolynomial σ ℂ →+* MvPolynomial σ ℂ where
  toFun := MvPolynomial.map (starRingEnd ℂ)
  map_one' := by simp
  map_mul' p q := by simp
  map_zero' := by simp
  map_add' p q := by simp

private noncomputable def invClearMvPoly {d : ℕ} (N : ℕ) (r : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ :=
  ∑ m ∈ r.support, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ N - m i)
    (r.coeff m)

private lemma coord_le_totalDegree {d : ℕ} {r : MvPolynomial (Fin d) ℂ}
    {m : Fin d →₀ ℕ} (hm : m ∈ r.support) (i : Fin d) :
    m i ≤ r.totalDegree := by
  have h1 : m i ≤ m.sum fun _ e ↦ e := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact h1.trans (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)

private lemma eval_invClearMvPoly {d : ℕ} {N : ℕ} {r : MvPolynomial (Fin d) ℂ}
    (hN : r.totalDegree ≤ N) {z : Fin d → ℂ} (hz : z ∈ nonzeroTorus d) :
    MvPolynomial.eval z (invClearMvPoly N r) =
      (∏ i : Fin d, z i ^ N) * MvPolynomial.eval (invTuple z) r := by
  rw [mem_nonzeroTorus_iff] at hz
  rw [invClearMvPoly, map_sum]
  have hsum_r : MvPolynomial.eval (invTuple z) r =
      ∑ m ∈ r.support, r.coeff m * ∏ i : Fin d, (invTuple z i) ^ (m i) := by
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hsum_r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod : ∏ i : Fin d,
      z i ^ ((Finsupp.equivFunOnFinite.symm fun i ↦ N - m i) i) =
      (∏ i : Fin d, z i ^ N) * ∏ i : Fin d, (invTuple z i) ^ (m i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmi : m i ≤ N := (coord_le_totalDegree hm i).trans hN
    have hpow : N - m i + m i = N := Nat.sub_add_cancel hmi
    have hsub : (Finsupp.equivFunOnFinite.symm fun j ↦ N - m j) i = N - m i :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j ↦ N - m j)) i
    rw [hsub, invTuple_apply, inv_pow,
      eq_mul_inv_iff_mul_eq₀ (pow_ne_zero (m i) (hz i)), ← pow_add, hpow]
  rw [hprod]
  ring

private lemma invClearMvPoly_ne_zero {d : ℕ} {N : ℕ} {r : MvPolynomial (Fin d) ℂ}
    (hr : r ≠ 0) (hN : r.totalDegree ≤ N) : invClearMvPoly N r ≠ 0 := by
  intro h0
  have hvan : ∀ w ∈ unitTorus d, MvPolynomial.eval w r = 0 := by
    intro w hw
    have hw0 : w ∈ nonzeroTorus d := unitTorus_subset_nonzeroTorus d hw
    have hinv_mem : invTuple w ∈ nonzeroTorus d := invTuple_mem_nonzeroTorus_iff.2 hw0
    have hev := congrArg (MvPolynomial.eval (invTuple w)) h0
    rw [map_zero, eval_invClearMvPoly hN hinv_mem, invTuple_invTuple] at hev
    rw [mem_nonzeroTorus_iff] at hinv_mem
    have hprod_ne : (∏ i : Fin d, (invTuple w i) ^ N) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero N (hinv_mem i)
    exact (mul_eq_zero.1 hev).resolve_left hprod_ne
  have hr0 : r = 0 := eval_eq_zero_of_pi_infinite (fun _ ↦ infinite_unitCircle) r
    fun w hw ↦ hvan w (mem_unitTorus_iff.2 fun i ↦ hw i (Set.mem_univ i))
  exact hr hr0

private noncomputable def conjRecipPoly {d : ℕ}
    (p : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Polynomial (MvPolynomial (Fin d) ℂ) × ℕ :=
  let qraw := p.map conjMvPolyHom
  let N := qraw.support.sup fun k ↦ (qraw.coeff k).totalDegree
  (∑ k ∈ Finset.range (qraw.natDegree + 1),
    Polynomial.C (invClearMvPoly N (qraw.coeff k)) * Polynomial.X ^ k, N)

private lemma conjRecipPoly_natDegree {d : ℕ} (p : Polynomial (MvPolynomial (Fin d) ℂ))
    (hp : 1 ≤ p.natDegree) :
    (conjRecipPoly p).1.natDegree = p.natDegree := by
  dsimp only [conjRecipPoly]
  set qraw := p.map conjMvPolyHom
  set N := qraw.support.sup fun k ↦ (qraw.coeff k).totalDegree
  have hinj : Function.Injective (conjMvPolyHom (σ := Fin d)) := fun _ _ h ↦
    MvPolynomial.map_injective _ (starRingEnd ℂ).injective h
  have hdeg_qraw : qraw.natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective hinj _
  have hqraw_ne : qraw ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg_qraw
    omega
  have hlead_ne : qraw.coeff qraw.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hqraw_ne
  have hlead_mem : qraw.natDegree ∈ qraw.support :=
    Polynomial.mem_support_iff.2 hlead_ne
  have hlead_N : (qraw.coeff qraw.natDegree).totalDegree ≤ N :=
    Finset.le_sup (f := fun k ↦ (qraw.coeff k).totalDegree) hlead_mem
  have hclear_ne : invClearMvPoly N (qraw.coeff qraw.natDegree) ≠ 0 :=
    invClearMvPoly_ne_zero hlead_ne hlead_N
  rw [Finset.sum_range_succ, add_comm]
  have htail_lt : (∑ k ∈ Finset.range qraw.natDegree,
      Polynomial.C (invClearMvPoly N (qraw.coeff k)) * Polynomial.X ^ k).degree <
      (qraw.natDegree : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe qraw.natDegree)).2 fun k hk ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le k _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  have hhead_deg : (Polynomial.C (invClearMvPoly N (qraw.coeff qraw.natDegree)) *
      Polynomial.X ^ qraw.natDegree).degree = (qraw.natDegree : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul_X_pow _ hclear_ne]
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (htail_lt.trans_eq hhead_deg.symm),
    Polynomial.natDegree_C_mul_X_pow qraw.natDegree _ hclear_ne, hdeg_qraw]

private lemma eval_conjRecipPoly {d : ℕ} (p : Polynomial (MvPolynomial (Fin d) ℂ))
    {z : Fin d → ℂ} (hz : z ∈ nonzeroTorus d) (β : ℂ) :
    ((conjRecipPoly p).1.map (MvPolynomial.eval z)).eval β =
      (∏ i : Fin d, z i ^ (conjRecipPoly p).2) *
        starRingEnd ℂ ((p.map (MvPolynomial.eval (starTuple z))).eval (starRingEnd ℂ β)) := by
  dsimp only [conjRecipPoly]
  set qraw := p.map conjMvPolyHom
  set N := qraw.support.sup fun k ↦ (qraw.coeff k).totalDegree
  rw [Polynomial.map_sum]
  change Polynomial.evalRingHom β (∑ k ∈ Finset.range (qraw.natDegree + 1), _) = _
  rw [map_sum]
  have hterm (k : ℕ) (_ : k ∈ Finset.range (qraw.natDegree + 1)) :
      Polynomial.evalRingHom β
        (Polynomial.map (MvPolynomial.eval z)
          (Polynomial.C (invClearMvPoly N (qraw.coeff k)) * Polynomial.X ^ k)) =
        (∏ i : Fin d, z i ^ N) *
          (starRingEnd ℂ (MvPolynomial.eval (starTuple z) (p.coeff k)) * β ^ k) := by
    simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases hck : qraw.coeff k = 0
    · have hpck : p.coeff k = 0 := by
        rw [Polynomial.coeff_map] at hck
        exact (injective_iff_map_eq_zero _).1
          (MvPolynomial.map_injective _ (starRingEnd ℂ).injective) _ hck
      simp [invClearMvPoly, hck, hpck]
    · have hk_mem : k ∈ qraw.support := Polynomial.mem_support_iff.2 hck
      rw [eval_invClearMvPoly (Finset.le_sup (f := fun j ↦ (qraw.coeff j).totalDegree) hk_mem) hz]
      have hconj_ev : MvPolynomial.eval (invTuple z) (qraw.coeff k) =
          starRingEnd ℂ (MvPolynomial.eval (starTuple z) (p.coeff k)) := by
        dsimp only [qraw]
        rw [Polynomial.coeff_map]
        change MvPolynomial.eval (invTuple z) (MvPolynomial.map (starRingEnd ℂ) (p.coeff k)) = _
        rw [← conjMvPoly_def, eval_conjMvPoly, ← starTuple_eq_conjTuple_invTuple]
      rw [hconj_ev, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hinj : Function.Injective (conjMvPolyHom (σ := Fin d)) := fun _ _ h ↦
    MvPolynomial.map_injective _ (starRingEnd ℂ).injective h
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Complex.conj_conj]

private lemma analyticOnNhd_eqOn_zero_of_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU_open : IsOpen U) (hU_pre : IsPreconnected U) {f g : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : ∀ z ∈ U, f z * g z = 0) :
    Set.EqOn f 0 U ∨ Set.EqOn g 0 U := by
  by_cases hf0 : Set.EqOn f 0 U
  · exact Or.inl hf0
  · refine Or.inr ?_
    obtain ⟨z₀, hz₀U, hfz₀⟩ := by
      simpa [Set.EqOn] using hf0
    have hf_cont : ContinuousAt f z₀ := (hf z₀ hz₀U).continuousAt
    have hnhds : ∀ᶠ z in nhds z₀, z ∈ U ∧ f z ≠ 0 :=
      Filter.eventually_and.2 ⟨hU_open.mem_nhds hz₀U, hf_cont.eventually_ne hfz₀⟩
    have hg_ev : g =ᶠ[nhds z₀] 0 := hnhds.mono fun z ⟨hzU, hfz⟩ ↦
      (mul_eq_zero.1 (hfg z hzU)).resolve_left hfz
    exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU_pre hz₀U hg_ev

private lemma analyticOnNhd_list_prod {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (φ : α → E → ℂ) (L : List α) (hφ : ∀ a ∈ L, AnalyticOnNhd ℂ (φ a) U) :
    AnalyticOnNhd ℂ (fun z ↦ (L.map fun a ↦ φ a z).prod) U := by
  induction L with
  | nil => simpa using analyticOnNhd_const
  | cons a t ih =>
    have ha : AnalyticOnNhd ℂ (φ a) U := hφ a List.mem_cons_self
    have ht : AnalyticOnNhd ℂ (fun z ↦ (t.map fun b ↦ φ b z).prod) U :=
      ih fun b hb ↦ hφ b (List.mem_cons_of_mem a hb)
    simpa using ha.mul ht

private lemma exists_eqOn_zero_of_list_prod_eqOn_zero {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU_open : IsOpen U)
    (hU_pre : IsPreconnected U) (hU_ne : U.Nonempty) (φ : α → E → ℂ) (L : List α)
    (hφ : ∀ a ∈ L, AnalyticOnNhd ℂ (φ a) U)
    (hprod : ∀ z ∈ U, (L.map fun a ↦ φ a z).prod = 0) :
    ∃ a ∈ L, Set.EqOn (φ a) 0 U := by
  induction L with
  | nil =>
    obtain ⟨z₀, hz₀⟩ := hU_ne
    have h1 := hprod z₀ hz₀
    simp at h1
  | cons a t ih =>
    have ha_an : AnalyticOnNhd ℂ (φ a) U := hφ a List.mem_cons_self
    have ht_an : AnalyticOnNhd ℂ (fun z ↦ (t.map fun b ↦ φ b z).prod) U :=
      analyticOnNhd_list_prod φ t fun b hb ↦ hφ b (List.mem_cons_of_mem a hb)
    have hmul : ∀ z ∈ U, φ a z * (t.map fun b ↦ φ b z).prod = 0 := fun z hz ↦ by
      simpa using hprod z hz
    rcases analyticOnNhd_eqOn_zero_of_mul hU_open hU_pre ha_an ht_an hmul with ha0 | ht0
    · exact ⟨a, List.mem_cons_self, ha0⟩
    · obtain ⟨b, hbL, hb0⟩ := ih (fun c hc ↦ hφ c (List.mem_cons_of_mem a hc)) ht0
      exact ⟨b, List.mem_cons_of_mem a hbL, hb0⟩

private noncomputable def polyToMvSnoc {d : ℕ} (q : Polynomial (MvPolynomial (Fin d) ℂ)) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  q.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last d))

private lemma eval_polyToMvSnoc {d : ℕ} (q : Polynomial (MvPolynomial (Fin d) ℂ))
    (z : Fin d → ℂ) (w : ℂ) :
    MvPolynomial.eval (Fin.snoc z w) (polyToMvSnoc q) =
      (q.map (MvPolynomial.eval z)).eval w := by
  rw [polyToMvSnoc, Polynomial.eval_map, Polynomial.hom_eval₂]
  have hleft : (MvPolynomial.eval (Fin.snoc z w)).comp
      (MvPolynomial.rename Fin.castSucc).toRingHom = MvPolynomial.eval z := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have hright : MvPolynomial.eval (Fin.snoc z w) (MvPolynomial.X (Fin.last d)) = w := by simp
  rw [hleft, hright]

private lemma polyToMvSnoc_ne_zero {d : ℕ} {q : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hq : q ≠ 0) : polyToMvSnoc q ≠ 0 := by
  intro h0
  have hmap0 : ∀ z : Fin d → ℂ, q.map (MvPolynomial.eval z) = 0 := fun z ↦ by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun w _ ↦ ?_)
    change (q.map (MvPolynomial.eval z)).IsRoot w
    rw [Polynomial.IsRoot.def, ← eval_polyToMvSnoc, h0, map_zero]
  apply hq
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  refine eval_eq_zero_of_pi_infinite (fun _ ↦ infinite_unitCircle) (q.coeff k) fun z _ ↦ ?_
  have hk := congrArg (fun f : Polynomial ℂ ↦ f.coeff k) (hmap0 z)
  simpa [Polynomial.coeff_map] using hk

private lemma analyticOnNhd_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    AnalyticOnNhd ℂ (fun z : Fin d → ℂ ↦ MvPolynomial.eval z p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro z _
    simpa only [MvPolynomial.eval_C] using analyticAt_const (v := c)
  | add p q hp hq =>
    intro z hz
    have heq : (fun z ↦ MvPolynomial.eval z (p + q)) =
        (fun z ↦ MvPolynomial.eval z p) + (fun z ↦ MvPolynomial.eval z q) :=
      funext fun w ↦ map_add _ _ _
    rw [heq]
    exact (hp z hz).add (hq z hz)
  | mul_X p i hp =>
    intro z hz
    have heq : (fun z ↦ MvPolynomial.eval z (p * MvPolynomial.X i)) =
        (fun z ↦ MvPolynomial.eval z p) *
          ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i) :=
      funext fun w ↦ by
        rw [Pi.mul_apply, ContinuousLinearMap.proj_apply, map_mul, MvPolynomial.eval_X]
    rw [heq]
    exact (hp z hz).mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).analyticAt z)

private lemma analyticOnNhd_poly_eval {d : ℕ} (q : Polynomial (MvPolynomial (Fin d) ℂ))
    {h : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hh : AnalyticOnNhd ℂ h U) :
    AnalyticOnNhd ℂ (fun z ↦ (q.map (MvPolynomial.eval z)).eval (h z)) U := by
  have heq : (fun z : Fin d → ℂ ↦ (q.map (MvPolynomial.eval z)).eval (h z)) =
      ∑ k ∈ q.support, fun z ↦ MvPolynomial.eval z (q.coeff k) * h z ^ k := by
    ext z
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Finset.sum_apply]
    simp [Polynomial.sum_def]
  rw [heq]
  refine Finset.analyticOnNhd_sum q.support fun k _ ↦ ?_
  exact ((analyticOnNhd_mvPolynomial_eval (q.coeff k)).mono (Set.subset_univ _)).mul (hh.pow k)

end ConjRecipAndAnalytic

/-! ### Zariski density criterion (Theorem 1.3) and algebraicity of holomorphic sections -/

section ZariskiDensityCriterion

private lemma exists_nonzero_constCoeff_mul_eval₂_eq_zero {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (f : Polynomial K) (hf0 : f ≠ 0) {x : L} (hx0 : x ≠ 0)
    (hfx : (f.map φ).eval x = 0) :
    ∃ g : Polynomial K, g ≠ 0 ∧ g.coeff 0 ≠ 0 ∧ (g.map φ).eval x = 0 := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hc0 : f.coeff 0 = 0
    · obtain ⟨h, rfl⟩ := Polynomial.X_dvd_iff.2 hc0
      have hh0 : h ≠ 0 := right_ne_zero_of_mul hf0
      have hh_deg : h.natDegree < n := by
        rw [← hn, Polynomial.natDegree_X_mul hh0]
        exact Nat.lt_succ_self _
      have hhx : (h.map φ).eval x = 0 := by
        rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at hfx
        exact (mul_eq_zero.1 hfx).resolve_left hx0
      exact ih h.natDegree hh_deg h hh0 hhx rfl
    · exact ⟨f, hf0, hc0, hfx⟩

/-- If `V ⊆ ℂ^n` is an irreducible `d`-variety and the projection `pr_{1..d}` to the first `d`
coordinates is dominant, then any subset `S ⊆ V` whose projection `pr_{1..d}(S)` is Zariski
dense in `ℂ^d` is itself Zariski dense in `V`. -/
theorem dense_in_variety_of_proj_zariskiDense {n d : ℕ} (hd : d ≤ n) {V S : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V (Fin.castLE hd)) (hSV : S ⊆ V)
    (hS_proj : MvPolynomial.zariskiClosure ℂ (coordProj (Fin.castLE hd) '' S) = Set.univ) :
    ZariskiDenseIn S V := by
  rw [zariskiDenseIn_iff]
  refine ⟨hSV, fun p hpS x hxV ↦ ?_⟩
  let R := MvPolynomial (Fin d) ℂ
  let I := MvPolynomial.vanishingIdeal ℂ V
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  have hI_prime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      ((isIrreducibleVariety_def V) ▸ hV_irr)
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  let K₀ := FractionRing R
  let L := FractionRing A
  have hdom' : MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (Fin.castLE hd i)) '' V) = Set.univ := by
    simpa [isDominantProj_def, coordProj_def] using hdom
  have hinj : Function.Injective (affineProjPullback V (Fin.castLE hd)) :=
    affineProjPullback_injective_iff.2 hdom'
  let mapKL : K₀ →+* L :=
    IsFractionRing.map (K := K₀) (L := L) (j := (affineProjPullback V (Fin.castLE hd)).toRingHom)
      hinj
  let _ : Algebra K₀ L := mapKL.toAlgebra
  have hfd : FiniteDimensional K₀ L :=
    finiteDimensional_fractionRing_of_dominant
      ((isAlgebraicVariety_def V) ▸ hV_closed) ((isIrreducibleVariety_def V) ▸ hV_irr)
      ((complexDim_def V) ▸ hV_dim) hinj
  let a : A := Ideal.Quotient.mk I p
  by_cases ha0 : a = 0
  · have hpI : p ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 ha0
    simpa [I, MvPolynomial.mem_vanishingIdeal_iff] using hpI x hxV
  · exfalso
    have haL0 : algebraMap A L a ≠ 0 := fun h0 ↦
      ha0 ((IsFractionRing.injective A L) (h0.trans (map_zero _).symm))
    have halg : IsAlgebraic K₀ (algebraMap A L a) :=
      (Algebra.IsIntegral.isIntegral (algebraMap A L a)).isAlgebraic
    obtain ⟨f, hf0, hfev⟩ := halg
    have hfev' : (f.map (algebraMap K₀ L)).eval (algebraMap A L a) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hfev
    obtain ⟨g, _, hgc0, hgev⟩ :=
      exists_nonzero_constCoeff_mul_eval₂_eq_zero (algebraMap K₀ L) f hf0 haL0 hfev'
    choose num denom hdenom hfrac using fun i : Fin (g.natDegree + 1) ↦
      IsFractionRing.div_surjective (A := R) (g.coeff i.1)
    let D : R := ∏ i : Fin (g.natDegree + 1), denom i
    have hD_mem : D ∈ nonZeroDivisors R := prod_mem fun i _ ↦ hdenom i
    let Q : Polynomial R := ∑ i : Fin (g.natDegree + 1),
      Polynomial.C (num i * ∏ j ∈ Finset.univ.erase i, denom j) * Polynomial.X ^ i.1
    have hQ_coeff_sum (m : ℕ) : Q.coeff m =
        ∑ j : Fin (g.natDegree + 1),
          (Polynomial.C (num j * ∏ l ∈ Finset.univ.erase j, denom l) *
            Polynomial.X ^ j.1).coeff m :=
      map_sum (Polynomial.lcoeff R m) _ Finset.univ
    have hQ_map : Q.map (algebraMap R K₀) = Polynomial.C (algebraMap R K₀ D) * g := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k < g.natDegree + 1
      · let i : Fin (g.natDegree + 1) := ⟨k, hk⟩
        have hQ_coeff : Q.coeff i.1 = num i * ∏ j ∈ Finset.univ.erase i, denom j := by
          rw [hQ_coeff_sum]
          rw [Finset.sum_eq_single i
            (fun j _ hj ↦ by
              rw [Polynomial.coeff_C_mul_X_pow]
              split_ifs with h
              · exact absurd (Fin.ext h.symm) hj
              · rfl)
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          rw [Polynomial.coeff_C_mul_X_pow]
          simp only [↓reduceIte]
        rw [show k = i.1 from rfl, hQ_coeff]
        have hDi : D = denom i * ∏ j ∈ Finset.univ.erase i, denom j := by
          dsimp only [D]
          rw [← Finset.mul_prod_erase Finset.univ denom (Finset.mem_univ i)]
        have hd_ne : algebraMap R K₀ (denom i) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hdenom i)
        rw [hDi, map_mul, ← hfrac i, map_mul, map_prod]
        field_simp [hd_ne]
      · have hk_gt : g.natDegree < k := Nat.not_lt.1 hk
        have hg_k : g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt
        have hQ_k : Q.coeff k = 0 := by
          rw [hQ_coeff_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with hj
          · exact absurd (hj ▸ j.2) hk
          · rfl
        rw [hQ_k, hg_k, map_zero, mul_zero]
    have hQc0 : Q.coeff 0 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : Polynomial K₀ ↦ q.coeff 0) hQ_map
      rw [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_C_mul] at h1
      have hDK : algebraMap R K₀ D ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD_mem
      exact (mul_ne_zero hDK hgc0) h1.symm
    let liftQ : MvPolynomial (Fin n) ℂ :=
      Q.eval₂ (MvPolynomial.rename (Fin.castLE hd)).toRingHom p
    have hlift_mk : Ideal.Quotient.mk I liftQ = 0 := by
      have hmk_map : (Ideal.Quotient.mk I).comp (MvPolynomial.rename (Fin.castLE hd)).toRingHom =
          (affineProjPullback V (Fin.castLE hd)).toRingHom := by
        refine RingHom.ext fun r ↦ ?_
        rw [RingHom.comp_apply, affineProjPullback_def]
        rfl
      have hQ_L : (Q.map (affineProjPullback V (Fin.castLE hd)).toRingHom).eval a = 0 := by
        apply IsFractionRing.injective A L
        rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
        have hcomp : (algebraMap A L).comp (affineProjPullback V (Fin.castLE hd)).toRingHom =
            mapKL.comp (algebraMap R K₀) := by
          refine RingHom.ext fun r ↦ ?_
          dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapKL]
          exact (IsLocalization.map_eq _ r).symm
        have hgev' : (g.map mapKL).eval (algebraMap A L a) = 0 := hgev
        rw [hcomp, ← Polynomial.eval_map, ← Polynomial.map_map, hQ_map, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, hgev', mul_zero]
      dsimp only [liftQ]
      rw [Polynomial.hom_eval₂, hmk_map, ← Polynomial.eval_map]
      exact hQ_L
    have hlift_I : liftQ ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hlift_mk
    have hQ0_van : ∀ y ∈ coordProj (Fin.castLE hd) '' S, MvPolynomial.eval y (Q.coeff 0) = 0 := by
      rintro y ⟨s, hsS, rfl⟩
      have hsV : s ∈ V := hSV hsS
      have hs_lift : MvPolynomial.eval s liftQ = 0 := by
        simpa [I, MvPolynomial.mem_vanishingIdeal_iff] using hlift_I s hsV
      have hcomp_s : (MvPolynomial.eval s).comp (MvPolynomial.rename (Fin.castLE hd)).toRingHom =
          MvPolynomial.eval (coordProj (Fin.castLE hd) s) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp [coordProj_apply]
      have hps : MvPolynomial.eval s p = 0 := hpS s hsS
      dsimp only [liftQ] at hs_lift
      rw [Polynomial.hom_eval₂, hcomp_s, hps, Polynomial.eval₂_at_zero] at hs_lift
      exact hs_lift
    have hmem_bot : Q.coeff 0 ∈ MvPolynomial.vanishingIdeal ℂ (coordProj (Fin.castLE hd) '' S) :=
      fun y hy ↦ by simpa [MvPolynomial.aeval_def] using hQ0_van y hy
    have hbot : MvPolynomial.vanishingIdeal ℂ (coordProj (Fin.castLE hd) '' S) = ⊥ :=
      dense_affineZariski_iff_vanishingIdeal_eq_bot.1
        (dense_affineZariski_iff_zariskiClosure_eq_univ.2 hS_proj)
    rw [hbot, Ideal.mem_bot] at hmem_bot
    exact hQc0 hmem_bot

/-- Any holomorphic map `F : U → ℂ^{n-d}` whose graph lies in a `d`-dimensional irreducible
variety `V ⊆ ℂ^n` with dominant projection onto the first `d` coordinates is automatically
algebraic (`tori.tex`, Theorem 1.3 "Moreover, the map `F` is necessarily algebraic"). -/
theorem isAlgebraicMap_of_graph_subset {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V (Fin.castLE hd)) {U : Set (Fin d → ℂ)}
    {F : (Fin d → ℂ) → (Fin (n - d) → ℂ)} (hF_an : AnalyticOnNhd ℂ F U)
    (hF_graph : ∀ z ∈ U,
      (fun j : Fin n ↦ (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V) :
    IsAlgebraicMap F U := by
  have hdom' : MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (Fin.castLE hd i)) '' V) = Set.univ := by
    simpa [isDominantProj_def, coordProj_def] using hdom
  obtain ⟨_, _, _, _, _, _, _, _, Q_alg, _, _, _, _, _, hQ⟩ :=
    exists_separable_fiber_parametrization
      ((isAlgebraicVariety_def V) ▸ hV_closed) ((isIrreducibleVariety_def V) ▸ hV_irr)
      ((complexDim_def V) ▸ hV_dim) hdom'
  rw [isAlgebraicMap_def]
  intro l
  rw [isAlgebraicHolomorphic_def]
  refine ⟨fun z hz ↦ ((ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin (n - d) ↦ ℂ) l).analyticAt (F z)).comp (hF_an z hz), ?_⟩
  let idx : Fin n := ⟨d + l.1, by omega⟩
  obtain ⟨hQ0, hQ_van⟩ := hQ idx
  refine ⟨polyToMvSnoc (Q_alg idx), polyToMvSnoc_ne_zero hQ0, fun z hz ↦ ?_⟩
  rw [eval_polyToMvSnoc]
  let x : Fin n → ℂ := fun j ↦ (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hd).symm)
  have hxV : x ∈ V := hF_graph z hz
  have hx_proj : (fun i : Fin d ↦ x (Fin.castLE hd i)) = z := by
    rw [← coordProj_def]
    exact coordProj_append hd z (F z)
  have hx_idx : x idx = F z l := by
    have hcast :
        (idx.cast (Nat.add_sub_of_le hd).symm) = Fin.natAdd d l := by
      ext; simp [idx]
    simp [x, hcast, Fin.append_right]
  have hv := hQ_van x hxV
  rwa [hx_proj, hx_idx] at hv

/-- Theorem 1.3 (`tori.tex`, `thm: V = graph alg map`), repaired `U ∩ U*` formulation with the
sharp non-emptiness condition `(U ∩ 𝕊₁^d).Nonempty` inside the equivalence. -/
theorem theorem_1_3_star {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V (Fin.castLE hd)) :
    ZariskiDenseIn (V ∩ unitTorus n) V ↔
      ∃ (U : Set (Fin d → ℂ)) (F : (Fin d → ℂ) → (Fin (n - d) → ℂ)),
        IsOpen U ∧ U ⊆ nonzeroTorus d ∧ (U ∩ unitTorus d).Nonempty ∧
        AnalyticOnNhd ℂ F U ∧
        (∀ z ∈ U,
          (fun j : Fin n ↦ (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V) ∧
        (∀ z ∈ U ∩ starSet U, ∀ l : Fin (n - d),
          starRingEnd ℂ (F z l) * F (starTuple z) l = 1) := by
  constructor
  · intro hdense
    have hdom' :
        MvPolynomial.zariskiClosure ℂ ((fun x i ↦ x (Fin.castLE hd i)) '' V) = Set.univ := by
      simpa [isDominantProj_def, coordProj_def] using hdom
    obtain ⟨D_all, _, _, _, _, _, _, _, Q_alg, _, _, _, _, _, hQ⟩ :=
      exists_separable_fiber_parametrization
        ((isAlgebraicVariety_def V) ▸ hV_closed) ((isIrreducibleVariety_def V) ▸ hV_irr)
        ((complexDim_def V) ▸ hV_dim) hdom'
    have hQ_deg (l : Fin (n - d)) : 1 ≤ (Q_alg ⟨d + l.1, by omega⟩).natDegree := by
      by_contra hlt
      have h0 : (Q_alg ⟨d + l.1, by omega⟩).natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 h0
      have hc0 : c ≠ 0 := fun hc0 ↦ (hQ ⟨d + l.1, by omega⟩).1 (by rw [← hc, hc0, map_zero])
      have hc_van : ∀ y ∈ (fun x i ↦ x (Fin.castLE hd i)) '' V, MvPolynomial.eval y c = 0 := by
        rintro y ⟨x, hxV, rfl⟩
        have hv := (hQ ⟨d + l.1, by omega⟩).2 x hxV
        simpa [← hc] using hv
      have hc_bot : c ∈ MvPolynomial.vanishingIdeal ℂ
          ((fun x i ↦ x (Fin.castLE hd i)) '' V) := fun y hy ↦ by
        simpa [MvPolynomial.aeval_def] using hc_van y hy
      have hbot : MvPolynomial.vanishingIdeal ℂ
          ((fun x i ↦ x (Fin.castLE hd i)) '' V) = ⊥ :=
        dense_affineZariski_iff_vanishingIdeal_eq_bot.1
          (dense_affineZariski_iff_zariskiClosure_eq_univ.2 hdom')
      rw [hbot, Ideal.mem_bot] at hc_bot
      exact hc0 hc_bot
    let buildT (l : Fin (n - d)) := by
      let p := Q_alg ⟨d + l.1, by omega⟩
      let q := (conjRecipPoly p).1
      have hq_deg : 1 ≤ q.natDegree := by
        rw [conjRecipPoly_natDegree p (hQ_deg l)]
        exact hQ_deg l
      exact Classical.choose (exists_prod_root_poly p q (hQ_deg l) hq_deg)
    have hbuildT_spec (l : Fin (n - d)) :
        buildT l ≠ 0 ∧
        ∀ (z : Fin d → ℂ) (α β : ℂ),
          ((Q_alg ⟨d + l.1, by omega⟩).map (MvPolynomial.eval z)).eval α = 0 →
          ((conjRecipPoly (Q_alg ⟨d + l.1, by omega⟩)).1.map (MvPolynomial.eval z)).eval β = 0 →
          ((buildT l).map (MvPolynomial.eval z)).eval (α * β) = 0 := by
      let p := Q_alg ⟨d + l.1, by omega⟩
      let q := (conjRecipPoly p).1
      have hq_deg : 1 ≤ q.natDegree := by
        rw [conjRecipPoly_natDegree p (hQ_deg l)]
        exact hQ_deg l
      obtain ⟨hS0, hS⟩ := Classical.choose_spec (exists_prod_root_poly p q (hQ_deg l) hq_deg)
      exact ⟨hS0, fun z α β ↦ hS ℂ (MvPolynomial.eval z) α β⟩
    let T (l : Fin (n - d)) : Polynomial (MvPolynomial (Fin d) ℂ) :=
      (buildT l).comp (Polynomial.X + 1)
    have hT_ne (l : Fin (n - d)) : T l ≠ 0 := by
      intro h0
      have hback := congrArg (fun p : Polynomial (MvPolynomial (Fin d) ℂ) ↦
        p.comp (Polynomial.X - 1)) h0
      rw [Polynomial.zero_comp] at hback
      have hcomp : ((buildT l).comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = buildT l := by
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
          sub_add_cancel, Polynomial.comp_X]
      rw [show T l = (buildT l).comp (Polynomial.X + 1) from rfl, hcomp] at hback
      exact (hbuildT_spec l).1 hback
    have hf_ex (l : Fin (n - d)) := WfDvdMonoid.exists_factors (T l) (hT_ne l)
    let f (l : Fin (n - d)) := Classical.choose (hf_ex l)
    have hf_spec (l : Fin (n - d)) :
        (∀ b ∈ f l, Irreducible b) ∧ Associated (f l).prod (T l) :=
      Classical.choose_spec (hf_ex l)
    let badCoeff (l : Fin (n - d)) : MvPolynomial (Fin d) ℂ :=
      ((f l).map fun b ↦ if b.coeff 0 = 0 then 1 else b.coeff 0).prod
    have hbad_ne (l : Fin (n - d)) : badCoeff l ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      rw [Multiset.mem_map] at h0
      obtain ⟨b, _, hb0⟩ := h0
      by_cases hc : b.coeff 0 = 0
      · simp [hc] at hb0
      · simp [hc] at hb0
    let Z_bad : MvPolynomial (Fin d) ℂ := ∏ l : Fin (n - d), badCoeff l
    have hZ_bad_ne : Z_bad ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ ↦ hbad_ne l
    obtain ⟨W, hW_closed, hW_dim, hW_br⟩ :=
      fact_algMaps_first hd hV_closed hV_irr hV_dim hdom
    have hW_ne_univ : W ≠ Set.univ := by
      intro hW_eq
      have hdim_univ : @topologicalKrullDim {z // z ∈ (Set.univ : Set (Fin d → ℂ))}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin d))) =
          (d : WithBot ℕ∞) := by
        let _ : TopologicalSpace (Fin d → ℂ) := affineZariskiTopology ℂ (Fin d)
        have h1 : @topologicalKrullDim {z // z ∈ (Set.univ : Set (Fin d → ℂ))} _ =
            @topologicalKrullDim (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) :=
          (Homeomorph.Set.univ (Fin d → ℂ)).isHomeomorph.topologicalKrullDim_eq
        rw [h1, topologicalKrullDim_affineZariski_eq]
        simp
      rw [complexDim_def, hW_eq, hdim_univ] at hW_dim
      exact lt_irrefl _ hW_dim
    have hW_van_ne : MvPolynomial.vanishingIdeal ℂ W ≠ ⊥ := by
      intro hbot
      apply hW_ne_univ
      have hcl : MvPolynomial.zariskiClosure ℂ W = W :=
        isClosed_affineZariski_iff_zariskiClosure.1 hW_closed
      rw [← hcl, MvPolynomial.zariskiClosure_apply, hbot, MvPolynomial.zeroLocus_bot,
        Set.top_eq_univ]
    obtain ⟨D_W, hD_W_mem, hD_W_ne⟩ : ∃ D_W ∈ MvPolynomial.vanishingIdeal ℂ W, D_W ≠ 0 := by
      by_contra hnone
      apply hW_van_ne
      rw [eq_bot_iff]
      intro p hp
      by_contra hp0
      exact hnone ⟨p, hp, hp0⟩
    have hDZ_ne : D_W * Z_bad ≠ 0 := mul_ne_zero hD_W_ne hZ_bad_ne
    have hinj : Function.Injective (affineProjPullback V (Fin.castLE hd)) :=
      affineProjPullback_injective_iff.2 hdom'
    have hDZ_pull : affineProjPullback V (Fin.castLE hd) (D_W * Z_bad) ≠ 0 :=
      mt ((injective_iff_map_eq_zero _).1 hinj (D_W * Z_bad)) hDZ_ne
    have hDZ_nvan : ¬ ∀ x ∈ V ∩ unitTorus n,
        MvPolynomial.eval (coordProj (Fin.castLE hd) x) (D_W * Z_bad) = 0 := by
      intro hvan
      have hvanV : ∀ x ∈ V, MvPolynomial.eval x (MvPolynomial.rename (Fin.castLE hd)
          (D_W * Z_bad)) = 0 :=
        (zariskiDenseIn_iff.1 hdense).2 _ fun x hx ↦ by
          rw [MvPolynomial.eval_rename]
          change MvPolynomial.eval (fun i ↦ x (Fin.castLE hd i)) (D_W * Z_bad) = 0
          rw [← coordProj_def]
          exact hvan x hx
      apply hDZ_pull
      rw [affineProjPullback_def]
      change Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      intro x hxV
      simpa [MvPolynomial.aeval_def] using hvanV x hxV
    push Not at hDZ_nvan
    obtain ⟨x₀, ⟨hx₀V, hx₀T⟩, hx₀_ne⟩ := hDZ_nvan
    let z₀ : Fin d → ℂ := coordProj (Fin.castLE hd) x₀
    let w₀ : Fin (n - d) → ℂ := fun l ↦ x₀ ⟨d + l.1, by omega⟩
    have hx₀_app :
        (fun j : Fin n ↦ (Fin.append z₀ w₀) (j.cast (Nat.add_sub_of_le hd).symm)) = x₀ := by
      ext j
      by_cases hj : j.1 < d
      · have hcast :
            (j.cast (Nat.add_sub_of_le hd).symm) = Fin.castAdd (n - d) ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hcast, Fin.append_left]
        dsimp only [z₀]
        rw [coordProj_apply]
        congr 1
      · have hcast :
            (j.cast (Nat.add_sub_of_le hd).symm) = Fin.natAdd d ⟨j.1 - d, by omega⟩ := by
          ext; simp; omega
        rw [hcast, Fin.append_right]
        dsimp only [w₀]
        congr 1
        exact Fin.ext (by simp; omega)
    have hz₀T : z₀ ∈ unitTorus d := ((append_mem_unitTorus_iff hd z₀ w₀).1 (hx₀_app.symm ▸ hx₀T)).1
    have hw₀T : w₀ ∈ unitTorus (n - d) :=
      ((append_mem_unitTorus_iff hd z₀ w₀).1 (hx₀_app.symm ▸ hx₀T)).2
    rw [map_mul, mul_ne_zero_iff] at hx₀_ne
    obtain ⟨hz₀_DW, hz₀_Zbad⟩ := hx₀_ne
    let O : Set (Fin d → ℂ) := nonzeroTorus d ∩ {z | MvPolynomial.eval z D_W ≠ 0}
    have hO_open : IsOpen O := by
      refine (isOpen_nonzeroTorus d).inter ?_
      have hcont : Continuous (fun z : Fin d → ℂ ↦ MvPolynomial.eval z D_W) :=
        continuousOn_univ.1 (analyticOnNhd_mvPolynomial_eval D_W).continuousOn
      exact isOpen_ne.preimage hcont
    have hz₀O : z₀ ∈ O := ⟨unitTorus_subset_nonzeroTorus d hz₀T, hz₀_DW⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hO_open z₀ hz₀O
    let B : Set (Fin d → ℂ) := Metric.ball z₀ r
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_sc : SimplyConnectedSpace B :=
      ((convex_ball z₀ r).isSimplyConnected ⟨z₀, Metric.mem_ball_self hr_pos⟩).simplyConnectedSpace
    have hB_disj : Disjoint B W := by
      rw [Set.disjoint_left]
      intro z hzB hzW
      have hz_ne := (hr_sub hzB).2
      have hz_eq : MvPolynomial.eval z D_W = 0 := by
        simpa [MvPolynomial.aeval_def] using hD_W_mem z hzW
      exact hz_ne hz_eq
    obtain ⟨F_br, hF_alg, _, hF_fib⟩ := hW_br B hB_open hB_sc hB_disj
    have hw₀_fib : ∃ k, F_br k z₀ = w₀ :=
      (hF_fib z₀ (Metric.mem_ball_self hr_pos) w₀).1 (hx₀_app.symm ▸ hx₀V)
    obtain ⟨k₀, hk₀⟩ := hw₀_fib
    let F := F_br k₀
    let U : Set (Fin d → ℂ) := connectedComponentIn (B ∩ starSet B) z₀
    have hBS_open : IsOpen (B ∩ starSet B) := hB_open.inter (isOpen_starSet hB_open)
    have hz₀BS : z₀ ∈ B ∩ starSet B := by
      refine ⟨Metric.mem_ball_self hr_pos, ?_⟩
      rw [mem_starSet_iff, starTuple_eq_self_of_mem_unitTorus hz₀T]
      exact ⟨unitTorus_subset_nonzeroTorus d hz₀T, Metric.mem_ball_self hr_pos⟩
    have hU_open : IsOpen U := hBS_open.connectedComponentIn
    have hU_pre : IsPreconnected U := isPreconnected_connectedComponentIn
    have hU_sub_BS : U ⊆ B ∩ starSet B := connectedComponentIn_subset (B ∩ starSet B) z₀
    have hU_sub_B : U ⊆ B := hU_sub_BS.trans Set.inter_subset_left
    have hU_sub_nz : U ⊆ nonzeroTorus d := fun z hzU ↦ (hr_sub (hU_sub_B hzU)).1
    have hz₀U : z₀ ∈ U := mem_connectedComponentIn hz₀BS
    have hU_star_sub : starTuple '' U ⊆ U := by
      refine (hU_pre.image starTuple
        ((continuousOn_starTuple d).mono hU_sub_nz)).subset_connectedComponentIn
        ⟨z₀, hz₀U, starTuple_eq_self_of_mem_unitTorus hz₀T⟩ ?_
      rintro _ ⟨z, hzU, rfl⟩
      obtain ⟨hzB, hzSB⟩ := hU_sub_BS hzU
      rw [mem_starSet_iff] at hzSB
      refine ⟨hzSB.2, ?_⟩
      rw [mem_starSet_iff, starTuple_starTuple]
      exact ⟨starTuple_mem_nonzeroTorus_iff.2 (hU_sub_nz hzU), hzB⟩
    have hstarU : starSet U = U := by
      ext z
      rw [mem_starSet_iff]
      constructor
      · rintro ⟨_, hz_st⟩
        have hz_eq := starTuple_starTuple z
        rw [← hz_eq]
        exact hU_star_sub ⟨starTuple z, hz_st, rfl⟩
      · intro hzU
        exact ⟨hU_sub_nz hzU, hU_star_sub ⟨z, hzU, rfl⟩⟩
    have hFk₀_an : ∀ l : Fin (n - d), AnalyticOnNhd ℂ (fun w ↦ F w l) B := fun l ↦
      (isAlgebraicHolomorphic_def _ _ ▸ (isAlgebraicMap_def _ _ ▸ hF_alg k₀) l).1
    refine ⟨U, F, hU_open, hU_sub_nz, ⟨z₀, hz₀U, hz₀T⟩, ?_, ?_, ?_⟩
    · exact AnalyticOnNhd.pi fun l ↦ (hFk₀_an l).mono hU_sub_B
    · intro z hzU
      exact (hF_fib z (hU_sub_B hzU) (F z)).2 ⟨k₀, rfl⟩
    · intro z hzU l
      have hzU' : z ∈ U := hzU.1
      let hfn : (Fin d → ℂ) → ℂ := fun w ↦ F w l * conjFn (fun u ↦ F u l) (invTuple w) - 1
      have hfn_an : AnalyticOnNhd ℂ hfn U := by
        have h1 : AnalyticOnNhd ℂ (fun w ↦ F w l) U := (hFk₀_an l).mono hU_sub_B
        have h2 : AnalyticOnNhd ℂ (fun w ↦ conjFn (fun u ↦ F u l) (invTuple w)) U := by
          simpa only [hstarU] using analyticOnNhd_conjFn_invTuple h1
        exact (h1.mul h2).sub analyticOnNhd_const
      have hT_van : ∀ w ∈ U, ((T l).map (MvPolynomial.eval w)).eval (hfn w) = 0 := by
        intro w hwU
        have hw_nz : w ∈ nonzeroTorus d := hU_sub_nz hwU
        have hws_U : starTuple w ∈ U := by
          rw [← hstarU, mem_starSet_iff, starTuple_starTuple]
          exact ⟨starTuple_mem_nonzeroTorus_iff.2 hw_nz, hwU⟩
        let x₁ : Fin n → ℂ := fun j ↦
          (Fin.append w (F w)) (j.cast (Nat.add_sub_of_le hd).symm)
        let x₂ : Fin n → ℂ := fun j ↦
          (Fin.append (starTuple w) (F (starTuple w))) (j.cast (Nat.add_sub_of_le hd).symm)
        have hx₁V : x₁ ∈ V := (hF_fib w (hU_sub_B hwU) (F w)).2 ⟨k₀, rfl⟩
        have hx₂V : x₂ ∈ V := (hF_fib (starTuple w) (hU_sub_B hws_U) (F (starTuple w))).2 ⟨k₀, rfl⟩
        have hα : ((Q_alg ⟨d + l.1, by omega⟩).map (MvPolynomial.eval w)).eval (F w l) = 0 := by
          have hv := (hQ ⟨d + l.1, by omega⟩).2 x₁ hx₁V
          have hproj : (fun i ↦ x₁ (Fin.castLE hd i)) = w := by
            rw [← coordProj_def]
            exact coordProj_append hd w (F w)
          have hidx : x₁ ⟨d + l.1, by omega⟩ = F w l := by
            have hcast :
                ((⟨d + l.1, by omega⟩ : Fin n).cast (Nat.add_sub_of_le hd).symm) =
                  Fin.natAdd d l := by
              ext; simp
            simp [x₁, hcast, Fin.append_right]
          rwa [hproj, hidx] at hv
        have hβ0 : ((Q_alg ⟨d + l.1, by omega⟩).map (MvPolynomial.eval (starTuple w))).eval
            (F (starTuple w) l) = 0 := by
          have hv := (hQ ⟨d + l.1, by omega⟩).2 x₂ hx₂V
          have hproj : (fun i ↦ x₂ (Fin.castLE hd i)) = starTuple w := by
            rw [← coordProj_def]
            exact coordProj_append hd (starTuple w) (F (starTuple w))
          have hidx : x₂ ⟨d + l.1, by omega⟩ = F (starTuple w) l := by
            have hcast :
                ((⟨d + l.1, by omega⟩ : Fin n).cast (Nat.add_sub_of_le hd).symm) =
                  Fin.natAdd d l := by
              ext; simp
            simp [x₂, hcast, Fin.append_right]
          rwa [hproj, hidx] at hv
        let β : ℂ := conjFn (fun u ↦ F u l) (invTuple w)
        have hβ_eq : starRingEnd ℂ β = F (starTuple w) l := by
          simp [β, conjFn_apply, ← starTuple_eq_conjTuple_invTuple]
        have hβ : ((conjRecipPoly (Q_alg ⟨d + l.1, by omega⟩)).1.map
            (MvPolynomial.eval w)).eval β = 0 := by
          rw [eval_conjRecipPoly _ hw_nz β, hβ_eq, hβ0, map_zero, mul_zero]
        have hS0 := (hbuildT_spec l).2 w (F w l) β hα hβ
        have hT_eq : (T l).map (MvPolynomial.eval w) =
            ((buildT l).map (MvPolynomial.eval w)).comp (Polynomial.X + 1) := by
          dsimp only [T]
          rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
        rw [hT_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        simpa [hfn, β] using hS0
      obtain ⟨u, hu⟩ := (hf_spec l).2
      have hlist_van : ∀ w ∈ U,
          ((f l).toList.map fun b ↦ (b.map (MvPolynomial.eval w)).eval (hfn w)).prod = 0 := by
        intro w hwU
        have hprod_eq : ((f l).toList.map fun b ↦ (b.map (MvPolynomial.eval w)).eval (hfn w)).prod =
            ((f l).prod.map (MvPolynomial.eval w)).eval (hfn w) := by
          rw [← Multiset.prod_toList]
          clear hu hT_van
          induction (f l).toList with
          | nil => simp
          | cons b bs ih =>
            simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.eval_mul, ih]
        rw [hprod_eq]
        have hmul : ((f l).prod.map (MvPolynomial.eval w)).eval (hfn w) *
            (((u : Polynomial (MvPolynomial (Fin d) ℂ)).map (MvPolynomial.eval w)).eval
              (hfn w)) = 0 := by
          rw [← Polynomial.eval_mul, ← Polynomial.map_mul, hu, hT_van w hwU]
        have hu_inv : ((u : Polynomial (MvPolynomial (Fin d) ℂ)).map (MvPolynomial.eval w)).eval
            (hfn w) *
            (((u⁻¹ : (Polynomial (MvPolynomial (Fin d) ℂ))ˣ) : Polynomial _).map
              (MvPolynomial.eval w)).eval (hfn w) = 1 := by
          rw [← Polynomial.eval_mul, ← Polynomial.map_mul, Units.mul_inv, Polynomial.map_one,
            Polynomial.eval_one]
        have hu_ne : ((u : Polynomial (MvPolynomial (Fin d) ℂ)).map (MvPolynomial.eval w)).eval
            (hfn w) ≠ 0 := left_ne_zero_of_mul_eq_one hu_inv
        exact (mul_eq_zero.1 hmul).resolve_right hu_ne
      obtain ⟨b, hb_list, hb_eq0⟩ := exists_eqOn_zero_of_list_prod_eqOn_zero hU_open hU_pre
        ⟨z₀, hz₀U⟩ (fun b z ↦ (b.map (MvPolynomial.eval z)).eval (hfn z)) (f l).toList
        (fun b _ ↦ analyticOnNhd_poly_eval b hfn_an) hlist_van
      have hb_mem : b ∈ f l := Multiset.mem_toList.1 hb_list
      have hfn_z0 : hfn z₀ = 0 := by
        have hconj_z0 : conjFn (fun u ↦ F u l) (invTuple z₀) = starRingEnd ℂ (w₀ l) := by
          rw [conjFn_apply, ← starTuple_eq_conjTuple_invTuple,
            starTuple_eq_self_of_mem_unitTorus hz₀T]
          dsimp only [F]
          rw [hk₀]
        have hw₀l : w₀ l * starRingEnd ℂ (w₀ l) = 1 :=
          mem_unitCircle_iff_mul_star_eq_one.1 (mem_unitTorus_iff.1 hw₀T l)
        dsimp only [hfn, F]
        rw [hk₀, hconj_z0, hw₀l, sub_self]
      have hb_c0 : b.coeff 0 = 0 := by
        by_contra hbc0
        have hbad_div : b.coeff 0 ∣ badCoeff l := by
          have hmem_map : b.coeff 0 ∈
              (f l).map fun b' ↦ if b'.coeff 0 = 0 then 1 else b'.coeff 0 :=
            Multiset.mem_map.2 ⟨b, hb_mem, by simp [hbc0]⟩
          exact Multiset.dvd_prod hmem_map
        have hZ_div : b.coeff 0 ∣ Z_bad :=
          dvd_trans hbad_div (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
        obtain ⟨q_div, hq_div⟩ := hZ_div
        have h0_eval : (b.map (MvPolynomial.eval z₀)).eval (hfn z₀) = 0 := hb_eq0 hz₀U
        rw [hfn_z0, Polynomial.eval_map, Polynomial.eval₂_at_zero] at h0_eval
        have hz_eval : MvPolynomial.eval z₀ Z_bad = 0 := by
          rw [hq_div, map_mul, show MvPolynomial.eval z₀ (b.coeff 0) = 0 from h0_eval, zero_mul]
        exact hz₀_Zbad hz_eval
      obtain ⟨v, hv⟩ := Polynomial.X_dvd_iff.2 hb_c0
      have hv_unit : IsUnit v := by
        have hbirr : Irreducible b := (hf_spec l).1 b hb_mem
        rcases (irreducible_iff.1 hbirr).2 hv with hx_u | hv_u
        · exact (Polynomial.not_isUnit_X hx_u).elim
        · exact hv_u
      obtain ⟨v', rfl⟩ := hv_unit
      have hfn_z : hfn z = 0 := by
        have hbz : (b.map (MvPolynomial.eval z)).eval (hfn z) = 0 := hb_eq0 hzU'
        rw [hv, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
          Polynomial.eval_X] at hbz
        have hv_inv :
            (((v' : (Polynomial (MvPolynomial (Fin d) ℂ))ˣ) : Polynomial _).map
              (MvPolynomial.eval z)).eval (hfn z) *
            (((v'⁻¹ : (Polynomial (MvPolynomial (Fin d) ℂ))ˣ) : Polynomial _).map
              (MvPolynomial.eval z)).eval (hfn z) = 1 := by
          rw [← Polynomial.eval_mul, ← Polynomial.map_mul, Units.mul_inv, Polynomial.map_one,
            Polynomial.eval_one]
        exact (mul_eq_zero.1 hbz).resolve_right (left_ne_zero_of_mul_eq_one hv_inv)
      have hprod1 : F z l * starRingEnd ℂ (F (starTuple z) l) = 1 := by
        have hst : conjFn (fun u ↦ F u l) (invTuple z) = starRingEnd ℂ (F (starTuple z) l) := by
          simp [conjFn_apply, ← starTuple_eq_conjTuple_invTuple]
        rw [sub_eq_zero, hst] at hfn_z
        exact hfn_z
      have hconj := congrArg (starRingEnd ℂ) hprod1
      simpa [map_mul, Complex.conj_conj] using hconj
  · rintro ⟨U, F, hU_open, _, ⟨u₀, hu₀U, hu₀T⟩, _, hF_graph, hF_eq⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU_open u₀ hu₀U
    let δ : ℝ := min (Real.pi / 2) (min 1 (r / 4))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min one_pos (by linarith))
    let S_arc : Fin d → Set ℂ := fun i ↦ {w : ℂ | w ∈ unitCircle ∧ ‖w - u₀ i‖ < r}
    have hS_inf (i : Fin d) : (S_arc i).Infinite := by
      let γ : ℝ → ℂ := fun θ ↦ u₀ i * Complex.exp ((θ : ℂ) * Complex.I)
      have hγ_inj : Set.InjOn γ (Set.Ioo 0 δ) := by
        intro θ₁ hθ₁ θ₂ hθ₂ heq
        have hu₀_ne : u₀ i ≠ 0 := ne_zero_of_mem_unitCircle (mem_unitTorus_iff.1 hu₀T i)
        have hexp : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
          have hc := mul_left_cancel₀ hu₀_ne heq
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
            div_eq_one_iff_eq (Complex.exp_ne_zero _)]
          exact hc
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
        have hk_real : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
          have hk' := congrArg (fun z : ℂ ↦ z.im) hk
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero, Complex.intCast_re,
            Complex.intCast_im] at hk'
          simpa using hk'
        have hlt : |θ₁ - θ₂| < Real.pi / 2 := by
          rw [abs_lt]
          have hδ1 : δ ≤ Real.pi / 2 := min_le_left _ _
          constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
        have hk0 : k = 0 := by
          by_contra hk_ne
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have hbig : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          rw [hk_real] at hlt
          linarith [Real.pi_pos]
        subst hk0
        simp at hk_real
        linarith
      have hγ_mem : Set.MapsTo γ (Set.Ioo 0 δ) (S_arc i) := by
        intro θ hθ
        refine ⟨mul_mem_unitCircle (mem_unitTorus_iff.1 hu₀T i) (exp_I_mul_mem_unitCircle θ), ?_⟩
        have hnorm_u : ‖u₀ i‖ = 1 := mem_unitCircle_iff.1 (mem_unitTorus_iff.1 hu₀T i)
        have hθ_norm : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
            abs_of_pos hθ.1]
          exact le_trans hθ.2.le (le_trans (min_le_right _ _) (min_le_left _ _))
        calc ‖u₀ i * Complex.exp ((θ : ℂ) * Complex.I) - u₀ i‖
            = ‖u₀ i * (Complex.exp ((θ : ℂ) * Complex.I) - 1)‖ := by ring_nf
          _ = ‖u₀ i‖ * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_mul _ _
          _ = ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by rw [hnorm_u, one_mul]
          _ ≤ 2 * ‖(θ : ℂ) * Complex.I‖ := Complex.norm_exp_sub_one_le hθ_norm
          _ = 2 * θ := by
              rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
                abs_of_pos hθ.1]
          _ < r := by
              have hδr : δ ≤ r / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
              linarith [hθ.2]
      exact (Set.Ioo_infinite hδ_pos).image hγ_inj |>.mono hγ_mem.image_subset
    let S : Set (Fin n → ℂ) :=
      {x ∈ V ∩ unitTorus n | coordProj (Fin.castLE hd) x ∈ Set.pi Set.univ S_arc}
    have hSV : S ⊆ V := fun _ hx ↦ hx.1.1
    have hS_proj_eq : coordProj (Fin.castLE hd) '' S = Set.pi Set.univ S_arc := by
      refine subset_antisymm (fun z ⟨x, hxS, hxz⟩ ↦ hxz ▸ hxS.2) fun z hz_pi ↦ ?_
      have hz_ball : z ∈ Metric.ball u₀ r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
        intro i
        rw [Complex.dist_eq]
        exact (hz_pi i (Set.mem_univ i)).2
      have hzU : z ∈ U := hr_sub hz_ball
      have hzT : z ∈ unitTorus d := mem_unitTorus_iff.2 fun i ↦ (hz_pi i (Set.mem_univ i)).1
      have hz_star : z ∈ U ∩ starSet U := by
        refine ⟨hzU, ?_⟩
        rw [mem_starSet_iff, starTuple_eq_self_of_mem_unitTorus hzT]
        exact ⟨unitTorus_subset_nonzeroTorus d hzT, hzU⟩
      have hFzT : F z ∈ unitTorus (n - d) := by
        rw [mem_unitTorus_iff]
        intro l
        rw [mem_unitCircle_iff_mul_star_eq_one]
        have hl := hF_eq z hz_star l
        rw [starTuple_eq_self_of_mem_unitTorus hzT] at hl
        simpa [mul_comm] using hl
      let x : Fin n → ℂ := fun j ↦ (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hd).symm)
      refine ⟨x, ⟨⟨hF_graph z hzU, (append_mem_unitTorus_iff hd z (F z)).2 ⟨hzT, hFzT⟩⟩, ?_⟩,
        coordProj_append hd z (F z)⟩
      simpa only [x, coordProj_append] using hz_pi
    have hS_zar : MvPolynomial.zariskiClosure ℂ (coordProj (Fin.castLE hd) '' S) = Set.univ := by
      rw [hS_proj_eq, MvPolynomial.zariskiClosure_apply,
        MvPolynomial.vanishingIdeal_pi_eq_bot hS_inf, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
    have hS_dense : ZariskiDenseIn S V :=
      dense_in_variety_of_proj_zariskiDense hd hV_closed hV_irr hV_dim hdom hSV hS_zar
    rw [zariskiDenseIn_iff] at hS_dense ⊢
    refine ⟨Set.inter_subset_left, fun p hp x hxV ↦ ?_⟩
    exact hS_dense.2 p (fun s hsS ↦ hp s hsS.1) x hxV

/-- Theorem 1.3 (`tori.tex`, `thm: V = graph alg map`), equivalent `conjSet U ∩ invSet U`
formulation matching `conjFn (fun w ↦ F w l) z * F (invTuple z) l = 1`. -/
theorem theorem_1_3_conj_inv {n d : ℕ} (hd : d ≤ n) {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞))
    (hdom : IsDominantProj V (Fin.castLE hd)) :
    ZariskiDenseIn (V ∩ unitTorus n) V ↔
      ∃ (U : Set (Fin d → ℂ)) (F : (Fin d → ℂ) → (Fin (n - d) → ℂ)),
        IsOpen U ∧ U ⊆ nonzeroTorus d ∧ (U ∩ unitTorus d).Nonempty ∧
        AnalyticOnNhd ℂ F U ∧
        (∀ z ∈ U,
          (fun j : Fin n ↦ (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le hd).symm)) ∈ V) ∧
        (∀ z ∈ conjSet U ∩ invSet U, ∀ l : Fin (n - d),
          conjFn (fun w ↦ F w l) z * F (invTuple z) l = 1) := by
  rw [theorem_1_3_star hd hV_closed hV_irr hV_dim hdom]
  refine exists₂_congr fun U F ↦ and_congr_right fun _ ↦
    and_congr_right fun hUnz ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
  constructor
  · intro hstar z ⟨hz_conj, hz_inv⟩ l
    rw [mem_conjSet_iff] at hz_conj
    rw [mem_invSet_iff] at hz_inv
    have hst : starTuple (conjTuple z) = invTuple z := by
      rw [starTuple_eq_invTuple_conjTuple, conjTuple_conjTuple]
    have hmem : conjTuple z ∈ U ∩ starSet U := by
      refine ⟨hz_conj, ?_⟩
      rw [mem_starSet_iff, hst]
      exact ⟨hUnz hz_conj, hz_inv.2⟩
    have hl := hstar (conjTuple z) hmem l
    simpa [conjFn_apply, hst] using hl
  · intro hci w ⟨hwU, hw_st⟩ l
    rw [mem_starSet_iff] at hw_st
    have hinv_conj : invTuple (conjTuple w) = starTuple w := by
      rw [starTuple_eq_invTuple_conjTuple]
    have hmem : conjTuple w ∈ conjSet U ∩ invSet U := by
      refine ⟨?_, ?_⟩
      · simpa [mem_conjSet_iff] using hwU
      · rw [mem_invSet_iff, hinv_conj]
        exact ⟨conjTuple_mem_nonzeroTorus_iff.2 hw_st.1, hw_st.2⟩
    have hl := hci (conjTuple w) hmem l
    simpa [conjFn_apply, hinv_conj] using hl

end ZariskiDensityCriterion

end Papers.arxiv_2409_12867

end
