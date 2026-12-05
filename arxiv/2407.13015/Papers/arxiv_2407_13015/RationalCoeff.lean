module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno De Paula Miranda, Jean Lelis, "On the
   Exceptional Sets of $p$-adic Transcendental Analytic Functions", arXiv:2407.13015v1,
   https://arxiv.org/abs/2407.13015v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13015.Defs

import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.NumberTheory.Padics.AlgebraicClosure
import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation

/-!
# Analytic Functions with Rational Coefficients

Formalization of Section 2 (`prop1`, the quadratic remark on Mahler's Problem C over
$\mathbb{C}_p$, Lemma 1, and Corollary 1) of De Paula Miranda and Lelis, *On the Exceptional
Sets of $p$-adic Transcendental Analytic Functions* (`arXiv:2407.13015`).

## Main declarations

* `Papers.«arxiv-2407.13015».prop1`: if `f` has rational coefficients and `α ∈ S_f` has
  `[ℚ_p(α) : ℚ_p] > 1`, then every algebraic `ℚ_p`-conjugate `α'` of `α` also belongs to `S_f`.
* `Papers.«arxiv-2407.13015».prop1_remark_quadratic`: non-existence of `f ∈ ℚ_ρ[[z]]` with
  `S_f = {0, α}` when `α` is a root of an irreducible quadratic `X^2 - b` over `ℚ_p`, together with
  `prop1_remark_quadratic_witness` at `p = 3, b = 2`.
* `Papers.«arxiv-2407.13015».aeval_eq_zero_iff_forall_eval_eq_zero`: equivalence between
  annihilating `P(X, f)` in `ℂ_p[[X]]` and pointwise vanishing on `B(0, f.radius)`.
* `Papers.«arxiv-2407.13015».lemma1_algebraic_descent`: algebraic degree descent from `ℂ_p[z]` to
  `K[z]` for `f ∈ K_ρ[[z]]`.
* `Papers.«arxiv-2407.13015».corollary1_countable_algebraic`: countability of algebraic series in
  `K_ρ[[z]]` for any countable subfield `K ≤ ℂ_p`.

## Source correspondence

* `main.tex:241-276`: Proposition 1 (`\label{prop1}`).
* `main.tex:278-280`: Remark on negative answer to Mahler's Problem C over $\mathbb{C}_p$.
* `main.tex:284-310`: Lemma 1 (algebraic descent).
* `main.tex:314-316`: Corollary 1 (`\label{c1}`).
-/

public section

open scoped Topology ENNReal NNReal
open PowerSeries

namespace Papers.arxiv_2407_13015

section Prop1

variable {p : ℕ} [Fact p.Prime]

/-- Any element of `ℂ_[p]` algebraic over `ℚ_[p]` lies in the image of `PadicAlgCl p`,
with the same minimal polynomial over `ℚ_[p]`. -/
private theorem exists_padicAlgCl_eq_of_isIntegral {x : ℂ_[p]} (hx : IsIntegral ℚ_[p] x) :
    ∃ r : PadicAlgCl p,
      algebraMap (PadicAlgCl p) ℂ_[p] r = x ∧ minpoly ℚ_[p] r = minpoly ℚ_[p] x := by
  let P : Polynomial ℚ_[p] := minpoly ℚ_[p] x
  let P₁ : Polynomial (PadicAlgCl p) := P.map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hP_ne : P ≠ 0 := minpoly.ne_zero hx
  have hP_irr : Irreducible P := minpoly.irreducible hx
  have hP_monic : P.Monic := minpoly.monic hx
  have hP1_splits : P₁.Splits := IsAlgClosed.splits P₁
  have hP1_monic : P₁.Monic := hP_monic.map _
  have hprod : P₁ = (P₁.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have h := hP1_splits.eq_prod_roots
    rwa [hP1_monic.leadingCoeff, Polynomial.C_1, one_mul] at h
  have hmap : P.map (algebraMap ℚ_[p] ℂ_[p]) =
      (P₁.roots.map fun r ↦
        Polynomial.X - Polynomial.C (algebraMap (PadicAlgCl p) ℂ_[p] r)).prod := by
    calc P.map (algebraMap ℚ_[p] ℂ_[p])
        = P₁.map (algebraMap (PadicAlgCl p) ℂ_[p]) := by
            rw [Polynomial.map_map, IsScalarTower.algebraMap_eq ℚ_[p] (PadicAlgCl p) ℂ_[p]]
      _ = ((P₁.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod).map
            (algebraMap (PadicAlgCl p) ℂ_[p]) := congrArg _ hprod
      _ = (P₁.roots.map fun r ↦
            Polynomial.X - Polynomial.C (algebraMap (PadicAlgCl p) ℂ_[p] r)).prod := by
            rw [Polynomial.map_multiset_prod, Multiset.map_map]
            refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
  have hev : Polynomial.eval x (P.map (algebraMap ℚ_[p] ℂ_[p])) = 0 := by
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ_[p] x
  rw [hmap, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev
  obtain ⟨q, hq_mem, hq_eval⟩ := hev
  rw [Multiset.mem_map] at hq_mem
  obtain ⟨r, hr_mem, rfl⟩ := hq_mem
  have hx_eq : algebraMap (PadicAlgCl p) ℂ_[p] r = x := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq_eval
    exact hq_eval.symm
  refine ⟨r, hx_eq, ?_⟩
  have hP1_ne : P₁ ≠ 0 := Polynomial.map_ne_zero hP_ne
  have hr_root : Polynomial.aeval r P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hP1_ne).mp hr_mem
  exact (minpoly.eq_of_irreducible_of_monic hP_irr hr_root hP_monic).symm

/-- Two elements of `ℂ_[p]` with the same minimal polynomial over `ℚ_[p]` (where one is algebraic)
have equal norms. -/
private theorem norm_eq_of_minpoly_eq {α α' : ℂ_[p]} (hα : IsIntegral ℚ_[p] α)
    (hconj : minpoly ℚ_[p] α' = minpoly ℚ_[p] α) : ‖α'‖ = ‖α‖ := by
  have hα' : IsIntegral ℚ_[p] α' := by
    refine ⟨minpoly ℚ_[p] α, minpoly.monic hα, ?_⟩
    rw [← hconj]
    exact minpoly.aeval ℚ_[p] α'
  obtain ⟨r₁, hr₁_eq, hr₁_min⟩ := exists_padicAlgCl_eq_of_isIntegral hα
  obtain ⟨r₂, hr₂_eq, hr₂_min⟩ := exists_padicAlgCl_eq_of_isIntegral hα'
  have hcr : IsConjRoot ℚ_[p] r₁ r₂ := by
    rw [isConjRoot_def, hr₁_min, hr₂_min, hconj]
  have : Normal ℚ_[p] (PadicAlgCl p) := IsAlgClosure.normal _ _
  obtain ⟨σ, hσ⟩ := hcr.exists_algEquiv
  calc ‖α'‖ = ‖algebraMap (PadicAlgCl p) ℂ_[p] r₂‖ := by rw [hr₂_eq]
    _ = ‖r₂‖ := PadicComplex.norm_extends p r₂
    _ = ‖σ r₂‖ := (AlgEquiv.norm_apply σ r₂).symm
    _ = ‖r₁‖ := by rw [hσ]
    _ = ‖algebraMap (PadicAlgCl p) ℂ_[p] r₁‖ := (PadicComplex.norm_extends p r₁).symm
    _ = ‖α‖ := by rw [hr₁_eq]

/-- If `f : PowerSeries ℂ_[p]` has rational coefficients and `α ∈ exceptionalSet f` satisfies
`1 < [ℚ_p(α) : ℚ_p]`, then `exceptionalSet f` contains every `α' : ℂ_[p]` algebraic over `ℚ`
with the same minimal polynomial over `ℚ_[p]` as `α` (note `0 < f.radius` follows from
`‖α‖ₑ < f.radius`). -/
theorem prop1 {f : PowerSeries ℂ_[p]}
    (hfq : ∀ n, f.coeff n ∈ ratSet p)
    {α α' : ℂ_[p]} (hα : α ∈ exceptionalSet f)
    (hdeg : 1 < Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({α} : Set ℂ_[p])))
    (hα' : IsAlgebraic ℚ α') (hconj : minpoly ℚ_[p] α' = minpoly ℚ_[p] α) :
    α' ∈ exceptionalSet f := by
  rw [mem_exceptionalSet] at hα ⊢
  rcases hα with ⟨hα_rad, hα_alg, hfα_alg⟩
  have hα_qp : IsIntegral ℚ_[p] α := (hα_alg.tower_top ℚ_[p]).isIntegral
  have hfin :
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({α} : Set ℂ_[p])) =
        (minpoly ℚ_[p] α).natDegree :=
    IntermediateField.adjoin.finrank hα_qp
  have hdeg_min : 1 < (minpoly ℚ_[p] α).natDegree := hfin ▸ hdeg
  have hα_ne : α ≠ 0 := by
    rintro rfl
    simp at hdeg_min
  have hc_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
  have hnorm_eq : ‖α'‖ = ‖α‖ := norm_eq_of_minpoly_eq hα_qp hconj
  have hα'_rad : ‖α'‖ₑ < f.radius := by
    have he : ‖α'‖ₑ = ‖α‖ₑ := by
      rw [← eNorm_norm α', ← eNorm_norm α, hnorm_eq]
    exact he ▸ hα_rad
  refine ⟨hα'_rad, hα', ?_⟩
  -- Lift `f` to `fℚ : PowerSeries ℚ_[p]` with the same radius of convergence.
  have hfq' : ∀ n, ∃ q : ℚ, (q : ℂ_[p]) = f.coeff n := fun n ↦ mem_ratSet.mp (hfq n)
  let q : ℕ → ℚ := fun n ↦ Classical.choose (hfq' n)
  have hq : ∀ n, (q n : ℂ_[p]) = f.coeff n := fun n ↦ Classical.choose_spec (hfq' n)
  let fℚ : PowerSeries ℚ_[p] := PowerSeries.mk fun n ↦ (q n : ℚ_[p])
  have hf_map : fℚ.map (algebraMap ℚ_[p] ℂ_[p]) = f := by
    ext n
    simp [fℚ, hq n]
  have hfℚ_rad : fℚ.radius = f.radius := by
    rw [← hf_map, PowerSeries.radius_map _ (PadicComplex.norm_extends' p)]
  have hfℚ_res : fℚ.IsRestricted ‖α‖ :=
    PowerSeries.isRestricted_of_lt_radius (by simpa [hfℚ_rad] using hα_rad)
  let β : ℂ_[p] := f.evalAt α
  let Pβ : Polynomial ℚ := minpoly ℚ β
  have hPβ_ne : Pβ ≠ 0 := minpoly.ne_zero hfα_alg.isIntegral
  let Pβ_qp : Polynomial ℚ_[p] := Pβ.map (algebraMap ℚ ℚ_[p])
  let fℚ_sub : PowerSeries.IsRestricted.subring (R := ℚ_[p]) ‖α‖ := ⟨fℚ, hfℚ_res⟩
  let fβ_sub : PowerSeries.IsRestricted.subring (R := ℚ_[p]) ‖α‖ :=
    Polynomial.aeval fℚ_sub Pβ_qp
  let fβ : PowerSeries ℚ_[p] := (fβ_sub : PowerSeries ℚ_[p])
  have hfβ_res : fβ.IsRestricted ‖α‖ := fβ_sub.2
  -- Evaluate `fβ` at any `x : ℂ_[p]` with `‖x‖ ≤ ‖α‖`.
  have heval_fβ : ∀ x : ℂ_[p], ‖x‖ ≤ ‖α‖ →
      fβ.evalAt x = Polynomial.aeval (f.evalAt x) Pβ := by
    intro x hx
    have hfℚ_eval : fℚ.evalAt x = f.evalAt x := by
      rw [← hf_map, PowerSeries.evalAt_map_algebraMap]
    let ev : PowerSeries.IsRestricted.subring (R := ℚ_[p]) ‖α‖ →+* ℂ_[p] :=
      PowerSeries.IsRestricted.evalAtHom ℚ_[p] hx
    have hev_alg : ∀ a : ℚ_[p],
        ev (algebraMap ℚ_[p] (PowerSeries.IsRestricted.subring (R := ℚ_[p]) ‖α‖) a) =
          algebraMap ℚ_[p] ℂ_[p] a := by
      intro a
      simp [ev, PowerSeries.IsRestricted.evalAtHom_apply]
    have hcomp :
        ev.comp (algebraMap ℚ_[p] (PowerSeries.IsRestricted.subring (R := ℚ_[p]) ‖α‖)) =
          algebraMap ℚ_[p] ℂ_[p] := by
      ext a
      exact hev_alg a
    have h_aeval : ev fβ_sub = Polynomial.aeval (ev fℚ_sub) Pβ_qp := by
      change ev (Polynomial.aeval fℚ_sub Pβ_qp) = _
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]
    have h_ev_fβ : ev fβ_sub = fβ.evalAt x :=
      PowerSeries.IsRestricted.evalAtHom_apply hx fβ_sub
    have h_ev_fℚ : ev fℚ_sub = fℚ.evalAt x :=
      PowerSeries.IsRestricted.evalAtHom_apply hx fℚ_sub
    rw [h_ev_fβ, h_ev_fℚ, hfℚ_eval] at h_aeval
    rw [h_aeval, Polynomial.aeval_map_algebraMap]
  have hfβ_α : fβ.evalAt α = 0 := by
    rw [heval_fβ α le_rfl]
    exact minpoly.aeval ℚ β
  suffices hzero : fβ.evalAt α' = 0 by
    rw [heval_fβ α' hnorm_eq.le] at hzero
    exact ⟨Pβ, hPβ_ne, hzero⟩
  by_cases hfβ0 : fβ = 0
  · simp [hfβ0]
  · obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished hc_pos hfβ_res hfβ0
    obtain ⟨e, gβ, he, _, heq⟩ :=
      hs.exists_isUnit_isMonicOfDegree_mul_eq hs.coeff_ne_zero.isUnit hc_pos hfβ_res
    have hmul_sub : e * (TauCeti.PowerSeries.polynomialToRestricted ‖α‖ gβ) = fβ_sub := by
      apply Subtype.ext
      rw [Subring.coe_mul, TauCeti.PowerSeries.coe_polynomialToRestricted]
      exact heq
    have hgβ_α : Polynomial.aeval α gβ = 0 := by
      have hmul_α := congrArg
        (PowerSeries.IsRestricted.evalAtHom ℚ_[p] (le_rfl : ‖α‖ ≤ ‖α‖)) hmul_sub
      rw [map_mul, PowerSeries.IsRestricted.evalAtHom_apply,
        PowerSeries.IsRestricted.evalAtHom_apply, PowerSeries.IsRestricted.evalAtHom_apply,
        TauCeti.PowerSeries.coe_polynomialToRestricted, PowerSeries.evalAt_coe] at hmul_α
      have hfβ_α' : (fβ_sub : PowerSeries ℚ_[p]).evalAt α = 0 := hfβ_α
      rw [hfβ_α'] at hmul_α
      have hu : IsUnit (PowerSeries.IsRestricted.evalAtHom ℚ_[p] (le_rfl : ‖α‖ ≤ ‖α‖) e) :=
        he.map _
      rw [PowerSeries.IsRestricted.evalAtHom_apply] at hu
      exact hu.mul_right_eq_zero.mp hmul_α
    have hdvd : minpoly ℚ_[p] α ∣ gβ := minpoly.dvd ℚ_[p] α hgβ_α
    have hgβ_α' : Polynomial.aeval α' gβ = 0 := by
      rw [← hconj] at hdvd
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, map_mul, minpoly.aeval, zero_mul]
    have hmul_α' := congrArg (PowerSeries.IsRestricted.evalAtHom ℚ_[p] hnorm_eq.le) hmul_sub
    rw [map_mul, PowerSeries.IsRestricted.evalAtHom_apply,
      PowerSeries.IsRestricted.evalAtHom_apply, PowerSeries.IsRestricted.evalAtHom_apply,
      TauCeti.PowerSeries.coe_polynomialToRestricted,
      PowerSeries.evalAt_coe, hgβ_α', mul_zero] at hmul_α'
    exact hmul_α'.symm

/-- If `X ^ 2 - C (b : ℚ_[p])` is irreducible over `ℚ_[p]` with distinct roots `α ≠ α'` in
`ℂ_[p]`, then for any `ρ : ℝ≥0∞` there does not exist `f : PowerSeries ℂ_[p]` with rational
coefficients, `f.radius = ρ`, and `exceptionalSet f = {0, α}`. -/
theorem prop1_remark_quadratic {b : ℤ}
    (hq : Irreducible (Polynomial.X ^ 2 - Polynomial.C (b : ℚ_[p])))
    {α α' : ℂ_[p]}
    (hα : Polynomial.aeval α (Polynomial.X ^ 2 - Polynomial.C (b : ℚ_[p])) = 0)
    (hα' : Polynomial.aeval α' (Polynomial.X ^ 2 - Polynomial.C (b : ℚ_[p])) = 0)
    (hne : α ≠ α') (ρ : ℝ≥0∞) :
    ¬∃ f : PowerSeries ℂ_[p], (∀ n, f.coeff n ∈ ratSet p) ∧ f.radius = ρ ∧
      exceptionalSet f = {0, α} := by
  rintro ⟨f, hfq, rfl, hSf⟩
  let q : Polynomial ℚ_[p] := Polynomial.X ^ 2 - Polynomial.C (b : ℚ_[p])
  have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hmin_α : minpoly ℚ_[p] α = q :=
    (minpoly.eq_of_irreducible_of_monic hq hα hq_monic).symm
  have hmin_α' : minpoly ℚ_[p] α' = q :=
    (minpoly.eq_of_irreducible_of_monic hq hα' hq_monic).symm
  have hconj : minpoly ℚ_[p] α' = minpoly ℚ_[p] α := hmin_α'.trans hmin_α.symm
  have hα_int : IsIntegral ℚ_[p] α := ⟨q, hq_monic, hα⟩
  have hdeg : 1 < Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({α} : Set ℂ_[p])) := by
    rw [IntermediateField.adjoin.finrank hα_int, hmin_α]
    change 1 < (Polynomial.X ^ 2 - Polynomial.C (b : ℚ_[p])).natDegree
    rw [Polynomial.natDegree_X_pow_sub_C]
    norm_num
  have hα'_alg : IsAlgebraic ℚ α' := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (b : ℚ), ?_, ?_⟩
    · exact (Polynomial.monic_X_pow_sub_C (b : ℚ) (by norm_num)).ne_zero
    · simpa [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using hα'
  have hα'_ne0 : α' ≠ 0 := by
    rintro rfl
    have h1 : (minpoly ℚ_[p] (0 : ℂ_[p])).natDegree = 1 := by simp
    rw [hmin_α'] at h1
    change (Polynomial.X ^ 2 - Polynomial.C (b : ℚ_[p])).natDegree = 1 at h1
    rw [Polynomial.natDegree_X_pow_sub_C] at h1
    omega
  have hα_mem : α ∈ exceptionalSet f := by
    rw [hSf]
    simp
  have hα'_mem : α' ∈ exceptionalSet f :=
    prop1 hfq hα_mem hdeg hα'_alg hconj
  rw [hSf] at hα'_mem
  rcases hα'_mem with rfl | rfl
  · exact hα'_ne0 rfl
  · exact hne rfl

end Prop1

/-- Over `ℚ_[3]`, the polynomial `X^2 - 2` is irreducible. -/
private theorem irreducible_X_sq_sub_two_padic3 :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])) := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])).natDegree ∈ Finset.Icc 1 3 := by
    rw [Polynomial.natDegree_X_pow_sub_C]
    decide
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot hdeg fun r hr ↦ ?_
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  have hnorm2 : ‖(2 : ℚ_[3])‖ = 1 := by
    have hle : ‖((2 : ℤ) : ℚ_[3])‖ ≤ 1 := Padic.norm_int_le_one 2
    have hnotlt : ¬ ‖((2 : ℤ) : ℚ_[3])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]
      decide
    exact le_antisymm (by simpa using hle) (not_lt.mp (by simpa using hnotlt))
  have hnorm_r : ‖r‖ ≤ 1 := by
    have hsq : ‖r‖ ^ 2 = 1 := by
      rw [← norm_pow, hr, hnorm2]
    nlinarith [norm_nonneg r]
  let r₀ : ℤ_[3] := ⟨r, hnorm_r⟩
  have hr₀ : r₀ ^ 2 = 2 := by
    ext1
    exact hr
  have hmod := congrArg PadicInt.toZMod hr₀
  simp only [map_pow, map_ofNat] at hmod
  have hno : ∀ z : ZMod 3, z ^ 2 ≠ 2 := by decide
  exact hno (PadicInt.toZMod r₀) hmod

/-- Concrete non-vacuity witness at `p = 3` and `b = 2` simultaneously inhabiting all hypotheses
of `prop1` and `prop1_remark_quadratic` (including `0 < f.radius` and `‖α‖ₑ < f.radius`). -/
theorem prop1_remark_quadratic_witness :
    ∃ (f : PowerSeries ℂ_[3]) (α α' : ℂ_[3]),
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])) ∧
      Polynomial.aeval α (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])) = 0 ∧
      Polynomial.aeval α' (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])) = 0 ∧
      α ≠ α' ∧
      (∀ n, f.coeff n ∈ ratSet 3) ∧
      0 < f.radius ∧
      α ∈ exceptionalSet f ∧
      1 < Module.finrank ℚ_[3] (IntermediateField.adjoin ℚ_[3] ({α} : Set ℂ_[3])) ∧
      IsAlgebraic ℚ α' ∧
      minpoly ℚ_[3] α' = minpoly ℚ_[3] α ∧
      ‖α‖ₑ < f.radius := by
  let q : Polynomial ℚ_[3] := Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])
  have hq : Irreducible q := irreducible_X_sq_sub_two_padic3
  have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  let qℂ : Polynomial ℂ_[3] := q.map (algebraMap ℚ_[3] ℂ_[3])
  have hdeg_qℂ : qℂ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hq_monic.map _).ne_zero,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[3] ℂ_[3]).injective]
    change ((Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])).natDegree : WithBot ℕ) ≠ 0
    rw [Polynomial.natDegree_X_pow_sub_C]
    decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root qℂ hdeg_qℂ
  have hα : Polynomial.aeval α q = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hα' : Polynomial.aeval (-α) q = 0 := by
    simpa [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using hα
  have hne : α ≠ -α := by
    intro heq
    have h2α : (2 : ℂ_[3]) * α = 0 := by linear_combination heq
    have hα0 : α = 0 := (mul_eq_zero.mp h2α).resolve_left (by norm_num)
    rw [hα0] at hα
    simp only [q, map_sub, map_pow, Polynomial.aeval_X, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, neg_eq_zero, map_ofNat] at hα
  have hα_alg : IsAlgebraic ℚ α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ),
      (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by norm_num)).ne_zero, ?_⟩
    simpa [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] using hα
  have hα'_alg : IsAlgebraic ℚ (-α) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ),
      (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by norm_num)).ne_zero, ?_⟩
    simpa [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] using hα'
  have hmin_α : minpoly ℚ_[3] α = q := (minpoly.eq_of_irreducible_of_monic hq hα hq_monic).symm
  have hmin_α' : minpoly ℚ_[3] (-α) = q :=
    (minpoly.eq_of_irreducible_of_monic hq hα' hq_monic).symm
  have hα_int : IsIntegral ℚ_[3] α := ⟨q, hq_monic, hα⟩
  have hdeg : 1 < Module.finrank ℚ_[3] (IntermediateField.adjoin ℚ_[3] ({α} : Set ℂ_[3])) := by
    rw [IntermediateField.adjoin.finrank hα_int, hmin_α]
    change 1 < (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ_[3])).natDegree
    rw [Polynomial.natDegree_X_pow_sub_C]
    norm_num
  refine ⟨PowerSeries.X, α, -α, hq, hα, hα', hne, ?_, ?_, ?_, hdeg, hα'_alg,
    hmin_α'.trans hmin_α.symm, ?_⟩
  · intro n
    rw [PowerSeries.coeff_X, mem_ratSet]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · rw [← Polynomial.coe_X, PowerSeries.radius_coe]
    simp
  · rw [mem_exceptionalSet]
    refine ⟨?_, hα_alg, ?_⟩
    · rw [← Polynomial.coe_X, PowerSeries.radius_coe]
      exact eNorm_lt_top
    · simpa [PowerSeries.evalAt_X] using hα_alg
  · rw [← Polynomial.coe_X, PowerSeries.radius_coe]
    exact eNorm_lt_top

section Lemma1AndCorollary1

variable {p : ℕ} [Fact p.Prime]

/-- Restricting a power series `f` and `X` to the subring `IsRestricted.subring ‖z‖` turns
`MvPolynomial.aeval ![PowerSeries.X, f] P` into a restricted series whose evaluation at `z`
equals `MvPolynomial.eval ![z, f.evalAt z] P`. -/
private theorem isRestricted_and_evalAt_mvPolynomial_aeval {f : PowerSeries ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ₑ < f.radius) (P : MvPolynomial (Fin 2) ℂ_[p]) :
    (MvPolynomial.aeval ![PowerSeries.X, f] P).IsRestricted ‖z‖ ∧
      (MvPolynomial.aeval ![PowerSeries.X, f] P).evalAt z =
        MvPolynomial.eval ![z, f.evalAt z] P := by
  let S := PowerSeries.IsRestricted.subring (R := ℂ_[p]) ‖z‖
  let f_sub : S := ⟨f, isRestricted_of_enorm_lt_radius hz⟩
  let X_sub : S := ⟨PowerSeries.X, by
    rw [PowerSeries.X_eq]
    exact PowerSeries.isRestricted_monomial ‖z‖ 1 (1 : ℂ_[p])⟩
  let subHom : S →ₐ[ℂ_[p]] PowerSeries ℂ_[p] :=
    { toRingHom := S.subtype
      commutes' := fun a ↦ by
        change (algebraMap ℂ_[p] S a : PowerSeries ℂ_[p]) =
          algebraMap ℂ_[p] (PowerSeries ℂ_[p]) a
        rw [TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring,
          Algebra.algebraMap_self_apply, PowerSeries.algebraMap_apply,
          Algebra.algebraMap_self_apply] }
  let P_sub : S := MvPolynomial.aeval ![X_sub, f_sub] P
  have hP_coe : (P_sub : PowerSeries ℂ_[p]) = MvPolynomial.aeval ![PowerSeries.X, f] P := by
    change subHom (MvPolynomial.aeval ![X_sub, f_sub] P) = _
    rw [MvPolynomial.comp_aeval_apply]
    have hvec : (fun i ↦ subHom (![X_sub, f_sub] i)) = ![PowerSeries.X, f] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
  refine ⟨hP_coe ▸ P_sub.2, ?_⟩
  let evHom : S →ₐ[ℂ_[p]] ℂ_[p] :=
    { toRingHom := PowerSeries.IsRestricted.evalAtHom ℂ_[p] (le_rfl : ‖z‖ ≤ ‖z‖)
      commutes' := fun a ↦ by
        change (PowerSeries.IsRestricted.evalAtHom ℂ_[p] (le_rfl : ‖z‖ ≤ ‖z‖))
          (algebraMap ℂ_[p] S a) = a
        rw [PowerSeries.IsRestricted.evalAtHom_apply,
          TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring,
          Algebra.algebraMap_self_apply, PowerSeries.evalAt_C, Algebra.algebraMap_self_apply] }
  have hev : evHom P_sub = MvPolynomial.eval ![z, f.evalAt z] P := by
    change evHom (MvPolynomial.aeval ![X_sub, f_sub] P) = _
    rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
    have hvec : (fun i ↦ evHom (![X_sub, f_sub] i)) = ![z, f.evalAt z] := by
      funext i
      fin_cases i
      · change (PowerSeries.IsRestricted.evalAtHom ℂ_[p] (le_rfl : ‖z‖ ≤ ‖z‖)) X_sub = z
        rw [PowerSeries.IsRestricted.evalAtHom_apply]
        exact PowerSeries.evalAt_X z
      · change (PowerSeries.IsRestricted.evalAtHom ℂ_[p] (le_rfl : ‖z‖ ≤ ‖z‖)) f_sub =
          f.evalAt z
        rw [PowerSeries.IsRestricted.evalAtHom_apply]
    rw [hvec]
  rw [← hP_coe]
  exact (PowerSeries.IsRestricted.evalAtHom_apply (R := ℂ_[p])
    (le_rfl : ‖z‖ ≤ ‖z‖) P_sub).symm.trans hev

/-- A polynomial `P : MvPolynomial (Fin 2) ℂ_[p]` vanishes pointwise on `(z, f.evalAt z)` for
all `z` with `‖z‖ₑ < f.radius` (when `0 < f.radius`) if and only if
`MvPolynomial.aeval ![PowerSeries.X, f] P = 0` in `PowerSeries ℂ_[p]`. -/
theorem aeval_eq_zero_iff_forall_eval_eq_zero {f : PowerSeries ℂ_[p]}
    (hfρ : 0 < f.radius) (P : MvPolynomial (Fin 2) ℂ_[p]) :
    MvPolynomial.aeval ![PowerSeries.X, f] P = 0 ↔
      ∀ z : ℂ_[p], ‖z‖ₑ < f.radius → MvPolynomial.eval ![z, f.evalAt z] P = 0 := by
  constructor
  · intro hP z hz
    rw [← (isRestricted_and_evalAt_mvPolynomial_aeval hz P).2, hP, PowerSeries.evalAt_zero]
  · intro hP
    obtain ⟨r, hr_pos, hr_lt⟩ := exists_pos_real_ofReal_lt hfρ
    have hf_res : f.IsRestricted r := PowerSeries.isRestricted_of_lt_radius hr_lt
    let S := PowerSeries.IsRestricted.subring (R := ℂ_[p]) r
    let f_sub : S := ⟨f, hf_res⟩
    let X_sub : S := ⟨PowerSeries.X, by
      rw [PowerSeries.X_eq]
      exact PowerSeries.isRestricted_monomial r 1 (1 : ℂ_[p])⟩
    let subHom : S →ₐ[ℂ_[p]] PowerSeries ℂ_[p] :=
      { toRingHom := S.subtype
        commutes' := fun a ↦ by
          change (algebraMap ℂ_[p] S a : PowerSeries ℂ_[p]) =
            algebraMap ℂ_[p] (PowerSeries ℂ_[p]) a
          rw [TauCeti.PowerSeries.coe_algebraMap_isRestrictedSubring,
            Algebra.algebraMap_self_apply, PowerSeries.algebraMap_apply,
            Algebra.algebraMap_self_apply] }
    let P_sub : S := MvPolynomial.aeval ![X_sub, f_sub] P
    have hP_coe : (P_sub : PowerSeries ℂ_[p]) = MvPolynomial.aeval ![PowerSeries.X, f] P := by
      change subHom P_sub = _
      rw [MvPolynomial.comp_aeval_apply]
      have hvec : (fun i ↦ subHom (![X_sub, f_sub] i)) = ![PowerSeries.X, f] := by
        funext i
        fin_cases i <;> rfl
      rw [hvec]
    have hG_res : (MvPolynomial.aeval ![PowerSeries.X, f] P).IsRestricted r :=
      hP_coe ▸ P_sub.2
    let B : Set ℂ_[p] := {z : ℂ_[p] | ‖z‖ₑ < ‖r‖ₑ}
    have hB_inf : B.Infinite := by
      intro hfin
      exact uncountable_ball_enorm p (eNorm_pos.mpr hr_pos.ne') hfin.countable
    refine hG_res.eq_zero_of_infinite_of_evalAt_eq_zero hB_inf ?_ ?_
    · intro z hz
      change ‖z‖ₑ < ‖r‖ₑ at hz
      have hlt : ‖z‖ < r := by
        rw [← eNorm_norm z, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (norm_nonneg z), abs_of_pos hr_pos,
          ENNReal.ofReal_lt_ofReal_iff hr_pos] at hz
        exact hz
      exact hlt.le
    · intro z hz
      change ‖z‖ₑ < ‖r‖ₑ at hz
      have hz_rad : ‖z‖ₑ < f.radius := lt_trans hz hr_lt
      rw [(isRestricted_and_evalAt_mvPolynomial_aeval hz_rad P).2]
      exact hP z hz_rad

/-- Mapping coefficients along `K.subtype` commutes with
`MvPolynomial.aeval ![PowerSeries.X, fK]`. -/
private theorem map_aeval_subring_series (K : Subfield ℂ_[p]) {f : PowerSeries ℂ_[p]}
    (hfK : ∀ k, f.coeff k ∈ K) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![PowerSeries.X, f.toSubring K.toSubring hfK] P).map K.subtype =
      MvPolynomial.aeval ![PowerSeries.X, f] (MvPolynomial.map K.subtype P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  change (PowerSeries.map K.subtype)
    (MvPolynomial.eval₂ (algebraMap K (PowerSeries K))
      ![PowerSeries.X, f.toSubring K.toSubring hfK] P) = _
  rw [MvPolynomial.eval₂_map]
  have hhom : ((PowerSeries.map K.subtype).comp (algebraMap K (PowerSeries K))) =
      (algebraMap ℂ_[p] (PowerSeries ℂ_[p])).comp K.subtype := by
    ext a
    simp
  have hvec : (fun i : Fin 2 ↦
      (PowerSeries.map K.subtype) (![PowerSeries.X, f.toSubring K.toSubring hfK] i)) =
      ![PowerSeries.X, f] := by
    funext i
    fin_cases i
    · simp
    · exact f.map_toSubring K.toSubring hfK
  rw [← hhom, ← hvec]
  exact MvPolynomial.hom_eval₂ P (algebraMap K (PowerSeries K))
    (PowerSeries.map K.subtype) ![PowerSeries.X, f.toSubring K.toSubring hfK]

/-- Mapping coefficients of a multivariate polynomial does not increase total degree. -/
private theorem mvPolynomial_totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_le fun _ hs ↦ MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f P hs)

/-- Mapping a scalar multiple of a multivariate polynomial along a ring homomorphism. -/
private theorem mvPolynomial_map_smul {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (c : R) (p : MvPolynomial σ R) :
    MvPolynomial.map f (c • p) = f c • MvPolynomial.map f p := by
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
    ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]

/-- An injective linear map from a finite-dimensional vector space into `ℕ → F` restricts to an
injective map on finitely many coordinates. -/
private theorem exists_finset_inj_of_linear_injective {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (Φ : V →ₗ[F] (ℕ → F)) (hΦ : Function.Injective Φ) :
    ∃ T₀ : Finset ℕ, ∀ v : V, (∀ k ∈ T₀, Φ v k = 0) → v = 0 := by
  classical
  let W : Finset ℕ → Submodule F V := fun T ↦
    { carrier := {v : V | ∀ k ∈ T, Φ v k = 0}
      add_mem' := fun hv hw k hk ↦ by simp [map_add, hv k hk, hw k hk]
      zero_mem' := fun k _ ↦ by simp
      smul_mem' := fun c v hv k hk ↦ by simp [map_smul, hv k hk] }
  let D : Set ℕ := {d : ℕ | ∃ T : Finset ℕ, Module.finrank F (W T) = d}
  have hD_ne : D.Nonempty := ⟨Module.finrank F (W ∅), ∅, rfl⟩
  obtain ⟨T₀, hT₀⟩ := Nat.sInf_mem hD_ne
  refine ⟨T₀, fun v hv ↦ ?_⟩
  have hW_bot : W T₀ = ⊥ := by
    by_contra hne
    obtain ⟨w, hw_mem, hw_ne⟩ := (Submodule.ne_bot_iff _).mp hne
    have hΦw_ne : Φ w ≠ 0 := fun h ↦ hw_ne (hΦ (by simpa using h))
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hΦw_ne
    have hlt : W (insert k T₀) < W T₀ := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx j hj
        exact hx j (Finset.mem_insert_of_mem hj)
      · intro heq
        have hw_ins : w ∈ W (insert k T₀) := heq ▸ hw_mem
        exact hk (hw_ins k (Finset.mem_insert_self k T₀))
    have hfin_lt : Module.finrank F (W (insert k T₀)) < Module.finrank F (W T₀) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    rw [hT₀] at hfin_lt
    have hmem : Module.finrank F (W (insert k T₀)) ∈ D := ⟨insert k T₀, rfl⟩
    exact absurd (Nat.sInf_le hmem) (not_le_of_gt hfin_lt)
  have hv' : v ∈ W T₀ := hv
  rwa [hW_bot, Submodule.mem_bot] at hv'

/-- If `K ≤ ℂ_[p]` is a subfield, `f : PowerSeries ℂ_[p]` has coefficients in `K` and positive
radius of convergence `0 < f.radius`, and `f` is algebraic of minimal total degree `n` over
`ℂ_[p][z]`, then `f` is algebraic of minimal total degree `n` over `K[z]`. -/
theorem lemma1_algebraic_descent (K : Subfield ℂ_[p]) {f : PowerSeries ℂ_[p]}
    (hfK : ∀ k, f.coeff k ∈ K) (hfρ : 0 < f.radius)
    {n : ℕ} (hdeg : isAlgebraicOfDegree ⊤ f n) :
    isAlgebraicOfDegree K f n := by
  classical
  rw [isAlgebraicOfDegree_def] at hdeg ⊢
  have hmin : ∀ Q : MvPolynomial (Fin 2) K, Q ≠ 0 →
      (∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
        MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype Q) = 0) →
      n ≤ Q.totalDegree := by
    intro Q hQ0 hQz
    let ι : K →+* (⊤ : Subfield ℂ_[p]) :=
      K.subtype.codRestrict (⊤ : Subfield ℂ_[p]).toSubring fun _ ↦ trivial
    have hι_inj : Function.Injective ι := fun a b h ↦
      Subtype.ext (congrArg (fun x : (⊤ : Subfield ℂ_[p]) ↦ (x : ℂ_[p])) h)
    let Q_top : MvPolynomial (Fin 2) (⊤ : Subfield ℂ_[p]) := MvPolynomial.map ι Q
    have hQ_top0 : Q_top ≠ 0 := fun h ↦
      hQ0 (MvPolynomial.map_injective ι hι_inj (by simpa [Q_top] using h))
    have hQ_top_eval : ∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
        MvPolynomial.eval ![z, f.evalAt z]
          (MvPolynomial.map (⊤ : Subfield ℂ_[p]).subtype Q_top) = 0 := by
      intro z hz
      have hcomp : (⊤ : Subfield ℂ_[p]).subtype.comp ι = K.subtype := by
        ext x
        rfl
      dsimp only [Q_top]
      rw [MvPolynomial.map_map, hcomp]
      exact hQz z hz
    have hle := hdeg.2 Q_top hQ_top0 hQ_top_eval
    exact hle.trans (mvPolynomial_totalDegree_map_le ι Q)
  refine ⟨?_, hmin⟩
  obtain ⟨⟨P_top, hP_top0, hP_top_deg, hP_top_eval⟩, _⟩ := hdeg
  let Pℂ : MvPolynomial (Fin 2) ℂ_[p] := MvPolynomial.map (⊤ : Subfield ℂ_[p]).subtype P_top
  have hPℂ_ne : Pℂ ≠ 0 := by
    intro h
    apply hP_top0
    exact MvPolynomial.map_injective _ (fun _ _ h' ↦ Subtype.ext h') (by simpa using h)
  have hPℂ_deg : Pℂ.totalDegree ≤ n :=
    (mvPolynomial_totalDegree_map_le _ P_top).trans hP_top_deg.le
  have hPℂ_aeval : MvPolynomial.aeval ![PowerSeries.X, f] Pℂ = 0 :=
    (aeval_eq_zero_iff_forall_eval_eq_zero hfρ Pℂ).mpr hP_top_eval
  let fK : PowerSeries K := f.toSubring K.toSubring hfK
  let V := MvPolynomial.restrictTotalDegree (Fin 2) K n
  let Φ : V →ₗ[K] (ℕ → K) :=
    { toFun := fun P k ↦ (MvPolynomial.aeval ![PowerSeries.X, fK] P.1).coeff k
      map_add' := fun P Q ↦ by
        funext k
        simp [map_add]
      map_smul' := fun c P ↦ by
        funext k
        simp [Algebra.smul_def, PowerSeries.coeff_C_mul] }
  have hnot_inj : ¬Function.Injective Φ := by
    intro hΦ_inj
    obtain ⟨T₀, hT₀_inj⟩ := exists_finset_inj_of_linear_injective Φ hΦ_inj
    let Φ₀ : V →ₗ[K] (T₀ → K) :=
      { toFun := fun v k ↦ Φ v k.1
        map_add' := fun v w ↦ by funext k; simp
        map_smul' := fun c v ↦ by funext k; simp }
    have hker : LinearMap.ker Φ₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      exact hT₀_inj v fun k hk ↦ congrFun hv ⟨k, hk⟩
    obtain ⟨Ψ₀, hΨ₀⟩ := Φ₀.exists_leftInverse_of_injective hker
    have he_mem : ∀ m ∈ Pℂ.support,
        (MvPolynomial.monomial m (1 : K)) ∈ V := by
      intro m hm
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_monomial_le m (1 : K)).trans
        ((Finset.le_sup (f := fun s ↦ Finsupp.sum s fun _ e ↦ e) hm).trans hPℂ_deg)
    have hPℂ_zero : Pℂ = 0 := by
      have hsum : Pℂ =
          ∑ m ∈ Pℂ.support, Pℂ.coeff m • MvPolynomial.monomial m (1 : ℂ_[p]) := by
        conv_lhs => rw [Pℂ.as_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      let φ : (Fin 2 →₀ ℕ) → T₀ → K := fun m k ↦
        (MvPolynomial.aeval ![PowerSeries.X, fK] (MvPolynomial.monomial m (1 : K))).coeff k.1
      have hmon : ∀ m ∈ Pℂ.support,
          MvPolynomial.monomial m (1 : ℂ_[p]) =
            ∑ k : T₀, (K.subtype (φ m k)) •
              MvPolynomial.map K.subtype (Ψ₀ (Pi.single k 1)).1 := by
        intro m hm
        let e : V := ⟨MvPolynomial.monomial m 1, he_mem m hm⟩
        have hΦe : Φ₀ e = ∑ k : T₀, (φ m k) • Pi.single k (1 : K) := by
          funext j
          simp [Φ₀, Φ, e, φ, Finset.sum_apply, Pi.single_apply]
        have hΨe : e = ∑ k : T₀, (φ m k) • Ψ₀ (Pi.single k 1) := by
          calc e = Ψ₀ (Φ₀ e) := (LinearMap.congr_fun hΨ₀ e).symm
            _ = Ψ₀ (∑ k : T₀, (φ m k) • Pi.single k (1 : K)) := by rw [hΦe]
            _ = ∑ k : T₀, (φ m k) • Ψ₀ (Pi.single k 1) := by simp [map_sum, map_smul]
        have hval := congrArg (fun x : V ↦ MvPolynomial.map K.subtype x.1) hΨe
        simp only [e, Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.map_monomial,
          map_one, map_sum, mvPolynomial_map_smul] at hval
        exact hval
      have hcoeff : ∀ k : T₀,
          ∑ m ∈ Pℂ.support, Pℂ.coeff m * K.subtype (φ m k) =
            (MvPolynomial.aeval ![PowerSeries.X, f] Pℂ).coeff k.1 := by
        intro k
        have hcoeff_m (m : Fin 2 →₀ ℕ) :
            K.subtype (φ m k) =
              (MvPolynomial.aeval ![PowerSeries.X, f]
                (MvPolynomial.monomial m (1 : ℂ_[p]))).coeff k.1 := by
          have hmap := congrArg (PowerSeries.coeff k.1)
            (map_aeval_subring_series K hfK (MvPolynomial.monomial m (1 : K)))
          rw [PowerSeries.coeff_map, MvPolynomial.map_monomial, K.subtype.map_one] at hmap
          exact hmap
        conv_rhs => rw [hsum]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hcoeff_m m]
      rw [hsum]
      calc ∑ m ∈ Pℂ.support, Pℂ.coeff m • MvPolynomial.monomial m (1 : ℂ_[p])
          = ∑ m ∈ Pℂ.support, Pℂ.coeff m •
              ∑ k : T₀, (K.subtype (φ m k)) •
                MvPolynomial.map K.subtype (Ψ₀ (Pi.single k 1)).1 := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [hmon m hm]
        _ = ∑ k : T₀, (∑ m ∈ Pℂ.support, Pℂ.coeff m * K.subtype (φ m k)) •
              MvPolynomial.map K.subtype (Ψ₀ (Pi.single k 1)).1 := by
              simp_rw [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.sum_smul]
        _ = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [hcoeff k, hPℂ_aeval, map_zero, zero_smul]
    exact hPℂ_ne hPℂ_zero
  obtain ⟨P₁, P₂, hΦ_eq, hP_ne⟩ := Function.not_injective_iff.mp hnot_inj
  let P₀ : V := P₁ - P₂
  have hP₀_ne : P₀.1 ≠ 0 := fun h ↦ hP_ne (Subtype.ext (sub_eq_zero.mp h))
  have hP₀_ker : Φ P₀ = 0 := by simp [P₀, hΦ_eq]
  have hP₀_aeval_K : MvPolynomial.aeval ![PowerSeries.X, fK] P₀.1 = 0 :=
    PowerSeries.ext fun k ↦ congrFun hP₀_ker k
  have hP₀_aeval_ℂ :
      MvPolynomial.aeval ![PowerSeries.X, f] (MvPolynomial.map K.subtype P₀.1) = 0 := by
    rw [← map_aeval_subring_series K hfK P₀.1]
    simp [fK, hP₀_aeval_K]
  have hP₀_eval : ∀ z : ℂ_[p], ‖z‖ₑ < f.radius →
      MvPolynomial.eval ![z, f.evalAt z] (MvPolynomial.map K.subtype P₀.1) = 0 :=
    (aeval_eq_zero_iff_forall_eval_eq_zero hfρ (MvPolynomial.map K.subtype P₀.1)).mp hP₀_aeval_ℂ
  have hP₀_deg_le : P₀.1.totalDegree ≤ n := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp P₀.2
  have hP₀_deg_ge : n ≤ P₀.1.totalDegree := hmin P₀.1 hP₀_ne hP₀_eval
  exact ⟨P₀.1, hP₀_ne, le_antisymm hP₀_deg_le hP₀_deg_ge, hP₀_eval⟩

/-- Convert a bivariate polynomial `P : MvPolynomial (Fin 2) K` into a univariate polynomial over
`PowerSeries K` by mapping `X₀ ↦ Polynomial.C PowerSeries.X` and `X₁ ↦ Polynomial.X`. -/
private noncomputable def toPolyPowerSeries (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial (PowerSeries K) :=
  MvPolynomial.aeval ![Polynomial.C (PowerSeries.X), Polynomial.X]

private theorem toPolyPowerSeries_monomial {K : Type*} [CommRing K] (m : Fin 2 →₀ ℕ) (c : K) :
    toPolyPowerSeries K (MvPolynomial.monomial m c) =
      Polynomial.monomial (m 1) (PowerSeries.monomial (m 0) c) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
  simp only [toPolyPowerSeries, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  rw [IsScalarTower.algebraMap_apply K (PowerSeries K) (Polynomial (PowerSeries K)),
    Polynomial.algebraMap_eq, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
    ← mul_assoc, ← map_pow Polynomial.C, ← map_mul Polynomial.C, Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  ext k
  rw [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_monomial]

private theorem toPolyPowerSeries_injective (K : Type*) [CommRing K] :
    Function.Injective (toPolyPowerSeries K) := by
  intro P Q hPQ
  rw [← sub_eq_zero] at hPQ ⊢
  rw [← map_sub] at hPQ
  set R := P - Q
  ext m
  by_contra hm
  have hm_supp : m ∈ R.support := Finsupp.mem_support_iff.mpr hm
  have hcoeff : ((toPolyPowerSeries K R).coeff (m 1)).coeff (m 0) = 0 := by
    rw [hPQ, Polynomial.coeff_zero, map_zero]
  rw [R.as_sum, map_sum, Polynomial.finsetSum_coeff, map_sum] at hcoeff
  have hsingle :
      (∑ n ∈ R.support,
        ((toPolyPowerSeries K (MvPolynomial.monomial n (R.coeff n))).coeff (m 1)).coeff
          (m 0)) = R.coeff m := by
    trans ((toPolyPowerSeries K (MvPolynomial.monomial m (R.coeff m))).coeff (m 1)).coeff
        (m 0)
    · refine Finset.sum_eq_single m ?_ (fun h ↦ absurd hm_supp h)
      intro n _ hn
      rw [toPolyPowerSeries_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h1
      · rw [PowerSeries.coeff_monomial]
        have h0 : m 0 ≠ n 0 := by
          intro h0
          apply hn
          ext i
          fin_cases i
          · exact h0.symm
          · exact h1
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h h0)
      · simp
    · simp [toPolyPowerSeries_monomial]
  rw [hsingle] at hcoeff
  exact hm hcoeff

private theorem eval_toPolyPowerSeries {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K)
    (g : PowerSeries K) :
    (toPolyPowerSeries K P).eval g = MvPolynomial.aeval ![PowerSeries.X, g] P := by
  let ev : Polynomial (PowerSeries K) →ₐ[K] PowerSeries K :=
    { toRingHom := Polynomial.evalRingHom g
      commutes' := fun c ↦ by
        simp [IsScalarTower.algebraMap_apply K (PowerSeries K) (Polynomial (PowerSeries K))] }
  change ev (toPolyPowerSeries K P) = _
  rw [toPolyPowerSeries, MvPolynomial.comp_aeval_apply]
  have hvec : (fun i : Fin 2 ↦ ev (![Polynomial.C PowerSeries.X, Polynomial.X] i)) =
      ![PowerSeries.X, g] := by
    funext i
    fin_cases i
    · change Polynomial.eval g (Polynomial.C PowerSeries.X) = PowerSeries.X
      simp
    · change Polynomial.eval g Polynomial.X = g
      simp
  rw [hvec]

/-- For any countable subfield `K ≤ ℂ_[p]` and any `0 < ρ`, the set of power series
`f : PowerSeries ℂ_[p]` with coefficients in `K` and radius `ρ` that are not transcendental
analytic is countable. -/
theorem corollary1_countable_algebraic (K : Subfield ℂ_[p]) (hK : Countable K)
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    {f : PowerSeries ℂ_[p] |
      (∀ k, f.coeff k ∈ K) ∧ f.radius = ρ ∧ ¬isTranscendentalAnalytic f}.Countable := by
  classical
  have : Countable K := hK
  let ι : PowerSeries K → PowerSeries ℂ_[p] := PowerSeries.map K.subtype
  let U : Set (PowerSeries K) :=
    ⋃ P ∈ {P : MvPolynomial (Fin 2) K | P ≠ 0},
      {g : PowerSeries K | (toPolyPowerSeries K P).IsRoot g}
  have hU_cnt : U.Countable := by
    refine Set.Countable.biUnion (Set.to_countable _) fun P hP ↦ ?_
    have hQ_ne : toPolyPowerSeries K P ≠ 0 := by
      intro h0
      exact hP (toPolyPowerSeries_injective K (by simpa using h0))
    have hfin : {g : PowerSeries K | (toPolyPowerSeries K P).IsRoot g}.Finite := by
      refine (toPolyPowerSeries K P).roots.toFinset.finite_toSet.subset ?_
      intro g hg
      simpa [Polynomial.mem_roots hQ_ne] using hg
    exact hfin.countable
  have him_cnt : (ι '' U).Countable := hU_cnt.image ι
  refine him_cnt.mono ?_
  intro f ⟨hfK, hfρ_eq, hf_not_tr⟩
  have hfρ : 0 < f.radius := hfρ_eq.symm ▸ hρ
  rw [isTranscendentalAnalytic_iff_not_isAlgebraicOver_top, not_not] at hf_not_tr
  obtain ⟨n, hn⟩ := exists_isAlgebraicOfDegree_top hf_not_tr
  rw [isAlgebraicOfDegree_def] at hn
  have hn' := lemma1_algebraic_descent K hfK hfρ (isAlgebraicOfDegree_def ⊤ f n |>.mpr hn)
  rw [isAlgebraicOfDegree_def] at hn'
  obtain ⟨⟨P, hP_ne, _, hP_eval⟩, _⟩ := hn'
  let fK : PowerSeries K := f.toSubring K.toSubring hfK
  have hfK_aeval : MvPolynomial.aeval ![PowerSeries.X, fK] P = 0 := by
    have hℂ :=
      (aeval_eq_zero_iff_forall_eval_eq_zero hfρ (MvPolynomial.map K.subtype P)).mpr hP_eval
    rw [← map_aeval_subring_series K hfK P] at hℂ
    exact PowerSeries.map_injective K.subtype K.subtype_injective (by simpa [fK] using hℂ)
  refine ⟨fK, Set.mem_iUnion₂.mpr ⟨P, hP_ne, ?_⟩, ?_⟩
  · change (toPolyPowerSeries K P).eval fK = 0
    rw [eval_toPolyPowerSeries, hfK_aeval]
  · exact f.map_toSubring K.toSubring hfK

end Lemma1AndCorollary1

end Papers.arxiv_2407_13015
