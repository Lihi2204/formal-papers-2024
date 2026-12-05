module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2403_02543.LineError
public import Papers.arxiv_2403_02543.LowDegreeBivariate

import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Polynomial Reconstruction and `GL₂`-Covariant 2-Plane Polynomials

This module provides the exact global polynomial reconstruction lemma and the affine 2-plane
pullback / `GL₂`-covariance infrastructure used in the general-`n` Friedl–Sudan low-degree test:

1. `mvPoly_of_forall_line_deg_le`: any function `h : F^n → F` whose restriction to every affine
   line agrees with a univariate polynomial of degree `≤ d` (with `2 * d < |F|`) is the evaluation
   of an `n`-variate polynomial of total degree `≤ d`.
2. `indepPairs`, `planeMap`, `planeDir`, `planeF`, `planeG`, `gl2Act`, `gl2Equiv`,
   `linePointError_plane_gl2`, `sum_indepPairs_linePointError_le`: affine 2-plane averaging and
   `GL₂`-invariance.
3. `GoodPlane`, `bivariate_poly_unique`, `planePoly`, `planePoly_spec`, `eval_planePoly_gl2`:
   unique canonical bivariate polynomial on good 2-planes and its `GL₂`-covariance.

## Main results

* `Papers.arxiv_2403_02543.mvPoly_of_forall_line_deg_le`: linewise degree `≤ d` implies global
  total degree `≤ d`.
* `Papers.arxiv_2403_02543.sum_indepPairs_linePointError_le`: average 2-plane line-point error.
* `Papers.arxiv_2403_02543.eval_planePoly_gl2`: `GL₂`-covariance of `planePoly` on good 2-planes.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset Polynomial
open scoped BigOperators

/-! ### Exact Global Polynomial Reconstruction from Linewise Degree `≤ d` -/

private theorem totalDegree_le_of_forall_line_deg_le {m d : ℕ} {F : Type*}
    [Field F] [Fintype F]
    (H : MvPolynomial (Fin m) F) (h2d : H.totalDegree ≤ 2 * d) (hdq : 2 * d < Fintype.card F)
    (hlines : ∀ u v : Fin m → F, ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ t : F, MvPolynomial.eval (u + t • v) H = p.eval t) :
    H.totalDegree ≤ d := by
  classical
  by_contra hgt
  push Not at hgt
  set k := H.totalDegree
  have hk_pos : 0 < k := by omega
  have hcomp_ne : MvPolynomial.homogeneousComponent k H ≠ 0 := by
    intro h0
    have hlt : H.totalDegree < k := by
      by_cases hH0 : H = 0
      · subst hH0; rw [MvPolynomial.totalDegree_zero]; exact hk_pos
      · rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hk_pos]
        intro s hs
        have hle : s.sum (fun _ e => e) ≤ k :=
          Finset.le_sup (f := fun s' : Fin m →₀ ℕ => s'.sum fun _ e => e) hs
        rcases hle.eq_or_lt with hEq | hLt
        · have hcoeff : (MvPolynomial.homogeneousComponent k H).coeff s = H.coeff s := by
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (show s.degree = k from hEq)]
          rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
          exact absurd hcoeff.symm (MvPolynomial.mem_support_iff.mp hs)
        · exact hLt
    omega
  have hcomp_deg : (MvPolynomial.homogeneousComponent k H).totalDegree ≤ k := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    have hne := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_homogeneousComponent] at hne
    split_ifs at hne with hsk
    · exact le_of_eq hsk
    · exact absurd rfl hne
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hcomp_ne hcomp_deg
  have hlt_card :
      (Finset.univ.filter fun v : Fin m → F =>
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent k H) = 0).card <
      Fintype.card F ^ m := by
    by_contra hge
    push Not at hge
    have hmul : Fintype.card F ^ m * Fintype.card F ≤ k * Fintype.card F ^ m :=
      (Nat.mul_le_mul_right _ hge).trans hsz
    have hq_le : Fintype.card F ≤ k := by
      rw [mul_comm (Fintype.card F ^ m)] at hmul
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) m)
    omega
  have hex : ∃ v : Fin m → F,
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent k H) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfull : (Finset.univ.filter fun v : Fin m → F =>
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent k H) = 0) = Finset.univ := by
      ext v; simp [hall v]
    rw [hfull, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hlt_card
    exact lt_irrefl _ hlt_card
  obtain ⟨v, hv⟩ := hex
  obtain ⟨p, hp_deg, hp_eval⟩ := hlines 0 v
  have hdiff_eq : H.restrictAffineLine 0 v = p := by
    by_contra hne
    have hsub_ne : H.restrictAffineLine 0 v - p ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (H.restrictAffineLine 0 v - p).natDegree ≤ k :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (MvPolynomial.natDegree_restrictAffineLine_le H 0 v) (hp_deg.trans hgt.le))
    have hroots : Fintype.card F ≤ (H.restrictAffineLine 0 v - p).natDegree := by
      rw [← Finset.card_univ]
      refine Polynomial.card_le_degree_of_subset_roots fun t _ => ?_
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero,
        MvPolynomial.eval_restrictAffineLine, hp_eval t]
    omega
  have hc := congrArg (fun q : Polynomial F => q.coeff k) hdiff_eq
  rw [coeff_restrictAffineLine_top H le_rfl 0 v,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg hgt)] at hc
  exact hv hc

/-- **Exact line-to-global polynomial reconstruction**: if `h : F^n → F` agrees with a univariate
polynomial of degree `≤ d` on every affine line and `2 * d < |F|`, then `h` is the evaluation of
an `n`-variate polynomial of total degree `≤ d`. -/
theorem mvPoly_of_forall_line_deg_le {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    (h : (Fin n → F) → F) (hdq : 2 * d < Fintype.card F)
    (hlines : ∀ u v : Fin n → F, ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ t : F, h (u + t • v) = p.eval t) :
    ∃ H : MvPolynomial (Fin n) F, H.totalDegree ≤ d ∧ ∀ z, MvPolynomial.eval z H = h z := by
  classical
  induction n with
  | zero =>
    refine ⟨MvPolynomial.C (h Fin.elim0), by simp, fun z => ?_⟩
    rw [MvPolynomial.eval_C]
    congr 1; ext i; exact Fin.elim0 i
  | succ m ih =>
    have hslice : ∀ c : F, ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ d ∧
        ∀ y : Fin m → F, MvPolynomial.eval y P = h (Fin.cons c y) := by
      intro c
      refine ih (fun y => h (Fin.cons c y)) fun u v => ?_
      obtain ⟨p, hp_deg, hp_eval⟩ := hlines (Fin.cons c u) (Fin.cons 0 v)
      refine ⟨p, hp_deg, fun t => ?_⟩
      have hvec : Fin.cons c (u + t • v) = Fin.cons c u + t • Fin.cons 0 v := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hvec, hp_eval t]
    choose P hP_deg hP_eval using hslice
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
      (show d + 1 ≤ (Finset.univ : Finset F).card by rw [Finset.card_univ]; omega)
    let H : MvPolynomial (Fin (m + 1)) F :=
      ∑ c ∈ S, Polynomial.aeval (MvPolynomial.X (0 : Fin (m + 1))) (Lagrange.basis S id c) *
        MvPolynomial.rename Fin.succ (P c)
    have hbasis_deg (c : F) (hc : c ∈ S) : (Lagrange.basis S id c).natDegree ≤ d := by
      have h1 := Lagrange.degree_basis (v := id) (s := S) (Set.injOn_id (S : Set F)) hc
      rw [hScard] at h1
      have hne : Lagrange.basis S id c ≠ 0 := by
        intro h0
        have hself : (Lagrange.basis S id c).eval c = 1 :=
          Lagrange.eval_basis_self (v := id) (Set.injOn_id (S : Set F)) hc
        have := congrArg (Polynomial.eval c) h0
        rw [hself, Polynomial.eval_zero] at this
        exact one_ne_zero this
      rw [Polynomial.degree_eq_natDegree hne] at h1
      have hnat : (Lagrange.basis S id c).natDegree = d := by
        have h2 : ((Lagrange.basis S id c).natDegree : WithBot ℕ) = ((d : ℕ) : WithBot ℕ) := by
          simpa using h1
        exact Nat.cast_injective h2
      omega
    have haeval_X0_deg (q : Polynomial F) :
        (Polynomial.aeval (MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) F)
          q).totalDegree ≤ q.natDegree := by
      rw [Polynomial.aeval_eq_sum_range]
      refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
      have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simp [MvPolynomial.totalDegree_X, hi']
    have hH_deg2d : H.totalDegree ≤ 2 * d := by
      refine MvPolynomial.totalDegree_finsetSum_le fun c hc => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (Polynomial.aeval (MvPolynomial.X (0 : Fin (m + 1)) :
          MvPolynomial (Fin (m + 1)) F) (Lagrange.basis S id c)).totalDegree ≤ d :=
        (haeval_X0_deg _).trans (hbasis_deg c hc)
      have h2 : (MvPolynomial.rename Fin.succ (P c)).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (hP_deg c)
      omega
    have hH_eval (z : Fin (m + 1) → F) : MvPolynomial.eval z H = h z := by
      let y : Fin m → F := fun i => z i.succ
      have hz_eq : z = Fin.cons (z 0) y := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      let qH : Polynomial F :=
        ∑ c ∈ S, Polynomial.C (MvPolynomial.eval y (P c)) * Lagrange.basis S id c
      have hqH_eval (t : F) : MvPolynomial.eval (Fin.cons t y) H = qH.eval t := by
        dsimp only [H, qH]
        rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul, MvPolynomial.eval_rename, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
          Polynomial.eval_C]
        have hcomp : MvPolynomial.eval (Fin.cons t y)
            (Polynomial.aeval (MvPolynomial.X (0 : Fin (m + 1))) (Lagrange.basis S id c)) =
            (Lagrange.basis S id c).eval t := by
          rw [Polynomial.aeval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [hcomp, mul_comm]
        rfl
      have hqH_deg : qH.natDegree ≤ d :=
        Polynomial.natDegree_sum_le_of_forall_le S _ fun c hc =>
          Polynomial.natDegree_mul_le.trans (by simp [hbasis_deg c hc])
      obtain ⟨p, hp_deg, hp_eval⟩ := hlines (Fin.cons 0 y) (Fin.cons 1 0)
      have hp_eq (t : F) : h (Fin.cons t y) = p.eval t := by
        have hvec : Fin.cons t y = Fin.cons 0 y + t • Fin.cons 1 0 := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [hvec, hp_eval t]
      have hq_eq_p : qH = p := by
        by_contra hne
        have hsub_ne : qH - p ≠ 0 := sub_ne_zero.mpr hne
        have hsub_deg : (qH - p).natDegree ≤ d :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hqH_deg hp_deg)
        have hroots : S.card ≤ (qH - p).natDegree := by
          refine Polynomial.card_le_degree_of_subset_roots fun c hc => ?_
          rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero,
            ← hp_eq c, ← hP_eval c y]
          dsimp only [qH]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          rw [Finset.sum_eq_single c]
          · have hself : (Lagrange.basis S id c).eval c = 1 :=
              Lagrange.eval_basis_self (v := id) (Set.injOn_id (S : Set F)) hc
            rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hself, mul_one]
          · intro c' hc' hne'
            have h0 : (Lagrange.basis S id c').eval c = 0 :=
              Lagrange.eval_basis_of_ne (v := id) hne' hc
            rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, h0, mul_zero]
          · intro hnot; exact absurd hc hnot
        omega
      rw [hz_eq, hqH_eval, hq_eq_p, hp_eq]
    have hH_deg : H.totalDegree ≤ d :=
      totalDegree_le_of_forall_line_deg_le H hH_deg2d hdq fun u v => by
        obtain ⟨p, hp_deg, hp_eval⟩ := hlines u v
        exact ⟨p, hp_deg, fun t => (hH_eval _).trans (hp_eval t)⟩
    exact ⟨H, hH_deg, hH_eval⟩

/-! ### Linearly Independent Pairs, `GL₂` Action, and 2-Plane Pullbacks -/

/-- Ordered pairs `(v, w)` of linearly independent vectors in `Fin n → F`. -/
@[expose] def indepPairs (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Finset ((Fin n → F) × (Fin n → F)) :=
  Finset.univ.filter fun vw => vw.1 ≠ 0 ∧ ∀ c : F, vw.2 ≠ c • vw.1

theorem card_indepPairs {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (indepPairs n F).card = (Fintype.card F ^ n - 1) * (Fintype.card F ^ n - Fintype.card F) := by
  have hfiber (v : Fin n → F) (hv : v ∈ nonzeroDirs n F) :
      (Finset.univ.filter fun w : Fin n → F => ∀ c : F, w ≠ c • v).card =
        Fintype.card F ^ n - Fintype.card F := by
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hline : (Finset.univ.filter fun w : Fin n → F => ∃ c : F, w = c • v) =
        Finset.univ.image (fun c : F => c • v) := by
      ext w; simp [eq_comm]
    have hline_card : (Finset.univ.filter fun w : Fin n → F => ∃ c : F, w = c • v).card =
        Fintype.card F := by
      rw [hline, Finset.card_image_of_injective _ fun c₁ c₂ heq => by
        have hsub : (c₁ - c₂) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact heq
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0), Finset.card_univ]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → F)))
      (fun w => ∃ c : F, w = c • v)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hline_card] at htot
    have heq_f : (Finset.univ.filter fun w : Fin n → F => ¬ ∃ c : F, w = c • v) =
        Finset.univ.filter fun w : Fin n → F => ∀ c : F, w ≠ c • v := by
      ext w; simp
    rw [heq_f] at htot
    have hq_le : Fintype.card F ≤ Fintype.card F ^ n := by
      calc Fintype.card F = Fintype.card F ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right Fintype.card_pos (by omega)
    omega
  have hsum : (indepPairs n F).card = ∑ v ∈ nonzeroDirs n F,
      (Finset.univ.filter fun w : Fin n → F => ∀ c : F, w ≠ c • v).card := by
    have hpart : (indepPairs n F).card =
        ((nonzeroDirs n F).sigma fun v =>
          Finset.univ.filter fun w : Fin n → F => ∀ c : F, w ≠ c • v).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_)
        (fun p₁ _ p₂ _ h => by
          rcases p₁ with ⟨a, b⟩; rcases p₂ with ⟨c, d⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2)
        (fun q hq => ⟨(q.1, q.2), ?_, rfl⟩)
      · have hp' := (Finset.mem_filter.mp hp).2
        simp [mem_nonzeroDirs, hp'.1, hp'.2]
      · simp only [Finset.mem_sigma, mem_nonzeroDirs, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2⟩
    rw [hpart, Finset.card_sigma]
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, card_nonzeroDirs, smul_eq_mul]

/-- Affine 2-plane embedding `(a, b) ↦ x + a • v + b • w`. -/
@[expose] def planeMap {n : ℕ} {F : Type*} [Field F] (x v w : Fin n → F) (z : Fin 2 → F) :
    Fin n → F :=
  x + z 0 • v + z 1 • w

theorem planeMap_apply {n : ℕ} {F : Type*} [Field F] (x v w : Fin n → F) (z : Fin 2 → F) :
    planeMap x v w z = x + z 0 • v + z 1 • w := rfl

/-- Linear 2-plane direction map `(r₀, r₁) ↦ r₀ • v + r₁ • w`. -/
@[expose] def planeDir {n : ℕ} {F : Type*} [Field F] (v w : Fin n → F) (r : Fin 2 → F) :
    Fin n → F :=
  r 0 • v + r 1 • w

theorem planeDir_apply {n : ℕ} {F : Type*} [Field F] (v w : Fin n → F) (r : Fin 2 → F) :
    planeDir v w r = r 0 • v + r 1 • w := rfl

/-- Pullback of `f` onto the 2-plane `(x, v, w)`. -/
@[expose] def planeF {n : ℕ} {F : Type*} [Field F] (f : (Fin n → F) → F)
    (x v w : Fin n → F) : (Fin 2 → F) → F :=
  fun z => f (planeMap x v w z)

theorem planeF_apply {n : ℕ} {F : Type*} [Field F] (f : (Fin n → F) → F)
    (x v w : Fin n → F) (z : Fin 2 → F) :
    planeF f x v w z = f (planeMap x v w z) := rfl

/-- Pullback of line-polynomial table `G` onto the 2-plane `(x, v, w)`. -/
@[expose] def planeG {n : ℕ} {F : Type*} [Field F]
    (G : (Fin n → F) → (Fin n → F) → Polynomial F) (x v w : Fin n → F) :
    (Fin 2 → F) → (Fin 2 → F) → Polynomial F :=
  fun u r => G (planeMap x v w u) (planeDir v w r)

theorem planeG_apply {n : ℕ} {F : Type*} [Field F]
    (G : (Fin n → F) → (Fin n → F) → Polynomial F) (x v w : Fin n → F) (u r : Fin 2 → F) :
    planeG G x v w u r = G (planeMap x v w u) (planeDir v w r) := rfl

theorem planeMap_add_smul {n : ℕ} {F : Type*} [Field F]
    (x v w : Fin n → F) (u r : Fin 2 → F) (t : F) :
    planeMap x v w (u + t • r) = planeMap x v w u + t • planeDir v w r := by
  ext i
  simp only [planeMap, planeDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `GL₂(F)` action `(v, w) ↦ (a • v + b • w, c • v + d • w)`. -/
@[expose] def gl2Act {n : ℕ} {F : Type*} [Field F] (a b c d : F)
    (vw : (Fin n → F) × (Fin n → F)) : (Fin n → F) × (Fin n → F) :=
  (a • vw.1 + b • vw.2, c • vw.1 + d • vw.2)

theorem gl2Act_apply {n : ℕ} {F : Type*} [Field F] (a b c d : F)
    (vw : (Fin n → F) × (Fin n → F)) :
    gl2Act a b c d vw = (a • vw.1 + b • vw.2, c • vw.1 + d • vw.2) := rfl

theorem gl2Act_mem_indepPairs {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b c d : F} (hdet : a * d - b * c ≠ 0) {vw : (Fin n → F) × (Fin n → F)}
    (hvw : vw ∈ indepPairs n F) : gl2Act a b c d vw ∈ indepPairs n F := by
  have h1 : vw.1 ≠ 0 := (Finset.mem_filter.mp hvw).2.1
  have h2 : ∀ k : F, vw.2 ≠ k • vw.1 := (Finset.mem_filter.mp hvw).2.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro h0
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := fun ha0 => hdet (by simp [ha0])
      simp only [gl2Act, zero_smul, add_zero] at h0
      exact h1 ((smul_eq_zero.mp h0).resolve_left ha)
    · have : vw.2 = (-(b⁻¹ * a)) • vw.1 := by
        ext i
        have hi := congrFun h0 i
        simp only [gl2Act, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        have hb' : b * vw.2 i = -(a * vw.1 i) := by linear_combination hi
        calc vw.2 i = b⁻¹ * (b * vw.2 i) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
          _ = b⁻¹ * (-(a * vw.1 i)) := by rw [hb']
          _ = -(b⁻¹ * a) * vw.1 i := by ring
      exact h2 _ this
  · intro k hk
    have hcoeff : (c - k * a) • vw.1 + (d - k * b) • vw.2 = 0 := by
      ext i
      have hi := congrFun hk i
      simp only [gl2Act, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    by_cases hdb : d - k * b = 0
    · have hca : c - k * a ≠ 0 := fun h0 => hdet (by
        have hd : d = k * b := sub_eq_zero.mp hdb
        have hc : c = k * a := sub_eq_zero.mp h0
        rw [hd, hc]; ring)
      rw [hdb, zero_smul, add_zero] at hcoeff
      exact h1 ((smul_eq_zero.mp hcoeff).resolve_left hca)
    · have : vw.2 = (-((d - k * b)⁻¹ * (c - k * a))) • vw.1 := by
        ext i
        have hi := congrFun hcoeff i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        have hmul : (d - k * b) * vw.2 i = -((c - k * a) * vw.1 i) := by linear_combination hi
        calc vw.2 i = (d - k * b)⁻¹ * ((d - k * b) * vw.2 i) := by
              rw [← mul_assoc, inv_mul_cancel₀ hdb, one_mul]
          _ = (d - k * b)⁻¹ * (-((c - k * a) * vw.1 i)) := by rw [hmul]
          _ = -((d - k * b)⁻¹ * (c - k * a)) * vw.1 i := by ring
      exact h2 _ this

/-- Bijection on `indepPairs n F` induced by an invertible `2 × 2` matrix. -/
@[expose] noncomputable def gl2Equiv {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b c d : F} (hdet : a * d - b * c ≠ 0) :
    {vw // vw ∈ indepPairs n F} ≃ {vw // vw ∈ indepPairs n F} where
  toFun vw := ⟨gl2Act a b c d vw.1, gl2Act_mem_indepPairs hdet vw.2⟩
  invFun vw :=
    let det := a * d - b * c
    ⟨gl2Act (det⁻¹ * d) (-(det⁻¹ * b)) (-(det⁻¹ * c)) (det⁻¹ * a) vw.1,
      gl2Act_mem_indepPairs (by
        have : (det⁻¹ * d) * (det⁻¹ * a) - (-(det⁻¹ * b)) * (-(det⁻¹ * c)) = det⁻¹ := by
          have h1 : (det⁻¹ * d) * (det⁻¹ * a) - (-(det⁻¹ * b)) * (-(det⁻¹ * c)) =
              det⁻¹ * (det⁻¹ * det) := by dsimp only [det]; ring
          rw [h1, inv_mul_cancel₀ hdet, mul_one]
        rw [this]; exact inv_ne_zero hdet) vw.2⟩
  left_inv vw := by
    apply Subtype.ext
    ext i <;>
    · simp only [gl2Act, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hinv : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hdet
      first
      | calc (a * d - b * c)⁻¹ * d * (a * vw.1.1 i + b * vw.1.2 i) +
              -((a * d - b * c)⁻¹ * b) * (c * vw.1.1 i + d * vw.1.2 i)
            = ((a * d - b * c)⁻¹ * (a * d - b * c)) * vw.1.1 i := by ring
          _ = vw.1.1 i := by rw [hinv, one_mul]
      | calc -((a * d - b * c)⁻¹ * c) * (a * vw.1.1 i + b * vw.1.2 i) +
              (a * d - b * c)⁻¹ * a * (c * vw.1.1 i + d * vw.1.2 i)
            = ((a * d - b * c)⁻¹ * (a * d - b * c)) * vw.1.2 i := by ring
          _ = vw.1.2 i := by rw [hinv, one_mul]
  right_inv vw := by
    apply Subtype.ext
    ext i <;>
    · simp only [gl2Act, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hinv : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hdet
      first
      | calc a * ((a * d - b * c)⁻¹ * d * vw.1.1 i + -((a * d - b * c)⁻¹ * b) * vw.1.2 i) +
              b * (-((a * d - b * c)⁻¹ * c) * vw.1.1 i + (a * d - b * c)⁻¹ * a * vw.1.2 i)
            = ((a * d - b * c)⁻¹ * (a * d - b * c)) * vw.1.1 i := by ring
          _ = vw.1.1 i := by rw [hinv, one_mul]
      | calc c * ((a * d - b * c)⁻¹ * d * vw.1.1 i + -((a * d - b * c)⁻¹ * b) * vw.1.2 i) +
              d * (-((a * d - b * c)⁻¹ * c) * vw.1.1 i + (a * d - b * c)⁻¹ * a * vw.1.2 i)
            = ((a * d - b * c)⁻¹ * (a * d - b * c)) * vw.1.2 i := by ring
          _ = vw.1.2 i := by rw [hinv, one_mul]

@[simp]
theorem gl2Equiv_coe_apply {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b c d : F} (hdet : a * d - b * c ≠ 0) (vw : {vw // vw ∈ indepPairs n F}) :
    (gl2Equiv hdet vw : (Fin n → F) × (Fin n → F)) = gl2Act a b c d vw.1 := rfl

/-- Linear pullback of a 2-variable coordinate vector under `gl2Act a b c d`. -/
@[expose] def gl2Vec {F : Type*} [Field F] (a b c d : F) (z : Fin 2 → F) : Fin 2 → F :=
  fun i => if i = 0 then a * z 0 + c * z 1 else b * z 0 + d * z 1

theorem planeMap_gl2Act {n : ℕ} {F : Type*} [Field F] (x : Fin n → F)
    (a b c d : F) (vw : (Fin n → F) × (Fin n → F)) (z : Fin 2 → F) :
    planeMap x (gl2Act a b c d vw).1 (gl2Act a b c d vw).2 z =
      planeMap x vw.1 vw.2 (gl2Vec a b c d z) := by
  ext i
  have h0 : gl2Vec a b c d z 0 = a * z 0 + c * z 1 := ite_eq_left rfl
  have h1 : gl2Vec a b c d z 1 = b * z 0 + d * z 1 := ite_eq_right (by decide)
  simp only [planeMap, gl2Act, h0, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem planeDir_gl2Act {n : ℕ} {F : Type*} [Field F]
    (a b c d : F) (vw : (Fin n → F) × (Fin n → F)) (r : Fin 2 → F) :
    planeDir (gl2Act a b c d vw).1 (gl2Act a b c d vw).2 r =
      planeDir vw.1 vw.2 (gl2Vec a b c d r) := by
  ext i
  have h0 : gl2Vec a b c d r 0 = a * r 0 + c * r 1 := ite_eq_left rfl
  have h1 : gl2Vec a b c d r 1 = b * r 0 + d * r 1 := ite_eq_right (by decide)
  simp only [planeDir, gl2Act, h0, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def gl2VecEquiv {F : Type*} [Field F] {a b c d : F}
    (hdet : a * d - b * c ≠ 0) : (Fin 2 → F) ≃ (Fin 2 → F) where
  toFun := gl2Vec a b c d
  invFun :=
    let det := a * d - b * c
    gl2Vec (det⁻¹ * d) (-(det⁻¹ * b)) (-(det⁻¹ * c)) (det⁻¹ * a)
  left_inv z := by
    ext i
    have hinv : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hdet
    fin_cases i
    · change (a * d - b * c)⁻¹ * d * (a * z 0 + c * z 1) +
        -((a * d - b * c)⁻¹ * c) * (b * z 0 + d * z 1) = z 0
      calc (a * d - b * c)⁻¹ * d * (a * z 0 + c * z 1) +
            -((a * d - b * c)⁻¹ * c) * (b * z 0 + d * z 1)
          = ((a * d - b * c)⁻¹ * (a * d - b * c)) * z 0 := by ring
        _ = z 0 := by rw [hinv, one_mul]
    · change -((a * d - b * c)⁻¹ * b) * (a * z 0 + c * z 1) +
        (a * d - b * c)⁻¹ * a * (b * z 0 + d * z 1) = z 1
      calc -((a * d - b * c)⁻¹ * b) * (a * z 0 + c * z 1) +
            (a * d - b * c)⁻¹ * a * (b * z 0 + d * z 1)
          = ((a * d - b * c)⁻¹ * (a * d - b * c)) * z 1 := by ring
        _ = z 1 := by rw [hinv, one_mul]
  right_inv z := by
    ext i
    have hinv : (a * d - b * c)⁻¹ * (a * d - b * c) = 1 := inv_mul_cancel₀ hdet
    fin_cases i
    · change a * ((a * d - b * c)⁻¹ * d * z 0 + -((a * d - b * c)⁻¹ * c) * z 1) +
        c * (-((a * d - b * c)⁻¹ * b) * z 0 + (a * d - b * c)⁻¹ * a * z 1) = z 0
      calc a * ((a * d - b * c)⁻¹ * d * z 0 + -((a * d - b * c)⁻¹ * c) * z 1) +
            c * (-((a * d - b * c)⁻¹ * b) * z 0 + (a * d - b * c)⁻¹ * a * z 1)
          = ((a * d - b * c)⁻¹ * (a * d - b * c)) * z 0 := by ring
        _ = z 0 := by rw [hinv, one_mul]
    · change b * ((a * d - b * c)⁻¹ * d * z 0 + -((a * d - b * c)⁻¹ * c) * z 1) +
        d * (-((a * d - b * c)⁻¹ * b) * z 0 + (a * d - b * c)⁻¹ * a * z 1) = z 1
      calc b * ((a * d - b * c)⁻¹ * d * z 0 + -((a * d - b * c)⁻¹ * c) * z 1) +
            d * (-((a * d - b * c)⁻¹ * b) * z 0 + (a * d - b * c)⁻¹ * a * z 1)
          = ((a * d - b * c)⁻¹ * (a * d - b * c)) * z 1 := by ring
        _ = z 1 := by rw [hinv, one_mul]

/-- `linePointError` on a 2-plane is invariant under `GL₂` basis changes. -/
theorem linePointError_plane_gl2 {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (x : Fin n → F) {a b c d : F} (hdet : a * d - b * c ≠ 0)
    (vw : (Fin n → F) × (Fin n → F)) :
    linePointError (planeF f x (gl2Act a b c d vw).1 (gl2Act a b c d vw).2)
      (planeG G x (gl2Act a b c d vw).1 (gl2Act a b c d vw).2) =
    linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2) := by
  rw [linePointError_eq_sum_div, linePointError_eq_sum_div]
  congr 1
  have hgl0 : gl2Vec a b c d 0 = 0 := by
    ext i; fin_cases i <;> simp [gl2Vec]
  let eDir : {r : Fin 2 → F // r ∈ nonzeroDirs 2 F} ≃ {r : Fin 2 → F // r ∈ nonzeroDirs 2 F} :=
    { toFun := fun r => ⟨gl2Vec a b c d r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 =>
        (Finset.mem_filter.mp r.2).2 ((gl2VecEquiv hdet).injective (h0.trans hgl0.symm))⟩⟩
      invFun := fun r => ⟨(gl2VecEquiv hdet).symm r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h0 => (Finset.mem_filter.mp r.2).2 (by
          have h1 := congrArg (gl2VecEquiv hdet) h0
          rw [(gl2VecEquiv hdet).apply_symm_apply] at h1
          exact h1.trans hgl0)⟩⟩
      left_inv := fun r => Subtype.ext ((gl2VecEquiv hdet).left_inv r.1)
      right_inv := fun r => Subtype.ext ((gl2VecEquiv hdet).right_inv r.1) }
  have hterm (u r : Fin 2 → F) :
      (Finset.univ.filter fun t : F =>
        planeF f x (gl2Act a b c d vw).1 (gl2Act a b c d vw).2 (u + t • r) ≠
          (planeG G x (gl2Act a b c d vw).1 (gl2Act a b c d vw).2 u r).eval t).card =
      (Finset.univ.filter fun t : F =>
        planeF f x vw.1 vw.2 (gl2Vec a b c d u + t • gl2Vec a b c d r) ≠
          (planeG G x vw.1 vw.2 (gl2Vec a b c d u) (gl2Vec a b c d r)).eval t).card := by
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, planeF, planeG,
      planeMap_add_smul, planeMap_gl2Act, planeDir_gl2Act]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (gl2VecEquiv hdet)
    (fun u => ∑ r ∈ nonzeroDirs 2 F, ((Finset.univ.filter fun t : F =>
      planeF f x vw.1 vw.2 (gl2Vec a b c d u + t • gl2Vec a b c d r) ≠
        (planeG G x vw.1 vw.2 (gl2Vec a b c d u) (gl2Vec a b c d r)).eval t).card : ℝ))
    (fun u' => ∑ r ∈ nonzeroDirs 2 F, ((Finset.univ.filter fun t : F =>
      planeF f x vw.1 vw.2 (u' + t • gl2Vec a b c d r) ≠
        (planeG G x vw.1 vw.2 u' (gl2Vec a b c d r)).eval t).card : ℝ))
    (fun _ => rfl)]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [← Finset.sum_coe_sort (nonzeroDirs 2 F) (fun r => ((Finset.univ.filter fun t : F =>
        planeF f x vw.1 vw.2 (u' + t • gl2Vec a b c d r) ≠
          (planeG G x vw.1 vw.2 u' (gl2Vec a b c d r)).eval t).card : ℝ)),
    Fintype.sum_equiv eDir
      (fun r : {r // r ∈ nonzeroDirs 2 F} => ((Finset.univ.filter fun t : F =>
        planeF f x vw.1 vw.2 (u' + t • gl2Vec a b c d r.1) ≠
          (planeG G x vw.1 vw.2 u' (gl2Vec a b c d r.1)).eval t).card : ℝ))
      (fun r' : {r // r ∈ nonzeroDirs 2 F} => ((Finset.univ.filter fun t : F =>
        planeF f x vw.1 vw.2 (u' + t • r'.1) ≠
          (planeG G x vw.1 vw.2 u' r'.1).eval t).card : ℝ))
      (fun _ => rfl),
    Finset.sum_coe_sort (nonzeroDirs 2 F) (fun r => ((Finset.univ.filter fun t : F =>
        planeF f x vw.1 vw.2 (u' + t • r) ≠
          (planeG G x vw.1 vw.2 u' r).eval t).card : ℝ))]

/-- Average of `linePointError` over all linearly independent 2-planes through a fixed point `x`. -/
theorem sum_indepPairs_linePointError_le {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F) (x : Fin n → F) :
    (∑ vw ∈ indepPairs n F,
      linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)) ≤
    (((Fintype.card F ^ n : ℝ) / ((Fintype.card F ^ n : ℝ) - (Fintype.card F : ℝ))) *
        linePointError f G + 1 / (Fintype.card F : ℝ)) *
      ((indepPairs n F).card : ℝ) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqn_gtq : q < q ^ n := by
    calc q = q ^ 1 := (pow_one _).symm
      _ < q ^ n := Nat.pow_lt_pow_right hq2 (by omega)
  have hqn_gt1 : 1 < q ^ n := by omega
  have hq2_gt1 : 1 < q ^ 2 := by nlinarith
  have hnd2_pos : (0 : ℝ) < ((nonzeroDirs 2 F).card : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt hq2_gt1
  have hndn_pos : (0 : ℝ) < ((nonzeroDirs n F).card : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hip_pos : (0 : ℝ) < ((indepPairs n F).card : ℝ) := by
    rw [card_indepPairs hn]
    exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hqn_gt1) (Nat.sub_pos_of_lt hqn_gtq)
  let errLine (U V : Fin n → F) : ℝ :=
    ((Finset.univ.filter fun t : F => f (U + t • V) ≠ (G U V).eval t).card : ℝ)
  have herr_le_q (U V : Fin n → F) : errLine U V ≤ (q : ℝ) := by
    dsimp only [errLine]
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset F) _).trans_eq Finset.card_univ
  have hfixed_indep (u r : Fin 2 → F) (hdet : u 0 * r 1 - u 1 * r 0 ≠ 0) :
      (∑ vw ∈ indepPairs n F, errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) ≤
      linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) := by
    have hmap :
        (∑ vw ∈ indepPairs n F, errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) =
        ∑ vw ∈ indepPairs n F, errLine (x + vw.1) vw.2 := by
      rw [← Finset.sum_coe_sort (indepPairs n F)
            (fun vw => errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)),
        Fintype.sum_equiv (gl2Equiv hdet)
          (fun vw => errLine (planeMap x vw.1.1 vw.1.2 u) (planeDir vw.1.1 vw.1.2 r))
          (fun vw => errLine (x + vw.1.1) vw.1.2)
          (fun vw => by
            refine congrArg₂ errLine ?_ ?_
            · ext i; simp [planeMap, gl2Equiv, gl2Act, add_assoc]
            · ext i; simp [planeDir, gl2Equiv, gl2Act]),
        Finset.sum_coe_sort (indepPairs n F) (fun vw => errLine (x + vw.1) vw.2)]
    rw [hmap]
    have hsub_le :
        (∑ vw ∈ indepPairs n F, errLine (x + vw.1) vw.2) ≤
        ∑ U : Fin n → F, ∑ V ∈ nonzeroDirs n F, errLine U V := by
      have hsub : (indepPairs n F) ⊆ (Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F := by
        intro ⟨v, w⟩ hvw
        have hw0 : w ≠ 0 := by
          intro h0; exact (Finset.mem_filter.mp hvw).2.2 0 (by simp [h0])
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩
      calc (∑ vw ∈ indepPairs n F, errLine (x + vw.1) vw.2)
          ≤ ∑ vw ∈ (Finset.univ : Finset (Fin n → F)) ×ˢ nonzeroDirs n F,
              errLine (x + vw.1) vw.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        _ = ∑ v : Fin n → F, ∑ V ∈ nonzeroDirs n F, errLine (x + v) V := Finset.sum_product _ _ _
        _ = ∑ U : Fin n → F, ∑ V ∈ nonzeroDirs n F, errLine U V :=
            Fintype.sum_equiv (Equiv.addLeft x)
              (fun v => ∑ V ∈ nonzeroDirs n F, errLine (x + v) V)
              (fun U => ∑ V ∈ nonzeroDirs n F, errLine U V) (fun _ => rfl)
    refine hsub_le.trans_eq ?_
    rw [linePointError_eq_sum_div]; dsimp only [errLine, q]
    rw [div_mul_cancel₀ _ (by positivity)]
  have hdep_cnt (r : Fin 2 → F) (hr : r ∈ nonzeroDirs 2 F) :
      (Finset.univ.filter fun u : Fin 2 → F => u 0 * r 1 - u 1 * r 0 = 0).card = q := by
    have hr0 : r ≠ 0 := (Finset.mem_filter.mp hr).2
    have hbij : (Finset.univ.filter fun u : Fin 2 → F => u 0 * r 1 - u 1 * r 0 = 0) =
        Finset.univ.image (fun c : F => c • r) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h0
        by_cases hr1 : r 0 = 0
        · have hr2 : r 1 ≠ 0 := fun h => hr0 (by ext i; fin_cases i <;> assumption)
          refine ⟨u 1 * (r 1)⁻¹, ?_⟩
          ext i; fin_cases i
          · change u 1 * (r 1)⁻¹ * r 0 = u 0
            rw [hr1, mul_zero]
            have : u 0 * r 1 = 0 := by linear_combination h0 + u 1 * hr1
            exact ((mul_eq_zero.mp this).resolve_right hr2).symm
          · change u 1 * (r 1)⁻¹ * r 1 = u 1
            exact inv_mul_cancel_right₀ hr2 _
        · refine ⟨u 0 * (r 0)⁻¹, ?_⟩
          ext i; fin_cases i
          · change u 0 * (r 0)⁻¹ * r 0 = u 0
            exact inv_mul_cancel_right₀ hr1 _
          · change u 0 * (r 0)⁻¹ * r 1 = u 1
            have : u 1 * r 0 = u 0 * r 1 := by linear_combination -h0
            calc u 0 * (r 0)⁻¹ * r 1 = (u 0 * r 1) * (r 0)⁻¹ := by ring
              _ = (u 1 * r 0) * (r 0)⁻¹ := by rw [this]
              _ = u 1 := mul_inv_cancel_right₀ hr1 _
      · rintro ⟨c, rfl⟩; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hbij, Finset.card_image_of_injective _ fun c₁ c₂ heq => by
      have hsub : (c₁ - c₂) • r = 0 := by rw [sub_smul, sub_eq_zero]; exact heq
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hr0), Finset.card_univ]
  have htot :
      (∑ vw ∈ indepPairs n F, ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F,
        errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) ≤
      (q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) *
        (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
      (q : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (((indepPairs n F).card : ℝ) * (q : ℝ)) := by
    have hswap :
        (∑ vw ∈ indepPairs n F, ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F,
          errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) =
        ∑ r ∈ nonzeroDirs 2 F, ∑ u : Fin 2 → F, ∑ vw ∈ indepPairs n F,
          errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r) := by
      rw [Finset.sum_comm]
      calc _ = ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F, ∑ vw ∈ indepPairs n F,
                errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    have hr_bound (r : Fin 2 → F) (hr : r ∈ nonzeroDirs 2 F) :
        (∑ u : Fin 2 → F, ∑ vw ∈ indepPairs n F,
          errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) ≤
        (q ^ 2 : ℝ) *
          (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
        (q : ℝ) * (((indepPairs n F).card : ℝ) * (q : ℝ)) := by
      have hpt (u : Fin 2 → F) :
          (∑ vw ∈ indepPairs n F, errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) ≤
          linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) +
          if u 0 * r 1 - u 1 * r 0 = 0 then ((indepPairs n F).card : ℝ) * (q : ℝ) else 0 := by
        by_cases h0 : u 0 * r 1 - u 1 * r 0 = 0
        · rw [ite_eq_left h0]
          have h1 : (∑ vw ∈ indepPairs n F,
              errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) ≤
              ((indepPairs n F).card : ℝ) * (q : ℝ) := by
            calc _ ≤ ∑ _vw ∈ indepPairs n F, (q : ℝ) :=
                  Finset.sum_le_sum fun vw _ => herr_le_q _ _
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          have hnn : 0 ≤ linePointError f G *
              ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) :=
            mul_nonneg (linePointError_nonneg f G) (by positivity)
          linarith
        · rw [ite_eq_right h0, add_zero]
          exact hfixed_indep u r h0
      calc _ ≤ ∑ u : Fin 2 → F,
                (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ)) +
                  if u 0 * r 1 - u 1 * r 0 = 0 then
                    ((indepPairs n F).card : ℝ) * (q : ℝ)
                  else 0) :=
            Finset.sum_le_sum fun u _ => hpt u
        _ = (q ^ 2 : ℝ) *
              (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
            (q : ℝ) * (((indepPairs n F).card : ℝ) * (q : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const,
              hdep_cnt r hr, nsmul_eq_mul]
            push_cast; ring
    calc _ ≤ ∑ _r ∈ nonzeroDirs 2 F,
              ((q ^ 2 : ℝ) *
                (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
              (q : ℝ) * (((indepPairs n F).card : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum hr_bound
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hdenom2_pos : (0 : ℝ) < (q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ) := by
    positivity
  have hlhs_eq :
      (∑ vw ∈ indepPairs n F,
        linePointError (planeF f x vw.1 vw.2) (planeG G x vw.1 vw.2)) =
      (∑ vw ∈ indepPairs n F, ∑ u : Fin 2 → F, ∑ r ∈ nonzeroDirs 2 F,
        errLine (planeMap x vw.1 vw.2 u) (planeDir vw.1 vw.2 r)) /
      ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun vw _ => ?_
    rw [linePointError_eq_sum_div]; dsimp only [errLine, planeF, planeG, q]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
    congr 2; ext t; simp [planeMap_add_smul]
  rw [hlhs_eq, div_le_iff₀ hdenom2_pos]
  have hip_cast : ((indepPairs n F).card : ℝ) =
      ((nonzeroDirs n F).card : ℝ) * ((q ^ n : ℝ) - (q : ℝ)) := by
    rw [card_indepPairs hn, card_nonzeroDirs, Nat.cast_mul,
      Nat.cast_sub (le_of_lt hqn_gt1), Nat.cast_sub (le_of_lt hqn_gtq),
      Nat.cast_pow, Nat.cast_one]
  have hsub_pos : (0 : ℝ) < (q ^ n : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (q ^ n : ℝ) := by exact_mod_cast hqn_gtq
    linarith
  have hrhs_eq :
      (((q ^ n : ℝ) / ((q ^ n : ℝ) - (q : ℝ))) * linePointError f G + 1 / (q : ℝ)) *
        ((indepPairs n F).card : ℝ) *
        ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) =
      (q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) *
        (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) +
      (q : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (((indepPairs n F).card : ℝ) * (q : ℝ)) := by
    have hterm1 :
        ((q ^ n : ℝ) / ((q ^ n : ℝ) - (q : ℝ))) * linePointError f G *
          ((indepPairs n F).card : ℝ) *
          ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) =
        (q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) *
          (linePointError f G * ((q ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (q : ℝ))) := by
      rw [hip_cast]; field_simp [hsub_pos.ne']
    have hterm2 :
        (1 / (q : ℝ)) * ((indepPairs n F).card : ℝ) *
          ((q ^ 2 : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (q : ℝ)) =
        (q : ℝ) * ((nonzeroDirs 2 F).card : ℝ) * (((indepPairs n F).card : ℝ) * (q : ℝ)) := by
      field_simp [hq_pos.ne']
    linarith
  rw [hrhs_eq]
  exact htot

/-! ### Unique Bivariate Polynomial on Good 2-Planes and `GL₂`-Covariance -/

/-- A 2-plane `(x, v, w)` is good if its pulled-back `linePointError` is at most `2 / 21`. -/
@[expose] def GoodPlane {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (x v w : Fin n → F) : Prop :=
  linePointError (planeF f x v w) (planeG G x v w) ≤ 2 / 21

theorem goodPlane_iff {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (x v w : Fin n → F) :
    GoodPlane f G x v w ↔ linePointError (planeF f x v w) (planeG G x v w) ≤ 2 / 21 := Iff.rfl

/-- Uniqueness of a low-degree bivariate polynomial close to `g : F^2 → F`. -/
theorem bivariate_poly_unique {d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {g : (Fin 2 → F) → F} {P₁ P₂ : MvPolynomial (Fin 2) F}
    (hP₁ : P₁.totalDegree ≤ d) (hP₂ : P₂.totalDegree ≤ d)
    (hclose : pointError g (fun z => MvPolynomial.eval z P₁) +
      pointError g (fun z => MvPolynomial.eval z P₂) + (d : ℝ) / (Fintype.card F : ℝ) < 1) :
    P₁ = P₂ := by
  by_contra hne
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (P₁ - P₂).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hP₁ hP₂)
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hsub_ne hsub_deg
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hcov : Fintype.card F ^ 2 ≤
      (Finset.univ.filter fun z : Fin 2 → F => g z ≠ MvPolynomial.eval z P₁).card +
      (Finset.univ.filter fun z : Fin 2 → F => g z ≠ MvPolynomial.eval z P₂).card +
      (Finset.univ.filter fun z : Fin 2 → F => MvPolynomial.eval z (P₁ - P₂) = 0).card := by
    have hsub : (Finset.univ : Finset (Fin 2 → F)) ⊆
        (Finset.univ.filter fun z => g z ≠ MvPolynomial.eval z P₁) ∪
        (Finset.univ.filter fun z => g z ≠ MvPolynomial.eval z P₂) ∪
        (Finset.univ.filter fun z => MvPolynomial.eval z (P₁ - P₂) = 0) := by
      intro z _
      by_cases h1 : g z = MvPolynomial.eval z P₁
      · by_cases h2 : g z = MvPolynomial.eval z P₂
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [map_sub, sub_eq_zero, ← h1, ← h2]
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    calc Fintype.card F ^ 2 = (Finset.univ : Finset (Fin 2 → F)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hsz_real :
      ((Finset.univ.filter fun z : Fin 2 → F => MvPolynomial.eval z (P₁ - P₂) = 0).card : ℝ) ≤
      (d : ℝ) / (Fintype.card F : ℝ) * (Fintype.card F ^ 2 : ℝ) := by
    have hc : ((Finset.univ.filter fun z : Fin 2 → F =>
        MvPolynomial.eval z (P₁ - P₂) = 0).card : ℝ) * (Fintype.card F : ℝ) ≤
        (d : ℝ) * (Fintype.card F ^ 2 : ℝ) := by exact_mod_cast hsz
    rw [div_mul_eq_mul_div, le_div_iff₀ hq_pos]
    exact hc
  have hcov_real : (Fintype.card F ^ 2 : ℝ) ≤
      (pointError g (fun z => MvPolynomial.eval z P₁) +
        pointError g (fun z => MvPolynomial.eval z P₂) +
        (d : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card F ^ 2 : ℝ) := by
    have hc : (Fintype.card F ^ 2 : ℝ) ≤
        ((Finset.univ.filter fun z => g z ≠ MvPolynomial.eval z P₁).card : ℝ) +
        ((Finset.univ.filter fun z => g z ≠ MvPolynomial.eval z P₂).card : ℝ) +
        ((Finset.univ.filter fun z => MvPolynomial.eval z (P₁ - P₂) = 0).card : ℝ) := by
      exact_mod_cast hcov
    have hp1 : ((Finset.univ.filter fun z => g z ≠ MvPolynomial.eval z P₁).card : ℝ) =
        pointError g (fun z => MvPolynomial.eval z P₁) * (Fintype.card F ^ 2 : ℝ) := by
      rw [pointError_eq_card_div]; rw [div_mul_cancel₀ _ (by positivity)]
    have hp2 : ((Finset.univ.filter fun z => g z ≠ MvPolynomial.eval z P₂).card : ℝ) =
        pointError g (fun z => MvPolynomial.eval z P₂) * (Fintype.card F ^ 2 : ℝ) := by
      rw [pointError_eq_card_div]; rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  nlinarith [pow_pos hq_pos 2]

/-- Canonical degree-`≤ d` bivariate polynomial assigned to a good 2-plane `(x, v, w)`. -/
noncomputable def planePoly {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (d : ℕ) (x v w : Fin n → F) : MvPolynomial (Fin 2) F :=
  @dite _ (∃ P : MvPolynomial (Fin 2) F, P.totalDegree ≤ d ∧
      pointError (planeF f x v w) (fun z => MvPolynomial.eval z P) ≤
        (21 / 20 : ℝ) * linePointError (planeF f x v w) (planeG G x v w))
    (Classical.propDecidable _) (fun h => h.choose) (fun _ => 0)

theorem planePoly_spec {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    {x v w : Fin n → F} (hgood : GoodPlane f G x v w) :
    (planePoly f G d x v w).totalDegree ≤ d ∧
    pointError (planeF f x v w) (fun z => MvPolynomial.eval z (planePoly f G d x v w)) ≤
      (21 / 20 : ℝ) * linePointError (planeF f x v w) (planeG G x v w) := by
  have hex : ∃ P : MvPolynomial (Fin 2) F, P.totalDegree ≤ d ∧
      pointError (planeF f x v w) (fun z => MvPolynomial.eval z P) ≤
        (21 / 20 : ℝ) * linePointError (planeF f x v w) (planeG G x v w) :=
    bivariate_ldt hd (planeF f x v w) (planeG G x v w) (fun u r => hG _ _) hgood hq
  unfold planePoly
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- `GL₂`-covariance of `planePoly` on good 2-planes. -/
theorem eval_planePoly_gl2 {n d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : (Fin n → F) → F} {G : (Fin n → F) → (Fin n → F) → Polynomial F}
    (hd : 1 ≤ d) (hG : ∀ u v, (G u v).natDegree ≤ d) (hq : 30000 * d < Fintype.card F)
    (x : Fin n → F) {a b c d₀ : F} (hdet : a * d₀ - b * c ≠ 0)
    {vw : (Fin n → F) × (Fin n → F)} (hgood : GoodPlane f G x vw.1 vw.2) (z : Fin 2 → F) :
    MvPolynomial.eval z (planePoly f G d x (gl2Act a b c d₀ vw).1 (gl2Act a b c d₀ vw).2) =
      MvPolynomial.eval (gl2Vec a b c d₀ z) (planePoly f G d x vw.1 vw.2) := by
  have hgood' : GoodPlane f G x (gl2Act a b c d₀ vw).1 (gl2Act a b c d₀ vw).2 := by
    unfold GoodPlane at hgood ⊢
    rwa [linePointError_plane_gl2 f G x hdet vw]
  obtain ⟨hdeg1, herr1⟩ := planePoly_spec hd hG hq hgood'
  obtain ⟨hdeg2, herr2⟩ := planePoly_spec hd hG hq hgood
  let L₀ : MvPolynomial (Fin 2) F :=
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1
  let L₁ : MvPolynomial (Fin 2) F :=
    MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C d₀ * MvPolynomial.X 1
  let Lmap : Fin 2 → MvPolynomial (Fin 2) F := fun i => if i = 0 then L₀ else L₁
  let P_pull : MvPolynomial (Fin 2) F :=
    MvPolynomial.aeval Lmap (planePoly f G d x vw.1 vw.2)
  have hpull_eval (u : Fin 2 → F) :
      MvPolynomial.eval u P_pull =
        MvPolynomial.eval (gl2Vec a b c d₀ u) (planePoly f G d x vw.1 vw.2) := by
    rw [show P_pull = MvPolynomial.aeval Lmap (planePoly f G d x vw.1 vw.2) from rfl,
      eval_aeval_mv]
    have harg : (fun i : Fin 2 => MvPolynomial.eval u (Lmap i)) = gl2Vec a b c d₀ u := by
      ext i; fin_cases i
      · change MvPolynomial.eval u L₀ = a * u 0 + c * u 1
        simp [L₀]
      · change MvPolynomial.eval u L₁ = b * u 0 + d₀ * u 1
        simp [L₁]
    rw [harg]
  have hpull_deg : P_pull.totalDegree ≤ d := by
    have hL_deg (i : Fin 2) : (Lmap i).totalDegree ≤ 1 := by
      fin_cases i
      · change L₀.totalDegree ≤ 1
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      · change L₁.totalDegree ≤ 1
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    exact (totalDegree_aeval_linear_le Lmap hL_deg _).trans hdeg2
  have hpull_err :
      pointError (planeF f x (gl2Act a b c d₀ vw).1 (gl2Act a b c d₀ vw).2)
        (fun u => MvPolynomial.eval u P_pull) =
      pointError (planeF f x vw.1 vw.2)
        (fun u => MvPolynomial.eval u (planePoly f G d x vw.1 vw.2)) := by
    rw [pointError_eq_card_div, pointError_eq_card_div]
    congr 1; congr 1
    refine Finset.card_bij (fun u _ => gl2Vec a b c d₀ u) (fun u hu => ?_)
      (fun _ _ _ _ heq => (gl2VecEquiv hdet).injective heq)
      (fun u' hu' => ⟨(gl2VecEquiv hdet).symm u', ?_, (gl2VecEquiv hdet).apply_symm_apply u'⟩)
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [planeF, planeMap_gl2Act, hpull_eval] using hu.2
    · rw [Finset.mem_filter] at hu' ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : gl2Vec a b c d₀ ((gl2VecEquiv hdet).symm u') = u' :=
        (gl2VecEquiv hdet).apply_symm_apply u'
      simpa only [planeF, planeMap_gl2Act, hpull_eval, heq] using hu'.2
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hd_div : (d : ℝ) / (Fintype.card F : ℝ) < 1 / 10 := by
    rw [div_lt_iff₀ hq_pos]
    have : 30000 * (d : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
    linarith
  have heq : planePoly f G d x (gl2Act a b c d₀ vw).1 (gl2Act a b c d₀ vw).2 = P_pull := by
    refine bivariate_poly_unique
      (g := planeF f x (gl2Act a b c d₀ vw).1 (gl2Act a b c d₀ vw).2) hdeg1 hpull_deg ?_
    rw [hpull_err]
    unfold GoodPlane at hgood hgood'
    linarith
  rw [heq, hpull_eval]

end Papers.arxiv_2403_02543
