/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2405_07254.QuiverAction

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Zariski Density of the $U_Q$-Orbit of the Section and Restriction Embeddings

This module formalizes Section 2 (Proposition 2.1 and Corollary 2.2) of A. N. Panov,
*Equidimensional quiver representations and their $U$-invariants* (`arXiv:2405.07254`):

1. **Minor-Nonvanishing Locus and Orbit Reduction (Proposition 2.1)**:
   every representation $h \in \Omega$ translates into the section subspace $\mathcal{S}$ under
   $U_Q$, so over an infinite field $K$ any polynomial on $\mathcal{H}$ vanishing on
   $U_Q \cdot \mathcal{S}$ vanishes identically
   (`eq_zero_of_vanishes_on_utQuiver_orbit_sectionSpace`).
2. **Polynomial and Rational Restriction Embeddings (Corollary 2.2)**:
   the restriction homomorphism $\pi : K[\mathcal{H}] \to_K K[\mathcal{S}]$ is injective on
   $K[\mathcal{H}]^{U_Q}$ (`restrictPoly_injective_on_polyInvariants`), every rational invariant in
   $K(\mathcal{H})^{U_Q}$ is a ratio of two polynomial $U_Q$-invariants
   (`exists_polyInvariants_div`), and $\pi$ extends to an injective $K$-algebra homomorphism
   $\pi : K(\mathcal{H})^{U_Q} \hookrightarrow K(\mathcal{S})$ (`restrictRat`).

## Main declarations

- `minorOpenLocus`, `minorOpenLocus_def`, `nonempty_minorOpenLocus`.
- `exists_utQuiver_smul_mem_sectionSpace`, `eq_zero_of_vanishes_on_utQuiver_orbit_sectionSpace`.
- `restrictPoly_injective_on_polyInvariants`, `exists_polyInvariants_div`,
  `restrictRat`, `restrictRat_injective`, `restrictRat_algebraMap`, `restrictRat_eq_div`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.07254`):
- Section 2, Proposition 2.1 (`\label{section}`, lines 173–194, Zariski density of
  $\bigcup_{g \in U_Q} g \cdot \mathcal{S}$ in $\mathcal{H}$):
  `minorOpenLocus`, `nonempty_minorOpenLocus`, `exists_utQuiver_smul_mem_sectionSpace`,
  `eq_zero_of_vanishes_on_utQuiver_orbit_sectionSpace`.
- Section 2, Corollary 2.2 (`\label{restriction}`, lines 196–199, restriction embeddings
  $\pi : K[\mathcal{H}]^U \hookrightarrow K[\mathcal{S}]$ and
  $\pi : K(\mathcal{H})^U \hookrightarrow K(\mathcal{S})$):
  `restrictPoly_injective_on_polyInvariants`, `exists_polyInvariants_div`, `restrictRat`,
  `restrictRat_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07254

section ZariskiDensityAndRestriction

/-- The principal minor-nonvanishing locus $\Omega = \{h \in \mathcal{H} \mid \forall \alpha, k,\,
D_k(X_\alpha) \ne 0\}$. -/
def minorOpenLocus (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) : Set (RepSpace Q K n) :=
  {h | ∀ (α : Q.A) (k : Fin n), Matrix.lowerLeftMinor k (h α) ≠ 0}

/-- Definitional expansion of `minorOpenLocus`. -/
theorem minorOpenLocus_def (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) :
    minorOpenLocus Q K n = {h | ∀ (α : Q.A) (k : Fin n), Matrix.lowerLeftMinor k (h α) ≠ 0} :=
  rfl

/-- Over any field `K`, the constant anti-diagonal unit representation lies in `minorOpenLocus`,
so $\Omega$ is nonempty. -/
theorem nonempty_minorOpenLocus (Q : Quiver) (K : Type*) [Field K] (n : ℕ) :
    (minorOpenLocus Q K n).Nonempty :=
  ⟨fun _ ↦ Matrix.antiDiagOne K n, fun _ k ↦ Matrix.lowerLeftMinor_antiDiagOne_ne_zero K k⟩

/-- **Section Orbit Reduction (Proposition 2.1, first claim)**: for every $h \in \Omega$, there
exists $u \in U_Q$ such that $u \cdot h \in \mathcal{S}$. -/
theorem exists_utQuiver_smul_mem_sectionSpace (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K]
    (n : ℕ) {h : RepSpace Q K n} (hh : h ∈ minorOpenLocus Q K n) :
    ∃ u : UTQuiver Q K n, u • h ∈ sectionSpace Q ψ K n := by
  classical
  have hred : ∀ α : Q.A, ∃ u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) K,
      ((u₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * h α *
        (((u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) ∈ Matrix.antiDiagSubmodule K n :=
    fun α ↦ Matrix.exists_upperUnitriangularGroup_mul_inv_mem_antiDiag_of_ne_zero (h α) (hh α)
  choose u₁ u₂ hu using hred
  refine ⟨fun v ↦ if Q.t (ψ v) = v then u₁ (ψ v) else u₂ (ψ v), fun α ↦ ?_⟩
  change utQuiverAct (fun v ↦ if Q.t (ψ v) = v then u₁ (ψ v) else u₂ (ψ v)) h α ∈
    sectionSubmodule Q ψ K n α
  rw [utQuiverAct_apply]
  by_cases hloop : Q.s α = Q.t α
  · by_cases hψs : ψ (Q.s α) = α
    · rw [sectionSubmodule_of_loop_eq Q ψ K n hloop hψs]
      have hψt : ψ (Q.t α) = α := hloop ▸ hψs
      have hcond_t : Q.t (ψ (Q.t α)) = Q.t α := by rw [hψt]
      have hcond_s : Q.t (ψ (Q.s α)) = Q.s α := by rw [hψs, hloop]
      rw [ite_eq_left hcond_t, ite_eq_left hcond_s, hψt, hψs]
      have hlower :
          ((u₁ α : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * h α ∈
            Matrix.lowerAntiTriangularSubmodule K n :=
        Matrix.mul_mem_lowerAntiTriangularSubmodule_of_mul_inv_mem_antiDiag (hu α)
      exact Matrix.mul_mem_lowerAntiTriangularSubmodule_of_upperUnitriangularGroup hlower (u₁ α)⁻¹
    · rw [sectionSubmodule_of_loop_ne Q ψ K n hloop hψs]
      trivial
  · by_cases hψt : ψ (Q.t α) = α <;> by_cases hψs : ψ (Q.s α) = α
    · rw [sectionSubmodule_of_eq_target_eq_source Q ψ K n hloop hψt hψs]
      have hcond_t : Q.t (ψ (Q.t α)) = Q.t α := by rw [hψt]
      have hcond_s : ¬ Q.t (ψ (Q.s α)) = Q.s α := by rw [hψs]; exact Ne.symm hloop
      rw [ite_eq_left hcond_t, ite_eq_right hcond_s, hψt, hψs]
      exact hu α
    · rw [sectionSubmodule_of_eq_target_ne_source Q ψ K n hloop hψt hψs]
      have hcond_t : Q.t (ψ (Q.t α)) = Q.t α := by rw [hψt]
      rw [ite_eq_left hcond_t, hψt]
      have hlower :
          ((u₁ α : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * h α ∈
            Matrix.lowerAntiTriangularSubmodule K n :=
        Matrix.mul_mem_lowerAntiTriangularSubmodule_of_mul_inv_mem_antiDiag (hu α)
      exact Matrix.mul_mem_lowerAntiTriangularSubmodule_of_upperUnitriangularGroup hlower _
    · rw [sectionSubmodule_of_eq_source_ne_target Q ψ K n hloop hψs hψt]
      have hcond_s : ¬ Q.t (ψ (Q.s α)) = Q.s α := by rw [hψs]; exact Ne.symm hloop
      rw [ite_eq_right hcond_s, hψs]
      have hupper :
          h α * ((((u₂ α)⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) K) :
            GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∈
            Matrix.upperAntiTriangularSubmodule K n :=
        Matrix.mul_inv_mem_upperAntiTriangularSubmodule_of_mul_inv_mem_antiDiag (hu α)
      rw [Matrix.mul_assoc]
      exact Matrix.mul_mem_upperAntiTriangularSubmodule_of_upperUnitriangularGroup
        (if Q.t (ψ (Q.t α)) = Q.t α then u₁ (ψ (Q.t α)) else u₂ (ψ (Q.t α))) hupper
    · rw [sectionSubmodule_of_ne_of_not_eq Q ψ K n hloop hψt hψs]
      trivial

/-- **Proposition 2.1**: over an infinite field `K`, $\mathcal{H}$ is the
Zariski closure of $\bigcup_{g \in U_Q} g \cdot \mathcal{S}$; equivalently, any polynomial
`f : QuiverPoly Q K n` vanishing on `u • s` for all `u : UTQuiver Q K n` and `s ∈ sectionSpace`
is identically zero. -/
theorem eq_zero_of_vanishes_on_utQuiver_orbit_sectionSpace (Q : Quiver) (ψ : Q.V → Q.A)
    (K : Type*) [Field K] [Infinite K] (n : ℕ) (f : QuiverPoly Q K n)
    (hf : ∀ (u : UTQuiver Q K n) (s : RepSpace Q K n), s ∈ sectionSpace Q ψ K n →
      evalRep (u • s) f = 0) :
    f = 0 := by
  classical
  let arrows : Finset Q.A := f.vars.image Prod.fst
  let denom : QuiverPoly Q K n := ∏ α ∈ arrows, ∏ k : Fin n, minorDQuiver Q K n α k
  have hprod : f * denom = 0 := by
    apply MvPolynomial.funext
    intro x
    let h : RepSpace Q K n := fun α i j ↦ x (α, i, j)
    have heval : ∀ P : QuiverPoly Q K n, MvPolynomial.eval x P = evalRep h P := fun _ ↦ rfl
    rw [map_mul, map_zero, heval f, heval denom]
    by_cases hloc : ∀ α ∈ arrows, ∀ k : Fin n, Matrix.lowerLeftMinor k (h α) ≠ 0
    · let h' : RepSpace Q K n := fun α i j ↦
        if α ∈ arrows then h α i j else Matrix.antiDiagOne K n i j
      have hh' : h' ∈ minorOpenLocus Q K n := by
        intro α k
        by_cases hα : α ∈ arrows
        · have heq : h' α = h α := by
            ext i j
            simp [h', hα]
          rw [heq]
          exact hloc α hα k
        · have heq : h' α = Matrix.antiDiagOne K n := by
            ext i j
            simp [h', hα]
          rw [heq]
          exact Matrix.lowerLeftMinor_antiDiagOne_ne_zero K k
      obtain ⟨u, hu⟩ := exists_utQuiver_smul_mem_sectionSpace Q ψ K n hh'
      have hf_eq : evalRep h f = evalRep h' f := by
        rw [f.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [evalRep_def, evalRep_def, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
        congr 1
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_var : p ∈ f.vars := MvPolynomial.support_subset_vars_of_mem_support hm hp
        have hp_arr : p.1 ∈ arrows := Finset.mem_image.mpr ⟨p, hp_var, rfl⟩
        simp [h', hp_arr]
      have hh'_eq : h' = u⁻¹ • (u • h') := (inv_smul_smul u h').symm
      rw [hf_eq, hh'_eq, hf u⁻¹ (u • h') hu, zero_mul]
    · push Not at hloc
      obtain ⟨α, hα, k, hk⟩ := hloc
      have hdenom0 : evalRep h denom = 0 := by
        simp only [denom, map_prod]
        refine Finset.prod_eq_zero hα (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
        rw [minorDQuiver_def]
        change (evalRep h).toRingHom (Matrix.lowerLeftMinor k (varMatrix Q K n α)) = 0
        rw [Matrix.lowerLeftMinor_map]
        have hmap : (varMatrix Q K n α).map (evalRep h).toRingHom =
            (varMatrix Q K n α).map (evalRep h) := rfl
        rw [hmap, evalRep_varMatrix]
        exact hk
      rw [hdenom0, mul_zero]
  have hdenom_ne : denom ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ ?_
    have hev := congrArg (evalRep (fun _ ↦ Matrix.antiDiagOne K n)) h0
    rw [map_zero, minorDQuiver_def] at hev
    change (evalRep (fun _ ↦ Matrix.antiDiagOne K n)).toRingHom
      (Matrix.lowerLeftMinor k (varMatrix Q K n α)) = 0 at hev
    rw [Matrix.lowerLeftMinor_map] at hev
    have hmap : (varMatrix Q K n α).map (evalRep (fun _ ↦ Matrix.antiDiagOne K n)).toRingHom =
        (varMatrix Q K n α).map (evalRep (fun _ ↦ Matrix.antiDiagOne K n)) := rfl
    rw [hmap, evalRep_varMatrix] at hev
    exact Matrix.lowerLeftMinor_antiDiagOne_ne_zero K k hev
  exact (mul_eq_zero.mp hprod).resolve_right hdenom_ne

/-- **Corollary 2.2 (`\label{restriction}`, polynomial embedding)**: over an infinite field `K`,
the restriction homomorphism `restrictPoly Q ψ K n` is injective on `polyInvariants Q K n`. -/
theorem restrictPoly_injective_on_polyInvariants (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*)
    [Field K] [Infinite K] (n : ℕ) :
    Set.InjOn (restrictPoly Q ψ K n) (polyInvariants Q K n) := by
  intro f₁ hf₁ f₂ hf₂ heq
  rw [← sub_eq_zero]
  have hsub : f₁ - f₂ ∈ polyInvariants Q K n := Subalgebra.sub_mem _ hf₁ hf₂
  refine eq_zero_of_vanishes_on_utQuiver_orbit_sectionSpace Q ψ K n (f₁ - f₂) ?_
  intro u s hs
  have hinv : polyAct (utQuiverToGL u⁻¹) (f₁ - f₂) = f₁ - f₂ := hsub u⁻¹
  have heval : evalRep (u • s) (f₁ - f₂) = evalRep s (f₁ - f₂) := by
    have hact : (u : UTQuiver Q K n) • s = (utQuiverToGL u⁻¹)⁻¹ • s := by
      rw [map_inv, inv_inv]
      rfl
    rw [hact, ← evalRep_polyAct, hinv]
  rw [heval, ← evalSec_restrictPoly hs, map_sub, heq, sub_self, map_zero]

private def entryWeight (n : ℕ) {Q : Quiver} (p : Q.A × Fin n × Fin n) : ℕ :=
  n + p.2.1.1 - p.2.2.1

private def monomWeight (n : ℕ) {Q : Quiver} (m : (Q.A × Fin n × Fin n) →₀ ℕ) : ℕ :=
  m.sum fun p k ↦ k * entryWeight n p

private lemma monomWeight_add (n : ℕ) {Q : Quiver} (m₁ m₂ : (Q.A × Fin n × Fin n) →₀ ℕ) :
    monomWeight n (m₁ + m₂) = monomWeight n m₁ + monomWeight n m₂ := by
  unfold monomWeight
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma monomWeight_single (n : ℕ) {Q : Quiver} (p : Q.A × Fin n × Fin n) (k : ℕ) :
    monomWeight n (Finsupp.single p k) = k * entryWeight n p := by
  unfold monomWeight
  exact Finsupp.sum_single_index (zero_mul _)

private lemma polyAct_ut_X_support {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (u : UTQuiver Q K n) (p : Q.A × Fin n × Fin n) :
    (polyAct (utQuiverToGL u) (MvPolynomial.X p)).coeff (Finsupp.single p 1) = 1 ∧
      ∀ m' ∈ (polyAct (utQuiverToGL u) (MvPolynomial.X p)).support,
        m' = Finsupp.single p 1 ∨ monomWeight n (Finsupp.single p 1) < monomWeight n m' := by
  classical
  rcases p with ⟨α, i, j⟩
  let A : Matrix (Fin n) (Fin n) K :=
    (((utQuiverToGL u (Q.t α))⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  let B : Matrix (Fin n) (Fin n) K :=
    (utQuiverToGL u (Q.s α) : Matrix (Fin n) (Fin n) K)
  have hA : A.IsUpperUnitriangular :=
    TauCeti.UpperUnitriangularGroup.isUpperUnitriangular (u (Q.t α))⁻¹
  have hB : B.IsUpperUnitriangular :=
    TauCeti.UpperUnitriangularGroup.isUpperUnitriangular (u (Q.s α))
  have hexpr : polyAct (utQuiverToGL u) (MvPolynomial.X (α, i, j)) =
      ∑ r : Fin n, ∑ c : Fin n,
        MvPolynomial.monomial (Finsupp.single (α, r, c) 1) (A i r * B c j) := by
    rw [polyAct_X]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [A, B]
    simp [MvPolynomial.monomial_eq]
  have hcoeff_any : ∀ m' : (Q.A × Fin n × Fin n) →₀ ℕ,
      (polyAct (utQuiverToGL u) (MvPolynomial.X (α, i, j))).coeff m' =
        ∑ r : Fin n, ∑ c : Fin n,
          if m' = Finsupp.single (α, r, c) 1 then A i r * B c j else 0 := by
    intro m'
    rw [hexpr, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    by_cases h : Finsupp.single (α, r, c) 1 = m'
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hcoeff : ∀ r c : Fin n,
      (polyAct (utQuiverToGL u) (MvPolynomial.X (α, i, j))).coeff (Finsupp.single (α, r, c) 1) =
        A i r * B c j := by
    intro r c
    rw [hcoeff_any, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'
        rw [ite_eq_right]
        intro heq
        have hp := (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp heq
        exact hc' (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      rw [ite_eq_right]
      intro heq
      have hp := (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp heq
      exact hr' (Prod.mk.inj (Prod.mk.inj hp).2).1.symm
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  refine ⟨?_, ?_⟩
  · rw [hcoeff i j, hA.apply_diag i, hB.apply_diag j, mul_one]
  · intro m' hm'
    rw [MvPolynomial.mem_support_iff, hcoeff_any] at hm'
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    by_cases hm'_eq : m' = Finsupp.single (α, r, c) 1
    · subst hm'_eq
      by_cases hrc : (r, c) = (i, j)
      · rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
        exact Or.inl rfl
      · right
        rw [ite_eq_left rfl] at hc
        have hri : i ≤ r := by
          by_contra hlt
          exact hc (by rw [hA.isUpperTriangular (not_le.mp hlt), zero_mul])
        have hcj : c ≤ j := by
          by_contra hlt
          exact hc (by rw [hB.isUpperTriangular (not_le.mp hlt), mul_zero])
        rw [monomWeight_single, monomWeight_single]
        simp only [one_mul, entryWeight]
        have hri' : i.1 ≤ r.1 := hri
        have hcj' : c.1 ≤ j.1 := hcj
        have hne' : r.1 ≠ i.1 ∨ c.1 ≠ j.1 := by
          by_contra hboth
          push Not at hboth
          exact hrc (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2))
        have hi_lt : i.1 < n := i.isLt
        have hj_lt : j.1 < n := j.isLt
        have hr_lt : r.1 < n := r.isLt
        have hc_lt : c.1 < n := c.isLt
        omega
    · exact False.elim (hc (ite_eq_right hm'_eq))

private lemma polyAct_ut_mul_X_support {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (u : UTQuiver Q K n) (p : Q.A × Fin n × Fin n) {f : QuiverPoly Q K n}
    {m : (Q.A × Fin n × Fin n) →₀ ℕ} (hf1 : f.coeff m = 1)
    (hf2 : ∀ m' ∈ f.support, m' = m ∨ monomWeight n m < monomWeight n m') :
    (f * polyAct (utQuiverToGL u) (MvPolynomial.X p)).coeff (m + Finsupp.single p 1) = 1 ∧
      ∀ m' ∈ (f * polyAct (utQuiverToGL u) (MvPolynomial.X p)).support,
        m' = m + Finsupp.single p 1 ∨
          monomWeight n (m + Finsupp.single p 1) < monomWeight n m' := by
  classical
  obtain ⟨hcX, hsX⟩ := polyAct_ut_X_support u p
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (m, Finsupp.single p 1)]
    · rw [hf1, hcX, mul_one]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : ab.1 ∈ f.support
      · by_cases hb : ab.2 ∈ (polyAct (utQuiverToGL u) (MvPolynomial.X p)).support
        · rcases hf2 ab.1 ha with ha_eq | ha_lt <;> rcases hsX ab.2 hb with hb_eq | hb_lt
          · exact False.elim (hne (Prod.ext ha_eq hb_eq))
          · have hw := congrArg (monomWeight n) hab
            rw [monomWeight_add, monomWeight_add, ha_eq] at hw
            omega
          · have hw := congrArg (monomWeight n) hab
            rw [monomWeight_add, monomWeight_add, hb_eq] at hw
            omega
          · have hw := congrArg (monomWeight n) hab
            rw [monomWeight_add, monomWeight_add] at hw
            omega
        · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · intro m' hm'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    rw [monomWeight_add, monomWeight_add]
    rcases hf2 a ha with rfl | hltF <;> rcases hsX b hb with rfl | hltX
    · exact Or.inl rfl
    · exact Or.inr (Nat.add_lt_add_left hltX _)
    · exact Or.inr (Nat.add_lt_add_right hltF _)
    · exact Or.inr (Nat.add_lt_add hltF hltX)

private lemma polyAct_ut_monomial_support {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (u : UTQuiver Q K n) (m : (Q.A × Fin n × Fin n) →₀ ℕ) :
    (polyAct (utQuiverToGL u) (MvPolynomial.monomial m 1)).coeff m = 1 ∧
      ∀ m' ∈ (polyAct (utQuiverToGL u) (MvPolynomial.monomial m 1)).support,
        m' = m ∨ monomWeight n m < monomWeight n m' := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    have h1 : (MvPolynomial.monomial (0 : (Q.A × Fin n × Fin n) →₀ ℕ) (1 : K)) = 1 := by
      simp [MvPolynomial.monomial_zero']
    rw [h1, map_one]
    refine ⟨by simp, fun m' hm' ↦ ?_⟩
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hm'
    exact Or.inl hm'
  | single_add p k m₀ _ _ ih =>
    have hpow : ∀ e : ℕ,
        (polyAct (utQuiverToGL u) (MvPolynomial.monomial (m₀ + Finsupp.single p e) 1)).coeff
            (m₀ + Finsupp.single p e) = 1 ∧
          ∀ m' ∈ (polyAct (utQuiverToGL u)
              (MvPolynomial.monomial (m₀ + Finsupp.single p e) 1)).support,
            m' = m₀ + Finsupp.single p e ∨
              monomWeight n (m₀ + Finsupp.single p e) < monomWeight n m' := by
      intro e
      induction e with
      | zero => simpa using ih
      | succ e ihe =>
        have hstep : MvPolynomial.monomial (m₀ + Finsupp.single p (e + 1)) (1 : K) =
            MvPolynomial.monomial (m₀ + Finsupp.single p e) 1 * MvPolynomial.X p := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc,
            Finsupp.single_add]
        have hadd : m₀ + Finsupp.single p (e + 1) =
            (m₀ + Finsupp.single p e) + Finsupp.single p 1 := by
          rw [add_assoc, Finsupp.single_add]
        rw [hstep, map_mul, hadd]
        exact polyAct_ut_mul_X_support u p ihe.1 ihe.2
    rw [add_comm]
    exact hpow k

private lemma eq_one_of_polyAct_ut_eq_smul {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    (u : UTQuiver Q K n) {P : QuiverPoly Q K n} (hP : P ≠ 0) {c : K}
    (hsmul : polyAct (utQuiverToGL u) P = c • P) :
    c = 1 := by
  classical
  obtain ⟨m₀, hm₀, hmin⟩ :=
    Finset.exists_min_image P.support (monomWeight n) (MvPolynomial.support_nonempty.mpr hP)
  have hcoeff_lhs : (polyAct (utQuiverToGL u) P).coeff m₀ = P.coeff m₀ := by
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m₀]
    · have hmon : MvPolynomial.monomial m₀ (P.coeff m₀) =
          P.coeff m₀ • MvPolynomial.monomial m₀ (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul, MvPolynomial.coeff_smul, (polyAct_ut_monomial_support u m₀).1,
        smul_eq_mul, mul_one]
    · intro m hm hne
      have hmon : MvPolynomial.monomial m (P.coeff m) =
          P.coeff m • MvPolynomial.monomial m (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul, MvPolynomial.coeff_smul]
      have h0 : (polyAct (utQuiverToGL u) (MvPolynomial.monomial m 1)).coeff m₀ = 0 := by
        by_contra hnz
        have hmem : m₀ ∈ (polyAct (utQuiverToGL u) (MvPolynomial.monomial m 1)).support :=
          MvPolynomial.mem_support_iff.mpr hnz
        rcases (polyAct_ut_monomial_support u m).2 m₀ hmem with heq | hlt
        · exact hne heq.symm
        · exact not_lt_of_ge (hmin m hm) hlt
      rw [h0, smul_zero]
    · intro hnot
      exact False.elim (hnot hm₀)
  have hcoeff_rhs : (c • P).coeff m₀ = c * P.coeff m₀ := MvPolynomial.coeff_smul m₀ c P
  have heq : 1 * P.coeff m₀ = c * P.coeff m₀ := by
    calc
      1 * P.coeff m₀ = P.coeff m₀ := one_mul _
      _ = (polyAct (utQuiverToGL u) P).coeff m₀ := hcoeff_lhs.symm
      _ = (c • P).coeff m₀ := by rw [hsmul]
      _ = c * P.coeff m₀ := hcoeff_rhs
  have hm₀_ne : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  exact (mul_right_cancel₀ hm₀_ne heq).symm

private lemma algebraMap_quiverPoly_ne_zero {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    {P : QuiverPoly Q K n} (hP : P ≠ 0) :
    algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (QuiverPoly Q K n) (QuiverRatFunc Q K n))).mpr hP

private lemma exists_polyInvariants_div_aux {Q : Quiver} {K : Type*} [Field K] {n : ℕ}
    [GCDMonoid (QuiverPoly Q K n)] (x : ratInvariants Q K n) :
    ∃ P Q₀ : polyInvariants Q K n, (Q₀ : QuiverPoly Q K n) ≠ 0 ∧
      (x : QuiverRatFunc Q K n) =
        algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P /
          algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Q₀ := by
  obtain ⟨P₀, Q₀, hQ₀_nzd, hx⟩ :=
    IsFractionRing.div_surjective (A := QuiverPoly Q K n) (x : QuiverRatFunc Q K n)
  have hQ₀_ne : Q₀ ≠ 0 := nonZeroDivisors.ne_zero hQ₀_nzd
  obtain ⟨P₁, Q₁, hP₀_eq, hQ₀_eq, hgcd_unit⟩ := _root_.extract_gcd P₀ Q₀
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ₀_eq
    exact hQ₀_ne hQ₀_eq
  have hgcd_ne : GCDMonoid.gcd P₀ Q₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hQ₀_eq
    exact hQ₀_ne hQ₀_eq
  have hx' : (x : QuiverRatFunc Q K n) =
      algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P₁ /
        algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Q₁ := by
    have hnum : algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P₀ =
        algebraMap _ _ (GCDMonoid.gcd P₀ Q₀) * algebraMap _ _ P₁ := by
      conv_lhs => rw [hP₀_eq, map_mul]
    have hden : algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Q₀ =
        algebraMap _ _ (GCDMonoid.gcd P₀ Q₀) * algebraMap _ _ Q₁ := by
      conv_lhs => rw [hQ₀_eq, map_mul]
    rw [← hx, hnum, hden]
    exact mul_div_mul_left _ _ (algebraMap_quiverPoly_ne_zero hgcd_ne)
  have hrel : ∀ u : UTQuiver Q K n, polyAct (utQuiverToGL u) P₁ * Q₁ =
      P₁ * polyAct (utQuiverToGL u) Q₁ := by
    intro u
    have hinv : ratAct (utQuiverToGL u) (x : QuiverRatFunc Q K n) = x := x.2 u
    rw [hx', map_div₀, ratAct_algebraMap, ratAct_algebraMap] at hinv
    have hq_act_ne : algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n)
        (polyAct (utQuiverToGL u) Q₁) ≠ 0 :=
      algebraMap_quiverPoly_ne_zero
        ((map_ne_zero_iff _ (polyAct (utQuiverToGL u)).injective).mpr hQ₁_ne)
    rw [div_eq_div_iff hq_act_ne (algebraMap_quiverPoly_ne_zero hQ₁_ne),
      ← map_mul, ← map_mul] at hinv
    exact IsFractionRing.injective (QuiverPoly Q K n) (QuiverRatFunc Q K n) hinv
  have hdvd_step : ∀ u : UTQuiver Q K n, Q₁ ∣ polyAct (utQuiverToGL u) Q₁ := by
    intro u
    have hdvd_mul : Q₁ ∣ polyAct (utQuiverToGL u) P₁ * Q₁ := dvd_mul_left Q₁ _
    rw [hrel u] at hdvd_mul
    have hg : Associated (GCDMonoid.gcd (Q₁ * polyAct (utQuiverToGL u) Q₁)
        (P₁ * polyAct (utQuiverToGL u) Q₁))
        (GCDMonoid.gcd Q₁ P₁ * polyAct (utQuiverToGL u) Q₁) :=
      _root_.gcd_mul_right' (polyAct (utQuiverToGL u) Q₁) Q₁ P₁
    have hq_dvd_g : Q₁ ∣ GCDMonoid.gcd (Q₁ * polyAct (utQuiverToGL u) Q₁)
        (P₁ * polyAct (utQuiverToGL u) Q₁) :=
      GCDMonoid.dvd_gcd (dvd_mul_right Q₁ _) hdvd_mul
    have hq_dvd_g2 : Q₁ ∣ GCDMonoid.gcd Q₁ P₁ * polyAct (utQuiverToGL u) Q₁ :=
      hq_dvd_g.trans hg.dvd
    have hunit_qp : IsUnit (GCDMonoid.gcd Q₁ P₁) :=
      (_root_.gcd_comm' P₁ Q₁).isUnit_iff.mp hgcd_unit
    have hassoc_one : Associated (GCDMonoid.gcd Q₁ P₁ * polyAct (utQuiverToGL u) Q₁)
        (1 * polyAct (utQuiverToGL u) Q₁) :=
      (associated_one_iff_isUnit.mpr hunit_qp).mul_right _
    rw [one_mul] at hassoc_one
    exact hq_dvd_g2.trans hassoc_one.dvd
  have hQ₁_inv : Q₁ ∈ polyInvariants Q K n := by
    intro u
    have hdvd1 : Q₁ ∣ polyAct (utQuiverToGL u) Q₁ := hdvd_step u
    have hdvd2 : polyAct (utQuiverToGL u) Q₁ ∣ Q₁ := by
      have hmap : (polyAct (utQuiverToGL u)) Q₁ ∣
          (polyAct (utQuiverToGL u)) ((polyAct (utQuiverToGL u⁻¹)) Q₁) :=
        map_dvd (polyAct (utQuiverToGL u)).toRingHom (hdvd_step u⁻¹)
      have hback : (polyAct (utQuiverToGL u)) ((polyAct (utQuiverToGL u⁻¹)) Q₁) = Q₁ := by
        rw [← polyAct_mul, ← map_mul, mul_inv_cancel, map_one, polyAct_one]
        rfl
      rwa [hback] at hmap
    rcases associated_of_dvd_dvd hdvd2 hdvd1 with ⟨unit_poly, hunit_eq⟩
    have hact_eq : polyAct (utQuiverToGL u) Q₁ = Q₁ * (unit_poly⁻¹ : (QuiverPoly Q K n)ˣ) := by
      calc
        polyAct (utQuiverToGL u) Q₁
          = polyAct (utQuiverToGL u) Q₁ * ((unit_poly : (QuiverPoly Q K n)ˣ) * ↑unit_poly⁻¹) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = (polyAct (utQuiverToGL u) Q₁ * ↑unit_poly) * ↑unit_poly⁻¹ := by ring
        _ = Q₁ * ↑unit_poly⁻¹ := by rw [hunit_eq]
    obtain ⟨c, -, hc_eq⟩ :=
      (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp (unit_poly⁻¹).isUnit
    have hsmul : polyAct (utQuiverToGL u) Q₁ = c • Q₁ := by
      rw [hact_eq, hc_eq, mul_comm, MvPolynomial.C_mul']
    have hc1 : c = 1 := eq_one_of_polyAct_ut_eq_smul u hQ₁_ne hsmul
    rw [hsmul, hc1, one_smul]
  have hP₁_inv : P₁ ∈ polyInvariants Q K n := by
    intro u
    have hr := hrel u
    rw [hQ₁_inv u] at hr
    exact mul_right_cancel₀ hQ₁_ne hr
  exact ⟨⟨P₁, hP₁_inv⟩, ⟨Q₁, hQ₁_inv⟩, hQ₁_ne, hx'⟩

/-- Every rational $U_Q$-invariant in `ratInvariants Q K n` can be written as a ratio of two
polynomial $U_Q$-invariants in `polyInvariants Q K n`. -/
theorem exists_polyInvariants_div (Q : Quiver) (K : Type*) [Field K] (n : ℕ)
    (x : ratInvariants Q K n) :
    ∃ P Q₀ : polyInvariants Q K n, (Q₀ : QuiverPoly Q K n) ≠ 0 ∧
      (x : QuiverRatFunc Q K n) =
        algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P /
          algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Q₀ := by
  classical
  exact @exists_polyInvariants_div_aux Q K _ n (UniqueFactorizationMonoid.toGCDMonoid _) x

private lemma algebraMap_restrictPoly_ne_zero {Q : Quiver} {ψ : Q.V → Q.A} {K : Type*}
    [Field K] [Infinite K] {n : ℕ} {P : polyInvariants Q K n}
    (hP : (P : QuiverPoly Q K n) ≠ 0) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n P) ≠ 0 := by
  have hres : restrictPoly Q ψ K n P ≠ 0 := fun h0 ↦
    hP (restrictPoly_injective_on_polyInvariants Q ψ K n P.2 (zero_mem _)
      (h0.trans (map_zero _).symm))
  exact (map_ne_zero_iff _
    (IsFractionRing.injective (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n))).mpr hres

/-- Auxiliary evaluation of `restrictRat` via chosen polynomial invariant representatives. -/
noncomputable def restrictRatAux (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] (n : ℕ)
    (x : ratInvariants Q K n) : SectionRatFunc Q ψ K n :=
  let h := exists_polyInvariants_div Q K n x
  algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n h.choose) /
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (restrictPoly Q ψ K n h.choose_spec.choose)

private lemma restrictRatAux_eq_of_eq (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K]
    [Infinite K] (n : ℕ) (x : ratInvariants Q K n) (P Q₀ : polyInvariants Q K n)
    (hQ₀ : (Q₀ : QuiverPoly Q K n) ≠ 0)
    (hx : (x : QuiverRatFunc Q K n) =
      algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P /
        algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Q₀) :
    restrictRatAux Q ψ K n x =
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n P) /
        algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n Q₀) := by
  let h := exists_polyInvariants_div Q K n x
  let P₁ : polyInvariants Q K n := h.choose
  let Q₁ : polyInvariants Q K n := h.choose_spec.choose
  have hQ₁ : (Q₁ : QuiverPoly Q K n) ≠ 0 := h.choose_spec.choose_spec.1
  have hx₁ : (x : QuiverRatFunc Q K n) =
      algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P₁ /
        algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Q₁ :=
    h.choose_spec.choose_spec.2
  have hinj_q := IsFractionRing.injective (QuiverPoly Q K n) (QuiverRatFunc Q K n)
  have hcross : (P₁ : QuiverPoly Q K n) * Q₀ = P * Q₁ := by
    have heq := hx₁.symm.trans hx
    rw [div_eq_div_iff (algebraMap_quiverPoly_ne_zero hQ₁) (algebraMap_quiverPoly_ne_zero hQ₀),
      ← map_mul, ← map_mul] at heq
    exact hinj_q heq
  have hres_cross : restrictPoly Q ψ K n P₁ * restrictPoly Q ψ K n Q₀ =
      restrictPoly Q ψ K n P * restrictPoly Q ψ K n Q₁ := by
    rw [← map_mul, ← map_mul, hcross]
  change algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n P₁) /
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n Q₁) = _
  rw [div_eq_div_iff (algebraMap_restrictPoly_ne_zero hQ₁) (algebraMap_restrictPoly_ne_zero hQ₀),
    ← map_mul (algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)),
    ← map_mul (algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)), hres_cross]

/-- Multiplicativity of `restrictRatAux` on `ratInvariants`. -/
theorem restrictRatAux_mul (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] [Infinite K]
    (n : ℕ) (x y : ratInvariants Q K n) :
    restrictRatAux Q ψ K n (x * y) = restrictRatAux Q ψ K n x * restrictRatAux Q ψ K n y := by
  obtain ⟨Px, Qx, hQx, hx⟩ := exists_polyInvariants_div Q K n x
  obtain ⟨Py, Qy, hQy, hy⟩ := exists_polyInvariants_div Q K n y
  have hmul : ((x * y : ratInvariants Q K n) : QuiverRatFunc Q K n) =
      algebraMap _ _ ((Px * Py : polyInvariants Q K n) : QuiverPoly Q K n) /
        algebraMap _ _ ((Qx * Qy : polyInvariants Q K n) : QuiverPoly Q K n) := by
    have hxy : ((x * y : ratInvariants Q K n) : QuiverRatFunc Q K n) =
        (x : QuiverRatFunc Q K n) * (y : QuiverRatFunc Q K n) := rfl
    rw [hxy, hx, hy]
    simp only [Subalgebra.coe_mul, map_mul, div_mul_div_comm]
  rw [restrictRatAux_eq_of_eq Q ψ K n (x * y) (Px * Py) (Qx * Qy) (mul_ne_zero hQx hQy) hmul,
    restrictRatAux_eq_of_eq Q ψ K n x Px Qx hQx hx,
    restrictRatAux_eq_of_eq Q ψ K n y Py Qy hQy hy]
  simp only [Subalgebra.coe_mul, map_mul, div_mul_div_comm]

/-- Additivity of `restrictRatAux` on `ratInvariants`. -/
theorem restrictRatAux_add (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] [Infinite K]
    (n : ℕ) (x y : ratInvariants Q K n) :
    restrictRatAux Q ψ K n (x + y) = restrictRatAux Q ψ K n x + restrictRatAux Q ψ K n y := by
  obtain ⟨Px, Qx, hQx, hx⟩ := exists_polyInvariants_div Q K n x
  obtain ⟨Py, Qy, hQy, hy⟩ := exists_polyInvariants_div Q K n y
  have hadd : ((x + y : ratInvariants Q K n) : QuiverRatFunc Q K n) =
      algebraMap _ _ ((Px * Qy + Py * Qx : polyInvariants Q K n) : QuiverPoly Q K n) /
        algebraMap _ _ ((Qx * Qy : polyInvariants Q K n) : QuiverPoly Q K n) := by
    have hxy : ((x + y : ratInvariants Q K n) : QuiverRatFunc Q K n) =
        (x : QuiverRatFunc Q K n) + (y : QuiverRatFunc Q K n) := rfl
    rw [hxy, hx, hy]
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, map_add, map_mul]
    rw [div_add_div _ _ (algebraMap_quiverPoly_ne_zero hQx) (algebraMap_quiverPoly_ne_zero hQy),
      mul_comm (algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Qx)]
  rw [restrictRatAux_eq_of_eq Q ψ K n (x + y) (Px * Qy + Py * Qx) (Qx * Qy)
      (mul_ne_zero hQx hQy) hadd,
    restrictRatAux_eq_of_eq Q ψ K n x Px Qx hQx hx,
    restrictRatAux_eq_of_eq Q ψ K n y Py Qy hQy hy]
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, map_add, map_mul]
  rw [div_add_div _ _ (algebraMap_restrictPoly_ne_zero hQx)
    (algebraMap_restrictPoly_ne_zero hQy)]
  ring

/-- Scalar commutativity of `restrictRatAux` on `ratInvariants`. -/
theorem restrictRatAux_commutes (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] [Infinite K]
    (n : ℕ) (c : K) :
    restrictRatAux Q ψ K n (algebraMap K (ratInvariants Q K n) c) =
      algebraMap K (SectionRatFunc Q ψ K n) c := by
  let cPoly : polyInvariants Q K n := algebraMap K (polyInvariants Q K n) c
  have hc : (algebraMap K (ratInvariants Q K n) c : QuiverRatFunc Q K n) =
      algebraMap _ _ (cPoly : QuiverPoly Q K n) / algebraMap _ _ (1 : polyInvariants Q K n) := by
    have h1 : (algebraMap K (ratInvariants Q K n) c : QuiverRatFunc Q K n) =
        algebraMap K (QuiverRatFunc Q K n) c := rfl
    have h2 : ((cPoly : polyInvariants Q K n) : QuiverPoly Q K n) =
        algebraMap K (QuiverPoly Q K n) c := rfl
    rw [h1, h2, ← IsScalarTower.algebraMap_apply K (QuiverPoly Q K n) (QuiverRatFunc Q K n),
      map_one, div_one]
  rw [restrictRatAux_eq_of_eq Q ψ K n (algebraMap K (ratInvariants Q K n) c) cPoly 1
    one_ne_zero hc]
  have h2 : ((cPoly : polyInvariants Q K n) : QuiverPoly Q K n) =
      algebraMap K (QuiverPoly Q K n) c := rfl
  rw [h2, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply K (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n),
    OneMemClass.coe_one, map_one, map_one, div_one]

/-- **Corollary 2.2 (`\label{restriction}`, rational function embedding)**: over an infinite field
`K`, the restriction map $\pi$ extends to a $K$-algebra embedding
$\pi : K(\mathcal{H})^{U_Q} \hookrightarrow K(\mathcal{S})$. -/
noncomputable def restrictRat (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] [Infinite K]
    (n : ℕ) : ratInvariants Q K n →ₐ[K] SectionRatFunc Q ψ K n where
  toFun := restrictRatAux Q ψ K n
  map_one' := by
    have h1 : ((1 : ratInvariants Q K n) : QuiverRatFunc Q K n) =
        algebraMap _ _ ((1 : polyInvariants Q K n) : QuiverPoly Q K n) /
          algebraMap _ _ ((1 : polyInvariants Q K n) : QuiverPoly Q K n) := by
      simp only [OneMemClass.coe_one, map_one, div_one]
    rw [restrictRatAux_eq_of_eq Q ψ K n 1 1 1 one_ne_zero h1]
    simp only [OneMemClass.coe_one, map_one, div_one]
  map_mul' := restrictRatAux_mul Q ψ K n
  map_zero' := by
    have h0 : ((0 : ratInvariants Q K n) : QuiverRatFunc Q K n) =
        algebraMap _ _ ((0 : polyInvariants Q K n) : QuiverPoly Q K n) /
          algebraMap _ _ ((1 : polyInvariants Q K n) : QuiverPoly Q K n) := by
      simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one, map_zero, map_one, zero_div]
    rw [restrictRatAux_eq_of_eq Q ψ K n 0 0 1 one_ne_zero h0]
    simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one, map_zero, map_one, zero_div]
  map_add' := restrictRatAux_add Q ψ K n
  commutes' := restrictRatAux_commutes Q ψ K n

/-- **Corollary 2.2 (`\label{restriction}`, injectivity)**: `restrictRat` is an injective
$K$-algebra homomorphism from $K(\mathcal{H})^{U_Q}$ into $K(\mathcal{S})$. -/
theorem restrictRat_injective (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] [Infinite K]
    (n : ℕ) :
    Function.Injective (restrictRat Q ψ K n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨P, Q₀, hQ₀, hx_div⟩ := exists_polyInvariants_div Q K n x
  have hval : restrictRatAux Q ψ K n x = 0 := hx
  rw [restrictRatAux_eq_of_eq Q ψ K n x P Q₀ hQ₀ hx_div] at hval
  have hP_res : algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (restrictPoly Q ψ K n P) = 0 :=
    (div_eq_zero_iff.mp hval).resolve_right (algebraMap_restrictPoly_ne_zero hQ₀)
  have hP0 : (P : QuiverPoly Q K n) = 0 :=
    restrictPoly_injective_on_polyInvariants Q ψ K n P.2 (zero_mem _)
      (((map_eq_zero_iff _ (IsFractionRing.injective
        (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n))).mp hP_res).trans (map_zero _).symm)
  apply Subtype.ext
  rw [hx_div, hP0, map_zero, zero_div, ZeroMemClass.coe_zero]

/-- On polynomial $U_Q$-invariants, `restrictRat` agrees with `restrictPoly`. -/
theorem restrictRat_algebraMap (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] [Infinite K]
    (n : ℕ) (f : polyInvariants Q K n) :
    restrictRat Q ψ K n ⟨algebraMap _ _ f.1, algebraMap_mem_ratInvariants f.2⟩ =
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n f.1) := by
  have hf : (⟨algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) f.1,
      algebraMap_mem_ratInvariants f.2⟩ : ratInvariants Q K n).1 =
      algebraMap _ _ f.1 / algebraMap _ _ ((1 : polyInvariants Q K n) : QuiverPoly Q K n) := by
    simp only [OneMemClass.coe_one, map_one, div_one]
  change restrictRatAux Q ψ K n _ = _
  rw [restrictRatAux_eq_of_eq Q ψ K n _ f 1 one_ne_zero hf]
  simp only [OneMemClass.coe_one, map_one, div_one]

/-- Evaluation of `restrictRat` on an explicit ratio of polynomial $U_Q$-invariants. -/
theorem restrictRat_eq_div (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K] [Infinite K]
    (n : ℕ) (x : ratInvariants Q K n) (P Q₀ : polyInvariants Q K n)
    (hQ₀ : (Q₀ : QuiverPoly Q K n) ≠ 0)
    (hx : (x : QuiverRatFunc Q K n) =
      algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) P /
        algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) Q₀) :
    restrictRat Q ψ K n x =
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n P) /
        algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) (restrictPoly Q ψ K n Q₀) :=
  restrictRatAux_eq_of_eq Q ψ K n x P Q₀ hQ₀ hx

end ZariskiDensityAndRestriction

end Papers.arxiv_2405_07254
