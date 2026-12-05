module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Hridesh Kumar, "Local
   permutation polynomials and their companions", arXiv:2408.03382,
   https://arxiv.org/abs/2408.03382, DOI: https://doi.org/10.1016/j.ffa.2025.102717. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03382.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Bivariate Local Permutation Polynomials, Tuples, and Companions

This module establishes the foundational polynomial-to-permutation correspondences of
Hasan–Kumar (`arXiv:2408.03382`):
- `reducedBivariateEquivFun`: unique representation of functions `F × F → F` by reduced
  bivariate polynomials `f ∈ F[X, Y]` with `deg_X(f), deg_Y(f) < |F|` (Section 1),
- `lppEquivPermPolyTuple`: Lemma 2.1 (`\label{tpl}`, citing Gutierrez–Urroz [Lemma 7]),
- `exists_permGroupPolyFor`: every fixed-point-free subgroup `G ≤ S_q` of order `q` admits
  a corresponding permutation group polynomial,
- `exists_conj_eq_of_lppEquiv`: equivalent permutation group polynomials correspond to
  conjugate subgroups (used in Theorem 3.5),
- `areOrthogonalLPPs_iff_intersectsSimply`: Lemma 4.3,
- `companion_of_intersectsLPPSimply` and `hasCompanion_of_perm_intersectsSimply`:
  Lemma 4.4.
-/

namespace Papers.arxiv_2408_03382

public section

open MvPolynomial Polynomial

variable {F : Type*} [Field F] [Fintype F]

/-- Bivariate indicator polynomial `(1 - (X 0 - C a)^(q - 1)) * (1 - (X 1 - C b)^(q - 1))`. -/
private noncomputable def indicatorPoly (a b : F) : MvPolynomial (Fin 2) F :=
  (1 - (MvPolynomial.X 0 - MvPolynomial.C a) ^ (Fintype.card F - 1)) *
    (1 - (MvPolynomial.X 1 - MvPolynomial.C b) ^ (Fintype.card F - 1))

private lemma eval_indicatorPoly [DecidableEq F] (a b x y : F) :
    evalBivariate (indicatorPoly a b) x y = if x = a ∧ y = b then 1 else 0 := by
  have hq : 1 ≤ Fintype.card F - 1 := by
    have hcard := Fintype.one_lt_card (α := F)
    omega
  have hpow : ∀ u v : F,
      (1 : F) - (u - v) ^ (Fintype.card F - 1) = if u = v then 1 else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp [zero_pow (by omega : Fintype.card F - 1 ≠ 0)]
    · have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
      simp only [huv, ↓reduceIte]
      rw [FiniteField.pow_card_sub_one_eq_one (u - v) hne, sub_self]
  simp only [evalBivariate_apply, indicatorPoly, map_mul, map_sub, map_one, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hpow]
  split_ifs <;> simp_all

private lemma degreeOf_one_sub_X_sub_C_pow_lt (i : Fin 2) (a : F) :
    (1 - (MvPolynomial.X i - MvPolynomial.C a) ^ (Fintype.card F - 1) :
      MvPolynomial (Fin 2) F).degreeOf i < Fintype.card F := by
  have hcard : 0 < Fintype.card F := Fintype.card_pos
  have h1 : (1 : MvPolynomial (Fin 2) F).degreeOf i ≤ Fintype.card F - 1 := by
    simp [degreeOf_one]
  have hX : (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i ≤ 1 := by
    calc (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i
        ≤ max ((MvPolynomial.X i : MvPolynomial (Fin 2) F).degreeOf i)
            ((MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i) := degreeOf_sub_le _ _ _
      _ ≤ 1 := by
          simp [degreeOf_C]
  have hpow :
      ((MvPolynomial.X i - MvPolynomial.C a) ^ (Fintype.card F - 1) :
        MvPolynomial (Fin 2) F).degreeOf i ≤ Fintype.card F - 1 := by
    calc ((MvPolynomial.X i - MvPolynomial.C a) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf i
        ≤ (Fintype.card F - 1) *
            (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i :=
          degreeOf_pow_le _ _ _
      _ ≤ (Fintype.card F - 1) * 1 := Nat.mul_le_mul_left _ hX
      _ = Fintype.card F - 1 := mul_one _
  have hle :
      (1 - (MvPolynomial.X i - MvPolynomial.C a) ^ (Fintype.card F - 1) :
        MvPolynomial (Fin 2) F).degreeOf i ≤ Fintype.card F - 1 :=
    (degreeOf_sub_le _ _ _).trans (max_le h1 hpow)
  omega

private lemma degreeOf_one_sub_X_sub_C_pow_eq_zero {i j : Fin 2} (hij : i ≠ j) (a : F) :
    (1 - (MvPolynomial.X j - MvPolynomial.C a) ^ (Fintype.card F - 1) :
      MvPolynomial (Fin 2) F).degreeOf i = 0 := by
  have hX : (MvPolynomial.X j - MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc (MvPolynomial.X j - MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i
        ≤ max ((MvPolynomial.X j : MvPolynomial (Fin 2) F).degreeOf i)
            ((MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i) := degreeOf_sub_le _ _ _
      _ = 0 := by simp [degreeOf_X, hij, degreeOf_C]
  apply Nat.eq_zero_of_le_zero
  calc (1 - (MvPolynomial.X j - MvPolynomial.C a) ^ (Fintype.card F - 1) :
          MvPolynomial (Fin 2) F).degreeOf i
      ≤ max ((1 : MvPolynomial (Fin 2) F).degreeOf i)
          (((MvPolynomial.X j - MvPolynomial.C a) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf i) := degreeOf_sub_le _ _ _
    _ ≤ max 0 ((Fintype.card F - 1) *
          (MvPolynomial.X j - MvPolynomial.C a : MvPolynomial (Fin 2) F).degreeOf i) := by
        gcongr
        · simp [degreeOf_one]
        · exact degreeOf_pow_le _ _ _
    _ = 0 := by simp [hX]

private lemma isReducedBivariate_indicatorPoly (a b : F) :
    IsReducedBivariate (indicatorPoly a b) := by
  rw [isReducedBivariate_iff]
  intro i
  fin_cases i
  · calc (indicatorPoly a b).degreeOf 0
        ≤ (1 - (MvPolynomial.X 0 - MvPolynomial.C a) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf 0 +
          (1 - (MvPolynomial.X 1 - MvPolynomial.C b) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf 0 := degreeOf_mul_le _ _ _
      _ = (1 - (MvPolynomial.X 0 - MvPolynomial.C a) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf 0 := by
          rw [degreeOf_one_sub_X_sub_C_pow_eq_zero (by decide : (0 : Fin 2) ≠ 1) b, add_zero]
      _ < Fintype.card F := degreeOf_one_sub_X_sub_C_pow_lt 0 a
  · calc (indicatorPoly a b).degreeOf 1
        ≤ (1 - (MvPolynomial.X 0 - MvPolynomial.C a) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf 1 +
          (1 - (MvPolynomial.X 1 - MvPolynomial.C b) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf 1 := degreeOf_mul_le _ _ _
      _ = (1 - (MvPolynomial.X 1 - MvPolynomial.C b) ^ (Fintype.card F - 1) :
            MvPolynomial (Fin 2) F).degreeOf 1 := by
          rw [degreeOf_one_sub_X_sub_C_pow_eq_zero (by decide : (1 : Fin 2) ≠ 0) a, zero_add]
      _ < Fintype.card F := degreeOf_one_sub_X_sub_C_pow_lt 1 b

/-- Bivariate interpolation polynomial over the finite field `F` realizing any function
`g : F → F → F` with degree strictly less than `|F|` in each variable. -/
noncomputable def interpolateBivariate (g : F → F → F) : MvPolynomial (Fin 2) F :=
  ∑ a : F, ∑ b : F, MvPolynomial.C (g a b) * indicatorPoly a b

lemma evalBivariate_interpolateBivariate (g : F → F → F) (x y : F) :
    evalBivariate (interpolateBivariate g) x y = g x y := by
  classical
  simp only [evalBivariate_apply, interpolateBivariate, map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · have := eval_indicatorPoly x y x y
      simp only [evalBivariate_apply, and_self, ↓reduceIte] at this
      rw [this, mul_one]
    · intro b _ hby
      have := eval_indicatorPoly x b x y
      simp only [evalBivariate_apply, Ne.symm hby, and_false, ↓reduceIte] at this
      rw [this, mul_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · intro a _ hax
    apply Finset.sum_eq_zero
    intro b _
    have := eval_indicatorPoly a b x y
    simp only [evalBivariate_apply, Ne.symm hax, false_and, ↓reduceIte] at this
    rw [this, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma isReducedBivariate_interpolateBivariate (g : F → F → F) :
    IsReducedBivariate (interpolateBivariate g) := by
  rw [isReducedBivariate_iff]
  intro i
  have hcard : 0 < Fintype.card F := Fintype.card_pos
  have hle : (interpolateBivariate g).degreeOf i ≤ Fintype.card F - 1 := by
    unfold interpolateBivariate
    refine (degreeOf_sum_le _ _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro a _
    refine (degreeOf_sum_le _ _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro b _
    have hred_ab := (isReducedBivariate_iff.mp (isReducedBivariate_indicatorPoly a b)) i
    calc (MvPolynomial.C (g a b) * indicatorPoly a b).degreeOf i
        ≤ (MvPolynomial.C (g a b) : MvPolynomial (Fin 2) F).degreeOf i +
            (indicatorPoly a b).degreeOf i := degreeOf_mul_le _ _ _
      _ = (indicatorPoly a b).degreeOf i := by simp [degreeOf_C]
      _ ≤ Fintype.card F - 1 := Nat.le_sub_one_of_lt hred_ab
  omega

/-- A univariate polynomial over `F` of `natDegree < |F|` vanishing on all of `F` is `0`. -/
private lemma eq_zero_of_eval_eq_zero_of_natDegree_lt {p : Polynomial F}
    (hdeg : p.natDegree < Fintype.card F) (heval : ∀ x : F, p.eval x = 0) : p = 0 := by
  classical
  by_contra hp
  have hsub : (Finset.univ : Finset F) ⊆ p.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hp).mpr (heval x)
  have hcard_roots : Fintype.card F ≤ p.roots.card := by
    calc Fintype.card F = (Finset.univ : Finset F).card := (Finset.card_univ).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
  have hle := Polynomial.card_roots' p
  omega

/-- A reduced bivariate polynomial vanishing on all of `F × F` is identically `0`. -/
theorem eq_zero_of_evalBivariate_eq_zero {f : MvPolynomial (Fin 2) F}
    (hred : IsReducedBivariate f) (heval : ∀ x y : F, evalBivariate f x y = 0) : f = 0 := by
  let e := MvPolynomial.finSuccEquiv F 1
  let p : Polynomial (MvPolynomial (Fin 1) F) := e f
  have hred' := isReducedBivariate_iff.mp hred
  have hp_deg : p.natDegree < Fintype.card F := by
    have h0 := hred' 0
    have hnat : p.natDegree = f.degreeOf 0 := by
      simpa [p, e] using MvPolynomial.natDegree_finSuccEquiv f
    omega
  have hp_zero : p = 0 := by
    ext k
    simp only [Polynomial.coeff_zero]
    let qk : Polynomial F := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) (p.coeff k)
    have hqk_eval : ∀ y : F, qk.eval y = 0 := by
      intro y
      let evY : MvPolynomial (Fin 1) F →+* F := MvPolynomial.eval (fun _ : Fin 1 ↦ y)
      let py : Polynomial F := p.map evY
      have hpy_deg : py.natDegree < Fintype.card F :=
        (Polynomial.natDegree_map_le).trans_lt hp_deg
      have hpy_eval : ∀ x : F, py.eval x = 0 := by
        intro x
        have hev : py.eval x = MvPolynomial.eval ![x, y] f := by
          have hcomp :
              ((Polynomial.evalRingHom x).comp (Polynomial.mapRingHom evY)).comp e.toRingHom =
                MvPolynomial.eval ![x, y] := by
            apply MvPolynomial.ringHom_ext
            · intro c
              simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
                Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, MvPolynomial.eval_C, e, evY]
              change Polynomial.eval x (Polynomial.map (MvPolynomial.eval fun _ ↦ y)
                ((MvPolynomial.finSuccEquiv F 1) (MvPolynomial.C c))) = c
              rw [show (MvPolynomial.finSuccEquiv F 1) (MvPolynomial.C c) =
                  Polynomial.C (MvPolynomial.C c) from by
                simpa using (MvPolynomial.finSuccEquiv F 1).commutes c]
              simp
            · intro i
              fin_cases i
              · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
                  Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, MvPolynomial.eval_X,
                  e, evY]
                change Polynomial.eval x (Polynomial.map (MvPolynomial.eval fun _ ↦ y)
                  ((MvPolynomial.finSuccEquiv F 1) (MvPolynomial.X 0))) = x
                rw [MvPolynomial.finSuccEquiv_X_zero]
                simp
              · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
                  Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, MvPolynomial.eval_X,
                  e, evY]
                change Polynomial.eval x (Polynomial.map (MvPolynomial.eval fun _ ↦ y)
                  ((MvPolynomial.finSuccEquiv F 1) (MvPolynomial.X (Fin.succ 0)))) = y
                rw [MvPolynomial.finSuccEquiv_X_succ]
                simp
          exact congrArg (fun φ : MvPolynomial (Fin 2) F →+* F ↦ φ f) hcomp
        rw [hev]
        exact evalBivariate_apply f x y ▸ heval x y
      have hpy_zero : py = 0 := eq_zero_of_eval_eq_zero_of_natDegree_lt hpy_deg hpy_eval
      have hcoeff : evY (p.coeff k) = 0 := by
        have := congrArg (fun r : Polynomial F ↦ r.coeff k) hpy_zero
        simpa [py] using this
      have hqk_eq : qk.eval y = evY (p.coeff k) := by
        dsimp only [qk, evY]
        have hcomp : (Polynomial.evalRingHom y).comp
            (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X)).toRingHom =
            MvPolynomial.eval (fun _ : Fin 1 ↦ y) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        exact congrArg (fun φ : MvPolynomial (Fin 1) F →+* F ↦ φ (p.coeff k)) hcomp
      rw [hqk_eq, hcoeff]
    have hqk_deg : qk.natDegree < Fintype.card F := by
      have hcoeff_deg : (p.coeff k).degreeOf 0 < Fintype.card F := by
        have h1 := hred' 1
        have hle : (p.coeff k).degreeOf 0 ≤ f.degreeOf 1 := by
          rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
          rw [Finset.sup_le_iff]
          intro m hm
          rw [MvPolynomial.mem_support_iff] at hm
          have hmem : Finsupp.cons k m ∈ f.support := by
            rw [MvPolynomial.mem_support_iff]
            have hcc := MvPolynomial.finSuccEquiv_coeff_coeff (R := F) (n := 1) m f k
            simpa [p, e] using hcc ▸ hm
          have hle_sup := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 1) hmem
          have hcons : (Finsupp.cons k m) (1 : Fin 2) = m 0 :=
            Finsupp.cons_succ (0 : Fin 1) k m
          rw [hcons] at hle_sup
          exact hle_sup
        omega
      have hle_qk : qk.natDegree ≤ (p.coeff k).degreeOf 0 := by
        have hsum : qk = ∑ m ∈ (p.coeff k).support,
            Polynomial.C ((p.coeff k).coeff m) * Polynomial.X ^ m 0 := by
          conv_lhs => rw [show qk = MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) (p.coeff k)
            from rfl, MvPolynomial.as_sum (p.coeff k)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          simp
        rw [hsum]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, ?_⟩
        intro m hm
        calc (Polynomial.C ((p.coeff k).coeff m) * Polynomial.X ^ m 0).natDegree
            ≤ (Polynomial.C ((p.coeff k).coeff m)).natDegree +
                (Polynomial.X ^ m 0).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + m 0 := by
              gcongr
              · simp
              · exact Polynomial.natDegree_X_pow_le _
          _ = m 0 := zero_add _
          _ ≤ (p.coeff k).degreeOf 0 := by
              rw [MvPolynomial.degreeOf_eq_sup]
              exact Finset.le_sup (f := fun s : Fin 1 →₀ ℕ ↦ s 0) hm
      omega
    have hqk_zero : qk = 0 := eq_zero_of_eval_eq_zero_of_natDegree_lt hqk_deg hqk_eval
    have hinv : Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) qk = p.coeff k := by
      dsimp only [qk]
      have hcomp :
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).comp
            (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial F))) =
          AlgHom.id F (MvPolynomial (Fin 1) F) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        simp
      exact congrArg (fun φ : MvPolynomial (Fin 1) F →ₐ[F] MvPolynomial (Fin 1) F ↦ φ (p.coeff k))
        hcomp
    rw [← hinv, hqk_zero, map_zero]
  exact e.injective (by simpa [p] using hp_zero)

/-- Two reduced bivariate polynomials with the same evaluation function on `F × F` are equal. -/
theorem eq_of_evalBivariate_eq {f g : MvPolynomial (Fin 2) F}
    (hf : IsReducedBivariate f) (hg : IsReducedBivariate g)
    (heval : ∀ x y : F, evalBivariate f x y = evalBivariate g x y) : f = g := by
  have hf' := isReducedBivariate_iff.mp hf
  have hg' := isReducedBivariate_iff.mp hg
  have hsub : IsReducedBivariate (f - g) := by
    rw [isReducedBivariate_iff]
    intro i
    calc (f - g).degreeOf i
        ≤ max (f.degreeOf i) (g.degreeOf i) := degreeOf_sub_le _ _ _
      _ < Fintype.card F := max_lt (hf' i) (hg' i)
  have hzero : f - g = 0 := eq_zero_of_evalBivariate_eq_zero hsub (fun x y ↦ by
    rw [evalBivariate_apply, map_sub, ← evalBivariate_apply, ← evalBivariate_apply,
      heval x y, sub_self])
  exact sub_eq_zero.mp hzero

/-- Section 1 bijection between reduced bivariate polynomials over `F` and functions `F × F → F`. -/
noncomputable def reducedBivariateEquivFun :
    {f : MvPolynomial (Fin 2) F // IsReducedBivariate f} ≃ (F → F → F) where
  toFun f := evalBivariate f.1
  invFun g := ⟨interpolateBivariate g, isReducedBivariate_interpolateBivariate g⟩
  left_inv f := Subtype.ext <| eq_of_evalBivariate_eq
    (isReducedBivariate_interpolateBivariate _) f.2
    (fun x y ↦ evalBivariate_interpolateBivariate (evalBivariate f.1) x y)
  right_inv g := by
    funext x y
    exact evalBivariate_interpolateBivariate g x y

@[simp]
lemma reducedBivariateEquivFun_apply (f : {f : MvPolynomial (Fin 2) F // IsReducedBivariate f})
    (x y : F) : reducedBivariateEquivFun f x y = evalBivariate f.1 x y := by rfl

lemma reducedBivariateEquivFun_symm_eval (g : F → F → F) (x y : F) :
    evalBivariate (reducedBivariateEquivFun.symm g).1 x y = g x y :=
  evalBivariate_interpolateBivariate g x y

/-- Every permutation `σ : Equiv.Perm K` over a finite field `K` is realized by a univariate
permutation polynomial `h : Polynomial K`. -/
theorem exists_permPoly_of_perm {K : Type*} [Field K] [Finite K] (σ : Equiv.Perm K) :
    ∃ h : Polynomial K, ∃ hh : h.IsPermutation, hh.toEquiv = σ := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let h : Polynomial K := Lagrange.interpolate Finset.univ id (fun x : K ↦ σ x)
  have heval : ∀ x : K, h.eval x = σ x := fun x ↦
    Lagrange.eval_interpolate_at_node (fun x : K ↦ σ x) (Set.injOn_id _) (Finset.mem_univ x)
  have hh : h.IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    simp [heval]
  refine ⟨h, hh, ?_⟩
  ext x
  rw [Polynomial.IsPermutation.toEquiv_apply, heval]

/-- Lemma 2.1 (`\label{tpl}`, citing Gutierrez–Urroz [Lemma 7]): bijection between bivariate local
permutation polynomials over `F` and permutation polynomial tuples in `S_q^q`, associated via
`f(x, β_i(x)) = c_i`. -/
noncomputable def lppEquivPermPolyTuple (c : Fin (Fintype.card F) ≃ F) :
    {f : MvPolynomial (Fin 2) F // IsLocalPermPoly f} ≃
      {β : Fin (Fintype.card F) → Equiv.Perm F // IsPermPolyTuple β} where
  toFun f := by
    refine ⟨fun i ↦ Equiv.ofBijective (fun x ↦ (lppLatinSquare f.2).ldiv x (c i)) ?_, ?_⟩
    · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro x₁ x₂ hx
      dsimp only at hx
      have h1 : (lppLatinSquare f.2) x₁ ((lppLatinSquare f.2).ldiv x₁ (c i)) = c i :=
        (lppLatinSquare f.2).apply_ldiv x₁ (c i)
      have h2 : (lppLatinSquare f.2) x₂ ((lppLatinSquare f.2).ldiv x₂ (c i)) = c i :=
        (lppLatinSquare f.2).apply_ldiv x₂ (c i)
      rw [hx] at h1
      exact (lppLatinSquare f.2).col_injective _ (h1.trans h2.symm)
    · rw [isPermPolyTuple_iff_ne]
      intro i j hij x hEq
      have h1 : (lppLatinSquare f.2) x ((lppLatinSquare f.2).ldiv x (c i)) = c i :=
        (lppLatinSquare f.2).apply_ldiv x (c i)
      have h2 : (lppLatinSquare f.2) x ((lppLatinSquare f.2).ldiv x (c j)) = c j :=
        (lppLatinSquare f.2).apply_ldiv x (c j)
      have hEq' : (lppLatinSquare f.2).ldiv x (c i) = (lppLatinSquare f.2).ldiv x (c j) := hEq
      rw [hEq'] at h1
      exact hij (c.injective (h1.symm.trans h2))
  invFun β := by
    let rowInv : ∀ x : F, F ≃ Fin (Fintype.card F) :=
      fun x ↦ (Equiv.ofBijective (fun i ↦ β.1 i x) (β.2.eval_bijective x)).symm
    let g : F → F → F := fun x y ↦ c (rowInv x y)
    let f : MvPolynomial (Fin 2) F := interpolateBivariate g
    refine ⟨f, isLocalPermPoly_iff.mpr ⟨isReducedBivariate_interpolateBivariate g, ?_⟩⟩
    rw [isLatinSquare_iff]
    constructor
    · intro x
      have hEq : evalBivariate f x = fun y ↦ c (rowInv x y) := by
        funext y; exact evalBivariate_interpolateBivariate g x y
      rw [hEq]
      exact c.bijective.comp (rowInv x).bijective
    · intro y
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro x₁ x₂ hEq
      simp only [f, evalBivariate_interpolateBivariate, g] at hEq
      have hi : rowInv x₁ y = rowInv x₂ y := c.injective hEq
      have h1 : β.1 (rowInv x₁ y) x₁ = y :=
        (Equiv.ofBijective (fun i ↦ β.1 i x₁) (β.2.eval_bijective x₁)).apply_symm_apply y
      have h2 : β.1 (rowInv x₂ y) x₂ = y :=
        (Equiv.ofBijective (fun i ↦ β.1 i x₂) (β.2.eval_bijective x₂)).apply_symm_apply y
      rw [hi] at h1
      exact (β.1 (rowInv x₂ y)).injective (h1.trans h2.symm)
  left_inv f := by
    apply Subtype.ext
    apply eq_of_evalBivariate_eq (isReducedBivariate_interpolateBivariate _)
      (isLocalPermPoly_iff.mp f.2).1
    intro x y
    rw [evalBivariate_interpolateBivariate]
    dsimp only
    have hbij : Function.Bijective (fun k : Fin (Fintype.card F) ↦
        (lppLatinSquare f.2).ldiv x (c k)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, Fintype.card_fin _⟩
      intro k₁ k₂ hk
      dsimp only at hk
      have h1 := (lppLatinSquare f.2).apply_ldiv x (c k₁)
      have h2 := (lppLatinSquare f.2).apply_ldiv x (c k₂)
      rw [hk] at h1
      exact c.injective (h1.symm.trans h2)
    have hy : (lppLatinSquare f.2).ldiv x
        (c ((Equiv.ofBijective _ hbij).symm y)) = y :=
      (Equiv.ofBijective _ hbij).apply_symm_apply y
    have happ : (lppLatinSquare f.2) x
        ((lppLatinSquare f.2).ldiv x (c ((Equiv.ofBijective _ hbij).symm y))) =
        c ((Equiv.ofBijective _ hbij).symm y) :=
      (lppLatinSquare f.2).apply_ldiv x (c ((Equiv.ofBijective _ hbij).symm y))
    rw [hy, lppLatinSquare_apply] at happ
    exact happ.symm
  right_inv β := by
    apply Subtype.ext
    funext i
    ext x
    change (lppLatinSquare _).ldiv x (c i) = β.1 i x
    rw [LatinSquare.ldiv_eq_iff, lppLatinSquare_apply, evalBivariate_interpolateBivariate]
    dsimp only
    have hsymm :
        (Equiv.ofBijective (fun k ↦ β.1 k x) (β.2.eval_bijective x)).symm (β.1 i x) = i :=
      (Equiv.ofBijective (fun k ↦ β.1 k x) (β.2.eval_bijective x)).symm_apply_apply i
    rw [hsymm]

/-- Association property of Lemma 2.1: `f` and `lppEquivPermPolyTuple c f` satisfy
`f(x, β_i(x)) = c_i` for all `i` and `x`. -/
theorem lppEquivPermPolyTuple_associated (c : Fin (Fintype.card F) ≃ F)
    (f : {f : MvPolynomial (Fin 2) F // IsLocalPermPoly f}) :
    AssociatedTuple c f.1 (lppEquivPermPolyTuple c f).1 := by
  rw [associatedTuple_iff]
  intro i x
  rw [← lppLatinSquare_apply f.2]
  unfold lppEquivPermPolyTuple
  exact (lppLatinSquare f.2).apply_ldiv x (c i)

/-- Uniqueness of the associated permutation polynomial tuple for a given LPP `f`. -/
theorem associatedTuple_unique {c : Fin (Fintype.card F) ≃ F}
    {f : MvPolynomial (Fin 2) F} (hf : IsLocalPermPoly f)
    {β₁ β₂ : Fin (Fintype.card F) → Equiv.Perm F}
    (h₁ : AssociatedTuple c f β₁) (h₂ : AssociatedTuple c f β₂) : β₁ = β₂ := by
  have h₁' := associatedTuple_iff.mp h₁
  have h₂' := associatedTuple_iff.mp h₂
  funext i
  ext x
  apply (lppLatinSquare hf).row_injective x
  rw [lppLatinSquare_apply, lppLatinSquare_apply]
  exact (h₁' i x).trans (h₂' i x).symm

/-- Uniqueness of the LPP associated to a given permutation polynomial tuple `β`. -/
theorem associatedTuple_poly_unique {c : Fin (Fintype.card F) ≃ F}
    {f₁ f₂ : MvPolynomial (Fin 2) F} (hf₁ : IsLocalPermPoly f₁) (hf₂ : IsLocalPermPoly f₂)
    {β : Fin (Fintype.card F) → Equiv.Perm F} (hβ : IsPermPolyTuple β)
    (h₁ : AssociatedTuple c f₁ β) (h₂ : AssociatedTuple c f₂ β) : f₁ = f₂ := by
  have h₁' := associatedTuple_iff.mp h₁
  have h₂' := associatedTuple_iff.mp h₂
  apply eq_of_evalBivariate_eq (isLocalPermPoly_iff.mp hf₁).1 (isLocalPermPoly_iff.mp hf₂).1
  intro x y
  rcases (hβ.eval_bijective x).2 y with ⟨i, rfl⟩
  exact (h₁' i x).trans (h₂' i x).symm

/-- Every fixed-point-free subgroup `G ≤ Equiv.Perm F` of cardinality `|F|` yields a permutation
group polynomial `f` for `G`. -/
theorem exists_permGroupPolyFor (c : Fin (Fintype.card F) ≃ F)
    (G : Subgroup (Equiv.Perm F)) (hcard : Nat.card G = Fintype.card F)
    (hfp : HasNoNonIdFixedPoints G) :
    ∃ f : MvPolynomial (Fin 2) F, IsPermGroupPolyFor c G f := by
  classical
  have hcard' : Fintype.card G = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, hcard]
  let eG : Fin (Fintype.card F) ≃ G := (Fintype.equivFinOfCardEq hcard').symm
  let β : Fin (Fintype.card F) → Equiv.Perm F := fun i ↦ (eG i).1
  have hβ : IsPermPolyTuple β := by
    rw [isPermPolyTuple_iff]
    intro i j hij x hEq
    have hmem : (β i)⁻¹ * β j ∈ G := G.mul_mem (G.inv_mem (eG i).2) (eG j).2
    have hne : (β i)⁻¹ * β j ≠ 1 := by
      intro h1
      have hEqPerm : β i = β j := by
        have := mul_eq_one_iff_inv_eq.mp h1
        simpa using this
      exact hij (eG.injective (Subtype.ext hEqPerm))
    exact (hasNoNonIdFixedPoints_iff.mp hfp) _ hmem hne x hEq
  let fSub := (lppEquivPermPolyTuple c).symm ⟨β, hβ⟩
  refine ⟨fSub.1, isPermGroupPolyFor_iff.mpr ⟨fSub.2, β, hβ, ?_, ?_⟩⟩
  · have h := lppEquivPermPolyTuple_associated c fSub
    simpa [fSub] using h
  · ext g
    simp only [Set.mem_range, SetLike.mem_coe, β]
    constructor
    · rintro ⟨i, rfl⟩; exact (eG i).2
    · intro hg; exact ⟨eG.symm ⟨g, hg⟩, by simp⟩

/-- If two permutation group polynomials for subgroups `G₁, G₂ ≤ Equiv.Perm F` are equivalent,
then `G₂ = σ G₁ σ⁻¹` for some `σ ∈ Equiv.Perm F`. -/
theorem exists_conj_eq_of_lppEquiv {c : Fin (Fintype.card F) ≃ F}
    {G₁ G₂ : Subgroup (Equiv.Perm F)} {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hf₁ : IsPermGroupPolyFor c G₁ f₁) (hf₂ : IsPermGroupPolyFor c G₂ f₂)
    (heq : LPPEquiv c f₁ f₂) :
    ∃ σ : Equiv.Perm F, G₂ = G₁.map (MulAut.conj σ).toMonoidHom := by
  rcases isPermGroupPolyFor_iff.mp hf₁ with ⟨hlpp₁, β₁, _, hass₁, hrange₁⟩
  rcases isPermGroupPolyFor_iff.mp hf₂ with ⟨hlpp₂, β₂, _, hass₂, hrange₂⟩
  rcases lppEquiv_iff.mp heq with ⟨_, _, β₁', β₂', σ, τ, _, hass₁', _, hass₂', hrel⟩
  have hEq₁ : β₁' = β₁ := associatedTuple_unique hlpp₁ hass₁' hass₁
  have hEq₂ : β₂' = β₂ := associatedTuple_unique hlpp₂ hass₂' hass₂
  rw [hEq₁, hEq₂] at hrel
  have hone : (1 : Equiv.Perm F) ∈ Set.range β₂ := by
    rw [hrange₂]; exact G₂.one_mem
  rcases hone with ⟨i₀, hi₀⟩
  have hτ : τ = (β₁ i₀)⁻¹ * σ⁻¹ := by
    have h1 : σ * β₁ i₀ * τ = 1 := by rw [← hrel i₀, hi₀]
    calc τ = (σ * β₁ i₀)⁻¹ * (σ * β₁ i₀ * τ) := by group
      _ = (σ * β₁ i₀)⁻¹ := by rw [h1, mul_one]
      _ = (β₁ i₀)⁻¹ * σ⁻¹ := mul_inv_rev σ (β₁ i₀)
  have hmem₁ : β₁ i₀ ∈ G₁ := by
    rw [← SetLike.mem_coe, ← hrange₁]; exact ⟨i₀, rfl⟩
  refine ⟨σ, ?_⟩
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hg
    have hg' : g ∈ Set.range β₂ := by rw [hrange₂]; exact hg
    rcases hg' with ⟨i, rfl⟩
    have hi_mem : β₁ i ∈ G₁ := by rw [← SetLike.mem_coe, ← hrange₁]; exact ⟨i, rfl⟩
    refine ⟨β₁ i * (β₁ i₀)⁻¹, G₁.mul_mem hi_mem (G₁.inv_mem hmem₁), ?_⟩
    rw [hrel i, hτ]
    group
  · rintro ⟨a, ha, rfl⟩
    have hmem : a * β₁ i₀ ∈ Set.range β₁ := by
      rw [hrange₁]; exact G₁.mul_mem ha hmem₁
    rcases hmem with ⟨i, hi⟩
    have hEq : σ * a * σ⁻¹ = β₂ i := by
      rw [hrel i, hi, hτ]
      group
    rw [hEq, ← SetLike.mem_coe, ← hrange₂]
    exact ⟨i, rfl⟩

/-- Lemma 4.3: two LPPs `f, g` with associated permutation polynomial tuples
`β, γ` are orthogonal if and only if `β_i` intersects `γ_k` simply for all `i, k`. -/
theorem areOrthogonalLPPs_iff_intersectsSimply {c : Fin (Fintype.card F) ≃ F}
    {f g : MvPolynomial (Fin 2) F} (hf : IsLocalPermPoly f) (hg : IsLocalPermPoly g)
    {β γ : Fin (Fintype.card F) → Equiv.Perm F}
    (hass_f : AssociatedTuple c f β) (hass_g : AssociatedTuple c g γ) :
    AreOrthogonalLPPs f g ↔ ∀ i k : Fin (Fintype.card F), IntersectsSimply (β i) (γ k) := by
  have hass_f' := associatedTuple_iff.mp hass_f
  have hass_g' := associatedTuple_iff.mp hass_g
  have hsol : ∀ (i k : Fin (Fintype.card F)) (x y : F),
      (evalBivariate f x y = c i ∧ evalBivariate g x y = c k) ↔
        (β i x = γ k x ∧ y = β i x) := by
    intro i k x y
    constructor
    · rintro ⟨hfx, hgx⟩
      have hy₁ : y = β i x :=
        (lppLatinSquare hf).row_injective x (by
          rw [lppLatinSquare_apply, lppLatinSquare_apply]
          exact hfx.trans (hass_f' i x).symm)
      have hy₂ : y = γ k x :=
        (lppLatinSquare hg).row_injective x (by
          rw [lppLatinSquare_apply, lppLatinSquare_apply]
          exact hgx.trans (hass_g' k x).symm)
      exact ⟨hy₁.symm.trans hy₂, hy₁⟩
    · rintro ⟨hEq, rfl⟩
      exact ⟨hass_f' i x, by rw [hEq]; exact hass_g' k x⟩
  rw [areOrthogonalLPPs_iff]
  constructor
  · rintro ⟨_, _, hbij⟩ i k
    rw [intersectsSimply_iff_existsUnique]
    rcases hbij.2 (c i, c k) with ⟨⟨x, y⟩, hxy⟩
    have hxy' : evalBivariate f x y = c i ∧ evalBivariate g x y = c k := Prod.mk.inj hxy
    have hx := (hsol i k x y).mp hxy'
    refine ⟨x, hx.1, ?_⟩
    intro x' hx'
    have hxy'' : (fun p : F × F ↦ (evalBivariate f p.1 p.2, evalBivariate g p.1 p.2))
        (x', β i x') = (c i, c k) := by
      have hpair := (hsol i k x' (β i x')).mpr ⟨hx', rfl⟩
      exact Prod.ext hpair.1 hpair.2
    exact congrArg Prod.fst (hbij.1 (hxy''.trans hxy.symm))
  · intro hinter
    refine ⟨hf, hg, (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩⟩
    rintro ⟨a, b⟩
    let i := c.symm a
    let k := c.symm b
    rcases (intersectsSimply_iff_existsUnique.mp (hinter i k)) with ⟨x, hx, _⟩
    refine ⟨(x, β i x), ?_⟩
    have hpair := (hsol i k x (β i x)).mpr ⟨hx, rfl⟩
    simp only [i, k, Equiv.apply_symm_apply] at hpair
    exact Prod.ext hpair.1 hpair.2

/-- Permutation-level form of Lemma 4.4: if `f` is a permutation group polynomial
for `G` with tuple `β` and `h : Equiv.Perm F` intersects every `β_i` simply, then the LPP `g`
associated to `(h * β_0, …, h * β_{q-1})` is a companion of `f`. -/
theorem companion_of_perm_intersectsSimply {c : Fin (Fintype.card F) ≃ F}
    {G : Subgroup (Equiv.Perm F)} {f : MvPolynomial (Fin 2) F}
    {β : Fin (Fintype.card F) → Equiv.Perm F}
    (hf : IsLocalPermPoly f) (hβ : IsPermPolyTuple β) (hass : AssociatedTuple c f β)
    (hrange : Set.range β = (G : Set (Equiv.Perm F)))
    (h : Equiv.Perm F) (hinter : ∀ i, IntersectsSimply h (β i)) :
    ∃ g : MvPolynomial (Fin 2) F,
      AssociatedTuple c g (fun i ↦ h * β i) ∧ IsCompanion f g := by
  have hγ : IsPermPolyTuple (fun i ↦ h * β i) := by
    rw [isPermPolyTuple_iff_ne]
    intro i j hij x hEq
    exact (isPermPolyTuple_iff_ne.mp hβ) i j hij x (h.injective hEq)
  let gSub := (lppEquivPermPolyTuple c).symm ⟨fun i ↦ h * β i, hγ⟩
  have hass_g : AssociatedTuple c gSub.1 (fun i ↦ h * β i) := by
    simpa [gSub] using lppEquivPermPolyTuple_associated c gSub
  refine ⟨gSub.1, hass_g, ?_⟩
  rw [isCompanion_iff, areOrthogonalLPPs_iff_intersectsSimply hf gSub.2 hass hass_g]
  intro i k
  have hsymm : IntersectsSimply (β i) (h * β k) ↔ IntersectsSimply (h * β k) (β i) := by
    simp only [intersectsSimply_iff_existsUnique, eq_comm]
  rw [hsymm, intersectsSimply_iff_unique_fixedPt]
  have hi_mem : β i ∈ G := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨i, rfl⟩
  have hk_mem : β k ∈ G := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨k, rfl⟩
  have hmem : β i * (β k)⁻¹ ∈ Set.range β := by
    rw [hrange]; exact G.mul_mem hi_mem (G.inv_mem hk_mem)
  rcases hmem with ⟨t, ht⟩
  have hEq : h * β k * (β i)⁻¹ = h * (β t)⁻¹ := by
    rw [ht]
    group
  rw [hEq]
  exact intersectsSimply_iff_unique_fixedPt.mp (hinter t)

/-- Lemma 4.4: if `f ∈ F[X, Y]` is a permutation group polynomial and `h ∈ F[X]`
is a univariate permutation polynomial intersecting `f` simply, then the LPP `g` associated to
`(h ∘ β_0, …, h ∘ β_{q-1})` is a companion of `f`. -/
theorem companion_of_intersectsLPPSimply {c : Fin (Fintype.card F) ≃ F}
    {f : MvPolynomial (Fin 2) F} {h : Polynomial F}
    (hf : IsPermGroupPoly c f) (hh : h.IsPermutation)
    (hinter : PolyIntersectsLPPSimply c h f) :
    ∃ (β : Fin (Fintype.card F) → Equiv.Perm F) (g : MvPolynomial (Fin 2) F),
      AssociatedTuple c f β ∧ AssociatedTuple c g (fun i ↦ hh.toEquiv * β i) ∧
        IsCompanion f g := by
  rcases isPermGroupPoly_iff.mp hf with ⟨G, hG⟩
  rcases isPermGroupPolyFor_iff.mp hG with ⟨hlpp, β, hβ, hass, hrange⟩
  rcases polyIntersectsLPPSimply_iff.mp hinter with ⟨hh', _, β', _, hass', hinter'⟩
  have hβ_eq : β' = β := associatedTuple_unique hlpp hass' hass
  rw [hβ_eq] at hinter'
  have heq : hh'.toEquiv = hh.toEquiv := by
    ext x; simp [Polynomial.IsPermutation.toEquiv_apply]
  rw [heq] at hinter'
  rcases companion_of_perm_intersectsSimply hlpp hβ hass hrange hh.toEquiv hinter' with
    ⟨g, hass_g, hcomp⟩
  exact ⟨β, g, hass, hass_g, hcomp⟩

/-- Convenience corollary of Lemma 4.4 for a permutation group polynomial corresponding to `G`:
existence of a permutation `h` intersecting every element of `G` simply implies `HasCompanion f`. -/
theorem hasCompanion_of_perm_intersectsSimply {c : Fin (Fintype.card F) ≃ F}
    {G : Subgroup (Equiv.Perm F)} {f : MvPolynomial (Fin 2) F}
    (hf : IsPermGroupPolyFor c G f) (h : Equiv.Perm F)
    (hinter : ∀ g ∈ G, IntersectsSimply h g) : HasCompanion f := by
  rcases isPermGroupPolyFor_iff.mp hf with ⟨hlpp, β, hβ, hass, hrange⟩
  have hinter' : ∀ i, IntersectsSimply h (β i) := fun i ↦
    hinter (β i) (by rw [← SetLike.mem_coe, ← hrange]; exact ⟨i, rfl⟩)
  rcases companion_of_perm_intersectsSimply hlpp hβ hass hrange h hinter' with ⟨g, _, hcomp⟩
  exact hasCompanion_iff.mpr ⟨g, hcomp⟩

end

end Papers.arxiv_2408_03382
