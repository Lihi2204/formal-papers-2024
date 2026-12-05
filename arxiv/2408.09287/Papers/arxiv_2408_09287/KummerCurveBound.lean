module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v1), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09287.KummerFiberPlaces

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.RingTheory.Polynomial.GaussLemma

/-!
# Kummer Curve Point-Count Bounds (Theorem 2 and Corollary 1)

This module formalizes Theorem 2 and Corollary 1 of Amir Tasbihi and Frank R. Kschischang,
*"On Binary Shadow Codes"* (`arXiv:2408.09287v1`), proved under standard Lean axioms from
`TauCeti`'s radical function-field genus formula (`TauCeti.genus_formula_of_pow_eq`) and the
function-field Hasse--Weil theorem
(`TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt`).

## Main declarations

* `thm_number_of_zeros` and `thm_number_of_zeros_variety`: **Theorem 2** (`thm:number of zeros`),
  proving that for every finite field $\mathbb{F}_q$, every positive integer $k \ge 1$, and every
  polynomial $P \in \mathbb{F}_q[x]$ with $\ell$ distinct zeros in $\overline{\mathbb{F}}_q$
  (`encard = ℓ`, avoiding infinite-set junk values when $P = 0$) such that
  $R(x, y) = y^k - P(x)$ is absolutely irreducible,
  $$\Big| |\mathcal{V}_q(R)| - q \Big| \le (k - 1)(\ell - 1)\sqrt{q}.$$
* `cor_number_of_zeros` and `cor_number_of_zeros_variety`: **Corollary 1** (`cor:number of zeros`),
  proving that when $Q(x, y) = y^2 - \gamma \prod_{i \in s} P_i(x)$ is as in Theorem 1 with
  $d = \sum_{i \in s} \deg(P_i)$,
  $$\Big| |\mathcal{V}_q(Q)| - q \Big| \le (d - 1)\sqrt{q}.$$

## Source correspondence
- Subsection 2.1, Theorem 2 (`main.tex` lines 178–193) and Corollary 1 (`main.tex` lines 194–209),
  `arXiv:2408.09287v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset Polynomial TauCeti
open scoped BigOperators IntermediateField Polynomial.Bivariate

namespace Papers.arxiv_2408_09287

/-! ### 1. Core Kummer curve point-count bound when `(k : F) ≠ 0` -/

private lemma thm_number_of_zeros_of_cast_ne_zero {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk2 : 2 ≤ k) (hkF : (k : F) ≠ 0) {P : F[X]}
    (habs : (kummerBivariate k P).IsAbsolutelyIrreducible) :
    |(MvPolynomial.affineHypersurfaceCard F (kummerBivariate k P) : ℝ) - (Fintype.card F : ℝ)| ≤
      ((k : ℝ) - 1) *
        (({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℝ) - 1) *
        Real.sqrt (Fintype.card F) := by
  classical
  set q := Fintype.card F
  set f := kummerBivariate k P
  have hP0 : P ≠ 0 := ne_zero_of_kummer_absIrred hk2 habs
  have hprime_f : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime habs.ne_zero).mpr habs.irreducible.prime
  have _ : IsDomain (MvPolynomial (Fin 2) F ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hprime_f
  let R := MvPolynomial (Fin 2) F ⧸ Ideal.span {f}
  let E := FractionRing R
  let π : MvPolynomial (Fin 2) F →ₐ[F] E :=
    (IsScalarTower.toAlgHom F R E).comp (Ideal.Quotient.mkₐ F (Ideal.span {f}))
  let x : E := π (MvPolynomial.X 0)
  let y : E := π (MvPolynomial.X 1)
  have haeval_eq_π : ∀ g : MvPolynomial (Fin 2) F, MvPolynomial.aeval ![x, y] g = π g := fun g ↦
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [x, y]) g
  have hker_π : ∀ g : MvPolynomial (Fin 2) F, π g = 0 ↔ f ∣ g := fun g ↦ by
    change algebraMap R E (Ideal.Quotient.mk (Ideal.span {f}) g) = 0 ↔ f ∣ g
    rw [map_eq_zero_iff _ (IsFractionRing.injective R E), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have hf_xy : MvPolynomial.aeval ![x, y] f = 0 := by rw [haeval_eq_π, hker_π]
  have hx_trans : Transcendental F x := by
    intro halg
    obtain ⟨p, hp0, hp_ev⟩ := halg
    let g : MvPolynomial (Fin 2) F := Polynomial.aeval (MvPolynomial.X 0) p
    have hg_eq : (Polynomial.Bivariate.equivMvPolynomial F).symm g = Polynomial.C p := by
      have hcomp : ((Polynomial.Bivariate.equivMvPolynomial F).symm.toAlgHom.comp
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F))) =
          (Polynomial.CAlgHom (R := F)).comp (AlgHom.id F F[X]) := by
        ext; simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
      simpa [g] using AlgHom.congr_fun hcomp p
    have hg0 : π g = 0 := by
      rw [← haeval_eq_π]
      have hcomp : (MvPolynomial.aeval ![x, y]).comp
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)) = Polynomial.aeval x := by
        ext; simp
      simpa [g] using (AlgHom.congr_fun hcomp p).trans hp_ev
    have hdvd : f ∣ g := (hker_π g).mp hg0
    have hdvd_φ : Y ^ k - Polynomial.C P ∣ Polynomial.C p := by
      rw [← hg_eq, ← equivMvPolynomial_symm_kummerBivariate k P]
      exact map_dvd (Polynomial.Bivariate.equivMvPolynomial F).symm hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd_φ (Polynomial.C_ne_zero.mpr hp0)
    rw [natDegree_C, natDegree_X_pow_sub_C] at hle
    omega
  have hgen_xy : F⟮x, y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : ∀ p : MvPolynomial (Fin 2) F, π p ∈ F⟮x, y⟯ := fun p ↦ by
      rw [← haeval_eq_π]
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact IntermediateField.algebraMap_mem _ c
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | mul_X p₁ i hp₁ =>
        rw [map_mul, MvPolynomial.aeval_X]
        refine mul_mem hp₁ ?_
        fin_cases i
        · exact IntermediateField.mem_adjoin_pair_left F x y
        · exact IntermediateField.mem_adjoin_pair_right F x y
    exact div_mem (hmem pa) (hmem pb)
  have hE_ff : IsFunctionField F E :=
    isFunctionField_of_aeval_eq_zero habs.ne_zero hx_trans hgen_xy hf_xy
  have hE_ex : IsIntegrallyClosedIn F E := by
    have _ := isDomain_tensorProduct_of_irreducible_map (AlgebraicClosure F)
      habs.irreducible_map_algebraicClosure hx_trans hgen_xy hf_xy
    exact algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (algebraicClosure_eq_bot_of_isDomain_tensorProduct (AlgebraicClosure F))
  let _ : Algebra (RatFunc F) E := ratFuncAlgebraOfTranscendental hx_trans
  have _ : IsScalarTower F (RatFunc F) E := isScalarTower_ratFuncAlgebraOfTranscendental hx_trans
  have hx_X : algebraMap (RatFunc F) E RatFunc.X = x :=
    algebraMap_ratFuncAlgebraOfTranscendental_X hx_trans
  have hy_gen : (RatFunc F)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    have hle : F⟮x, y⟯ ≤ ((RatFunc F)⟮y⟯).restrictScalars F := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z (rfl | rfl)
      · rw [← hx_X]; exact IntermediateField.algebraMap_mem _ RatFunc.X
      · exact IntermediateField.mem_adjoin_simple_self _ y
    intro z _
    exact hle (hgen_xy ▸ IntermediateField.mem_top)
  set u : RatFunc F := algebraMap F[X] (RatFunc F) P
  have hu0 : u ≠ 0 := RatFunc.algebraMap_ne_zero hP0
  have hy_pow : y ^ k = algebraMap (RatFunc F) E u := by
    have hf0 : y ^ k - Polynomial.aeval x P = 0 := by simpa [f] using hf_xy
    have h_alg_X : ∀ Q : F[X],
        algebraMap F[X] (RatFunc F) Q = Polynomial.aeval RatFunc.X Q := fun Q ↦ by
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial, RatFunc.algebraMap_X]
    have hx_eval : Polynomial.aeval x P = algebraMap (RatFunc F) E u := by
      dsimp only [u]
      rw [← hx_X, h_alg_X P]
      exact Polynomial.aeval_algebraMap_apply E (RatFunc.X : RatFunc F) P
    exact sub_eq_zero.mp (hx_eval ▸ hf0)
  have hy0 : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega), eq_comm, map_eq_zero] at hy_pow
    exact hu0 hy_pow
  have hp1_ne : MvPolynomial.aeval ![algebraMap (RatFunc F) E RatFunc.X, y]
      (MvPolynomial.pderiv 1 f) ≠ 0 := by
    dsimp only [f]
    rw [kummerBivariate_def, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      mul_one]
    have hp1_zero : ∀ Q : F[X],
        MvPolynomial.pderiv 1 (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) Q) =
          0 := fun Q ↦ by
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, add_zero]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial]
    rw [hp1_zero P, sub_zero, map_mul, map_natCast, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hkE : (k : E) ≠ 0 := by
      rw [← map_natCast (algebraMap F E)]
      exact (_root_.map_ne_zero (algebraMap F E)).mpr hkF
    exact mul_ne_zero hkE (pow_ne_zero _ hy0)
  have hfin_sep := finiteDimensional_and_isSeparable_of_aeval_pderiv_one_ne_zero
    hy_gen (by rwa [hx_X]) hp1_ne
  let _ : FiniteDimensional (RatFunc F) E := hfin_sep.1
  let _ : Algebra.IsSeparable (RatFunc F) E := hfin_sep.2
  have hmin_eq : minpoly (RatFunc F) y = X ^ k - C u := by
    have hf_irr : Irreducible (X ^ k - C u : (RatFunc F)[X]) :=
      (irreducible_kummerBivariate_iff_ratFunc (by omega : 0 < k) P).mp habs.irreducible
    refine (minpoly.eq_of_irreducible_of_monic hf_irr ?_ (monic_X_pow_sub_C u (by omega))).symm
    simp [hy_pow]
  have hfinrank_E : Module.finrank (RatFunc F) E = k := by
    rw [← IntermediateField.finrank_top', ← hy_gen,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral y), hmin_eq,
      natDegree_X_pow_sub_C]
  set facP := UniqueFactorizationMonoid.normalizedFactors P
  set Q_fac : Finset F[X] := facP.toFinset
  have hQ_irr : ∀ p ∈ Q_fac, Irreducible p := fun p hp ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hQ_monic : ∀ p ∈ Q_fac, p.Monic := fun p hp ↦ by
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor p
      (Multiset.mem_toFinset.mp hp)
    have hmon := Polynomial.monic_normalize (hQ_irr p hp).ne_zero
    rwa [hnorm] at hmon
  let toPlace : Q_fac → Place F (RatFunc F) := fun p ↦ Place.adicOfIrreducible (hQ_irr p.1 p.2)
  have htoPlace_inj : Function.Injective toPlace := fun p₁ p₂ h ↦ Subtype.ext <| by
    have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff
      (hQ_irr p₁.1 p₁.2) (hQ_irr p₂.1 p₂.2)).mp h
    exact eq_of_monic_of_associated (hQ_monic p₁.1 p₁.2) (hQ_monic p₂.1 p₂.2) hass
  set Z_P : Finset (Place F (RatFunc F)) := Q_fac.attach.image toPlace
  have hinf_notMem : Place.infty F ∉ Z_P := by
    rw [mem_image]
    rintro ⟨p, _, hp⟩
    exact Place.adicOfIrreducible_ne_infty (hQ_irr p.1 p.2) hp
  have hS_ord : ∀ Q ∉ insert (Place.infty F) Z_P, (k : ℤ) ∣ Q.ord u := by
    intro Q hQ
    rw [mem_insert, not_or] at hQ
    obtain ⟨Q_p, hQp_irr, rfl⟩ :=
      (Place.eq_infty_or_exists_eq_adicOfIrreducible Q).resolve_left hQ.1
    have hndvd : ¬ Q_p ∣ P := by
      intro hdvd
      obtain ⟨r, hr_mem, hr_ass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hP0 hQp_irr hdvd
      apply hQ.2
      rw [mem_image]
      refine ⟨⟨r, Multiset.mem_toFinset.mpr hr_mem⟩, mem_attach _ _, ?_⟩
      exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff
        (hQ_irr r (Multiset.mem_toFinset.mpr hr_mem)) hQp_irr).mpr hr_ass.symm
    have hmult0 : multiplicity Q_p P = 0 :=
      multiplicity_eq_zero_of_not_dvd hndvd
    dsimp only [u]
    rw [Place.ord_adicOfIrreducible_algebraMap hQp_irr, hmult0, Nat.cast_zero]
    exact dvd_zero _
  have hg_formula := genus_formula_of_pow_eq (IsFunctionField.ratFunc F) hy_gen hy_pow
    (insert (Place.infty F) Z_P) hS_ord hE_ff inferInstance hE_ex hfinrank_E
  rw [Module.finrank_self, Nat.cast_one, one_mul, genus_ratFunc, Nat.cast_zero,
    mul_zero, zero_sub, Finset.sum_insert hinf_notMem, Place.degree_infty] at hg_formula
  let rootFinset : F[X] → Finset (AlgebraicClosure F) := fun p ↦
    (p.map (algebraMap F (AlgebraicClosure F))).roots.toFinset
  have hℓ_eq_sum_deg : {α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard =
      ∑ Q ∈ Z_P, Q.degree := by
    rw [ncard_aeval_eq_zero_eq_card_roots hP0]
    have hroots_eq : rootFinset P = Q_fac.biUnion rootFinset := by
      ext α
      simp only [rootFinset, Multiset.mem_toFinset, Finset.mem_biUnion,
        Polynomial.mem_roots (Polynomial.map_ne_zero hP0), Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      constructor
      · intro hα
        have hP_ass : Associated facP.prod P :=
          UniqueFactorizationMonoid.prod_normalizedFactors hP0
        obtain ⟨u_p, hu_p⟩ := hP_ass
        have hprod0 : Polynomial.aeval α facP.prod = 0 := by
          by_contra hne
          have h1 : Polynomial.aeval α P =
              Polynomial.aeval α facP.prod * Polynomial.aeval α (u_p : F[X]) := by
            rw [← map_mul, hu_p]
          have h2 : Polynomial.aeval α (u_p : F[X]) ≠ 0 :=
            (u_p.isUnit.map (Polynomial.aeval α)).ne_zero
          exact hne (mul_eq_zero.mp (h1.symm.trans hα) |>.resolve_right h2)
        have hprod_alg : Polynomial.aeval α facP.prod =
            (facP.map (Polynomial.aeval α)).prod := by
          clear hprod0 hu_p u_p hα
          induction facP using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [ih]
        rw [hprod_alg, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
        obtain ⟨q, hq_mem, hq_ev⟩ := hprod0
        refine ⟨q, Multiset.mem_toFinset.mpr hq_mem, ?_⟩
        rw [Polynomial.mem_roots
            (Polynomial.map_ne_zero (hQ_irr q (Multiset.mem_toFinset.mpr hq_mem)).ne_zero),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hq_ev
      · rintro ⟨q, hq_mem, hq_root⟩
        have hq_irr := hQ_irr q hq_mem
        rw [Polynomial.mem_roots (Polynomial.map_ne_zero hq_irr.ne_zero),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hq_root
        have hdvd : q ∣ P :=
          UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hq_mem)
        obtain ⟨v, hv⟩ := hdvd
        rw [hv, map_mul, hq_root, zero_mul]
    have hdisj : (Q_fac : Set F[X]).PairwiseDisjoint rootFinset := by
      intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint (rootFinset q₁) (rootFinset q₂)
      rw [Finset.disjoint_left]
      intro α hα₁ hα₂
      simp only [rootFinset, Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.map_ne_zero (hQ_irr q₁ hq₁).ne_zero),
        Polynomial.mem_roots (Polynomial.map_ne_zero (hQ_irr q₂ hq₂).ne_zero),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hα₁ hα₂
      exact lem_distinct_roots_disjoint (hQ_monic q₁ hq₁) (hQ_monic q₂ hq₂)
        (hQ_irr q₁ hq₁) (hQ_irr q₂ hq₂) hne α ⟨hα₁, hα₂⟩
    have hcard_bi := Finset.card_biUnion hdisj
    rw [← hroots_eq] at hcard_bi
    rw [hcard_bi, show ∑ Q ∈ Z_P, Q.degree = ∑ p ∈ Q_fac.attach, (toPlace p).degree from
      Finset.sum_image fun p₁ _ p₂ _ h ↦ htoPlace_inj h, ← Finset.sum_attach Q_fac]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    obtain ⟨_, hnodup, hcard⟩ := lem_distinct_roots_single (hQ_irr p.1 p.2)
    dsimp only [toPlace]
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard, Place.degree_adicOfIrreducible]
  set N_pl := Nat.card {Q : Place F E | Q.degree = 1}
  set plAt : F → ℕ := fun a ↦
    Nat.card {Q : Place F E // Q.degree = 1 ∧
      Q.restrict F (RatFunc F) = Place.adicOfIrreducible (irreducible_X_sub_C a)}
  set plInf : ℕ :=
    Nat.card {Q : Place F E // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = Place.infty F}
  set ptAt : F → ℕ := fun a ↦ Nat.card {b : F // MvPolynomial.eval ![a, b] f = 0}
  have hN_pl_eq : N_pl = plInf + ∑ a : F, plAt a := by
    have hfin_pl : ({Q : Place F E | Q.degree = 1}).Finite :=
      (Place.finite_setOf_degree_le hE_ff 1).subset fun _ hQ ↦ le_of_eq hQ
    let _ : Fintype {Q : Place F E | Q.degree = 1} := hfin_pl.fintype
    have hres_deg : ∀ Q : Place F E, Q.degree = 1 →
        (Q.restrict F (RatFunc F)).degree = 1 := fun Q hQ ↦ by
      have h1 := Place.degree_restrict_le F (RatFunc F) Q
      have h2 := Place.one_le_degree_of_isFunctionField (Q.restrict F (RatFunc F))
        (IsFunctionField.ratFunc F)
      omega
    let proj : {Q : Place F E | Q.degree = 1} → Option F := fun Q ↦
      (Place.ratFuncDegreeOneEquiv F).symm ⟨Q.1.restrict F (RatFunc F), hres_deg Q.1 Q.2⟩
    have hcard_fiber : ∀ o : Option F,
        (Finset.univ.filter fun Q : {Q : Place F E | Q.degree = 1} ↦ proj Q = o).card =
          o.elim plInf plAt := by
      intro o
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      cases o with
      | none =>
        refine Nat.card_congr
          { toFun := fun Q ↦ ⟨Q.1.1, Q.1.2, by
              have h := congrArg (fun x ↦ (Place.ratFuncDegreeOneEquiv F x).1) Q.2
              simpa [proj] using h⟩
            invFun := fun Q ↦ ⟨⟨Q.1, Q.2.1⟩, by simp [proj, Q.2.2]⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
      | some a =>
        refine Nat.card_congr
          { toFun := fun Q ↦ ⟨Q.1.1, Q.1.2, by
              have h := congrArg (fun x ↦ (Place.ratFuncDegreeOneEquiv F x).1) Q.2
              simpa [proj] using h⟩
            invFun := fun Q ↦ ⟨⟨Q.1, Q.2.1⟩, by simp [proj, Q.2.2]⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
    have hsum_opt : Fintype.card {Q : Place F E | Q.degree = 1} =
        ∑ o : Option F, o.elim plInf plAt := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj)
        (t := (Finset.univ : Finset (Option F))) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun o _ ↦ hcard_fiber o
    rw [show N_pl = Fintype.card {Q : Place F E | Q.degree = 1} from
      (Fintype.card_eq_nat_card).symm, hsum_opt, Fintype.sum_option]
    rfl
  have hN_pt_eq : MvPolynomial.affineHypersurfaceCard F f = ∑ a : F, ptAt a := by
    rw [MvPolynomial.affineHypersurfaceCard_eq_natCard]
    have hsum : Fintype.card {x : Fin 2 → F // MvPolynomial.eval x f = 0} =
        ∑ a : F, (Finset.univ.filter fun x : {x : Fin 2 → F // MvPolynomial.eval x f = 0} ↦
          x.1 0 = a).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun x : {x : Fin 2 → F // MvPolynomial.eval x f = 0} ↦ x.1 0)
        (t := (Finset.univ : Finset F)) (fun _ _ ↦ Finset.mem_univ _)]
    rw [← Fintype.card_eq_nat_card, hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1 1, by
          have hx_eq : ![a, x.1.1 1] = x.1.1 := _root_.funext fun i ↦ by
            fin_cases i
            · exact x.2.symm
            · rfl
          rw [hx_eq]; exact x.1.2⟩
        invFun := fun b ↦ ⟨⟨![a, b.1], b.2⟩, rfl⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (_root_.funext fun i ↦ by
          fin_cases i
          · exact x.2.symm
          · rfl))
        right_inv := fun _ ↦ Subtype.ext rfl }
  set Z₁ : Finset F := Finset.univ.filter fun a : F ↦ P.eval a = 0
  have hgood_eq : ∀ a : F, P.eval a ≠ 0 → plAt a = ptAt a := fun a ha ↦
    card_fiber_eq_at_good_kummer_point (by omega) hkF hy_gen hmin_eq ha
  have hpt_bad : ∀ a ∈ Z₁, ptAt a = 1 := fun a ha ↦ by
    have ha0 : P.eval a = 0 := (Finset.mem_filter.mp ha).2
    have hiff : ∀ b : F, MvPolynomial.eval ![a, b] f = 0 ↔ b = 0 := fun b ↦ by
      simp [f, ha0, pow_eq_zero_iff (by omega : k ≠ 0)]
    rw [show ptAt a = Nat.card {b : F // b = 0} from
      Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_unique]
  set r_inf : ℕ := Int.gcd k ((Place.infty F).ord u)
  set r_at : F → ℕ := fun a ↦ Int.gcd k ((Place.adicOfIrreducible (irreducible_X_sub_C a)).ord u)
  have hinf_bound : |(plInf : ℝ) - 1| ≤ (r_inf : ℝ) - 1 := by
    obtain ⟨hle, heq1⟩ := card_places_over_le_and_eq_one_of_gcd_eq_one (by omega) hkF
      hy_gen hy_pow hfinrank_E (Place.infty F) (Place.degree_infty F)
    have hr_pos : 1 ≤ r_inf := Nat.pos_of_dvd_of_pos
      (by exact_mod_cast Int.gcd_dvd_left (k : ℤ) ((Place.infty F).ord u)) (by omega)
    rcases eq_or_lt_of_le hr_pos with h1 | h2
    · have hpl1 : plInf = 1 := heq1 h1.symm
      rw [hpl1, ← h1]; simp
    · rw [abs_le]
      have hplR : (0 : ℝ) ≤ (plInf : ℝ) := Nat.cast_nonneg _
      have hleR : (plInf : ℝ) ≤ (r_inf : ℝ) := by exact_mod_cast hle
      have hr2R : (2 : ℝ) ≤ (r_inf : ℝ) := by exact_mod_cast h2
      constructor <;> linarith
  have hbad_bound : ∀ a ∈ Z₁, |(plAt a : ℝ) - 1| ≤ (r_at a : ℝ) - 1 := fun a _ ↦ by
    obtain ⟨hle, heq1⟩ := card_places_over_le_and_eq_one_of_gcd_eq_one (by omega) hkF
      hy_gen hy_pow hfinrank_E (Place.adicOfIrreducible (irreducible_X_sub_C a))
      (Place.degree_adicOfIrreducible_X_sub_C a)
    have hr_pos : 1 ≤ r_at a := Nat.pos_of_dvd_of_pos
      (by exact_mod_cast Int.gcd_dvd_left (k : ℤ) _) (by omega)
    rcases eq_or_lt_of_le hr_pos with h1 | h2
    · have hpl1 : plAt a = 1 := heq1 h1.symm
      rw [hpl1, ← h1]; simp
    · rw [abs_le]
      have hplR : (0 : ℝ) ≤ (plAt a : ℝ) := Nat.cast_nonneg _
      have hleR : (plAt a : ℝ) ≤ (r_at a : ℝ) := by exact_mod_cast hle
      have hr2R : (2 : ℝ) ≤ (r_at a : ℝ) := by exact_mod_cast h2
      constructor <;> linarith
  let embLin : F → Place F (RatFunc F) :=
    fun a ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hemb_inj : Function.Injective embLin := fun a₁ a₂ h ↦ by
    have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff
      (irreducible_X_sub_C a₁) (irreducible_X_sub_C a₂)).mp h
    have heq := eq_of_monic_of_associated (monic_X_sub_C a₁) (monic_X_sub_C a₂) hass
    have := congrArg (eval 0) heq
    simpa using this
  have hZ₁_sub : Z₁.image embLin ⊆ Z_P := by
    intro Q hQ
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hQ
    have ha0 : P.eval a = 0 := (mem_filter.mp ha).2
    have hdvd : X - C a ∣ P := Polynomial.dvd_iff_isRoot.mpr ha0
    obtain ⟨r, hr_mem, hr_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hP0 (irreducible_X_sub_C a) hdvd
    rw [mem_image]
    refine ⟨⟨r, Multiset.mem_toFinset.mpr hr_mem⟩, mem_attach _ _, ?_⟩
    exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff
      (hQ_irr r (Multiset.mem_toFinset.mpr hr_mem)) (irreducible_X_sub_C a)).mpr hr_ass.symm
  have hHW := abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hE_ff hE_ex
  have hq_eq : Nat.card F = q := Nat.card_eq_fintype_card
  rw [hq_eq] at hHW
  have hdiff_rew : (MvPolynomial.affineHypersurfaceCard F f : ℝ) - (q : ℝ) =
      ((N_pl : ℝ) - ((q : ℝ) + 1)) - ((plInf : ℝ) - 1) -
        ∑ a ∈ Z₁, ((plAt a : ℝ) - 1) := by
    rw [hN_pt_eq, hN_pl_eq]
    have hsum_pt : (∑ a : F, (ptAt a : ℝ)) - ∑ a : F, (plAt a : ℝ) =
        -∑ a ∈ Z₁, ((plAt a : ℝ) - 1) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_subset (Finset.subset_univ Z₁)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [hpt_bad a ha, Nat.cast_one]; ring
      · intro a _ ha_not
        have ha_ne : P.eval a ≠ 0 := by simpa [Z₁] using ha_not
        rw [hgood_eq a ha_ne, sub_self]
    push_cast
    linarith [hsum_pt]
  have htri : |(MvPolynomial.affineHypersurfaceCard F f : ℝ) - (q : ℝ)| ≤
      2 * (genus F E : ℝ) * Real.sqrt q + |(plInf : ℝ) - 1| +
        ∑ a ∈ Z₁, |(plAt a : ℝ) - 1| := by
    rw [hdiff_rew]
    have h1 := abs_sub ((N_pl : ℝ) - ((q : ℝ) + 1) - ((plInf : ℝ) - 1))
      (∑ a ∈ Z₁, ((plAt a : ℝ) - 1))
    have h2 := abs_sub ((N_pl : ℝ) - ((q : ℝ) + 1)) ((plInf : ℝ) - 1)
    have h3 := Finset.abs_sum_le_sum_abs (fun a : F ↦ (plAt a : ℝ) - 1) Z₁
    linarith [hHW]
  have hsum_discrepancy :
      (2 * (genus F E : ℤ)) + ((r_inf : ℤ) - 1) + ∑ a ∈ Z₁, ((r_at a : ℤ) - 1) ≤
        ((k : ℤ) - 1) * (({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℤ) - 1) := by
    have hg' : (2 * (genus F E : ℤ)) =
        -2 * ((k : ℤ) - 1) + ((k : ℤ) - (r_inf : ℤ)) +
          ∑ Q ∈ Z_P, ((k : ℤ) - Int.gcd k (Q.ord u)) * (Q.degree : ℤ) := by
      rw [Nat.cast_one, mul_one] at hg_formula
      linarith [hg_formula]
    have hdeg_split :
        ∑ Q ∈ Z_P, ((k : ℤ) - Int.gcd k (Q.ord u)) * (Q.degree : ℤ) +
          ∑ a ∈ Z₁, ((r_at a : ℤ) - 1) ≤
          ∑ Q ∈ Z_P, ((k : ℤ) - 1) * (Q.degree : ℤ) := by
      have hZ₁_sum : ∑ a ∈ Z₁, ((r_at a : ℤ) - 1) =
          ∑ Q ∈ Z₁.image embLin, ((Int.gcd k (Q.ord u) : ℤ) - 1) := by
        rw [Finset.sum_image fun a₁ _ a₂ _ h ↦ hemb_inj h]
      rw [hZ₁_sum, ← Finset.sum_sdiff hZ₁_sub (f := fun Q ↦
        ((k : ℤ) - Int.gcd k (Q.ord u)) * (Q.degree : ℤ))]
      have hpart1 :
          ∑ Q ∈ Z_P \ Z₁.image embLin, ((k : ℤ) - Int.gcd k (Q.ord u)) * (Q.degree : ℤ) ≤
            ∑ Q ∈ Z_P \ Z₁.image embLin, ((k : ℤ) - 1) * (Q.degree : ℤ) := by
        refine Finset.sum_le_sum fun Q _ ↦ ?_
        have hQ_pos : 0 ≤ (Q.degree : ℤ) := Nat.cast_nonneg _
        have hrQ_pos : (1 : ℤ) ≤ Int.gcd k (Q.ord u) := by
          exact_mod_cast Nat.pos_of_dvd_of_pos
            (by exact_mod_cast Int.gcd_dvd_left (k : ℤ) (Q.ord u)) (by omega)
        exact mul_le_mul_of_nonneg_right (by omega) hQ_pos
      have hpart2 :
          ∑ Q ∈ Z₁.image embLin, ((k : ℤ) - Int.gcd k (Q.ord u)) * (Q.degree : ℤ) +
            ∑ Q ∈ Z₁.image embLin, ((Int.gcd k (Q.ord u) : ℤ) - 1) =
            ∑ Q ∈ Z₁.image embLin, ((k : ℤ) - 1) * (Q.degree : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        obtain ⟨a, _, rfl⟩ := mem_image.mp hQ
        rw [Place.degree_adicOfIrreducible_X_sub_C a, Nat.cast_one]
        ring
      rw [← Finset.sum_sdiff hZ₁_sub (f := fun Q ↦ ((k : ℤ) - 1) * (Q.degree : ℤ))]
      linarith [hpart1, hpart2]
    have hsum_deg : ∑ Q ∈ Z_P, ((k : ℤ) - 1) * (Q.degree : ℤ) =
        ((k : ℤ) - 1) * ({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℤ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, ← hℓ_eq_sum_deg]
    linarith [hg', hdeg_split, hsum_deg]
  have hsum_real :
      2 * (genus F E : ℝ) + ((r_inf : ℝ) - 1) + ∑ a ∈ Z₁, ((r_at a : ℝ) - 1) ≤
        ((k : ℝ) - 1) *
          (({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℝ) - 1) := by
    have h := Int.cast_mono (R := ℝ) hsum_discrepancy
    push_cast at h
    exact h
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos (α := F))
  have hdiscr_nonneg : 0 ≤ (r_inf : ℝ) - 1 + ∑ a ∈ Z₁, ((r_at a : ℝ) - 1) := by
    have hrinf_ge : (1 : ℝ) ≤ (r_inf : ℝ) := by
      exact_mod_cast Nat.pos_of_dvd_of_pos
        (by exact_mod_cast Int.gcd_dvd_left (k : ℤ) _) (by omega)
    have hrat_ge : ∀ a ∈ Z₁, (0 : ℝ) ≤ (r_at a : ℝ) - 1 := fun a _ ↦ by
      have : (1 : ℝ) ≤ (r_at a : ℝ) := by
        exact_mod_cast Nat.pos_of_dvd_of_pos
          (by exact_mod_cast Int.gcd_dvd_left (k : ℤ) _) (by omega)
      linarith
    exact add_nonneg (by linarith) (Finset.sum_nonneg hrat_ge)
  calc |(MvPolynomial.affineHypersurfaceCard F f : ℝ) - (q : ℝ)|
      ≤ 2 * (genus F E : ℝ) * Real.sqrt q + ((r_inf : ℝ) - 1) +
          ∑ a ∈ Z₁, ((r_at a : ℝ) - 1) := by
        linarith [htri, hinf_bound, Finset.sum_le_sum hbad_bound]
    _ ≤ 2 * (genus F E : ℝ) * Real.sqrt q +
          (((r_inf : ℝ) - 1) + ∑ a ∈ Z₁, ((r_at a : ℝ) - 1)) * Real.sqrt q := by
        have := le_mul_of_one_le_right hdiscr_nonneg h1_le_sqrt
        linarith
    _ = (2 * (genus F E : ℝ) + ((r_inf : ℝ) - 1) + ∑ a ∈ Z₁, ((r_at a : ℝ) - 1)) *
          Real.sqrt q := by ring
    _ ≤ ((k : ℝ) - 1) *
          (({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℝ) - 1) *
          Real.sqrt q := by
        exact mul_le_mul_of_nonneg_right hsum_real (Real.sqrt_nonneg q)

private lemma thm_number_of_zeros_ncard {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    (P : F[X]) (habs : (kummerBivariate k P).IsAbsolutelyIrreducible) :
    |(MvPolynomial.affineHypersurfaceCard F (kummerBivariate k P) : ℝ) - (Fintype.card F : ℝ)| ≤
      ((k : ℝ) - 1) *
        (({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℝ) - 1) *
        Real.sqrt (Fintype.card F) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hcard :
          MvPolynomial.affineHypersurfaceCard F (kummerBivariate 1 P) = Fintype.card F := by
        let e1 : {v : Fin 2 → F // MvPolynomial.eval v (kummerBivariate 1 P) = 0} ≃ F :=
          { toFun := fun v ↦ v.1 0
            invFun := fun a ↦ ⟨![a, P.eval a], by simp⟩
            left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by
              fin_cases i
              · rfl
              · have hv : v.1 1 - P.eval (v.1 0) = 0 := by simpa using v.2
                exact (sub_eq_zero.mp hv).symm)
            right_inv := fun _ ↦ rfl }
        rw [MvPolynomial.affineHypersurfaceCard_eq_natCard, Nat.card_congr e1,
          Nat.card_eq_fintype_card]
      simp [hcard]
    · by_cases hkF : (k : F) = 0
      · set p := ringChar F
        have hp_ne : p ≠ 0 := by
          intro h0
          have _ : CharP F 0 := h0 ▸ ringChar.charP F
          have _ : CharZero F := CharP.charP_to_charZero F
          exact absurd (Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective)
            (not_infinite_iff_finite.mpr inferInstance)
        have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
        have _ : CharP F p := ringChar.charP F
        have hdvd : p ∣ k := (CharP.cast_eq_zero_iff F p k).mp hkF
        obtain ⟨m, rfl⟩ := hdvd
        have hm1 : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          subst hm0; simp at hk2
        have hm_lt : m < p * m := lt_mul_of_one_lt_left hm1 hp_prime.one_lt
        have habs_m := isAbsolutelyIrreducible_kummerBivariate_of_mul hp_prime.two_le hm1 habs
        have hcard_eq := card_kummerBivariate_mul_prime (m := m) hp_prime P
        have hih := ih m hm_lt hm1 habs_m
        have hℓ1 : (1 : ℝ) ≤ {α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard := by
          exact_mod_cast one_le_ncard_aeval_of_kummer_absIrred hk2 habs
        have hm_le : (m : ℝ) ≤ (p * m : ℝ) := by exact_mod_cast hm_lt.le
        have hstep : ((m : ℝ) - 1) *
            (({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℝ) - 1) *
            Real.sqrt (Fintype.card F) ≤
            ((p * m : ℝ) - 1) *
            (({α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard : ℝ) - 1) *
            Real.sqrt (Fintype.card F) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (Real.sqrt_nonneg _)
        rw [hcard_eq]
        push_cast
        exact hih.trans hstep
      · exact thm_number_of_zeros_of_cast_ne_zero hk2 hkF habs

/-! ### 2. Theorem 2 (`thm:number of zeros`) and Corollary 1 (`cor:number of zeros`) -/

/-- **Theorem 2 (`thm:number of zeros`, Schmidt's Kummer curve bound)**: for any finite field $F$,
any positive integer $k \ge 1$, and any polynomial $P \in F[x]$ having $\ell$ distinct zeros in
$\overline{F}$ (`encard = (ℓ : ℕ∞)`, ruling out $P = 0$) such that $R(x, y) = y^k - P(x)$ is
absolutely irreducible,
$$\Big| |\mathcal{V}_q(R)| - q \Big| \le (k - 1)(\ell - 1)\sqrt{q}.$$ -/
theorem thm_number_of_zeros {F : Type*} [Field F] [Fintype F] {k ℓ : ℕ} (hk : 1 ≤ k)
    (P : F[X]) (hroots : {α : AlgebraicClosure F | Polynomial.aeval α P = 0}.encard = ℓ)
    (habs : (kummerBivariate k P).IsAbsolutelyIrreducible) :
    |(MvPolynomial.affineHypersurfaceCard F (kummerBivariate k P) : ℝ) - (Fintype.card F : ℝ)| ≤
      ((k : ℝ) - 1) * ((ℓ : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have hncard : {α : AlgebraicClosure F | Polynomial.aeval α P = 0}.ncard = ℓ := by
    rw [Set.ncard_def, hroots, ENat.toNat_natCast]
  rw [← hncard]
  exact thm_number_of_zeros_ncard hk P habs

/-- Variety-cardinality phrasing of Theorem 2 matching `|\mathcal{V}_q(R)|` directly. -/
theorem thm_number_of_zeros_variety {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k ℓ : ℕ} (hk : 1 ≤ k) (P : F[X])
    (hroots : {α : AlgebraicClosure F | Polynomial.aeval α P = 0}.encard = ℓ)
    (habs : (kummerBivariate k P).IsAbsolutelyIrreducible) :
    |((affineVarietyFinset ({kummerBivariate k P} : Finset (MvPolynomial (Fin 2) F))).card : ℝ) -
        (Fintype.card F : ℝ)| ≤
      ((k : ℝ) - 1) * ((ℓ : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  rw [card_affineVarietyFinset_singleton]
  exact thm_number_of_zeros hk P hroots habs

/-- **Corollary 1 (`cor:number of zeros`)**: For any finite field $F$, any nonempty finite family
of pairwise distinct monic irreducible polynomials $\{P_i\}_{i \in s} \subseteq F[x]$, and any
$\gamma \in F^\times$, letting $d = \sum_{i \in s} \deg(P_i)$ and
$Q(x, y) = y^2 - \gamma \prod_{i \in s} P_i(x)$,
$$\Big| |\mathcal{V}_q(Q)| - q \Big| \le (d - 1)\sqrt{q}.$$ -/
theorem cor_number_of_zeros {F ι : Type*} [Field F] [Fintype F]
    {s : Finset ι} (hs : s.Nonempty) {P : ι → F[X]}
    (hmon : ∀ i ∈ s, (P i).Monic) (hirr : ∀ i ∈ s, Irreducible (P i))
    (hinj : Set.InjOn P s) {γ : F} (hγ : γ ≠ 0) :
    |(MvPolynomial.affineHypersurfaceCard F
        (kummerBivariate 2 (C γ * ∏ i ∈ s, P i)) : ℝ) - (Fintype.card F : ℝ)| ≤
      (((∑ i ∈ s, (P i).natDegree : ℕ) : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set f := C γ * ∏ i ∈ s, P i
  have hf0 : f ≠ 0 := mul_ne_zero (C_ne_zero.mpr hγ)
    (Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hirr i hi).ne_zero)
  have hf_map : f.map (algebraMap F (AlgebraicClosure F)) ≠ 0 := Polynomial.map_ne_zero hf0
  have hfin : {α : AlgebraicClosure F | Polynomial.aeval α f = 0}.Finite := by
    refine ((f.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.finite_toSet).subset
      fun α hα ↦ ?_
    simpa [Polynomial.mem_roots hf_map, Polynomial.IsRoot.def, Polynomial.aeval_def,
      Polynomial.eval_map] using hα
  have hncard : {α : AlgebraicClosure F | Polynomial.aeval α f = 0}.ncard =
      ∑ i ∈ s, (P i).natDegree := by
    rw [ncard_aeval_eq_zero_eq_card_roots hf0]
    exact lem_distinct_roots_prod_card hmon hirr hinj hγ
  have hencard : {α : AlgebraicClosure F | Polynomial.aeval α f = 0}.encard =
      ((∑ i ∈ s, (P i).natDegree : ℕ) : ℕ∞) := by
    rw [← hfin.cast_ncard_eq, hncard]
  have habs := thm_absolute_irreducibility hs hmon hirr hinj hγ
  have hbound := thm_number_of_zeros (by decide : 1 ≤ 2) f hencard habs
  have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h2, one_mul] at hbound
  exact hbound

/-- Variety-cardinality phrasing of Corollary 1 matching `|\mathcal{V}_q(Q)|` directly. -/
theorem cor_number_of_zeros_variety {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s : Finset ι} (hs : s.Nonempty) {P : ι → F[X]}
    (hmon : ∀ i ∈ s, (P i).Monic) (hirr : ∀ i ∈ s, Irreducible (P i))
    (hinj : Set.InjOn P s) {γ : F} (hγ : γ ≠ 0) :
    |((affineVarietyFinset
          ({kummerBivariate 2 (C γ * ∏ i ∈ s, P i)} : Finset (MvPolynomial (Fin 2) F))).card : ℝ) -
        (Fintype.card F : ℝ)| ≤
      (((∑ i ∈ s, (P i).natDegree : ℕ) : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  rw [card_affineVarietyFinset_singleton]
  exact cor_number_of_zeros hs hmon hirr hinj hγ

end Papers.arxiv_2408_09287
