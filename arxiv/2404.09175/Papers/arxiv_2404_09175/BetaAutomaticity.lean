module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2404_09175.AlgebraicExpansion
public import Papers.arxiv_2404_09175.BetaExpansion

import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Automaticity of $\beta$-Expansions of Formal Laurent Series

Formalization of the automaticity characterizations for $\beta$-expansions of formal Laurent series
from Section 4 of Chunlin Wang, *Expansions in completions of global function fields*
(`arXiv:2404.09175v1`), together with the answers to Questions 1, 2, and 3 of Hbaib–Mkaouar and
Scheicher–Sirvent.

## Main declarations

* `Papers.«arxiv-2404.09175».PowerSeries.isAlgebraic_of_isAutomatic_betaDigitPoly_one`:
  if `d_β(1)` is `p`-automatic for `β ∈ Fq((1/z))` of positive degree, then `β` is algebraic over
  `Fq(1/z)` (Hbaib–Mkaouar, *Int. J. Number Theory* 2 (2006), Théorème 5.4).
* `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_tfae`: equivalence of (i) `β` is algebraic,
  (ii) `d_β(1)` is `p`-automatic, and (iii) for every `x ∈ Fq[[1/z]]`, `d_β(x)` is `p`-automatic
  if and only if `x` is algebraic.
* `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_question1_part1`,
  `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_question2`,
  `Papers.«arxiv-2404.09175».PowerSeries.IsPisotSeries`,
  `Papers.«arxiv-2404.09175».PowerSeries.IsSalemSeries`,
  `Papers.«arxiv-2404.09175».PowerSeries.not_isPisotSeries_and_isSalemSeries`,
  `Papers.«arxiv-2404.09175».PowerSeries.isPisotSeries_single_neg_one_F2`,
  `Papers.«arxiv-2404.09175».PowerSeries.exists_isSalemSeries_F2`, and
  `Papers.«arxiv-2404.09175».PowerSeries.betaExpansion_question3_counterexample`.

## Source correspondence

* `arXiv:2404.09175v1`, Section 4 (`\label{beta expansions}`, Theorem 4.1, and Questions 1–3 on
  `main.tex:398-423`): `PowerSeries.isAlgebraic_of_isAutomatic_betaDigitPoly_one`,
  `PowerSeries.betaExpansion_tfae`, `PowerSeries.betaExpansion_question1_part1`,
  `PowerSeries.betaExpansion_question2`, `PowerSeries.IsPisotSeries`, `PowerSeries.IsSalemSeries`,
  `PowerSeries.not_isPisotSeries_and_isSalemSeries`, `PowerSeries.isPisotSeries_single_neg_one_F2`,
  `PowerSeries.exists_isSalemSeries_F2`, and `PowerSeries.betaExpansion_question3_counterexample`.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc IntermediateField
open TauCeti

namespace Papers.arxiv_2404_09175

section Helpers
private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma order_inv_laurent {Fq : Type*} [Field Fq] {β : LaurentSeries Fq} (hβ : β ≠ 0) :
    β⁻¹.order = -β.order := by
  have h1 := HahnSeries.order_mul hβ (inv_ne_zero hβ)
  rw [mul_inv_cancel₀ hβ, HahnSeries.order_one] at h1; omega

private lemma eq_zero_of_forall_mem_filtration_beta {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0
  obtain ⟨N, hN⟩ := exists_nat_gt (P.completionPlace.ord z / P.completionPlace.ord π)
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have := (Int.ediv_lt_iff_lt_mul hπ).mp hN; linarith

private lemma coeff_coe_powerSeries_of_neg_aut {Fq : Type*} [Field Fq]
    (f : _root_.PowerSeries Fq) {k : ℤ} (hk : k < 0) : (f : LaurentSeries Fq).coeff k = 0 := by
  rcases k with n | n
  · exact absurd (Int.natCast_nonneg n) (not_le.mpr hk)
  · rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range (by rintro ⟨m, hm⟩; exact absurd hm (by simp))

private lemma order_coe_powerSeries_nonneg {Fq : Type*} [Field Fq]
    (y : _root_.PowerSeries Fq) (hy : (y : LaurentSeries Fq) ≠ 0) :
    0 ≤ (y : LaurentSeries Fq).order := by
  by_contra! hlt
  exact HahnSeries.coeff_order_eq_zero.not.mpr hy (coeff_coe_powerSeries_of_neg_aut y hlt)

private lemma one_le_order_coe_powerSeries_of_coeff_zero {Fq : Type*} [Field Fq]
    {y : _root_.PowerSeries Fq} (hy0 : _root_.PowerSeries.coeff 0 y = 0)
    (hy : (y : LaurentSeries Fq) ≠ 0) : 1 ≤ (y : LaurentSeries Fq).order := by
  have h0 : 0 ≤ (y : LaurentSeries Fq).order := order_coe_powerSeries_nonneg y hy
  by_contra! hlt
  have hord0 : (y : LaurentSeries Fq).order = 0 := by omega
  have hc := HahnSeries.coeff_order_eq_zero.not.mpr hy
  rw [hord0, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, PowerSeries.coeff_coe] at hc; simp [hy0] at hc
end Helpers

section BridgeAndHbaibMkaouar
namespace PowerSeries
private noncomputable abbrev laurentPlace (Fq : Type*) [Field Fq] :
    TauCeti.Place Fq (RatFunc Fq) :=
  TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X : Irreducible (Polynomial.X : Fq[X]))

private noncomputable def laurentUniformizer (Fq : Type*) [Field Fq] :
    (laurentPlace Fq).Completion :=
  (laurentPlace Fq).completionEmbedding (algebraMap Fq[X] (RatFunc Fq) Polynomial.X)

private lemma ord_laurentUniformizer_eq_one (Fq : Type*) [Field Fq] :
    (laurentPlace Fq).completionPlace.ord (laurentUniformizer Fq) = 1 := by
  dsimp only [laurentUniformizer]; rw [Place.ord_completionEmbedding]
  exact (TauCeti.Place.isUniformizer_iff_ord_eq_one (laurentPlace Fq)).mp
    (TauCeti.Place.isUniformizer_adicOfIrreducible Polynomial.irreducible_X)

private lemma ord_laurentUniformizer_pos (Fq : Type*) [Field Fq] :
    0 < (laurentPlace Fq).completionPlace.ord (laurentUniformizer Fq) := by
  rw [ord_laurentUniformizer_eq_one]; exact zero_lt_one

private noncomputable def laurentEquivCompletion (Fq : Type*) [Field Fq] :
    LaurentSeries Fq ≃+* (laurentPlace Fq).Completion :=
  let P := laurentPlace Fq
  let ht := ord_laurentUniformizer_pos Fq
  let φ := Place.laurentPiEmbedding P ht
  have hF : IsFunctionField Fq (RatFunc Fq) :=
    (TauCeti.isFunctionField_iff_functionField).mpr inferInstance
  have hfin : Module.finrank (Place.laurentSubfield P ht) P.Completion = 1 := by
    rw [Place.finrank_laurentSubfield P hF ht, ord_laurentUniformizer_eq_one]
    simp [P, laurentPlace]
  let S_sub : Submodule (Place.laurentSubfield P ht) P.Completion :=
    { carrier := (Place.laurentSubfield P ht : Set P.Completion)
      add_mem' := fun ha hb ↦ (Place.laurentSubfield P ht).add_mem ha hb
      zero_mem' := (Place.laurentSubfield P ht).zero_mem
      smul_mem' := fun c _ hx ↦ (Place.laurentSubfield P ht).mul_mem c.2 hx }
  let e_self : (Place.laurentSubfield P ht) ≃ₗ[Place.laurentSubfield P ht] S_sub :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have htop : S_sub = ⊤ :=
    @Submodule.eq_top_of_finrank_eq (Place.laurentSubfield P ht) P.Completion _ _ _
      (Module.finite_of_finrank_eq_succ hfin) S_sub
      (e_self.finrank_eq.symm.trans ((Module.finrank_self _).trans hfin.symm))
  RingEquiv.ofBijective φ ⟨φ.injective, fun z ↦ by
    have hz : z ∈ S_sub := by rw [htop]; trivial
    exact (Place.mem_laurentSubfield_iff P ht).mp hz⟩

private lemma laurentEquivCompletion_apply {Fq : Type*} [Field Fq]
    (f : LaurentSeries Fq) :
    laurentEquivCompletion Fq f =
      Place.laurentPiEmbedding (laurentPlace Fq) (ord_laurentUniformizer_pos Fq) f := rfl

private lemma ord_laurentEquivCompletion {Fq : Type*} [Field Fq]
    (f : LaurentSeries Fq) :
    (laurentPlace Fq).completionPlace.ord (laurentEquivCompletion Fq f) = f.order := by
  rw [laurentEquivCompletion_apply, Place.ord_laurentPiEmbedding,
    ord_laurentUniformizer_eq_one, mul_one]

private lemma laurentEquivCompletion_algebraMap_ratFunc {Fq : Type*} [Field Fq]
    (r : RatFunc Fq) :
    laurentEquivCompletion Fq (algebraMap (RatFunc Fq) (LaurentSeries Fq) r) =
      (laurentPlace Fq).completionEmbedding r := by
  let P := laurentPlace Fq
  let ψ₁ : RatFunc Fq →+* P.Completion :=
    (laurentEquivCompletion Fq).toRingHom.comp (algebraMap (RatFunc Fq) (LaurentSeries Fq))
  suffices h : ψ₁ = P.completionEmbedding.toRingHom from DFunLike.congr_fun h r
  refine IsFractionRing.ringHom_ext (A := Fq[X]) fun q ↦ ?_
  have h1 : algebraMap (RatFunc Fq) (LaurentSeries Fq) (algebraMap Fq[X] (RatFunc Fq) q) =
      (q : _root_.PowerSeries Fq) := by
    rw [← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) (LaurentSeries Fq)]; rfl
  simp only [RingHom.coe_comp, Function.comp_apply, ψ₁, h1]
  change Place.laurentPiEmbedding P (ord_laurentUniformizer_pos Fq) (q : _root_.PowerSeries Fq) =
    P.completionEmbedding (algebraMap Fq[X] (RatFunc Fq) q)
  rw [Place.laurentPiEmbedding_coe_powerSeries, Place.powerSeriesPiEmbedding_coe_polynomial,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    show algebraMap Fq[X] (RatFunc Fq) q = Polynomial.aeval RatFunc.X q from by
      conv_lhs => rw [← Polynomial.aeval_X_left_apply q]
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_pow, P.completionEmbedding.commutes]; rfl

private lemma isAlgebraicOver_laurentEquivCompletion_iff {Fq : Type*} [Field Fq]
    (f : LaurentSeries Fq) :
    Place.IsAlgebraicOver (laurentPlace Fq) (laurentEquivCompletion Fq f) ↔
      IsAlgebraic (RatFunc Fq) f := by
  let P := laurentPlace Fq
  let e := laurentEquivCompletion Fq
  rw [Place.isAlgebraicOver_iff]
  let φ_rat : RatFunc Fq →+* P.completionEmbedding.fieldRange :=
    { toFun := fun r ↦ ⟨P.completionEmbedding r, ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  have hbij : Function.Bijective φ_rat :=
    ⟨fun a b h ↦ P.completionEmbedding.injective (congrArg Subtype.val h),
      fun ⟨_, r, rfl⟩ ↦ ⟨r, rfl⟩⟩
  let e_rat : P.completionEmbedding.fieldRange ≃+* RatFunc Fq :=
    (RingEquiv.ofBijective φ_rat hbij).symm
  constructor
  · rintro ⟨Q, hQ_ne, hQ_eval⟩
    refine ⟨Q.map e_rat.toRingHom, ?_, ?_⟩
    · intro h0; apply hQ_ne; refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      have hn := congrArg (fun p : (RatFunc Fq)[X] ↦ p.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, map_eq_zero] at hn
      exact hn
    · apply e.injective
      rw [map_zero, ← hQ_eval, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      change e.toRingHom (Polynomial.eval₂ ((algebraMap (RatFunc Fq) (LaurentSeries Fq)).comp
        e_rat.toRingHom) f Q) =
        Polynomial.eval₂ (algebraMap P.completionEmbedding.fieldRange P.Completion)
          (e.toRingHom f) Q
      rw [Polynomial.hom_eval₂]
      congr 1; ext c
      change e (algebraMap (RatFunc Fq) (LaurentSeries Fq) (e_rat c)) = c.1
      rw [laurentEquivCompletion_algebraMap_ratFunc]
      exact congrArg Subtype.val ((RingEquiv.ofBijective φ_rat hbij).apply_symm_apply c)
  · rintro ⟨Q, hQ_ne, hQ_eval⟩
    refine ⟨Q.map φ_rat, ?_, ?_⟩
    · intro h0; apply hQ_ne; ext n
      have hn := congrArg (fun p : (P.completionEmbedding.fieldRange)[X] ↦ p.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      exact P.completionEmbedding.injective ((congrArg Subtype.val hn).trans (map_zero _).symm)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap P.completionEmbedding.fieldRange P.Completion).comp φ_rat =
          e.toRingHom.comp (algebraMap (RatFunc Fq) (LaurentSeries Fq)) := by
        ext r; exact (laurentEquivCompletion_algebraMap_ratFunc r).symm
      rw [hcomp]
      change Polynomial.eval₂ (e.toRingHom.comp (algebraMap (RatFunc Fq) (LaurentSeries Fq)))
        (e.toRingHom f) Q = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hQ_eval, map_zero]

private lemma isAlgebraic_of_isRational_laurent {Fq : Type*} [Field Fq] {f : LaurentSeries Fq}
    (hf : LaurentSeries.IsRational f) : IsAlgebraic (RatFunc Fq) f := by
  obtain ⟨q, hq⟩ := (LaurentSeries.isRational_iff).mp hf
  rw [← hq]; exact isAlgebraic_algebraMap q

private lemma beta_isAutomatic_iff_isAlgebraic_of_isAlgebraic {Fq : Type*} [Field Fq] [Finite Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] {β : LaurentSeries Fq}
    (hβ_ne : β ≠ 0) (hβ_ord : β.order < 0) (hβ_alg : IsAlgebraic (RatFunc Fq) β)
    (x : _root_.PowerSeries Fq) :
    TauCeti.IsAutomatic p (betaDigitPoly β x) ↔
      IsAlgebraic (RatFunc Fq) (x : LaurentSeries Fq) := by
  let P := laurentPlace Fq
  let e := laurentEquivCompletion Fq
  have hF : IsFunctionField Fq (RatFunc Fq) :=
    (TauCeti.isFunctionField_iff_functionField).mpr inferInstance
  let d : ℕ := (-β.order).toNat
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hd_eq : (d : ℤ) = -β.order := by dsimp [d]; omega
  let shiftT : LaurentSeries Fq := HahnSeries.single ((d - 1 : ℕ) : ℤ) 1
  have hshiftT_ne : shiftT ≠ 0 := by simp [shiftT]
  let π : P.Completion := e β⁻¹
  have hβinv_ne : β⁻¹ ≠ 0 := inv_ne_zero hβ_ne
  have hπ_ord : P.completionPlace.ord π = (d : ℤ) := by
    rw [ord_laurentEquivCompletion, order_inv_laurent hβ_ne, hd_eq]
  have hπ_pos : 0 < P.completionPlace.ord π := by rw [hπ_ord]; omega
  let rep : Fq[X] → P.Completion := fun r ↦ e (evalZToLaurent r * shiftT)
  let Γ : Set P.Completion := { rep r | (r : Fq[X]) (_ : r.natDegree < d) }
  have hrep_coeff : ∀ (r : Fq[X]) (n : ℤ),
      (evalZToLaurent r * shiftT).coeff n =
        if n ≤ (d - 1 : ℕ) then r.coeff (((d - 1 : ℕ) : ℤ) - n).toNat else 0 := by
    intro r n
    dsimp only [shiftT]
    rw [mul_comm, HahnSeries.coeff_single_mul, one_mul, coeff_evalZToLaurent]
    split_ifs with h1 h2
    · congr 1; omega
    · omega
    · omega
    · rfl
  have hrep_int : ∀ r : Fq[X], r.natDegree < d → rep r ∈ P.completionPlace.integers := by
    intro r hr
    rw [P.completionPlace.mem_integers_iff_ord_nonneg, ord_laurentEquivCompletion]
    rcases eq_or_ne (evalZToLaurent r * shiftT) 0 with h0 | hne
    · simp [h0]
    · by_contra! hlt
      have hc := HahnSeries.coeff_order_eq_zero.not.mpr hne
      rw [hrep_coeff] at hc
      split_ifs at hc with hcond
      · exact hc (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      · exact hc rfl
  have hΓ_crs : Place.IsCompleteResidueSystem P Γ π := by
    rw [Place.isCompleteResidueSystem_def]
    refine ⟨fun _ ⟨r, hr, hrx⟩ ↦ hrx ▸ hrep_int r hr, fun y hy ↦ ?_⟩
    let y₀ : LaurentSeries Fq := e.symm y
    have hy₀_ord : 0 ≤ y₀.order := by
      have h1 := P.completionPlace.mem_integers_iff_ord_nonneg.mp hy
      rwa [show y = e y₀ from (e.apply_symm_apply y).symm, ord_laurentEquivCompletion] at h1
    let r₀ : Fq[X] := ∑ j ∈ Finset.range d, Polynomial.monomial (d - 1 - j) (y₀.coeff (j : ℤ))
    have hr₀_deg : r₀.natDegree < d := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hd_pos, fun j hj ↦ ?_⟩
      have hj_lt := Finset.mem_range.mp hj
      exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) (by omega)
    have hr₀_coeff : ∀ j < d, r₀.coeff (d - 1 - j) = y₀.coeff (j : ℤ) := by
      intro j hj
      dsimp only [r₀]
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_eq_single j (fun b hb hbj ↦ ite_eq_right (by
        have := Finset.mem_range.mp hb; omega))
        (fun hm ↦ (hm (Finset.mem_range.mpr hj)).elim), ite_eq_left rfl]
    have hdiff_coeff : ∀ j < d, (y₀ - evalZToLaurent r₀ * shiftT).coeff (j : ℤ) = 0 := by
      intro j hj
      rw [HahnSeries.coeff_sub, hrep_coeff, ite_eq_left (by omega),
        show (((d - 1 : ℕ) : ℤ) - (j : ℤ)).toNat = d - 1 - j by omega, hr₀_coeff j hj, sub_self]
    have hdiff_neg : ∀ k < (0 : ℤ), (y₀ - evalZToLaurent r₀ * shiftT).coeff k = 0 := by
      intro k hk
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk hy₀_ord),
        hrep_coeff, ite_eq_left (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    let u₀ : LaurentSeries Fq := β * (y₀ - evalZToLaurent r₀ * shiftT)
    have hu_int : e u₀ ∈ P.completionPlace.integers := by
      rw [P.completionPlace.mem_integers_iff_ord_nonneg, ord_laurentEquivCompletion]
      rcases eq_or_ne u₀ 0 with h0 | hne
      · simp [h0]
      · have hd_ne : y₀ - evalZToLaurent r₀ * shiftT ≠ 0 := fun h0 ↦ hne (by simp [u₀, h0])
        have hd_ord : (d : ℤ) ≤ (y₀ - evalZToLaurent r₀ * shiftT).order := by
          by_contra! hlt
          have hc := HahnSeries.coeff_order_eq_zero.not.mpr hd_ne
          have hord0 : 0 ≤ (y₀ - evalZToLaurent r₀ * shiftT).order := by
            by_contra! hneg; exact hc (hdiff_neg _ hneg)
          have hord_nat : (y₀ - evalZToLaurent r₀ * shiftT).order.toNat < d := by omega
          have hcast : (((y₀ - evalZToLaurent r₀ * shiftT).order.toNat : ℕ) : ℤ) =
              (y₀ - evalZToLaurent r₀ * shiftT).order := by omega
          have hc0 := hdiff_coeff (y₀ - evalZToLaurent r₀ * shiftT).order.toNat hord_nat
          rw [hcast] at hc0; exact hc hc0
        dsimp only [u₀]; rw [HahnSeries.order_mul hβ_ne hd_ne]; omega
    have heq_y : y - rep r₀ = π * e u₀ := by
      have h1 : y₀ - evalZToLaurent r₀ * shiftT = β⁻¹ * u₀ := by
        dsimp only [u₀]; rw [← mul_assoc, inv_mul_cancel₀ hβ_ne, one_mul]
      calc y - rep r₀ = e (y₀ - evalZToLaurent r₀ * shiftT) := by
            rw [map_sub]; exact congrArg (· - rep r₀) (e.apply_symm_apply y).symm
        _ = π * e u₀ := by rw [h1, map_mul]
    refine ⟨rep r₀, ⟨⟨r₀, hr₀_deg, rfl⟩, e u₀, hu_int, heq_y⟩, ?_⟩
    rintro _ ⟨⟨r₁, hr₁, rfl⟩, u₁, hu₁, heq₁⟩
    have hsub : rep r₀ - rep r₁ = π * (u₁ - e u₀) := by
      calc rep r₀ - rep r₁ = (y - rep r₁) - (y - rep r₀) := by ring
        _ = π * u₁ - π * e u₀ := by rw [heq₁, heq_y]
        _ = π * (u₁ - e u₀) := by ring
    have hsub_zero : r₀ = r₁ := by
      apply evalZToLaurent_injective; apply mul_right_cancel₀ hshiftT_ne
      rw [← sub_eq_zero, ← sub_mul]; apply e.injective
      have he_sub : e ((evalZToLaurent r₀ - evalZToLaurent r₁) * shiftT) = rep r₀ - rep r₁ := by
        rw [sub_mul, map_sub e]
      rw [map_zero, he_sub, hsub]
      rcases eq_or_ne (u₁ - e u₀) 0 with h0 | hne
      · simp [h0]
      · exfalso
        have hu_ord : 0 ≤ P.completionPlace.ord (u₁ - e u₀) :=
          P.completionPlace.mem_integers_iff_ord_nonneg.mp (sub_mem hu₁ hu_int)
        have hπ_ne : π ≠ 0 := fun h ↦ by simp [h] at hπ_pos
        have hord_lhs : P.completionPlace.ord (rep r₀ - rep r₁) < (d : ℤ) := by
          rw [← map_sub e, ← sub_mul, ord_laurentEquivCompletion]
          have hne' : evalZToLaurent (r₀ - r₁) * shiftT ≠ 0 := fun h0 ↦
            hne ((mul_eq_zero.mp (by
              rw [← hsub, ← he_sub, ← map_sub, h0, map_zero])).resolve_left hπ_ne)
          by_contra! hge
          have hr_eq : r₀ = r₁ := by
            ext j
            by_cases hj : j < d
            · have hc := HahnSeries.coeff_eq_zero_of_lt_order
                (lt_of_lt_of_le (show ((d - 1 - j : ℕ) : ℤ) < (d : ℤ) by omega) hge)
              rw [← map_sub, hrep_coeff, ite_eq_left (by omega),
                show (((d - 1 : ℕ) : ℤ) - ((d - 1 - j : ℕ) : ℤ)).toNat = j by omega] at hc
              exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using hc)
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact hne' (by simp [hr_eq])
        rw [hsub, P.completionPlace.ord_mul hπ_ne hne, hπ_ord] at hord_lhs; omega
    rw [hsub_zero]
  have hΓ_add : Set.IsAddClosed Γ := by
    rw [Set.isAddClosed_iff]
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
    refine ⟨r₁ + r₂, lt_of_le_of_lt (Polynomial.natDegree_add_le r₁ r₂) (max_lt hr₁ hr₂), ?_⟩
    dsimp only [rep]; rw [map_add, add_mul, map_add]
  have hB : Place.HasPropertyB P p Γ π :=
    (Place.hasPropertyB_iff_isAlgebraicOver_of_isAddClosed P hF hπ_pos hΓ_crs hΓ_add).mpr
      ⟨(isAlgebraicOver_laurentEquivCompletion_iff β⁻¹).mpr hβ_alg.inv,
        fun _ ⟨r, _, hrx⟩ ↦ hrx ▸ (isAlgebraicOver_laurentEquivCompletion_iff _).mpr
          (isAlgebraic_of_isRational_laurent
            ((isRational_evalZToLaurent r).mul (LaurentSeries.isRational_single _ _)))⟩
  let z_x : P.Completion := e (β * (betaMap β x : LaurentSeries Fq) * shiftT)
  let seq_x : ℕ → P.Completion := fun n ↦ rep (betaDigitPoly β x (n + 1))
  have hexp_x : Place.IsExpansionFrom P Γ π 0 z_x seq_x := by
    rw [Place.isExpansionFrom_iff_forall_sub_mem_filtration hπ_pos hΓ_crs.subset_integers]
    refine ⟨fun n ↦ ⟨betaDigitPoly β x (n + 1),
      natDegree_betaDigitPoly_succ_lt hβ_ord x n, rfl⟩, fun N ↦ ?_⟩
    have hps := betaExpansion_partialSum_sub hβ_ne (betaMap β x) N
    simp_rw [fun n ↦ (betaDigitPoly_succ β x n).symm] at hps
    have hmul_ps := congrArg (fun u ↦ β * u * shiftT) hps
    have hlhs : β * (((betaMap β x : LaurentSeries Fq) -
        ∑ n ∈ Finset.range N, evalZToLaurent (betaDigitPoly β x (n + 1)) * β⁻¹ ^ (n + 1))) *
        shiftT =
        (β * (betaMap β x : LaurentSeries Fq) * shiftT) -
          ∑ n ∈ Finset.range N,
            (evalZToLaurent (betaDigitPoly β x (n + 1)) * shiftT) * (β⁻¹) ^ n := by
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc β * (evalZToLaurent (betaDigitPoly β x (n + 1)) * β⁻¹ ^ (n + 1)) * shiftT =
            evalZToLaurent (betaDigitPoly β x (n + 1)) * shiftT * (β * β⁻¹) * β⁻¹ ^ n := by
              rw [pow_succ']; ring
        _ = evalZToLaurent (betaDigitPoly β x (n + 1)) * shiftT * β⁻¹ ^ n := by
              rw [mul_inv_cancel₀ hβ_ne, mul_one]
    rw [hlhs] at hmul_ps
    let yN : LaurentSeries Fq := ((betaMap β)^[N] (betaMap β x) : _root_.PowerSeries Fq)
    have hsub_e : z_x - ∑ n ∈ Finset.range N, seq_x n * π ^ (0 + (n : ℤ)) =
        e (β * yN * shiftT * β⁻¹ ^ N) := by
      dsimp only [z_x]
      rw [show β * yN * shiftT * β⁻¹ ^ N = β * (yN * β⁻¹ ^ N) * shiftT by ring,
        ← hmul_ps, map_sub, map_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [zero_add, zpow_natCast, map_mul, map_pow]
    rw [hsub_e, zero_add, hπ_ord]
    rcases eq_or_ne yN 0 with h0 | hy0
    · simp [h0]
    · have he_ne : e (β * yN * shiftT * β⁻¹ ^ N) ≠ 0 :=
        (map_ne_zero_iff _ e.injective).mpr
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ_ne hy0) hshiftT_ne) (pow_ne_zero N hβinv_ne))
      rw [P.completionPlace.mem_filtration_iff_le_ord he_ne, ord_laurentEquivCompletion,
        HahnSeries.order_mul (mul_ne_zero (mul_ne_zero hβ_ne hy0) hshiftT_ne)
          (pow_ne_zero N hβinv_ne),
        HahnSeries.order_mul (mul_ne_zero hβ_ne hy0) hshiftT_ne,
        HahnSeries.order_mul hβ_ne hy0, HahnSeries.order_pow, nsmul_eq_mul,
        order_inv_laurent hβ_ne]
      have hy_c0 : _root_.PowerSeries.coeff 0 ((betaMap β)^[N] (betaMap β x)) = 0 := by
        cases N with
        | zero => exact coeff_zero_betaMap β x
        | succ N => rw [Function.iterate_succ_apply']; exact coeff_zero_betaMap _ _
      have hy_ord : 1 ≤ yN.order := one_le_order_coe_powerSeries_of_coeff_zero hy_c0 hy0
      have hshift_ord : shiftT.order = ((d - 1 : ℕ) : ℤ) := by
        dsimp only [shiftT]; rw [HahnSeries.order_single one_ne_zero]
      have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      rw [hshift_ord, hd1, hd_eq]
      nlinarith [show (1 : ℤ) ≤ -β.order by omega, show (0 : ℤ) ≤ (N : ℤ) from Nat.cast_nonneg N]
  have hrep_inj : Function.Injective rep := fun r₁ r₂ h ↦
    evalZToLaurent_injective (mul_right_cancel₀ hshiftT_ne (e.injective h))
  have haut_iff : TauCeti.IsAutomatic p (betaDigitPoly β x) ↔ TauCeti.IsAutomatic p seq_x := by
    have hpad : betaDigitPoly β x =
        TauCeti.shiftRightPad 1 (betaDigitPoly β x 0) (fun n ↦ betaDigitPoly β x (n + 1)) := by
      ext n; cases n <;> simp [TauCeti.shiftRightPad_def]
    rw [hpad, TauCeti.isAutomatic_shiftRightPad_iff]
    exact ⟨fun h ↦ h.map rep, fun h ↦
      by simpa [seq_x, Function.leftInverse_invFun hrep_inj _] using h.map (Function.invFun rep)⟩
  rw [haut_iff, ← (Place.hasPropertyB_iff_forall_isExpansionFrom hF hπ_pos hΓ_crs).mp hB
    z_x 0 seq_x hexp_x]
  dsimp only [z_x]
  rw [isAlgebraicOver_laurentEquivCompletion_iff]
  have hshift_alg : IsAlgebraic (RatFunc Fq) shiftT :=
    isAlgebraic_of_isRational_laurent (LaurentSeries.isRational_single _ _)
  have hd0_alg : IsAlgebraic (RatFunc Fq) (evalZToLaurent (betaDigitPoly β x 0)) :=
    isAlgebraic_of_isRational_laurent (isRational_evalZToLaurent _)
  have hTx_eq : (betaMap β x : LaurentSeries Fq) =
      β * (x : LaurentSeries Fq) - evalZToLaurent (betaDigitPoly β x 0) := by
    have h1 := betaExpansion_partialSum_sub hβ_ne x 1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one,
      Function.iterate_one] at h1
    have h2 := congrArg (· * β) h1
    rw [sub_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hβ_ne, mul_one, mul_one, mul_comm _ β] at h2
    exact h2.symm
  constructor
  · intro hz
    have hprod1 : IsAlgebraic (RatFunc Fq) (β * (betaMap β x : LaurentSeries Fq)) := by
      simpa [mul_assoc, mul_inv_cancel₀ hshiftT_ne] using hz.mul hshift_alg.inv
    have hTx : IsAlgebraic (RatFunc Fq) (betaMap β x : LaurentSeries Fq) := by
      simpa [inv_mul_cancel_left₀ hβ_ne] using hβ_alg.inv.mul hprod1
    have hβx : IsAlgebraic (RatFunc Fq) (β * (x : LaurentSeries Fq)) := by
      simpa [hTx_eq] using hTx.add hd0_alg
    simpa [inv_mul_cancel_left₀ hβ_ne] using hβ_alg.inv.mul hβx
  · intro hx
    have hTx : IsAlgebraic (RatFunc Fq) (betaMap β x : LaurentSeries Fq) := by
      rw [hTx_eq]; exact (hβ_alg.mul hx).sub hd0_alg
    exact (hβ_alg.mul hTx).mul hshift_alg

private lemma exists_coeff_zero_ne_of_isAlgebraic {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] {x : S} (hx_ne : x ≠ 0) (hx : IsAlgebraic R x) :
    ∃ Q : R[X], Q.coeff 0 ≠ 0 ∧ Polynomial.aeval x Q = 0 := by
  obtain ⟨Q, hQ_ne, hQ_eval⟩ := hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.natDegree ≤ k := ⟨Q.natDegree, le_rfl⟩
  induction k generalizing Q with
  | zero =>
    have hdeg0 : Q.natDegree = 0 := by omega
    refine ⟨Q, ?_, hQ_eval⟩
    intro h0; apply hQ_ne; ext n
    cases n with
    | zero => exact h0
    | succ n => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | succ k ih =>
    by_cases h0 : Q.coeff 0 ≠ 0
    · exact ⟨Q, h0, hQ_eval⟩
    · push Not at h0
      obtain ⟨Q', rfl⟩ := Polynomial.X_dvd_iff.mpr h0
      have hQ'_ne : Q' ≠ 0 := right_ne_zero_of_mul hQ_ne
      have hdeg' : Q'.natDegree ≤ k := by
        have hmul_deg := Polynomial.natDegree_X_mul hQ'_ne
        omega
      have hQ'_eval : Polynomial.aeval x Q' = 0 := by
        rw [map_mul, Polynomial.aeval_X] at hQ_eval
        exact (mul_eq_zero.mp hQ_eval).resolve_left hx_ne
      exact ih Q' hQ'_ne hQ'_eval hdeg'

/-- **Hbaib–Mkaouar (Théorème 5.4).** If the $\beta$-expansion `d_β(1)` of `1` is `p`-automatic,
then `β` is algebraic over `Fq(1/z)`. -/
theorem isAlgebraic_of_isAutomatic_betaDigitPoly_one {Fq : Type*} [Field Fq] [Finite Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] {β : LaurentSeries Fq}
    (hβ_ne : β ≠ 0) (hβ_ord : β.order < 0)
    (haut : TauCeti.IsAutomatic p (betaDigitPoly β 1)) :
    IsAlgebraic (RatFunc Fq) β := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let d : ℕ := (-β.order).toNat
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hd_eq : (d : ℤ) = -β.order := by dsimp [d]; omega
  let c : Fin (d + 1) → ℕ → Fq := fun j n ↦ (betaDigitPoly β 1 n).coeff (d - (j : ℕ))
  have hc_aut : ∀ j : Fin (d + 1), TauCeti.IsAutomatic p (c j) := fun j ↦
    haut.map fun r : Fq[X] ↦ r.coeff (d - (j : ℕ))
  let F_ps : Fin (d + 1) → _root_.PowerSeries Fq := fun j ↦
    _root_.PowerSeries.X * _root_.PowerSeries.mk (c j)
  have hF_alg : ∀ j : Fin (d + 1), IsAlgebraic Fq[X] (F_ps j) := fun j ↦ by
    have hmk : IsAlgebraic Fq[X] (_root_.PowerSeries.mk (c j)) := by
      rw [_root_.PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff p]
      simpa using hc_aut j
    have hX : IsAlgebraic Fq[X] (_root_.PowerSeries.X : _root_.PowerSeries Fq) := by
      rw [← Polynomial.coe_X]
      exact isAlgebraic_algebraMap (Polynomial.X : Fq[X])
    exact hX.mul hmk
  let P := laurentPlace Fq
  let e := laurentEquivCompletion Fq
  let π : P.Completion := e β⁻¹
  have hβinv_ne : β⁻¹ ≠ 0 := inv_ne_zero hβ_ne
  have hπ_ord : P.completionPlace.ord π = (d : ℤ) := by
    rw [ord_laurentEquivCompletion, order_inv_laurent hβ_ne, hd_eq]
  have hπ_pos : 0 < P.completionPlace.ord π := by rw [hπ_ord]; omega
  let emb := Place.powerSeriesPiEmbedding P hπ_pos
  have hF_rem : ∀ (j : Fin (d + 1)) (N : ℕ),
      emb (F_ps j) - ∑ n ∈ Finset.range N,
        algebraMap Fq P.Completion (c j n) * π ^ (n + 1) ∈
        P.completionPlace.filtration (((N + 1 : ℕ) : ℤ) * P.completionPlace.ord π) := by
    intro j N
    let g : _root_.PowerSeries Fq := _root_.PowerSeries.mk fun r ↦ c j (N + r)
    have hsplit : F_ps j =
        ((∑ n ∈ Finset.range N, Polynomial.C (c j n) * Polynomial.X ^ (n + 1) : Fq[X]) :
          _root_.PowerSeries Fq) + _root_.PowerSeries.X ^ (N + 1) * g := by
      ext m
      rw [map_add, Polynomial.coeff_coe, _root_.PowerSeries.coeff_X_pow_mul']
      dsimp only [F_ps, g]
      rw [← pow_one (_root_.PowerSeries.X : _root_.PowerSeries Fq),
        _root_.PowerSeries.coeff_X_pow_mul', coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      cases m with
      | zero => simp
      | succ m =>
        rw [ite_eq_left (Nat.le_add_left 1 m), Nat.add_sub_cancel, _root_.PowerSeries.coeff_mk]
        split_ifs with hmN
        · rw [Finset.sum_eq_zero fun n hn ↦ ite_eq_right (by
            have := Finset.mem_range.mp hn; omega), zero_add, _root_.PowerSeries.coeff_mk]
          congr 1; omega
        · rw [Finset.sum_eq_single m (fun n _ hnm ↦ ite_eq_right (by omega))
            (fun hm ↦ (hm (Finset.mem_range.mpr (by omega))).elim), ite_eq_left rfl, add_zero]
    have hp_eval : emb ((∑ n ∈ Finset.range N,
        Polynomial.C (c j n) * Polynomial.X ^ (n + 1) : Fq[X]) : _root_.PowerSeries Fq) =
        ∑ n ∈ Finset.range N, algebraMap Fq P.Completion (c j n) * π ^ (n + 1) := by
      rw [Place.powerSeriesPiEmbedding_coe_polynomial, Polynomial.aeval_def]
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [hsplit, map_add, map_mul, map_pow, Place.powerSeriesPiEmbedding_X, hp_eval,
      add_sub_cancel_left, mul_comm]
    have hpow_f : π ^ (N + 1) ∈
        P.completionPlace.filtration (((N + 1 : ℕ) : ℤ) * P.completionPlace.ord π) := by
      rw [← zpow_natCast]
      simpa [P.completionPlace.ord_zpow] using
        P.completionPlace.mem_filtration_ord (π ^ ((N + 1 : ℕ) : ℤ))
    have hmul_f := P.completionPlace.mul_mem_filtration hpow_f
      (P.completionPlace.mem_filtration_zero_iff.mpr
        (Place.powerSeriesPiEmbedding_mem_integers P hπ_pos g))
    rw [add_zero] at hmul_f
    rwa [mul_comm (P.completionPlace.ord π)]
  let ιK : Fq[X] →+* RatFunc Fq := algebraMap Fq[X] (RatFunc Fq)
  let embK : Fq[X] →+* P.Completion := P.completionEmbedding.toRingHom.comp ιK
  have hembK_int : ∀ r : Fq[X], embK r ∈ P.completionPlace.integers := by
    intro r
    change P.completionEmbedding (algebraMap Fq[X] (RatFunc Fq) r) ∈ P.completionPlace.integers
    rw [P.completionPlace.mem_integers_iff_ord_nonneg, Place.ord_completionEmbedding]
    dsimp only [P, laurentPlace]
    rw [TauCeti.Place.adicOfIrreducible_def]
    exact (TauCeti.Place.mem_integers_iff_ord_nonneg _).mp
      (TauCeti.Place.algebraMap_mem_integers_ofPrime Fq (RatFunc Fq)
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible Polynomial.irreducible_X) r)
  have hpoly_digits : ∀ n : ℕ, betaDigitPoly β 1 n =
      ∑ j : Fin (d + 1), Polynomial.monomial (d - (j : ℕ)) (c j n) := by
    intro n
    ext k
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, c]
    by_cases hk : k ≤ d
    · let j₀ : Fin (d + 1) := ⟨d - k, by omega⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right (by
        intro h; apply hj; ext; dsimp [j₀]; omega))
        (fun hm ↦ (hm (Finset.mem_univ j₀)).elim), ite_eq_left (by dsimp [j₀]; omega)]
      congr 1; dsimp [j₀]; omega
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_betaDigitPoly_le β 1 n) (by omega))]
  let G : _root_.PowerSeries Fq[X] :=
    (∑ j : Fin (d + 1), _root_.PowerSeries.C (Polynomial.X ^ (j : ℕ)) *
      (F_ps j).map (Polynomial.C (R := Fq))) - _root_.PowerSeries.C (Polynomial.X ^ d)
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hc1 := congrArg (_root_.PowerSeries.coeff 1) hG0
    dsimp only [G] at hc1
    rw [map_sub, map_sum, _root_.PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero,
      map_zero (_root_.PowerSeries.coeff 1)] at hc1
    have hsum1 : ∑ j : Fin (d + 1),
        _root_.PowerSeries.coeff 1 (_root_.PowerSeries.C (Polynomial.X ^ (j : ℕ)) *
          (F_ps j).map (Polynomial.C (R := Fq))) =
        ∑ j : Fin (d + 1), Polynomial.X ^ (j : ℕ) * Polynomial.C (c j 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [_root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_map]; simp [F_ps]
    rw [hsum1] at hc1
    have hc0_sum := congrArg (fun p : Fq[X] ↦ p.coeff 0) hc1
    rw [coeff_finset_sum, Polynomial.coeff_zero,
      Finset.sum_eq_single ⟨0, Nat.succ_pos d⟩] at hc0_sum
    · simp only [pow_zero, one_mul, Polynomial.coeff_C, c, Nat.sub_zero] at hc0_sum
      rw [betaDigitPoly_def, Function.iterate_zero_apply, _root_.PowerSeries.coe_one, mul_one,
        LaurentSeries.coeff_integerPartPoly, show -((d : ℕ) : ℤ) = β.order by omega] at hc0_sum
      exact HahnSeries.coeff_order_eq_zero.not.mpr hβ_ne hc0_sum
    · rintro ⟨j, hj⟩ _ hne
      have hj0 : j ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by dsimp; omega)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hG_alg : IsAlgebraic Fq[X][X] G := by
    let mapPoly : Fq[X][X] →+* Fq[X][X][X] :=
      Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)
    have hmap_alg : ∀ j : Fin (d + 1),
        IsAlgebraic Fq[X][X] ((F_ps j).map (Polynomial.C (R := Fq))) := by
      intro j
      obtain ⟨Q, hQ_ne, hQ_eval⟩ := hF_alg j
      refine ⟨mapPoly Q, ?_, ?_⟩
      · intro h0; apply hQ_ne; refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
        have hn := congrArg (fun p : Fq[X][X][X] ↦ p.coeff n) h0
        dsimp only [mapPoly] at hn
        simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at hn
        exact Polynomial.map_injective Polynomial.C Polynomial.C_injective (hn.trans (by simp))
      · have hcomm : (algebraMap Fq[X][X] (_root_.PowerSeries Fq[X])).comp
            (Polynomial.mapRingHom Polynomial.C) =
            (_root_.PowerSeries.map (Polynomial.C (R := Fq))).comp
              (algebraMap Fq[X] (_root_.PowerSeries Fq)) := by
          refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
          · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
              Polynomial.map_C]
            change ((Polynomial.C (Polynomial.C a) : Fq[X][X]) : _root_.PowerSeries Fq[X]) =
              (_root_.PowerSeries.map Polynomial.C)
                ((Polynomial.C a : Fq[X]) : _root_.PowerSeries Fq)
            rw [Polynomial.coe_C, Polynomial.coe_C, _root_.PowerSeries.map_C]
          · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
              Polynomial.map_X]
            change ((Polynomial.X : Fq[X][X]) : _root_.PowerSeries Fq[X]) =
              (_root_.PowerSeries.map Polynomial.C) ((Polynomial.X : Fq[X]) : _root_.PowerSeries Fq)
            rw [Polynomial.coe_X, Polynomial.coe_X, _root_.PowerSeries.map_X]
        change Polynomial.eval₂ (algebraMap Fq[X][X] (_root_.PowerSeries Fq[X]))
          ((F_ps j).map Polynomial.C) (Q.map (Polynomial.mapRingHom Polynomial.C)) = 0
        rw [Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
          hQ_eval, map_zero]
    have hC1 : IsAlgebraic Fq[X][X] (_root_.PowerSeries.C (Polynomial.X ^ d : Fq[X])) := by
      rw [← Polynomial.coe_C]
      exact isAlgebraic_algebraMap (Polynomial.C (Polynomial.X ^ d))
    have hCj : ∀ j : Fin (d + 1),
        IsAlgebraic Fq[X][X] (_root_.PowerSeries.C (Polynomial.X ^ (j : ℕ) : Fq[X])) := by
      intro j; rw [← Polynomial.coe_C]
      exact isAlgebraic_algebraMap (Polynomial.C (Polynomial.X ^ (j : ℕ)))
    have hsum_alg : IsAlgebraic Fq[X][X] (∑ j : Fin (d + 1),
        _root_.PowerSeries.C (Polynomial.X ^ (j : ℕ)) * (F_ps j).map (Polynomial.C (R := Fq))) := by
      induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, ← map_zero (algebraMap Fq[X][X] (_root_.PowerSeries Fq[X]))]
        exact isAlgebraic_algebraMap 0
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hCj a).mul (hmap_alg a)).add ih
    exact hsum_alg.sub hC1
  let psumK : _root_.PowerSeries Fq[X] → ℕ → P.Completion := fun g N ↦
    ∑ n ∈ Finset.range N, embK (_root_.PowerSeries.coeff n g) * π ^ n
  have hXpow : ∀ k : ℕ, embK (Polynomial.X ^ k) = e (HahnSeries.single (k : ℤ) 1) := by
    intro k
    dsimp only [embK, ιK, P]
    rw [RingHom.coe_comp, Function.comp_apply, map_pow, map_pow]
    change (laurentPlace Fq).completionEmbedding (algebraMap Fq[X] (RatFunc Fq) Polynomial.X) ^ k =
      e (HahnSeries.single (k : ℤ) 1)
    rw [← laurentEquivCompletion_algebraMap_ratFunc, ← map_pow]
    congr 1
    rw [← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) (LaurentSeries Fq)]
    have hX1 : algebraMap Fq[X] (LaurentSeries Fq) Polynomial.X = HahnSeries.single 1 1 := by
      change (((Polynomial.X : Fq[X]) : _root_.PowerSeries Fq) : LaurentSeries Fq) =
        HahnSeries.single 1 1
      ext m; cases m with
      | ofNat n =>
        rw [show Int.ofNat n = (n : ℤ) from rfl, PowerSeries.coeff_coe, Polynomial.coeff_coe,
          Polynomial.coeff_X, HahnSeries.coeff_single]
        by_cases hn : n = 1 <;> simp [hn, eq_comm]
      | negSucc n =>
        rw [coeff_coe_powerSeries_of_neg_aut _ (Int.negSucc_lt_zero n),
          HahnSeries.coeff_single, ite_eq_right (by simp)]
    rw [hX1, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  have hG_psums : ∀ N : ℕ,
      psumK G N ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
    intro N
    let valG : P.Completion :=
      (∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) * emb (F_ps j)) -
        embK (Polynomial.X ^ d)
    have hvalG_zero : valG = 0 := by
      refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_beta hπ_pos fun M ↦ ?_)
      rw [sub_zero]
      have hdigit_id : ∀ n : ℕ,
          ∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) *
            (algebraMap Fq P.Completion (c j n) * π ^ (n + 1)) =
            e (HahnSeries.single (d : ℤ) 1 * evalZToLaurent (betaDigitPoly β 1 n)) *
              π ^ (n + 1) := by
        intro n
        rw [hpoly_digits n, map_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc_eq : algebraMap Fq P.Completion (c j n) = e (HahnSeries.single 0 (c j n)) := by
          rw [laurentEquivCompletion_apply, Place.laurentPiEmbedding_single, zpow_zero, mul_one]
        rw [hXpow (j : ℕ), hc_eq, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul,
          add_zero, evalZToLaurent_monomial, HahnSeries.single_mul_single, one_mul,
          show (d : ℤ) + -((d - (j : ℕ) : ℕ) : ℤ) = ((j : ℕ) : ℤ) by omega]
      have hswap : ∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) *
          (∑ n ∈ Finset.range M, algebraMap Fq P.Completion (c j n) * π ^ (n + 1)) =
          ∑ n ∈ Finset.range M,
            e (HahnSeries.single (d : ℤ) 1 * evalZToLaurent (betaDigitPoly β 1 n)) *
              π ^ (n + 1) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ ↦ hdigit_id n
      have hterm_map : e (HahnSeries.single (d : ℤ) 1 *
          ((1 : LaurentSeries Fq) - ∑ n ∈ Finset.range M,
            evalZToLaurent (betaDigitPoly β 1 n) * β⁻¹ ^ (n + 1))) =
          e (HahnSeries.single (d : ℤ) 1) -
            ∑ n ∈ Finset.range M,
              e (HahnSeries.single (d : ℤ) 1 * evalZToLaurent (betaDigitPoly β 1 n)) *
                π ^ (n + 1) := by
        rw [mul_sub, map_sub e, map_mul e, map_mul e, map_one e, mul_one, map_sum e,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← map_mul, ← mul_assoc, map_mul, map_pow]
      have hdecomp : valG =
          (∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) * (emb (F_ps j) -
            ∑ n ∈ Finset.range M, algebraMap Fq P.Completion (c j n) * π ^ (n + 1))) -
          e (HahnSeries.single (d : ℤ) 1 *
            ((1 : LaurentSeries Fq) - ∑ n ∈ Finset.range M,
              evalZToLaurent (betaDigitPoly β 1 n) * β⁻¹ ^ (n + 1))) := by
        dsimp only [valG]
        have hsum_sub : ∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) * (emb (F_ps j) -
            ∑ n ∈ Finset.range M, algebraMap Fq P.Completion (c j n) * π ^ (n + 1)) =
            (∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) * emb (F_ps j)) -
              ∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) *
                ∑ n ∈ Finset.range M, algebraMap Fq P.Completion (c j n) * π ^ (n + 1) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
        rw [hsum_sub, hXpow d, hswap, hterm_map, sub_sub_sub_cancel_right]
      have h1_mem : (∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) * (emb (F_ps j) -
          ∑ n ∈ Finset.range M, algebraMap Fq P.Completion (c j n) * π ^ (n + 1))) ∈
          P.completionPlace.filtration (((M + 1 : ℕ) : ℤ) * P.completionPlace.ord π) := by
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmul := P.completionPlace.mul_mem_filtration
          (P.completionPlace.mem_filtration_zero_iff.mpr (hembK_int (Polynomial.X ^ (j : ℕ))))
          (hF_rem j M)
        rwa [zero_add] at hmul
      have h2_mem : e (HahnSeries.single (d : ℤ) 1 *
          ((1 : LaurentSeries Fq) - ∑ n ∈ Finset.range M,
            evalZToLaurent (betaDigitPoly β 1 n) * β⁻¹ ^ (n + 1))) ∈
          P.completionPlace.filtration (((M + 1 : ℕ) : ℤ) * P.completionPlace.ord π) := by
        have hps1 := betaExpansion_partialSum_sub hβ_ne 1 M
        rw [_root_.PowerSeries.coe_one] at hps1
        rw [hps1, ← mul_assoc]
        rcases eq_or_ne (((betaMap β)^[M] 1 : _root_.PowerSeries Fq) : LaurentSeries Fq) 0 with
          h0 | hy0
        · simp [h0]
        · have hs_ne : (HahnSeries.single (d : ℤ) (1 : Fq) : LaurentSeries Fq) ≠ 0 := by simp
          have hne : HahnSeries.single (d : ℤ) (1 : Fq) *
              (((betaMap β)^[M] 1 : _root_.PowerSeries Fq) : LaurentSeries Fq) * β⁻¹ ^ M ≠ 0 :=
            mul_ne_zero (mul_ne_zero hs_ne hy0) (pow_ne_zero M hβinv_ne)
          have he_ne : e (HahnSeries.single (d : ℤ) (1 : Fq) *
              (((betaMap β)^[M] 1 : _root_.PowerSeries Fq) : LaurentSeries Fq) * β⁻¹ ^ M) ≠ 0 :=
            (map_ne_zero_iff _ e.injective).mpr hne
          rw [P.completionPlace.mem_filtration_iff_le_ord he_ne]
          dsimp only [P, e]
          rw [ord_laurentEquivCompletion (HahnSeries.single (d : ℤ) 1 *
              (((betaMap β)^[M] 1 : _root_.PowerSeries Fq) : LaurentSeries Fq) * β⁻¹ ^ M),
            HahnSeries.order_mul (mul_ne_zero hs_ne hy0) (pow_ne_zero M hβinv_ne),
            HahnSeries.order_mul hs_ne hy0, HahnSeries.order_single one_ne_zero,
            HahnSeries.order_pow, nsmul_eq_mul, order_inv_laurent hβ_ne, hπ_ord]
          have hy_ord :
              0 ≤ (((betaMap β)^[M] 1 : _root_.PowerSeries Fq) : LaurentSeries Fq).order :=
            order_coe_powerSeries_nonneg _ hy0
          push_cast; nlinarith [show (0 : ℤ) ≤ (d : ℤ) by omega]
      rw [hdecomp]
      exact P.completionPlace.filtration_antitone
        (mul_le_mul_of_nonneg_right (by omega) hπ_pos.le)
        ((P.completionPlace.filtration _).sub_mem h1_mem h2_mem)
    have hF_rem_exact : ∀ (j : Fin (d + 1)) (M : ℕ),
        emb (F_ps j) - ∑ n ∈ Finset.range M,
          algebraMap Fq P.Completion (_root_.PowerSeries.coeff n (F_ps j)) * π ^ n ∈
          P.completionPlace.filtration ((M : ℤ) * P.completionPlace.ord π) := by
      intro j M
      cases M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_mul]
        exact P.completionPlace.mem_filtration_zero_iff.mpr
          (Place.powerSeriesPiEmbedding_mem_integers P hπ_pos _)
      | succ M =>
        have hsum_shift : ∑ n ∈ Finset.range (M + 1),
            algebraMap Fq P.Completion (_root_.PowerSeries.coeff n (F_ps j)) * π ^ n =
            ∑ n ∈ Finset.range M, algebraMap Fq P.Completion (c j n) * π ^ (n + 1) := by
          rw [Finset.sum_range_succ']
          have hc0 : _root_.PowerSeries.coeff 0 (F_ps j) = 0 := by simp [F_ps]
          rw [hc0, map_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hcs : _root_.PowerSeries.coeff (n + 1) (F_ps j) = c j n := by
            dsimp only [F_ps]
            rw [← pow_one (_root_.PowerSeries.X : _root_.PowerSeries Fq),
              _root_.PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left 1 n),
              Nat.add_sub_cancel, _root_.PowerSeries.coeff_mk]
          rw [hcs]
        rw [hsum_shift]; exact hF_rem j M
    have hdiff_N : valG - psumK G N =
        (∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) * (emb (F_ps j) -
          ∑ n ∈ Finset.range N,
            algebraMap Fq P.Completion (_root_.PowerSeries.coeff n (F_ps j)) * π ^ n)) +
        (if N = 0 then -embK (Polynomial.X ^ d) else 0) := by
      dsimp only [valG, psumK, G]
      have hps_G : ∑ n ∈ Finset.range N,
          embK (_root_.PowerSeries.coeff n
            ((∑ j : Fin (d + 1), _root_.PowerSeries.C (Polynomial.X ^ (j : ℕ)) *
              (F_ps j).map (Polynomial.C (R := Fq))) - _root_.PowerSeries.C (Polynomial.X ^ d))) *
            π ^ n =
          (∑ j : Fin (d + 1), embK (Polynomial.X ^ (j : ℕ)) *
            ∑ n ∈ Finset.range N,
              algebraMap Fq P.Completion (_root_.PowerSeries.coeff n (F_ps j)) * π ^ n) -
          (if N = 0 then 0 else embK (Polynomial.X ^ d)) := by
        simp_rw [map_sub, map_sum, _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_map,
          _root_.PowerSeries.coeff_C, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hc_eq : embK (Polynomial.C (_root_.PowerSeries.coeff n (F_ps j))) =
              algebraMap Fq P.Completion (_root_.PowerSeries.coeff n (F_ps j)) := by
            dsimp only [embK, ιK]
            rw [RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_C,
              ← RatFunc.algebraMap_eq_C]
            exact P.completionEmbedding.commutes _
          rw [map_mul, hc_eq, mul_assoc]
        · cases N with
          | zero => simp
          | succ N =>
            rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [hn])
              (fun hm ↦ (hm (Finset.mem_range.mpr (Nat.succ_pos N))).elim), ite_eq_left rfl,
              pow_zero, mul_one, ite_eq_right (Nat.succ_ne_zero N)]
      rw [hps_G]; simp_rw [mul_sub, Finset.sum_sub_distrib]; cases N <;> simp; ring
    rw [hvalG_zero, zero_sub] at hdiff_N
    have hmem_neg : -psumK G N ∈
        P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
      rw [hdiff_N]
      refine (P.completionPlace.filtration _).add_mem ?_ ?_
      · refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmul := P.completionPlace.mul_mem_filtration
          (P.completionPlace.mem_filtration_zero_iff.mpr (hembK_int (Polynomial.X ^ (j : ℕ))))
          (hF_rem_exact j N)
        rwa [zero_add] at hmul
      · cases N with
        | zero =>
          simp only [Nat.cast_zero, zero_mul]
          exact P.completionPlace.mem_filtration_zero_iff.mpr
            (neg_mem (hembK_int (Polynomial.X ^ d)))
        | succ N =>
          simp only [ite_eq_right (Nat.succ_ne_zero N)]
          exact (P.completionPlace.filtration _).zero_mem
    simpa using (P.completionPlace.filtration _).neg_mem hmem_neg
  obtain ⟨Q, hQ_c0, hQ_eval⟩ := exists_coeff_zero_ne_of_isAlgebraic hG_ne hG_alg
  let R₀ : Fq[X][X] := Q.coeff 0
  let Q₁ : Fq[X][X][X] := Q.divX
  have hQ_decomp : Q = Polynomial.C R₀ + Polynomial.X * Q₁ := by
    ext n; cases n <;> simp [R₀, Q₁]
  have hR₀_eq : ((R₀ : Fq[X][X]) : _root_.PowerSeries Fq[X]) =
      -(G * Polynomial.aeval G Q₁) := by
    have h0 := hQ_eval
    rw [hQ_decomp, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      add_eq_zero_iff_eq_neg] at h0
    exact h0
  let U : _root_.PowerSeries Fq[X] := Polynomial.aeval G Q₁
  have hR₀_eval : Polynomial.eval₂ embK π R₀ = 0 := by
    refine eq_zero_of_forall_mem_filtration_beta hπ_pos fun M ↦ ?_
    let N : ℕ := max M (R₀.natDegree + 1)
    have hN_deg : R₀.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hN_M : (M : ℤ) * P.completionPlace.ord π ≤ (N : ℤ) * P.completionPlace.ord π :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hπ_pos.le
    have hps_R₀ : psumK ((R₀ : Fq[X][X]) : _root_.PowerSeries Fq[X]) N =
        Polynomial.eval₂ embK π R₀ := by
      dsimp only [psumK]
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_of_lt hN_deg))]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Polynomial.coeff_coe]
      · intro n _ hn
        rw [Finset.mem_range, not_lt] at hn
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
    have hps_prod : psumK (G * U) N ∈
        P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
      dsimp only [psumK]
      simp_rw [_root_.PowerSeries.coeff_mul, map_sum, Finset.sum_mul, map_mul]
      rw [Finset.sum_sigma']
      have hswap_antidiag :
          ∑ x ∈ (Finset.range N).sigma Finset.HasAntidiagonal.antidiagonal,
          embK (_root_.PowerSeries.coeff x.2.1 G) * embK (_root_.PowerSeries.coeff x.2.2 U) *
            π ^ x.1 =
          ∑ b ∈ Finset.range N, embK (_root_.PowerSeries.coeff b U) * π ^ b *
            psumK G (N - b) := by
        dsimp only [psumK]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']; symm
        refine Finset.sum_bij (fun (p : Σ b : ℕ, ℕ) _ ↦ ⟨p.1 + p.2, (p.2, p.1)⟩) ?_ ?_ ?_ ?_
        · rintro ⟨b, a⟩ hba
          simp only [Finset.mem_sigma, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal] at hba ⊢
          exact ⟨by omega, by omega⟩
        · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h
          injection h with hsum hpair
          obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
          subst ha; subst hb; rfl
        · rintro ⟨n, ⟨a, b⟩⟩ hnab
          simp only [Finset.mem_sigma, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal] at hnab
          refine ⟨⟨b, a⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
          · simp [hnab.2, Nat.add_comm]
        · rintro ⟨b, a⟩ _; rw [pow_add]; ring
      rw [hswap_antidiag]
      refine Submodule.sum_mem _ fun b hb ↦ ?_
      have hb_lt : b < N := Finset.mem_range.mp hb
      have hpow_b : π ^ b ∈ P.completionPlace.filtration ((b : ℤ) * P.completionPlace.ord π) := by
        rw [← zpow_natCast]
        simpa [P.completionPlace.ord_zpow] using P.completionPlace.mem_filtration_ord (π ^ (b : ℤ))
      have h1 := P.completionPlace.mul_mem_filtration
        (P.completionPlace.mem_filtration_zero_iff.mpr
          (hembK_int (_root_.PowerSeries.coeff b U))) hpow_b
      rw [zero_add] at h1
      have h2 := P.completionPlace.mul_mem_filtration h1 (hG_psums (N - b))
      rwa [show (b : ℤ) * P.completionPlace.ord π +
        ((N - b : ℕ) : ℤ) * P.completionPlace.ord π =
        (N : ℤ) * P.completionPlace.ord π by
          rw [Nat.cast_sub hb_lt.le]; ring] at h2
    have hps_neg : psumK ((R₀ : Fq[X][X]) : _root_.PowerSeries Fq[X]) N = -psumK (G * U) N := by
      dsimp only [psumK, U]; rw [hR₀_eq]; simp [Finset.sum_neg_distrib]
    refine P.completionPlace.filtration_antitone hN_M ?_
    rw [← hps_R₀, hps_neg]; exact (P.completionPlace.filtration _).neg_mem hps_prod
  have hβinv_alg_poly : IsAlgebraic Fq[X] β⁻¹ := by
    refine ⟨R₀, hQ_c0, ?_⟩
    apply e.injective
    rw [map_zero, ← hR₀_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow]; congr 1
    dsimp only [embK, ιK, P]
    rw [RingHom.coe_comp, Function.comp_apply]
    change e (algebraMap Fq[X] (LaurentSeries Fq) (R₀.coeff i)) =
      (laurentPlace Fq).completionEmbedding (algebraMap Fq[X] (RatFunc Fq) (R₀.coeff i))
    rw [← laurentEquivCompletion_algebraMap_ratFunc,
      ← IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) (LaurentSeries Fq)]
  have hβinv_alg : IsAlgebraic (RatFunc Fq) β⁻¹ :=
    (LaurentSeries.isAlgebraic_ratFunc_iff_polynomial).mpr hβinv_alg_poly
  simpa using hβinv_alg.inv

end PowerSeries

end BridgeAndHbaibMkaouar

section MainTheoremAndQuestions

namespace PowerSeries

/-- For any formal Laurent series `β ∈ Fq((1/z))` of positive degree (`β ≠ 0` and `β.order < 0`)
over a finite field `Fq` of characteristic `p`, the following are equivalent:
(i) `β` is algebraic over `Fq(1/z)`;
(ii) `d_β(1)` is `p`-automatic;
(iii) for every `x ∈ Fq[[1/z]]`, `d_β(x)` is `p`-automatic if and only if `x` is algebraic. -/
theorem betaExpansion_tfae {Fq : Type*} [Field Fq] [Finite Fq] (p : ℕ) [Fact p.Prime]
    [CharP Fq p] {β : LaurentSeries Fq} (hβ_ne : β ≠ 0) (hβ_ord : β.order < 0) :
    [IsAlgebraic (RatFunc Fq) β,
     TauCeti.IsAutomatic p (betaDigitPoly β 1),
     ∀ x : _root_.PowerSeries Fq,
       TauCeti.IsAutomatic p (betaDigitPoly β x) ↔
         IsAlgebraic (RatFunc Fq) (x : LaurentSeries Fq)].TFAE := by
  tfae_have 1 → 3 := beta_isAutomatic_iff_isAlgebraic_of_isAlgebraic p hβ_ne hβ_ord
  tfae_have 3 → 2 := fun h3 ↦ (h3 1).mpr (by
    rw [_root_.PowerSeries.coe_one, ← map_one (algebraMap (RatFunc Fq) (LaurentSeries Fq))]
    exact isAlgebraic_algebraMap 1)
  tfae_have 2 → 1 := isAlgebraic_of_isAutomatic_betaDigitPoly_one p hβ_ne hβ_ord
  tfae_finish

/-- For any formal Laurent series `β ∈ Fq((1/z))` of positive degree over a finite field `Fq` of
characteristic `p`, `d_β(1)` is `p`-automatic if and only if `β` is algebraic over `Fq(1/z)`. -/
theorem betaExpansion_question1_part1 {Fq : Type*} [Field Fq] [Finite Fq] (p : ℕ) [Fact p.Prime]
    [CharP Fq p] {β : LaurentSeries Fq} (hβ_ne : β ≠ 0) (hβ_ord : β.order < 0) :
    TauCeti.IsAutomatic p (betaDigitPoly β 1) ↔ IsAlgebraic (RatFunc Fq) β :=
  (betaExpansion_tfae p hβ_ne hβ_ord).out 2 1

/-- For any algebraic `β ∈ Fq((1/z))` of positive degree over a finite field `Fq` of
characteristic `p` and any `x ∈ Fq[[1/z]]`, `d_β(x)` is `p`-automatic if and only if `x` is
algebraic over `Fq(1/z)`. -/
theorem betaExpansion_question2 {Fq : Type*} [Field Fq] [Finite Fq] (p : ℕ) [Fact p.Prime]
    [CharP Fq p] {β : LaurentSeries Fq} (hβ_ne : β ≠ 0) (hβ_ord : β.order < 0)
    (hβ_alg : IsAlgebraic (RatFunc Fq) β) (x : _root_.PowerSeries Fq) :
    TauCeti.IsAutomatic p (betaDigitPoly β x) ↔
      IsAlgebraic (RatFunc Fq) (x : LaurentSeries Fq) := by
  have h13 := (betaExpansion_tfae p hβ_ne hβ_ord).out 1 3
  exact (h13.mp hβ_alg) x

/-- A formal Laurent series `β ∈ Fq((1/z))` of positive degree `d = (-β.order).toNat > 0` is a
*Pisot series* if its monic irreducible polynomial `Q(Y) = Y^m + ∑_{i < m} c_i(z) Y^i ∈ Fq[z][Y]`
over `Fq[z]` satisfies `deg_z(c_{m-1}) = d` and `deg_z(c_i) < d` for all `i < m - 1`
(Bateman–Duquette characterization: all conjugates of `β` other than `β` have valuation `< 1`). -/
def IsPisotSeries {Fq : Type*} [Field Fq] (β : LaurentSeries Fq) : Prop :=
  β ≠ 0 ∧ β.order < 0 ∧
    ∃ Q : Fq[X][X], Q.Monic ∧ Irreducible Q ∧ Polynomial.eval₂ evalZToLaurent β Q = 0 ∧
      (Q.coeff (Q.natDegree - 1)).natDegree = (-β.order).toNat ∧
      ∀ i < Q.natDegree - 1, (Q.coeff i).natDegree < (-β.order).toNat

/-- Definitional unfolding of `PowerSeries.IsPisotSeries`. -/
theorem isPisotSeries_def {Fq : Type*} [Field Fq] (β : LaurentSeries Fq) :
    IsPisotSeries β = (β ≠ 0 ∧ β.order < 0 ∧
      ∃ Q : Fq[X][X], Q.Monic ∧ Irreducible Q ∧ Polynomial.eval₂ evalZToLaurent β Q = 0 ∧
        (Q.coeff (Q.natDegree - 1)).natDegree = (-β.order).toNat ∧
        ∀ i < Q.natDegree - 1, (Q.coeff i).natDegree < (-β.order).toNat) := by rw [IsPisotSeries]

/-- Characterization of `PowerSeries.IsPisotSeries`. -/
@[simp, grind =] theorem isPisotSeries_iff {Fq : Type*} [Field Fq] {β : LaurentSeries Fq} :
    IsPisotSeries β ↔ (β ≠ 0 ∧ β.order < 0 ∧
      ∃ Q : Fq[X][X], Q.Monic ∧ Irreducible Q ∧ Polynomial.eval₂ evalZToLaurent β Q = 0 ∧
        (Q.coeff (Q.natDegree - 1)).natDegree = (-β.order).toNat ∧
        ∀ i < Q.natDegree - 1, (Q.coeff i).natDegree < (-β.order).toNat) := by rw [IsPisotSeries]

/-- A formal Laurent series `β ∈ Fq((1/z))` of positive degree `d = (-β.order).toNat > 0` is a
*Salem series* if its monic irreducible polynomial `Q(Y) = Y^m + ∑_{i < m} c_i(z) Y^i ∈ Fq[z][Y]`
over `Fq[z]` has degree `m ≥ 2` and satisfies `deg_z(c_{m-1}) = d`, `deg_z(c_i) ≤ d` for all
`i < m - 1`, and `deg_z(c_i) = d` for some `i < m - 1` (Bateman–Duquette characterization: all
conjugates other than `β` have valuation `≤ 1` and at least one has valuation `= 1`). -/
def IsSalemSeries {Fq : Type*} [Field Fq] (β : LaurentSeries Fq) : Prop :=
  β ≠ 0 ∧ β.order < 0 ∧
    ∃ Q : Fq[X][X], Q.Monic ∧ Irreducible Q ∧ 2 ≤ Q.natDegree ∧
      Polynomial.eval₂ evalZToLaurent β Q = 0 ∧
      (Q.coeff (Q.natDegree - 1)).natDegree = (-β.order).toNat ∧
      (∀ i < Q.natDegree - 1, (Q.coeff i).natDegree ≤ (-β.order).toNat) ∧
      ∃ i < Q.natDegree - 1, (Q.coeff i).natDegree = (-β.order).toNat

/-- Definitional unfolding of `PowerSeries.IsSalemSeries`. -/
theorem isSalemSeries_def {Fq : Type*} [Field Fq] (β : LaurentSeries Fq) :
    IsSalemSeries β = (β ≠ 0 ∧ β.order < 0 ∧
      ∃ Q : Fq[X][X], Q.Monic ∧ Irreducible Q ∧ 2 ≤ Q.natDegree ∧
        Polynomial.eval₂ evalZToLaurent β Q = 0 ∧
        (Q.coeff (Q.natDegree - 1)).natDegree = (-β.order).toNat ∧
        (∀ i < Q.natDegree - 1, (Q.coeff i).natDegree ≤ (-β.order).toNat) ∧
        ∃ i < Q.natDegree - 1, (Q.coeff i).natDegree = (-β.order).toNat) := by rw [IsSalemSeries]

/-- Characterization of `PowerSeries.IsSalemSeries`. -/
@[simp, grind =] theorem isSalemSeries_iff {Fq : Type*} [Field Fq] {β : LaurentSeries Fq} :
    IsSalemSeries β ↔ (β ≠ 0 ∧ β.order < 0 ∧
      ∃ Q : Fq[X][X], Q.Monic ∧ Irreducible Q ∧ 2 ≤ Q.natDegree ∧
        Polynomial.eval₂ evalZToLaurent β Q = 0 ∧
        (Q.coeff (Q.natDegree - 1)).natDegree = (-β.order).toNat ∧
        (∀ i < Q.natDegree - 1, (Q.coeff i).natDegree ≤ (-β.order).toNat) ∧
        ∃ i < Q.natDegree - 1, (Q.coeff i).natDegree = (-β.order).toNat) := by rw [IsSalemSeries]

private lemma eq_of_monic_irreducible_eval₂_evalZToLaurent_eq_zero {Fq : Type*} [Field Fq]
    {β : LaurentSeries Fq} {Q₁ Q₂ : Fq[X][X]}
    (h1m : Q₁.Monic) (h1i : Irreducible Q₁) (h1e : Polynomial.eval₂ evalZToLaurent β Q₁ = 0)
    (h2m : Q₂.Monic) (h2i : Irreducible Q₂) (h2e : Polynomial.eval₂ evalZToLaurent β Q₂ = 0) :
    Q₁ = Q₂ := by
  let K := FractionRing Fq[X]
  let ψ : K →+* LaurentSeries Fq :=
    IsFractionRing.lift (A := Fq[X]) (K := K) (evalZToLaurent_injective (Fq := Fq))
  let _ : Algebra K (LaurentSeries Fq) := ψ.toAlgebra
  have hcomp : ψ.comp (algebraMap Fq[X] K) = evalZToLaurent :=
    RingHom.ext fun p ↦ IsFractionRing.lift_algebraMap (A := Fq[X]) (K := K) (g := evalZToLaurent)
      (evalZToLaurent_injective (Fq := Fq)) p
  have haeval : ∀ {Q : Fq[X][X]}, Polynomial.eval₂ evalZToLaurent β Q = 0 →
      Polynomial.aeval (R := K) β (Q.map (algebraMap Fq[X] K)) = 0 := by
    intro Q hQe
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    change Polynomial.eval₂ (ψ.comp (algebraMap Fq[X] K)) β Q = 0
    rwa [hcomp]
  have h1K_irr : Irreducible (Q₁.map (algebraMap Fq[X] K)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := K) h1m).mp h1i
  have h2K_irr : Irreducible (Q₂.map (algebraMap Fq[X] K)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := K) h2m).mp h2i
  have h1_min := minpoly.eq_of_irreducible_of_monic h1K_irr (haeval h1e) (h1m.map _)
  have h2_min := minpoly.eq_of_irreducible_of_monic h2K_irr (haeval h2e) (h2m.map _)
  exact Polynomial.map_injective (algebraMap Fq[X] K) (IsFractionRing.injective Fq[X] K)
    (h1_min.trans h2_min.symm)

/-- No formal Laurent series is simultaneously a Pisot series and a Salem series. -/
theorem not_isPisotSeries_and_isSalemSeries {Fq : Type*} [Field Fq] (β : LaurentSeries Fq) :
    ¬ (IsPisotSeries β ∧ IsSalemSeries β) := by
  rintro ⟨hP, hS⟩
  obtain ⟨_, _, Q₁, h1m, h1i, h1e, _, h1lt⟩ := isPisotSeries_iff.mp hP
  obtain ⟨_, _, Q₂, h2m, h2i, _, h2e, _, _, i, hi_lt, hi_eq⟩ := isSalemSeries_iff.mp hS
  have hQ := eq_of_monic_irreducible_eval₂_evalZToLaurent_eq_zero h1m h1i h1e h2m h2i h2e
  subst hQ
  exact (h1lt i hi_lt).ne hi_eq

/-- Over `ZMod 2`, the monomial `z = HahnSeries.single (-1) 1` is a Pisot series and not a Salem
series. -/
theorem isPisotSeries_single_neg_one_F2 :
    let β : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
    IsPisotSeries β ∧ ¬ IsSalemSeries β := by
  dsimp only
  let β : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
  have hβ_ne : β ≠ 0 := by simp [β]
  have hβ_ord : β.order = -1 := HahnSeries.order_single one_ne_zero
  have hP : IsPisotSeries β := by
    rw [isPisotSeries_iff]
    refine ⟨hβ_ne, by omega, Polynomial.X - Polynomial.C (Polynomial.X : (ZMod 2)[X]),
      Polynomial.monic_X_sub_C _, Polynomial.irreducible_X_sub_C _, ?_, ?_, ?_⟩
    · simp [β]
    · rw [Polynomial.natDegree_X_sub_C, Nat.sub_self, Polynomial.coeff_sub,
        Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, Polynomial.natDegree_neg,
        Polynomial.natDegree_X, hβ_ord]
      decide
    · intro i hi
      rw [Polynomial.natDegree_X_sub_C] at hi
      omega
  exact ⟨hP, fun hS ↦ not_isPisotSeries_and_isSalemSeries β ⟨hP, hS⟩⟩

private lemma coeff_sq_powerSeries_F2 (f : _root_.PowerSeries (ZMod 2)) (m : ℕ) :
    _root_.PowerSeries.coeff m (f ^ 2) =
      if m % 2 = 0 then _root_.PowerSeries.coeff (m / 2) f else 0 := by
  rw [sq, _root_.PowerSeries.coeff_mul]
  let A : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal m
  let L := A.filter fun p ↦ p.1 < p.2
  let G := A.filter fun p ↦ p.2 < p.1
  let D := A.filter fun p ↦ p.1 = p.2
  have hpart : A = (L ∪ G) ∪ D := by
    ext ⟨a, b⟩
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj_LG : Disjoint L G := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj_D : Disjoint (L ∪ G) D := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2⟩
  have hLG_eq : ∑ p ∈ L, _root_.PowerSeries.coeff p.1 f * _root_.PowerSeries.coeff p.2 f =
      ∑ p ∈ G, _root_.PowerSeries.coeff p.1 f * _root_.PowerSeries.coeff p.2 f := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [L, G, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
      exact ⟨by omega, hab.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    · rintro ⟨a, b⟩ hab
      simp only [L, G, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
      exact ⟨(b, a), ⟨by omega, hab.2⟩, rfl⟩
    · rintro ⟨a, b⟩ _; exact mul_comm _ _
  change ∑ p ∈ A, _root_.PowerSeries.coeff p.1 f * _root_.PowerSeries.coeff p.2 f = _
  rw [hpart, Finset.sum_union hdisj_D, Finset.sum_union hdisj_LG, hLG_eq,
    CharTwo.add_self_eq_zero, zero_add]
  split_ifs with hm
  · have hD : D = {(m / 2, m / 2)} := by
      ext ⟨a, b⟩
      simp only [D, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    have hsq_zmod : ∀ c : ZMod 2, c * c = c := by decide
    rw [hD, Finset.sum_singleton, hsq_zmod]
  · have hD : D = ∅ := by
      ext ⟨a, b⟩
      simp only [D, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hD, Finset.sum_empty]

/-- Over `ZMod 2`, there exists a Salem series (for instance, the unique order-`-1` root in
`(ZMod 2)⸨1/z⸩` of `Y^2 + z Y + z = 0`), which is therefore not a Pisot series. -/
theorem exists_isSalemSeries_F2 :
    ∃ β : LaurentSeries (ZMod 2), IsSalemSeries β ∧ ¬ IsPisotSeries β := by
  classical
  let h : _root_.PowerSeries (ZMod 2) :=
    _root_.PowerSeries.mk fun n ↦ if ∃ k : ℕ, n + 2 = 2 ^ (k + 1) then 1 else 0
  have hh_eq : 1 + _root_.PowerSeries.X ^ 2 * h ^ 2 = h := by
    ext n
    rw [map_add, _root_.PowerSeries.coeff_one, _root_.PowerSeries.coeff_X_pow_mul']
    rcases n with _ | _ | m
    · have hex : ∃ k : ℕ, 0 + 2 = 2 ^ (k + 1) := ⟨0, rfl⟩
      rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      dsimp only [h]; rw [_root_.PowerSeries.coeff_mk, ite_eq_left hex]
    · have hnex : ¬ ∃ k : ℕ, 1 + 2 = 2 ^ (k + 1) := by
        rintro ⟨_ | k, hk⟩
        · omega
        · have : 4 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k + 2)
          omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      dsimp only [h]; rw [_root_.PowerSeries.coeff_mk, ite_eq_right hnex]
    · rw [ite_eq_right (by omega), zero_add, ite_eq_left (by omega),
        show m + 2 - 2 = m by omega, coeff_sq_powerSeries_F2]
      dsimp only [h]
      rw [_root_.PowerSeries.coeff_mk, _root_.PowerSeries.coeff_mk]
      by_cases hm : m % 2 = 0
      · rw [ite_eq_left hm]
        have hiff : (∃ k : ℕ, m / 2 + 2 = 2 ^ (k + 1)) ↔ (∃ k : ℕ, m + 2 + 2 = 2 ^ (k + 1)) := by
          constructor
          · rintro ⟨k, hk⟩
            exact ⟨k + 1, by rw [pow_succ']; omega⟩
          · rintro ⟨_ | k, hk⟩
            · omega
            · exact ⟨k, by rw [pow_succ'] at hk; omega⟩
        by_cases h1 : ∃ k : ℕ, m / 2 + 2 = 2 ^ (k + 1)
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
      · rw [ite_eq_right hm]
        have h2 : ¬ ∃ k : ℕ, m + 2 + 2 = 2 ^ (k + 1) := by
          rintro ⟨_ | k, hk⟩
          · omega
          · have : (2 * 2 ^ (k + 1)) % 2 = 0 := Nat.mul_mod_right 2 _
            rw [← pow_succ', ← hk] at this
            omega
        rw [ite_eq_right h2]
  let zLS : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1
  let β : LaurentSeries (ZMod 2) := zLS + (1 : LaurentSeries (ZMod 2)) +
    ((_root_.PowerSeries.X * h : _root_.PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2))
  have hβ_cm1 : β.coeff (-1) = 1 := by
    have hc1 : (1 : LaurentSeries (ZMod 2)).coeff (-1) = 0 := by
      rw [← HahnSeries.single_zero_one, HahnSeries.coeff_single, ite_eq_right (by omega)]
    have hc2 :=
      coeff_coe_powerSeries_of_neg_aut (_root_.PowerSeries.X * h) (by omega : (-1 : ℤ) < 0)
    dsimp only [β, zLS]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hc1, hc2, add_zero, add_zero,
      HahnSeries.coeff_single_same]
  have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ_cm1
  have hβ_ord : β.order = -1 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by simp [hβ_cm1])) ?_
    by_contra! hlt
    have hc0 : β.coeff β.order = 0 := by
      have hc1 : (1 : LaurentSeries (ZMod 2)).coeff β.order = 0 := by
        rw [← HahnSeries.single_zero_one, HahnSeries.coeff_single, ite_eq_right (by omega)]
      have hc2 := coeff_coe_powerSeries_of_neg_aut (_root_.PowerSeries.X * h)
        (by omega : β.order < 0)
      have hcz : zLS.coeff β.order = 0 := by
        dsimp only [zLS]; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
      dsimp only [β]
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hcz, hc1, hc2, add_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hβ_ne hc0
  let Q : (ZMod 2)[X][X] :=
    Polynomial.X ^ 2 + Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C Polynomial.X
  have hQ_deg2 : Q.natDegree = 2 := by
    dsimp [Q]
    compute_degree!
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg2]
    simp [Q]
  have hQ_no_root : ∀ r : (ZMod 2)[X], r ^ 2 + Polynomial.X * r + Polynomial.X ≠ 0 := by
    intro r hr
    have hev0 := congrArg (Polynomial.eval 0) hr
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_zero, zero_mul, add_zero, sq_eq_zero_iff] at hev0
    obtain ⟨s, rfl⟩ := Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero r ▸ hev0)
    have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hr
    have h1 : ((Polynomial.X * s) ^ 2).coeff 1 = 0 := by
      rw [mul_pow, Polynomial.coeff_X_pow_mul']; simp
    have h2 : (Polynomial.X * (Polynomial.X * s)).coeff 1 = 0 := by
      rw [← mul_assoc, ← sq, Polynomial.coeff_X_pow_mul']; simp
    rw [Polynomial.coeff_add, Polynomial.coeff_add, h1, h2, Polynomial.coeff_X_one,
      Polynomial.coeff_zero] at hc1
    exact absurd hc1 (by decide)
  have hQ_irr : Irreducible Q := by
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hab; exact hQ_monic.ne_zero hab
    have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hab; exact hQ_monic.ne_zero hab
    have hdeg := Polynomial.natDegree_mul ha0 hb0
    rw [← hab, hQ_deg2] at hdeg
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hQ_monic.leadingCoeff]
    rcases (show a.natDegree = 0 ∨ b.natDegree = 0 ∨ a.natDegree = 1 from by omega) with
      ha_deg | hb_deg | ha_deg1
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
      have hlc_a : a.coeff 0 * b.leadingCoeff = 1 := by
        have := hlc; rwa [Polynomial.leadingCoeff, ha_deg] at this
      exact IsUnit.map Polynomial.C (IsUnit.of_mul_eq_one _ hlc_a)
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
      have hlc_b : a.leadingCoeff * b.coeff 0 = 1 := by
        have hlc' : a.leadingCoeff * b.coeff b.natDegree = 1 := hlc
        rwa [hb_deg] at hlc'
      exact IsUnit.map Polynomial.C (IsUnit.of_mul_eq_one_right _ hlc_b)
    · exfalso
      have hu : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
      have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
      have hc0 : a.leadingCoeff.coeff 0 ≠ 0 := fun h0 ↦ ha0 (Polynomial.leadingCoeff_eq_zero.mp
        (by rw [hc, h0, map_zero]))
      have hc1 : a.leadingCoeff.coeff 0 = 1 := by
        generalize a.leadingCoeff.coeff 0 = c at hc0 ⊢
        fin_cases c
        · exact (hc0 rfl).elim
        · rfl
      have halc : a.leadingCoeff = 1 := by rw [hc, hc1, map_one]
      have ha_eq : a = Polynomial.X + Polynomial.C (a.coeff 0) := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
        rcases k with _ | _ | k
        · simp
        · have h1 : a.coeff 1 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha_deg1]
          simp [h1, halc]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X]
      let r : (ZMod 2)[X] := a.coeff 0
      have ha_eval : Polynomial.eval r a = 0 := by
        rw [ha_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        exact CharTwo.add_self_eq_zero r
      have hQ_eval : Polynomial.eval r Q = 0 := by
        rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
      dsimp [Q] at hQ_eval
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C] at hQ_eval
      exact hQ_no_root r hQ_eval
  have hQ_beta : Polynomial.eval₂ evalZToLaurent β Q = 0 := by
    have hadd_self : ∀ u : LaurentSeries (ZMod 2), u + u = 0 := fun u ↦ by
      ext n; exact CharTwo.add_self_eq_zero (u.coeff n)
    have hzX : zLS * ((_root_.PowerSeries.X : _root_.PowerSeries (ZMod 2)) :
        LaurentSeries (ZMod 2)) = 1 := by
      dsimp [zLS]
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        HahnSeries.single_zero_one]
    have hchar2 : ∀ u v : LaurentSeries (ZMod 2), (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
      have huv : u * v + v * u = 0 := by rw [mul_comm v u]; exact hadd_self (u * v)
      calc (u + v) ^ 2 = u ^ 2 + v ^ 2 + (u * v + v * u) := by ring
        _ = u ^ 2 + v ^ 2 := by rw [huv, add_zero]
    have hβ_sq : β ^ 2 = zLS ^ 2 + 1 +
        (((_root_.PowerSeries.X ^ 2 * h ^ 2 : _root_.PowerSeries (ZMod 2)) :
          LaurentSeries (ZMod 2))) := by
      dsimp [β]
      rw [hchar2, hchar2, one_pow, ← map_pow (HahnSeries.ofPowerSeries ℤ (ZMod 2)), mul_pow]
    have hzβ : zLS * β = zLS ^ 2 + zLS + (h : LaurentSeries (ZMod 2)) := by
      dsimp [β]
      rw [mul_add, mul_add, ← sq, mul_one, map_mul, ← mul_assoc, hzX, one_mul]
    have hh_coe : (1 : LaurentSeries (ZMod 2)) +
        ((_root_.PowerSeries.X ^ 2 * h ^ 2 : _root_.PowerSeries (ZMod 2)) :
          LaurentSeries (ZMod 2)) = (h : LaurentSeries (ZMod 2)) := by
      simpa [map_add] using congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) hh_eq
    dsimp [Q]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, evalZToLaurent_X]
    change β ^ 2 + zLS * β + zLS = 0
    rw [hβ_sq, hzβ]
    calc (zLS ^ 2 + 1 + ((_root_.PowerSeries.X ^ 2 * h ^ 2 : _root_.PowerSeries (ZMod 2)) :
            LaurentSeries (ZMod 2))) + (zLS ^ 2 + zLS + (h : LaurentSeries (ZMod 2))) + zLS
        = (zLS ^ 2 + zLS ^ 2) + (zLS + zLS) +
            ((1 + ((_root_.PowerSeries.X ^ 2 * h ^ 2 : _root_.PowerSeries (ZMod 2)) :
              LaurentSeries (ZMod 2))) + (h : LaurentSeries (ZMod 2))) := by ring
      _ = 0 := by
          rw [hadd_self, hadd_self, zero_add, hh_coe, hadd_self, zero_add]
  have hS : IsSalemSeries β := by
    rw [isSalemSeries_iff]
    refine ⟨hβ_ne, by omega, Q, hQ_monic, hQ_irr, by omega, hQ_beta, ?_, ?_, 0, by omega, ?_⟩
    · rw [hQ_deg2]; simp [Q, hβ_ord]
    · intro i hi
      rw [hQ_deg2] at hi
      obtain rfl : i = 0 := by omega
      simp [Q, hβ_ord]
    · simp [Q, hβ_ord]
  exact ⟨β, hS, fun hP ↦ not_isPisotSeries_and_isSalemSeries β ⟨hP, hS⟩⟩

/-- Over `ZMod 2`, the formal Laurent series `β = z + 1/z` has positive degree (`β.order = -1`),
satisfies the universal automaticity-algebraicity equivalence (`d_β(x)` is `2`-automatic if and
only if `x` is algebraic for every `x ∈ (ZMod 2)⟦1/z⟧`), and is not integral over `(ZMod 2)[z]`
(hence neither a Pisot series nor a Salem series). -/
theorem betaExpansion_question3_counterexample :
    let β : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1 + HahnSeries.single 1 1
    β ≠ 0 ∧ β.order = -1 ∧
      (∀ x : _root_.PowerSeries (ZMod 2),
        TauCeti.IsAutomatic 2 (betaDigitPoly β x) ↔
          IsAlgebraic (RatFunc (ZMod 2)) (x : LaurentSeries (ZMod 2))) ∧
      ¬ (∃ Q : (ZMod 2)[X][X], Q.Monic ∧ Polynomial.eval₂ evalZToLaurent β Q = 0) ∧
      ¬ IsPisotSeries β ∧ ¬ IsSalemSeries β := by
  dsimp only
  let β : LaurentSeries (ZMod 2) := HahnSeries.single (-1) 1 + HahnSeries.single 1 1
  have hβ_coeff_neg1 : β.coeff (-1) = 1 := by simp [β]
  have hβ_ne : β ≠ 0 := fun h ↦ by simp [h] at hβ_coeff_neg1
  have hβ_ord : β.order = -1 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by simp [hβ_coeff_neg1])) ?_
    by_contra! hlt
    have h0 : β.coeff β.order = 0 := by
      change (HahnSeries.single (-1) (1 : ZMod 2) + HahnSeries.single 1 1).coeff β.order = 0
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right (by omega),
        HahnSeries.coeff_single, ite_eq_right (by omega), add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hβ_ne h0
  have hβ_ord_lt : β.order < 0 := by omega
  have hβ_alg : IsAlgebraic (RatFunc (ZMod 2)) β :=
    (isAlgebraic_of_isRational_laurent (LaurentSeries.isRational_single (-1) 1)).add
      (isAlgebraic_of_isRational_laurent (LaurentSeries.isRational_single 1 1))
  have h_not_int : ¬ (∃ Q : (ZMod 2)[X][X], Q.Monic ∧ Polynomial.eval₂ evalZToLaurent β Q = 0) := by
    rintro ⟨Q, hQ_monic, hQ_eval⟩
    let m : ℕ := Q.natDegree
    let R : (ZMod 2)[X] := ∑ i ∈ Finset.range (m + 1),
      Q.coeff i * Polynomial.X ^ (m - i) * (Polynomial.X ^ 2 + 1) ^ i
    have hzβ : HahnSeries.single (-1) (1 : ZMod 2) * β =
        evalZToLaurent (Polynomial.X ^ 2 + 1) := by
      dsimp only [β]
      rw [mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        map_add, map_pow, map_one, evalZToLaurent_X]
      simp [add_comm]
    have hR_eval : evalZToLaurent R =
        HahnSeries.single (-1) (1 : ZMod 2) ^ m * Polynomial.eval₂ evalZToLaurent β Q := by
      dsimp only [R]
      rw [map_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ m := by have := Finset.mem_range.mp hi; omega
      rw [map_mul, map_mul, map_pow, map_pow, evalZToLaurent_X, ← hzβ, mul_pow,
        show (HahnSeries.single (-1) (1 : ZMod 2)) ^ m =
          (HahnSeries.single (-1) (1 : ZMod 2)) ^ (m - i) *
            (HahnSeries.single (-1) (1 : ZMod 2)) ^ i by rw [← pow_add, Nat.sub_add_cancel hi_le]]
      ring
    rw [hQ_eval, mul_zero] at hR_eval
    have hR_c0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0)
      (evalZToLaurent_injective (hR_eval.trans (map_zero _).symm))
    dsimp only [R] at hR_c0
    rw [coeff_finset_sum, Polynomial.coeff_zero, Finset.sum_eq_single m] at hR_c0
    · rw [Nat.sub_self, pow_zero, mul_one, show Q.coeff m = Q.leadingCoeff from rfl,
        hQ_monic.leadingCoeff, one_mul, Polynomial.coeff_zero_eq_eval_zero] at hR_c0
      simp at hR_c0
    · intro i hi him
      have hi_lt : i < m := by have := Finset.mem_range.mp hi; omega
      rw [mul_assoc, mul_comm (Polynomial.X ^ (m - i)), ← mul_assoc, Polynomial.coeff_mul_X_pow']
      simp [show m - i ≠ 0 by omega]
    · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  have h_iii : ∀ x : _root_.PowerSeries (ZMod 2),
      TauCeti.IsAutomatic 2 (betaDigitPoly β x) ↔
        IsAlgebraic (RatFunc (ZMod 2)) (x : LaurentSeries (ZMod 2)) :=
    betaExpansion_question2 2 hβ_ne hβ_ord_lt hβ_alg
  exact ⟨hβ_ne, hβ_ord, h_iii, h_not_int,
    fun hP ↦ let ⟨Q, hQm, _, hQe, _⟩ := (isPisotSeries_iff.mp hP).2.2; h_not_int ⟨Q, hQm, hQe⟩,
    fun hS ↦ let ⟨Q, hQm, _, _, hQe, _⟩ := (isSalemSeries_iff.mp hS).2.2; h_not_int ⟨Q, hQm, hQe⟩⟩

end PowerSeries

end MainTheoremAndQuestions

end Papers.arxiv_2404_09175
