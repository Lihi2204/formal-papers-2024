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

public import Papers.arxiv_2404_09175.AutomaticAlgebraicity
public import Papers.arxiv_2404_09175.CompletionDegree

import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Computability.AutomaticSequence
import TauCeti.Computability.DFAO
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.CoefficientField
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Property B for Additively Closed Residue Systems in Completions of Global Function Fields

This module proves the characterization of Property B for additively closed complete residue
systems in completions of global function fields of prime characteristic from Section 3 of
`arXiv:2404.09175v1` ("Expansions in completions of global function fields").

## Main declarations

* `Place.hasPropertyB_iff_isAlgebraicOver_of_isAddClosed`: if `Γ` is an additively closed complete
  residue system modulo `π`, then `(Γ, π)` has Property B in base `p` if and only if `π` and every
  element of `Γ` are algebraic over `F`.

## Source correspondence

* `Place.hasPropertyB_iff_isAlgebraicOver_of_isAddClosed`: `arXiv:2404.09175v1`, Section 3,
  Theorem 3.5 (`\label{add-cls case of B}`).
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc IntermediateField
open TauCeti

namespace Papers.arxiv_2404_09175

section Helpers

private lemma eq_zero_of_forall_mem_filtration_alg {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0
  obtain ⟨N, hN⟩ := exists_nat_gt (P.completionPlace.ord z / P.completionPlace.ord π)
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have hlt : P.completionPlace.ord z < (N : ℤ) * P.completionPlace.ord π := by
    have := (Int.ediv_lt_iff_lt_mul hπ).mp hN; linarith
  omega

private lemma powerSeriesPiEmbedding_sub_sum_mem {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P : Place k F} {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (g : PowerSeries k) (N : ℕ) :
    Place.powerSeriesPiEmbedding P hπ g -
      ∑ n ∈ Finset.range N, algebraMap k P.Completion (PowerSeries.coeff n g) * π ^ n ∈
        P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
  let q : PowerSeries k := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + N) g
  have hg_decomp : g =
      (∑ n ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff n g) * PowerSeries.X ^ n) +
        PowerSeries.X ^ N * q := by
    ext n
    rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk, q]
    by_cases hn : n < N
    · rw [Finset.sum_eq_single n (fun b _ hbn ↦ by simp [Ne.symm hbn])
        (fun hmem ↦ (hmem (Finset.mem_range.mpr hn)).elim)]
      simp [hn]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have := Finset.mem_range.mp hb; simp [show n ≠ b by omega]]
      simp [not_lt.mp hn, Nat.sub_add_cancel (not_lt.mp hn)]
  have hsub : Place.powerSeriesPiEmbedding P hπ g -
      ∑ n ∈ Finset.range N, algebraMap k P.Completion (PowerSeries.coeff n g) * π ^ n =
      π ^ N * Place.powerSeriesPiEmbedding P hπ q := by
    conv_lhs => arg 1; rw [hg_decomp]
    simp only [map_add, map_sum, map_mul, map_pow, PowerSeries.C_eq_algebraMap,
      AlgHom.commutes, Place.powerSeriesPiEmbedding_X]
    simp_rw [mul_comm (π ^ _)]
    ring
  rw [hsub]
  have hq0 : Place.powerSeriesPiEmbedding P hπ q ∈ P.completionPlace.filtration 0 :=
    P.completionPlace.mem_filtration_zero_iff.mpr (Place.powerSeriesPiEmbedding_mem_integers P hπ q)
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hπN : π ^ N ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) :=
    (P.completionPlace.mem_filtration_iff_le_ord (pow_ne_zero N hπ0)).mpr
      (by rw [P.completionPlace.ord_pow])
  simpa using P.completionPlace.mul_mem_filtration hπN hq0

private lemma finrank_eq_of_semilinear_equiv {R S M N : Type*} [Field R] [Field S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (σ : R ≃+* S) (e : M ≃+ N) (hsmul : ∀ (r : R) (m : M), e (r • m) = σ r • e m) :
    Module.finrank R M = Module.finrank S N := by
  let B := Module.Free.chooseBasis R M
  have hli : LinearIndependent S (fun i ↦ e (B i)) := by
    rw [linearIndependent_iff']
    have hB := B.linearIndependent
    rw [linearIndependent_iff'] at hB
    intro s c hc i hi
    have hmap : e (∑ j ∈ s, σ.symm (c j) • B j) = 0 := by
      rw [map_sum]
      simp_rw [hsmul, σ.apply_symm_apply]
      exact hc
    have h0 := hB s (fun j ↦ σ.symm (c j)) (e.injective (hmap.trans (map_zero e).symm)) i hi
    exact σ.symm.injective (h0.trans (map_zero σ.symm).symm)
  have hsp : ⊤ ≤ Submodule.span S (Set.range fun i ↦ e (B i)) := by
    intro y _
    obtain ⟨s, hrepr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (B.span_eq.symm ▸ (Submodule.mem_top : e.symm y ∈ (⊤ : Submodule R M)))
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨{ support := s.support, toFun := fun i ↦ σ (s i),
              mem_support_toFun := fun i ↦ by simp }, ?_⟩
    have hy : e (s.sum fun i r ↦ r • B i) = y := by rw [hrepr, e.apply_symm_apply]
    rw [← hy]; change (∑ i ∈ s.support, σ (s i) • e (B i)) = e (∑ i ∈ s.support, s i • B i)
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hsmul (s i) (B i)).symm
  let B' : Module.Basis _ S N := Module.Basis.mk hli hsp
  have hrank : Cardinal.lift.{u_4} (Module.rank R M) = Cardinal.lift.{u_3} (Module.rank S N) := by
    rw [← B.mk_eq_rank'', ← B'.mk_eq_rank]
  simpa [Module.finrank] using congrArg Cardinal.toNat hrank

private lemma intermediateField_coe_sum {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) {ι : Type*} (s : Finset ι) (f : ι → E) :
    ((∑ i ∈ s, f i : E) : L) = ∑ i ∈ s, (f i : L) := map_sum E.val f s

private lemma isAutomatic_comp {k : ℕ} [NeZero k] {Δ₁ Δ₂ : Type*} {a : ℕ → Δ₁}
    (ha : TauCeti.IsAutomatic k a) (g : Δ₁ → Δ₂) : TauCeti.IsAutomatic k (fun n ↦ g (a n)) :=
  ha.map g

private lemma isAutomatic_finset_sum {k : ℕ} [NeZero k] {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) {f : ι → ℕ → M} (hf : ∀ i ∈ s, TauCeti.IsAutomatic k (f i)) :
    TauCeti.IsAutomatic k (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TauCeti.isAutomatic_const (k := k) (0 : M)
  | @insert a s ha ih =>
    have ha_aut := hf a (Finset.mem_insert_self a s)
    have hs_aut := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun n ↦ ∑ i ∈ insert a s, f i n) =
      fun n ↦ (fun p : M × M ↦ p.1 + p.2) (f a n, ∑ i ∈ s, f i n) from
        funext fun _ ↦ Finset.sum_insert ha]
    exact (ha_aut.prodMk hs_aut).map fun p ↦ p.1 + p.2

private lemma isAlgebraicOver_iff_isAlgebraic_completionEmbedding {k F : Type*} [Field k] [Field F]
    [Algebra k F] (P : Place k F) (x : P.Completion) :
    let _ : Algebra F P.Completion := P.completionEmbedding.toAlgebra
    Place.IsAlgebraicOver P x ↔ IsAlgebraic F x := by
  let _ : Algebra F P.Completion := P.completionEmbedding.toAlgebra
  rw [Place.isAlgebraicOver_iff]
  let e : F ≃+* P.completionEmbedding.fieldRange :=
    RingEquiv.ofBijective P.completionEmbedding.rangeRestrictField
      ⟨fun a b h ↦ P.completionEmbedding.injective (congrArg Subtype.val h),
        fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hcomp : (algebraMap P.completionEmbedding.fieldRange P.Completion).comp e.toRingHom =
      algebraMap F P.Completion := by
    ext y; rfl
  constructor
  · rintro ⟨R, hR_ne, hR_eval⟩
    refine ⟨R.map e.symm.toRingHom, ?_, ?_⟩
    · intro h0; apply hR_ne; refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      have hn := congrArg (fun p : F[X] ↦ p.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, map_eq_zero] at hn
      exact hn
    · have hcomp' : (algebraMap F P.Completion).comp e.symm.toRingHom =
          algebraMap P.completionEmbedding.fieldRange P.Completion := by
        ext z
        change P.completionEmbedding (e.symm z) = z.1
        have hez : e (e.symm z) = z := e.apply_symm_apply z
        exact congrArg Subtype.val hez
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp']
      exact hR_eval
  · rintro ⟨S, hS_ne, hS_eval⟩
    refine ⟨S.map e.toRingHom, ?_, ?_⟩
    · intro h0; apply hS_ne; ext n
      have hn := congrArg (fun p : (P.completionEmbedding.fieldRange)[X] ↦ p.coeff n) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, map_eq_zero] at hn
      exact hn
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hS_eval

private lemma isAlgebraicOver_iff_mem_algClosure {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (z : P.Completion) :
    Place.IsAlgebraicOver P z ↔ z ∈ Place.algClosure P :=
  (Place.isAlgebraicOver_iff (P := P) (x := z)).trans
    (Place.mem_algClosure_iff (P := P) (x := z)).symm

private def toZModPlace {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (p : ℕ) [Fact p.Prime] [CharP k p] :
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    let _ : Algebra (ZMod p) F :=
      RingHom.toAlgebra ((algebraMap k F).comp (algebraMap (ZMod p) k))
    Place (ZMod p) F :=
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) F :=
    RingHom.toAlgebra ((algebraMap k F).comp (algebraMap (ZMod p) k))
  have _ : IsScalarTower (ZMod p) k F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  { valuation := P.valuation
    valuation_surjective := P.valuation_surjective
    isTrivialOn := ⟨fun c hc ↦ by
      have hc' : algebraMap (ZMod p) k c ≠ 0 :=
        (map_ne_zero_iff (algebraMap (ZMod p) k) (algebraMap (ZMod p) k).injective).mpr hc
      rw [IsScalarTower.algebraMap_apply (ZMod p) k F c]
      exact P.isTrivialOn.1 _ hc'⟩ }

end Helpers

namespace Place

section AddClosedCase

private def AdjoinPiCarrier.{u_1} {p : ℕ} [Fact p.Prime] {F : Type u_1} [Field F]
    [Algebra (ZMod p) F] (P₀ : Place (ZMod p) F) (π : P₀.Completion) : Type u_1 :=
  Subfield.closure (Set.range P₀.completionEmbedding ∪ ({π} : Set P₀.Completion))

private noncomputable instance {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (P₀ : Place (ZMod p) F) (π : P₀.Completion) :
    Field (AdjoinPiCarrier P₀ π) :=
  inferInstanceAs
    (Field (Subfield.closure (Set.range P₀.completionEmbedding ∪ ({π} : Set P₀.Completion))))

private lemma exists_place_extension_of_isAlgebraicOver.{u_1} {p : ℕ} [Fact p.Prime]
    {F : Type u_1} [Field F] [Algebra (ZMod p) F] (P₀ : Place (ZMod p) F)
    (hF₀ : IsFunctionField (ZMod p) F) {π : P₀.Completion}
    (hπ : 0 < P₀.completionPlace.ord π) (hπ_alg : IsAlgebraicOver P₀ π) :
    ∃ (L : Type u_1) (_ : Field L) (_ : Algebra (ZMod p) L) (_ : Algebra F L)
      (_ : IsScalarTower (ZMod p) F L) (_ : FiniteDimensional F L) (_ : Algebra.IsIntegral F L)
      (w : Place (ZMod p) L) (_ : IsFunctionField (ZMod p) L)
      (π_L : L) (hw_FL : w.restrict (ZMod p) F = P₀),
      0 < w.ord π_L ∧
      Function.Surjective (P₀.completionExtension w hw_FL) ∧
      P₀.completionExtension w hw_FL π = w.completionEmbedding π_L := by
  classical
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  let S_cl : Subfield P₀.Completion :=
    Subfield.closure (Set.range P₀.completionEmbedding ∪ ({π} : Set P₀.Completion))
  let L := AdjoinPiCarrier P₀ π
  let emb_L : L →+* P₀.Completion := S_cl.subtype
  let ι_FL : F →+* L :=
    P₀.completionEmbedding.toRingHom.codRestrict S_cl.toSubring fun x ↦
      Subfield.subset_closure (Or.inl ⟨x, rfl⟩)
  let _ : Algebra F L := ι_FL.toAlgebra
  let _ : Algebra (ZMod p) L :=
    RingHom.toAlgebra ((algebraMap F L).comp (algebraMap (ZMod p) F))
  have _ : IsScalarTower (ZMod p) F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let π_L : L := (⟨π, Subfield.subset_closure (Or.inr (Set.mem_singleton π))⟩ : S_cl)
  have hπ_L_isAlg : IsAlgebraic F π_L := by
    have hπ_isAlg : @IsAlgebraic F P₀.Completion _ _ P₀.completionEmbedding.toAlgebra π :=
      (isAlgebraicOver_iff_isAlgebraic_completionEmbedding P₀ π).mp hπ_alg
    obtain ⟨Q, hQ_ne, hQ_eval⟩ := hπ_isAlg
    refine ⟨Q, hQ_ne, ?_⟩
    apply emb_L.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂ Q (algebraMap F L) emb_L π_L]
    exact hQ_eval
  let E_adj : IntermediateField F L := IntermediateField.adjoin F ({π_L} : Set L)
  have : FiniteDimensional F E_adj :=
    IntermediateField.adjoin.finiteDimensional hπ_L_isAlg.isIntegral
  have hE_adj_top : E_adj = ⊤ := by
    let S_sub : Subfield P₀.Completion :=
      { carrier := {z : P₀.Completion | ∃ hz : z ∈ S_cl, ((⟨z, hz⟩ : S_cl) : L) ∈ E_adj}
        zero_mem' := ⟨S_cl.zero_mem, E_adj.zero_mem⟩
        one_mem' := ⟨S_cl.one_mem, E_adj.one_mem⟩
        add_mem' := fun ⟨ha, haE⟩ ⟨hb, hbE⟩ ↦ ⟨S_cl.add_mem ha hb, E_adj.add_mem haE hbE⟩
        neg_mem' := fun ⟨ha, haE⟩ ↦ ⟨S_cl.neg_mem ha, E_adj.neg_mem haE⟩
        mul_mem' := fun ⟨ha, haE⟩ ⟨hb, hbE⟩ ↦ ⟨S_cl.mul_mem ha hb, E_adj.mul_mem haE hbE⟩
        inv_mem' := fun _ ⟨ha, haE⟩ ↦ ⟨S_cl.inv_mem ha, E_adj.inv_mem haE⟩ }
    have hL_le : S_cl ≤ S_sub := by
      rw [Subfield.closure_le]
      rintro z (hx | hz)
      · obtain ⟨x, rfl⟩ := hx
        refine ⟨(ι_FL x).2, ?_⟩
        exact E_adj.algebraMap_mem x
      · have hzp : z = π := Set.mem_singleton_iff.mp hz
        subst hzp
        refine ⟨π_L.2, ?_⟩
        exact IntermediateField.mem_adjoin_simple_self F π_L
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    obtain ⟨_, hzE⟩ := hL_le hz
    exact hzE
  let instFinFL : FiniteDimensional F L :=
    (LinearEquiv.ofTop E_adj.toSubmodule (by rw [hE_adj_top]; rfl)).finiteDimensional
  have : FiniteDimensional F L := instFinFL
  have hL₀ : IsFunctionField (ZMod p) L := hF₀.finite_extension
  let A_L : ValuationSubring L := P₀.completionPlace.integers.comap emb_L
  have hZMod_AL : ∀ c : ZMod p, algebraMap (ZMod p) L c ∈ A_L := fun c ↦ by
    rw [ValuationSubring.mem_comap]
    change P₀.completionEmbedding (algebraMap (ZMod p) F c) ∈ P₀.completionPlace.integers
    rw [P₀.completionEmbedding.commutes]
    exact P₀.completionPlace.algebraMap_mem_integers c
  have hAL_ne_top : A_L ≠ ⊤ := by
    intro htop
    have hinv_mem : π_L⁻¹ ∈ A_L := by rw [htop]; trivial
    rw [ValuationSubring.mem_comap, map_inv₀, P₀.completionPlace.mem_integers_iff_ord_nonneg,
      P₀.completionPlace.ord_inv] at hinv_mem
    change 0 ≤ -P₀.completionPlace.ord (emb_L π_L) at hinv_mem
    have hord_pos : 0 < P₀.completionPlace.ord (emb_L π_L) := hπ
    omega
  let w : Place (ZMod p) L := Place.ofValuationSubring hL₀ hZMod_AL hAL_ne_top
  have hw_FL : w.restrict (ZMod p) F = P₀ := by
    rw [TauCeti.Place.restrict_eq_iff_integers_le]
    intro x hx
    rw [Place.integers_ofValuationSubring, ValuationSubring.mem_comap]
    change P₀.completionEmbedding x ∈ P₀.completionPlace.integers
    rw [P₀.completionPlace.mem_integers_iff_ord_nonneg, P₀.ord_completionEmbedding]
    exact P₀.mem_integers_iff_ord_nonneg.mp hx
  let φ_Fw : P₀.Completion →+* w.Completion := P₀.completionExtension w hw_FL
  have hw_pi_pos : 0 < w.ord π_L := by
    by_contra! hle
    have hinv_int : π_L⁻¹ ∈ w.integers := by
      rw [w.mem_integers_iff_ord_nonneg, w.ord_inv]
      omega
    rw [Place.integers_ofValuationSubring, ValuationSubring.mem_comap, map_inv₀,
      P₀.completionPlace.mem_integers_iff_ord_nonneg, P₀.completionPlace.ord_inv] at hinv_int
    change 0 ≤ -P₀.completionPlace.ord (emb_L π_L) at hinv_int
    have hord_pos : 0 < P₀.completionPlace.ord (emb_L π_L) := hπ
    omega
  let e_Fw : ℕ := TauCeti.Place.ramificationIdx F w
  have he_Fw_pos : 0 < e_Fw := TauCeti.Place.ramificationIdx_pos F w
  have hφ_Fw_pi : φ_Fw π = w.completionEmbedding π_L := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_alg
      (P := w) (π := w.completionEmbedding π_L) (by rwa [w.ord_completionEmbedding]) fun N ↦ ?_)
    let M_N : ℕ := N * (w.ord π_L).toNat
    have hMN_eq : (M_N : ℤ) = (N : ℤ) * w.ord π_L := by
      change ((N * (w.ord π_L).toNat : ℕ) : ℤ) = (N : ℤ) * w.ord π_L
      rw [Nat.cast_mul]
      congr 1
      exact Int.toNat_of_nonneg (le_of_lt hw_pi_pos)
    obtain ⟨x_N, hx_N⟩ :=
      P₀.exists_sub_completionEmbedding_mem_filtration π ((M_N : ℤ) * P₀.completionPlace.ord π)
    let d_N : L := π_L - algebraMap F L x_N
    have hd_N_img : emb_L d_N = π - P₀.completionEmbedding x_N := rfl
    have hd_N_w : w.completionEmbedding d_N ∈
        w.completionPlace.filtration
          ((N : ℤ) * w.completionPlace.ord (w.completionEmbedding π_L)) := by
      rw [w.ord_completionEmbedding, ← hMN_eq]
      rcases eq_or_ne d_N 0 with hd0 | hd_ne
      · simp [hd0]
      · have h_img_ne : emb_L d_N ≠ 0 :=
          (map_ne_zero_iff emb_L emb_L.injective).mpr hd_ne
        have hle_M := (P₀.completionPlace.mem_filtration_iff_le_ord h_img_ne).mp (hd_N_img ▸ hx_N)
        have hdiv_int : (emb_L d_N) / π ^ M_N ∈ P₀.completionPlace.integers := by
          rw [P₀.completionPlace.mem_integers_iff_ord_nonneg,
            P₀.completionPlace.ord_div h_img_ne (pow_ne_zero M_N hπ0), P₀.completionPlace.ord_pow]
          omega
        have hdiv_w : d_N / π_L ^ M_N ∈ w.integers := by
          rw [Place.integers_ofValuationSubring, ValuationSubring.mem_comap, map_div₀, map_pow]
          exact hdiv_int
        have hπ_L_ne : π_L ≠ 0 := fun h0 ↦ by simp [h0] at hw_pi_pos
        rw [w.mem_integers_iff_ord_nonneg, w.ord_div hd_ne (pow_ne_zero M_N hπ_L_ne),
          w.ord_pow] at hdiv_w
        have hw_emb_ne : w.completionEmbedding d_N ≠ 0 :=
          (map_ne_zero_iff w.completionEmbedding w.completionEmbedding.injective).mpr hd_ne
        rw [w.completionPlace.mem_filtration_iff_le_ord hw_emb_ne, w.ord_completionEmbedding]
        have h1_w : (1 : ℤ) ≤ w.ord π_L := hw_pi_pos
        have hMN_nonneg : 0 ≤ (M_N : ℤ) := Nat.cast_nonneg M_N
        nlinarith
    have hφ_diff : φ_Fw (π - P₀.completionEmbedding x_N) ∈
        w.completionPlace.filtration
          ((N : ℤ) * w.completionPlace.ord (w.completionEmbedding π_L)) := by
      rw [w.ord_completionEmbedding, ← hMN_eq]
      rcases eq_or_ne (π - P₀.completionEmbedding x_N) 0 with h0 | hne
      · simp [h0]
      · have hle_M := (P₀.completionPlace.mem_filtration_iff_le_ord hne).mp hx_N
        have hφ_ne : φ_Fw (π - P₀.completionEmbedding x_N) ≠ 0 :=
          (map_ne_zero_iff φ_Fw φ_Fw.injective).mpr hne
        rw [w.completionPlace.mem_filtration_iff_le_ord hφ_ne, P₀.ord_completionExtension w hw_FL]
        have h1 : (1 : ℤ) ≤ (TauCeti.Place.ramificationIdx F w : ℤ) :=
          Nat.one_le_cast.mpr he_Fw_pos
        have h2 : (1 : ℤ) ≤ P₀.completionPlace.ord π := hπ
        have hnonneg : 0 ≤ (M_N : ℤ) := Nat.cast_nonneg M_N
        have hM_le : (M_N : ℤ) ≤ (M_N : ℤ) * P₀.completionPlace.ord π := by nlinarith
        have hord_nonneg : 0 ≤ P₀.completionPlace.ord (π - P₀.completionEmbedding x_N) := by
          linarith
        nlinarith
    have hdecomp : w.completionEmbedding π_L - φ_Fw π =
        w.completionEmbedding d_N - φ_Fw (π - P₀.completionEmbedding x_N) := by
      simp only [d_N, map_sub, φ_Fw, P₀.completionExtension_completionEmbedding]
      ring
    rw [← neg_sub, hdecomp]
    exact (w.completionPlace.filtration _).neg_mem
      ((w.completionPlace.filtration _).sub_mem hd_N_w hφ_diff)
  have hL_in_range : ∀ y : L, w.completionEmbedding y ∈ Set.range φ_Fw := by
    let φ_Lw : L →+* w.Completion := w.completionEmbedding
    let S_rng : Subfield P₀.Completion :=
      { carrier :=
          {z : P₀.Completion | ∃ hz : z ∈ S_cl, φ_Lw ((⟨z, hz⟩ : S_cl) : L) ∈ Set.range φ_Fw}
        zero_mem' := ⟨S_cl.zero_mem, ⟨0, (map_zero φ_Fw).trans (map_zero φ_Lw).symm⟩⟩
        one_mem' := ⟨S_cl.one_mem, ⟨1, (map_one φ_Fw).trans (map_one φ_Lw).symm⟩⟩
        add_mem' := fun ⟨ha, ua, hua⟩ ⟨hb, ub, hub⟩ ↦ ⟨S_cl.add_mem ha hb, ⟨ua + ub,
          (φ_Fw.map_add ua ub).trans ((congrArg₂ (· + ·) hua hub).trans (φ_Lw.map_add _ _).symm)⟩⟩
        neg_mem' := fun ⟨ha, ua, hua⟩ ↦ ⟨S_cl.neg_mem ha, ⟨-ua,
          (φ_Fw.map_neg ua).trans ((congrArg Neg.neg hua).trans (φ_Lw.map_neg _).symm)⟩⟩
        mul_mem' := fun ⟨ha, ua, hua⟩ ⟨hb, ub, hub⟩ ↦ ⟨S_cl.mul_mem ha hb, ⟨ua * ub,
          (φ_Fw.map_mul ua ub).trans ((congrArg₂ (· * ·) hua hub).trans (φ_Lw.map_mul _ _).symm)⟩⟩
        inv_mem' := fun _ ⟨ha, ua, hua⟩ ↦ ⟨S_cl.inv_mem ha, ⟨ua⁻¹,
          (map_inv₀ φ_Fw ua).trans ((congrArg Inv.inv hua).trans (map_inv₀ φ_Lw _).symm)⟩⟩ }
    have hL_le : S_cl ≤ S_rng := by
      rw [Subfield.closure_le]
      rintro z (hx | hz)
      · obtain ⟨x, rfl⟩ := hx
        refine ⟨(ι_FL x).2, ⟨P₀.completionEmbedding x, ?_⟩⟩
        change φ_Fw (P₀.completionEmbedding x) = w.completionEmbedding (algebraMap F L x)
        rw [P₀.completionExtension_completionEmbedding]
      · have hzp : z = π := Set.mem_singleton_iff.mp hz
        rw [hzp]
        exact ⟨π_L.2, ⟨π, hφ_Fw_pi⟩⟩
    rintro ⟨y, hy⟩
    obtain ⟨_, hmem⟩ := hL_le hy
    exact hmem
  have hφ_Fw_surj : Function.Surjective φ_Fw := by
    intro z
    choose u_raw hu_raw using fun k : ℕ ↦
      hL_in_range (w.exists_sub_completionEmbedding_mem_filtration z (k : ℤ)).choose
    have hz_raw : ∀ k : ℕ, z - φ_Fw (u_raw k) ∈ w.completionPlace.filtration (k : ℤ) := fun k ↦
      congrArg (z - ·) (hu_raw k) ▸
        (w.exists_sub_completionEmbedding_mem_filtration z (k : ℤ)).choose_spec
    let v : ℕ → P₀.Completion := fun N ↦ u_raw (N * e_Fw)
    have hv_cauchy : ∀ ⦃N M : ℕ⦄, N ≤ M →
        v M - v N ∈ P₀.completionPlace.filtration (N : ℤ) := by
      intro N M hNM
      rcases eq_or_ne (v M - v N) 0 with h0 | hne
      · rw [h0]
        exact (P₀.completionPlace.filtration (N : ℤ)).zero_mem
      · have hφ_ne : φ_Fw (v M - v N) ≠ 0 :=
          (map_ne_zero_iff _ φ_Fw.injective).mpr hne
        have hdiff_w : φ_Fw (v M - v N) ∈ w.completionPlace.filtration ((N * e_Fw : ℕ) : ℤ) := by
          have h1 := hz_raw (N * e_Fw)
          have h2 := w.completionPlace.filtration_antitone
            (Nat.cast_le.mpr (Nat.mul_le_mul_right e_Fw hNM)) (hz_raw (M * e_Fw))
          convert (w.completionPlace.filtration _).sub_mem h1 h2 using 1
          rw [map_sub]; ring
        have hle := (w.completionPlace.mem_filtration_iff_le_ord hφ_ne).mp hdiff_w
        rw [P₀.ord_completionExtension w hw_FL, Nat.cast_mul, mul_comm (N : ℤ) (e_Fw : ℤ)] at hle
        rw [P₀.completionPlace.mem_filtration_iff_le_ord hne]
        exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr he_Fw_pos)
    obtain ⟨u, hu⟩ := P₀.exists_forall_sub_mem_completionPlace_filtration hv_cauchy
    refine ⟨u, sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_alg
      (P := w) (π := w.completionEmbedding π_L) (by rwa [w.ord_completionEmbedding]) fun N ↦ ?_)⟩
    let K_N : ℕ := N * (w.ord π_L).toNat
    have hKN_eq : (K_N : ℤ) = (N : ℤ) * w.ord π_L := by
      dsimp [K_N]; congr 1; omega
    have h1 : φ_Fw (u_raw (K_N * e_Fw)) - z ∈ w.completionPlace.filtration (K_N : ℤ) := by
      have h1' := w.completionPlace.filtration_antitone
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right K_N he_Fw_pos)) (hz_raw (K_N * e_Fw))
      convert (w.completionPlace.filtration (K_N : ℤ)).neg_mem h1' using 1
      ring
    have h2 : φ_Fw u - φ_Fw (v K_N) ∈ w.completionPlace.filtration (K_N : ℤ) := by
      rcases eq_or_ne (u - v K_N) 0 with h0 | hne
      · simp [sub_eq_zero.mp h0]
      · have hφ_ne : φ_Fw (u - v K_N) ≠ 0 :=
          (map_ne_zero_iff _ φ_Fw.injective).mpr hne
        have hle := (P₀.completionPlace.mem_filtration_iff_le_ord hne).mp (hu K_N)
        rw [← map_sub, w.completionPlace.mem_filtration_iff_le_ord hφ_ne,
          P₀.ord_completionExtension w hw_FL]
        nlinarith [show (1 : ℤ) ≤ (e_Fw : ℤ) from Nat.one_le_cast.mpr he_Fw_pos]
    have hcomb : φ_Fw u - z =
        (φ_Fw (u_raw (K_N * e_Fw)) - z) + (φ_Fw u - φ_Fw (v K_N)) := by
      dsimp [v]; ring
    rw [w.ord_completionEmbedding, ← hKN_eq, hcomb]
    exact (w.completionPlace.filtration (K_N : ℤ)).add_mem h1 h2
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, instFinFL,
    @Algebra.IsIntegral.of_finite F L _ _ _ instFinFL,
    w, hL₀, π_L, hw_FL, hw_pi_pos, hφ_Fw_surj, hφ_Fw_pi⟩

private lemma exists_place_extension_laurent_diagram.{u} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra (ZMod p) F] (P₀ : Place (ZMod p) F)
    (hF₀ : IsFunctionField (ZMod p) F) {π : P₀.Completion}
    (hπ : 0 < P₀.completionPlace.ord π) (hπ_alg : IsAlgebraicOver P₀ π) :
    ∃ (L K_π : Type u) (_ : Field L) (_ : Algebra (ZMod p) L) (_ : Algebra F L)
      (_ : IsScalarTower (ZMod p) F L) (_ : FiniteDimensional F L)
      (_ : Algebra.IsIntegral F L) (_ : Field K_π) (_ : Algebra (ZMod p) K_π)
      (w : Place (ZMod p) L) (v_π : Place (ZMod p) K_π) (π_K : K_π)
      (hw_FL : w.restrict (ZMod p) F = P₀)
      (hv_π_pos : 0 < v_π.completionPlace.ord (v_π.completionEmbedding π_K))
      (φ_vw : v_π.Completion →+* w.Completion)
      (φ_alg_vw : algClosure v_π →+* algClosure w),
      Function.Surjective (P₀.completionExtension w hw_FL) ∧
      laurentSubfield v_π hv_π_pos = ⊤ ∧
      (ZMod p)⟮v_π.completionEmbedding π_K⟯ = v_π.completionEmbedding.fieldRange ∧
      (∀ x : algClosure v_π, (φ_alg_vw x : w.Completion) = φ_vw x.1) ∧
      (∀ t : v_π.Completion, φ_vw t ∈ algClosure w → t ∈ algClosure v_π) ∧
      Module.finrank φ_alg_vw.fieldRange (algClosure w) =
        Module.finrank φ_vw.fieldRange w.Completion ∧
      φ_vw.comp (laurentPiEmbedding v_π hv_π_pos).toRingHom =
        (P₀.completionExtension w hw_FL).comp (laurentPiEmbedding P₀ hπ).toRingHom := by
  classical
  obtain ⟨L, _, _, _, _, _, _, w, hL₀, π_L, hw_FL, hw_pi_pos, hφ_Fw_surj, hφ_Fw_pi⟩ :=
    exists_place_extension_of_isAlgebraicOver P₀ hF₀ hπ hπ_alg
  let φ_Fw : P₀.Completion →+* w.Completion := P₀.completionExtension w hw_FL
  let K_π : IntermediateField (ZMod p) L := IntermediateField.adjoin (ZMod p) ({π_L} : Set L)
  let π_K : K_π := ⟨π_L, IntermediateField.mem_adjoin_simple_self (ZMod p) π_L⟩
  have hπ_L_trans : Transcendental (ZMod p) π_L :=
    w.transcendental_of_ord_ne_zero hw_pi_pos.ne'
  let _ : FiniteDimensional K_π L := hL₀.finiteDimensional_adjoin hπ_L_trans
  let _ : Algebra.IsIntegral K_π L := Algebra.IsIntegral.of_finite K_π L
  let v_π : Place (ZMod p) K_π := w.restrict (ZMod p) K_π
  have hv_π_pos : 0 < v_π.completionPlace.ord (v_π.completionEmbedding π_K) := by
    rw [v_π.ord_completionEmbedding]
    have hr := TauCeti.Place.ord_algebraMap_restrict (ZMod p) K_π w π_K
    have hord_L : 0 < w.ord (algebraMap K_π L π_K) := hw_pi_pos
    rw [hr] at hord_L
    exact pos_of_mul_pos_right hord_L (Nat.cast_nonneg _)
  have hK_π : IsFunctionField (ZMod p) K_π := hπ_L_trans.isFunctionField_adjoin
  have hadj_K_top : (ZMod p)⟮π_K⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hmem : y ∈ IntermediateField.adjoin (ZMod p) ({π_L} : Set L) := hy
    induction hmem using IntermediateField.adjoin_induction with
    | mem z hz =>
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton π_K)
    | algebraMap c =>
      exact (IntermediateField.adjoin (ZMod p) ({π_K} : Set K_π)).algebraMap_mem c
    | add a b ha hb iha ihb =>
      exact (IntermediateField.adjoin (ZMod p) ({π_K} : Set K_π)).add_mem
        (iha ha trivial) (ihb hb trivial)
    | mul a b ha hb iha ihb =>
      exact (IntermediateField.adjoin (ZMod p) ({π_K} : Set K_π)).mul_mem
        (iha ha trivial) (ihb hb trivial)
    | inv a ha iha =>
      exact (IntermediateField.adjoin (ZMod p) ({π_K} : Set K_π)).inv_mem (iha ha trivial)
  have hadj_v_π : (ZMod p)⟮v_π.completionEmbedding π_K⟯ = v_π.completionEmbedding.fieldRange := by
    have hmap : IntermediateField.map v_π.completionEmbedding (ZMod p)⟮π_K⟯ =
        (ZMod p)⟮v_π.completionEmbedding π_K⟯ := by
      simpa [Set.image_singleton] using
        IntermediateField.adjoin_map (ZMod p) ({π_K} : Set K_π) v_π.completionEmbedding
    rw [← hmap, hadj_K_top]
    ext z
    simp [IntermediateField.mem_map, AlgHom.mem_fieldRange]
  have hfin_v_π : Module.finrank (laurentSubfield v_π hv_π_pos) v_π.Completion = 1 := by
    have hle := finrank_laurentSubfield_le_finrank_adjoin v_π hK_π
      (by rwa [← v_π.ord_completionEmbedding]) hv_π_pos
    have hfin_top : Module.finrank (ZMod p)⟮π_K⟯ K_π = 1 := by
      rw [hadj_K_top, IntermediateField.finrank_top]
    rw [hfin_top] at hle
    have hfin_pos : 0 < Module.finrank (laurentSubfield v_π hv_π_pos) v_π.Completion := by
      have := v_π.finiteDimensional_residueField hK_π
      have := v_π.residueFieldEquivCompletion.toLinearEquiv.finiteDimensional
      have : FiniteDimensional (ZMod p) (CompletionModPi v_π (v_π.completionEmbedding π_K)) :=
        v_π.completionPlace.finiteDimensional_quotient_filtration 0
          (v_π.completionPlace.ord (v_π.completionEmbedding π_K))
      have hnt : Nontrivial (CompletionModPi v_π (v_π.completionEmbedding π_K)) := by
        refine ⟨⟨residueMkCompletion v_π (v_π.completionEmbedding π_K) 1, 0, fun h0 ↦ ?_⟩⟩
        obtain ⟨u, hu, hdiff⟩ := (residueMkCompletion_eq_zero_iff v_π hv_π_pos 1).mp h0
        have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hdiff
        have hord := congrArg v_π.completionPlace.ord hdiff
        rw [Subring.coe_one, v_π.completionPlace.ord_one,
          v_π.completionPlace.ord_mul (by intro h; simp [h] at hv_π_pos) hu0] at hord
        have hu_nonneg : 0 ≤ v_π.completionPlace.ord u :=
          v_π.completionPlace.mem_integers_iff_ord_nonneg.mp hu
        omega
      rw [finrank_laurentSubfield v_π hK_π hv_π_pos, ← finrank_completionModPi v_π hK_π hv_π_pos]
      exact Module.finrank_pos
    exact le_antisymm hle hfin_pos
  have : FiniteDimensional (laurentSubfield v_π hv_π_pos) v_π.Completion :=
    Module.finite_of_finrank_pos (by omega)
  have hlaurent_v_π_top : laurentSubfield v_π hv_π_pos = ⊤ := by
    have hspan_top : Submodule.span (laurentSubfield v_π hv_π_pos) {(1 : v_π.Completion)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_singleton (one_ne_zero : (1 : v_π.Completion) ≠ 0), hfin_v_π])
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx_mem : x ∈ Submodule.span (laurentSubfield v_π hv_π_pos) {(1 : v_π.Completion)} := by
      rw [hspan_top]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_mem
    change c.1 * 1 ∈ laurentSubfield v_π hv_π_pos
    rw [mul_one]
    exact c.2
  have hcomp_vπ_w :
      (v_π.completionExtension w rfl).comp (laurentPiEmbedding v_π hv_π_pos).toRingHom =
        (laurentPiEmbedding w (by rwa [w.ord_completionEmbedding])).toRingHom := by
    refine IsFractionRing.ringHom_ext (A := PowerSeries (ZMod p)) fun g ↦ ?_
    have h1 : (v_π.completionExtension w rfl)
        (powerSeriesPiEmbedding v_π hv_π_pos g) =
        powerSeriesPiEmbedding w (by rwa [w.ord_completionEmbedding]) g := by
      refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_alg
        (P := w) (π := w.completionEmbedding π_L)
        (by rwa [w.ord_completionEmbedding]) fun N ↦ ?_)
      have hN_v := powerSeriesPiEmbedding_sub_sum_mem hv_π_pos g N
      have h_sum_map : (v_π.completionExtension w rfl)
          (∑ n ∈ Finset.range N,
            algebraMap (ZMod p) v_π.Completion (PowerSeries.coeff n g) *
              (v_π.completionEmbedding π_K) ^ n) =
          ∑ n ∈ Finset.range N,
            algebraMap (ZMod p) w.Completion (PowerSeries.coeff n g) *
              (w.completionEmbedding π_L) ^ n := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_mul, map_pow, v_π.completionExtension_algebraMap w rfl,
          v_π.completionExtension_completionEmbedding w rfl]
        rfl
      have h_in_w : (v_π.completionExtension w rfl)
          (powerSeriesPiEmbedding v_π hv_π_pos g -
            ∑ n ∈ Finset.range N,
              algebraMap (ZMod p) v_π.Completion (PowerSeries.coeff n g) *
                (v_π.completionEmbedding π_K) ^ n) ∈
          w.completionPlace.filtration
            ((N : ℤ) * w.completionPlace.ord (w.completionEmbedding π_L)) := by
        rcases eq_or_ne (powerSeriesPiEmbedding v_π hv_π_pos g -
            ∑ n ∈ Finset.range N,
              algebraMap (ZMod p) v_π.Completion (PowerSeries.coeff n g) *
                (v_π.completionEmbedding π_K) ^ n) 0 with h0 | hne
        · simp [h0]
        · have hle := (v_π.completionPlace.mem_filtration_iff_le_ord hne).mp hN_v
          have hφ_ne := (map_ne_zero_iff _ (v_π.completionExtension w rfl).injective).mpr hne
          rw [v_π.ord_completionEmbedding] at hle
          rw [w.completionPlace.mem_filtration_iff_le_ord hφ_ne,
            v_π.ord_completionExtension w rfl, w.ord_completionEmbedding,
            show w.ord π_L =
              ↑(TauCeti.Place.ramificationIdx (↥K_π) w) * v_π.ord π_K from
                TauCeti.Place.ord_algebraMap_restrict (ZMod p) (↥K_π) w π_K]
          nlinarith [show (1 : ℤ) ≤ (TauCeti.Place.ramificationIdx K_π w : ℤ) from
            Nat.one_le_cast.mpr (TauCeti.Place.ramificationIdx_pos K_π w)]
      rw [map_sub, h_sum_map] at h_in_w
      have hN_w := powerSeriesPiEmbedding_sub_sum_mem
        (P := w) (by rwa [w.ord_completionEmbedding]) g N
      convert (w.completionPlace.filtration _).sub_mem h_in_w hN_w using 1
      exact (sub_sub_sub_cancel_right _ _ _).symm
    change (v_π.completionExtension w rfl)
      (laurentPiEmbedding v_π hv_π_pos (g : LaurentSeries (ZMod p))) =
      laurentPiEmbedding w (by rwa [w.ord_completionEmbedding]) (g : LaurentSeries (ZMod p))
    rw [laurentPiEmbedding_coe_powerSeries, laurentPiEmbedding_coe_powerSeries, h1]
  have hcomp_Fw :
      φ_Fw.comp (laurentPiEmbedding P₀ hπ).toRingHom =
        (laurentPiEmbedding w (by rwa [w.ord_completionEmbedding])).toRingHom := by
    refine IsFractionRing.ringHom_ext (A := PowerSeries (ZMod p)) fun g ↦ ?_
    have h1 : φ_Fw (powerSeriesPiEmbedding P₀ hπ g) =
        powerSeriesPiEmbedding w (by rwa [w.ord_completionEmbedding]) g := by
      refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_alg
        (P := w) (π := w.completionEmbedding π_L)
        (by rwa [w.ord_completionEmbedding]) fun N ↦ ?_)
      let K_N : ℕ := N * (w.ord π_L).toNat
      have hKN_eq : (K_N : ℤ) = (N : ℤ) * w.ord π_L := by
        dsimp [K_N]; congr 1; omega
      have hN_P := powerSeriesPiEmbedding_sub_sum_mem hπ g K_N
      have h_sum_map : φ_Fw
          (∑ n ∈ Finset.range K_N,
            algebraMap (ZMod p) P₀.Completion (PowerSeries.coeff n g) * π ^ n) =
          ∑ n ∈ Finset.range K_N,
            algebraMap (ZMod p) w.Completion (PowerSeries.coeff n g) *
              (w.completionEmbedding π_L) ^ n := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_mul, map_pow, P₀.completionExtension_algebraMap w hw_FL, hφ_Fw_pi]
        rfl
      have h_in_w : φ_Fw (powerSeriesPiEmbedding P₀ hπ g -
          ∑ n ∈ Finset.range K_N,
            algebraMap (ZMod p) P₀.Completion (PowerSeries.coeff n g) * π ^ n) ∈
          w.completionPlace.filtration
            ((N : ℤ) * w.completionPlace.ord (w.completionEmbedding π_L)) := by
        rcases eq_or_ne (powerSeriesPiEmbedding P₀ hπ g -
            ∑ n ∈ Finset.range K_N,
              algebraMap (ZMod p) P₀.Completion (PowerSeries.coeff n g) * π ^ n) 0 with h0 | hne
        · simp [h0]
        · have hle := (P₀.completionPlace.mem_filtration_iff_le_ord hne).mp hN_P
          have hφ_ne := (map_ne_zero_iff _ φ_Fw.injective).mpr hne
          rw [w.completionPlace.mem_filtration_iff_le_ord hφ_ne,
            P₀.ord_completionExtension w hw_FL, w.ord_completionEmbedding, ← hKN_eq]
          set d := powerSeriesPiEmbedding P₀ hπ g -
            ∑ n ∈ Finset.range K_N,
              algebraMap (ZMod p) P₀.Completion (PowerSeries.coeff n g) * π ^ n
          have h1 : (K_N : ℤ) ≤ P₀.completionPlace.ord d := by
            calc (K_N : ℤ) = (K_N : ℤ) * 1 := (mul_one _).symm
              _ ≤ (K_N : ℤ) * P₀.completionPlace.ord π :=
                mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hπ) (Nat.cast_nonneg K_N)
              _ ≤ P₀.completionPlace.ord d := hle
          calc (K_N : ℤ) = 1 * (K_N : ℤ) := (one_mul _).symm
            _ ≤ (TauCeti.Place.ramificationIdx F w : ℤ) * P₀.completionPlace.ord d :=
              mul_le_mul
                (Nat.one_le_cast.mpr (TauCeti.Place.ramificationIdx_pos F w)) h1
                (Nat.cast_nonneg K_N) (Nat.cast_nonneg _)
      rw [map_sub, h_sum_map] at h_in_w
      have hN_w' := w.completionPlace.filtration_antitone
        (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_mul_of_pos_right N (Int.lt_toNat.mpr hw_pi_pos)))
          (by rw [w.ord_completionEmbedding]; exact hw_pi_pos.le))
        (powerSeriesPiEmbedding_sub_sum_mem
          (P := w) (by rwa [w.ord_completionEmbedding]) g K_N)
      convert (w.completionPlace.filtration _).sub_mem h_in_w hN_w' using 1
      exact (sub_sub_sub_cancel_right _ _ _).symm
    change φ_Fw (laurentPiEmbedding P₀ hπ (g : LaurentSeries (ZMod p))) =
      laurentPiEmbedding w (by rwa [w.ord_completionEmbedding]) (g : LaurentSeries (ZMod p))
    rw [laurentPiEmbedding_coe_powerSeries, laurentPiEmbedding_coe_powerSeries, h1]
  refine ⟨L, K_π, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, w, v_π, π_K, hw_FL, hv_π_pos,
    (completionExtensionAlgHom v_π w rfl).toRingHom,
    (algClosureExtensionAlgHom v_π w rfl).toRingHom,
    hφ_Fw_surj, hlaurent_v_π_top, hadj_v_π, fun x ↦ ?_,
    fun t ht ↦ mem_algClosure_of_completionExtension_mem_algClosure v_π w rfl
      (by simpa [completionExtensionAlgHom_apply] using ht),
    finrank_algClosure_eq_finrank_completion hK_π v_π w rfl, ?_⟩
  · exact (congrArg Subtype.val (algClosureExtensionAlgHom_apply v_π w rfl x)).trans
      ((coe_algClosureExtension v_π w rfl x).trans
        (completionExtensionAlgHom_apply v_π w rfl x.1).symm)
  · ext f
    change (completionExtensionAlgHom v_π w rfl) (laurentPiEmbedding v_π hv_π_pos f) =
      φ_Fw (laurentPiEmbedding P₀ hπ f)
    rw [completionExtensionAlgHom_apply]
    exact (DFunLike.congr_fun hcomp_vπ_w f).trans (DFunLike.congr_fun hcomp_Fw f).symm

private lemma isAlgebraic_of_laurentPiEmbedding_mem_algClosure {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] (P₀ : Place (ZMod p) F)
    (hF₀ : IsFunctionField (ZMod p) F) {π : P₀.Completion}
    (hπ : 0 < P₀.completionPlace.ord π) (hπ_alg : IsAlgebraicOver P₀ π)
    (f : LaurentSeries (ZMod p)) (hf_alg : laurentPiEmbedding P₀ hπ f ∈ algClosure P₀) :
    IsAlgebraic (RatFunc (ZMod p)) f := by
  classical
  obtain ⟨L, K_π, _, _, _, _, _, _, _, _, w, v_π, π_K, hw_FL, hv_π_pos, φ_vw, _,
    _, _, hadj_v_π, _, hmem_alg_v, _, hcomp_diag⟩ :=
    exists_place_extension_laurent_diagram P₀ hF₀ hπ hπ_alg
  let φ_Fw : P₀.Completion →+* w.Completion := P₀.completionExtension w hw_FL
  have hφ_alg : φ_vw (laurentPiEmbedding v_π hv_π_pos f) ∈ algClosure w := by
    have h_eq : φ_vw (laurentPiEmbedding v_π hv_π_pos f) = φ_Fw (laurentPiEmbedding P₀ hπ f) :=
      DFunLike.congr_fun hcomp_diag f
    rw [h_eq]
    exact completionExtension_mem_algClosure P₀ w hw_FL hf_alg
  have hv_alg : laurentPiEmbedding v_π hv_π_pos f ∈ algClosure v_π :=
    hmem_alg_v _ hφ_alg
  rw [mem_algClosure_iff] at hv_alg
  obtain ⟨Q, hQ_ne, hQ_eval⟩ := hv_alg
  let φ_rat : RatFunc (ZMod p) →+* v_π.completionEmbedding.fieldRange :=
    { toFun := fun r ↦ ⟨laurentPiEmbedding v_π hv_π_pos
        (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) r), by
        rw [← SetLike.mem_coe, ← hadj_v_π,
          ← image_range_ratFunc_laurentPiEmbedding v_π hv_π_pos]
        exact ⟨_, ⟨r, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [map_mul])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp [map_add]) }
  have hφ_rat_surj : Function.Surjective φ_rat := by
    rintro ⟨z, hz⟩
    rw [← SetLike.mem_coe, ← hadj_v_π,
      ← image_range_ratFunc_laurentPiEmbedding v_π hv_π_pos] at hz
    obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hz
    exact ⟨r, rfl⟩
  let e_rat_raw := RingEquiv.ofBijective φ_rat ⟨fun a b h ↦
    (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).injective
      ((laurentPiEmbedding v_π hv_π_pos).injective (congrArg Subtype.val h)), hφ_rat_surj⟩
  let e_rat : v_π.completionEmbedding.fieldRange ≃+* RatFunc (ZMod p) := e_rat_raw.symm
  refine ⟨Q.map e_rat.toRingHom, ?_, ?_⟩
  · intro h0; apply hQ_ne; refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    have hn := congrArg (fun q : (RatFunc (ZMod p))[X] ↦ q.coeff n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, map_eq_zero] at hn
    exact hn
  · apply (laurentPiEmbedding v_π hv_π_pos).injective
    rw [map_zero, ← hQ_eval, Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.eval₂_map,
      Polynomial.hom_eval₂ Q _ (laurentPiEmbedding v_π hv_π_pos).toRingHom f]
    congr 1
    ext c
    exact congrArg Subtype.val (e_rat_raw.apply_symm_apply c)

private lemma finrank_algClosure_inf_laurentSubfield {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] (P₀ : Place (ZMod p) F)
    (hF₀ : IsFunctionField (ZMod p) F) {π : P₀.Completion}
    (hπ : 0 < P₀.completionPlace.ord π) (hπ_alg : IsAlgebraicOver P₀ π) :
    Module.finrank (algClosure P₀ ⊓ laurentSubfield P₀ hπ :
      IntermediateField (ZMod p) P₀.Completion) (algClosure P₀) =
      Module.finrank (laurentSubfield P₀ hπ) P₀.Completion ∧
    ∀ f : LaurentSeries (ZMod p),
      laurentPiEmbedding P₀ hπ f ∈ algClosure P₀ → IsAlgebraic (RatFunc (ZMod p)) f := by
  classical
  obtain ⟨L, K_π, _, _, _, _, _, _, _, _, w, v_π, π_K, hw_FL, hv_π_pos, φ_vw, φ_alg_vw,
    hφ_Fw_surj, hlaurent_v_π_top, _, hcompat, hmem_alg_v, hfin_alg_vw, hcomp_diag⟩ :=
    exists_place_extension_laurent_diagram P₀ hF₀ hπ hπ_alg
  let φ_Fw : P₀.Completion →+* w.Completion := P₀.completionExtension w hw_FL
  let e_comp : P₀.Completion ≃+* w.Completion :=
    RingEquiv.ofBijective φ_Fw ⟨φ_Fw.injective, hφ_Fw_surj⟩
  have he_comp_laurent :
      ∀ z : w.Completion,
        (∃ u : P₀.Completion, u ∈ laurentSubfield P₀ hπ ∧ e_comp u = z) ↔
          z ∈ φ_vw.fieldRange := by
    intro z
    rw [RingHom.mem_fieldRange]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨f, rfl⟩ := (mem_laurentSubfield_iff P₀ hπ).mp hu
      exact ⟨laurentPiEmbedding v_π hv_π_pos f, DFunLike.congr_fun hcomp_diag f⟩
    · rintro ⟨t, rfl⟩
      have ht_mem : t ∈ laurentSubfield v_π hv_π_pos := by rw [hlaurent_v_π_top]; trivial
      obtain ⟨f, rfl⟩ := (mem_laurentSubfield_iff v_π hv_π_pos).mp ht_mem
      exact ⟨laurentPiEmbedding P₀ hπ f, (mem_laurentSubfield_iff P₀ hπ).mpr ⟨f, rfl⟩,
        (DFunLike.congr_fun hcomp_diag f).symm⟩
  obtain ⟨e_laurent_ring, he_laurent_val⟩ :
      ∃ e : laurentSubfield P₀ hπ ≃+* φ_vw.fieldRange,
        ∀ c : laurentSubfield P₀ hπ, (e c).1 = e_comp c.1 := by
    refine ⟨RingEquiv.ofBijective
      ({ toFun := fun u ↦ ⟨e_comp u.1, (he_comp_laurent _).mp ⟨u.1, u.2, rfl⟩⟩
         map_one' := Subtype.ext (map_one e_comp)
         map_mul' := fun a b ↦ Subtype.ext (map_mul e_comp a.1 b.1)
         map_zero' := Subtype.ext (map_zero e_comp)
         map_add' := fun a b ↦ Subtype.ext (map_add e_comp a.1 b.1) } :
        laurentSubfield P₀ hπ →+* φ_vw.fieldRange)
      ⟨fun a b h ↦ Subtype.ext (e_comp.injective (congrArg Subtype.val h)),
       fun ⟨z, hz⟩ ↦ by
         obtain ⟨u, hu, hu_eq⟩ := (he_comp_laurent z).mpr hz
         exact ⟨⟨u, hu⟩, Subtype.ext hu_eq⟩⟩, fun _ ↦ rfl⟩
  have hfin_vπ_w :
      Module.finrank φ_vw.fieldRange w.Completion =
        Module.finrank (laurentSubfield P₀ hπ) P₀.Completion :=
    (finrank_eq_of_semilinear_equiv e_laurent_ring e_comp.toAddEquiv fun c x ↦ by
      change e_comp (c.1 * x) = (e_laurent_ring c).1 * e_comp x
      rw [he_laurent_val, map_mul]).symm
  have hfin_alg_vπ_w :
      Module.finrank φ_alg_vw.fieldRange (algClosure w) =
        Module.finrank (laurentSubfield P₀ hπ) P₀.Completion :=
    hfin_alg_vw.trans hfin_vπ_w
  have halg_Fw_iff : ∀ u : P₀.Completion, u ∈ algClosure P₀ ↔ φ_Fw u ∈ algClosure w := fun u ↦
    ⟨completionExtension_mem_algClosure P₀ w hw_FL,
     mem_algClosure_of_completionExtension_mem_algClosure P₀ w hw_FL⟩
  let M_base : IntermediateField (ZMod p) P₀.Completion :=
    algClosure P₀ ⊓ laurentSubfield P₀ hπ
  have he_comp_M_base :
      ∀ z : algClosure w,
        (∃ u : P₀.Completion, u ∈ M_base ∧ e_comp u = z.1) ↔
          z ∈ φ_alg_vw.fieldRange := by
    intro z
    rw [RingHom.mem_fieldRange]
    constructor
    · rintro ⟨u, ⟨hu_alg, hu_laur⟩, hu_eq⟩
      obtain ⟨t, ht_eq⟩ := (he_comp_laurent (e_comp u)).mp ⟨u, hu_laur, rfl⟩
      have hφu_alg : φ_Fw u ∈ algClosure w := (halg_Fw_iff u).mp hu_alg
      have ht_alg : t ∈ algClosure v_π := hmem_alg_v t (ht_eq ▸ hφu_alg)
      exact ⟨⟨t, ht_alg⟩, Subtype.ext ((hcompat ⟨t, ht_alg⟩).trans (ht_eq.trans hu_eq))⟩
    · rintro ⟨t, rfl⟩
      have hz_alg_w : φ_vw t.1 ∈ algClosure w := (hcompat t) ▸ (φ_alg_vw t).2
      have hz_laur_w : φ_vw t.1 ∈ φ_vw.fieldRange := RingHom.mem_fieldRange.mpr ⟨t.1, rfl⟩
      obtain ⟨u, hu_eq⟩ := hφ_Fw_surj (φ_vw t.1)
      have hu_alg : u ∈ algClosure P₀ := (halg_Fw_iff u).mpr (by rwa [hu_eq])
      have hu_laur : u ∈ laurentSubfield P₀ hπ := by
        have hz_laur_u : e_comp u ∈ φ_vw.fieldRange := by
          change φ_Fw u ∈ φ_vw.fieldRange
          rwa [hu_eq]
        obtain ⟨u', hu', hu'_eq⟩ := (he_comp_laurent (e_comp u)).mpr hz_laur_u
        exact (e_comp.injective hu'_eq) ▸ hu'
      exact ⟨u, ⟨hu_alg, hu_laur⟩, hu_eq.trans (hcompat t).symm⟩
  obtain ⟨e_M_ring, he_M_val⟩ :
      ∃ e : M_base ≃+* φ_alg_vw.fieldRange,
        ∀ c : M_base, (e c).1.1 = e_comp c.1 := by
    refine ⟨RingEquiv.ofBijective
      ({ toFun := fun u ↦ ⟨⟨e_comp u.1, (halg_Fw_iff u.1).mp u.2.1⟩,
          (he_comp_M_base _).mp ⟨u.1, u.2, rfl⟩⟩
         map_one' := Subtype.ext (Subtype.ext (map_one e_comp))
         map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul e_comp a.1 b.1))
         map_zero' := Subtype.ext (Subtype.ext (map_zero e_comp))
         map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add e_comp a.1 b.1)) } :
        M_base →+* φ_alg_vw.fieldRange)
      ⟨fun a b h ↦ Subtype.ext (e_comp.injective (congrArg (fun x ↦ x.1.1) h)),
       fun ⟨z, hz⟩ ↦ by
         obtain ⟨u, hu, hu_eq⟩ := (he_comp_M_base z).mpr hz
         exact ⟨⟨u, hu⟩, Subtype.ext (Subtype.ext hu_eq)⟩⟩, fun _ ↦ rfl⟩
  obtain ⟨e_alg_add, he_alg_val⟩ :
      ∃ e : algClosure P₀ ≃+ algClosure w, ∀ u : algClosure P₀, (e u).1 = e_comp u.1 := by
    refine ⟨{ toFun := fun u ↦ ⟨e_comp u.1, (halg_Fw_iff u.1).mp u.2⟩
              invFun := fun z ↦ ⟨e_comp.symm z.1, (halg_Fw_iff _).mpr (by
                rw [show φ_Fw (e_comp.symm z.1) = e_comp (e_comp.symm z.1) from rfl,
                  e_comp.apply_symm_apply]
                exact z.2)⟩
              left_inv := fun u ↦ Subtype.ext (e_comp.left_inv u.1)
              right_inv := fun z ↦ Subtype.ext (e_comp.right_inv z.1)
              map_add' := fun u₁ u₂ ↦ Subtype.ext (e_comp.map_add u₁.1 u₂.1) }, fun _ ↦ rfl⟩
  have hfin_alg_eq : Module.finrank M_base (algClosure P₀) =
      Module.finrank φ_alg_vw.fieldRange (algClosure w) :=
    finrank_eq_of_semilinear_equiv e_M_ring e_alg_add fun c u ↦ Subtype.ext (by
      rw [he_alg_val]
      change e_comp (c.1 * u.1) = (e_M_ring c).1.1 * (e_alg_add u).1
      rw [he_alg_val, he_M_val, map_mul])
  exact ⟨by rw [hfin_alg_eq, hfin_alg_vπ_w],
    isAlgebraic_of_laurentPiEmbedding_mem_algClosure P₀ hF₀ hπ hπ_alg⟩

private theorem hasPropertyB_of_isAlgebraicOver_prime {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] (P₀ : Place (ZMod p) F)
    (hF₀ : IsFunctionField (ZMod p) F) {Γ : Set P₀.Completion} {π : P₀.Completion}
    (hπ : 0 < P₀.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P₀ Γ π)
    (hΓ_add : Set.IsAddClosed Γ)
    (hπ_alg : IsAlgebraicOver P₀ π) (hΓ_alg : ∀ γ ∈ Γ, IsAlgebraicOver P₀ γ) :
    HasPropertyB P₀ p Γ π := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hΓ_uniq := ((isCompleteResidueSystem_def P₀ Γ π).mp hΓ).2
  obtain ⟨γ_init, ⟨hγ_init, -⟩, -⟩ := hΓ_uniq 0 (zero_mem _)
  obtain ⟨W, hW_eq⟩ : ∃ W : Submodule (ZMod p) P₀.Completion, (W : Set P₀.Completion) = Γ :=
    (Set.isAddClosed_iff_exists_submodule (V := P₀.Completion) ⟨γ_init, hγ_init⟩).mp hΓ_add
  have h0_mem : (0 : P₀.Completion) ∈ Γ := hW_eq ▸ W.zero_mem
  have hW_fin : Finite W := Set.finite_coe_iff.mp (hW_eq ▸ hΓ.finite hF₀ hπ)
  have : FiniteDimensional (ZMod p) W := inferInstance
  let B := Module.finBasis (ZMod p) W
  let ι := Fin (Module.finrank (ZMod p) W)
  let α : ι → P₀.completionPlace.integers := fun i ↦
    ⟨(B i : P₀.Completion), hΓ.subset_integers (hW_eq ▸ (B i).2)⟩
  have hli_α : LinearIndependent (ZMod p) fun i ↦ residueMkCompletion P₀ π (α i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w_sum : W := ∑ i : ι, c i • B i
    have hw_in_Γ : (w_sum : P₀.Completion) ∈ Γ := hW_eq ▸ w_sum.2
    have hres0 : residueMkCompletion P₀ π
        ⟨(w_sum : P₀.Completion), hΓ.subset_integers hw_in_Γ⟩ = 0 := by
      have hsum_eq :
          (⟨(w_sum : P₀.Completion), hΓ.subset_integers hw_in_Γ⟩ : P₀.completionPlace.integers) =
            ∑ i : ι, ⟨algebraMap (ZMod p) P₀.Completion (c i),
              P₀.completionPlace.algebraMap_mem_integers _⟩ * α i := by
        ext; simp [w_sum, α, Algebra.smul_def]
      rw [hsum_eq, ← residueMkCompletion_sum]; exact hc
    obtain ⟨u, hu, hdiff⟩ := (residueMkCompletion_eq_zero_iff P₀ hπ _).mp hres0
    have hw0 : (w_sum : P₀.Completion) = 0 :=
      (hΓ_uniq 0 (zero_mem _)).unique
        ⟨hw_in_Γ, -u, neg_mem hu, by
          have hd : (w_sum : P₀.Completion) = π * u := hdiff
          rw [zero_sub, mul_neg, ← hd]⟩
        ⟨h0_mem, 0, zero_mem _, by simp⟩
    exact Fintype.linearIndependent_iff.mp B.linearIndependent c (Subtype.ext hw0)
  have hsp_α :
      Submodule.span (ZMod p) (Set.range fun i ↦ residueMkCompletion P₀ π (α i)) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨y_sub, rfl⟩ := residueMkCompletion_surjective π q
    obtain ⟨γ, ⟨hγ_mem, u, hu, hdiff⟩, -⟩ := hΓ_uniq y_sub.1 y_sub.2
    let γ_W : W := ⟨γ, by rw [← SetLike.mem_coe, hW_eq]; exact hγ_mem⟩
    have hrepr := B.sum_repr γ_W
    have hres_eq : residueMkCompletion P₀ π y_sub =
        ∑ i : ι, B.repr γ_W i • residueMkCompletion P₀ π (α i) := by
      rw [residueMkCompletion_sum]
      have hsum_val :
          (⟨γ, hΓ.subset_integers hγ_mem⟩ : P₀.completionPlace.integers) =
            ∑ i : ι, ⟨algebraMap (ZMod p) P₀.Completion (B.repr γ_W i),
              P₀.completionPlace.algebraMap_mem_integers _⟩ * α i := by
        ext
        have hv := congrArg Subtype.val hrepr
        rw [Submodule.coe_sum] at hv
        simpa [γ_W, α, Algebra.smul_def] using hv.symm
      rw [← hsum_val, ← sub_eq_zero, ← residueMkCompletion_sub,
        residueMkCompletion_eq_zero_iff P₀ hπ]
      exact ⟨u, hu, hdiff⟩
    rw [hres_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B_mod : Module.Basis ι (ZMod p) (CompletionModPi P₀ π) :=
    Module.Basis.mk hli_α (le_of_eq hsp_α.symm)
  have hcard_laurent : Fintype.card ι = Module.finrank (laurentSubfield P₀ hπ) P₀.Completion := by
    rw [← Module.finrank_eq_card_basis B_mod, finrank_completionModPi P₀ hF₀ hπ,
      ← finrank_laurentSubfield P₀ hF₀ hπ]
  let M_base : IntermediateField (ZMod p) P₀.Completion :=
    algClosure P₀ ⊓ laurentSubfield P₀ hπ
  obtain ⟨hfin_inf_eq, h_laurent_alg⟩ :=
    finrank_algClosure_inf_laurentSubfield P₀ hF₀ hπ hπ_alg
  have hfin_M_base : Module.finrank M_base (algClosure P₀) = Fintype.card ι := by
    rw [hfin_inf_eq, ← hcard_laurent]
  have hα_alg : ∀ i : ι, (α i : P₀.Completion) ∈ algClosure P₀ := fun i ↦
    (isAlgebraicOver_iff_mem_algClosure P₀ _).mp (hΓ_alg _ (hW_eq ▸ (B i).2))
  let α_alg : ι → algClosure P₀ := fun i ↦ ⟨(α i : P₀.Completion), hα_alg i⟩
  have hli_M_base : LinearIndependent M_base α_alg := by
    have hli_L := linearIndependent_laurentPiEmbedding P₀ hπ hli_α
    rw [Fintype.linearIndependent_iff] at hli_L ⊢
    intro c hc
    have hc' : ∑ i : ι,
        (⟨(c i).1, (c i).2.2⟩ : laurentSubfield P₀ hπ) • (α i : P₀.Completion) = 0 := by
      have hv := congrArg Subtype.val hc
      rwa [intermediateField_coe_sum] at hv
    have h0 := hli_L (fun i ↦ ⟨(c i).1, (c i).2.2⟩) hc'
    intro i
    exact Subtype.ext (congrArg (Subtype.val : laurentSubfield P₀ hπ → P₀.Completion) (h0 i))
  have instFreeM : Module.Free M_base (algClosure P₀) :=
    @Module.Free.of_divisionRing M_base (algClosure P₀)
      (inferInstanceAs (DivisionRing M_base)) _ Algebra.toModule
  let instFinM : @FiniteDimensional M_base (algClosure P₀) _ _ Algebra.toModule :=
    @Module.finite_of_finrank_pos M_base (algClosure P₀) _ _ Algebra.toModule
      instFreeM inferInstance (by
      rw [hfin_M_base, hcard_laurent, finrank_laurentSubfield P₀ hF₀ hπ]
      exact Nat.mul_pos (Int.lt_toNat.mpr hπ)
        (TauCeti.Place.one_le_degree_of_isFunctionField P₀ hF₀))
  have hsp_M_base : Submodule.span M_base (Set.range α_alg) = ⊤ :=
    @Submodule.eq_top_of_finrank_eq M_base (algClosure P₀) _ _ Algebra.toModule instFinM _
      ((finrank_span_eq_card hli_M_base).trans hfin_M_base.symm)
  let B_alg : Module.Basis ι M_base (algClosure P₀) :=
    Module.Basis.mk hli_M_base (le_of_eq hsp_M_base.symm)
  rw [hasPropertyB_iff_forall_isExpansionFrom hF₀ hπ hΓ]
  intro x m a ha
  refine ⟨fun hx_alg ↦ ?_,
    isAlgebraicOver_of_isAutomatic_expansionSeqFrom P₀ hF₀ hπ hΓ hπ_alg hΓ_alg ha⟩
  have ha_W : ∀ n : ℕ, a n ∈ W := fun n ↦ by
    rw [← SetLike.mem_coe, hW_eq]
    exact ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers).mp ha).1 n
  let y : P₀.Completion := π ^ (-m) * x
  let y_alg : algClosure P₀ :=
    ⟨y, (isAlgebraicOver_iff_mem_algClosure P₀ _).mp ((hπ_alg.zpow (-m)).mul hx_alg)⟩
  let c_coeff : ℕ → ι → ZMod p := fun n i ↦ B.repr ⟨a n, ha_W n⟩ i
  let f_ps : ι → PowerSeries (ZMod p) := fun i ↦ PowerSeries.mk fun n ↦ c_coeff n i
  have ha_expand : ∀ n : ℕ, a n = ∑ i : ι,
      algebraMap (ZMod p) P₀.Completion (c_coeff n i) * (α i : P₀.Completion) := fun n ↦ by
    have hr := congrArg Subtype.val (B.sum_repr ⟨a n, ha_W n⟩)
    rw [Submodule.coe_sum] at hr; exact hr.symm
  have hy_series : y = ∑ i : ι,
      laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)) * (α i : P₀.Completion) := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_alg hπ fun N ↦ ?_)
    have hyN : y - ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) ∈
        P₀.completionPlace.filtration ((N : ℤ) * P₀.completionPlace.ord π) := by
      have hπm := P₀.completionPlace.mem_filtration_ord (π ^ (-m))
      rw [P₀.completionPlace.ord_zpow] at hπm
      have hmul := P₀.completionPlace.mul_mem_filtration hπm
        (ha.sub_sum_mem hπ hΓ.subset_integers N)
      rw [show (-m) * P₀.completionPlace.ord π + (m + (N : ℤ)) * P₀.completionPlace.ord π =
        (N : ℤ) * P₀.completionPlace.ord π by ring] at hmul
      convert hmul using 1; rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_assoc, mul_comm (π ^ (-m)) (a n), mul_assoc (a n), ← zpow_add₀ hπ0]
      congr 2; ring
    have hsum_id : ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ) =
        ∑ i : ι, (∑ n ∈ Finset.range N,
          algebraMap (ZMod p) P₀.Completion (c_coeff n i) * π ^ n) * (α i : P₀.Completion) := by
      simp_rw [ha_expand, Finset.sum_mul, zpow_natCast]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    have htail : (∑ i : ι, (∑ n ∈ Finset.range N,
        algebraMap (ZMod p) P₀.Completion (c_coeff n i) * π ^ n) * (α i : P₀.Completion)) -
        ∑ i : ι, laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)) *
          (α i : P₀.Completion) ∈
          P₀.completionPlace.filtration ((N : ℤ) * P₀.completionPlace.ord π) := by
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← sub_mul, laurentPiEmbedding_coe_powerSeries,
        ← neg_sub (powerSeriesPiEmbedding P₀ hπ (f_ps i)), neg_mul]
      refine (P₀.completionPlace.filtration _).neg_mem ?_
      have hmul := P₀.completionPlace.mul_mem_filtration
        (powerSeriesPiEmbedding_sub_sum_mem (P := P₀) hπ (f_ps i) N)
        (P₀.completionPlace.mem_filtration_zero_iff.mpr (α i).2)
      rw [add_zero] at hmul; simpa [f_ps] using hmul
    rw [show y - ∑ i : ι, laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)) *
          (α i : P₀.Completion) =
        (y - ∑ n ∈ Finset.range N, a n * π ^ (n : ℤ)) +
          ((∑ i : ι, (∑ n ∈ Finset.range N,
            algebraMap (ZMod p) P₀.Completion (c_coeff n i) * π ^ n) * (α i : P₀.Completion)) -
            ∑ i : ι, laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)) *
              (α i : P₀.Completion)) by rw [← hsum_id]; ring]
    exact (P₀.completionPlace.filtration _).add_mem hyN htail
  have hy_alg_eq : y = ∑ i : ι, (B_alg.repr y_alg i : P₀.Completion) * (α i : P₀.Completion) := by
    have hv := congrArg Subtype.val (B_alg.sum_repr y_alg)
    rw [intermediateField_coe_sum] at hv
    simp only [B_alg, Module.Basis.mk_apply, α_alg] at hv
    exact hv.symm
  have hli_L := linearIndependent_laurentPiEmbedding P₀ hπ hli_α
  rw [Fintype.linearIndependent_iff] at hli_L
  have hcoeff_eq : ∀ i : ι,
      (⟨laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)),
        (mem_laurentSubfield_iff P₀ hπ).mpr ⟨_, rfl⟩⟩ : laurentSubfield P₀ hπ) =
        ⟨(B_alg.repr y_alg i : P₀.Completion), (B_alg.repr y_alg i).2.2⟩ := by
    have hdiff_zero : ∑ i : ι,
        ((⟨laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)),
           (mem_laurentSubfield_iff P₀ hπ).mpr ⟨_, rfl⟩⟩ : laurentSubfield P₀ hπ) -
          ⟨(B_alg.repr y_alg i : P₀.Completion), (B_alg.repr y_alg i).2.2⟩) •
          (α i : P₀.Completion) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      change (∑ i : ι, laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)) *
        (α i : P₀.Completion)) -
        ∑ i : ι, (B_alg.repr y_alg i : P₀.Completion) * (α i : P₀.Completion) = 0
      rw [← hy_series, ← hy_alg_eq, sub_self]
    intro i
    exact sub_eq_zero.mp (hli_L _ hdiff_zero i)
  have hc_aut : ∀ i : ι, TauCeti.IsAutomatic p (fun n ↦ c_coeff n i) := by
    intro i
    have himg_alg : laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)) ∈ algClosure P₀ := by
      have heq := congrArg (Subtype.val : laurentSubfield P₀ hπ → P₀.Completion) (hcoeff_eq i)
      change laurentPiEmbedding P₀ hπ (f_ps i : LaurentSeries (ZMod p)) =
        (B_alg.repr y_alg i : P₀.Completion) at heq
      rw [heq]; exact (B_alg.repr y_alg i).2.1
    have hf_alg_rat := h_laurent_alg _ himg_alg
    rw [LaurentSeries.isAlgebraic_ratFunc_iff_polynomial] at hf_alg_rat
    have hps_alg : IsAlgebraic (ZMod p)[X] (f_ps i) := by
      obtain ⟨Q, hQ_ne, hQ_eval⟩ := hf_alg_rat
      refine ⟨Q, hQ_ne, ?_⟩
      have hzero_ls : ((Polynomial.aeval (f_ps i) Q : PowerSeries (ZMod p)) :
          LaurentSeries (ZMod p)) = 0 := by
        have hcomp_ls : (HahnSeries.ofPowerSeries ℤ (ZMod p)).comp
            (algebraMap (ZMod p)[X] (PowerSeries (ZMod p))) =
            algebraMap (ZMod p)[X] (LaurentSeries (ZMod p)) := rfl
        have hev : ((Polynomial.aeval (f_ps i) Q : PowerSeries (ZMod p)) :
            LaurentSeries (ZMod p)) =
            Polynomial.aeval (f_ps i : LaurentSeries (ZMod p)) Q := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def, ← hcomp_ls]
          exact Polynomial.hom_eval₂ Q (algebraMap (ZMod p)[X] (PowerSeries (ZMod p)))
            (HahnSeries.ofPowerSeries ℤ (ZMod p)) (f_ps i)
        rw [hev, hQ_eval]
      ext n
      simpa using congrArg (fun s : LaurentSeries (ZMod p) ↦ s.coeff (n : ℤ)) hzero_ls
    rw [PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff p] at hps_alg
    simpa [f_ps] using hps_alg
  change TauCeti.IsAutomatic p (fun n ↦ a n)
  rw [show (fun n : ℕ ↦ a n) = fun n : ℕ ↦
      ∑ i : ι, algebraMap (ZMod p) P₀.Completion (c_coeff n i) * (α i : P₀.Completion) from
    funext ha_expand]
  exact isAutomatic_finset_sum Finset.univ fun i _ ↦
    isAutomatic_comp (hc_aut i) fun c : ZMod p ↦
      algebraMap (ZMod p) P₀.Completion c * (α i : P₀.Completion)

/-- Let `F` be a global function field of prime characteristic `p` over a finite field `k`, `P` a
place of `F / k`, `π ∈ P.Completion` with `0 < P.completionPlace.ord π`, and `Γ` a complete
residue system modulo `π`. If `Γ` is additively closed, then `(Γ, π)` has Property B in base `p`
if and only if `π` and every element of `Γ` are algebraic over `F`. -/
theorem hasPropertyB_iff_isAlgebraicOver_of_isAddClosed {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (P : Place k F) {p : ℕ} [Fact p.Prime] [CharP k p]
    (hF : IsFunctionField k F) {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    (hΓ_add : Set.IsAddClosed Γ) :
    HasPropertyB P p Γ π ↔ IsAlgebraicOver P π ∧ ∀ γ ∈ Γ, IsAlgebraicOver P γ := by
  refine ⟨isAlgebraicOver_pi_and_mem_of_hasPropertyB hF hπ hΓ, ?_⟩
  rintro ⟨hπ_alg, hΓ_alg⟩
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) F := RingHom.toAlgebra ((algebraMap k F).comp (algebraMap (ZMod p) k))
  have _ : IsScalarTower (ZMod p) k F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hF₀ : IsFunctionField (ZMod p) F := hF.of_finiteDimensional
  let P₀ : Place (ZMod p) F := toZModPlace P p
  let e₀ : P.Completion ≃+* P₀.Completion :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have h_ord_eq : ∀ z : P.Completion, P₀.completionPlace.ord (e₀ z) = P.completionPlace.ord z :=
    fun _ ↦ by simp [Place.ord_def, Place.completionPlace_valuation]; rfl
  have h_int_eq : ∀ z : P.Completion,
      e₀ z ∈ P₀.completionPlace.integers ↔ z ∈ P.completionPlace.integers := fun z ↦ by
    rw [P₀.completionPlace.mem_integers_iff_ord_nonneg,
      P.completionPlace.mem_integers_iff_ord_nonneg, h_ord_eq]
  have hπ₀ : 0 < P₀.completionPlace.ord (e₀ π) := by rwa [h_ord_eq]
  have hΓ₀ : IsCompleteResidueSystem P₀ (e₀ '' Γ) (e₀ π) := by
    rw [isCompleteResidueSystem_def] at hΓ ⊢
    refine ⟨by rintro _ ⟨γ, hγ, rfl⟩; exact (h_int_eq γ).mpr (hΓ.1 hγ), fun x hx ↦ ?_⟩
    obtain ⟨γ, ⟨hγ_mem, u, hu, hdiff⟩, huniq⟩ :=
      hΓ.2 (e₀.symm x) ((h_int_eq (e₀.symm x)).mp (by simpa [e₀] using hx))
    refine ⟨e₀ γ, ⟨⟨γ, hγ_mem, rfl⟩, e₀ u, (h_int_eq u).mpr hu,
      by simpa [map_sub, map_mul] using congrArg e₀ hdiff⟩, ?_⟩
    rintro _ ⟨⟨γ', hγ', rfl⟩, u', hu', hdiff'⟩
    have hd' := congrArg e₀.symm hdiff'
    simp only [map_sub, map_mul, RingEquiv.symm_apply_apply] at hd'
    exact congrArg e₀
      (huniq γ' ⟨hγ', e₀.symm u', (h_int_eq (e₀.symm u')).mp (by simpa [e₀] using hu'), hd'⟩)
  have hΓ₀_add : Set.IsAddClosed (e₀ '' Γ) := by
    rw [Set.isAddClosed_iff] at hΓ_add ⊢
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, hΓ_add ha hb, map_add e₀ a b⟩
  have halg_iff : ∀ z : P.Completion, IsAlgebraicOver P z ↔ IsAlgebraicOver P₀ (e₀ z) := by
    intro z
    let _ : Algebra F P.Completion := P.completionEmbedding.toAlgebra
    let _ : Algebra F P₀.Completion := P₀.completionEmbedding.toAlgebra
    let e_alg : P.Completion ≃ₐ[F] P₀.Completion :=
      { toRingEquiv := e₀, commutes' := fun x ↦ by
          change P.completionEmbedding x = P₀.completionEmbedding x
          rw [P.completionEmbedding_apply, P₀.completionEmbedding_apply]; rfl }
    exact (isAlgebraicOver_iff_isAlgebraic_completionEmbedding P z).trans
      ((isAlgebraic_algHom_iff e_alg.toAlgHom e_alg.injective).symm.trans
        (isAlgebraicOver_iff_isAlgebraic_completionEmbedding P₀ (e₀ z)).symm)
  have h := hasPropertyB_of_isAlgebraicOver_prime P₀ hF₀ hπ₀ hΓ₀ hΓ₀_add
    ((halg_iff π).mp hπ_alg) (by rintro _ ⟨γ, hγ, rfl⟩; exact (halg_iff γ).mp (hΓ_alg γ hγ))
  rw [hasPropertyB_iff_forall_isExpansionFrom hF hπ hΓ]
  intro x m a ha
  have ha₀ : IsExpansionFrom P₀ (e₀ '' Γ) (e₀ π) m (e₀ x) (fun n ↦ e₀ (a n)) := by
    rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ₀ hΓ₀.subset_integers]
    rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers] at ha
    refine ⟨fun n ↦ ⟨a n, ha.1 n, rfl⟩, fun N ↦ ?_⟩
    have hrem : e₀ x - ∑ n ∈ Finset.range N, e₀ (a n) * (e₀ π) ^ (m + (n : ℤ)) =
        e₀ (x - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) := by
      simp [map_sub, map_sum, map_mul, map_zpow₀]
    rw [hrem]
    rcases eq_or_ne (x - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) 0 with h0 | hne
    · rw [h0, map_zero]; exact (P₀.completionPlace.filtration _).zero_mem
    · have hle := (P.completionPlace.mem_filtration_iff_le_ord hne).mp (ha.2 N)
      rw [P₀.completionPlace.mem_filtration_iff_le_ord (map_ne_zero_iff e₀ e₀.injective |>.mpr hne),
        h_ord_eq, h_ord_eq]
      exact hle
  have hiff₀ := (hasPropertyB_iff_forall_isExpansionFrom hF₀ hπ₀ hΓ₀).mp h (e₀ x) m
    (fun n ↦ e₀ (a n)) ha₀
  exact (halg_iff x).trans (hiff₀.trans ⟨fun h_aut ↦ isAutomatic_comp h_aut e₀.symm,
    fun h_aut ↦ by simpa [RingEquiv.symm_apply_apply] using isAutomatic_comp h_aut e₀⟩)

end AddClosedCase

end Place

end Papers.arxiv_2404_09175
