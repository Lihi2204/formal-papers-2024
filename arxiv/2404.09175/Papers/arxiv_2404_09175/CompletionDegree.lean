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

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Papers.arxiv_2404_09175.LocalAlgClosure
public import TauCeti.FieldTheory.FunctionField.Basic

import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.FieldTheory.SeparableClosure
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.CoefficientField
import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Cartier
import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.RingTheory.PowerSeries.Cartier

/-!
# Completion Algebraic-Closure Degree for Global Function Fields

This module proves the purely inseparable prime-degree case and the general local-algebraic-closure
degree identity `[L^a : K^a] = [L_w : K_v]` for finite extensions of global function fields of
prime characteristic from Section 3 of `arXiv:2404.09175v1` ("Expansions in completions of global
function fields").

## Main declarations

* `Place.finrank_algClosure_eq_of_purelyInseparable_prime`:
  `[L^a : K^a] = p` and `[L_w : K_v] = p` for purely inseparable extensions of prime degree `p`
  between global function fields of characteristic `p`.
* `Place.finrank_algClosure_eq_finrank_completion`: `[L^a : K^a] = [L_w : K_v]` for every finite
  extension of global function fields of characteristic `p`.
* `Place.finrank_algClosure_eq_finrank_completion_algebra`: direct algebra-degree form of
  `[L^a : K^a] = [L_w : K_v]` with respect to `Place.algClosureExtensionAlgebra` and
  `Place.completionExtensionAlgebra`.

## Source correspondence

* `Place.finrank_algClosure_eq_of_purelyInseparable_prime`: `arXiv:2404.09175v1`, Section 3,
  Lemma 3.7 (`\label{inseparable case}`).
* `Place.finrank_algClosure_eq_finrank_completion` and
  `Place.finrank_algClosure_eq_finrank_completion_algebra`: `arXiv:2404.09175v1`, Section 3,
  Theorem 3.4 (`\label{ext deg of alg cls}`).
-/

public section

open scoped WithZero LaurentSeries PowerSeries IntermediateField Polynomial

namespace Papers.arxiv_2404_09175

namespace Place

open TauCeti (Place IsFunctionField)

section PurelyInseparablePrime

private theorem algebraMap_polynomial_C_laurentSeries {κ : Type*} [Field κ] (a : κ) :
    algebraMap κ[X] κ⸨X⸩ (Polynomial.C a) = algebraMap κ κ⸨X⸩ a := by
  rw [IsScalarTower.algebraMap_apply κ[X] κ⟦X⟧ κ⸨X⸩, PowerSeries.algebraMap_apply']
  have hc : (PowerSeries.map (algebraMap κ κ) (Polynomial.C a : κ[X]) : κ⟦X⟧) =
      PowerSeries.C a := by
    ext n; simp
  change (HahnSeries.ofPowerSeries ℤ κ)
    (PowerSeries.map (algebraMap κ κ) (Polynomial.C a : κ[X])) = _
  rw [hc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq]

private theorem algebraMap_polynomial_X_laurentSeries {κ : Type*} [Field κ] :
    algebraMap κ[X] κ⸨X⸩ Polynomial.X = HahnSeries.single (1 : ℤ) (1 : κ) := by
  rw [IsScalarTower.algebraMap_apply κ[X] κ⟦X⟧ κ⸨X⸩, PowerSeries.algebraMap_apply']
  have hid : (PowerSeries.map (algebraMap κ κ) (Polynomial.X : κ[X]) : κ⟦X⟧) = PowerSeries.X := by
    ext n; simp
  change (HahnSeries.ofPowerSeries ℤ κ) (PowerSeries.map (algebraMap κ κ) (Polynomial.X : κ[X])) = _
  rw [hid]
  exact HahnSeries.ofPowerSeries_X

private theorem powerSeries_map_frobenius_expand {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hp : p ≠ 0) (f : PowerSeries R) :
    (f.expand p hp).map (frobenius R p) = (f.map (frobenius R p)).expand p hp := by
  ext n
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _ h, map_zero,
      PowerSeries.coeff_expand_of_not_dvd _ _ _ h]

private theorem frobenius_laurentSeries_eq_expand {κ : Type*} [Field κ] {p : ℕ} [Fact p.Prime]
    [CharP κ p] (d : ℕ+) (hd : (d : ℕ) = p) (y : κ⸨X⸩) :
    y ^ p = LaurentSeries.expand κ d (HahnSeries.mapRingHom (frobenius κ p) y) := by
  rcases hd with rfl
  have : ExpChar κ d := ExpChar.prime Fact.out
  nth_rw 1 [← y.single_order_mul_powerSeriesPart]
  rw [mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← map_pow]
  have hpow : y.powerSeriesPart ^ (d : ℕ) =
      (y.powerSeriesPart.expand d d.ne_zero).map (frobenius κ d) :=
    (PowerSeries.map_frobenius_expand d d.ne_zero).symm
  rw [hpow, powerSeries_map_frobenius_expand d d.ne_zero, ← LaurentSeries.expand_coe,
    ← LaurentSeries.expand_single, ← HahnSeries.map_ofPowerSeries, ← map_mul]
  refine congrArg (LaurentSeries.expand κ d) ?_
  have h1 : HahnSeries.single y.order (1 : κ) =
      HahnSeries.mapRingHom (frobenius κ d) (HahnSeries.single y.order 1) := by
    ext k
    simp only [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h2 : (HahnSeries.ofPowerSeries ℤ κ y.powerSeriesPart).map (frobenius κ d) =
      HahnSeries.mapRingHom (frobenius κ d) (HahnSeries.ofPowerSeries ℤ κ y.powerSeriesPart) := by
    rw [HahnSeries.mapRingHom_apply]
  rw [h1, h2, ← map_mul, y.single_order_mul_powerSeriesPart]

private theorem isAlgebraic_expand_of_isAlgebraic {κ : Type*} [Field κ] (d : ℕ+) {f : κ⸨X⸩}
    (hf : IsAlgebraic κ[X] f) : IsAlgebraic κ[X] (LaurentSeries.expand κ d f) := by
  let φ : κ[X] →+* κ[X] := (Polynomial.aeval (Polynomial.X ^ (d : ℕ) : κ[X])).toRingHom
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    change a.comp (Polynomial.X ^ (d : ℕ)) = b.comp (Polynomial.X ^ (d : ℕ)) at hab
    rw [← sub_eq_zero, ← Polynomial.sub_comp] at hab
    rw [← sub_eq_zero]
    rcases Polynomial.comp_eq_zero_iff.mp hab with h0 | ⟨_, hC⟩
    · exact h0
    · exfalso
      have hd0 := congrArg Polynomial.natDegree hC
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hd0
      exact d.ne_zero hd0
  have hcomm : (algebraMap κ[X] κ⸨X⸩).comp φ =
      (LaurentSeries.expand κ d).toRingHom.comp (algebraMap κ[X] κ⸨X⸩) := by
    apply Polynomial.ringHom_ext'
    · ext c; simp [φ, Polynomial.aeval_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, φ, Polynomial.aeval_X]
      rw [map_pow, algebraMap_polynomial_X_laurentSeries, HahnSeries.single_pow, one_pow,
        nsmul_eq_mul, mul_one, LaurentSeries.expand_single, mul_one]
  exact hf.ringHom_of_comp_eq φ (LaurentSeries.expand κ d).toRingHom hφ_inj hcomm

private theorem isAlgebraic_contract_of_isAlgebraic {κ : Type*} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (d : ℕ+) (hd : (d : ℕ) = p) {f : κ⸨X⸩}
    (hf : IsAlgebraic κ[X] f) (r : Fin d) : IsAlgebraic κ[X] (LaurentSeries.contract d f r) := by
  let m : ℕ := (-f.order).toNat
  have hm : -(d * m : ℤ) ≤ f.order := by
    have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast d.pos
    have hm0 : (-f.order : ℤ) ≤ m := Int.self_le_toNat _
    nlinarith [Int.natCast_nonneg m]
  let g0 : κ⸨X⸩ := HahnSeries.single ((d : ℤ) * m) 1 * f
  have hg0_neg : ∀ k < 0, g0.coeff k = 0 := by
    intro k hk
    rw [HahnSeries.coeff_single_mul, one_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  obtain ⟨h, hh⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mpr hg0_neg
  have hs_alg : IsAlgebraic κ[X] (HahnSeries.single ((d : ℤ) * m) (1 : κ)) := by
    have hpow : HahnSeries.single ((d : ℤ) * m) (1 : κ) =
        algebraMap κ[X] κ⸨X⸩ (Polynomial.X ^ (d * m : ℕ)) := by
      rw [map_pow, algebraMap_polynomial_X_laurentSeries, HahnSeries.single_pow, one_pow,
        nsmul_eq_mul, mul_one, Nat.cast_mul]
    rw [hpow]
    exact isAlgebraic_algebraMap _
  have hh_alg : IsAlgebraic κ[X] h :=
    (isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective κ⟦X⟧ κ⸨X⸩)).mp
      (hh ▸ hs_alg.mul hf)
  have hcart_aut : TauCeti.IsAutomatic p fun n ↦
      PowerSeries.coeff n (PowerSeries.cartier κ d r h) := by
    simpa [PowerSeries.coeff_cartier, hd] using
      ((PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff p).mp hh_alg).comp_mul_add p (r : ℕ)
  have hcart_L : IsAlgebraic κ[X] (LaurentSeries.contract d (h : κ⸨X⸩) r) := by
    rw [LaurentSeries.contract_coe]
    exact ((PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff p).mpr hcart_aut).algebraMap
  have hmul : LaurentSeries.contract d (h : κ⸨X⸩) r =
      HahnSeries.single (m : ℤ) 1 * LaurentSeries.contract d f r := by
    rw [hh]
    change LaurentSeries.contract d (HahnSeries.single ((d : ℤ) * m) (1 : κ) * f) r = _
    rw [← LaurentSeries.expand_single, LaurentSeries.contract_expand_mul]
  have hsinv : IsAlgebraic κ[X] (HahnSeries.single (-m : ℤ) (1 : κ)) := by
    have hinv_eq : HahnSeries.single (-m : ℤ) (1 : κ) = (HahnSeries.single (m : ℤ) (1 : κ))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one])
    have hpow : HahnSeries.single (m : ℤ) (1 : κ) = algebraMap κ[X] κ⸨X⸩ (Polynomial.X ^ m) := by
      rw [map_pow, algebraMap_polynomial_X_laurentSeries, HahnSeries.single_pow, one_pow,
        nsmul_eq_mul, mul_one]
    rw [hinv_eq, hpow]
    exact (isAlgebraic_algebraMap _).inv
  have hres : LaurentSeries.contract d f r =
      HahnSeries.single (-m : ℤ) (1 : κ) * LaurentSeries.contract d (h : κ⸨X⸩) r := by
    rw [hmul, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      HahnSeries.single_zero_one, one_mul]
  rw [hres]
  exact hsinv.mul hcart_L

private theorem mem_frobenius_laurentSeries_iff_mem_range_expand {κ : Type*} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (d : ℕ+) (hd : (d : ℕ) = p) (f : κ⸨X⸩) :
    have : CharP κ⸨X⸩ p :=
      charP_of_injective_algebraMap (algebraMap κ κ⸨X⸩).injective p
    f ∈ (frobenius κ⸨X⸩ p).fieldRange ↔ f ∈ (LaurentSeries.expand κ d).range := by
  have : CharP κ⸨X⸩ p :=
    charP_of_injective_algebraMap (algebraMap κ κ⸨X⸩).injective p
  constructor
  · rintro ⟨y, rfl⟩
    change y ^ p ∈ (LaurentSeries.expand κ d).range
    rw [frobenius_laurentSeries_eq_expand d hd y]
    exact ⟨_, rfl⟩
  · rintro ⟨g, rfl⟩
    have hbij : Function.Bijective (frobenius κ p) :=
      Finite.injective_iff_bijective.mp (frobenius κ p).injective
    let φ_inv : κ⸨X⸩ :=
      HahnSeries.mapRingHom (RingEquiv.ofBijective (frobenius κ p) hbij).symm.toRingHom g
    refine ⟨φ_inv, ?_⟩
    change φ_inv ^ p = _
    rw [frobenius_laurentSeries_eq_expand d hd φ_inv]
    refine congrArg (LaurentSeries.expand κ d) ?_
    ext k
    simp only [φ_inv, HahnSeries.coeff_mapRingHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact (RingEquiv.ofBijective (frobenius κ p) hbij).apply_symm_apply (g.coeff k)

private theorem finrank_frobenius_laurentSeries {κ : Type*} [Field κ] [Finite κ]
    {p : ℕ} [Fact p.Prime] [CharP κ p] (d : ℕ+) (hd : (d : ℕ) = p) :
    have : CharP κ⸨X⸩ p :=
      charP_of_injective_algebraMap (algebraMap κ κ⸨X⸩).injective p
    Module.finrank (frobenius κ⸨X⸩ p).fieldRange κ⸨X⸩ = p := by
  have : CharP κ⸨X⸩ p :=
    charP_of_injective_algebraMap (algebraMap κ κ⸨X⸩).injective p
  let Sκ : Subfield κ⸨X⸩ := (frobenius κ⸨X⸩ p).fieldRange
  let bFun : Fin d → κ⸨X⸩ := fun i ↦ HahnSeries.single (i : ℤ) 1
  have hli : LinearIndependent Sκ bFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    apply Subtype.ext
    have hc' : ∑ r : Fin d, HahnSeries.single (r : ℤ) (1 : κ) * (c r : κ⸨X⸩) = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.smul_def, mul_comm]; rfl
    choose g hg using fun r : Fin d ↦
      (mem_frobenius_laurentSeries_iff_mem_range_expand d hd (c r : κ⸨X⸩)).mp (c r).2
    have hsum : ∑ r : Fin d, HahnSeries.single (r : ℤ) (1 : κ) *
        LaurentSeries.expand κ d (g r) = 0 := by
      rw [← hc']
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← hg r]; rfl
    have hzero := LaurentSeries.contract_eq_of_sum_eq d g 0 hsum i
    rw [LaurentSeries.contract_zero] at hzero
    rw [← hg i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hzero, map_zero]; rfl
  have hsp : Submodule.span Sκ (Set.range bFun) = ⊤ := by
    refine eq_top_iff.mpr fun f _ ↦ ?_
    rw [← LaurentSeries.sum_single_mul_expand_contract d f]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    let cr : Sκ :=
      ⟨LaurentSeries.expand κ d (LaurentSeries.contract d f r),
        (mem_frobenius_laurentSeries_iff_mem_range_expand d hd _).mpr ⟨_, rfl⟩⟩
    have hmul : HahnSeries.single (r : ℤ) (1 : κ) *
        LaurentSeries.expand κ d (LaurentSeries.contract d f r) = cr • bFun r := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [hmul]
    exact Submodule.smul_mem _ cr (Submodule.subset_span ⟨r, rfl⟩)
  simpa [hd] using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)

private theorem isAlgebraic_laurentSeries_iff_mem_algClosure {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] (hL : TauCeti.IsFunctionField (ZMod p) L)
    (w : TauCeti.Place (ZMod p) L) {t : L} (ht : w.ord t = 1)
    (_hsep : Algebra.IsSeparable (ZMod p) w.ResidueField)
    (_hfin : Finite w.ResidueField)
    (z : w.Completion) :
    z ∈ (algClosure w) ↔
      IsAlgebraic (w.ResidueField)[X]
        (w.completionEquivLaurentSeriesResidueField (t := w.completionEmbedding t)
          (by simp [ht]) z) := by
  classical
  let κ := w.ResidueField
  let unif : w.Completion := w.completionEmbedding t
  let Φ : w.Completion ≃ₐ[ZMod p] κ⸨X⸩ :=
    w.completionEquivLaurentSeriesResidueField (t := unif) (by simp [unif, ht])
  have hΦ_unif : Φ unif = HahnSeries.single 1 1 :=
    w.completionEquivLaurentSeriesResidueField_uniformizer (by simp [unif, ht])
  let X₀ : κ⸨X⸩ := HahnSeries.single 1 1
  let φ_rat : FractionRing κ[X] →+* κ⸨X⸩ :=
    IsFractionRing.lift (g := algebraMap κ[X] κ⸨X⸩)
      (FaithfulSMul.algebraMap_injective κ[X] κ⸨X⸩)
  have hφ_base : ∀ q : κ[X], φ_rat (algebraMap κ[X] (FractionRing κ[X]) q) =
      algebraMap κ[X] κ⸨X⸩ q := fun q ↦ IsFractionRing.lift_algebraMap _ _
  have halg_zmod : ∀ (R : Type _) [Ring R] [Algebra (ZMod p) R] (c : ZMod p),
      algebraMap (ZMod p) R c = (c.val : R) := fun R _ _ c ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, map_natCast]
  have hφ_rat_alg : ∀ c : ZMod p, algebraMap (ZMod p) κ⸨X⸩ c ∈ φ_rat.fieldRange := fun c ↦
    ⟨algebraMap κ[X] (FractionRing κ[X]) (c.val : κ[X]), by
      rw [hφ_base, map_natCast, halg_zmod κ⸨X⸩ c]⟩
  let Fκ : IntermediateField (ZMod p) κ⸨X⸩ := φ_rat.fieldRange.toIntermediateField hφ_rat_alg
  let ML : IntermediateField (ZMod p) κ⸨X⸩ := w.completionEmbedding.fieldRange.map Φ.toAlgHom
  have hX₀_mem_ML : X₀ ∈ ML := ⟨unif, ⟨t, rfl⟩, hΦ_unif⟩
  have hX₀_mem_Fκ : X₀ ∈ Fκ :=
    ⟨algebraMap κ[X] (FractionRing κ[X]) Polynomial.X, by
      rw [hφ_base, algebraMap_polynomial_X_laurentSeries]⟩
  let Msup_ML : IntermediateField ML κ⸨X⸩ := IntermediateField.adjoin ML (Fκ : Set κ⸨X⸩)
  let Msup_Fκ : IntermediateField Fκ κ⸨X⸩ := IntermediateField.adjoin Fκ (ML : Set κ⸨X⸩)
  have hMsup_eq : Msup_ML.toSubfield = Msup_Fκ.toSubfield := by
    refine le_antisymm ?_ ?_
    · let T : IntermediateField ML κ⸨X⸩ := Msup_Fκ.toSubfield.toIntermediateField fun c ↦
        IntermediateField.subset_adjoin Fκ (ML : Set κ⸨X⸩) c.2
      change Msup_ML ≤ T
      exact IntermediateField.adjoin_le_iff.mpr fun y hy ↦ Msup_Fκ.algebraMap_mem ⟨y, hy⟩
    · let T : IntermediateField Fκ κ⸨X⸩ := Msup_ML.toSubfield.toIntermediateField fun c ↦
        IntermediateField.subset_adjoin ML (Fκ : Set κ⸨X⸩) c.2
      change Msup_Fκ ≤ T
      exact IntermediateField.adjoin_le_iff.mpr fun y hy ↦ Msup_ML.algebraMap_mem ⟨y, hy⟩
  have hMsup_alg_ML : Algebra.IsAlgebraic ML Msup_ML := by
    have hκ_alg : ∀ c : κ, IsAlgebraic ML (algebraMap κ κ⸨X⸩ c) := fun c ↦ by
      have hc : IsAlgebraic (ZMod p) c := (IsIntegral.of_finite (ZMod p) c).isAlgebraic
      exact hc.ringHom_of_comp_eq (algebraMap (ZMod p) ML) (algebraMap κ κ⸨X⸩)
        (algebraMap (ZMod p) ML).injective (RingHom.ext fun a ↦ by
          change algebraMap (ZMod p) κ⸨X⸩ a = algebraMap κ κ⸨X⸩ (algebraMap (ZMod p) κ a)
          rw [halg_zmod κ⸨X⸩ a, halg_zmod κ a, map_natCast])
    have hX₀_alg : IsAlgebraic ML X₀ := isAlgebraic_algebraMap (⟨X₀, hX₀_mem_ML⟩ : ML)
    have hκX_alg : ∀ q : κ[X], IsAlgebraic ML (algebraMap κ[X] κ⸨X⸩ q) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simpa [map_add] using hp₁.add hp₂
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          algebraMap_polynomial_C_laurentSeries, algebraMap_polynomial_X_laurentSeries]
        exact (hκ_alg a).mul (hX₀_alg.pow n)
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic ML κ⸨X⸩).mpr ?_
    rintro _ ⟨r, rfl⟩
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := κ[X]) r
    rw [map_div₀, hφ_base, hφ_base]
    exact (hκX_alg a).mul (hκX_alg b).inv
  have hMsup_alg_Fκ : Algebra.IsAlgebraic Fκ Msup_Fκ := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic Fκ κ⸨X⸩).mpr ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    have hu_alg : IsAlgebraic (ZMod p)⟮t⟯ u := by
      have htr : Transcendental (ZMod p) t := w.transcendental_of_ord_ne_zero (by omega)
      have : FiniteDimensional (ZMod p)⟮t⟯ L := hL.finiteDimensional_adjoin htr
      exact (IsIntegral.of_finite (ZMod p)⟮t⟯ u).isAlgebraic
    let ψ : (ZMod p)⟮t⟯ →ₐ[ZMod p] Fκ :=
      { toFun := fun s ↦ ⟨Φ (w.completionEmbedding s), by
          let A0 : IntermediateField (ZMod p) L :=
            ((Fκ.toSubfield.comap Φ.toRingHom).comap w.completionEmbedding.toRingHom
              ).toIntermediateField fun c ↦ by
                change Φ (w.completionEmbedding (algebraMap (ZMod p) L c)) ∈ Fκ
                rw [w.completionEmbedding.commutes, Φ.commutes]
                exact Fκ.algebraMap_mem c
          have htA0 : t ∈ A0 := by change Φ unif ∈ Fκ; rw [hΦ_unif]; exact hX₀_mem_Fκ
          exact (IntermediateField.adjoin_simple_le_iff.mpr htA0) s.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun _ _ ↦ Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        commutes' := fun c ↦ Subtype.ext (by simp) }
    have hψ_inj : Function.Injective ψ := fun a b hab ↦ Subtype.ext <|
      w.completionEmbedding.injective (Φ.injective (congrArg Subtype.val hab))
    exact hu_alg.ringHom_of_comp_eq ψ.toRingHom (Φ.toAlgHom.comp w.completionEmbedding).toRingHom
      hψ_inj (RingHom.ext fun _ ↦ rfl)
  have hFκ_eq_κX : IsAlgebraic Fκ (Φ z) ↔ IsAlgebraic κ[X] (Φ z) := by
    let ι : κ[X] →+* Fκ :=
      { toFun := fun q ↦ ⟨algebraMap κ[X] κ⸨X⸩ q,
          ⟨algebraMap κ[X] (FractionRing κ[X]) q, by rw [hφ_base]⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    have hι_inj : Function.Injective ι := fun a b hab ↦
      FaithfulSMul.algebraMap_injective κ[X] κ⸨X⸩ (congrArg Subtype.val hab)
    constructor
    · rintro ⟨P, hP0, hPf⟩
      have hcoeff : ∀ i : ℕ, ∃ (num den : κ[X]), den ≠ 0 ∧
          algebraMap κ[X] κ⸨X⸩ den * (P.coeff i : κ⸨X⸩) = algebraMap κ[X] κ⸨X⸩ num := by
        intro i
        obtain ⟨r, hr⟩ := (P.coeff i).2
        obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := κ[X]) r
        have hbne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb0
        refine ⟨a, b, hbne, ?_⟩
        rw [← hr, map_div₀, hφ_base, hφ_base]
        exact mul_div_cancel₀ _
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective κ[X] κ⸨X⸩)).mpr hbne)
      choose num den hden0 hden_eq using hcoeff
      let D : κ[X] := ∏ i ∈ P.support, den i
      let Q : Polynomial κ[X] :=
        ∑ i ∈ P.support, Polynomial.monomial i (num i * ∏ j ∈ P.support.erase i, den j)
      refine ⟨Q, fun hQ0 ↦ ?_, ?_⟩
      · obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hP0
        have hPi₀ : P.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
        have hnum0 : num i₀ ≠ 0 := fun h0 ↦ by
          have heq := hden_eq i₀
          rw [h0, map_zero, mul_eq_zero] at heq
          rcases heq with h | h
          · exact hden0 i₀ (FaithfulSMul.algebraMap_injective κ[X] κ⸨X⸩ (by simpa using h))
          · exact hPi₀ (Subtype.ext h)
        have hcoeffQ : Q.coeff i₀ = num i₀ * ∏ j ∈ P.support.erase i₀, den j := by
          simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb]) (fun hni ↦ (hni hi₀).elim)]
          simp
        have hQne : Q.coeff i₀ ≠ 0 := by
          rw [hcoeffQ]
          exact mul_ne_zero hnum0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden0 j)
        exact hQne (by simp [hQ0])
      · rw [Polynomial.aeval_def, ← Polynomial.coe_eval₂RingHom, map_sum]
        have hterm : ∀ i ∈ P.support,
            Polynomial.eval₂RingHom (algebraMap κ[X] κ⸨X⸩) (Φ z)
              (Polynomial.monomial i (num i * ∏ j ∈ P.support.erase i, den j)) =
              algebraMap κ[X] κ⸨X⸩ D * ((P.coeff i : κ⸨X⸩) * (Φ z) ^ i) := by
          intro i hi
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_prod]
          have hD : algebraMap κ[X] κ⸨X⸩ D = algebraMap κ[X] κ⸨X⸩ (den i) *
              ∏ j ∈ P.support.erase i, algebraMap κ[X] κ⸨X⸩ (den j) := by
            dsimp only [D]
            rw [← Finset.mul_prod_erase P.support den hi, map_mul, map_prod]
          rw [hD, ← hden_eq i]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hPf
        change ∑ i ∈ P.support, (P.coeff i : κ⸨X⸩) * (Φ z) ^ i = 0 at hPf
        rw [hPf, mul_zero]
    · intro hf
      exact hf.ringHom_of_comp_eq ι (RingHom.id κ⸨X⸩) hι_inj (RingHom.ext fun _ ↦ rfl)
  rw [mem_algClosure_iff w]
  have h1 : IsAlgebraic w.completionEmbedding.fieldRange z ↔ IsAlgebraic ML (Φ z) := by
    let ψ : w.completionEmbedding.fieldRange →+* ML :=
      { toFun := fun y ↦ ⟨Φ y.1, ⟨y.1, y.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    exact ⟨fun hz ↦ hz.ringHom_of_comp_eq ψ Φ.toRingHom
        (fun a b h ↦ Subtype.ext (Φ.injective (congrArg Subtype.val h)))
        (RingHom.ext fun _ ↦ rfl),
      fun hΦz ↦ hΦz.of_ringHom_of_comp_eq ψ Φ.toRingHom
        (fun ⟨_, y, hy, rfl⟩ ↦ ⟨⟨y, hy⟩, rfl⟩) Φ.injective (RingHom.ext fun _ ↦ rfl)⟩
  have h2 : IsAlgebraic ML (Φ z) ↔ IsAlgebraic Msup_ML (Φ z) := by
    refine ⟨fun h ↦ h.extendScalars (algebraMap ML Msup_ML).injective,
      fun h ↦ isAlgebraic_iff_isIntegral.mpr ?_⟩
    have : Algebra.IsIntegral ML Msup_ML := Algebra.isAlgebraic_iff_isIntegral.mp hMsup_alg_ML
    exact isIntegral_trans (R := ML) (A := Msup_ML) (Φ z) (isAlgebraic_iff_isIntegral.mp h)
  have h3 : IsAlgebraic Msup_ML (Φ z) ↔ IsAlgebraic Msup_Fκ (Φ z) := by
    have mem_eq : ∀ a : κ⸨X⸩, a ∈ Msup_ML ↔ a ∈ Msup_Fκ := fun a ↦ by
      rw [← IntermediateField.mem_toSubfield, ← IntermediateField.mem_toSubfield, hMsup_eq]
    let e : Msup_ML ≃+* Msup_Fκ :=
      { toFun := fun y ↦ ⟨y.1, (mem_eq y.1).mp y.2⟩
        invFun := fun y ↦ ⟨y.1, (mem_eq y.1).mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨fun h ↦ h.ringHom_of_comp_eq e (RingHom.id _) e.injective rfl,
      fun h ↦ h.of_ringHom_of_comp_eq e (RingHom.id _) e.surjective Function.injective_id rfl⟩
  have h4 : IsAlgebraic Msup_Fκ (Φ z) ↔ IsAlgebraic Fκ (Φ z) := by
    refine ⟨fun h ↦ isAlgebraic_iff_isIntegral.mpr ?_,
      fun h ↦ h.extendScalars (algebraMap Fκ Msup_Fκ).injective⟩
    have : Algebra.IsIntegral Fκ Msup_Fκ := Algebra.isAlgebraic_iff_isIntegral.mp hMsup_alg_Fκ
    exact isIntegral_trans (R := Fκ) (A := Msup_Fκ) (Φ z) (isAlgebraic_iff_isIntegral.mp h)
  exact h1.trans (h2.trans (h3.trans (h4.trans hFκ_eq_κX)))

/-- If `L / K` is a purely inseparable extension of prime degree `p` between global function fields
over `𝔽_p` and `w ∣ v` is an extension of places over `𝔽_p`, then `[L^a : K^a] = p` and
`[L_w : K_v] = p`. -/
theorem finrank_algClosure_eq_of_purelyInseparable_prime {p : ℕ} [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra K L] [IsScalarTower (ZMod p) K L] [IsPurelyInseparable K L]
    (hdeg : Module.finrank K L = p) (hK : TauCeti.IsFunctionField (ZMod p) K)
    (v : TauCeti.Place (ZMod p) K) (w : TauCeti.Place (ZMod p) L) (hw : w.restrict (ZMod p) K = v) :
    Module.finrank (algClosureExtensionAlgHom v w hw).fieldRange (algClosure w) = p ∧
      Module.finrank (completionExtensionAlgHom v w hw).fieldRange w.Completion = p := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have : ExpChar L p := ExpChar.prime hp_prime
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hdeg ▸ hp_pos)
  have hL : TauCeti.IsFunctionField (ZMod p) L := hK.finite_extension
  -- Step 1: `L^p = K`.
  have hLp_eq_K : ∀ x : L, x ∈ (algebraMap K L).range ↔ ∃ y : L, y ^ p = x := by
    let AK : IntermediateField (ZMod p) L := (IsScalarTower.toAlgHom (ZMod p) K L).fieldRange
    let Fp : Subfield L := (frobenius L p).fieldRange
    have hFp_le_AK : Fp ≤ AK.toSubfield := by
      rintro _ ⟨y, rfl⟩
      have hy : y ^ p ∈ (algebraMap K L).range := by
        simpa using TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow K L p (n := 1)
          (by simpa using hdeg.le) y
      obtain ⟨c, hc⟩ := hy
      exact ⟨c, by simpa [frobenius_def] using hc⟩
    have hfin_AK : Module.finrank AK.toSubfield L = p := by
      have h1 := AlgHom.finrank_fieldRange (IsScalarTower.toAlgHom (ZMod p) K L) (fun _ ↦ rfl)
      change Module.finrank AK L = p
      rw [h1, hdeg]
    have hmul := Subfield.relfinrank_mul_finrank_top hFp_le_AK
    rw [hfin_AK, hL.finrank_fieldRange_frobenius p] at hmul
    have hrel : Subfield.relfinrank Fp AK.toSubfield = 1 :=
      Nat.eq_of_mul_eq_mul_right hp_pos (by simpa using hmul)
    have hAK_le_Fp : AK.toSubfield ≤ Fp := Subfield.relfinrank_eq_one_iff.mp hrel
    exact fun x ↦ ⟨fun hx ↦ hAK_le_Fp hx, fun ⟨y, hy⟩ ↦ hy ▸ hFp_le_AK ⟨y, rfl⟩⟩
  -- Step 2: Uniformizer `t` and Laurent-series isomorphism `Φ : w.Completion ≃ₐ[ZMod p] κ⸨X⸩`.
  obtain ⟨t, ht_unif⟩ := w.exists_isUniformizer
  have ht : w.ord t = 1 := w.isUniformizer_iff_ord_eq_one.mp ht_unif
  let unif : w.Completion := w.completionEmbedding t
  have hunif_ord : w.completionPlace.ord unif = 1 := by simp [unif, ht]
  let κ := w.ResidueField
  have hfin_κ : FiniteDimensional (ZMod p) κ := w.finiteDimensional_residueField hL
  have : Finite κ := Finite.of_equiv _ (Module.finBasis (ZMod p) κ).equivFun.toEquiv.symm
  have : Algebra.IsSeparable (ZMod p) κ := w.isSeparable_residueField_of_perfectField hL
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap (ZMod p) κ).injective p
  let Φ : w.Completion ≃ₐ[ZMod p] κ⸨X⸩ :=
    w.completionEquivLaurentSeriesResidueField (t := unif) hunif_ord
  have hΦ_unif : Φ unif = HahnSeries.single 1 1 :=
    w.completionEquivLaurentSeriesResidueField_uniformizer hunif_ord
  have hΦ_unif_pow (i : ℕ) : Φ (unif ^ i) = HahnSeries.single (i : ℤ) 1 := by
    rw [map_pow, hΦ_unif, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  let d : ℕ+ := ⟨p, hp_pos⟩
  have hd : (d : ℕ) = p := rfl
  -- Step 3: Characterize `Ev = (frobenius w.Completion p).fieldRange` and `[L_w : K_v] = p`.
  have : CharP w.Completion p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) w.Completion).injective p
  have : ExpChar w.Completion p := ExpChar.prime hp_prime
  have : CharP κ⸨X⸩ p :=
    charP_of_injective_algebraMap (algebraMap κ κ⸨X⸩).injective p
  let Ev := (completionExtensionAlgHom v w hw).fieldRange
  have hEv_finrank : Module.finrank Ev w.Completion = p := by
    let _ := v.completionExtensionAlgebra w hw
    have hfr := AlgHom.finrank_fieldRange (completionExtensionAlgHom v w hw) fun x ↦ by
      rw [v.algebraMap_completionExtensionAlgebra w hw, completionExtensionAlgHom_apply]
    rw [hfr, v.finrank_completion w hw,
      TauCeti.Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
        (ZMod p) K hK w,
      hdeg]
  have hFrob_le_Ev : (frobenius w.Completion p).fieldRange ≤ Ev.toSubfield := by
    have hcont : Continuous (frobenius w.Completion p) := by
      rw [show (frobenius w.Completion p : w.Completion → w.Completion) = (· ^ p) from
        funext (frobenius_def (R := w.Completion) p)]
      exact continuous_pow p
    have hrange : Set.range w.completionEmbedding ⊆
        (frobenius w.Completion p) ⁻¹' (Ev : Set w.Completion) := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := (hLp_eq_K (u ^ p)).mpr ⟨u, rfl⟩
      change (w.completionEmbedding u) ^ p ∈ Ev
      rw [← map_pow, ← hc, ← v.completionExtension_completionEmbedding w hw c]
      exact ⟨v.completionEmbedding c, completionExtensionAlgHom_apply v w hw _⟩
    have hpre := (isClosed_fieldRange_completionExtensionAlgHom v w hw).preimage hcont
    have huniv := Set.eq_univ_of_subset (hpre.closure_subset_iff.mpr hrange)
      w.denseRange_completionEmbedding.closure_range
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ (frobenius w.Completion p) ⁻¹' (Ev : Set w.Completion) :=
      huniv ▸ Set.mem_univ y
    exact hy
  have hEv_eq_Frob : Ev.toSubfield = (frobenius w.Completion p).fieldRange := by
    have hfin_Frob : Module.finrank (frobenius w.Completion p).fieldRange w.Completion = p := by
      let σ : (frobenius w.Completion p).fieldRange ≃+* (frobenius κ⸨X⸩ p).fieldRange :=
        { toFun := fun x ↦ ⟨Φ x.1, let ⟨y, hy⟩ := x.2
            ⟨Φ y, by simp only [frobenius_def] at hy ⊢; rw [← map_pow, hy]⟩⟩
          invFun := fun x ↦ ⟨Φ.symm x.1, let ⟨y, hy⟩ := x.2
            ⟨Φ.symm y, by simp only [frobenius_def] at hy ⊢; rw [← map_pow, hy]⟩⟩
          left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (Φ.apply_symm_apply x.1)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      rw [Algebra.finrank_eq_of_equiv_equiv σ Φ.toRingEquiv (RingHom.ext fun _ ↦ rfl)]
      exact finrank_frobenius_laurentSeries d hd
    have hmul := Subfield.relfinrank_mul_finrank_top hFrob_le_Ev
    change _ * Module.finrank Ev w.Completion = _ at hmul
    rw [hEv_finrank, hfin_Frob] at hmul
    have hrel : Subfield.relfinrank (frobenius w.Completion p).fieldRange Ev.toSubfield = 1 :=
      Nat.eq_of_mul_eq_mul_right hp_pos (by simpa using hmul)
    exact (Subfield.relfinrank_eq_one_iff.mp hrel).antisymm hFrob_le_Ev
  -- Step 4: `1, λ, ..., λ^{p-1}` is a basis of `(algClosure w)` over `Ra`.
  let Ra := (algClosureExtensionAlgHom v w hw).fieldRange
  have hRa_iff_Ev : ∀ x : (algClosure w), x ∈ Ra ↔ (x : w.Completion) ∈ Ev := by
    intro x
    refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨y.1, by simp⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    have hy' : v.completionExtension w hw y = (x : w.Completion) := by simpa using hy
    exact ⟨⟨y, mem_algClosure_of_completionExtension_mem_algClosure v w hw (hy' ▸ x.2)⟩,
      Subtype.ext (by simp [hy'])⟩
  let bFun_a : Fin d → (algClosure w) :=
    fun i ↦ ⟨unif ^ (i : ℕ), pow_mem (completionEmbedding_mem_algClosure w t) _⟩
  have hli_a : LinearIndependent Ra bFun_a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    apply Subtype.ext; apply Subtype.ext
    have hc_coe : ∑ r : Fin d, (c r : w.Completion) * unif ^ (r : ℕ) = 0 := by
      have := congrArg (fun u : (algClosure w) ↦ (u : w.Completion)) hc
      simpa [bFun_a, Algebra.smul_def, IntermediateField.algebraMap_apply] using this
    have hc_Φ := congrArg Φ hc_coe
    simp only [map_sum, map_mul, map_zero, hΦ_unif_pow] at hc_Φ
    have hc_frob : ∀ r : Fin d, Φ (c r : w.Completion) ∈ (frobenius κ⸨X⸩ p).fieldRange := by
      intro r
      have hEv_mem : (c r : w.Completion) ∈ Ev.toSubfield :=
        (hRa_iff_Ev (c r : algClosure w)).mp (c r).2
      obtain ⟨y, hy⟩ := hEv_eq_Frob ▸ hEv_mem
      exact ⟨Φ y, by simp only [frobenius_def] at hy ⊢; rw [← map_pow, hy]⟩
    choose g hg using fun r : Fin d ↦
      (mem_frobenius_laurentSeries_iff_mem_range_expand d hd _).mp (hc_frob r)
    have hsum : ∑ r : Fin d, HahnSeries.single (r : ℤ) (1 : κ) *
        LaurentSeries.expand κ d (g r) = 0 := by
      rw [← hc_Φ]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm, ← hg r]
      rfl
    have hzero := LaurentSeries.contract_eq_of_sum_eq d g 0 hsum i
    rw [LaurentSeries.contract_zero] at hzero
    exact Φ.injective (by
      rw [← hg i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hzero, map_zero]; simp)
  have hsp_a : Submodule.span Ra (Set.range bFun_a) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz_alg : IsAlgebraic κ[X] (Φ (z : w.Completion)) :=
      (isAlgebraic_laurentSeries_iff_mem_algClosure hL w ht ‹_› ‹_› z.1).mp z.2
    have hsum := LaurentSeries.sum_single_mul_expand_contract d (Φ (z : w.Completion))
    have hcoeff : ∀ r : Fin d, ∃ cr : Ra, (cr : w.Completion) =
        Φ.symm (LaurentSeries.expand κ d (LaurentSeries.contract d (Φ (z : w.Completion)) r)) := by
      intro r
      set gr := LaurentSeries.expand κ d (LaurentSeries.contract d (Φ (z : w.Completion)) r)
      have hgr_alg : IsAlgebraic κ[X] gr :=
        isAlgebraic_expand_of_isAlgebraic d (isAlgebraic_contract_of_isAlgebraic d hd hz_alg r)
      have hgr_mem_wa : Φ.symm gr ∈ (algClosure w) := by
        rw [isAlgebraic_laurentSeries_iff_mem_algClosure hL w ht ‹_› ‹_› (Φ.symm gr)]
        change IsAlgebraic κ[X] (Φ (Φ.symm gr))
        simpa using hgr_alg
      have hgr_mem_Frob : Φ.symm gr ∈ (frobenius w.Completion p).fieldRange := by
        obtain ⟨y, hy⟩ :=
          (mem_frobenius_laurentSeries_iff_mem_range_expand d hd gr).mpr ⟨_, rfl⟩
        exact ⟨Φ.symm y, by simp only [frobenius_def] at hy ⊢; rw [← map_pow, hy]⟩
      have hgr_mem_Ev : Φ.symm gr ∈ Ev := by
        change Φ.symm gr ∈ Ev.toSubfield
        rw [hEv_eq_Frob]
        exact hgr_mem_Frob
      exact ⟨⟨⟨Φ.symm gr, hgr_mem_wa⟩, (hRa_iff_Ev ⟨Φ.symm gr, hgr_mem_wa⟩).mpr hgr_mem_Ev⟩,
        rfl⟩
    choose cr hcr using hcoeff
    have hz_eq : z = ∑ r : Fin d, cr r • bFun_a r := by
      apply Subtype.ext; apply Φ.injective
      have hrhs : Φ (∑ r : Fin d, cr r • bFun_a r : algClosure w) =
          ∑ r : Fin d, HahnSeries.single (r : ℤ) (1 : κ) *
            LaurentSeries.expand κ d (LaurentSeries.contract d (Φ (z : w.Completion)) r) := by
        have hcoe : ((∑ r : Fin d, cr r • bFun_a r : algClosure w) : w.Completion) =
            ∑ r : Fin d, (cr r : w.Completion) * unif ^ (r : ℕ) := by
          push_cast
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [bFun_a, Algebra.smul_def, IntermediateField.algebraMap_apply]
        rw [hcoe, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul, hcr r, Φ.apply_symm_apply, hΦ_unif_pow, mul_comm]
      exact hsum.symm.trans hrhs.symm
    rw [hz_eq]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (cr r) (Submodule.subset_span ⟨r, rfl⟩)
  refine ⟨?_, hEv_finrank⟩
  simpa [hd] using Module.finrank_eq_card_basis (Module.Basis.mk hli_a hsp_a.ge)

end PurelyInseparablePrime

section MainTheorem

private theorem finrank_algClosure_eq_of_isPurelyInseparable_aux {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] (n : ℕ) :
    ∀ (M : IntermediateField (ZMod p) L)
      [_root_.IsPurelyInseparable M L],
      Module.finrank M L = p ^ n → TauCeti.IsFunctionField (ZMod p) M →
      ∀ (vM : TauCeti.Place (ZMod p) M) (w : TauCeti.Place (ZMod p) L)
        (hwM : w.restrict (ZMod p) M = vM),
        Module.finrank (algClosureExtensionAlgHom vM w hwM).fieldRange (algClosure w) =
          Module.finrank (completionExtensionAlgHom vM w hwM).fieldRange w.Completion := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  induction n with
  | zero =>
    intro M _ hdeg _ vM w hwM
    rw [pow_zero] at hdeg
    have : FiniteDimensional M L := Module.finite_of_finrank_pos (hdeg ▸ one_pos)
    have hsurj : Function.Surjective (algebraMap M L) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg).2
    have hsep : Algebra.IsSeparable M L := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨m, rfl⟩ := hsurj x
      have hmin : minpoly M (algebraMap M L m) = Polynomial.X - Polynomial.C m := by
        refine (minpoly.eq_of_irreducible_of_monic
          (Polynomial.irreducible_X_sub_C m) (by simp) (Polynomial.monic_X_sub_C m)).symm
      rw [IsSeparable, hmin]
      exact Polynomial.separable_X_sub_C
    exact finrank_algClosure_eq_of_isSeparable vM w hwM
  | succ n ih =>
    intro M _ hdeg hM vM w hwM
    have : CharP M p := charP_of_injective_algebraMap (algebraMap (ZMod p) M).injective p
    have : ExpChar M p := ExpChar.prime hp_prime
    have : FiniteDimensional M L :=
      Module.finite_of_finrank_pos (hdeg ▸ pow_pos hp_pos (n + 1))
    have hM_ne_top : M ≠ ⊤ := fun htop ↦ by
      rw [htop, IntermediateField.finrank_top] at hdeg
      have h1 : 1 < p ^ (n + 1) := one_lt_pow₀ hp_prime.one_lt (Nat.succ_ne_zero n)
      omega
    obtain ⟨x, hx⟩ : ∃ x : L, x ∉ (algebraMap M L).range := by
      by_contra! hall
      exact hM_ne_top (eq_top_iff.mpr fun z _ ↦ let ⟨m, hm⟩ := hall z; hm ▸ m.2)
    have hpow_ex : ∃ k : ℕ, x ^ p ^ k ∈ (algebraMap M L).range := by
      obtain ⟨k, m, hm⟩ := IsPurelyInseparable.pow_mem M p x
      exact ⟨k, m, hm⟩
    classical
    let k := Nat.find hpow_ex
    have hk_spec : x ^ p ^ k ∈ (algebraMap M L).range := Nat.find_spec hpow_ex
    have hk_pos : 0 < k := by
      by_contra! hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, pow_zero, pow_one] at hk_spec
      exact hx hk_spec
    let y : L := x ^ p ^ (k - 1)
    have hy_notMem : y ∉ (algebraMap M L).range := Nat.find_min hpow_ex (Nat.sub_lt hk_pos one_pos)
    have hy_pow : y ^ p ∈ (algebraMap M L).range := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_pos]; exact hk_spec
    let M' : IntermediateField (ZMod p) L := (M⟮y⟯).restrictScalars (ZMod p)
    have hMM' : M ≤ M' := fun z hz ↦ IntermediateField.algebraMap_mem M⟮y⟯ ⟨z, hz⟩
    let _ : Algebra M M' := (IntermediateField.inclusion hMM').toAlgebra
    have _ : IsScalarTower M M' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsPurelyInseparable M M' := IsPurelyInseparable.tower_bot M M' L
    have : IsPurelyInseparable M' L := IsPurelyInseparable.tower_top M M' L
    have : FiniteDimensional M M' := FiniteDimensional.left M M' L
    have : FiniteDimensional M' L := FiniteDimensional.right M M' L
    have hdeg_MM' : Module.finrank M M' = p := by
      obtain ⟨m, hm⟩ := hy_pow
      have hy_int : IsIntegral M y :=
        ⟨Polynomial.X ^ p - Polynomial.C m, Polynomial.monic_X_pow_sub_C m hp_prime.ne_zero,
          by simp [hm]⟩
      have hle_p : Module.finrank M M' ≤ p := by
        have heq : Module.finrank M M' = Module.finrank M M⟮y⟯ :=
          (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl M)
            { toFun := fun a ↦ ⟨a.1, a.2⟩
              invFun := fun a ↦ ⟨a.1, a.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl
              map_add' := fun _ _ ↦ rfl } rfl).symm
        rw [heq, IntermediateField.adjoin.finrank hy_int]
        have hle_deg := Polynomial.natDegree_le_of_dvd
          (minpoly.dvd M y (by simp [hm] :
            Polynomial.aeval y (Polynomial.X ^ p - Polynomial.C m) = 0))
          (Polynomial.monic_X_pow_sub_C m hp_prime.ne_zero).ne_zero
        simpa [Polynomial.natDegree_X_pow_sub_C] using hle_deg
      have hgt_one : 1 < Module.finrank M M' := by
        by_contra! hle1
        have hsurj : Function.Surjective (algebraMap M M') :=
          (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
            (le_antisymm hle1 Module.finrank_pos)).2
        obtain ⟨u, hu⟩ := hsurj ⟨y, IntermediateField.mem_adjoin_simple_self M y⟩
        exact hy_notMem ⟨u, congrArg Subtype.val hu⟩
      obtain ⟨r, hr⟩ := IsPurelyInseparable.finrank_eq_pow M M' p
      rw [hr] at hle_p hgt_one
      have hr1 : r = 1 := by
        have hr_ne0 : r ≠ 0 := by rintro rfl; simp at hgt_one
        have hr_le1 : r ≤ 1 := by
          by_contra! hgt1
          have hpow2 : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp_pos hgt1
          have hp_lt_p2 : p < p ^ 2 := by nlinarith [hp_prime.two_le]
          omega
        omega
      rw [hr, hr1, pow_one]
    have hdeg_M'L : Module.finrank M' L = p ^ n := by
      have hmul := Module.finrank_mul_finrank M M' L
      rw [hdeg_MM', hdeg, pow_succ'] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
    have hM' : TauCeti.IsFunctionField (ZMod p) M' := hM.finite_extension
    let u : TauCeti.Place (ZMod p) M' := w.restrict (ZMod p) M'
    have hu : u.restrict (ZMod p) M = vM := by
      rw [← hwM]
      exact w.restrict_restrict (k₀ := ZMod p) (F₀ := M) (k₁ := ZMod p) (F₁ := M')
    have hstep1 := finrank_algClosure_eq_of_purelyInseparable_prime hdeg_MM' hM vM u hu
    have hstep2 := ih M' hdeg_M'L hM' u w rfl
    have ht1 := finrank_algClosure_tower vM u w hu rfl
    have ht2 := finrank_completion_tower vM u w hu rfl
    have hreq : restrict_trans vM u w hu rfl = hwM := rfl
    rw [hreq] at ht1 ht2
    rw [ht1, ht2, hstep1.1, hstep1.2, hstep2]

/-- For any finite extension `L / K` of global function fields over `𝔽_p` and any place `w` of
`L` lying over a place `v` of `K`, the relative algebraic closures in the completions have degree
`[L^a : K^a] = [L_w : K_v]`. -/
theorem finrank_algClosure_eq_finrank_completion {p : ℕ} [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra K L] [IsScalarTower (ZMod p) K L] [FiniteDimensional K L]
    (hK : TauCeti.IsFunctionField (ZMod p) K)
    (v : TauCeti.Place (ZMod p) K) (w : TauCeti.Place (ZMod p) L)
    (hw : w.restrict (ZMod p) K = v) :
    Module.finrank (algClosureExtensionAlgHom v w hw).fieldRange (algClosure w) =
      Module.finrank (completionExtensionAlgHom v w hw).fieldRange w.Completion := by
  have hp_prime : p.Prime := Fact.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let L₀ : IntermediateField (ZMod p) L := (separableClosure K L).restrictScalars (ZMod p)
  have hKL₀ : (IsScalarTower.toAlgHom (ZMod p) K L).fieldRange ≤ L₀ := by
    rintro _ ⟨c, rfl⟩
    exact (separableClosure K L).algebraMap_mem c
  let _ : Algebra K L₀ :=
    { algebraMap := (algebraMap K L).codRestrict L₀.toSubring fun c ↦ hKL₀ ⟨c, rfl⟩
      smul := fun c y ↦ ⟨algebraMap K L c * y.1,
        (separableClosure K L).mul_mem ((separableClosure K L).algebraMap_mem c) y.2⟩
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun _ _ ↦ rfl }
  have _ : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (ZMod p) K L₀ := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (by
    change algebraMap (ZMod p) L c = algebraMap K L (algebraMap (ZMod p) K c)
    rw [← IsScalarTower.algebraMap_apply])
  have : FiniteDimensional K L₀ :=
    ({ toFun := fun a : separableClosure K L ↦ (⟨a.1, a.2⟩ : L₀)
       invFun := fun a : L₀ ↦ ⟨a.1, a.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun c a ↦ Subtype.ext (Algebra.smul_def c a.1) } :
      separableClosure K L ≃ₗ[K] L₀).finiteDimensional
  have : Algebra.IsSeparable K L₀ := ⟨fun x ↦
    Algebra.IsSeparable.isSeparable K (⟨x.1, x.2⟩ : separableClosure K L)⟩
  have : FiniteDimensional L₀ L := IntermediateField.finiteDimensional_right (separableClosure K L)
  have : IsPurelyInseparable L₀ L := inferInstanceAs (IsPurelyInseparable (separableClosure K L) L)
  have hL₀ : TauCeti.IsFunctionField (ZMod p) L₀ := hK.finite_extension
  have : CharP L₀ p := charP_of_injective_algebraMap (algebraMap (ZMod p) L₀).injective p
  have : ExpChar L₀ p := ExpChar.prime hp_prime
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow L₀ L p
  let u : TauCeti.Place (ZMod p) L₀ := w.restrict (ZMod p) L₀
  have hu : u.restrict (ZMod p) K = v := by
    rw [← hw]; exact w.restrict_restrict (k₀ := ZMod p) (F₀ := K) (k₁ := ZMod p) (F₁ := L₀)
  have h1 := finrank_algClosure_eq_of_isSeparable v u hu
  have h2 := finrank_algClosure_eq_of_isPurelyInseparable_aux n L₀ hn hL₀ u w rfl
  have ht1 := finrank_algClosure_tower v u w hu rfl
  have ht2 := finrank_completion_tower v u w hu rfl
  have hreq : restrict_trans v u w hu rfl = hw := rfl
  rw [hreq] at ht1 ht2
  rw [ht1, ht2, h1, h2]

/-- Direct algebra-degree form `[L^a : K^a] = [L_w : K_v]` with respect to
`algClosureExtensionAlgebra` and `Place.completionExtensionAlgebra`. -/
theorem finrank_algClosure_eq_finrank_completion_algebra {p : ℕ} [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra K L] [IsScalarTower (ZMod p) K L] [FiniteDimensional K L]
    (hK : TauCeti.IsFunctionField (ZMod p) K)
    (v : TauCeti.Place (ZMod p) K) (w : TauCeti.Place (ZMod p) L)
    (hw : w.restrict (ZMod p) K = v) :
    let _ := algClosureExtensionAlgebra v w hw
    let _ := v.completionExtensionAlgebra w hw
    Module.finrank (algClosure v) (algClosure w) = Module.finrank v.Completion w.Completion := by
  dsimp only
  let _ := algClosureExtensionAlgebra v w hw
  let _ := v.completionExtensionAlgebra w hw
  have h1 := AlgHom.finrank_fieldRange (algClosureExtensionAlgHom v w hw) fun x ↦ by
    rw [algebraMap_algClosureExtensionAlgebra v w hw, algClosureExtensionAlgHom_apply]
  have h2 := AlgHom.finrank_fieldRange (completionExtensionAlgHom v w hw) fun x ↦ by
    rw [v.algebraMap_completionExtensionAlgebra w hw, completionExtensionAlgHom_apply]
  rw [← h1, ← h2]
  exact finrank_algClosure_eq_finrank_completion hK v w hw

end MainTheorem

end Place

end Papers.arxiv_2404_09175
