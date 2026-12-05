module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "The Proportion of
   Irreducible p-adic Polynomials", arXiv:2408.10534, https://arxiv.org/abs/2408.10534. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2408_10534.HaarMeasure
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.Hensel
import TauCeti.RingTheory.Henselian.Factorization

/-!
# Hensel's Lemma Reducibility Criteria Over `ℤ_[p]`

This module provides the two Hensel reducibility bridges used across `arXiv:2408.10534`:

* `Papers.arxiv_2408_10534.not_irreducible_of_map_toZMod_eq_mul_isCoprime` (**Form 2**): a monic
  polynomial in `ℤ_[p][X]` whose modulo-`p` reduction factors into two coprime monic polynomials
  of positive degrees in `(ZMod p)[X]` is reducible in `ℤ_[p][X]`.
* `Papers.arxiv_2408_10534.not_irreducible_of_congr_root` (**Form 1**): a monic polynomial
  `g : ℤ_[p][X]` congruent modulo `p ^ m` to `f : ℤ_[p][X]` having an integral root `y` in a
  finite extension `L / ℚ_[p]` of degree `< g.natDegree` with `p ^ (-m) < ‖f'(y)‖ ^ 2` is
  reducible in `ℤ_[p][X]`.

## Source correspondence

* `new.tex` (`\label{sectionpreliminary}`, Hensel's Lemma (1) & (2)):
  `not_irreducible_of_congr_root`, `not_irreducible_of_map_toZMod_eq_mul_isCoprime`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial TauCeti ValuativeRel

namespace Papers.arxiv_2408_10534

/-- **Hensel's Lemma (Form 2, coprime factorization mod `p`)**: if a monic polynomial `f : ℤ_[p][X]`
reduces modulo `p` to a product `g₀ * h₀` of coprime monic polynomials of positive degrees in
`(ZMod p)[X]`, then `f` is reducible in `ℤ_[p][X]`. -/
theorem not_irreducible_of_map_toZMod_eq_mul_isCoprime {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    (hf : f.Monic) {g₀ h₀ : (ZMod p)[X]} (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hcop : IsCoprime g₀ h₀) (hg₀_deg : 1 ≤ g₀.natDegree) (hh₀_deg : 1 ≤ h₀.natDegree)
    (hmap : f.map PadicInt.toZMod = g₀ * h₀) :
    ¬ Irreducible f := by
  have : HenselianLocalRing 𝒪[ℚ_[p]] := TauCeti.henselianLocalRing_integer ℚ_[p]
  let e : 𝒪[ℚ_[p]] ≃+* ℤ_[p] := Padic.integerRingEquiv p
  let φ : 𝒪[ℚ_[p]] →+* ZMod p := PadicInt.toZMod.comp e.toRingHom
  have hsurj : Function.Surjective φ := ZMod.ringHom_surjective φ
  have hker : IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] = RingHom.ker φ :=
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hsurj)).symm
  let eRes : (𝒪[ℚ_[p]] ⧸ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) ≃+* ZMod p :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have heRes_symm : ∀ z : ℤ_[p],
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) (e.symm z) =
        eRes.symm (PadicInt.toZMod z) := by
    intro z
    apply eRes.injective
    rw [eRes.apply_symm_apply]
    dsimp only [eRes, RingEquiv.trans_apply]
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    simp [φ]
  have : Nontrivial (𝒪[ℚ_[p]] ⧸ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]) :=
    RingHom.domain_nontrivial eRes.toRingHom
  let f₁ : 𝒪[ℚ_[p]][X] := f.map e.symm.toRingHom
  let g₀' : (𝒪[ℚ_[p]] ⧸ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])[X] := g₀.map eRes.symm.toRingHom
  let h₀' : (𝒪[ℚ_[p]] ⧸ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])[X] := h₀.map eRes.symm.toRingHom
  have hf₁ : f₁.Monic := hf.map _
  have hg₀' : g₀'.Monic := hg₀.map _
  have hh₀' : h₀'.Monic := hh₀.map _
  have hcop' : IsCoprime g₀' h₀' := hcop.map (mapRingHom eRes.symm.toRingHom)
  have hmap' : f₁.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])) = g₀' * h₀' := by
    have hcomp :
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])).comp e.symm.toRingHom =
          eRes.symm.toRingHom.comp PadicInt.toZMod := by
      ext z
      exact heRes_symm z
    dsimp only [f₁, g₀', h₀']
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hmap, Polynomial.map_mul]
  obtain ⟨g₁, h₁, hg₁, hh₁, hg₁h₁, _, hg₁map, hh₁map⟩ :=
    (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]]).exists_monic_mul_eq hf₁ hg₀' hh₀' hcop' hmap'
  let g : ℤ_[p][X] := g₁.map e.toRingHom
  let h : ℤ_[p][X] := h₁.map e.toRingHom
  have hg : g.Monic := hg₁.map _
  have hh : h.Monic := hh₁.map _
  have hg_deg : 1 ≤ g.natDegree := by
    rw [hg₁.natDegree_map,
      ← hg₁.natDegree_map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])),
      hg₁map, hg₀.natDegree_map]
    exact hg₀_deg
  have hh_deg : 1 ≤ h.natDegree := by
    rw [hh₁.natDegree_map,
      ← hh₁.natDegree_map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[ℚ_[p]])),
      hh₁map, hh₀.natDegree_map]
    exact hh₀_deg
  have hgh : g * h = f := by
    dsimp only [g, h]
    rw [← Polynomial.map_mul, hg₁h₁]
    dsimp only [f₁]
    rw [Polynomial.map_map]
    simp [e]
  have hf_deg : 1 ≤ f.natDegree := by
    rw [← hgh, hg.natDegree_mul hh]
    omega
  exact (not_irreducible_iff_exists_monic_mul hf hf_deg).mpr ⟨g, h, hg, hh, hg_deg, hh_deg, hgh⟩

private theorem norm_add_eq_left_of_norm_lt {E : Type*} [NormedField E] [IsUltrametricDist E]
    {a b : E} (hab : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_le le_rfl hab.le)) ?_
  have hmax : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    simpa [norm_neg] using IsUltrametricDist.norm_add_le_max (a + b) (-b)
  rcases le_max_iff.mp hmax with h | h
  · exact h
  · exact absurd (hab.trans_le h) (lt_irrefl _)

private theorem exists_isRoot_of_eq_deriv_sq_mul {R : Type*} [CommRing R] [HenselianLocalRing R]
    (G : R[X]) (y₀ c₀ : R) (hc₀ : c₀ ∈ IsLocalRing.maximalIdeal R)
    (hdiv : G.eval y₀ = G.derivative.eval y₀ * G.derivative.eval y₀ * c₀) :
    ∃ z₀ : R, G.IsRoot z₀ := by
  set d : R := G.derivative.eval y₀
  set T : R[X] := Polynomial.taylor y₀ G
  let hcoeff : ℕ → R := fun k ↦
    if k = 0 then c₀ else if k = 1 then 1 else T.coeff k * d ^ (k - 2)
  let H : R[X] := ∑ k ∈ Finset.range (T.natDegree + 2), C (hcoeff k) * X ^ k
  have hH_coeff : ∀ k : ℕ, H.coeff k = if k ≤ T.natDegree + 1 then hcoeff k else 0 := by
    intro k
    dsimp only [H]
    rw [finsetSum_coeff]
    simp [Finset.sum_ite_eq, Nat.lt_succ_iff]
  have hH_eval0 : H.eval 0 = c₀ := by
    rw [← coeff_zero_eq_eval_zero, hH_coeff 0]
    simp [hcoeff]
  have hH'_eval0 : H.derivative.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, hH_coeff 1]
    simp [hcoeff]
  have hG_taylor : ∀ t : R, d * d * H.eval t = G.eval (d * t + y₀) := by
    intro t
    have hcomp : C (d * d) * H = T.comp (C d * X) := by
      ext k
      rw [coeff_C_mul, hH_coeff k, Polynomial.comp_C_mul_X_coeff]
      by_cases hk : k ≤ T.natDegree + 1
      · simp only [hk, ↓reduceIte]
        rcases k with _ | _ | k
        · simp [hcoeff, hdiv, T, Polynomial.taylor_coeff_zero]
        · simp [hcoeff, T, Polynomial.taylor_coeff_one, d]
        · have hk2 : k + 1 + 1 - 2 = k := by omega
          simp only [hcoeff, show k + 1 + 1 ≠ 0 by omega, ↓reduceIte,
            show k + 1 + 1 ≠ 1 by omega, hk2]
          ring
      · have hT0 : T.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hk, hT0]
    calc d * d * H.eval t = (C (d * d) * H).eval t := by simp
      _ = (T.comp (C d * X)).eval t := by rw [hcomp]
      _ = G.eval (d * t + y₀) := by simp [T, Polynomial.taylor_eval]
  have hH_eval0_mem : H.eval 0 ∈ IsLocalRing.maximalIdeal R := hH_eval0 ▸ hc₀
  have hH'_unit :
      IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (H.derivative.eval 0)) := by
    rw [hH'_eval0, map_one]
    exact isUnit_one
  obtain ⟨t, ht, _⟩ := Polynomial.exists_isRoot_sub_mem H hH_eval0_mem hH'_unit
  refine ⟨d * t + y₀, ?_⟩
  rw [IsRoot, ← hG_taylor t, ht.eq_zero, mul_zero]

private theorem exists_root_of_congr_root_general {p : ℕ} [Fact p.Prime]
    (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (ψ : ℤ_[p] →+* L) (g : ℤ_[p][X]) (y : L)
    (hι_mem : ∀ a : ℤ_[p], ψ a ∈ 𝒪[L])
    (hy_mem : y ∈ 𝒪[L])
    (hd_ne : (g.derivative.map ψ).eval y ≠ 0)
    (hc_mem :
      ((g.map ψ).eval y / ((g.derivative.map ψ).eval y) ^ 2) ∈ 𝒪[L])
    (hc_unit : ∀ u : L, u ∈ 𝒪[L] →
      ((g.map ψ).eval y / ((g.derivative.map ψ).eval y) ^ 2) * u ≠ 1) :
    ∃ z : L, (g.map ψ).eval z = 0 := by
  have := TauCeti.henselianLocalRing_integer L
  let ι : ℤ_[p] →+* 𝒪[L] := RingHom.codRestrict ψ 𝒪[L] hι_mem
  let y₀ : 𝒪[L] := ⟨y, hy_mem⟩
  let dL : L := (g.derivative.map ψ).eval y
  let c : L := (g.map ψ).eval y / dL ^ 2
  let c₀ : 𝒪[L] := ⟨c, hc_mem⟩
  have hcoe_comp : (algebraMap 𝒪[L] L).comp ι = ψ := by
    ext a
    rfl
  have hmap_eval : ∀ (q : ℤ_[p][X]) (z : 𝒪[L]),
      algebraMap 𝒪[L] L ((q.map ι).eval z) = (q.map ψ).eval (z : L) := by
    intro q z
    rw [eval_map, hom_eval₂, ← eval_map, hcoe_comp]
    rfl
  let G : 𝒪[L][X] := g.map ι
  have hG_eval : algebraMap 𝒪[L] L (G.eval y₀) = (g.map ψ).eval y := hmap_eval g y₀
  have hG'_eval : algebraMap 𝒪[L] L (G.derivative.eval y₀) = dL := by
    dsimp only [G]
    rw [derivative_map]
    exact hmap_eval g.derivative y₀
  have hc₀_mul : G.eval y₀ = G.derivative.eval y₀ * G.derivative.eval y₀ * c₀ := by
    apply Subtype.ext
    change algebraMap 𝒪[L] L (G.eval y₀) =
      algebraMap 𝒪[L] L (G.derivative.eval y₀) *
        algebraMap 𝒪[L] L (G.derivative.eval y₀) * (c₀ : L)
    rw [hG_eval, hG'_eval]
    change (g.map ψ).eval y = dL * dL * ((g.map ψ).eval y / dL ^ 2)
    have hdL0 : dL ≠ 0 := hd_ne
    field_simp
  have hc₀_mem : c₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 : (c₀ : L) * ((u⁻¹ : 𝒪[L]ˣ) : L) = 1 := by
      have hu1 : c₀ * (u⁻¹ : 𝒪[L]ˣ) = 1 := hu ▸ Units.mul_inv u
      exact congrArg Subtype.val hu1
    exact hc_unit ((u⁻¹ : 𝒪[L]ˣ) : L) (u⁻¹ : 𝒪[L]ˣ).1.2 h1
  obtain ⟨z₀, hz₀⟩ := exists_isRoot_of_eq_deriv_sq_mul G y₀ c₀ hc₀_mem hc₀_mul
  refine ⟨(z₀ : L), ?_⟩
  have h0 := congrArg (algebraMap 𝒪[L] L) hz₀.eq_zero
  rw [hmap_eval g z₀, map_zero] at h0
  exact h0

private theorem spectralNorm_congr_root_props {p : ℕ} [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {f g : ℤ_[p][X]} {y : L} (hy_root : (f.map (algebraMap ℤ_[p] ℚ_[p])).aeval y = 0)
    (hy_int :
      let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
      ‖y‖ ≤ 1)
    {m : ℕ} (hcongr : g.map (PadicInt.toZModPow m) = f.map (PadicInt.toZModPow m))
    (hderiv :
      let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
      (p : ℝ) ^ (-(m : ℤ)) <
        ‖(f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ^ 2) :
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L
    let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
    let c : L := (g.map ψ).eval y / ((g.derivative.map ψ).eval y) ^ 2
    (∀ a : ℤ_[p], ψ a ∈ 𝒪[L]) ∧
      (y ∈ 𝒪[L]) ∧
      ((g.derivative.map ψ).eval y ≠ 0) ∧
      (c ∈ 𝒪[L]) ∧
      ∀ u : L, u ∈ 𝒪[L] → c * u ≠ 1 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L
  have := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  have hdvd : C ((p : ℤ_[p]) ^ m) ∣ g - f := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i ↦ ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, coeff_sub, map_sub,
      ← coeff_map, ← coeff_map, hcongr, sub_self]
  obtain ⟨h, hh⟩ := hdvd
  have hgf : g = f + C ((p : ℤ_[p]) ^ m) * h := by rw [← hh]; ring
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  have hψ_eval : ∀ (q : ℤ_[p][X]) (z : L),
      (q.map (algebraMap ℤ_[p] ℚ_[p])).aeval z = (q.map ψ).eval z := by
    intro q z
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
  have hψ_norm : ∀ a : ℤ_[p], ‖ψ a‖ = ‖a‖ := by
    intro a
    change ‖algebraMap ℚ_[p] L (algebraMap ℤ_[p] ℚ_[p] a)‖ = ‖a‖
    rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap]
    change ((TauCeti.normalizedAbsoluteValue ℚ_[p] (a : ℚ_[p]) : NNReal) : ℝ) = ‖a‖
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm]
    rfl
  have hnorm_le_one : ∀ q : ℤ_[p][X], ‖(q.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ≤ 1 := by
    intro q
    rw [hψ_eval q y, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
    rw [coeff_map, norm_mul, norm_pow, hψ_norm]
    calc ‖q.coeff i‖ * ‖y‖ ^ i
        ≤ 1 * 1 := mul_le_mul (PadicInt.norm_le_one _) (pow_le_one₀ (norm_nonneg _) hy_int)
          (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hp_norm : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    have hcoe : (p : L) = algebraMap ℚ_[p] L (p : ℚ_[p]) := by simp
    rw [hcoe, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
    change ((TauCeti.normalizedAbsoluteValue ℚ_[p] (p : ℚ_[p]) : NNReal) : ℝ) = (p : ℝ)⁻¹
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm]
    exact Padic.norm_p
  have hpm_norm : ‖ψ ((p : ℤ_[p]) ^ m)‖ = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [map_pow, map_natCast, norm_pow, hp_norm, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hgy_le : ‖(g.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [hgf, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_add, map_mul,
      hy_root, zero_add, aeval_C]
    change ‖ψ ((p : ℤ_[p]) ^ m) * (h.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ≤
      (p : ℝ) ^ (-(m : ℤ))
    rw [norm_mul, hpm_norm]
    exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) (hnorm_le_one h)
  have hg'y_sub : ‖(g.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y -
      (f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    have hderiv_eq : g.derivative - f.derivative = C ((p : ℤ_[p]) ^ m) * h.derivative := by
      rw [← derivative_sub, hh, derivative_C_mul]
    rw [← map_sub, ← Polynomial.map_sub, hderiv_eq, Polynomial.map_mul, Polynomial.map_C,
      map_mul, aeval_C]
    change ‖ψ ((p : ℤ_[p]) ^ m) * (h.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ≤
      (p : ℝ) ^ (-(m : ℤ))
    rw [norm_mul, hpm_norm]
    exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) (hnorm_le_one h.derivative)
  have hpm_lt_f' : (p : ℝ) ^ (-(m : ℤ)) < ‖(f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ :=
    hderiv.trans_le (by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (hnorm_le_one f.derivative))
  have hg'y_norm : ‖(g.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ =
      ‖(f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ := by
    have hadd : (g.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y =
        (f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y +
          ((g.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y -
            (f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y) := by ring
    rw [hadd]
    exact norm_add_eq_left_of_norm_lt (hg'y_sub.trans_lt hpm_lt_f')
  have hhensel_norm :
      ‖(g.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ <
        ‖(g.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ^ 2 := by
    rw [hg'y_norm]
    exact hgy_le.trans_lt hderiv
  have hd_sq_pos : 0 < ‖(g.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ^ 2 :=
    (norm_nonneg _).trans_lt hhensel_norm
  have hd_ne : (g.derivative.map ψ).eval y ≠ 0 := by
    intro hd0
    rw [hψ_eval g.derivative y, hd0, norm_zero, zero_pow two_ne_zero] at hd_sq_pos
    exact lt_irrefl 0 hd_sq_pos
  have hc_lt :
      ‖(g.map ψ).eval y / ((g.derivative.map ψ).eval y) ^ 2‖ < 1 := by
    rw [← hψ_eval g y, ← hψ_eval g.derivative y, norm_div, norm_pow]
    exact (div_lt_one hd_sq_pos).mpr hhensel_norm
  have hmem_iff : ∀ x : L, x ∈ 𝒪[L] ↔ ‖x‖ ≤ 1 := fun x ↦
    (ValuativeRel.valuation L).vle_iff_le.symm.trans (by
      simp)
  refine ⟨fun a ↦ ?_, ?_, hd_ne, ?_, fun u hu hcu ↦ ?_⟩
  · rw [hmem_iff, hψ_norm]
    exact PadicInt.norm_le_one a
  · rw [hmem_iff]
    exact hy_int
  · rw [hmem_iff]
    exact hc_lt.le
  · rw [hmem_iff] at hu
    have hone_lt : (1 : ℝ) < 1 := by
      calc (1 : ℝ) = ‖(1 : L)‖ := norm_one.symm
        _ = ‖_ * u‖ := by rw [hcu]
        _ = ‖_‖ * ‖u‖ := norm_mul _ u
        _ ≤ ‖_‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < 1 := by simpa using hc_lt
    exact lt_irrefl 1 hone_lt

private theorem exists_root_of_congr_root {p : ℕ} [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {f g : ℤ_[p][X]} {y : L} (hy_root : (f.map (algebraMap ℤ_[p] ℚ_[p])).aeval y = 0)
    (hy_int :
      let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
      ‖y‖ ≤ 1)
    {m : ℕ} (hcongr : g.map (PadicInt.toZModPow m) = f.map (PadicInt.toZModPow m))
    (hderiv :
      let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
      (p : ℝ) ^ (-(m : ℤ)) <
        ‖(f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ^ 2) :
    ∃ z : L, (g.map (algebraMap ℤ_[p] ℚ_[p])).aeval z = 0 := by
  obtain ⟨hι_vle, hy_vle, hd_ne, hc_vle, hc_unit⟩ :=
    spectralNorm_congr_root_props L hy_root hy_int hcongr hderiv
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] L
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  obtain ⟨z, hz⟩ := exists_root_of_congr_root_general L
    ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])) g y hι_vle hy_vle hd_ne hc_vle hc_unit
  refine ⟨z, ?_⟩
  rwa [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]

/-- **Hensel's Lemma (Form 1, approximate root in a finite extension)**: if `f, g : ℤ_[p][X]` with
`g` monic, `L / ℚ_[p]` is a finite extension of degree `< g.natDegree`, `y ∈ L` has `‖y‖ ≤ 1` and
`f(y) = 0`, `g ≡ f (mod p ^ m)`, and `p ^ (-m) < ‖f'(y)‖ ^ 2`, then `g` is reducible in
`ℤ_[p][X]`. -/
theorem not_irreducible_of_congr_root {p : ℕ} [Fact p.Prime]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {f g : ℤ_[p][X]} (hg : g.Monic) (hlt : Module.finrank ℚ_[p] L < g.natDegree)
    {y : L} (hy_root : (f.map (algebraMap ℤ_[p] ℚ_[p])).aeval y = 0)
    (hy_int :
      let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
      ‖y‖ ≤ 1)
    {m : ℕ} (hcongr : g.map (PadicInt.toZModPow m) = f.map (PadicInt.toZModPow m))
    (hderiv :
      let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
      (p : ℝ) ^ (-(m : ℤ)) <
        ‖(f.derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ^ 2) :
    ¬ Irreducible g := by
  obtain ⟨z, hz_root⟩ := exists_root_of_congr_root L hy_root hy_int hcongr hderiv
  have hint_z : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ_[p] z hz_root
  have hmin_monic : (minpoly ℚ_[p] z).Monic := minpoly.monic hint_z
  have hmin_pos : 1 ≤ (minpoly ℚ_[p] z).natDegree := minpoly.natDegree_pos hint_z
  have hmin_le : (minpoly ℚ_[p] z).natDegree ≤ Module.finrank ℚ_[p] L :=
    minpoly.natDegree_le z
  have hg_padic_monic : (g.map (algebraMap ℤ_[p] ℚ_[p])).Monic := hg.map _
  have hQ_monic : Q.Monic := hmin_monic.of_mul_monic_left (hQ ▸ hg_padic_monic)
  have hQ_pos : 1 ≤ Q.natDegree := by
    have hdeg_mul := hmin_monic.natDegree_mul hQ_monic
    rw [← hQ, hg.natDegree_map] at hdeg_mul
    linarith [hmin_le.trans_lt hlt]
  have hg_padic_pos : 1 ≤ (g.map (algebraMap ℤ_[p] ℚ_[p])).natDegree := by
    rw [hg.natDegree_map]
    omega
  rw [irreducible_iff_irreducible_map_padic hg]
  exact (not_irreducible_iff_exists_monic_mul hg_padic_monic hg_padic_pos).mpr
    ⟨minpoly ℚ_[p] z, Q, hmin_monic, hQ_monic, hmin_pos, hQ_pos, hQ.symm⟩

end Papers.arxiv_2408_10534
