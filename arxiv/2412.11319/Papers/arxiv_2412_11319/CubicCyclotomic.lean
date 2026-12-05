module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Cyclotomic Integrality Lemma for Depressed Real Cubics

This module isolates the cyclotomic field-extension integrality lemma
`cubic_two_cos_int_of_rat_angle` used in the eventually-all-one branch (`PeriodicAllOne`) of
Theorem 6.5 in Section 6 of Miska, Sobolewski, and Ulas (`arXiv:2412.11319v2`).

## Main declarations

* `cubic_two_cos_int_of_rat_angle`: if `a, b ∈ ℤ \ {0}` and `X^3 - a X - b` has a real root `ρ`
  and a nonreal complex root `w`, and `(a / b) * ρ - 1 = 2 * cos (2 * θ)` for a rational multiple
  `θ` of `π`, then `2 * cos (2 * θ) ∈ ℤ`.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5 (`\label{period}`, lines 509–533).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_11319

private lemma exists_pos_exp_pow_eq_one_of_rat {θ : ℝ} {q : ℚ} (hq : θ / Real.pi = (q : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ (Complex.exp ((2 * θ : ℝ) * Complex.I)) ^ n = 1 := by
  refine ⟨q.den, q.pos, ?_⟩
  rw [← Complex.exp_nat_mul]
  have hθ : θ = (q.num : ℝ) / (q.den : ℝ) * Real.pi := by
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast q.num_div_den.symm
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hq_eq] at hq
    field_simp [hpi] at hq ⊢
    linarith
  have harg : (q.den : ℂ) * ((2 * θ : ℝ) * Complex.I) =
      (q.num : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmul : (q.den : ℝ) * (2 * θ) = (q.num : ℝ) * (2 * Real.pi) := by
      rw [hθ]; field_simp [hden_ne]
    have hmul_c : ((q.den : ℝ) * (2 * θ) : ℂ) = ((q.num : ℝ) * (2 * Real.pi) : ℂ) := by
      exact_mod_cast hmul
    push_cast at hmul_c ⊢
    linear_combination hmul_c * Complex.I
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I q.num

private lemma two_cos_eq_exp_add_inv (θ : ℝ) :
    ((2 * Real.cos (2 * θ) : ℝ) : ℂ) =
      Complex.exp ((2 * θ : ℝ) * Complex.I) + (Complex.exp ((2 * θ : ℝ) * Complex.I))⁻¹ := by
  have hcos : ((Real.cos (2 * θ) : ℝ) : ℂ) =
      (Complex.exp ((2 * θ : ℝ) * Complex.I) + Complex.exp (-((2 * θ : ℝ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1
    simp [neg_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hcos, ← Complex.exp_neg]
  ring

private lemma isIntegral_two_cos_of_rat {θ : ℝ} (hq : ∃ q : ℚ, θ / Real.pi = (q : ℝ)) :
    IsIntegral ℤ ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
  obtain ⟨q, hq⟩ := hq
  obtain ⟨n, hn, hpow⟩ := exists_pos_exp_pow_eq_one_of_rat hq
  set ζ : ℂ := Complex.exp ((2 * θ : ℝ) * Complex.I)
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hpow]
  have hζinv_int : IsIntegral ℤ ζ⁻¹ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [inv_pow, hpow]
  rw [two_cos_eq_exp_add_inv]
  exact hζ_int.add hζinv_int

/-- If `a, b ∈ ℤ \ {0}` and `X^3 - a X - b` has a real root `ρ` and a nonreal complex root `w`,
and `u = (a / b) * ρ - 1` equals `2 * cos (2 * θ)` for a rational multiple `θ` of `π`, then
`u ∈ ℤ`. -/
theorem cubic_two_cos_int_of_rat_angle {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {ρ θ : ℝ} {w : ℂ} (hw_im : w.im ≠ 0)
    (hρ : ρ ^ 3 - (a : ℝ) * ρ - (b : ℝ) = 0)
    (hw : w ^ 3 - (a : ℂ) * w - (b : ℂ) = 0)
    (hu_eq : (a : ℝ) / (b : ℝ) * ρ - 1 = 2 * Real.cos (2 * θ))
    (hrat : ∃ q : ℚ, θ / Real.pi = (q : ℝ)) :
    ∃ k : ℤ, 2 * Real.cos (2 * θ) = (k : ℝ) := by
  obtain ⟨q, hq⟩ := hrat
  obtain ⟨n, hn, hζpow⟩ := exists_pos_exp_pow_eq_one_of_rat hq
  set ζ : ℂ := Complex.exp ((2 * θ : ℝ) * Complex.I)
  set u : ℂ := ((2 * Real.cos (2 * θ) : ℝ) : ℂ)
  have hu_ζ : u = ζ + ζ⁻¹ := two_cos_eq_exp_add_inv θ
  have hu_int : IsIntegral ℤ u := isIntegral_two_cos_of_rat ⟨q, hq⟩
  have hQ_poly : Polynomial.aeval u
      (Polynomial.C ((b : ℚ) ^ 2) * (Polynomial.X + 1) ^ 3 -
        Polynomial.C ((a : ℚ) ^ 3) * (Polynomial.X + 2)) = 0 := by
    have hb_r : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hreal : (b : ℝ) ^ 2 * (2 * Real.cos (2 * θ) + 1) ^ 3 -
        (a : ℝ) ^ 3 * (2 * Real.cos (2 * θ) + 2) = 0 := by
      rw [← hu_eq]
      have h1 : (a : ℝ) / (b : ℝ) * ρ - 1 + 1 = (a : ℝ) * ρ / (b : ℝ) := by ring
      have h2 : (a : ℝ) / (b : ℝ) * ρ - 1 + 2 = (a : ℝ) * ρ / (b : ℝ) + 1 := by ring
      rw [h1, h2]
      field_simp [hb_r]
      linear_combination (a : ℝ) ^ 3 * hρ
    simp only [map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, Polynomial.aeval_C,
      Polynomial.aeval_X, eq_ratCast]
    have hc : (((b : ℝ) ^ 2 * (2 * Real.cos (2 * θ) + 1) ^ 3 -
        (a : ℝ) ^ 3 * (2 * Real.cos (2 * θ) + 2) : ℝ) : ℂ) = 0 := by
      exact_mod_cast hreal
    simpa [u] using hc
  let Q : Polynomial ℚ :=
    Polynomial.C ((b : ℚ) ^ 2) * (Polynomial.X + 1) ^ 3 -
      Polynomial.C ((a : ℚ) ^ 3) * (Polynomial.X + 2)
  set u₂ : ℂ := ((a : ℂ) / (b : ℂ)) * w - 1
  set u₃ : ℂ := ((a : ℂ) / (b : ℂ)) * star w - 1
  have hu₂_im : u₂.im ≠ 0 := by
    have hcast : ((a : ℂ) / (b : ℂ)) = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [show u₂ = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) * w - 1 from by rw [← hcast]]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.one_im, sub_zero]
    exact mul_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)) hw_im
  have hu₃_im : u₃.im ≠ 0 := by
    have hcast : ((a : ℂ) / (b : ℂ)) = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [show u₃ = (((a : ℝ) / (b : ℝ) : ℝ) : ℂ) * star w - 1 from by rw [← hcast]]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.one_im, sub_zero, Complex.star_def, Complex.conj_im]
    exact mul_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb))
      (neg_ne_zero.mpr hw_im)
  have hQ_factor : Polynomial.map (algebraMap ℚ ℂ) Q =
      Polynomial.C ((b : ℂ) ^ 2) *
        (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) := by
    have ha_c : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hb_c : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hρ_c : (ρ : ℂ) ^ 3 - (a : ℂ) * (ρ : ℂ) - (b : ℂ) = 0 := by exact_mod_cast hρ
    have hwbar : star w ^ 3 - (a : ℂ) * star w - (b : ℂ) = 0 := by
      have := congr_arg star hw
      simpa [map_sub, map_mul, map_pow] using this
    have hne_w_ρ : w ≠ (ρ : ℂ) := fun h ↦ hw_im (by rw [h]; exact Complex.ofReal_im ρ)
    have hne_wb_ρ : star w ≠ (ρ : ℂ) := fun h ↦ by
      have : (star w).im = 0 := by rw [h]; exact Complex.ofReal_im ρ
      rw [Complex.star_def, Complex.conj_im] at this
      exact hw_im (by linarith)
    have hne_w_wb : w ≠ star w := fun h ↦ by
      have := congr_arg Complex.im h
      rw [Complex.star_def, Complex.conj_im] at this
      exact hw_im (by linarith)
    have hsum1 : w ^ 2 + w * (ρ : ℂ) + (ρ : ℂ) ^ 2 - (a : ℂ) = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne_w_ρ) (by linear_combination hw - hρ_c)
    have hsum2 : star w ^ 2 + star w * (ρ : ℂ) + (ρ : ℂ) ^ 2 - (a : ℂ) = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne_wb_ρ) (by linear_combination hwbar - hρ_c)
    have hvieta1 : w + star w + (ρ : ℂ) = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne_w_wb) (by linear_combination hsum1 - hsum2)
    have hvieta2 : w * star w + (w + star w) * (ρ : ℂ) = -(a : ℂ) := by
      have hws : star w = -(w + (ρ : ℂ)) := by linear_combination hvieta1
      rw [hws]; linear_combination -hsum1
    have hvieta3 : w * star w * (ρ : ℂ) = (b : ℂ) := by
      have hww : w * star w = (ρ : ℂ) ^ 2 - (a : ℂ) := by
        linear_combination hvieta2 - (ρ : ℂ) * hvieta1
      rw [hww]; linear_combination hρ_c
    have hu_c : u = ((a : ℂ) / (b : ℂ)) * (ρ : ℂ) - 1 := by
      have hre : (2 * Real.cos (2 * θ) : ℝ) = (a : ℝ) / (b : ℝ) * ρ - 1 := hu_eq.symm
      have hc : (((2 * Real.cos (2 * θ) : ℝ) : ℂ)) =
          (((a : ℝ) / (b : ℝ) * ρ - 1 : ℝ) : ℂ) := congrArg ((↑) : ℝ → ℂ) hre
      simpa [u] using hc
    have hs1 : u + u₂ + u₃ = -3 := by
      rw [hu_c]; dsimp only [u₂, u₃]; linear_combination ((a : ℂ) / (b : ℂ)) * hvieta1
    have hs2 : u * u₂ + u₂ * u₃ + u₃ * u = 3 - (a : ℂ) ^ 3 / (b : ℂ) ^ 2 := by
      rw [hu_c]; dsimp only [u₂, u₃]
      field_simp [hb_c]
      linear_combination (a : ℂ) ^ 2 * hvieta2 - 2 * (a : ℂ) * (b : ℂ) * hvieta1
    have hs3 : u * u₂ * u₃ = 2 * (a : ℂ) ^ 3 / (b : ℂ) ^ 2 - 1 := by
      rw [hu_c]; dsimp only [u₂, u₃]
      field_simp [hb_c]
      linear_combination (a : ℂ) ^ 3 * hvieta3 - (a : ℂ) ^ 2 * (b : ℂ) * hvieta2 +
        (a : ℂ) * (b : ℂ) ^ 2 * hvieta1
    have hQ_map : Polynomial.map (algebraMap ℚ ℂ) Q =
        Polynomial.C ((b : ℂ) ^ 2) * (Polynomial.X + 1) ^ 3 -
          Polynomial.C ((a : ℂ) ^ 3) * (Polynomial.X + 2) := by
      simp [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
    rw [hQ_map]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have h_expand : (b : ℂ) ^ 2 * (x - u) * (x - u₂) * (x - u₃) =
        (b : ℂ) ^ 2 * (x ^ 3 - (u + u₂ + u₃) * x ^ 2 +
          (u * u₂ + u₂ * u₃ + u₃ * u) * x - u * u₂ * u₃) := by ring
    rw [h_expand, hs1, hs2, hs3]
    field_simp [hb_c]
    ring
  have hu_alg : IsIntegral ℚ u := hu_int.tower_top
  set p := minpoly ℚ u
  have hp_dvd : p ∣ Q := minpoly.dvd ℚ u hQ_poly
  have hp_map_dvd : Polynomial.map (algebraMap ℚ ℂ) p ∣ Polynomial.map (algebraMap ℚ ℂ) Q :=
    Polynomial.map_dvd (algebraMap ℚ ℂ) hp_dvd
  have hp_roots_real : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0 := by
    intro z hz
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    have hζ_alg : IsIntegral ℚ ζ := by
      refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
      simp [hζpow]
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hζ_alg
    have hu_mem : u ∈ K := by
      have hζ_mem : ζ ∈ K := IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)
      rw [hu_ζ]; exact K.add_mem hζ_mem (K.inv_mem hζ_mem)
    let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({u} : Set ℂ)
    have hLK : L ≤ K := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hu_mem)
    let eL : AdjoinRoot p ≃ₐ[ℚ] L :=
      IntermediateField.adjoinRootEquivAdjoin ℚ hu_alg
    let σ₀ : AdjoinRoot p →ₐ[ℚ] ℂ := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ ℂ) z hz
    let σ : L →ₐ[ℚ] ℂ := σ₀.comp eL.symm.toAlgHom
    have hσ_u : σ ⟨u, IntermediateField.subset_adjoin ℚ {u} (Set.mem_singleton u)⟩ = z := by
      have hgen : eL (AdjoinRoot.root p) =
          ⟨u, IntermediateField.subset_adjoin ℚ {u} (Set.mem_singleton u)⟩ :=
        IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hu_alg
      have hsymm : eL.symm ⟨u, IntermediateField.subset_adjoin ℚ {u} (Set.mem_singleton u)⟩ =
          AdjoinRoot.root p := by
        rw [← hgen, AlgEquiv.symm_apply_apply]
      change σ₀ (eL.symm ⟨u, IntermediateField.subset_adjoin ℚ {u} (Set.mem_singleton u)⟩) = z
      rw [hsymm]
      exact AdjoinRoot.liftAlgHom_root p (Algebra.ofId ℚ ℂ) z hz
    let incl : L →ₐ[ℚ] K := IntermediateField.inclusion hLK
    let _ : Algebra L K := incl.toRingHom.toAlgebra
    have : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := L)
    let _ : Algebra L ℂ := σ.toRingHom.toAlgebra
    let τ : K →ₐ[L] ℂ := IsAlgClosed.lift
    set ζ' : ℂ := τ ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
    have hζ'_pow : ζ' ^ n = 1 := by
      have h1 : (⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ : K) ^ n = 1 :=
        Subtype.ext hζpow
      have hτ := congr_arg τ h1
      rw [map_pow, map_one] at hτ
      exact hτ
    have hζ'_norm : ‖ζ'‖ = 1 := by
      have h1 : ‖ζ'‖ ^ n = 1 := by rw [← norm_pow, hζ'_pow, norm_one]
      have hnn : 0 ≤ ‖ζ'‖ := norm_nonneg ζ'
      rcases lt_trichotomy ‖ζ'‖ 1 with hlt | heq | hgt
      · exfalso
        have hlt' := pow_lt_pow_left₀ hlt hnn hn.ne'
        rw [one_pow] at hlt'; linarith
      · exact heq
      · exfalso
        have hgt' := pow_lt_pow_left₀ hgt zero_le_one hn.ne'
        rw [one_pow] at hgt'; linarith
    have hζ'_inv : ζ'⁻¹ = star ζ' := by
      have hmul : ζ' * star ζ' = 1 := by
        have := Complex.mul_conj ζ'
        rw [Complex.normSq_eq_norm_sq, hζ'_norm] at this
        simpa [Complex.star_def] using this
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hz_eq : z = ζ' + ζ'⁻¹ := by
      have huK : (⟨u, hu_mem⟩ : K) =
          incl ⟨u, IntermediateField.subset_adjoin ℚ {u} (Set.mem_singleton u)⟩ := rfl
      have hτ_u : τ ⟨u, hu_mem⟩ = z := by
        rw [huK]
        change τ (algebraMap L K _) = z
        rw [AlgHom.commutes]
        exact hσ_u
      have hsumK : (⟨u, hu_mem⟩ : K) =
          ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ +
            (⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ : K)⁻¹ :=
        Subtype.ext hu_ζ
      rw [← hτ_u, hsumK, map_add, map_inv₀]
    rw [hz_eq, hζ'_inv, Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]
  have hp_deg1 : p.natDegree = 1 := by
    have hpos : 0 < p.natDegree := minpoly.natDegree_pos hu_alg
    have hp_monic : (Polynomial.map (algebraMap ℚ ℂ) p).Monic :=
      (minpoly.monic hu_alg).map _
    have hcard_roots : (Polynomial.map (algebraMap ℚ ℂ) p).roots.card = p.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective p]
      exact (IsAlgClosed.splits (Polynomial.map (algebraMap ℚ ℂ) p)).natDegree_eq_card_roots.symm
    have hsub_roots : (Polynomial.map (algebraMap ℚ ℂ) p).roots ≤
        (Polynomial.map (algebraMap ℚ ℂ) Q).roots := by
      refine Polynomial.roots.le_of_dvd ?_ hp_map_dvd
      rw [hQ_factor]
      have hb_c : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hb_c))
        (Polynomial.X_sub_C_ne_zero u)) (Polynomial.X_sub_C_ne_zero u₂))
        (Polynomial.X_sub_C_ne_zero u₃)
    have hQ_roots : (Polynomial.map (algebraMap ℚ ℂ) Q).roots = {u, u₂, u₃} := by
      rw [hQ_factor]
      have hb_c : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have h0 : Polynomial.C ((b : ℂ) ^ 2) ≠ 0 := Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hb_c)
      have h1 : Polynomial.C ((b : ℂ) ^ 2) * (Polynomial.X - Polynomial.C u) ≠ 0 :=
        mul_ne_zero h0 (Polynomial.X_sub_C_ne_zero u)
      have h2 : Polynomial.C ((b : ℂ) ^ 2) * (Polynomial.X - Polynomial.C u) *
          (Polynomial.X - Polynomial.C u₂) ≠ 0 :=
        mul_ne_zero h1 (Polynomial.X_sub_C_ne_zero u₂)
      rw [Polynomial.roots_mul (mul_ne_zero h2 (Polynomial.X_sub_C_ne_zero u₃)),
        Polynomial.roots_mul h2, Polynomial.roots_mul h1,
        Polynomial.roots_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
        Polynomial.roots_X_sub_C]
      simp [Multiset.insert_eq_cons]
    have hnot2 : u₂ ∉ (Polynomial.map (algebraMap ℚ ℂ) p).roots := fun hm ↦
      hu₂_im (hp_roots_real u₂ (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact (Polynomial.mem_roots hp_monic.ne_zero).mp hm))
    have hnot3 : u₃ ∉ (Polynomial.map (algebraMap ℚ ℂ) p).roots := fun hm ↦
      hu₃_im (hp_roots_real u₃ (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact (Polynomial.mem_roots hp_monic.ne_zero).mp hm))
    have hle_sing : (Polynomial.map (algebraMap ℚ ℂ) p).roots ≤ ({u} : Multiset ℂ) := by
      rw [hQ_roots] at hsub_roots
      rw [Multiset.le_iff_count] at hsub_roots ⊢
      intro x
      by_cases hx : x = u
      · subst hx
        have h1 : Multiset.count u ({u, u₂, u₃} : Multiset ℂ) = 1 := by
          have hu_im : u.im = 0 := Complex.ofReal_im _
          have h12 : u ≠ u₂ := fun h ↦ hu₂_im (h ▸ hu_im)
          have h13 : u ≠ u₃ := fun h ↦ hu₃_im (h ▸ hu_im)
          simp [h12, h13]
        have hcnt := hsub_roots u
        rw [h1] at hcnt
        simpa using hcnt
      · have h0 : Multiset.count x (Polynomial.map (algebraMap ℚ ℂ) p).roots = 0 := by
          by_contra hne
          have hmem : x ∈ (Polynomial.map (algebraMap ℚ ℂ) p).roots :=
            Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
          have hmemQ : x ∈ ({u, u₂, u₃} : Multiset ℂ) :=
            Multiset.subset_of_le (Multiset.le_iff_count.mpr hsub_roots) hmem
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmemQ
          rcases hmemQ with rfl | rfl | rfl
          · exact hx rfl
          · exact hnot2 hmem
          · exact hnot3 hmem
        simp [h0]
    have hcard_le : p.natDegree ≤ 1 := by
      rw [← hcard_roots]
      exact (Multiset.card_le_card hle_sing).trans_eq (Multiset.card_singleton u)
    omega
  have hu_rat : u ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    have hp_eq : p = Polynomial.X - Polynomial.C (-p.coeff 0) := by
      have hdeg := Polynomial.eq_X_add_C_of_natDegree_le_one hp_deg1.le
      have hlc : p.coeff 1 = 1 := by
        have h := (minpoly.monic hu_alg).leadingCoeff
        rw [Polynomial.leadingCoeff, hp_deg1] at h
        exact h
      rw [hdeg, hlc]; simp [sub_eq_add_neg]
    have hroot : Polynomial.aeval u p = 0 := minpoly.aeval ℚ u
    rw [hp_eq] at hroot
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, sub_eq_zero] at hroot
    exact ⟨-p.coeff 0, hroot.symm⟩
  obtain ⟨k, hk⟩ := hu_int.mem_range_ratCast_iff.mp hu_rat
  refine ⟨k, ?_⟩
  exact_mod_cast (by simpa [u] using hk.symm : ((2 * Real.cos (2 * θ) : ℝ) : ℂ) = ((k : ℤ) : ℂ))

end Papers.arxiv_2412_11319
