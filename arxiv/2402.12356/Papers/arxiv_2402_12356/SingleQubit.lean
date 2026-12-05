module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Zindorf, Sougato Bose, "All You Need is
   pi: Quantum Computing with Hermitian Gates", arXiv:2402.12356,
   https://arxiv.org/abs/2402.12356, DOI: https://doi.org/10.22331/q-2025-12-02-1925. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12356.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Decompositions and Axis Transformations (Sections 2.1–2.2)

This module formalizes Section 2.1 and the axis-transformation results of Section 2.2 of Ben Zindorf
and Sougato Bose, *All You Need is pi: Quantum Computing with Hermitian Gates* (`arXiv:2402.12356`):

## Main results

* `Papers.arxiv_2402_12356.lem_2_rpi`: Lemma 1 (`lem:2_rpi`) — any Bloch rotation `R_v(λ)` is
  implemented as `Π(v₂) Π(v₁)` for any unit vector `v₁ ⊥ v` and `v₂ = R̂_v(λ/2) v₁`.
* `Papers.arxiv_2402_12356.exists_two_piRot_of_mem_SU2`,
  `exists_two_piRotSph_hemisphere_of_mem_U2`, `exists_zyz_of_mem_SU2`: universal single-qubit
  two-`Π` and `ZYZ` Euler decompositions.
* `Papers.arxiv_2402_12356.lem_sq_trans`: Lemma 2 (`lem:sq_trans`) — axis transformation of
  `Π`-rotations via `midpointAxes`.
* `Papers.arxiv_2402_12356.lem_1q_transform`: Lemma 3 (`lem:1q_transform`) — axis transformation
  of arbitrary single-qubit rotations `R_v(λ)`.
* `Papers.arxiv_2402_12356.lem_MC_transform`: Lemma 4 (`lem:MC_transform`) — axis transformation
  of arbitrary multi-controlled `U(2)` gates.
* `Papers.arxiv_2402_12356.circuit_crpi`: Circuit 1 (`qc:crpi`) — one-CNOT implementation of any
  controlled phase-`Π` gate `[e^{iψ} Π(v)]^c_t`.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

/-! ### Section 2.1: Single-qubit operators and two-`Π` decomposition -/

/-- **Lemma 1 (`lem:2_rpi`, `main.tex:299-302`)**: Any `R_v(λ) ∈ SU(2)` operator can be
implemented as `Π(v₂) Π(v₁)` where `v₁` is any unit vector perpendicular to `v` and
`v₂ = R̂_v(λ/2) v₁` (proved for all `λ : ℝ`, generalizing `λ/2 ∈ (-π, π]`). -/
theorem lem_2_rpi {v v₁ : Fin 3 → ℝ} (hv : IsUnitVec v) (hv₁ : IsUnitVec v₁)
    (hperp : v₁ ⬝ᵥ v = 0) (lam : ℝ) :
    blochRot v lam = piRot (Matrix.rodrigues v (lam / 2) *ᵥ v₁) * piRot v₁ := by
  have hv_perp : v ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact hperp
  have hv2 : Matrix.rodrigues v (lam / 2) *ᵥ v₁ =
      Real.cos (lam / 2) • v₁ + Real.sin (lam / 2) • (v ⨯₃ v₁) := by
    rw [Matrix.rodrigues_mulVec_of_unit hv, hv_perp, mul_zero, zero_smul, add_zero]
  have hdot : (Matrix.rodrigues v (lam / 2) *ᵥ v₁) ⬝ᵥ v₁ = Real.cos (lam / 2) := by
    have hcv : (v ⨯₃ v₁) ⬝ᵥ v₁ = 0 := by
      simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
    have hv1 : v₁ ⬝ᵥ v₁ = 1 := hv₁
    rw [hv2, add_dotProduct, smul_dotProduct, smul_dotProduct, hv1, hcv]
    simp
  have hcross : (Matrix.rodrigues v (lam / 2) *ᵥ v₁) ⨯₃ v₁ = -(Real.sin (lam / 2) • v) := by
    rw [hv2, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, cross_self, smul_zero, zero_add]
    have hbac : (v ⨯₃ v₁) ⨯₃ v₁ = -v := by
      have hv1sq : v₁ 0 * v₁ 0 + v₁ 1 * v₁ 1 + v₁ 2 * v₁ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using isUnitVec_dot hv₁
      have hvp : v 0 * v₁ 0 + v 1 * v₁ 1 + v 2 * v₁ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hv_perp
      ext i
      fin_cases i
      · simp [crossProduct]; linear_combination -v 0 * hv1sq + v₁ 0 * hvp
      · simp [crossProduct]; linear_combination -v 1 * hv1sq + v₁ 1 * hvp
      · simp [crossProduct]; linear_combination -v 2 * hv1sq + v₁ 2 * hvp
    rw [hbac, smul_neg]
  rw [TauCeti.pauli_mul_pauli, hdot, hcross, map_neg, map_smul, smul_neg, blochRot_eq_sub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul]
  ring

/-- For any vector `v : Fin 3 → ℝ`, there exists a unit vector `v₁` in the `xy`-plane
perpendicular to `v` (`main.tex:357`). -/
theorem exists_unit_perp_xy (v : Fin 3 → ℝ) :
    ∃ v₁ : Fin 3 → ℝ, IsUnitVec v₁ ∧ InXYPlane v₁ ∧ v₁ ⬝ᵥ v = 0 := by
  by_cases hxy : v 0 = 0 ∧ v 1 = 0
  · refine ⟨eX, isUnitVec_eX, rfl, ?_⟩
    simp [eX_zero, eX_one, eX_two, dotProduct, Fin.sum_univ_three, hxy.1]
  · set r : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
    have hr2 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases not_and_or.mp hxy with h0 | h1
      · positivity
      · positivity
    have hrpos : 0 < r := Real.sqrt_pos.mpr hr2
    have hrsq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt hr2.le
    refine ⟨![-v 1 / r, v 0 / r, 0], ?_, rfl, ?_⟩
    · rw [isUnitVec_iff_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hrne : r ≠ 0 := hrpos.ne'
      field_simp [hrne]
      linarith [hrsq]
    · simp [dotProduct, Fin.sum_univ_three]
      ring

/-- Every `U ∈ SU(2)` can be written as `blochRot v lam` for some unit vector `v` and angle
`lam` (`main.tex:188-196`). -/
theorem exists_blochRot_of_mem_SU2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (v : Fin 3 → ℝ) (lam : ℝ), IsUnitVec v ∧ U = blochRot v lam := by
  have hdet : U.det = 1 := hU.2
  have hunit : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hstar_eq : star U = U.adjugate := by
    have hmul := Matrix.mul_adjugate U
    rw [hdet, one_smul] at hmul
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
    calc star U = star U * 1 := (mul_one _).symm
      _ = star U * (U * U.adjugate) := by rw [hmul]
      _ = (star U * U) * U.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = U.adjugate := by rw [h1, one_mul]
  have h11 : U 1 1 = star (U 0 0) := by
    have h := congrFun (congrFun hstar_eq 0) 0
    simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero] at h
    exact h.symm
  have h01 : U 0 1 = -star (U 1 0) := by
    have h := congrFun (congrFun hstar_eq 0) 1
    simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    have h' := congrArg Neg.neg h
    simpa using h'.symm
  have hnorm : Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 := by
    have h := congrFun (congrFun hunit 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h
    simp only [Matrix.star_apply, h01, star_neg, mul_neg, neg_mul, neg_neg,
      Complex.star_def, Complex.mul_conj', Complex.norm_conj] at h
    have h' : ((‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_pow] using h
    simpa only [Complex.normSq_eq_norm_sq] using Complex.ofReal_injective h'
  set a : ℝ := (U 0 0).re
  set b : ℝ := -(U 0 0).im
  set c : ℝ := -(U 1 0).im
  set d : ℝ := (U 1 0).re
  have hU00 : U 0 0 = (a : ℂ) - Complex.I * (b : ℂ) := by
    apply Complex.ext <;> simp [a, b]
  have hU10 : U 1 0 = (d : ℂ) - Complex.I * (c : ℂ) := by
    apply Complex.ext <;> simp [c, d]
  have hU01 : U 0 1 = -(d : ℂ) - Complex.I * (c : ℂ) := by
    rw [h01, hU10]; apply Complex.ext <;> simp
  have hU11 : U 1 1 = (a : ℂ) + Complex.I * (b : ℂ) := by
    rw [h11, hU00]; apply Complex.ext <;> simp
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    simp only [Complex.normSq_apply] at hnorm
    linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have ha_le : |a| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  set θ : ℝ := Real.arccos a
  have hcos : Real.cos θ = a := Real.cos_arccos (abs_le.mp ha_le).1 (abs_le.mp ha_le).2
  have hsin_sq : Real.sin θ ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq θ
    rw [hcos] at hcs
    linarith
  by_cases hs : Real.sin θ = 0
  · have hbcd : b = 0 ∧ c = 0 ∧ d = 0 := by
      have : b ^ 2 + c ^ 2 + d ^ 2 = 0 := by rw [← hsin_sq, hs]; norm_num
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    refine ⟨eZ, 2 * θ, isUnitVec_eZ, ?_⟩
    rw [blochRot_apply, mul_div_cancel_left₀ θ two_ne_zero, hcos, hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eZ_zero, eZ_one, eZ_two, Fin.zero_eta, Fin.mk_one, hU00, hU01, hU10, hU11, hbcd.1,
        hbcd.2.1, hbcd.2.2]
  · set s : ℝ := Real.sin θ
    have hsne : s ≠ 0 := hs
    refine ⟨![c / s, d / s, b / s], 2 * θ, ?_, ?_⟩
    · rw [isUnitVec_iff_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp [hsne]
      linarith [hsin_sq]
    · rw [blochRot_apply, mul_div_cancel_left₀ θ two_ne_zero, hcos]
      have hsc : (c : ℂ) / (s : ℂ) * Complex.sin (θ : ℂ) = (c : ℂ) := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_div, ← Complex.ofReal_mul,
          div_mul_cancel₀ c hsne]
      have hsd : (d : ℂ) / (s : ℂ) * Complex.sin (θ : ℂ) = (d : ℂ) := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_div, ← Complex.ofReal_mul,
          div_mul_cancel₀ d hsne]
      have hsb : (b : ℂ) / (s : ℂ) * Complex.sin (θ : ℂ) = (b : ℂ) := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_div, ← Complex.ofReal_mul,
          div_mul_cancel₀ b hsne]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Fin.zero_eta, hU00, mul_assoc, hsb]
      · simp [Fin.zero_eta, Fin.mk_one, hU01, sub_mul, neg_mul, mul_assoc, hsd, hsc]
      · simp [Fin.zero_eta, Fin.mk_one, hU10, sub_mul, mul_assoc, hsd, hsc]
      · simp [Fin.mk_one, hU11, mul_assoc, hsb]

/-- Every `U ∈ U(2)` equals `e^{iγ} R_v(λ)` for some phase `γ`, unit vector `v`, and angle `λ`
(`main.tex:221`). -/
theorem exists_phase_blochRot_of_mem_U2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (γ lam : ℝ) (v : Fin 3 → ℝ), IsUnitVec v ∧
      U = Complex.exp (Complex.I * (γ : ℂ)) • blochRot v lam := by
  have hdet_norm : ‖U.det‖ = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hd := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one, star_eq_conjTranspose, Matrix.det_conjTranspose] at hd
    rw [Complex.star_def, Complex.mul_conj'] at hd
    have hsq : ‖U.det‖ ^ 2 = 1 := by
      exact Complex.ofReal_injective (by simpa using hd)
    nlinarith [norm_nonneg U.det]
  set γ : ℝ := Complex.arg U.det / 2
  have hdet_eq : U.det = Complex.exp (Complex.I * (2 * γ : ℝ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I U.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at h
    rw [← h]
    congr 1
    push_cast [γ]
    ring
  set W : Matrix (Fin 2) (Fin 2) ℂ := Complex.exp (Complex.I * (-γ : ℝ)) • U
  have hW_mem : W ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨exp_I_smul_mem_unitaryGroup (-γ) hU, ?_⟩
    change W.det = 1
    rw [Matrix.det_smul, Fintype.card_fin, hdet_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : (2 : ℕ) * (Complex.I * ((-γ : ℝ) : ℂ)) + Complex.I * ((2 * γ : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  obtain ⟨v, lam, hv, hW⟩ := exists_blochRot_of_mem_SU2 hW_mem
  refine ⟨γ, lam, v, hv, ?_⟩
  rw [← hW, smul_smul, ← Complex.exp_add]
  have h0 : Complex.I * (γ : ℂ) + Complex.I * ((-γ : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_smul]

/-- Every `U ∈ SU(2)` can be written as `Π(v₂) Π(v₁)` with `v₁` in the `xy`-plane
(`main.tex:356-357`). -/
theorem exists_two_piRot_of_mem_SU2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (v₁ v₂ : Fin 3 → ℝ), IsUnitVec v₁ ∧ IsUnitVec v₂ ∧ InXYPlane v₁ ∧
      U = piRot v₂ * piRot v₁ := by
  obtain ⟨v, lam, hv, rfl⟩ := exists_blochRot_of_mem_SU2 hU
  obtain ⟨v₁, hv₁, hxy, hperp⟩ := exists_unit_perp_xy v
  exact ⟨v₁, Matrix.rodrigues v (lam / 2) *ᵥ v₁, hv₁,
    rodrigues_mulVec_isUnitVec hv hv₁ (lam / 2), hxy, lem_2_rpi hv hv₁ hperp lam⟩

/-- Every `U ∈ U(2)` can be implemented up to global phase as `Π(v₂) Π(v₁)` with `v₁` in the
`xy`-plane (`main.tex:356-357`). -/
theorem exists_two_piRot_of_mem_U2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (γ : ℝ) (v₁ v₂ : Fin 3 → ℝ), IsUnitVec v₁ ∧ IsUnitVec v₂ ∧ InXYPlane v₁ ∧
      U = Complex.exp (Complex.I * (γ : ℂ)) • (piRot v₂ * piRot v₁) := by
  obtain ⟨γ, lam, v, hv, rfl⟩ := exists_phase_blochRot_of_mem_U2 hU
  obtain ⟨v₁, hv₁, hxy, hperp⟩ := exists_unit_perp_xy v
  exact ⟨γ, v₁, Matrix.rodrigues v (lam / 2) *ᵥ v₁, hv₁,
    rodrigues_mulVec_isUnitVec hv hv₁ (lam / 2), hxy,
    by rw [lem_2_rpi hv hv₁ hperp lam]⟩

/-- Every unit vector `v` equals `±v̂(θ, φ)` for some spherical angles `θ, φ ∈ [0, π)`
(`main.tex:357`). -/
theorem exists_hemisphere_sphVec {v : Fin 3 → ℝ} (hv : IsUnitVec v) :
    ∃ (s : ℝ) (θ φ : ℝ), (s = 1 ∨ s = -1) ∧
      θ ∈ Set.Ico 0 Real.pi ∧ φ ∈ Set.Ico 0 Real.pi ∧ v = s • sphVec θ φ := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := isUnitVec_iff_sq.mp hv
  have aux (w : Fin 3 → ℝ) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1)
      (hpos : 0 < w 1 ∨ (w 1 = 0 ∧ 0 < w 0) ∨ (w 1 = 0 ∧ w 0 = 0 ∧ w 2 = 1)) :
      ∃ θ φ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ φ ∈ Set.Ico 0 Real.pi ∧ w = sphVec θ φ := by
    have hw2_le : |w 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    rcases hpos with hy | ⟨hy, hx⟩ | ⟨hy, hx, hz⟩
    · set θ := Real.arccos (w 2)
      have hθ_pos : 0 < θ := by
        rw [Real.arccos_pos]
        nlinarith [sq_nonneg (w 0)]
      have hθ_lt : θ < Real.pi := by
        rw [Real.arccos_lt_pi]
        nlinarith [sq_nonneg (w 0)]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hcos : Real.cos θ = w 2 := Real.cos_arccos (abs_le.mp hw2_le).1 (abs_le.mp hw2_le).2
      have hsin_sq : Real.sin θ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ; rw [hcos] at this; linarith
      have hx_le : |w 0 / Real.sin θ| ≤ 1 := by
        rw [abs_div, abs_of_pos hsin_pos, div_le_one hsin_pos, abs_le]
        constructor <;> nlinarith
      set φ := Real.arccos (w 0 / Real.sin θ)
      have hφ_pos : 0 < φ := by
        rw [Real.arccos_pos, div_lt_one hsin_pos]
        nlinarith
      have hφ_lt : φ < Real.pi := by
        rw [Real.arccos_lt_pi, lt_div_iff₀ hsin_pos]
        nlinarith
      have hcφ : Real.cos φ = w 0 / Real.sin θ :=
        Real.cos_arccos (abs_le.mp hx_le).1 (abs_le.mp hx_le).2
      have hsφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
      have hsφ_sq : (Real.sin θ * Real.sin φ) ^ 2 = w 1 ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq φ
        rw [hcφ] at h1
        have hne : Real.sin θ ≠ 0 := hsin_pos.ne'
        have h2 : Real.sin θ ^ 2 * Real.sin φ ^ 2 = Real.sin θ ^ 2 - w 0 ^ 2 := by
          field_simp [hne] at h1 ⊢; linarith
        linarith
      have hsφ_eq : Real.sin θ * Real.sin φ = w 1 := by
        nlinarith [mul_pos hsin_pos hsφ_pos]
      refine ⟨θ, φ, ⟨hθ_pos.le, hθ_lt⟩, ⟨hφ_pos.le, hφ_lt⟩, ?_⟩
      ext i
      fin_cases i
      · simp [sphVec_zero_coord, hcφ, mul_div_cancel₀ _ hsin_pos.ne']
      · simp [sphVec_one_coord, hsφ_eq]
      · simp [sphVec_two_coord, hcos]
    · set θ := Real.arccos (w 2)
      have hθ_pos : 0 < θ := by rw [Real.arccos_pos]; nlinarith
      have hθ_lt : θ < Real.pi := by rw [Real.arccos_lt_pi]; nlinarith
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hcos : Real.cos θ = w 2 := Real.cos_arccos (abs_le.mp hw2_le).1 (abs_le.mp hw2_le).2
      have hsin_eq : Real.sin θ = w 0 := by
        have := Real.sin_sq_add_cos_sq θ; rw [hcos] at this; nlinarith
      refine ⟨θ, 0, ⟨hθ_pos.le, hθ_lt⟩, ⟨le_rfl, Real.pi_pos⟩, ?_⟩
      ext i; fin_cases i <;>
        simp [sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord, hsin_eq, hy, hcos]
    · refine ⟨0, 0, ⟨le_rfl, Real.pi_pos⟩, ⟨le_rfl, Real.pi_pos⟩, ?_⟩
      ext i; fin_cases i <;>
        simp [sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord, hx, hy, hz]
  rcases lt_trichotomy (v 1) 0 with hy_neg | hy_zero | hy_pos
  · obtain ⟨θ, φ, hθ, hφ, h⟩ := aux (-v) (by simp; linarith) (Or.inl (by simp; linarith))
    refine ⟨-1, θ, φ, Or.inr rfl, hθ, hφ, ?_⟩
    rw [← h]; simp
  · rcases lt_trichotomy (v 0) 0 with hx_neg | hx_zero | hx_pos
    · obtain ⟨θ, φ, hθ, hφ, h⟩ :=
        aux (-v) (by simp; linarith) (Or.inr (Or.inl ⟨by simp [hy_zero], by simp; linarith⟩))
      refine ⟨-1, θ, φ, Or.inr rfl, hθ, hφ, ?_⟩
      rw [← h]; simp
    · have hz : v 2 = 1 ∨ v 2 = -1 := by
        have : v 2 ^ 2 = 1 := by rw [hx_zero, hy_zero] at hsq; linarith
        exact sq_eq_one_iff.mp this
      rcases hz with hz1 | hzm1
      · obtain ⟨θ, φ, hθ, hφ, h⟩ := aux v hsq (Or.inr (Or.inr ⟨hy_zero, hx_zero, hz1⟩))
        exact ⟨1, θ, φ, Or.inl rfl, hθ, hφ, by simpa using h⟩
      · obtain ⟨θ, φ, hθ, hφ, h⟩ :=
          aux (-v) (by simp; linarith)
            (Or.inr (Or.inr ⟨by simp [hy_zero], by simp [hx_zero], by simp [hzm1]⟩))
        refine ⟨-1, θ, φ, Or.inr rfl, hθ, hφ, ?_⟩
        rw [← h]; simp
    · obtain ⟨θ, φ, hθ, hφ, h⟩ := aux v hsq (Or.inr (Or.inl ⟨hy_zero, hx_pos⟩))
      exact ⟨1, θ, φ, Or.inl rfl, hθ, hφ, by simpa using h⟩
  · obtain ⟨θ, φ, hθ, hφ, h⟩ := aux v hsq (Or.inl hy_pos)
    exact ⟨1, θ, φ, Or.inl rfl, hθ, hφ, by simpa using h⟩

/-- Every `U ∈ U(2)` can be implemented up to global phase as `Π(θ₂, φ₂) Π(θ₁, φ₁)` with
`θ₁, φ₁, θ₂, φ₂ ∈ [0, π)` (`main.tex:357, 653`). -/
theorem exists_two_piRotSph_hemisphere_of_mem_U2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (γ θ₁ φ₁ θ₂ φ₂ : ℝ),
      θ₁ ∈ Set.Ico 0 Real.pi ∧ φ₁ ∈ Set.Ico 0 Real.pi ∧
      θ₂ ∈ Set.Ico 0 Real.pi ∧ φ₂ ∈ Set.Ico 0 Real.pi ∧
      U = Complex.exp (Complex.I * (γ : ℂ)) • (piRotSph θ₂ φ₂ * piRotSph θ₁ φ₁) := by
  obtain ⟨γ, v₁, v₂, hv₁, hv₂, _, rfl⟩ := exists_two_piRot_of_mem_U2 hU
  obtain ⟨s₁, θ₁, φ₁, hs₁, hθ₁, hφ₁, rfl⟩ := exists_hemisphere_sphVec hv₁
  obtain ⟨s₂, θ₂, φ₂, hs₂, hθ₂, hφ₂, rfl⟩ := exists_hemisphere_sphVec hv₂
  have hpi (s θ φ : ℝ) : piRot (s • sphVec θ φ) = (s : ℂ) • piRotSph θ φ := by
    ext i j
    simp [piRotSph_eq_piRot, map_smul, Complex.real_smul]
  rw [hpi, hpi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc]
  have hs12 : s₂ * s₁ = 1 ∨ s₂ * s₁ = -1 := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
  rcases hs12 with h1 | hm1
  · refine ⟨γ, θ₁, φ₁, θ₂, φ₂, hθ₁, hφ₁, hθ₂, hφ₂, ?_⟩
    have hC : (s₂ : ℂ) * (s₁ : ℂ) = 1 := by exact_mod_cast h1
    rw [hC, mul_one]
  · refine ⟨γ + Real.pi, θ₁, φ₁, θ₂, φ₂, hθ₁, hφ₁, hθ₂, hφ₂, ?_⟩
    have hC : (s₂ : ℂ) * (s₁ : ℂ) = -1 := by exact_mod_cast hm1
    rw [hC, mul_neg_one, Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I, mul_neg_one]

/-- Exact `R_z(λ)` decomposition via `Π(π/2, λ/2) X` (`main.tex:358`). -/
theorem rotZ_eq_piRotSph_mul_X (lam : ℝ) :
    rotZMat lam = piRotSph (Real.pi / 2) (lam / 2) * pauliXMat := by
  have h := lem_2_rpi isUnitVec_eZ isUnitVec_eX
    (by simp [eX_zero, eX_one, eX_two, eZ_zero, eZ_one, eZ_two, dotProduct, Fin.sum_univ_three]) lam
  have hrot : Matrix.rodrigues eZ (lam / 2) *ᵥ eX = sphVec (Real.pi / 2) (lam / 2) := by
    rw [Matrix.rodrigues_mulVec_of_unit isUnitVec_eZ]
    ext i; fin_cases i <;>
      (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        show (⟨2, by omega⟩ : Fin 3) = 2 from rfl];
       simp [eZ_zero, eZ_one, eZ_two, eX_zero, eX_one, eX_two, sphVec_zero_coord, sphVec_one_coord,
        sphVec_two_coord, dotProduct, crossProduct, Fin.sum_univ_three])
  simpa [rotZMat_eq_blochRot, pauliXMat_eq_piRot_eX, piRotSph_eq_piRot, hrot] using h

/-- Exact `R_z(λ)` decomposition via `X Π(π/2, -λ/2)` (`main.tex:358`). -/
theorem rotZ_eq_X_mul_piRotSph (lam : ℝ) :
    rotZMat lam = pauliXMat * piRotSph (Real.pi / 2) (-(lam / 2)) := by
  have h := lem_2_rpi isUnitVec_eZ (isUnitVec_sphVec (Real.pi / 2) (-(lam / 2)))
    (by simp [sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord, eZ_zero, eZ_one, eZ_two,
      dotProduct, Fin.sum_univ_three]) lam
  have hrot : Matrix.rodrigues eZ (lam / 2) *ᵥ sphVec (Real.pi / 2) (-(lam / 2)) = eX := by
    rw [Matrix.rodrigues_mulVec_of_unit isUnitVec_eZ]
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta]
      simp [sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord, eZ_zero, eZ_one, eZ_two,
        eX_zero, dotProduct, crossProduct, Fin.sum_univ_three]
      linarith [Real.cos_sq_add_sin_sq (lam / 2)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
      simp [sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord, eZ_zero, eZ_one, eZ_two,
        eX_one, dotProduct, crossProduct, Fin.sum_univ_three]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
      simp [sphVec_zero_coord, sphVec_one_coord, sphVec_two_coord, eZ_zero, eZ_one, eZ_two,
        eX_two, dotProduct, crossProduct, Fin.sum_univ_three]
  simpa [rotZMat_eq_blochRot, pauliXMat_eq_piRot_eX, piRotSph_eq_piRot, hrot] using h

/-- Any `R_z(λ)` can be implemented up to sign `±1` using two `π`-rotations from
`{Π(π/2, φ) | φ ∈ [0, π/2]}` (with one equal to `X = Π(π/2, 0)`) (`main.tex:358, 653`). -/
theorem exists_rotZ_decomp_half_pi (lam : ℝ) :
    ∃ (s : ℝ) (φ₁ φ₂ : ℝ), (s = 1 ∨ s = -1) ∧
      φ₁ ∈ Set.Icc 0 (Real.pi / 2) ∧ φ₂ ∈ Set.Icc 0 (Real.pi / 2) ∧
      rotZMat lam = (s : ℂ) • (piRotSph (Real.pi / 2) φ₂ * piRotSph (Real.pi / 2) φ₁) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set k : ℤ := ⌊(lam + Real.pi) / (2 * Real.pi)⌋
  set μ : ℝ := lam - (k : ℝ) * (2 * Real.pi)
  have hμ_ge : -Real.pi ≤ μ := by
    have hk : ((k : ℝ)) ≤ (lam + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have h2 : (k : ℝ) * (2 * Real.pi) ≤ lam + Real.pi := (le_div_iff₀ (by positivity)).mp hk
    linarith
  have hμ_lt : μ < Real.pi := by
    have hk : (lam + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : lam + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hk
    linarith
  have hshift : rotZMat lam = ((-1 : ℝ) ^ k.natAbs : ℝ) • rotZMat μ := by
    have hlam : lam = μ + (k : ℝ) * (2 * Real.pi) := by ring
    rw [hlam, rotZMat_eq_blochRot, ← blochRot_add isUnitVec_eZ]
    have hpow : blochRot eZ ((k : ℝ) * (2 * Real.pi)) =
        (((-1 : ℝ) ^ k.natAbs : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hcos : Real.cos (((k : ℝ) * (2 * Real.pi)) / 2) = (-1 : ℝ) ^ k.natAbs := by
        rw [show (k : ℝ) * (2 * Real.pi) / 2 = (k : ℝ) * Real.pi by ring]
        rcases Int.natAbs_eq k with hk | hk
        · have h1 : (k : ℝ) = (k.natAbs : ℝ) := by
            calc (k : ℝ) = ((k.natAbs : ℤ) : ℝ) := congrArg Int.cast hk
              _ = (k.natAbs : ℝ) := Int.cast_natCast k.natAbs
          rw [h1]; exact Real.cos_nat_mul_pi k.natAbs
        · have h1 : (k : ℝ) = -(k.natAbs : ℝ) := by
            calc (k : ℝ) = ((-(k.natAbs : ℤ) : ℤ) : ℝ) := congrArg Int.cast hk
              _ = -(k.natAbs : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
          rw [h1, neg_mul, Real.cos_neg]; exact Real.cos_nat_mul_pi k.natAbs
      have hsin : Real.sin (((k : ℝ) * (2 * Real.pi)) / 2) = 0 := by
        rw [show (k : ℝ) * (2 * Real.pi) / 2 = (k : ℝ) * Real.pi by ring]
        exact Real.sin_int_mul_pi k
      simp [blochRot_eq_sub, hcos, hsin]
    rw [hpow, Matrix.mul_smul, mul_one]
    rfl
  have hs_pm : (-1 : ℝ) ^ k.natAbs = 1 ∨ (-1 : ℝ) ^ k.natAbs = -1 := by
    rcases Nat.even_or_odd k.natAbs with he | ho
    · left; exact he.neg_one_pow
    · right; exact ho.neg_one_pow
  have hX : pauliXMat = piRotSph (Real.pi / 2) 0 := by
    rw [pauliXMat_eq_piRot_eX, piRotSph_eq_piRot, sphVec_pi_div_two_zero]
  by_cases hμ0 : 0 ≤ μ
  · refine ⟨(-1 : ℝ) ^ k.natAbs, 0, μ / 2, hs_pm,
      ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hshift, rotZ_eq_piRotSph_mul_X, hX]; rfl
  · refine ⟨(-1 : ℝ) ^ k.natAbs, -(μ / 2), 0, hs_pm,
      ⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [hshift, rotZ_eq_X_mul_piRotSph, hX]; rfl

/-- `ZYZ` Euler decomposition of any `U ∈ SU(2)`: `U = R_z(α) R_y(β) R_z(γ)`
(`main.tex:221, 982`). -/
theorem exists_zyz_of_mem_SU2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β γ : ℝ, U = rotZMat α * rotYMat β * rotZMat γ := by
  have hdet : U.det = 1 := hU.2
  have hunit : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hstar_eq : star U = U.adjugate := by
    have hmul := Matrix.mul_adjugate U
    rw [hdet, one_smul] at hmul
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
    calc star U = star U * 1 := (mul_one _).symm
      _ = star U * (U * U.adjugate) := by rw [hmul]
      _ = (star U * U) * U.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = U.adjugate := by rw [h1, one_mul]
  have h11 : U 1 1 = star (U 0 0) := by
    have h := congrFun (congrFun hstar_eq 0) 0
    simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero] at h
    exact h.symm
  have h01 : U 0 1 = -star (U 1 0) := by
    have h := congrFun (congrFun hstar_eq 0) 1
    simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    have h' := congrArg Neg.neg h
    simpa using h'.symm
  have hnorm : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
    have h := congrFun (congrFun hunit 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h
    simp only [Matrix.star_apply, h01, star_neg, mul_neg, neg_mul, neg_neg,
      Complex.star_def, Complex.mul_conj', Complex.norm_conj] at h
    have h' : ((‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_pow] using h
    exact Complex.ofReal_injective h'
  have h00_le : ‖U 0 0‖ ≤ 1 := by nlinarith [norm_nonneg (U 0 0), norm_nonneg (U 1 0)]
  set β : ℝ := 2 * Real.arccos ‖U 0 0‖
  have hcos : Real.cos (β / 2) = ‖U 0 0‖ := by
    rw [show β / 2 = Real.arccos ‖U 0 0‖ by ring]
    exact Real.cos_arccos (by linarith [norm_nonneg (U 0 0)]) h00_le
  have hsin_nn : 0 ≤ Real.sin (β / 2) := by
    rw [show β / 2 = Real.arccos ‖U 0 0‖ by ring]
    exact Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsin : Real.sin (β / 2) = ‖U 1 0‖ := by
    have hsq := Real.sin_sq_add_cos_sq (β / 2)
    rw [hcos] at hsq
    nlinarith [norm_nonneg (U 1 0)]
  set δ₁ : ℝ := Complex.arg (U 0 0)
  set δ₂ : ℝ := Complex.arg (U 1 0)
  set α : ℝ := δ₂ - δ₁
  set γ : ℝ := -(δ₁ + δ₂)
  refine ⟨α, β, γ, ?_⟩
  have hz (t : ℝ) : rotZMat t =
      Matrix.diagonal ![Complex.exp (-(Complex.I * (t / 2 : ℝ))),
        Complex.exp (Complex.I * (t / 2 : ℝ))] := by
    rw [rotZMat_eq_blochRot, blochRot_apply]
    simp only [eZ_zero, eZ_one, eZ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · simp only [Matrix.cons_val_zero, Matrix.diagonal_apply_eq]
      rw [show -(Complex.I * ((t / 2 : ℝ) : ℂ)) = (-((t / 2 : ℝ) : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    · simp
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq]
      rw [show Complex.I * ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hy : rotYMat β =
      !![(Real.cos (β / 2) : ℂ), -(Real.sin (β / 2) : ℂ);
        (Real.sin (β / 2) : ℂ), (Real.cos (β / 2) : ℂ)] := by
    rw [rotYMat_eq_blochRot, blochRot_apply]
    simp only [eY_zero, eY_one, eY_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hu00 : U 0 0 = (Real.cos (β / 2) : ℂ) * Complex.exp ((δ₁ : ℂ) * Complex.I) := by
    rw [hcos]; exact (Complex.norm_mul_exp_arg_mul_I (U 0 0)).symm
  have hu10 : U 1 0 = (Real.sin (β / 2) : ℂ) * Complex.exp ((δ₂ : ℂ) * Complex.I) := by
    rw [hsin]; exact (Complex.norm_mul_exp_arg_mul_I (U 1 0)).symm
  rw [hz α, hz γ, hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      zero_ne_one, one_ne_zero, zero_mul, mul_zero, add_zero]
    have he : Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((γ / 2 : ℝ) : ℂ))) = Complex.exp ((δ₁ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast [α, γ]; ring
    rw [hu00, ← he]; ring
  · rw [h01, hu10]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      zero_ne_one, zero_mul, mul_zero, add_zero, zero_add,
      Complex.star_def, star_mul', ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have he : Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) = Complex.exp ((δ₂ : ℂ) * -Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast [α, γ]; ring
    calc -((Real.sin (β / 2) : ℂ) * Complex.exp ((δ₂ : ℂ) * -Complex.I))
        = -((Real.sin (β / 2) : ℂ) * (Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)))) := by rw [he]
      _ = _ := by ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      one_ne_zero, zero_mul, mul_zero, zero_add]
    have he : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((γ / 2 : ℝ) : ℂ))) = Complex.exp ((δ₂ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast [α, γ]; ring
    rw [hu10, ← he]; ring
  · rw [h11, hu00]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      zero_ne_one, one_ne_zero, zero_mul, mul_zero, zero_add,
      Complex.star_def, star_mul', ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have he : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ)) = Complex.exp ((δ₁ : ℂ) * -Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast [α, γ]; ring
    calc (Real.cos (β / 2) : ℂ) * Complex.exp ((δ₁ : ℂ) * -Complex.I)
        = (Real.cos (β / 2) : ℂ) * (Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((γ / 2 : ℝ) : ℂ))) := by rw [he]
      _ = _ := by ring

/-- `ZYZ` Euler decomposition of any `U ∈ U(2)` up to global phase. -/
theorem exists_zyz_of_mem_U2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ δ α β γ : ℝ, U = Complex.exp (Complex.I * (δ : ℂ)) • (rotZMat α * rotYMat β * rotZMat γ) := by
  obtain ⟨δ, lam, v, hv, rfl⟩ := exists_phase_blochRot_of_mem_U2 hU
  obtain ⟨α, β, γ, h⟩ := exists_zyz_of_mem_SU2 (blochRot_mem_specialUnitaryGroup hv lam)
  exact ⟨δ, α, β, γ, by rw [h]⟩

/-! ### Section 2.2: Midpoint axes, axis transformations, and one-CNOT characterization -/

/-- For any two unit vectors `v₁, v₂`, the midpoint set `M(v₁, v₂)` is nonempty (`main.tex:374`). -/
theorem midpointAxes_nonempty {v₁ v₂ : Fin 3 → ℝ} (hv₁ : IsUnitVec v₁) (hv₂ : IsUnitVec v₂) :
    (midpointAxes v₁ v₂).Nonempty := by
  by_cases hneg : v₁ + v₂ = 0
  · have hv2 : v₂ = -v₁ := eq_neg_of_add_eq_zero_right hneg
    obtain ⟨vM, hvM, _, hperp⟩ := exists_unit_perp_xy v₁
    refine ⟨vM, hvM, ?_⟩
    rw [rodrigues_pi_mulVec hvM, hperp, mul_zero, zero_smul, zero_sub, hv2]
  · set s := v₁ + v₂
    have hs2 : 0 < s ⬝ᵥ s := by
      have hne : ∃ i, s i ≠ 0 := by
        by_contra hall; push Not at hall; exact hneg (funext hall)
      rcases hne with ⟨i, hi⟩
      have hnonneg : ∀ j : Fin 3, 0 ≤ s j * s j := fun j => mul_self_nonneg (s j)
      have hpos : 0 < s i * s i := mul_self_pos.mpr hi
      have : s ⬝ᵥ s = ∑ j : Fin 3, s j * s j := rfl
      rw [this]
      exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ i, hpos⟩
    set r := Real.sqrt (s ⬝ᵥ s)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hs2
    have hrsq : r ^ 2 = s ⬝ᵥ s := Real.sq_sqrt hs2.le
    have hv1dot : v₁ ⬝ᵥ v₁ = 1 := hv₁
    have hv2dot : v₂ ⬝ᵥ v₂ = 1 := hv₂
    have hsdot : s ⬝ᵥ s = 2 * (1 + v₁ ⬝ᵥ v₂) := by
      simp only [s, add_dotProduct, dotProduct_add, hv1dot, hv2dot, dotProduct_comm v₂ v₁]; ring
    have hs1 : s ⬝ᵥ v₁ = 1 + v₁ ⬝ᵥ v₂ := by
      simp only [s, add_dotProduct, hv1dot, dotProduct_comm v₂ v₁]
    set vM := r⁻¹ • s
    have hvM : IsUnitVec vM := by
      have hdot : vM ⬝ᵥ vM = 1 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrsq]
        field_simp [hrpos.ne']
      exact hdot
    refine ⟨vM, hvM, ?_⟩
    rw [rodrigues_pi_mulVec hvM]
    have hcoeff : 2 * (vM ⬝ᵥ v₁) * r⁻¹ = 1 := by
      rw [smul_dotProduct, smul_eq_mul, hs1]
      have h1 : 1 + v₁ ⬝ᵥ v₂ = r ^ 2 / 2 := by linarith
      rw [h1]
      field_simp [hrpos.ne']
    rw [smul_smul, hcoeff, one_smul]
    ext i; simp [s]

/-- Master Bloch-sphere conjugation identity:
`R_σ(φ) Π(w) R_σ(-φ) = Π(R̂_σ(φ) w)` for any unit axis `σ`, angle `φ`, and vector `w`. -/
theorem blochRot_conj_piRot {σ : Fin 3 → ℝ} (hσ : IsUnitVec σ) (φ : ℝ) (w : Fin 3 → ℝ) :
    blochRot σ φ * piRot w * blochRot σ (-φ) = piRot (Matrix.rodrigues σ φ *ᵥ w) := by
  have hsub := TauCeti.pauli_mul_sub_mul_pauli w σ
  have hcross : w ⨯₃ σ = -(σ ⨯₃ w) := by
    rw [← cross_anticomm w σ, neg_neg]
  have htriple : piRot σ * piRot w * piRot σ =
      piRot ((2 * (σ ⬝ᵥ w)) • σ - w) := by
    rw [TauCeti.pauli_mul_pauli, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
      TauCeti.pauli_mul_pauli, smul_add, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hdot : (σ ⨯₃ w) ⬝ᵥ σ = 0 := by
      rw [dotProduct_comm]; exact dot_self_cross σ w
    have hbac : (σ ⨯₃ w) ⨯₃ σ = (σ ⬝ᵥ σ) • w - (σ ⬝ᵥ w) • σ := by
      ext i
      fin_cases i <;> simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring
    rw [hdot, Complex.ofReal_zero, mul_zero, zero_smul, zero_add, hbac, hσ, one_smul]
    change _ = TauCeti.pauli _
    rw [map_sub, map_smul, map_sub, map_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hcomm : piRot w * piRot σ - piRot σ * piRot w =
      (-2 * Complex.I) • piRot (σ ⨯₃ w) := by
    rw [hsub, hcross, map_neg, smul_neg, ← neg_smul]
    congr 1; ring
  have hcos : Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 = Real.cos φ := by
    have := Real.cos_two_mul (φ / 2)
    have hsq := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at this; linarith
  have hsin : 2 * Real.sin (φ / 2) * Real.cos (φ / 2) = Real.sin φ := by
    have := Real.sin_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at this; linarith
  have hsin2 : 2 * Real.sin (φ / 2) ^ 2 = 1 - Real.cos φ := by
    have hsq := Real.sin_sq_add_cos_sq (φ / 2); linarith
  rw [Matrix.rodrigues_mulVec_of_unit hσ]
  change _ = TauCeti.pauli _
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  simp only [blochRot_eq_sub, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg,
    neg_smul, sub_neg_eq_add]
  have hexp :
      ((Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I * (Real.sin (φ / 2) : ℂ)) • piRot σ) * piRot w *
        ((Real.cos (φ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * (Real.sin (φ / 2) : ℂ)) • piRot σ) =
      ((Real.cos (φ / 2) : ℂ) ^ 2) • piRot w +
        (Complex.I * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ)) •
          (piRot w * piRot σ - piRot σ * piRot w) +
        ((Real.sin (φ / 2) : ℂ) ^ 2) • (piRot σ * piRot w * piRot σ) := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_sub,
      smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]
  rw [hexp, hcomm, htriple]
  change _ + _ + ((Real.sin (φ / 2) : ℂ) ^ 2) • TauCeti.pauli _ = _
  rw [map_sub, map_smul]
  have hcosC : ((Real.cos φ : ℝ) : ℂ) =
      (Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2 := by exact_mod_cast hcos.symm
  have hsinC : ((Real.sin φ : ℝ) : ℂ) =
      2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) := by exact_mod_cast hsin.symm
  have hsin2C : ((1 - Real.cos φ : ℝ) : ℂ) = 2 * (Real.sin (φ / 2) : ℂ) ^ 2 := by
    exact_mod_cast hsin2.symm
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_mul, hcosC, hsinC, hsin2C]
  ring_nf; simp [Complex.I_sq]; ring

/-- **Lemma 2 (`lem:sq_trans`, `main.tex:376-384`)**:
`Π(v) = Π(vM) Π(v') Π(vM)` for any vectors `v, v'` and `vM ∈ M(v, v')` (generalizing unit
vectors `v, v'`). -/
theorem lem_sq_trans {v v' vM : Fin 3 → ℝ} (hM : vM ∈ midpointAxes v v') :
    piRot v = piRot vM * piRot v' * piRot vM := by
  have hsym := (mem_midpointAxes_symm hM).2
  have hconj := blochRot_conj_piRot hM.1 Real.pi v'
  rw [hsym] at hconj
  have hpi : blochRot vM Real.pi = (-Complex.I) • piRot vM := by
    simp [blochRot_eq_sub, neg_smul]
  have hmpi : blochRot vM (-Real.pi) = Complex.I • piRot vM := by
    simp [blochRot_eq_sub, neg_div]
  rw [hpi, hmpi, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hconj
  simpa using hconj.symm

/-- **Lemma 3 (`lem:1q_transform`, `main.tex:397-406`)**:
`R_v(λ) = Π(vM) R_{v'}(λ) Π(vM)` for any angle `λ`, vectors `v, v'`, and `vM ∈ M(v, v')`. -/
theorem lem_1q_transform (lam : ℝ) {v v' vM : Fin 3 → ℝ} (hM : vM ∈ midpointAxes v v') :
    blochRot v lam = piRot vM * blochRot v' lam * piRot vM := by
  simp only [blochRot_eq_sub, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    piRot_mul_self hM.1, ← lem_sq_trans hM]

/-- **Lemma 4 (`lem:MC_transform`, `main.tex:441-450`)**:
`[e^{iψ} R_v(λ)]^C_t = [Π(vM)]_t [e^{iψ} R_{v'}(λ)]^C_t [Π(vM)]_t` for any angles `λ, ψ`,
unit vectors `v, v'`, `vM ∈ M(v, v')`, control set `C`, and target `t ∉ C`. -/
theorem lem_MC_transform {n : ℕ} (C : Finset (Fin n)) (t : Fin n) (ht : t ∉ C)
    (lam ψ : ℝ) {v v' vM : Fin 3 → ℝ} (hv : IsUnitVec v) (hv' : IsUnitVec v')
    (hM : vM ∈ midpointAxes v v') :
    multiCtrl C t ht (phaseMulGate ψ (blochRotGate hv lam)) =
      place1 t (piRotGate hM.1) *
        multiCtrl C t ht (phaseMulGate ψ (blochRotGate hv' lam)) *
        place1 t (piRotGate hM.1) := by
  have hinv : (piRotGate hM.1)⁻¹ = piRotGate hM.1 := by
    rw [inv_eq_iff_mul_eq_one, piRotGate_mul_self]
  have hconj := place1_conj_multiCtrl C t ht (piRotGate hM.1)
    (phaseMulGate ψ (blochRotGate hv' lam))
  rw [hinv] at hconj
  rw [hconj]
  congr 1
  have hL : phaseMulGate ψ (blochRotGate hv lam) =
      gate1OfUnitary ⟨Complex.exp (Complex.I * (ψ : ℂ)) • blochRot v lam,
        exp_I_smul_mem_unitaryGroup ψ (blochRot_mem_unitaryGroup hv lam)⟩ :=
    Subtype.ext <| by
      ext y x; simp [phaseMulGate_val_apply, blochRotGate_val_apply, gate1OfUnitary_apply]
  have hR : phaseMulGate ψ (blochRotGate hv' lam) =
      gate1OfUnitary ⟨Complex.exp (Complex.I * (ψ : ℂ)) • blochRot v' lam,
        exp_I_smul_mem_unitaryGroup ψ (blochRot_mem_unitaryGroup hv' lam)⟩ :=
    Subtype.ext <| by
      ext y x; simp [phaseMulGate_val_apply, blochRotGate_val_apply, gate1OfUnitary_apply]
  rw [hL, hR, piRotGate_eq_gate1, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change Complex.exp (Complex.I * (ψ : ℂ)) • blochRot v lam =
    piRot vM * (Complex.exp (Complex.I * (ψ : ℂ)) • blochRot v' lam) * piRot vM
  rw [Matrix.mul_smul, Matrix.smul_mul, ← lem_1q_transform lam hM]

/-- **Circuit 1 (`qc:crpi`, `main.tex:460-483`)**:
`[e^{iψ} Π(v)]^c_t = [Π(vM)]_t [P(ψ)]_c [X]^c_t [Π(vM)]_t` for any `vM ∈ M(v, x̂)`. -/
theorem circuit_crpi {n : ℕ} (c t : Fin n) (h : c ≠ t) (ψ : ℝ)
    {v vM : Fin 3 → ℝ} (hv : IsUnitVec v) (hM : vM ∈ midpointAxes v eX) :
    ctrl1 c t h (phaseMulGate ψ (piRotGate hv)) =
      place1 t (piRotGate hM.1) * place1 c (phaseGateU ψ) *
        cnotAt c t h * place1 t (piRotGate hM.1) := by
  have hphase_cnot :
      place1 c (phaseGateU ψ) * cnotAt c t h =
        ctrl1 c t h (phaseMulGate ψ (piRotGate isUnitVec_eX)) := by
    rw [← ctrl1_not_eq_cnotAt, ← piRotGate_eX_eq_not]
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, ctrl1_eq_multiCtrl, ctrl1_eq_multiCtrl,
      multiCtrl_apply]
    simp_rw [place1_apply, multiCtrl_apply, Finset.mem_singleton, forall_eq]
    have hP (a b : Bool) :
        (phaseGateU ψ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => a) (fun _ => b) =
          if a = b then if a then Complex.exp (Complex.I * (ψ : ℂ)) else 1 else 0 := by
      rw [phaseGateU_val_apply]
      cases a <;> cases b <;>
        simp [fin1BoolEquivFin2_false, fin1BoolEquivFin2_true, phaseGate_apply]
    by_cases hoff : ∀ j, j ≠ t → y j = x j
    · simp only [eq_true hoff, ↓reduceIte]
      rw [Finset.sum_eq_single y]
      · have hPyy := hP (y c) (y c)
        simp only [eq_true hoff, ↓reduceIte, hPyy]
        have hyc : y c = x c := hoff c h
        rw [hyc]
        cases hxc : x c <;> simp [phaseMulGate_val_apply]
      · intro z _ hne
        by_cases h1 : ∀ j, j ≠ c → y j = z j
        · have hzc : y c ≠ z c := fun hc =>
            hne (funext fun j => if hj : j = c then (hj ▸ hc).symm else (h1 j hj).symm)
          simp only [eq_true h1, ↓reduceIte, hP, eq_false hzc, zero_mul]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · simp only [eq_false hoff, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ j, j ≠ c → y j = z j
      · by_cases h2 : ∀ j, j ≠ t → z j = x j
        · have hzc : y c ≠ z c := by
            intro hc; apply hoff; intro j hjt
            by_cases hjc : j = c
            · exact hjc ▸ hc.trans (h2 c h)
            · exact (h1 j hjc).trans (h2 j hjt)
          simp only [eq_true h1, ↓reduceIte, hP, eq_false hzc, zero_mul]
        · simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]
  have hinv : (piRotGate hM.1)⁻¹ = piRotGate hM.1 := by
    rw [inv_eq_iff_mul_eq_one, piRotGate_mul_self]
  have hconj := place1_conj_multiCtrl {c} t (by simp [h.symm]) (piRotGate hM.1)
    (phaseMulGate ψ (piRotGate isUnitVec_eX))
  rw [hinv] at hconj
  rw [mul_assoc (place1 t (piRotGate hM.1)), hphase_cnot, ctrl1_eq_multiCtrl, ctrl1_eq_multiCtrl,
    hconj]
  congr 1
  have hL : phaseMulGate ψ (piRotGate hv) =
      gate1OfUnitary ⟨Complex.exp (Complex.I * (ψ : ℂ)) • piRot v,
        exp_I_smul_mem_unitaryGroup ψ (piRot_mem_unitaryGroup hv)⟩ :=
    Subtype.ext <| by
      ext y x; simp [phaseMulGate_val_apply, piRotGate_val_apply, gate1OfUnitary_apply]
  have hR : phaseMulGate ψ (piRotGate isUnitVec_eX) =
      gate1OfUnitary ⟨Complex.exp (Complex.I * (ψ : ℂ)) • piRot eX,
        exp_I_smul_mem_unitaryGroup ψ (piRot_mem_unitaryGroup isUnitVec_eX)⟩ :=
    Subtype.ext <| by
      ext y x; simp [phaseMulGate_val_apply, piRotGate_val_apply, gate1OfUnitary_apply]
  rw [hL, hR, piRotGate_eq_gate1, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change Complex.exp (Complex.I * (ψ : ℂ)) • piRot v =
    piRot vM * (Complex.exp (Complex.I * (ψ : ℂ)) • piRot eX) * piRot vM
  rw [Matrix.mul_smul, Matrix.smul_mul, ← lem_sq_trans hM]


end Papers.arxiv_2402_12356
