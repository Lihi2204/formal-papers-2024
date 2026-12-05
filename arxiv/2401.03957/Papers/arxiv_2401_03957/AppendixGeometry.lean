module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import Papers.arxiv_2401_03957.AppendixWedge

/-!
# Appendix (A) & (C): Table 1, `m = 1, 2`, Special Lipschitz Domains, `\eqref{uuu}`, `\eqref{xyz}`

Formalizes Section 6 Appendix (A) (Table 1 `m = 1..6`, `m = 1, 2`), `m = 2` wedge (`main.tex:1693`,
Erratum 5 `1726`), and Appendix (C) (`sLd`, `\eqref{uuu}`, conditional `\eqref{xyz}`, L1635–1829).
Note (`main.tex:1794`): `\eqref{uuu}` holds unconditionally with `max(1, 1/τ^2)`.
-/

public section

namespace Papers.arxiv_2401_03957

open WeylChamber
open scoped RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Appendix (A): Table 1 (`m = 1..6`) and exact slopes -/

section TableOne

/-- Table 1 (`m = 1`): `h_1(x_1, x_2) = x_1`. -/
theorem dihedralHarmonicProfile_table_one (x : E₂) : dihedralHarmonicProfile 1 x = x 0 :=
  dihedralHarmonicProfile_one x

/-- Table 1 (`m = 2`): `h_2(x_1, x_2) = 2 x_1 x_2`. -/
theorem dihedralHarmonicProfile_table_two (x : E₂) : dihedralHarmonicProfile 2 x = 2 * x 0 * x 1 :=
  dihedralHarmonicProfile_two x

/-- Table 1 (`m = 3`): `h_3(x_1, x_2) = x_1 (x_1 - √3 x_2)(x_1 + √3 x_2)`. -/
theorem dihedralHarmonicProfile_table_three (x : E₂) :
    dihedralHarmonicProfile 3 x =
      x 0 * (x 0 - Real.sqrt 3 * x 1) * (x 0 + Real.sqrt 3 * x 1) := by
  rw [dihedralHarmonicProfile_def, ite_eq_right (by decide : ¬ Even 3)]
  have hre : (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 3).re = x 0 ^ 3 - 3 * x 0 * x 1 ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre]; linear_combination (x 0 * x 1 ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- Table 1 (`m = 4`): `h_4(x_1, x_2) = 4 x_1 x_2 (x_1 - x_2)(x_1 + x_2)`. -/
theorem dihedralHarmonicProfile_table_four (x : E₂) :
    dihedralHarmonicProfile 4 x = 4 * x 0 * x 1 * (x 0 - x 1) * (x 0 + x 1) := by
  rw [dihedralHarmonicProfile_def, ite_eq_left (by decide : Even 4)]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma five_sub_two_sqrt_five_nonneg : (0 : ℝ) ≤ 5 - 2 * Real.sqrt 5 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 5]

/-- Table 1 (`m = 5`): exact factored formula for `dihedralHarmonicProfile 5 x`. -/
theorem dihedralHarmonicProfile_table_five (x : E₂) :
    dihedralHarmonicProfile 5 x =
      x 0 * (x 0 - Real.sqrt (5 + 2 * Real.sqrt 5) * x 1) *
        (x 0 + Real.sqrt (5 + 2 * Real.sqrt 5) * x 1) *
        (x 0 - Real.sqrt (5 - 2 * Real.sqrt 5) * x 1) *
        (x 0 + Real.sqrt (5 - 2 * Real.sqrt 5) * x 1) := by
  rw [dihedralHarmonicProfile_def, ite_eq_right (by decide : ¬ Even 5)]
  have hre : (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 5).re =
      x 0 ^ 5 - 10 * x 0 ^ 3 * x 1 ^ 2 + 5 * x 0 * x 1 ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hre]; symm
  calc _ = x 0 ^ 5 - (Real.sqrt (5 + 2 * Real.sqrt 5) ^ 2 + Real.sqrt (5 - 2 * Real.sqrt 5) ^ 2) *
          x 0 ^ 3 * x 1 ^ 2 + Real.sqrt (5 + 2 * Real.sqrt 5) ^ 2 *
          Real.sqrt (5 - 2 * Real.sqrt 5) ^ 2 * x 0 * x 1 ^ 4 := by ring
    _ = x 0 ^ 5 - 10 * x 0 ^ 3 * x 1 ^ 2 + (25 - 4 * Real.sqrt 5 ^ 2) * x 0 * x 1 ^ 4 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt five_sub_two_sqrt_five_nonneg]; ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num)]; ring

/-- Table 1 (`m = 6`): exact factored formula for `dihedralHarmonicProfile 6 x`. -/
theorem dihedralHarmonicProfile_table_six (x : E₂) :
    dihedralHarmonicProfile 6 x =
      6 * x 0 * x 1 * (x 0 - Real.sqrt 3 * x 1) * (x 0 + Real.sqrt 3 * x 1) *
        (x 0 - (Real.sqrt 3)⁻¹ * x 1) * (x 0 + (Real.sqrt 3)⁻¹ * x 1) := by
  rw [dihedralHarmonicProfile_def, ite_eq_left (by decide : Even 6)]
  have him : (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 6).im =
      6 * x 0 ^ 5 * x 1 - 20 * x 0 ^ 3 * x 1 ^ 3 + 6 * x 0 * x 1 ^ 5 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [him]; symm; have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc _ = 6 * x 0 * x 1 * (x 0 ^ 2 - Real.sqrt 3 ^ 2 * x 1 ^ 2) *
          (x 0 ^ 2 - (Real.sqrt 3)⁻¹ ^ 2 * x 1 ^ 2) := by ring
    _ = _ := by rw [inv_pow, hs3]; ring

/-- Exact cotangent root slopes `u_{0,5} = √(5 + 2√5)` and `u_{1,5} = √(5 - 2√5)`. -/
theorem dihedralRootSlope_five_values :
    dihedralRootSlope 5 0 = Real.sqrt (5 + 2 * Real.sqrt 5) ∧
      dihedralRootSlope 5 1 = Real.sqrt (5 - 2 * Real.sqrt 5) := by
  set u0 := dihedralRootSlope 5 0; set u1 := dihedralRootSlope 5 1
  have hu1 : 0 < u1 := dihedralRootSlope_pos_of_odd (by decide : Odd 5) (by decide)
  have hu_lt : u1 < u0 :=
    strictAntiOn_dihedralRootSlope_odd (by decide : Odd 5) (by decide) (by decide) (by decide)
  set r0 := Real.sqrt (5 + 2 * Real.sqrt 5); set r1 := Real.sqrt (5 - 2 * Real.sqrt 5)
  have hprod : ∀ z : ℝ, z * ((z - u0) * (z + u0)) * ((z - u1) * (z + u1)) =
      z * (z - r0) * (z + r0) * (z - r1) * (z + r1) := fun z ↦ by
    have h1 := dihedralHarmonicProfile_odd_eq_prod (by decide : 1 ≤ 5) (by decide)
      (WithLp.toLp 2 ![z, 1])
    have h2 := dihedralHarmonicProfile_table_five (WithLp.toLp 2 ![z, 1])
    rw [Finset.prod_range_succ, Finset.prod_range_one] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1 h2; linarith
  have hr1 : 0 < r1 := Real.sqrt_pos.mpr
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5])
  have hr_lt : r1 < r0 := Real.sqrt_lt_sqrt five_sub_two_sqrt_five_nonneg
    (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)])
  have hroot : ∀ r > 0, r * ((r - u0) * (r + u0)) * ((r - u1) * (r + u1)) = 0 → u0 = r ∨ u1 = r :=
    fun r hr h ↦ by
      simp only [mul_eq_zero, sub_eq_zero] at h; rcases h with ((h | h | h) | h | h) <;>
        first | exact Or.inl h.symm | exact Or.inr h.symm | linarith [hr, hu1, hu_lt]
  rcases hroot r0 (hr1.trans hr_lt) (by rw [hprod r0]; simp) with h0 | h0 <;>
    rcases hroot r1 hr1 (by rw [hprod r1]; simp) with h1 | h1 <;>
    first | exact ⟨h0, h1⟩ | (exfalso; linarith)

/-- Exact cotangent root slopes `u_{1,6} = √3` and `u_{2,6} = (√3)⁻¹`. -/
theorem dihedralRootSlope_six_values :
    dihedralRootSlope 6 1 = Real.sqrt 3 ∧ dihedralRootSlope 6 2 = (Real.sqrt 3)⁻¹ :=
  ⟨by rw [dihedralRootSlope_even (by decide), show Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) =
      Real.pi / 6 by push_cast; ring, Real.tan_pi_div_six, one_div, inv_inv],
   by rw [dihedralRootSlope_even (by decide), show Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) =
      Real.pi / 3 by push_cast; ring, Real.tan_pi_div_three]⟩

end TableOne

/-! ### Appendix (A)–(B): Unconditional conjecture for `m = 1, 2` and wedge `m = 2` -/

section ConjectureOneAndTwo

/-- Unconditional dihedral heat-kernel conjecture for `m = 1` (`main.tex:1661`, Prop. 1.1 with
`d = 2, k = 1, η = 1`). -/
theorem dihedralChamberHeatKernelConjectureFor_one :
    DihedralChamberHeatKernelConjectureFor 1 := by
  intro _
  let swap : E₂ ≃ₗᵢ[ℝ] E₂ := planarReflection (Real.pi / 4)
  have hswap1 : ∀ x : E₂, swap x 1 = x 0 := fun x ↦ by
    simp [swap, planarReflection_apply_one, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]
  have hswapk : ∀ (x : E₂) {h : 1 < 2}, swap x ⟨1, h⟩ = x 0 := fun x _ ↦ hswap1 x
  have hk_swap : ∀ (t : ℝ) (x y : E₂),
      TauCeti.heatKernel t (swap x - swap y) = TauCeti.heatKernel t (x - y) := fun t x y ↦ by
    rw [← map_sub swap, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, swap.norm_map]
  have hmem : ∀ x : E₂, x ∈ dihedralChamber 1 ↔ swap x ∈ orthogonalChamber 2 1 := fun x ↦ by
    rw [mem_dihedralChamber_one_iff, mem_orthogonalChamber_iff]
    exact ⟨fun hx j _ ↦ by have : j = 1 := Fin.ext (by omega); subst this; simpa [hswap1],
      fun h ↦ by simpa [hswap1] using h 1 (by decide)⟩
  have hpull := (isUniformlyComparableOn_orthogonalHalfSpace_dirichlet (d := 2)
    (by decide)).comp_mapsTo (f := fun p : E₂ × E₂ × ℝ ↦ (swap p.1, swap p.2.1, p.2.2))
    (T := {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 1 ∧ p.2.1 ∈ dihedralChamber 1 ∧ 0 < p.2.2})
    fun p hp ↦ ⟨(hmem p.1).mp hp.1, (hmem p.2.1).mp hp.2.1, hp.2.2⟩
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun p _ ↦ ?_)).mp hpull
  · dsimp only; have ht : 0 < p.2.2 := hp.2.2
    have hnorm : ‖planarReflection (Real.pi / 2) p.1 - p.2.1‖ ^ 2 =
        ‖p.1 - p.2.1‖ ^ 2 + 4 * p.1 0 * p.2.1 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [planarReflection_apply_zero, planarReflection_apply_one,
        show 2 * (Real.pi / 2) = Real.pi by ring]; ring
    have hk_refl : TauCeti.heatKernel p.2.2 (planarReflection (Real.pi / 2) p.1 - p.2.1) =
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1) * Real.exp (-(p.1 0 * p.2.1 0) / p.2.2) := by
      rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, hnorm, mul_assoc _ (Real.exp _),
        ← Real.exp_add]
      congr 2; have := ht.ne'; field_simp; ring
    rw [weylEtaHeatKernel_dihedral_eq_sum le_rfl _ p.2.2 p.1 p.2.1, Fin.sum_univ_one,
      Fin.sum_univ_one, coe_weylSignDet, coe_weylSignDet,
      weylEtaHeatKernel_orthogonal_eq_mul_heatKernel (by decide : 1 ≤ 2) (fun _ ↦ 1) ht
        (swap p.1) (swap p.2.1), Fin.prod_univ_one]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, zero_add, det_planarRotation,
      det_planarReflection, ZMod.val_one, pow_one, Nat.add_zero, neg_mul, one_mul, hk_swap,
      hk_refl, hswapk]; simp only [planarRotation_zero, LinearIsometryEquiv.coe_one, id_eq]; ring
  · dsimp only; rw [Fin.prod_univ_one, hswapk, hswapk, hk_swap,
      ← dihedralHarmonicFactor_zero le_rfl p.1, ← dihedralHarmonicFactor_zero le_rfl p.2.1]; rfl

/-- Unconditional dihedral heat-kernel conjecture for `m = 2` (`main.tex:1661`, Prop. 1.1 with
`d = 2, k = 2, η = 1`). -/
theorem dihedralChamberHeatKernelConjectureFor_two :
    DihedralChamberHeatKernelConjectureFor 2 := by
  intro _
  have h3 : planarUnitVec (Real.pi * (3 : ℕ) / 2) = -EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;>
      simp [show Real.pi * 3 / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add, Real.sin_add]
  have hReq : dihedralRootSystem 2 = orthogonalRootSystem 2 2 := by
    ext v; simp only [mem_dihedralRootSystem_iff, mem_orthogonalRootSystem_iff]; constructor
    · rintro ⟨_, j, hj, rfl⟩; have hj4 : j < 4 := by omega
      interval_cases j
      · exact ⟨0, by decide, Or.inl (by ext i; fin_cases i <;> simp)⟩
      · exact ⟨1, by decide, Or.inl (by ext i; fin_cases i <;> simp)⟩
      · exact ⟨0, by decide, Or.inr (by ext i; fin_cases i <;> simp)⟩
      · exact ⟨1, by decide, Or.inr (by simpa using h3)⟩
    · rintro ⟨j, _, hj⟩; fin_cases j <;> rcases hj with rfl | rfl
      · exact ⟨by decide, 0, by decide, by ext i; fin_cases i <;> simp⟩
      · exact ⟨by decide, 2, by decide, by ext i; fin_cases i <;> simp⟩
      · exact ⟨by decide, 1, by decide, by ext i; fin_cases i <;> simp⟩
      · exact ⟨by decide, 3, by decide, by simpa using h3.symm⟩
  have hch : ∀ x : E₂, x ∈ dihedralChamber 2 ↔ x ∈ orthogonalChamber 2 2 := fun x ↦ by
    rw [mem_dihedralChamber_two_iff, mem_orthogonalChamber_iff, Fin.forall_fin_two]; simp
  have hpull := (isUniformlyComparableOn_orthogonalHeatKernel (d := 2) (k := 2) le_rfl
      (fun _ ↦ 1)).comp_mapsTo (f := fun p : E₂ × E₂ × ℝ ↦ p)
    (T := {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 2 ∧ p.2.1 ∈ dihedralChamber 2 ∧ 0 < p.2.2})
    fun p hp ↦ ⟨(hch p.1).mp hp.1, (hch p.2.1).mp hp.2.1, hp.2.2⟩
  refine (IsUniformlyComparableOn.congr (fun p _ ↦ ?_) (fun p _ ↦ ?_)).mp hpull
  · rw [orthogonalSignChar_one, hReq]
  · dsimp only; rw [orthogonalDirichletIndexSet_one, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_self, zero_add]
    have hf : ∀ z : E₂, z ⟨0, by decide⟩ = dihedralHarmonicFactor 2 0 z ∧
        z ⟨1, by decide⟩ = dihedralHarmonicFactor 2 1 z := fun z ↦
      ⟨(dihedralHarmonicFactor_zero (by decide) z).symm,
       (dihedralHarmonicFactor_one_of_even (by decide) (by decide) z).symm⟩
    rw [(hf p.1).1, (hf p.2.1).1, (hf p.1).2, (hf p.2.1).2]; ring

/-- Unconditional `\eqref{hip222}` for `m = 2` and all `3 ≤ d` (`main.tex:1693`). -/
theorem wedge_heatKernel_comparable_two {d : ℕ} (hd : 3 ≤ d) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d 2 ∧ p.2.1 ∈ wedgeChamber d 2 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (wedgeRootSystem d 2) (weylSignDet (wedgeRootSystem d 2))
        p.2.2 p.1 p.2.1)
      (fun p ↦ wedgeBoundRHS d 2 p.2.2 p.1 p.2.1) :=
  wedge_heatKernel_comparable_of_conjecture hd le_rfl dihedralChamberHeatKernelConjectureFor_two

/-- Unconditional Erratum 5 (`main.tex:1726`) at `m = 2`: the actual Dirichlet heat kernel on
`wedgeChamber d 2` (`3 ≤ d`) is NOT comparable to `printedWedgeDuplicateRHS d 2`. -/
theorem not_wedge_heatKernel_comparable_printed_duplicate_two {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d 2 ∧ p.2.1 ∈ wedgeChamber d 2 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (wedgeRootSystem d 2) (weylSignDet (wedgeRootSystem d 2))
        p.2.2 p.1 p.2.1)
      (fun p ↦ printedWedgeDuplicateRHS d 2 p.2.2 p.1 p.2.1) := fun h ↦
  not_wedgeBoundRHS_comparable_printed hd le_rfl ((wedge_heatKernel_comparable_two hd).symm.trans h)

end ConjectureOneAndTwo

/-! ### Appendix (C): Special Lipschitz domains (`sLd`) and rotations -/

section SpecialLipschitzDomains

/-- Special Lipschitz domain `U_Φ = {x ∈ ℝ^d | Φ(x') < x_{d-1}}` (`main.tex:1742`, `1 ≤ d`). -/
@[expose] noncomputable def specialLipschitzDomain {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  if hd : 1 ≤ d then
    {x | Φ (WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.1, by omega⟩) < x ⟨d - 1, by omega⟩}
  else ∅
theorem specialLipschitzDomain_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) :
    specialLipschitzDomain Φ = if hd : 1 ≤ d then {x |
      Φ (WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.1, by omega⟩) < x ⟨d - 1, by omega⟩} else ∅ := rfl
@[simp] theorem mem_specialLipschitzDomain_iff {d : ℕ} (hd : 1 ≤ d)
    (Φ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ specialLipschitzDomain Φ ↔
      Φ (WithLp.toLp 2 fun i : Fin (d - 1) ↦ x ⟨i.1, by omega⟩) < x ⟨d - 1, by omega⟩ := by
  simp [specialLipschitzDomain_def, hd]
theorem mem_specialLipschitzDomain_two_iff (Φ : EuclideanSpace ℝ (Fin 1) → ℝ) (x : E₂) :
    x ∈ specialLipschitzDomain Φ ↔ Φ (WithLp.toLp 2 ![x 0]) < x 1 := by
  rw [mem_specialLipschitzDomain_iff (by decide : 1 ≤ 2),
    show (WithLp.toLp 2 fun i : Fin 1 ↦ x ⟨i.1, by omega⟩) = WithLp.toLp 2 ![x 0] from
      PiLp.ext fun i ↦ by fin_cases i; rfl]; rfl

/-- Lipschitz graph function `Φ(u) = (√2 + 1) |u|` on `ℝ` (`main.tex:1770`) for `C_+^{(4)}`. -/
@[expose] noncomputable def dihedralFourLipschitzFn (u : ℝ) : ℝ := (Real.sqrt 2 + 1) * |u|
theorem dihedralFourLipschitzFn_def (u : ℝ) :
    dihedralFourLipschitzFn u = (Real.sqrt 2 + 1) * |u| := rfl
/-- Bundled `EuclideanSpace ℝ (Fin 1) → ℝ` graph function `u ↦ (√2 + 1) |u 0|`. -/
@[expose] noncomputable def dihedralFourLipschitzMap (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  dihedralFourLipschitzFn (u 0)
theorem dihedralFourLipschitzMap_def (u : EuclideanSpace ℝ (Fin 1)) :
    dihedralFourLipschitzMap u = dihedralFourLipschitzFn (u 0) := rfl

private lemma lipschitzWith_mul_abs (K : ℝ) (hK : 0 ≤ K) :
    LipschitzWith ⟨K, hK⟩ (fun u : EuclideanSpace ℝ (Fin 1) ↦ K * |u 0|) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    have hdist : dist (u 0) (v 0) = dist u v := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <| by
      rw [Real.dist_eq, dist_eq_norm, sq_abs, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        Fin.sum_univ_one]; simp [sq]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hK, ← hdist, Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (u 0) (v 0)) hK

theorem lipschitzWith_dihedralFourLipschitzFn :
    LipschitzWith ⟨Real.sqrt 2 + 1, by positivity⟩ dihedralFourLipschitzFn :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    rw [Real.dist_eq, Real.dist_eq, dihedralFourLipschitzFn_def, dihedralFourLipschitzFn_def,
      ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt 2 + 1)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) (by positivity)

theorem lipschitzWith_dihedralFourLipschitzMap :
    LipschitzWith ⟨Real.sqrt 2 + 1, by positivity⟩ dihedralFourLipschitzMap :=
  lipschitzWith_mul_abs _ _

/-- Exact values `τ⁺ = cos(π/8) = sin(3π/8) = √(2 + √2)/2` and
`τ⁻ = sin(π/8) = cos(3π/8) = √(2 - √2)/2`. -/
theorem trig_pi_div_eight_values :
    Real.cos (Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 ∧
      Real.sin (Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 ∧
      Real.sin (3 * Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 ∧
      Real.cos (3 * Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
  have hpi : Real.pi / 8 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by norm_num)⟩
  have h2m : (0 : ℝ) ≤ 2 - Real.sqrt 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
  have hcos_d : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul]
  rw [Real.cos_pi_div_four] at hcos_d
  have hc : Real.cos (Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 :=
    (sq_eq_sq₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hpi.1, Real.pi_pos], hpi.2⟩)
      (by positivity)).mp (by rw [div_pow, Real.sq_sqrt (by positivity)]; linarith)
  have hs : Real.sin (Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 :=
    (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi hpi.1 (hpi.2.trans (by linarith [Real.pi_pos])))
      (by positivity)).mp (by
      rw [div_pow, Real.sq_sqrt h2m]; linarith [Real.cos_sq_add_sin_sq (Real.pi / 8)])
  have h3 : 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by ring
  exact ⟨hc, hs, by rw [h3, Real.sin_pi_div_two_sub, hc], by rw [h3, Real.cos_pi_div_two_sub, hs]⟩

/-- Explicit coordinate formula `dihedralAxisVec 4 = (τ⁺, τ⁻)` (`main.tex:1755`). -/
theorem dihedralAxisVec_four_eq : dihedralAxisVec 4 =
    WithLp.toLp 2 ![Real.sqrt (2 + Real.sqrt 2) / 2, Real.sqrt (2 - Real.sqrt 2) / 2] := by
  rw [dihedralAxisVec_def, ite_eq_left (by decide : Even 4),
    show Real.pi / (2 * ((4 : ℕ) : ℝ)) = Real.pi / 8 by push_cast; ring]
  obtain ⟨hc, hs, _⟩ := trig_pi_div_eight_values; ext i; fin_cases i <;> simp [hc, hs]

/-- Adjusted point `z_{*, √t} = z + √t • dihedralAxisVec m` (`main.tex:1753, 1819`). -/
@[expose] noncomputable def dihedralAdjustedPoint (m : ℕ) (t : ℝ) (z : E₂) : E₂ :=
  z + Real.sqrt t • dihedralAxisVec m
theorem dihedralAdjustedPoint_def (m : ℕ) (t : ℝ) (z : E₂) :
    dihedralAdjustedPoint m t z = z + Real.sqrt t • dihedralAxisVec m := rfl
@[simp] theorem dihedralAdjustedPoint_apply_zero (m : ℕ) (t : ℝ) (z : E₂) :
    dihedralAdjustedPoint m t z 0 = z 0 + Real.sqrt t * dihedralAxisVec m 0 := rfl
@[simp] theorem dihedralAdjustedPoint_apply_one (m : ℕ) (t : ℝ) (z : E₂) :
    dihedralAdjustedPoint m t z 1 = z 1 + Real.sqrt t * dihedralAxisVec m 1 := rfl

/-- General dihedral Lipschitz slope `cot(π / (2m))` (`3 ≤ m`). -/
@[expose] noncomputable def dihedralLipschitzSlope (m : ℕ) : ℝ :=
  (Real.tan (Real.pi / (2 * (m : ℝ))))⁻¹
theorem dihedralLipschitzSlope_def (m : ℕ) :
    dihedralLipschitzSlope m = (Real.tan (Real.pi / (2 * (m : ℝ))))⁻¹ := rfl

/-- General dihedral Lipschitz graph function `Φ_m(u) = cot(π / (2m)) |u|` (`u : E₁`). -/
@[expose] noncomputable def dihedralLipschitzMap (m : ℕ) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  dihedralLipschitzSlope m * |u 0|
theorem dihedralLipschitzMap_def (m : ℕ) (u : EuclideanSpace ℝ (Fin 1)) :
    dihedralLipschitzMap m u = dihedralLipschitzSlope m * |u 0| := rfl

/-- Rotation angle sending `(0, 1)` onto `dihedralAxisVec m`: `π / (2m) - π / 2` (`m` even) and
`-π / 2` (`m` odd). -/
@[expose] noncomputable def dihedralRotAngle (m : ℕ) : ℝ :=
  if Even m then Real.pi / (2 * (m : ℝ)) - Real.pi / 2 else -(Real.pi / 2)
theorem dihedralRotAngle_def (m : ℕ) : dihedralRotAngle m =
    if Even m then Real.pi / (2 * (m : ℝ)) - Real.pi / 2 else -(Real.pi / 2) := rfl

theorem dihedralLipschitzSlope_pos {m : ℕ} (hm : 3 ≤ m) : 0 < dihedralLipschitzSlope m := by
  rw [dihedralLipschitzSlope_def, inv_pos]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    (div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast (by omega : 2 < 2 * m)))

theorem lipschitzWith_dihedralLipschitzMap {m : ℕ} (hm : 3 ≤ m) :
    LipschitzWith ⟨dihedralLipschitzSlope m, (dihedralLipschitzSlope_pos hm).le⟩
      (dihedralLipschitzMap m) :=
  lipschitzWith_mul_abs (dihedralLipschitzSlope m) (dihedralLipschitzSlope_pos hm).le

theorem dihedralLipschitzSlope_four : dihedralLipschitzSlope 4 = Real.sqrt 2 + 1 := by
  rw [dihedralLipschitzSlope_def, show Real.pi / (2 * ((4 : ℕ) : ℝ)) = Real.pi / 8 by
    push_cast; ring, Real.tan_eq_sin_div_cos, inv_div]
  obtain ⟨hc, hs, _⟩ := trig_pi_div_eight_values
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hτm : 0 < Real.sqrt (2 - Real.sqrt 2) / 2 :=
    div_pos (Real.sqrt_pos.mpr (by nlinarith [Real.sqrt_nonneg 2])) two_pos
  rw [hc, hs, div_eq_iff hτm.ne']
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by nlinarith [Real.sqrt_nonneg 2]), show (Real.sqrt 2 + 1) ^ 2 *
        ((2 - Real.sqrt 2) / 2 ^ 2) =
          (2 + 3 * Real.sqrt 2 - Real.sqrt 2 * Real.sqrt 2 ^ 2) / 4 by ring, hs2]; ring

/-- General rotation `planarRotation (dihedralRotAngle m)` maps `e_1 = (0, 1)` onto
`dihedralAxisVec m` (`main.tex:1805–1828`). -/
theorem planarRotation_dihedralRotAngle_e1 (m : ℕ) :
    planarRotation (dihedralRotAngle m) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      dihedralAxisVec m := by
  rw [dihedralRotAngle_def, dihedralAxisVec_def]; by_cases he : Even m
  · simp only [he, ↓reduceIte]; ext i; fin_cases i
    exacts [by simp [Real.sin_sub_pi_div_two], by simp [Real.cos_sub_pi_div_two]]
  · simp only [he, ↓reduceIte]; ext i; fin_cases i <;> simp

/-- General rotated special Lipschitz domain equivalence for all `m ≥ 3` (`main.tex:1803–1828`). -/
theorem planarRotation_dihedralRotAngle_mem_iff {m : ℕ} (hm : 3 ≤ m) (z' : E₂) :
    planarRotation (dihedralRotAngle m) z' ∈ dihedralChamber m ↔
      z' ∈ specialLipschitzDomain (dihedralLipschitzMap m) := by
  rw [mem_specialLipschitzDomain_two_iff, dihedralLipschitzMap_def, dihedralLipschitzSlope_def]
  let ψ := Real.pi / (2 * (m : ℝ)); let s := Real.sin ψ; let c := Real.cos ψ
  have hψ : 0 < ψ := by positivity
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hψ
    (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast (by omega : 2 < 2 * m))⟩
  rw [Real.tan_eq_sin_div_cos, inv_div]; dsimp
  by_cases he : Even m
  · have hm4 : 4 ≤ m := by obtain ⟨r, rfl⟩ := he; omega
    rw [mem_dihedralChamber_even_iff (by omega) he, dihedralRotAngle_def, ite_eq_left he]
    have hz0 : (planarRotation (ψ - Real.pi / 2) z') 0 = s * z' 0 + c * z' 1 := by
      simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, s, c, ψ]
    have hz1 : (planarRotation (ψ - Real.pi / 2) z') 1 = -c * z' 0 + s * z' 1 := by
      simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, s, c, ψ]
    have hcomb : (planarRotation (ψ - Real.pi / 2) z') 0 * Real.sin (2 * ψ) -
        (planarRotation (ψ - Real.pi / 2) z') 1 * Real.cos (2 * ψ) = c * z' 0 + s * z' 1 := by
      rw [hz0, hz1, Real.sin_two_mul, Real.cos_two_mul]; dsimp [s, c]
      linear_combination (2 * z' 0 * Real.cos ψ) * Real.sin_sq_add_cos_sq ψ
    rw [show Real.pi / (m : ℝ) = 2 * ψ by dsimp [ψ]; ring, hcomb, hz1]
    change 0 < -c * z' 0 + s * z' 1 ∧ 0 < c * z' 0 + s * z' 1 ↔ c / s * |z' 0| < z' 1
    have hcr : c * |z' 0| = |c * z' 0| := by rw [abs_mul, abs_of_pos hc]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs, hcr, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rw [mem_dihedralChamber_odd_iff hm (Nat.not_even_iff_odd.mp he), dihedralRotAngle_def,
      ite_eq_right he, show (planarRotation (-(Real.pi / 2)) z') 0 = z' 1 by simp,
      show (planarRotation (-(Real.pi / 2)) z') 1 = -z' 0 by simp, abs_neg]
    change |z' 0| * c < z' 1 * s ↔ c / s * |z' 0| < z' 1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs, mul_comm |z' 0| c]

/-- Bijectivity of `planarRotation (dihedralRotAngle m)` from `U_{Φ_m}` onto `C_+^{(m)}` (`3 ≤ m`).
-/
theorem bijOn_planarRotation_dihedralRotAngle {m : ℕ} (hm : 3 ≤ m) :
    Set.BijOn (planarRotation (dihedralRotAngle m))
      (specialLipschitzDomain (dihedralLipschitzMap m)) (dihedralChamber m) :=
  ⟨fun _ hz ↦ (planarRotation_dihedralRotAngle_mem_iff hm _).mpr hz,
    (planarRotation _).injective.injOn, fun z hz ↦ ⟨(planarRotation _).symm z,
      (planarRotation_dihedralRotAngle_mem_iff hm _).mp (by simpa using hz),
      (planarRotation _).apply_symm_apply z⟩⟩

private lemma dihedralRotAngle_four : dihedralRotAngle 4 = -(3 * Real.pi / 8) := by
  rw [dihedralRotAngle_def, ite_eq_left (by decide : Even 4)]; push_cast; ring
private lemma dihedralFourLipschitzMap_eq :
    dihedralFourLipschitzMap = dihedralLipschitzMap 4 := funext fun u ↦ by
  rw [dihedralFourLipschitzMap_def, dihedralFourLipschitzFn_def, dihedralLipschitzMap_def,
    dihedralLipschitzSlope_four]

/-- Clockwise rotation `R_0 = planarRotation (-(3 * π / 8))` maps `e_1 = (0, 1)` onto `v_2`. -/
theorem planarRotation_neg_three_pi_div_eight_e1 :
    planarRotation (-(3 * Real.pi / 8)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      dihedralAxisVec 4 :=
  dihedralRotAngle_four ▸ planarRotation_dihedralRotAngle_e1 4

/-- Clockwise rotation `R_0` maps `z' + √t • e_1` onto `z_{*, √t}` (`main.tex:1774`). -/
theorem planarRotation_neg_three_pi_div_eight_adjusted (t : ℝ) (z' : E₂) :
    planarRotation (-(3 * Real.pi / 8))
        (z' + Real.sqrt t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      dihedralAdjustedPoint 4 t (planarRotation (-(3 * Real.pi / 8)) z') := by
  rw [map_add, map_smul, planarRotation_neg_three_pi_div_eight_e1, dihedralAdjustedPoint_def]

/-- Clockwise rotation `R_0 = planarRotation (-(3 * π / 8))` maps `U_Φ` onto `dihedralChamber 4`. -/
theorem planarRotation_neg_three_pi_div_eight_mem_iff (z' : E₂) :
    planarRotation (-(3 * Real.pi / 8)) z' ∈ dihedralChamber 4 ↔
      z' ∈ specialLipschitzDomain dihedralFourLipschitzMap :=
  (dihedralRotAngle_four ▸ dihedralFourLipschitzMap_eq ▸
    planarRotation_dihedralRotAngle_mem_iff (by decide) z')

/-- Bijectivity of `R_0 : U_Φ → C_+^{(4)}` (`main.tex:1772`). -/
theorem bijOn_planarRotation_neg_three_pi_div_eight :
    Set.BijOn (planarRotation (-(3 * Real.pi / 8)))
      (specialLipschitzDomain dihedralFourLipschitzMap) (dihedralChamber 4) :=
  dihedralRotAngle_four ▸ dihedralFourLipschitzMap_eq ▸
    bijOn_planarRotation_dihedralRotAngle (by decide)

end SpecialLipschitzDomains

/-! ### Appendix (C): `\eqref{uuu}` and conditional `\eqref{xyz}` (`main.tex:1776–1829`) -/

section UuuAndXyz

/-- Denominator `D_m(x, y, t) = ∏ j : Fin m, (h_{j,m}(x) h_{j,m}(y) + t)`
(`main.tex:1783, 1816`). -/
@[expose] noncomputable def dihedralDenominator (m : ℕ) (t : ℝ) (x y : E₂) : ℝ :=
  ∏ j : Fin m, (dihedralHarmonicFactor m j x * dihedralHarmonicFactor m j y + t)
theorem dihedralDenominator_def (m : ℕ) (t : ℝ) (x y : E₂) : dihedralDenominator m t x y =
    ∏ j : Fin m, (dihedralHarmonicFactor m j x * dihedralHarmonicFactor m j y + t) := rfl

/-- Positivity `h_{j,m}(v_{2,m}) > 0` for all `1 ≤ m` and `j : Fin m` (`main.tex:1812`). -/
theorem dihedralHarmonicFactor_dihedralAxisVec_pos {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    0 < dihedralHarmonicFactor m j (dihedralAxisVec m) :=
  dihedralHarmonicFactor_pos_of_mem_dihedralChamber hm j mem_weylChamber_self

/-- Explicit slope inequality `u_{j,m} < τ^+_m / τ^-_m` and `τ^+_m - u_{j,m} τ^-_m > 0` for even
`m ≥ 4` and `1 ≤ j < m / 2` (`main.tex:1810–1812`). -/
theorem dihedralRootSlope_lt_axis_ratio_even {m : ℕ} (hm : 4 ≤ m) (heven : Even m) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < m / 2) :
    dihedralRootSlope m j <
        Real.cos (Real.pi / (2 * (m : ℝ))) / Real.sin (Real.pi / (2 * (m : ℝ))) ∧
      0 < Real.cos (Real.pi / (2 * (m : ℝ))) -
        dihedralRootSlope m j * Real.sin (Real.pi / (2 * (m : ℝ))) := by
  have hpos := dihedralHarmonicFactor_dihedralAxisVec_pos (by omega : 1 ≤ m) ⟨2 * j, by omega⟩
  rw [dihedralHarmonicFactor_two_mul_of_even heven hj1 (by omega), dihedralAxisVec_def,
    ite_eq_left heven, planarUnitVec_apply_zero, planarUnitVec_apply_one] at hpos
  exact ⟨(lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m))))).mpr (by linarith), hpos⟩

private lemma dihedralHarmonicFactor_add (m : ℕ) (j : Fin m) (x y : E₂) :
    dihedralHarmonicFactor m j (x + y) =
      dihedralHarmonicFactor m j x + dihedralHarmonicFactor m j y := by
  simp only [dihedralHarmonicFactor_def, PiLp.add_apply]; split_ifs <;> ring
private lemma dihedralHarmonicFactor_smul (m : ℕ) (j : Fin m) (c : ℝ) (x : E₂) :
    dihedralHarmonicFactor m j (c • x) = c * dihedralHarmonicFactor m j x := by
  simp only [dihedralHarmonicFactor_def, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma dihedralHarmonicFactor_sq_le (m : ℕ) (j : Fin m) :
    ∃ L > 0, ∀ z : E₂, dihedralHarmonicFactor m j z ^ 2 ≤ L * ‖z‖ ^ 2 := by
  have hnorm : ∀ z : E₂, ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
  have hlin : ∀ u : ℝ, ∀ z : E₂, (z 0 - u * z 1) ^ 2 ≤ (1 + u ^ 2) * ‖z‖ ^ 2 ∧
      (z 0 + u * z 1) ^ 2 ≤ (1 + u ^ 2) * ‖z‖ ^ 2 := fun u z ↦ by
    rw [hnorm]; exact ⟨by nlinarith [sq_nonneg (u * z 0 + z 1)],
      by nlinarith [sq_nonneg (u * z 0 - z 1)]⟩
  simp only [dihedralHarmonicFactor_def]; split_ifs <;> first
    | exact ⟨1, zero_lt_one, fun z ↦ by rw [one_mul, hnorm]; linarith [sq_nonneg (z 1)]⟩
    | exact ⟨1, zero_lt_one, fun z ↦ by rw [one_mul, hnorm]; linarith [sq_nonneg (z 0)]⟩
    | exact ⟨_, by positivity, fun z ↦ (hlin _ z).1⟩
    | exact ⟨_, by positivity, fun z ↦ (hlin _ z).2⟩

private lemma dihedralHarmonicProfile_adjusted_eq {m : ℕ} (t : ℝ) (x : E₂) :
    dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) =
      (if Even m then (m : ℝ) else 1) * ∏ j : Fin m, (dihedralHarmonicFactor m j x +
        Real.sqrt t * dihedralHarmonicFactor m j (dihedralAxisVec m)) := by
  rw [dihedralHarmonicProfile_eq_mul_prod_dihedralHarmonicFactor]
  exact congr_arg _ (Finset.prod_congr rfl fun j _ ↦ by
    rw [dihedralAdjustedPoint_def, dihedralHarmonicFactor_add, dihedralHarmonicFactor_smul])

private lemma factor_le_adjusted_mul {a b t τ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hτ : 0 < τ) :
    a * b + t ≤ max 1 (τ⁻¹ ^ 2) * ((a + Real.sqrt t * τ) * (b + Real.sqrt t * τ)) := by
  have h1 : 1 ≤ max 1 (τ⁻¹ ^ 2) := le_max_left _ _
  have hsq : (Real.sqrt t * τ) * (Real.sqrt t * τ) = τ ^ 2 * t := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt ht.le]; ring
  have hinv : t ≤ max 1 (τ⁻¹ ^ 2) * (τ ^ 2 * t) := (show t = τ⁻¹ ^ 2 * (τ ^ 2 * t) by
    field_simp [hτ.ne']).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg t) hτ.le) (add_pos ha hb).le,
    le_mul_of_one_le_left (mul_pos ha hb).le h1]

/-- Counterexample refuting the un-squared proof bound at `main.tex:1794` (`arXiv:2401.03957v1`)
with $a = b = \tau = 1 / 4 > 0$: $\frac{1}{4}\cdot\frac{1}{4} + 1 = \frac{17}{16} > 1 =
\max(1, 4)\big(\frac{1}{4} + \frac{1}{4}\big)\big(\frac{1}{4} + \frac{1}{4}\big)$. -/
theorem not_mul_add_one_le_max_inv_mul_add_tau :
    let a : ℝ := 1 / 4
    let b : ℝ := 1 / 4
    let τ : ℝ := 1 / 4
    0 < a ∧ 0 < b ∧ 0 < τ ∧ ¬ (a * b + 1 ≤ max 1 τ⁻¹ * ((a + τ) * (b + τ))) := by
  norm_num

private lemma dihedralDenominator_le_adjusted_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ x ∈ dihedralChamber m, ∀ y ∈ dihedralChamber m, ∀ t > 0,
      dihedralDenominator m t x y ≤
        C * (dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
          dihedralHarmonicProfile m (dihedralAdjustedPoint m t y)) := by
  let τ : Fin m → ℝ := fun j ↦ dihedralHarmonicFactor m j (dihedralAxisVec m)
  let c : ℝ := if Even m then (m : ℝ) else 1
  have hc : 0 < c := by dsimp [c]; split_ifs <;> positivity
  refine ⟨(c ^ 2)⁻¹ * ∏ j : Fin m, max 1 ((τ j)⁻¹ ^ 2), mul_pos (inv_pos.mpr (sq_pos_of_pos hc))
    (Finset.prod_pos fun j _ ↦ zero_lt_one.trans_le (le_max_left _ _)), fun x hx y hy t ht ↦ ?_⟩
  have hfa : ∀ {z}, z ∈ dihedralChamber m → ∀ j, 0 < dihedralHarmonicFactor m j z :=
    fun hz j ↦ dihedralHarmonicFactor_pos_of_mem_dihedralChamber hm j hz
  have hprod : dihedralDenominator m t x y ≤ (∏ j : Fin m, max 1 ((τ j)⁻¹ ^ 2)) * ∏ j : Fin m,
      ((dihedralHarmonicFactor m j x + Real.sqrt t * τ j) *
        (dihedralHarmonicFactor m j y + Real.sqrt t * τ j)) := by
    rw [dihedralDenominator_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ ↦ add_nonneg (mul_nonneg (hfa hx j).le (hfa hy j).le)
      ht.le) fun j _ ↦ factor_le_adjusted_mul (hfa hx j) (hfa hy j) ht
      (dihedralHarmonicFactor_dihedralAxisVec_pos hm j)
  rw [dihedralHarmonicProfile_adjusted_eq, dihedralHarmonicProfile_adjusted_eq]
  refine hprod.trans_eq ?_; rw [Finset.prod_mul_distrib]; dsimp [c, τ]; field_simp [hc.ne']

private lemma adjusted_mul_le_factor_exp {ε₀ τ : ℝ} (hε₀ : 0 < ε₀) (hτ : 0 < τ) :
    ∃ C > 0, ∀ {a b t : ℝ}, 0 < a → 0 < b → 0 < t →
      (a + Real.sqrt t * τ) * (b + Real.sqrt t * τ) ≤
        C * (a * b + t) * Real.exp (ε₀ * (a - b) ^ 2 / t) := by
  obtain ⟨C₀, hC₀, hmul⟩ := mul_add_sqrt_le_mul_add_exp hε₀
  refine ⟨(max 1 τ) ^ 2 * C₀, mul_pos (sq_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)))
    hC₀, fun {a b t} ha hb ht ↦ ?_⟩
  have hle : ∀ {u : ℝ}, 0 < u → u + Real.sqrt t * τ ≤ max 1 τ * (u + Real.sqrt t) := fun hu ↦ by
    nlinarith [hu, le_max_left 1 τ, le_max_right 1 τ, Real.sqrt_nonneg t]
  exact ((mul_le_mul (hle ha) (hle hb) (by positivity) (by positivity)).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left (hmul _ ha _ hb _ ht) (sq_nonneg _)).trans_eq (by ring))

private lemma adjusted_le_dihedralDenominator_exp_of_one_le {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0, ∀ x ∈ dihedralChamber m, ∀ y ∈ dihedralChamber m, ∀ t > 0,
      dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
          dihedralHarmonicProfile m (dihedralAdjustedPoint m t y) *
          Real.exp (-ε * (‖x - y‖ ^ 2 / t)) ≤
        C * dihedralDenominator m t x y := by
  let τ : Fin m → ℝ := fun j ↦ dihedralHarmonicFactor m j (dihedralAxisVec m)
  choose L hL_pos hL_le using fun j ↦ dihedralHarmonicFactor_sq_le m j
  have hm_pos : (0 : ℝ) < m := by positivity
  choose Cj hCj_pos hCj_abs using fun j : Fin m ↦ adjusted_mul_le_factor_exp
    (div_pos hε (mul_pos hm_pos (hL_pos j))) (dihedralHarmonicFactor_dihedralAxisVec_pos hm j)
  let c : ℝ := if Even m then (m : ℝ) else 1
  have hc : 0 < c := by dsimp [c]; split_ifs <;> positivity
  refine ⟨c ^ 2 * ∏ j : Fin m, Cj j, mul_pos (sq_pos_of_pos hc)
    (Finset.prod_pos fun j _ ↦ hCj_pos j), fun x hx y hy t ht ↦ ?_⟩
  have hfa : ∀ {z}, z ∈ dihedralChamber m → ∀ j, 0 < dihedralHarmonicFactor m j z :=
    fun hz j ↦ dihedralHarmonicFactor_pos_of_mem_dihedralChamber hm j hz
  have hfac : ∀ j : Fin m, (dihedralHarmonicFactor m j x + Real.sqrt t * τ j) *
        (dihedralHarmonicFactor m j y + Real.sqrt t * τ j) ≤
      Cj j * (dihedralHarmonicFactor m j x * dihedralHarmonicFactor m j y + t) *
        Real.exp ((ε / (m : ℝ)) * (‖x - y‖ ^ 2 / t)) := fun j ↦ by
    have ha := hfa hx j; have hb := hfa hy j
    have hexp : (ε / ((m : ℝ) * L j)) * (dihedralHarmonicFactor m j x -
          dihedralHarmonicFactor m j y) ^ 2 / t ≤ (ε / (m : ℝ)) * (‖x - y‖ ^ 2 / t) := by
      rw [show dihedralHarmonicFactor m j x - dihedralHarmonicFactor m j y =
          dihedralHarmonicFactor m j (x - y) by
          rw [show x - y = x + (-1 : ℝ) • y by simp [sub_eq_add_neg],
            dihedralHarmonicFactor_add, dihedralHarmonicFactor_smul]; ring]
      have := (hL_pos j).ne'
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hL_le j (x - y))
        (div_nonneg hε.le (mul_pos hm_pos (hL_pos j)).le)) ht.le).trans_eq (by field_simp)
    exact (hCj_abs j ha hb ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (mul_nonneg (hCj_pos j).le (add_pos (mul_pos ha hb) ht).le))
  have hle : (∏ j : Fin m, (dihedralHarmonicFactor m j x + Real.sqrt t * τ j) *
        (dihedralHarmonicFactor m j y + Real.sqrt t * τ j)) ≤ ∏ j : Fin m, Cj j *
        (dihedralHarmonicFactor m j x * dihedralHarmonicFactor m j y + t) *
        Real.exp ((ε / (m : ℝ)) * (‖x - y‖ ^ 2 / t)) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by
      have := hfa hx j; have := hfa hy j; have := dihedralHarmonicFactor_dihedralAxisVec_pos hm j
      positivity) fun j _ ↦ hfac j
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul] at hle
  rw [show (m : ℝ) * ((ε / (m : ℝ)) * (‖x - y‖ ^ 2 / t)) = ε * (‖x - y‖ ^ 2 / t) by
    field_simp [hm_pos.ne'], ← dihedralDenominator_def] at hle
  rw [dihedralHarmonicProfile_adjusted_eq, dihedralHarmonicProfile_adjusted_eq]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg c))
    (Real.exp_pos (-ε * (‖x - y‖ ^ 2 / t))).le
  refine (le_of_eq_of_le (by dsimp [c, τ]; ring) h1).trans_eq ?_
  calc c ^ 2 * ((∏ j : Fin m, Cj j) * dihedralDenominator m t x y *
        Real.exp (ε * (‖x - y‖ ^ 2 / t))) * Real.exp (-ε * (‖x - y‖ ^ 2 / t))
      = (c ^ 2 * ∏ j : Fin m, Cj j) * dihedralDenominator m t x y *
        (Real.exp (ε * (‖x - y‖ ^ 2 / t)) * Real.exp (-ε * (‖x - y‖ ^ 2 / t))) := by ring
    _ = _ := by rw [← Real.exp_add, show ε * (‖x - y‖ ^ 2 / t) + -ε * (‖x - y‖ ^ 2 / t) = 0 by
      ring, Real.exp_zero, mul_one]

/-- Unconditional `\eqref{uuu}` (`main.tex:1779, 1814–1828`) for all `m ≥ 3` and `ε > 0`. -/
theorem dihedralChamber_uuu {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ x ∈ dihedralChamber m, ∀ y ∈ dihedralChamber m, ∀ t > 0,
      C₁ * (dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
          dihedralHarmonicProfile m (dihedralAdjustedPoint m t y) *
          Real.exp (-ε * (‖x - y‖ ^ 2 / t))) ≤ dihedralDenominator m t x y ∧
      dihedralDenominator m t x y ≤ C₂ * (dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
          dihedralHarmonicProfile m (dihedralAdjustedPoint m t y)) := by
  obtain ⟨K₁, hK₁, hlo⟩ := adjusted_le_dihedralDenominator_exp_of_one_le (m := m) (by omega) hε
  obtain ⟨K₂, hK₂, hhi⟩ := dihedralDenominator_le_adjusted_of_one_le (m := m) (by omega)
  exact ⟨K₁⁻¹, K₂, inv_pos.mpr hK₁, hK₂, fun x hx y hy t ht ↦
    ⟨(inv_mul_le_iff₀ hK₁).mpr (hlo x hx y hy t ht), hhi x hx y hy t ht⟩⟩

/-- Specialization of `\eqref{uuu}` to `m = 4` (`main.tex:1779`). -/
theorem dihedralFour_uuu {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ x ∈ dihedralChamber 4, ∀ y ∈ dihedralChamber 4, ∀ t > 0,
      C₁ * (dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t x) *
          dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t y) *
          Real.exp (-ε * (‖x - y‖ ^ 2 / t))) ≤ dihedralDenominator 4 t x y ∧
      dihedralDenominator 4 t x y ≤ C₂ * (dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t x) *
          dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t y)) :=
  dihedralChamber_uuu (by decide) hε

private lemma gaussian_DAN_pos {m : ℕ} (hm : 1 ≤ m) {x y : E₂}
    (hx : x ∈ dihedralChamber m) (hy : y ∈ dihedralChamber m) {t : ℝ} (ht : 0 < t) :
    0 < dihedralDenominator m t x y ∧
      0 < dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
        dihedralHarmonicProfile m (dihedralAdjustedPoint m t y) ∧
      0 < t⁻¹ * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y) := by
  have hfa : ∀ z ∈ dihedralChamber m, ∀ j, 0 < dihedralHarmonicFactor m j z :=
    fun z hz j ↦ dihedralHarmonicFactor_pos_of_mem_dihedralChamber hm j hz
  have hadj : ∀ z ∈ dihedralChamber m,
      0 < dihedralHarmonicProfile m (dihedralAdjustedPoint m t z) := fun z hz ↦ by
    rw [dihedralHarmonicProfile_adjusted_eq]
    exact mul_pos (by split_ifs <;> positivity) (Finset.prod_pos fun j _ ↦ by
      have := hfa z hz j; have := dihedralHarmonicFactor_dihedralAxisVec_pos hm j; positivity)
  refine ⟨Finset.prod_pos fun j _ ↦ by have := hfa x hx j; have := hfa y hy j; positivity,
    mul_pos (hadj x hx) (hadj y hy), mul_pos (inv_pos.mpr ht) (mul_pos
      (dihedralHarmonicProfile_pos_of_mem_dihedralChamber hm hx)
      (dihedralHarmonicProfile_pos_of_mem_dihedralChamber hm hy))⟩

private lemma dihedralProfile_heatKernel_eq_factor_ratio {m : ℕ} (hm : 1 ≤ m) (t : ℝ) (x y : E₂) :
    (∏ j : Fin m, (dihedralHarmonicFactor m j x * dihedralHarmonicFactor m j y) /
          (dihedralHarmonicFactor m j x * dihedralHarmonicFactor m j y + t)) *
        TauCeti.heatKernel t (x - y) =
      ((4 * Real.pi)⁻¹ * (if Even m then (m : ℝ) else 1)⁻¹ ^ 2) *
        (t⁻¹ * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y) /
          dihedralDenominator m t x y) * Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t)) := by
  let c : ℝ := if Even m then (m : ℝ) else 1
  have hc : c ≠ 0 := by dsimp [c]; split_ifs <;> positivity
  rw [Finset.prod_div_distrib, ← dihedralDenominator_def, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num,
    Real.rpow_neg_one, mul_inv]
  have hnum : (∏ j : Fin m, dihedralHarmonicFactor m j x * dihedralHarmonicFactor m j y) =
      c⁻¹ ^ 2 * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y) := by
    rw [dihedralHarmonicProfile_eq_mul_prod_dihedralHarmonicFactor,
      dihedralHarmonicProfile_eq_mul_prod_dihedralHarmonicFactor, Finset.prod_mul_distrib]
    dsimp [c]; field_simp
  rw [hnum, show -‖x - y‖ ^ 2 / (4 * t) = -(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t) by ring]
  dsimp [c]; ring

/-- Conditional Gaussian lower bound (`c₁ = 1 / 4`, `\eqref{xyz}`) for `3 ≤ m` assuming
`DihedralChamberHeatKernelConjectureFor m` (`main.tex:1751, 1785, 1803–1828`). -/
theorem dihedralChamber_gaussian_lower_bound_of_conjecture {m : ℕ} (hm : 3 ≤ m)
    (hconj : DihedralChamberHeatKernelConjectureFor m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ dihedralChamber m, ∀ y ∈ dihedralChamber m, ∀ t > 0,
      C⁻¹ * (t⁻¹ * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y) /
          (dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
            dihedralHarmonicProfile m (dihedralAdjustedPoint m t y))) *
        Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t)) ≤
      weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m)) t x y := by
  obtain ⟨Ck, hCk, hker⟩ := hconj (by omega)
  obtain ⟨Cd, hCd, hden⟩ := dihedralDenominator_le_adjusted_of_one_le (m := m) (by omega)
  let c : ℝ := if Even m then (m : ℝ) else 1
  have hc : 0 < c := by dsimp [c]; split_ifs <;> positivity
  let K : ℝ := Ck * (4 * Real.pi) * c ^ 2 * Cd; have hK : 0 < K := by positivity
  refine ⟨max 1 K, le_max_left _ _, fun x hx y hy t ht ↦ ?_⟩
  obtain ⟨_, hlo, _⟩ := hker (x, y, t) ⟨hx, hy, ht⟩; dsimp only at hlo
  rw [dihedralProfile_heatKernel_eq_factor_ratio (by omega) t x y] at hlo
  obtain ⟨hD, hA, hN⟩ := gaussian_DAN_pos (by omega) hx hy ht
  set A := dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
    dihedralHarmonicProfile m (dihedralAdjustedPoint m t y)
  set D := dihedralDenominator m t x y
  set N := t⁻¹ * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y)
  have hNA : N / A ≤ Cd * N / D :=
    (div_le_div_iff₀ hA hD).mpr (by nlinarith [hden x hx y hy t ht, hN])
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (inv_anti₀ hK (le_max_right _ _)) hNA
    (div_nonneg hN.le hA.le) (inv_nonneg.mpr hK.le)) (Real.exp_pos _).le).trans ?_
  rwa [show K⁻¹ * (Cd * N / D) * Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t)) = Ck⁻¹ *
    ((4 * Real.pi)⁻¹ * c⁻¹ ^ 2 * (N / D) * Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t))) by
    dsimp [K]; rw [div_eq_mul_inv (Cd * N) D, div_eq_mul_inv N D]; field_simp [hCd.ne']]

/-- Conditional Gaussian upper bound (`∀ c₂ < 1 / 4`, `\eqref{xyz}`) for `3 ≤ m` assuming
`DihedralChamberHeatKernelConjectureFor m` (`main.tex:1751, 1785, 1803–1828`). -/
theorem dihedralChamber_gaussian_upper_bound_of_conjecture {m : ℕ} (hm : 3 ≤ m)
    (hconj : DihedralChamberHeatKernelConjectureFor m) {c₂ : ℝ} (hc₂ : c₂ < 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ dihedralChamber m, ∀ y ∈ dihedralChamber m, ∀ t > 0,
      weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m)) t x y ≤
        C * (t⁻¹ * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y) /
            (dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
              dihedralHarmonicProfile m (dihedralAdjustedPoint m t y))) *
          Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) := by
  let ε : ℝ := 1 / 4 - c₂; have hε : 0 < ε := sub_pos.mpr hc₂
  obtain ⟨Ck, hCk, hker⟩ := hconj (by omega)
  obtain ⟨Cd, hCd, hden⟩ := adjusted_le_dihedralDenominator_exp_of_one_le (m := m) (by omega) hε
  let c : ℝ := if Even m then (m : ℝ) else 1
  have hc : 0 < c := by dsimp [c]; split_ifs <;> positivity
  let K : ℝ := Ck * (4 * Real.pi)⁻¹ * c⁻¹ ^ 2 * Cd
  refine ⟨max 1 K, le_max_left _ _, fun x hx y hy t ht ↦ ?_⟩
  obtain ⟨_, _, hhi⟩ := hker (x, y, t) ⟨hx, hy, ht⟩; dsimp only at hhi
  rw [dihedralProfile_heatKernel_eq_factor_ratio (by omega) t x y] at hhi
  obtain ⟨hD, hA, hN⟩ := gaussian_DAN_pos (by omega) hx hy ht
  set A := dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
    dihedralHarmonicProfile m (dihedralAdjustedPoint m t y)
  set D := dihedralDenominator m t x y
  set N := t⁻¹ * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y)
  have hA_le : A ≤ Cd * D * Real.exp (ε * (‖x - y‖ ^ 2 / t)) := by
    have h1 := mul_le_mul_of_nonneg_right (hden x hx y hy t ht)
      (Real.exp_pos (ε * (‖x - y‖ ^ 2 / t))).le
    rwa [mul_assoc A, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h1
  have hND : N / D ≤ Cd * N * Real.exp (ε * (‖x - y‖ ^ 2 / t)) / A :=
    (div_le_div_iff₀ hD hA).mpr (by nlinarith [hA_le, hN])
  refine hhi.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hND (by positivity)) (Real.exp_pos _).le)
    (zero_lt_one.trans_le hCk).le).trans ?_)
  rw [show Ck * ((4 * Real.pi)⁻¹ * c⁻¹ ^ 2 * (Cd * N * Real.exp (ε * (‖x - y‖ ^ 2 / t)) / A) *
      Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t))) =
    K * (N / A) * Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) by
    rw [div_eq_mul_inv _ A, div_eq_mul_inv N A, show Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) =
      Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t)) * Real.exp (ε * (‖x - y‖ ^ 2 / t)) by
      rw [← Real.exp_add]; congr 1; dsimp [ε]; ring]; dsimp [K]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (div_nonneg hN.le hA.le)) (Real.exp_pos _).le

/-- Conditional qualitatively sharp Gaussian bound `\eqref{xyz}` (`main.tex:1751, 1803–1828`)
on `dihedralChamber m` (`3 ≤ m`) assuming `DihedralChamberHeatKernelConjectureFor m`. -/
theorem dihedralChamber_gsc_of_conjecture {m : ℕ} (hm : 3 ≤ m)
    (hconj : DihedralChamberHeatKernelConjectureFor m) :
    IsQualitativelySharpGaussianOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m))
        p.2.2 p.1 p.2.1)
      (fun p ↦ p.2.2⁻¹ * (dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1) /
        (dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.1) *
          dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.2.1)))
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) := by
  obtain ⟨C₁, hC₁, hlo⟩ := dihedralChamber_gaussian_lower_bound_of_conjecture hm hconj
  obtain ⟨C₂, _, hhi⟩ :=
    dihedralChamber_gaussian_upper_bound_of_conjecture hm hconj (c₂ := (1 / 8 : ℝ)) (by norm_num)
  refine ⟨max C₁ C₂, 1 / 4, 1 / 8, hC₁.trans (le_max_left _ _), by norm_num, by norm_num, ?_⟩
  rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
  obtain ⟨_, hA, hN⟩ := gaussian_DAN_pos (by omega) hx hy ht
  set Y := t⁻¹ * (dihedralHarmonicProfile m x * dihedralHarmonicProfile m y) /
    (dihedralHarmonicProfile m (dihedralAdjustedPoint m t x) *
      dihedralHarmonicProfile m (dihedralAdjustedPoint m t y))
  have hY : 0 < Y := div_pos hN hA
  exact ⟨hY, div_nonneg (sq_nonneg _) ht.le,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀
      (zero_lt_one.trans_le hC₁) (le_max_left _ _)) hY.le) (Real.exp_pos _).le).trans
      (hlo x hx y hy t ht),
    (hhi x hx y hy t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hY.le) (Real.exp_pos _).le)⟩

end UuuAndXyz

end Papers.arxiv_2401_03957
