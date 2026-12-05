module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.WeierstrassEstimates

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Cylindrical Lagrange Terms, Residue Formula, and Far-Node Decay

Infrastructure for the cylindrical Lagrange sampling expansion (Corollary 3, `L1251`–`L1262` of
`Manuscript_Quasi_Tori.tex`, `arXiv:2412.21094v2`):
1. The Lagrange terms `cylinderWeierstrassLagrangeTerm` and general-`ν`
   `cylinderWeierstrassQuasiLagrangeTerm`, their off-node quotient formulas, and nodal interpolation
   properties (`cylinderWeierstrassLagrangeTerm_eq_at_node`,
   `cylinderWeierstrassQuasiLagrangeTerm_eq_at_node`,
   `cylinderWeierstrassQuasiLagrangeTerm_eq_exp_mul`).
2. Simple-pole residue calculus on rectangular contours
   (`differentiableAt_div_sub_residue_of_deriv_ne_zero`,
   `integral_boundary_rect_eq_two_pi_I_mul_sum_residues`) and exact residues of the cylindrical
   Cauchy integrand (`weierstrass_residue_at_z_shift`, `weierstrass_residue_at_node_shift`).
3. Far-node Gaussian decay and horizontal contour vanishing (`lagrangeTerm_far_norm_le`,
   `exp_neg_quad_im_le_shift`, `weierstrass_horiz_integral_tendsto`).

## Main declarations

- `cylinderWeierstrassLagrangeTerm`, `cylinderWeierstrassLagrangeTerm_of_not_mem`,
  `cylinderWeierstrassLagrangeTerm_eq_at_node`
- `cylinderWeierstrassQuasiLagrangeTerm`, `cylinderWeierstrassQuasiLagrangeTerm_of_not_mem`,
  `cylinderWeierstrassQuasiLagrangeTerm_eq_exp_mul`, `cylinderWeierstrassQuasiLagrangeTerm_zero`,
  `cylinderWeierstrassQuasiLagrangeTerm_eq_at_node`
- `differentiableAt_div_sub_residue_of_deriv_ne_zero`,
  `integral_boundary_rect_eq_two_pi_I_mul_sum_residues`
- `weierstrass_residue_at_z_shift`, `weierstrass_residue_at_node_shift`
- `lagrangeTerm_far_norm_le`, `exp_neg_quad_im_le_shift`, `weierstrass_horiz_integral_tendsto`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Lagrange kernel and residue setup for Corollary 3 (`L1251`–`L1262`):
  `cylinderWeierstrassLagrangeTerm`, `cylinderWeierstrassQuasiLagrangeTerm`,
  `weierstrass_residue_at_z_shift`, `weierstrass_residue_at_node_shift`,
  `lagrangeTerm_far_norm_le`, `weierstrass_horiz_integral_tendsto`.

## Formalization notes

See `README.md#formalization-notes` and `LagrangeSampling.lean`
(`not_corollary3_unmodified_of_not_int`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise

namespace Papers.arxiv_2412_21094

/-! ### Lagrange Terms, Residue Calculus, and Far-Node Decay -/

/-- Individual Lagrange-series term in Corollary 3 (`L1257`–`L1260`) of `arXiv:2412.21094v2`:
for `z ∉ {zSeq k + m : m ∈ ℤ}` it equals
`2 i π F(z_k) exp(((β - α)/2) z_k^2) G(z) exp(-((β - α)/2) z^2) / (G'(z_k) (1 - exp(2 i π (z_k -
z))))`,
and at `z = z_k + m` it takes the removable-singularity value `F(z)`. -/
def cylinderWeierstrassLagrangeTerm (α β : ℝ) (zSeq : ℤ → ℂ) (F : ℂ → ℂ) (k : ℤ) (z : ℂ) : ℂ := by
  classical
  exact if _ : ∃ m : ℤ, z = zSeq k + (m : ℂ) then
    F z
  else
    2 * Real.pi * Complex.I * F (zSeq k) *
      Complex.exp (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2) *
      (cylinderWeierstrassProd β zSeq z *
        Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
      (deriv (cylinderWeierstrassProd β zSeq) (zSeq k) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))))

/-- Off the integer translates `{zSeq k + m : m ∈ ℤ}`, `cylinderWeierstrassLagrangeTerm` has
the explicit quotient formula of Corollary 3 (`L1257`–`L1260`). -/
theorem cylinderWeierstrassLagrangeTerm_of_not_mem (α β : ℝ) (zSeq : ℤ → ℂ) (F : ℂ → ℂ)
    {k : ℤ} {z : ℂ} (hz : ∀ m : ℤ, z ≠ zSeq k + (m : ℂ)) :
    cylinderWeierstrassLagrangeTerm α β zSeq F k z =
      2 * Real.pi * Complex.I * F (zSeq k) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2) *
        (cylinderWeierstrassProd β zSeq z *
          Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
        (deriv (cylinderWeierstrassProd β zSeq) (zSeq k) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)))) := by
  classical
  unfold cylinderWeierstrassLagrangeTerm
  exact dite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ absurd hm (hz m)

/-- Value of `cylinderWeierstrassLagrangeTerm` at an integer translate `zSeq k + m` of a node. -/
lemma cylinderWeierstrassLagrangeTerm_eq_at_node {α β Q : ℝ}
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    (hinj : Function.Injective zSeq) (F : ℂ → ℂ) (k j : ℤ) (m : ℤ) :
    cylinderWeierstrassLagrangeTerm α β zSeq F j (zSeq k + (m : ℂ)) =
      if j = k then F (zSeq k + (m : ℂ)) else 0 := by
  classical
  split_ifs with hjk
  · subst hjk; unfold cylinderWeierstrassLagrangeTerm
    exact dite_eq_left_iff.mpr fun hnot ↦ absurd ⟨m, rfl⟩ hnot
  · have hZ' := isUniformlyCloseToStripLattice_def _ _ _ ▸ hZ
    have hnot : ∀ m' : ℤ, zSeq k + (m : ℂ) ≠ zSeq j + (m' : ℂ) := fun m' heq ↦ by
      have h1 := (hZ'.2.2 k).1; have h2 := (hZ'.2.2 j).1
      have hre : ((m' - m : ℤ) : ℝ) = (zSeq k).re - (zSeq j).re := by
        have hre' := congrArg Complex.re heq; simp only [add_re, intCast_re] at hre'
        push_cast; linarith
      have hm0 : m' - m = 0 := by
        have : (-1 : ℤ) < m' - m ∧ m' - m < (1 : ℤ) :=
          ⟨by exact_mod_cast (by linarith [h1.1, h2.2, hre] : (-1 : ℝ) < ((m' - m : ℤ) : ℝ)),
           by exact_mod_cast (by linarith [h1.2, h2.1, hre] : ((m' - m : ℤ) : ℝ) < 1)⟩; omega
      have hmj : m' = m := by omega
      subst hmj; exact hjk (hinj (add_right_cancel heq)).symm
    rw [cylinderWeierstrassLagrangeTerm_of_not_mem α β zSeq F hnot,
      (cylinderWeierstrassProd_eq_zero_iff hZ (zSeq k + (m : ℂ))).mpr
        (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, m, rfl⟩)]
    simp

/-- General-`ν` cylindrical Lagrange term using the twisted Weierstrass product
`G_ν = cylinderWeierstrassQuasiProd β ν zSeq` (`L1257`–`L1260` of `arXiv:2412.21094v2`). -/
def cylinderWeierstrassQuasiLagrangeTerm (α β ν : ℝ) (zSeq : ℤ → ℂ) (F : ℂ → ℂ)
    (k : ℤ) (z : ℂ) : ℂ := by
  classical
  exact if _ : ∃ m : ℤ, z = zSeq k + (m : ℂ) then
    F z
  else
    2 * Real.pi * Complex.I * F (zSeq k) *
      Complex.exp (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2) *
      (cylinderWeierstrassQuasiProd β ν zSeq z *
        Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
      (deriv (cylinderWeierstrassQuasiProd β ν zSeq) (zSeq k) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))))

/-- Off the integer translates `{zSeq k + m : m ∈ ℤ}`, `cylinderWeierstrassQuasiLagrangeTerm` has
the explicit quotient formula with `G_ν = cylinderWeierstrassQuasiProd β ν zSeq`. -/
theorem cylinderWeierstrassQuasiLagrangeTerm_of_not_mem (α β ν : ℝ) (zSeq : ℤ → ℂ)
    (F : ℂ → ℂ) {k : ℤ} {z : ℂ} (hz : ∀ m : ℤ, z ≠ zSeq k + (m : ℂ)) :
    cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z =
      2 * Real.pi * Complex.I * F (zSeq k) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2) *
        (cylinderWeierstrassQuasiProd β ν zSeq z *
          Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) /
        (deriv (cylinderWeierstrassQuasiProd β ν zSeq) (zSeq k) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)))) := by
  classical
  unfold cylinderWeierstrassQuasiLagrangeTerm
  exact dite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ absurd hm (hz m)

/-- Exact identity relating `cylinderWeierstrassQuasiLagrangeTerm` for parameter `ν` to the
untwisted `cylinderWeierstrassLagrangeTerm` applied to `w ↦ exp (-2π i ν w) * F w`. -/
theorem cylinderWeierstrassQuasiLagrangeTerm_eq_exp_mul {α β ν Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q zSeq) (F : ℂ → ℂ) (k : ℤ) (z : ℂ) :
    cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F k z =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * z) *
        cylinderWeierstrassLagrangeTerm α β zSeq
          (fun w : ℂ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (ν : ℂ) * w)) * F w) k z := by
  classical
  by_cases hnode : ∃ m : ℤ, z = zSeq k + (m : ℂ)
  · unfold cylinderWeierstrassQuasiLagrangeTerm cylinderWeierstrassLagrangeTerm
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hnode h, dite_eq_left_iff.mpr fun h ↦ absurd hnode h]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · push Not at hnode
    rw [cylinderWeierstrassQuasiLagrangeTerm_of_not_mem α β ν zSeq F hnode,
      cylinderWeierstrassLagrangeTerm_of_not_mem α β zSeq _ hnode,
      cylinderWeierstrassQuasiProd_def, deriv_cylinderWeierstrassQuasiProd_at_node ν hZ k]
    by_cases hGd0 : deriv (cylinderWeierstrassProd β zSeq) (zSeq k) = 0
    · simp [hGd0]
    · by_cases h10 : 1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) = 0
      · simp [h10]
      · have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * zSeq k) ≠ 0 :=
          Complex.exp_ne_zero _
        rw [Complex.exp_neg]
        field_simp [hexp1, hGd0, h10]

/-- At `ν = 0`, `cylinderWeierstrassQuasiLagrangeTerm` reduces definitionally to
`cylinderWeierstrassLagrangeTerm`. -/
@[simp] theorem cylinderWeierstrassQuasiLagrangeTerm_zero (α β : ℝ) (zSeq : ℤ → ℂ)
    (F : ℂ → ℂ) (k : ℤ) (z : ℂ) :
    cylinderWeierstrassQuasiLagrangeTerm α β 0 zSeq F k z =
      cylinderWeierstrassLagrangeTerm α β zSeq F k z := by
  classical
  by_cases hnode : ∃ m : ℤ, z = zSeq k + (m : ℂ)
  · unfold cylinderWeierstrassQuasiLagrangeTerm cylinderWeierstrassLagrangeTerm
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hnode h, dite_eq_left_iff.mpr fun h ↦ absurd hnode h]
  · push Not at hnode
    rw [cylinderWeierstrassQuasiLagrangeTerm_of_not_mem α β 0 zSeq F hnode,
      cylinderWeierstrassLagrangeTerm_of_not_mem α β zSeq F hnode,
      cylinderWeierstrassQuasiProd_zero,
      show cylinderWeierstrassQuasiProd β 0 zSeq = cylinderWeierstrassProd β zSeq from
        funext (cylinderWeierstrassQuasiProd_zero β zSeq)]

/-- Value of `cylinderWeierstrassQuasiLagrangeTerm` at an integer translate `zSeq k + m` of a
node. -/
lemma cylinderWeierstrassQuasiLagrangeTerm_eq_at_node {α β ν Q : ℝ}
    {zSeq : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q zSeq)
    (hinj : Function.Injective zSeq) (F : ℂ → ℂ) (k j : ℤ) (m : ℤ) :
    cylinderWeierstrassQuasiLagrangeTerm α β ν zSeq F j (zSeq k + (m : ℂ)) =
      if j = k then F (zSeq k + (m : ℂ)) else 0 := by
  rw [cylinderWeierstrassQuasiLagrangeTerm_eq_exp_mul hZ,
    cylinderWeierstrassLagrangeTerm_eq_at_node (α := α) hZ hinj _ k j m]
  split_ifs with hjk
  · rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rw [mul_zero]

/-- Removable singularity after subtracting the simple-pole principal part `Num p / Den' p`. -/
lemma differentiableAt_div_sub_residue_of_deriv_ne_zero {Num Den : ℂ → ℂ}
    (hNum : Differentiable ℂ Num) (hDen : Differentiable ℂ Den) {p : ℂ}
    (hDen0 : Den p = 0) (hDen' : deriv Den p ≠ 0) :
    ∃ v : ℂ, DifferentiableAt ℂ
      (Function.update (fun w : ℂ ↦ Num w / Den w - (Num p / deriv Den p) * (w - p)⁻¹) p v) p := by
  let D₁ : ℂ → ℂ := dslope Den p
  have hD₁_diff : Differentiable ℂ D₁ :=
    differentiableOn_univ.mp ((differentiableOn_dslope Filter.univ_mem).mpr hDen.differentiableOn)
  have hD₁p : D₁ p = deriv Den p := dslope_same Den p
  have hD₁p_ne : D₁ p ≠ 0 := hD₁p ▸ hDen'
  let H : ℂ → ℂ := fun w ↦ Num w - (Num p / D₁ p) * D₁ w
  have hH_diff : Differentiable ℂ H := hNum.sub (hD₁_diff.const_mul _)
  have hHp : H p = 0 := by dsimp [H]; rw [div_mul_cancel₀ _ hD₁p_ne, sub_self]
  have hdH_diff : Differentiable ℂ (dslope H p) :=
    differentiableOn_univ.mp ((differentiableOn_dslope Filter.univ_mem).mpr
      hH_diff.differentiableOn)
  refine ⟨dslope H p p / D₁ p,
    ((hdH_diff p).div (hD₁_diff p) hD₁p_ne).congr_of_eventuallyEq ?_⟩
  filter_upwards [(hD₁_diff.continuous.isOpen_preimage _ isOpen_ne).mem_nhds hD₁p_ne] with w hw
  by_cases hwp : w = p
  · subst hwp; simp [Function.update_self]
  · simp only [Function.update_of_ne hwp]
    have hDen_eq : Den w = (w - p) * D₁ w := by
      have h1 := sub_smul_dslope Den p w; rw [hDen0, sub_zero, smul_eq_mul] at h1; exact h1.symm
    have hdH_eq : dslope H p w = (w - p)⁻¹ * (Num w - (Num p / D₁ p) * D₁ w) := by
      rw [dslope_of_ne H hwp, slope_def_field, hHp, sub_zero, div_eq_inv_mul]
    rw [Pi.div_apply, hdH_eq, hDen_eq, hD₁p]
    have hwp_ne : w - p ≠ 0 := sub_ne_zero.mpr hwp
    have hD₁w_ne : D₁ w ≠ 0 := hw
    field_simp [hwp_ne, hD₁w_ne]

/-- Residue theorem on a rectangular contour `[a, b] × [c, d]` for simple poles in `S`. -/
lemma integral_boundary_rect_eq_two_pi_I_mul_sum_residues {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (S : Finset ℂ)
    (hS : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (R Φ : ℂ → ℂ)
    (hΦ_diff : ∀ w ∈ (Icc a b) ×ℂ (Icc c d), w ∉ S → DifferentiableAt ℂ Φ w)
    (hΦ_pole : ∀ p ∈ S, ∃ v : ℂ, DifferentiableAt ℂ
      (Function.update (fun w : ℂ ↦ Φ w - R p * (w - p)⁻¹) p v) p) :
    (∫ x : ℝ in a..b, Φ (x + c * I)) - (∫ x : ℝ in a..b, Φ (x + d * I)) +
      I * (∫ y : ℝ in c..d, Φ (b + y * I)) -
      I * (∫ y : ℝ in c..d, Φ (a + y * I)) =
      (∑ p ∈ S, R p) * (2 * Real.pi * Complex.I) := by
  classical
  let Ψ : ℂ → ℂ := fun w ↦
    if h : w ∈ S then
      (Classical.choose (hΦ_pole w h)) - ∑ q ∈ S.erase w, R q * (w - q)⁻¹
    else
      Φ w - ∑ q ∈ S, R q * (w - q)⁻¹
  have hΨ_off : ∀ w ∉ S, Ψ w = Φ w - ∑ q ∈ S, R q * (w - q)⁻¹ := fun w hw ↦
    dite_eq_right_iff.mpr fun h ↦ absurd h hw
  have hΨ_diff : DifferentiableOn ℂ Ψ (Set.uIcc (a + c * I).re (b + d * I).re ×ℂ
      Set.uIcc (a + c * I).im (b + d * I).im) := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, zero_add, add_im, mul_im, Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
    intro w hw
    by_cases hwS : w ∈ S
    · have hS_open : (S.erase w : Set ℂ)ᶜ ∈ 𝓝 w :=
        (S.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hev : Ψ =ᶠ[𝓝 w] fun u : ℂ ↦
          Function.update (fun z : ℂ ↦ Φ z - R w * (z - w)⁻¹) w
            (Classical.choose (hΦ_pole w hwS)) u -
            ∑ q ∈ S.erase w, R q * (u - q)⁻¹ := by
        filter_upwards [hS_open] with u hu
        by_cases huw : u = w
        · subst huw; simp [Ψ, hwS]
        · have huS : u ∉ S := fun hmem ↦ hu (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huw, hmem⟩))
          rw [hΨ_off u huS, Function.update_of_ne huw, ← Finset.add_sum_erase S _ hwS]; ring
      have hsum_diff : DifferentiableAt ℂ (fun u : ℂ ↦ ∑ q ∈ S.erase w, R q * (u - q)⁻¹) w := by
        refine DifferentiableAt.fun_sum fun q hq ↦ ?_
        exact ((differentiableAt_id.sub (differentiableAt_const q)).inv
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)).const_mul _
      exact ((Classical.choose_spec (hΦ_pole w hwS)).sub hsum_diff).congr_of_eventuallyEq hev
        |>.differentiableWithinAt
    · have hS_open : (S : Set ℂ)ᶜ ∈ 𝓝 w := S.finite_toSet.isClosed.isOpen_compl.mem_nhds hwS
      have hev : Ψ =ᶠ[𝓝 w] fun u : ℂ ↦ Φ u - ∑ q ∈ S, R q * (u - q)⁻¹ := by
        filter_upwards [hS_open] with u hu; exact hΨ_off u hu
      have hsum_diff : DifferentiableAt ℂ (fun u : ℂ ↦ ∑ q ∈ S, R q * (u - q)⁻¹) w := by
        refine DifferentiableAt.fun_sum fun q hq ↦ ?_
        exact ((differentiableAt_id.sub (differentiableAt_const q)).inv
          (sub_ne_zero.mpr fun h ↦ hwS (by dsimp at h; exact h ▸ hq))).const_mul _
      exact ((hΦ_diff w hw hwS).sub hsum_diff).congr_of_eventuallyEq hev |>.differentiableWithinAt
  have hΨ0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Ψ (a + c * I) (b + d * I)
    hΨ_diff
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, zero_add, add_im, mul_im] at hΨ0
  have hnot_horiz_c : ∀ x : ℝ, (x : ℂ) + (c : ℂ) * I ∉ S := fun x hx ↦
    (hS _ hx).2.2.1.ne (by simp)
  have hnot_horiz_d : ∀ x : ℝ, (x : ℂ) + (d : ℂ) * I ∉ S := fun x hx ↦
    (hS _ hx).2.2.2.ne (by simp)
  have hnot_vert_b : ∀ y : ℝ, (b : ℂ) + (y : ℂ) * I ∉ S := fun y hy ↦
    (hS _ hy).2.1.ne (by simp)
  have hnot_vert_a : ∀ y : ℝ, (a : ℂ) + (y : ℂ) * I ∉ S := fun y hy ↦
    (hS _ hy).1.ne (by simp)
  have hcont_inv_h : ∀ y₀ : ℝ, (∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I ∉ S) →
      ∀ q ∈ S, IntervalIntegrable (fun x : ℝ ↦ R q * ((x : ℂ) + (y₀ : ℂ) * I - q)⁻¹) volume a b :=
    fun y₀ hnot q hq ↦ (continuous_const.mul
      (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun x h0 ↦ by
        apply hnot x; convert hq using 1; exact sub_eq_zero.mp h0)).continuousOn.intervalIntegrable
  have hcont_inv_v : ∀ x₀ : ℝ, (∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I ∉ S) →
      ∀ q ∈ S, IntervalIntegrable (fun y : ℝ ↦ R q * ((x₀ : ℂ) + (y : ℂ) * I - q)⁻¹) volume c d :=
    fun x₀ hnot q hq ↦ (continuous_const.mul
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).inv₀ fun y h0 ↦ by
        apply hnot y; convert hq using 1; exact sub_eq_zero.mp h0)).continuousOn.intervalIntegrable
  have hsum_h : ∀ y₀ : ℝ, (∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I ∉ S) →
      IntervalIntegrable (fun x : ℝ ↦ ∑ q ∈ S, R q * ((x : ℂ) + (y₀ : ℂ) * I - q)⁻¹) volume a b :=
    fun y₀ hnot ↦ by
      have h1 : (fun x : ℝ ↦ ∑ q ∈ S, R q * ((x : ℂ) + (y₀ : ℂ) * I - q)⁻¹) =
          ∑ q ∈ S, fun x : ℝ ↦ R q * ((x : ℂ) + (y₀ : ℂ) * I - q)⁻¹ := by ext x; simp
      rw [h1]; exact IntervalIntegrable.sum S (hcont_inv_h y₀ hnot)
  have hsum_v : ∀ x₀ : ℝ, (∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I ∉ S) →
      IntervalIntegrable (fun y : ℝ ↦ ∑ q ∈ S, R q * ((x₀ : ℂ) + (y : ℂ) * I - q)⁻¹) volume c d :=
    fun x₀ hnot ↦ by
      have h1 : (fun y : ℝ ↦ ∑ q ∈ S, R q * ((x₀ : ℂ) + (y : ℂ) * I - q)⁻¹) =
          ∑ q ∈ S, fun y : ℝ ↦ R q * ((x₀ : ℂ) + (y : ℂ) * I - q)⁻¹ := by ext y; simp
      rw [h1]; exact IntervalIntegrable.sum S (hcont_inv_v x₀ hnot)
  have hint_Φ_hc : IntervalIntegrable (fun x : ℝ ↦ Φ (x + c * I)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx
    exact ContinuousAt.comp_continuousWithinAt (g := Φ)
      (f := fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * I)
      (hΦ_diff _ ⟨by simpa using hx, by simpa using left_mem_Icc.mpr hcd.le⟩
        (hnot_horiz_c x)).continuousAt
      (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
  have hint_Φ_hd : IntervalIntegrable (fun x : ℝ ↦ Φ (x + d * I)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx
    exact ContinuousAt.comp_continuousWithinAt (g := Φ)
      (f := fun x : ℝ ↦ (x : ℂ) + (d : ℂ) * I)
      (hΦ_diff _ ⟨by simpa using hx, by simpa using right_mem_Icc.mpr hcd.le⟩
        (hnot_horiz_d x)).continuousAt
      (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
  have hint_Φ_vb : IntervalIntegrable (fun y : ℝ ↦ Φ (b + y * I)) volume c d := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    rw [Set.uIcc_of_le hcd.le] at hy
    exact ContinuousAt.comp_continuousWithinAt (g := Φ)
      (f := fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * I)
      (hΦ_diff _ ⟨by simpa using right_mem_Icc.mpr hab.le, by simpa using hy⟩
        (hnot_vert_b y)).continuousAt
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
  have hint_Φ_va : IntervalIntegrable (fun y : ℝ ↦ Φ (a + y * I)) volume c d := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    rw [Set.uIcc_of_le hcd.le] at hy
    exact ContinuousAt.comp_continuousWithinAt (g := Φ)
      (f := fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I)
      (hΦ_diff _ ⟨by simpa using left_mem_Icc.mpr hab.le, by simpa using hy⟩
        (hnot_vert_a y)).continuousAt
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
  have hint_sum : ∀ (s : Finset ℂ) {u v : ℝ} (f : ℂ → ℝ → ℂ),
      (∀ q ∈ s, IntervalIntegrable (f q) volume u v) →
      (∫ t : ℝ in u..v, ∑ q ∈ s, f q t) = ∑ q ∈ s, ∫ t : ℝ in u..v, f q t := by
    intro s u v f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s' hqs ih =>
      simp only [Finset.sum_insert hqs]
      rw [intervalIntegral.integral_add (hf q (Finset.mem_insert_self q s'))
        (by
          have h1 : (fun t : ℝ ↦ ∑ x ∈ s', f x t) = ∑ x ∈ s', f x := by ext t; simp
          rw [h1]; exact IntervalIntegrable.sum s' fun x hx ↦
            hf x (Finset.mem_insert_of_mem hx)),
        ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]
  simp_rw [hΨ_off _ (hnot_horiz_c _), hΨ_off _ (hnot_horiz_d _),
    hΨ_off _ (hnot_vert_b _), hΨ_off _ (hnot_vert_a _)] at hΨ0
  rw [intervalIntegral.integral_sub hint_Φ_hc (hsum_h c hnot_horiz_c),
    intervalIntegral.integral_sub hint_Φ_hd (hsum_h d hnot_horiz_d),
    intervalIntegral.integral_sub hint_Φ_vb (hsum_v b hnot_vert_b),
    intervalIntegral.integral_sub hint_Φ_va (hsum_v a hnot_vert_a),
    hint_sum S (fun q x ↦ R q * ((x : ℂ) + (c : ℂ) * I - q)⁻¹) (hcont_inv_h c hnot_horiz_c),
    hint_sum S (fun q x ↦ R q * ((x : ℂ) + (d : ℂ) * I - q)⁻¹) (hcont_inv_h d hnot_horiz_d),
    hint_sum S (fun q y ↦ R q * ((b : ℂ) + (y : ℂ) * I - q)⁻¹) (hcont_inv_v b hnot_vert_b),
    hint_sum S (fun q y ↦ R q * ((a : ℂ) + (y : ℂ) * I - q)⁻¹) (hcont_inv_v a hnot_vert_a),
    smul_eq_mul, smul_eq_mul] at hΨ0
  have hpole_sum :
      (∑ p ∈ S, ∫ x : ℝ in a..b, R p * ((x : ℂ) + (c : ℂ) * I - p)⁻¹) -
        (∑ p ∈ S, ∫ x : ℝ in a..b, R p * ((x : ℂ) + (d : ℂ) * I - p)⁻¹) +
        I * (∑ p ∈ S, ∫ y : ℝ in c..d, R p * ((b : ℂ) + (y : ℂ) * I - p)⁻¹) -
        I * (∑ p ∈ S, ∫ y : ℝ in c..d, R p * ((a : ℂ) + (y : ℂ) * I - p)⁻¹) =
      (∑ p ∈ S, R p) * (2 * Real.pi * Complex.I) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨ha, hb, hc, hd⟩ := hS p hp
    simp_rw [intervalIntegral.integral_const_mul]
    have hrect := Complex.integral_boundary_rect_inv_sub ha hb hc hd
    linear_combination R p * hrect
  linear_combination hΨ0 + hpole_sum

/-- Residue of `Num / Den` at the shifted evaluation point `z_shift = z - ⌊z.re - x₀⌋`. -/
lemma weierstrass_residue_at_z_shift {α β Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q zSeq) {F : ℂ → ℂ}
    (hF_qp : IsCylinderQuasiPeriodic α 0 F) {z : ℂ}
    (hGz_ne : cylinderWeierstrassProd β zSeq z ≠ 0) (x₀ : ℝ) :
    let Num : ℂ → ℂ := fun w ↦ F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)
    let Den : ℂ → ℂ := fun w ↦
      cylinderWeierstrassProd β zSeq w * (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)
    let z_shift : ℂ := z + ((-⌊z.re - x₀⌋ : ℤ) : ℂ)
    (Num z_shift / deriv Den z_shift) * (2 * Real.pi * Complex.I) =
      F z / (cylinderWeierstrassProd β zSeq z *
        Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)) := by
  intro Num Den z_shift
  have hG_diff := differentiable_cylinderWeierstrassProd hZ
  have hG_qp := isCylinderQuasiPeriodic_cylinderWeierstrassProd hZ
  let m_z : ℤ := -⌊z.re - x₀⌋
  have hF_m : F z_shift =
      Complex.exp ((α / 2 : ℂ) * (m_z : ℂ) ^ 2 + (α : ℂ) * z * (m_z : ℂ)) * F z := by
    simpa [z_shift, m_z] using hF_qp z m_z
  have hG_m : cylinderWeierstrassProd β zSeq z_shift =
      Complex.exp ((β / 2 : ℂ) * (m_z : ℂ) ^ 2 + (β : ℂ) * z * (m_z : ℂ)) *
        cylinderWeierstrassProd β zSeq z := by
    simpa [z_shift, m_z] using hG_qp z m_z
  have hderiv_Den_z : deriv Den z_shift =
      cylinderWeierstrassProd β zSeq z_shift * (2 * Real.pi * Complex.I) := by
    have hd1 := (hG_diff z_shift).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)
        (2 * Real.pi * Complex.I) z_shift := by
      have hexp := (Complex.hasDerivAt_exp _).comp z_shift
        (((hasDerivAt_id z_shift).sub_const z).const_mul (2 * (Real.pi : ℂ) * Complex.I))
      dsimp only [Function.comp_def, id_eq] at hexp
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (z_shift - z)) = 1 := by
        dsimp [z_shift]; rw [add_sub_cancel_left,
          mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, one_mul, mul_one] at hexp; exact hexp.sub_const 1
    have hprod := hd1.mul hd2
    have hexp0 : Complex.exp (2 * Real.pi * Complex.I * (z_shift - z)) - 1 = 0 := by
      dsimp [z_shift]; rw [add_sub_cancel_left,
        mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_int_mul_two_pi_mul_I, sub_self]
    refine hprod.deriv.trans ?_
    rw [hexp0, mul_zero, zero_add]
  have hexp_shift : Complex.exp (((β - α : ℝ) : ℂ) / 2 * z_shift ^ 2) =
      Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_z : ℂ) ^ 2 +
        ((β - α : ℝ) : ℂ) * z * (m_z : ℂ)) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * z ^ 2) := by
    rw [← Complex.exp_add]; congr 1; dsimp [z_shift, m_z]; push_cast; ring
  have hquad_cancel : Complex.exp ((α / 2 : ℂ) * (m_z : ℂ) ^ 2 + (α : ℂ) * z * (m_z : ℂ)) *
      Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_z : ℂ) ^ 2 +
        ((β - α : ℝ) : ℂ) * z * (m_z : ℂ)) =
      Complex.exp ((β / 2 : ℂ) * (m_z : ℂ) ^ 2 + (β : ℂ) * z * (m_z : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hinv_exp : Complex.exp (((β - α : ℝ) : ℂ) / 2 * z ^ 2) =
      (Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  dsimp [Num]; rw [hderiv_Den_z, hF_m, hG_m, hexp_shift, hinv_exp]
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hexp_ne1 : Complex.exp ((β / 2 : ℂ) * (m_z : ℂ) ^ 2 + (β : ℂ) * z * (m_z : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hexp_ne2 : Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2) ≠ 0 :=
    Complex.exp_ne_zero _
  calc ((Complex.exp ((α / 2 : ℂ) * (m_z : ℂ) ^ 2 + (α : ℂ) * z * (m_z : ℂ)) * F z) *
          (Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_z : ℂ) ^ 2 +
            ((β - α : ℝ) : ℂ) * z * (m_z : ℂ)) *
            (Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2))⁻¹)) /
        ((Complex.exp ((β / 2 : ℂ) * (m_z : ℂ) ^ 2 + (β : ℂ) * z * (m_z : ℂ)) *
          cylinderWeierstrassProd β zSeq z) * (2 * Real.pi * Complex.I)) *
        (2 * Real.pi * Complex.I)
      = ((Complex.exp ((β / 2 : ℂ) * (m_z : ℂ) ^ 2 + (β : ℂ) * z * (m_z : ℂ)) * F z) *
          (Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2))⁻¹) /
        ((Complex.exp ((β / 2 : ℂ) * (m_z : ℂ) ^ 2 + (β : ℂ) * z * (m_z : ℂ)) *
          cylinderWeierstrassProd β zSeq z) * (2 * Real.pi * Complex.I)) *
        (2 * Real.pi * Complex.I) := by
        congr 2
        calc (Complex.exp ((α / 2 : ℂ) * (m_z : ℂ) ^ 2 + (α : ℂ) * z * (m_z : ℂ)) * F z) *
              (Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_z : ℂ) ^ 2 +
                ((β - α : ℝ) : ℂ) * z * (m_z : ℂ)) *
                (Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2))⁻¹)
            = ((Complex.exp ((α / 2 : ℂ) * (m_z : ℂ) ^ 2 + (α : ℂ) * z * (m_z : ℂ)) *
                Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_z : ℂ) ^ 2 +
                  ((β - α : ℝ) : ℂ) * z * (m_z : ℂ))) * F z) *
                (Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2))⁻¹ := by ring
          _ = (Complex.exp ((β / 2 : ℂ) * (m_z : ℂ) ^ 2 + (β : ℂ) * z * (m_z : ℂ)) * F z) *
                (Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2))⁻¹ := by
                rw [hquad_cancel]
    _ = _ := by field_simp [h2pi_ne, hexp_ne1, hexp_ne2, hGz_ne]

/-- Residue of `Num / Den` at the shifted node `shiftZ_k = zSeq k - ⌊(zSeq k).re - x₀⌋`. -/
lemma weierstrass_residue_at_node_shift {α β Q : ℝ} {zSeq : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q zSeq) {F : ℂ → ℂ}
    (hF_qp : IsCylinderQuasiPeriodic α 0 F) {z : ℂ}
    (hGz_ne : cylinderWeierstrassProd β zSeq z ≠ 0)
    (hz_not_node : ∀ k m : ℤ, z ≠ zSeq k + (m : ℂ))
    (x₀ : ℝ) (k : ℤ) (hGd_ne : deriv (cylinderWeierstrassProd β zSeq) (zSeq k) ≠ 0) :
    let Num : ℂ → ℂ := fun w ↦ F w * Complex.exp (((β - α : ℝ) : ℂ) / 2 * w ^ 2)
    let Den : ℂ → ℂ := fun w ↦
      cylinderWeierstrassProd β zSeq w * (Complex.exp (2 * Real.pi * Complex.I * (w - z)) - 1)
    let shiftZ_k : ℂ := zSeq k + ((-⌊(zSeq k).re - x₀⌋ : ℤ) : ℂ)
    (Num shiftZ_k / deriv Den shiftZ_k) * (2 * Real.pi * Complex.I) =
      -(cylinderWeierstrassLagrangeTerm α β zSeq F k z /
        (cylinderWeierstrassProd β zSeq z *
          Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2))) := by
  intro Num Den shiftZ_k
  have hG_diff := differentiable_cylinderWeierstrassProd hZ
  have hG_qp := isCylinderQuasiPeriodic_cylinderWeierstrassProd hZ
  let m_k : ℤ := -⌊(zSeq k).re - x₀⌋
  have hF_m : F shiftZ_k =
      Complex.exp ((α / 2 : ℂ) * (m_k : ℂ) ^ 2 + (α : ℂ) * zSeq k * (m_k : ℂ)) * F (zSeq k) := by
    simpa [shiftZ_k, m_k] using hF_qp (zSeq k) m_k
  have hderiv_Den_k : deriv Den shiftZ_k =
      (Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * zSeq k * (m_k : ℂ)) *
        deriv (cylinderWeierstrassProd β zSeq) (zSeq k)) *
        (Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) - 1) := by
    have hd1 := (hG_diff shiftZ_k).hasDerivAt
    have hd2 := ((Complex.hasDerivAt_exp _).comp shiftZ_k
      (((hasDerivAt_id shiftZ_k).sub_const z).const_mul
        (2 * (Real.pi : ℂ) * Complex.I))).sub_const 1
    have hprod := hd1.mul hd2
    dsimp only [Function.comp_def, id_eq] at hprod
    have hG_shift0 : cylinderWeierstrassProd β zSeq shiftZ_k = 0 :=
      (cylinderWeierstrassProd_eq_zero_iff hZ shiftZ_k).mpr
        (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, m_k, rfl⟩)
    rw [hG_shift0, zero_mul, add_zero] at hprod
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (shiftZ_k - z)) =
        Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) := by
      dsimp [shiftZ_k]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (zSeq k + ((m_k : ℤ) : ℂ) - z) =
          2 * Real.pi * Complex.I * (zSeq k - z) +
            (m_k : ℤ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hshift_eq : (fun w : ℂ ↦ cylinderWeierstrassProd β zSeq (w + (m_k : ℂ))) =
        fun w : ℂ ↦ Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * w * (m_k : ℂ)) *
          cylinderWeierstrassProd β zSeq w := funext fun w ↦ by simpa using hG_qp w m_k
    have hd_lhs : HasDerivAt (fun w : ℂ ↦ cylinderWeierstrassProd β zSeq (w + (m_k : ℂ)))
        (deriv (cylinderWeierstrassProd β zSeq) shiftZ_k) (zSeq k) := by
      have h1 := (hG_diff shiftZ_k).hasDerivAt.comp (zSeq k)
        ((hasDerivAt_id (zSeq k)).add_const (m_k : ℂ))
      rw [mul_one] at h1
      exact h1
    have hd_rhs : HasDerivAt
        (fun w : ℂ ↦ Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * w * (m_k : ℂ)) *
          cylinderWeierstrassProd β zSeq w)
        (Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * zSeq k * (m_k : ℂ)) *
          deriv (cylinderWeierstrassProd β zSeq) (zSeq k)) (zSeq k) := by
      have h1 := ((Complex.hasDerivAt_exp _).comp (zSeq k)
        ((((hasDerivAt_id (zSeq k)).const_mul (β : ℂ)).mul_const (m_k : ℂ)).const_add
          ((β / 2 : ℂ) * (m_k : ℂ) ^ 2))).mul (hG_diff (zSeq k)).hasDerivAt
      rw [(cylinderWeierstrassProd_eq_zero_iff hZ (zSeq k)).mpr
        (mem_cylinderLift_iff.mpr ⟨zSeq k, Set.mem_range_self k, 0, by simp⟩)] at h1
      simp only [mul_zero, zero_add] at h1
      exact h1
    rw [hshift_eq] at hd_lhs
    dsimp [Den]
    refine hprod.deriv.trans ?_
    rw [hexp_eq, hd_lhs.unique hd_rhs]
  have hexp_shift : Complex.exp (((β - α : ℝ) : ℂ) / 2 * shiftZ_k ^ 2) =
      Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_k : ℂ) ^ 2 +
        ((β - α : ℝ) : ℂ) * zSeq k * (m_k : ℂ)) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2) := by
    rw [← Complex.exp_add]; congr 1; dsimp [shiftZ_k, m_k]; push_cast; ring
  have hquad_cancel : Complex.exp ((α / 2 : ℂ) * (m_k : ℂ) ^ 2 + (α : ℂ) * zSeq k * (m_k : ℂ)) *
      Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_k : ℂ) ^ 2 +
        ((β - α : ℝ) : ℂ) * zSeq k * (m_k : ℂ)) =
      Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * zSeq k * (m_k : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_ne1 : Complex.exp ((β / 2 : ℂ) * (m_k : ℂ) ^ 2 + (β : ℂ) * zSeq k * (m_k : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hexp_ne2 : Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2) ≠ 0 :=
    Complex.exp_ne_zero _
  have h1sub_ne : 1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) ≠ 0 := by
    rw [sub_ne_zero, ne_eq, eq_comm, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
    have h1 : zSeq k - z = (n : ℂ) := mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
      (by linear_combination hn)
    exact hz_not_node k (-n) (by push_cast; linear_combination -h1)
  dsimp [Num]
  rw [cylinderWeierstrassLagrangeTerm_of_not_mem α β zSeq F (hz_not_node k),
    hderiv_Den_k, hF_m, hexp_shift,
    show Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)) - 1 =
      -(1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))) by ring,
    show (Complex.exp ((α / 2 : ℂ) * (m_k : ℂ) ^ 2 + (α : ℂ) * zSeq k * (m_k : ℂ)) * F (zSeq k)) *
        (Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_k : ℂ) ^ 2 +
          ((β - α : ℝ) : ℂ) * zSeq k * (m_k : ℂ)) *
          Complex.exp (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2)) =
      ((Complex.exp ((α / 2 : ℂ) * (m_k : ℂ) ^ 2 + (α : ℂ) * zSeq k * (m_k : ℂ)) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * (m_k : ℂ) ^ 2 +
          ((β - α : ℝ) : ℂ) * zSeq k * (m_k : ℂ))) * F (zSeq k)) *
        Complex.exp (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2) by ring,
    hquad_cancel]
  field_simp [hexp_ne1, hexp_ne2, hGz_ne, hGd_ne, h1sub_ne]

/-- Gaussian decay estimate on `cylinderWeierstrassLagrangeTerm` when
`1 ≤ |(zSeq k).im| - |z.im|`, allowing an extra vertical exponential factor `exp (γ_F |w.im|)`. -/
lemma lagrangeTerm_far_norm_le {α β C_F c₁_d γ_d γ_F : ℝ} (_hαβ : α < β) (_hCF : 0 ≤ C_F)
    (hc₁_d : 0 < c₁_d) {zSeq : ℤ → ℂ}
    (hGd_lo : ∀ n : ℤ, c₁_d * Real.exp (-γ_d * |(zSeq n).im|) ≤
      ‖deriv (cylinderWeierstrassProd β zSeq) (zSeq n)‖ * Real.exp (-(β / 2) * ‖zSeq n‖ ^ 2))
    {F : ℂ → ℂ}
    (hF_le : ∀ w : ℂ, ‖F w‖ ≤ C_F * Real.exp ((α / 2) * ‖w‖ ^ 2 + γ_F * |w.im|))
    {z : ℂ} {k : ℤ} (hfar : 1 ≤ |(zSeq k).im| - |z.im|) :
    ‖cylinderWeierstrassLagrangeTerm α β zSeq F k z‖ ≤
      (2 * Real.pi * C_F *
        ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ /
        (c₁_d * (1 - Real.exp (-2 * Real.pi)))) *
        Real.exp (-(β - α) * (zSeq k).im ^ 2 + (γ_d + γ_F) * |(zSeq k).im|) := by
  have him_diff : 1 ≤ |(zSeq k - z).im| := by
    have : |(zSeq k).im| - |z.im| ≤ |(zSeq k).im - z.im| := abs_sub_abs_le_abs_sub _ _
    simpa [sub_im] using this.trans' hfar
  have hz_not : ∀ m : ℤ, z ≠ zSeq k + (m : ℂ) := fun m heq ↦ by
    have him_eq : z.im = (zSeq k).im := by simpa using congrArg Complex.im heq
    rw [sub_im, him_eq, sub_self, abs_zero] at him_diff; linarith
  rw [cylinderWeierstrassLagrangeTerm_of_not_mem α β zSeq F hz_not,
    norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_exp, norm_mul (deriv _ _)]
  have hre_zk : (((β - α : ℝ) : ℂ) / 2 * zSeq k ^ 2).re =
      ((β - α) / 2) * ((zSeq k).re ^ 2 - (zSeq k).im ^ 2) := by
    simp [sq, Complex.mul_re, Complex.mul_im]
  rw [hre_zk]
  have hGd_low : c₁_d * Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|) ≤
      ‖deriv (cylinderWeierstrassProd β zSeq) (zSeq k)‖ := by
    have h1 := hGd_lo k
    calc c₁_d * Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|)
        = (c₁_d * Real.exp (-γ_d * |(zSeq k).im|)) * Real.exp ((β / 2) * ‖zSeq k‖ ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ (‖deriv (cylinderWeierstrassProd β zSeq) (zSeq k)‖ *
            Real.exp (-(β / 2) * ‖zSeq k‖ ^ 2)) * Real.exp ((β / 2) * ‖zSeq k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = ‖deriv (cylinderWeierstrassProd β zSeq) (zSeq k)‖ := by
          rw [mul_assoc, ← Real.exp_add]; simp
  have h1sub_low : 1 - Real.exp (-2 * Real.pi) ≤
      ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖ := by
    rcases le_abs.mp him_diff with hp | hn
    · have hexp_le : ‖Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖ ≤
          Real.exp (-2 * Real.pi) := by
        rw [norm_cexp_two_pi_I_mul]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z)))
      rw [norm_one] at htri; linarith
    · have hexp_ge : Real.exp (2 * Real.pi) ≤
          ‖Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖ := by
        rw [norm_cexp_two_pi_I_mul]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have htri := norm_sub_norm_le (Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))) (1 : ℂ)
      rw [norm_one, norm_sub_rev] at htri
      have hpi2 : Real.exp (-2 * Real.pi) + Real.exp (2 * Real.pi) ≥ 2 := by
        linarith [Real.add_one_le_exp (-2 * Real.pi), Real.add_one_le_exp (2 * Real.pi)]
      linarith
  have hnum_up : ‖2 * (Real.pi : ℂ) * Complex.I‖ * ‖F (zSeq k)‖ *
      Real.exp (((β - α) / 2) * ((zSeq k).re ^ 2 - (zSeq k).im ^ 2)) *
      ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ ≤
      (2 * Real.pi * C_F *
        ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖) *
        Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - (β - α) * (zSeq k).im ^ 2 +
          γ_F * |(zSeq k).im|) := by
    have h2pi_norm : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [h2pi_norm]
    have hzk_sq : ‖zSeq k‖ ^ 2 = (zSeq k).re ^ 2 + (zSeq k).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hF_le (zSeq k)) (by positivity))
      (Real.exp_pos _).le) (norm_nonneg _)).trans_eq ?_
    rw [show 2 * Real.pi * (C_F * Real.exp ((α / 2) * ‖zSeq k‖ ^ 2 + γ_F * |(zSeq k).im|)) *
        Real.exp (((β - α) / 2) * ((zSeq k).re ^ 2 - (zSeq k).im ^ 2)) *
        ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ =
      (2 * Real.pi * C_F *
        ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖) *
        (Real.exp ((α / 2) * ‖zSeq k‖ ^ 2 + γ_F * |(zSeq k).im|) *
          Real.exp (((β - α) / 2) * ((zSeq k).re ^ 2 - (zSeq k).im ^ 2))) by ring,
      ← Real.exp_add]
    congr 2; nlinarith [hzk_sq]
  have hden_pos : 0 < (c₁_d * (1 - Real.exp (-2 * Real.pi))) *
      Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|) :=
    mul_pos (mul_pos hc₁_d (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))))
      (Real.exp_pos _)
  have hden_low : (c₁_d * (1 - Real.exp (-2 * Real.pi))) *
      Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|) ≤
      ‖deriv (cylinderWeierstrassProd β zSeq) (zSeq k)‖ *
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * (zSeq k - z))‖ := by
    calc (c₁_d * (1 - Real.exp (-2 * Real.pi))) *
          Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|)
        = (c₁_d * Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|)) *
            (1 - Real.exp (-2 * Real.pi)) := by ring
      _ ≤ _ := mul_le_mul hGd_low h1sub_low
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))) (by positivity)
  have h1exp_ne : 1 - Real.exp (-2 * Real.pi) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])).ne'
  have hexp_den_ne : Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|) ≠ 0 :=
    (Real.exp_pos _).ne'
  refine (div_le_div₀ (by positivity) hnum_up hden_pos hden_low).trans_eq ?_
  rw [show (2 * Real.pi * C_F *
        ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖) *
        Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - (β - α) * (zSeq k).im ^ 2 + γ_F * |(zSeq k).im|) /
        ((c₁_d * (1 - Real.exp (-2 * Real.pi))) *
          Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|)) =
      (2 * Real.pi * C_F *
        ‖cylinderWeierstrassProd β zSeq z * Complex.exp (-(((β - α : ℝ) : ℂ) / 2) * z ^ 2)‖ /
        (c₁_d * (1 - Real.exp (-2 * Real.pi)))) *
        (Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - (β - α) * (zSeq k).im ^ 2 + γ_F * |(zSeq k).im|) /
          Real.exp ((β / 2) * ‖zSeq k‖ ^ 2 - γ_d * |(zSeq k).im|)) by
      field_simp [hc₁_d.ne', h1exp_ne, hexp_den_ne],
    ← Real.exp_sub]
  congr 2; ring

/-- Comparison of `exp (-ε y² + γ |y|)` at `|y - δ k| ≤ Q` against shifted Gaussian decay. -/
lemma exp_neg_quad_im_le_shift {ε γ δ Q y : ℝ} {k : ℤ} (hε : 0 < ε) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (_hQ : 0 ≤ Q) (hy : |y - δ * (k : ℝ)| ≤ Q) :
    Real.exp (-ε * y ^ 2 + γ * |y|) ≤
      Real.exp (ε * Q ^ 2 + γ * Q) *
        Real.exp (-(ε / 2) * (0 - δ * (k : ℝ)) ^ 2 + γ * |0 - δ * (k : ℝ)|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have habs_le : |y| ≤ δ * |(k : ℝ)| + Q := by
    have := abs_sub_abs_le_abs_sub y (δ * (k : ℝ))
    rw [abs_mul, abs_of_pos hδ] at this; linarith only [hy, this]
  have hsq_le : (δ * |(k : ℝ)|) ^ 2 ≤ 2 * y ^ 2 + 2 * Q ^ 2 := by
    have h1 : δ * |(k : ℝ)| ≤ |y| + Q := by
      have := abs_sub_abs_le_abs_sub (δ * (k : ℝ)) y
      rw [abs_sub_comm, abs_mul, abs_of_pos hδ] at this; linarith only [hy, this]
    have h2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr h1
    nlinarith [sq_abs y, sq_nonneg (|y| - Q)]
  have h1 : (ε / 2) * (δ * |(k : ℝ)|) ^ 2 ≤ ε * y ^ 2 + ε * Q ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq_le (half_pos hε).le]
  have h2 : γ * |y| ≤ γ * (δ * |(k : ℝ)| + Q) := mul_le_mul_of_nonneg_left habs_le hγ
  simp only [zero_sub, neg_sq, abs_neg, abs_mul, abs_of_pos hδ]
  have hsq_k : (δ * (k : ℝ)) ^ 2 = (δ * |(k : ℝ)|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [hsq_k]; linarith only [h1, h2]

/-- Vanishing of horizontal contour integrals along `y = Y_pos N` and `y = Y_neg N` under
Gaussian decay. -/
lemma weierstrass_horiz_integral_tendsto {ε γ x₀ z_im : ℝ} (hε : 0 < ε) (_hγ : 0 ≤ γ)
    {Φ : ℂ → ℂ} {Y_pos Y_neg : ℕ → ℝ}
    (hY_pos_lo : ∀ N : ℕ, (N : ℝ) ≤ Y_pos N) (hY_pos_hi : ∀ N : ℕ, Y_pos N ≤ (N : ℝ) + 1)
    (hY_neg_lo : ∀ N : ℕ, -((N : ℝ) + 1) ≤ Y_neg N) (hY_neg_hi : ∀ N : ℕ, Y_neg N ≤ -(N : ℝ))
    {C_h : ℝ} (hCh_nn : 0 ≤ C_h)
    (hbd : ∀ (x y : ℝ), x ∈ Icc x₀ (x₀ + 1) → |z_im| + 1 ≤ |y| →
      (∀ N : ℕ, y = Y_pos N ∨ y = Y_neg N →
        ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ ≤ C_h * Real.exp (-ε * y ^ 2 + γ * |y|))) :
    Tendsto (fun N : ℕ ↦
      (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_neg N * I)) -
        (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_pos N * I))) atTop (𝓝 0) := by
  let N₀ : ℕ := Nat.ceil |z_im| + 2
  have hdec : Tendsto (fun N : ℕ ↦ 2 * C_h * Real.exp γ *
      Real.exp (-ε * (N : ℝ) ^ 2 + γ * (N : ℝ))) atTop (𝓝 0) := by
    have h0 := (summable_exp_neg_quad_nat (a := ε) (b := γ) hε).tendsto_atTop_zero
    simpa using h0.const_mul (2 * C_h * Real.exp γ)
  refine squeeze_zero_norm' ?_ hdec
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN_ge : |z_im| + 1 ≤ (N : ℝ) := by
    have := Nat.le_ceil |z_im|; have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    dsimp [N₀] at hN'; push_cast at hN'; linarith
  have hYpos_abs : |Y_pos N| = Y_pos N := abs_of_nonneg (le_trans (Nat.cast_nonneg N) (hY_pos_lo N))
  have hYneg_abs : |Y_neg N| = -Y_neg N :=
    abs_of_nonpos (by linarith [hY_neg_hi N, Nat.cast_nonneg (α := ℝ) N])
  have hYpos_sq : (N : ℝ) ^ 2 ≤ (Y_pos N) ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg N) (le_trans (Nat.cast_nonneg N) (hY_pos_lo N))).mpr (hY_pos_lo N)
  have hYneg_sq : (N : ℝ) ^ 2 ≤ (Y_neg N) ^ 2 := by
    rw [← sq_abs (Y_neg N)]
    exact (sq_le_sq₀ (Nat.cast_nonneg N) (abs_nonneg _)).mpr (by linarith [hY_neg_hi N])
  have hbd_pos : ∀ x ∈ uIoc x₀ (x₀ + 1),
      ‖Φ ((x : ℂ) + (Y_pos N : ℂ) * I)‖ ≤
        C_h * Real.exp γ * Real.exp (-ε * (N : ℝ) ^ 2 + γ * (N : ℝ)) := by
    intro x hx
    have hx' : x ∈ Ioc x₀ (x₀ + 1) := by
      rwa [Set.uIoc_of_le (by linarith : x₀ ≤ x₀ + 1)] at hx
    refine (hbd x (Y_pos N) ⟨hx'.1.le, hx'.2⟩ (by linarith [hY_pos_lo N]) N (Or.inl rfl)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh_nn
    nlinarith [hY_pos_hi N]
  have hbd_neg : ∀ x ∈ uIoc x₀ (x₀ + 1),
      ‖Φ ((x : ℂ) + (Y_neg N : ℂ) * I)‖ ≤
        C_h * Real.exp γ * Real.exp (-ε * (N : ℝ) ^ 2 + γ * (N : ℝ)) := by
    intro x hx
    have hx' : x ∈ Ioc x₀ (x₀ + 1) := by
      rwa [Set.uIoc_of_le (by linarith : x₀ ≤ x₀ + 1)] at hx
    refine (hbd x (Y_neg N) ⟨hx'.1.le, hx'.2⟩ (by linarith [hY_neg_hi N]) N (Or.inr rfl)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh_nn
    nlinarith [hY_neg_lo N]
  have hi_pos := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x₀ + 1)
    (C := C_h * Real.exp γ * Real.exp (-ε * (N : ℝ) ^ 2 + γ * (N : ℝ)))
    (fun x hx ↦ hbd_pos x (by simpa [Set.uIoc_of_le (by linarith : x₀ ≤ x₀ + 1)] using hx))
  have hi_neg := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x₀ + 1)
    (C := C_h * Real.exp γ * Real.exp (-ε * (N : ℝ) ^ 2 + γ * (N : ℝ)))
    (fun x hx ↦ hbd_neg x (by simpa [Set.uIoc_of_le (by linarith : x₀ ≤ x₀ + 1)] using hx))
  rw [abs_of_pos (by linarith : 0 < (x₀ + 1) - x₀),
    show (x₀ + 1) - x₀ = 1 by ring, mul_one] at hi_pos hi_neg
  calc ‖(∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_neg N * I)) -
          (∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_pos N * I))‖
      ≤ ‖∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_neg N * I)‖ +
          ‖∫ x : ℝ in x₀..(x₀ + 1), Φ (x + Y_pos N * I)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end Papers.arxiv_2412_21094
