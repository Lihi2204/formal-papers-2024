module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19707.EigenprojectionStiffness
public import Papers.arxiv_2409_19707.StiffnessPositivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Classical Corotational Rates, Polar/Logarithmic Spins, and Positivity Tests

Formalization of Section 3.1 (`\eqref{13}`–`\eqref{16}`, footnote 8) and Section 3.4
(`\eqref{eqkorob05}`, `\eqref{32}`–`\eqref{35}`, Figure 2, Remark 3.5) of `arXiv:2409.19707v1`
under standard Lean axioms:

- Zaremba–Jaumann (`zjSpinKernel`, `zjSpinRatio`), Green–Naghdi (`gnSpinKernel`, `gnSpinRatio`,
  polar spin derivation `Ω^R = W + Υ̃^GN(V, D)` and `D^GN[B] = 2 V D V`), logarithmic
  (`logSpinKernel`, `logSpinRatio`, continuity at `λ_i = λ_j`, exact inverse identity
  `eigenStiffnessOp logSpinKernel B = logarithmicRateOp B`, and `D^{log}/Dt[log V] = D`), and
  Gurtin–Spear (`gsSpinKernel`, `gsSpinRatio`, Eulerian-triad spin derivation `Ω^E = W +
  Υ̃^{GS}(V, D)`, diagonal discontinuity, singular witness).
- Section 3.4 positivity and invertibility tests for ZJ, GN, log, and GS, Figure 2 properties of
  `\overline{g}(z)` (`> 0` on `(0, ∞)`, `f 1 = 2`, `f' 1 = 2`, convexity on `[1, ∞)`), and
  Remark 3.5 (general non-positive invertible `Sym3` operator vs. continuous ratio kernels).

## Source correspondence

- Section 3.1 (`pos_cor_1_2509.tex`, `\eqref{13}`–`\eqref{16}`): `zjSpinKernel`, `zjSpinRatio`,
  `eigenStiffnessOp_zjSpinKernel`, `gnSpinKernel`, `gnSpinRatio`, `eigenStiffnessOp_gnSpinKernel`,
  `differentiableAt_mat3_inv`, `differentiableAt_leftStretch_and_polarRotation`,
  `polarRotation_spin_eq_vorticity_add_eigenRelativeSpin`,
  `corotationalRate_polarRotation_leftCauchyGreen`, `logSpinKernel`, `logSpinRatio`,
  `tendsto_logSpinRatio_one`, `continuousOn_logSpinKernel`, `eigenStiffnessOp_logSpinKernel`,
  `corotationalRate_log_leftStretch_eq_eulerianStretching`, `gsSpinKernel`, `gsSpinRatio`,
  `not_continuousAt_gsSpinRatio_one`, `not_continuousAt_gsSpinKernel_diag`,
  `eulerianTriad_spin_eq_vorticity_add_eigenRelativeSpin`,
  `corotationalRate_eulerianTriad_leftCauchyGreen`.
- Section 3.4 (`pos_cor_1_2509.tex`, `\eqref{eqkorob05}`, `\eqref{32}`–`\eqref{35}`, Figure 2,
  Remark 3.5): `isPositiveCorotationalOp_eigenStiffnessOp_zj`, `characteristicGBar_gnSpinRatio`,
  `isPositiveCorotationalOp_eigenStiffnessOp_gn`, `logCharacteristicGBar`,
  `characteristicGBar_logSpinRatio_eq`, `isPositiveCorotationalOp_eigenStiffnessOp_log`,
  `exists_kernel_gsSpinKernel`, `not_isPositiveCorotationalOp_gsSpinKernel`,
  `not_isInvertibleCorotationalOp_gsSpinKernel`, `hasDerivAt_logCharacteristicGBar_one`,
  `convexOn_logCharacteristicGBar`, `exists_majorSymmetric_invertible_not_posDef`,
  `isPositiveCorotationalOp_of_continuousOn_ratio_invertible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private noncomputable def sym3CoeCLM : Sym3 →L[ℝ] Mat3 where
  toFun X := (X : Mat3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val

private lemma differentiableAt_sym3_of_coe {f : ℝ → Sym3} {t : ℝ}
    (h : DifferentiableAt ℝ (fun s ↦ (f s : Mat3)) t) : DifferentiableAt ℝ f t := by
  have hcomp : DifferentiableAt ℝ (fun s ↦ symPartCLM (f s : Mat3)) t :=
    symPartCLM.differentiableAt.comp t h
  have hfn : (fun s ↦ symPartCLM (f s : Mat3)) = f :=
    funext fun s ↦ by rw [symPartCLM_apply, symPartSym3_coe]
  rwa [hfn] at hcomp

private lemma differentiableAt_coe_of_sym3 {f : ℝ → Sym3} {t : ℝ}
    (h : DifferentiableAt ℝ f t) : DifferentiableAt ℝ (fun s ↦ (f s : Mat3)) t :=
  sym3CoeCLM.differentiableAt.comp t h

private lemma mulVec_injective_of_transpose_mul_self {M : Mat3} (h : Mᵀ * M = 1) :
    Function.Injective M.mulVec := fun x y hxy ↦ by
  calc x = (Mᵀ * M) *ᵥ x := by rw [h, Matrix.one_mulVec]
    _ = Mᵀ *ᵥ (M *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
    _ = y := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private lemma conj_restore (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    (Q : Mat3) * ((Q : Mat3)ᵀ * X * (Q : Mat3)) * (Q : Mat3)ᵀ = X := by
  have hQ := mem_orthogonalGroup_fin3_iff.mp Q.2
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hQ, Matrix.mul_one]

private lemma sym3_ext_of_conj (Q : Matrix.orthogonalGroup (Fin 3) ℝ) {X Y : Sym3}
    (h : (Q : Mat3)ᵀ * (X : Mat3) * (Q : Mat3) = (Q : Mat3)ᵀ * (Y : Mat3) * (Q : Mat3)) :
    X = Y := Subtype.ext <| by rw [← conj_restore Q (X : Mat3), ← conj_restore Q (Y : Mat3), h]

private lemma conj_transpose_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3)ᵀ * X * (Q : Mat3)) * ((Q : Mat3)ᵀ * Y * (Q : Mat3)) =
      (Q : Mat3)ᵀ * (X * Y) * (Q : Mat3) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3) (Q : Mat3)ᵀ (Y * (Q : Mat3)),
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.one_mul]

private lemma conj_transpose_restore (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    (Q : Mat3)ᵀ * ((Q : Mat3) * X * (Q : Mat3)ᵀ) * (Q : Mat3) = X := by
  have hQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hQ, Matrix.mul_one]

private lemma sq_sub_sq_ne_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    y ^ 2 - x ^ 2 ≠ 0 := by
  intro h0
  have hsq : y ^ 2 = x ^ 2 := sub_eq_zero.mp h0
  have heq : y = x := by
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hy.le, Real.sqrt_sq hx.le] at this
  exact hxy heq.symm

private lemma abs_exp_two_sub_poly_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp (2 * u) - (1 + 2 * u + 2 * u ^ 2)| ≤ 2 * |u| ^ 3 := by
  have h2u : |2 * u| ≤ 1 := by rw [abs_mul, abs_of_pos two_pos]; linarith
  have hb := Real.exp_bound h2u (n := 3) (by decide)
  have hsum : ∑ m ∈ Finset.range 3, (2 * u) ^ m / (m.factorial : ℝ) =
      1 + 2 * u + 2 * u ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    simp only [Nat.factorial_zero, Nat.factorial_succ]
    norm_num; ring
  rw [hsum] at hb
  refine hb.trans ?_
  rw [abs_mul, abs_of_pos two_pos, mul_pow]
  have hpow : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
  simp only [Nat.factorial_zero, Nat.factorial_succ]
  norm_num
  linarith

/-! ### Classical Spin Kernels and Ratio Functions -/

/-! #### Zaremba–Jaumann Rate -/

/-- Zero eigenprojection spin kernel `g^{ZJ}(x, y) = 0` of the Zaremba–Jaumann rate. -/
def zjSpinKernel (_ _ : ℝ) : ℝ := 0
/-- Unfolding lemma for `zjSpinKernel`. -/
theorem zjSpinKernel_def : zjSpinKernel = fun _ _ ↦ 0 := by rfl
/-- Evaluation of `zjSpinKernel x y`. -/
@[simp, grind =] theorem zjSpinKernel_apply (x y : ℝ) : zjSpinKernel x y = 0 := by rfl

/-- Ratio spin function `g^{ZJ}(z) = 0` of the Zaremba–Jaumann rate. -/
def zjSpinRatio (_ : ℝ) : ℝ := 0
/-- Unfolding lemma for `zjSpinRatio`. -/
theorem zjSpinRatio_def : zjSpinRatio = fun _ ↦ 0 := by rfl
/-- Evaluation of `zjSpinRatio z`. -/
@[simp, grind =] theorem zjSpinRatio_apply (z : ℝ) : zjSpinRatio z = 0 := by rfl

/-- `zjSpinKernel` is an admissible Xiao–Bruhns–Meyers eigenprojection spin kernel. -/
theorem isEigenSpinKernel_zjSpinKernel : IsEigenSpinKernel zjSpinKernel := by
  rw [isEigenSpinKernel_iff]
  exact ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ rfl⟩

/-- `zjSpinKernel` is globally continuous on `ℝ × ℝ`. -/
theorem continuous_zjSpinKernel : Continuous fun p : ℝ × ℝ ↦ zjSpinKernel p.1 p.2 :=
  continuous_const

/-- The relative spin tensor induced by `zjSpinKernel` vanishes identically. -/
theorem eigenRelativeSpin_zjSpinKernel (V D : Sym3) :
    eigenRelativeSpin zjSpinKernel V D = 0 := Subtype.ext <| by
  rw [coe_eigenRelativeSpin]; simp

/-- Exact equality `eigenStiffnessOp zjSpinKernel B = zarembaJaumannOp B`. -/
theorem eigenStiffnessOp_zjSpinKernel (B : Sym3) :
    eigenStiffnessOp zjSpinKernel B = zarembaJaumannOp B := LinearMap.ext fun D ↦ Subtype.ext <| by
  rw [coe_eigenStiffnessOp_apply, eigenRelativeSpin_zjSpinKernel, AddSubgroup.coe_zero,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, coe_zarembaJaumannOp_apply]

/-- Characteristic stiffness function `\overline{g}^{ZJ}(z) = z² + 1`. -/
theorem characteristicGBar_zjSpinRatio (z : ℝ) :
    characteristicGBar zjSpinRatio z = z ^ 2 + 1 := by
  rw [characteristicGBar_apply, zjSpinRatio_apply]; ring

/-! #### Green–Naghdi Rate and Polar Spin Derivation -/

/-- Eigenprojection spin kernel `g^{GN}(x, y) = (y - x) / (x + y)` of the Green–Naghdi rate. -/
noncomputable def gnSpinKernel (x y : ℝ) : ℝ := (y - x) / (x + y)
/-- Unfolding lemma for `gnSpinKernel`. -/
theorem gnSpinKernel_def : gnSpinKernel = fun x y ↦ (y - x) / (x + y) := by rfl
/-- Evaluation of `gnSpinKernel x y`. -/
@[simp, grind =] theorem gnSpinKernel_apply (x y : ℝ) :
    gnSpinKernel x y = (y - x) / (x + y) := by rfl

/-- Ratio spin function `g^{GN}(z) = (1 - z) / (1 + z)` of the Green–Naghdi rate. -/
noncomputable def gnSpinRatio (z : ℝ) : ℝ := (1 - z) / (1 + z)
/-- Unfolding lemma for `gnSpinRatio`. -/
theorem gnSpinRatio_def : gnSpinRatio = fun z ↦ (1 - z) / (1 + z) := by rfl
/-- Evaluation of `gnSpinRatio z`. -/
@[simp, grind =] theorem gnSpinRatio_apply (z : ℝ) : gnSpinRatio z = (1 - z) / (1 + z) := by rfl

/-- Single-ratio reduction `gnSpinKernel x y = gnSpinRatio (x / y)` for `y ≠ 0`. -/
theorem gnSpinKernel_eq_ratio {x y : ℝ} (hy : y ≠ 0) :
    gnSpinKernel x y = gnSpinRatio (x / y) := by
  rw [gnSpinKernel_apply, gnSpinRatio_apply]; field_simp [hy]; ring

/-- `gnSpinKernel` is an admissible Xiao–Bruhns–Meyers eigenprojection spin kernel. -/
theorem isEigenSpinKernel_gnSpinKernel : IsEigenSpinKernel gnSpinKernel := by
  rw [isEigenSpinKernel_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy α hα ↦ ?_⟩
  · rw [gnSpinKernel_apply, gnSpinKernel_apply]
    have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
    field_simp [hxy]; ring
  · rw [gnSpinKernel_apply, gnSpinKernel_apply]
    have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
    field_simp [hxy, hα.ne']

/-- Continuity of `gnSpinKernel` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_gnSpinKernel :
    ContinuousOn (fun p : ℝ × ℝ ↦ gnSpinKernel p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  (continuousOn_snd.sub continuousOn_fst).div (continuousOn_fst.add continuousOn_snd)
    fun _ hp ↦ (add_pos hp.1 hp.2).ne'

/-- Continuity of `gnSpinRatio` on `(0, ∞)`. -/
theorem continuousOn_gnSpinRatio : ContinuousOn gnSpinRatio (Set.Ioi 0) :=
  (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
    fun _ hz ↦ (add_pos zero_lt_one hz).ne'

/-- Spectral stiffness weight `z_{ij}^{GN} = 2 x y` for `x, y > 0`. -/
theorem eigenZCoeff_gnSpinKernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    eigenZCoeff gnSpinKernel x y = 2 * x * y := by
  rw [eigenZCoeff_apply, gnSpinKernel_apply]
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  field_simp [hxy]; ring

/-- Exact operator identity `eigenStiffnessOp gnSpinKernel B = greenNaghdiOp B` on `SymPosDef3`. -/
theorem eigenStiffnessOp_gnSpinKernel {B : Sym3} (hB : B ∈ SymPosDef3) :
    eigenStiffnessOp gnSpinKernel B = greenNaghdiOp B := by
  refine LinearMap.ext fun D ↦ ?_
  obtain ⟨Q_so, hV, _, _, _⟩ := exists_specialOrthogonal_principalStretches hB
  let Q : Matrix.orthogonalGroup (Fin 3) ℝ :=
    ⟨(Q_so : Mat3), (Matrix.mem_specialOrthogonalGroup_iff.mp Q_so.2).1⟩
  have hV' : (leftStretchOfSym3 B : Mat3) =
      (Q : Mat3) * Matrix.diagonal (principalStretches B) * (Q : Mat3)ᵀ := hV
  refine sym3_ext_of_conj Q (Matrix.ext fun r c ↦ ?_)
  have hanti := ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_gnSpinKernel).1
  rw [conj_transpose_eigenStiffnessOp_apply hanti hB hV' D r c,
    eigenZCoeff_gnSpinKernel (principalStretches_pos_of_mem_symPosDef3 hB r)
      (principalStretches_pos_of_mem_symPosDef3 hB c),
    coe_greenNaghdiOp_apply, Matrix.mul_smul, Matrix.smul_mul,
    ← coe_leftStretchOfSym3 B, hV', ← conj_transpose_mat3_mul, ← conj_transpose_mat3_mul,
    conj_transpose_restore, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- Differentiability of matrix inversion `s ↦ (A s)⁻¹` at `t` when `A` is differentiable at `t`
and `(A t).det ≠ 0`. -/
theorem differentiableAt_mat3_inv {A : ℝ → Mat3} {t : ℝ} (hA : DifferentiableAt ℝ A t)
    (hdet : (A t).det ≠ 0) : DifferentiableAt ℝ (fun s ↦ (A s)⁻¹) t := by
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (A s).det) t :=
    Matrix.differentiable_det.differentiableAt.comp t hA
  have hev : ∀ᶠ s in nhds t, (A s)⁻¹ = ((A s).det)⁻¹ • (A s).adjugate :=
    Filter.Eventually.of_forall fun s ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hA_entry : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t := fun i j ↦
    differentiableAt_pi.mp (differentiableAt_pi.mp hA i) j
  have hadj : DifferentiableAt ℝ (fun s ↦ (A s).adjugate) t :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
      Matrix.differentiableAt_adjugate_apply A t hA_entry i j
  exact ((hdet_diff.inv hdet).smul hadj).congr_of_eventuallyEq hev

/-- Differentiability of both the left stretch tensor `s ↦ leftStretch (F s)` and polar rotation
`s ↦ polarRotation (F s)` along a differentiable invertible deformation `F`. -/
theorem differentiableAt_leftStretch_and_polarRotation {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ leftStretch (F s)) t ∧
      DifferentiableAt ℝ (fun s ↦ polarRotation (F s)) t := by
  let B : ℝ → Sym3 := fun s ↦ leftCauchyGreenSym3 (F s)
  have hB_mat : DifferentiableAt ℝ (fun s ↦ (B s : Mat3)) t := by
    simp_rw [B, coe_leftCauchyGreenSym3, leftCauchyGreen_apply]
    exact (hF.hasDerivAt.mul (hasDerivAt_mat3_transpose hF.hasDerivAt)).differentiableAt
  have hB : DifferentiableAt ℝ B t := differentiableAt_sym3_of_coe hB_mat
  have hBt : B t ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  have hsqrt_cd : ContDiffOn ℝ 1 Real.sqrt (Set.Ioi 0) := fun x hx ↦
    (Real.contDiffAt_sqrt (Set.mem_Ioi.mp hx).ne').contDiffWithinAt
  have hsqrt_diff : DifferentiableAt ℝ (primarySymFun Real.sqrt) (B t) :=
    (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hsqrt_cd
      (spectrum_subset_Ioi_of_mem_symPosDef3 hBt)).differentiableAt
  have hV_primary : DifferentiableAt ℝ (fun s ↦ (primarySymFun Real.sqrt (B s) : Mat3)) t :=
    differentiableAt_coe_of_sym3 (hsqrt_diff.comp t hB)
  have hev_V : ∀ᶠ s in nhds t, leftStretch (F s) = (primarySymFun Real.sqrt (B s) : Mat3) :=
    (hB.continuousAt.eventually (isOpen_symPosDef3.mem_nhds hBt)).mono fun s hs ↦ by
      rw [coe_primarySymFun_sqrt (mem_symPosSemidef3_of_mem_symPosDef3 hs),
        coe_leftCauchyGreenSym3, leftStretch_apply]
  have hV_diff : DifferentiableAt ℝ (fun s ↦ leftStretch (F s)) t :=
    hV_primary.congr_of_eventuallyEq hev_V
  have hV_det : (leftStretch (F t)).det ≠ 0 :=
    (posDef_leftStretch_of_det_ne_zero hdet).det_pos.ne'
  have hR_diff : DifferentiableAt ℝ (fun s ↦ polarRotation (F s)) t := by
    simp_rw [polarRotation_apply]
    exact (differentiableAt_mat3_inv hV_diff hV_det).mul hF
  exact ⟨hV_diff, hR_diff⟩

/-- Exact polar spin identity `Ω^R = W + Υ̃^{GN}(V, D)` along any differentiable invertible
motion `F`. -/
theorem polarRotation_spin_eq_vorticity_add_eigenRelativeSpin {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    deriv (fun s ↦ polarRotation (F s)) t * (polarRotation (F t))ᵀ =
      (vorticity F t : Mat3) +
        (eigenRelativeSpin gnSpinKernel (leftStretchOfSym3 (leftCauchyGreenSym3 (F t)))
          (eulerianStretching F t) : Mat3) := by
  let V : ℝ → Mat3 := fun s ↦ leftStretch (F s)
  let R : ℝ → Mat3 := fun s ↦ polarRotation (F s)
  let B_t : Sym3 := leftCauchyGreenSym3 (F t)
  have hB_t : B_t ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  let V_sym : Sym3 := leftStretchOfSym3 B_t
  obtain ⟨hV_diff, hR_diff⟩ := differentiableAt_leftStretch_and_polarRotation hF hdet
  have hdet_cont : ContinuousAt (fun s ↦ (F s).det) t :=
    Matrix.differentiable_det.continuous.continuousAt.comp hF.continuousAt
  have hev_det : ∀ᶠ s in nhds t, (F s).det ≠ 0 := hdet_cont.eventually_ne hdet
  have hev_FR : ∀ᶠ s in nhds t, F s = V s * R s :=
    hev_det.mono fun s hs ↦ eq_leftStretch_mul_polarRotation hs
  have hev_orth : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    hev_det.mono fun s hs ↦ polarRotation_mem_orthogonalGroup hs
  have hF_eq : deriv V t * R t + V t * deriv R t = deriv F t :=
    (hV_diff.hasDerivAt.mul hR_diff.hasDerivAt).unique
      (hF.hasDerivAt.congr_of_eventuallyEq (hev_FR.mono fun _ h ↦ h.symm))
  let ΩR : Mat3 := deriv R t * (R t)ᵀ
  have hΩR_skew : ΩRᵀ = -ΩR :=
    (backRotated_corotationalStep_of_eventually_orthogonal hR_diff.hasDerivAt
      (hasDerivAt_const t (0 : Mat3)) hev_orth).2
  have hRRT : R t * (R t)ᵀ = 1 :=
    mem_orthogonalGroup_fin3_iff.mp (polarRotation_mem_orthogonalGroup hdet)
  let L : Mat3 := velocityGradient F t
  have hLF : L * F t = deriv F t := by
    dsimp only [L]; rw [velocityGradient_apply, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  have hLV : L * V t = deriv V t + V t * ΩR := by
    calc L * V t = L * (V t * (R t * (R t)ᵀ)) := by rw [hRRT, Matrix.mul_one]
      _ = (L * F t) * (R t)ᵀ := by
            rw [← Matrix.mul_assoc (V t), ← eq_leftStretch_mul_polarRotation hdet]
            simp only [Matrix.mul_assoc]
      _ = (deriv V t * R t + V t * deriv R t) * (R t)ᵀ := by rw [hLF, hF_eq]
      _ = deriv V t + V t * ΩR := by
            rw [Matrix.add_mul, Matrix.mul_assoc, hRRT, Matrix.mul_one, Matrix.mul_assoc]
  have hV'_eq1 : deriv V t = L * V t - V t * ΩR := eq_sub_of_add_eq hLV.symm
  have hV'_symm : (deriv V t)ᵀ = deriv V t := by
    have ht1 : HasDerivAt (fun s ↦ (V s)ᵀ) (deriv V t)ᵀ t :=
      hasDerivAt_mat3_transpose hV_diff.hasDerivAt
    have ht2 : HasDerivAt (fun s ↦ (V s)ᵀ) (deriv V t) t :=
      hV_diff.hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ leftStretch_transpose (F s))
    exact ht1.unique ht2
  have hV'_eq2 : deriv V t = V t * Lᵀ + ΩR * V t := by
    calc deriv V t = (deriv V t)ᵀ := hV'_symm.symm
      _ = (L * V t - V t * ΩR)ᵀ := by rw [hV'_eq1]
      _ = V t * Lᵀ + ΩR * V t := by
            rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
              leftStretch_transpose, hΩR_skew, Matrix.neg_mul, sub_neg_eq_add]
  let D : Mat3 := (eulerianStretching F t : Mat3)
  let W : Mat3 := (vorticity F t : Mat3)
  have hL_eq : L = D + W := by
    dsimp only [D, W]; rw [eulerianStretching_apply, vorticity_apply]
    exact eq_coe_symPartSym3_add_coe_skewPartSkew3 L
  have hLT_eq : Lᵀ = D - W := by
    rw [hL_eq, Matrix.transpose_add, sym3_coe_transpose, skew3_coe_transpose, sub_eq_add_neg]
  have hSyl : V t * (ΩR - W) + (ΩR - W) * V t = D * V t - V t * D := by
    have h12 : L * V t - V t * ΩR = V t * Lᵀ + ΩR * V t := hV'_eq1.symm.trans hV'_eq2
    rw [hLT_eq, hL_eq, Matrix.add_mul, Matrix.mul_sub] at h12
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc V t * ΩR - V t * W + (ΩR * V t - W * V t)
        = (V t * ΩR + ΩR * V t) - (V t * W + W * V t) := by abel
      _ = (D * V t + W * V t - (V t * D - V t * W)) - (V t * W + W * V t) := by
            have h12' : V t * D - V t * W + (V t * ΩR + ΩR * V t) = D * V t + W * V t := by
              have hadd := eq_add_of_sub_eq h12
              calc V t * D - V t * W + (V t * ΩR + ΩR * V t)
                  = V t * D - V t * W + ΩR * V t + V t * ΩR := by abel
                _ = D * V t + W * V t := hadd.symm
            congr 1; exact eq_sub_of_add_eq' h12'
      _ = D * V t - V t * D := by abel
  obtain ⟨Q_so, hV_diag, _, _, _⟩ := exists_specialOrthogonal_principalStretches hB_t
  let Q : Matrix.orthogonalGroup (Fin 3) ℝ :=
    ⟨(Q_so : Mat3), (Matrix.mem_specialOrthogonalGroup_iff.mp Q_so.2).1⟩
  let wv : Fin 3 → ℝ := principalStretches B_t
  have hV_Q : (V_sym : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ := hV_diag
  have hVt_eq : V t = (V_sym : Mat3) := (coe_leftStretchOfSym3_leftCauchyGreenSym3 (F t)).symm
  have hconj : (Q : Mat3)ᵀ * (ΩR - W) * (Q : Mat3) =
      (Q : Mat3)ᵀ * (eigenRelativeSpin gnSpinKernel V_sym (eulerianStretching F t) : Mat3) *
        (Q : Mat3) := by
    have hQL (X : Mat3) :
        (Q : Mat3)ᵀ * ((Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ * X) * (Q : Mat3) =
          Matrix.diagonal wv * ((Q : Mat3)ᵀ * X * (Q : Mat3)) := by
      rw [← conj_transpose_mat3_mul, conj_transpose_restore]
    have hQR (X : Mat3) :
        (Q : Mat3)ᵀ * (X * ((Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ)) * (Q : Mat3) =
          ((Q : Mat3)ᵀ * X * (Q : Mat3)) * Matrix.diagonal wv := by
      rw [← conj_transpose_mat3_mul, conj_transpose_restore]
    have hSyl_conj := congrArg (fun M ↦ (Q : Mat3)ᵀ * M * (Q : Mat3)) hSyl
    rw [hVt_eq, hV_Q, Matrix.mul_add, Matrix.add_mul] at hSyl_conj
    conv_rhs at hSyl_conj => rw [Matrix.mul_sub, Matrix.sub_mul]
    simp_rw [hQL, hQR] at hSyl_conj
    ext r c
    have hSyl_entry := congrFun (congrFun hSyl_conj r) c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      at hSyl_entry
    have hr_pos : 0 < wv r := principalStretches_pos_of_mem_symPosDef3 hB_t r
    have hc_pos : 0 < wv c := principalStretches_pos_of_mem_symPosDef3 hB_t c
    have hsum_ne : wv r + wv c ≠ 0 := (add_pos hr_pos hc_pos).ne'
    have hΔ : ((Q : Mat3)ᵀ * (ΩR - W) * (Q : Mat3)) r c =
        gnSpinKernel (wv r) (wv c) * ((Q : Mat3)ᵀ * D * (Q : Mat3)) r c := by
      rw [gnSpinKernel_apply, div_mul_eq_mul_div, eq_div_iff hsum_ne]
      linarith [hSyl_entry]
    rw [hΔ, conj_transpose_eigenRelativeSpin_apply gnSpinKernel hV_Q (eulerianStretching F t) r c]
    have hanti := ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_gnSpinKernel).1
    by_cases hrc : wv r = wv c
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc h, hrc, gnSpinKernel_apply, sub_self, zero_div,
        zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc, hanti (wv r) hr_pos (wv c) hc_pos]
      ring
  have hsub_eq : ΩR - W =
      (eigenRelativeSpin gnSpinKernel V_sym (eulerianStretching F t) : Mat3) := by
    rw [← conj_restore Q (ΩR - W), hconj, conj_restore Q]
  exact (eq_add_of_sub_eq hsub_eq).trans (add_comm _ _)

/-- Exact Green–Naghdi rate identity `D^{GN}/Dt[B] = 2 V D V` along any differentiable
invertible motion `F`. -/
theorem corotationalRate_polarRotation_leftCauchyGreen {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    corotationalRate (fun s ↦ deriv (fun r ↦ polarRotation (F r)) s * (polarRotation (F s))ᵀ)
        (fun s ↦ leftCauchyGreen (F s)) t =
      (greenNaghdiOp (leftCauchyGreenSym3 (F t)) (eulerianStretching F t) : Mat3) := by
  have hspin := polarRotation_spin_eq_vorticity_add_eigenRelativeSpin hF hdet
  have heig := corotationalRate_leftCauchyGreen_eigenSpin (fun _ ↦ gnSpinKernel) hF hdet
  have hgn := eigenStiffnessOp_gnSpinKernel
    ((leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet)
  dsimp only at heig
  rw [corotationalRate_apply, hgn] at heig
  rw [corotationalRate_apply, hspin]
  exact heig

/-! #### Logarithmic Rate, Continuity, Operator Equivalence, and `D^{log}/Dt[log V] = D` -/

/-- Eigenprojection spin kernel of the logarithmic rate (`\eqref{15}`), extended by `0` on
`x = y`. -/
noncomputable def logSpinKernel (x y : ℝ) : ℝ :=
  if x = y then 0 else (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) + 1 / (Real.log x - Real.log y)
/-- Unfolding lemma for `logSpinKernel`. -/
theorem logSpinKernel_def : logSpinKernel = fun x y ↦
    if x = y then 0 else (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) + 1 / (Real.log x - Real.log y) := by
  rfl
/-- Evaluation of `logSpinKernel x y`. -/
@[simp, grind =] theorem logSpinKernel_apply (x y : ℝ) :
    logSpinKernel x y =
      if x = y then 0 else (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) + 1 / (Real.log x - Real.log y) := by
  rfl

/-- Ratio spin function `g^{\log}(z)` of the logarithmic rate (`\eqref{eqkorob05}`), `0` at `1`. -/
noncomputable def logSpinRatio (z : ℝ) : ℝ :=
  if z = 1 then 0 else (1 + z ^ 2) / (1 - z ^ 2) + 1 / Real.log z
/-- Unfolding lemma for `logSpinRatio`. -/
theorem logSpinRatio_def : logSpinRatio = fun z ↦
    if z = 1 then 0 else (1 + z ^ 2) / (1 - z ^ 2) + 1 / Real.log z := by rfl
/-- Evaluation of `logSpinRatio z`. -/
@[simp, grind =] theorem logSpinRatio_apply (z : ℝ) :
    logSpinRatio z = if z = 1 then 0 else (1 + z ^ 2) / (1 - z ^ 2) + 1 / Real.log z := by rfl

/-- Single-ratio reduction `logSpinKernel x y = logSpinRatio (x / y)` for `x, y > 0`. -/
theorem logSpinKernel_eq_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logSpinKernel x y = logSpinRatio (x / y) := by
  rw [logSpinKernel_apply, logSpinRatio_apply]
  by_cases hxy : x = y
  · subst hxy; simp [div_self hy.ne']
  · have hdiv : x / y ≠ 1 := fun h ↦ hxy (eq_of_div_eq_one h)
    rw [ite_eq_right hxy, ite_eq_right hdiv, Real.log_div hx.ne' hy.ne']
    have hsq : y ^ 2 - x ^ 2 ≠ 0 := sq_sub_sq_ne_zero hx hy hxy
    have hsq1 : 1 - (x / y) ^ 2 ≠ 0 := by
      intro h0
      apply hsq
      calc y ^ 2 - x ^ 2 = y ^ 2 * (1 - (x / y) ^ 2) := by field_simp [hy.ne']
        _ = 0 := by rw [h0, mul_zero]
    congr 1; field_simp [hy.ne', hsq, hsq1]; ring

/-- `logSpinKernel` is an admissible Xiao–Bruhns–Meyers eigenprojection spin kernel. -/
theorem isEigenSpinKernel_logSpinKernel : IsEigenSpinKernel logSpinKernel := by
  rw [isEigenSpinKernel_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy α hα ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp
    · rw [logSpinKernel_apply, logSpinKernel_apply, ite_eq_right (Ne.symm hxy), ite_eq_right hxy]
      have hsq : y ^ 2 - x ^ 2 ≠ 0 := sq_sub_sq_ne_zero hx hy hxy
      have hlog : Real.log x - Real.log y ≠ 0 := sub_ne_zero.mpr fun h ↦
        hxy ((Real.log_injOn_pos hx hy) h)
      have hsq' : x ^ 2 - y ^ 2 = -(y ^ 2 - x ^ 2) := by ring
      have hlog' : Real.log y - Real.log x = -(Real.log x - Real.log y) := by ring
      rw [hsq', hlog', div_neg, div_neg]; ring
  · rw [logSpinKernel_eq_ratio (mul_pos hα hx) (mul_pos hα hy),
      logSpinKernel_eq_ratio hx hy, mul_div_mul_left x y hα.ne']

/-- Continuity limit `logSpinRatio z → 0 = logSpinRatio 1` as `z → 1`. -/
theorem tendsto_logSpinRatio_one : Filter.Tendsto logSpinRatio (nhds 1) (nhds 0) := by
  have hlog_tend : Filter.Tendsto Real.log (nhds (1 : ℝ)) (nhds 0) := by
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto
  have hbound_nhd : ∀ᶠ z in nhds (1 : ℝ), |logSpinRatio z| ≤ 6 * |Real.log z| := by
    have hpos : ∀ᶠ z in nhds (1 : ℝ), 0 < z :=
      continuousAt_id.eventually (isOpen_Ioi.mem_nhds zero_lt_one)
    have hsmall : ∀ᶠ z in nhds (1 : ℝ), |Real.log z| ≤ 1 / 4 :=
      (hlog_tend.eventually (Metric.closedBall_mem_nhds (0 : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ hz ↦ by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hz
    filter_upwards [hpos, hsmall] with z hz hlog
    by_cases hz1 : z = 1
    · subst hz1; simp [logSpinRatio_apply]
    · set u : ℝ := Real.log z
      have hu_ne : u ≠ 0 := fun h0 ↦ by
        rcases Real.log_eq_zero.mp h0 with rfl | rfl | rfl <;> first | exact hz1 rfl | linarith
      have hu_half : |u| ≤ 1 / 2 := hlog.trans (by norm_num)
      have h2u : |2 * u| ≤ 1 := by rw [abs_mul, abs_of_pos two_pos]; linarith
      set r : ℝ := Real.exp (2 * u) - (1 + 2 * u + 2 * u ^ 2)
      have hr : |r| ≤ 2 * |u| ^ 3 := abs_exp_two_sub_poly_le hu_half
      have h1u : |1 - u| ≤ 2 := (abs_sub 1 u).trans (by rw [abs_one]; linarith)
      have hlin : |Real.exp (2 * u) - 1 - 2 * u| ≤ |u| := by
        have hq := Real.abs_exp_sub_one_sub_id_le h2u
        have h4u : (2 * u) ^ 2 ≤ |u| := by
          calc (2 * u) ^ 2 = 4 * |u| * |u| := by rw [mul_pow, ← sq_abs u]; ring
            _ ≤ 4 * (1 / 4 : ℝ) * |u| := by gcongr
            _ = |u| := by ring
        exact hq.trans h4u
      have hden_lb : |u| ≤ |1 - Real.exp (2 * u)| := by
        have htri := abs_sub_abs_le_abs_sub (2 * u) (Real.exp (2 * u) - 1)
        rw [abs_mul, abs_of_pos two_pos] at htri
        have heq : 2 * u - (Real.exp (2 * u) - 1) = -(Real.exp (2 * u) - 1 - 2 * u) := by ring
        rw [heq, abs_neg, abs_sub_comm (Real.exp (2 * u)) 1] at htri
        linarith
      have hden_pos : 0 < |1 - Real.exp (2 * u)| := lt_of_lt_of_le (abs_pos.mpr hu_ne) hden_lb
      have h1e_ne : 1 - Real.exp (2 * u) ≠ 0 := abs_pos.mp hden_pos
      have hz_sq : z ^ 2 = Real.exp (2 * u) := by
        calc z ^ 2 = Real.exp u ^ 2 := by rw [Real.exp_log hz]
          _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; simp
      have hnum_eq : (1 + Real.exp (2 * u)) * u + (1 - Real.exp (2 * u)) =
          2 * u ^ 3 - (1 - u) * r := by dsimp only [r]; ring
      have hnum_ub : |(1 + Real.exp (2 * u)) * u + (1 - Real.exp (2 * u))| ≤ 6 * |u| ^ 3 := by
        rw [hnum_eq]
        calc |2 * u ^ 3 - (1 - u) * r| ≤ |2 * u ^ 3| + |(1 - u) * r| := abs_sub _ _
          _ = 2 * |u| ^ 3 + |1 - u| * |r| := by
                rw [abs_mul, abs_of_pos two_pos, abs_pow, abs_mul]
          _ ≤ 2 * |u| ^ 3 + 2 * (2 * |u| ^ 3) := by
                gcongr
          _ = 6 * |u| ^ 3 := by ring
      have hval : logSpinRatio z =
          ((1 + Real.exp (2 * u)) * u + (1 - Real.exp (2 * u))) / ((1 - Real.exp (2 * u)) * u) := by
        rw [logSpinRatio_apply, ite_eq_right hz1, hz_sq]
        change (1 + Real.exp (2 * u)) / (1 - Real.exp (2 * u)) + 1 / u = _
        field_simp [h1e_ne, hu_ne]
      rw [hval, abs_div, abs_mul]
      calc |(1 + Real.exp (2 * u)) * u + (1 - Real.exp (2 * u))| /
            (|1 - Real.exp (2 * u)| * |u|)
          ≤ (6 * |u| ^ 3) / (|u| * |u|) := by
              gcongr
        _ = 6 * |u| := by have hne := abs_ne_zero.mpr hu_ne; field_simp [hne]
  have hzero : Filter.Tendsto (fun z : ℝ ↦ 6 * |Real.log z|) (nhds 1) (nhds 0) := by
    simpa only [Real.log_one, abs_zero, mul_zero] using hlog_tend.abs.const_mul 6
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero
    (hbound_nhd.mono fun z hz ↦ neg_le_of_abs_le hz)
    (hbound_nhd.mono fun z hz ↦ le_of_abs_le hz)

/-- Continuity of `logSpinRatio` on `(0, ∞)`. -/
theorem continuousOn_logSpinRatio : ContinuousOn logSpinRatio (Set.Ioi 0) := by
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    exact (show ContinuousAt logSpinRatio 1 from by
      rw [ContinuousAt, logSpinRatio_apply, ite_eq_left rfl]
      exact tendsto_logSpinRatio_one).continuousWithinAt
  · have hz_pos : 0 < z := hz
    have hlog_ne : Real.log z ≠ 0 := fun h0 ↦ hz1 <| by
      rcases Real.log_eq_zero.mp h0 with rfl | rfl | rfl <;> linarith
    have hsq_ne : 1 - z ^ 2 ≠ 0 := fun h0 ↦ hz1 <| by
      have hsq : z ^ 2 = 1 := (sub_eq_zero.mp h0).symm
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq hz_pos.le, Real.sqrt_one] at this
    have hc : ContinuousAt (fun x : ℝ ↦ (1 + x ^ 2) / (1 - x ^ 2) + 1 / Real.log x) z :=
      (((continuousAt_const.add (continuousAt_id.pow 2)).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) hsq_ne).add
        (continuousAt_const.div (Real.continuousAt_log hz_pos.ne') hlog_ne))
    have hev : (fun x : ℝ ↦ (1 + x ^ 2) / (1 - x ^ 2) + 1 / Real.log x) =ᶠ[nhds z] logSpinRatio :=
      (continuousAt_id.eventually_ne hz1).mono fun x hx ↦
        (logSpinRatio_apply x ▸ ite_eq_right hx).symm
    exact (hc.congr hev).continuousWithinAt

/-- Continuity of `logSpinKernel` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_logSpinKernel :
    ContinuousOn (fun p : ℝ × ℝ ↦ logSpinKernel p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ logSpinRatio (p.1 / p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    continuousOn_logSpinRatio.comp
      (continuousOn_fst.div continuousOn_snd fun _ hp ↦ hp.2.ne')
      fun _ hp ↦ div_pos hp.1 hp.2
  exact hcomp.congr fun _ hp ↦ logSpinKernel_eq_ratio hp.1 hp.2

/-- Spectral stiffness weight `z_{ij}^{\log} = (x² - y²) / (log x - log y)` (`2x²` on
`x = y`). -/
theorem eigenZCoeff_logSpinKernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    eigenZCoeff logSpinKernel x y =
      if x = y then 2 * x ^ 2 else (x ^ 2 - y ^ 2) / (Real.log x - Real.log y) := by
  by_cases hxy : x = y
  · subst hxy; rw [eigenZCoeff_self, ite_eq_left rfl]
  · rw [ite_eq_right hxy, eigenZCoeff_apply, logSpinKernel_apply, ite_eq_right hxy]
    have hsq : y ^ 2 - x ^ 2 ≠ 0 := sq_sub_sq_ne_zero hx hy hxy
    have hlog : Real.log x - Real.log y ≠ 0 := sub_ne_zero.mpr fun h ↦
      hxy ((Real.log_injOn_pos hx hy) h)
    field_simp [hsq, hlog]; ring

/-- Exact operator identity `eigenStiffnessOp logSpinKernel B = logarithmicRateOp B` on
`SymPosDef3`. -/
theorem eigenStiffnessOp_logSpinKernel {B : Sym3} (hB : B ∈ SymPosDef3) :
    eigenStiffnessOp logSpinKernel B = logarithmicRateOp B := by
  rw [← fderiv_log_comp_eq_two_smul_iff_eq_logarithmicRateOp hB]
  intro D
  apply Subtype.ext
  rw [coe_fderiv_primarySymFun_of_mem_symPosDef3
    ((isStronglyMonotoneScale_iff Real.log).mp isStronglyMonotoneScale_log).1 hB,
    Matrix.daleckiiKreinCLM_apply]; dsimp only
  set hH : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
  have hUUT : U * Uᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp hH.eigenvectorUnitary.2
  have hUTU : Uᵀ * U = 1 := mem_orthogonalGroup_fin3_iff'.mp hH.eigenvectorUnitary.2
  have heig_pos : ∀ i : Fin 3, 0 < hH.eigenvalues i := fun i ↦
    (Subsingleton.elim hH ((mem_symPosDef3_iff B).mp hB).1) ▸
      ((mem_symPosDef3_iff B).mp hB).eigenvalues_pos i
  let wv : Fin 3 → ℝ := fun i ↦ Real.sqrt (hH.eigenvalues i)
  have hwv_pos : ∀ i : Fin 3, 0 < wv i := fun i ↦ Real.sqrt_pos.mpr (heig_pos i)
  have hwv_sq : ∀ i : Fin 3, wv i ^ 2 = hH.eigenvalues i := fun i ↦
    Real.sq_sqrt (heig_pos i).le
  have hBspec : (B : Mat3) = U * Matrix.diagonal (fun i ↦ wv i ^ 2) * Uᵀ := by
    simp_rw [hwv_sq]
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_inv, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hH.spectral_theorem
  have hV : (leftStretchOfSym3 B : Mat3) = U * Matrix.diagonal wv * Uᵀ :=
    coe_leftStretchOfSym3_eq_conj_diagonal hH.eigenvectorUnitary
      (fun i ↦ (hwv_pos i).le) hBspec
  set D' : Mat3 := Uᵀ * (D : Mat3) * U
  have hhad : (Matrix.dividedDiffMatrix Real.log (B : Mat3) hH).map (algebraMap ℝ ℝ) ⊙
      (Uᵀ * (eigenStiffnessOp logSpinKernel B D : Mat3) * U) = (2 : ℝ) • D' := by
    have hanti := ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_logSpinKernel).1
    ext i j
    rw [Matrix.hadamard_apply, Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.smul_apply, smul_eq_mul,
      conj_transpose_eigenStiffnessOp_apply hanti hB hV D i j,
      eigenZCoeff_logSpinKernel (hwv_pos i) (hwv_pos j)]
    by_cases hij : hH.eigenvalues i = hH.eigenvalues j
    · have hwv_eq : wv i = wv j := by dsimp only [wv]; rw [hij]
      have hne : wv i ≠ 0 := (hwv_pos i).ne'
      dsimp only [D', U]
      rw [Matrix.dividedDiffMatrix_apply, hij, dslope_same, Real.deriv_log, ite_eq_left hwv_eq,
        ← hij, ← hwv_sq i]
      field_simp [hne]
    · have hwv_ne : wv i ≠ wv j := fun h ↦ hij <| by rw [← hwv_sq i, ← hwv_sq j, h]
      dsimp only [D', U]
      rw [Matrix.dividedDiffMatrix_apply_of_ne _ _ _ hij, ite_eq_right hwv_ne, ← hwv_sq i,
        ← hwv_sq j, Real.log_pow, Real.log_pow]
      have hsq : wv i ^ 2 - wv j ^ 2 ≠ 0 := sub_ne_zero.mpr (by rwa [hwv_sq i, hwv_sq j])
      have hsq2 : wv j ^ 2 - wv i ^ 2 ≠ 0 := fun h ↦ hsq (by linarith)
      have hlog : Real.log (wv i) - Real.log (wv j) ≠ 0 := sub_ne_zero.mpr fun h ↦
        hwv_ne ((Real.log_injOn_pos (hwv_pos i) (hwv_pos j)) h)
      push_cast; field_simp [hsq, hsq2, hlog]; ring
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hhad, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; dsimp only [D']
  calc U * (Uᵀ * (D : Mat3) * U) * Uᵀ
      = (U * Uᵀ) * (D : Mat3) * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = (D : Mat3) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]

/-- Footnote 8 identity `D^{\log}/Dt[log V] = D` along any differentiable invertible motion `F`. -/
theorem corotationalRate_log_leftStretch_eq_eulerianStretching {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    let Ω : ℝ → Mat3 := fun s ↦ (vorticity F s : Mat3) +
      (eigenRelativeSpin logSpinKernel (leftStretchOfSym3 (leftCauchyGreenSym3 (F s)))
        (eulerianStretching F s) : Mat3)
    corotationalRate Ω (fun s ↦ cfc Real.log (leftStretch (F s))) t =
      (eulerianStretching F t : Mat3) := by
  intro Ω
  let B : ℝ → Sym3 := fun s ↦ leftCauchyGreenSym3 (F s)
  let D : ℝ → Sym3 := eulerianStretching F
  let Ω_skew : ℝ → Skew3 := fun s ↦
    vorticity F s + eigenRelativeSpin logSpinKernel (leftStretchOfSym3 (B s)) (D s)
  have hBt : B t ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  have hB_mat : DifferentiableAt ℝ (fun s ↦ (B s : Mat3)) t := by
    simp_rw [B, coe_leftCauchyGreenSym3, leftCauchyGreen_apply]
    exact (hF.hasDerivAt.mul (hasDerivAt_mat3_transpose hF.hasDerivAt)).differentiableAt
  have hB_diff : DifferentiableAt ℝ B t := differentiableAt_sym3_of_coe hB_mat
  have hlog_diff : DifferentiableAt ℝ (primarySymFun Real.log) (B t) :=
    (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
      ((isStronglyMonotoneScale_iff Real.log).mp isStronglyMonotoneScale_log).1
      (spectrum_subset_Ioi_of_mem_symPosDef3 hBt)).differentiableAt
  have hcomp_diff : DifferentiableAt ℝ (fun s ↦ (primarySymFun Real.log (B s) : Mat3)) t :=
    differentiableAt_coe_of_sym3 (hlog_diff.comp t hB_diff)
  have hev_log : (fun s ↦ cfc Real.log (leftStretch (F s))) =ᶠ[nhds t]
      fun s ↦ (1 / 2 : ℝ) • (primarySymFun Real.log (B s) : Mat3) :=
    (hB_diff.continuousAt.eventually (isOpen_symPosDef3.mem_nhds hBt)).mono fun s hs ↦ by
      dsimp only
      rw [leftStretch_apply, ← coe_leftCauchyGreenSym3 (F s),
        cfc_log_sqrt_eq_henckyStrain ((mem_symPosDef3_iff _).mp hs),
        henckyStrain_apply, coe_primarySymFun]
  have hderiv_eq : deriv (fun s ↦ cfc Real.log (leftStretch (F s))) t =
      deriv (fun s ↦ (1 / 2 : ℝ) • (primarySymFun Real.log (B s) : Mat3)) t := hev_log.deriv_eq
  have hrate_ev : corotationalRate Ω (fun s ↦ cfc Real.log (leftStretch (F s))) t =
      corotationalRate Ω (fun s ↦ (1 / 2 : ℝ) • (primarySymFun Real.log (B s) : Mat3)) t := by
    have hev0 : cfc Real.log (leftStretch (F t)) =
        (1 / 2 : ℝ) • (primarySymFun Real.log (B t) : Mat3) := hev_log.self_of_nhds
    rw [corotationalRate_apply, corotationalRate_apply, hderiv_eq, hev0]
  have hsmul := corotationalRate_smul (Ω := Ω) (f := fun _ : ℝ ↦ (1 / 2 : ℝ))
    (σ := fun s ↦ (primarySymFun Real.log (B s) : Mat3)) (differentiableAt_const _) hcomp_diff
  rw [deriv_const, zero_smul, add_zero] at hsmul
  have hΩ_fun : Ω = fun s ↦ (Ω_skew s : Mat3) := funext fun _ ↦ rfl
  rw [hΩ_fun] at hrate_ev hsmul ⊢
  have hchain := corotationalRate_isotropicOnPosDef_comp Ω_skew
    (isIsotropicSymFun_primarySymFun Real.log).isIsotropicOnPosDef hBt hlog_diff hB_diff
  have heig := corotationalRate_leftCauchyGreen_eigenSpin (fun _ ↦ logSpinKernel) hF hdet
  dsimp only at heig
  rw [corotationalRate_apply, eigenStiffnessOp_logSpinKernel hBt] at heig
  have hB_rate : corotationalRateSym3 Ω_skew B t = logarithmicRateOp (B t) (D t) :=
    Subtype.ext <| by
      rw [coe_corotationalRateSym3, corotationalRate_apply]
      simpa only [B, D, Ω_skew, coe_leftCauchyGreenSym3, AddSubgroup.coe_add] using heig
  rw [hrate_ev, hsmul, ← coe_corotationalRateSym3 Ω_skew (fun s ↦ primarySymFun Real.log (B s)) t,
    hchain, hB_rate, fderiv_log_logarithmicRateOp hBt (D t)]
  change (1 / 2 : ℝ) • ((2 : ℝ) • (D t : Mat3)) = (D t : Mat3)
  rw [smul_smul]; norm_num

/-! #### Gurtin–Spear Rate and Discontinuity -/

/-- Eigenprojection spin kernel of the Gurtin–Spear rate (`\eqref{16}`), `0` on `x = y`. -/
noncomputable def gsSpinKernel (x y : ℝ) : ℝ :=
  if x = y then 0 else (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2)
/-- Unfolding lemma for `gsSpinKernel`. -/
theorem gsSpinKernel_def : gsSpinKernel = fun x y ↦
    if x = y then 0 else (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) := by rfl
/-- Evaluation of `gsSpinKernel x y`. -/
@[simp, grind =] theorem gsSpinKernel_apply (x y : ℝ) :
    gsSpinKernel x y = if x = y then 0 else (x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) := by rfl

/-- Ratio spin function `g^{GS}(z)` of the Gurtin–Spear rate (`\eqref{eqkorob05}`), `0` at `1`. -/
noncomputable def gsSpinRatio (z : ℝ) : ℝ :=
  if z = 1 then 0 else (1 + z ^ 2) / (1 - z ^ 2)
/-- Unfolding lemma for `gsSpinRatio`. -/
theorem gsSpinRatio_def : gsSpinRatio = fun z ↦
    if z = 1 then 0 else (1 + z ^ 2) / (1 - z ^ 2) := by rfl
/-- Evaluation of `gsSpinRatio z`. -/
@[simp, grind =] theorem gsSpinRatio_apply (z : ℝ) :
    gsSpinRatio z = if z = 1 then 0 else (1 + z ^ 2) / (1 - z ^ 2) := by rfl

/-- Single-ratio reduction `gsSpinKernel x y = gsSpinRatio (x / y)` for `y ≠ 0`. -/
theorem gsSpinKernel_eq_ratio {x y : ℝ} (hy : y ≠ 0) :
    gsSpinKernel x y = gsSpinRatio (x / y) := by
  rw [gsSpinKernel_apply, gsSpinRatio_apply]
  by_cases hxy : x = y
  · subst hxy; simp [div_self hy]
  · have hdiv : x / y ≠ 1 := fun h ↦ hxy (eq_of_div_eq_one h)
    rw [ite_eq_right hxy, ite_eq_right hdiv]
    field_simp [hy]; ring

/-- `gsSpinKernel` is an admissible Xiao–Bruhns–Meyers eigenprojection spin kernel. -/
theorem isEigenSpinKernel_gsSpinKernel : IsEigenSpinKernel gsSpinKernel := by
  rw [isEigenSpinKernel_iff]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy α hα ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp
    · rw [gsSpinKernel_apply, gsSpinKernel_apply, ite_eq_right (Ne.symm hxy), ite_eq_right hxy]
      have hsq : x ^ 2 - y ^ 2 = -(y ^ 2 - x ^ 2) := by ring
      rw [hsq, div_neg]; ring
  · rw [gsSpinKernel_eq_ratio (mul_pos hα hy).ne', gsSpinKernel_eq_ratio hy.ne',
      mul_div_mul_left x y hα.ne']

/-- Discontinuity of `gsSpinRatio` at `z = 1`. -/
theorem not_continuousAt_gsSpinRatio_one : ¬ ContinuousAt gsSpinRatio 1 := by
  intro hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  let z : ℝ := 1 + δ / 2
  have hz_gt : 1 < z := by dsimp [z]; linarith
  have hz_dist : dist z 1 < δ := by
    rw [Real.dist_eq]; dsimp [z]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
  have hval : gsSpinRatio z < -1 := by
    rw [gsSpinRatio_apply, ite_eq_right hz_gt.ne']
    have hden_neg : 1 - z ^ 2 < 0 := by nlinarith
    rw [lt_neg, ← div_neg, lt_div_iff₀ (neg_pos.mpr hden_neg)]
    nlinarith
  have hfar := hδ hz_dist
  have hgs1 : gsSpinRatio 1 = 0 := by rw [gsSpinRatio_apply, ite_eq_left rfl]
  rw [Real.dist_eq, hgs1, sub_zero, abs_of_neg (by linarith)] at hfar
  linarith

/-- Discontinuity of `gsSpinKernel` along the positive diagonal `(x, x)` (`x > 0`). -/
theorem not_continuousAt_gsSpinKernel_diag {x : ℝ} (hx : 0 < x) :
    ¬ ContinuousAt (fun p : ℝ × ℝ ↦ gsSpinKernel p.1 p.2) (x, x) := by
  intro hc
  have hg : ContinuousAt (fun z : ℝ ↦ (z * x, x)) 1 :=
    (continuousAt_id.mul_const x).prodMk continuousAt_const
  have hf : ContinuousAt (fun p : ℝ × ℝ ↦ gsSpinKernel p.1 p.2) ((1 : ℝ) * x, x) := by
    rwa [one_mul]
  have hcomp : ContinuousAt (fun z : ℝ ↦ gsSpinKernel (z * x) x) 1 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ gsSpinKernel p.1 p.2)
      (f := fun z : ℝ ↦ (z * x, x)) hf hg
  have heq : (fun z : ℝ ↦ gsSpinKernel (z * x) x) = gsSpinRatio := funext fun z ↦ by
    rw [gsSpinKernel_eq_ratio hx.ne', mul_div_cancel_right₀ z hx.ne']
  rw [heq] at hcomp
  exact not_continuousAt_gsSpinRatio_one hcomp

/-- Eulerian-triad twirl spin identity `Ω^{GS} = Q̇^E (Q^E)ᵀ = W + Υ̃^{GS}(V, D)` along any
differentiable invertible motion `F` admitting a locally orthogonal spectral decomposition
`V(s) = Q(s) diag(μ(s)) Q(s)ᵀ` with `Q, μ` differentiable at `t` and pairwise distinct principal
stretches at `t`. -/
theorem eulerianTriad_spin_eq_vorticity_add_eigenRelativeSpin {F Q : ℝ → Mat3}
    {μ : ℝ → Fin 3 → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hQ : DifferentiableAt ℝ Q t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hμ : DifferentiableAt ℝ μ t)
    (hV_spec : ∀ᶠ s in nhds t, leftStretch (F s) = Q s * Matrix.diagonal (μ s) * (Q s)ᵀ)
    (hμ_distinct : Pairwise fun i j ↦ μ t i ≠ μ t j) :
    deriv Q t * (Q t)ᵀ =
      (vorticity F t : Mat3) +
        (eigenRelativeSpin gsSpinKernel (leftStretchOfSym3 (leftCauchyGreenSym3 (F t)))
          (eulerianStretching F t) : Mat3) := by
  let B_t : Sym3 := leftCauchyGreenSym3 (F t)
  have hB_t : B_t ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  let V_sym : Sym3 := leftStretchOfSym3 B_t
  let Qt : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨Q t, hQ_orth.self_of_nhds⟩
  have hQQT : Q t * (Q t)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp Qt.2
  have hQTQ : (Q t)ᵀ * Q t = 1 := mem_orthogonalGroup_fin3_iff'.mp Qt.2
  have hV_t : leftStretch (F t) = (Qt : Mat3) * Matrix.diagonal (μ t) * (Qt : Mat3)ᵀ :=
    hV_spec.self_of_nhds
  have hV_Q : (V_sym : Mat3) = (Qt : Mat3) * Matrix.diagonal (μ t) * (Qt : Mat3)ᵀ :=
    (coe_leftStretchOfSym3_leftCauchyGreenSym3 (F t)).trans hV_t
  have hdiag_eq : Matrix.diagonal (μ t) = (Qt : Mat3)ᵀ * leftStretch (F t) * (Qt : Mat3) := by
    rw [hV_t]
    calc Matrix.diagonal (μ t)
        = (Q t)ᵀ * Q t * Matrix.diagonal (μ t) * ((Q t)ᵀ * Q t) := by
            rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
      _ = (Qt : Mat3)ᵀ * ((Qt : Mat3) * Matrix.diagonal (μ t) * (Qt : Mat3)ᵀ) * (Qt : Mat3) := by
            simp only [Qt, Matrix.mul_assoc]
  have hdiag_pd : (Matrix.diagonal (μ t)).PosDef := by
    rw [hdiag_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_leftStretch_of_det_ne_zero hdet).conjTranspose_mul_mul_same
        (mulVec_injective_of_transpose_mul_self hQTQ)
  have hμ_pos : ∀ k : Fin 3, 0 < μ t k := fun k ↦ Matrix.posDef_diagonal_iff.mp hdiag_pd k
  let Λ : ℝ → Mat3 := fun s ↦ Matrix.diagonal (fun k ↦ μ s k ^ 2)
  let Λ' : Mat3 := Matrix.diagonal (fun k ↦ 2 * μ t k * deriv (fun s ↦ μ s k) t)
  have hμ_k : ∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ μ s k) t :=
    fun k ↦ (differentiableAt_pi.mp hμ) k
  have hΛ_deriv : HasDerivAt Λ Λ' t := by
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hi : HasDerivAt (fun s ↦ μ s i ^ 2) (2 * μ t i * deriv (fun s ↦ μ s i) t) t :=
        (((hμ_k i).hasDerivAt.pow 2).congr_of_eventuallyEq
          (show (fun s ↦ μ s i ^ 2) =ᶠ[nhds t] (fun s ↦ μ s i) ^ 2 from
            Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      simpa only [Λ, Λ', Matrix.diagonal_apply_eq] using hi
    · simpa only [Λ, Λ', Matrix.diagonal_apply_ne _ hij] using hasDerivAt_const t (0 : ℝ)
  have hB_spec : ∀ᶠ s in nhds t, leftCauchyGreen (F s) = Q s * Λ s * (Q s)ᵀ := by
    filter_upwards [hV_spec, hQ_orth] with s hVs hQs
    have hQsT : (Q s)ᵀ * Q s = 1 := mem_orthogonalGroup_fin3_iff'.mp hQs
    calc leftCauchyGreen (F s)
        = leftStretch (F s) * leftStretch (F s) := (leftStretch_mul_self (F s)).symm
      _ = (Q s * Matrix.diagonal (μ s) * (Q s)ᵀ) *
            (Q s * Matrix.diagonal (μ s) * (Q s)ᵀ) := by rw [hVs]
      _ = Q s * Matrix.diagonal (μ s) * ((Q s)ᵀ * Q s) * Matrix.diagonal (μ s) * (Q s)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q s * (Matrix.diagonal (μ s) * Matrix.diagonal (μ s)) * (Q s)ᵀ := by
            rw [hQsT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q s * Λ s * (Q s)ᵀ := by rw [Matrix.diagonal_mul_diagonal]; simp only [Λ, sq]
  obtain ⟨hB1, hB2⟩ := hasDerivAt_leftCauchyGreen hF.hasDerivAt hdet
  have hB_prod : HasDerivAt (fun s ↦ Q s * Λ s * (Q s)ᵀ)
      ((deriv Q t * Λ t + Q t * Λ') * (Q t)ᵀ + (Q t * Λ t) * (deriv Q t)ᵀ) t :=
    ((((hQ.hasDerivAt.mul hΛ_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) :
      HasDerivAt (fun s ↦ Q s * Λ s) (deriv Q t * Λ t + Q t * Λ') t).mul
      (hasDerivAt_mat3_transpose hQ.hasDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) :
      HasDerivAt (fun s ↦ Q s * Λ s * (Q s)ᵀ)
        ((deriv Q t * Λ t + Q t * Λ') * (Q t)ᵀ + (Q t * Λ t) * (deriv Q t)ᵀ) t)
  have hB_eq := hB2.symm.trans ((hB1.congr_of_eventuallyEq
    (hB_spec.mono fun _ h ↦ h.symm)).unique hB_prod)
  let D : Mat3 := (eulerianStretching F t : Mat3)
  let W : Mat3 := (vorticity F t : Mat3)
  let ΩE : Mat3 := deriv Q t * (Q t)ᵀ
  have hΩE_skew : ΩEᵀ = -ΩE :=
    (backRotated_corotationalStep_of_eventually_orthogonal hQ.hasDerivAt
      (hasDerivAt_const t (0 : Mat3)) hQ_orth).2
  have hW_skew : Wᵀ = -W := skew3_coe_transpose (vorticity F t)
  have hBt : leftCauchyGreen (F t) = Q t * Λ t * (Q t)ᵀ := hB_spec.self_of_nhds
  have hQ_deriv_L : (deriv Q t * Λ t) * (Q t)ᵀ = ΩE * leftCauchyGreen (F t) := by
    dsimp only [ΩE]; rw [hBt]
    calc (deriv Q t * Λ t) * (Q t)ᵀ
        = deriv Q t * ((Q t)ᵀ * Q t) * Λ t * (Q t)ᵀ := by rw [hQTQ, Matrix.mul_one]
      _ = (deriv Q t * (Q t)ᵀ) * (Q t * Λ t * (Q t)ᵀ) := by simp only [Matrix.mul_assoc]
  have hQ_deriv_R : Q t * Λ t * (deriv Q t)ᵀ = -(leftCauchyGreen (F t) * ΩE) := by
    have hQΩT : Q t * (deriv Q t)ᵀ = -ΩE := by
      rw [← hΩE_skew]; dsimp only [ΩE]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hBt]
    calc Q t * Λ t * (deriv Q t)ᵀ
        = Q t * Λ t * ((Q t)ᵀ * Q t) * (deriv Q t)ᵀ := by
            rw [hQTQ, Matrix.mul_one]
      _ = (Q t * Λ t * (Q t)ᵀ) * (Q t * (deriv Q t)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = -((Q t * Λ t * (Q t)ᵀ) * ΩE) := by rw [hQΩT, Matrix.mul_neg]
  have hD_eq : (deriv F t * (F t)⁻¹).infinitesimalStrain = D := by
    simp [D, eulerianStretching_apply, coe_symPartSym3, velocityGradient_apply]
  have hW_eq : (deriv F t * (F t)⁻¹).infinitesimalRotation = W := by
    simp [W, vorticity_apply, coe_skewPartSkew3, velocityGradient_apply]
  erw [hD_eq, hW_eq] at hB_eq
  rw [Matrix.add_mul, hQ_deriv_L, hQ_deriv_R] at hB_eq
  have hcomm_eq : (ΩE - W) * leftCauchyGreen (F t) - leftCauchyGreen (F t) * (ΩE - W) =
      D * leftCauchyGreen (F t) + leftCauchyGreen (F t) * D - Q t * Λ' * (Q t)ᵀ := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    calc ΩE * leftCauchyGreen (F t) - W * leftCauchyGreen (F t) -
          (leftCauchyGreen (F t) * ΩE - leftCauchyGreen (F t) * W)
        = (ΩE * leftCauchyGreen (F t) + -(leftCauchyGreen (F t) * ΩE)) -
            (W * leftCauchyGreen (F t) - leftCauchyGreen (F t) * W) := by abel
      _ = (D * leftCauchyGreen (F t) + leftCauchyGreen (F t) * D +
            (W * leftCauchyGreen (F t) - leftCauchyGreen (F t) * W) - Q t * Λ' * (Q t)ᵀ) -
            (W * leftCauchyGreen (F t) - leftCauchyGreen (F t) * W) := by
              congr 1
              have : D * leftCauchyGreen (F t) + leftCauchyGreen (F t) * D +
                    W * leftCauchyGreen (F t) - leftCauchyGreen (F t) * W =
                  ΩE * leftCauchyGreen (F t) + Q t * Λ' * (Q t)ᵀ +
                    -(leftCauchyGreen (F t) * ΩE) := hB_eq
              calc ΩE * leftCauchyGreen (F t) + -(leftCauchyGreen (F t) * ΩE)
                  = ΩE * leftCauchyGreen (F t) + Q t * Λ' * (Q t)ᵀ +
                      -(leftCauchyGreen (F t) * ΩE) - Q t * Λ' * (Q t)ᵀ := by abel
                _ = D * leftCauchyGreen (F t) + leftCauchyGreen (F t) * D +
                      (W * leftCauchyGreen (F t) - leftCauchyGreen (F t) * W) -
                      Q t * Λ' * (Q t)ᵀ := by rw [← this]; abel
      _ = D * leftCauchyGreen (F t) + leftCauchyGreen (F t) * D - Q t * Λ' * (Q t)ᵀ := by abel
  have hcomm_conj : ((Qt : Mat3)ᵀ * (ΩE - W) * (Qt : Mat3)) * Λ t -
      Λ t * ((Qt : Mat3)ᵀ * (ΩE - W) * (Qt : Mat3)) =
      ((Qt : Mat3)ᵀ * D * (Qt : Mat3)) * Λ t + Λ t * ((Qt : Mat3)ᵀ * D * (Qt : Mat3)) - Λ' := by
    have hconj := congrArg (fun M ↦ (Qt : Mat3)ᵀ * M * (Qt : Mat3)) hcomm_eq
    have hL (X : Mat3) : (Qt : Mat3)ᵀ * (X * (Q t * Λ t * (Q t)ᵀ)) * (Qt : Mat3) =
        ((Qt : Mat3)ᵀ * X * (Qt : Mat3)) * Λ t := by
      simpa only [Qt] using (conj_transpose_mat3_mul Qt X _).symm.trans
        (by rw [conj_transpose_restore Qt (Λ t)])
    have hR (X : Mat3) : (Qt : Mat3)ᵀ * ((Q t * Λ t * (Q t)ᵀ) * X) * (Qt : Mat3) =
        Λ t * ((Qt : Mat3)ᵀ * X * (Qt : Mat3)) := by
      simpa only [Qt] using (conj_transpose_mat3_mul Qt _ X).symm.trans
        (by rw [conj_transpose_restore Qt (Λ t)])
    rw [hBt] at hconj
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul] at hconj
    rw [hL ΩE, hL W, hR ΩE, hR W, hL D, hR D,
      show (Qt : Mat3)ᵀ * (Q t * Λ' * (Q t)ᵀ) * (Qt : Mat3) = Λ' from
        conj_transpose_restore Qt Λ'] at hconj
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using hconj
  have hΔ_skew : ((Qt : Mat3)ᵀ * (ΩE - W) * (Qt : Mat3))ᵀ =
      -((Qt : Mat3)ᵀ * (ΩE - W) * (Qt : Mat3)) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sub, hΩE_skew, hW_skew, show -ΩE - -W = -(ΩE - W) from by abel,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have hconj_spin : (Qt : Mat3)ᵀ * (ΩE - W) * (Qt : Mat3) =
      (Qt : Mat3)ᵀ * (eigenRelativeSpin gsSpinKernel V_sym (eulerianStretching F t) : Mat3) *
        (Qt : Mat3) := by
    ext r c
    rw [conj_transpose_eigenRelativeSpin_apply gsSpinKernel hV_Q (eulerianStretching F t) r c]
    have hanti := ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_gsSpinKernel).1
    by_cases hrc : r = c
    · subst hrc
      have hdiag := congrFun (congrFun hΔ_skew r) r
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
      have h0 : ((Qt : Mat3)ᵀ * (ΩE - W) * (Qt : Mat3)) r r = 0 := by linarith
      rw [h0, ite_eq_left rfl]
    · have hμrc : μ t r ≠ μ t c := hμ_distinct hrc
      have hden_ne : μ t c ^ 2 - μ t r ^ 2 ≠ 0 :=
        sq_sub_sq_ne_zero (hμ_pos r) (hμ_pos c) hμrc
      have hentry := congrFun (congrFun hcomm_conj r) c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Λ, Λ', Matrix.diagonal_apply_ne _ hrc, sub_zero] at hentry
      have hΔrc : ((Qt : Mat3)ᵀ * (ΩE - W) * (Qt : Mat3)) r c =
          ((μ t r ^ 2 + μ t c ^ 2) / (μ t c ^ 2 - μ t r ^ 2)) *
            ((Qt : Mat3)ᵀ * D * (Qt : Mat3)) r c := by
        rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
        linarith [hentry]
      rw [hΔrc, ite_eq_right hμrc, hanti _ (hμ_pos r) _ (hμ_pos c), gsSpinKernel_apply,
        ite_eq_right hμrc]
      ring
  have hsub_eq : ΩE - W =
      (eigenRelativeSpin gsSpinKernel V_sym (eulerianStretching F t) : Mat3) := by
    rw [← conj_restore Qt (ΩE - W), hconj_spin, conj_restore Qt]
  exact (eq_add_of_sub_eq hsub_eq).trans (add_comm _ _)

/-- Exact Gurtin–Spear rate identity `D^{GS}/Dt[B] = 𝔸^{GS}(B).D` along any differentiable
invertible motion `F` with a locally orthogonal, differentiable Eulerian spectral triad `(Q, μ)`
having pairwise distinct stretches at `t`. -/
theorem corotationalRate_eulerianTriad_leftCauchyGreen {F Q : ℝ → Mat3} {μ : ℝ → Fin 3 → ℝ}
    {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hQ : DifferentiableAt ℝ Q t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hμ : DifferentiableAt ℝ μ t)
    (hV_spec : ∀ᶠ s in nhds t, leftStretch (F s) = Q s * Matrix.diagonal (μ s) * (Q s)ᵀ)
    (hμ_distinct : Pairwise fun i j ↦ μ t i ≠ μ t j) :
    corotationalRate (fun s ↦ deriv Q s * (Q s)ᵀ) (fun s ↦ leftCauchyGreen (F s)) t =
      (eigenStiffnessOp gsSpinKernel (leftCauchyGreenSym3 (F t)) (eulerianStretching F t) :
        Mat3) := by
  have hspin := eulerianTriad_spin_eq_vorticity_add_eigenRelativeSpin hF hdet hQ hQ_orth hμ
    hV_spec hμ_distinct
  have heig := corotationalRate_leftCauchyGreen_eigenSpin (fun _ ↦ gsSpinKernel) hF hdet
  dsimp only at heig
  rw [corotationalRate_apply] at heig ⊢
  rw [hspin]
  exact heig

/-! ### Section 3.4: Classical Positivity Tests, Figure 2, and Remark 3.5 -/

/-! #### Section 3.4 Tests (`\eqref{32}`–`\eqref{35}`) -/

/-- Zaremba–Jaumann spectral stiffness weight `z_{ij}^{ZJ} = x² + y²` (`\eqref{32}`). -/
theorem eigenZCoeff_zjSpinKernel (x y : ℝ) : eigenZCoeff zjSpinKernel x y = x ^ 2 + y ^ 2 := by
  rw [eigenZCoeff_apply, zjSpinKernel_apply, zero_mul, add_zero]

/-- Positivity of the Zaremba–Jaumann stiffness operator `eigenStiffnessOp zjSpinKernel`. -/
theorem isPositiveCorotationalOp_eigenStiffnessOp_zj :
    IsPositiveCorotationalOp (eigenStiffnessOp zjSpinKernel) :=
  (isPositiveCorotationalOp_eigenStiffnessOp_iff
    ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_zjSpinKernel).1).mpr
    fun x hx y hy ↦ by rw [eigenZCoeff_zjSpinKernel]; positivity

/-- Invertibility of the Zaremba–Jaumann stiffness operator `eigenStiffnessOp zjSpinKernel`. -/
theorem isInvertibleCorotationalOp_eigenStiffnessOp_zj :
    IsInvertibleCorotationalOp (eigenStiffnessOp zjSpinKernel) :=
  isPositiveCorotationalOp_eigenStiffnessOp_zj.isInvertibleCorotationalOp

/-- Characteristic stiffness function `\overline{g}^{GN}(z) = 2 z` for `z ≠ -1` (`\eqref{33}`). -/
theorem characteristicGBar_gnSpinRatio {z : ℝ} (hz : z ≠ -1) :
    characteristicGBar gnSpinRatio z = 2 * z := by
  have h1z : 1 + z ≠ 0 := fun h0 ↦ hz (by linarith)
  rw [characteristicGBar_apply, gnSpinRatio_apply]; field_simp [h1z]; ring

/-- Positivity of the Green–Naghdi stiffness operator `eigenStiffnessOp gnSpinKernel`. -/
theorem isPositiveCorotationalOp_eigenStiffnessOp_gn :
    IsPositiveCorotationalOp (eigenStiffnessOp gnSpinKernel) :=
  (isPositiveCorotationalOp_eigenStiffnessOp_iff
    ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_gnSpinKernel).1).mpr
    fun x hx y hy ↦ by rw [eigenZCoeff_gnSpinKernel hx hy]; positivity

/-- Invertibility of the Green–Naghdi stiffness operator `eigenStiffnessOp gnSpinKernel`. -/
theorem isInvertibleCorotationalOp_eigenStiffnessOp_gn :
    IsInvertibleCorotationalOp (eigenStiffnessOp gnSpinKernel) :=
  isPositiveCorotationalOp_eigenStiffnessOp_gn.isInvertibleCorotationalOp

/-- Characteristic logarithmic stiffness function `\overline{g}^{\log}(z) = (z² - 1) / log z`,
extended continuously by `2` at `z = 1` (`\eqref{34}`). -/
noncomputable def logCharacteristicGBar (z : ℝ) : ℝ :=
  if z = 1 then 2 else (z ^ 2 - 1) / Real.log z
/-- Unfolding lemma for `logCharacteristicGBar`. -/
theorem logCharacteristicGBar_def : logCharacteristicGBar = fun z ↦
    if z = 1 then 2 else (z ^ 2 - 1) / Real.log z := by rfl
/-- Evaluation of `logCharacteristicGBar z`. -/
@[simp, grind =] theorem logCharacteristicGBar_apply (z : ℝ) :
    logCharacteristicGBar z = if z = 1 then 2 else (z ^ 2 - 1) / Real.log z := by rfl

/-- Identification `characteristicGBar logSpinRatio z = logCharacteristicGBar z` on `(0, ∞)`. -/
theorem characteristicGBar_logSpinRatio_eq {z : ℝ} (hz : 0 < z) :
    characteristicGBar logSpinRatio z = logCharacteristicGBar z := by
  rw [characteristicGBar_apply, logSpinRatio_apply, logCharacteristicGBar_apply]
  by_cases hz1 : z = 1
  · subst hz1; norm_num [characteristicGBar_apply, logSpinRatio_apply, logCharacteristicGBar_apply]
  · have hsq : 1 - z ^ 2 ≠ 0 := fun h0 ↦ hz1 <| by
      have h1 : z ^ 2 = 1 := (sub_eq_zero.mp h0).symm
      have := congrArg Real.sqrt h1
      rwa [Real.sqrt_sq hz.le, Real.sqrt_one] at this
    have hlog : Real.log z ≠ 0 := fun h0 ↦ hz1 <| by
      rcases Real.log_eq_zero.mp h0 with rfl | rfl | rfl <;> linarith
    rw [ite_eq_right hz1, ite_eq_right hz1]; field_simp [hsq, hlog]; ring

/-- Strict positivity `0 < eigenZCoeff logSpinKernel x y` for all `x, y > 0`. -/
theorem eigenZCoeff_logSpinKernel_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < eigenZCoeff logSpinKernel x y := by
  rw [eigenZCoeff_logSpinKernel hx hy]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (by nlinarith)) (sub_neg.mpr (Real.log_lt_log hx hlt))
  · rw [ite_eq_left rfl]; positivity
  · rw [ite_eq_right hgt.ne']
    exact div_pos (sub_pos.mpr (by nlinarith)) (sub_pos.mpr (Real.log_lt_log hy hgt))

/-- Strict positivity `0 < characteristicGBar logSpinRatio z` for all `z > 0`. -/
theorem characteristicGBar_logSpinRatio_pos {z : ℝ} (hz : 0 < z) :
    0 < characteristicGBar logSpinRatio z := by
  have hz1 := eigenZCoeff_logSpinKernel_pos hz zero_lt_one
  have hratio : logSpinKernel z 1 = logSpinRatio z := by
    simpa only [div_one] using logSpinKernel_eq_ratio hz zero_lt_one
  have heq := eigenZCoeff_ratio_eq logSpinRatio one_ne_zero (x := z) (y := 1)
  simp only [eigenZCoeff_apply, div_one, one_pow, one_mul, hratio] at hz1 heq
  linarith

/-- Positivity of the logarithmic rate stiffness operator `eigenStiffnessOp logSpinKernel`. -/
theorem isPositiveCorotationalOp_eigenStiffnessOp_log :
    IsPositiveCorotationalOp (eigenStiffnessOp logSpinKernel) :=
  (isPositiveCorotationalOp_eigenStiffnessOp_iff
    ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_logSpinKernel).1).mpr
    fun _ hx _ hy ↦ eigenZCoeff_logSpinKernel_pos hx hy

/-- Invertibility of the logarithmic rate stiffness operator `eigenStiffnessOp logSpinKernel`. -/
theorem isInvertibleCorotationalOp_eigenStiffnessOp_log :
    IsInvertibleCorotationalOp (eigenStiffnessOp logSpinKernel) :=
  isPositiveCorotationalOp_eigenStiffnessOp_log.isInvertibleCorotationalOp

/-- Vanishing off-diagonal stiffness weights `z_{ij}^{GS} = 0` for `x ≠ y > 0` (`\eqref{35}`). -/
theorem eigenZCoeff_gsSpinKernel_eq_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    eigenZCoeff gsSpinKernel x y = 0 := by
  rw [eigenZCoeff_apply, gsSpinKernel_apply, ite_eq_right hxy]
  have hsq : y ^ 2 - x ^ 2 ≠ 0 := sq_sub_sq_ne_zero hx hy hxy
  field_simp [hsq]; ring

/-- Vanishing characteristic function `\overline{g}^{GS}(z) = 0` for `z ≠ ±1` (`\eqref{35}`). -/
theorem characteristicGBar_gsSpinRatio_eq_zero {z : ℝ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    characteristicGBar gsSpinRatio z = 0 := by
  have hsq : 1 - z ^ 2 ≠ 0 := fun h0 ↦ by
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0).symm with rfl | rfl <;> contradiction
  rw [characteristicGBar_apply, gsSpinRatio_apply, ite_eq_right hz1]
  field_simp [hsq]; ring

/-- Explicit non-trivial kernel witness `B ∈ SymPosDef3`, `D ≠ 0` with `d_{ii} = 0`, `d_{01} = 1`
such that `eigenStiffnessOp gsSpinKernel B D = 0` and `⟨𝔸^{GS}(B) D, D⟩ = 0`. -/
theorem exists_kernel_gsSpinKernel :
    ∃ B ∈ SymPosDef3, ∃ D : Sym3, D ≠ 0 ∧ eigenStiffnessOp gsSpinKernel B D = 0 ∧
      ⟪(eigenStiffnessOp gsSpinKernel B D : Mat3), (D : Mat3)⟫_ℝ = 0 := by
  let B : Sym3 := diagSym3 ![2, 1, 1]
  have hB : B ∈ SymPosDef3 := (diagSym3_mem_symPosDef3_iff _).mpr fun i ↦ by
    fin_cases i <;> norm_num
  let D : Sym3 := sym6CoordInv (Pi.single 3 1)
  have hD : D ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
    simp [D, coe_sym6CoordInv] at h
  let wv : Fin 3 → ℝ := ![Real.sqrt 2, 1, 1]
  have hwv_nonneg : ∀ k : Fin 3, 0 ≤ wv k := fun k ↦ by fin_cases k <;> dsimp [wv] <;> positivity
  have hwv_pos : ∀ k : Fin 3, 0 < wv k := fun k ↦ by fin_cases k <;> dsimp [wv] <;> positivity
  have hB_diag : (B : Mat3) = (1 : Matrix.orthogonalGroup (Fin 3) ℝ) *
      Matrix.diagonal (fun k ↦ wv k ^ 2) * ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ := by
    simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, B,
      coe_diagSym3]
    congr 1; ext k; fin_cases k <;> simp [wv, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hV : (leftStretchOfSym3 B : Mat3) = (1 : Matrix.orthogonalGroup (Fin 3) ℝ) *
      Matrix.diagonal wv * ((1 : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ :=
    coe_leftStretchOfSym3_eq_conj_diagonal 1 hwv_nonneg hB_diag
  have hzero : eigenStiffnessOp gsSpinKernel B D = 0 := Subtype.ext <| by
    ext r c
    have hanti := ((isEigenSpinKernel_iff _).mp isEigenSpinKernel_gsSpinKernel).1
    have hconj := conj_transpose_eigenStiffnessOp_apply hanti hB hV D r c
    simp only [OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hconj
    rw [hconj, AddSubgroup.coe_zero, Matrix.zero_apply]
    have hne : Real.sqrt 2 ≠ (1 : ℝ) := fun h ↦ by
      have hsq := congrArg (· ^ 2) h
      rw [Real.sq_sqrt (by norm_num), one_pow] at hsq; norm_num at hsq
    have hz01 : eigenZCoeff gsSpinKernel (wv 0) (wv 1) = 0 :=
      eigenZCoeff_gsSpinKernel_eq_zero (hwv_pos 0) (hwv_pos 1) hne
    have hz10 : eigenZCoeff gsSpinKernel (wv 1) (wv 0) = 0 :=
      eigenZCoeff_gsSpinKernel_eq_zero (hwv_pos 1) (hwv_pos 0) hne.symm
    have hD0 (i j : Fin 3) (h : ¬((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) : (D : Mat3) i j = 0 := by
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact False.elim (h (by decide))
        | (dsimp only [D]; rw [coe_sym6CoordInv]; simp)
    by_cases h01 : (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0)
    · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hz01, zero_mul]
      · rw [hz10, zero_mul]
    · rw [hD0 r c h01, mul_zero]
  exact ⟨B, hB, D, hD, hzero, by rw [hzero, AddSubgroup.coe_zero, inner_zero_left]⟩

/-- The Gurtin–Spear operator is not a positive corotational rate operator. -/
theorem not_isPositiveCorotationalOp_gsSpinKernel :
    ¬ IsPositiveCorotationalOp (eigenStiffnessOp gsSpinKernel) := by
  intro hpos
  obtain ⟨B, hB, D, hD, _, hinner⟩ := exists_kernel_gsSpinKernel
  have hgt := (isPosDefSym4_iff _).mp ((isPositiveCorotationalOp_iff _).mp hpos B hB) D hD
  linarith

/-- The Gurtin–Spear operator is not an invertible corotational rate operator. -/
theorem not_isInvertibleCorotationalOp_gsSpinKernel :
    ¬ IsInvertibleCorotationalOp (eigenStiffnessOp gsSpinKernel) := by
  intro hinv
  obtain ⟨B, hB, D, hD, hker, _⟩ := exists_kernel_gsSpinKernel
  exact hD (((isInvertibleCorotationalOp_iff _).mp hinv B hB D).mp hker)

/-! #### Figure 2 Properties of Positive Characteristic Functions -/

/-- Positivity of `\overline{g}^{ZJ}` on `(0, ∞)`. -/
theorem characteristicGBar_zjSpinRatio_pos (z : ℝ) : 0 < characteristicGBar zjSpinRatio z := by
  rw [characteristicGBar_zjSpinRatio]; positivity

/-- Normalization `\overline{g}^{ZJ}(1) = 2`. -/
theorem characteristicGBar_zjSpinRatio_one : characteristicGBar zjSpinRatio 1 = 2 := by
  rw [characteristicGBar_zjSpinRatio]; norm_num

/-- Slope `(\overline{g}^{ZJ})'(1) = 2` at `z = 1`. -/
theorem hasDerivAt_characteristicGBar_zjSpinRatio_one :
    HasDerivAt (characteristicGBar zjSpinRatio) 2 1 := by
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 + 1) 2 1 := by
    refine ((hasDerivAt_pow 2 (1 : ℝ)).add_const (1 : ℝ)).congr_deriv ?_
    norm_num
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall characteristicGBar_zjSpinRatio)

/-- Convexity of `\overline{g}^{ZJ}` on `[1, ∞)`. -/
theorem convexOn_characteristicGBar_zjSpinRatio :
    ConvexOn ℝ (Set.Ici 1) (characteristicGBar zjSpinRatio) := by
  have heq : characteristicGBar zjSpinRatio = fun z : ℝ ↦ z ^ 2 + 1 :=
    funext characteristicGBar_zjSpinRatio
  rw [heq]
  exact ((convexOn_pow 2).subset (Set.Ici_subset_Ici.mpr zero_le_one) (convex_Ici 1)).add_const 1

/-- Positivity of `\overline{g}^{GN}` on `(0, ∞)`. -/
theorem characteristicGBar_gnSpinRatio_pos {z : ℝ} (hz : 0 < z) :
    0 < characteristicGBar gnSpinRatio z := by
  rw [characteristicGBar_gnSpinRatio (by linarith)]; positivity

/-- Normalization `\overline{g}^{GN}(1) = 2`. -/
theorem characteristicGBar_gnSpinRatio_one : characteristicGBar gnSpinRatio 1 = 2 := by
  rw [characteristicGBar_gnSpinRatio (by norm_num)]; norm_num

/-- Slope `(\overline{g}^{GN})'(1) = 2` at `z = 1`. -/
theorem hasDerivAt_characteristicGBar_gnSpinRatio_one :
    HasDerivAt (characteristicGBar gnSpinRatio) 2 1 := by
  have hev : characteristicGBar gnSpinRatio =ᶠ[nhds (1 : ℝ)] fun z : ℝ ↦ 2 * z :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 1))
      fun z hz ↦ characteristicGBar_gnSpinRatio (Set.mem_Ioi.mp hz).ne'
  have hd : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 1 := by
    refine ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).congr_deriv ?_
    norm_num
  exact hd.congr_of_eventuallyEq hev

/-- Convexity of `\overline{g}^{GN}` on `[1, ∞)`. -/
theorem convexOn_characteristicGBar_gnSpinRatio :
    ConvexOn ℝ (Set.Ici 1) (characteristicGBar gnSpinRatio) := by
  have hconv : ConvexOn ℝ (Set.Ici (1 : ℝ)) fun z : ℝ ↦ 2 * z :=
    (convexOn_id (convex_Ici 1)).smul (by norm_num : (0 : ℝ) ≤ 2)
  exact hconv.congr fun z hz ↦ (characteristicGBar_gnSpinRatio (by
    linarith [Set.mem_Ici.mp hz])).symm

/-- Positivity of `logCharacteristicGBar` on `(0, ∞)`. -/
theorem logCharacteristicGBar_pos {z : ℝ} (hz : 0 < z) : 0 < logCharacteristicGBar z := by
  rw [← characteristicGBar_logSpinRatio_eq hz]
  exact characteristicGBar_logSpinRatio_pos hz

/-- Normalization `logCharacteristicGBar 1 = 2`. -/
theorem logCharacteristicGBar_one : logCharacteristicGBar 1 = 2 := by
  rw [logCharacteristicGBar_apply, ite_eq_left rfl]

/-- Continuity of `logCharacteristicGBar` on `(0, ∞)`. -/
theorem continuousOn_logCharacteristicGBar : ContinuousOn logCharacteristicGBar (Set.Ioi 0) :=
  have hc : ContinuousOn (fun z : ℝ ↦ z ^ 2 + 1 + logSpinRatio z * (z ^ 2 - 1)) (Set.Ioi 0) :=
    (((continuousOn_pow 2 : ContinuousOn (fun z : ℝ ↦ z ^ 2) (Set.Ioi 0)).add
      continuousOn_const).add
      (continuousOn_logSpinRatio.mul
        ((continuousOn_pow 2 : ContinuousOn (fun z : ℝ ↦ z ^ 2) (Set.Ioi 0)).sub
          continuousOn_const)))
  hc.congr fun z hz ↦
    (characteristicGBar_logSpinRatio_eq hz).symm.trans (characteristicGBar_apply logSpinRatio z)

/-- Slope `(logCharacteristicGBar)'(1) = 2` at `z = 1` via cubic Taylor remainder of `exp`. -/
theorem hasDerivAt_logCharacteristicGBar_one : HasDerivAt logCharacteristicGBar 2 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlog_tend : Filter.Tendsto Real.log (nhdsWithin (1 : ℝ) {1}ᶜ) (nhds 0) :=
    ((Real.continuousAt_log one_ne_zero).continuousWithinAt).tendsto.trans (by
      rw [Real.log_one])
  have hbound : ∀ᶠ z in nhdsWithin (1 : ℝ) {1}ᶜ,
      |slope logCharacteristicGBar 1 z - 2| ≤ 8 * |Real.log z| := by
    have hpos : ∀ᶠ z in nhdsWithin (1 : ℝ) {1}ᶜ, 0 < z :=
      continuousWithinAt_id.eventually (isOpen_Ioi.mem_nhds zero_lt_one)
    have hsmall : ∀ᶠ z in nhdsWithin (1 : ℝ) {1}ᶜ, |Real.log z| ≤ 1 / 2 :=
      (hlog_tend.eventually (Metric.closedBall_mem_nhds (0 : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hz ↦ by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hz
    have hne : ∀ᶠ z in nhdsWithin (1 : ℝ) {1}ᶜ, z ≠ 1 := eventually_mem_nhdsWithin
    filter_upwards [hpos, hsmall, hne] with z hz hlog hz1
    set u : ℝ := Real.log z
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rcases Real.log_eq_zero.mp h0 with h | h | h
      · linarith
      · exact hz1 h
      · linarith
    set r : ℝ := Real.exp (2 * u) - (1 + 2 * u + 2 * u ^ 2)
    have hr : |r| ≤ 2 * |u| ^ 3 := abs_exp_two_sub_poly_le hlog
    have hs : |Real.exp u - (1 + u)| ≤ u ^ 2 := by
      simpa only [sub_add_eq_sub_sub] using
        Real.abs_exp_sub_one_sub_id_le (hlog.trans (by norm_num))
    have hz_eq : z = Real.exp u := (Real.exp_log hz).symm
    have hz_sq : z ^ 2 = Real.exp (2 * u) := by
      calc z ^ 2 = Real.exp u ^ 2 := by rw [hz_eq]
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; simp
    have hdiff_eq : logCharacteristicGBar z - 2 - 2 * (z - 1) =
        r / u - 2 * (Real.exp u - (1 + u)) := by
      rw [logCharacteristicGBar_apply, ite_eq_right hz1, hz_sq]
      nth_rw 2 [hz_eq]
      change (Real.exp (2 * u) - 1) / u - 2 - 2 * (Real.exp u - 1) = _
      dsimp only [r]; field_simp [hu_ne]; ring
    have hnum_ub : |logCharacteristicGBar z - 2 - 2 * (z - 1)| ≤ 4 * |u| ^ 2 := by
      rw [hdiff_eq]
      calc |r / u - 2 * (Real.exp u - (1 + u))|
          ≤ |r / u| + |2 * (Real.exp u - (1 + u))| := abs_sub _ _
        _ = |r| / |u| + 2 * |Real.exp u - (1 + u)| := by
              rw [abs_div, abs_mul, abs_two]
        _ ≤ (2 * |u| ^ 3) / |u| + 2 * u ^ 2 := by gcongr
        _ = 4 * |u| ^ 2 := by
              have hne_u := abs_ne_zero.mpr hu_ne; field_simp [hne_u]; rw [sq_abs u]; ring
    have hden_lb : (1 / 2 : ℝ) * |u| ≤ |z - 1| := by
      have htri := abs_sub_abs_le_abs_sub u (-(Real.exp u - (1 + u)))
      rw [abs_neg, show u - -(Real.exp u - (1 + u)) = Real.exp u - 1 by ring, ← hz_eq] at htri
      rw [← hz_eq] at hs
      have hquad : u ^ 2 ≤ (1 / 2 : ℝ) * |u| := by
        rw [← sq_abs u, sq]
        exact mul_le_mul_of_nonneg_right hlog (abs_nonneg u)
      linarith
    have hslope : slope logCharacteristicGBar 1 z - 2 =
        (logCharacteristicGBar z - 2 - 2 * (z - 1)) / (z - 1) := by
      rw [slope_def_field, logCharacteristicGBar_one]
      have hzne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hzne]
    rw [hslope, abs_div]
    have hu_pos : 0 < (1 / 2 : ℝ) * |u| := mul_pos (by norm_num) (abs_pos.mpr hu_ne)
    calc |logCharacteristicGBar z - 2 - 2 * (z - 1)| / |z - 1|
        ≤ (4 * |u| ^ 2) / ((1 / 2 : ℝ) * |u|) := by gcongr
      _ = 8 * |u| := by have hne_u := abs_ne_zero.mpr hu_ne; field_simp [hne_u]; ring
  have hzero : Filter.Tendsto (fun z : ℝ ↦ 8 * |Real.log z|) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    simpa only [abs_zero, mul_zero] using hlog_tend.abs.const_mul 8
  have hsub : Filter.Tendsto (fun z : ℝ ↦ slope logCharacteristicGBar 1 z - 2)
      (nhdsWithin 1 {1}ᶜ) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero
      (hbound.mono fun z hz ↦ neg_le_of_abs_le hz)
      (hbound.mono fun z hz ↦ le_of_abs_le hz)
  simpa only [sub_add_cancel, zero_add] using hsub.add_const 2

private noncomputable def logGBarDeriv1 (z : ℝ) : ℝ :=
  (2 * z ^ 2 * Real.log z - z ^ 2 + 1) / (z * Real.log z ^ 2)

private noncomputable def logGBarDeriv2 (z : ℝ) : ℝ :=
  ((2 * Real.log z ^ 2 - 3 * Real.log z + 2) * z ^ 2 - (Real.log z + 2)) /
    (z ^ 2 * Real.log z ^ 3)

/-- Convexity of `logCharacteristicGBar` on `[1, ∞)`. -/
theorem convexOn_logCharacteristicGBar : ConvexOn ℝ (Set.Ici 1) logCharacteristicGBar := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1) (f' := logGBarDeriv1)
    (f'' := logGBarDeriv2)
    (continuousOn_logCharacteristicGBar.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)) ?_ ?_ ?_
  · intro z hz
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := lt_trans zero_lt_one hz
    have hlog_pos : 0 < Real.log z := Real.log_pos hz
    have hd : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) / Real.log x) (logGBarDeriv1 z) z := by
      have hdiv := ((hasDerivAt_pow 2 z).sub_const 1).div (Real.hasDerivAt_log hz_pos.ne')
        hlog_pos.ne'
      refine hdiv.congr_deriv ?_
      dsimp only [logGBarDeriv1]
      field_simp [hz_pos.ne', hlog_pos.ne']; ring
    have hev : logCharacteristicGBar =ᶠ[nhdsWithin z (interior (Set.Ici 1))]
        fun x : ℝ ↦ (x ^ 2 - 1) / Real.log x := by
      rw [interior_Ici]
      exact nhdsWithin_le_nhds ((Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hz))
        fun x hx ↦ by rw [logCharacteristicGBar_apply, ite_eq_right (Set.mem_Ioi.mp hx).ne'])
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq hev ?_
    rw [logCharacteristicGBar_apply, ite_eq_right hz.ne']
  · intro z hz
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := lt_trans zero_lt_one hz
    have hlog_pos : 0 < Real.log z := Real.log_pos hz
    have hN : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 * Real.log x - x ^ 2 + 1)
        (4 * z * Real.log z) z := by
      have h1 := ((hasDerivAt_pow 2 z).const_mul 2).mul (Real.hasDerivAt_log hz_pos.ne')
      have h2 := h1.sub (hasDerivAt_pow 2 z) |>.add_const 1
      refine h2.congr_deriv ?_
      field_simp [hz_pos.ne']; ring
    have hD : HasDerivAt (fun x : ℝ ↦ x * Real.log x ^ 2)
        (Real.log z ^ 2 + 2 * Real.log z) z := by
      have hpow : HasDerivAt (fun x : ℝ ↦ Real.log x ^ 2) (2 * Real.log z * z⁻¹) z := by
        convert (Real.hasDerivAt_log hz_pos.ne').pow 2 using 1
        norm_num
      have hmul := (hasDerivAt_id z).mul hpow
      refine hmul.congr_deriv ?_
      simp only [id_eq]; field_simp [hz_pos.ne']
    have hden_ne : z * Real.log z ^ 2 ≠ 0 := mul_ne_zero hz_pos.ne' (pow_ne_zero 2 hlog_pos.ne')
    exact (hN.div hD hden_ne).congr_deriv (by
      dsimp only [logGBarDeriv2]; field_simp [hz_pos.ne', hlog_pos.ne']; ring) |>.hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := lt_trans zero_lt_one hz
    have hlog_pos : 0 < Real.log z := Real.log_pos hz
    set u : ℝ := Real.log z
    have hquad : 0 ≤ 2 * u ^ 2 - 3 * u + 2 := by nlinarith [sq_nonneg (u - 3 / 4)]
    have hexp_ge : 1 + 2 * u + 2 * u ^ 2 + (4 / 3 : ℝ) * u ^ 3 ≤ Real.exp (2 * u) := by
      have hs := Real.sum_le_exp_of_nonneg (x := 2 * u) (by positivity) 4
      have hsum : ∑ m ∈ Finset.range 4, (2 * u) ^ m / (m.factorial : ℝ) =
          1 + 2 * u + 2 * u ^ 2 + (4 / 3 : ℝ) * u ^ 3 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        simp only [Nat.factorial_zero, Nat.factorial_succ]
        norm_num; ring
      rwa [hsum] at hs
    have hz_sq : z ^ 2 = Real.exp (2 * u) := by
      calc z ^ 2 = Real.exp u ^ 2 := by rw [Real.exp_log hz_pos]
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; simp
    have hnum_nn : 0 ≤ (2 * u ^ 2 - 3 * u + 2) * z ^ 2 - (u + 2) := by
      rw [hz_sq]
      have h1 : (2 * u ^ 2 - 3 * u + 2) * (1 + 2 * u + 2 * u ^ 2 + (4 / 3 : ℝ) * u ^ 3) ≤
          (2 * u ^ 2 - 3 * u + 2) * Real.exp (2 * u) := mul_le_mul_of_nonneg_left hexp_ge hquad
      have h2 : (2 * u ^ 2 - 3 * u + 2) * (1 + 2 * u + 2 * u ^ 2 + (4 / 3 : ℝ) * u ^ 3) =
          (u + 2) + (2 / 3 : ℝ) * u ^ 3 + (8 / 3 : ℝ) * u ^ 5 := by ring
      have h3 : (0 : ℝ) ≤ (2 / 3 : ℝ) * u ^ 3 + (8 / 3 : ℝ) * u ^ 5 := by positivity
      linarith
    dsimp only [logGBarDeriv2]
    exact div_nonneg hnum_nn (mul_nonneg (sq_nonneg z) (pow_nonneg hlog_pos.le 3))

/-! #### Remark 3.5: General Invertible Operators vs. Continuous Ratio Kernels -/

/-- An abstract major-symmetric, invertible (bijective) linear operator on `Sym3` need not be
positive definite (e.g., `-id`), unlike the constrained material-spin family. -/
theorem exists_majorSymmetric_invertible_not_posDef :
    ∃ 𝔸 : Sym3 →ₗ[ℝ] Sym3, IsMajorSymmetric 𝔸 ∧ Function.Bijective 𝔸 ∧
      (∀ D : Sym3, 𝔸 D = 0 ↔ D = 0) ∧ ¬ IsPosDefSym4 𝔸 := by
  refine ⟨-LinearMap.id, ?_, ?_, fun D ↦ by simp, fun hpos ↦ ?_⟩
  · rw [isMajorSymmetric_iff]; intro S₁ S₂
    simp only [LinearMap.neg_apply, LinearMap.id_apply, AddSubgroup.coe_neg, inner_neg_left,
      real_inner_comm]
  · refine ⟨fun D₁ D₂ h ↦ ?_, fun D ↦ ⟨-D, by simp⟩⟩
    simpa only [LinearMap.neg_apply, LinearMap.id_apply, neg_inj] using h
  · have h1 : (sym3One : Sym3) ≠ 0 := fun h0 ↦ by
      have := congrFun (congrFun (congrArg Subtype.val h0) 0) 0; simp at this
    have hgt := (isPosDefSym4_iff _).mp hpos sym3One h1
    simp only [LinearMap.neg_apply, LinearMap.id_apply, AddSubgroup.coe_neg, inner_neg_left,
      coe_sym3One] at hgt
    have htr : ⟪(1 : Mat3), (1 : Mat3)⟫_ℝ = 3 := by
      rw [frobenius_inner_mat3_one_right]; simp [Matrix.trace]
    linarith

/-- For any continuous ratio spin kernel `gRatio` on `(0, ∞)` satisfying `gRatio z⁻¹ = -gRatio z`,
invertibility of the induced stiffness operator implies strict positivity via `\overline{g}(1) = 2`
and the intermediate value theorem. -/
theorem isPositiveCorotationalOp_of_continuousOn_ratio_invertible {gRatio : ℝ → ℝ}
    (hcont : ContinuousOn gRatio (Set.Ioi 0)) (hg : ∀ z > 0, gRatio z⁻¹ = -gRatio z)
    (hinv : IsInvertibleCorotationalOp (eigenStiffnessOp (fun x y ↦ gRatio (x / y)))) :
    IsPositiveCorotationalOp (eigenStiffnessOp (fun x y ↦ gRatio (x / y))) := by
  have hnz : ∀ z > 0, characteristicGBar gRatio z ≠ 0 :=
    (isInvertibleCorotationalOp_ratio_iff hg).mp hinv
  have hcont_gbar : ContinuousOn (characteristicGBar gRatio) (Set.Ioi 0) :=
    have hc : ContinuousOn (fun z : ℝ ↦ z ^ 2 + 1 + gRatio z * (z ^ 2 - 1)) (Set.Ioi 0) :=
      (((continuousOn_pow 2 : ContinuousOn (fun z : ℝ ↦ z ^ 2) (Set.Ioi 0)).add
        continuousOn_const).add
        (hcont.mul
          ((continuousOn_pow 2 : ContinuousOn (fun z : ℝ ↦ z ^ 2) (Set.Ioi 0)).sub
            continuousOn_const)))
    hc.congr fun z _ ↦ characteristicGBar_apply gRatio z
  have h1 : characteristicGBar gRatio 1 = 2 := by rw [characteristicGBar_apply]; ring
  rw [isPositiveCorotationalOp_ratio_iff hg]
  intro z hz
  by_contra hle
  push Not at hle
  have hlt : characteristicGBar gRatio z < 0 := lt_of_le_of_ne hle (hnz z hz)
  rcases lt_trichotomy z 1 with hz1 | rfl | h1z
  · have hmem : (0 : ℝ) ∈ Set.Icc (characteristicGBar gRatio z) (characteristicGBar gRatio 1) :=
      ⟨hlt.le, by linarith [h1]⟩
    have hivt := intermediate_value_Icc hz1.le
      (hcont_gbar.mono fun x hx ↦ lt_of_lt_of_le hz hx.1) hmem
    rcases hivt with ⟨c, hc, hc0⟩
    exact hnz c (lt_of_lt_of_le hz hc.1) hc0
  · linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (characteristicGBar gRatio z) (characteristicGBar gRatio 1) :=
      ⟨hlt.le, by linarith [h1]⟩
    have hivt := intermediate_value_Icc' h1z.le
      (hcont_gbar.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1) hmem
    rcases hivt with ⟨c, hc, hc0⟩
    exact hnz c (lt_of_lt_of_le zero_lt_one hc.1) hc0

end Papers.arxiv_2409_19707
