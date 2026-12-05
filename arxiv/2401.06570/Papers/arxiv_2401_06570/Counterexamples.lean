module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06570.Basic
public import Papers.arxiv_2401_06570.ContinuumAndResonance
public import Papers.arxiv_2401_06570.DiscreteCMC
public import Papers.arxiv_2401_06570.DiscreteCircle
public import Papers.arxiv_2401_06570.IsothermicAndDarboux
public import Papers.arxiv_2401_06570.PolarisedCurves
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Statement Discrepancies in arXiv:2401.06570v1

Explicit, self-contained counterexamples on genuine `ℤ × ℤ → ℍ` and `ℤ → ℍ` carriers satisfying
all standing nondegeneracy assumptions of Joseph Cho, Katrin Leschke, and Yuta Ogata, *Discrete
constant mean curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`), witnessing four statement discrepancies
documented under `## Formalization Notes` in `Papers/arxiv_2401_06570/README.md`.

## Main declarations

- `skewLattice`, `skewLattice_isClosedDualForm`, `skewLattice_crossRatio`,
  `skewLattice_not_isDiscreteIsothermic`, `counterexample_closedDualForm_not_isothermic`:
  planar parallelogram lattice whose dual `1`-form is closed for every edge-labeling `(μh, μv)`,
  yet whose quadrilateral cross-ratio is `-(1/2) i ∉ ℝ`, disproving the claim that closedness of
  the dual `1`-form implies discrete isothermicity.
- `cyl4`, `cyl4MuH`, `cyl4MuV`, `cyl4ShiftedDual`, `cyl4_isDiscreteCMCWith`,
  `cyl4ShiftedDual_vert_crossRatio_zero`, `cyl4ShiftedDual_not_isDarbouxTransform`,
  `counterexample_cmcDef_not_darboux`: 4-gon discrete circular cylinder with an axially shifted
  Christoffel dual at constant squared distance `5` (`H = 1 / √5`) whose vertical-edge cross-ratio
  has nonzero `k`-component `4/25`, disproving the unguarded claim that every constant-distance
  Christoffel dual is a Darboux transform.
- `rectCMC`, `rectMuH`, `rectMuV`, `rectCMCDual`, `rectDarboux`, `rectDarbouxParallel`,
  `rectDarbouxUnscaledDual`, `rectCMC_isParallelCMCWith`, `rectDarboux_isDarbouxTransform`,
  `rectDarboux_isParallelCMC_scaled`, `rectDarboux_isParallelCMC_unscaled`,
  `counterexample_cmcCond_converse`: 4-vertex parallel cmc-`1/2` surface with a pure-imaginary
  Darboux transform (`ν = -1/5`) that is again parallel cmc (both scaled with `H = 1/4` and
  unscaled with `H = √(2/17)` via its Bianchi parallel surface), yet satisfies
  `|fhat v - fstar v|² = 18 ≠ 9 = H⁻² (1 - H² / ν)` at every vertex `v`.
- `circleJordanA`, `circleJordanA_solves_recurrence`, `not_isResonancePoint_nuRes_zero`,
  `not_isResonancePoint_nuRes_mul_period`, `counterexample_resonance_k_zero`: double-root
  Jordan-block obstruction and concrete `M = 4, ρ = 1` witness showing that `k = 0` (and every
  `k ∈ ρ M ℤ`) yields `ν = 1 / (4α)`, which is never a resonance point of a discrete circle.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`):
  - Section 2.2.1 (lines 456–459): claim that `f` is discrete isothermic iff the dual `1`-form `ω`
    is closed around every elementary quadrilateral.
  - Section 2.2.3 (, lines 599–607; , lines 609–612):
    claim that every constant-distance Christoffel dual `f*` of a discrete cmc-`H` surface is a
    Darboux transform with spectral parameter `H²`.
  - Section 2.2.3 (, lines 616–622): converse claim that a discrete cmc
    Darboux transform `\hat{f}` of a discrete cmc-`H` surface must satisfy
    `|\hat{f}_i - f^*_i|² = H⁻² (1 - H² / ν)` at some vertex `i`.
  - Section 4.1 (, lines 888–892): unguarded resonance-point formula at
    `k = 0` (where `\sin(kπ / (ρM)) = 0` gives the non-resonant double root `ν = 1 / (4α)`).

## Formalization notes

This module provides the compiling counterexamples accompanying `## Formalization Notes` in
`Papers/arxiv_2401_06570/README.md`; the corresponding repaired theorems are proved in
`IsothermicAndDarboux.lean` (`isDiscreteIsothermic_iff_flatMatrixQuad`,
`isDiscreteIsothermic_iff_forall_flatHP1Quad`), `DiscreteCMC.lean`
(`isDiscreteCMCWith_isDarbouxTransform`, `isParallelCMC_bianchi_iff`), and `DiscreteCircle.lean`
(`discreteCircle_isResonancePoint_iff`).
-/

public section

open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### Private algebraic helpers -/

section PrivateHelpers

private lemma pure_smul_mem {r : ℝ} {q : ℍ} (hq : q ∈ imagSpace) : r • q ∈ imagSpace := by
  rw [mem_imagSpace_iff] at hq ⊢
  simp [hq]

private lemma pure_add_mem {p q : ℍ} (hp : p ∈ imagSpace) (hq : q ∈ imagSpace) :
    p + q ∈ imagSpace :=
  hp.add hq

private lemma pure_sub_mem {p q : ℍ} (hp : p ∈ imagSpace) (hq : q ∈ imagSpace) :
    p - q ∈ imagSpace :=
  hp.sub hq

private lemma quat_smul_inv (r : ℝ) (q : ℍ) : (r • q)⁻¹ = r⁻¹ • q⁻¹ := by
  rw [← Quaternion.coe_mul_eq_smul, mul_inv_rev, ← Quaternion.coe_inv,
    ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]

private lemma quatJ_mul_coeComplex_re (z : ℂ) : (quatJ * (z : ℍ)).re = 0 := by
  simp

private lemma quatJ_mul_coeComplex_mem_imagSpace (z : ℂ) : quatJ * (z : ℍ) ∈ imagSpace :=
  mem_imagSpace_iff.2 (quatJ_mul_coeComplex_re z)

private lemma quatJ_mul_coeComplex_normSq (z : ℂ) : (quatJ * (z : ℍ)).normSq = ‖z‖ ^ 2 := by
  rw [map_mul, quatJ_normSq, one_mul, Quaternion.normSq_eq_norm_mul_self, norm_coeComplex, sq]

private lemma quatJ_mul_coeComplex_mul_quatI (z : ℂ) :
    (quatJ * (z : ℍ)) * quatI = -(quatI * (quatJ * (z : ℍ))) := by
  ext <;> simp

private lemma normSq_add_quatI_quatJ_coeComplex (a b : ℝ) (z : ℂ) :
    (a • quatI + b • (quatJ * (z : ℍ))).normSq = a ^ 2 + b ^ 2 * ‖z‖ ^ 2 := by
  have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  rw [← hns, Complex.normSq_apply, Quaternion.normSq_def']
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, quatI_re, quatI_imI, quatI_imJ,
    quatI_imK, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK,
    Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
    Quaternion.imK_coeComplex, smul_eq_mul]
  ring

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast ((-1 : ℝ) ^ k) 2, ← zpow_mul, mul_comm, zpow_mul]
  norm_num

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← sq, neg_one_zpow_sq]

private lemma neg_one_zpow_add_one (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_neg_one]

private lemma neg_one_zpow_ne_zero (k : ℤ) : (-1 : ℝ) ^ k ≠ 0 :=
  zpow_ne_zero k (by norm_num)

private lemma normSq_linComb_quatI_quatJ (a b : ℝ) :
    (a • quatI + b • quatJ).normSq = a ^ 2 + b ^ 2 := by
  simp only [Quaternion.normSq_def', QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
    QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    quatI_re, quatI_imI, quatI_imJ, quatI_imK, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK,
    smul_eq_mul]
  ring

private lemma inv_linComb_quatI_quatJ (a b : ℝ) :
    (a • quatI + b • quatJ)⁻¹ =
      -((a ^ 2 + b ^ 2)⁻¹ • (a • quatI + b • quatJ)) := by
  have hp : a • quatI + b • quatJ ∈ imagSpace :=
    pure_add_mem (pure_smul_mem quatI_mem_imagSpace) (pure_smul_mem quatJ_mem_imagSpace)
  rw [inv_eq_neg_div_normSq_of_pure hp, normSq_linComb_quatI_quatJ]

private lemma coeComplex_sub (z w : ℂ) : ((z - w : ℂ) : ℍ) = (z : ℍ) - (w : ℍ) := by
  ext <;> simp

private lemma coeComplex_eq_zero_iff {z : ℂ} : (z : ℍ) = 0 ↔ z = 0 :=
  ⟨fun h ↦ Complex.ext (by simpa using congrArg QuaternionAlgebra.re h)
      (by simpa using congrArg QuaternionAlgebra.imI h),
    fun h ↦ by simp [h]⟩

end PrivateHelpers

/-! ### 1. Discrepancy 1: closed dual `1`-form does not imply discrete isothermicity -/

section ClosedDualFormNotIsothermic

/-- Planar parallelogram lattice `f(m, n) = m + n(1 + i)` in `ℂ ⊂ ℍ`, used to witness that
closedness of the dual `1`-form `ω` does not imply discrete isothermicity. -/
noncomputable def skewLattice (v : ℤ × ℤ) : ℍ :=
  (v.1 : ℝ) • (1 : ℍ) + (v.2 : ℝ) • ((1 : ℍ) + quatI)

/-- Unfolding identity for `skewLattice`. -/
theorem skewLattice_def (v : ℤ × ℤ) :
    skewLattice v = (v.1 : ℝ) • (1 : ℍ) + (v.2 : ℝ) • ((1 : ℍ) + quatI) := by
  rfl

/-- Every horizontal edge difference of `skewLattice` equals `-1`. -/
theorem skewLattice_horiz_sub (m n : ℤ) :
    skewLattice (m, n) - skewLattice (m + 1, n) = -1 := by
  simp only [skewLattice_def, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

/-- Every vertical edge difference of `skewLattice` equals `-(1 + i)`. -/
theorem skewLattice_vert_sub (m n : ℤ) :
    skewLattice (m, n) - skewLattice (m, n + 1) = -((1 : ℍ) + quatI) := by
  simp only [skewLattice_def, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

/-- Horizontally adjacent vertices of `skewLattice` are distinct. -/
theorem skewLattice_horiz_ne (m n : ℤ) : skewLattice (m, n) ≠ skewLattice (m + 1, n) := by
  intro heq
  have h0 : (-1 : ℍ) = 0 := by rw [← skewLattice_horiz_sub m n, heq, sub_self]
  exact neg_ne_zero.mpr one_ne_zero h0

/-- Vertically adjacent vertices of `skewLattice` are distinct. -/
theorem skewLattice_vert_ne (m n : ℤ) : skewLattice (m, n) ≠ skewLattice (m, n + 1) := by
  intro heq
  have h0 : -((1 : ℍ) + quatI) = 0 := by rw [← skewLattice_vert_sub m n, heq, sub_self]
  have him := congrArg QuaternionAlgebra.imI h0
  simp at him

/-- The dual `1`-form of `skewLattice` is closed on every elementary quadrilateral for every
choice of edge-labeling functions `(μh, μv)`. -/
theorem skewLattice_isClosedDualForm (μh μv : ℤ → ℝ) :
    IsClosedDualForm skewLattice μh μv := by
  refine (isClosedDualForm_iff _ _ _).2 fun m n ↦ ?_
  rw [dualFormH_def, dualFormH_def, dualFormV_def, dualFormV_def,
    skewLattice_horiz_sub m n, skewLattice_horiz_sub m (n + 1),
    skewLattice_vert_sub (m + 1) n, skewLattice_vert_sub m n]
  abel

/-- Every elementary quadrilateral of `skewLattice` has non-real cross-ratio `-(1/2) • i`. -/
theorem skewLattice_crossRatio (m n : ℤ) :
    quatCrossRatio (skewLattice (m, n)) (skewLattice (m + 1, n))
        (skewLattice (m + 1, n + 1)) (skewLattice (m, n + 1)) =
      -((1 / 2 : ℝ) • quatI) := by
  have hcd : skewLattice (m + 1, n + 1) - skewLattice (m, n + 1) = 1 := by
    rw [← neg_sub (skewLattice (m, n + 1)), skewLattice_horiz_sub, neg_neg]
  have hda : skewLattice (m, n + 1) - skewLattice (m, n) = (1 : ℍ) + quatI := by
    rw [← neg_sub (skewLattice (m, n)), skewLattice_vert_sub, neg_neg]
  have hinv : ((1 : ℍ) + quatI)⁻¹ = (1 / 2 : ℝ) • ((1 : ℍ) - quatI) := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp
    norm_num
  rw [quatCrossRatio_def, skewLattice_horiz_sub, skewLattice_vert_sub, hcd, hda,
    inv_neg, neg_mul, mul_neg, neg_neg, mul_one, one_mul, hinv]
  ext <;> simp
  norm_num

/-- `skewLattice` is not discrete isothermic for any pair of real edge-labeling functions
`(μh, μv)`. -/
theorem skewLattice_not_isDiscreteIsothermic :
    ¬ ∃ μh μv : ℤ → ℝ, IsDiscreteIsothermic skewLattice μh μv := by
  rintro ⟨μh, μv, hiso⟩
  have hcr := hiso.crossRatio_eq 0 0
  rw [skewLattice_crossRatio 0 0] at hcr
  have him := congrArg QuaternionAlgebra.imI hcr
  simp only [QuaternionAlgebra.imI_neg, QuaternionAlgebra.imI_smul, quatI_imI, smul_eq_mul,
    mul_one, Quaternion.imI_coe] at him
  norm_num at him

/-- Bundled counterexample to the Section 2.2.1 claim that closedness of the dual `1`-form `ω`
implies discrete isothermicity: `skewLattice` has distinct adjacent vertices and a closed dual
`1`-form for every edge-labeling (in particular for nowhere-vanishing real labels), yet is not
discrete isothermic for any `(μh, μv)`. -/
theorem counterexample_closedDualForm_not_isothermic :
    (∀ m n, skewLattice (m, n) ≠ skewLattice (m + 1, n)) ∧
    (∀ m n, skewLattice (m, n) ≠ skewLattice (m, n + 1)) ∧
    (∀ μh μv : ℤ → ℝ, IsClosedDualForm skewLattice μh μv) ∧
    ¬ ∃ μh μv : ℤ → ℝ, IsDiscreteIsothermic skewLattice μh μv :=
  ⟨skewLattice_horiz_ne, skewLattice_vert_ne, skewLattice_isClosedDualForm,
    skewLattice_not_isDiscreteIsothermic⟩

end ClosedDualFormNotIsothermic

/-! ### 2. Discrepancy 2: constant-distance Christoffel dual not a Darboux transform -/

section CMCDualNotDarboux

/-- The 4-gon discrete circular cylinder `f(m, n) = n i + j i^m` in `\mathrm{Im}\,\mathbb{H}`. -/
noncomputable def cyl4 (v : ℤ × ℤ) : ℍ :=
  (v.2 : ℝ) • quatI + quatJ * (((Complex.I ^ v.1 : ℂ) : ℍ))

/-- Unfolding identity for `cyl4`. -/
theorem cyl4_def (v : ℤ × ℤ) :
    cyl4 v = (v.2 : ℝ) • quatI + quatJ * (((Complex.I ^ v.1 : ℂ) : ℍ)) := by rfl

/-- Constant horizontal cross-ratio factorising function `μh ≡ 1/2` of `cyl4`. -/
noncomputable def cyl4MuH : ℤ → ℝ := fun _ ↦ (2 : ℝ)⁻¹

/-- Unfolding identity for `cyl4MuH`. -/
theorem cyl4MuH_def (m : ℤ) : cyl4MuH m = (2 : ℝ)⁻¹ := by rfl

/-- Constant vertical cross-ratio factorising function `μv ≡ -1` of `cyl4`. -/
def cyl4MuV : ℤ → ℝ := fun _ ↦ -1

/-- Unfolding identity for `cyl4MuV`. -/
theorem cyl4MuV_def (n : ℤ) : cyl4MuV n = -1 := by rfl

/-- Axially shifted Christoffel dual `f*(m, n) = (n + 1) i - j i^m` of `cyl4`, translated by
`+i` along the cylinder axis relative to the orthogonal parallel cylinder `-j i^m + n i`. -/
noncomputable def cyl4ShiftedDual (v : ℤ × ℤ) : ℍ :=
  ((v.2 + 1 : ℤ) : ℝ) • quatI - quatJ * (((Complex.I ^ v.1 : ℂ) : ℍ))

/-- Unfolding identity for `cyl4ShiftedDual`. -/
theorem cyl4ShiftedDual_def (v : ℤ × ℤ) :
    cyl4ShiftedDual v = ((v.2 + 1 : ℤ) : ℝ) • quatI - quatJ * (((Complex.I ^ v.1 : ℂ) : ℍ)) := by
  rfl

/-- Every vertex of `cyl4` lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem cyl4_mem_imagSpace (v : ℤ × ℤ) : cyl4 v ∈ imagSpace :=
  pure_add_mem (pure_smul_mem quatI_mem_imagSpace) (quatJ_mul_coeComplex_mem_imagSpace _)

/-- Every vertex of `cyl4ShiftedDual` lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem cyl4ShiftedDual_mem_imagSpace (v : ℤ × ℤ) : cyl4ShiftedDual v ∈ imagSpace :=
  pure_sub_mem (pure_smul_mem quatI_mem_imagSpace) (quatJ_mul_coeComplex_mem_imagSpace _)

private lemma cyl4_horiz_sub (m n : ℤ) :
    cyl4 (m, n) - cyl4 (m + 1, n) =
      quatJ * (((Complex.I ^ m * (1 - Complex.I) : ℂ) : ℍ)) := by
  rw [cyl4_def, cyl4_def]
  have h1 : ((n : ℝ) • quatI + quatJ * ((Complex.I ^ m : ℂ) : ℍ)) -
      ((n : ℝ) • quatI + quatJ * ((Complex.I ^ (m + 1) : ℂ) : ℍ)) =
      quatJ * (((Complex.I ^ m : ℂ) : ℍ) - ((Complex.I ^ (m + 1) : ℂ) : ℍ)) := by
    rw [mul_sub]; abel
  rw [h1, ← coeComplex_sub, zpow_add_one₀ Complex.I_ne_zero]
  congr 2
  ring

private lemma cyl4_vert_sub (m n : ℤ) : cyl4 (m, n) - cyl4 (m, n + 1) = -quatI := by
  simp only [cyl4_def, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

private lemma norm_I_zpow_mul_one_sub_I (m : ℤ) :
    ‖Complex.I ^ m * (1 - Complex.I)‖ ^ 2 = 2 := by
  rw [norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp
  norm_num

private lemma cyl4_horiz_sub_normSq (m n : ℤ) :
    (cyl4 (m, n) - cyl4 (m + 1, n)).normSq = 2 := by
  rw [cyl4_horiz_sub, quatJ_mul_coeComplex_normSq, norm_I_zpow_mul_one_sub_I]

/-- `cyl4` is a discrete isothermic surface with constant factorising functions
`(cyl4MuH, cyl4MuV) = (1/2, -1)`. -/
theorem cyl4_isDiscreteIsothermic : IsDiscreteIsothermic cyl4 cyl4MuH cyl4MuV := by
  refine (isDiscreteIsothermic_iff _ _ _).2
    ⟨fun _ ↦ by rw [cyl4MuH_def]; norm_num, fun _ ↦ by rw [cyl4MuV_def]; norm_num,
      fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · intro heq
    have hns := cyl4_horiz_sub_normSq m n
    rw [heq, sub_self, map_zero] at hns
    norm_num at hns
  · intro heq
    have h0 : -quatI = 0 := by rw [← cyl4_vert_sub m n, heq, sub_self]
    exact neg_ne_zero.mpr quatI_ne_zero h0
  · set w : ℂ := Complex.I ^ m * (1 - Complex.I)
    set q : ℍ := quatJ * (w : ℍ)
    have hab : cyl4 (m, n) - cyl4 (m + 1, n) = q := cyl4_horiz_sub m n
    have hcd : cyl4 (m + 1, n + 1) - cyl4 (m, n + 1) = -q := by
      rw [← neg_sub (cyl4 (m, n + 1)), cyl4_horiz_sub]
    have hda : cyl4 (m, n + 1) - cyl4 (m, n) = quatI := by
      rw [← neg_sub (cyl4 (m, n)), cyl4_vert_sub, neg_neg]
    have hinvI : quatI⁻¹ = -quatI := by
      rw [inv_eq_neg_div_normSq_of_pure quatI_mem_imagSpace, quatI_normSq, inv_one, one_smul]
    have hanti : quatI * q = -(q * quatI) := by
      rw [quatJ_mul_coeComplex_mul_quatI w, neg_neg]
    have hsq : q * q = ((-2 : ℝ) : ℍ) := by
      rw [← sq, (quatJ_mul_coeComplex_mem_imagSpace w).sq_eq_neg_normSq,
        quatJ_mul_coeComplex_normSq, norm_I_zpow_mul_one_sub_I, Quaternion.coe_neg]
    rw [quatCrossRatio_def, hab, cyl4_vert_sub, hcd, hda, inv_neg, hinvI, neg_neg]
    calc
      q * quatI * (-q) * (-quatI)
        = q * (quatI * q) * quatI := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(q * q) * (quatI * quatI) := by
          rw [hanti]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = ((-2 : ℝ) : ℍ) := by rw [hsq, quatI_sq]; simp
      _ = ((cyl4MuV n / cyl4MuH m : ℝ) : ℍ) := by
          rw [cyl4MuH_def, cyl4MuV_def]; congr 1; norm_num

/-- `cyl4ShiftedDual` is a Christoffel dual of `cyl4` for `(cyl4MuH, cyl4MuV)`. -/
theorem cyl4ShiftedDual_isChristoffelDual :
    IsChristoffelDual cyl4 cyl4ShiftedDual cyl4MuH cyl4MuV := by
  refine (isChristoffelDual_iff _ _ _ _).2 fun m n ↦ ⟨?_, ?_⟩
  · have hhpure : cyl4 (m, n) - cyl4 (m + 1, n) ∈ imagSpace :=
      pure_sub_mem (cyl4_mem_imagSpace _) (cyl4_mem_imagSpace _)
    rw [dualFormH_def, cyl4MuH_def, inv_inv, inv_eq_neg_div_normSq_of_pure hhpure,
      cyl4_horiz_sub_normSq, smul_neg, smul_smul]
    have h2 : (2 : ℝ) * 2⁻¹ = 1 := by norm_num
    rw [h2, one_smul, cyl4ShiftedDual_def, cyl4ShiftedDual_def, cyl4_def, cyl4_def]
    abel
  · have hinvI : (-quatI)⁻¹ = quatI := by
      rw [inv_neg, inv_eq_neg_div_normSq_of_pure quatI_mem_imagSpace, quatI_normSq, inv_one,
        one_smul, neg_neg]
    rw [dualFormV_def, cyl4MuV_def, cyl4_vert_sub, hinvI, inv_neg, inv_one, neg_smul, one_smul,
      cyl4ShiftedDual_def, cyl4ShiftedDual_def]
    simp only [Int.cast_add, Int.cast_one, add_smul, one_smul]
    abel

/-- At every vertex `v`, the squared distance `|cyl4ShiftedDual v - cyl4 v|²` equals `5`. -/
theorem cyl4ShiftedDual_sub_normSq (v : ℤ × ℤ) :
    (cyl4ShiftedDual v - cyl4 v).normSq = 5 := by
  have hdiff : cyl4ShiftedDual v - cyl4 v =
      (1 : ℝ) • quatI + (-2 : ℝ) • (quatJ * (((Complex.I ^ v.1 : ℂ) : ℍ))) := by
    rw [cyl4ShiftedDual_def, cyl4_def]
    simp only [Int.cast_add, Int.cast_one, add_smul, one_smul, neg_smul, two_smul]
    abel
  rw [hdiff, normSq_add_quatI_quatJ_coeComplex, norm_zpow, Complex.norm_I, one_zpow]
  norm_num

/-- `cyl4` and `cyl4ShiftedDual` satisfy all hypotheses of
(`IsDiscreteCMCWith`) with mean curvature `H = 1 / √5`. -/
theorem cyl4_isDiscreteCMCWith :
    IsDiscreteCMCWith cyl4 cyl4ShiftedDual cyl4MuH cyl4MuV (1 / Real.sqrt 5) := by
  refine (isDiscreteCMCWith_iff _ _ _ _ _).2
    ⟨by positivity, cyl4_mem_imagSpace, cyl4ShiftedDual_mem_imagSpace,
      cyl4_isDiscreteIsothermic, cyl4ShiftedDual_isChristoffelDual, fun v ↦ ?_⟩
  rw [cyl4ShiftedDual_sub_normSq, one_div, inv_pow, Real.sq_sqrt (by norm_num), inv_inv]

/-- Explicit non-real cross-ratio `⟨-3/25, 0, 0, 4/25⟩` on the vertical edge `(0, 0) → (0, 1)`
between `cyl4` and `cyl4ShiftedDual`. -/
theorem cyl4ShiftedDual_vert_crossRatio_zero :
    quatCrossRatio (cyl4 (0, 0)) (cyl4 (0, 1))
        (cyl4ShiftedDual (0, 1)) (cyl4ShiftedDual (0, 0)) =
      ⟨-(3 / 25 : ℝ), 0, 0, (4 / 25 : ℝ)⟩ := by
  have hab : cyl4 (0, 0) - cyl4 (0, 1) = -quatI := cyl4_vert_sub 0 0
  have hcd : cyl4ShiftedDual (0, 1) - cyl4ShiftedDual (0, 0) = quatI := by
    simp only [cyl4ShiftedDual_def, zpow_zero, Quaternion.coeComplex_one, mul_one,
      Int.cast_add, Int.cast_one, zero_add, add_smul, one_smul]
    abel
  have hbc : cyl4 (0, 1) - cyl4ShiftedDual (0, 1) = (-1 : ℝ) • quatI + (2 : ℝ) • quatJ := by
    simp only [cyl4_def, cyl4ShiftedDual_def, zpow_zero, Quaternion.coeComplex_one, mul_one,
      Int.cast_add, Int.cast_one, add_smul, one_smul, neg_smul, two_smul]
    abel
  have hda : cyl4ShiftedDual (0, 0) - cyl4 (0, 0) = (1 : ℝ) • quatI + (-2 : ℝ) • quatJ := by
    simp only [cyl4_def, cyl4ShiftedDual_def, zpow_zero, Quaternion.coeComplex_one, mul_one,
      Int.cast_zero, Int.cast_one, zero_add, zero_smul, one_smul, neg_smul, two_smul]
    abel
  rw [quatCrossRatio_def, hab, hbc, hcd, hda, inv_linComb_quatI_quatJ, inv_linComb_quatI_quatJ]
  ext <;> simp <;> norm_num

/-- `cyl4ShiftedDual` is not a Darboux transform of `cyl4` for any real spectral parameter `ν`. -/
theorem cyl4ShiftedDual_not_isDarbouxTransform :
    ¬ ∃ ν : ℝ, IsDarbouxTransform cyl4 cyl4ShiftedDual cyl4MuH cyl4MuV ν := by
  rintro ⟨ν, hd⟩
  have hcr := hd.vert_crossRatio 0 0
  rw [zero_add, cyl4ShiftedDual_vert_crossRatio_zero] at hcr
  have hk := congrArg QuaternionAlgebra.imK hcr
  rw [Quaternion.imK_coe] at hk
  norm_num at hk

/-- Bundled counterexample to the unguarded statement of : the shifted
Christoffel dual `cyl4ShiftedDual` of the 4-gon circular cylinder `cyl4` satisfies
`IsDiscreteCMCWith` with `H = 1 / √5`, yet fails `IsDarbouxTransform` both at `H²` and for every
real spectral parameter `ν`. -/
theorem counterexample_cmcDef_not_darboux :
    IsDiscreteCMCWith cyl4 cyl4ShiftedDual cyl4MuH cyl4MuV (1 / Real.sqrt 5) ∧
    ¬ IsDarbouxTransform cyl4 cyl4ShiftedDual cyl4MuH cyl4MuV ((1 / Real.sqrt 5) ^ 2) ∧
    ¬ ∃ ν : ℝ, IsDarbouxTransform cyl4 cyl4ShiftedDual cyl4MuH cyl4MuV ν :=
  ⟨cyl4_isDiscreteCMCWith,
    fun h ↦ cyl4ShiftedDual_not_isDarbouxTransform ⟨(1 / Real.sqrt 5) ^ 2, h⟩,
    cyl4ShiftedDual_not_isDarbouxTransform⟩

end CMCDualNotDarboux

/-! ### 3. Discrepancy 3: converse of  fails without curvature guard -/

section CMCCondConverse

/-- Four-vertex discrete cmc-`1/2` surface `f(m, n) = (-1)^m i + (-1)^n j` in
`\mathrm{Im}\,\mathbb{H}`. -/
noncomputable def rectCMC (v : ℤ × ℤ) : ℍ :=
  ((-1 : ℝ) ^ v.1) • quatI + ((-1 : ℝ) ^ v.2) • quatJ

/-- Unfolding identity for `rectCMC`. -/
theorem rectCMC_def (v : ℤ × ℤ) :
    rectCMC v = ((-1 : ℝ) ^ v.1) • quatI + ((-1 : ℝ) ^ v.2) • quatJ := by rfl

/-- Constant horizontal cross-ratio factorising function `μh ≡ 1/4` of `rectCMC`. -/
noncomputable def rectMuH : ℤ → ℝ := fun _ ↦ (1 / 4 : ℝ)

/-- Unfolding identity for `rectMuH`. -/
theorem rectMuH_def (m : ℤ) : rectMuH m = (1 / 4 : ℝ) := by rfl

/-- Constant vertical cross-ratio factorising function `μv ≡ -1/4` of `rectCMC`. -/
noncomputable def rectMuV : ℤ → ℝ := fun _ ↦ -(1 / 4 : ℝ)

/-- Unfolding identity for `rectMuV`. -/
theorem rectMuV_def (n : ℤ) : rectMuV n = -(1 / 4 : ℝ) := by rfl

/-- Simultaneous Christoffel and Darboux parallel cmc-`1/2` surface
`f*(m, n) = -(-1)^m i + (-1)^n j` of `rectCMC`. -/
noncomputable def rectCMCDual (v : ℤ × ℤ) : ℍ :=
  -((-1 : ℝ) ^ v.1) • quatI + ((-1 : ℝ) ^ v.2) • quatJ

/-- Unfolding identity for `rectCMCDual`. -/
theorem rectCMCDual_def (v : ℤ × ℤ) :
    rectCMCDual v = -((-1 : ℝ) ^ v.1) • quatI + ((-1 : ℝ) ^ v.2) • quatJ := by rfl

/-- Pure-imaginary Darboux transform `fhat(m, n) = 2(-1)^m i - 2(-1)^n j` of `rectCMC` with
spectral parameter `ν = -1/5`. -/
noncomputable def rectDarboux (v : ℤ × ℤ) : ℍ :=
  (2 * (-1 : ℝ) ^ v.1) • quatI - (2 * (-1 : ℝ) ^ v.2) • quatJ

/-- Unfolding identity for `rectDarboux`. -/
theorem rectDarboux_def (v : ℤ × ℤ) :
    rectDarboux v = (2 * (-1 : ℝ) ^ v.1) • quatI - (2 * (-1 : ℝ) ^ v.2) • quatJ := by rfl

/-- Scaled parallel cmc-`1/4` surface `-2(-1)^m i - 2(-1)^n j` of `rectDarboux` for the homothetic
edge-labeling `(1/16, -1/16)`. -/
noncomputable def rectDarbouxParallel (v : ℤ × ℤ) : ℍ :=
  -(2 * (-1 : ℝ) ^ v.1) • quatI - (2 * (-1 : ℝ) ^ v.2) • quatJ

/-- Unfolding identity for `rectDarbouxParallel`. -/
theorem rectDarbouxParallel_def (v : ℤ × ℤ) :
    rectDarbouxParallel v = -(2 * (-1 : ℝ) ^ v.1) • quatI - (2 * (-1 : ℝ) ^ v.2) • quatJ := by rfl

/-- Unscaled parallel cmc-`√(2/17)` surface `-(1/2)(-1)^m i - (1/2)(-1)^n j` of `rectDarboux` for
the original edge-labeling `(rectMuH, rectMuV)` (coinciding with `bianchiParallel`). -/
noncomputable def rectDarbouxUnscaledDual (v : ℤ × ℤ) : ℍ :=
  -((1 / 2 : ℝ) * (-1 : ℝ) ^ v.1) • quatI - ((1 / 2 : ℝ) * (-1 : ℝ) ^ v.2) • quatJ

/-- Unfolding identity for `rectDarbouxUnscaledDual`. -/
theorem rectDarbouxUnscaledDual_def (v : ℤ × ℤ) :
    rectDarbouxUnscaledDual v =
      -((1 / 2 : ℝ) * (-1 : ℝ) ^ v.1) • quatI - ((1 / 2 : ℝ) * (-1 : ℝ) ^ v.2) • quatJ := by rfl

private lemma rectCMC_horiz_sub (m n : ℤ) :
    rectCMC (m, n) - rectCMC (m + 1, n) = (2 * (-1 : ℝ) ^ m) • quatI := by
  rw [rectCMC_def, rectCMC_def, neg_one_zpow_add_one]
  ext <;> simp; ring

private lemma rectCMC_vert_sub (m n : ℤ) :
    rectCMC (m, n) - rectCMC (m, n + 1) = (2 * (-1 : ℝ) ^ n) • quatJ := by
  rw [rectCMC_def, rectCMC_def, neg_one_zpow_add_one]
  ext <;> simp; ring

private lemma rectCMCDual_horiz_sub (m n : ℤ) :
    rectCMCDual (m, n) - rectCMCDual (m + 1, n) = -(2 * (-1 : ℝ) ^ m) • quatI := by
  rw [rectCMCDual_def, rectCMCDual_def, neg_one_zpow_add_one]
  ext <;> simp; ring

private lemma rectCMCDual_vert_sub (m n : ℤ) :
    rectCMCDual (m, n) - rectCMCDual (m, n + 1) = (2 * (-1 : ℝ) ^ n) • quatJ := by
  rw [rectCMCDual_def, rectCMCDual_def, neg_one_zpow_add_one]
  ext <;> simp; ring

private lemma rectDarboux_horiz_sub (m n : ℤ) :
    rectDarboux (m, n) - rectDarboux (m + 1, n) = (4 * (-1 : ℝ) ^ m) • quatI := by
  rw [rectDarboux_def, rectDarboux_def, neg_one_zpow_add_one]
  ext <;> simp; ring

private lemma rectDarboux_vert_sub (m n : ℤ) :
    rectDarboux (m, n) - rectDarboux (m, n + 1) = -(4 * (-1 : ℝ) ^ n) • quatJ := by
  rw [rectDarboux_def, rectDarboux_def, neg_one_zpow_add_one]
  ext <;> simp; ring

private lemma rectCMC_sub_rectDarboux (m n : ℤ) :
    rectCMC (m, n) - rectDarboux (m, n) =
      (-((-1 : ℝ) ^ m)) • quatI + (3 * (-1 : ℝ) ^ n) • quatJ := by
  rw [rectCMC_def, rectDarboux_def]
  ext <;> simp <;> ring

private lemma smul_quatI_inv (r : ℝ) : (r • quatI)⁻¹ = -(r⁻¹ • quatI) := by
  rw [quat_smul_inv, inv_eq_neg_div_normSq_of_pure quatI_mem_imagSpace, quatI_normSq, inv_one,
    one_smul, smul_neg]

private lemma smul_quatJ_inv (r : ℝ) : (r • quatJ)⁻¹ = -(r⁻¹ • quatJ) := by
  rw [quat_smul_inv, inv_eq_neg_div_normSq_of_pure quatJ_mem_imagSpace, quatJ_normSq, inv_one,
    one_smul, smul_neg]

private lemma neg_one_zpow_eq_one_or_neg_one (k : ℤ) :
    (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 :=
  sq_eq_one_iff.mp (neg_one_zpow_sq k)

private lemma rectDarboux_cr_horiz_alg {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (2 * s) • quatI * -((10⁻¹ : ℝ) • (s • quatI + (3 * t) • quatJ)) *
        -((4 * s) • quatI) * -((10⁻¹ : ℝ) • (s • quatI + -(3 * t) • quatJ)) =
      ((-(4 / 5 : ℝ) : ℝ) : ℍ) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    (ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -Quaternion.coe_neg] <;> norm_num)

private lemma rectDarboux_cr_vert_alg {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (2 * t) • quatJ * -((10⁻¹ : ℝ) • (-s • quatI + -(3 * t) • quatJ)) *
        ((4 * t) • quatJ) * -((10⁻¹ : ℝ) • (s • quatI + -(3 * t) • quatJ)) =
      (((4 / 5 : ℝ) : ℝ) : ℍ) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    (ext <;> simp [-Quaternion.coe_div, -Quaternion.coe_inv, -Quaternion.coe_neg] <;> norm_num)

/-- `rectCMC` and `rectCMCDual` form a simultaneous Christoffel–Darboux parallel cmc-`1/2` pair
(`IsParallelCMCWith`). -/
theorem rectCMC_isParallelCMCWith :
    IsParallelCMCWith rectCMC rectCMCDual rectMuH rectMuV (1 / 2) := by
  have hcmc : IsDiscreteCMCWith rectCMC rectCMCDual rectMuH rectMuV (1 / 2) := by
    refine (isDiscreteCMCWith_iff _ _ _ _ _).2 ⟨by norm_num,
      fun _ ↦ pure_add_mem (pure_smul_mem quatI_mem_imagSpace) (pure_smul_mem quatJ_mem_imagSpace),
      fun _ ↦ pure_add_mem (pure_smul_mem quatI_mem_imagSpace) (pure_smul_mem quatJ_mem_imagSpace),
      ?_, ?_, fun v ↦ ?_⟩
    · refine (isDiscreteIsothermic_iff _ _ _).2
        ⟨fun _ ↦ by rw [rectMuH_def]; norm_num, fun _ ↦ by rw [rectMuV_def]; norm_num,
          fun m n heq ↦ by
            have h0 : (2 * (-1 : ℝ) ^ m) • quatI = 0 := by
              rw [← rectCMC_horiz_sub m n, heq, sub_self]
            exact smul_ne_zero (mul_ne_zero two_ne_zero (neg_one_zpow_ne_zero m)) quatI_ne_zero h0,
          fun m n heq ↦ by
            have h0 : (2 * (-1 : ℝ) ^ n) • quatJ = 0 := by
              rw [← rectCMC_vert_sub m n, heq, sub_self]
            exact smul_ne_zero (mul_ne_zero two_ne_zero (neg_one_zpow_ne_zero n)) quatJ_ne_zero h0,
          fun m n ↦ ?_⟩
      have hcd : rectCMC (m + 1, n + 1) - rectCMC (m, n + 1) = -((2 * (-1 : ℝ) ^ m) • quatI) := by
        rw [← neg_sub (rectCMC (m, n + 1)), rectCMC_horiz_sub]
      have hda : rectCMC (m, n + 1) - rectCMC (m, n) = -((2 * (-1 : ℝ) ^ n) • quatJ) := by
        rw [← neg_sub (rectCMC (m, n)), rectCMC_vert_sub]
      have hrat : ((rectMuV n / rectMuH m : ℝ) : ℍ) = ((-1 : ℝ) : ℍ) := by
        rw [rectMuH_def, rectMuV_def]; congr 1; norm_num
      rw [quatCrossRatio_def, rectCMC_horiz_sub, rectCMC_vert_sub, hcd, hda, inv_neg,
        smul_quatJ_inv, hrat]
      have hm2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := neg_one_zpow_sq m
      have hn2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := neg_one_zpow_sq n
      have hn0 : (-1 : ℝ) ^ n ≠ 0 := neg_one_zpow_ne_zero n
      ext <;> simp
      field_simp [hn0]
      nlinarith
    · refine (isChristoffelDual_iff _ _ _ _).2 fun m n ↦ ⟨?_, ?_⟩
      · rw [rectCMCDual_horiz_sub, dualFormH_def, rectMuH_def, rectCMC_horiz_sub, smul_quatI_inv,
          smul_neg, smul_smul, ← neg_smul]
        congr 1
        have hm0 : (-1 : ℝ) ^ m ≠ 0 := neg_one_zpow_ne_zero m
        have hm2 := neg_one_zpow_mul_self m
        field_simp [hm0]; linarith
      · rw [rectCMCDual_vert_sub, dualFormV_def, rectMuV_def, rectCMC_vert_sub, smul_quatJ_inv,
          smul_neg, smul_smul, ← neg_smul]
        congr 1
        have hn0 : (-1 : ℝ) ^ n ≠ 0 := neg_one_zpow_ne_zero n
        have hn2 := neg_one_zpow_mul_self n
        field_simp [hn0]; linarith
    · have hdiff : rectCMCDual v - rectCMC v =
          (-(2 * (-1 : ℝ) ^ v.1)) • quatI + (0 : ℝ) • quatJ := by
        rw [rectCMCDual_def, rectCMC_def]
        ext <;> simp; ring
      rw [hdiff, normSq_linComb_quatI_quatJ]
      nlinarith [neg_one_zpow_sq v.1]
  refine isDiscreteCMCWith_isParallelCMCWith hcmc (fun m n heq ↦ ?_) (fun m n _ ↦ ?_)
  · rw [rectCMCDual_horiz_sub, rectCMC_horiz_sub] at heq
    have hi := congrArg QuaternionAlgebra.imI heq
    simp at hi
    exact False.elim (neg_one_zpow_ne_zero m (by linarith))
  · have hdiff : rectCMCDual (m, n) - rectCMC (m, n) = (-(2 * (-1 : ℝ) ^ m)) • quatI := by
      rw [rectCMCDual_def, rectCMC_def]
      ext <;> simp; ring
    rw [hdiff, rectCMC_vert_sub]
    simp

/-- Every vertex of `rectDarboux` lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem rectDarboux_mem_imagSpace (v : ℤ × ℤ) : rectDarboux v ∈ imagSpace :=
  pure_sub_mem (pure_smul_mem quatI_mem_imagSpace) (pure_smul_mem quatJ_mem_imagSpace)

/-- `rectDarboux` is a Darboux transform of `rectCMC` with spectral parameter `ν = -1/5`. -/
theorem rectDarboux_isDarbouxTransform :
    IsDarbouxTransform rectCMC rectDarboux rectMuH rectMuV (-(1 / 5 : ℝ)) := by
  refine (isDarbouxTransform_iff _ _ _ _ _).2 ⟨fun m n heq ↦ ?_, fun m n heq ↦ ?_,
    fun m n heq ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · have hns : (rectCMC (m, n) - rectDarboux (m, n)).normSq = 10 := by
      rw [rectCMC_sub_rectDarboux, normSq_linComb_quatI_quatJ]
      nlinarith [neg_one_zpow_sq m, neg_one_zpow_sq n]
    rw [heq, sub_self, map_zero] at hns
    norm_num at hns
  · have h0 : (4 * (-1 : ℝ) ^ m) • quatI = 0 := by rw [← rectDarboux_horiz_sub m n, heq, sub_self]
    exact smul_ne_zero (mul_ne_zero (by norm_num) (neg_one_zpow_ne_zero m)) quatI_ne_zero h0
  · have h0 : (-(4 * (-1 : ℝ) ^ n)) • quatJ = 0 := by
      rw [← rectDarboux_vert_sub m n, heq, sub_self]
    exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (neg_one_zpow_ne_zero n)))
      quatJ_ne_zero h0
  · have hbc : rectCMC (m + 1, n) - rectDarboux (m + 1, n) =
        ((-1 : ℝ) ^ m) • quatI + (3 * (-1 : ℝ) ^ n) • quatJ := by
      rw [rectCMC_sub_rectDarboux, neg_one_zpow_add_one, neg_neg]
    have hcd : rectDarboux (m + 1, n) - rectDarboux (m, n) = -((4 * (-1 : ℝ) ^ m) • quatI) := by
      rw [← neg_sub (rectDarboux (m, n)), rectDarboux_horiz_sub]
    have hda : rectDarboux (m, n) - rectCMC (m, n) =
        ((-1 : ℝ) ^ m) • quatI + (-(3 * (-1 : ℝ) ^ n)) • quatJ := by
      rw [← neg_sub (rectCMC (m, n)), rectCMC_sub_rectDarboux]
      ext <;> simp
    have hrat : ((-(1 / 5 : ℝ) / rectMuH m : ℝ) : ℍ) = ((-(4 / 5 : ℝ) : ℝ) : ℍ) := by
      rw [rectMuH_def]; congr 1; norm_num
    rw [quatCrossRatio_def, rectCMC_horiz_sub, hbc, hcd, hda, inv_linComb_quatI_quatJ,
      inv_linComb_quatI_quatJ, hrat]
    have h10a : ((-1 : ℝ) ^ m) ^ 2 + (3 * (-1 : ℝ) ^ n) ^ 2 = 10 := by
      nlinarith [neg_one_zpow_sq m, neg_one_zpow_sq n]
    have h10b : ((-1 : ℝ) ^ m) ^ 2 + (-(3 * (-1 : ℝ) ^ n)) ^ 2 = 10 := by
      nlinarith [neg_one_zpow_sq m, neg_one_zpow_sq n]
    rw [h10a, h10b]
    exact rectDarboux_cr_horiz_alg (neg_one_zpow_eq_one_or_neg_one m)
      (neg_one_zpow_eq_one_or_neg_one n)
  · have hbc : rectCMC (m, n + 1) - rectDarboux (m, n + 1) =
        (-((-1 : ℝ) ^ m)) • quatI + (-(3 * (-1 : ℝ) ^ n)) • quatJ := by
      rw [rectCMC_sub_rectDarboux, neg_one_zpow_add_one, mul_neg]
    have hcd : rectDarboux (m, n + 1) - rectDarboux (m, n) = (4 * (-1 : ℝ) ^ n) • quatJ := by
      rw [← neg_sub (rectDarboux (m, n)), rectDarboux_vert_sub]
      ext <;> simp
    have hda : rectDarboux (m, n) - rectCMC (m, n) =
        ((-1 : ℝ) ^ m) • quatI + (-(3 * (-1 : ℝ) ^ n)) • quatJ := by
      rw [← neg_sub (rectCMC (m, n)), rectCMC_sub_rectDarboux]
      ext <;> simp
    have hrat : ((-(1 / 5 : ℝ) / rectMuV n : ℝ) : ℍ) = (((4 / 5 : ℝ) : ℝ) : ℍ) := by
      rw [rectMuV_def]; congr 1; norm_num
    rw [quatCrossRatio_def, rectCMC_vert_sub, hbc, hcd, hda, inv_linComb_quatI_quatJ,
      inv_linComb_quatI_quatJ, hrat]
    have h10a : (-((-1 : ℝ) ^ m)) ^ 2 + (-(3 * (-1 : ℝ) ^ n)) ^ 2 = 10 := by
      nlinarith [neg_one_zpow_sq m, neg_one_zpow_sq n]
    have h10b : ((-1 : ℝ) ^ m) ^ 2 + (-(3 * (-1 : ℝ) ^ n)) ^ 2 = 10 := by
      nlinarith [neg_one_zpow_sq m, neg_one_zpow_sq n]
    rw [h10a, h10b]
    exact rectDarboux_cr_vert_alg (neg_one_zpow_eq_one_or_neg_one m)
      (neg_one_zpow_eq_one_or_neg_one n)

/-- `rectDarbouxUnscaledDual` coincides pointwise with the explicit Bianchi parallel surface
`bianchiParallel rectCMC rectCMCDual rectDarboux (-1/5)`. -/
theorem rectDarbouxUnscaledDual_eq_bianchiParallel (v : ℤ × ℤ) :
    rectDarbouxUnscaledDual v =
      bianchiParallel rectCMC rectCMCDual rectDarboux (-(1 / 5 : ℝ)) v := by
  have hda : rectDarboux v - rectCMC v =
      ((-1 : ℝ) ^ v.1) • quatI + (-(3 * (-1 : ℝ) ^ v.2)) • quatJ := by
    rw [← neg_sub (rectCMC v), rectCMC_sub_rectDarboux]
    ext <;> simp
  have h10 : ((-1 : ℝ) ^ v.1) ^ 2 + (-(3 * (-1 : ℝ) ^ v.2)) ^ 2 = 10 := by
    nlinarith [neg_one_zpow_sq v.1, neg_one_zpow_sq v.2]
  rw [bianchiParallel_def, hda, inv_linComb_quatI_quatJ, h10, rectDarbouxUnscaledDual_def,
    rectCMCDual_def]
  ext <;> simp <;> ring

private lemma rectDarboux_isDiscreteIsothermic :
    IsDiscreteIsothermic rectDarboux rectMuH rectMuV :=
  isDarbouxTransform_isDiscreteIsothermic
    rectCMC_isParallelCMCWith.isDiscreteCMCWith.isDiscreteIsothermic
    rectDarboux_isDarbouxTransform (by norm_num)

/-- With the homothetically scaled factorising functions `(1/16, -1/16)`, `rectDarboux` is a
parallel cmc-`1/4` surface (with parallel surface `rectDarbouxParallel`). -/
theorem rectDarboux_isParallelCMC_scaled :
    IsParallelCMC rectDarboux (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ -(1 / 16 : ℝ)) (1 / 4) := by
  have hiso : IsDiscreteIsothermic rectDarboux (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ -(1 / 16 : ℝ)) := by
    have hs := isDiscreteIsothermic_scale rectDarboux_isDiscreteIsothermic (c := (1 / 4 : ℝ))
      (by norm_num)
    have hh : (fun m ↦ (1 / 4 : ℝ) * rectMuH m) = fun _ ↦ (1 / 16 : ℝ) := by
      funext _; rw [rectMuH_def]; norm_num
    have hv : (fun n ↦ (1 / 4 : ℝ) * rectMuV n) = fun _ ↦ -(1 / 16 : ℝ) := by
      funext _; rw [rectMuV_def]; norm_num
    rwa [hh, hv] at hs
  have hpar_h : ∀ m n, rectDarbouxParallel (m, n) - rectDarbouxParallel (m + 1, n) =
      -(4 * (-1 : ℝ) ^ m) • quatI := fun m n ↦ by
    rw [rectDarbouxParallel_def, rectDarbouxParallel_def, neg_one_zpow_add_one]
    ext <;> simp; ring
  have hpar_v : ∀ m n, rectDarbouxParallel (m, n) - rectDarbouxParallel (m, n + 1) =
      -(4 * (-1 : ℝ) ^ n) • quatJ := fun m n ↦ by
    rw [rectDarbouxParallel_def, rectDarbouxParallel_def, neg_one_zpow_add_one]
    ext <;> simp; ring
  have hcmc : IsDiscreteCMCWith rectDarboux rectDarbouxParallel
      (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ -(1 / 16 : ℝ)) (1 / 4) := by
    refine (isDiscreteCMCWith_iff _ _ _ _ _).2 ⟨by norm_num, rectDarboux_mem_imagSpace,
      fun _ ↦ pure_sub_mem (pure_smul_mem quatI_mem_imagSpace) (pure_smul_mem quatJ_mem_imagSpace),
      hiso, (isChristoffelDual_iff _ _ _ _).2 fun m n ↦ ⟨?_, ?_⟩, fun v ↦ ?_⟩
    · rw [hpar_h, dualFormH_def, rectDarboux_horiz_sub, smul_quatI_inv, smul_neg, smul_smul,
        ← neg_smul]
      congr 1
      have hm0 : (-1 : ℝ) ^ m ≠ 0 := neg_one_zpow_ne_zero m
      have hm2 := neg_one_zpow_mul_self m
      field_simp [hm0]; linarith
    · rw [hpar_v, dualFormV_def, rectDarboux_vert_sub, smul_quatJ_inv, smul_neg, smul_smul,
        ← neg_smul]
      congr 1
      have hn0 : (-1 : ℝ) ^ n ≠ 0 := neg_one_zpow_ne_zero n
      have hn2 := neg_one_zpow_mul_self n
      field_simp [hn0]; linarith
    · have hdiff : rectDarbouxParallel v - rectDarboux v =
          (-(4 * (-1 : ℝ) ^ v.1)) • quatI + (0 : ℝ) • quatJ := by
        rw [rectDarbouxParallel_def, rectDarboux_def]
        ext <;> simp; ring
      rw [hdiff, normSq_linComb_quatI_quatJ]
      nlinarith [neg_one_zpow_sq v.1]
  refine (isParallelCMC_iff _ _ _ _).2 ⟨rectDarbouxParallel,
    isDiscreteCMCWith_isParallelCMCWith hcmc (fun m n heq ↦ ?_) (fun m n _ ↦ ?_)⟩
  · rw [hpar_h, rectDarboux_horiz_sub] at heq
    have hi := congrArg QuaternionAlgebra.imI heq
    simp at hi
    exact False.elim (neg_one_zpow_ne_zero m (by linarith))
  · have hdiff : rectDarbouxParallel (m, n) - rectDarboux (m, n) =
        (-(4 * (-1 : ℝ) ^ m)) • quatI := by
      rw [rectDarbouxParallel_def, rectDarboux_def]
      ext <;> simp; ring
    rw [hdiff, rectDarboux_vert_sub]
    simp

/-- Even with the unscaled factorising functions `(rectMuH, rectMuV)`, `rectDarboux` is a parallel
cmc-`√(2/17)` surface (with parallel surface `rectDarbouxUnscaledDual = bianchiParallel`). -/
theorem rectDarboux_isParallelCMC_unscaled :
    IsParallelCMC rectDarboux rectMuH rectMuV (Real.sqrt (2 / 17)) := by
  have hcd : IsChristoffelDual rectDarboux rectDarbouxUnscaledDual rectMuH rectMuV := by
    have hb := bianchiParallel_isChristoffelDual
      rectCMC_isParallelCMCWith.isDiscreteCMCWith.mem_imagSpace
      rectDarboux_mem_imagSpace rectCMC_isParallelCMCWith.isDiscreteCMCWith.isDiscreteIsothermic
      rectCMC_isParallelCMCWith.isDiscreteCMCWith.isChristoffelDual
      rectDarboux_isDarbouxTransform (by norm_num)
    rwa [show bianchiParallel rectCMC rectCMCDual rectDarboux (-(1 / 5 : ℝ)) =
        rectDarbouxUnscaledDual from
      funext fun v ↦ (rectDarbouxUnscaledDual_eq_bianchiParallel v).symm] at hb
  have hcmc : IsDiscreteCMCWith rectDarboux rectDarbouxUnscaledDual rectMuH rectMuV
      (Real.sqrt (2 / 17)) := by
    refine (isDiscreteCMCWith_iff _ _ _ _ _).2 ⟨Real.sqrt_ne_zero'.mpr (by norm_num),
      rectDarboux_mem_imagSpace,
      fun _ ↦ pure_sub_mem (pure_smul_mem quatI_mem_imagSpace) (pure_smul_mem quatJ_mem_imagSpace),
      rectDarboux_isDiscreteIsothermic, hcd, fun v ↦ ?_⟩
    have hdiff : rectDarbouxUnscaledDual v - rectDarboux v =
        (-((5 / 2 : ℝ) * (-1 : ℝ) ^ v.1)) • quatI + ((3 / 2 : ℝ) * (-1 : ℝ) ^ v.2) • quatJ := by
      rw [rectDarbouxUnscaledDual_def, rectDarboux_def]
      ext <;> simp <;> ring
    rw [hdiff, normSq_linComb_quatI_quatJ, Real.sq_sqrt (by norm_num)]
    nlinarith [neg_one_zpow_sq v.1, neg_one_zpow_sq v.2]
  refine (isParallelCMC_iff _ _ _ _).2 ⟨rectDarbouxUnscaledDual,
    isDiscreteCMCWith_isParallelCMCWith hcmc (fun m n heq ↦ ?_) (fun m n heq ↦ ?_)⟩
  · have hh : rectDarbouxUnscaledDual (m, n) - rectDarbouxUnscaledDual (m + 1, n) =
        -((-1 : ℝ) ^ m) • quatI := by
      rw [rectDarbouxUnscaledDual_def, rectDarbouxUnscaledDual_def, neg_one_zpow_add_one]
      ext <;> simp; ring
    rw [hh, rectDarboux_horiz_sub] at heq
    have hi := congrArg QuaternionAlgebra.imI heq
    simp at hi
    exact False.elim (neg_one_zpow_ne_zero m (by linarith))
  · have hv : rectDarbouxUnscaledDual (m, n) - rectDarbouxUnscaledDual (m, n + 1) =
        -((-1 : ℝ) ^ n) • quatJ := by
      rw [rectDarbouxUnscaledDual_def, rectDarbouxUnscaledDual_def, neg_one_zpow_add_one]
      ext <;> simp; ring
    rw [hv, rectDarboux_vert_sub] at heq
    have hj := congrArg QuaternionAlgebra.imJ heq
    simp at hj
    exact False.elim (neg_one_zpow_ne_zero n (by linarith))

/-- At every vertex `v`, the squared distance `|rectDarboux v - rectCMCDual v|²` equals `18`. -/
theorem rectDarboux_sub_dual_normSq (v : ℤ × ℤ) :
    (rectDarboux v - rectCMCDual v).normSq = 18 := by
  have hdiff : rectDarboux v - rectCMCDual v =
      (3 * (-1 : ℝ) ^ v.1) • quatI + (-(3 * (-1 : ℝ) ^ v.2)) • quatJ := by
    rw [rectDarboux_def, rectCMCDual_def]
    ext <;> simp <;> ring
  rw [hdiff, normSq_linComb_quatI_quatJ]
  nlinarith [neg_one_zpow_sq v.1, neg_one_zpow_sq v.2]

/-- At every vertex `v`, `|rectDarboux v - rectCMCDual v|² = 18 ≠ 9 = H⁻² (1 - H² / ν)` for
`H = 1/2` and `ν = -1/5`. -/
theorem rectDarboux_dist_sq_ne_target (v : ℤ × ℤ) :
    (rectDarboux v - rectCMCDual v).normSq ≠
      ((1 / 2 : ℝ) ^ 2)⁻¹ * (1 - (1 / 2 : ℝ) ^ 2 / (-(1 / 5 : ℝ))) := by
  rw [rectDarboux_sub_dual_normSq]
  norm_num

/-- Bundled counterexample to the unguarded converse of : `rectCMC` is
parallel cmc-`1/2`, its pure-imaginary Darboux transform `rectDarboux` (`ν = -1/5`) is again
parallel cmc (both with scaled factorising functions at `H = 1/4` and with unscaled
`(rectMuH, rectMuV)` at `H = √(2/17)`), yet fails the target initial-distance identity at every
vertex `v : ℤ × ℤ`. -/
theorem counterexample_cmcCond_converse :
    IsParallelCMCWith rectCMC rectCMCDual rectMuH rectMuV (1 / 2) ∧
    (∀ v, rectDarboux v ∈ imagSpace) ∧
    IsDarbouxTransform rectCMC rectDarboux rectMuH rectMuV (-(1 / 5 : ℝ)) ∧
    IsParallelCMC rectDarboux (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ -(1 / 16 : ℝ)) (1 / 4) ∧
    IsDiscreteCMC rectDarboux rectMuH rectMuV (Real.sqrt (2 / 17)) ∧
    IsParallelCMC rectDarboux rectMuH rectMuV (Real.sqrt (2 / 17)) ∧
    ∀ v : ℤ × ℤ,
      (rectDarboux v - rectCMCDual v).normSq ≠
        ((1 / 2 : ℝ) ^ 2)⁻¹ * (1 - (1 / 2 : ℝ) ^ 2 / (-(1 / 5 : ℝ))) :=
  ⟨rectCMC_isParallelCMCWith, rectDarboux_mem_imagSpace, rectDarboux_isDarbouxTransform,
    rectDarboux_isParallelCMC_scaled, rectDarboux_isParallelCMC_unscaled.isDiscreteCMC,
    rectDarboux_isParallelCMC_unscaled, rectDarboux_dist_sq_ne_target⟩

end CMCCondConverse

/-! ### 4. Discrepancy 4: resonance-point formula  fails at `k = 0` -/

section ResonanceZeroCounterexample

/-- Explicit linearly growing Jordan-block solution
`a_m = m (e^{-π i / M} cos(π / M))^m` of the discrete-circle linearized Riccati recurrence at
the double-root spectral parameter `ν = 1 / (4α)`. -/
noncomputable def circleJordanA (M : ℕ) (m : ℤ) : ℍ :=
  (((m : ℂ) * (Complex.exp (-(Real.pi * Complex.I / M)) *
    (Real.cos (Real.pi / M) : ℂ)) ^ m : ℂ) : ℍ)

/-- Unfolding identity for `circleJordanA`. -/
theorem circleJordanA_def (M : ℕ) (m : ℤ) :
    circleJordanA M m =
      (((m : ℂ) * (Complex.exp (-(Real.pi * Complex.I / M)) *
        (Real.cos (Real.pi / M) : ℂ)) ^ m : ℂ) : ℍ) := by
  rfl

private lemma circleJordan_base_ne_zero {M : ℕ} (hM : 2 < M) :
    Complex.exp (-(Real.pi * Complex.I / M)) * (Real.cos (Real.pi / M) : ℂ) ≠ 0 := by
  have hlt : Real.pi / M < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast hM)
  have hpos : 0 < Real.pi / M := div_pos Real.pi_pos (by exact_mod_cast (show 0 < M by omega))
  have hcos : 0 < Real.cos (Real.pi / M) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hcos.ne')

/-- `circleJordanA M` vanishes at `m = 0`. -/
@[simp]
theorem circleJordanA_zero (M : ℕ) : circleJordanA M 0 = 0 := by
  simp [circleJordanA_def]

/-- `circleJordanA M` is nonzero at the period `m = ρ M` whenever `2 < M` and `0 < ρ`. -/
theorem circleJordanA_period_ne_zero {M ρ : ℕ} (hM : 2 < M) (hρ : 0 < ρ) :
    circleJordanA M (ρ * M : ℕ) ≠ 0 := by
  rw [circleJordanA_def]
  exact mt coeComplex_eq_zero_iff.mp
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hρ.ne' (by omega)))
      (zpow_ne_zero _ (circleJordan_base_ne_zero hM)))

/-- `circleJordanA M` solves the discrete-circle second-order recurrence at `ν = nuRes α M ρ 0`
for every `α ≠ 0`, `2 < M`, and `ρ : ℕ`. -/
theorem circleJordanA_solves_recurrence {α : ℝ} {M ρ : ℕ} (hα : α ≠ 0) (hM : 2 < M) (m : ℤ) :
    ((circleExp M 1 : ℂ) : ℍ) * circleJordanA M (m + 2) -
        (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * circleJordanA M (m + 1) +
        ((1 - nuRes α M ρ 0 * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) *
          circleJordanA M m = 0 := by
  set t : ℂ := Complex.exp (-(Real.pi * Complex.I / M)) * (Real.cos (Real.pi / M) : ℂ)
  have ht_eq : t = a0RootPlus M 0 := by
    rw [a0RootPlus_eq_trig]
    simp only [mul_zero, zero_mul, sub_zero, t]
    congr 2
    push_cast
    ring
  have ht_ne : t ≠ 0 := circleJordan_base_ne_zero hM
  have hnu : 1 - 4 * nuRes α M ρ 0 * α = 0 := by
    rw [nuRes_zero_k]
    field_simp [hα]
    ring
  have hchar : circleExp M 1 * t ^ 2 - (1 + circleExp M 1) * t +
      ((1 - nuRes α M ρ 0 * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [ht_eq]
    exact a0RootPlus_char_eq M (by rw [hnu]; simp)
  have hderiv : 2 * circleExp M 1 * t - (1 + circleExp M 1) = 0 := by
    rw [ht_eq, a0RootPlus_def]
    field_simp [circleExp_ne_zero M 1]
    ring
  rw [circleJordanA_def, circleJordanA_def, circleJordanA_def, ← Quaternion.coeComplex_coe,
    ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul,
    ← coeComplex_sub, ← Quaternion.coeComplex_add, coeComplex_eq_zero_iff]
  change circleExp M 1 * (((m + 2 : ℤ) : ℂ) * t ^ (m + 2)) -
      (1 + circleExp M 1) * (((m + 1 : ℤ) : ℂ) * t ^ (m + 1)) +
      ((1 - nuRes α M ρ 0 * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) * ((m : ℂ) * t ^ m) = 0
  rw [zpow_add₀ ht_ne m 2, zpow_add₀ ht_ne m 1, zpow_two, zpow_one,
    Int.cast_add, Int.cast_add, Int.cast_ofNat, Int.cast_one]
  linear_combination (m : ℂ) * t ^ m * hchar + t ^ m * t * hderiv

/-- General counterexample at `k = 0`: for every discrete `ρ`-fold `M`-gon circle with `r ≠ 0`,
`α ≠ 0`, `2 < M`, and `0 < ρ`, the value `nuRes α M ρ 0 = 1 / (4α)` is never a resonance point. -/
theorem not_isResonancePoint_nuRes_zero {r α : ℝ} {M ρ : ℕ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ) :
    ¬ IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M) (nuRes α M ρ 0) := by
  rw [nuRes_zero_k]
  exact discreteCircle_not_isResonancePoint_quarter hr hα hM hρ

/-- More generally, for every integer multiple `k = q * (ρ M)` (where `tan(kπ / (ρM)) = 0` is
finite and well-defined), `nuRes α M ρ (q * (ρ M)) = 1 / (4α)` is never a resonance point. -/
theorem not_isResonancePoint_nuRes_mul_period {r α : ℝ} {M ρ : ℕ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ) (q : ℤ) :
    ¬ IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M)
      (nuRes α M ρ (q * (ρ * M : ℕ))) := by
  have hρ' : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (((q * (ρ * M : ℕ) : ℤ) : ℝ) * Real.pi / ((ρ : ℝ) * M)) = (q : ℝ) * Real.pi := by
    push_cast
    field_simp [hρ', hM']
  have hnu : nuRes α M ρ (q * (ρ * M : ℕ)) = 1 / (4 * α) := by
    rw [nuRes_def, harg, Real.tan_int_mul_pi]
    ring
  rw [hnu]
  exact discreteCircle_not_isResonancePoint_quarter hr hα hM hρ

/-- Concrete `r = 1, α = 1, M = 4, ρ = 1` witness for the failure of  at
`k = 0`: the unit square discrete circle with arc-length polarisation satisfies all standing
assumptions, has `nuRes 1 4 1 0 = 1 / 4`, and is not resonant at `ν = 1 / 4`. -/
theorem counterexample_resonance_k_zero :
    IsPolarisedCurve (discreteCircle 1 4) (circlePol 1 4) ∧
    IsArcLengthPolarised (discreteCircle 1 4) (circlePol 1 4) ∧
    (∀ m, discreteCircle 1 4 m ∈ imagSpace) ∧
    (∀ m, discreteCircle 1 4 (m + (1 * 4 : ℕ)) = discreteCircle 1 4 m) ∧
    nuRes 1 4 1 0 = (4 * (1 : ℝ))⁻¹ ∧
    ¬ IsResonancePoint (discreteCircle 1 4) (circlePol 1 4) (1 * 4) (nuRes 1 4 1 0) := by
  refine ⟨discreteCircle_isPolarisedCurve one_ne_zero one_ne_zero (by decide),
    by simpa using discreteCircle_isArcLengthPolarised 1 4,
    discreteCircle_mem_imagSpace 1 4,
    discreteCircle_periodic 1 4 1,
    by rw [nuRes_zero_k, one_div],
    not_isResonancePoint_nuRes_zero one_ne_zero one_ne_zero (by decide) (by decide)⟩

end ResonanceZeroCounterexample

end Papers.arxiv_2401_06570
