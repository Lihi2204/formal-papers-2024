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
public import Papers.arxiv_2401_06570.IsothermicAndDarboux
public import Papers.arxiv_2401_06570.PolarisedCurves
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Constant Mean Curvature Surfaces and Bianchi-Parallel Darboux Transforms

Formalization of discrete constant mean curvature (cmc) surfaces in `\mathrm{Im}\,\mathbb{H}`,
the Darboux-pair characterization of parallel cmc surfaces, and the initial-distance condition for
Darboux transforms of discrete cmc surfaces to remain cmc from Joseph Cho, Katrin Leschke, and
Yuta Ogata, *Discrete constant mean curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`, Section 2.2.3).

## Main declarations

- `IsDiscreteCMCWith`, `IsDiscreteCMC`, `IsParallelCMCWith`, `IsParallelCMC`: discrete cmc-`H`
  surfaces via a constant-distance Christoffel dual `f*` and simultaneous Christoffel–Darboux
  parallel cmc pairs, together with symmetry (`isChristoffelDual_symm`, `IsDiscreteCMCWith.symm`,
  `IsParallelCMCWith.symm`).
- `cmc_edge_crossRatio_iff`, `cmc_edge_orthog_of_ne`, `isParallelCMCWith_iff_orthog`,
  `isDiscreteCMCWith_isDarbouxTransform`, `isDiscreteCMCWith_isParallelCMCWith`: sharp single-edge
  orthogonality criterion for the Darboux cross-ratio `H^2 / \mu_{ij}`, automatic orthogonality on
  edges with `df^* \neq df`, and repaired Darboux-transform characterization of parallel cmc
  surfaces.
- `cmc_dist_sq_propagate_edge`, `cmc_dist_sq_const_of_exists`: single-edge and global constancy of
  the distance relation `|\hat{f} - f^*|^2 = H^{-2} (1 - H^2 / \nu)` along a Darboux transform.
- `bianchiParallel`, `bianchiParallel_dist_sq_sub`, `bianchiParallel_dist_sq_eq_iff`,
  `bianchiParallel_crossRatio`, `bianchiParallel_unique`, `bianchiParallel_isChristoffelDual`,
  `isDiscreteCMCWith_bianchiParallel_iff`, `cmc_darboux_isParallelCMC`,
  `isParallelCMC_darboux_of_initial_dist`, `isDiscreteCMC_darboux_of_initial_dist`,
  `isParallelCMC_bianchi_iff`, `isParallelCMC_bianchi_iff_of_pos`: explicit Bianchi parallel
  transform `\hat{f}^* = f^* + \nu^{-1} (\hat{f} - f)^{-1}`, sufficiency of the initial-distance
  condition, and sharp biconditional characterizations for the Bianchi
  parallel surface.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`):
  - Section 2.2.3 (lines 583–627): , ,
    .

## Formalization Notes

-  (lines 609–612 of `arXiv:2401.06570v1`): on edges where `df^* = df`
  (equivalently `f^*_j - f_j = f^*_i - f_i`), `|f^* - f|^2 = H^{-2}` does not force the Darboux
  cross-ratio `H^2 / \mu_{ij}` unless `f^* - f` is orthogonal to `df`; `cmc_edge_crossRatio_iff`,
  `cmc_edge_orthog_of_ne`, and `isDiscreteCMCWith_isDarbouxTransform` record the exact necessary
  and sufficient condition.
-  (lines 616–622 of `arXiv:2401.06570v1`): the sufficiency direction holds
  for parallel cmc surfaces with `\nu \neq 0` avoiding all edge labels, whereas the unguarded
  converse for arbitrary cmc curvature fails; `isParallelCMC_darboux_of_initial_dist`,
  `isDiscreteCMCWith_bianchiParallel_iff`, and `isParallelCMC_bianchi_iff` give the sharp repaired
  characterizations.
-/

public section

open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### 1. Pure-imaginary quaternion helpers -/

section PureQuatHelpers

private theorem coe_eq_smul_one (r : ℝ) : (r : ℍ) = r • (1 : ℍ) := by
  rw [← Quaternion.coe_mul_eq_smul, mul_one]

private theorem pure_star {q : ℍ} (hq : q ∈ imagSpace) : star q = -q := by
  ext <;> simp [mem_imagSpace_iff.mp hq]

private theorem pure_mul_self {q : ℍ} (hq : q ∈ imagSpace) :
    q * q = -(q.normSq • (1 : ℍ)) := by
  rw [← sq, hq.sq_eq_neg_normSq, coe_eq_smul_one]

private theorem pure_inv_mem {q : ℍ} (hq : q ∈ imagSpace) : q⁻¹ ∈ imagSpace := by
  rw [inv_eq_neg_div_normSq_of_pure hq, mem_imagSpace_iff]
  simp [mem_imagSpace_iff.mp hq]

private theorem pure_add_mem {p q : ℍ} (hp : p ∈ imagSpace) (hq : q ∈ imagSpace) :
    p + q ∈ imagSpace :=
  hp.add hq

private theorem pure_sub_mem {p q : ℍ} (hp : p ∈ imagSpace) (hq : q ∈ imagSpace) :
    p - q ∈ imagSpace :=
  hp.sub hq

private theorem pure_smul_mem {r : ℝ} {q : ℍ} (hq : q ∈ imagSpace) : r • q ∈ imagSpace := by
  rw [mem_imagSpace_iff]
  simp [mem_imagSpace_iff.mp hq]

private theorem pure_anticomm {p q : ℍ} (hp : p ∈ imagSpace) (hq : q ∈ imagSpace) :
    p * q + q * p = ((2 * (p * q).re : ℝ) : ℍ) := by
  ext <;> simp [mem_imagSpace_iff.mp hp, mem_imagSpace_iff.mp hq] <;> ring

private theorem pure_re_mul_add_sub {p q : ℍ} (hp : p ∈ imagSpace) (hq : q ∈ imagSpace) :
    ((p + q) * (q - p)).re = p.normSq - q.normSq := by
  simp [Quaternion.normSq_def', mem_imagSpace_iff.mp hp, mem_imagSpace_iff.mp hq]
  ring

private theorem pure_inv_of_normSq_eq {q : ℍ} {H : ℝ} (hq : q ∈ imagSpace)
    (hn : q.normSq = (H ^ 2)⁻¹) : q⁻¹ = -((H ^ 2 : ℝ) • q) := by
  rw [inv_eq_neg_div_normSq_of_pure hq, hn, inv_inv]

private theorem quat_normSq_neg (q : ℍ) : (-q).normSq = q.normSq := by
  simp [Quaternion.normSq_def']

private theorem quat_normSq_smul (r : ℝ) (q : ℍ) : (r • q).normSq = r ^ 2 * q.normSq := by
  simp [Quaternion.normSq_def']
  ring

private theorem quat_normSq_sub (x y : ℍ) :
    (x - y).normSq = x.normSq + y.normSq - 2 * (x * star y).re := by
  simp [Quaternion.normSq_def']
  ring

private theorem quat_normSq_ne_zero {q : ℍ} (hq : q ≠ 0) : q.normSq ≠ 0 :=
  mt Quaternion.normSq_eq_zero.mp hq

private theorem quat_ne_zero_of_normSq_ne_zero {q : ℍ} (hq : q.normSq ≠ 0) : q ≠ 0 :=
  fun h ↦ hq (by simp [h])

private theorem quat_smul_inv (r : ℝ) (q : ℍ) : (r • q)⁻¹ = r⁻¹ • q⁻¹ := by
  rw [← Quaternion.coe_mul_eq_smul, mul_inv_rev, ← Quaternion.coe_inv,
    ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]

private theorem quat_star_smul (r : ℝ) (q : ℍ) : star (r • q) = r • star q := by
  ext <;> simp

private theorem int_prop_iff_of_step {P : ℤ → Prop} (hstep : ∀ k, P k ↔ P (k + 1)) (k : ℤ) :
    P k ↔ P 0 := by
  induction k using Int.induction_on with
  | zero => exact Iff.rfl
  | succ i ih => exact (hstep i).symm.trans ih
  | pred i ih =>
    have h := hstep (-↑i - 1)
    have hsub : (-↑i - 1 : ℤ) + 1 = -↑i := by omega
    rw [hsub] at h
    exact h.trans ih

end PureQuatHelpers

/-! ### 2. Discrete constant mean curvature surfaces -/

section DiscreteCMCDefs

/-- Christoffel duality is symmetric whenever all edge labels are nonzero. -/
theorem isChristoffelDual_symm {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    (hμh : ∀ m, μh m ≠ 0) (hμv : ∀ n, μv n ≠ 0)
    (hd : IsChristoffelDual f fstar μh μv) :
    IsChristoffelDual fstar f μh μv := by
  refine (isChristoffelDual_iff fstar f μh μv).2 fun m n ↦ ⟨?_, ?_⟩
  · have hh := hd.horiz_sub m n
    rw [dualFormH_def] at hh ⊢
    rw [hh, quat_smul_inv, inv_inv, inv_inv, smul_smul, inv_mul_cancel₀ (hμh m), one_smul]
  · have hv := hd.vert_sub m n
    rw [dualFormV_def] at hv ⊢
    rw [hv, quat_smul_inv, inv_inv, inv_inv, smul_smul, inv_mul_cancel₀ (hμv n), one_smul]

/-- A discrete surface `f : ℤ × ℤ → ℍ` is discrete cmc-`H` with parallel cmc surface `fstar` if
`H ≠ 0`, both `f` and `fstar` lie in `\mathrm{Im}\,\mathbb{H}`, `f` is
discrete isothermic with factorising functions `(μh, μv)`, `fstar` is a Christoffel dual of `f`,
and `|fstar v - f v|^2 = H^{-2}` at every vertex `v`. -/
def IsDiscreteCMCWith (f fstar : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) : Prop :=
  H ≠ 0 ∧
  (∀ v, f v ∈ imagSpace) ∧
  (∀ v, fstar v ∈ imagSpace) ∧
  IsDiscreteIsothermic f μh μv ∧
  IsChristoffelDual f fstar μh μv ∧
  ∀ v, (fstar v - f v).normSq = (H ^ 2)⁻¹

/-- Unfolding characterization of `IsDiscreteCMCWith`. -/
theorem isDiscreteCMCWith_iff (f fstar : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) :
    IsDiscreteCMCWith f fstar μh μv H ↔
      H ≠ 0 ∧
      (∀ v, f v ∈ imagSpace) ∧
      (∀ v, fstar v ∈ imagSpace) ∧
      IsDiscreteIsothermic f μh μv ∧
      IsChristoffelDual f fstar μh μv ∧
      ∀ v, (fstar v - f v).normSq = (H ^ 2)⁻¹ :=
  Iff.rfl

/-- The mean curvature parameter `H` of a discrete cmc surface is nonzero. -/
theorem IsDiscreteCMCWith.meanCurv_ne_zero {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) : H ≠ 0 := h.1

/-- Every vertex of a discrete cmc surface lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem IsDiscreteCMCWith.mem_imagSpace {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) (v : ℤ × ℤ) : f v ∈ imagSpace := h.2.1 v

/-- Every vertex of the parallel cmc surface lies in `\mathrm{Im}\,\mathbb{H}`. -/
theorem IsDiscreteCMCWith.star_mem_imagSpace {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) (v : ℤ × ℤ) : fstar v ∈ imagSpace := h.2.2.1 v

/-- A discrete cmc surface is discrete isothermic. -/
theorem IsDiscreteCMCWith.isDiscreteIsothermic {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) : IsDiscreteIsothermic f μh μv := h.2.2.2.1

/-- The parallel cmc surface `fstar` is a Christoffel dual of `f`. -/
theorem IsDiscreteCMCWith.isChristoffelDual {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) : IsChristoffelDual f fstar μh μv := h.2.2.2.2.1

/-- Constant vertex-to-vertex squared distance `|fstar v - f v|^2 = H^{-2}`. -/
theorem IsDiscreteCMCWith.dist_sq_eq {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) (v : ℤ × ℤ) :
    (fstar v - f v).normSq = (H ^ 2)⁻¹ := h.2.2.2.2.2 v

/-- A discrete cmc surface and its parallel cmc surface are disjoint at every vertex. -/
theorem IsDiscreteCMCWith.ne_star {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) (v : ℤ × ℤ) : f v ≠ fstar v := by
  have hns : (fstar v - f v).normSq ≠ 0 := by
    rw [h.dist_sq_eq v]
    exact inv_ne_zero (pow_ne_zero 2 h.meanCurv_ne_zero)
  exact (sub_ne_zero.mp (quat_ne_zero_of_normSq_ne_zero hns)).symm

/-- The parallel cmc surface `fstar` is itself discrete cmc-`H` with parallel surface `f`. -/
theorem IsDiscreteCMCWith.symm {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsDiscreteCMCWith f fstar μh μv H) : IsDiscreteCMCWith fstar f μh μv H := by
  refine ⟨h.meanCurv_ne_zero, h.star_mem_imagSpace, h.mem_imagSpace,
    isChristoffelDual_isDiscreteIsothermic h.isDiscreteIsothermic h.isChristoffelDual,
    isChristoffelDual_symm h.isDiscreteIsothermic.muH_ne_zero h.isDiscreteIsothermic.muV_ne_zero
      h.isChristoffelDual,
    fun v ↦ ?_⟩
  rw [← neg_sub (fstar v) (f v), quat_normSq_neg, h.dist_sq_eq v]

/-- A discrete surface `f : ℤ × ℤ → ℍ` is discrete cmc-`H` if it admits a
parallel cmc surface `fstar`. -/
def IsDiscreteCMC (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) : Prop :=
  ∃ fstar : ℤ × ℤ → ℍ, IsDiscreteCMCWith f fstar μh μv H

/-- Unfolding characterization of `IsDiscreteCMC`. -/
theorem isDiscreteCMC_iff (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) :
    IsDiscreteCMC f μh μv H ↔ ∃ fstar : ℤ × ℤ → ℍ, IsDiscreteCMCWith f fstar μh μv H :=
  Iff.rfl

/-- Simultaneous Christoffel–Darboux characterization of discrete cmc-`H` pairs: `fstar` is both a
parallel cmc surface of `f` (`IsDiscreteCMCWith`) and a Darboux transform of `f` with spectral
parameter `H^2`. -/
def IsParallelCMCWith (f fstar : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) : Prop :=
  IsDiscreteCMCWith f fstar μh μv H ∧ IsDarbouxTransform f fstar μh μv (H ^ 2)

/-- Unfolding characterization of `IsParallelCMCWith`. -/
theorem isParallelCMCWith_iff (f fstar : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) :
    IsParallelCMCWith f fstar μh μv H ↔
      IsDiscreteCMCWith f fstar μh μv H ∧ IsDarbouxTransform f fstar μh μv (H ^ 2) :=
  Iff.rfl

/-- Underlying `IsDiscreteCMCWith` predicate of a simultaneous Christoffel–Darboux cmc pair. -/
theorem IsParallelCMCWith.isDiscreteCMCWith {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsParallelCMCWith f fstar μh μv H) : IsDiscreteCMCWith f fstar μh μv H := h.1

/-- Underlying Darboux transform predicate with spectral parameter `H^2`. -/
theorem IsParallelCMCWith.isDarbouxTransform {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsParallelCMCWith f fstar μh μv H) : IsDarbouxTransform f fstar μh μv (H ^ 2) := h.2

/-- Symmetry of simultaneous Christoffel–Darboux cmc pairs. -/
theorem IsParallelCMCWith.symm {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsParallelCMCWith f fstar μh μv H) : IsParallelCMCWith fstar f μh μv H :=
  ⟨h.1.symm, isDarbouxTransform_symm (pow_ne_zero 2 h.1.meanCurv_ne_zero)
    h.1.isDiscreteIsothermic.muH_ne_zero h.1.isDiscreteIsothermic.muV_ne_zero
    h.1.isDiscreteIsothermic.horiz_ne h.1.isDiscreteIsothermic.vert_ne h.2⟩

/-- A discrete surface `f : ℤ × ℤ → ℍ` is a parallel cmc-`H` surface if it admits a simultaneous
Christoffel and Darboux transform `fstar` at constant distance `|H|^{-1}`. -/
def IsParallelCMC (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) : Prop :=
  ∃ fstar : ℤ × ℤ → ℍ, IsParallelCMCWith f fstar μh μv H

/-- Unfolding characterization of `IsParallelCMC`. -/
theorem isParallelCMC_iff (f : ℤ × ℤ → ℍ) (μh μv : ℤ → ℝ) (H : ℝ) :
    IsParallelCMC f μh μv H ↔ ∃ fstar : ℤ × ℤ → ℍ, IsParallelCMCWith f fstar μh μv H :=
  Iff.rfl

/-- Every parallel cmc-`H` surface is in particular discrete cmc-`H`. -/
theorem IsParallelCMC.isDiscreteCMC {f : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (h : IsParallelCMC f μh μv H) : IsDiscreteCMC f μh μv H :=
  let ⟨fstar, hfstar⟩ := h
  ⟨fstar, hfstar.isDiscreteCMCWith⟩

end DiscreteCMCDefs

/-! ### 3. Repaired Darboux characterization of parallel cmc surfaces -/

section ParallelCMCDarboux

/-- Sharp single-edge criterion for a parallel cmc edge to satisfy the Darboux cross-ratio
condition with spectral parameter `H^2`: `quatCrossRatio fi fj fsj fsi = H^2 / μij` holds if and
only if the sum of vertex offsets `(fsi - fi) + (fsj - fj)` is orthogonal to `fi - fj`. -/
theorem cmc_edge_crossRatio_iff {fi fj fsi fsj : ℍ} {μij H : ℝ}
    (hfi : fi ∈ imagSpace) (hfj : fj ∈ imagSpace)
    (hfsi : fsi ∈ imagSpace) (hfsj : fsj ∈ imagSpace)
    (hne : fi ≠ fj) (hμ : μij ≠ 0) (hH : H ≠ 0)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹)
    (hnj : (fsj - fj).normSq = (H ^ 2)⁻¹) :
    quatCrossRatio fi fj fsj fsi = ((H ^ 2 / μij : ℝ) : ℍ) ↔
      ((fsi - fi + (fsj - fj)) * (fi - fj)).re = 0 := by
  set df : ℍ := fi - fj
  set ni : ℍ := fsi - fi
  set nj : ℍ := fsj - fj
  have hdf_pure : df ∈ imagSpace := pure_sub_mem hfi hfj
  have hni_pure : ni ∈ imagSpace := pure_sub_mem hfsi hfi
  have hnj_pure : nj ∈ imagSpace := pure_sub_mem hfsj hfj
  have hdf0 : df ≠ 0 := sub_ne_zero.mpr hne
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have hni_inv : ni⁻¹ = -((H ^ 2 : ℝ) • ni) := pure_inv_of_normSq_eq hni_pure hni
  have hnj_inv : nj⁻¹ = -((H ^ 2 : ℝ) • nj) := pure_inv_of_normSq_eq hnj_pure hnj
  have hni_sq : ni * ni = -((H ^ 2)⁻¹ • (1 : ℍ)) := by rw [pure_mul_self hni_pure, hni]
  have hcr_eval : quatCrossRatio fi fj fsj fsi =
      (H ^ 2 * H ^ 2 / μij : ℝ) • (df * nj * df⁻¹ * ni) := by
    rw [quatCrossRatio_def]
    have h1 : fj - fsj = -nj := by simp [nj]
    have h2 : fsj - fsi = -(fsi - fsj) := by abel
    rw [h1, h2, hdual, inv_neg, hni_inv, hnj_inv]
    simp only [mul_neg, neg_mul, smul_neg, neg_neg, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring
  have hdiff_smul : nj - ni = (1 + μij⁻¹ * (df.normSq)⁻¹ : ℝ) • df := by
    have hsub : nj - ni = df - (fsi - fsj) := by simp only [nj, ni, df]; abel
    rw [hsub, hdual, inv_eq_neg_div_normSq_of_pure hdf_pure, smul_neg, sub_neg_eq_add, smul_smul,
      add_smul, one_smul]
  have hcomm : df * (nj - ni) = (nj - ni) * df := by
    rw [hdiff_smul, mul_smul_comm, smul_mul_assoc]
  have hanticomm_eq : (2 : ℝ) • (df * nj + ni * df) =
      ((2 * ((ni + nj) * df).re : ℝ) : ℍ) := by
    have h1 : df * nj - df * ni = nj * df - ni * df := by simpa [mul_sub, sub_mul] using hcomm
    have h2 : df * nj + ni * df = df * ni + nj * df := by
      have := congrArg (fun x ↦ x + df * ni + ni * df) h1
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hsum : (2 : ℝ) • (df * nj + ni * df) = (ni + nj) * df + df * (ni + nj) := by
      rw [two_smul, add_mul, mul_add]
      calc
        df * nj + ni * df + (df * nj + ni * df)
          = (df * ni + nj * df) + (df * nj + ni * df) := by rw [← h2]
        _ = ni * df + nj * df + (df * ni + df * nj) := by abel
    rw [hsum, pure_anticomm (pure_add_mem hni_pure hnj_pure) hdf_pure]
  have hzero_iff : df * nj + ni * df = 0 ↔ ((ni + nj) * df).re = 0 := by
    constructor
    · intro hz
      have h0 : ((2 * ((ni + nj) * df).re : ℝ) : ℍ) = 0 := by rw [← hanticomm_eq, hz, smul_zero]
      have hr : 2 * ((ni + nj) * df).re = 0 := Quaternion.coe_inj.mp (by simpa using h0)
      linarith
    · intro hre
      have h0 : (2 : ℝ) • (df * nj + ni * df) = 0 := by
        rw [hanticomm_eq, hre, mul_zero, Quaternion.coe_zero]
      exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
  rw [hcr_eval, ← hzero_iff]
  constructor
  · intro hcr
    have hcoeff : (H ^ 2 * H ^ 2 / μij : ℝ) ≠ 0 := div_ne_zero (mul_ne_zero hH2 hH2) hμ
    have hprod : df * nj * df⁻¹ * ni = (H ^ 2)⁻¹ • (1 : ℍ) := by
      have hm := congrArg (((H ^ 2 * H ^ 2 / μij)⁻¹ : ℝ) • ·) hcr
      rw [coe_eq_smul_one, smul_smul, smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hm
      have hval : (H ^ 2 * H ^ 2 / μij)⁻¹ * (H ^ 2 / μij) = (H ^ 2)⁻¹ := by
        field_simp [hH2, hμ]
      rwa [hval] at hm
    have hconj : df * nj * df⁻¹ = -ni := by
      have hm := congrArg (· * ni) hprod
      rw [mul_assoc (df * nj * df⁻¹), hni_sq] at hm
      simp only [mul_neg, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at hm
      have hm2 := congrArg ((H ^ 2 : ℝ) • ·) hm
      simp only [smul_neg, smul_smul, mul_inv_cancel₀ hH2, one_smul] at hm2
      exact neg_eq_iff_eq_neg.mp hm2
    have hmul := congrArg (· * df) hconj
    rw [mul_assoc (df * nj), inv_mul_cancel₀ hdf0, mul_one, neg_mul] at hmul
    rw [hmul, neg_add_cancel]
  · intro hsum
    have hmul : df * nj = -(ni * df) := eq_neg_of_add_eq_zero_left hsum
    have hconj : df * nj * df⁻¹ = -ni := by
      rw [hmul, neg_mul, mul_assoc, mul_inv_cancel₀ hdf0, mul_one]
    rw [hconj, neg_mul, hni_sq, neg_neg, smul_smul, coe_eq_smul_one]
    congr 1
    field_simp [hH2, hμ]

/-- On any parallel cmc edge with `fsi - fsj ≠ fi - fj`, the orthogonality condition
`((fsi - fi + (fsj - fj)) * (fi - fj)).re = 0` holds automatically from equal offset lengths. -/
theorem cmc_edge_orthog_of_ne {fi fj fsi fsj : ℍ} {μij H : ℝ}
    (hfi : fi ∈ imagSpace) (hfj : fj ∈ imagSpace)
    (hfsi : fsi ∈ imagSpace) (hfsj : fsj ∈ imagSpace)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹)
    (hnj : (fsj - fj).normSq = (H ^ 2)⁻¹)
    (hdiff : fsi - fsj ≠ fi - fj) :
    ((fsi - fi + (fsj - fj)) * (fi - fj)).re = 0 := by
  set df : ℍ := fi - fj
  set ni : ℍ := fsi - fi
  set nj : ℍ := fsj - fj
  have hdf_pure : df ∈ imagSpace := pure_sub_mem hfi hfj
  have hdiff_smul : nj - ni = (1 + μij⁻¹ * (df.normSq)⁻¹ : ℝ) • df := by
    have hsub : nj - ni = df - (fsi - fsj) := by simp only [nj, ni, df]; abel
    rw [hsub, hdual, inv_eq_neg_div_normSq_of_pure hdf_pure, smul_neg, sub_neg_eq_add, smul_smul,
      add_smul, one_smul]
  have hlam : (1 + μij⁻¹ * (df.normSq)⁻¹ : ℝ) ≠ 0 := by
    intro h0
    have hnj_eq : nj - ni = 0 := by rw [hdiff_smul, h0, zero_smul]
    have hsub : fsi - fsj - (fi - fj) = 0 := by
      have : fsi - fsj - (fi - fj) = -(nj - ni) := by simp only [nj, ni]; abel
      rw [this, hnj_eq, neg_zero]
    exact hdiff (sub_eq_zero.mp hsub)
  have hre0 : ((ni + nj) * (nj - ni)).re = 0 := by
    rw [pure_re_mul_add_sub (pure_sub_mem hfsi hfi) (pure_sub_mem hfsj hfj), hni, hnj, sub_self]
  rw [hdiff_smul, mul_smul_comm, QuaternionAlgebra.re_smul, smul_eq_mul] at hre0
  exact (mul_eq_zero.mp hre0).resolve_left hlam

/-- Complete characterization of when a discrete cmc pair `(f, fstar)` is a simultaneous
Christoffel–Darboux pair (`IsParallelCMCWith`). -/
theorem isParallelCMCWith_iff_orthog {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (hcmc : IsDiscreteCMCWith f fstar μh μv H) :
    IsParallelCMCWith f fstar μh μv H ↔
      (∀ m n,
        ((fstar (m, n) - f (m, n) + (fstar (m + 1, n) - f (m + 1, n))) *
          (f (m, n) - f (m + 1, n))).re = 0) ∧
      (∀ m n,
        ((fstar (m, n) - f (m, n) + (fstar (m, n + 1) - f (m, n + 1))) *
          (f (m, n) - f (m, n + 1))).re = 0) := by
  have hfs_iso := isChristoffelDual_isDiscreteIsothermic hcmc.isDiscreteIsothermic
    hcmc.isChristoffelDual
  rw [isParallelCMCWith_iff, and_iff_right hcmc, isDarbouxTransform_iff]
  have hh_iff : ∀ m n,
      quatCrossRatio (f (m, n)) (f (m + 1, n)) (fstar (m + 1, n)) (fstar (m, n)) =
        ((H ^ 2 / μh m : ℝ) : ℍ) ↔
      ((fstar (m, n) - f (m, n) + (fstar (m + 1, n) - f (m + 1, n))) *
        (f (m, n) - f (m + 1, n))).re = 0 := fun m n ↦
    cmc_edge_crossRatio_iff (hcmc.mem_imagSpace _) (hcmc.mem_imagSpace _)
      (hcmc.star_mem_imagSpace _) (hcmc.star_mem_imagSpace _)
      (hcmc.isDiscreteIsothermic.horiz_ne m n) (hcmc.isDiscreteIsothermic.muH_ne_zero m)
      hcmc.meanCurv_ne_zero (by rw [hcmc.isChristoffelDual.horiz_sub, dualFormH_def])
      (hcmc.dist_sq_eq _) (hcmc.dist_sq_eq _)
  have hv_iff : ∀ m n,
      quatCrossRatio (f (m, n)) (f (m, n + 1)) (fstar (m, n + 1)) (fstar (m, n)) =
        ((H ^ 2 / μv n : ℝ) : ℍ) ↔
      ((fstar (m, n) - f (m, n) + (fstar (m, n + 1) - f (m, n + 1))) *
        (f (m, n) - f (m, n + 1))).re = 0 := fun m n ↦
    cmc_edge_crossRatio_iff (hcmc.mem_imagSpace _) (hcmc.mem_imagSpace _)
      (hcmc.star_mem_imagSpace _) (hcmc.star_mem_imagSpace _)
      (hcmc.isDiscreteIsothermic.vert_ne m n) (hcmc.isDiscreteIsothermic.muV_ne_zero n)
      hcmc.meanCurv_ne_zero (by rw [hcmc.isChristoffelDual.vert_sub, dualFormV_def])
      (hcmc.dist_sq_eq _) (hcmc.dist_sq_eq _)
  constructor
  · rintro ⟨_, _, _, hcr_h, hcr_v⟩
    exact ⟨fun m n ↦ (hh_iff m n).mp (hcr_h m n), fun m n ↦ (hv_iff m n).mp (hcr_v m n)⟩
  · rintro ⟨hh, hv⟩
    exact ⟨fun m n ↦ hcmc.ne_star (m, n), hfs_iso.horiz_ne, hfs_iso.vert_ne,
      fun m n ↦ (hh_iff m n).mpr (hh m n), fun m n ↦ (hv_iff m n).mpr (hv m n)⟩

/-- Repaired : a parallel cmc surface `fstar` of a discrete cmc-`H` surface
`f` is a Darboux transform of `f` with spectral parameter `H^2` provided that on every edge where
`df^* = df`, the vertex offset `fstar - f` is orthogonal to `df`. -/
theorem isDiscreteCMCWith_isDarbouxTransform {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (hcmc : IsDiscreteCMCWith f fstar μh μv H)
    (hh : ∀ m n,
      fstar (m, n) - fstar (m + 1, n) = f (m, n) - f (m + 1, n) →
      ((fstar (m, n) - f (m, n)) * (f (m, n) - f (m + 1, n))).re = 0)
    (hv : ∀ m n,
      fstar (m, n) - fstar (m, n + 1) = f (m, n) - f (m, n + 1) →
      ((fstar (m, n) - f (m, n)) * (f (m, n) - f (m, n + 1))).re = 0) :
    IsDarbouxTransform f fstar μh μv (H ^ 2) := by
  have hedge : ∀ (p q : ℤ × ℤ) (μ : ℝ),
      fstar p - fstar q = (μ⁻¹ : ℝ) • (f p - f q)⁻¹ →
      (fstar p - fstar q = f p - f q → ((fstar p - f p) * (f p - f q)).re = 0) →
      ((fstar p - f p + (fstar q - f q)) * (f p - f q)).re = 0 := by
    intro p q μ hdual horth
    by_cases heq : fstar p - fstar q = f p - f q
    · have hneq : fstar q - f q = fstar p - f p := by
        have h1 : (fstar q - f q) - (fstar p - f p) = (f p - f q) - (fstar p - fstar q) := by abel
        exact sub_eq_zero.mp (by rw [h1, heq, sub_self])
      rw [hneq, add_mul, QuaternionAlgebra.re_add, horth heq, add_zero]
    · exact cmc_edge_orthog_of_ne (hcmc.mem_imagSpace p) (hcmc.mem_imagSpace q)
        (hcmc.star_mem_imagSpace p) (hcmc.star_mem_imagSpace q) hdual
        (hcmc.dist_sq_eq p) (hcmc.dist_sq_eq q) heq
  refine ((isParallelCMCWith_iff_orthog hcmc).mpr ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩).isDarbouxTransform
  · exact hedge (m, n) (m + 1, n) (μh m)
      (by rw [hcmc.isChristoffelDual.horiz_sub, dualFormH_def]) (hh m n)
  · exact hedge (m, n) (m, n + 1) (μv n)
      (by rw [hcmc.isChristoffelDual.vert_sub, dualFormV_def]) (hv m n)

/-- Corollary of `isDiscreteCMCWith_isDarbouxTransform` upgrading a discrete cmc pair to a
simultaneous Christoffel–Darboux pair (`IsParallelCMCWith`). -/
theorem isDiscreteCMCWith_isParallelCMCWith {f fstar : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H : ℝ}
    (hcmc : IsDiscreteCMCWith f fstar μh μv H)
    (hh : ∀ m n,
      fstar (m, n) - fstar (m + 1, n) = f (m, n) - f (m + 1, n) →
      ((fstar (m, n) - f (m, n)) * (f (m, n) - f (m + 1, n))).re = 0)
    (hv : ∀ m n,
      fstar (m, n) - fstar (m, n + 1) = f (m, n) - f (m, n + 1) →
      ((fstar (m, n) - f (m, n)) * (f (m, n) - f (m, n + 1))).re = 0) :
    IsParallelCMCWith f fstar μh μv H :=
  ⟨hcmc, isDiscreteCMCWith_isDarbouxTransform hcmc hh hv⟩

end ParallelCMCDarboux

/-! ### 4. Edge propagation of the Darboux cmc distance relation -/

section DistancePropagation

private theorem darboux_edge_diff_eq {fi fj fsi fsj fhi fhj : ℍ} {μij ν : ℝ}
    (hne : fi ≠ fj) (hhi : fhi ≠ fi) (hhj : fhj ≠ fj)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hcr : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ)) :
    fhi - fhj = ν • ((fhj - fj) * (fsi - fsj) * (fhi - fi)) := by
  have hdf0 : fi - fj ≠ 0 := sub_ne_zero.mpr hne
  have hvi0 : fhi - fi ≠ 0 := sub_ne_zero.mpr hhi
  have hvj0 : fhj - fj ≠ 0 := sub_ne_zero.mpr hhj
  have hcr' : (fi - fj) * (fhj - fj)⁻¹ * (fhi - fhj) * (fhi - fi)⁻¹ = ((ν / μij : ℝ) : ℍ) := by
    rw [← hcr, quatCrossRatio_def, ← neg_sub fhj fj, ← neg_sub fhi fhj]
    simp only [inv_neg, mul_neg, neg_mul, neg_neg]
  have hm := congrArg (fun x ↦ (fhj - fj) * (fi - fj)⁻¹ * x * (fhi - fi)) hcr'
  have hl : (fhj - fj) * (fi - fj)⁻¹ *
      ((fi - fj) * (fhj - fj)⁻¹ * (fhi - fhj) * (fhi - fi)⁻¹) * (fhi - fi) = fhi - fhj := by
    simp only [mul_assoc, inv_mul_cancel_left₀ hdf0, mul_inv_cancel_left₀ hvj0,
      inv_mul_cancel₀ hvi0, mul_one]
  have hr : (fhj - fj) * (fi - fj)⁻¹ * ((ν / μij : ℝ) : ℍ) * (fhi - fi) =
      ν • ((fhj - fj) * (fsi - fsj) * (fhi - fi)) := by
    rw [hdual, coe_eq_smul_one, div_eq_mul_inv]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_one]
  exact hl.symm.trans (hm.trans hr)

private theorem cmc_edge_dual_anticomm {fi fj fsi fsj : ℍ} {μij H : ℝ}
    (hfi : fi ∈ imagSpace) (hfsi : fsi ∈ imagSpace)
    (hne : fi ≠ fj) (hH : H ≠ 0)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹)
    (hnj : (fsj - fj).normSq = (H ^ 2)⁻¹)
    (hcr_s : quatCrossRatio fi fj fsj fsi = ((H ^ 2 / μij : ℝ) : ℍ)) :
    (fsj - fj) * (fsi - fsj) = -((fsi - fsj) * (fsi - fi)) := by
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have hui0 : fsi - fi ≠ 0 :=
    quat_ne_zero_of_normSq_ne_zero (by rw [hni]; exact inv_ne_zero hH2)
  have huj0 : fsj - fj ≠ 0 :=
    quat_ne_zero_of_normSq_ne_zero (by rw [hnj]; exact inv_ne_zero hH2)
  have hstep : fsi - fsj = (H ^ 2 : ℝ) • ((fsj - fj) * (fsi - fsj) * (fsi - fi)) :=
    darboux_edge_diff_eq hne (sub_ne_zero.mp hui0) (sub_ne_zero.mp huj0) hdual hcr_s
  have hui_sq : (fsi - fi) * (fsi - fi) = -((H ^ 2)⁻¹ • (1 : ℍ)) := by
    rw [pure_mul_self (pure_sub_mem hfsi hfi), hni]
  have hm := congrArg (· * (fsi - fi)) hstep
  simp only [smul_mul_assoc, mul_assoc, hui_sq, mul_neg, mul_smul_comm, smul_neg, smul_smul,
    mul_one, mul_inv_cancel₀ hH2, one_smul] at hm
  exact neg_eq_iff_eq_neg.mp hm.symm

/-- Single-edge propagation of the Darboux cmc distance relation: along a parallel cmc edge
`(i, j)` with `ν ≠ 0` and `ν ≠ μij`, `|fhi - fsi|^2 = H^{-2} (1 - H^2 / ν)` implies
`|fhj - fsj|^2 = H^{-2} (1 - H^2 / ν)`. -/
theorem cmc_dist_sq_propagate_edge {fi fj fsi fsj fhi fhj : ℍ} {μij H ν : ℝ}
    (hfi : fi ∈ imagSpace) (hfsi : fsi ∈ imagSpace) (hfhi : fhi ∈ imagSpace)
    (hne : fi ≠ fj) (hμ : μij ≠ 0) (hH : H ≠ 0) (hν : ν ≠ 0) (hνμ : ν ≠ μij)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹)
    (hnj : (fsj - fj).normSq = (H ^ 2)⁻¹)
    (hcr_s : quatCrossRatio fi fj fsj fsi = ((H ^ 2 / μij : ℝ) : ℍ))
    (hhi : fhi ≠ fi) (hhj : fhj ≠ fj)
    (hcr_h : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ))
    (hdist : (fhi - fsi).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) :
    (fhj - fsj).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) := by
  set df : ℍ := fi - fj
  set dfs : ℍ := fsi - fsj
  set ui : ℍ := fsi - fi
  set uj : ℍ := fsj - fj
  set vi : ℍ := fhi - fi
  set vj : ℍ := fhj - fj
  set wi : ℍ := fhi - fsi
  set wj : ℍ := fhj - fsj
  set a : ℝ := (H ^ 2)⁻¹
  set b : ℝ := (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)
  set q : ℍ := 1 + ν • (dfs * vi)
  have hdf0 : df ≠ 0 := sub_ne_zero.mpr hne
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have hanti : uj * dfs = -(dfs * ui) :=
    cmc_edge_dual_anticomm hfi hfsi hne hH hdual hni hnj hcr_s
  have hdh : fhi - fhj = ν • (vj * dfs * vi) := darboux_edge_diff_eq hne hhi hhj hdual hcr_h
  have hvi_eq : vi = wi + ui := by simp only [vi, wi, ui]; abel
  have hvj_eq : vj = wj + uj := by simp only [vj, wj, uj]; abel
  have hui_sq : ui * ui = -(a • (1 : ℍ)) := by rw [pure_mul_self (pure_sub_mem hfsi hfi), hni]
  have hwi_sq : wi * wi = -(b • (1 : ℍ)) := by rw [pure_mul_self (pure_sub_mem hfhi hfsi), hdist]
  have hscalar : 1 - ν * a = -(ν * b) := by
    simp only [a, b]
    field_simp [hH2, hν]
    ring
  have hconj : wj * q = q * wi := by
    have hdiff_w : wj - wi = dfs - (fhi - fhj) := by simp only [wj, wi, dfs]; abel
    have h1 : wj * q = wi + dfs - ν • (uj * dfs * vi) := by
      have h2 : fhi - fhj = ν • (wj * dfs * vi) + ν • (uj * dfs * vi) := by
        rw [hdh, hvj_eq, add_mul, add_mul, smul_add]
      calc
        wj * q = wj + ν • (wj * dfs * vi) := by
              simp only [q, mul_add, mul_one, mul_smul_comm, mul_assoc]
        _ = (wi + (wj - wi)) + ν • (wj * dfs * vi) := by abel
        _ = (wi + (dfs - (ν • (wj * dfs * vi) + ν • (uj * dfs * vi)))) +
              ν • (wj * dfs * vi) := by rw [hdiff_w, h2]
        _ = wi + dfs - ν • (uj * dfs * vi) := by abel
    have h2 : -(ν • (uj * dfs * vi)) = ν • (dfs * ui * wi) - (ν * a) • dfs := by
      calc
        -(ν • (uj * dfs * vi))
          = ν • (dfs * ui * (wi + ui)) := by
              rw [hvi_eq, hanti]
              simp only [neg_mul, smul_neg, neg_neg, mul_assoc]
        _ = ν • (dfs * ui * wi) + ν • (dfs * (ui * ui)) := by
              rw [mul_add, smul_add]; simp only [mul_assoc]
        _ = ν • (dfs * ui * wi) - (ν * a) • dfs := by
              rw [hui_sq]
              simp only [mul_neg, mul_smul_comm, mul_one, smul_neg, smul_smul, sub_eq_add_neg]
    have h3 : q * wi = wi + ν • (dfs * ui * wi) - (ν * b) • dfs := by
      calc
        q * wi = wi + ν • (dfs * (wi * wi)) + ν • (dfs * ui * wi) := by
              simp only [q, hvi_eq, add_mul, one_mul, mul_add, smul_mul_assoc, smul_add, mul_assoc]
              abel
        _ = wi + ν • (dfs * ui * wi) - (ν * b) • dfs := by
              rw [hwi_sq]
              simp only [mul_neg, mul_smul_comm, mul_one, smul_neg, smul_smul]
              abel
    rw [h1, sub_eq_add_neg, h2, h3]
    have hfac : dfs - (ν * a) • dfs = -((ν * b) • dfs) := by
      calc
        dfs - (ν * a) • dfs = (1 - ν * a) • dfs := by rw [sub_smul, one_smul]
        _ = -((ν * b) • dfs) := by rw [hscalar, neg_smul]
    calc
      wi + dfs + (ν • (dfs * ui * wi) - (ν * a) • dfs)
        = wi + ν • (dfs * ui * wi) + (dfs - (ν * a) • dfs) := by abel
      _ = wi + ν • (dfs * ui * wi) - (ν * b) • dfs := by rw [hfac, ← sub_eq_add_neg]
  have hq0 : q ≠ 0 := by
    intro hq
    have hvjq : vj * q = fhi - fj := by
      calc
        vj * q = vj + (fhi - fhj) := by
              simp only [q, mul_add, mul_one, mul_smul_comm, mul_assoc, hdh]
        _ = fhi - fj := by simp only [vj]; abel
    have hfhi_eq : fhi = fj := sub_eq_zero.mp (by rw [← hvjq, hq, mul_zero])
    have hvi_neg : vi = -df := by simp only [vi, df, hfhi_eq]; abel
    have hdfs_df : dfs * df = μij⁻¹ • (1 : ℍ) := by
      rw [hdual, smul_mul_assoc, inv_mul_cancel₀ hdf0]
    have hq_val : q = ((1 - ν / μij : ℝ) : ℍ) := by
      rw [coe_eq_smul_one]
      simp only [q, hvi_neg, mul_neg, hdfs_df, smul_neg, smul_smul, div_eq_mul_inv,
        ← sub_eq_add_neg, sub_smul, one_smul]
    have hrat : 1 - ν / μij = 0 := Quaternion.coe_inj.mp (by simpa [hq_val] using hq)
    exact hνμ ((div_eq_one_iff_eq hμ).mp (by linarith))
  have hns := congrArg Quaternion.normSq hconj
  rw [map_mul, map_mul, mul_comm q.normSq] at hns
  exact (mul_right_cancel₀ (quat_normSq_ne_zero hq0) hns).trans hdist

private theorem cmc_dist_sq_edge_iff {fi fj fsi fsj fhi fhj : ℍ} {μij H ν : ℝ}
    (hfi : fi ∈ imagSpace) (hfj : fj ∈ imagSpace)
    (hfsi : fsi ∈ imagSpace) (hfsj : fsj ∈ imagSpace)
    (hfhi : fhi ∈ imagSpace) (hfhj : fhj ∈ imagSpace)
    (hne : fi ≠ fj) (hfs_ne : fsi ≠ fsj) (hfh_ne : fhi ≠ fhj)
    (hμ : μij ≠ 0) (hH : H ≠ 0) (hν : ν ≠ 0) (hνμ : ν ≠ μij)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹) (hnj : (fsj - fj).normSq = (H ^ 2)⁻¹)
    (hfsi_ne : fi ≠ fsi) (hfsj_ne : fj ≠ fsj)
    (hcr_s : quatCrossRatio fi fj fsj fsi = ((H ^ 2 / μij : ℝ) : ℍ))
    (hhi : fi ≠ fhi) (hhj : fj ≠ fhj)
    (hcr_h : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ)) :
    (fhi - fsi).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) ↔
      (fhj - fsj).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) := by
  have hdual_b : fsj - fsi = (μij⁻¹ : ℝ) • (fj - fi)⁻¹ := by
    rw [← neg_sub fsi fsj, ← neg_sub fi fj, hdual, inv_neg, smul_neg]
  have hr_s0 : ((H ^ 2 / μij : ℝ) : ℍ) ≠ 0 :=
    mt Quaternion.coe_inj.mp (div_ne_zero (pow_ne_zero 2 hH) hμ)
  have hr_h0 : ((ν / μij : ℝ) : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp (div_ne_zero hν hμ)
  refine ⟨cmc_dist_sq_propagate_edge hfi hfsi hfhi hne hμ hH hν hνμ hdual hni hnj hcr_s
      hhi.symm hhj.symm hcr_h,
    cmc_dist_sq_propagate_edge hfj hfsj hfhj hne.symm hμ hH hν hνμ hdual_b hnj hni
      (quatCrossRatio_reverse_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr_s0
        hne hfsj_ne hfs_ne.symm hfsi_ne.symm hcr_s)
      hhj.symm hhi.symm
      (quatCrossRatio_reverse_of_central (fun z ↦ Quaternion.coe_commutes _ z) hr_h0
        hne hhj hfh_ne.symm hhi.symm hcr_h)⟩

/-- Global constancy of `|fhat v - fstar v|^2 = H^{-2} (1 - H^2 / ν)` on `ℤ × ℤ` once it holds
at a single vertex `v₀`. -/
theorem cmc_dist_sq_const_of_exists {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H ν : ℝ}
    (hcmc : IsParallelCMCWith f fstar μh μv H)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hfhat : ∀ v, fhat v ∈ imagSpace)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    (hex : ∃ v₀ : ℤ × ℤ, (fhat v₀ - fstar v₀).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) :
    ∀ v : ℤ × ℤ, (fhat v - fstar v).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) := by
  have hiso := hcmc.1.isDiscreteIsothermic
  have hcd := hcmc.1.isChristoffelDual
  have hfs_iso := isChristoffelDual_isDiscreteIsothermic hiso hcd
  have hstep_h : ∀ m n,
      (fhat (m, n) - fstar (m, n)).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) ↔
      (fhat (m + 1, n) - fstar (m + 1, n)).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) := fun m n ↦
    cmc_dist_sq_edge_iff (hcmc.1.mem_imagSpace _) (hcmc.1.mem_imagSpace _)
      (hcmc.1.star_mem_imagSpace _) (hcmc.1.star_mem_imagSpace _) (hfhat _) (hfhat _)
      (hiso.horiz_ne m n) (hfs_iso.horiz_ne m n) (hd.hat_horiz_ne m n)
      (hiso.muH_ne_zero m) hcmc.1.meanCurv_ne_zero hν (hνh m)
      (by rw [hcd.horiz_sub m n, dualFormH_def])
      (hcmc.1.dist_sq_eq _) (hcmc.1.dist_sq_eq _)
      (hcmc.1.ne_star (m, n)) (hcmc.1.ne_star (m + 1, n)) (hcmc.2.horiz_crossRatio m n)
      (hd.ne_self m n) (hd.ne_self (m + 1) n) (hd.horiz_crossRatio m n)
  have hstep_v : ∀ m n,
      (fhat (m, n) - fstar (m, n)).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) ↔
      (fhat (m, n + 1) - fstar (m, n + 1)).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) := fun m n ↦
    cmc_dist_sq_edge_iff (hcmc.1.mem_imagSpace _) (hcmc.1.mem_imagSpace _)
      (hcmc.1.star_mem_imagSpace _) (hcmc.1.star_mem_imagSpace _) (hfhat _) (hfhat _)
      (hiso.vert_ne m n) (hfs_iso.vert_ne m n) (hd.hat_vert_ne m n)
      (hiso.muV_ne_zero n) hcmc.1.meanCurv_ne_zero hν (hνv n)
      (by rw [hcd.vert_sub m n, dualFormV_def])
      (hcmc.1.dist_sq_eq _) (hcmc.1.dist_sq_eq _)
      (hcmc.1.ne_star (m, n)) (hcmc.1.ne_star (m, n + 1)) (hcmc.2.vert_crossRatio m n)
      (hd.ne_self m n) (hd.ne_self m (n + 1)) (hd.vert_crossRatio m n)
  rcases hex with ⟨⟨m₀, n₀⟩, h0⟩
  have h00 : (fhat (0, 0) - fstar (0, 0)).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) :=
    (int_prop_iff_of_step (fun i ↦ hstep_h i 0) m₀).mp
      ((int_prop_iff_of_step (fun j ↦ hstep_v m₀ j) n₀).mp h0)
  rintro ⟨m, n⟩
  exact (int_prop_iff_of_step (fun j ↦ hstep_v m j) n).mpr
    ((int_prop_iff_of_step (fun i ↦ hstep_h i 0) m).mpr h00)

end DistancePropagation

/-! ### 5. Bianchi parallel surface and repaired  -/

section BianchiParallelCMC

/-- Explicit Bianchi parallel transform `\hat{f}^* = f^* + \nu^{-1} (\hat{f} - f)^{-1}`
associated to a Darboux transform `fhat` of a discrete surface `f` with Christoffel dual `fstar`
and spectral parameter `ν`. -/
noncomputable def bianchiParallel (f fstar fhat : ℤ × ℤ → ℍ) (ν : ℝ) (v : ℤ × ℤ) : ℍ :=
  fstar v + (ν⁻¹ : ℝ) • (fhat v - f v)⁻¹

/-- Unfolding identity for `bianchiParallel`. -/
theorem bianchiParallel_def (f fstar fhat : ℤ × ℤ → ℍ) (ν : ℝ) (v : ℤ × ℤ) :
    bianchiParallel f fstar fhat ν v = fstar v + (ν⁻¹ : ℝ) • (fhat v - f v)⁻¹ := by
  rfl

/-- `bianchiParallel` takes values in `\mathrm{Im}\,\mathbb{H}` whenever `f`, `fstar`, and `fhat`
do. -/
theorem bianchiParallel_mem_imagSpace {f fstar fhat : ℤ × ℤ → ℍ} {ν : ℝ} {v : ℤ × ℤ}
    (hf : f v ∈ imagSpace) (hfs : fstar v ∈ imagSpace) (hfh : fhat v ∈ imagSpace) :
    bianchiParallel f fstar fhat ν v ∈ imagSpace := by
  rw [bianchiParallel_def]
  exact pure_add_mem hfs (pure_smul_mem (pure_inv_mem (pure_sub_mem hfh hf)))

/-- Exact pointwise factorization of `|\hat{f}^*_v - \hat{f}_v|^2 - H^{-2}` for the Bianchi
parallel surface. -/
theorem bianchiParallel_dist_sq_sub {fi fsi fhi : ℍ} {H ν : ℝ}
    (hfi : fi ∈ imagSpace) (hfhi : fhi ∈ imagSpace)
    (hH : H ≠ 0) (hν : ν ≠ 0) (hhi : fhi ≠ fi)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹) :
    ((fsi + (ν⁻¹ : ℝ) • (fhi - fi)⁻¹) - fhi).normSq - (H ^ 2)⁻¹ =
      (1 + (ν * (fhi - fi).normSq)⁻¹) *
        ((fhi - fsi).normSq - (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) := by
  set u : ℍ := fsi - fi
  set v : ℍ := fhi - fi
  set w : ℍ := fhi - fsi
  set t : ℝ := -(ν * v.normSq)⁻¹
  have hv_pure : v ∈ imagSpace := pure_sub_mem hfhi hfi
  have hv_ns : v.normSq ≠ 0 := quat_normSq_ne_zero (sub_ne_zero.mpr hhi)
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have hdiff : (fsi + (ν⁻¹ : ℝ) • v⁻¹) - fhi = t • v - w := by
    rw [inv_eq_neg_div_normSq_of_pure hv_pure, smul_neg, smul_smul, ← mul_inv, ← neg_smul]
    simp only [t, w]
    abel
  have hdot : 2 * (v * star w).re = v.normSq + w.normSq - (H ^ 2)⁻¹ := by
    have hu_eq : v - w = u := by simp only [v, w, u]; abel
    have hns := quat_normSq_sub v w
    rw [hu_eq, hni] at hns
    linarith
  have hsmul_re : ((t • v) * star w).re = t * (v * star w).re := by
    rw [smul_mul_assoc, QuaternionAlgebra.re_smul, smul_eq_mul]
  rw [hdiff, quat_normSq_sub, quat_normSq_smul, hsmul_re,
    show 2 * (t * (v * star w).re) = t * (2 * (v * star w).re) by ring, hdot]
  simp only [t]
  field_simp [hν, hv_ns, hH2]
  ring

/-- Sharp pointwise equivalence for the Bianchi parallel surface to lie at distance `|H|^{-1}`
from `fhat`. -/
theorem bianchiParallel_dist_sq_eq_iff {fi fsi fhi : ℍ} {H ν : ℝ}
    (hfi : fi ∈ imagSpace) (hfhi : fhi ∈ imagSpace)
    (hH : H ≠ 0) (hν : ν ≠ 0) (hhi : fhi ≠ fi)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹) :
    ((fsi + (ν⁻¹ : ℝ) • (fhi - fi)⁻¹) - fhi).normSq = (H ^ 2)⁻¹ ↔
      (fhi - fsi).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) ∨ (fhi - fi).normSq = -ν⁻¹ := by
  rw [← sub_eq_zero, bianchiParallel_dist_sq_sub hfi hfhi hH hν hhi hni, mul_eq_zero, or_comm,
    sub_eq_zero]
  refine or_congr Iff.rfl ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hinv : (ν * (fhi - fi).normSq)⁻¹ = -1 := by linarith
    have hmul : ν * (fhi - fi).normSq = -1 := by simpa using congrArg (·⁻¹) hinv
    field_simp [hν]
    linarith
  · rw [h2, mul_neg, mul_inv_cancel₀ hν, inv_neg, inv_one, add_neg_cancel]

/-- The Bianchi parallel point satisfies the Bianchi cross-ratio
`quatCrossRatio (f v) (fstar v) (bianchiParallel f fstar fhat ν v) (fhat v) = ν / H^2` whenever
`|fhat v - fstar v|^2 = H^{-2} (1 - H^2 / ν)`. -/
theorem bianchiParallel_crossRatio {f fstar fhat : ℤ × ℤ → ℍ} {H ν : ℝ} {v : ℤ × ℤ}
    (hf : f v ∈ imagSpace) (hfs : fstar v ∈ imagSpace) (hfh : fhat v ∈ imagSpace)
    (hH : H ≠ 0) (hν : ν ≠ 0) (hhi : fhat v ≠ f v)
    (hni : (fstar v - f v).normSq = (H ^ 2)⁻¹)
    (hdist : (fhat v - fstar v).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) :
    quatCrossRatio (f v) (fstar v) (bianchiParallel f fstar fhat ν v) (fhat v) =
      ((ν / H ^ 2 : ℝ) : ℍ) := by
  set u : ℍ := fstar v - f v
  set vp : ℍ := fhat v - f v
  set w : ℍ := fhat v - fstar v
  set z : ℍ := (ν⁻¹ : ℝ) • vp⁻¹
  set a : ℝ := (H ^ 2)⁻¹
  set b : ℝ := (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have hvp0 : vp ≠ 0 := sub_ne_zero.mpr hhi
  have hz0 : z ≠ 0 := smul_ne_zero (inv_ne_zero hν) (inv_ne_zero hvp0)
  have hu_sq : u * u = -(a • (1 : ℍ)) := by rw [pure_mul_self (pure_sub_mem hfs hf), hni]
  have hw_sq : w * w = -(b • (1 : ℍ)) := by rw [pure_mul_self (pure_sub_mem hfh hfs), hdist]
  have hz_inv : z⁻¹ = ν • vp := by rw [quat_smul_inv, inv_inv, inv_inv]
  have hvp_eq : vp = w + u := by simp only [vp, w, u]; abel
  have hcr : quatCrossRatio (f v) (fstar v) (bianchiParallel f fstar fhat ν v) (fhat v) =
      u * z⁻¹ * (z - w) * vp⁻¹ := by
    rw [quatCrossRatio_def, bianchiParallel_def]
    have h1 : f v - fstar v = -u := by simp [u]
    have h2 : fstar v - (fstar v + (ν⁻¹ : ℝ) • (fhat v - f v)⁻¹) = -z := by
      simp only [z, vp]; abel
    have h3 : (fstar v + (ν⁻¹ : ℝ) • (fhat v - f v)⁻¹) - fhat v = z - w := by
      simp only [z, vp, w]; abel
    rw [h1, h2, h3, inv_neg]
    simp only [mul_neg, neg_mul, neg_neg]
    rfl
  have hc1 : 1 + ν * b = ν / H ^ 2 := by simp only [b]; field_simp [hH2, hν]; ring
  have hc2 : ν * a = ν / H ^ 2 := by simp only [a, div_eq_mul_inv]
  have hnum : u - ν • (u * vp * w) = (ν / H ^ 2 : ℝ) • vp := by
    have hprod : u * vp * w = -(b • u) - a • w := by
      calc
        u * vp * w = u * (w * w) + (u * u) * w := by
              rw [hvp_eq, mul_add, add_mul]; simp only [mul_assoc]
        _ = -(b • u) - a • w := by
              rw [hw_sq, hu_sq]
              simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
              abel
    calc
      u - ν • (u * vp * w)
        = (1 + ν * b) • u + (ν * a) • w := by
            rw [hprod, smul_sub, smul_neg, smul_smul, smul_smul, add_smul, one_smul]
            abel
      _ = (ν / H ^ 2 : ℝ) • vp := by rw [hc1, hc2, hvp_eq, smul_add]; abel
  rw [hcr, mul_sub, sub_mul, mul_assoc u z⁻¹ z, inv_mul_cancel₀ hz0, mul_one, hz_inv]
  have hfac : u * vp⁻¹ - u * (ν • vp) * w * vp⁻¹ = (u - ν • (u * vp * w)) * vp⁻¹ := by
    simp only [sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [hfac, hnum, smul_mul_assoc, mul_inv_cancel₀ hvp0, coe_eq_smul_one]

/-- When `ν ≠ H^2`, `bianchiParallel f fstar fhat ν v` is the unique point `c ≠ fstar v`
satisfying the Bianchi cross-ratio `quatCrossRatio (f v) (fstar v) c (fhat v) = ν / H^2`. -/
theorem bianchiParallel_unique {f fstar fhat : ℤ × ℤ → ℍ} {H ν : ℝ} {v : ℤ × ℤ} {c : ℍ}
    (hf : f v ∈ imagSpace) (hfs : fstar v ∈ imagSpace) (hfh : fhat v ∈ imagSpace)
    (hH : H ≠ 0) (hν : ν ≠ 0) (hνH : ν ≠ H ^ 2) (hhi : fhat v ≠ f v) (hc : fstar v ≠ c)
    (hni : (fstar v - f v).normSq = (H ^ 2)⁻¹)
    (hdist : (fhat v - fstar v).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν))
    (hcr : quatCrossRatio (f v) (fstar v) c (fhat v) = ((ν / H ^ 2 : ℝ) : ℍ)) :
    c = bianchiParallel f fstar fhat ν v := by
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have hr1 : ((ν / H ^ 2 : ℝ) : ℍ) ≠ 1 := by
    intro h1
    exact hνH ((div_eq_one_iff_eq hH2).mp (Quaternion.coe_inj.mp (by simpa using h1)))
  have hab : f v ≠ fstar v :=
    (sub_ne_zero.mp (quat_ne_zero_of_normSq_ne_zero (by rw [hni]; exact inv_ne_zero hH2))).symm
  have hbc2 : fstar v ≠ bianchiParallel f fstar fhat ν v := by
    intro heq
    have h0 : (ν⁻¹ : ℝ) • (fhat v - f v)⁻¹ = 0 := by
      have := congrArg (· - fstar v) heq.symm
      simpa [bianchiParallel_def] using this
    exact smul_ne_zero (inv_ne_zero hν) (inv_ne_zero (sub_ne_zero.mpr hhi)) h0
  exact quatCrossRatio_unique_third hr1 hab hhi hc hbc2 hcr
    (bianchiParallel_crossRatio hf hfs hfh hH hν hhi hni hdist)

private theorem darboux_edge_diff_star {fi fj fsi fsj fhi fhj : ℍ} {μij ν : ℝ}
    (hfi : fi ∈ imagSpace) (hfj : fj ∈ imagSpace)
    (hfhi : fhi ∈ imagSpace) (hfhj : fhj ∈ imagSpace)
    (hne : fi ≠ fj) (hhi : fhi ≠ fi) (hhj : fhj ≠ fj)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hcr : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ)) :
    fhi - fhj = ν • ((fhi - fi) * (fsi - fsj) * (fhj - fj)) := by
  have h1 := darboux_edge_diff_eq hne hhi hhj hdual hcr
  have hdfs_pure : fsi - fsj ∈ imagSpace := by
    rw [hdual]
    exact pure_smul_mem (pure_inv_mem (pure_sub_mem hfi hfj))
  have hstar := congrArg star h1
  rw [pure_star (pure_sub_mem hfhi hfhj), quat_star_smul, star_mul, star_mul,
    pure_star (pure_sub_mem hfhi hfi), pure_star hdfs_pure, pure_star (pure_sub_mem hfhj hfj)]
    at hstar
  simpa only [neg_mul, mul_neg, neg_neg, smul_neg, neg_inj, mul_assoc] using hstar

private theorem bianchiParallel_edge_dual {fi fj fsi fsj fhi fhj : ℍ} {μij ν : ℝ}
    (hfi : fi ∈ imagSpace) (hfj : fj ∈ imagSpace)
    (hfhi : fhi ∈ imagSpace) (hfhj : fhj ∈ imagSpace)
    (hne : fi ≠ fj) (hν : ν ≠ 0) (hhi : fhi ≠ fi) (hhj : fhj ≠ fj)
    (hhne : fhi ≠ fhj)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hcr : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ)) :
    (fsi + (ν⁻¹ : ℝ) • (fhi - fi)⁻¹) - (fsj + (ν⁻¹ : ℝ) • (fhj - fj)⁻¹) =
      (μij⁻¹ : ℝ) • (fhi - fhj)⁻¹ := by
  set df : ℍ := fi - fj
  set dfs : ℍ := fsi - fsj
  set vi : ℍ := fhi - fi
  set vj : ℍ := fhj - fj
  set dfh : ℍ := fhi - fhj
  have hdf0 : df ≠ 0 := sub_ne_zero.mpr hne
  have hvi0 : vi ≠ 0 := sub_ne_zero.mpr hhi
  have hvj0 : vj ≠ 0 := sub_ne_zero.mpr hhj
  have hdfh0 : dfh ≠ 0 := sub_ne_zero.mpr hhne
  have hdh1 : dfh = ν • (vj * dfs * vi) := darboux_edge_diff_eq hne hhi hhj hdual hcr
  have hdh2 : dfh = ν • (vi * dfs * vj) :=
    darboux_edge_diff_star hfi hfj hfhi hfhj hne hhi hhj hdual hcr
  have hinv_diff : vi⁻¹ - vj⁻¹ = vj⁻¹ * df * vi⁻¹ - ν • dfs := by
    have hsub : vj - vi = df - dfh := by simp only [vj, vi, df, dfh]; abel
    calc
      vi⁻¹ - vj⁻¹ = vj⁻¹ * (vj - vi) * vi⁻¹ := by
            rw [mul_sub, sub_mul, inv_mul_cancel₀ hvj0, one_mul, mul_assoc, mul_inv_cancel₀ hvi0,
              mul_one]
      _ = vj⁻¹ * (df - ν • (vj * dfs * vi)) * vi⁻¹ := by rw [hsub, hdh1]
      _ = vj⁻¹ * df * vi⁻¹ - ν • dfs := by
            rw [mul_sub, sub_mul]
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, inv_mul_cancel_left₀ hvj0,
              mul_inv_cancel₀ hvi0, mul_one]
  have hstep : (fsi + (ν⁻¹ : ℝ) • vi⁻¹) - (fsj + (ν⁻¹ : ℝ) • vj⁻¹) =
      ν⁻¹ • (vj⁻¹ * df * vi⁻¹) := by
    calc
      (fsi + (ν⁻¹ : ℝ) • vi⁻¹) - (fsj + (ν⁻¹ : ℝ) • vj⁻¹)
        = dfs + ν⁻¹ • (vi⁻¹ - vj⁻¹) := by rw [smul_sub]; simp only [dfs]; abel
      _ = dfs + (ν⁻¹ • (vj⁻¹ * df * vi⁻¹) - (ν⁻¹ * ν) • dfs) := by
            rw [hinv_diff, smul_sub, smul_smul]
      _ = ν⁻¹ • (vj⁻¹ * df * vi⁻¹) := by rw [inv_mul_cancel₀ hν, one_smul]; abel
  have hprod : ((fsi + (ν⁻¹ : ℝ) • vi⁻¹) - (fsj + (ν⁻¹ : ℝ) • vj⁻¹)) * dfh = μij⁻¹ • (1 : ℍ) := by
    have hmul_df : df * dfs = μij⁻¹ • (1 : ℍ) := by
      rw [hdual, mul_smul_comm, mul_inv_cancel₀ hdf0]
    rw [hstep, hdh2]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, inv_mul_cancel_left₀ hvi0]
    rw [mul_inv_cancel₀ hν, one_smul, ← mul_assoc df dfs vj, hmul_df]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_mul_cancel₀ hvj0]
  have hm := congrArg (· * dfh⁻¹) hprod
  rwa [mul_assoc, mul_inv_cancel₀ hdfh0, mul_one, smul_mul_assoc, one_mul] at hm

/-- For any pure-imaginary Darboux transform `fhat` (with `ν ≠ 0`) of a pure-imaginary surface `f`
with Christoffel dual `fstar`, `bianchiParallel f fstar fhat ν` is unconditionally a Christoffel
dual of `fhat`. -/
theorem bianchiParallel_isChristoffelDual {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {ν : ℝ}
    (hf_im : ∀ v, f v ∈ imagSpace) (hfh_im : ∀ v, fhat v ∈ imagSpace)
    (hf : IsDiscreteIsothermic f μh μv) (hcd : IsChristoffelDual f fstar μh μv)
    (hd : IsDarbouxTransform f fhat μh μv ν) (hν : ν ≠ 0) :
    IsChristoffelDual fhat (bianchiParallel f fstar fhat ν) μh μv := by
  refine (isChristoffelDual_iff _ _ _ _).2 fun m n ↦ ⟨?_, ?_⟩
  · rw [dualFormH_def, bianchiParallel_def, bianchiParallel_def]
    exact bianchiParallel_edge_dual (hf_im _) (hf_im _) (hfh_im _) (hfh_im _)
      (hf.horiz_ne m n) hν (hd.ne_self m n).symm (hd.ne_self (m + 1) n).symm
      (hd.hat_horiz_ne m n) (by rw [hcd.horiz_sub, dualFormH_def]) (hd.horiz_crossRatio m n)
  · rw [dualFormV_def, bianchiParallel_def, bianchiParallel_def]
    exact bianchiParallel_edge_dual (hf_im _) (hf_im _) (hfh_im _) (hfh_im _)
      (hf.vert_ne m n) hν (hd.ne_self m n).symm (hd.ne_self m (n + 1)).symm
      (hd.hat_vert_ne m n) (by rw [hcd.vert_sub, dualFormV_def]) (hd.vert_crossRatio m n)

/-- Unconditional sharp characterization of when `bianchiParallel f fstar fhat ν` makes `fhat` a
discrete cmc-`H` surface (`IsDiscreteCMCWith`). -/
theorem isDiscreteCMCWith_bianchiParallel_iff {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ}
    {H ν : ℝ}
    (hcmc : IsDiscreteCMCWith f fstar μh μv H)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hfhat : ∀ v, fhat v ∈ imagSpace) (hν : ν ≠ 0) :
    IsDiscreteCMCWith fhat (bianchiParallel f fstar fhat ν) μh μv H ↔
      ∀ v : ℤ × ℤ,
        (fhat v - fstar v).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) ∨
        (fhat v - f v).normSq = -ν⁻¹ := by
  have hiso := isDarbouxTransform_isDiscreteIsothermic hcmc.isDiscreteIsothermic hd hν
  have hcd := bianchiParallel_isChristoffelDual hcmc.mem_imagSpace hfhat
    hcmc.isDiscreteIsothermic hcmc.isChristoffelDual hd hν
  have hfs_im : ∀ v, bianchiParallel f fstar fhat ν v ∈ imagSpace := fun v ↦
    bianchiParallel_mem_imagSpace (hcmc.mem_imagSpace v) (hcmc.star_mem_imagSpace v) (hfhat v)
  rw [isDiscreteCMCWith_iff]
  constructor
  · rintro ⟨_, _, _, _, _, hdist⟩ v
    exact (bianchiParallel_dist_sq_eq_iff (hcmc.mem_imagSpace v) (hfhat v)
      hcmc.meanCurv_ne_zero hν (hd.ne_self v.1 v.2).symm (hcmc.dist_sq_eq v)).mp (hdist v)
  · intro hall
    refine ⟨hcmc.meanCurv_ne_zero, hfhat, hfs_im, hiso, hcd, fun v ↦ ?_⟩
    exact (bianchiParallel_dist_sq_eq_iff (hcmc.mem_imagSpace v) (hfhat v)
      hcmc.meanCurv_ne_zero hν (hd.ne_self v.1 v.2).symm (hcmc.dist_sq_eq v)).mpr (hall v)

private theorem bianchiParallel_edge_orthog {fi fj fsi fsj fhi fhj : ℍ} {μij H ν : ℝ}
    (hfi : fi ∈ imagSpace) (hfsi : fsi ∈ imagSpace) (hfsj : fsj ∈ imagSpace)
    (hfhi : fhi ∈ imagSpace) (hfhj : fhj ∈ imagSpace)
    (hne : fi ≠ fj) (hH : H ≠ 0) (hν : ν ≠ 0)
    (hdual : fsi - fsj = (μij⁻¹ : ℝ) • (fi - fj)⁻¹)
    (hni : (fsi - fi).normSq = (H ^ 2)⁻¹) (hnj : (fsj - fj).normSq = (H ^ 2)⁻¹)
    (hcr_s : quatCrossRatio fi fj fsj fsi = ((H ^ 2 / μij : ℝ) : ℍ))
    (hhi : fhi ≠ fi) (hhj : fhj ≠ fj)
    (hcr_h : quatCrossRatio fi fj fhj fhi = ((ν / μij : ℝ) : ℍ))
    (hdist_i : (fhi - fsi).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν))
    (hdist_j : (fhj - fsj).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) :
    (((fsi + (ν⁻¹ : ℝ) • (fhi - fi)⁻¹) - fhi +
      ((fsj + (ν⁻¹ : ℝ) • (fhj - fj)⁻¹) - fhj)) * (fhi - fhj)).re = 0 := by
  set dfs : ℍ := fsi - fsj
  set ui : ℍ := fsi - fi
  set uj : ℍ := fsj - fj
  set vi : ℍ := fhi - fi
  set vj : ℍ := fhj - fj
  set wi : ℍ := fhi - fsi
  set wj : ℍ := fhj - fsj
  set dfh : ℍ := fhi - fhj
  set wh_i : ℍ := (fsi + (ν⁻¹ : ℝ) • vi⁻¹) - fhi
  set wh_j : ℍ := (fsj + (ν⁻¹ : ℝ) • vj⁻¹) - fhj
  set a : ℝ := (H ^ 2)⁻¹
  set b : ℝ := (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)
  have hH2 : H ^ 2 ≠ 0 := pow_ne_zero 2 hH
  have hvi0 : vi ≠ 0 := sub_ne_zero.mpr hhi
  have hvj0 : vj ≠ 0 := sub_ne_zero.mpr hhj
  have hanti : uj * dfs = -(dfs * ui) :=
    cmc_edge_dual_anticomm hfi hfsi hne hH hdual hni hnj hcr_s
  have hdh : dfh = ν • (vj * dfs * vi) := darboux_edge_diff_eq hne hhi hhj hdual hcr_h
  have hvi_eq : vi = wi + ui := by simp only [vi, wi, ui]; abel
  have hvj_eq : vj = wj + uj := by simp only [vj, wj, uj]; abel
  have hwh_i_eq : wh_i = ν⁻¹ • vi⁻¹ - wi := by simp only [wh_i, wi]; abel
  have hwh_j_eq : wh_j = ν⁻¹ • vj⁻¹ - wj := by simp only [wh_j, wj]; abel
  have hui_sq : ui * ui = -(a • (1 : ℍ)) := by rw [pure_mul_self (pure_sub_mem hfsi hfi), hni]
  have hwi_sq : wi * wi = -(b • (1 : ℍ)) := by rw [pure_mul_self (pure_sub_mem hfhi hfsi), hdist_i]
  have hwj_sq : wj * wj = -(b • (1 : ℍ)) := by rw [pure_mul_self (pure_sub_mem hfhj hfsj), hdist_j]
  have hab : ν * a - ν * b = 1 := by simp only [a, b]; field_simp [hH2, hν]; ring
  have h1 : wh_j * dfh = dfs * vi - ν • (wj * vj * dfs * vi) := by
    rw [hwh_j_eq, sub_mul, hdh]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, inv_mul_cancel_left₀ hvj0,
      mul_inv_cancel₀ hν, one_smul]
  have h2 : dfh * wh_i = vj * dfs - ν • (vj * dfs * vi * wi) := by
    rw [hwh_i_eq, mul_sub, hdh]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hvi0, mul_one,
      inv_mul_cancel₀ hν, one_smul]
  have hsum1 : dfs * vi + vj * dfs = dfs * wi + wj * dfs := by
    rw [hvi_eq, hvj_eq, mul_add, add_mul, hanti]; abel
  have hprod1 : ν • (wj * vj * dfs * vi) =
      -((ν * b) • (dfs * wi)) - (ν * b) • (dfs * ui) -
      ν • (wj * dfs * ui * wi) + (ν * a) • (wj * dfs) := by
    have hwjvj : wj * vj = -(b • (1 : ℍ)) + wj * uj := by rw [hvj_eq, mul_add, hwj_sq]
    calc
      ν • (wj * vj * dfs * vi)
        = ν • ((-(b • (1 : ℍ)) + wj * uj) * dfs * (wi + ui)) := by rw [hwjvj, hvi_eq]
      _ = -((ν * b) • (dfs * wi)) - (ν * b) • (dfs * ui) +
            ν • (wj * (uj * dfs) * wi) + ν • (wj * (uj * dfs) * ui) := by
            simp only [add_mul, mul_add, neg_mul, smul_mul_assoc, one_mul, smul_add, smul_neg,
              smul_smul, mul_assoc]
            abel
      _ = -((ν * b) • (dfs * wi)) - (ν * b) • (dfs * ui) -
            ν • (wj * dfs * ui * wi) + (ν * a) • (wj * dfs) := by
            rw [hanti]
            simp only [mul_neg, neg_mul, smul_neg, mul_assoc, hui_sq, mul_smul_comm, mul_one,
              smul_smul, neg_neg]
            abel
  have hprod2 : ν • (vj * dfs * vi * wi) =
      -((ν * b) • (wj * dfs)) + ν • (wj * dfs * ui * wi) +
      (ν * b) • (dfs * ui) + (ν * a) • (dfs * wi) := by
    have hviwi : vi * wi = -(b • (1 : ℍ)) + ui * wi := by rw [hvi_eq, add_mul, hwi_sq]
    calc
      ν • (vj * dfs * vi * wi)
        = ν • ((wj + uj) * dfs * (-(b • (1 : ℍ)) + ui * wi)) := by
            rw [hvj_eq, ← hviwi]; simp only [mul_assoc]
      _ = -((ν * b) • (wj * dfs)) + ν • (wj * dfs * ui * wi) -
            (ν * b) • (uj * dfs) + ν • (uj * dfs * ui * wi) := by
            simp only [add_mul, mul_add, mul_neg, mul_smul_comm, mul_one, smul_add, smul_neg,
              smul_smul, mul_assoc]
            abel
      _ = -((ν * b) • (wj * dfs)) + ν • (wj * dfs * ui * wi) +
            (ν * b) • (dfs * ui) + (ν * a) • (dfs * wi) := by
            rw [hanti]
            simp only [neg_mul, mul_neg, smul_neg, neg_neg, mul_assoc, hui_sq, mul_smul_comm,
              smul_mul_assoc, one_mul, smul_smul]
            abel
  have hzero : wh_j * dfh + dfh * wh_i = 0 := by
    have hprod_sum : ν • (wj * vj * dfs * vi) + ν • (vj * dfs * vi * wi) =
        dfs * wi + wj * dfs := by
      rw [hprod1, hprod2]
      calc
        -((ν * b) • (dfs * wi)) - (ν * b) • (dfs * ui) - ν • (wj * dfs * ui * wi) +
            (ν * a) • (wj * dfs) +
          (-((ν * b) • (wj * dfs)) + ν • (wj * dfs * ui * wi) +
            (ν * b) • (dfs * ui) + (ν * a) • (dfs * wi))
          = ((ν * a) • (dfs * wi) - (ν * b) • (dfs * wi)) +
              ((ν * a) • (wj * dfs) - (ν * b) • (wj * dfs)) := by abel
        _ = (ν * a - ν * b) • (dfs * wi) + (ν * a - ν * b) • (wj * dfs) := by
              rw [sub_smul, sub_smul]
        _ = dfs * wi + wj * dfs := by rw [hab, one_smul, one_smul]
    calc
      wh_j * dfh + dfh * wh_i
        = (dfs * vi + vj * dfs) - (ν • (wj * vj * dfs * vi) + ν • (vj * dfs * vi * wi)) := by
            rw [h1, h2]; abel
      _ = (dfs * wi + wj * dfs) - (dfs * wi + wj * dfs) := by rw [hsum1, hprod_sum]
      _ = 0 := sub_self _
  have hre : (wh_j * dfh + dfh * wh_i).re = 0 := by rw [hzero]; rfl
  have hre_comm : (dfh * wh_i).re = (wh_i * dfh).re := by simp; ring
  rw [add_mul, QuaternionAlgebra.re_add, ← hre_comm, add_comm]
  simpa [QuaternionAlgebra.re_add] using hre

/-- Explicit Bianchi construction for repaired : given a parallel cmc-`H`
surface `(f, fstar)` and a pure-imaginary Darboux transform `fhat` with spectral parameter `ν ≠ 0`
avoiding all edge labels, if `|fhat v₀ - fstar v₀|^2 = H^{-2} (1 - H^2 / ν)` at some vertex `v₀`,
then `bianchiParallel f fstar fhat ν` is a simultaneous Christoffel–Darboux parallel cmc-`H`
surface of `fhat`. -/
theorem cmc_darboux_isParallelCMC {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H ν : ℝ}
    (hcmc : IsParallelCMCWith f fstar μh μv H)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hfhat : ∀ v, fhat v ∈ imagSpace)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    (hex : ∃ v₀ : ℤ × ℤ, (fhat v₀ - fstar v₀).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) :
    IsParallelCMCWith fhat (bianchiParallel f fstar fhat ν) μh μv H := by
  have hall := cmc_dist_sq_const_of_exists hcmc hd hfhat hν hνh hνv hex
  have hdisc : IsDiscreteCMCWith fhat (bianchiParallel f fstar fhat ν) μh μv H :=
    (isDiscreteCMCWith_bianchiParallel_iff hcmc.isDiscreteCMCWith hd hfhat hν).mpr
      (fun v ↦ Or.inl (hall v))
  refine (isParallelCMCWith_iff_orthog hdisc).mpr ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
  · rw [bianchiParallel_def, bianchiParallel_def]
    exact bianchiParallel_edge_orthog (hcmc.1.mem_imagSpace _) (hcmc.1.star_mem_imagSpace _)
      (hcmc.1.star_mem_imagSpace _) (hfhat _) (hfhat _)
      (hcmc.1.isDiscreteIsothermic.horiz_ne m n) hcmc.1.meanCurv_ne_zero hν
      (by rw [hcmc.1.isChristoffelDual.horiz_sub, dualFormH_def])
      (hcmc.1.dist_sq_eq _) (hcmc.1.dist_sq_eq _) (hcmc.2.horiz_crossRatio m n)
      (hd.ne_self m n).symm (hd.ne_self (m + 1) n).symm (hd.horiz_crossRatio m n)
      (hall _) (hall _)
  · rw [bianchiParallel_def, bianchiParallel_def]
    exact bianchiParallel_edge_orthog (hcmc.1.mem_imagSpace _) (hcmc.1.star_mem_imagSpace _)
      (hcmc.1.star_mem_imagSpace _) (hfhat _) (hfhat _)
      (hcmc.1.isDiscreteIsothermic.vert_ne m n) hcmc.1.meanCurv_ne_zero hν
      (by rw [hcmc.1.isChristoffelDual.vert_sub, dualFormV_def])
      (hcmc.1.dist_sq_eq _) (hcmc.1.dist_sq_eq _) (hcmc.2.vert_crossRatio m n)
      (hd.ne_self m n).symm (hd.ne_self m (n + 1)).symm (hd.vert_crossRatio m n)
      (hall _) (hall _)

/-- Repaired  (parallel cmc form): if a pure-imaginary Darboux transform
`fhat` of a parallel cmc-`H` surface `(f, fstar)` with `ν ≠ 0` avoiding all edge labels satisfies
`|fhat v₀ - fstar v₀|^2 = H^{-2} (1 - H^2 / ν)` at some vertex `v₀`, then `fhat` is again a
parallel cmc-`H` surface. -/
theorem isParallelCMC_darboux_of_initial_dist {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H ν : ℝ}
    (hcmc : IsParallelCMCWith f fstar μh μv H)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hfhat : ∀ v, fhat v ∈ imagSpace)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    (hex : ∃ v₀ : ℤ × ℤ, (fhat v₀ - fstar v₀).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) :
    IsParallelCMC fhat μh μv H :=
  ⟨bianchiParallel f fstar fhat ν, cmc_darboux_isParallelCMC hcmc hd hfhat hν hνh hνv hex⟩

/-- Repaired  (discrete cmc form): under the initial-distance condition at a
single vertex `v₀`, the Darboux transform `fhat` is discrete cmc-`H`. -/
theorem isDiscreteCMC_darboux_of_initial_dist {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H ν : ℝ}
    (hcmc : IsParallelCMCWith f fstar μh μv H)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hfhat : ∀ v, fhat v ∈ imagSpace)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    (hex : ∃ v₀ : ℤ × ℤ, (fhat v₀ - fstar v₀).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν)) :
    IsDiscreteCMC fhat μh μv H :=
  (isParallelCMC_darboux_of_initial_dist hcmc hd hfhat hν hνh hνv hex).isDiscreteCMC

/-- Sharp biconditional characterization of when the Bianchi parallel surface
`bianchiParallel f fstar fhat ν` makes `fhat` a parallel cmc-`H` surface, provided `fhat` avoids
the singular sphere `|fhat v₀ - f v₀|^2 = -ν^{-1}` at some vertex `v₀`. -/
theorem isParallelCMC_bianchi_iff {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H ν : ℝ}
    (hcmc : IsParallelCMCWith f fstar μh μv H)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hfhat : ∀ v, fhat v ∈ imagSpace)
    (hν : ν ≠ 0) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n)
    (hns : ∃ v₀ : ℤ × ℤ, (fhat v₀ - f v₀).normSq ≠ -ν⁻¹) :
    IsParallelCMCWith fhat (bianchiParallel f fstar fhat ν) μh μv H ↔
      ∃ v₀ : ℤ × ℤ, (fhat v₀ - fstar v₀).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) := by
  refine ⟨fun h ↦ ?_, cmc_darboux_isParallelCMC hcmc hd hfhat hν hνh hνv⟩
  obtain ⟨v₀, hv₀⟩ := hns
  have hall :=
    (isDiscreteCMCWith_bianchiParallel_iff hcmc.isDiscreteCMCWith hd hfhat hν).mp
      h.isDiscreteCMCWith
  exact ⟨v₀, (hall v₀).resolve_right hv₀⟩

/-- For positive spectral parameter `ν > 0`, the singular locus `|fhat v - f v|^2 = -ν^{-1}` is
empty, so `bianchiParallel f fstar fhat ν` is a parallel cmc-`H` surface of `fhat` if and only if
the initial-distance condition holds at some vertex `v₀`. -/
theorem isParallelCMC_bianchi_iff_of_pos {f fstar fhat : ℤ × ℤ → ℍ} {μh μv : ℤ → ℝ} {H ν : ℝ}
    (hcmc : IsParallelCMCWith f fstar μh μv H)
    (hd : IsDarbouxTransform f fhat μh μv ν)
    (hfhat : ∀ v, fhat v ∈ imagSpace)
    (hν : 0 < ν) (hνh : ∀ m, ν ≠ μh m) (hνv : ∀ n, ν ≠ μv n) :
    IsParallelCMCWith fhat (bianchiParallel f fstar fhat ν) μh μv H ↔
      ∃ v₀ : ℤ × ℤ, (fhat v₀ - fstar v₀).normSq = (H ^ 2)⁻¹ * (1 - H ^ 2 / ν) := by
  refine isParallelCMC_bianchi_iff hcmc hd hfhat (ne_of_gt hν) hνh hνv ⟨(0, 0), ?_⟩
  have hnn : 0 ≤ (fhat (0, 0) - f (0, 0)).normSq := Quaternion.normSq_nonneg
  have hneg : -ν⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hν)
  linarith

end BianchiParallelCMC

end Papers.arxiv_2401_06570
