module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chiwere, Grady B. Wright,
   "Barycentric interpolation formulas for the sphere and the disk", arXiv:2410.05439,
   https://arxiv.org/abs/2410.05439, DOI: https://doi.org/10.1007/s10543-025-01055-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Trigonometric
public import Papers.arxiv_2410_05439.DFS
public import Papers.arxiv_2410_05439.SphereGrids

/-!
# Spherical Barycentric Interpolation Formulas and BMC Symmetry

Formalization of Sections 3.3–3.5 (`\label{eq:fplus_fminus}`, the general
colatitude remark, and `\label{eq:funs}`) of Michael Chiwere and Grady B. Wright, *Barycentric
interpolation formulas for the sphere and the disk* (`arXiv:2410.05439`,
`paper.tex`, lines 729–920).

## Main declarations

* `Papers.arxiv_2410_05439.SphereBarycentric.sphGridPlusData`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphGridMinusData`.
* `Papers.arxiv_2410_05439.SphereBarycentric.sphLatEvenEval`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphLatOddEval`.
* `Papers.arxiv_2410_05439.SphereBarycentric.sphereBarycentricPlus`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphereBarycentricMinus`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphereBarycentricEval`,
  `Papers.arxiv_2410_05439.SphereBarycentric.generalSphBarycentricEval`.
* `Papers.arxiv_2410_05439.SphereBarycentric.isBMC_sphereBarycentricEval`,
  `Papers.arxiv_2410_05439.SphereBarycentric.thm_bmc_sphere_part1`,
  `Papers.arxiv_2410_05439.SphereBarycentric.isBMCI_sphereBarycentricEval_eq`,
  `Papers.arxiv_2410_05439.SphereBarycentric.thm_bmc_sphere_eq_of_continuousMap`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphereBarycentricEval_grid_node`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphereBarycentricEval_const`.
* `Papers.arxiv_2410_05439.SphereBarycentric.sphereTestFun`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphereTestFunSphere2`,
  `Papers.arxiv_2410_05439.SphereBarycentric.sphereTestFun_eq_grid_witness`.

## Source correspondence

* `paper.tex` (`arXiv:2410.05439`):
  `\label{eq:fplus_fminus}`, and `\label{eq:funs}`.
-/

@[expose] public section

open scoped Finset Topology

namespace Papers.arxiv_2410_05439.SphereBarycentric

/-! ### 1. Half-Grid Longitude Data -/

section HalfGridData

variable {n m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Symmetric half-grid longitude data $f^+_{j,k} = \frac{1}{2}(f_{j,k} + f_{j,k+m})$. -/
noncomputable def sphGridPlusData (f : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin m) : E :=
  (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ + f j ⟨k.1 + m, by omega⟩)
theorem sphGridPlusData_def (f : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin m) :
    sphGridPlusData f j k = (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ + f j ⟨k.1 + m, by omega⟩) := rfl

/-- Antisymmetric half-grid longitude data $f^-_{j,k} = \frac{1}{2}(f_{j,k} - f_{j,k+m})$. -/
noncomputable def sphGridMinusData (f : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin m) : E :=
  (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ - f j ⟨k.1 + m, by omega⟩)
theorem sphGridMinusData_def (f : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin m) :
    sphGridMinusData f j k = (1 / 2 : ℝ) • (f j ⟨k.1, by omega⟩ - f j ⟨k.1 + m, by omega⟩) := rfl

/-- Reconstructs $f_{j,k} = f^+_{j,k} + f^-_{j,k}$. -/
theorem sphGridPlusData_add_sphGridMinusData (f : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin m) :
    sphGridPlusData f j k + sphGridMinusData f j k = f j ⟨k.1, by omega⟩ := by
  rw [sphGridPlusData_def, sphGridMinusData_def, ← smul_add, add_add_sub_cancel, ← two_smul ℝ,
    smul_smul]; norm_num

/-- Reconstructs $f_{j,k+m} = f^+_{j,k} - f^-_{j,k}$. -/
theorem sphGridPlusData_sub_sphGridMinusData (f : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin m) :
    sphGridPlusData f j k - sphGridMinusData f j k = f j ⟨k.1 + m, by omega⟩ := by
  rw [sphGridPlusData_def, sphGridMinusData_def, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ,
    smul_smul]; norm_num

/-- If row `j` of `f` is constant equal to `c`, then `sphGridPlusData f j k = c`. -/
theorem sphGridPlusData_eq_of_row_const (f : Fin n → Fin (2 * m) → E) {j : Fin n} {c : E}
    (hrow : ∀ i : Fin (2 * m), f j i = c) (k : Fin m) : sphGridPlusData f j k = c := by
  rw [sphGridPlusData_def, hrow, hrow, ← two_smul ℝ, smul_smul]; norm_num
/-- If row `j` of `f` is constant equal to `c`, then `sphGridMinusData f j k = 0`. -/
theorem sphGridMinusData_eq_zero_of_row_const (f : Fin n → Fin (2 * m) → E) {j : Fin n} {c : E}
    (hrow : ∀ i : Fin (2 * m), f j i = c) (k : Fin m) : sphGridMinusData f j k = 0 := by
  rw [sphGridMinusData_def, hrow, hrow, sub_self, smul_zero]

end HalfGridData

/-! ### 2. Latitude Barycentric Evaluators -/

section LatitudeEvaluators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Even cosine barycentric latitude evaluator $u^{\mathrm{c}}_k(\theta)$ from Table 1. -/
noncomputable def sphLatEvenEval (kind : SphericalGridKind) {n : ℕ} (uPlus : Fin n → E)
    (θ : ℝ) : E := match kind with
  | .eq => cosWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) uPlus θ
  | .seq => cosWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) uPlus θ
  | .gl => cosBarycentricEval (sphGlLatNode n) uPlus θ

theorem sphLatEvenEval_def (kind : SphericalGridKind) {n : ℕ} (uPlus : Fin n → E) (θ : ℝ) :
    sphLatEvenEval kind uPlus θ = match kind with
      | .eq => cosWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) uPlus θ
      | .seq => cosWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) uPlus θ
      | .gl => cosBarycentricEval (sphGlLatNode n) uPlus θ := rfl

@[simp] theorem sphLatEvenEval_eq {n : ℕ} (uPlus : Fin n → E) (θ : ℝ) :
    sphLatEvenEval .eq uPlus θ =
      cosWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) uPlus θ := rfl
@[simp] theorem sphLatEvenEval_seq {n : ℕ} (uPlus : Fin n → E) (θ : ℝ) :
    sphLatEvenEval .seq uPlus θ =
      cosWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) uPlus θ := rfl
@[simp] theorem sphLatEvenEval_gl {n : ℕ} (uPlus : Fin n → E) (θ : ℝ) :
    sphLatEvenEval .gl uPlus θ = cosBarycentricEval (sphGlLatNode n) uPlus θ := rfl

/-- For every grid kind, `sphLatEvenEval` coincides with `cosBarycentricEval (sphLatNode kind n)`.
-/
theorem sphLatEvenEval_eq_cosBarycentricEval (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => True)
    (uPlus : Fin n → E) (θ : ℝ) :
    sphLatEvenEval kind uPlus θ = cosBarycentricEval (sphLatNode kind n) uPlus θ := by
  cases kind
  · exact cosWeightedBarycentricEval_sphEqLatNode_eqCosWeight hn uPlus θ
  · exact cosWeightedBarycentricEval_sphSeqLatNode_seqCosWeight hn uPlus θ
  · rfl

/-- Evenness of `sphLatEvenEval` in $\theta$. -/
@[simp, grind =] theorem sphLatEvenEval_neg (kind : SphericalGridKind) {n : ℕ}
    (uPlus : Fin n → E) (θ : ℝ) :
    sphLatEvenEval kind uPlus (-θ) = sphLatEvenEval kind uPlus θ := by cases kind <;> simp

/-- $2\pi$-periodicity of `sphLatEvenEval` in $\theta$. -/
@[simp, grind =] theorem sphLatEvenEval_periodic (kind : SphericalGridKind) {n : ℕ}
    (uPlus : Fin n → E) (θ : ℝ) :
    sphLatEvenEval kind uPlus (θ + 2 * Real.pi) = sphLatEvenEval kind uPlus θ := by
  cases kind <;> simp

/-- Exact nodal interpolation of `sphLatEvenEval`. -/
@[simp] theorem sphLatEvenEval_node (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => True)
    (uPlus : Fin n → E) (j : Fin n) :
    sphLatEvenEval kind uPlus (sphLatNode kind n j) = uPlus j := by
  rw [sphLatEvenEval_eq_cosBarycentricEval kind hn]
  exact cosWeightedBarycentricEval_node (injective_cos_sphLatNode kind hn) _ uPlus j

/-- Constant reproduction for `sphLatEvenEval`. -/
theorem sphLatEvenEval_const (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (y : E) (θ : ℝ) : sphLatEvenEval kind (fun _ : Fin n ↦ y) θ = y := by
  have hn1 : 1 ≤ n := by cases kind <;> dsimp at hn <;> omega
  have hcos : Function.Injective (fun j ↦ Real.cos (sphLatNode kind n j)) := by
    apply injective_cos_sphLatNode kind; cases kind <;> dsimp at hn ⊢ <;> exact hn
  rw [sphLatEvenEval_eq_cosBarycentricEval kind (by cases kind <;> dsimp at hn ⊢ <;> exact hn)]
  exact cosBarycentricEval_const hn1 hcos y θ

/-- Odd sine barycentric latitude evaluator $u^{\mathrm{s}}_k(\theta)$ from Table 1. -/
noncomputable def sphLatOddEval (kind : SphericalGridKind) {n : ℕ} (uMinus : Fin n → E)
    (θ : ℝ) : E := match kind with
  | .eq => sinEndpointWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) uMinus θ
  | .seq => sinInteriorWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) uMinus θ
  | .gl => sinInteriorBarycentricEval (sphGlLatNode n) uMinus θ

theorem sphLatOddEval_def (kind : SphericalGridKind) {n : ℕ} (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval kind uMinus θ = match kind with
      | .eq => sinEndpointWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) uMinus θ
      | .seq => sinInteriorWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) uMinus θ
      | .gl => sinInteriorBarycentricEval (sphGlLatNode n) uMinus θ := rfl

@[simp] theorem sphLatOddEval_eq {n : ℕ} (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval .eq uMinus θ =
      sinEndpointWeightedBarycentricEval (sphEqLatNode n) (eqCosWeight n) uMinus θ := rfl
@[simp] theorem sphLatOddEval_seq {n : ℕ} (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval .seq uMinus θ =
      sinInteriorWeightedBarycentricEval (sphSeqLatNode n) (seqCosWeight n) uMinus θ := rfl
@[simp] theorem sphLatOddEval_gl {n : ℕ} (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval .gl uMinus θ = sinInteriorBarycentricEval (sphGlLatNode n) uMinus θ := rfl

/-- On EQ grids (`2 ≤ n`), `sphLatOddEval .eq` agrees with `sinEndpointBarycentricEval`. -/
theorem sphLatOddEval_eq_sinEndpointBarycentricEval {n : ℕ} (hn : 2 ≤ n)
    (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval .eq uMinus θ = sinEndpointBarycentricEval (sphEqLatNode n) uMinus θ :=
  sinEndpointWeightedBarycentricEval_sphEqLatNode_eqCosWeight hn uMinus θ

/-- On SEQ grids (`1 ≤ n`), `sphLatOddEval .seq` agrees with `sinInteriorBarycentricEval`. -/
theorem sphLatOddEval_seq_eq_sinInteriorBarycentricEval {n : ℕ} (hn : 1 ≤ n)
    (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval .seq uMinus θ = sinInteriorBarycentricEval (sphSeqLatNode n) uMinus θ :=
  sinInteriorWeightedBarycentricEval_sphSeqLatNode_seqCosWeight hn uMinus θ

/-- On GL grids, `sphLatOddEval .gl` equals `sinInteriorBarycentricEval`. -/
theorem sphLatOddEval_gl_eq_sinInteriorBarycentricEval {n : ℕ} (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval .gl uMinus θ = sinInteriorBarycentricEval (sphGlLatNode n) uMinus θ := rfl

/-- Oddness of `sphLatOddEval` in $\theta$. -/
@[simp, grind =] theorem sphLatOddEval_neg (kind : SphericalGridKind) {n : ℕ}
    (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval kind uMinus (-θ) = -sphLatOddEval kind uMinus θ := by cases kind <;> simp

/-- $2\pi$-periodicity of `sphLatOddEval` in $\theta$. -/
@[simp, grind =] theorem sphLatOddEval_periodic (kind : SphericalGridKind) {n : ℕ}
    (uMinus : Fin n → E) (θ : ℝ) :
    sphLatOddEval kind uMinus (θ + 2 * Real.pi) = sphLatOddEval kind uMinus θ := by
  cases kind <;> simp

/-- Exact nodal interpolation of `sphLatOddEval` (with vanishing pole data when `kind = .eq`). -/
theorem sphLatOddEval_node (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => True)
    (uMinus : Fin n → E) (j : Fin n)
    (hf : kind = .eq → Real.sin (sphLatNode kind n j) = 0 → uMinus j = 0) :
    sphLatOddEval kind uMinus (sphLatNode kind n j) = uMinus j := by
  cases kind
  · exact sinEndpointWeightedBarycentricEval_node
      (injective_cos_sphEqLatNode hn) _ uMinus j (hf rfl)
  · exact sinInteriorWeightedBarycentricEval_node (injective_cos_sphSeqLatNode hn) _ uMinus
      (sin_sphSeqLatNode_ne_zero hn j)
  · exact sinInteriorWeightedBarycentricEval_node (injective_cos_sphGlLatNode n) _ uMinus
      (sin_sphGlLatNode_ne_zero n j)

/-- Vanishing of `sphLatOddEval` on zero data. -/
@[simp] theorem sphLatOddEval_zero (kind : SphericalGridKind) {n : ℕ} (θ : ℝ) :
    sphLatOddEval kind (fun _ : Fin n ↦ (0 : E)) θ = 0 := by
  cases kind <;> simp [sphLatOddEval_def, sinEndpointWeightedBarycentricEval_def,
    sinInteriorWeightedBarycentricEval_def, Lagrange.weightedBarycentricEval_def]

end LatitudeEvaluators

section SmoothLatitudeEvaluators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness (`ContDiff ℝ ⊤`) of `sphLatEvenEval` under the grid size condition. -/
theorem contDiff_sphLatEvenEval (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (uPlus : Fin n → F) : ContDiff ℝ ⊤ (sphLatEvenEval kind uPlus) := by
  have hn1 : 1 ≤ n := by cases kind <;> dsimp at hn <;> omega
  have hcos : Function.Injective (fun j ↦ Real.cos (sphLatNode kind n j)) := by
    apply injective_cos_sphLatNode kind; cases kind <;> dsimp at hn ⊢ <;> exact hn
  have heq : sphLatEvenEval kind uPlus = cosBarycentricEval (sphLatNode kind n) uPlus := by
    ext θ; exact sphLatEvenEval_eq_cosBarycentricEval kind
      (by cases kind <;> dsimp at hn ⊢ <;> exact hn) uPlus θ
  rw [heq]; exact contDiff_cosBarycentricEval hn1 hcos uPlus

/-- Smoothness (`ContDiff ℝ ⊤`) of `sphLatOddEval` under the grid size condition. -/
theorem contDiff_sphLatOddEval (kind : SphericalGridKind) {n : ℕ}
    (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (uMinus : Fin n → F) : ContDiff ℝ ⊤ (sphLatOddEval kind uMinus) := by
  cases kind
  · have heq : sphLatOddEval .eq uMinus = sinEndpointBarycentricEval (sphEqLatNode n) uMinus := by
      ext θ; exact sphLatOddEval_eq_sinEndpointBarycentricEval hn uMinus θ
    rw [heq]
    have hj01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hz0 : Real.sin (sphEqLatNode n ⟨0, by omega⟩) = 0 := by
      rw [sphEqLatNode_zero (by omega), Real.sin_zero]
    have hz1 : Real.sin (sphEqLatNode n ⟨n - 1, by omega⟩) = 0 := by
      rw [sphEqLatNode_last hn, Real.sin_pi]
    exact contDiff_sinEndpointBarycentricEval (injective_cos_sphEqLatNode hn) hj01 hz0 hz1 uMinus
  · have heq : sphLatOddEval .seq uMinus = sinInteriorBarycentricEval (sphSeqLatNode n) uMinus := by
      ext θ; exact sphLatOddEval_seq_eq_sinInteriorBarycentricEval hn uMinus θ
    rw [heq]; exact contDiff_sinInteriorBarycentricEval hn (injective_cos_sphSeqLatNode hn) uMinus
  · exact contDiff_sinInteriorBarycentricEval hn (injective_cos_sphGlLatNode n) uMinus

end SmoothLatitudeEvaluators

/-! ### 3. Spherical Barycentric Interpolant -/

section SphericalInterpolant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Symmetric component $S^+(\phi, \theta)$ of the spherical barycentric interpolant. -/
noncomputable def sphereBarycentricPlus (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : E :=
  Trigonometric.piPeriodicBarycentricEval m (sphLonOffset kind m)
    (fun k ↦ sphLatEvenEval kind (fun j ↦ sphGridPlusData f j k) θ) φ

theorem sphereBarycentricPlus_def (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : sphereBarycentricPlus kind f φ θ =
      Trigonometric.piPeriodicBarycentricEval m (sphLonOffset kind m)
        (fun k ↦ sphLatEvenEval kind (fun j ↦ sphGridPlusData f j k) θ) φ := rfl

/-- Antisymmetric component $S^-(\phi, \theta)$ of the spherical barycentric interpolant. -/
noncomputable def sphereBarycentricMinus (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : E :=
  Trigonometric.piAntiperiodicBarycentricEval m (sphLonOffset kind m)
    (fun k ↦ sphLatOddEval kind (fun j ↦ sphGridMinusData f j k) θ) φ

theorem sphereBarycentricMinus_def (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : sphereBarycentricMinus kind f φ θ =
      Trigonometric.piAntiperiodicBarycentricEval m (sphLonOffset kind m)
        (fun k ↦ sphLatOddEval kind (fun j ↦ sphGridMinusData f j k) θ) φ := rfl

/-- Combined spherical barycentric interpolant $S(\phi, \theta) = S^+(\phi, \theta) +
S^-(\phi, \theta)$. -/
noncomputable def sphereBarycentricEval (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : E :=
  sphereBarycentricPlus kind f φ θ + sphereBarycentricMinus kind f φ θ

theorem sphereBarycentricEval_def (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : sphereBarycentricEval kind f φ θ =
      sphereBarycentricPlus kind f φ θ + sphereBarycentricMinus kind f φ θ := rfl

/-- Equivalence of `sphereBarycentricEval` with `Trigonometric.bmcLongitudeEval`. -/
theorem sphereBarycentricEval_eq_bmcLongitudeEval (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : sphereBarycentricEval kind f φ θ =
      Trigonometric.bmcLongitudeEval m (sphLonOffset kind m)
        (fun k ↦ sphLatEvenEval kind (fun j ↦ sphGridPlusData f j k) θ)
        (fun k ↦ sphLatOddEval kind (fun j ↦ sphGridMinusData f j k) θ) φ := rfl

/-- Away from the longitude nodes, `sphereBarycentricEval` equals the single-denominator
barycentric formula `\label{eq:bary_sphere}`. -/
theorem sphereBarycentricEval_of_forall_sin_ne_zero (kind : SphericalGridKind) {n m : ℕ}
    (f : Fin n → Fin (2 * m) → E) {φ : ℝ} (θ : ℝ)
    (hφ : ∀ k : Fin m,
      Real.sin (φ - Trigonometric.equispacedNode m (sphLonOffset kind m) k) ≠ 0) :
    sphereBarycentricEval kind f φ θ =
      if Even m then
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) *
            Real.cot (φ - Trigonometric.equispacedNode m (sphLonOffset kind m) k))⁻¹ •
          ∑ k : Fin m,
            (((-1 : ℝ) ^ (k : ℕ) *
                Real.cot (φ - Trigonometric.equispacedNode m (sphLonOffset kind m) k)) •
              sphLatEvenEval kind (fun j ↦ sphGridPlusData f j k) θ +
              ((-1 : ℝ) ^ (k : ℕ) *
                (Real.sin (φ - Trigonometric.equispacedNode m (sphLonOffset kind m) k))⁻¹) •
              sphLatOddEval kind (fun j ↦ sphGridMinusData f j k) θ)
      else
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) *
            (Real.sin (φ - Trigonometric.equispacedNode m (sphLonOffset kind m) k))⁻¹)⁻¹ •
          ∑ k : Fin m,
            (((-1 : ℝ) ^ (k : ℕ) *
                (Real.sin (φ - Trigonometric.equispacedNode m (sphLonOffset kind m) k))⁻¹) •
              sphLatEvenEval kind (fun j ↦ sphGridPlusData f j k) θ +
              ((-1 : ℝ) ^ (k : ℕ) *
                Real.cot (φ - Trigonometric.equispacedNode m (sphLonOffset kind m) k)) •
              sphLatOddEval kind (fun j ↦ sphGridMinusData f j k) θ) :=
  Trigonometric.bmcLongitudeEval_of_forall_sin_ne_zero m (sphLonOffset kind m) _ _ hφ

/-- Spherical barycentric interpolant for arbitrary colatitude nodes `θNodes` and longitude
offset `φ₀` (Remark at `paper.tex:829`). -/
noncomputable def generalSphBarycentricEval {n m : ℕ} (φ₀ : ℝ) (θNodes : Fin n → ℝ)
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) : E := by
  classical
  exact Trigonometric.bmcLongitudeEval m φ₀
    (fun k ↦ cosBarycentricEval θNodes (fun j ↦ sphGridPlusData f j k) θ)
    (fun k ↦ if (0 : ℝ) ∈ Set.range θNodes ∧ Real.pi ∈ Set.range θNodes then
        sinEndpointBarycentricEval θNodes (fun j ↦ sphGridMinusData f j k) θ
      else sinInteriorBarycentricEval θNodes (fun j ↦ sphGridMinusData f j k) θ) φ

theorem generalSphBarycentricEval_def {n m : ℕ} (φ₀ : ℝ) (θNodes : Fin n → ℝ)
    (f : Fin n → Fin (2 * m) → E) (φ θ : ℝ) :
    generalSphBarycentricEval φ₀ θNodes f φ θ = by
      classical
      exact Trigonometric.bmcLongitudeEval m φ₀
        (fun k ↦ cosBarycentricEval θNodes (fun j ↦ sphGridPlusData f j k) θ)
        (fun k ↦ if (0 : ℝ) ∈ Set.range θNodes ∧ Real.pi ∈ Set.range θNodes then
            sinEndpointBarycentricEval θNodes (fun j ↦ sphGridMinusData f j k) θ
          else sinInteriorBarycentricEval θNodes (fun j ↦ sphGridMinusData f j k) θ) φ := rfl

private lemma piAntiperiodicBarycentricEval_neg_data {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ)
    (u : Fin m → E) (φ : ℝ) :
    Trigonometric.piAntiperiodicBarycentricEval m φ₀ (fun k ↦ -u k) φ =
      -Trigonometric.piAntiperiodicBarycentricEval m φ₀ u φ := by
  rw [Trigonometric.piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm,
    Trigonometric.piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ smul_neg _ _

end SphericalInterpolant

private lemma continuous_sum_univ {α F : Type*} [TopologicalSpace α] [TopologicalSpace F]
    [AddCommMonoid F] [ContinuousAdd F] {m : ℕ} (g : Fin m → α → F)
    (hg : ∀ k : Fin m, Continuous (g k)) : Continuous (fun x ↦ ∑ k : Fin m, g k x) := by
  classical
  have hgen : ∀ s : Finset (Fin m), Continuous (fun x ↦ ∑ k ∈ s, g k x) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hg a).add ih
  exact hgen Finset.univ

section Continuity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint continuity of `sphereBarycentricEval` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_sphereBarycentricEval (kind : SphericalGridKind) {n m : ℕ}
    (hm : 1 ≤ m) (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (f : Fin n → Fin (2 * m) → F) :
    Continuous (fun p : ℝ × ℝ ↦ sphereBarycentricEval kind f p.1 p.2) := by
  have hplus : (fun p : ℝ × ℝ ↦ sphereBarycentricPlus kind f p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ k : Fin m, Trigonometric.piPeriodicCardinalBasis m (sphLonOffset kind m) k
        p.1 • sphLatEvenEval kind (fun j ↦ sphGridPlusData f j k) p.2 := by
    ext p; exact Trigonometric.piPeriodicBarycentricEval_eq_sum_cardinalBasis hm _ _ p.1
  have hminus : (fun p : ℝ × ℝ ↦ sphereBarycentricMinus kind f p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ k : Fin m, Trigonometric.piAntiperiodicCardinalBasis m (sphLonOffset kind m)
        k p.1 • sphLatOddEval kind (fun j ↦ sphGridMinusData f j k) p.2 := by
    ext p; exact Trigonometric.piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm _ _ p.1
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ sphereBarycentricPlus kind f p.1 p.2) := by
    rw [hplus]; refine continuous_sum_univ _ fun k ↦ ?_
    exact ((Trigonometric.contDiff_piPeriodicCardinalBasis m
      (sphLonOffset kind m) k).continuous.comp continuous_fst).smul
      ((contDiff_sphLatEvenEval kind hn _).continuous.comp continuous_snd)
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ sphereBarycentricMinus kind f p.1 p.2) := by
    rw [hminus]; refine continuous_sum_univ _ fun k ↦ ?_
    exact ((Trigonometric.contDiff_piAntiperiodicCardinalBasis m
      (sphLonOffset kind m) k).continuous.comp continuous_fst).smul
      ((contDiff_sphLatOddEval kind hn _).continuous.comp continuous_snd)
  exact hc1.add hc2

end Continuity

/-! ### 4. Theorem 1, General Remark, and Grid Properties -/

section TheoremOne

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- General vector-space version of Theorem 1, part 1: on any EQ, SEQ,
or GL grid, `sphereBarycentricEval kind f` is a BMC function with half-periods $(\pi, \pi)$. -/
theorem isBMC_sphereBarycentricEval (kind : SphericalGridKind) {n m : ℕ}
    (hm : 1 ≤ m) (_hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (f : Fin n → Fin (2 * m) → E) :
    DoubleFourierSphere.IsBMC Real.pi Real.pi (sphereBarycentricEval kind f) := by
  have h := DoubleFourierSphere.isBMC_dfsSphereExtend_of_parity
    (sphereBarycentricEval kind f) (sphereBarycentricMinus kind f) (sphereBarycentricPlus kind f)
    (fun φ θ ↦ by rw [sphereBarycentricEval_def, add_comm])
    (fun φ θ ↦ by simp only [sphereBarycentricMinus_def, sphLatOddEval_neg]
                  exact piAntiperiodicBarycentricEval_neg_data hm _ _ φ)
    (fun φ θ ↦ by simp [sphereBarycentricMinus_def])
    (fun φ θ ↦ Trigonometric.piAntiperiodicBarycentricEval_add_pi hm _ _ φ)
    (fun φ θ ↦ by simp [sphereBarycentricPlus_def]) (fun φ θ ↦ by simp [sphereBarycentricPlus_def])
    (fun φ θ ↦ Trigonometric.piPeriodicBarycentricEval_periodic hm _ _ φ)
  have hext : DoubleFourierSphere.dfsSphereExtend (sphereBarycentricEval kind f) =
      sphereBarycentricEval kind f := by ext φ θ; exact h.2 φ θ
  rw [← hext]; exact h.1

/-- Complex-valued paper statement of Theorem 1, part 1. -/
theorem thm_bmc_sphere_part1 (kind : SphericalGridKind) {n m : ℕ}
    (hm : 1 ≤ m) (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (f : Fin n → Fin (2 * m) → ℂ) :
    DoubleFourierSphere.IsBMC Real.pi Real.pi (sphereBarycentricEval kind f) :=
  isBMC_sphereBarycentricEval kind hm hn f

/-- General vector-space version of Theorem 1, part 2: on an EQ grid
(`1 ≤ m`, `2 ≤ n`), whenever the pole rows of `f` are longitude-independent,
`sphereBarycentricEval .eq f` is a BMC-I function. -/
theorem isBMCI_sphereBarycentricEval_eq {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (f : Fin n → Fin (2 * m) → E) {β γ : E}
    (h0 : ∀ k : Fin (2 * m), f ⟨0, by omega⟩ k = β)
    (hpi : ∀ k : Fin (2 * m), f ⟨n - 1, by omega⟩ k = γ) :
    DoubleFourierSphere.IsBMCI Real.pi Real.pi (sphereBarycentricEval .eq f) := by
  have hplus_at_zero : ∀ φ : ℝ, sphereBarycentricPlus .eq f φ 0 = β := fun φ ↦ by
    have hlat : ∀ k : Fin m, sphLatEvenEval .eq (fun j ↦ sphGridPlusData f j k) 0 = β := fun k ↦ by
      have hnode0 : (0 : ℝ) = sphLatNode .eq n ⟨0, by omega⟩ := (sphEqLatNode_zero (by omega)).symm
      rw [hnode0, sphLatEvenEval_node .eq hn, sphGridPlusData_eq_of_row_const f h0 k]
    rw [sphereBarycentricPlus_def]; simp_rw [hlat]
    exact Trigonometric.piPeriodicBarycentricEval_const hm _ β φ
  have hplus_at_pi : ∀ φ : ℝ, sphereBarycentricPlus .eq f φ Real.pi = γ := fun φ ↦ by
    have hlat : ∀ k : Fin m, sphLatEvenEval .eq (fun j ↦ sphGridPlusData f j k) Real.pi = γ :=
      fun k ↦ by
        have hnodepi : Real.pi = sphLatNode .eq n ⟨n - 1, by omega⟩ := (sphEqLatNode_last hn).symm
        rw [hnodepi, sphLatEvenEval_node .eq hn, sphGridPlusData_eq_of_row_const f hpi k]
    rw [sphereBarycentricPlus_def]; simp_rw [hlat]
    exact Trigonometric.piPeriodicBarycentricEval_const hm _ γ φ
  have h := DoubleFourierSphere.isBMCI_dfsSphereExtend_of_parity
    (sphereBarycentricEval .eq f) (sphereBarycentricMinus .eq f) (sphereBarycentricPlus .eq f)
    (fun φ θ ↦ by rw [sphereBarycentricEval_def, add_comm])
    (fun φ θ ↦ by simp only [sphereBarycentricMinus_def, sphLatOddEval_neg]
                  exact piAntiperiodicBarycentricEval_neg_data hm _ _ φ)
    (fun φ θ ↦ by simp [sphereBarycentricMinus_def])
    (fun φ θ ↦ Trigonometric.piAntiperiodicBarycentricEval_add_pi hm _ _ φ)
    (fun φ θ ↦ by simp [sphereBarycentricPlus_def]) (fun φ θ ↦ by simp [sphereBarycentricPlus_def])
    (fun φ θ ↦ Trigonometric.piPeriodicBarycentricEval_periodic hm _ _ φ)
    (fun φ ↦ by rw [hplus_at_zero φ, hplus_at_zero 0])
    (fun φ ↦ by rw [hplus_at_pi φ, hplus_at_pi 0])
  have hext : DoubleFourierSphere.dfsSphereExtend (sphereBarycentricEval .eq f) =
      sphereBarycentricEval .eq f := by ext φ θ; exact h.2 φ θ
  rw [← hext]; exact h.1

/-- Sampling any function `G : DoubleFourierSphere.Sphere2 → E` on an EQ grid (`1 ≤ m`, `2 ≤ n`)
produces a BMC-I interpolant `sphereBarycentricEval .eq`. -/
theorem isBMCI_sphereBarycentricEval_eq_of_sphPullback {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (G : DoubleFourierSphere.Sphere2 → E) :
    DoubleFourierSphere.IsBMCI Real.pi Real.pi
      (sphereBarycentricEval .eq (fun j k ↦
        DoubleFourierSphere.sphPullback G (sphLonNode .eq m k) (sphLatNode .eq n j))) := by
  refine isBMCI_sphereBarycentricEval_eq hm hn _
    (β := DoubleFourierSphere.sphPullback G 0 0) (γ := DoubleFourierSphere.sphPullback G 0 Real.pi)
    (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [sphLatNode_eq, sphEqLatNode_zero (by omega), DoubleFourierSphere.sphPullback_zero]
  · rw [sphLatNode_eq, sphEqLatNode_last hn, DoubleFourierSphere.sphPullback_pi]

/-- Theorem 1 (`\label{thm:bmc_sphere}`, EQ BMC-I + continuous quotient descent to `Sphere2`):
for `G : DoubleFourierSphere.Sphere2 → F` (`[NormedAddCommGroup F] [NormedSpace ℝ F]`), the EQ
barycentric interpolant (`1 ≤ m`, `2 ≤ n`) is a continuous BMC-I function descending to a
unique continuous map `S : C(Sphere2, F)`. -/
theorem thm_bmc_sphere_eq_of_continuousMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (G : DoubleFourierSphere.Sphere2 → F) :
    let f : Fin n → Fin (2 * m) → F :=
      fun j k ↦ DoubleFourierSphere.sphPullback G (sphLonNode .eq m k) (sphLatNode .eq n j)
    DoubleFourierSphere.IsBMCI Real.pi Real.pi (sphereBarycentricEval .eq f) ∧
      ∃! S : C(DoubleFourierSphere.Sphere2, F),
        ∀ φ θ : ℝ, S (DoubleFourierSphere.sphToSphere φ θ) = sphereBarycentricEval .eq f φ θ := by
  intro f
  have hbmci := isBMCI_sphereBarycentricEval_eq_of_sphPullback hm hn G
  refine ⟨hbmci, DoubleFourierSphere.existsUnique_continuousMap_sphere2_of_isBMCI
    (sphereBarycentricEval .eq f) (continuous_sphereBarycentricEval .eq hm hn f) hbmci⟩

/-- General colatitude grid remark (`paper.tex:829`): for any colatitude nodes `θNodes` and
`1 ≤ m`, `generalSphBarycentricEval φ₀ θNodes f` is a BMC function. -/
theorem isBMC_generalSphBarycentricEval {n m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) (θNodes : Fin n → ℝ)
    (f : Fin n → Fin (2 * m) → E) :
    DoubleFourierSphere.IsBMC Real.pi Real.pi (generalSphBarycentricEval φ₀ θNodes f) := by
  classical
  let uOdd : ℝ → Fin m → E := fun θ k ↦
    if (0 : ℝ) ∈ Set.range θNodes ∧ Real.pi ∈ Set.range θNodes then
      sinEndpointBarycentricEval θNodes (fun j ↦ sphGridMinusData f j k) θ
    else sinInteriorBarycentricEval θNodes (fun j ↦ sphGridMinusData f j k) θ
  have h := DoubleFourierSphere.isBMC_dfsSphereExtend_of_parity
    (generalSphBarycentricEval φ₀ θNodes f)
    (fun φ θ ↦ Trigonometric.piAntiperiodicBarycentricEval m φ₀ (uOdd θ) φ)
    (fun φ θ ↦ Trigonometric.piPeriodicBarycentricEval m φ₀
      (fun k ↦ cosBarycentricEval θNodes (fun j ↦ sphGridPlusData f j k) θ) φ)
    (fun φ θ ↦ by rw [generalSphBarycentricEval_def, Trigonometric.bmcLongitudeEval_def, add_comm])
    (fun φ θ ↦ by
      have hodd : uOdd (-θ) = fun k ↦ -uOdd θ k := by ext k; dsimp only [uOdd]; split_ifs <;> simp
      change Trigonometric.piAntiperiodicBarycentricEval m φ₀ (uOdd (-θ)) φ =
        -Trigonometric.piAntiperiodicBarycentricEval m φ₀ (uOdd θ) φ
      rw [hodd]; exact piAntiperiodicBarycentricEval_neg_data hm φ₀ (uOdd θ) φ)
    (fun φ θ ↦ by
      have hper : uOdd (θ + 2 * Real.pi) = uOdd θ := by ext k; dsimp only [uOdd]; split_ifs <;> simp
      change Trigonometric.piAntiperiodicBarycentricEval m φ₀ (uOdd (θ + 2 * Real.pi)) φ =
        Trigonometric.piAntiperiodicBarycentricEval m φ₀ (uOdd θ) φ
      rw [hper])
    (fun φ θ ↦ Trigonometric.piAntiperiodicBarycentricEval_add_pi hm φ₀ (uOdd θ) φ)
    (fun φ θ ↦ by simp [cosBarycentricEval_def]) (fun φ θ ↦ by simp [cosBarycentricEval_def])
    (fun φ θ ↦ Trigonometric.piPeriodicBarycentricEval_periodic hm φ₀ _ φ)
  have hext : DoubleFourierSphere.dfsSphereExtend (generalSphBarycentricEval φ₀ θNodes f) =
      generalSphBarycentricEval φ₀ θNodes f := by ext φ θ; exact h.2 φ θ
  rw [← hext]; exact h.1

/-- Exact interpolation of `sphereBarycentricEval` at every spherical grid node
`(sphLonNode kind m k, sphLatNode kind n j)` (with longitude-constant pole rows when `kind = .eq`).
-/
theorem sphereBarycentricEval_grid_node (kind : SphericalGridKind) {n m : ℕ}
    (hm : 1 ≤ m) (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => True)
    (f : Fin n → Fin (2 * m) → E) (j : Fin n) (k : Fin (2 * m))
    (hpole : kind = .eq → Real.sin (sphLatNode kind n j) = 0 →
      ∀ i : Fin (2 * m), f j i = f j k) :
    sphereBarycentricEval kind f (sphLonNode kind m k) (sphLatNode kind n j) = f j k := by
  have hlat_even : ∀ l : Fin m, sphLatEvenEval kind (fun i ↦ sphGridPlusData f i l)
      (sphLatNode kind n j) = sphGridPlusData f j l := fun l ↦ sphLatEvenEval_node kind hn _ j
  have hlat_odd : ∀ l : Fin m, sphLatOddEval kind (fun i ↦ sphGridMinusData f i l)
      (sphLatNode kind n j) = sphGridMinusData f j l := fun l ↦
    sphLatOddEval_node kind hn _ j fun hkeq hsin ↦
      sphGridMinusData_eq_zero_of_row_const f (hpole hkeq hsin) l
  rw [sphereBarycentricEval_eq_bmcLongitudeEval, sphLonNode_def,
    Trigonometric.bmcLongitudeEval_node hm]
  simp_rw [hlat_even, hlat_odd]
  split_ifs with hk
  · exact sphGridPlusData_add_sphGridMinusData f j ⟨k, hk⟩
  · have hk_eq : (⟨(k : ℕ) - m + m, by omega⟩ : Fin (2 * m)) = k := by ext; dsimp; omega
    rw [sphGridPlusData_sub_sphGridMinusData f j ⟨(k : ℕ) - m, by omega⟩, hk_eq]

/-- Constant reproduction for `sphereBarycentricEval` on any nonempty EQ, SEQ, or GL grid. -/
theorem sphereBarycentricEval_const (kind : SphericalGridKind) {n m : ℕ}
    (hm : 1 ≤ m) (hn : match kind with | .eq => 2 ≤ n | .seq => 1 ≤ n | .gl => 1 ≤ n)
    (c : E) (φ θ : ℝ) :
    sphereBarycentricEval kind (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) φ θ = c := by
  have hplus_data : ∀ (j : Fin n) (k : Fin m), sphGridPlusData
      (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) j k = c :=
    fun j k ↦ sphGridPlusData_eq_of_row_const _ (fun _ ↦ rfl) k
  have hminus_data : ∀ (j : Fin n) (k : Fin m), sphGridMinusData
      (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) j k = 0 :=
    fun j k ↦ sphGridMinusData_eq_zero_of_row_const _ (fun _ ↦ rfl) k
  have hplus : sphereBarycentricPlus kind (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) φ θ = c := by
    rw [sphereBarycentricPlus_def]
    have hlat : (fun k : Fin m ↦ sphLatEvenEval kind (fun j ↦ sphGridPlusData
        (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) j k) θ) = fun _ ↦ c := by
      ext k; simp_rw [hplus_data]; exact sphLatEvenEval_const kind hn c θ
    rw [hlat]; exact Trigonometric.piPeriodicBarycentricEval_const hm _ c φ
  have hminus : sphereBarycentricMinus kind (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) φ θ = 0 := by
    rw [sphereBarycentricMinus_def,
      Trigonometric.piAntiperiodicBarycentricEval_eq_sum_cardinalBasis hm]
    have hlat : ∀ k : Fin m, sphLatOddEval kind (fun j ↦ sphGridMinusData
        (fun (_ : Fin n) (_ : Fin (2 * m)) ↦ c) j k) θ = 0 := fun k ↦ by
      simp_rw [hminus_data]; exact sphLatOddEval_zero kind θ
    simp [hlat]
  rw [sphereBarycentricEval_def, hplus, hminus, add_zero]

end TheoremOne

/-! ### 5. Section 3.5 Test Function and Non-Vacuity Witness -/

section TestFunction

/-- Numerical test function $f(\phi, \theta) = \cos(1 + 8\pi(\cos\phi + \sin\phi)\sin\theta +
5\sin(3\pi\cos\theta))$ from Section 3.5. -/
noncomputable def sphereTestFun (φ θ : ℝ) : ℂ :=
  (Real.cos (1 + 8 * Real.pi * (Real.cos φ + Real.sin φ) * Real.sin θ +
    5 * Real.sin (3 * Real.pi * Real.cos θ)) : ℂ)

theorem sphereTestFun_def (φ θ : ℝ) : sphereTestFun φ θ =
    (Real.cos (1 + 8 * Real.pi * (Real.cos φ + Real.sin φ) * Real.sin θ +
      5 * Real.sin (3 * Real.pi * Real.cos θ)) : ℂ) := rfl

/-- Cartesian restriction of `sphereTestFun` to `DoubleFourierSphere.Sphere2`. -/
noncomputable def sphereTestFunSphere2 (x : DoubleFourierSphere.Sphere2) : ℂ :=
  (Real.cos (1 + 8 * Real.pi * ((x : EuclideanSpace ℝ (Fin 3)) 0 +
      (x : EuclideanSpace ℝ (Fin 3)) 1) +
    5 * Real.sin (3 * Real.pi * (x : EuclideanSpace ℝ (Fin 3)) 2)) : ℂ)

theorem sphereTestFunSphere2_def (x : DoubleFourierSphere.Sphere2) : sphereTestFunSphere2 x =
    (Real.cos (1 + 8 * Real.pi * ((x : EuclideanSpace ℝ (Fin 3)) 0 +
        (x : EuclideanSpace ℝ (Fin 3)) 1) +
      5 * Real.sin (3 * Real.pi * (x : EuclideanSpace ℝ (Fin 3)) 2)) : ℂ) := rfl

/-- Pulling `sphereTestFunSphere2` back along spherical coordinates recovers `sphereTestFun`. -/
theorem sphPullback_sphereTestFunSphere2 :
    DoubleFourierSphere.sphPullback sphereTestFunSphere2 = sphereTestFun := by
  ext φ θ; rw [DoubleFourierSphere.sphPullback_def, sphereTestFunSphere2_def, sphereTestFun_def]
  simp only [DoubleFourierSphere.coe_sphToSphere, DoubleFourierSphere.sphPoint_apply_zero,
    DoubleFourierSphere.sphPoint_apply_one, DoubleFourierSphere.sphPoint_apply_two]
  congr 2; ring

/-- Continuity of `sphereTestFunSphere2` on `DoubleFourierSphere.Sphere2`. -/
@[fun_prop] theorem continuous_sphereTestFunSphere2 : Continuous sphereTestFunSphere2 := by
  rw [show sphereTestFunSphere2 = fun x : DoubleFourierSphere.Sphere2 ↦
      (Real.cos (1 + 8 * Real.pi * ((x : EuclideanSpace ℝ (Fin 3)) 0 +
          (x : EuclideanSpace ℝ (Fin 3)) 1) +
        5 * Real.sin (3 * Real.pi * (x : EuclideanSpace ℝ (Fin 3)) 2)) : ℂ) by funext x; rfl]
  have hlp : Continuous (fun x : DoubleFourierSphere.Sphere2 ↦
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 3))) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).continuous_of_finiteDimensional.comp
      continuous_subtype_val
  have hx0 : Continuous (fun x : DoubleFourierSphere.Sphere2 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 0) := (continuous_apply 0).comp hlp
  have hx1 : Continuous (fun x : DoubleFourierSphere.Sphere2 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 1) := (continuous_apply 1).comp hlp
  have hx2 : Continuous (fun x : DoubleFourierSphere.Sphere2 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 2) := (continuous_apply 2).comp hlp
  fun_prop

/-- Non-vacuity witness for `sphereTestFun` on an EQ grid (`m = 6, n = 3`): the sampled
interpolant is BMC-I, descends uniquely to `C(Sphere2, ℂ)`, interpolates `sphereTestFun` at every
grid node (including both poles), and takes distinct values at `(π / 6, π / 2)` and
`(5 * π / 6, π / 2)`. -/
theorem sphereTestFun_eq_grid_witness :
    let f : Fin 3 → Fin (2 * 6) → ℂ :=
      fun j k ↦ sphereTestFun (sphLonNode .eq 6 k) (sphLatNode .eq 3 j)
    DoubleFourierSphere.IsBMCI Real.pi Real.pi (sphereBarycentricEval .eq f) ∧
      (∃! S : C(DoubleFourierSphere.Sphere2, ℂ),
        ∀ φ θ : ℝ, S (DoubleFourierSphere.sphToSphere φ θ) = sphereBarycentricEval .eq f φ θ) ∧
      (∀ (j : Fin 3) (k : Fin (2 * 6)),
        sphereBarycentricEval .eq f (sphLonNode .eq 6 k) (sphLatNode .eq 3 j) =
          sphereTestFun (sphLonNode .eq 6 k) (sphLatNode .eq 3 j)) ∧
      sphereBarycentricEval .eq f (sphLonNode .eq 6 1) (sphLatNode .eq 3 1) ≠
        sphereBarycentricEval .eq f (sphLonNode .eq 6 5) (sphLatNode .eq 3 1) := by
  intro f
  have hf_pull : f = fun (j : Fin 3) (k : Fin (2 * 6)) ↦
      DoubleFourierSphere.sphPullback sphereTestFunSphere2
        (sphLonNode .eq 6 k) (sphLatNode .eq 3 j) := by
    ext j k; exact (congrFun (congrFun sphPullback_sphereTestFunSphere2 _) _).symm
  have hthm := thm_bmc_sphere_eq_of_continuousMap (by omega : 1 ≤ 6) (by omega : 2 ≤ 3)
    sphereTestFunSphere2
  rw [← hf_pull] at hthm
  have hinterp : ∀ (j : Fin 3) (k : Fin (2 * 6)),
      sphereBarycentricEval .eq f (sphLonNode .eq 6 k) (sphLatNode .eq 3 j) =
        sphereTestFun (sphLonNode .eq 6 k) (sphLatNode .eq 3 j) := by
    intro j k
    refine sphereBarycentricEval_grid_node .eq (by omega) (by omega) f j k fun _ hsin i ↦ ?_
    rw [hf_pull]; fin_cases j <;> dsimp only
    · simp [sphEqLatNode_def]
    · exfalso; have h1 : sphLatNode .eq 3 ⟨1, by omega⟩ = Real.pi / 2 := by
        simp [sphLatNode_eq, sphEqLatNode_def]
      rw [h1, Real.sin_pi_div_two] at hsin; exact one_ne_zero hsin
    · simp [sphEqLatNode_def]
  refine ⟨hthm.1, hthm.2, hinterp, ?_⟩
  rw [hinterp 1 1, hinterp 1 5]
  have hlon1 : sphLonNode .eq 6 1 = Real.pi / 6 := by
    simp [sphLonNode_def, Trigonometric.equispacedTwoPiNode_def]
  have hlon5 : sphLonNode .eq 6 5 = 5 * Real.pi / 6 := by
    simp [sphLonNode_def, Trigonometric.equispacedTwoPiNode_def]; ring
  have hlat1 : sphLatNode .eq 3 1 = Real.pi / 2 := by simp [sphLatNode_eq, sphEqLatNode_def]
  rw [hlon1, hlon5, hlat1, sphereTestFun_def, sphereTestFun_def]
  have hcos56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsin56 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  simp only [Real.cos_pi_div_six, Real.sin_pi_div_six, hcos56, hsin56, Real.sin_pi_div_two,
    Real.cos_pi_div_two, mul_zero, Real.sin_zero, add_zero, mul_one, ne_eq, Complex.ofReal_inj]
  have hper1 : Real.cos (1 + 8 * Real.pi * (Real.sqrt 3 / 2 + 1 / 2)) =
      Real.cos (1 + 4 * Real.sqrt 3 * Real.pi) := by
    have hang : 1 + 8 * Real.pi * (Real.sqrt 3 / 2 + 1 / 2) =
        (1 + 4 * Real.sqrt 3 * Real.pi) + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [hang, Real.cos_add_int_mul_two_pi]
  have hper2 : Real.cos (1 + 8 * Real.pi * (-(Real.sqrt 3 / 2) + 1 / 2)) =
      Real.cos (1 - 4 * Real.sqrt 3 * Real.pi) := by
    have hang : 1 + 8 * Real.pi * (-(Real.sqrt 3 / 2) + 1 / 2) =
        (1 - 4 * Real.sqrt 3 * Real.pi) + (2 : ℤ) * (2 * Real.pi) := by ring
    rw [hang, Real.cos_add_int_mul_two_pi]
  rw [hper1, hper2]
  intro hcos_eq
  have hsub : Real.cos (1 + 4 * Real.sqrt 3 * Real.pi) -
      Real.cos (1 - 4 * Real.sqrt 3 * Real.pi) = 0 := sub_eq_zero.mpr hcos_eq
  rw [Real.cos_sub_cos] at hsub
  have havg : (1 + 4 * Real.sqrt 3 * Real.pi + (1 - 4 * Real.sqrt 3 * Real.pi)) / 2 = 1 := by ring
  have hdiff : (1 + 4 * Real.sqrt 3 * Real.pi - (1 - 4 * Real.sqrt 3 * Real.pi)) / 2 =
      4 * Real.sqrt 3 * Real.pi := by ring
  rw [havg, hdiff] at hsub
  rcases mul_eq_zero.mp hsub with h1 | hsin_sq3
  · rcases mul_eq_zero.mp h1 with h2 | hsin1
    · norm_num at h2
    · rw [Real.sin_eq_zero_iff] at hsin1; obtain ⟨z, hz⟩ := hsin1
      have hz_ne : z ≠ 0 := by rintro rfl; simp at hz
      have habs : |(z : ℝ)| * Real.pi = 1 := by
        have h := congrArg abs hz; rw [abs_mul, abs_of_pos Real.pi_pos] at h; simpa using h
      have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
        have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne; exact_mod_cast this
      nlinarith [Real.two_le_pi]
  · rw [Real.sin_eq_zero_iff] at hsin_sq3; obtain ⟨z, hz⟩ := hsin_sq3
    have hz_eq : (z : ℝ) = 4 * Real.sqrt 3 := mul_right_cancel₀ Real.pi_ne_zero hz
    have hsq : ((z : ℤ) ^ 2 : ℝ) = 48 := by
      rw [hz_eq]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hsq_int : z ^ 2 = 48 := by exact_mod_cast hsq
    have hle6 : z ≤ 6 := by nlinarith
    have hge6 : -6 ≤ z := by nlinarith
    interval_cases z <;> omega

end TestFunction

end Papers.arxiv_2410_05439.SphereBarycentric
