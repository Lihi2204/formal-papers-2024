module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Ahmadi, Grigoriy Blekherman, Pablo
   A. Parrilo, "Convex Ternary Quartics Are SOS-Convex", arXiv:2404.14440,
   https://arxiv.org/abs/2404.14440, DOI: https://doi.org/10.1137/24m1655834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.HessianForm

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Face Dimensions and Hessian-Kernel Subspaces for Convex Ternary Quartics

This module formalizes the face-dimension and Hessian-kernel subspace results from Section 3.1
(`\subsection{Reduction}`) of Amir Ali Ahmadi, Grigoriy Blekherman, and Pablo A. Parrilo,
*Convex Ternary Quartics Are SOS-Convex* (`arXiv:2404.14440`,
`ternary_quartics_sosconvex.tex`), inside namespace
`Papers.arxiv_2404_14440`:

1. **Faces and Hessian-kernel subspaces**: exposed faces `faceAt`, `faceU1`, and `faceTab`,
   together with the linear kernel subspaces `subspaceAt`, `subspaceU1`, and `subspaceL`
   and the PSD Hessian kernel lemma `psd_hessian_mulVec_eq_zero`.
2. **Dimension of $F_{\mathbf{u}_1}$**: exact characterization of
   `subspaceU1` by vanishing of the five monomials $x_1^3 x_2$, $x_1^2 x_2^2$,
   $x_1^2 x_2 x_3$, $x_1 x_2^3$, $x_1 x_2^2 x_3$, computation `finrank ℝ subspaceU1 = 10`,
   explicit SOS-convex generators (`polyF0`, fourth powers, and `polyPStar`) spanning
   `subspaceU1`, and `finrank ℝ (span faceU1) = 10`.
3. **Differential operators and dimension of $L_{a,b}$ / $T_{a,b}$**:
   directional derivative `dirDeriv`, constant-coefficient differential operator `diffOp`,
   equivalence of `H_g(u) *ᵥ v = 0` with `diffOp (linForm u ^ 2 * linForm v) g = 0`, apolar
   inner product on ternary quartics, `finrank ℝ (subspaceL a b) = 5`, and
   `finrank ℝ (span (faceTab a b)) ≤ 5` whenever `a ≠ 0 ∨ b ≠ 0`.
4. **Source discrepancy counterexamples**: compiling witnesses
   `erratum_subspaceL_two_conditions_counterexample` and
   `erratum_dimFu1_f_extra_zero_counterexample`.

## Main declarations

* `Papers.arxiv_2404_14440.faceAt`, `Papers.arxiv_2404_14440.faceU1`,
  `Papers.arxiv_2404_14440.faceTab`, `Papers.arxiv_2404_14440.subspaceAt`,
  `Papers.arxiv_2404_14440.subspaceU1`, `Papers.arxiv_2404_14440.subspaceL`.
* `Papers.arxiv_2404_14440.psd_hessian_mulVec_eq_zero`,
  `Papers.arxiv_2404_14440.faceAt_subset_subspaceAt`,
  `Papers.arxiv_2404_14440.mem_subspaceU1_iff_coeff_eq_zero`,
  `Papers.arxiv_2404_14440.finrank_subspaceU1`, `Papers.arxiv_2404_14440.polyF0`,
  `Papers.arxiv_2404_14440.polyF0_mem_faceU1`,
  `Papers.arxiv_2404_14440.span_faceU1_eq_subspaceU1`,
  `Papers.arxiv_2404_14440.finrank_span_faceU1`.
* `Papers.arxiv_2404_14440.linForm`, `Papers.arxiv_2404_14440.dirDeriv`,
  `Papers.arxiv_2404_14440.diffOp`,
  `Papers.arxiv_2404_14440.mulVec_hessianMatrix_eq_zero_iff_diffOp`,
  `Papers.arxiv_2404_14440.finrank_subspaceL`,
  `Papers.arxiv_2404_14440.finrank_span_faceTab_le`.
* `Papers.arxiv_2404_14440.erratum_subspaceL_two_conditions_counterexample`,
  `Papers.arxiv_2404_14440.erratum_dimFu1_f_extra_zero_counterexample`.

## Source correspondence

* Section 3.1 (`ternary_quartics_sosconvex.tex`, lines 886–934):
  - Faces $F_{\mathbf{u}}$, $F_{\mathbf{u}_1}$, $T_{a,b}$ and subspaces $L_{\mathbf{u}_1}$,
    $L_{a,b}$ (line 895): `faceAt`, `faceU1`, `faceTab`, `subspaceU1`, `subspaceL`.
  - `\label{lem:dimFu1}` (lines 899–910): `psd_hessian_mulVec_eq_zero`,
    `mem_subspaceU1_iff_coeff_eq_zero`, `finrank_subspaceU1`, `polyF0_mem_faceU1`,
    `span_faceU1_eq_subspaceU1`, `finrank_span_faceU1`.
  - `\label{lem:dimcount}` (lines 912–934): `dirDeriv`, `diffOp`,
    `mulVec_hessianMatrix_eq_zero_iff_diffOp`, `finrank_subspaceL`, `finrank_span_faceTab_le`.

## Formalization Notes

* Line 895 defines $L_{a,b}$ by $H_g(\mathbf{e}_1) \cdot \mathbf{e}_2 = H_g(\mathbf{e}_3)
  \cdot \mathbf{d} = 0$, omitting the symmetric kernel conditions $H_g(\mathbf{e}_2) \cdot
  \mathbf{e}_1 = H_g(\mathbf{d}) \cdot \mathbf{e}_3 = 0$ which are proved from PSD Hessians and
  used in `\label{lem:dimFu1}` (line 903) and `\label{lem:dimcount}` (line 922) to obtain 10
  independent equations and $\dim L_{a,b} = 5$. `subspaceL` includes all four kernel conditions,
  and `erratum_subspaceL_two_conditions_counterexample` shows that `X 0 * X 1 ^ 3` satisfies the
  literal two-condition system yet lies outside `subspaceL a b`.
* Line 906 states that $h_f$ for $f = (x_1+x_3)^4+(x_2+x_3)^4+(2x_1+x_3)^4+(2x_2+x_3)^4$ is
  strictly positive on $\mathbb{S}^2 \times \mathbb{S}^2$ outside $\mathbf{u}_1$, whereas it also
  vanishes at the normalized pair $\mathbf{x} = (-1,-1,1)/\sqrt{3}$, $\mathbf{y} =
  (-1,-1,2)/\sqrt{6}$ (`erratum_dimFu1_f_extra_zero_counterexample`). Our proof of
  `span_faceU1_eq_subspaceU1` uses explicit fourth-power generators and `polyPStar` (built from
  `polyF0`, whose Hessian form vanishes exclusively at $(\pm \mathbf{e}_0, \pm \mathbf{e}_1)$ and
  $(\pm \mathbf{e}_1, \pm \mathbf{e}_0)$ on $\mathbb{S}^2 \times \mathbb{S}^2$).
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2404_14440

/-! ### Section 1: Faces and Hessian-kernel subspaces -/

section FacesAndSubspaces

/-- The exposed face $F_{(u, v)}$ of `convexFormCone (Fin 3) 4` consisting of convex ternary
quartic forms whose Hessian form vanishes at `(u, v)`. -/
noncomputable def faceAt (u v : Fin 3 → ℝ) :
    PointedCone ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) where
  carrier := {p ∈ convexFormCone (Fin 3) 4 | eval (Sum.elim u v) (hessianForm p.1) = 0}
  zero_mem' := ⟨(convexFormCone (Fin 3) 4).zero_mem, by simp⟩
  add_mem' {p q} hp hq := ⟨(convexFormCone (Fin 3) 4).add_mem hp.1 hq.1, by
    change eval (Sum.elim u v) (hessianForm (p.1 + q.1)) = 0
    rw [hessianForm_add, map_add, hp.2, hq.2, add_zero]⟩
  smul_mem' c {p} hp := ⟨Submodule.smul_mem (convexFormCone (Fin 3) 4) c hp.1, by
    change eval (Sum.elim u v) (hessianForm (c • p).1) = 0
    rw [Submodule.coe_smul_of_tower]
    change eval (Sum.elim u v) (hessianForm ((c : ℝ) • p.1)) = 0
    rw [hessianForm_smul, smul_eq_C_mul, map_mul, eval_C, hp.2, mul_zero]⟩

/-- Definitional formula for `Papers.arxiv_2404_14440.faceAt`. -/
theorem faceAt_def (u v : Fin 3 → ℝ) :
    (faceAt u v : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) =
      {p ∈ convexFormCone (Fin 3) 4 | eval (Sum.elim u v) (hessianForm p.1) = 0} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2404_14440.faceAt`. -/
@[simp, grind =]
theorem mem_faceAt_iff {u v : Fin 3 → ℝ} {p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    p ∈ faceAt u v ↔ p ∈ convexFormCone (Fin 3) 4 ∧ eval (Sum.elim u v) (hessianForm p.1) = 0 :=
  Iff.rfl

/-- Every face `faceAt u v` is contained in `convexFormCone (Fin 3) 4`. -/
theorem faceAt_le_convexFormCone (u v : Fin 3 → ℝ) :
    faceAt u v ≤ convexFormCone (Fin 3) 4 := fun _ hp ↦ hp.1

/-- Quartic factor-swap symmetry of `faceAt`: `faceAt v u = faceAt u v`. -/
theorem faceAt_symm (u v : Fin 3 → ℝ) : faceAt v u = faceAt u v := by
  ext p
  simp only [mem_faceAt_iff, and_congr_right_iff]
  intro _
  have hswap := congrArg (eval (Sum.elim u v))
    (factorSwapAlgEquiv_hessianForm_of_isHomogeneous_four p.2)
  rw [eval_factorSwapAlgEquiv] at hswap
  rw [hswap]

/-- Scaling invariance of `faceAt` in nonzero directions. -/
theorem faceAt_smul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (u v : Fin 3 → ℝ) :
    faceAt (r • u) (s • v) = faceAt u v := by
  ext p
  simp only [mem_faceAt_iff, and_congr_right_iff]
  intro _
  have hb : IsBihomogeneous 2 2 (hessianForm p.1) :=
    isBihomogeneous_hessianForm_of_isHomogeneous (by norm_num) p.2
  rw [hb.eval_smul]
  have hrs : r ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hs)
  simp [hrs]

/-- The face $F_{\mathbf{u}_1}$ of convex ternary quartics whose Hessian form vanishes at
$\mathbf{u}_1 = (\mathbf{e}_0, \mathbf{e}_1)$. -/
noncomputable def faceU1 : PointedCone ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) :=
  faceAt (Pi.single 0 1) (Pi.single 1 1)

/-- Definitional formula for `Papers.arxiv_2404_14440.faceU1`. -/
theorem faceU1_def : faceU1 = faceAt (Pi.single 0 1) (Pi.single 1 1) := rfl

/-- Membership characterization for `Papers.arxiv_2404_14440.faceU1`. -/
@[simp, grind =]
theorem mem_faceU1_iff {p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    p ∈ faceU1 ↔ p ∈ convexFormCone (Fin 3) 4 ∧
      eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)) (hessianForm p.1) = 0 := Iff.rfl

/-- `faceU1` is contained in `convexFormCone (Fin 3) 4`. -/
theorem faceU1_le_convexFormCone : faceU1 ≤ convexFormCone (Fin 3) 4 :=
  faceAt_le_convexFormCone _ _

/-- The face $T_{a, b} = F_{\mathbf{u}_1} \cap F_{\mathbf{u}_2}$ of convex ternary quartics
whose Hessian form vanishes at $\mathbf{u}_1 = (\mathbf{e}_0, \mathbf{e}_1)$ and
$\mathbf{u}_2 = (\mathbf{e}_2, [a, b, 1])$. -/
noncomputable def faceTab (a b : ℝ) :
    PointedCone ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) :=
  faceU1 ⊓ faceAt (Pi.single 2 1) ![a, b, 1]

/-- Definitional formula for `Papers.arxiv_2404_14440.faceTab`. -/
theorem faceTab_def (a b : ℝ) : faceTab a b = faceU1 ⊓ faceAt (Pi.single 2 1) ![a, b, 1] := rfl

/-- Membership characterization for `Papers.arxiv_2404_14440.faceTab`. -/
@[simp, grind =]
theorem mem_faceTab_iff {a b : ℝ} {p : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    p ∈ faceTab a b ↔ p ∈ faceU1 ∧
      eval (Sum.elim (Pi.single 2 1) ![a, b, 1]) (hessianForm p.1) = 0 := by
  simp only [faceTab_def, Submodule.mem_inf, mem_faceAt_iff]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩⟩

/-- `faceTab a b` is contained in `faceU1`. -/
theorem faceTab_le_faceU1 (a b : ℝ) : faceTab a b ≤ faceU1 := inf_le_left

/-- `faceTab a b` is contained in `convexFormCone (Fin 3) 4`. -/
theorem faceTab_le_convexFormCone (a b : ℝ) : faceTab a b ≤ convexFormCone (Fin 3) 4 :=
  (faceTab_le_faceU1 a b).trans faceU1_le_convexFormCone

/-- The linear subspace of ternary quartics `g` satisfying both kernel equations
`H_g(u) *ᵥ v = 0` and `H_g(v) *ᵥ u = 0`. -/
noncomputable def subspaceAt (u v : Fin 3 → ℝ) :
    Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) where
  carrier := {g | ((hessianMatrix g.1).map (eval u)) *ᵥ v = 0 ∧
    ((hessianMatrix g.1).map (eval v)) *ᵥ u = 0}
  zero_mem' := by simp
  add_mem' {g₁ g₂} h₁ h₂ := by
    change ((hessianMatrix (g₁.1 + g₂.1)).map (eval u)) *ᵥ v = 0 ∧
      ((hessianMatrix (g₁.1 + g₂.1)).map (eval v)) *ᵥ u = 0
    have hmap : ∀ w, (hessianMatrix (g₁.1 + g₂.1)).map (eval w) =
        (hessianMatrix g₁.1).map (eval w) + (hessianMatrix g₂.1).map (eval w) :=
      fun w ↦ by ext i j; simp
    rw [hmap u, hmap v, Matrix.add_mulVec, Matrix.add_mulVec, h₁.1, h₂.1, h₁.2, h₂.2, add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' c {g} hg := by
    change ((hessianMatrix (c • g.1)).map (eval u)) *ᵥ v = 0 ∧
      ((hessianMatrix (c • g.1)).map (eval v)) *ᵥ u = 0
    have hmap : ∀ w, (hessianMatrix (c • g.1)).map (eval w) =
        c • (hessianMatrix g.1).map (eval w) := fun w ↦ by ext i j; simp [smul_eq_mul]
    rw [hmap u, hmap v, Matrix.smul_mulVec, Matrix.smul_mulVec, hg.1, hg.2, smul_zero]
    exact ⟨rfl, rfl⟩

/-- Definitional formula for `Papers.arxiv_2404_14440.subspaceAt`. -/
theorem subspaceAt_def (u v : Fin 3 → ℝ) :
    (subspaceAt u v : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) =
      {g | ((hessianMatrix g.1).map (eval u)) *ᵥ v = 0 ∧
        ((hessianMatrix g.1).map (eval v)) *ᵥ u = 0} := rfl

/-- Membership characterization for `Papers.arxiv_2404_14440.subspaceAt`. -/
@[simp, grind =]
theorem mem_subspaceAt_iff {u v : Fin 3 → ℝ}
    {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    g ∈ subspaceAt u v ↔ ((hessianMatrix g.1).map (eval u)) *ᵥ v = 0 ∧
      ((hessianMatrix g.1).map (eval v)) *ᵥ u = 0 := Iff.rfl

/-- Symmetry of `subspaceAt`: `subspaceAt v u = subspaceAt u v`. -/
theorem subspaceAt_symm (u v : Fin 3 → ℝ) : subspaceAt v u = subspaceAt u v := by
  ext g; simp only [mem_subspaceAt_iff]; exact and_comm

/-- The 10-dimensional linear subspace containing `faceU1`:
`H_g(e₀) *ᵥ e₁ = 0` and `H_g(e₁) *ᵥ e₀ = 0`. -/
noncomputable def subspaceU1 :
    Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) :=
  subspaceAt (Pi.single 0 1) (Pi.single 1 1)

/-- Definitional formula for `Papers.arxiv_2404_14440.subspaceU1`. -/
theorem subspaceU1_def : subspaceU1 = subspaceAt (Pi.single 0 1) (Pi.single 1 1) := rfl

/-- Membership characterization for `Papers.arxiv_2404_14440.subspaceU1`. -/
@[simp, grind =]
theorem mem_subspaceU1_iff {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    g ∈ subspaceU1 ↔
      ((hessianMatrix g.1).map (eval (Pi.single 0 1))) *ᵥ Pi.single 1 1 = 0 ∧
      ((hessianMatrix g.1).map (eval (Pi.single 1 1))) *ᵥ Pi.single 0 1 = 0 := Iff.rfl

/-- The linear subspace $L_{a,b}$ of ternary quartics containing $T_{a,b}$, cut out by
`H_g(e₀) *ᵥ e₁ = 0`, `H_g(e₁) *ᵥ e₀ = 0`, `H_g(e₂) *ᵥ [a, b, 1] = 0`, and
`H_g([a, b, 1]) *ᵥ e₂ = 0`. -/
noncomputable def subspaceL (a b : ℝ) :
    Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) :=
  subspaceU1 ⊓ subspaceAt (Pi.single 2 1) ![a, b, 1]

/-- Definitional formula for `Papers.arxiv_2404_14440.subspaceL`. -/
theorem subspaceL_def (a b : ℝ) :
    subspaceL a b = subspaceU1 ⊓ subspaceAt (Pi.single 2 1) ![a, b, 1] := rfl

/-- Membership characterization for `Papers.arxiv_2404_14440.subspaceL`. -/
@[simp, grind =]
theorem mem_subspaceL_iff {a b : ℝ} {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    g ∈ subspaceL a b ↔ g ∈ subspaceU1 ∧
      ((hessianMatrix g.1).map (eval (Pi.single 2 1))) *ᵥ ![a, b, 1] = 0 ∧
      ((hessianMatrix g.1).map (eval ![a, b, 1])) *ᵥ Pi.single 2 1 = 0 := Iff.rfl

/-- **PSD Hessian Kernel Lemma**: if `H` is a real positive semidefinite matrix and
`y ⬝ᵥ (H *ᵥ y) = 0`, then `H *ᵥ y = 0`. -/
theorem psd_hessian_mulVec_eq_zero {σ : Type*} [Fintype σ] {H : Matrix σ σ ℝ}
    (hH : H.PosSemidef) {y : σ → ℝ} (hy : dotProduct y (H *ᵥ y) = 0) : H *ᵥ y = 0 := by
  rw [← star_trivial y] at hy; exact hH.dotProduct_mulVec_zero_iff.mp hy

/-- Every form in `faceAt u v` lies in `subspaceAt u v`. -/
theorem faceAt_subset_subspaceAt {u v : Fin 3 → ℝ}
    {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} (hg : g ∈ faceAt u v) :
    g ∈ subspaceAt u v := by
  have hpsd := (convexOn_iff_forall_posSemidef_hessianMatrix_eval g.1).mp hg.1
  have huv : dotProduct v (((hessianMatrix g.1).map (eval u)) *ᵥ v) = 0 := by
    rw [← eval_hessianForm_eq_dotProduct_mulVec]; exact hg.2
  have hvu_face : g ∈ faceAt v u := by rwa [faceAt_symm]
  have hvu : dotProduct u (((hessianMatrix g.1).map (eval v)) *ᵥ u) = 0 := by
    rw [← eval_hessianForm_eq_dotProduct_mulVec]; exact hvu_face.2
  exact ⟨psd_hessian_mulVec_eq_zero (hpsd u) huv, psd_hessian_mulVec_eq_zero (hpsd v) hvu⟩

/-- The linear span of `faceAt u v` is contained in `subspaceAt u v`. -/
theorem span_faceAt_le_subspaceAt (u v : Fin 3 → ℝ) :
    Submodule.span ℝ (faceAt u v : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) ≤
      subspaceAt u v := Submodule.span_le.mpr fun _ hg ↦ faceAt_subset_subspaceAt hg

/-- The linear span of `faceU1` is contained in `subspaceU1`. -/
theorem span_faceU1_le_subspaceU1 :
    Submodule.span ℝ (faceU1 : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) ≤
      subspaceU1 := span_faceAt_le_subspaceAt _ _

/-- The linear span of `faceTab a b` is contained in `subspaceL a b`. -/
theorem span_faceTab_le_subspaceL (a b : ℝ) :
    Submodule.span ℝ (faceTab a b : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) ≤
      subspaceL a b :=
  Submodule.span_le.mpr fun _ hg ↦
    ⟨faceAt_subset_subspaceAt ((mem_faceTab_iff.mp hg).1),
      faceAt_subset_subspaceAt ⟨(mem_faceTab_iff.mp hg).1.1, (mem_faceTab_iff.mp hg).2⟩⟩

end FacesAndSubspaces

/-! ### Section 2: Dimension of $F_{\mathbf{u}_1}$ (Lemma `lem:dimFu1`) -/

section DimensionFu1

private noncomputable def exp310 : Fin 3 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1
private noncomputable def exp220 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
private noncomputable def exp211 : Fin 3 →₀ ℕ :=
  Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1
private noncomputable def exp130 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 3
private noncomputable def exp121 : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1

private lemma exp_degrees :
    exp310.degree = 4 ∧ exp220.degree = 4 ∧ exp211.degree = 4 ∧
      exp130.degree = 4 ∧ exp121.degree = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
      simp [exp310, exp220, exp211, exp130, exp121]

private lemma mulVec_e_single_coeff {g : MvPolynomial (Fin 3) ℝ} (hg : g.IsHomogeneous 4)
    (i j k : Fin 3) :
    (((hessianMatrix g).map (eval (Pi.single i 1))) *ᵥ Pi.single j 1) k =
      g.coeff (Finsupp.single i 2 + Finsupp.single k 1 + Finsupp.single j 1) *
        (((Finsupp.single i 2 + Finsupp.single k 1 : Fin 3 →₀ ℕ) j : ℝ) + 1) *
        ((Finsupp.single i (2 : ℕ) k : ℝ) + 1) := by
  classical
  have hq : (pderiv k (pderiv j g)).IsHomogeneous 2 := by
    simpa using (hg.pderiv (i := j)).pderiv (i := k)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one, ← hq.coeff_single_eq_eval i, coeff_pderiv, add_assoc]
  · intro b _ hbj; simp [hbj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact monomial characterization of `subspaceU1`: a homogeneous ternary quartic lies in
`subspaceU1` iff its coefficients on $x_0^3 x_1$, $x_0^2 x_1^2$, $x_0^2 x_1 x_2$, $x_0 x_1^3$,
and $x_0 x_1^2 x_2$ all vanish. -/
theorem mem_subspaceU1_iff_coeff_eq_zero
    {g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4} :
    g ∈ subspaceU1 ↔
      g.1.coeff (Finsupp.single 0 3 + Finsupp.single 1 1) = 0 ∧
      g.1.coeff (Finsupp.single 0 2 + Finsupp.single 1 2) = 0 ∧
      g.1.coeff (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1) = 0 ∧
      g.1.coeff (Finsupp.single 0 1 + Finsupp.single 1 3) = 0 ∧
      g.1.coeff (Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1) = 0 := by
  have hex : ∀ {i j k : Fin 3} {e : Fin 3 →₀ ℕ} {c : ℝ},
      Finsupp.single i 2 + Finsupp.single k 1 + Finsupp.single j 1 = e →
      (((Finsupp.single i 2 + Finsupp.single k 1 : Fin 3 →₀ ℕ) j : ℝ) + 1) *
        ((Finsupp.single i (2 : ℕ) k : ℝ) + 1) = c →
      (((hessianMatrix g.1).map (eval (Pi.single i 1))) *ᵥ Pi.single j 1) k = c * g.1.coeff e :=
    fun h1 h2 ↦ by rw [mulVec_e_single_coeff g.2, h1, mul_assoc, h2, mul_comm]
  have hc00 := hex (i := 0) (j := 1) (k := 0) (e := exp310) (c := 3)
    (by ext i; fin_cases i <;> simp [exp310]) (by simp; norm_num)
  have hc01 := hex (i := 0) (j := 1) (k := 1) (e := exp220) (c := 2)
    (by ext i; fin_cases i <;> simp [exp220]) (by simp; norm_num)
  have hc02 := hex (i := 0) (j := 1) (k := 2) (e := exp211) (c := 1)
    (by ext i; fin_cases i <;> simp [exp211]) (by simp)
  have hc10 := hex (i := 1) (j := 0) (k := 0) (e := exp220) (c := 2)
    (by ext i; fin_cases i <;> simp [exp220]) (by simp; norm_num)
  have hc11 := hex (i := 1) (j := 0) (k := 1) (e := exp130) (c := 3)
    (by ext i; fin_cases i <;> simp [exp130]) (by simp; norm_num)
  have hc12 := hex (i := 1) (j := 0) (k := 2) (e := exp121) (c := 1)
    (by ext i; fin_cases i <;> simp [exp121]) (by simp)
  simp only [mem_subspaceU1_iff, _root_.funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.zero_apply,
    hc00, hc01, hc02, hc10, hc11, hc12, one_mul, exp310, exp220, exp211, exp130, exp121]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, ⟨_, h5, h6⟩⟩ ↦ ⟨by linarith, by linarith, h3, by linarith, h6⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨by linarith, by linarith, h3⟩, ⟨by linarith, by linarith, h5⟩⟩⟩

private lemma finrank_ambient_quartics :
    Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) = 15 := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  decide

/-- The subspace `subspaceU1` has dimension `10`. -/
theorem finrank_subspaceU1 : Module.finrank ℝ subspaceU1 = 10 := by
  let L : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun g ↦ ![g.1.coeff exp310, g.1.coeff exp220, g.1.coeff exp211,
        g.1.coeff exp130, g.1.coeff exp121]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp }
  have hker : LinearMap.ker L = subspaceU1 := by
    ext g
    simp only [LinearMap.mem_ker, _root_.funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero,
      and_true, Pi.zero_apply, mem_subspaceU1_iff_coeff_eq_zero, L, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.isValue]
    rfl
  have hsurj : Function.Surjective L := by
    have hd := exp_degrees
    let m : Fin 5 → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
      ![⟨monomial exp310 1, isHomogeneous_monomial 1 hd.1⟩,
        ⟨monomial exp220 1, isHomogeneous_monomial 1 hd.2.1⟩,
        ⟨monomial exp211 1, isHomogeneous_monomial 1 hd.2.2.1⟩,
        ⟨monomial exp130 1, isHomogeneous_monomial 1 hd.2.2.2.1⟩,
        ⟨monomial exp121 1, isHomogeneous_monomial 1 hd.2.2.2.2⟩]
    have hL_basis : ∀ i j : Fin 5, L (m j) i = if i = j then 1 else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [L, m, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ,
          exp310, exp220, exp211, exp130, exp121]
    intro y
    refine ⟨∑ j : Fin 5, y j • m j, ?_⟩
    ext i
    simp [map_sum, map_smul, hL_basis]
  have hrk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker,
    finrank_ambient_quartics] at hrk
  omega

private lemma isHomogeneous_fourthPower (a b c : ℝ) :
    ((C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4).IsHomogeneous 4 := by
  have h1 : (C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
    (((isHomogeneous_X ℝ (0 : Fin 3)).C_mul a).add
      ((isHomogeneous_X ℝ (1 : Fin 3)).C_mul b)).add ((isHomogeneous_X ℝ (2 : Fin 3)).C_mul c)
  simpa using h1.pow 4

private lemma hessianForm_fourthPower (v : Fin 3 → ℝ) :
    let l : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, C (v i) * X i
    hessianForm (l ^ 4) =
      (12 : ℝ) • (l.rename Sum.inl * ∑ i : Fin 3, C (v i) * X (Sum.inr i)) ^ 2 := by
  classical
  intro l
  have hpd : ∀ i : Fin 3, pderiv i l = C (v i) := fun i ↦ by
    simp only [l, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hpd4 : ∀ i j : Fin 3, pderiv i (pderiv j (l ^ 4)) = C (12 * v i * v j) * l ^ 2 :=
    fun i j ↦ by
      rw [pderiv_pow, hpd j, show (4 - 1 : ℕ) = 3 by rfl]
      rw [show (↑(4 : ℕ) : MvPolynomial (Fin 3) ℝ) * l ^ 3 * C (v j) = C (4 * v j) * l ^ 3 by
        push_cast; rw [map_mul, map_ofNat]; ring]
      rw [pderiv_C_mul, pderiv_pow, hpd i]
      simp only [show (3 - 1 : ℕ) = 2 by rfl, Nat.cast_ofNat, map_mul]
      have hc : C (4 : ℝ) * C (v j) * (3 : MvPolynomial (Fin 3) ℝ) * C (v i) =
          C (12 * v i * v j) := by
        rw [show (3 : MvPolynomial (Fin 3) ℝ) = C 3 from rfl]
        simp only [← map_mul]; ring_nf
      calc C 4 * C (v j) * (3 * l ^ 2 * C (v i))
          = (C 4 * C (v j) * 3 * C (v i)) * l ^ 2 := by ring
        _ = C 12 * C (v i) * C (v j) * l ^ 2 := by rw [hc]; simp only [map_mul]
  rw [hessianForm_def]
  simp_rw [hpd4, map_mul, rename_C, map_pow]
  have hrhs : (12 : ℝ) • (l.rename Sum.inl * ∑ i : Fin 3, C (v i) * X (Sum.inr i)) ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        C 12 * C (v i) * C (v j) * l.rename Sum.inl ^ 2 * X (Sum.inr i) * X (Sum.inr j) := by
    rw [mul_pow, sq (∑ i : Fin 3, C (v i) * X (Sum.inr i)), Finset.sum_mul, smul_eq_C_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hrhs.symm

private lemma isSOSConvex_fourthPower (v : Fin 3 → ℝ) :
    IsSOSConvex ((∑ i : Fin 3, C (v i) * X i : MvPolynomial (Fin 3) ℝ) ^ 4) := by
  rw [isSOSConvex_iff_isSumSq_hessianForm, hessianForm_fourthPower]
  have h12 : (12 : ℝ) = Real.sqrt 12 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  rw [smul_eq_C_mul, h12, map_pow, ← mul_pow]
  exact (IsSquare.sq _).isSumSq

private lemma fourthPower_mem_faceU1 {a b c : ℝ} (hab : a = 0 ∨ b = 0) :
    (⟨(C a * X 0 + C b * X 1 + C c * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4,
      isHomogeneous_fourthPower a b c⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) ∈
      faceU1 := by
  let l : MvPolynomial (Fin 3) ℝ := C a * X 0 + C b * X 1 + C c * X 2
  let v : Fin 3 → ℝ := ![a, b, c]
  have hl : l = ∑ i : Fin 3, C (v i) * X i := by simp [l, v, Fin.sum_univ_three, add_assoc]
  have hsos : IsSOSConvex (l ^ 4) := by rw [hl]; exact isSOSConvex_fourthPower v
  refine ⟨hsos.convexOn, ?_⟩
  change eval (Sum.elim (Pi.single 0 1) (Pi.single 1 1)) (hessianForm (l ^ 4)) = 0
  rw [hl, hessianForm_fourthPower v]
  simp only [smul_eq_C_mul, map_mul, map_pow, eval_C, eval_rename, eval_sum, eval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have hzero : (∑ i : Fin 3, v i * (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) i) *
      (∑ i : Fin 3, v i * (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) i) = 0 := by
    simp only [Fin.sum_univ_three, Pi.single_apply, Fin.isValue, v]
    rcases hab with rfl | rfl <;> norm_num
  rw [hzero]; norm_num

/-- Explicit SOS-convex ternary quartic form in `faceU1` whose Hessian form vanishes exclusively
at `(± e₀, ± e₁)` and `(± e₁, ± e₀)` on `S² × S²`. -/
noncomputable def polyF0 : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + (X 0 + X 2) ^ 4 + (X 0 - X 2) ^ 4 +
    (X 1 + X 2) ^ 4 + (X 1 - X 2) ^ 4

/-- Definitional formula for `Papers.arxiv_2404_14440.polyF0`. -/
theorem polyF0_def :
    polyF0 = X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + (X 0 + X 2) ^ 4 + (X 0 - X 2) ^ 4 +
      (X 1 + X 2) ^ 4 + (X 1 - X 2) ^ 4 :=
  rfl

/-- `polyF0` is homogeneous of degree `4`. -/
theorem polyF0_isHomogeneous : polyF0.IsHomogeneous 4 := by
  have hx0 := isHomogeneous_X ℝ (0 : Fin 3); have hx1 := isHomogeneous_X ℝ (1 : Fin 3)
  have hx2 := isHomogeneous_X ℝ (2 : Fin 3)
  exact ((((((isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 4).add
    (isHomogeneous_X_pow (1 : Fin 3) 4)).add (isHomogeneous_X_pow (2 : Fin 3) 4)).add
    ((hx0.add hx2).pow 4)).add ((hx0.sub hx2).pow 4)).add
    ((hx1.add hx2).pow 4)).add ((hx1.sub hx2).pow 4)

/-- `polyF0` lies in the exposed face `faceU1`. -/
theorem polyF0_mem_faceU1 :
    (⟨polyF0, polyF0_isHomogeneous⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) ∈ faceU1 := by
  have h0 := fun t ↦ fourthPower_mem_faceU1 (a := 1) (b := 0) (c := t) (Or.inr rfl)
  have h1 := fun t ↦ fourthPower_mem_faceU1 (a := 0) (b := 1) (c := t) (Or.inl rfl)
  have h2 := fourthPower_mem_faceU1 (a := 0) (b := 0) (c := 1) (Or.inl rfl)
  have hsum := faceU1.add_mem (faceU1.add_mem (faceU1.add_mem (faceU1.add_mem
    (faceU1.add_mem (faceU1.add_mem (h0 0) (h1 0)) h2) (h0 1)) (h0 (-1))) (h1 1)) (h1 (-1))
  convert hsum using 1
  ext; simp [polyF0, sub_eq_add_neg]

private lemma eval_hessianForm_polyF0 (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) (hessianForm polyF0) =
      12 * ((x 0 * y 0) ^ 2 + (x 1 * y 1) ^ 2 + (x 2 * y 2) ^ 2 +
        2 * (x 0 * y 0 + x 2 * y 2) ^ 2 + 2 * (x 0 * y 2 + x 2 * y 0) ^ 2 +
        2 * (x 1 * y 1 + x 2 * y 2) ^ 2 + 2 * (x 1 * y 2 + x 2 * y 1) ^ 2) := by
  have hev4 : ∀ (v : Fin 3 → ℝ),
      eval (Sum.elim x y) (hessianForm ((∑ i : Fin 3, C (v i) * X i) ^ 4)) =
        12 * ((∑ i, v i * x i) * (∑ i, v i * y i)) ^ 2 := fun v ↦ by
    rw [hessianForm_fourthPower]
    simp [smul_eq_C_mul]
  have hf0_eq : polyF0 =
      (∑ i : Fin 3, C (![1, 0, 0] i) * X i) ^ 4 + (∑ i : Fin 3, C (![0, 1, 0] i) * X i) ^ 4 +
      (∑ i : Fin 3, C (![0, 0, 1] i) * X i) ^ 4 + (∑ i : Fin 3, C (![1, 0, 1] i) * X i) ^ 4 +
      (∑ i : Fin 3, C (![1, 0, -1] i) * X i) ^ 4 + (∑ i : Fin 3, C (![0, 1, 1] i) * X i) ^ 4 +
      (∑ i : Fin 3, C (![0, 1, -1] i) * X i) ^ 4 := by
    simp [polyF0, Fin.sum_univ_three, sub_eq_add_neg]
  rw [hf0_eq]
  simp only [hessianForm_add, map_add, hev4]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma eval_hessianForm_X0122 (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) (hessianForm (X 0 * X 1 * X 2 ^ 2)) =
      2 * (x 2 * y 0) * (x 2 * y 1) + 2 * (x 0 * y 2) * (x 1 * y 2) +
        4 * (x 2 * y 0) * (x 1 * y 2) + 4 * (x 0 * y 2) * (x 2 * y 1) := by
  let q : MvPolynomial (Fin 3) ℝ := X 0 * X 1 * X 2 ^ 2
  have hpd : ∀ i j : Fin 3, eval x (pderiv i (pderiv j q)) =
      if i = 0 ∧ j = 1 then x 2 ^ 2 else if i = 1 ∧ j = 0 then x 2 ^ 2
      else if i = 0 ∧ j = 2 then 2 * x 1 * x 2 else if i = 2 ∧ j = 0 then 2 * x 1 * x 2
      else if i = 1 ∧ j = 2 then 2 * x 0 * x 2 else if i = 2 ∧ j = 1 then 2 * x 0 * x 2
      else if i = 2 ∧ j = 2 then 2 * x 0 * x 1 else 0 := fun i j ↦ by
    have hq_eq : q = monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2) 1 := by
      simp only [q]
      rw [show (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 from rfl,
        show (X 1 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 1) 1 from rfl,
        X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    fin_cases i <;> fin_cases j <;>
      simp [hq_eq, pderiv_monomial, eval_monomial, Fin.prod_univ_three,
        Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] <;> ring
  change eval (Sum.elim x y) (hessianForm q) = _
  rw [eval_hessianForm]
  simp only [Fin.sum_univ_three, hpd, Fin.isValue]
  norm_num; ring

private noncomputable def polyPStar : MvPolynomial (Fin 3) ℝ :=
  (6 : ℝ) • polyF0 + (12 : ℝ) • (X 0 * X 1 * X 2 ^ 2)

private lemma polyPStar_isHomogeneous : polyPStar.IsHomogeneous 4 := by
  have hx : (X 0 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 := by
    simpa using ((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ (1 : Fin 3))).mul
      ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2)
  rw [polyPStar, smul_eq_C_mul, smul_eq_C_mul]
  exact (polyF0_isHomogeneous.C_mul 6).add (hx.C_mul 12)

private lemma polyPStar_mem_faceU1 :
    (⟨polyPStar, polyPStar_isHomogeneous⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) ∈
      faceU1 := by
  let S : Fin 10 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
    ![Real.sqrt 3 • (X (Sum.inl 0) * X (Sum.inr 0)),
      Real.sqrt 3 • (X (Sum.inl 1) * X (Sum.inr 1)),
      Real.sqrt 15 • (X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 2) * X (Sum.inr 2)),
      Real.sqrt 15 • (X (Sum.inl 1) * X (Sum.inr 1) + X (Sum.inl 2) * X (Sum.inr 2)),
      (3 : ℝ) • (X (Sum.inl 2) * X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 2)),
      (3 : ℝ) • (X (Sum.inl 2) * X (Sum.inr 1) + X (Sum.inl 1) * X (Sum.inr 2)),
      X (Sum.inl 2) * X (Sum.inr 0) + X (Sum.inl 2) * X (Sum.inr 1),
      X (Sum.inl 0) * X (Sum.inr 2) + X (Sum.inl 1) * X (Sum.inr 2),
      Real.sqrt 2 • (X (Sum.inl 2) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 2)),
      Real.sqrt 2 • (X (Sum.inl 0) * X (Sum.inr 2) + X (Sum.inl 2) * X (Sum.inr 1))]
  have hhess : hessianForm polyPStar = (12 : ℝ) • ∑ k : Fin 10, S k ^ 2 := by
    refine MvPolynomial.funext fun z ↦ ?_
    let x : Fin 3 → ℝ := z ∘ Sum.inl; let y : Fin 3 → ℝ := z ∘ Sum.inr
    have hz : z = Sum.elim x y := by ext i; rcases i with j | j <;> rfl
    rw [hz]
    simp only [polyPStar, hessianForm_add, hessianForm_smul, map_add]
    simp only [smul_eq_C_mul, map_add, map_mul, map_pow, eval_C, eval_hessianForm_polyF0,
      eval_hessianForm_X0122, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, S,
      Matrix.cons_val_zero, Matrix.cons_val_succ, eval_X, Sum.elim_inl, Sum.elim_inr]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [mul_pow, h3, h15, h2]; ring
  have hsos : IsSOSConvex polyPStar := by
    rw [isSOSConvex_iff_isSumSq_hessianForm, hhess]
    have h12 : (12 : ℝ) • ∑ k : Fin 10, S k ^ 2 =
        C (Real.sqrt 12) ^ 2 * ∑ k : Fin 10, S k ^ 2 := by
      rw [smul_eq_C_mul, ← map_pow, Real.sq_sqrt (by norm_num)]
    rw [h12]
    exact (IsSquare.sq (C (Real.sqrt 12))).isSumSq.mul (IsSumSq.sum_sq Finset.univ S)
  refine ⟨hsos.convexOn, ?_⟩
  rw [hhess]; simp [S, Fin.sum_univ_succ]

private lemma monomial_mem_span_faceU1_of_not_forbidden {d : Fin 3 →₀ ℕ} (hd : d.degree = 4)
    (h1 : d ≠ exp310) (h2 : d ≠ exp220) (h3 : d ≠ exp211)
    (h4 : d ≠ exp130) (h5 : d ≠ exp121) :
    (⟨monomial d 1, isHomogeneous_monomial 1 hd⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) ∈
      Submodule.span ℝ (faceU1 : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) := by
  let W := Submodule.span ℝ (faceU1 : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4))
  let W0 : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
    W.map (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4).subtype
  have htoW : ∀ {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous 4),
      p ∈ W0 → (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) ∈ W := by
    rintro p hp ⟨⟨q, hq⟩, hqW, rfl⟩
    exact hqW
  have hx_lin : ∀ (i : Fin 2) (t : ℝ),
      (X i.castSucc + C t * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 ∈ W0 := fun i t ↦ by
    fin_cases i
    · refine Submodule.mem_map.mpr ⟨⟨_, isHomogeneous_fourthPower 1 0 t⟩,
        Submodule.subset_span (fourthPower_mem_faceU1 (Or.inr rfl)), by simp⟩
    · refine Submodule.mem_map.mpr ⟨⟨_, isHomogeneous_fourthPower 0 1 t⟩,
        Submodule.subset_span (fourthPower_mem_faceU1 (Or.inl rfl)), by simp⟩
  have hx2_4 : (X 2 ^ 4 : MvPolynomial (Fin 3) ℝ) ∈ W0 :=
    Submodule.mem_map.mpr ⟨⟨_, isHomogeneous_fourthPower 0 0 1⟩,
      Submodule.subset_span (fourthPower_mem_faceU1 (Or.inl rfl)), by simp⟩
  have hx_4 : ∀ i : Fin 2, (X i.castSucc ^ 4 : MvPolynomial (Fin 3) ℝ) ∈ W0 := fun i ↦ by
    simpa using hx_lin i 0
  have hdiv : ∀ {c : ℝ} {A B : MvPolynomial (Fin 3) ℝ}, c ≠ 0 → c • B = A → B = c⁻¹ • A :=
    fun hc h ↦ by rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hx_2_2 : ∀ i : Fin 2, (X i.castSucc ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ) ∈ W0 :=
    fun i ↦ by
      rw [hdiv (by norm_num : (12 : ℝ) ≠ 0) (by
        simp only [smul_eq_C_mul, map_neg, map_one, map_ofNat]; ring :
        (12 : ℝ) • (X i.castSucc ^ 2 * X 2 ^ 2) =
          (X i.castSucc + X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 + (X i.castSucc + C (-1) * X 2) ^ 4 -
            (2 : ℝ) • X i.castSucc ^ 4 - (2 : ℝ) • X 2 ^ 4)]
      exact W0.smul_mem _ (W0.sub_mem (W0.sub_mem (W0.add_mem (by simpa using hx_lin i 1)
        (hx_lin i (-1))) (W0.smul_mem 2 (hx_4 i))) (W0.smul_mem 2 hx2_4))
  have hx_3_1 : ∀ i : Fin 2, (X i.castSucc ^ 3 * X 2 : MvPolynomial (Fin 3) ℝ) ∈ W0 :=
    fun i ↦ by
      rw [hdiv (by norm_num : (48 : ℝ) ≠ 0) (by
        simp only [smul_eq_C_mul, map_neg, map_one, map_ofNat]; ring :
        (48 : ℝ) • (X i.castSucc ^ 3 * X 2) =
          (8 : ℝ) • ((X i.castSucc + X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 -
            (X i.castSucc + C (-1) * X 2) ^ 4) -
          ((X i.castSucc + C 2 * X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 -
            (X i.castSucc + C (-2) * X 2) ^ 4))]
      exact W0.smul_mem _ (W0.sub_mem (W0.smul_mem 8 (W0.sub_mem (by simpa using hx_lin i 1)
        (hx_lin i (-1)))) (W0.sub_mem (hx_lin i 2) (hx_lin i (-2))))
  have hx_1_3 : ∀ i : Fin 2, (X i.castSucc * X 2 ^ 3 : MvPolynomial (Fin 3) ℝ) ∈ W0 :=
    fun i ↦ by
      rw [hdiv (by norm_num : (8 : ℝ) ≠ 0) (by
        simp only [smul_eq_C_mul, map_neg, map_one, map_ofNat]; ring :
        (8 : ℝ) • (X i.castSucc * X 2 ^ 3) =
          ((X i.castSucc + X 2 : MvPolynomial (Fin 3) ℝ) ^ 4 -
            (X i.castSucc + C (-1) * X 2) ^ 4) - (8 : ℝ) • (X i.castSucc ^ 3 * X 2))]
      exact W0.smul_mem _ (W0.sub_mem (W0.sub_mem (by simpa using hx_lin i 1) (hx_lin i (-1)))
        (W0.smul_mem 8 (hx_3_1 i)))
  have hx0122 : (X 0 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ) ∈ W0 := by
    rw [hdiv (by norm_num : (12 : ℝ) ≠ 0) (by
      simp only [polyPStar, smul_eq_C_mul, map_ofNat]; ring :
      (12 : ℝ) • (X 0 * X 1 * X 2 ^ 2) = polyPStar - (6 : ℝ) • polyF0)]
    exact W0.smul_mem _ (W0.sub_mem (Submodule.mem_map_of_mem (Submodule.subset_span
      polyPStar_mem_faceU1)) (W0.smul_mem 6 (Submodule.mem_map_of_mem
        (Submodule.subset_span polyF0_mem_faceU1))))
  refine htoW (isHomogeneous_monomial 1 hd) ?_
  have hdeg_sum : d 0 + d 1 + d 2 = 4 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd; exact hd
  have hmk : ∀ a b c : ℕ, d 0 = a → d 1 = b → d 2 = c →
      d = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := fun a b c ha hb hc ↦ by
    ext i; fin_cases i <;> simp [ha, hb, hc]
  have hmon : ∀ a b c : ℕ, d 0 = a → d 1 = b → d 2 = c →
      monomial d (1 : ℝ) = X 0 ^ a * X 1 ^ b * X 2 ^ c := fun a b c ha hb hc ↦ by
    rw [hmk a b c ha hb hc, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
  have ha_le : d 0 ≤ 4 := by omega
  interval_cases ha : d 0
  · have hb_le : d 1 ≤ 4 := by omega
    interval_cases hb : d 1
    · rw [hmon 0 0 4 rfl rfl (by omega)]; simpa using hx2_4
    · rw [hmon 0 1 3 rfl rfl (by omega)]; simpa using hx_1_3 1
    · rw [hmon 0 2 2 rfl rfl (by omega)]; simpa using hx_2_2 1
    · rw [hmon 0 3 1 rfl rfl (by omega)]; simpa using hx_3_1 1
    · rw [hmon 0 4 0 rfl rfl (by omega)]; simpa using hx_4 1
  · have hb_le : d 1 ≤ 3 := by omega
    interval_cases hb : d 1
    · rw [hmon 1 0 3 rfl rfl (by omega)]; simpa using hx_1_3 0
    · rw [hmon 1 1 2 rfl rfl (by omega)]; simpa using hx0122
    · exact absurd (hmk 1 2 1 rfl rfl (by omega)) h5
    · exact absurd (by convert hmk 1 3 0 rfl rfl (by omega) using 1; simp [exp130]) h4
  · have hb_le : d 1 ≤ 2 := by omega
    interval_cases hb : d 1
    · rw [hmon 2 0 2 rfl rfl (by omega)]; simpa using hx_2_2 0
    · exact absurd (hmk 2 1 1 rfl rfl (by omega)) h3
    · exact absurd (by convert hmk 2 2 0 rfl rfl (by omega) using 1; simp [exp220]) h2
  · have hb_le : d 1 ≤ 1 := by omega
    interval_cases hb : d 1
    · rw [hmon 3 0 1 rfl rfl (by omega)]; simpa using hx_3_1 0
    · exact absurd (by convert hmk 3 1 0 rfl rfl (by omega) using 1; simp [exp310]) h1
  · rw [hmon 4 0 0 rfl (by omega) (by omega)]; simpa using hx_4 0

/-- The linear span of the exposed face `faceU1` equals `subspaceU1`. -/
theorem span_faceU1_eq_subspaceU1 :
    Submodule.span ℝ (faceU1 : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) =
      subspaceU1 := by
  refine le_antisymm span_faceU1_le_subspaceU1 fun g hg ↦ ?_
  rw [mem_subspaceU1_iff_coeff_eq_zero] at hg
  let b := TauCeti.homogeneousMonomialBasis (σ := Fin 3) (R := ℝ) 4
  rw [← b.linearCombination_repr g, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  by_cases hs1 : s.1 = exp310
  · simp [b, hs1, exp310, hg.1]
  by_cases hs2 : s.1 = exp220
  · simp [b, hs2, exp220, hg.2.1]
  by_cases hs3 : s.1 = exp211
  · simp [b, hs3, exp211, hg.2.2.1]
  by_cases hs4 : s.1 = exp130
  · simp [b, hs4, exp130, hg.2.2.2.1]
  by_cases hs5 : s.1 = exp121
  · simp [b, hs5, exp121, hg.2.2.2.2]
  refine Submodule.smul_mem _ _ ?_
  convert monomial_mem_span_faceU1_of_not_forbidden s.2 hs1 hs2 hs3 hs4 hs5 using 1
  exact Subtype.ext (TauCeti.coe_homogeneousMonomialBasis 4 s)

/-- **Dimension of $F_{\mathbf{u}_1}$**: the linear span of `faceU1` has dimension `10`. -/
theorem finrank_span_faceU1 :
    Module.finrank ℝ
      (Submodule.span ℝ (faceU1 : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4))) = 10 := by
  rw [span_faceU1_eq_subspaceU1, finrank_subspaceU1]

end DimensionFu1

/-! ### Section 3: Differential Operators and Dimension of $L_{a,b}$ / $T_{a,b}$ (`lem:dimcount`) -/

section DimensionTab

/-- The homogeneous linear form `∑ i, C (v i) * X i` associated to `v : Fin 3 → ℝ`. -/
noncomputable def linForm (v : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, C (v i) * X i

/-- Definitional formula for `Papers.arxiv_2404_14440.linForm`. -/
theorem linForm_def (v : Fin 3 → ℝ) :
    linForm v = ∑ i : Fin 3, C (v i) * X i := rfl

/-- Evaluation of `linForm v` at `x` equals the dot product `v ⬝ᵥ x`. -/
@[simp, grind =]
theorem eval_linForm (v x : Fin 3 → ℝ) : eval x (linForm v) = dotProduct v x := by
  simp [linForm, dotProduct]

private lemma isHomogeneous_linForm (v : Fin 3 → ℝ) : (linForm v).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X ℝ i).C_mul (v i)

/-- The directional derivative operator `D_v = ∑ i, v i • ∂_i` on ternary polynomials. -/
noncomputable def dirDeriv (v : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, v i • (pderiv (R := ℝ) i).toLinearMap

/-- Definitional formula for `Papers.arxiv_2404_14440.dirDeriv`. -/
theorem dirDeriv_def (v : Fin 3 → ℝ) :
    dirDeriv v = ∑ i : Fin 3, v i • (pderiv (R := ℝ) i).toLinearMap := rfl

/-- Application formula for `Papers.arxiv_2404_14440.dirDeriv`. -/
@[simp, grind =]
theorem dirDeriv_apply (v : Fin 3 → ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    dirDeriv v f = ∑ i : Fin 3, v i • pderiv i f := by
  simp [dirDeriv]

private noncomputable def pderivPow (α : Fin 3 →₀ ℕ) :
    Module.End ℝ (MvPolynomial (Fin 3) ℝ) :=
  (pderiv (R := ℝ) 0).toLinearMap ^ α 0 *
    (pderiv (R := ℝ) 1).toLinearMap ^ α 1 *
    (pderiv (R := ℝ) 2).toLinearMap ^ α 2

private lemma pderivPow_zero : pderivPow 0 = 1 := by simp [pderivPow]

private lemma pderivPow_add (α β : Fin 3 →₀ ℕ) :
    pderivPow (α + β) = pderivPow α * pderivPow β := by
  let D0 := (pderiv (R := ℝ) (0 : Fin 3)).toLinearMap
  let D1 := (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap
  let D2 := (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap
  have c1 : Commute (D0 ^ β 0) (D1 ^ α 1) :=
    Commute.pow_left (Commute.pow_right (LinearMap.ext fun p ↦ pderiv_comm 0 1 p) _) _
  have c2 : Commute (D0 ^ β 0) (D2 ^ α 2) :=
    Commute.pow_left (Commute.pow_right (LinearMap.ext fun p ↦ pderiv_comm 0 2 p) _) _
  have c3 : Commute (D1 ^ β 1) (D2 ^ α 2) :=
    Commute.pow_left (Commute.pow_right (LinearMap.ext fun p ↦ pderiv_comm 1 2 p) _) _
  change D0 ^ (α 0 + β 0) * D1 ^ (α 1 + β 1) * D2 ^ (α 2 + β 2) =
    (D0 ^ α 0 * D1 ^ α 1 * D2 ^ α 2) * (D0 ^ β 0 * D1 ^ β 1 * D2 ^ β 2)
  rw [pow_add, pow_add, pow_add]
  calc (D0 ^ α 0 * D0 ^ β 0) * (D1 ^ α 1 * D1 ^ β 1) * (D2 ^ α 2 * D2 ^ β 2)
      = D0 ^ α 0 * (D1 ^ α 1 * D0 ^ β 0) * D1 ^ β 1 * (D2 ^ α 2 * D2 ^ β 2) := by
        simp only [mul_assoc]; rw [← mul_assoc (D0 ^ β 0), c1.eq]; simp only [mul_assoc]
    _ = D0 ^ α 0 * D1 ^ α 1 * (D0 ^ β 0 * (D2 ^ α 2 * D1 ^ β 1)) * D2 ^ β 2 := by
        simp only [mul_assoc]; rw [← mul_assoc (D1 ^ β 1), c3.eq]; simp only [mul_assoc]
    _ = (D0 ^ α 0 * D1 ^ α 1 * D2 ^ α 2) * (D0 ^ β 0 * D1 ^ β 1 * D2 ^ β 2) := by
        simp only [mul_assoc]; rw [← mul_assoc (D0 ^ β 0), c2.eq]; simp only [mul_assoc]

private lemma sum_pderivPow_add (r s : MvPolynomial (Fin 3) ℝ) :
    ∑ α ∈ (r + s).support, (r + s).coeff α •
        ((pderiv (R := ℝ) (0 : Fin 3)).toLinearMap ^ α 0 *
          (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap ^ α 1 *
          (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap ^ α 2) =
      (∑ α ∈ r.support, r.coeff α •
          ((pderiv (R := ℝ) (0 : Fin 3)).toLinearMap ^ α 0 *
            (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap ^ α 1 *
            (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap ^ α 2)) +
        ∑ α ∈ s.support, s.coeff α •
          ((pderiv (R := ℝ) (0 : Fin 3)).toLinearMap ^ α 0 *
            (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap ^ α 1 *
            (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap ^ α 2) := by
  classical
  let F : (Fin 3 →₀ ℕ) → Module.End ℝ (MvPolynomial (Fin 3) ℝ) := fun α ↦
    (pderiv (R := ℝ) (0 : Fin 3)).toLinearMap ^ α 0 *
      (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap ^ α 1 *
      (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap ^ α 2
  change ∑ α ∈ (r + s).support, (r + s).coeff α • F α =
    (∑ α ∈ r.support, r.coeff α • F α) + ∑ α ∈ s.support, s.coeff α • F α
  have hL : ∑ α ∈ (r + s).support, (r + s).coeff α • F α =
      ∑ α ∈ r.support ∪ s.support, (r + s).coeff α • F α :=
    Finset.sum_subset support_add fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_smul]
  have hR1 : ∑ α ∈ r.support, r.coeff α • F α = ∑ α ∈ r.support ∪ s.support, r.coeff α • F α :=
    Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ by
      rw [notMem_support_iff.mp hα, zero_smul]
  have hR2 : ∑ α ∈ s.support, s.coeff α • F α = ∑ α ∈ r.support ∪ s.support, s.coeff α • F α :=
    Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ by
      rw [notMem_support_iff.mp hα, zero_smul]
  rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]

private lemma sum_pderivPow_monomial (γ : Fin 3 →₀ ℕ) (r : ℝ) :
    ∑ δ ∈ (monomial γ r).support, (monomial γ r).coeff δ •
        ((pderiv (R := ℝ) (0 : Fin 3)).toLinearMap ^ δ 0 *
          (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap ^ δ 1 *
          (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap ^ δ 2) =
      r • pderivPow γ := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hs : (monomial γ r).support = {γ} := by
      rw [← Finsupp.support_single (a := γ) (b := r) hr]; rfl
    rw [hs, Finset.sum_singleton]; simp [coeff_monomial]; rfl

/-- The algebra homomorphism `diffOp` sending `q ∈ ℝ[x₀, x₁, x₂]` to the constant-coefficient
partial differential operator `q(∂₀, ∂₁, ∂₂)` acting on `ℝ[x₀, x₁, x₂]`. -/
noncomputable def diffOp :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin 3) ℝ) where
  toFun q := ∑ α ∈ q.support, q.coeff α •
    ((pderiv (R := ℝ) (0 : Fin 3)).toLinearMap ^ α 0 *
      (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap ^ α 1 *
      (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap ^ α 2)
  map_one' := by
    rw [← C_1, ← monomial_zero', sum_pderivPow_monomial, one_smul, pderivPow_zero]
  map_mul' p q := by
    classical
    induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, sum_pderivPow_add, hp₁, hp₂, ← add_mul, sum_pderivPow_add]
    | monomial α a =>
      induction q using MvPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, sum_pderivPow_add, hq₁, hq₂, ← mul_add, sum_pderivPow_add]
      | monomial β b =>
        rw [monomial_mul_monomial, sum_pderivPow_monomial, sum_pderivPow_monomial,
          sum_pderivPow_monomial, pderivPow_add, smul_mul_smul_comm]
  map_zero' := by simp
  map_add' p q := by exact sum_pderivPow_add p q
  commutes' r := by
    rw [MvPolynomial.algebraMap_eq, ← monomial_zero', sum_pderivPow_monomial, pderivPow_zero,
      Algebra.algebraMap_eq_smul_one]

/-- Definitional formula for `Papers.arxiv_2404_14440.diffOp`. -/
theorem diffOp_def (q : MvPolynomial (Fin 3) ℝ) :
    diffOp q = ∑ α ∈ q.support, q.coeff α •
      ((pderiv (R := ℝ) (0 : Fin 3)).toLinearMap ^ α 0 *
        (pderiv (R := ℝ) (1 : Fin 3)).toLinearMap ^ α 1 *
        (pderiv (R := ℝ) (2 : Fin 3)).toLinearMap ^ α 2) := rfl

private lemma diffOp_eq_sum_pderivPow (q : MvPolynomial (Fin 3) ℝ) :
    diffOp q = ∑ α ∈ q.support, q.coeff α • pderivPow α := rfl

private lemma diffOp_monomial (α : Fin 3 →₀ ℕ) (c : ℝ) :
    diffOp (monomial α c) = c • pderivPow α :=
  sum_pderivPow_monomial α c

/-- Evaluating `diffOp` on a coordinate variable `X i` yields the partial derivative `pderiv i`. -/
@[simp, grind =]
theorem diffOp_X (i : Fin 3) : diffOp (X i) = (pderiv (R := ℝ) i).toLinearMap := by
  rw [X, diffOp_monomial, one_smul]
  dsimp [pderivPow]
  fin_cases i <;> simp

/-- Evaluating `diffOp` on a linear form `linForm v` yields the directional derivative
`dirDeriv v`. -/
@[simp, grind =]
theorem diffOp_linForm (v : Fin 3 → ℝ) : diffOp (linForm v) = dirDeriv v := by
  rw [linForm_def, dirDeriv_def]
  have hl : ∑ i : Fin 3, C (v i) * X i = ∑ i : Fin 3, v i • X i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_eq_C_mul]
  rw [hl, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, diffOp_X]

private lemma coeff_pderiv_pow (i : Fin 3) (n : ℕ) (m : Fin 3 →₀ ℕ)
    (f : MvPolynomial (Fin 3) ℝ) :
    (((pderiv (R := ℝ) i).toLinearMap ^ n) f).coeff m =
      f.coeff (m + Finsupp.single i n) * ((m i + n).descFactorial n : ℝ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    change (pderiv i (((pderiv (R := ℝ) i).toLinearMap ^ n) f)).coeff m = _
    rw [coeff_pderiv, ih]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ite_true]
    have hexp : m + Finsupp.single i 1 + Finsupp.single i n = m + Finsupp.single i (n + 1) := by
      ext j; fin_cases j <;> simp <;> omega
    have hfac : (m i + 1 + n).descFactorial n * (m i + 1) =
        (m i + (n + 1)).descFactorial (n + 1) := by
      rw [show m i + (n + 1) = m i + 1 + n by ring, Nat.descFactorial_succ]
      have hsub : m i + 1 + n - n = m i + 1 := by omega
      rw [hsub, mul_comm]
    rw [hexp, mul_assoc]; push_cast [← hfac]; ring

private lemma constantCoeff_pderivPow (α : Fin 3 →₀ ℕ) (f : MvPolynomial (Fin 3) ℝ) :
    constantCoeff (pderivPow α f) =
      f.coeff α * ((α 0).factorial * (α 1).factorial * (α 2).factorial : ℝ) := by
  rw [constantCoeff_eq, pderivPow, Module.End.mul_eq_comp, LinearMap.comp_apply,
    Module.End.mul_eq_comp, LinearMap.comp_apply,
    coeff_pderiv_pow, coeff_pderiv_pow, coeff_pderiv_pow]
  have h0 : (0 : Fin 3 →₀ ℕ) + Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) +
      Finsupp.single 2 (α 2) = α := by ext i; fin_cases i <;> simp
  have h2 : (((0 : Fin 3 →₀ ℕ) + Finsupp.single 0 (α 0) +
      Finsupp.single 1 (α 1) : Fin 3 →₀ ℕ) 2) = 0 := by simp
  have h1 : (((0 : Fin 3 →₀ ℕ) + Finsupp.single 0 (α 0) : Fin 3 →₀ ℕ) 1) = 0 := by simp
  have hz : (0 : Fin 3 →₀ ℕ) 0 = 0 := rfl
  rw [h0, h2, h1, hz, zero_add, zero_add, zero_add,
    Nat.descFactorial_self, Nat.descFactorial_self, Nat.descFactorial_self]
  ring

private lemma constantCoeff_diffOp_eq (q f : MvPolynomial (Fin 3) ℝ) :
    constantCoeff (diffOp q f) = ∑ α ∈ q.support,
      q.coeff α * f.coeff α * ((α 0).factorial * (α 1).factorial * (α 2).factorial : ℝ) := by
  rw [diffOp_eq_sum_pderivPow, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [LinearMap.smul_apply, smul_eq_C_mul, map_mul, constantCoeff_C, constantCoeff_pderivPow]
    ring

private lemma constantCoeff_diffOp_symm (q f : MvPolynomial (Fin 3) ℝ) :
    constantCoeff (diffOp q f) = constantCoeff (diffOp f q) := by
  classical
  rw [constantCoeff_diffOp_eq, constantCoeff_diffOp_eq]
  have h1 := Finset.sum_subset (Finset.subset_union_left (s₁ := q.support) (s₂ := f.support))
    (f := fun α ↦ q.coeff α * f.coeff α * ((α 0).factorial * (α 1).factorial *
      (α 2).factorial : ℝ)) fun α _ hα ↦ by simp [notMem_support_iff.mp hα]
  have h2 := Finset.sum_subset (Finset.subset_union_right (s₁ := q.support) (s₂ := f.support))
    (f := fun α ↦ f.coeff α * q.coeff α * ((α 0).factorial * (α 1).factorial *
      (α 2).factorial : ℝ)) fun α _ hα ↦ by simp [notMem_support_iff.mp hα]
  rw [h1, h2]; exact Finset.sum_congr rfl fun α _ ↦ by ring

private lemma constantCoeff_diffOp_self_eq_zero_iff (f : MvPolynomial (Fin 3) ℝ) :
    constantCoeff (diffOp f f) = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [constantCoeff_diffOp_eq] at h
  have hnonneg : ∀ α ∈ f.support, 0 ≤ f.coeff α * f.coeff α *
      ((α 0).factorial * (α 1).factorial * (α 2).factorial : ℝ) := fun α _ ↦
    mul_nonneg (mul_self_nonneg _) (by positivity)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
  ext α
  by_cases hα : α ∈ f.support
  · have hw : (0 : ℝ) < ((α 0).factorial * (α 1).factorial * (α 2).factorial : ℝ) := by positivity
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp (hterm α hα)).resolve_right hw.ne')
  · exact notMem_support_iff.mp hα

private lemma isHomogeneous_pderiv_pow {i : Fin 3} :
    ∀ {n m : ℕ} {f : MvPolynomial (Fin 3) ℝ}, f.IsHomogeneous (m + n) →
      (((pderiv (R := ℝ) i).toLinearMap ^ n) f).IsHomogeneous m
  | 0, _, _, hf => by simpa using hf
  | n + 1, m, f, hf => by
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    change (pderiv i (((pderiv (R := ℝ) i).toLinearMap ^ n) f)).IsHomogeneous m
    rw [show m + (n + 1) = (m + 1) + n by omega] at hf
    simpa using (isHomogeneous_pderiv_pow (n := n) (m := m + 1) hf).pderiv (i := i)

private lemma isHomogeneous_pderivPow {α : Fin 3 →₀ ℕ} {m : ℕ}
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.IsHomogeneous (m + α.degree)) :
    (pderivPow α f).IsHomogeneous m := by
  have hdeg : α.degree = α 0 + α 1 + α 2 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  rw [pderivPow, Module.End.mul_eq_comp, LinearMap.comp_apply,
    Module.End.mul_eq_comp, LinearMap.comp_apply]
  exact isHomogeneous_pderiv_pow (isHomogeneous_pderiv_pow (isHomogeneous_pderiv_pow
    (by simpa [hdeg, add_assoc] using hf)))

private lemma isHomogeneous_diffOp_one {p g : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous 3) (hg : g.IsHomogeneous 4) : (diffOp p g).IsHomogeneous 1 := by
  rw [diffOp_eq_sum_pderivPow, LinearMap.sum_apply]
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hdeg : α.degree = 3 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hα)
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact (isHomogeneous_pderivPow (by rwa [hdeg])).C_mul (p.coeff α)

private lemma diffOp_linForm_sq_of_isHomogeneous_two (u : Fin 3 → ℝ)
    {h : MvPolynomial (Fin 3) ℝ} (hh : h.IsHomogeneous 2) :
    diffOp (linForm u ^ 2) h = C (2 * eval u h) := by
  have hl2 : linForm u ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, C (u i * u j) * (X i * X j) := by
    rw [linForm_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
  have hd_const : ∀ i j : Fin 3, pderiv i (pderiv j h) = C (eval u (pderiv i (pderiv j h))) :=
    fun i j ↦ by
      have h0 : (pderiv i (pderiv j h)).IsHomogeneous 0 := by
        simpa using (hh.pderiv (i := j)).pderiv (i := i)
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h0
      have h0u := congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦
        (C (eval u p) : MvPolynomial (Fin 3) ℝ)) h0
      simp only [eval_C] at h0u
      exact h0.trans h0u.symm
  have hC : ∀ r : ℝ, diffOp (C r) = r • 1 := fun r ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  have hdiff : diffOp (linForm u ^ 2) h =
      C (∑ j : Fin 3, u j * ∑ i : Fin 3, u i * eval u (pderiv i (pderiv j h))) := by
    rw [hl2, map_sum]
    simp only [map_sum, map_mul, hC, diffOp_X, LinearMap.sum_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul]
    conv_lhs =>
      arg 2; ext i; arg 2; ext j
      rw [show (pderiv i).toLinearMap ((pderiv j).toLinearMap h) =
        pderiv i (pderiv j h) from rfl, hd_const i j, ← map_mul, ← map_mul]
    simp only [Finset.mul_sum, ← map_mul, ← map_sum]
    exact congrArg C (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [pderiv_comm])
  have heul1 : ∀ j : Fin 3,
      ∑ i : Fin 3, u i * eval u (pderiv i (pderiv j h)) = eval u (pderiv j h) := fun j ↦ by
    simpa [mul_comm] using congrArg (eval u) (by simpa using hh.pderiv (i := j) :
      (pderiv j h).IsHomogeneous 1).sum_X_mul_pderiv
  have heul2 : ∑ j : Fin 3, u j * eval u (pderiv j h) = 2 * eval u h := by
    simpa [mul_comm] using congrArg (eval u) hh.sum_X_mul_pderiv
  rw [hdiff]; simp_rw [heul1, heul2]

/-- A vector `v` lies in the kernel of the evaluated Hessian `H_g(u)` of a homogeneous quartic `g`
if and only if the third-order differential operator `diffOp (linForm u ^ 2 * linForm v)`
annihilates `g`. -/
theorem mulVec_hessianMatrix_eq_zero_iff_diffOp {g : MvPolynomial (Fin 3) ℝ}
    (hg : g.IsHomogeneous 4) (u v : Fin 3 → ℝ) :
    ((hessianMatrix g).map (eval u)) *ᵥ v = 0 ↔ diffOp (linForm u ^ 2 * linForm v) g = 0 := by
  have hdv : (dirDeriv v g).IsHomogeneous 3 := by
    rw [dirDeriv_def, LinearMap.sum_apply]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    have hi : (pderiv i g).IsHomogeneous 3 := by simpa using hg.pderiv (i := i)
    exact hi.C_mul (v i)
  have hpderiv_eq : ∀ k : Fin 3,
      pderiv k (diffOp (linForm u ^ 2 * linForm v) g) =
        C (2 * (((hessianMatrix g).map (eval u)) *ᵥ v) k) := fun k ↦ by
    have hcomm : pderiv k (diffOp (linForm u ^ 2 * linForm v) g) =
        diffOp (linForm u ^ 2) (pderiv k (dirDeriv v g)) := by
      have hX : X k * (linForm u ^ 2 * linForm v) = linForm u ^ 2 * (X k * linForm v) := by ring
      calc pderiv k (diffOp (linForm u ^ 2 * linForm v) g)
          = (diffOp (X k) * diffOp (linForm u ^ 2 * linForm v)) g := by simp
        _ = diffOp (linForm u ^ 2 * (X k * linForm v)) g := by rw [← map_mul, hX]
        _ = diffOp (linForm u ^ 2) (pderiv k (dirDeriv v g)) := by
          rw [map_mul, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
            Module.End.mul_eq_comp, LinearMap.comp_apply]; simp
    rw [hcomm, diffOp_linForm_sq_of_isHomogeneous_two u (by simpa using hdv.pderiv (i := k))]
    congr 2
    simp only [dirDeriv_apply, map_sum, smul_eq_C_mul, pderiv_C_mul, map_mul, eval_C,
      Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) _
  constructor
  · intro hmul
    have hhom3 : (linForm u ^ 2 * linForm v).IsHomogeneous 3 := by
      simpa using ((isHomogeneous_linForm u).pow 2).mul (isHomogeneous_linForm v)
    have heul := (isHomogeneous_diffOp_one hhom3 hg).sum_X_mul_pderiv
    rw [one_smul] at heul
    rw [← heul]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hpderiv_eq k, congrFun hmul k]; simp
  · intro hdiff; ext k
    have hpk := congrArg (fun q ↦ constantCoeff (pderiv k q)) hdiff
    simp only [map_zero, hpderiv_eq k, constantCoeff_C, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hpk
    exact hpk

private noncomputable def apolarInner :
    MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 →ₗ[ℝ]
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 →ₗ[ℝ] ℝ) where
  toFun q :=
    { toFun := fun g ↦ constantCoeff (diffOp q.1 g.1)
      map_add' := fun g₁ g₂ ↦ by simp
      map_smul' := fun c g ↦ by simp }
  map_add' q₁ q₂ := LinearMap.ext fun g ↦ by simp
  map_smul' c q := LinearMap.ext fun g ↦ by simp

private lemma apolarInner_symm (q g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4) :
    apolarInner q g = apolarInner g q := constantCoeff_diffOp_symm q.1 g.1

private lemma apolarInner_ker_eq_bot : LinearMap.ker apolarInner = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro q hq
  exact Subtype.ext ((constantCoeff_diffOp_self_eq_zero_iff q.1).mp
    (congrArg (fun f : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 →ₗ[ℝ] ℝ ↦ f q) hq))

private lemma diffOp_three_eq_zero_iff {p g : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous 3) (hg : g.IsHomogeneous 4) :
    diffOp p g = 0 ↔ ∀ k : Fin 3, constantCoeff (diffOp (X k * p) g) = 0 := by
  have h1 := isHomogeneous_diffOp_one hp hg
  have hpderiv_eq : ∀ k : Fin 3, pderiv k (diffOp p g) =
      C (constantCoeff (diffOp (X k * p) g)) := fun k ↦ by
    have h0 : (pderiv k (diffOp p g)).IsHomogeneous 0 := by simpa using h1.pderiv (i := k)
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h0
    have hcomm : pderiv k (diffOp p g) = diffOp (X k * p) g := by
      rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, diffOp_X]; rfl
    rw [← hcomm]
    have h0c := congrArg (fun q : MvPolynomial (Fin 3) ℝ ↦
      (C (constantCoeff q) : MvPolynomial (Fin 3) ℝ)) h0
    simp only [constantCoeff_C] at h0c; exact h0.trans h0c.symm
  constructor
  · intro h k; have hpk := congrArg (pderiv k) h
    rw [map_zero, hpderiv_eq k] at hpk; simpa using congrArg constantCoeff hpk
  · intro hk; have heul := h1.sum_X_mul_pderiv; rw [one_smul] at heul
    rw [← heul]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hpderiv_eq k, hk k, map_zero, mul_zero]

private lemma finrank_subspace_eq_fifteen_sub
    (K : Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)) :
    Module.finrank ℝ (LinearMap.ker (LinearMap.mk₂ ℝ (fun g (q : K) ↦ apolarInner q.1 g)
        (fun g₁ g₂ q ↦ by simp) (fun c g q ↦ by simp)
        (fun g q₁ q₂ ↦ by simp) (fun c g q ↦ by simp))) + Module.finrank ℝ K = 15 := by
  let evalK : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 →ₗ[ℝ] (K →ₗ[ℝ] ℝ) :=
    LinearMap.mk₂ ℝ (fun g (q : K) ↦ apolarInner q.1 g) (fun g₁ g₂ q ↦ by simp)
      (fun c g q ↦ by simp) (fun g q₁ q₂ ↦ by simp) (fun c g q ↦ by simp)
  have hap_bij : Function.Bijective apolarInner := by
    have hinj : Function.Injective apolarInner := LinearMap.ker_eq_bot.mp apolarInner_ker_eq_bot
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  have hsurj : Function.Surjective evalK := by
    intro ψ; obtain ⟨K', hcompl⟩ := Submodule.exists_isCompl K
    obtain ⟨g, hg⟩ := hap_bij.2 (ψ.comp (K.projectionOnto K' hcompl))
    refine ⟨g, LinearMap.ext fun q ↦ ?_⟩
    change apolarInner q.1 g = ψ q; rw [apolarInner_symm, hg, LinearMap.comp_apply]; simp
  have hrk := evalK.finrank_range_add_finrank_ker
  have hdual : Module.finrank ℝ (K →ₗ[ℝ] ℝ) = Module.finrank ℝ K := Subspace.dual_finrank_eq
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdual, finrank_ambient_quartics] at hrk
  linarith

private noncomputable def tabEqPolys (a b : ℝ) :
    Fin 10 → MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
  let d : MvPolynomial (Fin 3) ℝ := C a * X 0 + C b * X 1 + X 2
  let hd : d.IsHomogeneous 1 := (((isHomogeneous_X ℝ (0 : Fin 3)).C_mul a).add
    ((isHomogeneous_X ℝ (1 : Fin 3)).C_mul b)).add (isHomogeneous_X ℝ (2 : Fin 3))
  let h0 := isHomogeneous_X ℝ (0 : Fin 3); let h1 := isHomogeneous_X ℝ (1 : Fin 3)
  let h2 := isHomogeneous_X ℝ (2 : Fin 3)
  ![⟨X 0 ^ 3 * X 1, by simpa using (h0.pow 3).mul h1⟩,
    ⟨X 0 ^ 2 * X 1 ^ 2, by simpa using (h0.pow 2).mul (h1.pow 2)⟩,
    ⟨X 0 ^ 2 * X 1 * X 2, by simpa using ((h0.pow 2).mul h1).mul h2⟩,
    ⟨X 0 * X 1 ^ 3, by simpa using h0.mul (h1.pow 3)⟩,
    ⟨X 0 * X 1 ^ 2 * X 2, by simpa using (h0.mul (h1.pow 2)).mul h2⟩,
    ⟨X 0 * X 2 ^ 2 * d, by simpa using (h0.mul (h2.pow 2)).mul hd⟩,
    ⟨X 1 * X 2 ^ 2 * d, by simpa using (h1.mul (h2.pow 2)).mul hd⟩,
    ⟨X 2 ^ 3 * d, by simpa using (h2.pow 3).mul hd⟩,
    ⟨X 0 * X 2 * d ^ 2, by simpa using (h0.mul h2).mul (hd.pow 2)⟩,
    ⟨X 1 * X 2 * d ^ 2, by simpa using (h1.mul h2).mul (hd.pow 2)⟩]

private lemma tabEqPolys_linearIndependent {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    LinearIndependent ℝ (tabEqPolys a b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hev : ∀ x₀ x₁ x₂ : ℝ,
      c 0 * (x₀ ^ 3 * x₁) + c 1 * (x₀ ^ 2 * x₁ ^ 2) + c 2 * (x₀ ^ 2 * x₁ * x₂) +
      c 3 * (x₀ * x₁ ^ 3) + c 4 * (x₀ * x₁ ^ 2 * x₂) +
      c 5 * (x₀ * x₂ ^ 2 * (a * x₀ + b * x₁ + x₂)) +
      c 6 * (x₁ * x₂ ^ 2 * (a * x₀ + b * x₁ + x₂)) +
      c 7 * (x₂ ^ 3 * (a * x₀ + b * x₁ + x₂)) +
      c 8 * (x₀ * x₂ * (a * x₀ + b * x₁ + x₂) ^ 2) +
      c 9 * (x₁ * x₂ * (a * x₀ + b * x₁ + x₂) ^ 2) = 0 := fun x₀ x₁ x₂ ↦ by
    have h0 := congrArg (fun g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 ↦
      eval ![x₀, x₁, x₂] g.1) hc
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h0
    simpa [tabEqPolys, Fin.isValue, add_assoc] using h0
  have p001 := hev 0 0 1; norm_num at p001
  have p101 := hev 1 0 1; have p10m1 := hev 1 0 (-1); have p102 := hev 1 0 2
  have p011 := hev 0 1 1; have p01m1 := hev 0 1 (-1); have p012 := hev 0 1 2
  have ha28 : a ^ 2 * c 8 = 0 := by
    rw [p001] at p101 p10m1 p102
    linear_combination -(p102 - 2 * (p101 + p10m1) - 4 * (p101 - p10m1)) / 6
  have ha8 : a * c 8 = 0 := mul_self_eq_zero.mp (by linear_combination c 8 * ha28)
  have hc58 : c 5 + c 8 = 0 := by
    rw [p001] at p101 p10m1
    linear_combination (p101 - p10m1) / 2 - ha28
  have hb29 : b ^ 2 * c 9 = 0 := by
    rw [p001] at p011 p01m1 p012
    linear_combination -(p012 - 2 * (p011 + p01m1) - 4 * (p011 - p01m1)) / 6
  have hb9 : b * c 9 = 0 := mul_self_eq_zero.mp (by linear_combination c 9 * hb29)
  have hc69 : c 6 + c 9 = 0 := by
    rw [p001] at p011 p01m1
    linear_combination (p011 - p01m1) / 2 - hb29
  have p110 := hev 1 1 0; have p111 := hev 1 1 1; have p11m1 := hev 1 1 (-1)
  have hba : b * c 8 + a * c 9 = 0 := by
    have h5 : c 5 = -c 8 := by linarith
    have h6 : c 6 = -c 9 := by linarith
    rw [p001, h5, h6] at p110 p111 p11m1
    linear_combination (p111 + p11m1) / 2 - p110 - ha8 - hb9
  have h89 : c 8 = 0 ∧ c 9 = 0 := by
    rcases hab with ha | hb
    · have h8 : c 8 = 0 := (mul_eq_zero.mp ha8).resolve_left ha
      have h9 : c 9 = 0 := (mul_eq_zero.mp (by rwa [h8, mul_zero, zero_add] at hba)).resolve_left ha
      exact ⟨h8, h9⟩
    · have h9 : c 9 = 0 := (mul_eq_zero.mp hb9).resolve_left hb
      have h8 : c 8 = 0 := (mul_eq_zero.mp (by rwa [h9, mul_zero, add_zero] at hba)).resolve_left hb
      exact ⟨h8, h9⟩
  have h8 := h89.1; have h9 := h89.2
  have h5 : c 5 = 0 := by linarith
  have h6 : c 6 = 0 := by linarith
  have pm1 := hev 1 (-1) 0; have p210 := hev 2 1 0
  have p211 := hev 2 1 1
  rw [p001, h5, h6, h8, h9] at p110 pm1 p210 p111 p211
  norm_num at p110 pm1 p210 p111 p211
  have h0 : c 0 = 0 := by linarith
  have h1 : c 1 = 0 := by linarith
  have h3 : c 3 = 0 := by linarith
  have h2 : c 2 = 0 := by linarith
  have h4 : c 4 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- Whenever `a ≠ 0` or `b ≠ 0`, the Hessian-kernel subspace `subspaceL a b` has dimension `5`. -/
theorem finrank_subspaceL {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Module.finrank ℝ (subspaceL a b) = 5 := by
  let K := Submodule.span ℝ (Set.range (tabEqPolys a b))
  let evalK : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 →ₗ[ℝ] (K →ₗ[ℝ] ℝ) :=
    LinearMap.mk₂ ℝ (fun g (q : K) ↦ apolarInner q.1 g)
      (fun g₁ g₂ q ↦ by simp) (fun c g q ↦ by simp)
      (fun g q₁ q₂ ↦ by simp) (fun c g q ↦ by simp)
  have hlin := tabEqPolys_linearIndependent hab
  have hK_dim : Module.finrank ℝ K = 10 := by simpa [K] using finrank_span_eq_card hlin
  have hker_eq : subspaceL a b = LinearMap.ker evalK := by
    let d : MvPolynomial (Fin 3) ℝ := linForm ![a, b, 1]
    have hd_eq : d = C a * X 0 + C b * X 1 + X 2 := by
      simp [d, linForm_def, Fin.sum_univ_three, add_assoc]
    have hd_hom : d.IsHomogeneous 1 := isHomogeneous_linForm ![a, b, 1]
    have hl2 : linForm (Pi.single 2 1) = X 2 := by simp [linForm_def, Fin.sum_univ_three]
    have hx2d_hom : (X 2 ^ 2 * d).IsHomogeneous 3 := by
      simpa using ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2).mul hd_hom
    have hd2x2_hom : (d ^ 2 * X 2).IsHomogeneous 3 := by
      simpa using (hd_hom.pow 2).mul (isHomogeneous_X ℝ (2 : Fin 3))
    have hcoeff_ap : ∀ (e : Fin 3 →₀ ℕ) (he : e.degree = 4)
        (g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4),
        apolarInner ⟨monomial e 1, isHomogeneous_monomial 1 he⟩ g = 0 ↔
          g.1.coeff e = 0 := fun e he g ↦ by
      change constantCoeff (diffOp (monomial e 1) g.1) = 0 ↔ g.1.coeff e = 0
      rw [diffOp_monomial, one_smul, constantCoeff_pderivPow]
      have hw : (0 : ℝ) < ((e 0).factorial * (e 1).factorial * (e 2).factorial : ℝ) := by
        positivity
      exact mul_eq_zero.trans ⟨fun h ↦ h.resolve_right hw.ne', fun h ↦ Or.inl h⟩
    ext g
    rw [LinearMap.mem_ker, mem_subspaceL_iff, mem_subspaceU1_iff_coeff_eq_zero,
      mulVec_hessianMatrix_eq_zero_iff_diffOp g.2, mulVec_hessianMatrix_eq_zero_iff_diffOp g.2,
      hl2, diffOp_three_eq_zero_iff hx2d_hom g.2, diffOp_three_eq_zero_iff hd2x2_hom g.2]
    have hker_iff : evalK g = 0 ↔ ∀ i : Fin 10, apolarInner (tabEqPolys a b i) g = 0 := by
      constructor
      · intro h i
        have hi : tabEqPolys a b i ∈ K := Submodule.subset_span ⟨i, rfl⟩
        exact congrArg (fun f : K →ₗ[ℝ] ℝ ↦ f ⟨tabEqPolys a b i, hi⟩) h
      · intro hi; ext ⟨q, hq⟩
        refine Submodule.span_induction (p := fun q _ ↦ apolarInner q g = 0) ?_ (by simp)
          (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hq
        rintro _ ⟨i, rfl⟩; exact hi i
    rw [hker_iff]
    have hexp := exp_degrees
    have hX0 : (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
    have hX1 : (X 1 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 1) 1 := rfl
    have hX2 : (X 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 2 1) 1 := rfl
    have hq_exp : ((tabEqPolys a b 0).1 = monomial exp310 1) ∧
        ((tabEqPolys a b 1).1 = monomial exp220 1) ∧ ((tabEqPolys a b 2).1 = monomial exp211 1) ∧
        ((tabEqPolys a b 3).1 = monomial exp130 1) ∧
        ((tabEqPolys a b 4).1 = monomial exp121 1) := by
      have hX01 : ∀ u v : ℕ, (X 0 : MvPolynomial (Fin 3) ℝ) ^ u * X 1 ^ v =
          monomial (Finsupp.single 0 u + Finsupp.single 1 v) 1 := fun u v ↦ by
        rw [hX0, hX1]; simp only [monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one, monomial_mul_monomial]
      have hX012 : ∀ u v : ℕ, (X 0 : MvPolynomial (Fin 3) ℝ) ^ u * X 1 ^ v * X 2 =
          monomial (Finsupp.single 0 u + Finsupp.single 1 v + Finsupp.single 2 1) 1 :=
        fun u v ↦ by rw [hX01, hX2, monomial_mul_monomial, mul_one]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [tabEqPolys, exp310] using hX01 3 1
      · simpa [tabEqPolys, exp220] using hX01 2 2
      · simpa [tabEqPolys, exp211] using hX012 2 1
      · simpa [tabEqPolys, exp130] using hX01 1 3
      · simpa [tabEqPolys, exp121] using hX012 1 2
    have hq_rest : (tabEqPolys a b 5).1 = X 0 * (X 2 ^ 2 * d) ∧
        (tabEqPolys a b 6).1 = X 1 * (X 2 ^ 2 * d) ∧ (tabEqPolys a b 7).1 = X 2 * (X 2 ^ 2 * d) ∧
        (tabEqPolys a b 8).1 = X 0 * (d ^ 2 * X 2) ∧
        (tabEqPolys a b 9).1 = X 1 * (d ^ 2 * X 2) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [tabEqPolys, hd_eq] <;> ring
    have hx2_rel : X 2 * (d ^ 2 * X 2) =
        a • (tabEqPolys a b 5).1 + b • (tabEqPolys a b 6).1 + (tabEqPolys a b 7).1 := by
      rw [hq_rest.1, hq_rest.2.1, hq_rest.2.2.1, hd_eq]; simp only [smul_eq_C_mul]; ring
    have hexp_mpr : ∀ (e : Fin 3 →₀ ℕ) (he : e.degree = 4) (i : Fin 10),
        (tabEqPolys a b i).1 = monomial e 1 → g.1.coeff e = 0 →
        apolarInner (tabEqPolys a b i) g = 0 := fun e he i h1 h2 ↦ by
      rw [show tabEqPolys a b i = ⟨monomial e 1, isHomogeneous_monomial 1 he⟩ from Subtype.ext h1]
      exact (hcoeff_ap e he g).mpr h2
    have hexp_mp : ∀ (e : Fin 3 →₀ ℕ) (he : e.degree = 4) (i : Fin 10),
        (tabEqPolys a b i).1 = monomial e 1 → apolarInner (tabEqPolys a b i) g = 0 →
        g.1.coeff e = 0 := fun e he i h1 h2 ↦ by
      rw [show tabEqPolys a b i = ⟨monomial e 1, isHomogeneous_monomial 1 he⟩
        from Subtype.ext h1] at h2
      exact (hcoeff_ap e he g).mp h2
    have hrest_ap : ∀ (i : Fin 10) (p : MvPolynomial (Fin 3) ℝ), (tabEqPolys a b i).1 = p →
        (apolarInner (tabEqPolys a b i) g = 0 ↔ constantCoeff (diffOp p g.1) = 0) :=
      fun i p hp ↦ by rw [← hp]; rfl
    constructor
    · rintro ⟨⟨h0, h1, h2, h3, h4⟩, hx2d, hd2x2⟩ i; fin_cases i
      · exact hexp_mpr exp310 hexp.1 0 hq_exp.1 h0
      · exact hexp_mpr exp220 hexp.2.1 1 hq_exp.2.1 h1
      · exact hexp_mpr exp211 hexp.2.2.1 2 hq_exp.2.2.1 h2
      · exact hexp_mpr exp130 hexp.2.2.2.1 3 hq_exp.2.2.2.1 h3
      · exact hexp_mpr exp121 hexp.2.2.2.2 4 hq_exp.2.2.2.2 h4
      · exact (hrest_ap 5 _ hq_rest.1).mpr (hx2d 0)
      · exact (hrest_ap 6 _ hq_rest.2.1).mpr (hx2d 1)
      · exact (hrest_ap 7 _ hq_rest.2.2.1).mpr (hx2d 2)
      · exact (hrest_ap 8 _ hq_rest.2.2.2.1).mpr (hd2x2 0)
      · exact (hrest_ap 9 _ hq_rest.2.2.2.2).mpr (hd2x2 1)
    · intro hi
      refine ⟨⟨hexp_mp exp310 hexp.1 0 hq_exp.1 (hi 0),
          hexp_mp exp220 hexp.2.1 1 hq_exp.2.1 (hi 1),
          hexp_mp exp211 hexp.2.2.1 2 hq_exp.2.2.1 (hi 2),
          hexp_mp exp130 hexp.2.2.2.1 3 hq_exp.2.2.2.1 (hi 3),
          hexp_mp exp121 hexp.2.2.2.2 4 hq_exp.2.2.2.2 (hi 4)⟩, fun k ↦ ?_, fun k ↦ ?_⟩
      · fin_cases k
        · exact (hrest_ap 5 _ hq_rest.1).mp (hi 5)
        · exact (hrest_ap 6 _ hq_rest.2.1).mp (hi 6)
        · exact (hrest_ap 7 _ hq_rest.2.2.1).mp (hi 7)
      · fin_cases k
        · exact (hrest_ap 8 _ hq_rest.2.2.2.1).mp (hi 8)
        · exact (hrest_ap 9 _ hq_rest.2.2.2.2).mp (hi 9)
        · change constantCoeff (diffOp (X 2 * (d ^ 2 * X 2)) g.1) = 0
          have h5 : constantCoeff (diffOp (tabEqPolys a b 5).1 g.1) = 0 := hi 5
          have h6 : constantCoeff (diffOp (tabEqPolys a b 6).1 g.1) = 0 := hi 6
          have h7 : constantCoeff (diffOp (tabEqPolys a b 7).1 g.1) = 0 := hi 7
          rw [hx2_rel, map_add, map_add, map_smul, map_smul]; simp [h5, h6, h7]
  have hsum := finrank_subspace_eq_fifteen_sub K
  rw [← hker_eq, hK_dim] at hsum; omega

/-- Whenever `a ≠ 0` or `b ≠ 0`, the linear span of `faceTab a b` has dimension at most `5`. -/
theorem finrank_span_faceTab_le {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ
      (faceTab a b : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4))) ≤ 5 := by
  calc Module.finrank ℝ (Submodule.span ℝ
        (faceTab a b : Set (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4)))
      ≤ Module.finrank ℝ (subspaceL a b) := Submodule.finrank_mono (span_faceTab_le_subspaceL a b)
    _ = 5 := finrank_subspaceL hab

end DimensionTab

/-! ### Part 4: Compiling Source-Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- **Line 895 counterexample (`L_{a,b}` two-condition omission)**: for any `a, b : ℝ`, the
ternary quartic `g = X 0 * X 1 ^ 3` satisfies both literal line-895 kernel equations
`H_g(e₀) *ᵥ e₁ = 0` and `H_g(e₂) *ᵥ ![a, b, 1] = 0`, yet fails `H_g(e₁) *ᵥ e₀ = 0` and lies
outside `subspaceL a b`. -/
theorem erratum_subspaceL_two_conditions_counterexample (a b : ℝ) :
    let g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
      ⟨X 0 * X 1 ^ 3, by
        simpa using (isHomogeneous_X ℝ (0 : Fin 3)).mul ((isHomogeneous_X ℝ (1 : Fin 3)).pow 3)⟩
    ((hessianMatrix g.1).map (eval (Pi.single 0 1))) *ᵥ Pi.single 1 1 = 0 ∧
      ((hessianMatrix g.1).map (eval (Pi.single 2 1))) *ᵥ ![a, b, 1] = 0 ∧
      ((hessianMatrix g.1).map (eval (Pi.single 1 1))) *ᵥ Pi.single 0 1 ≠ 0 ∧
      g ∉ subspaceL a b := by
  let g : MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 4 :=
    ⟨X 0 * X 1 ^ 3, by
      simpa using (isHomogeneous_X ℝ (0 : Fin 3)).mul ((isHomogeneous_X ℝ (1 : Fin 3)).pow 3)⟩
  have hpd : ∀ (i j : Fin 3) (v : Fin 3 → ℝ),
      eval v (pderiv i (pderiv j g.1)) =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3 * v 1 ^ 2
        else if i = 1 ∧ j = 1 then 6 * v 0 * v 1 else 0 := fun i j v ↦ by
    have h0 : pderiv (0 : Fin 3) g.1 = X 1 ^ 3 := by
      simp [g, pderiv_X]
    have h1 : pderiv (1 : Fin 3) g.1 = C 3 * X 0 * X 1 ^ 2 := by
      simp [g, pderiv_X, map_ofNat]; ring
    have h2 : pderiv (2 : Fin 3) g.1 = 0 := by
      simp [g, pderiv_X]
    fin_cases j
    · change eval v (pderiv i (pderiv 0 g.1)) = _
      rw [h0]; fin_cases i <;> simp [pderiv_X]
    · change eval v (pderiv i (pderiv 1 g.1)) = _
      rw [h1]; fin_cases i <;> simp [pderiv_X] <;> ring
    · change eval v (pderiv i (pderiv 2 g.1)) = _
      rw [h2]; fin_cases i <;> simp
  have he0 : ((hessianMatrix g.1).map (eval (Pi.single 0 1))) *ᵥ Pi.single 1 1 = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply,
      Fin.sum_univ_three, hpd, Pi.zero_apply]
    fin_cases i <;> simp
  have he2 : ((hessianMatrix g.1).map (eval (Pi.single 2 1))) *ᵥ ![a, b, 1] = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply,
      Fin.sum_univ_three, hpd, Pi.zero_apply]
    fin_cases i <;> simp
  have he1 : ((hessianMatrix g.1).map (eval (Pi.single 1 1))) *ᵥ Pi.single 0 1 ≠ 0 := by
    intro h0
    have hcomp := congrFun h0 1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply,
      Fin.sum_univ_three, hpd, Pi.zero_apply] at hcomp
    norm_num at hcomp
  exact ⟨he0, he2, he1, fun hmem ↦ he1 hmem.1.2⟩

/-- **Line 906 counterexample (extra zero of the printed perturbation form)**: the printed form
`f = (X 0 + X 2)^4 + (X 1 + X 2)^4 + (2 X 0 + X 2)^4 + (2 X 1 + X 2)^4` in `\label{lem:dimFu1}`
has `hessianForm f` vanishing on `S² × S²` at `x = (√3)⁻¹ • ![-1, -1, 1]`,
`y = (√6)⁻¹ • ![-1, -1, 2]`, which is projectively distinct from both `(e₀, e₁)` and
`(e₁, e₀)`. -/
theorem erratum_dimFu1_f_extra_zero_counterexample :
    let f : MvPolynomial (Fin 3) ℝ :=
      (X 0 + X 2) ^ 4 + (X 1 + X 2) ^ 4 + (2 * X 0 + X 2) ^ 4 + (2 * X 1 + X 2) ^ 4
    let x : Fin 3 → ℝ := (Real.sqrt 3)⁻¹ • ![-1, -1, 1]
    let y : Fin 3 → ℝ := (Real.sqrt 6)⁻¹ • ![-1, -1, 2]
    (∑ i : Fin 3, x i ^ 2) = 1 ∧
      (∑ i : Fin 3, y i ^ 2) = 1 ∧
      eval (Sum.elim x y) (hessianForm f) = 0 ∧
      (∀ r : ℝ, x ≠ r • Pi.single 0 1) ∧
      (∀ r : ℝ, x ≠ r • Pi.single 1 1) := by
  let f : MvPolynomial (Fin 3) ℝ :=
    (X 0 + X 2) ^ 4 + (X 1 + X 2) ^ 4 + (2 * X 0 + X 2) ^ 4 + (2 * X 1 + X 2) ^ 4
  let x : Fin 3 → ℝ := (Real.sqrt 3)⁻¹ • ![-1, -1, 1]
  let y : Fin 3 → ℝ := (Real.sqrt 6)⁻¹ • ![-1, -1, 2]
  have hx_sph : (∑ i : Fin 3, x i ^ 2) = 1 := by
    simp only [x, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne3]; linarith
  have hy_sph : (∑ i : Fin 3, y i ^ 2) = 1 := by
    simp only [y, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hne6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne6]; linarith
  have hzero : eval (Sum.elim x y) (hessianForm f) = 0 := by
    have hev4 : ∀ (v : Fin 3 → ℝ),
        eval (Sum.elim x y) (hessianForm ((∑ i : Fin 3, C (v i) * X i) ^ 4)) =
          12 * ((∑ i, v i * x i) * (∑ i, v i * y i)) ^ 2 := fun v ↦ by
      rw [hessianForm_fourthPower]; simp [smul_eq_C_mul]
    have hf_eq : f =
        (∑ i : Fin 3, C (![1, 0, 1] i) * X i) ^ 4 + (∑ i : Fin 3, C (![0, 1, 1] i) * X i) ^ 4 +
        (∑ i : Fin 3, C (![2, 0, 1] i) * X i) ^ 4 + (∑ i : Fin 3, C (![0, 2, 1] i) * X i) ^ 4 := by
      simp [f, Fin.sum_univ_three, map_ofNat]
    rw [hf_eq]
    simp only [hessianForm_add, map_add, hev4]
    simp only [x, y, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hx_ne0 : ∀ r : ℝ, x ≠ r • Pi.single 0 1 := fun r h ↦ by
    have h2 := congrFun h 2
    simp only [x, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Pi.single_eq_of_ne
      (by decide : (2 : Fin 3) ≠ 0), mul_one, mul_zero] at h2
    exact inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' h2
  have hx_ne1 : ∀ r : ℝ, x ≠ r • Pi.single 1 1 := fun r h ↦ by
    have h2 := congrFun h 2
    simp only [x, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Pi.single_eq_of_ne
      (by decide : (2 : Fin 3) ≠ 1), mul_one, mul_zero] at h2
    exact inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' h2
  exact ⟨hx_sph, hy_sph, hzero, hx_ne0, hx_ne1⟩

end ErrataCounterexamples

end Papers.arxiv_2404_14440

