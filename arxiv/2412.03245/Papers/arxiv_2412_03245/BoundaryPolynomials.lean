module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Rahul Maurya, P. Muthukumar,
   "Automorphisms of subalgebras of bounded analytic functions", arXiv:2412.03245,
   https://arxiv.org/abs/2412.03245v2, DOI: https://doi.org/10.1016/j.jmaa.2025.129804. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Automorphisms of subalgebras of bounded analytic functions
Authors: Kanha Behera, Rahul Maurya, P. Muthukumar
Source: arXiv:2412.03245 (v2), https://arxiv.org/abs/2412.03245v2
Journal / DOI: J. Math. Anal. Appl. (2025), https://doi.org/10.1016/j.jmaa.2025.129804
Copyright © 2024–2025 Kanha Behera, Rahul Maurya, P. Muthukumar (retained under CC BY 4.0).
Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
paper above; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2412_03245.PrincipalSubalgebras

open scoped NonUnitalAlgEquiv

/-!
# Boundary-Root Polynomial Subalgebras and Boundary-Zero Automorphism Classifications

This module formalizes the boundary-root polynomial automorphism criterion from Section 5 and
the explicit boundary-zero principal subalgebra classifications
from Section 6 of Behera, Maurya, and Muthukumar (`arXiv:2412.03245v2`):

1. **Polynomial embedding and boundary-root polynomials**: the injective $\mathbb{C}$-algebra
   embedding `polynomialToHInfty`, factored polynomials `boundaryRootPoly` with
   exact root-multiplicity sum formula, and their $H^\infty(\mathbb{D})$ images
   `boundaryRootHInfty`.
2. **Root-multiplicity criterion on $\psi H^\infty$**: for $\varphi \in \mathrm{Aut}(\mathbb{D})$
   and $\psi(z) = \prod_{j=1}^k (z - w_j)^{n_j}$ ($|w_j| = 1$, $n_j \ge 1$), $C_\varphi$ restricts
   to an automorphism of $\psi H^\infty$ iff $\mathrm{mult}_\psi(\varphi(w_j)) =
   \mathrm{mult}_\psi(w_j)$ for all $j$ (equivalently on all of $\partial\mathbb{D}$).
3. **Single boundary zero at $1$ or $w \in \mathbb{T}$**: `boundaryFixedOneDiscAut`
   parameterizing $\varphi(1) = 1$, and full automorphism classifications of $(z - 1)^m H^\infty$
   and $(z - w)^m H^\infty$ ($m \ge 1$).
4. **Two boundary zeros at $\{1, -1\}$ or $\{w_1, w_2\} \subseteq \mathbb{T}$**:
   `realUnitDisc`, `twoPointBoundaryDiscAut`, and full classifications of
   automorphisms of $(z^2 - 1)^m H^\infty$, $(z - 1)^m (z + 1)^n H^\infty$ ($m \ne n$),
   $(z - w_1)^m (z - w_2)^m H^\infty$, and $(z - w_1)^m (z - w_2)^n H^\infty$ ($m \ne n$).

## Main declarations

* `polynomialToHInfty`, `boundaryRootPoly`, `boundaryRootHInfty`,
  `rootMultiplicity_boundaryRootPoly`.
* `bijOn_hInftyCompAut_boundaryRootHInfty_iff`,
  `bijOn_hInftyCompAut_boundaryRootHInfty_iff_forall_sphere`.
* `boundaryFixedOneDiscAut`, `discAutMap_one_eq_one_iff`,
  `bijOn_hInftyCompAut_sub_one_pow_iff`,
  `exists_boundaryFixedOneDiscAut_of_sub_one_pow_aut`,
  `exists_nonUnitalAlgEquiv_sub_one_pow_iff`,
  `bijOn_hInftyCompAut_sub_circle_pow_iff`,
  `exists_nonUnitalAlgEquiv_sub_circle_pow_iff`.
* `realUnitDisc`, `discAutMap_one_and_neg_one_eq_iff`,
  `discAutMap_swap_one_neg_one_iff`, `bijOn_hInftyCompAut_sq_sub_one_pow_iff`,
  `exists_nonUnitalAlgEquiv_sq_sub_one_pow_iff`,
  `bijOn_hInftyCompAut_sub_one_pow_mul_add_one_pow_iff`,
  `exists_nonUnitalAlgEquiv_sub_one_pow_mul_add_one_pow_iff`,
  `twoPointBoundaryDiscAut`, `bijOn_hInftyCompAut_sub_pow_mul_sub_pow_same_iff`,
  `bijOn_hInftyCompAut_sub_pow_mul_sub_pow_ne_iff`.

## Source correspondence

* `KRM_JMAA_Final.tex` (`arXiv:2412.03245v2`):
  - Theorem 5.3 (`\label{Poly1}`, lines 734–802):
    `bijOn_hInftyCompAut_boundaryRootHInfty_iff`,
    `bijOn_hInftyCompAut_boundaryRootHInfty_iff_forall_sphere`.
  - Proposition 6.7 (`\label{boundaryzero1}`, lines 979–986) and line 988:
    `boundaryFixedOneDiscAut`, `boundaryFixedOneDiscAut_eq_mul_specialDiscAut`,
    `discAutMap_one_eq_one_iff`, `bijOn_hInftyCompAut_sub_one_pow_iff`,
    `exists_boundaryFixedOneDiscAut_of_sub_one_pow_aut`,
    `exists_nonUnitalAlgEquiv_sub_one_pow_iff`,
    `bijOn_hInftyCompAut_sub_circle_pow_iff`,
    `exists_nonUnitalAlgEquiv_sub_circle_pow_iff`.
  - Proposition 6.8 (`\label{boundzero1min1same}`, lines 990–999): `realUnitDisc`,
    `discAutMap_one_and_neg_one_eq_iff`, `discAutMap_swap_one_neg_one_iff`,
    `bijOn_hInftyCompAut_sq_sub_one_pow_iff`,
    `exists_discAut_of_sq_sub_one_pow_aut`,
    `exists_nonUnitalAlgEquiv_sq_sub_one_pow_iff`.
  - Corollary 6.9 (`\label{boundzero1min1dif}`, lines 1002–1004) and lines 1010–1011:
    `bijOn_hInftyCompAut_sub_one_pow_mul_add_one_pow_iff`,
    `exists_discAut_of_sub_one_pow_mul_add_one_pow_aut`,
    `exists_nonUnitalAlgEquiv_sub_one_pow_mul_add_one_pow_iff`,
    `twoPointBoundaryDiscAut`, `exists_discAut_map_eq_one_and_neg_one`,
    `bijOn_hInftyCompAut_sub_pow_mul_sub_pow_same_iff`,
    `exists_nonUnitalAlgEquiv_sub_pow_mul_sub_pow_same_iff`,
    `bijOn_hInftyCompAut_sub_pow_mul_sub_pow_ne_iff`,
    `exists_nonUnitalAlgEquiv_sub_pow_mul_sub_pow_ne_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

/-! ### 1. Polynomial embedding into $H^\infty(\mathbb{D})$ and boundary-root polynomials -/

section PolynomialEmbedding

/-- Canonical unital $\mathbb{C}$-algebra homomorphism embedding complex polynomials into
$H^\infty(\mathbb{D})$ via $A(\mathbb{D})$. -/
noncomputable def polynomialToHInfty : Polynomial ℂ →ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) :=
  diskAlgebraToHInfty.comp polynomialToDiskAlgebra

lemma polynomialToHInfty_def :
    polynomialToHInfty = diskAlgebraToHInfty.comp polynomialToDiskAlgebra := rfl

@[simp, grind =]
lemma coe_polynomialToHInfty_apply (P : Polynomial ℂ) (z : ball (0 : ℂ) 1) :
    (polynomialToHInfty P).1 z = P.eval z.1 := by
  rw [polynomialToHInfty_def, AlgHom.comp_apply, coe_diskAlgebraToHInfty_apply,
    coe_polynomialToDiskAlgebra_apply]

@[grind =]
lemma bcfZeroExtend_polynomialToHInfty_of_mem (P : Polynomial ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (polynomialToHInfty P).1 z = P.eval z := by
  rw [bcfZeroExtend_of_mem _ hz, coe_polynomialToHInfty_apply]

@[simp, grind =]
lemma polynomialToHInfty_X : polynomialToHInfty Polynomial.X = hInftyCoord := by
  apply Subtype.ext; ext z; simp

@[simp, grind =]
lemma polynomialToHInfty_C (c : ℂ) : polynomialToHInfty (Polynomial.C c) = algebraMap ℂ _ c := by
  apply Subtype.ext; ext z; simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluating complex polynomials in $H^\infty(\mathbb{D})$ is injective. -/
theorem polynomialToHInfty_injective : Function.Injective polynomialToHInfty := by
  rw [injective_iff_map_eq_zero]; intro P hP0; by_contra hP; classical
  let x : ℕ → ℂ := fun m ↦ ((m : ℂ) + 2)⁻¹
  have hx_inj : Function.Injective x := fun _ _ hm ↦
    Nat.cast_injective (add_right_cancel (inv_inj.mp hm))
  have hx_ball : ∀ m : ℕ, x m ∈ ball (0 : ℂ) 1 := fun m ↦ by
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [mem_ball_zero_iff, show x m = (((m : ℝ) + 2 : ℝ) : ℂ)⁻¹ by push_cast; rfl, norm_inv,
      Complex.norm_of_nonneg hpos.le]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hx_mem : ∀ m : ℕ, x m ∈ P.roots.toFinset := fun m ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot,
      ← coe_polynomialToHInfty_apply P ⟨x m, hx_ball m⟩, hP0]; rfl
  have hcard := Finset.card_le_card (show (Finset.range (P.roots.toFinset.card + 1)).image x ⊆
      P.roots.toFinset from fun _ hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩; exact hx_mem m)
  rw [Finset.card_image_of_injective _ hx_inj, Finset.card_range] at hcard; omega

/-- Factored polynomial $\prod_{j=1}^k (X - w_j)^{n_j}$ over $\mathbb{C}$. -/
noncomputable def boundaryRootPoly {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) : Polynomial ℂ :=
  ∏ j : Fin k, (Polynomial.X - Polynomial.C (w j)) ^ n j

lemma boundaryRootPoly_def {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    boundaryRootPoly w n = ∏ j : Fin k, (Polynomial.X - Polynomial.C (w j)) ^ n j := rfl

/-- Every `boundaryRootPoly w n` is monic. -/
theorem monic_boundaryRootPoly {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    (boundaryRootPoly w n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (w j)).pow (n j)

/-- Every `boundaryRootPoly w n` is nonzero. -/
theorem boundaryRootPoly_ne_zero {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    boundaryRootPoly w n ≠ 0 := (monic_boundaryRootPoly w n).ne_zero

@[simp, grind =]
lemma eval_boundaryRootPoly {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) (z : ℂ) :
    (boundaryRootPoly w n).eval z = ∏ j : Fin k, (z - w j) ^ n j := by
  simp [boundaryRootPoly_def, Polynomial.eval_prod]

private lemma rootMultiplicity_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (n : ι → ℕ) (z : ℂ) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (w j)) ^ n j).rootMultiplicity z =
      ∑ j ∈ s.filter (fun j ↦ w j = z), n j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.filter_empty, Finset.sum_empty, ← Polynomial.C_1] using
      Polynomial.rootMultiplicity_C (1 : ℂ) z
  | @insert a s has ih =>
    have hmon₁ := (Polynomial.monic_X_sub_C (w a)).pow (n a)
    have hmon₂ := Polynomial.monic_prod_of_monic s _ fun j _ ↦
      (Polynomial.monic_X_sub_C (w j)).pow (n j)
    rw [Finset.prod_insert has, Polynomial.rootMultiplicity_mul (hmon₁.mul hmon₂).ne_zero, ih,
      Finset.filter_insert]
    by_cases hwz : w a = z
    · rw [ite_eq_left hwz, Finset.sum_insert (by simpa only [Finset.mem_filter, has,
        false_and] using not_false), hwz, Polynomial.rootMultiplicity_X_sub_C_pow]
    · rw [ite_eq_right hwz, Polynomial.rootMultiplicity_eq_zero, zero_add]
      rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact pow_ne_zero (n a) (sub_ne_zero.mpr (Ne.symm hwz))

/-- The root multiplicity of `boundaryRootPoly w n` at $z \in \mathbb{C}$ equals the sum of the
exponents $n_j$ over all indices $j$ with $w_j = z$. -/
theorem rootMultiplicity_boundaryRootPoly {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) (z : ℂ) :
    (boundaryRootPoly w n).rootMultiplicity z = ∑ j ∈ Finset.univ.filter (fun j ↦ w j = z), n j :=
  rootMultiplicity_prod_X_sub_C_pow Finset.univ w n z

/-- Image in $H^\infty(\mathbb{D})$ of $\psi(z) = \prod_{j=1}^k (z - w_j)^{n_j}$. -/
noncomputable def boundaryRootHInfty {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    HInftyBanachAlg (ball (0 : ℂ) 1) := polynomialToHInfty (boundaryRootPoly w n)

lemma boundaryRootHInfty_def {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    boundaryRootHInfty w n = polynomialToHInfty (boundaryRootPoly w n) := rfl

@[simp, grind =]
lemma coe_boundaryRootHInfty_apply {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) (z : ball (0 : ℂ) 1) :
    (boundaryRootHInfty w n).1 z = ∏ j : Fin k, (z.1 - w j) ^ n j := by
  rw [boundaryRootHInfty_def, coe_polynomialToHInfty_apply, eval_boundaryRootPoly]

/-- Product expansion of `boundaryRootHInfty w n` in $H^\infty(\mathbb{D})$. -/
theorem boundaryRootHInfty_eq_prod {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    boundaryRootHInfty w n = ∏ j : Fin k, (hInftyCoord - algebraMap ℂ _ (w j)) ^ n j := by
  rw [boundaryRootHInfty_def, boundaryRootPoly_def, map_prod]; simp

/-- Every `boundaryRootHInfty w n` is nonzero in $H^\infty(\mathbb{D})$. -/
theorem boundaryRootHInfty_ne_zero {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    boundaryRootHInfty w n ≠ 0 := fun h ↦
  boundaryRootPoly_ne_zero w n <| polynomialToHInfty_injective (h.trans (map_zero _).symm)

end PolynomialEmbedding

/-! ### 2. Boundary root-multiplicity criterion for $\psi H^\infty$ (Theorem 5.3) -/

section BoundaryRootMultiplicityTheorem

private lemma tendsto_inv_nat_add_two :
    Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine (h.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
  dsimp only [Function.comp_apply]; push_cast; ring

private lemma rootMultiplicity_le_of_hInftyCompAut_eq_mul {P : Polynomial ℂ} (hP : P ≠ 0)
    (φ : TauCeti.unitDiscAut) (g : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hEq : hInftyCompAut φ (polynomialToHInfty P) = polynomialToHInfty P * g)
    {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    P.rootMultiplicity u ≤ P.rootMultiplicity (discAutMap φ u) := by
  set m₁ := P.rootMultiplicity u; set m₂ := P.rootMultiplicity (discAutMap φ u)
  by_contra! hlt
  let Q₁ : Polynomial ℂ := P /ₘ (Polynomial.X - Polynomial.C u) ^ m₁
  let Q₂ : Polynomial ℂ := P /ₘ (Polynomial.X - Polynomial.C (discAutMap φ u)) ^ m₂
  have hP₁ : (Polynomial.X - Polynomial.C u) ^ m₁ * Q₁ = P :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P u
  have hP₂ : (Polynomial.X - Polynomial.C (discAutMap φ u)) ^ m₂ * Q₂ = P :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P (discAutMap φ u)
  have hQ₂_ne : Q₂.eval (discAutMap φ u) ≠ 0 :=
    Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero (discAutMap φ u) hP
  have hu_cl : u ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hu
  obtain ⟨h, hh_unit, hh_eq⟩ := exists_isUnit_diskAlgebra_comp_coord_sub φ hu_cl rfl
  have hh_u_ne : h.1 ⟨u, hu_cl⟩ ≠ 0 := isUnit_diskAlgebra_iff.mp hh_unit ⟨u, hu_cl⟩
  have hh_eval : ∀ z : closedBall (0 : ℂ) 1,
      discAutMap φ z.1 - discAutMap φ u = (z.1 - u) * h.1 z := fun z ↦ by
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg (fun F : DiskAlgebra ↦ F.1 z) hh_eq
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let r : ℕ → ℝ := fun m ↦ 1 - δ m
  let z : ℕ → ℂ := fun m ↦ (r m : ℂ) * u
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by dsimp only [δ]; positivity
  have hr_mem : ∀ m : ℕ, r m ∈ Ico (0 : ℝ) 1 := fun m ↦ by
    have hle : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ⟨by dsimp only [r, δ]; linarith, by dsimp only [r]; linarith [hδ_pos m]⟩
  have hz_ball : ∀ m : ℕ, z m ∈ ball (0 : ℂ) 1 := fun m ↦
    ofReal_mul_mem_ball_of_mem_Ico (hr_mem m) hu_cl
  have hz_cl : ∀ m : ℕ, z m ∈ closedBall (0 : ℂ) 1 := fun m ↦ ball_subset_closedBall (hz_ball m)
  have hnorm_sub : ∀ m : ℕ, ‖z m - u‖ = δ m := fun m ↦ by
    rw [show z m - u = (-(δ m : ℝ) : ℂ) * u by dsimp only [z, r]; push_cast; ring, norm_mul,
      mem_sphere_zero_iff_norm.mp hu, mul_one, norm_neg, Complex.norm_of_nonneg (hδ_pos m).le]
  have hineq : ∀ m : ℕ, ‖h.1 ⟨z m, hz_cl m⟩‖ ^ m₂ * ‖Q₂.eval (discAutMap φ (z m))‖ ≤
      (δ m) ^ (m₁ - m₂) * (‖Q₁.eval (z m)‖ * ‖g‖) := fun m ↦ by
    have hpt := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ ‖F.1 ⟨z m, hz_ball m⟩‖) hEq
    have hlhs : ‖(hInftyCompAut φ (polynomialToHInfty P)).1 ⟨z m, hz_ball m⟩‖ =
        (δ m) ^ m₂ * (‖h.1 ⟨z m, hz_cl m⟩‖ ^ m₂ * ‖Q₂.eval (discAutMap φ (z m))‖) := by
      rw [coe_hInftyCompAut_apply, coe_polynomialToHInfty_apply, ← hP₂]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hh_eval ⟨z m, hz_cl m⟩, mul_pow, norm_mul, norm_pow, hnorm_sub m,
        mul_assoc]
    have hrhs : ‖(polynomialToHInfty P * g).1 ⟨z m, hz_ball m⟩‖ ≤
        (δ m) ^ m₂ * ((δ m) ^ (m₁ - m₂) * (‖Q₁.eval (z m)‖ * ‖g‖)) := by
      change ‖(polynomialToHInfty P).1 ⟨z m, hz_ball m⟩ * g.1 ⟨z m, hz_ball m⟩‖ ≤ _
      rw [coe_polynomialToHInfty_apply, ← hP₁]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, norm_mul, norm_pow, hnorm_sub m]
      rw [show (δ m) ^ m₁ = (δ m) ^ m₂ * (δ m) ^ (m₁ - m₂) by
        rw [← pow_add, Nat.add_sub_of_le hlt.le], mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_coe_le_norm g.1 ⟨z m, hz_ball m⟩) (norm_nonneg _))
        (pow_nonneg (hδ_pos m).le _)) (pow_nonneg (hδ_pos m).le _)
    rw [hlhs] at hpt
    exact le_of_mul_le_mul_left (hpt.le.trans hrhs) (pow_pos (hδ_pos m) m₂)
  have hr_lim : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_inv_nat_add_two
  have hz_lim : Tendsto z atTop (𝓝 u) := by
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul_const u
  have hφz_lim : Tendsto (fun m : ℕ ↦ discAutMap φ (z m)) atTop (𝓝 (discAutMap φ u)) :=
    (continuousOn_discAutMap_closedBall φ u hu_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
        (Eventually.of_forall hz_cl))
  have hlhs_lim : Tendsto (fun m : ℕ ↦ ‖h.1 ⟨z m, hz_cl m⟩‖ ^ m₂ * ‖Q₂.eval (discAutMap φ (z m))‖)
      atTop (𝓝 (‖h.1 ⟨u, hu_cl⟩‖ ^ m₂ * ‖Q₂.eval (discAutMap φ u)‖)) :=
    ((continuous_norm.continuousAt.tendsto.comp
        (h.1.continuous.tendsto _ |>.comp (tendsto_subtype_rng.mpr hz_lim))).pow m₂).mul
      (continuous_norm.continuousAt.tendsto.comp (Q₂.continuous.tendsto _ |>.comp hφz_lim))
  have hrhs_lim : Tendsto (fun m : ℕ ↦ (δ m) ^ (m₁ - m₂) * (‖Q₁.eval (z m)‖ * ‖g‖))
      atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun m : ℕ ↦ (δ m) ^ (m₁ - m₂)) atTop (𝓝 0) := by
      simpa only [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
        tendsto_inv_nat_add_two.pow (m₁ - m₂)
    simpa only [Function.comp_def, zero_mul] using hpow0.mul
      ((continuous_norm.continuousAt.tendsto.comp (Q₁.continuous.tendsto _ |>.comp hz_lim)).mul
        tendsto_const_nhds)
  have hle0 := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hineq)
  linarith [mul_pos (pow_pos (norm_pos_iff.mpr hh_u_ne) m₂) (norm_pos_iff.mpr hQ₂_ne)]

private lemma rootMultiplicity_eq_of_bijOn_polynomialToHInfty {P : Polynomial ℂ} (hP : P ≠ 0)
    {φ : TauCeti.unitDiscAut}
    (hBij : BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (polynomialToHInfty P))
      (hInftyPrincipalSubalgebra (polynomialToHInfty P)))
    {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    P.rootMultiplicity (discAutMap φ u) = P.rootMultiplicity u := by
  obtain ⟨g, ⟨u_g, rfl⟩, hEq⟩ :=
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff (polynomialToHInfty P) φ).mp hBij
  have hle₁ := rootMultiplicity_le_of_hInftyCompAut_eq_mul hP φ (u_g : _) hEq hu
  have hEq_inv : hInftyCompAut φ⁻¹ (polynomialToHInfty P) =
      polynomialToHInfty P * hInftyCompAut φ⁻¹ (↑u_g⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
    have hsymm := congrArg (hInftyCompAut φ).symm hEq
    rw [AlgEquiv.symm_apply_apply, map_mul, hInftyCompAut_symm] at hsymm
    calc hInftyCompAut φ⁻¹ (polynomialToHInfty P)
        = (hInftyCompAut φ⁻¹ (polynomialToHInfty P) * hInftyCompAut φ⁻¹ (u_g : _)) *
            hInftyCompAut φ⁻¹ (↑u_g⁻¹ : _) := by
          rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
      _ = polynomialToHInfty P * hInftyCompAut φ⁻¹ (↑u_g⁻¹ : _) := by rw [← hsymm]
  have hle₂ := rootMultiplicity_le_of_hInftyCompAut_eq_mul hP φ⁻¹ _ hEq_inv
    (mapsTo_discAutMap_sphere φ hu)
  rw [discAutMap_inv_apply_of_mem_closedBall φ (sphere_subset_closedBall hu)] at hle₂
  exact le_antisymm hle₂ hle₁

private lemma boundaryRootPoly_eq_prod_image {k : ℕ} (w : Fin k → ℂ) (n : Fin k → ℕ) :
    boundaryRootPoly w n = ∏ u ∈ Finset.univ.image w,
      (Polynomial.X - Polynomial.C u) ^ ((boundaryRootPoly w n).rootMultiplicity u) := by
  classical
  conv_lhs =>
    rw [boundaryRootPoly_def, ← Finset.prod_fiberwise_of_maps_to (g := w) (t := Finset.univ.image w)
      (fun j hj ↦ Finset.mem_image_of_mem w hj)]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
    Finset.prod_pow_eq_pow_sum, rootMultiplicity_boundaryRootPoly]

private lemma mem_image_iff_rootMultiplicity_boundaryRootPoly_pos {k : ℕ} (w : Fin k → ℂ)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j) (u : ℂ) :
    u ∈ Finset.univ.image w ↔ 0 < (boundaryRootPoly w n).rootMultiplicity u := by
  classical
  rw [rootMultiplicity_boundaryRootPoly, Finset.mem_image]
  refine ⟨fun ⟨j, _, hj⟩ ↦ (Nat.one_le_iff_ne_zero.mp (hn j)).bot_lt.trans_le
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)), fun hpos ↦ ?_⟩
  obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty
    (s := Finset.univ.filter (fun i ↦ w i = u)) fun hemp ↦ by
    rw [hemp, Finset.sum_empty] at hpos; exact lt_irrefl 0 hpos
  exact ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩

/-- **Boundary-root polynomial automorphism characterization**: for
$\varphi \in \mathrm{Aut}(\mathbb{D})$ and $\psi(z) = \prod_{j=1}^k (z - w_j)^{n_j}$ with
$|w_j| = 1$ and $1 \le n_j$ for all $j$, $C_\varphi$ maps $\psi H^\infty$ bijectively onto itself
if and only if $\mathrm{mult}_\psi(\varphi(w_j)) = \mathrm{mult}_\psi(w_j)$ for all $j$. -/
theorem bijOn_hInftyCompAut_boundaryRootHInfty_iff {k : ℕ} {w : Fin k → ℂ}
    (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1) {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (boundaryRootHInfty w n))
      (hInftyPrincipalSubalgebra (boundaryRootHInfty w n)) ↔
      ∀ j : Fin k, (boundaryRootPoly w n).rootMultiplicity (discAutMap φ (w j)) =
        (boundaryRootPoly w n).rootMultiplicity (w j) := by
  refine ⟨fun hBij j ↦ rootMultiplicity_eq_of_bijOn_polynomialToHInfty
    (boundaryRootPoly_ne_zero w n) hBij (hw j), fun hmult ↦ ?_⟩
  classical
  let P := boundaryRootPoly w n; let S : Finset ℂ := Finset.univ.image w
  have hS_sph : ∀ u ∈ S, u ∈ sphere (0 : ℂ) 1 := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; exact hw j
  have hmult_S : ∀ u ∈ S, P.rootMultiplicity (discAutMap φ u) = P.rootMultiplicity u :=
    fun u hu ↦ by rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; exact hmult j
  have hmaps_S : ∀ u ∈ S, discAutMap φ u ∈ S := fun u hu ↦ by
    rw [mem_image_iff_rootMultiplicity_boundaryRootPoly_pos w hn, hmult_S u hu]
    exact (mem_image_iff_rootMultiplicity_boundaryRootPoly_pos w hn u).mp hu
  have hinj_S : InjOn (discAutMap φ) (S : Set ℂ) :=
    (bijOn_discAutMap_sphere φ).injOn.mono fun u hu ↦ hS_sph u hu
  have hS_img : S.image (discAutMap φ) = S := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ by rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hmaps_S u hu)
    (by rw [Finset.card_image_of_injOn hinj_S])
  have hψ_prod : boundaryRootHInfty w n =
      ∏ u ∈ S, (hInftyCoord - algebraMap ℂ _ u) ^ (P.rootMultiplicity u) := by
    rw [boundaryRootHInfty_def, boundaryRootPoly_eq_prod_image w n, map_prod]; simp [P, S]
  have hdiv : ∀ u ∈ S, ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧
      hInftyCompAut φ hInftyCoord - algebraMap ℂ _ (discAutMap φ u) =
        (hInftyCoord - algebraMap ℂ _ u) * g :=
    fun u hu ↦ exists_isUnit_hInfty_comp_coord_sub φ (sphere_subset_closedBall (hS_sph u hu)) rfl
  let gOf : (u : ℂ) → u ∈ S → HInftyBanachAlg (ball (0 : ℂ) 1) := fun u hu ↦ (hdiv u hu).choose
  let G : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    ∏ u ∈ S.attach, (gOf u.1 u.2) ^ (P.rootMultiplicity u.1)
  have hG_unit : IsUnit G := Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun u _ ↦ ((hdiv u.1 u.2).choose_spec.1).pow _
  refine bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ ⟨G, hG_unit, ?_⟩
  rw [hψ_prod, map_prod]
  conv_lhs => rw [← hS_img, Finset.prod_image hinj_S]
  rw [← Finset.prod_attach S]; conv_rhs => rw [← Finset.prod_attach S]
  dsimp only [G]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hgOf_eq : hInftyCompAut φ hInftyCoord - algebraMap ℂ _ (discAutMap φ u.1) =
      (hInftyCoord - algebraMap ℂ _ u.1) * gOf u.1 u.2 := (hdiv u.1 u.2).choose_spec.2
  rw [map_pow, map_sub, AlgEquiv.commutes, hmult_S u.1 u.2, hgOf_eq, mul_pow]

/-- Circle-wide form of the boundary-root polynomial automorphism criterion: $C_\varphi$ restricts
to an automorphism of $\psi H^\infty$ if and only if $\mathrm{mult}_\psi(\varphi(z)) =
\mathrm{mult}_\psi(z)$ for every $z \in \partial\mathbb{D}$. -/
theorem bijOn_hInftyCompAut_boundaryRootHInfty_iff_forall_sphere {k : ℕ} {w : Fin k → ℂ}
    (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1) {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (boundaryRootHInfty w n))
      (hInftyPrincipalSubalgebra (boundaryRootHInfty w n)) ↔
      ∀ z ∈ sphere (0 : ℂ) 1, (boundaryRootPoly w n).rootMultiplicity (discAutMap φ z) =
        (boundaryRootPoly w n).rootMultiplicity z :=
  ⟨fun hBij _ hz ↦ rootMultiplicity_eq_of_bijOn_polynomialToHInfty
      (boundaryRootPoly_ne_zero w n) hBij hz,
    fun hall ↦ (bijOn_hInftyCompAut_boundaryRootHInfty_iff hw hn φ).mpr fun j ↦ hall (w j) (hw j)⟩

end BoundaryRootMultiplicityTheorem

/-! ### 3. Automorphisms of $(z - 1)^m H^\infty$ and $(z - w)^m H^\infty$ (Proposition 6.7) -/

section SingleBoundaryZero

private lemma exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_iff_bijOn
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ → hInftyPrincipalSubalgebra ψ) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ φ : TauCeti.unitDiscAut,
      BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ∧
        ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_eq_iff,
    ← bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff]

private lemma unitDisc_coe_sub_one_ne_zero (a : Complex.UnitDisc) : (a : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by have hn := a.norm_lt_one; rw [h, norm_one] at hn; exact lt_irrefl 1 hn

/-- The unit-disc automorphism $\varphi_a(z) = \frac{\overline{a - 1}}{a - 1}
\frac{z - a}{1 - \bar{a} z}$ fixing $1 \in \partial\mathbb{D}$ and mapping $a \in \mathbb{D}$ to
$0$. -/
noncomputable def boundaryFixedOneDiscAut (a : Complex.UnitDisc) : TauCeti.unitDiscAut :=
  let u : Circle := ⟨starRingEnd ℂ ((a : ℂ) - 1) / ((a : ℂ) - 1), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr (unitDisc_coe_sub_one_ne_zero a))]⟩
  ⟨TauCeti.unitDiscStandardAutomorphismEquiv u a,
    TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a⟩

lemma boundaryFixedOneDiscAut_def (a : Complex.UnitDisc) :
    boundaryFixedOneDiscAut a =
      let u : Circle := ⟨starRingEnd ℂ ((a : ℂ) - 1) / ((a : ℂ) - 1),
        mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_div, norm_conj,
            div_self (norm_ne_zero_iff.mpr (unitDisc_coe_sub_one_ne_zero a))]⟩
      ⟨TauCeti.unitDiscStandardAutomorphismEquiv u a,
        TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a⟩ := rfl

@[simp, grind =]
theorem discAutMap_boundaryFixedOneDiscAut (a : Complex.UnitDisc) (z : ℂ) :
    discAutMap (boundaryFixedOneDiscAut a) z = (starRingEnd ℂ ((a : ℂ) - 1) / ((a : ℂ) - 1)) *
      ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) :=
  discAutMap_eq_of_eq_standard (φ := boundaryFixedOneDiscAut a) rfl z

/-- Relation $\varphi_a(z) = \frac{1 - \bar{a}}{a - 1} \tau_a(z)$ expressing
`boundaryFixedOneDiscAut a` as a unimodular multiple of `specialDiscAut a`. -/
theorem boundaryFixedOneDiscAut_eq_mul_specialDiscAut (a : Complex.UnitDisc) (z : ℂ) :
    discAutMap (boundaryFixedOneDiscAut a) z =
      ((1 - starRingEnd ℂ (a : ℂ)) / ((a : ℂ) - 1)) * discAutMap (specialDiscAut a) z := by
  rw [discAutMap_boundaryFixedOneDiscAut, discAutMap_specialDiscAut, map_sub, map_one]; ring

/-- The parameterization `boundaryFixedOneDiscAut` is injective on `Complex.UnitDisc`. -/
theorem boundaryFixedOneDiscAut_injective : Function.Injective boundaryFixedOneDiscAut :=
  fun _ _ h ↦ (TauCeti.unitDiscStandardAutomorphismEquiv_eq_iff.mp (congrArg Subtype.val h)).2

@[simp, grind =]
theorem boundaryFixedOneDiscAut_eq_iff {a b : Complex.UnitDisc} :
    boundaryFixedOneDiscAut a = boundaryFixedOneDiscAut b ↔ a = b :=
  boundaryFixedOneDiscAut_injective.eq_iff

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ fixes $1 \in \partial\mathbb{D}$ if
and only if $\varphi = \mathrm{boundaryFixedOneDiscAut}\,a$ for some $a \in \mathbb{D}$. -/
theorem discAutMap_one_eq_one_iff (φ : TauCeti.unitDiscAut) :
    discAutMap φ 1 = 1 ↔ ∃ a : Complex.UnitDisc, φ = boundaryFixedOneDiscAut a := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · let p := TauCeti.unitDiscAutEquivProd φ
    have hp : (φ : Equiv.Perm Complex.UnitDisc) =
        TauCeti.unitDiscStandardAutomorphismEquiv p.1 p.2 :=
      TauCeti.unitDiscAutEquivProd_eq_iff.mp rfl
    rw [discAutMap_eq_of_eq_standard hp] at h1
    have hden_ne := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      norm_one.le p.2.norm_lt_one
    have hu_eq : (p.1 : ℂ) = starRingEnd ℂ ((p.2 : ℂ) - 1) / ((p.2 : ℂ) - 1) := by
      rw [mul_div_assoc', div_eq_iff hden_ne, one_mul, mul_one] at h1
      rw [eq_div_iff (unitDisc_coe_sub_one_ne_zero p.2), map_sub, map_one]; linear_combination -h1
    refine ⟨p.2, Subtype.ext ?_⟩; rw [hp, boundaryFixedOneDiscAut_def]
    exact congrArg (TauCeti.unitDiscStandardAutomorphismEquiv · p.2) (Circle.ext hu_eq)
  · rintro ⟨a, rfl⟩
    have hden_ne : 1 - starRingEnd ℂ (a : ℂ) ≠ 0 := by
      simpa only [mul_one] using TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        norm_one.le a.norm_lt_one
    rw [discAutMap_boundaryFixedOneDiscAut, mul_one, map_sub, map_one]
    field_simp [unitDisc_coe_sub_one_ne_zero a, hden_ne]; ring

/-- For $m \ge 1$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an
automorphism of $(z - 1)^m H^\infty$ if and only if $\varphi(1) = 1$. -/
theorem bijOn_hInftyCompAut_sub_one_pow_iff_discAutMap_one {m : ℕ} (hm : 1 ≤ m)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m))
      (hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m)) ↔ discAutMap φ 1 = 1 := by
  have hgen : boundaryRootHInfty (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ m) =
      (hInftyCoord - 1) ^ m := by
    rw [boundaryRootHInfty_eq_prod, Finset.univ_unique, Finset.prod_singleton, map_one]
  rw [← hgen, bijOn_hInftyCompAut_boundaryRootHInfty_iff (fun _ ↦ by simp) (fun _ ↦ hm) φ]
  classical
  have hmult : ∀ z : ℂ,
      (boundaryRootPoly (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ m)).rootMultiplicity z =
        if (1 : ℂ) = z then m else 0 := fun z ↦ by
    rw [rootMultiplicity_boundaryRootPoly, Finset.univ_unique, Finset.filter_singleton]
    split_ifs <;> simp
  refine ⟨fun h ↦ ?_, fun h _ ↦ by rw [h]⟩
  have h0 := h 0; rw [hmult, hmult, ite_eq_left rfl] at h0
  split_ifs at h0 with heq; · exact heq.symm
  · omega

/-- For $m \ge 1$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an
automorphism of $(z - 1)^m H^\infty$ if and only if
$\varphi = \mathrm{boundaryFixedOneDiscAut}\,a$ for some $a \in \mathbb{D}$. -/
theorem bijOn_hInftyCompAut_sub_one_pow_iff {m : ℕ} (hm : 1 ≤ m) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m))
      (hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m)) ↔
      ∃ a : Complex.UnitDisc, φ = boundaryFixedOneDiscAut a :=
  (bijOn_hInftyCompAut_sub_one_pow_iff_discAutMap_one hm φ).trans (discAutMap_one_eq_one_iff φ)

/-- Every algebra automorphism $T$ of $(z - 1)^m H^\infty$ ($m \ge 1$) is induced by
`boundaryFixedOneDiscAut a` for some $a \in \mathbb{D}$. -/
theorem exists_boundaryFixedOneDiscAut_of_sub_one_pow_aut {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m)) :
    ∃ a : Complex.UnitDisc, ∀ f,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (boundaryFixedOneDiscAut a) f.1 := by
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain ⟨a, rfl⟩ := (bijOn_hInftyCompAut_sub_one_pow_iff hm φ).mp
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit)
  exact ⟨a, hT⟩

/-- Every algebra automorphism $T$ of $(z - 1)^m H^\infty$ ($m \ge 1$) is induced by
`boundaryFixedOneDiscAut a` for a unique $a \in \mathbb{D}$. -/
theorem existsUnique_boundaryFixedOneDiscAut_of_sub_one_pow_aut {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m)) :
    ∃! a : Complex.UnitDisc, ∀ f,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (boundaryFixedOneDiscAut a) f.1 := by
  have hne : ((hInftyCoord - 1) ^ m : HInftyBanachAlg (ball (0 : ℂ) 1)) ≠ 0 := fun h ↦
    pow_ne_zero m (by change (0 : ℂ) - 1 ≠ 0; norm_num)
      (congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 ⟨0, mem_ball_self zero_lt_one⟩) h)
  obtain ⟨a, ha⟩ := exists_boundaryFixedOneDiscAut_of_sub_one_pow_aut hm T
  obtain ⟨_, _, huniq⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hne T
  exact ⟨a, ha, fun _ hb ↦ boundaryFixedOneDiscAut_injective ((huniq _ hb).trans (huniq _ ha).symm)⟩

/-- **Full automorphism classification of $(z - 1)^m H^\infty$**: for $m \ge 1$, a self-map $T$ of
$(z - 1)^m H^\infty$ is an algebra automorphism if and only if $T$ is precomposition with
$\varphi_a(z) = \frac{\overline{a - 1}}{a - 1} \frac{z - a}{1 - \bar{a} z}$ for some
$a \in \mathbb{D}$. -/
theorem exists_nonUnitalAlgEquiv_sub_one_pow_iff {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m) →
      hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ a : Complex.UnitDisc, ∀ f,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut (boundaryFixedOneDiscAut a) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_iff_bijOn,
    bijOn_hInftyCompAut_sub_one_pow_iff hm]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hT⟩ ↦ ⟨a, hT⟩, fun ⟨a, hT⟩ ↦ ⟨_, ⟨a, rfl⟩, hT⟩⟩

private lemma hInftyPrincipalSubalgebra_comp_rot_sub_one_pow (w : Circle) (m : ℕ) :
    hInftyPrincipalSubalgebra (hInftyCompAut (discRotation w⁻¹) ((hInftyCoord - 1) ^ m)) =
      hInftyPrincipalSubalgebra ((hInftyCoord - algebraMap ℂ _ (w : ℂ)) ^ m) := by
  have hcoord : hInftyCompAut (discRotation w⁻¹) hInftyCoord =
      algebraMap ℂ _ ((w⁻¹ : Circle) : ℂ) * hInftyCoord := by
    apply Subtype.ext; ext z; simp [Algebra.algebraMap_eq_smul_one]
  have hw1 : algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ((w⁻¹ : Circle) : ℂ) *
      algebraMap ℂ _ (w : ℂ) = 1 := by
    rw [← map_mul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, map_one]
  have hfact : hInftyCompAut (discRotation w⁻¹) ((hInftyCoord - 1) ^ m) =
      (hInftyCoord - algebraMap ℂ _ (w : ℂ)) ^ m * algebraMap ℂ _ ((w⁻¹ : Circle) : ℂ) ^ m := by
    rw [map_pow, map_sub, map_one, hcoord, ← hw1, ← mul_sub,
      mul_comm (algebraMap ℂ _ ((w⁻¹ : Circle) : ℂ)), mul_pow]
  rw [hfact, hInftyPrincipalSubalgebra_mul_of_isUnit _
    (((isUnit_iff_ne_zero.mpr (w⁻¹).coe_ne_zero).map (algebraMap ℂ _)).pow m)]

/-- Rotated single-boundary-zero criterion: for $w \in \mathbb{T}$, $m \ge 1$, and
$\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of
$(z - w)^m H^\infty$ if and only if
$\varphi = \mathrm{discRotation}\,w * \mathrm{boundaryFixedOneDiscAut}\,a *
\mathrm{discRotation}\,w^{-1}$ for some $a \in \mathbb{D}$. -/
theorem bijOn_hInftyCompAut_sub_circle_pow_iff (w : Circle) {m : ℕ} (hm : 1 ≤ m)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra ((hInftyCoord - algebraMap ℂ _ (w : ℂ)) ^ m))
      (hInftyPrincipalSubalgebra ((hInftyCoord - algebraMap ℂ _ (w : ℂ)) ^ m)) ↔
      ∃ a : Complex.UnitDisc,
        φ = discRotation w * boundaryFixedOneDiscAut a * discRotation w⁻¹ := by
  have hconj := bijOn_hInftyCompAut_conj_iff ((hInftyCoord - 1) ^ m)
    ((discRotation w)⁻¹ * φ * discRotation w) (discRotation w⁻¹)
  rw [show (discRotation w⁻¹)⁻¹ * ((discRotation w)⁻¹ * φ * discRotation w) *
      discRotation w⁻¹ = φ by rw [← discRotation_inv w]; group,
    hInftyPrincipalSubalgebra_comp_rot_sub_one_pow] at hconj
  rw [← hconj, bijOn_hInftyCompAut_sub_one_pow_iff hm]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, ← discRotation_inv w]; group⟩⟩
  rw [← discRotation_inv w]
  calc φ = discRotation w * ((discRotation w)⁻¹ * φ * discRotation w) * (discRotation w)⁻¹ := by
        group
    _ = discRotation w * boundaryFixedOneDiscAut a * (discRotation w)⁻¹ := by rw [ha]

/-- **Full automorphism classification of $(z - w)^m H^\infty$** for $w \in \mathbb{T}$ and
$m \ge 1$, deduced by rotation conjugation from $(z - 1)^m H^\infty$. -/
theorem exists_nonUnitalAlgEquiv_sub_circle_pow_iff (w : Circle) {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord - algebraMap ℂ _ (w : ℂ)) ^ m) →
      hInftyPrincipalSubalgebra ((hInftyCoord - algebraMap ℂ _ (w : ℂ)) ^ m)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ a : Complex.UnitDisc, ∀ f,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation w * boundaryFixedOneDiscAut a * discRotation w⁻¹) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_iff_bijOn,
    bijOn_hInftyCompAut_sub_circle_pow_iff w hm]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hT⟩ ↦ ⟨a, hT⟩, fun ⟨a, hT⟩ ↦ ⟨_, ⟨a, rfl⟩, hT⟩⟩

end SingleBoundaryZero

/-! ### 4. Two-point boundary-zero subalgebras (Proposition 6.8 and Corollary 6.9) -/

section TwoBoundaryZeros

/-- Canonical embedding of $a \in (-1, 1) \subseteq \mathbb{R}$ into `Complex.UnitDisc`. -/
noncomputable def realUnitDisc {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) : Complex.UnitDisc :=
  Complex.UnitDisc.mk (a : ℂ) <| by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ha

lemma realUnitDisc_def {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    realUnitDisc ha =
      Complex.UnitDisc.mk (a : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ha) :=
  rfl

@[simp, grind =]
lemma coe_realUnitDisc {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) : (realUnitDisc ha : ℂ) = (a : ℂ) :=
  Complex.UnitDisc.coe_mk _ _

private lemma coe_neg_one_mul_specialDiscAut (a : Complex.UnitDisc) :
    ((discRotation (-1) * specialDiscAut a : TauCeti.unitDiscAut) : Equiv.Perm Complex.UnitDisc) =
      TauCeti.unitDiscStandardAutomorphismEquiv 1 a := by
  refine Equiv.ext fun z ↦ ?_
  change TauCeti.unitDiscStandardAutomorphismEquiv (-1) 0
    (TauCeti.unitDiscStandardAutomorphismEquiv (-1) a z) =
    TauCeti.unitDiscStandardAutomorphismEquiv 1 a z
  simp [smul_smul]

/-- Explicit planar formula $(z - a) / (1 - \bar{a} z)$ for $-\tau_a =
\mathrm{discRotation}(-1) * \mathrm{specialDiscAut}\,a$. -/
lemma discAutMap_neg_one_mul_specialDiscAut (a : Complex.UnitDisc) (z : ℂ) :
    discAutMap (discRotation (-1) * specialDiscAut a) z =
      (z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z) := by
  rw [discAutMap_eq_of_eq_standard (coe_neg_one_mul_specialDiscAut a), Circle.coe_one, one_mul]

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ fixes both $1$ and $-1$ if and only
if $\varphi = -\tau_a$ (`discRotation (-1) * specialDiscAut (realUnitDisc ha)`) for some
$a \in (-1, 1)$. -/
theorem discAutMap_one_and_neg_one_eq_iff (φ : TauCeti.unitDiscAut) :
    (discAutMap φ 1 = 1 ∧ discAutMap φ (-1) = -1) ↔
      ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
        φ = discRotation (-1) * specialDiscAut (realUnitDisc ha) := by
  refine ⟨fun ⟨h1, hm1⟩ ↦ ?_, ?_⟩
  · let p := TauCeti.unitDiscAutEquivProd φ
    have hp : (φ : Equiv.Perm Complex.UnitDisc) =
        TauCeti.unitDiscStandardAutomorphismEquiv p.1 p.2 :=
      TauCeti.unitDiscAutEquivProd_eq_iff.mp rfl
    rw [discAutMap_eq_of_eq_standard hp] at h1 hm1
    have hd1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      norm_one.le p.2.norm_lt_one
    have hdm1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (z := -1) (by rw [norm_neg, norm_one]) p.2.norm_lt_one
    rw [mul_div_assoc', div_eq_iff hd1] at h1; rw [mul_div_assoc', div_eq_iff hdm1] at hm1
    have hu1 : (p.1 : ℂ) = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (show 2 * ((p.1 : ℂ) - 1) = 0 by linear_combination h1 - hm1)).resolve_left
        two_ne_zero)
    have hconj : starRingEnd ℂ (p.2 : ℂ) = (p.2 : ℂ) := by rw [hu1] at h1; linear_combination h1
    let a₀ : ℝ := (p.2 : ℂ).re
    have hre_coe : (a₀ : ℂ) = (p.2 : ℂ) := Complex.conj_eq_iff_re.mp hconj
    have ha_mem : a₀ ∈ Ioo (-1 : ℝ) 1 := by
      rw [mem_Ioo, ← abs_lt, ← Real.norm_eq_abs, ← Complex.norm_real, hre_coe]
      exact p.2.norm_lt_one
    have hp2 : p.2 = realUnitDisc ha_mem :=
      Complex.UnitDisc.coe_injective (hre_coe.symm.trans (coe_realUnitDisc ha_mem).symm)
    have hp1 : p.1 = 1 := Circle.ext hu1
    exact ⟨a₀, ha_mem, Subtype.ext <| by rw [hp, hp1, hp2, coe_neg_one_mul_specialDiscAut]⟩
  · rintro ⟨a, ha, rfl⟩
    have hsub1 : (1 : ℂ) - (a : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [ha.2]
    have hadd1 : (1 : ℂ) + (a : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [ha.1]
    rw [discAutMap_neg_one_mul_specialDiscAut, discAutMap_neg_one_mul_specialDiscAut,
      coe_realUnitDisc, conj_ofReal]
    exact ⟨by rw [mul_one, div_self hsub1],
      by rw [show (-1 : ℂ) - (a : ℂ) = -(1 + (a : ℂ)) by ring,
        show (1 : ℂ) - (a : ℂ) * (-1) = 1 + (a : ℂ) by ring, neg_div, div_self hadd1]⟩

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ swaps $1$ and $-1$ if and only if
$\varphi = \tau_a$ (`specialDiscAut (realUnitDisc ha)`) for some $a \in (-1, 1)$. -/
theorem discAutMap_swap_one_neg_one_iff (φ : TauCeti.unitDiscAut) :
    (discAutMap φ 1 = -1 ∧ discAutMap φ (-1) = 1) ↔
      ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1), φ = specialDiscAut (realUnitDisc ha) := by
  have hneg : (discAutMap φ 1 = -1 ∧ discAutMap φ (-1) = 1) ↔
      (discAutMap (discRotation (-1) * φ) 1 = 1 ∧
        discAutMap (discRotation (-1) * φ) (-1) = -1) := by
    rw [discAutMap_mul_of_mem_closedBall _ _ (by simp),
      discAutMap_mul_of_mem_closedBall _ _ (by simp), discAutMap_discRotation,
      discAutMap_discRotation, Circle.coe_neg, Circle.coe_one, neg_one_mul, neg_one_mul,
      neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg]
  rw [hneg, discAutMap_one_and_neg_one_eq_iff]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, mul_left_cancel h⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨a, ha, congrArg (discRotation (-1) * ·) h⟩⟩

private lemma boundaryRootHInfty_one_neg_one_eq (m n : ℕ) :
    boundaryRootHInfty ![1, -1] ![m, n] = (hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n := by
  rw [boundaryRootHInfty_eq_prod, Fin.prod_univ_two]; simp [sub_neg_eq_add]

private lemma sq_sub_one_pow_eq_boundaryRootHInfty (m : ℕ) :
    ((hInftyCoord ^ 2 - 1) ^ m : HInftyBanachAlg (ball (0 : ℂ) 1)) =
      boundaryRootHInfty ![1, -1] ![m, m] := by
  rw [boundaryRootHInfty_one_neg_one_eq, ← mul_pow]; congr 1; ring

private lemma rootMultiplicity_boundaryRootPoly_one_neg_one (m n : ℕ) (z : ℂ) :
    (boundaryRootPoly ![1, -1] ![m, n]).rootMultiplicity z =
      (if (1 : ℂ) = z then m else 0) + (if (-1 : ℂ) = z then n else 0) := by
  classical rw [rootMultiplicity_boundaryRootPoly, Finset.sum_filter, Fin.sum_univ_two]; rfl

private lemma ite_add_ite_eq_left {a b u : ℂ} (hab : a ≠ b) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≠ n) :
    ((if a = u then m else 0) + (if b = u then n else 0) = m) ↔ u = a := by
  by_cases hua : u = a; · rw [hua, ite_eq_left rfl, ite_eq_right hab.symm, add_zero]; simp
  by_cases hub : u = b
  · rw [hub, ite_eq_right hab, ite_eq_left rfl, zero_add]; simp [hab.symm, hmn.symm]
  · rw [ite_eq_right (Ne.symm hua), ite_eq_right (Ne.symm hub), add_zero]
    simp only [hua, iff_false]; omega

/-- **Automorphism criterion for $(z^2 - 1)^m H^\infty$**: for $m \ge 1$ and
$\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ maps $(z^2 - 1)^m H^\infty$ bijectively onto
itself if and only if $\varphi = -\tau_a$ or $\varphi = \tau_a$ for some $a \in (-1, 1)$. -/
theorem bijOn_hInftyCompAut_sq_sub_one_pow_iff {m : ℕ} (hm : 1 ≤ m) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ((hInftyCoord ^ 2 - 1) ^ m))
      (hInftyPrincipalSubalgebra ((hInftyCoord ^ 2 - 1) ^ m)) ↔
      ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
        φ = discRotation (-1) * specialDiscAut (realUnitDisc ha) ∨
          φ = specialDiscAut (realUnitDisc ha) := by
  have hw : ∀ j : Fin 2, (![(1 : ℂ), -1] j) ∈ sphere (0 : ℂ) 1 :=
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  have h1_ne_m1 : (1 : ℂ) ≠ -1 := by norm_num
  rw [sq_sub_one_pow_eq_boundaryRootHInfty,
    bijOn_hInftyCompAut_boundaryRootHInfty_iff hw (Fin.forall_fin_two.mpr ⟨hm, hm⟩) φ,
    Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    rootMultiplicity_boundaryRootPoly_one_neg_one, ↓reduceIte, ite_eq_right h1_ne_m1,
    ite_eq_right h1_ne_m1.symm, add_zero, zero_add]
  have hmem : ∀ u : ℂ, ((if (1 : ℂ) = u then m else 0) + (if (-1 : ℂ) = u then m else 0) = m) ↔
      u = 1 ∨ u = -1 := fun u ↦ by
    by_cases hu1 : u = 1; · rw [hu1, ite_eq_left rfl, ite_eq_right h1_ne_m1.symm, add_zero]; simp
    by_cases hum1 : u = -1; · rw [hum1, ite_eq_right h1_ne_m1, ite_eq_left rfl, zero_add]; simp
    rw [ite_eq_right (Ne.symm hu1), ite_eq_right (Ne.symm hum1), add_zero]
    simp only [hu1, hum1, or_self, iff_false]; omega
  rw [hmem, hmem]
  have hne_img : discAutMap φ 1 ≠ discAutMap φ (-1) := fun heq ↦
    h1_ne_m1 ((bijOn_discAutMap_sphere φ).injOn (by simp) (by simp) heq)
  have hcases : ((discAutMap φ 1 = 1 ∨ discAutMap φ 1 = -1) ∧
      (discAutMap φ (-1) = 1 ∨ discAutMap φ (-1) = -1)) ↔
      (discAutMap φ 1 = 1 ∧ discAutMap φ (-1) = -1) ∨
        (discAutMap φ 1 = -1 ∧ discAutMap φ (-1) = 1) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inr h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inl h2⟩)⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_img
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne_img
  rw [hcases, discAutMap_one_and_neg_one_eq_iff, discAutMap_swap_one_neg_one_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨a, ha, hφ⟩ ↦ ⟨a, ha, Or.inl hφ⟩)
      (fun ⟨a, ha, hφ⟩ ↦ ⟨a, ha, Or.inr hφ⟩),
    fun ⟨a, ha, hφ⟩ ↦ hφ.elim (fun h1 ↦ Or.inl ⟨a, ha, h1⟩) (fun h2 ↦ Or.inr ⟨a, ha, h2⟩)⟩

/-- Every algebra automorphism $T$ of $(z^2 - 1)^m H^\infty$ ($m \ge 1$) is precomposition with
$-\tau_a$ or $\tau_a$ for some $a \in (-1, 1)$. -/
theorem exists_discAut_of_sq_sub_one_pow_aut {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord ^ 2 - 1) ^ m) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra ((hInftyCoord ^ 2 - 1) ^ m)) :
    ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (-1) * specialDiscAut (realUnitDisc ha)) f.1) ∨
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (specialDiscAut (realUnitDisc ha)) f.1) := by
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain ⟨a, ha, rfl | rfl⟩ := (bijOn_hInftyCompAut_sq_sub_one_pow_iff hm φ).mp
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit) <;>
    [exact ⟨a, ha, Or.inl hT⟩; exact ⟨a, ha, Or.inr hT⟩]

/-- **Full automorphism classification of $(z^2 - 1)^m H^\infty$**: for $m \ge 1$, a self-map $T$
of $(z^2 - 1)^m H^\infty$ is an algebra automorphism if and only if $T$ is precomposition with
$-\tau_a$ or $\tau_a$ for some $a \in (-1, 1)$. -/
theorem exists_nonUnitalAlgEquiv_sq_sub_one_pow_iff {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord ^ 2 - 1) ^ m) →
      hInftyPrincipalSubalgebra ((hInftyCoord ^ 2 - 1) ^ m)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (-1) * specialDiscAut (realUnitDisc ha)) f.1) ∨
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (specialDiscAut (realUnitDisc ha)) f.1) := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_iff_bijOn,
    bijOn_hInftyCompAut_sq_sub_one_pow_iff hm]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl | rfl⟩, hT⟩ <;> [exact ⟨a, ha, Or.inl hT⟩; exact ⟨a, ha, Or.inr hT⟩]
  · rintro ⟨a, ha, hT | hT⟩ <;>
      [exact ⟨_, ⟨a, ha, Or.inl rfl⟩, hT⟩; exact ⟨_, ⟨a, ha, Or.inr rfl⟩, hT⟩]

/-- **Automorphism criterion for $(z - 1)^m (z + 1)^n H^\infty$ with distinct multiplicities**:
for $m, n \ge 1$ with $m \ne n$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ maps
$(z - 1)^m (z + 1)^n H^\infty$ bijectively onto itself if and only if $\varphi = -\tau_a$ for some
$a \in (-1, 1)$. -/
theorem bijOn_hInftyCompAut_sub_one_pow_mul_add_one_pow_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n))
      (hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n)) ↔
      ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
        φ = discRotation (-1) * specialDiscAut (realUnitDisc ha) := by
  have hw : ∀ j : Fin 2, (![(1 : ℂ), -1] j) ∈ sphere (0 : ℂ) 1 :=
    Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  have h1_ne_m1 : (1 : ℂ) ≠ -1 := by norm_num
  rw [← boundaryRootHInfty_one_neg_one_eq,
    bijOn_hInftyCompAut_boundaryRootHInfty_iff hw (Fin.forall_fin_two.mpr ⟨hm, hn⟩) φ,
    Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    rootMultiplicity_boundaryRootPoly_one_neg_one, ↓reduceIte, ite_eq_right h1_ne_m1,
    ite_eq_right h1_ne_m1.symm, add_zero, zero_add]
  rw [ite_add_ite_eq_left h1_ne_m1 hm hmn, add_comm,
    ite_add_ite_eq_left h1_ne_m1.symm hn hmn.symm, discAutMap_one_and_neg_one_eq_iff]

/-- Every algebra automorphism $T$ of $(z - 1)^m (z + 1)^n H^\infty$ ($m, n \ge 1$, $m \ne n$) is
precomposition with $-\tau_a$ for some $a \in (-1, 1)$. -/
theorem exists_discAut_of_sub_one_pow_mul_add_one_pow_aut {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n)) :
    ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1), ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut (discRotation (-1) * specialDiscAut (realUnitDisc ha)) f.1 := by
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain ⟨a, ha, rfl⟩ := (bijOn_hInftyCompAut_sub_one_pow_mul_add_one_pow_iff hm hn hmn φ).mp
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit)
  exact ⟨a, ha, hT⟩

/-- **Full automorphism classification of $(z - 1)^m (z + 1)^n H^\infty$** for $m, n \ge 1$ with
$m \ne n$. -/
theorem exists_nonUnitalAlgEquiv_sub_one_pow_mul_add_one_pow_iff {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : m ≠ n)
    (T : hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n) →
      hInftyPrincipalSubalgebra ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1), ∀ f,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (-1) * specialDiscAut (realUnitDisc ha)) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_iff_bijOn,
    bijOn_hInftyCompAut_sub_one_pow_mul_add_one_pow_iff hm hn hmn]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hT⟩ ↦ ⟨a, ha, hT⟩, fun ⟨a, ha, hT⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, hT⟩⟩

/-! #### General distinct boundary points $w_1 \ne w_2 \in \mathbb{T}$ via Möbius conjugation -/

private lemma norm_one_add_div_three_sub_lt_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    ‖(1 + ζ) / (3 - ζ)‖ < 1 := by
  have h3_ne : (3 : ℂ) - ζ ≠ 0 := fun h ↦ by
    have hn : ‖(3 : ℂ)‖ = ‖ζ‖ := congrArg norm (sub_eq_zero.mp h); rw [hζ] at hn; norm_num at hn
  have h3_pos : 0 < ‖(3 : ℂ) - ζ‖ := norm_pos_iff.mpr h3_ne
  rw [norm_div, div_lt_one h3_pos]
  have hzz : ζ * starRingEnd ℂ ζ = 1 := by
    rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, hζ, one_pow, Complex.ofReal_one]
  have hsq_diff : ‖(3 : ℂ) - ζ‖ ^ 2 - ‖(1 : ℂ) + ζ‖ ^ 2 = 4 * ‖(1 : ℂ) - ζ‖ ^ 2 := by
    apply Complex.ofReal_injective; push_cast
    simp only [← Complex.mul_conj', map_sub, map_add, map_one, map_ofNat]
    calc (3 - ζ) * (3 - starRingEnd ℂ ζ) - (1 + ζ) * (1 + starRingEnd ℂ ζ)
        = 8 - 4 * (ζ + starRingEnd ℂ ζ) := by ring
      _ = 4 * (1 - ζ - starRingEnd ℂ ζ + ζ * starRingEnd ℂ ζ) := by rw [hzz]; ring
      _ = 4 * ((1 - ζ) * (1 - starRingEnd ℂ ζ)) := by ring
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)),
    norm_nonneg ((1 : ℂ) + ζ), h3_pos]

private lemma inv_circle_mul_norm_and_ne_one (u₁ : Circle) {w₂ : ℂ}
    (hw₂ : w₂ ∈ sphere (0 : ℂ) 1) (hne : (u₁ : ℂ) ≠ w₂) :
    ‖((u₁⁻¹ : Circle) : ℂ) * w₂‖ = 1 ∧ ((u₁⁻¹ : Circle) : ℂ) * w₂ ≠ 1 :=
  ⟨by rw [norm_mul, Circle.norm_coe, one_mul, mem_sphere_zero_iff_norm.mp hw₂], fun h ↦ hne <| by
    have hmul := congrArg ((u₁ : ℂ) * ·) h
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul, mul_one] at hmul
    exact hmul.symm⟩

/-- Explicit disc automorphism $\eta \in \mathrm{Aut}(\mathbb{D})$ mapping two distinct unit-circle
points $w_1 \ne w_2 \in \partial\mathbb{D}$ to $\eta(w_1) = 1$ and $\eta(w_2) = -1$. -/
noncomputable def twoPointBoundaryDiscAut {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) 1)
    (hw₂ : w₂ ∈ sphere (0 : ℂ) 1) (hne : w₁ ≠ w₂) : TauCeti.unitDiscAut :=
  let u₁ : Circle := ⟨w₁, hw₁⟩
  let ζ : ℂ := ((u₁⁻¹ : Circle) : ℂ) * w₂
  let b : Complex.UnitDisc := Complex.UnitDisc.mk ((1 + ζ) / (3 - ζ)) (by
    exact norm_one_add_div_three_sub_lt_one (inv_circle_mul_norm_and_ne_one u₁ hw₂ hne).1
      (inv_circle_mul_norm_and_ne_one u₁ hw₂ hne).2)
  boundaryFixedOneDiscAut b * discRotation u₁⁻¹

/-- `twoPointBoundaryDiscAut` maps the first boundary point $w_1$ to $1$. -/
theorem discAutMap_twoPointBoundaryDiscAut_fst {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) 1)
    (hw₂ : w₂ ∈ sphere (0 : ℂ) 1) (hne : w₁ ≠ w₂) :
    discAutMap (twoPointBoundaryDiscAut hw₁ hw₂ hne) w₁ = 1 := by
  dsimp only [twoPointBoundaryDiscAut]
  rw [discAutMap_mul_of_mem_closedBall _ _ (sphere_subset_closedBall hw₁), discAutMap_discRotation]
  let u₁ : Circle := ⟨w₁, hw₁⟩
  rw [show ((u₁⁻¹ : Circle) : ℂ) * w₁ = 1 by
    change ((u₁⁻¹ : Circle) : ℂ) * (u₁ : ℂ) = 1; rw [← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]]
  exact (discAutMap_one_eq_one_iff _).mpr ⟨_, rfl⟩

/-- `twoPointBoundaryDiscAut` maps the second boundary point $w_2$ to $-1$. -/
theorem discAutMap_twoPointBoundaryDiscAut_snd {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) 1)
    (hw₂ : w₂ ∈ sphere (0 : ℂ) 1) (hne : w₁ ≠ w₂) :
    discAutMap (twoPointBoundaryDiscAut hw₁ hw₂ hne) w₂ = -1 := by
  dsimp only [twoPointBoundaryDiscAut]
  rw [discAutMap_mul_of_mem_closedBall _ _ (sphere_subset_closedBall hw₂),
    discAutMap_discRotation, discAutMap_boundaryFixedOneDiscAut, Complex.UnitDisc.coe_mk]
  let u₁ : Circle := ⟨w₁, hw₁⟩
  obtain ⟨hζ_norm, hζ_ne⟩ := inv_circle_mul_norm_and_ne_one u₁ hw₂ hne
  set ζ : ℂ := ((u₁⁻¹ : Circle) : ℂ) * w₂
  have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζ_norm; exact zero_ne_one hζ_norm
  have hconj_ζ : starRingEnd ℂ ζ = ζ⁻¹ := mul_left_cancel₀ hζ_ne0 <| by
    rw [mul_inv_cancel₀ hζ_ne0, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, hζ_norm,
      one_pow, Complex.ofReal_one]
  have h3_ne : (3 : ℂ) - ζ ≠ 0 := fun h ↦ by
    have hn : ‖(3 : ℂ)‖ = ‖ζ‖ := congrArg norm (sub_eq_zero.mp h); rw [hζ_norm] at hn
    norm_num at hn
  have h3z_ne : (3 : ℂ) * ζ - 1 ≠ 0 := fun h ↦ by
    have hn : ‖(3 : ℂ) * ζ‖ = ‖(1 : ℂ)‖ := congrArg norm (sub_eq_zero.mp h)
    rw [norm_mul, hζ_norm] at hn; norm_num at hn
  have hz1_ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne
  let c : ℂ := (1 + ζ) / (3 - ζ)
  have hc_sub : c - 1 = 2 * (ζ - 1) / (3 - ζ) := by
    dsimp only [c]; rw [div_sub_one h3_ne]; congr 1; ring
  have hconjc : starRingEnd ℂ c = (ζ + 1) / (3 * ζ - 1) := by
    dsimp only [c]; rw [map_div₀, map_add, map_sub, map_one, map_ofNat, hconj_ζ]
    field_simp [hζ_ne0, h3z_ne]
  have hconjc_sub : starRingEnd ℂ (c - 1) = -2 * (ζ - 1) / (3 * ζ - 1) := by
    rw [map_sub, map_one, hconjc, div_sub_one h3z_ne]; congr 1; ring
  have hζ_sub : ζ - c = -(ζ - 1) ^ 2 / (3 - ζ) := by
    dsimp only [c]; rw [eq_div_iff h3_ne, sub_mul, div_mul_cancel₀ _ h3_ne]; ring
  have h1_sub : 1 - starRingEnd ℂ c * ζ = -(ζ - 1) ^ 2 / (3 * ζ - 1) := by
    rw [hconjc, eq_div_iff h3z_ne, sub_mul, mul_right_comm _ ζ, div_mul_cancel₀ _ h3z_ne]; ring
  change (starRingEnd ℂ (c - 1) / (c - 1)) * ((ζ - c) / (1 - starRingEnd ℂ c * ζ)) = -1
  have hq₁ : (-2 * (ζ - 1) / (3 * ζ - 1)) / (2 * (ζ - 1) / (3 - ζ)) = -(3 - ζ) / (3 * ζ - 1) := by
    field_simp [h3_ne, h3z_ne, hz1_ne]
  have hq₂ : (-(ζ - 1) ^ 2 / (3 - ζ)) / (-(ζ - 1) ^ 2 / (3 * ζ - 1)) = (3 * ζ - 1) / (3 - ζ) := by
    field_simp [h3_ne, h3z_ne, hz1_ne]
  rw [hconjc_sub, hc_sub, hζ_sub, h1_sub, hq₁, hq₂]; field_simp [h3_ne, h3z_ne]

/-- For any two distinct points $w_1 \ne w_2 \in \partial\mathbb{D}$, there exists a disc
automorphism $\eta \in \mathrm{Aut}(\mathbb{D})$ mapping $w_1$ to $1$ and $w_2$ to $-1$. -/
theorem exists_discAut_map_eq_one_and_neg_one {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ sphere (0 : ℂ) 1) (hw₂ : w₂ ∈ sphere (0 : ℂ) 1) (hne : w₁ ≠ w₂) :
    ∃ η : TauCeti.unitDiscAut, discAutMap η w₁ = 1 ∧ discAutMap η w₂ = -1 :=
  ⟨twoPointBoundaryDiscAut hw₁ hw₂ hne, discAutMap_twoPointBoundaryDiscAut_fst hw₁ hw₂ hne,
    discAutMap_twoPointBoundaryDiscAut_snd hw₁ hw₂ hne⟩

private lemma hInftyPrincipalSubalgebra_comp_twoPoint {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ sphere (0 : ℂ) 1) (hw₂ : w₂ ∈ sphere (0 : ℂ) 1)
    {η : TauCeti.unitDiscAut} (hη₁ : discAutMap η w₁ = 1) (hη₂ : discAutMap η w₂ = -1)
    (m n : ℕ) :
    hInftyPrincipalSubalgebra (hInftyCompAut η ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n)) =
      hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ n) := by
  obtain ⟨g₁, hg₁, hEq₁⟩ :=
    exists_isUnit_hInfty_comp_coord_sub η (sphere_subset_closedBall hw₁) hη₁
  obtain ⟨g₂, hg₂, hEq₂⟩ :=
    exists_isUnit_hInfty_comp_coord_sub η (sphere_subset_closedBall hw₂) hη₂
  rw [map_one] at hEq₁; rw [map_neg, map_one, sub_neg_eq_add] at hEq₂
  have hcomp : hInftyCompAut η ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n) =
      ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ n) *
        (g₁ ^ m * g₂ ^ n) := by
    rw [map_mul, map_pow, map_pow, map_sub, map_one, map_add, map_one, hEq₁, hEq₂,
      mul_pow, mul_pow]; ring
  rw [hcomp, hInftyPrincipalSubalgebra_mul_of_isUnit _ ((hg₁.pow m).mul (hg₂.pow n))]

/-- **Conjugated equal-multiplicity two-boundary-zero criterion**: if $w_1, w_2 \in
\partial\mathbb{D}$ and $\eta \in \mathrm{Aut}(\mathbb{D})$ satisfies $\eta(w_1) = 1$ and
$\eta(w_2) = -1$, then for $m \ge 1$, $C_\varphi$ restricts to an automorphism of
$(z - w_1)^m (z - w_2)^m H^\infty$ if and only if $\varphi = \eta^{-1} (-\tau_a) \eta$ or
$\varphi = \eta^{-1} \tau_a \eta$ for some $a \in (-1, 1)$. -/
theorem bijOn_hInftyCompAut_sub_pow_mul_sub_pow_same_iff {m : ℕ} (hm : 1 ≤ m)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) 1) (hw₂ : w₂ ∈ sphere (0 : ℂ) 1)
    {η : TauCeti.unitDiscAut} (hη₁ : discAutMap η w₁ = 1) (hη₂ : discAutMap η w₂ = -1)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ m))
      (hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ m)) ↔
      ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
        φ = η⁻¹ * (discRotation (-1) * specialDiscAut (realUnitDisc ha)) * η ∨
          φ = η⁻¹ * specialDiscAut (realUnitDisc ha) * η := by
  have hprod_eq : ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ m :
      HInftyBanachAlg (ball (0 : ℂ) 1)) = (hInftyCoord ^ 2 - 1) ^ m := by
    rw [← mul_pow]; congr 1; ring
  have hconj := bijOn_hInftyCompAut_conj_iff
    ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ m) (η * φ * η⁻¹) η
  rw [show η⁻¹ * (η * φ * η⁻¹) * η = φ by group,
    hInftyPrincipalSubalgebra_comp_twoPoint hw₁ hw₂ hη₁ hη₂ m m, hprod_eq] at hconj
  rw [← hconj, bijOn_hInftyCompAut_sq_sub_one_pow_iff hm]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, ?_⟩⟩
  · exact h.elim
      (fun h ↦ Or.inl (by calc φ = η⁻¹ * (η * φ * η⁻¹) * η := by group
        _ = η⁻¹ * (discRotation (-1) * specialDiscAut (realUnitDisc ha)) * η := by rw [h]))
      (fun h ↦ Or.inr (by calc φ = η⁻¹ * (η * φ * η⁻¹) * η := by group
        _ = η⁻¹ * specialDiscAut (realUnitDisc ha) * η := by rw [h]))
  · rcases h with rfl | rfl <;> [exact Or.inl (by group); exact Or.inr (by group)]

/-- **Full automorphism classification of $(z - w_1)^m (z - w_2)^m H^\infty$** for
$w_1, w_2 \in \partial\mathbb{D}$ and $\eta \in \mathrm{Aut}(\mathbb{D})$ with $\eta(w_1) = 1$,
$\eta(w_2) = -1$. -/
theorem exists_nonUnitalAlgEquiv_sub_pow_mul_sub_pow_same_iff {m : ℕ} (hm : 1 ≤ m)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) 1) (hw₂ : w₂ ∈ sphere (0 : ℂ) 1)
    {η : TauCeti.unitDiscAut} (hη₁ : discAutMap η w₁ = 1) (hη₂ : discAutMap η w₂ = -1)
    (T : hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ m) →
      hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ m)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (η⁻¹ * (discRotation (-1) * specialDiscAut (realUnitDisc ha)) * η) f.1) ∨
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (η⁻¹ * specialDiscAut (realUnitDisc ha) * η) f.1) := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_iff_bijOn,
    bijOn_hInftyCompAut_sub_pow_mul_sub_pow_same_iff hm hw₁ hw₂ hη₁ hη₂]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl | rfl⟩, hT⟩ <;> [exact ⟨a, ha, Or.inl hT⟩; exact ⟨a, ha, Or.inr hT⟩]
  · rintro ⟨a, ha, hT | hT⟩ <;>
      [exact ⟨_, ⟨a, ha, Or.inl rfl⟩, hT⟩; exact ⟨_, ⟨a, ha, Or.inr rfl⟩, hT⟩]

/-- **Conjugated distinct-multiplicity two-boundary-zero criterion**: if $w_1, w_2 \in
\partial\mathbb{D}$ and $\eta \in \mathrm{Aut}(\mathbb{D})$ satisfies $\eta(w_1) = 1$ and
$\eta(w_2) = -1$, then for $m, n \ge 1$ with $m \ne n$, $C_\varphi$ restricts to an automorphism of
$(z - w_1)^m (z - w_2)^n H^\infty$ if and only if $\varphi = \eta^{-1} (-\tau_a) \eta$ for some
$a \in (-1, 1)$. -/
theorem bijOn_hInftyCompAut_sub_pow_mul_sub_pow_ne_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) 1) (hw₂ : w₂ ∈ sphere (0 : ℂ) 1)
    {η : TauCeti.unitDiscAut} (hη₁ : discAutMap η w₁ = 1) (hη₂ : discAutMap η w₂ = -1)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ n))
      (hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ n)) ↔
      ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1),
        φ = η⁻¹ * (discRotation (-1) * specialDiscAut (realUnitDisc ha)) * η := by
  have hconj := bijOn_hInftyCompAut_conj_iff
    ((hInftyCoord - 1) ^ m * (hInftyCoord + 1) ^ n) (η * φ * η⁻¹) η
  rw [show η⁻¹ * (η * φ * η⁻¹) * η = φ by group,
    hInftyPrincipalSubalgebra_comp_twoPoint hw₁ hw₂ hη₁ hη₂ m n] at hconj
  rw [← hconj, bijOn_hInftyCompAut_sub_one_pow_mul_add_one_pow_iff hm hn hmn]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [h]; group⟩⟩
  calc φ = η⁻¹ * (η * φ * η⁻¹) * η := by group
    _ = η⁻¹ * (discRotation (-1) * specialDiscAut (realUnitDisc ha)) * η := by rw [h]

/-- **Full automorphism classification of $(z - w_1)^m (z - w_2)^n H^\infty$** ($m, n \ge 1$,
$m \ne n$) for $w_1, w_2 \in \partial\mathbb{D}$ and $\eta \in \mathrm{Aut}(\mathbb{D})$ with
$\eta(w_1) = 1$, $\eta(w_2) = -1$. -/
theorem exists_nonUnitalAlgEquiv_sub_pow_mul_sub_pow_ne_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ sphere (0 : ℂ) 1) (hw₂ : w₂ ∈ sphere (0 : ℂ) 1)
    {η : TauCeti.unitDiscAut} (hη₁ : discAutMap η w₁ = 1) (hη₂ : discAutMap η w₂ = -1)
    (T : hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ n) →
      hInftyPrincipalSubalgebra
        ((hInftyCoord - algebraMap ℂ _ w₁) ^ m * (hInftyCoord - algebraMap ℂ _ w₂) ^ n)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1), ∀ f,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (η⁻¹ * (discRotation (-1) * specialDiscAut (realUnitDisc ha)) * η) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_iff_bijOn,
    bijOn_hInftyCompAut_sub_pow_mul_sub_pow_ne_iff hm hn hmn hw₁ hw₂ hη₁ hη₂]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hT⟩ ↦ ⟨a, ha, hT⟩, fun ⟨a, ha, hT⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, hT⟩⟩

end TwoBoundaryZeros

end Papers.arxiv_2412_03245
