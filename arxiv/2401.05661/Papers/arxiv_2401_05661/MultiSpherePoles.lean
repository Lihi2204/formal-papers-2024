module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús F. Espinoza, Cynthia G. Esquer-Pérez,
   "Intersection properties of finite disk collections", arXiv:2401.05661,
   https://arxiv.org/abs/2401.05661. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05661.Defs
public import Papers.arxiv_2401_05661.SphereSystems
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Sphere Gram-Matrix Center, Radius, and Pole Formulas (Subsection 2.2)

Formalization of Subsection 2.2 (`main.tex:277-426`) of
"Intersection properties of finite disk collections" (`arXiv:2401.05661`):

- `DiskSystem.gramMatrix` and `DiskSystem.isUnit_det_gramMatrix`: invertibility of the Gram matrix
  `A_{i,j} = n_i · n_j` for affinely independent centers (`n_j = c_j - c_m`).
- `DiskSystem.multiSphereCenter`, `DiskSystem.multiSphereRadiusSq`, and
  `DiskSystem.multiSphere_inter_eq` (`main.tex:284-303`): exact center, radius squared, and
  affine-sphere representation of `⋂_{j=1}^m ∂D_j`.
- `DiskSystem.poleRHS`, `DiskSystem.poleGamma`, `DiskSystem.multiSpherePoleOffset`, and
  `DiskSystem.multiSphere_poles_eq` (`main.tex:371-425`): explicit linear-quadratic formula for
  the unique `e_q`-north and `e_q`-south poles of `⋂_{j=1}^m ∂D_j` when
  `e_q ∉ span {n_1, ..., n_{m-1}}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_05661

namespace DiskSystem

variable {d k : ℕ}

/-- Difference vectors `n_j = c_j - c_m` (`j = 1, ..., m - 1`) for an `(k + 1)`-disk system
(`main.tex:279-287, 340`). -/
public def normalVec (M : DiskSystem d (k + 1)) (j : Fin k) : Euc d :=
  M.center j.castSucc - M.center (Fin.last k)

/-- Coordinate evaluation of the `j`-th normal vector `n_j = c_j - c_m`. -/
theorem normalVec_apply (M : DiskSystem d (k + 1)) (j : Fin k) (i : Fin d) :
    M.normalVec j i = M.center j.castSucc i - M.center (Fin.last k) i := by
  rfl

/-- The `(m - 1) × (m - 1)` Gram matrix `A_{i,j} = n_i · n_j` (`main.tex:389-409`). -/
public noncomputable def gramMatrix (M : DiskSystem d (k + 1)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ @inner ℝ _ _ (M.normalVec i) (M.normalVec j)

/-- Right-hand side vector for the center linear system (`main.tex:292`). -/
public noncomputable def centerRHS (M : DiskSystem d (k + 1)) : Fin k → ℝ :=
  fun i ↦ (M.radius (Fin.last k) ^ 2 + ‖M.normalVec i‖ ^ 2 - M.radius i.castSucc ^ 2) / 2

/-- Center `c` of the `(d - m + 1)`-sphere `⋂_{j=1}^m ∂D_j` from the Gram system
(`main.tex:292-298`). -/
public noncomputable def multiSphereCenter (M : DiskSystem d (k + 1)) : Euc d :=
  (∑ j : Fin k, ((M.gramMatrix)⁻¹.mulVec M.centerRHS j) • M.normalVec j) +
    M.center (Fin.last k)

/-- The displacement `c - c_m` of the intersection sphere center lies in the normal span
`span {n_1, ..., n_{m-1}}`. -/
theorem multiSphereCenter_sub_last_mem_span (M : DiskSystem d (k + 1)) :
    M.multiSphereCenter - M.center (Fin.last k) ∈ Submodule.span ℝ (Set.range M.normalVec) := by
  have hsub : M.multiSphereCenter - M.center (Fin.last k) =
      ∑ j : Fin k, ((M.gramMatrix)⁻¹.mulVec M.centerRHS j) • M.normalVec j := by
    dsimp [multiSphereCenter]
    abel
  rw [hsub]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Squared radius `r² = r_m² - ‖c - c_m‖²` of the `(d - m + 1)`-sphere (`main.tex:301`). -/
public noncomputable def multiSphereRadiusSq (M : DiskSystem d (k + 1)) : ℝ :=
  M.radius (Fin.last k) ^ 2 - ‖M.multiSphereCenter - M.center (Fin.last k)‖ ^ 2

/-- Right-hand side vector `B = (-n_q^j)_{j=1}^{m-1}` for the `e_q`-pole linear system
(`main.tex:409`). -/
public def poleRHS (M : DiskSystem d (k + 1)) (q : Fin d) : Fin k → ℝ :=
  fun j ↦ -(M.normalVec j q)

/-- Coordinate coefficients `Γ_i = ∑_{j=1}^{m-1} (A⁻¹ B)[j] n_i^j` (`main.tex:415`). -/
public noncomputable def poleGamma (M : DiskSystem d (k + 1)) (q : Fin d) (i : Fin d) : ℝ :=
  ∑ j : Fin k, ((M.gramMatrix)⁻¹.mulVec (M.poleRHS q) j) * M.normalVec j i

/-- Pole offset vector from `main.tex:424` for radius `r` and coordinate direction `e_q`. -/
public noncomputable def multiSpherePoleOffset (M : DiskSystem d (k + 1)) (q : Fin d) (r : ℝ) :
    Euc d :=
  let denom := (∑ i : Fin d, (M.poleGamma q i) ^ 2) + 2 * M.poleGamma q q + 1
  (r / Real.sqrt denom) •
    ((∑ j : Fin k, ((M.gramMatrix)⁻¹.mulVec (M.poleRHS q) j) • M.normalVec j) + stdBasis d q)

/-- If the centers of `M` are affinely independent, the normal vectors `n_j = c_j - c_m` are
linearly independent. -/
theorem linearIndependent_normalVec (M : DiskSystem d (k + 1))
    (hind : AffineIndependent ℝ M.center) : LinearIndependent ℝ M.normalVec := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ M.center (Fin.last k)] at hind
  let e : Fin k ≃ {x : Fin (k + 1) // x ≠ Fin.last k} :=
    { toFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩
      invFun := fun j ↦ j.1.castPred j.2
      left_inv := fun j ↦ by simp
      right_inv := fun j ↦ by ext; simp }
  exact hind.comp e e.injective

/-- If the centers of `M` are affinely independent, the Gram matrix `A` is invertible
(`IsUnit A.det`). -/
theorem isUnit_det_gramMatrix (M : DiskSystem d (k + 1))
    (hind : AffineIndependent ℝ M.center) : IsUnit M.gramMatrix.det := by
  have hli := M.linearIndependent_normalVec hind
  have hinj : Function.Injective (Matrix.toLin' M.gramMatrix) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hnorm : ‖∑ j : Fin k, v j • M.normalVec j‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ i : Fin k,
          @inner ℝ _ _ (v i • M.normalVec i) (∑ j : Fin k, v j • M.normalVec j) =
            v i * (M.gramMatrix.mulVec v i) := by
        intro i
        rw [inner_smul_left, inner_sum]
        simp only [conj_trivial, inner_smul_right, Matrix.mulVec, dotProduct, gramMatrix,
          Matrix.of_apply, mul_comm (v _)]
      simp_rw [hterm]
      have hv' : ∀ i : Fin k, M.gramMatrix.mulVec v i = 0 := fun i ↦ congrFun hv i
      simp [hv']
    have hsum0 : ∑ j : Fin k, v j • M.normalVec j = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact funext fun j ↦ Fintype.linearIndependent_iff.mp hli v hsum0 j
  have hbij : Function.Bijective (Matrix.toLin' M.gramMatrix) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hunit : IsUnit (Matrix.toLin' M.gramMatrix) :=
    (Module.End.isUnit_iff _).mpr hbij
  have hdet : IsUnit (LinearMap.det (Matrix.toLin' M.gramMatrix)) := hunit.map LinearMap.det
  simpa [LinearMap.det_toLin'] using hdet

/-- **Subsection 2.2 center and radius equations** (`main.tex:277-303`): for affinely independent
centers, the center `c = multiSphereCenter M` satisfies `r_j² - ‖c - c_j‖² = multiSphereRadiusSq M`
for every `j`, and `⋂ ∂D_j = {x ∈ c + (span {n_j})ᗮ | ‖x - c‖² = multiSphereRadiusSq M}`. -/
theorem multiSphere_inter_eq (M : DiskSystem d (k + 1))
    (hind : AffineIndependent ℝ M.center) :
    let c := M.multiSphereCenter
    let W : Submodule ℝ (Euc d) := (Submodule.span ℝ (Set.range M.normalVec))ᗮ
    (∀ j : Fin (k + 1), M.radius j ^ 2 - ‖c - M.center j‖ ^ 2 = M.multiSphereRadiusSq) ∧
    (∀ x : Euc d, x ∈ M.sphereIntersection ↔
      x ∈ (AffineSubspace.mk' c W : Set (Euc d)) ∧ ‖x - c‖ ^ 2 = M.multiSphereRadiusSq) := by
  intro c W
  have hdet := M.isUnit_det_gramMatrix hind
  have hmul : M.gramMatrix.mulVec ((M.gramMatrix)⁻¹.mulVec M.centerRHS) = M.centerRHS := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M.gramMatrix hdet, Matrix.one_mulVec]
  have hinner_c : ∀ i : Fin k,
      @inner ℝ _ _ (M.normalVec i) (c - M.center (Fin.last k)) = M.centerRHS i := by
    intro i
    have hsub : c - M.center (Fin.last k) =
        ∑ j : Fin k, ((M.gramMatrix)⁻¹.mulVec M.centerRHS j) • M.normalVec j := by
      dsimp [c, multiSphereCenter]
      abel
    rw [hsub, inner_sum]
    have hterm : ∀ j : Fin k,
        @inner ℝ _ _ (M.normalVec i) (((M.gramMatrix)⁻¹.mulVec M.centerRHS j) • M.normalVec j) =
          M.gramMatrix i j * ((M.gramMatrix)⁻¹.mulVec M.centerRHS j) := by
      intro j
      rw [inner_smul_right, mul_comm]
      rfl
    simp_rw [hterm]
    exact congrFun hmul i
  have hrad_eq : ∀ j : Fin (k + 1),
      M.radius j ^ 2 - ‖c - M.center j‖ ^ 2 = M.multiSphereRadiusSq := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · rfl
    · intro i
      dsimp [multiSphereRadiusSq]
      have hsub : c - M.center i.castSucc = (c - M.center (Fin.last k)) - M.normalVec i := by
        dsimp [normalVec]
        abel
      rw [hsub, norm_sub_sq_real, real_inner_comm, hinner_c i]
      dsimp [centerRHS]
      ring
  have hc_sub_span : ∀ j : Fin (k + 1),
      c - M.center j ∈ Submodule.span ℝ (Set.range M.normalVec) := by
    intro j
    have hcm : c - M.center (Fin.last k) ∈ Submodule.span ℝ (Set.range M.normalVec) := by
      have hsub : c - M.center (Fin.last k) =
          ∑ i : Fin k, ((M.gramMatrix)⁻¹.mulVec M.centerRHS i) • M.normalVec i := by
        dsimp [c, multiSphereCenter]
        abel
      rw [hsub]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine Fin.lastCases hcm (fun i ↦ ?_) j
    have hsub : c - M.center i.castSucc = (c - M.center (Fin.last k)) - M.normalVec i := by
      dsimp [normalVec]
      abel
    rw [hsub]
    exact Submodule.sub_mem _ hcm (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨hrad_eq, fun x ↦ ?_⟩
  constructor
  · intro hx
    rw [mem_sphereIntersection_iff] at hx
    have hxm : dist x (M.center (Fin.last k)) = M.radius (Fin.last k) :=
      (M.mem_sphere_iff (Fin.last k) x).mp (hx (Fin.last k))
    have hxW : x - c ∈ W := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        have hxi : dist x (M.center i.castSucc) = M.radius i.castSucc :=
          (M.mem_sphere_iff i.castSucc x).mp (hx i.castSucc)
        have hrad := (sphere_radical_iff (M.center (Fin.last k)) (M.center i.castSucc) x
          (M.radius_pos i.castSucc) hxm).mp hxi
        have hlin : @inner ℝ _ _ (M.normalVec i) (x - c) =
            @inner ℝ _ _ (M.normalVec i) (x - M.center (Fin.last k)) -
            @inner ℝ _ _ (M.normalVec i) (c - M.center (Fin.last k)) := by
          have : x - c = (x - M.center (Fin.last k)) - (c - M.center (Fin.last k)) := by abel
          rw [this, inner_sub_right]
        have hi := hinner_c i
        dsimp [normalVec, centerRHS] at hlin hi hrad ⊢
        linarith
      · simp
      · intro u₁ u₂ _ _ h₁ h₂
        rw [inner_add_left, h₁, h₂, add_zero]
      · intro a u _ hu
        rw [inner_smul_left, hu, mul_zero]
    refine ⟨by simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hxW, ?_⟩
    have horth := (Submodule.mem_orthogonal _ _).mp hxW (c - M.center (Fin.last k))
      (hc_sub_span (Fin.last k))
    have hpyth : ‖x - M.center (Fin.last k)‖ ^ 2 =
        ‖x - c‖ ^ 2 + ‖c - M.center (Fin.last k)‖ ^ 2 := by
      have : x - M.center (Fin.last k) = (x - c) + (c - M.center (Fin.last k)) := by abel
      rw [this, norm_add_sq_real, real_inner_comm (c - M.center (Fin.last k)) (x - c), horth,
        mul_zero, add_zero]
    rw [dist_eq_norm] at hxm
    rw [hxm] at hpyth
    dsimp only [multiSphereRadiusSq, c] at hpyth ⊢
    linarith
  · rintro ⟨hxL, hxsq⟩
    have hxW : x - c ∈ W := by simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hxL
    rw [mem_sphereIntersection_iff]
    intro j
    rw [M.mem_sphere_iff, dist_eq_norm]
    have horth := (Submodule.mem_orthogonal _ _).mp hxW (c - M.center j) (hc_sub_span j)
    have hpyth : ‖x - M.center j‖ ^ 2 = ‖x - c‖ ^ 2 + ‖c - M.center j‖ ^ 2 := by
      have : x - M.center j = (x - c) + (c - M.center j) := by abel
      rw [this, norm_add_sq_real, real_inner_comm (c - M.center j) (x - c), horth,
        mul_zero, add_zero]
    have hrj := hrad_eq j
    nlinarith [norm_nonneg (x - M.center j), M.radius_pos j]

/-- **Subsection 2.2 explicit `e_q`-pole formula** (`main.tex:409-425`):
For an `(k + 1)`-disk system with affinely independent centers, positive intersection sphere radius
`r` (`r² = multiSphereRadiusSq M`), and `e_q ∉ span {n_1, ..., n_{m-1}}`, the unique `e_q`-north
pole and `e_q`-south pole of `⋂ ∂D_j` are `c ± multiSpherePoleOffset M q r`. -/
theorem multiSphere_poles_eq (M : DiskSystem d (k + 1))
    (hind : AffineIndependent ℝ M.center) (q : Fin d) {r : ℝ} (hr : 0 < r)
    (hr_sq : r ^ 2 = M.multiSphereRadiusSq)
    (hnondeg : stdBasis d q ∉ Submodule.span ℝ (Set.range M.normalVec)) :
    (∀ x : Euc d, IsNorthPole q M.sphereIntersection x ↔
      x = M.multiSphereCenter + M.multiSpherePoleOffset q r) ∧
    (∀ x : Euc d, IsSouthPole q M.sphereIntersection x ↔
      x = M.multiSphereCenter - M.multiSpherePoleOffset q r) := by
  have hdet := M.isUnit_det_gramMatrix hind
  let u : Fin k → ℝ := (M.gramMatrix)⁻¹.mulVec (M.poleRHS q)
  let w : Euc d := (∑ j : Fin k, u j • M.normalVec j) + stdBasis d q
  let W : Submodule ℝ (Euc d) := (Submodule.span ℝ (Set.range M.normalVec))ᗮ
  have hmul : M.gramMatrix.mulVec u = M.poleRHS q := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M.gramMatrix hdet, Matrix.one_mulVec]
  have hw_orth_vec : ∀ i : Fin k, @inner ℝ _ _ (M.normalVec i) w = 0 := by
    intro i
    dsimp [w]
    rw [inner_add_right, inner_sum, inner_stdBasis_right]
    have hterm : ∀ j : Fin k,
        @inner ℝ _ _ (M.normalVec i) (u j • M.normalVec j) = M.gramMatrix i j * u j := by
      intro j
      rw [inner_smul_right, mul_comm]
      rfl
    simp_rw [hterm]
    have hi : M.gramMatrix.mulVec u i = -(M.normalVec i q) := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct] at hi
    linarith
  have hw_memW : w ∈ W := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      exact hw_orth_vec i
    · simp
    · intro u₁ u₂ _ _ h₁ h₂
      rw [inner_add_left, h₁, h₂, add_zero]
    · intro a v _ hv
      rw [inner_smul_left, hv, mul_zero]
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hnondeg
    have hsub : stdBasis d q = ∑ j : Fin k, (-u j) • M.normalVec j := by
      have : stdBasis d q = -(∑ j : Fin k, u j • M.normalVec j) := eq_neg_of_add_eq_zero_right h0
      rw [this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_smul]
    rw [hsub]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hdenom_eq : (∑ i : Fin d, (M.poleGamma q i) ^ 2) + 2 * M.poleGamma q q + 1 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hwi : ∀ i : Fin d, w i = M.poleGamma q i + (if i = q then 1 else 0) := by
      intro i
      simp [w, u, poleGamma, Finset.sum_apply]
    have hsq : ∀ i : Fin d, ‖w i‖ ^ 2 =
        (M.poleGamma q i) ^ 2 + (if i = q then 2 * M.poleGamma q q + 1 else 0) := by
      intro i
      rw [Real.norm_eq_abs, sq_abs, hwi i]
      split_ifs with hi
      · subst hi; ring
      · ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [add_assoc]
  have hoff_eq : M.multiSpherePoleOffset q r = (r / ‖w‖) • w := by
    dsimp [multiSpherePoleOffset]
    rw [hdenom_eq, Real.sqrt_sq hw_pos.le]
  have hw_inner_eq : ∀ y ∈ W, y q = @inner ℝ _ _ y w := by
    intro y hy
    have hdiff : w - stdBasis d q ∈ Submodule.span ℝ (Set.range M.normalVec) := by
      have : w - stdBasis d q = ∑ j : Fin k, u j • M.normalVec j := by dsimp [w]; abel
      rw [this]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have horth := (Submodule.mem_orthogonal _ _).mp hy (w - stdBasis d q) hdiff
    rw [real_inner_comm, inner_sub_right, inner_stdBasis_right] at horth
    linarith
  have hinter := (M.multiSphere_inter_eq hind).2
  let c := M.multiSphereCenter
  have hplus_mem : c + (r / ‖w‖) • w ∈ M.sphereIntersection := by
    rw [hinter]
    refine ⟨?_, ?_⟩
    · dsimp only [c]
      rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact W.smul_mem (r / ‖w‖) hw_memW
    · dsimp only [c]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hw_pos.le),
        div_mul_cancel₀ r hw_pos.ne', hr_sq]
  have hminus_mem : c - (r / ‖w‖) • w ∈ M.sphereIntersection := by
    rw [hinter]
    refine ⟨?_, ?_⟩
    · dsimp only [c]
      rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_sub_cancel_left]
      exact W.neg_mem (W.smul_mem (r / ‖w‖) hw_memW)
    · dsimp only [c]
      rw [sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hw_pos.le), div_mul_cancel₀ r hw_pos.ne', hr_sq]
  have hplus_q : (c + (r / ‖w‖) • w) q = c q + r * ‖w‖ := by
    have h1 : ((r / ‖w‖) • w) q = @inner ℝ _ _ ((r / ‖w‖) • w) w :=
      hw_inner_eq _ (W.smul_mem _ hw_memW)
    rw [PiLp.add_apply, h1, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hw_pos.ne']
  have hminus_q : (c - (r / ‖w‖) • w) q = c q - r * ‖w‖ := by
    have h1 : ((r / ‖w‖) • w) q = @inner ℝ _ _ ((r / ‖w‖) • w) w :=
      hw_inner_eq _ (W.smul_mem _ hw_memW)
    rw [PiLp.sub_apply, h1, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hw_pos.ne']
  have hbound : ∀ y ∈ M.sphereIntersection, c q - r * ‖w‖ ≤ y q ∧ y q ≤ c q + r * ‖w‖ := by
    intro y hy
    obtain ⟨hyL, hysq⟩ := (hinter y).mp hy
    have hyW : y - c ∈ W := by simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hyL
    have hyn : ‖y - c‖ = r := by nlinarith [norm_nonneg (y - c), hr, hysq, hr_sq]
    have hyq : y q - c q = @inner ℝ _ _ (y - c) w := by
      simpa [PiLp.sub_apply] using hw_inner_eq (y - c) hyW
    have hcs := abs_real_inner_le_norm (y - c) w
    rw [hyn] at hcs
    have habs := abs_le.mp hcs
    constructor <;> linarith
  rw [hoff_eq]
  constructor
  · intro x
    rw [isNorthPole_iff]
    constructor
    · rintro ⟨hxS, hmax⟩
      obtain ⟨hxL, hxsq⟩ := (hinter x).mp hxS
      have hxW : x - c ∈ W := by simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hxL
      have hxn : ‖x - c‖ = r := by nlinarith [norm_nonneg (x - c), hr, hxsq, hr_sq]
      have hge : (c + (r / ‖w‖) • w) q ≤ x q := hmax _ hplus_mem
      have hle : x q ≤ c q + r * ‖w‖ := (hbound x hxS).2
      have hxq : x q - c q = r * ‖w‖ := by linarith [hplus_q]
      have hinner : @inner ℝ _ _ (x - c) w = r * ‖w‖ := by
        rw [← hw_inner_eq (x - c) hxW]
        simpa [PiLp.sub_apply] using hxq
      have hsq0 : ‖(x - c) - (r / ‖w‖) • w‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hxn, inner_smul_right, hinner, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hw_pos.le), div_mul_cancel₀ r hw_pos.ne']
        field_simp [hw_pos.ne']
        ring
      have hzero : (x - c) - (r / ‖w‖) • w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hzero)
    · rintro rfl
      refine ⟨hplus_mem, fun y hy ↦ ?_⟩
      rw [hplus_q]
      exact (hbound y hy).2
  · intro x
    rw [isSouthPole_iff]
    constructor
    · rintro ⟨hxS, hmin⟩
      obtain ⟨hxL, hxsq⟩ := (hinter x).mp hxS
      have hxW : x - c ∈ W := by simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hxL
      have hxn : ‖x - c‖ = r := by nlinarith [norm_nonneg (x - c), hr, hxsq, hr_sq]
      have hle : x q ≤ (c - (r / ‖w‖) • w) q := hmin _ hminus_mem
      have hge : c q - r * ‖w‖ ≤ x q := (hbound x hxS).1
      have hxq : x q - c q = -(r * ‖w‖) := by linarith [hminus_q]
      have hinner : @inner ℝ _ _ (x - c) w = -(r * ‖w‖) := by
        rw [← hw_inner_eq (x - c) hxW]
        simpa [PiLp.sub_apply] using hxq
      have hsq0 : ‖(x - c) + (r / ‖w‖) • w‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hxn, inner_smul_right, hinner, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hw_pos.le), div_mul_cancel₀ r hw_pos.ne']
        field_simp [hw_pos.ne']
        ring
      have hzero : (x - c) + (r / ‖w‖) • w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hsub : x - c = -((r / ‖w‖) • w) := eq_neg_of_add_eq_zero_left hzero
      rw [sub_eq_add_neg, ← hsub]
      abel
    · rintro rfl
      refine ⟨hminus_mem, fun y hy ↦ ?_⟩
      rw [hminus_q]
      exact (hbound y hy).1

end DiskSystem

end Papers.arxiv_2401_05661
