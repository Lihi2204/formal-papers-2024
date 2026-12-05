module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Wada, "Exponential decay property
   for eigenfunctions of quantum walks", arXiv:2403.04214 (v1),
   https://arxiv.org/abs/2403.04214. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04214.Setup
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

/-!
# Multi-Dimensional Quantum Walks and Finite Propagation

Constructs the multi-dimensional quantum walk spaces, operators, and finite propagation:

* Hilbert spaces `WalkCell d`, `WalkHilbert d`, `ScalarLatticeHilbert d`, matrix bridges
  (`walkHilbertMatrixEquiv`, `walkMatrixCLM`), global basis `walkHilbertBasis`, and
  infinite-dimensionality (`d ≥ 1`).
* Shift operator `shiftOp`, local coin `coinOp`, and walk operator `walkOp S C = S * C`.
* Unbounded position modulus `absPosOp`, spectral projections, Borel calculus, and
  `walkOp_finitelyPropagatesAt_one`.

## Source correspondence

Corresponds to `ExpdecayQW2.tex` (`arXiv:2403.04214v1`,
lines 371–457). Source shorthand `x ∈ ℤ` / `ℂᵈ` is written `Fin d → ℤ` / `WalkCell d`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set ContinuousLinearMap TauCeti
open scoped InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2403_04214

section HilbertSpaces

/-- Local internal state space `ℂ^{2d}` at each lattice site, modeled as `⊕_{j=1}^d ℂ^2`. -/
abbrev WalkCell (d : ℕ) : Type := PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin 2))

/-- The quantum walk Hilbert space `ℓ²(ℤᵈ; ℂ^{2d})`. -/
abbrev WalkHilbert (d : ℕ) : Type := lp (fun _ : Fin d → ℤ ↦ WalkCell d) 2

/-- The scalar lattice Hilbert space `ℓ²(ℤᵈ; ℂ)`. -/
abbrev ScalarLatticeHilbert (d : ℕ) : Type := lp (fun _ : Fin d → ℤ ↦ ℂ) 2

private lemma memℓp_two_iff {α : Type*} {E : α → Type*} [∀ x, NormedAddCommGroup (E x)]
    (f : ∀ x, E x) : Memℓp f 2 ↔ Summable fun x ↦ ‖f x‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

/-- Squared norm on `WalkCell d` decomposed over direction and spin components. -/
theorem walkCell_norm_sq (d : ℕ) (v : WalkCell d) :
    ‖v‖ ^ 2 = ∑ j : Fin d, (‖v j 0‖ ^ 2 + ‖v j 1‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma walkCell_norm_sq_prod (d : ℕ) (v : WalkCell d) :
    ‖v‖ ^ 2 = ∑ p : Fin d × Fin 2, ‖v p.1 p.2‖ ^ 2 := by
  rw [walkCell_norm_sq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_two]

/-- Inner product on `WalkCell d` decomposed over direction and spin components. -/
theorem walkCell_inner_eq (d : ℕ) (u v : WalkCell d) :
    ⟪u, v⟫_ℂ = ∑ j : Fin d, (⟪u j 0, v j 0⟫_ℂ + ⟪u j 1, v j 1⟫_ℂ) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two, add_comm]

/-- Squared norm on `WalkHilbert d` expressed as a `tsum` over lattice sites. -/
theorem walkHilbert_norm_sq (d : ℕ) (u : WalkHilbert d) :
    ‖u‖ ^ 2 = ∑' x : Fin d → ℤ, ‖u x‖ ^ 2 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
  simpa [inner_self_eq_norm_sq_to_K] using lp.inner_eq_tsum (𝕜 := ℂ) u u

private lemma walkHilbert_memℓp_summable {d : ℕ} (f : WalkHilbert d) :
    Summable fun x : Fin d → ℤ ↦ ‖f x‖ ^ 2 := (memℓp_two_iff _).mp (lp.memℓp f)

/-- Membership in `WalkHilbert d` is equivalent to square-summability of site norms. -/
theorem mem_walkHilbert_iff {d : ℕ} (f : (Fin d → ℤ) → WalkCell d) :
    f ∈ lp (fun _ : Fin d → ℤ ↦ WalkCell d) 2 ↔ Summable fun x : Fin d → ℤ ↦ ‖f x‖ ^ 2 :=
  memℓp_two_iff f

/-- Every vector in `WalkHilbert d` has square-summable site norms. -/
theorem walkHilbert_summable_norm_sq {d : ℕ} (u : WalkHilbert d) :
    Summable fun x : Fin d → ℤ ↦ ‖u x‖ ^ 2 :=
  walkHilbert_memℓp_summable u

/-- Membership in `ScalarLatticeHilbert d` is equivalent to square-summability on `ℤᵈ`. -/
theorem mem_scalarLatticeHilbert_iff {d : ℕ} (f : (Fin d → ℤ) → ℂ) :
    f ∈ lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↔ Summable fun x : Fin d → ℤ ↦ ‖f x‖ ^ 2 :=
  memℓp_two_iff f

/-- Squared norm on `ScalarLatticeHilbert d` expressed as a `tsum` over lattice sites. -/
theorem scalarLatticeHilbert_norm_sq (d : ℕ) (u : ScalarLatticeHilbert d) :
    ‖u‖ ^ 2 = ∑' x : Fin d → ℤ, ‖u x‖ ^ 2 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
  simpa [inner_self_eq_norm_sq_to_K] using lp.inner_eq_tsum (𝕜 := ℂ) u u

/-- Every vector in `ScalarLatticeHilbert d` has square-summable site values. -/
theorem scalarLatticeHilbert_summable_norm_sq {d : ℕ} (u : ScalarLatticeHilbert d) :
    Summable fun x : Fin d → ℤ ↦ ‖u x‖ ^ 2 :=
  (memℓp_two_iff _).mp (lp.memℓp u)

/-- Linear isometric equivalence identifying `WalkCell d` with `EuclideanSpace ℂ (Fin d × Fin 2)`.
-/
def walkHilbertMatrixEquiv (d : ℕ) :
    WalkCell d ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d × Fin 2) where
  toFun v := WithLp.toLp 2 (fun p : Fin d × Fin 2 ↦ v p.1 p.2)
  invFun w := WithLp.toLp 2 (fun j : Fin d ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ w (j, a)))
  left_inv _ := by ext j a; rfl
  right_inv _ := by ext p; rfl
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, walkCell_norm_sq_prod]; rfl

/-- Forward evaluation of `walkHilbertMatrixEquiv`. -/
@[simp] theorem walkHilbertMatrixEquiv_apply (d : ℕ) (v : WalkCell d) (p : Fin d × Fin 2) :
    walkHilbertMatrixEquiv d v p = v p.1 p.2 := (rfl)

/-- Inverse evaluation of `walkHilbertMatrixEquiv`. -/
@[simp] theorem walkHilbertMatrixEquiv_symm_apply (d : ℕ) (w : EuclideanSpace ℂ (Fin d × Fin 2))
    (j : Fin d) (a : Fin 2) : (walkHilbertMatrixEquiv d).symm w j a = w (j, a) := (rfl)

/-- Continuous linear operator on `WalkCell d` induced by a `2d × 2d` matrix indexed by
`Fin d × Fin 2`. -/
def walkMatrixCLM {d : ℕ} (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    WalkCell d →L[ℂ] WalkCell d :=
  (walkHilbertMatrixEquiv d).symm.conjStarAlgEquiv M.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `walkMatrixCLM`. -/
theorem walkMatrixCLM_def {d : ℕ} (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    walkMatrixCLM M = (walkHilbertMatrixEquiv d).symm.conjStarAlgEquiv
      M.toEuclideanLin.toContinuousLinearMap := (rfl)

/-- Coordinate evaluation of `walkMatrixCLM M`. -/
@[simp] theorem walkMatrixCLM_apply {d : ℕ} (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ)
    (v : WalkCell d) (j : Fin d) (a : Fin 2) :
    walkMatrixCLM M v j a = ∑ p : Fin d × Fin 2, M (j, a) p * v p.1 p.2 := by
  simp only [walkMatrixCLM_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, walkHilbertMatrixEquiv_symm_apply,
    LinearMap.coe_toContinuousLinearMap']; rfl

/-- `walkMatrixCLM` sends the identity matrix to the identity operator. -/
theorem walkMatrixCLM_one (d : ℕ) :
    walkMatrixCLM (1 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) = 1 := by
  ext v j a; simp [Matrix.one_apply]

/-- `walkMatrixCLM` preserves matrix multiplication. -/
theorem walkMatrixCLM_mul {d : ℕ} (M N : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    walkMatrixCLM (M * N) = walkMatrixCLM M * walkMatrixCLM N := by
  rw [walkMatrixCLM_def, walkMatrixCLM_def, walkMatrixCLM_def, ← map_mul]
  congr 1; ext w p
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, mul_assoc]

/-- Adjoint of `walkMatrixCLM M` corresponds to the conjugate-transpose matrix `Mᴴ`. -/
theorem star_walkMatrixCLM {d : ℕ} (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    star (walkMatrixCLM M) = walkMatrixCLM Mᴴ := by
  rw [walkMatrixCLM_def, walkMatrixCLM_def, ← map_star]
  congr 1; refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪M.toEuclideanLin v, u⟫_ℂ = ⟪v, Mᴴ.toEuclideanLin u⟫_ℂ
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Unitarity of `walkMatrixCLM M` when `M ∈ Matrix.unitaryGroup (Fin d × Fin 2) ℂ`. -/
theorem walkMatrixCLM_mem_unitary {d : ℕ} {M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d × Fin 2) ℂ) :
    walkMatrixCLM M ∈ unitary (WalkCell d →L[ℂ] WalkCell d) := by
  rw [Unitary.mem_iff, star_walkMatrixCLM, ← walkMatrixCLM_mul, ← walkMatrixCLM_mul,
    show Mᴴ * M = 1 by simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hM,
    show M * Mᴴ = 1 by simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp hM, walkMatrixCLM_one]; exact ⟨rfl, rfl⟩

/-- A unitary matrix induces a contraction `‖walkMatrixCLM M‖ ≤ 1`. -/
theorem walkMatrixCLM_norm_le_one {d : ℕ} {M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d × Fin 2) ℂ) : ‖walkMatrixCLM M‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (walkMatrixCLM_mem_unitary hM), one_mul]

/-- If `M` is Hermitian, then `walkMatrixCLM M` is self-adjoint. -/
theorem walkMatrixCLM_isSelfAdjoint {d : ℕ} {M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ}
    (hM : M.IsHermitian) : IsSelfAdjoint (walkMatrixCLM M) := by
  change star (walkMatrixCLM M) = walkMatrixCLM M; rw [star_walkMatrixCLM, hM.eq]

/-- Kernel dimension equality relating `walkMatrixCLM M - 1` and `(M - 1).mulVecLin`. -/
theorem finrank_ker_walkMatrixCLM_sub_one {d : ℕ}
    (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    Module.finrank ℂ (walkMatrixCLM M - (1 : WalkCell d →L[ℂ] WalkCell d)).ker =
      Module.finrank ℂ (LinearMap.ker (M - 1).mulVecLin) := by
  let e : WalkCell d ≃ₗ[ℂ] (Fin d × Fin 2 → ℂ) :=
    (walkHilbertMatrixEquiv d).toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin d × Fin 2 → ℂ))
  have he (v : WalkCell d) :
      e ((walkMatrixCLM M - (1 : WalkCell d →L[ℂ] WalkCell d)) v) =
        (M - 1).mulVecLin (e v) := by ext ⟨j, a⟩; simp [e, Matrix.mulVec, dotProduct]
  exact LinearEquiv.finrank_eq
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
        rw [LinearMap.mem_ker, ← he v, hv, map_zero]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        exact e.injective (by rw [he, LinearEquiv.apply_symm_apply, map_zero]; exact hw)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_add' := fun ⟨u, _⟩ ⟨v, _⟩ ↦ Subtype.ext (e.map_add u v)
      map_smul' := fun c ⟨v, _⟩ ↦ Subtype.ext (e.map_smul c v) }

private lemma summable_prod_of_fintype_nonneg {α β : Type*} [Fintype β] {f : α × β → ℝ}
    (hf : ∀ p, 0 ≤ f p) : Summable f ↔ Summable (fun a ↦ ∑ b : β, f (a, b)) := by
  rw [summable_prod_of_nonneg hf]
  exact ⟨fun h ↦ h.2.congr fun a ↦ tsum_fintype _,
    fun h ↦ ⟨fun _ ↦ Summable.of_finite, h.congr fun a ↦ (tsum_fintype _).symm⟩⟩

private lemma summable_walk_weight_iff (d : ℕ) (φ : (Fin d → ℤ) → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (u : WalkHilbert d) :
    Summable (fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦ φ p.1 * ‖u p.1 p.2.1 p.2.2‖ ^ 2) ↔
      Summable (fun x : Fin d → ℤ ↦ φ x * ‖u x‖ ^ 2) := by
  rw [summable_prod_of_fintype_nonneg (fun p ↦ mul_nonneg (hφ p.1) (sq_nonneg _))]
  refine ⟨fun h ↦ h.congr fun x ↦ ?_, fun h ↦ h.congr fun x ↦ ?_⟩ <;>
  · rw [walkCell_norm_sq_prod, Finset.mul_sum]

private lemma walkHilbertCell_memℓp (d : ℕ) (u : WalkHilbert d) :
    (fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦ u p.1 p.2.1 p.2.2) ∈
      lp (fun _ : (Fin d → ℤ) × Fin d × Fin 2 ↦ ℂ) 2 := by
  change Memℓp _ 2; rw [memℓp_two_iff]
  simpa using (summable_walk_weight_iff d (fun _ ↦ 1) (fun _ ↦ zero_le_one) u).mpr
    (by simpa only [one_mul] using walkHilbert_memℓp_summable u)

private lemma walkCell_memℓp_of_flat (d : ℕ)
    (w : lp (fun _ : (Fin d → ℤ) × Fin d × Fin 2 ↦ ℂ) 2) :
    (fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ WithLp.toLp 2 (fun a : Fin 2 ↦ w (x, (j, a))))) ∈
      lp (fun _ : Fin d → ℤ ↦ WalkCell d) 2 := by
  change Memℓp _ 2; rw [memℓp_two_iff]
  refine ((summable_prod_of_fintype_nonneg (fun _ ↦ sq_nonneg _)).mp
    ((memℓp_two_iff _).mp (lp.memℓp w))).congr fun x ↦
      (walkCell_norm_sq_prod d (WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun a ↦ w (x, (j, a)))).symm

/-- Linear isometric equivalence flattening `WalkHilbert d` into `ℓ²(ℤᵈ × Fin d × Fin 2; ℂ)`. -/
def walkHilbertCellEquiv (d : ℕ) :
    WalkHilbert d ≃ₗᵢ[ℂ] lp (fun _ : (Fin d → ℤ) × Fin d × Fin 2 ↦ ℂ) 2 where
  toFun u := ⟨fun p ↦ u p.1 p.2.1 p.2.2, walkHilbertCell_memℓp d u⟩
  invFun w := ⟨fun x ↦ WithLp.toLp 2 (fun j ↦ WithLp.toLp 2 (fun a ↦ w (x, (j, a)))),
    walkCell_memℓp_of_flat d w⟩
  left_inv _ := by ext x j a; rfl
  right_inv _ := by ext p; rfl
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    let w : lp (fun _ : (Fin d → ℤ) × Fin d × Fin 2 ↦ ℂ) 2 :=
      ⟨fun p ↦ u p.1 p.2.1 p.2.2, walkHilbertCell_memℓp d u⟩
    have hw : ‖w‖ ^ 2 = ∑' p, ‖w p‖ ^ 2 := by
      rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
      simpa [inner_self_eq_norm_sq_to_K] using lp.inner_eq_tsum (𝕜 := ℂ) w w
    change ‖w‖ ^ 2 = ‖u‖ ^ 2
    rw [hw, walkHilbert_norm_sq,
      ((memℓp_two_iff _).mp (lp.memℓp w)).tsum_prod' (fun _ ↦ Summable.of_finite)]
    exact tsum_congr fun x ↦ by rw [tsum_fintype, walkCell_norm_sq_prod]

/-- Forward evaluation of `walkHilbertCellEquiv`. -/
@[simp] theorem walkHilbertCellEquiv_apply (d : ℕ) (u : WalkHilbert d)
    (p : (Fin d → ℤ) × Fin d × Fin 2) : walkHilbertCellEquiv d u p = u p.1 p.2.1 p.2.2 := (rfl)

/-- Inverse evaluation of `walkHilbertCellEquiv`. -/
@[simp] theorem walkHilbertCellEquiv_symm_apply (d : ℕ)
    (w : lp (fun _ : (Fin d → ℤ) × Fin d × Fin 2 ↦ ℂ) 2)
    (x : Fin d → ℤ) (j : Fin d) (a : Fin 2) :
    (walkHilbertCellEquiv d).symm w x j a = w (x, (j, a)) := (rfl)

/-- Orthonormal Hilbert basis of `WalkHilbert d` indexed by `(Fin d → ℤ) × Fin d × Fin 2`. -/
def walkHilbertBasis (d : ℕ) : HilbertBasis ((Fin d → ℤ) × Fin d × Fin 2) ℂ (WalkHilbert d) :=
  HilbertBasis.ofRepr (walkHilbertCellEquiv d)

/-- Representation of `walkHilbertBasis d`. -/
@[simp] theorem walkHilbertBasis_repr (d : ℕ) :
    (walkHilbertBasis d).repr = walkHilbertCellEquiv d := (rfl)

/-- Inner product with `walkHilbertBasis d p` extracts the coordinate `(p.1, p.2.1, p.2.2)`. -/
@[simp] theorem walkHilbertBasis_inner (d : ℕ) (p : (Fin d → ℤ) × Fin d × Fin 2)
    (u : WalkHilbert d) : ⟪walkHilbertBasis d p, u⟫_ℂ = u p.1 p.2.1 p.2.2 := by
  rw [← (walkHilbertBasis d).repr_apply_apply u p, walkHilbertBasis_repr,
    walkHilbertCellEquiv_apply]

/-- Coordinate evaluation of `walkHilbertBasis d p`. -/
@[simp] theorem walkHilbertBasis_apply (d : ℕ) (p : (Fin d → ℤ) × Fin d × Fin 2)
    (x : Fin d → ℤ) (j : Fin d) (a : Fin 2) :
    walkHilbertBasis d p x j a = by classical exact if (x, (j, a)) = p then 1 else 0 := by
  classical rw [← (walkHilbertBasis d).repr_symm_single p, walkHilbertBasis_repr,
    walkHilbertCellEquiv_symm_apply, lp.single_apply, Pi.single_apply]

private lemma not_finiteDimensional_of_orthonormal_nat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {e : ℕ → E} (he : Orthonormal ℂ e) : ¬ FiniteDimensional ℂ E := by
  intro _
  have hle := ((he.comp _ Fin.val_injective).linearIndependent
    (ι := Fin (Module.finrank ℂ E + 1))).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- For `d ≥ 1`, `ScalarLatticeHilbert d` is infinite-dimensional. -/
theorem infiniteDimensional_scalarLatticeHilbert {d : ℕ} (hd : 1 ≤ d) :
    ¬ FiniteDimensional ℂ (ScalarLatticeHilbert d) := by
  classical
  let φ : ℕ → (Fin d → ℤ) := fun n ↦ Pi.single ⟨0, hd⟩ (n : ℤ)
  have hφ : Function.Injective φ := fun m n hmn ↦ by
    simpa [φ] using congrArg (fun f : Fin d → ℤ ↦ f ⟨0, hd⟩) hmn
  refine not_finiteDimensional_of_orthonormal_nat (e := fun n ↦ lp.single 2 (φ n) (1 : ℂ)) ?_
  rw [orthonormal_iff_ite]; intro m n; rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases hmn : m = n <;> simp [hmn, hφ.eq_iff]

/-- For `d ≥ 1`, `WalkHilbert d` is infinite-dimensional. -/
theorem infiniteDimensional_walkHilbert {d : ℕ} (hd : 1 ≤ d) :
    ¬ FiniteDimensional ℂ (WalkHilbert d) :=
  not_finiteDimensional_of_orthonormal_nat ((walkHilbertBasis d).orthonormal.comp
    (fun n : ℕ ↦ (Pi.single ⟨0, hd⟩ (n : ℤ), (⟨0, hd⟩, 0))) fun m n hmn ↦ by
      simpa using congrArg (fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦ p.1 ⟨0, hd⟩) hmn)

end HilbertSpaces

section ShiftOperator

/-- Standard basis vector `e_j` of the integer lattice `ℤᵈ`. -/
def unitBasisVec (d : ℕ) (j : Fin d) : Fin d → ℤ := Pi.single j 1

/-- Definitional unfolding of `unitBasisVec`. -/
theorem unitBasisVec_def (d : ℕ) (j : Fin d) : unitBasisVec d j = Pi.single j 1 := (rfl)

/-- Coordinate evaluation of `unitBasisVec`. -/
@[simp] theorem unitBasisVec_apply (d : ℕ) (j k : Fin d) :
    unitBasisVec d j k = by classical exact if k = j then 1 else 0 := by
  classical rw [unitBasisVec_def, Pi.single_apply]

/-- Every standard lattice basis vector `unitBasisVec d j` is nonzero. -/
theorem unitBasisVec_ne_zero (d : ℕ) (j : Fin d) : unitBasisVec d j ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : Fin d → ℤ ↦ v j) h
  simp at h1

/-- The map `j ↦ unitBasisVec d j` is injective. -/
theorem unitBasisVec_injective (d : ℕ) : Function.Injective (unitBasisVec d) := by
  intro j k h
  by_contra hjk
  have h1 := congrArg (fun v : Fin d → ℤ ↦ v j) h
  simp [hjk] at h1

private lemma shiftDir_memℓp (d : ℕ) (j : Fin d) (f : WalkHilbert d) :
    (fun x ↦ f (x + unitBasisVec d j)) ∈ lp (fun _ : Fin d → ℤ ↦ WalkCell d) 2 := by
  change Memℓp _ 2; rw [memℓp_two_iff]
  exact (Equiv.addRight (unitBasisVec d j)).summable_iff.mpr (walkHilbert_memℓp_summable f)

/-- Directional lattice shift `L_j` sending `f x` to `f (x + e_j)`. -/
def shiftDir (d : ℕ) (j : Fin d) : WalkHilbert d →L[ℂ] WalkHilbert d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ f (x + unitBasisVec d j), shiftDir_memℓp d j f⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun f ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      walkHilbert_norm_sq, walkHilbert_norm_sq]
    exact le_of_eq ((Equiv.addRight (unitBasisVec d j)).tsum_eq fun x ↦ ‖f x‖ ^ 2)

/-- Pointwise action of `shiftDir d j`. -/
@[simp] theorem shiftDir_apply (d : ℕ) (j : Fin d) (f : WalkHilbert d) (x : Fin d → ℤ) :
    shiftDir d j f x = f (x + unitBasisVec d j) := (rfl)

private def shiftOpCell (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) (f : WalkHilbert d)
    (x : Fin d → ℤ) : WalkCell d :=
  WithLp.toLp 2 (fun j : Fin d ↦ WithLp.toLp 2
    ![(p j : ℂ) * f x j 0 + q j * f (x + unitBasisVec d j) j 1,
      star (q j) * f (x - unitBasisVec d j) j 0 - (p j : ℂ) * f x j 1])

private lemma walkHilbert_coord_sq_summable (d : ℕ) (f : WalkHilbert d) (j : Fin d)
    (a : Fin 2) (σ : (Fin d → ℤ) ≃ (Fin d → ℤ)) :
    Summable fun x : Fin d → ℤ ↦ ‖f (σ x) j a‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    (σ.summable_iff.mpr (walkHilbert_memℓp_summable f))
  dsimp only [Function.comp_apply]; rw [walkCell_norm_sq]
  refine (Finset.single_le_sum (fun k _ ↦ by positivity) (Finset.mem_univ j)).trans' ?_
  fin_cases a
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private lemma shiftOpCell_norm_sq_le (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ)
    (f : WalkHilbert d) (x : Fin d → ℤ) :
    let M : ℝ := ∑ j : Fin d, (|p j| + ‖q j‖)
    ‖shiftOpCell d p q f x‖ ^ 2 ≤ 2 * M ^ 2 * (‖f x‖ ^ 2 + ∑ j : Fin d,
      (‖f (x + unitBasisVec d j) j 1‖ ^ 2 + ‖f (x - unitBasisVec d j) j 0‖ ^ 2)) := by
  intro M; let e := unitBasisVec d
  have hle (j : Fin d) : |p j| ≤ M ∧ ‖q j‖ ≤ M :=
    have hs := Finset.single_le_sum (fun k _ ↦ add_nonneg (abs_nonneg _) (norm_nonneg _))
      (Finset.mem_univ j)
    ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hs,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hs⟩
  have hterm_sq (c₁ c₂ : ℂ) (h₁ : ‖c₁‖ ≤ M) (h₂ : ‖c₂‖ ≤ M) (z₁ z₂ : ℂ) :
      ‖c₁ * z₁ + c₂ * z₂‖ ^ 2 ≤ 2 * M ^ 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c₁ * z₁) (c₂ * z₂)) 2
    have h2 : ‖c₁ * z₁ + c₂ * z₂‖ ^ 2 ≤ 2 * (‖c₁ * z₁‖ ^ 2 + ‖c₂ * z₂‖ ^ 2) := by
      nlinarith [h1, sq_nonneg (‖c₁ * z₁‖ - ‖c₂ * z₂‖)]
    have hm (c z : ℂ) (hc : ‖c‖ ≤ M) : ‖c * z‖ ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)
    exact h2.trans (by nlinarith [hm c₁ z₁ h₁, hm c₂ z₂ h₂])
  rw [walkCell_norm_sq, walkCell_norm_sq]
  have hstep (j : Fin d) : ‖shiftOpCell d p q f x j 0‖ ^ 2 + ‖shiftOpCell d p q f x j 1‖ ^ 2 ≤
      2 * M ^ 2 * (‖f x j 0‖ ^ 2 + ‖f x j 1‖ ^ 2) + 2 * M ^ 2 *
        (‖f (x + e j) j 1‖ ^ 2 + ‖f (x - e j) j 0‖ ^ 2) := by
    have hp : ‖(p j : ℂ)‖ ≤ M := by simpa [Complex.norm_real] using (hle j).1
    have h0 : ‖shiftOpCell d p q f x j 0‖ ^ 2 ≤
        2 * M ^ 2 * (‖f x j 0‖ ^ 2 + ‖f (x + e j) j 1‖ ^ 2) :=
      hterm_sq (p j : ℂ) (q j) hp (hle j).2 (f x j 0) (f (x + e j) j 1)
    have h1 : ‖shiftOpCell d p q f x j 1‖ ^ 2 ≤
        2 * M ^ 2 * (‖f (x - e j) j 0‖ ^ 2 + ‖f x j 1‖ ^ 2) := by
      change ‖star (q j) * f (x - e j) j 0 - (p j : ℂ) * f x j 1‖ ^ 2 ≤ _
      rw [sub_eq_add_neg, ← neg_mul]
      exact hterm_sq (star (q j)) (-(p j : ℂ)) (by simpa [norm_star] using (hle j).2)
        (by simpa [norm_neg] using hp) (f (x - e j) j 0) (f x j 1)
    linarith
  refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]

private lemma coord_sq_id (d : ℕ) (f : WalkHilbert d) (j : Fin d) (a : Fin 2) :
    Summable fun x : Fin d → ℤ ↦ ‖f x j a‖ ^ 2 :=
  walkHilbert_coord_sq_summable d f j a (Equiv.refl _)

private lemma coord_sq_add (d : ℕ) (f : WalkHilbert d) (j : Fin d) (a : Fin 2) (k : Fin d → ℤ) :
    Summable fun x : Fin d → ℤ ↦ ‖f (x + k) j a‖ ^ 2 :=
  walkHilbert_coord_sq_summable d f j a (Equiv.addRight k)

private lemma coord_sq_sub (d : ℕ) (f : WalkHilbert d) (j : Fin d) (a : Fin 2) (k : Fin d → ℤ) :
    Summable fun x : Fin d → ℤ ↦ ‖f (x - k) j a‖ ^ 2 :=
  walkHilbert_coord_sq_summable d f j a (Equiv.subRight k)

private lemma shiftOp_rhs_summable (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) (f : WalkHilbert d) :
    Summable fun x : Fin d → ℤ ↦ 2 * (∑ j : Fin d, (|p j| + ‖q j‖)) ^ 2 *
      (‖f x‖ ^ 2 + ∑ j : Fin d,
        (‖f (x + unitBasisVec d j) j 1‖ ^ 2 + ‖f (x - unitBasisVec d j) j 0‖ ^ 2)) :=
  ((walkHilbert_memℓp_summable f).add (summable_sum fun j _ ↦
    (coord_sq_add d f j 1 _).add (coord_sq_sub d f j 0 _))).mul_left _

private lemma shiftOpCell_memℓp (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) (f : WalkHilbert d) :
    shiftOpCell d p q f ∈ lp (fun _ : Fin d → ℤ ↦ WalkCell d) 2 := by
  change Memℓp _ 2; rw [memℓp_two_iff]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (shiftOpCell_norm_sq_le d p q f) (shiftOp_rhs_summable d p q f)

private lemma shiftOp_bound (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) (f : WalkHilbert d) :
    ‖(⟨shiftOpCell d p q f, shiftOpCell_memℓp d p q f⟩ : WalkHilbert d)‖ ≤
      (2 * ∑ j : Fin d, (|p j| + ‖q j‖)) * ‖f‖ := by
  let M : ℝ := ∑ j : Fin d, (|p j| + ‖q j‖)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hM) (norm_nonneg _)),
    walkHilbert_norm_sq]
  have h1 : Summable fun x ↦ ‖shiftOpCell d p q f x‖ ^ 2 := by
    simpa using (memℓp_two_iff _).mp (shiftOpCell_memℓp d p q f)
  have hsum_j (j : Fin d) : Summable fun x : Fin d → ℤ ↦
      ‖f (x + unitBasisVec d j) j 1‖ ^ 2 + ‖f (x - unitBasisVec d j) j 0‖ ^ 2 :=
    (coord_sq_add d f j 1 _).add (coord_sq_sub d f j 0 _)
  have h_rhs : ∑' x : Fin d → ℤ, (‖f x‖ ^ 2 + ∑ j : Fin d,
        (‖f (x + unitBasisVec d j) j 1‖ ^ 2 + ‖f (x - unitBasisVec d j) j 0‖ ^ 2)) =
      (∑' x : Fin d → ℤ, ‖f x‖ ^ 2) + ∑ j : Fin d, ∑' x : Fin d → ℤ,
        (‖f (x + unitBasisVec d j) j 1‖ ^ 2 + ‖f (x - unitBasisVec d j) j 0‖ ^ 2) :=
    ((walkHilbert_memℓp_summable f).tsum_add (summable_sum fun j _ ↦ hsum_j j)).trans
      (congrArg ((∑' x : Fin d → ℤ, ‖f x‖ ^ 2) + ·) (Summable.tsum_finsetSum fun j _ ↦ hsum_j j))
  refine (h1.tsum_le_tsum (shiftOpCell_norm_sq_le d p q f)
    (shiftOp_rhs_summable d p q f)).trans ?_
  rw [tsum_mul_left, h_rhs]
  have hterm (j : Fin d) : ∑' x : Fin d → ℤ,
      (‖f (x + unitBasisVec d j) j 1‖ ^ 2 + ‖f (x - unitBasisVec d j) j 0‖ ^ 2) =
      ∑' x : Fin d → ℤ, (‖f x j 0‖ ^ 2 + ‖f x j 1‖ ^ 2) := by
    rw [(coord_sq_add d f j 1 _).tsum_add (coord_sq_sub d f j 0 _),
      (show ∑' x, ‖f (x + unitBasisVec d j) j 1‖ ^ 2 = ∑' x, ‖f x j 1‖ ^ 2 from
        (Equiv.addRight (unitBasisVec d j)).tsum_eq fun x ↦ ‖f x j 1‖ ^ 2),
      (show ∑' x, ‖f (x - unitBasisVec d j) j 0‖ ^ 2 = ∑' x, ‖f x j 0‖ ^ 2 from
        (Equiv.subRight (unitBasisVec d j)).tsum_eq fun x ↦ ‖f x j 0‖ ^ 2),
      add_comm, ← (coord_sq_id d f j 0).tsum_add (coord_sq_id d f j 1)]
  have hshift : ∑ j : Fin d, ∑' x,
      (‖f (x + unitBasisVec d j) j 1‖ ^ 2 + ‖f (x - unitBasisVec d j) j 0‖ ^ 2) = ‖f‖ ^ 2 :=
    (Finset.sum_congr rfl fun j _ ↦ hterm j).trans <|
      (Summable.tsum_finsetSum fun j _ ↦
        (coord_sq_id d f j 0).add (coord_sq_id d f j 1)).symm.trans <|
      (tsum_congr fun x ↦ (walkCell_norm_sq d (f x)).symm).trans (walkHilbert_norm_sq d f).symm
  rw [← walkHilbert_norm_sq, hshift]
  change 2 * M ^ 2 * (‖f‖ ^ 2 + ‖f‖ ^ 2) ≤ (2 * M * ‖f‖) ^ 2; nlinarith

/-- The quantum walk shift operator `S = S_1 ⊕ ⋯ ⊕ S_d` on `WalkHilbert d`. -/
def shiftOp (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) : WalkHilbert d →L[ℂ] WalkHilbert d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨shiftOpCell d p q f, shiftOpCell_memℓp d p q f⟩
      map_add' := fun f g ↦ by
        ext x j a
        change shiftOpCell d p q (f + g) x j a =
          shiftOpCell d p q f x j a + shiftOpCell d p q g x j a
        fin_cases a <;> simp [shiftOpCell] <;> ring
      map_smul' := fun c f ↦ by
        ext x j a
        change shiftOpCell d p q (c • f) x j a = c • shiftOpCell d p q f x j a
        fin_cases a <;> simp [shiftOpCell] <;> ring }
    (2 * ∑ j : Fin d, (|p j| + ‖q j‖)) (shiftOp_bound d p q)

/-- Pointwise action of `shiftOp d p q`. -/
@[simp] theorem shiftOp_apply (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) (f : WalkHilbert d)
    (x : Fin d → ℤ) (j : Fin d) (a : Fin 2) :
    shiftOp d p q f x j a =
      if a = 0 then (p j : ℂ) * f x j 0 + q j * f (x + unitBasisVec d j) j 1
      else star (q j) * f (x - unitBasisVec d j) j 0 - (p j : ℂ) * f x j 1 := by
  change (shiftOpCell d p q f x j) a = _; fin_cases a <;> rfl

/-- Zero-spin component of `shiftOp d p q f x j`. -/
theorem shiftOp_apply_zero (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) (f : WalkHilbert d)
    (x : Fin d → ℤ) (j : Fin d) :
    shiftOp d p q f x j 0 = (p j : ℂ) * f x j 0 + q j * f (x + unitBasisVec d j) j 1 := by simp

/-- One-spin component of `shiftOp d p q f x j`. -/
theorem shiftOp_apply_one (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) (f : WalkHilbert d)
    (x : Fin d → ℤ) (j : Fin d) :
    shiftOp d p q f x j 1 = star (q j) * f (x - unitBasisVec d j) j 0 - (p j : ℂ) * f x j 1 := by
  simp

private lemma summable_walk_coord_mul {d : ℕ} (c : ℂ) (u v : WalkHilbert d)
    (σ τ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (j : Fin d) (a b : Fin 2) :
    Summable fun x : Fin d → ℤ ↦ c * star (u (σ x) j a) * v (τ x) j b := by
  refine Summable.of_norm_bounded
    (g := fun x ↦ ‖c‖ * ((‖u (σ x) j a‖ ^ 2 + ‖v (τ x) j b‖ ^ 2) / 2))
    (((walkHilbert_coord_sq_summable d u j a σ).add
      (walkHilbert_coord_sq_summable d v j b τ)).div_const 2 |>.mul_left _) fun x ↦ ?_
  rw [norm_mul, norm_mul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖u (σ x) j a‖ - ‖v (τ x) j b‖)]) (norm_nonneg c)

private lemma walk_tsum_add_sub {d : ℕ} (c : ℂ) (u v : WalkHilbert d) (j : Fin d)
    (a b : Fin 2) (k : Fin d → ℤ) :
    ∑' x, c * star (u (x + k) j a) * v x j b = ∑' x, c * star (u x j a) * v (x - k) j b := by
  simpa only [add_sub_cancel_right] using
    (show ∑' x, c * star (u (x + k) j a) * v (x + k - k) j b =
        ∑' x, c * star (u x j a) * v (x - k) j b from
      (Equiv.addRight k).tsum_eq fun x ↦ c * star (u x j a) * v (x - k) j b)

private lemma walk_tsum_sub_add {d : ℕ} (c : ℂ) (u v : WalkHilbert d) (j : Fin d)
    (a b : Fin 2) (k : Fin d → ℤ) :
    ∑' x, c * star (u (x - k) j a) * v x j b = ∑' x, c * star (u x j a) * v (x + k) j b := by
  simpa only [sub_add_cancel] using
    (show ∑' x, c * star (u (x - k) j a) * v (x - k + k) j b =
        ∑' x, c * star (u x j a) * v (x + k) j b from
      (Equiv.subRight k).tsum_eq fun x ↦ c * star (u x j a) * v (x + k) j b)

/-- The shift operator `shiftOp d p q` is self-adjoint for any `p : Fin d → ℝ` and
`q : Fin d → ℂ`. -/
theorem shiftOp_isSelfAdjoint (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ) :
    IsSelfAdjoint (shiftOp d p q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪shiftOp d p q u, v⟫_ℂ = ⟪u, shiftOp d p q v⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp_rw [walkCell_inner_eq, RCLike.inner_apply, starRingEnd_apply]
  let e := unitBasisVec d
  have hL1 (j : Fin d) : Summable fun x ↦ (p j : ℂ) * star (u x j 0) * v x j 0 :=
    summable_walk_coord_mul (p j : ℂ) u v (Equiv.refl _) (Equiv.refl _) j 0 0
  have hL2 (j : Fin d) : Summable fun x ↦ star (q j) * star (u (x + e j) j 1) * v x j 0 :=
    summable_walk_coord_mul (star (q j)) u v (Equiv.addRight (e j)) (Equiv.refl _) j 1 0
  have hL3 (j : Fin d) : Summable fun x ↦ q j * star (u (x - e j) j 0) * v x j 1 :=
    summable_walk_coord_mul (q j) u v (Equiv.subRight (e j)) (Equiv.refl _) j 0 1
  have hL4 (j : Fin d) : Summable fun x ↦ (-(p j : ℂ)) * star (u x j 1) * v x j 1 :=
    summable_walk_coord_mul (-(p j : ℂ)) u v (Equiv.refl _) (Equiv.refl _) j 1 1
  have hR2 (j : Fin d) : Summable fun x ↦ q j * star (u x j 0) * v (x + e j) j 1 :=
    summable_walk_coord_mul (q j) u v (Equiv.refl _) (Equiv.addRight (e j)) j 0 1
  have hR3 (j : Fin d) : Summable fun x ↦ star (q j) * star (u x j 1) * v (x - e j) j 0 :=
    summable_walk_coord_mul (star (q j)) u v (Equiv.refl _) (Equiv.subRight (e j)) j 1 0
  have hptL (j : Fin d) (x : Fin d → ℤ) :
      v x j 0 * star (shiftOp d p q u x j 0) + v x j 1 * star (shiftOp d p q u x j 1) =
        ((p j : ℂ) * star (u x j 0) * v x j 0 +
          star (q j) * star (u (x + e j) j 1) * v x j 0) +
          (q j * star (u (x - e j) j 0) * v x j 1 + (-(p j : ℂ)) * star (u x j 1) * v x j 1) := by
    simp only [shiftOp_apply_zero, shiftOp_apply_one, star_add, star_sub, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
  have hptR (j : Fin d) (x : Fin d → ℤ) :
      shiftOp d p q v x j 0 * star (u x j 0) + shiftOp d p q v x j 1 * star (u x j 1) =
        ((p j : ℂ) * star (u x j 0) * v x j 0 + q j * star (u x j 0) * v (x + e j) j 1) +
          (star (q j) * star (u x j 1) * v (x - e j) j 0 +
            (-(p j : ℂ)) * star (u x j 1) * v x j 1) := by
    simp only [shiftOp_apply_zero, shiftOp_apply_one]; ring
  rw [Summable.tsum_finsetSum fun j _ ↦ (((hL1 j).add (hL2 j)).add
      ((hL3 j).add (hL4 j))).congr (fun x ↦ (hptL j x).symm),
    Summable.tsum_finsetSum fun j _ ↦ (((hL1 j).add (hR2 j)).add
      ((hR3 j).add (hL4 j))).congr (fun x ↦ (hptR j x).symm)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_congr (hptL j), tsum_congr (hptR j),
    ((hL1 j).add (hL2 j)).tsum_add ((hL3 j).add (hL4 j)), (hL1 j).tsum_add (hL2 j),
    (hL3 j).tsum_add (hL4 j), ((hL1 j).add (hR2 j)).tsum_add ((hR3 j).add (hL4 j)),
    (hL1 j).tsum_add (hR2 j), (hR3 j).tsum_add (hL4 j),
    walk_tsum_add_sub (star (q j)) u v j 1 0 (e j),
    walk_tsum_sub_add (q j) u v j 0 1 (e j)]; ring

/-- Under `∀ j, p j ^ 2 + ‖q j‖ ^ 2 = 1`, `shiftOp d p q` is an involution (`S * S = 1`). -/
theorem shiftOp_mul_self (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ)
    (hpq : ∀ j, p j ^ 2 + ‖q j‖ ^ 2 = 1) : shiftOp d p q * shiftOp d p q = 1 := by
  ext f x j a; rw [mul_apply_eq_comp, one_apply_eq_self]
  have hunit : (p j : ℂ) * (p j : ℂ) + q j * star (q j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.normSq_eq_norm_sq, ← sq, hpq j, Complex.ofReal_one]
  fin_cases a
  · change shiftOp d p q (shiftOp d p q f) x j 0 = f x j 0
    simp only [shiftOp_apply_zero, shiftOp_apply_one, add_sub_cancel_right]
    linear_combination f x j 0 * hunit
  · change shiftOp d p q (shiftOp d p q f) x j 1 = f x j 1
    simp only [shiftOp_apply_zero, shiftOp_apply_one, sub_add_cancel]
    linear_combination f x j 1 * hunit

/-- Under `∀ j, p j ^ 2 + ‖q j‖ ^ 2 = 1`, `shiftOp d p q` is unitary. -/
theorem shiftOp_mem_unitary (d : ℕ) (p : Fin d → ℝ) (q : Fin d → ℂ)
    (hpq : ∀ j, p j ^ 2 + ‖q j‖ ^ 2 = 1) :
    shiftOp d p q ∈ unitary (WalkHilbert d →L[ℂ] WalkHilbert d) := by
  rw [Unitary.mem_iff, (shiftOp_isSelfAdjoint d p q).star_eq, shiftOp_mul_self d p q hpq]
  exact ⟨rfl, rfl⟩

end ShiftOperator

section CoinAndWalk

private lemma coinOp_memℓp {d : ℕ} (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d)
    (hC : ∀ x, ‖C x‖ ≤ 1) (f : WalkHilbert d) :
    (fun x ↦ C x (f x)) ∈ lp (fun _ : Fin d → ℤ ↦ WalkCell d) 2 :=
  (memℓp_two_iff _).mpr <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (((C x).le_opNorm (f x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hC x))) 2) (walkHilbert_memℓp_summable f)

/-- Local coin multiplication operator `(C f) x = C x (f x)` on `WalkHilbert d`. -/
def coinOp {d : ℕ} (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d) (hC : ∀ x, ‖C x‖ ≤ 1) :
    WalkHilbert d →L[ℂ] WalkHilbert d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ C x (f x), coinOp_memℓp C hC f⟩
      map_add' := fun f g ↦ by ext x j a; change (C x (f x + g x)) j a = _; rw [map_add]; rfl
      map_smul' := fun c f ↦ by ext x j a; change (C x (c • f x)) j a = _; rw [map_smul]; rfl }
    1 fun f ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        walkHilbert_norm_sq, walkHilbert_norm_sq]
      have hmem : Summable fun x ↦ ‖C x (f x)‖ ^ 2 := by
        simpa using (memℓp_two_iff _).mp (coinOp_memℓp C hC f)
      exact hmem.tsum_le_tsum (fun x ↦ pow_le_pow_left₀ (norm_nonneg _)
        (((C x).le_opNorm (f x)).trans (mul_le_of_le_one_left (norm_nonneg _) (hC x))) 2)
        (walkHilbert_memℓp_summable f)

/-- Pointwise action of `coinOp C hC`. -/
@[simp] theorem coinOp_apply {d : ℕ} (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d)
    (hC : ∀ x, ‖C x‖ ≤ 1) (f : WalkHilbert d) (x : Fin d → ℤ) :
    coinOp C hC f x = C x (f x) := (rfl)

/-- Adjoint of `coinOp C hC` acts pointwise by `star (C x)`. -/
theorem star_coinOp {d : ℕ} (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d)
    (hC : ∀ x, ‖C x‖ ≤ 1) :
    star (coinOp C hC) = coinOp (fun x ↦ star (C x)) (fun x ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]; exact hC x) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  change ⟪C x (v x), u x⟫_ℂ = ⟪v x, star (C x) (u x)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- If every local coin `C x` is self-adjoint, then `coinOp C hC` is self-adjoint. -/
theorem coinOp_isSelfAdjoint {d : ℕ} (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d)
    (hC : ∀ x, ‖C x‖ ≤ 1) (hsa : ∀ x, IsSelfAdjoint (C x)) :
    IsSelfAdjoint (coinOp C hC) := by
  change star (coinOp C hC) = coinOp C hC
  rw [star_coinOp]; ext f x j a; rw [coinOp_apply, coinOp_apply, (hsa x).star_eq]

/-- If every local coin `C x` is unitary, then `coinOp C hC` is unitary. -/
theorem coinOp_mem_unitary {d : ℕ} (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d)
    (hC : ∀ x, ‖C x‖ ≤ 1) (hu : ∀ x, C x ∈ unitary (WalkCell d →L[ℂ] WalkCell d)) :
    coinOp C hC ∈ unitary (WalkHilbert d →L[ℂ] WalkHilbert d) := by
  rw [Unitary.mem_iff, star_coinOp]
  have hmul (A B : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d) (hA : ∀ x, ‖A x‖ ≤ 1)
      (hB : ∀ x, ‖B x‖ ≤ 1) (hAB : ∀ x, A x * B x = 1) : coinOp A hA * coinOp B hB = 1 := by
    ext f x j a; rw [mul_apply_eq_comp, coinOp_apply, coinOp_apply, one_apply_eq_self]
    exact congrArg (fun v : WalkCell d ↦ v j a) (by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using congrArg (· (f x)) (hAB x))
  exact ⟨hmul _ _ _ hC fun x ↦ (Unitary.mem_iff.mp (hu x)).1,
    hmul _ _ hC _ fun x ↦ (Unitary.mem_iff.mp (hu x)).2⟩

/-- The quantum walk evolution operator `U = S * C`. -/
def walkOp {d : ℕ} (S C : WalkHilbert d →L[ℂ] WalkHilbert d) :
    WalkHilbert d →L[ℂ] WalkHilbert d := S * C

/-- Definitional unfolding of `walkOp`. -/
theorem walkOp_def {d : ℕ} (S C : WalkHilbert d →L[ℂ] WalkHilbert d) : walkOp S C = S * C := (rfl)

/-- Pointwise application of `walkOp`. -/
@[simp] theorem walkOp_apply {d : ℕ} (S C : WalkHilbert d →L[ℂ] WalkHilbert d)
    (f : WalkHilbert d) : walkOp S C f = S (C f) := by rw [walkOp_def, mul_apply_eq_comp]

/-- Product of unitary shift and coin operators is unitary. -/
theorem walkOp_mem_unitary {d : ℕ} {S C : WalkHilbert d →L[ℂ] WalkHilbert d}
    (hS : S ∈ unitary (WalkHilbert d →L[ℂ] WalkHilbert d))
    (hC : C ∈ unitary (WalkHilbert d →L[ℂ] WalkHilbert d)) :
    walkOp S C ∈ unitary (WalkHilbert d →L[ℂ] WalkHilbert d) := Submonoid.mul_mem _ hS hC

end CoinAndWalk

section PositionModulus

/-- Euclidean norm `|x|` of a lattice site `x ∈ ℤᵈ`. -/
def latticeNorm (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  ‖(WithLp.toLp 2 (fun j ↦ (x j : ℝ)) : EuclideanSpace ℝ (Fin d))‖

/-- Definitional unfolding of `latticeNorm`. -/
theorem latticeNorm_def (d : ℕ) (x : Fin d → ℤ) :
    latticeNorm d x = ‖(WithLp.toLp 2 (fun j ↦ (x j : ℝ)) : EuclideanSpace ℝ (Fin d))‖ := (rfl)

/-- `latticeNorm d x` is nonnegative. -/
theorem latticeNorm_nonneg (d : ℕ) (x : Fin d → ℤ) : 0 ≤ latticeNorm d x := norm_nonneg _

/-- Squared Euclidean norm on `ℤᵈ`. -/
theorem latticeNorm_sq (d : ℕ) (x : Fin d → ℤ) :
    latticeNorm d x ^ 2 = ∑ j : Fin d, (x j : ℝ) ^ 2 := by
  rw [latticeNorm_def, PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- The lattice norm of `0 ∈ ℤᵈ` is `0`. -/
theorem latticeNorm_zero (d : ℕ) : latticeNorm d 0 = 0 := by
  rw [← sq_eq_zero_iff, latticeNorm_sq]; simp

/-- Reverse triangle inequality for lattice translation `x + y`. -/
theorem abs_latticeNorm_add_sub_le (d : ℕ) (x y : Fin d → ℤ) :
    |latticeNorm d (x + y) - latticeNorm d x| ≤ latticeNorm d y :=
  (abs_norm_sub_norm_le
    (WithLp.toLp 2 fun j ↦ ((x + y) j : ℝ) : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 fun j ↦ (x j : ℝ))).trans_eq <| congrArg norm (by ext j; simp [Int.cast_add])

/-- Reverse triangle inequality for lattice translation `x - y`. -/
theorem abs_latticeNorm_sub_sub_le (d : ℕ) (x y : Fin d → ℤ) :
    |latticeNorm d (x - y) - latticeNorm d x| ≤ latticeNorm d y := by
  refine (abs_norm_sub_norm_le
    (WithLp.toLp 2 fun j ↦ ((x - y) j : ℝ) : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 fun j ↦ (x j : ℝ))).trans_eq ?_
  rw [← norm_neg]; exact congrArg norm (by ext j; simp [Int.cast_sub])

/-- Every standard basis vector `unitBasisVec d j` has Euclidean norm `1`. -/
theorem latticeNorm_unitBasisVec (d : ℕ) (j : Fin d) : latticeNorm d (unitBasisVec d j) = 1 :=
  (sq_eq_sq₀ (latticeNorm_nonneg d _) zero_le_one).mp (by rw [one_pow, latticeNorm_sq]; simp)

/-- Unbounded position modulus operator `|Q|` on `WalkHilbert d`. -/
def absPosOp (d : ℕ) : WalkHilbert d →ₗ.[ℂ] WalkHilbert d :=
  LinearPMap.unitaryConj (walkHilbertCellEquiv d).symm
    (MeasureTheory.lpDiagonalOp fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦ (latticeNorm d p.1 : ℂ))

/-- Definitional unfolding of `absPosOp`. -/
theorem absPosOp_def (d : ℕ) : absPosOp d = LinearPMap.unitaryConj (walkHilbertCellEquiv d).symm
    (MeasureTheory.lpDiagonalOp fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦
      (latticeNorm d p.1 : ℂ)) := (rfl)

/-- Domain characterization of `absPosOp d`: `u ∈ D(|Q|)` iff `∑_x |x|² ‖u x‖² < ∞`. -/
theorem mem_absPosOp_domain_iff (d : ℕ) (u : WalkHilbert d) :
    u ∈ (absPosOp d).domain ↔ Summable fun x : Fin d → ℤ ↦ latticeNorm d x ^ 2 * ‖u x‖ ^ 2 := by
  rw [absPosOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable,
    show (fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦
        ‖(latticeNorm d p.1 : ℂ)‖ ^ 2 * ‖walkHilbertCellEquiv d u p‖ ^ 2) =
      fun p ↦ latticeNorm d p.1 ^ 2 * ‖u p.1 p.2.1 p.2.2‖ ^ 2 from funext fun p ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, walkHilbertCellEquiv_apply]]
  exact summable_walk_weight_iff d (fun x ↦ latticeNorm d x ^ 2) (fun x ↦ sq_nonneg _) u

/-- Pointwise action of `absPosOp d` on its domain. -/
@[simp] theorem absPosOp_apply (d : ℕ) (u : (absPosOp d).domain) (x : Fin d → ℤ) :
    (absPosOp d u) x = (latticeNorm d x : ℂ) • (u : WalkHilbert d) x := by
  ext j a
  have h1 : (absPosOp d u) x j a = _ := congrArg (fun v : WalkHilbert d ↦ v x j a)
    (LinearPMap.unitaryConj_apply (walkHilbertCellEquiv d).symm _ u)
  rw [h1, walkHilbertCellEquiv_symm_apply, MeasureTheory.lpDiagonalOp_apply]
  simp only [LinearIsometryEquiv.symm_symm, walkHilbertCellEquiv_apply]; rfl

/-- `absPosOp d` is self-adjoint. -/
theorem isSelfAdjoint_absPosOp (d : ℕ) : IsSelfAdjoint (absPosOp d) :=
  MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal
    (fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦ latticeNorm d p.1) (walkHilbertCellEquiv d).symm

/-- `absPosOp d` is nonnegative. -/
theorem isNonnegative_absPosOp (d : ℕ) : (absPosOp d).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro u
  rw [lp.inner_eq_tsum, RCLike.re_to_complex,
    Complex.re_tsum (lp.summable_inner (u : WalkHilbert d) (absPosOp d u))]
  refine tsum_nonneg fun x ↦ ?_
  simp only [absPosOp_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (latticeNorm_nonneg d x) (sq_nonneg _)

private lemma absPosOp_eigenbasis (d : ℕ) (p : (Fin d → ℤ) × Fin d × Fin 2) :
    ∃ h : walkHilbertBasis d p ∈ (absPosOp d).domain,
      absPosOp d ⟨walkHilbertBasis d p, h⟩ = (latticeNorm d p.1 : ℂ) • walkHilbertBasis d p := by
  have hmem : walkHilbertBasis d p ∈ (absPosOp d).domain := by
    rw [mem_absPosOp_domain_iff]
    refine summable_of_ne_finset_zero (s := {p.1}) fun x hx ↦ ?_
    have h0 : walkHilbertBasis d p x = 0 := by
      ext j a; simp [show (x, (j, a)) ≠ p from fun heq ↦ hx (by simp [← heq])]
    simp [h0]
  refine ⟨hmem, ?_⟩; ext x j a; rw [absPosOp_apply]
  change (latticeNorm d x : ℂ) * walkHilbertBasis d p x j a =
    (latticeNorm d p.1 : ℂ) * walkHilbertBasis d p x j a
  by_cases hx : x = p.1
  · subst hx; rfl
  · simp [show (x, (j, a)) ≠ p from fun h ↦ hx (congrArg Prod.fst h)]

private lemma linearPMap_spectralPVM_eq_realSpectralPVM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.spectralPVM hA = A.realSpectralPVM hA := by
  have hneg : (-Complex.I).im ≠ 0 := by simp
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent hA (hz := hneg) ?_
  rw [← LinearPMap.spectralPVM_resolvent hA hneg]; congr 1; ext r; simp

private lemma absPosOp_spectralPVM_eq_eigenbasisPVM (d : ℕ) :
    (absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d) =
      TauCeti.ProjValMeasure.eigenbasisPVM (walkHilbertBasis d)
        (fun p : (Fin d → ℤ) × Fin d × Fin 2 ↦ latticeNorm d p.1) := by
  rw [linearPMap_spectralPVM_eq_realSpectralPVM (isSelfAdjoint_absPosOp d)]
  exact LinearPMap.realSpectralPVM_eq_eigenbasisPVM (isSelfAdjoint_absPosOp d)
    (walkHilbertBasis d) (absPosOp_eigenbasis d)

/-- Spectral projections of `absPosOp d` act as pointwise lattice indicator multiplications. -/
theorem absPosOp_spectralPVM_proj_apply (d : ℕ) (E : Set ℝ) (hE : MeasurableSet E)
    (u : WalkHilbert d) (x : Fin d → ℤ) :
    ((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).proj E hE u x =
      by classical exact if latticeNorm d x ∈ E then u x else 0 := by
  classical ext j a
  rw [← walkHilbertBasis_inner d (x, (j, a)), absPosOp_spectralPVM_eq_eigenbasisPVM d,
    TauCeti.ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj, walkHilbertBasis_inner]
  split_ifs <;> rfl

private lemma lintegral_absPosOp_diag (d : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (u : WalkHilbert d) :
    ∫⁻ t : ℝ, ENNReal.ofReal ((g t) ^ 2) ∂
        (((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).diag u) =
      ∑' p : (Fin d → ℤ) × Fin d × Fin 2,
        ENNReal.ofReal ((g (latticeNorm d p.1)) ^ 2 * ‖u p.1 p.2.1 p.2.2‖ ^ 2) := by
  rw [absPosOp_spectralPVM_eq_eigenbasisPVM d, TauCeti.ProjValMeasure.eigenbasisPVM_diag,
    lintegral_sum_measure]
  exact tsum_congr fun p ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (hg.pow_const 2).ennreal_ofReal, smul_eq_mul,
      ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, walkHilbertBasis_inner]

/-- Domain characterization of `borelFunc (absPosOp d) _ g hg`. -/
theorem mem_borelFunc_absPosOp_domain_iff (d : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (u : WalkHilbert d) :
    u ∈ (LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d) g hg).domain ↔
      Summable fun x : Fin d → ℤ ↦ (g (latticeNorm d x)) ^ 2 * ‖u x‖ ^ 2 := by
  rw [LinearPMap.mem_borelFunc_domain_iff]
  have hint_iff : Integrable (fun r : ℝ ↦ (g r) ^ 2)
      (((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).diag u) ↔
      ∫⁻ r : ℝ, ENNReal.ofReal ((g r) ^ 2) ∂
        (((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).diag u) < ∞ := by
    simp only [Integrable, HasFiniteIntegral, (hg.pow_const 2).aestronglyMeasurable, true_and,
      show (fun r : ℝ ↦ ‖(g r) ^ 2‖ₑ) = fun r ↦ ENNReal.ofReal ((g r) ^ 2) from
        funext fun r ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]]
  rw [hint_iff, lintegral_absPosOp_diag d hg u, ← summable_walk_weight_iff d
    (fun x ↦ (g (latticeNorm d x)) ^ 2) (fun x ↦ sq_nonneg _) u]
  exact ⟨fun h ↦ (ENNReal.summable_toReal h.ne).congr fun _ ↦
      ENNReal.toReal_ofReal (by positivity),
    fun h ↦ ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h ▸ ENNReal.ofReal_lt_top⟩

/-- Parseval norm formula for `borelFunc (absPosOp d) _ g hg u`. -/
theorem norm_sq_borelFunc_absPosOp_apply (d : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (u : (LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d) g hg).domain) :
    ‖LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d) g hg u‖ ^ 2 =
      ∑' x : Fin d → ℤ, (g (latticeNorm d x)) ^ 2 * ‖(u : WalkHilbert d) x‖ ^ 2 := by
  have hsum_p := (summable_walk_weight_iff d (fun x ↦ (g (latticeNorm d x)) ^ 2)
    (fun x ↦ sq_nonneg _) (u : WalkHilbert d)).mpr
    ((mem_borelFunc_absPosOp_domain_iff d hg (u : WalkHilbert d)).mp u.2)
  rw [LinearPMap.norm_sq_borelFunc_apply,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hg.pow_const 2).aestronglyMeasurable, lintegral_absPosOp_diag d hg (u : WalkHilbert d),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_p,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity),
    hsum_p.tsum_prod' (fun _ ↦ Summable.of_finite)]
  exact tsum_congr fun x ↦ by rw [tsum_fintype, walkCell_norm_sq_prod, Finset.mul_sum]

/-- Pointwise action of `borelFunc (absPosOp d) _ g hg` at each lattice site. -/
@[simp] theorem borelFunc_absPosOp_apply (d : ℕ) {g : ℝ → ℝ} (hg : Measurable g)
    (u : (LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d) g hg).domain)
    (x : Fin d → ℤ) :
    LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d) g hg u x =
      (g (latticeNorm d x) : ℂ) • (u : WalkHilbert d) x := by
  ext j a
  have hlim : Tendsto (fun n : ℕ ↦ ⟪walkHilbertBasis d (x, (j, a)),
      ((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).integral
        (LinearPMap.borelCutSymbol g hg n) (u : WalkHilbert d)⟫_ℂ) atTop
      (𝓝 (LinearPMap.borelFunc (absPosOp d) (isSelfAdjoint_absPosOp d) g hg u x j a)) := by
    rw [← walkHilbertBasis_inner d (x, (j, a))]
    exact (Continuous.inner (𝕜 := ℂ) continuous_const continuous_id).continuousAt.tendsto.comp
      (LinearPMap.tendsto_borelFunc_apply (isSelfAdjoint_absPosOp d) hg u)
  obtain ⟨N, hN⟩ := exists_nat_ge |g (latticeNorm d x)|
  have hconst : Tendsto (fun n : ℕ ↦ ⟪walkHilbertBasis d (x, (j, a)),
      ((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).integral
        (LinearPMap.borelCutSymbol g hg n) (u : WalkHilbert d)⟫_ℂ)
      atTop (𝓝 ((g (latticeNorm d x) : ℂ) * (u : WalkHilbert d) x j a)) :=
    tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
      have hinner := LinearPMap.inner_eigenbasis_integral_realSpectralPVM
        (isSelfAdjoint_absPosOp d) (walkHilbertBasis d) (absPosOp_eigenbasis d)
        (LinearPMap.borelCutSymbol g hg n) (u : WalkHilbert d) (x, (j, a))
      rw [← linearPMap_spectralPVM_eq_realSpectralPVM (isSelfAdjoint_absPosOp d)] at hinner
      rw [hinner, LinearPMap.borelCutSymbol_apply, walkHilbertBasis_inner]
      simp [hN.trans (Nat.cast_le.mpr hn)]
  exact tendsto_nhds_unique hlim hconst

end PositionModulus

section FinitePropagation

/-- Every quantum walk `U = shiftOp d p q * coinOp C hC` finitely propagates at step `b = 1` with
respect to the position modulus operator `absPosOp d`. -/
theorem walkOp_finitelyPropagatesAt_one {d : ℕ} (p : Fin d → ℝ) (q : Fin d → ℂ)
    (C : (Fin d → ℤ) → WalkCell d →L[ℂ] WalkCell d) (hC : ∀ x, ‖C x‖ ≤ 1) :
    FinitelyPropagatesAt (walkOp (shiftOp d p q) (coinOp C hC))
      (absPosOp d) (isSelfAdjoint_absPosOp d) 1 := by
  classical
  refine finitelyPropagatesAt_of_nonneg (isSelfAdjoint_absPosOp d) (isNonnegative_absPosOp d)
    zero_lt_one fun R₁ R₂ _ _ ψ ⟨w, hw⟩ ↦ ?_
  change ((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).proj
    (Set.Ico R₁ R₂) measurableSet_Ico w = ψ at hw
  have hcoin {y : Fin d → ℤ} (hy : latticeNorm d y ∉ Set.Ico R₁ R₂) : coinOp C hC ψ y = 0 := by
    have hwy := absPosOp_spectralPVM_proj_apply d (Set.Ico R₁ R₂) measurableSet_Ico w y
    rw [hw] at hwy; rw [coinOp_apply, show ψ y = 0 by simpa [hy] using hwy, map_zero]
  have hU (x : Fin d → ℤ) (hx : latticeNorm d x ∉ Set.Ico (R₁ - 1) (R₂ + 1)) :
      walkOp (shiftOp d p q) (coinOp C hC) ψ x = 0 := by
    have hc0 := hcoin fun hm ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hcp (j : Fin d) := hcoin (y := x + unitBasisVec d j) fun hm ↦ by
      have ht := abs_latticeNorm_add_sub_le d x (unitBasisVec d j)
      rw [latticeNorm_unitBasisVec, abs_le] at ht
      exact hx ⟨by linarith [hm.1, ht.2], by linarith [hm.2, ht.1]⟩
    have hcm (j : Fin d) := hcoin (y := x - unitBasisVec d j) fun hm ↦ by
      have ht := abs_latticeNorm_sub_sub_le d x (unitBasisVec d j)
      rw [latticeNorm_unitBasisVec, abs_le] at ht
      exact hx ⟨by linarith [hm.1, ht.2], by linarith [hm.2, ht.1]⟩
    ext j a; rw [walkOp_apply]; fin_cases a <;> [simp [hc0, hcp j]; simp [hc0, hcm j]]
  refine ⟨walkOp (shiftOp d p q) (coinOp C hC) ψ, lp.ext (funext fun x ↦ ?_)⟩
  change ((absPosOp d).spectralPVM (isSelfAdjoint_absPosOp d)).proj
    (Set.Ico (R₁ - 1) (R₂ + 1)) measurableSet_Ico
    (walkOp (shiftOp d p q) (coinOp C hC) ψ) x = _
  rw [absPosOp_spectralPVM_proj_apply]; split_ifs with hx <;> [rfl; exact (hU x hx).symm]

end FinitePropagation

end Papers.arxiv_2403_04214

end
