module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.MatrixPutinarExt
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Frame Weight Optimization Formulation and Admissibility Properties

This module formalizes Sections 2 and 3.1 of Marek Tyburec, Michal Kočvara, Marouan Handa, and
Jan Zeman, *Global weight optimization of frame structures under free-vibration eigenvalue
constraints* (`arXiv:2405.08894`).

## Main declarations

- Section 2 background interface (`Optimization.SumOfSquares.MatrixPutinar`):
  `lasserreLowerBound_mono`, `lasserreLowerBound_le_optVal`, `tendsto_lasserreLowerBound`,
  `exists_atomic_feasible_rep_of_flat`.
- Structural stiffness, mass, compliance-block, and weight operators:
  `polyStiffness`, `affineMass`, `complianceBlock`, `FrameProblem.weight`.
- Multi-loadcase frame topology optimization problem carrier:
  `FrameProblem`, `IsOrigFeasible`, `IsSdpFeasible`, `origOptVal`, `sdpOptVal`.
- Main Section 3.1 equivalences and admissibility theorems:
  `origFeasible_iff_sdpFeasible`, `origOptVal_eq_sdpOptVal`,
  `mem_range_of_complianceBlock_posSemidef`, `exists_pos_compliance_of_mem_range`,
  `FrameProblem.force_mem_range_of_static`, `FrameProblem.range_mass_le_stiffness_of_fv`,
  `FrameProblem.exists_pos_eigenvalue_of_range_le`.
- Concrete non-vacuity and non-tautology witness on a 2-element, 2-DOF frame (`sampleTwoElemFrame`).

## Source correspondence

Corresponds to `document_siopt2.tex`:
- `\label{def:sos}`,
  `\label{th:convergence}` (`[Henrion2006, Theorem 2.2]`), `\label{eq:flatextension}`:
  `Optimization.SumOfSquares.IsMatrixSOS`, `Optimization.SumOfSquares.IsMatrixArchimedean`,
  `Optimization.SumOfSquares.IsMatrixMomentFeasible`, `lasserreLowerBound_mono`,
  `lasserreLowerBound_le_optVal`, `tendsto_lasserreLowerBound`,
  `exists_atomic_feasible_rep_of_flat`.
- `\label{eq:opt_orig}`, `\label{eq:opt}`
  (`[Achtziger2008, Proposition 2.3]`):
  `FrameProblem`, `IsOrigFeasible`, `IsSdpFeasible`,
  `origFeasible_iff_sdpFeasible`, `origOptVal_eq_sdpOptVal`.
- `\label{lemma:statical_admissibility}` (`[Tyburec2021, Proposition 1]`):
  `mem_range_of_complianceBlock_posSemidef`, `FrameProblem.force_mem_range_of_static`.
- `\label{lemma:dynamic_admissibility}`: `FrameProblem.range_mass_le_stiffness_of_fv`.
- `\label{prop:exists_gamma_fv}`: `FrameProblem.exists_pos_eigenvalue_of_range_le`.

## Formalization Notes

- Section 3.1 omits the loadcase subscript on `\mathrm{Ker}(M(a))`
  (writing `M(a)` instead of `M_j(a)`). The formalization uses the loadcase mass matrix
  `P.vibM j a`.
-/

public section

open Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

/-! ### Section 2: Matrix Moment–SOS Hierarchy Interface -/

section MomentBackground

variable {σ m : Type*} [Finite σ] [Fintype m]

/-- Monotonicity of the matrix moment–SOS lower bounds:
increasing the relaxation order `r` tightens `matrixLasserreVal f G r` from below. -/
theorem lasserreLowerBound_mono {f : MvPolynomial σ ℝ} {G : Matrix m m (MvPolynomial σ ℝ)}
    (hG : G.IsSymm) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hK : ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef)
    (hbdd : BddBelow {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      IsMatrixMomentFeasible r₁ G L ∧ v = L f}) :
    matrixLasserreVal f G r₁ ≤ matrixLasserreVal f G r₂ :=
  matrixLasserreVal_mono hG hr hK hbdd

/-- Weak duality of the matrix moment–SOS hierarchy: every finite relaxation bound lies at or
below the polynomial matrix optimization infimum. -/
theorem lasserreLowerBound_le_optVal {f : MvPolynomial σ ℝ} {G : Matrix m m (MvPolynomial σ ℝ)}
    {r : ℕ} (hK : ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef)
    (hbdd : BddBelow {v : ℝ | ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      IsMatrixMomentFeasible r G L ∧ v = L f}) :
    matrixLasserreVal f G r ≤ matrixOptVal f G :=
  matrixLasserreVal_le_matrixOptVal hK hbdd

/-- Convergence of the matrix moment–SOS hierarchy (`\label{th:convergence}`,
`[Henrion2006, Theorem 2.2]`): under `IsMatrixArchimedean G` and nonempty feasible locus, the
relaxation values converge to `matrixOptVal f G`. -/
theorem tendsto_lasserreLowerBound {f : MvPolynomial σ ℝ} {G : Matrix m m (MvPolynomial σ ℝ)}
    (hG : G.IsSymm) (hArch : IsMatrixArchimedean G)
    (hK : ∃ x : σ → ℝ, (G.map (eval x)).PosSemidef) :
    Tendsto (fun r ↦ matrixLasserreVal f G r) atTop (𝓝 (matrixOptVal f G)) :=
  tendsto_matrixLasserreVal hG hArch hK

end MomentBackground

section FlatExtension

variable {σ m : Type*} [Fintype σ] [Fintype m]

/-- Curto–Fialkow flat extension atom extraction (`\label{eq:flatextension}`, `[Curto1996]`):
if `L` is feasible for the order-`r` matrix moment–SOS relaxation of `G ⪰ 0` and satisfies
`IsFlatMomentMatrix r k L` with `matrixHalfDegree G ≤ k`, then `L` agrees up to degree `2 * r`
with a convex combination of `(momentMatrix r L).rank` distinct feasible atoms. -/
theorem exists_atomic_feasible_rep_of_flat {G : Matrix m m (MvPolynomial σ ℝ)}
    (hG : G.IsSymm) {r k : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : IsMatrixMomentFeasible r G L)
    (hdG : matrixHalfDegree G ≤ k) (hflat : IsFlatMomentMatrix r k L) :
    let s := (momentMatrix r L).rank
    ∃ (pts : Fin s → σ → ℝ) (w : Fin s → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, (G.map (eval (pts i))).PosSemidef) ∧
      (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * r → L p = ∑ i, w i * eval (pts i) p) := by
  intro s
  obtain ⟨pts, w, interp, hinj, hw_pos, hw_sum, _, hrep, hinterp_deg, hinterp_eval⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hL.2.1 hflat
  refine ⟨pts, w, hinj, hw_pos, hw_sum.trans hL.1, fun i ↦ ?_, hrep⟩
  have hHerm : (G.map (eval (pts i))).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    have hsym : G b a = G a b := congrFun (congrFun hG a) b
    simp [hsym]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun c ↦ ?_
  rw [star_trivial]
  let q : m → MvPolynomial σ ℝ := fun a ↦ C (c a) * interp i
  have hq_deg : ∀ a, (q a).totalDegree ≤ r - matrixHalfDegree G := fun a ↦
    (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]
      exact (hinterp_deg i).trans (Nat.sub_le_sub_left hdG r)
  have hS : IsMatrixSOS (r - matrixHalfDegree G) (Matrix.vecMulVec q q) :=
    isMatrixSOS_vecMulVec hq_deg
  have hL_nn : 0 ≤ L (matrixFrobInner (Matrix.vecMulVec q q) G) :=
    (posSemidef_matrixLocalizingMatrix_iff hG).mp hL.2.2 _ hS
  have hdeg_frob : (matrixFrobInner (Matrix.vecMulVec q q) G).totalDegree ≤ 2 * r := by
    rw [matrixFrobInner_def]
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun a _ ↦ ?_)
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun b _ ↦ ?_)
    simp only [Matrix.vecMulVec_apply, q]
    have hGdeg := totalDegree_entry_le_two_mul_matrixHalfDegree G a b
    have hqa : (C (c a) * interp i).totalDegree ≤ r - k :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hinterp_deg i)
    have hqb : (C (c b) * interp i).totalDegree ≤ r - k :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hinterp_deg i)
    have hkr := hflat.2.1
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (C (c a) * interp i * (C (c b) * interp i)).totalDegree ≤ 2 * (r - k) :=
      (totalDegree_mul _ _).trans (by omega)
    have h2 : (G a b).totalDegree ≤ 2 * k := hGdeg.trans (Nat.mul_le_mul_left 2 hdG)
    omega
  rw [hrep _ hdeg_frob] at hL_nn
  have heval_frob : ∀ j, eval (pts j) (matrixFrobInner (Matrix.vecMulVec q q) G) =
      (if j = i then 1 else 0) * dotProduct c ((G.map (eval (pts j))).mulVec c) := fun j ↦ by
    rw [eval_matrixFrobInner]
    simp only [Matrix.vecMulVec_apply, q, map_mul, eval_C, hinterp_eval]
    split_ifs with hj
    · simp only [one_mul, mul_one, dotProduct, Matrix.mulVec, Matrix.map_apply]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    · simp
  simp only [heval_frob] at hL_nn
  have hsum_single : (∑ j : Fin s, w j *
      ((if j = i then (1 : ℝ) else 0) * dotProduct c ((G.map (eval (pts j))).mulVec c))) =
      w i * dotProduct c ((G.map (eval (pts i))).mulVec c) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum_single] at hL_nn
  exact nonneg_of_mul_nonneg_right hL_nn (hw_pos i)

end FlatExtension

/-! ### Matrix Assembly and Linear-Algebra Primitives -/

section AssemblyAndBlocks

variable {Elem n : Type*}

/-- Polynomial frame stiffness matrix assembly:
`K(a) = ∑ e, (a_e K^{(1)}_e + a_e^2 K^{(2)}_e + a_e^3 K^{(3)}_e)`. -/
@[expose] def polyStiffness [Fintype Elem] (K1 K2 K3 : Elem → Matrix n n ℝ) (a : Elem → ℝ) :
    Matrix n n ℝ :=
  ∑ e : Elem, (a e • K1 e + a e ^ 2 • K2 e + a e ^ 3 • K3 e)

/-- Definitional formula for `polyStiffness`. -/
theorem polyStiffness_def [Fintype Elem] (K1 K2 K3 : Elem → Matrix n n ℝ) (a : Elem → ℝ) :
    polyStiffness K1 K2 K3 a =
      ∑ e : Elem, (a e • K1 e + a e ^ 2 • K2 e + a e ^ 3 • K3 e) := rfl

@[simp] theorem polyStiffness_zero [Fintype Elem] (K1 K2 K3 : Elem → Matrix n n ℝ) :
    polyStiffness K1 K2 K3 0 = 0 := by
  simp [polyStiffness_def]

/-- Positive homogeneity separation of `polyStiffness` under scaling `δ • a`. -/
theorem polyStiffness_smul [Fintype Elem] (K1 K2 K3 : Elem → Matrix n n ℝ)
    (δ : ℝ) (a : Elem → ℝ) :
    polyStiffness K1 K2 K3 (fun e ↦ δ * a e) =
      δ • (∑ e : Elem, a e • K1 e) +
        δ ^ 2 • (∑ e : Elem, a e ^ 2 • K2 e) +
        δ ^ 3 • (∑ e : Elem, a e ^ 3 • K3 e) := by
  simp only [polyStiffness_def, Finset.smul_sum, mul_pow, smul_smul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- Positive semidefiniteness of `polyStiffness` for nonnegative cross-section areas and PSD
element matrices. -/
theorem posSemidef_polyStiffness [Fintype Elem]
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (polyStiffness K1 K2 K3 a).PosSemidef := by
  classical
  rw [polyStiffness_def]
  induction (Finset.univ : Finset Elem) using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef)
  | insert e s he ih =>
    rw [Finset.sum_insert he]
    have h1 : (a e • K1 e).PosSemidef := (hK1 e).smul (ha e)
    have h2 : (a e ^ 2 • K2 e).PosSemidef := (hK2 e).smul (sq_nonneg (a e))
    have h3 : (a e ^ 3 • K3 e).PosSemidef := (hK3 e).smul (pow_nonneg (ha e) 3)
    exact ((h1.add h2).add h3).add ih

/-- Affine structural mass matrix assembly:
`M(a) = M^{(0)} + ∑ e, a_e M^{(1)}_e`. -/
@[expose] def affineMass [Fintype Elem] (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ)
    (a : Elem → ℝ) : Matrix n n ℝ :=
  M0 + ∑ e : Elem, a e • M1 e

/-- Definitional formula for `affineMass`. -/
theorem affineMass_def [Fintype Elem] (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ)
    (a : Elem → ℝ) :
    affineMass M0 M1 a = M0 + ∑ e : Elem, a e • M1 e := rfl

@[simp] theorem affineMass_zero [Fintype Elem] (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ) :
    affineMass M0 M1 0 = M0 := by
  simp [affineMass_def]

/-- Scaling expansion `affineMass M0 M1 (δ • a) = M0 + δ • ∑ e, a_e M^{(1)}_e`. -/
theorem affineMass_smul [Fintype Elem] (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ)
    (δ : ℝ) (a : Elem → ℝ) :
    affineMass M0 M1 (fun e ↦ δ * a e) = M0 + δ • (∑ e : Elem, a e • M1 e) := by
  simp only [affineMass_def, Finset.smul_sum, smul_smul]

/-- Positive semidefiniteness of `affineMass` for nonnegative cross-section areas and PSD mass
matrices. -/
theorem posSemidef_affineMass [Fintype Elem]
    {M0 : Matrix n n ℝ} {M1 : Elem → Matrix n n ℝ}
    (hM0 : M0.PosSemidef) (hM1 : ∀ e, (M1 e).PosSemidef)
    {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (affineMass M0 M1 a).PosSemidef := by
  classical
  rw [affineMass_def]
  refine hM0.add ?_
  induction (Finset.univ : Finset Elem) using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef)
  | insert e s he ih =>
    rw [Finset.sum_insert he]
    exact ((hM1 e).smul (ha e)).add ih

/-- The compliance block matrix `[cBar, -f^T; -f, K]` appearing in `\label{eq:opt_static}`. -/
@[expose] def complianceBlock (cBar : ℝ) (f : n → ℝ) (K : Matrix n n ℝ) :
    Matrix (Fin 1 ⊕ n) (Fin 1 ⊕ n) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ cBar) (Matrix.of fun _ j ↦ -f j)
    (Matrix.of fun i _ ↦ -f i) K

/-- Definitional formula for `complianceBlock`. -/
theorem complianceBlock_def (cBar : ℝ) (f : n → ℝ) (K : Matrix n n ℝ) :
    complianceBlock cBar f K =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ cBar) (Matrix.of fun _ j ↦ -f j)
        (Matrix.of fun i _ ↦ -f i) K := rfl

/-- Exact quadratic form of `complianceBlock cBar f K` on `Sum.elim (fun _ ↦ t) x`. -/
theorem dotProduct_complianceBlock_sumElim [Fintype n] (cBar : ℝ) (f : n → ℝ)
    (K : Matrix n n ℝ) (t : ℝ) (x : n → ℝ) :
    dotProduct (Sum.elim (fun _ : Fin 1 ↦ t) x)
        ((complianceBlock cBar f K).mulVec (Sum.elim (fun _ : Fin 1 ↦ t) x)) =
      cBar * t ^ 2 - 2 * t * dotProduct f x + dotProduct x (K.mulVec x) := by
  rw [complianceBlock_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [dotProduct_add, dotProduct_add]
  have h1 : dotProduct (fun _ : Fin 1 ↦ t)
      ((Matrix.of fun _ _ ↦ cBar).mulVec (fun _ : Fin 1 ↦ t)) = cBar * t ^ 2 := by
    simp [dotProduct, Matrix.mulVec]; ring
  have h2 : dotProduct (fun _ : Fin 1 ↦ t) ((Matrix.of fun _ j ↦ -f j).mulVec x) =
      -(t * dotProduct f x) := by
    simp [dotProduct, Matrix.mulVec, Finset.sum_neg_distrib]
  have h3 : dotProduct x ((Matrix.of fun i _ ↦ -f i).mulVec (fun _ : Fin 1 ↦ t)) =
      -(t * dotProduct f x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3]
  ring

/-- Symmetry of `complianceBlock cBar f K` whenever `K` is symmetric. -/
theorem complianceBlock_isHermitian (cBar : ℝ) (f : n → ℝ)
    {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    (complianceBlock cBar f K).IsHermitian := by
  rw [complianceBlock_def]
  refine Matrix.IsHermitian.fromBlocks ?_ ?_ hK
  · ext i j; simp
  · ext i j; simp

/-- Static admissibility (`\label{lemma:statical_admissibility}`, `[Tyburec2021, Proposition 1]`):
if `complianceBlock cBar f K` is positive semidefinite and `K` is symmetric, then
`f ∈ LinearMap.range K.mulVecLin`. -/
theorem mem_range_of_complianceBlock_posSemidef [Fintype n]
    {cBar : ℝ} {f : n → ℝ} {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (hblock : (complianceBlock cBar f K).PosSemidef) :
    f ∈ LinearMap.range K.mulVecLin := by
  classical
  let b := hK.eigenvectorBasis
  let lam := hK.eigenvalues
  have hinner : ∀ (i : n) (x : n → ℝ),
      inner ℝ (b i) (WithLp.toLp 2 x) = dotProduct (b i).ofLp x := fun i x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hf_repr : f = ∑ i : n, dotProduct (b i).ofLp f • (b i).ofLp := by
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, hinner] using
      congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 f)).symm
  have hker_orth : ∀ v : n → ℝ, K.mulVec v = 0 → dotProduct f v = 0 := fun v hv ↦ by
    by_contra hfv
    let s : ℝ := (cBar + 1) / (2 * dotProduct f v)
    have hq := hblock.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Fin 1 ↦ 1) (fun j ↦ s * v j))
    rw [star_trivial, dotProduct_complianceBlock_sumElim] at hq
    have hKv : K.mulVec (fun j ↦ s * v j) = 0 := by
      simp only [show (fun j ↦ s * v j) = s • v from rfl, Matrix.mulVec_smul, hv, smul_zero]
    have hfv' : dotProduct f (fun j ↦ s * v j) = s * dotProduct f v := by
      simp [dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hKv, dotProduct_zero, add_zero, hfv', one_pow, mul_one, mul_one] at hq
    have hmul : 2 * (s * dotProduct f v) = cBar + 1 := by
      dsimp only [s]
      field_simp [hfv]
    linarith
  refine ⟨∑ i : n, (if lam i = 0 then 0 else dotProduct (b i).ofLp f / lam i) • (b i).ofLp, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum]
  calc ∑ i : n, K.mulVec ((if lam i = 0 then 0 else dotProduct (b i).ofLp f / lam i) • (b i).ofLp)
      = ∑ i : n, (if lam i = 0 then 0 else dotProduct (b i).ofLp f / lam i) •
          (lam i • (b i).ofLp) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, hK.mulVec_eigenvectorBasis]
    _ = ∑ i : n, dotProduct (b i).ofLp f • (b i).ofLp := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : lam i = 0
        · simp only [hi, ↓reduceIte, zero_smul]
          have hKb : K.mulVec (b i).ofLp = 0 := by
            rw [hK.mulVec_eigenvectorBasis]
            change lam i • (b i).ofLp = 0
            rw [hi, zero_smul]
          have hzero := hker_orth (b i).ofLp hKb
          rw [dotProduct_comm] at hzero
          rw [hzero, zero_smul]
        · simp only [hi, ↓reduceIte, smul_smul, div_mul_cancel₀ _ hi]
    _ = f := hf_repr.symm

/-- Equivalence between compliance-constrained static equilibrium (`∃ u, K u = f ∧ f ⬝ᵥ u ≤ cBar`)
and PSDness of `complianceBlock cBar f K` (`[Achtziger2008, Proposition 2.3]`, static part). -/
theorem exists_disp_compliance_iff_complianceBlock_posSemidef [Fintype n]
    {cBar : ℝ} {f : n → ℝ} {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    (∃ u : n → ℝ, K.mulVec u = f ∧ dotProduct f u ≤ cBar) ↔
      (complianceBlock cBar f K).PosSemidef := by
  refine ⟨fun ⟨u, hu, hcu⟩ ↦ ?_, fun hblock ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (complianceBlock_isHermitian cBar f hK.isHermitian) fun z ↦ ?_
    rw [star_trivial, ← Sum.elim_comp_inl_inr z]
    have hcomp : z ∘ Sum.inl = fun _ : Fin 1 ↦ z (Sum.inl 0) := by
      ext i; fin_cases i; rfl
    rw [hcomp, dotProduct_complianceBlock_sumElim]
    let t := z (Sum.inl 0)
    let x := z ∘ Sum.inr
    have hKu_sym : dotProduct f x = dotProduct u (K.mulVec x) := by
      rw [← hu, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.isHermitian_iff_isSymm.mp hK.isHermitian, dotProduct_comm]
    have hcomp_sq : cBar * t ^ 2 - 2 * t * dotProduct f x + dotProduct x (K.mulVec x) =
        (cBar - dotProduct f u) * t ^ 2 +
          dotProduct (x - t • u) (K.mulVec (x - t • u)) := by
      have huK : dotProduct f u = dotProduct u (K.mulVec u) := by
        rw [← hu, dotProduct_comm]
      have hxuK : dotProduct x (K.mulVec u) = dotProduct u (K.mulVec x) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.isHermitian_iff_isSymm.mp hK.isHermitian, dotProduct_comm]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hKu_sym, huK, hxuK]
      ring
    rw [hcomp_sq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hcu) (sq_nonneg t))
      (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (x - t • u))
  · obtain ⟨u, hu⟩ := mem_range_of_complianceBlock_posSemidef hK.isHermitian hblock
    rw [Matrix.mulVecLin_apply] at hu
    refine ⟨u, hu, ?_⟩
    have hq := hblock.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Fin 1 ↦ 1) u)
    rw [star_trivial, dotProduct_complianceBlock_sumElim, hu, dotProduct_comm u f] at hq
    linarith

/-- Positive finite compliance: if `f ∈ LinearMap.range K.mulVecLin`
and `K.PosSemidef`, then there exists `γ > 0` with `(complianceBlock γ f K).PosSemidef`. -/
theorem exists_pos_compliance_of_mem_range [Fintype n]
    {f : n → ℝ} {K : Matrix n n ℝ} (hK : K.PosSemidef) (hf : f ∈ LinearMap.range K.mulVecLin) :
    ∃ γ : ℝ, 0 < γ ∧ (complianceBlock γ f K).PosSemidef := by
  obtain ⟨u, hu⟩ := hf
  rw [Matrix.mulVecLin_apply] at hu
  have hfu : 0 ≤ dotProduct f u := by
    rw [← hu, dotProduct_comm]
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg u
  refine ⟨dotProduct f u + 1, by linarith, ?_⟩
  exact (exists_disp_compliance_iff_complianceBlock_posSemidef hK).mp ⟨u, hu, by linarith⟩

/-- Equivalence between the Rayleigh-quotient eigenvalue lower bound `\label{eq:opt_orig_fv}` and
matrix inequality `K - lam • M ⪰ 0` (`[Achtziger2008, Proposition 2.3]`, eigenvalue part). -/
theorem forall_rayleigh_ge_iff_posSemidef_sub [Fintype n]
    {K M : Matrix n n ℝ} (hK : K.PosSemidef) (hM : M.PosSemidef) {lam : ℝ} :
    (∀ v : n → ℝ, v ∉ LinearMap.ker M.mulVecLin →
        lam ≤ dotProduct v (K.mulVec v) / dotProduct v (M.mulVec v)) ↔
      (K - lam • M).PosSemidef := by
  refine ⟨fun hR ↦ ?_, fun hsub v hv ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hK.isHermitian.sub (hM.isHermitian.smul (IsSelfAdjoint.all lam))) fun v ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    by_cases hv : v ∈ LinearMap.ker M.mulVecLin
    · rw [(hM.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hv, mul_zero, sub_zero]
      simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg v
    · have hMv_pos : 0 < dotProduct v (M.mulVec v) :=
        lt_of_le_of_ne (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v)
          (Ne.symm (mt (hM.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hv))
      have hdiv := hR v hv
      rw [le_div_iff₀ hMv_pos] at hdiv
      linarith
  · have hMv_pos : 0 < dotProduct v (M.mulVec v) :=
      lt_of_le_of_ne (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v)
        (Ne.symm (mt (hM.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hv))
    have hq := hsub.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hq
    exact (le_div_iff₀ hMv_pos).mpr (by linarith)

/-- `sInf` Rayleigh-quotient form of `forall_rayleigh_ge_iff_posSemidef_sub` whenever `M ≠ 0`. -/
theorem sInf_rayleigh_ge_iff_posSemidef_sub [Fintype n]
    {K M : Matrix n n ℝ} (hK : K.PosSemidef) (hM : M.PosSemidef)
    (hM_ne : ∃ v : n → ℝ, v ∉ LinearMap.ker M.mulVecLin) {lam : ℝ} :
    lam ≤ sInf ((fun v ↦ dotProduct v (K.mulVec v) / dotProduct v (M.mulVec v)) ''
        {v : n → ℝ | v ∉ LinearMap.ker M.mulVecLin}) ↔
      (K - lam • M).PosSemidef := by
  rw [← forall_rayleigh_ge_iff_posSemidef_sub hK hM]
  obtain ⟨v₀, hv₀⟩ := hM_ne
  refine ⟨fun hle v hv ↦ hle.trans (csInf_le ⟨0, ?_⟩ ⟨v, hv, rfl⟩), fun hall ↦ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hMw : 0 ≤ dotProduct w (M.mulVec w) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg w
    have hKw : 0 ≤ dotProduct w (K.mulVec w) := by
      simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg w
    exact div_nonneg hKw hMw
  · refine le_csInf ⟨_, ⟨v₀, hv₀, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hall v hv

/-- Dynamic admissibility: if `K - lam • M ⪰ 0` with
`lam > 0` and `M ⪰ 0`, then `LinearMap.range M.mulVecLin ≤ LinearMap.range K.mulVecLin`. -/
theorem range_le_of_posSemidef_sub [Fintype n]
    {K M : Matrix n n ℝ} (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hsub : (K - lam • M).PosSemidef) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range K.mulVecLin := by
  have hK : K.PosSemidef := by
    have hEq : K = (K - lam • M) + lam • M := by abel
    rw [hEq]
    exact hsub.add (hM.smul hlam.le)
  exact (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hK hM).mpr ⟨lam, hlam, hsub⟩

end AssemblyAndBlocks

/-! ### Frame Topology Optimization Problem Structure -/

/-- A multi-loadcase structural frame weight optimization problem,
combining element lengths and densities, static load cases with compliance bounds, and
free-vibration load cases with polynomial stiffness and affine mass assemblies. -/
@[ext] structure FrameProblem (Elem Ls Lfv : Type*) (DofS : Ls → Type*) (DofV : Lfv → Type*) where
  /-- Element lengths `\ell_e > 0`. -/
  len : Elem → ℝ
  lenPos : ∀ e, 0 < len e
  /-- Material densities `\rho_e > 0`. -/
  density : Elem → ℝ
  densityPos : ∀ e, 0 < density e
  /-- Static compliance upper bounds `\overline{c}_j > 0`. -/
  cBar : Ls → ℝ
  cBarPos : ∀ j, 0 < cBar j
  /-- Static load vectors `f_j`. -/
  force : ∀ j : Ls, DofS j → ℝ
  /-- Degree-1 static element stiffness matrices `K^{(1)}_{j,e} ⪰ 0`. -/
  staticK1 : ∀ j : Ls, Elem → Matrix (DofS j) (DofS j) ℝ
  staticK1PSD : ∀ j e, (staticK1 j e).PosSemidef
  /-- Degree-2 static element stiffness matrices `K^{(2)}_{j,e} ⪰ 0`. -/
  staticK2 : ∀ j : Ls, Elem → Matrix (DofS j) (DofS j) ℝ
  staticK2PSD : ∀ j e, (staticK2 j e).PosSemidef
  /-- Degree-3 static element stiffness matrices `K^{(3)}_{j,e} ⪰ 0`. -/
  staticK3 : ∀ j : Ls, Elem → Matrix (DofS j) (DofS j) ℝ
  staticK3PSD : ∀ j e, (staticK3 j e).PosSemidef
  /-- Free-vibration fundamental eigenvalue lower bounds `\underline{\lambda}_j > 0`. -/
  lambdaBar : Lfv → ℝ
  lambdaBarPos : ∀ j, 0 < lambdaBar j
  /-- Degree-1 free-vibration element stiffness matrices `K^{(1)}_{j,e} ⪰ 0`. -/
  vibK1 : ∀ j : Lfv, Elem → Matrix (DofV j) (DofV j) ℝ
  vibK1PSD : ∀ j e, (vibK1 j e).PosSemidef
  /-- Degree-2 free-vibration element stiffness matrices `K^{(2)}_{j,e} ⪰ 0`. -/
  vibK2 : ∀ j : Lfv, Elem → Matrix (DofV j) (DofV j) ℝ
  vibK2PSD : ∀ j e, (vibK2 j e).PosSemidef
  /-- Degree-3 free-vibration element stiffness matrices `K^{(3)}_{j,e} ⪰ 0`. -/
  vibK3 : ∀ j : Lfv, Elem → Matrix (DofV j) (DofV j) ℝ
  vibK3PSD : ∀ j e, (vibK3 j e).PosSemidef
  /-- Nonstructural mass matrices `M^{(0)}_j ⪰ 0`. -/
  mass0 : ∀ j : Lfv, Matrix (DofV j) (DofV j) ℝ
  mass0PSD : ∀ j, (mass0 j).PosSemidef
  /-- Linear structural element mass matrices `M^{(1)}_{j,e} ⪰ 0`. -/
  mass1 : ∀ j : Lfv, Elem → Matrix (DofV j) (DofV j) ℝ
  mass1PSD : ∀ j e, (mass1 j e).PosSemidef

namespace FrameProblem

section Core

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] (P : FrameProblem Elem Ls Lfv DofS DofV)

/-- Total structural weight `∑ e, \rho_e \ell_e a_e`. -/
@[expose] def weight (a : Elem → ℝ) : ℝ := ∑ e : Elem, P.density e * P.len e * a e

/-- Definitional formula for `FrameProblem.weight`. -/
theorem weight_def (a : Elem → ℝ) : P.weight a = ∑ e : Elem, P.density e * P.len e * a e := rfl

@[simp] theorem weight_smul (δ : ℝ) (a : Elem → ℝ) :
    P.weight (fun e ↦ δ * a e) = δ * P.weight a := by
  simp only [weight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

theorem weight_nonneg {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) : 0 ≤ P.weight a :=
  Finset.sum_nonneg fun e _ ↦
    mul_nonneg (mul_nonneg (P.densityPos e).le (P.lenPos e).le) (ha e)

/-- Assembled stiffness matrix `K_j(a)` for static load case `j`. -/
@[expose] def staticK (j : Ls) (a : Elem → ℝ) : Matrix (DofS j) (DofS j) ℝ :=
  polyStiffness (P.staticK1 j) (P.staticK2 j) (P.staticK3 j) a

/-- Definitional formula for `FrameProblem.staticK`. -/
theorem staticK_def (j : Ls) (a : Elem → ℝ) :
    P.staticK j a = polyStiffness (P.staticK1 j) (P.staticK2 j) (P.staticK3 j) a := rfl

/-- Assembled stiffness matrix `K_j(a)` for free-vibration load case `j`. -/
@[expose] def vibK (j : Lfv) (a : Elem → ℝ) : Matrix (DofV j) (DofV j) ℝ :=
  polyStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a

/-- Definitional formula for `FrameProblem.vibK`. -/
theorem vibK_def (j : Lfv) (a : Elem → ℝ) :
    P.vibK j a = polyStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a := rfl

/-- Assembled mass matrix `M_j(a)` for free-vibration load case `j`. -/
@[expose] def vibM (j : Lfv) (a : Elem → ℝ) : Matrix (DofV j) (DofV j) ℝ :=
  affineMass (P.mass0 j) (P.mass1 j) a

/-- Definitional formula for `FrameProblem.vibM`. -/
theorem vibM_def (j : Lfv) (a : Elem → ℝ) :
    P.vibM j a = affineMass (P.mass0 j) (P.mass1 j) a := rfl

/-- Static compliance block matrix for static load case `j`. -/
@[expose] def staticBlock (j : Ls) (a : Elem → ℝ) : Matrix (Fin 1 ⊕ DofS j) (Fin 1 ⊕ DofS j) ℝ :=
  complianceBlock (P.cBar j) (P.force j) (P.staticK j a)

/-- Definitional formula for `FrameProblem.staticBlock`. -/
theorem staticBlock_def (j : Ls) (a : Elem → ℝ) :
    P.staticBlock j a = complianceBlock (P.cBar j) (P.force j) (P.staticK j a) := rfl

theorem posSemidef_staticK (j : Ls) {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.staticK j a).PosSemidef :=
  posSemidef_polyStiffness (P.staticK1PSD j) (P.staticK2PSD j) (P.staticK3PSD j) ha

theorem posSemidef_vibK (j : Lfv) {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.vibK j a).PosSemidef :=
  posSemidef_polyStiffness (P.vibK1PSD j) (P.vibK2PSD j) (P.vibK3PSD j) ha

theorem posSemidef_vibM (j : Lfv) {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.vibM j a).PosSemidef :=
  posSemidef_affineMass (P.mass0PSD j) (P.mass1PSD j) ha

/-- Feasibility for the original structural optimization problem. -/
@[expose] def IsOrigFeasible [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] (a : Elem → ℝ) :
    Prop :=
  (∀ e, 0 ≤ a e) ∧
    (∀ j : Lfv, ∀ v : DofV j → ℝ, v ∉ LinearMap.ker (P.vibM j a).mulVecLin →
      P.lambdaBar j ≤ dotProduct v ((P.vibK j a).mulVec v) /
        dotProduct v ((P.vibM j a).mulVec v)) ∧
    (∀ j : Ls, ∃ u : DofS j → ℝ,
      (P.staticK j a).mulVec u = P.force j ∧ dotProduct (P.force j) u ≤ P.cBar j)

/-- Explicit definitional formula for `FrameProblem.IsOrigFeasible`. -/
theorem isOrigFeasible_def [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] (a : Elem → ℝ) :
    P.IsOrigFeasible a =
      ((∀ e, 0 ≤ a e) ∧
        (∀ j : Lfv, ∀ v : DofV j → ℝ, v ∉ LinearMap.ker (P.vibM j a).mulVecLin →
          P.lambdaBar j ≤ dotProduct v ((P.vibK j a).mulVec v) /
            dotProduct v ((P.vibM j a).mulVec v)) ∧
        (∀ j : Ls, ∃ u : DofS j → ℝ,
          (P.staticK j a).mulVec u = P.force j ∧ dotProduct (P.force j) u ≤ P.cBar j)) := rfl

/-- Feasibility for the nonlinear semidefinite reformulation. -/
@[expose] def IsSdpFeasible (a : Elem → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧
    (∀ j : Lfv, (P.vibK j a - P.lambdaBar j • P.vibM j a).PosSemidef) ∧
    (∀ j : Ls, (P.staticBlock j a).PosSemidef)

/-- Explicit definitional formula for `FrameProblem.IsSdpFeasible`. -/
theorem isSdpFeasible_def (a : Elem → ℝ) :
    P.IsSdpFeasible a =
      ((∀ e, 0 ≤ a e) ∧
        (∀ j : Lfv, (P.vibK j a - P.lambdaBar j • P.vibM j a).PosSemidef) ∧
        (∀ j : Ls, (P.staticBlock j a).PosSemidef)) := rfl

/-- Equivalence of original compliance/Rayleigh formulation `\label{eq:opt_orig}` and nonlinear
SDP formulation `\label{eq:opt}` (`[Achtziger2008, Proposition 2.3]`). -/
theorem origFeasible_iff_sdpFeasible [∀ j, Fintype (DofS j)]
    [∀ j, Fintype (DofV j)] (a : Elem → ℝ) :
    P.IsOrigFeasible a ↔ P.IsSdpFeasible a := by
  rw [isOrigFeasible_def, isSdpFeasible_def]
  refine ⟨fun ⟨ha, hfv, hst⟩ ↦ ⟨ha, fun j ↦ ?_, fun j ↦ ?_⟩,
      fun ⟨ha, hfv, hst⟩ ↦ ⟨ha, fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · exact (forall_rayleigh_ge_iff_posSemidef_sub (P.posSemidef_vibK j ha)
      (P.posSemidef_vibM j ha)).mp (hfv j)
  · exact (exists_disp_compliance_iff_complianceBlock_posSemidef
      (P.posSemidef_staticK j ha)).mp (hst j)
  · exact (forall_rayleigh_ge_iff_posSemidef_sub (P.posSemidef_vibK j ha)
      (P.posSemidef_vibM j ha)).mpr (hfv j)
  · exact (exists_disp_compliance_iff_complianceBlock_posSemidef
      (P.posSemidef_staticK j ha)).mpr (hst j)

/-- Optimal objective value of `\label{eq:opt_orig}`. -/
@[expose] noncomputable def origOptVal [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] : ℝ :=
  sInf {w : ℝ | ∃ a : Elem → ℝ, P.IsOrigFeasible a ∧ w = P.weight a}

/-- Explicit definitional formula for `FrameProblem.origOptVal`. -/
theorem origOptVal_def [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] :
    P.origOptVal = sInf {w : ℝ | ∃ a : Elem → ℝ, P.IsOrigFeasible a ∧ w = P.weight a} := rfl

/-- Optimal objective value of `\label{eq:opt}`. -/
@[expose] noncomputable def sdpOptVal : ℝ :=
  sInf {w : ℝ | ∃ a : Elem → ℝ, P.IsSdpFeasible a ∧ w = P.weight a}

/-- Explicit definitional formula for `FrameProblem.sdpOptVal`. -/
theorem sdpOptVal_def :
    P.sdpOptVal = sInf {w : ℝ | ∃ a : Elem → ℝ, P.IsSdpFeasible a ∧ w = P.weight a} := rfl

/-- Exact optimal-value equality between `\label{eq:opt_orig}` and `\label{eq:opt}`. -/
theorem origOptVal_eq_sdpOptVal [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] :
    P.origOptVal = P.sdpOptVal := by
  rw [origOptVal_def, sdpOptVal_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, P.origFeasible_iff_sdpFeasible]

/-- Static admissibility for `FrameProblem`. -/
theorem force_mem_range_of_static [∀ j, Fintype (DofS j)]
    {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) {j : Ls} (hst : (P.staticBlock j a).PosSemidef) :
    P.force j ∈ LinearMap.range (P.staticK j a).mulVecLin :=
  mem_range_of_complianceBlock_posSemidef (P.posSemidef_staticK j ha).isHermitian hst

/-- Mass admissibility for `FrameProblem`. -/
theorem range_mass_le_stiffness_of_fv [∀ j, Fintype (DofV j)]
    {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) {j : Lfv}
    (hfv : (P.vibK j a - P.lambdaBar j • P.vibM j a).PosSemidef) :
    LinearMap.range (P.vibM j a).mulVecLin ≤ LinearMap.range (P.vibK j a).mulVecLin :=
  range_le_of_posSemidef_sub (P.posSemidef_vibM j ha) (P.lambdaBarPos j) hfv

/-- Positive finite fundamental eigenvalue: if
`Im(M_j(a)) ⊆ Im(K_j(a))` for `a ≥ 0`, then `∃ \hat{\lambda} > 0` such that
`K_j(a) - \hat{\lambda} M_j(a) ⪰ 0`. -/
theorem exists_pos_eigenvalue_of_range_le [∀ j, Fintype (DofV j)]
    {a : Elem → ℝ} (ha : ∀ e, 0 ≤ a e) {j : Lfv}
    (hrange : LinearMap.range (P.vibM j a).mulVecLin ≤ LinearMap.range (P.vibK j a).mulVecLin) :
    ∃ lamHat : ℝ, 0 < lamHat ∧ (P.vibK j a - lamHat • P.vibM j a).PosSemidef :=
  (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef
    (P.posSemidef_vibK j ha) (P.posSemidef_vibM j ha)).mp hrange

end Core

end FrameProblem

/-! ### Non-Vacuity Witness: 2-Element, 2-DOF Bending–Membrane Frame -/

section SampleFrame

/-- A concrete non-degenerate 2-element, 2-DOF frame instance with both linear membrane stiffness,
quadratic/cubic bending stiffness, nonstructural mass, and static compliance load, witnessing joint
satisfiability of `FrameProblem`, `IsOrigFeasible`, and `IsSdpFeasible`. -/
noncomputable def sampleTwoElemFrame :
    FrameProblem (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  len := ![1, 1]
  lenPos e := by fin_cases e <;> norm_num
  density := ![1, 1]
  densityPos e := by fin_cases e <;> norm_num
  cBar := ![2]
  cBarPos _ := by norm_num
  force _ := ![1, 0]
  staticK1 _ e := if e = 0 then Matrix.diagonal ![1, 0] else 0
  staticK1PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  staticK2 _ e := if e = 1 then Matrix.diagonal ![0, 1] else 0
  staticK2PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  staticK3 _ _ := 0
  staticK3PSD _ _ := Matrix.PosSemidef.zero
  lambdaBar := ![1 / 2]
  lambdaBarPos _ := by norm_num
  vibK1 _ e := if e = 0 then Matrix.diagonal ![1, 0] else 0
  vibK1PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  vibK2 _ e := if e = 1 then Matrix.diagonal ![0, 1] else 0
  vibK2PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  vibK3 _ _ := 0
  vibK3PSD _ _ := Matrix.PosSemidef.zero
  mass0 _ := Matrix.diagonal ![1, 0]
  mass0PSD _ := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  mass1 _ e := if e = 0 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1]
  mass1PSD _ e := by
    split_ifs <;> exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Joint feasibility witness showing `sampleTwoElemFrame.IsSdpFeasible ![2, 1]` and hence
`sampleTwoElemFrame.IsOrigFeasible ![2, 1]` with weight `3`. -/
theorem sampleTwoElemFrame_feasible :
    sampleTwoElemFrame.IsOrigFeasible ![2, 1] ∧
      sampleTwoElemFrame.IsSdpFeasible ![2, 1] ∧
      sampleTwoElemFrame.weight ![2, 1] = 3 := by
  have hsdp : sampleTwoElemFrame.IsSdpFeasible ![2, 1] := by
    rw [FrameProblem.isSdpFeasible_def]
    refine ⟨fun e ↦ by fin_cases e <;> norm_num, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.eq_zero j]
      have hmat : sampleTwoElemFrame.vibK 0 ![2, 1] -
          sampleTwoElemFrame.lambdaBar 0 • sampleTwoElemFrame.vibM 0 ![2, 1] =
          Matrix.diagonal ![1 / 2, 1 / 2] := by
        ext i k
        fin_cases i <;> fin_cases k <;>
          simp [sampleTwoElemFrame, FrameProblem.vibK_def, FrameProblem.vibM_def,
            polyStiffness_def, affineMass_def] <;> norm_num
      rw [hmat]
      exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · rw [Fin.eq_zero j]
      have hK : sampleTwoElemFrame.staticK 0 ![2, 1] = Matrix.diagonal ![2, 1] := by
        ext i k
        fin_cases i <;> fin_cases k <;>
          simp [sampleTwoElemFrame, FrameProblem.staticK_def, polyStiffness_def]
      refine (exists_disp_compliance_iff_complianceBlock_posSemidef
        (sampleTwoElemFrame.posSemidef_staticK 0 (fun e ↦ by fin_cases e <;> norm_num))).mp ?_
      refine ⟨![1 / 2, 0], ?_, ?_⟩
      · rw [hK]
        ext i
        fin_cases i <;> simp [sampleTwoElemFrame, Matrix.mulVec, dotProduct]
      · simp [sampleTwoElemFrame, dotProduct]; norm_num
  have horig := (sampleTwoElemFrame.origFeasible_iff_sdpFeasible ![2, 1]).mpr hsdp
  have hw : sampleTwoElemFrame.weight ![2, 1] = 3 := by
    simp [sampleTwoElemFrame, FrameProblem.weight_def]
    norm_num
  exact ⟨horig, hsdp, hw⟩

end SampleFrame

end Papers.arxiv_2405_08894
