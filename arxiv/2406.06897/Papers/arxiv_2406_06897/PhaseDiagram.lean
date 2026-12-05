module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrus Giraldo, Deok-Sun Lee, "Bifurcations
   and multistability in empirical mutualistic networks", arXiv:2406.06897 (v1),
   https://arxiv.org/abs/2406.06897v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06897.Model

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Singular Bifurcations and Phase Diagram Organization

Formalization of the singular bifurcation theory and global phase-diagram structure for the
bipartite competitive–mutualistic Lotka–Volterra network model of Giraldo and Lee
(`arXiv:2406.06897v1`, Section III item 2, Section IV.C, and Section V) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fredholm solvability and degenerate transcritical bifurcation**: symmetric Fredholm
   orthogonality criterion `exists_face_solution_iff_orthogonal_ker_of_isSymm`, the one-parameter
   line of nonhyperbolic equilibria `degenerate_transcritical_line`, and endpoint matching /
   segment feasibility `degenerate_transcritical_line_connects_faces`.
2. **Transcritical bifurcation at infinity**: nonexistence of face solutions at a kernel
   non-orthogonality singularity and norm divergence `‖faceEquilibrium (Bfn m) J‖ → +∞` along
   the invertible locus (`transcritical_at_infinity_blowup` and its `bipartiteInteractionMatrix`
   specialization).
3. **Organizing center `(c, m) = (1, 0)`**: exact reduced dynamics on the plant and animal
   simplex product (`lvNetField_one_zero_inl`, `lvNetField_one_zero_inr`), the `(np + na - 2)`-
   dimensional invariant hyperplane of equilibria
   (`isLotkaVolterraEquilibrium_one_zero_hyperplane`,
   `finrank_ker_bipartiteInteractionMatrix_one_zero`), and universal nonhyperbolicity on that
   hyperplane whenever `2 ≤ np ∨ 2 ≤ na` (`nonhyperbolic_one_zero_hyperplane`).
4. **Phase boundary `B` (`¬ (-B).PosDef`, `c → 1⁻`)**: explicit `(1 - c)`-proportional
   instability thresholds from zero-sum dual-group test vectors
   (`not_posDef_neg_bipartiteInteractionMatrix_of_zeroSum_pair`), failure of negative definiteness
   above `m = 2 * (1 - c)` and Hurwitz/Lyapunov instability of every interior equilibrium above
   `2 * (1 - c)` for any non-rank-one mutualism matrix
   (`not_posDef_neg_bipartiteInteractionMatrix_of_non_rankOne`), and collapse of the threshold to
   `0` as `c → 1⁻` (`tendsto_phaseBoundary_threshold_nhdsLT_one`).
5. **Pure-mutualism edge `c = 0`**: strict survival abundance floor `1 ≤ x_i` at every equilibrium
   for `m ≥ 0` (`one_le_of_lvNetField_zero_c_eq_zero`), and explicit finite-time blowup upper
   bound excluding global forward solutions whenever `m > 1` and a mutualistic link is present
   (`not_exists_globalForwardODESol_zero_c_gt_one`).

## Main declarations

* `exists_face_solution_iff_orthogonal_ker_of_isSymm`, `degenerate_transcritical_line`,
  `degenerate_transcritical_line_connects_faces`.
* `transcritical_at_infinity_blowup`,
  `bipartiteInteractionMatrix_transcritical_at_infinity_blowup`.
* `lvNetField_one_zero_inl`, `lvNetField_one_zero_inr`,
  `isLotkaVolterraEquilibrium_one_zero_hyperplane`,
  `isLotkaVolterraEquilibrium_one_zero_of_sum_eq_one`,
  `finrank_ker_bipartiteInteractionMatrix_one_zero`, `nonhyperbolic_one_zero_hyperplane`.
* `not_posDef_neg_bipartiteInteractionMatrix_of_zeroSum_pair`,
  `not_posDef_neg_bipartiteInteractionMatrix_of_non_rankOne`,
  `tendsto_phaseBoundary_threshold_nhdsLT_one`.
* `one_le_of_lvNetField_zero_c_eq_zero`,
  `one_le_of_one_add_bipartiteInteractionMatrix_zero_c_eq_zero`,
  `one_le_faceEquilibrium_empty_zero_c`,
  `not_exists_globalForwardODESol_zero_c_gt_one`.

## Source correspondence

- Source: `arXiv:2406.06897v1` (`GL_LVNetworks.tex`), Section III item 2, Section IV.C, and
  Section V:
  - Section III item 2, `\label{sec:degTrans}`:
    `exists_face_solution_iff_orthogonal_ker_of_isSymm`, `degenerate_transcritical_line`,
    `degenerate_transcritical_line_connects_faces`.
  - Section III item 2, Section V boundary `U`:
    `transcritical_at_infinity_blowup`,
    `bipartiteInteractionMatrix_transcritical_at_infinity_blowup`.
  - Section V organizing center `(c, m) = (1, 0)`:
    `lvNetField_one_zero_inl`, `lvNetField_one_zero_inr`,
    `isLotkaVolterraEquilibrium_one_zero_hyperplane`,
    `isLotkaVolterraEquilibrium_one_zero_of_sum_eq_one`,
    `finrank_ker_bipartiteInteractionMatrix_one_zero`, `nonhyperbolic_one_zero_hyperplane`.
  - Section V phase boundary `B`:
    `not_posDef_neg_bipartiteInteractionMatrix_of_zeroSum_pair`,
    `not_posDef_neg_bipartiteInteractionMatrix_of_non_rankOne`,
    `tendsto_phaseBoundary_threshold_nhdsLT_one`.
  - Section V edge `c = 0` (`\label{sec:BifurcationDiagram}`, line 385):
    `one_le_of_lvNetField_zero_c_eq_zero`,
    `one_le_of_one_add_bipartiteInteractionMatrix_zero_c_eq_zero`,
    `one_le_faceEquilibrium_empty_zero_c`,
    `not_exists_globalForwardODESol_zero_c_gt_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix PaperLib Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2406_06897

/-! ### Private Helpers -/

private lemma submatrix_mulVec_eq_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (i : {k : ι // k ∉ J}) :
    ((B.submatrix (Subtype.val : {k : ι // k ∉ J} → ι) Subtype.val) *ᵥ
      (fun j : {k : ι // k ∉ J} ↦ x j.1)) i = (B *ᵥ x) i.1 := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [Matrix.submatrix_apply]
  have h0 : ∑ j ∈ J, B i.1 j * x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hxJ j hj, mul_zero]
  rw [← Finset.sum_sdiff (Finset.subset_univ J), h0, add_zero]
  symm
  exact Finset.sum_subtype (Finset.univ \ J) (by simp) (fun j ↦ B i.1 j * x j)

private lemma aeval_zero_charpoly_eq_zero_of_exists_mulVec_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} {v : ι → ℝ} (hv : v ≠ 0) (hmv : M *ᵥ v = 0) :
    Polynomial.aeval (0 : ℂ) M.charpoly = 0 := by
  have hneg_det : (-M).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨v, hv, by rw [Matrix.neg_mulVec, hmv, neg_zero]⟩
  have haeval : Polynomial.aeval (0 : ℂ) M.charpoly =
      (M.map (algebraMap ℝ ℂ)).charpoly.eval 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly]
  have hzero : Matrix.scalar ι (0 : ℂ) - M.map (algebraMap ℝ ℂ) =
      (-M).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [Matrix.scalar_apply]
  rw [hzero, show (-M).map (algebraMap ℝ ℂ) = (algebraMap ℝ ℂ).mapMatrix (-M) from rfl,
    ← RingHom.map_det, hneg_det, map_zero]

/-! ### 1. Fredholm Solvability and Degenerate Transcritical Bifurcation -/

section DegenerateTranscritical

/-- **Symmetric Fredholm solvability criterion on a coordinate face**: when `survivingMatrix B J`
is symmetric, a face root vanishing on `J` and solving `1 + (B *ᵥ x₀) i = 0` on `Jᶜ` exists if
and only if every kernel vector of `survivingMatrix B J` is orthogonal to the constant `1`
vector. -/
theorem exists_face_solution_iff_orthogonal_ker_of_isSymm {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hSymm : (survivingMatrix B J).IsSymm) :
    (∃ x₀ : Fin np ⊕ Fin na → ℝ,
      (∀ i ∈ J, x₀ i = 0) ∧ (∀ i ∉ J, 1 + (B *ᵥ x₀) i = 0)) ↔
      ∀ v : {i : Fin np ⊕ Fin na // i ∉ J} → ℝ,
        survivingMatrix B J *ᵥ v = 0 → v ⬝ᵥ (fun _ ↦ 1) = 0 := by
  classical
  let S := {i : Fin np ⊕ Fin na // i ∉ J}
  let BS : Matrix S S ℝ := survivingMatrix B J
  constructor
  · rintro ⟨x₀, hx₀J, hx₀S⟩ v hv
    let xS : S → ℝ := fun i ↦ x₀ i.1
    have hBSx : BS *ᵥ xS = -(fun _ ↦ 1) := by
      ext i
      have hi := hx₀S i.1 i.2
      have hsub : (BS *ᵥ xS) i = (B *ᵥ x₀) i.1 := by
        simpa only [BS, survivingMatrix_def, xS] using submatrix_mulVec_eq_of_eq_zero B J hx₀J i
      rw [hsub]
      simp only [Pi.neg_apply]
      linarith
    have hdot : v ⬝ᵥ (BS *ᵥ xS) = (BS *ᵥ v) ⬝ᵥ xS := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq]
    rw [hv, zero_dotProduct, hBSx, dotProduct_neg] at hdot
    linarith
  · intro horth
    let e : (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S := (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm
    let T : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S :=
      e.toLinearMap.comp (BS.mulVecLin.comp e.symm.toLinearMap)
    have hT_apply (u : EuclideanSpace ℝ S) : ⇑(T u) = BS *ᵥ ⇑u := rfl
    have hinner_eq (u w : EuclideanSpace ℝ S) : ⟪u, w⟫ = (⇑w) ⬝ᵥ (⇑u) := by
      simp [PiLp.inner_apply, dotProduct]
    have hT_symm (u w : EuclideanSpace ℝ S) : ⟪T u, w⟫ = ⟪u, T w⟫ := by
      calc ⟪T u, w⟫ = (⇑w) ⬝ᵥ (BS *ᵥ ⇑u) := by rw [hinner_eq, hT_apply]
        _ = (BSᵀ *ᵥ ⇑w) ⬝ᵥ ⇑u := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (BS *ᵥ ⇑w) ⬝ᵥ ⇑u := by rw [hSymm.eq]
        _ = ⟪u, T w⟫ := by rw [hinner_eq, hT_apply]
    let onesE : EuclideanSpace ℝ S := e (fun _ ↦ 1)
    have hones_mem_orth : onesE ∈ (LinearMap.range T)ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hTv_zero : T v = 0 := by
        have hzero : ∀ u : EuclideanSpace ℝ S, ⟪u, T v⟫ = 0 := fun u ↦ by
          rw [← hT_symm]
          exact (Submodule.mem_orthogonal _ _).mp hv (T u) ⟨u, rfl⟩
        exact inner_self_eq_zero.mp (hzero (T v))
      have hker_v : BS *ᵥ (⇑v) = 0 := by
        simpa only [hT_apply, WithLp.ofLp_zero] using
          congrArg (fun z : EuclideanSpace ℝ S ↦ (⇑z : S → ℝ)) hTv_zero
      rw [hinner_eq, show (⇑onesE : S → ℝ) = fun _ ↦ 1 from rfl, dotProduct_comm]
      exact horth (⇑v) hker_v
    rw [Submodule.orthogonal_orthogonal] at hones_mem_orth
    obtain ⟨y, hy⟩ := hones_mem_orth
    have hBy : BS *ᵥ (⇑y) = fun _ ↦ 1 :=
      congrArg (fun z : EuclideanSpace ℝ S ↦ (⇑z : S → ℝ)) hy
    let xS : S → ℝ := -(⇑y)
    have hBSx : BS *ᵥ xS = -(fun _ ↦ 1) := by
      dsimp only [xS]
      rw [Matrix.mulVec_neg, hBy]
    let x₀ : Fin np ⊕ Fin na → ℝ := fun i ↦ if hi : i ∈ J then 0 else xS ⟨i, hi⟩
    have hx₀J : ∀ i ∈ J, x₀ i = 0 := fun i hi ↦ by simp [x₀, hi]
    refine ⟨x₀, hx₀J, fun i hi ↦ ?_⟩
    have hsub_eq : (fun j : S ↦ x₀ j.1) = xS := by
      ext j; simp [x₀, j.2]
    have hmul : (B *ᵥ x₀) i = (BS *ᵥ xS) ⟨i, hi⟩ := by
      rw [← hsub_eq]
      simpa only [BS, survivingMatrix_def] using
        (submatrix_mulVec_eq_of_eq_zero B J hx₀J ⟨i, hi⟩).symm
    rw [hmul, hBSx, Pi.neg_apply, add_neg_cancel]

/-- **Degenerate transcritical equilibrium line**: when `survivingMatrix B J` is singular and
symmetric and every kernel vector is orthogonal to `1`, there exist `x₀` and a nonzero kernel
vector `v` supported off `J` generating an injective affine line `t ↦ x₀ + t • v` of
nonhyperbolic Lotka–Volterra equilibria (each having `v` in the Jacobian kernel and `0` as a root
of its characteristic polynomial). -/
theorem degenerate_transcritical_line {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hsing : ¬ IsUnit (survivingMatrix B J))
    (hSymm : (survivingMatrix B J).IsSymm)
    (horth : ∀ v : {i : Fin np ⊕ Fin na // i ∉ J} → ℝ,
      survivingMatrix B J *ᵥ v = 0 → v ⬝ᵥ (fun _ ↦ 1) = 0) :
    ∃ x₀ v : Fin np ⊕ Fin na → ℝ,
      v ≠ 0 ∧
      (∀ i ∈ J, v i = 0) ∧
      (∀ i ∉ J, (B *ᵥ v) i = 0) ∧
      (∀ i ∈ J, x₀ i = 0) ∧
      (∀ i ∉ J, 1 + (B *ᵥ x₀) i = 0) ∧
      Function.Injective (fun t : ℝ ↦ x₀ + t • v) ∧
      ∀ t : ℝ,
        Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1) B (x₀ + t • v) ∧
        Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B (x₀ + t • v) *ᵥ v = 0 ∧
        Polynomial.aeval (0 : ℂ)
          (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
            (x₀ + t • v)).charpoly = 0 := by
  classical
  obtain ⟨x₀, hx₀J, hx₀S⟩ := (exists_face_solution_iff_orthogonal_ker_of_isSymm hSymm).mpr horth
  obtain ⟨v, hv_ne, hvJ, _, hvS, hline, _⟩ :=
    singular_survivingMatrix_zero_or_infinite_roots B J hsing
  obtain ⟨hinj, hmem⟩ := hline x₀ hx₀J hx₀S
  refine ⟨x₀, v, hv_ne, hvJ, hvS, hx₀J, hx₀S, hinj, fun t ↦ ?_⟩
  obtain ⟨htJ, htS, hteq⟩ := hmem t
  have hJmul : Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B (x₀ + t • v) *ᵥ v = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    simp only [Dynamics.lotkaVolterraJacobian_apply, uniformGrowth_apply, Pi.zero_apply]
    have hsplit : ∑ j : Fin np ⊕ Fin na,
        ((x₀ + t • v) i * B i j +
          if i = j then 1 + (B *ᵥ (x₀ + t • v)) i else 0) * v j =
        (x₀ + t • v) i * (B *ᵥ v) i + (1 + (B *ᵥ (x₀ + t • v)) i) * v i := by
      have hterm (j : Fin np ⊕ Fin na) :
          ((x₀ + t • v) i * B i j +
            if i = j then 1 + (B *ᵥ (x₀ + t • v)) i else 0) * v j =
          (x₀ + t • v) i * (B i j * v j) +
            (if j = i then (1 + (B *ᵥ (x₀ + t • v)) i) * v j else 0) := by
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij, Ne.symm hij]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq']
      simp [Matrix.mulVec, dotProduct]
    rw [hsplit]
    by_cases hi : i ∈ J
    · rw [htJ i hi, hvJ i hi, zero_mul, mul_zero, add_zero]
    · rw [hvS i hi, htS i hi, mul_zero, zero_mul, add_zero]
  exact ⟨hteq, hJmul, aeval_zero_charpoly_eq_zero_of_exists_mulVec_eq_zero hv_ne hJmul⟩

/-- **Endpoint face matching and connecting feasible segment**: on any degenerate equilibrium line
generated by `x₀, v` off `J`, if `v j₁ ≠ 0` and `v j₂ ≠ 0`, then `t₁ := -(x₀ j₁) / v j₁` and
`t₂ := -(x₀ j₂) / v j₂` reach `faceEquilibrium B (insert j₁ J)` and
`faceEquilibrium B (insert j₂ J)` whenever those submatrices are invertible, and under opposite
signs `v j₁ * v j₂ < 0` with `0 < x₀ j₁`, `0 < x₀ j₂` and nonnegativity of the remaining
surviving coordinates on `Set.uIcc t₁ t₂`, the entire segment `Set.uIcc t₁ t₂` is feasible and
connects two distinct endpoint equilibria. -/
theorem degenerate_transcritical_line_connects_faces {np na : ℕ}
    (B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ) (J : Finset (Fin np ⊕ Fin na))
    {x₀ v : Fin np ⊕ Fin na → ℝ}
    (hx₀J : ∀ i ∈ J, x₀ i = 0) (hx₀S : ∀ i ∉ J, 1 + (B *ᵥ x₀) i = 0)
    (hvJ : ∀ i ∈ J, v i = 0) (hvS : ∀ i ∉ J, (B *ᵥ v) i = 0)
    {j₁ j₂ : Fin np ⊕ Fin na} (hv₁ : v j₁ ≠ 0) (hv₂ : v j₂ ≠ 0) :
    let t₁ : ℝ := -(x₀ j₁) / v j₁
    let t₂ : ℝ := -(x₀ j₂) / v j₂
    j₁ ∉ J ∧ j₂ ∉ J ∧
    (IsUnit (survivingMatrix B (insert j₁ J)) →
      x₀ + t₁ • v = faceEquilibrium B (insert j₁ J)) ∧
    (IsUnit (survivingMatrix B (insert j₂ J)) →
      x₀ + t₂ • v = faceEquilibrium B (insert j₂ J)) ∧
    (0 < x₀ j₁ → 0 < x₀ j₂ → v j₁ * v j₂ < 0 →
      (∀ i ∉ J, i ≠ j₁ → i ≠ j₂ → ∀ t ∈ Set.uIcc t₁ t₂, 0 ≤ (x₀ + t • v) i) →
      j₁ ≠ j₂ ∧ t₁ ≠ t₂ ∧ x₀ + t₁ • v ≠ x₀ + t₂ • v ∧
        ∀ t ∈ Set.uIcc t₁ t₂, ∀ i, 0 ≤ (x₀ + t • v) i) := by
  intro t₁ t₂
  have hj₁ : j₁ ∉ J := fun h ↦ hv₁ (hvJ j₁ h)
  have hj₂ : j₂ ∉ J := fun h ↦ hv₂ (hvJ j₂ h)
  have hface : ∀ (j : Fin np ⊕ Fin na) (hvj : v j ≠ 0),
      IsUnit (survivingMatrix B (insert j J)) →
      x₀ + (-(x₀ j) / v j) • v = faceEquilibrium B (insert j J) := by
    intro j hvj hunit
    refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit ?_ ?_
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiJ
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hvj]
        ring
      · simp [hx₀J i hiJ, hvJ i hiJ]
    · intro i hi
      have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_insert_of_mem h)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hvS i hiJ, mul_zero, add_zero]
      exact hx₀S i hiJ
  refine ⟨hj₁, hj₂, hface j₁ hv₁, hface j₂ hv₂, fun hx₁ hx₂ hopp hother ↦ ?_⟩
  have hj_ne : j₁ ≠ j₂ := by
    rintro rfl
    linarith [sq_nonneg (v j₁)]
  have hneg_div : v j₁ / v j₂ < 0 := by
    rcases mul_neg_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_neg_of_pos_of_neg h1 h2
    · exact div_neg_of_neg_of_pos h1 h2
  have hneg_div' : v j₂ / v j₁ < 0 := by
    rcases mul_neg_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_neg_of_neg_of_pos h2 h1
    · exact div_neg_of_pos_of_neg h2 h1
  have ht₁_at_j₁ : x₀ j₁ + t₁ * v j₁ = 0 := by
    dsimp only [t₁]
    rw [div_mul_cancel₀ _ hv₁]
    ring
  have ht₂_at_j₂ : x₀ j₂ + t₂ * v j₂ = 0 := by
    dsimp only [t₂]
    rw [div_mul_cancel₀ _ hv₂]
    ring
  have ht₂_at_j₁ : 0 < x₀ j₁ + t₂ * v j₁ := by
    have heq : x₀ j₁ + t₂ * v j₁ = x₀ j₁ - x₀ j₂ * (v j₁ / v j₂) := by
      dsimp only [t₂]; ring
    rw [heq]
    nlinarith
  have ht₁_at_j₂ : 0 < x₀ j₂ + t₁ * v j₂ := by
    have heq : x₀ j₂ + t₁ * v j₂ = x₀ j₂ - x₀ j₁ * (v j₂ / v j₁) := by
      dsimp only [t₁]; ring
    rw [heq]
    nlinarith
  have ht_ne : t₁ ≠ t₂ := fun h ↦ by
    have h0 := congrArg (fun t : ℝ ↦ x₀ j₁ + t * v j₁) h
    linarith
  have hpt_ne : x₀ + t₁ • v ≠ x₀ + t₂ • v := fun h ↦ by
    have h0 := congrFun h j₁
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  have hseg_affine : ∀ (a b : ℝ), 0 ≤ a + t₁ * b → 0 ≤ a + t₂ * b →
      ∀ t ∈ Set.uIcc t₁ t₂, 0 ≤ a + t * b := by
    intro a b h1 h2 t ht
    rcases le_total t₁ t₂ with h12 | h21
    · rw [Set.uIcc_of_le h12] at ht
      rcases le_total 0 b with hb | hb
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    · rw [Set.uIcc_of_ge h21] at ht
      rcases le_total 0 b with hb | hb
      · nlinarith [ht.1]
      · nlinarith [ht.2]
  refine ⟨hj_ne, ht_ne, hpt_ne, fun t ht i ↦ ?_⟩
  by_cases hiJ : i ∈ J
  · simp [hx₀J i hiJ, hvJ i hiJ]
  · by_cases hij₁ : i = j₁
    · subst hij₁
      exact hseg_affine (x₀ i) (v i) ht₁_at_j₁.ge ht₂_at_j₁.le t ht
    · by_cases hij₂ : i = j₂
      · subst hij₂
        exact hseg_affine (x₀ i) (v i) ht₁_at_j₂.le ht₂_at_j₂.ge t ht
      · exact hother i hiJ hij₁ hij₂ t ht

end DegenerateTranscritical

/-! ### 2. Transcritical Bifurcation at Infinity -/

section TranscriticalAtInfinity

/-- **Transcritical bifurcation at infinity**: if `Bfn` is continuous at `mStar`,
`survivingMatrix (Bfn mStar) J` is symmetric, and some kernel vector `v` of
`survivingMatrix (Bfn mStar) J` fails orthogonality to `1` (`v ⬝ᵥ 1 ≠ 0`), then at `mStar`
the submatrix is singular and admits no face solution, while `‖faceEquilibrium (Bfn m) J‖ → +∞`
as `m → mStar` along `{m | IsUnit (survivingMatrix (Bfn m) J)}`. -/
theorem transcritical_at_infinity_blowup {np na : ℕ}
    {Bfn : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ}
    {J : Finset (Fin np ⊕ Fin na)} {mStar : ℝ}
    (hcont : ContinuousAt Bfn mStar)
    (hSymm : (survivingMatrix (Bfn mStar) J).IsSymm)
    {v : {i : Fin np ⊕ Fin na // i ∉ J} → ℝ}
    (hv_ker : survivingMatrix (Bfn mStar) J *ᵥ v = 0)
    (hv_one : v ⬝ᵥ (fun _ ↦ 1) ≠ 0) :
    ¬ IsUnit (survivingMatrix (Bfn mStar) J) ∧
      (¬ ∃ x : Fin np ⊕ Fin na → ℝ,
        (∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, 1 + (Bfn mStar *ᵥ x) i = 0)) ∧
      Filter.Tendsto (fun m ↦ ‖faceEquilibrium (Bfn m) J‖)
        (𝓝[{m : ℝ | IsUnit (survivingMatrix (Bfn m) J)}] mStar) Filter.atTop := by
  classical
  let S := {i : Fin np ⊕ Fin na // i ∉ J}
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_one (by rw [h0, zero_dotProduct])
  have hnot_unit : ¬ IsUnit (survivingMatrix (Bfn mStar) J) := by
    intro hunit
    let _ : Invertible (survivingMatrix (Bfn mStar) J) := hunit.invertible
    have hv0 : v = 0 := by
      calc v = ((survivingMatrix (Bfn mStar) J)⁻¹ * survivingMatrix (Bfn mStar) J) *ᵥ v := by
            rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
        _ = (survivingMatrix (Bfn mStar) J)⁻¹ *ᵥ (survivingMatrix (Bfn mStar) J *ᵥ v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv_ker, Matrix.mulVec_zero]
    exact hv_ne hv0
  have hno_sol : ¬ ∃ x : Fin np ⊕ Fin na → ℝ,
      (∀ i ∈ J, x i = 0) ∧ (∀ i ∉ J, 1 + (Bfn mStar *ᵥ x) i = 0) := by
    rw [exists_face_solution_iff_orthogonal_ker_of_isSymm hSymm]
    exact fun h ↦ hv_one (h v hv_ker)
  refine ⟨hnot_unit, hno_sol, ?_⟩
  let w : ℝ → S → ℝ := fun m ↦ (survivingMatrix (Bfn m) J)ᵀ *ᵥ v
  let g : ℝ → ℝ := fun m ↦ ∑ i : S, |w m i|
  have hw_cont : ∀ i : S, ContinuousAt (fun m ↦ w m i) mStar := fun i ↦ by
    change ContinuousAt (fun m ↦ ∑ j : S, Bfn m j.1 i.1 * v j) mStar
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      ((((continuous_apply i.1).comp (continuous_apply j.1)).continuousAt.comp hcont).mul
        continuousAt_const).tendsto
  have hg_cont : ContinuousAt g mStar :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (hw_cont i).abs
  have hw_star : w mStar = 0 := by
    dsimp only [w]
    rw [hSymm.eq]
    exact hv_ker
  have hg_star : g mStar = 0 := by
    simp [g, hw_star]
  have hg_tendsto : Tendsto g (𝓝 mStar) (𝓝 0) := by
    simpa only [hg_star] using hg_cont.tendsto
  let c : ℝ := |v ⬝ᵥ (fun _ ↦ 1)|
  have hc_pos : 0 < c := abs_pos.mpr hv_one
  have hbound : ∀ m : ℝ, IsUnit (survivingMatrix (Bfn m) J) →
      c ≤ g m * ‖faceEquilibrium (Bfn m) J‖ := fun m hm ↦ by
    let xm := faceEquilibrium (Bfn m) J
    let xS : S → ℝ := fun i ↦ xm i.1
    have hxmJ : ∀ j ∈ J, xm j = 0 := fun j hj ↦ faceEquilibrium_apply_mem (Bfn m) J hj
    have hBSx : survivingMatrix (Bfn m) J *ᵥ xS = -(fun _ ↦ 1) := by
      ext i
      have hi := one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hm i.2
      have hsub : (survivingMatrix (Bfn m) J *ᵥ xS) i = (Bfn m *ᵥ xm) i.1 := by
        simpa only [survivingMatrix_def, xS] using
          submatrix_mulVec_eq_of_eq_zero (Bfn m) J hxmJ i
      rw [hsub]
      simp only [Pi.neg_apply]
      linarith
    have hdot : w m ⬝ᵥ xS = -(v ⬝ᵥ (fun _ ↦ 1)) := by
      calc w m ⬝ᵥ xS = (v ᵥ* survivingMatrix (Bfn m) J) ⬝ᵥ xS := by
            rw [← Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (survivingMatrix (Bfn m) J *ᵥ xS) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = -(v ⬝ᵥ (fun _ ↦ 1)) := by rw [hBSx, dotProduct_neg]
    have hx_le : ∀ i : S, |xS i| ≤ ‖xm‖ := fun i ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm xm i.1
    calc c = |-(v ⬝ᵥ (fun _ ↦ 1))| := by rw [abs_neg]
      _ = |w m ⬝ᵥ xS| := by rw [hdot]
      _ = |∑ i : S, w m i * xS i| := by rfl
      _ ≤ ∑ i : S, |w m i * xS i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : S, |w m i| * |xS i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : S, |w m i| * ‖xm‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_le i) (abs_nonneg _)
      _ = g m * ‖xm‖ := by rw [← Finset.sum_mul]
  rw [Filter.tendsto_atTop]
  intro R
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_max_iff.mpr (Or.inr zero_lt_one)
  have hR_le : R ≤ R' := le_max_left R 1
  have hev_lt : ∀ᶠ m in 𝓝[{m : ℝ | IsUnit (survivingMatrix (Bfn m) J)}] mStar,
      g m < c / R' :=
    (hg_tendsto.eventually (Iio_mem_nhds (div_pos hc_pos hR'_pos))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev_lt, self_mem_nhdsWithin] with m hm_lt hm_unit
  have hcm := hbound m hm_unit
  have hgm_pos : 0 < g m := by
    by_contra hle
    have hle0 : g m * ‖faceEquilibrium (Bfn m) J‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (norm_nonneg _)
    linarith
  have hmul_lt : g m * R' < c := by
    have h := mul_lt_mul_of_pos_right hm_lt hR'_pos
    rwa [div_mul_cancel₀ _ hR'_pos.ne'] at h
  have hnorm_gt : R' < ‖faceEquilibrium (Bfn m) J‖ := by
    nlinarith
  exact hR_le.trans hnorm_gt.le

/-- Specialization of `transcritical_at_infinity_blowup` to `bipartiteInteractionMatrix A c`
varying continuously with mutualism strength `m`. -/
theorem bipartiteInteractionMatrix_transcritical_at_infinity_blowup {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c : ℝ) {J : Finset (Fin np ⊕ Fin na)} {mStar : ℝ}
    {v : {i : Fin np ⊕ Fin na // i ∉ J} → ℝ}
    (hv_ker : survivingMatrix (bipartiteInteractionMatrix A c mStar) J *ᵥ v = 0)
    (hv_one : v ⬝ᵥ (fun _ ↦ 1) ≠ 0) :
    ¬ IsUnit (survivingMatrix (bipartiteInteractionMatrix A c mStar) J) ∧
      (¬ ∃ x : Fin np ⊕ Fin na → ℝ,
        (∀ i ∈ J, x i = 0) ∧
          (∀ i ∉ J, 1 + (bipartiteInteractionMatrix A c mStar *ᵥ x) i = 0)) ∧
      Filter.Tendsto (fun m ↦ ‖faceEquilibrium (bipartiteInteractionMatrix A c m) J‖)
        (𝓝[{m : ℝ | IsUnit (survivingMatrix (bipartiteInteractionMatrix A c m) J)}] mStar)
        Filter.atTop :=
  transcritical_at_infinity_blowup
    (continuous_bipartiteInteractionMatrix A c).continuousAt
    (isSymm_survivingMatrix_of_isSymm (isSymm_bipartiteInteractionMatrix A c mStar) J)
    hv_ker hv_one

end TranscriticalAtInfinity

/-! ### 3. Organizing Center `(c, m) = (1, 0)` -/

section OrganizingCenter

private lemma bipartiteInteractionMatrix_one_zero_mulVec_inl {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (x : Fin np ⊕ Fin na → ℝ) (i : Fin np) :
    (bipartiteInteractionMatrix A 1 0 *ᵥ x) (Sum.inl i) =
      -(∑ p : Fin np, x (Sum.inl p)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hleft : ∑ p : Fin np,
      bipartiteInteractionMatrix A 1 0 (Sum.inl i) (Sum.inl p) * x (Sum.inl p) =
      -(∑ p : Fin np, x (Sum.inl p)) := by
    have hterm (p : Fin np) :
        bipartiteInteractionMatrix A 1 0 (Sum.inl i) (Sum.inl p) * x (Sum.inl p) =
        -x (Sum.inl p) := by
      by_cases hip : i = p
      · subst hip; simp
      · simp [hip]
    simp_rw [hterm, Finset.sum_neg_distrib]
  have hright : ∑ a : Fin na,
      bipartiteInteractionMatrix A 1 0 (Sum.inl i) (Sum.inr a) * x (Sum.inr a) = 0 := by
    simp
  rw [hleft, hright, add_zero]

private lemma bipartiteInteractionMatrix_one_zero_mulVec_inr {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (x : Fin np ⊕ Fin na → ℝ) (j : Fin na) :
    (bipartiteInteractionMatrix A 1 0 *ᵥ x) (Sum.inr j) =
      -(∑ a : Fin na, x (Sum.inr a)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hleft : ∑ p : Fin np,
      bipartiteInteractionMatrix A 1 0 (Sum.inr j) (Sum.inl p) * x (Sum.inl p) = 0 := by
    simp
  have hright : ∑ a : Fin na,
      bipartiteInteractionMatrix A 1 0 (Sum.inr j) (Sum.inr a) * x (Sum.inr a) =
      -(∑ a : Fin na, x (Sum.inr a)) := by
    have hterm (a : Fin na) :
        bipartiteInteractionMatrix A 1 0 (Sum.inr j) (Sum.inr a) * x (Sum.inr a) =
        -x (Sum.inr a) := by
      by_cases hja : j = a
      · subst hja; simp
      · simp [hja]
    simp_rw [hterm, Finset.sum_neg_distrib]
  rw [hleft, hright, zero_add]

/-- Plant coordinate of the vector field at the organizing center `(c, m) = (1, 0)` with
unit growth rate `α = 1`. -/
theorem lvNetField_one_zero_inl {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (x : Fin np ⊕ Fin na → ℝ) (i : Fin np) :
    lvNetField A 1 0 1 x (Sum.inl i) =
      x (Sum.inl i) * (1 - ∑ p : Fin np, x (Sum.inl p)) := by
  rw [lvNetField_apply, bipartiteInteractionMatrix_one_zero_mulVec_inl, sub_eq_add_neg]

/-- Animal coordinate of the vector field at the organizing center `(c, m) = (1, 0)` with
unit growth rate `α = 1`. -/
theorem lvNetField_one_zero_inr {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (x : Fin np ⊕ Fin na → ℝ) (j : Fin na) :
    lvNetField A 1 0 1 x (Sum.inr j) =
      x (Sum.inr j) * (1 - ∑ a : Fin na, x (Sum.inr a)) := by
  rw [lvNetField_apply, bipartiteInteractionMatrix_one_zero_mulVec_inr, sub_eq_add_neg]

/-- At `(c, m) = (1, 0)`, every vector `x` whose total plant abundance (if `np ≠ 0`) and total
animal abundance (if `na ≠ 0`) both equal `1` is a Lotka–Volterra equilibrium. -/
theorem isLotkaVolterraEquilibrium_one_zero_hyperplane {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) {x : Fin np ⊕ Fin na → ℝ}
    (hp : np = 0 ∨ ∑ p : Fin np, x (Sum.inl p) = 1)
    (ha : na = 0 ∨ ∑ a : Fin na, x (Sum.inr a) = 1) :
    Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1)
      (bipartiteInteractionMatrix A 1 0) x := by
  rw [Dynamics.isLotkaVolterraEquilibrium_iff, ← lvNetField_def]
  ext (i | j)
  · have hnp : np ≠ 0 := Fin.pos i |>.ne'
    rw [lvNetField_one_zero_inl, hp.resolve_left hnp, sub_self, mul_zero, Pi.zero_apply]
  · have hna : na ≠ 0 := Fin.pos j |>.ne'
    rw [lvNetField_one_zero_inr, ha.resolve_left hna, sub_self, mul_zero, Pi.zero_apply]

/-- Clean hyperplane equilibrium criterion at `(c, m) = (1, 0)` when both total group abundances
equal `1`. -/
theorem isLotkaVolterraEquilibrium_one_zero_of_sum_eq_one {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) {x : Fin np ⊕ Fin na → ℝ}
    (hp : ∑ p : Fin np, x (Sum.inl p) = 1)
    (ha : ∑ a : Fin na, x (Sum.inr a) = 1) :
    Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1)
      (bipartiteInteractionMatrix A 1 0) x :=
  isLotkaVolterraEquilibrium_one_zero_hyperplane A (Or.inr hp) (Or.inr ha)

/-- When `1 ≤ np` and `1 ≤ na`, the kernel of `bipartiteInteractionMatrix A 1 0` is precisely
the hyperplane of vectors with zero plant sum and zero animal sum, and has dimension
`np + na - 2`. -/
theorem finrank_ker_bipartiteInteractionMatrix_one_zero {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (hnp : 1 ≤ np) (hna : 1 ≤ na) :
    (LinearMap.ker (bipartiteInteractionMatrix A 1 0).mulVecLin :
        Set (Fin np ⊕ Fin na → ℝ)) =
      {v : Fin np ⊕ Fin na → ℝ |
        ∑ p : Fin np, v (Sum.inl p) = 0 ∧ ∑ a : Fin na, v (Sum.inr a) = 0} ∧
    Module.finrank ℝ (LinearMap.ker (bipartiteInteractionMatrix A 1 0).mulVecLin) =
      np + na - 2 := by
  let L : (Fin np ⊕ Fin na → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (∑ p : Fin np, v (Sum.inl p), ∑ a : Fin na, v (Sum.inr a))
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [Finset.mul_sum] }
  have hker_eq : LinearMap.ker (bipartiteInteractionMatrix A 1 0).mulVecLin =
      LinearMap.ker L := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, L, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero]
    constructor
    · intro hv
      refine ⟨?_, ?_⟩
      · have h0 := congrFun hv (Sum.inl ⟨0, hnp⟩)
        rw [bipartiteInteractionMatrix_one_zero_mulVec_inl, Pi.zero_apply, neg_eq_zero] at h0
        exact h0
      · have h0 := congrFun hv (Sum.inr ⟨0, hna⟩)
        rw [bipartiteInteractionMatrix_one_zero_mulVec_inr, Pi.zero_apply, neg_eq_zero] at h0
        exact h0
    · rintro ⟨hp, ha⟩
      ext (i | j)
      · rw [bipartiteInteractionMatrix_one_zero_mulVec_inl, hp, neg_zero, Pi.zero_apply]
      · rw [bipartiteInteractionMatrix_one_zero_mulVec_inr, ha, neg_zero, Pi.zero_apply]
  have hL_range : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨α, β⟩
    classical
    let p₀ : Fin np := ⟨0, hnp⟩
    let a₀ : Fin na := ⟨0, hna⟩
    let v : Fin np ⊕ Fin na → ℝ :=
      Sum.elim (fun p ↦ if p = p₀ then α else 0) (fun a ↦ if a = a₀ then β else 0)
    refine ⟨v, ?_⟩
    simp [L, v]
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hrange_dim : Module.finrank ℝ (LinearMap.range L) = 2 := by
    rw [hL_range, finrank_top, Module.finrank_prod, Module.finrank_self]
  have hdom_dim : Module.finrank ℝ (Fin np ⊕ Fin na → ℝ) = np + na := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · ext v
    have hmem := SetLike.ext_iff.mp hker_eq v
    simpa [L] using hmem
  · rw [hker_eq]
    omega

/-- **Universal nonhyperbolicity on the `(1, 0)` hyperplane**: whenever `1 ≤ np`, `1 ≤ na`,
`2 ≤ np ∨ 2 ≤ na`, and `x` lies on the equilibrium hyperplane `∑ p, x (inl p) = 1`,
`∑ a, x (inr a) = 1`, the Jacobian kernel contains `ker (B_{1,0})`, has dimension at least `1`,
and has `0` as a root of its characteristic polynomial. -/
theorem nonhyperbolic_one_zero_hyperplane {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) {x : Fin np ⊕ Fin na → ℝ}
    (hnp : 1 ≤ np) (hna : 1 ≤ na) (hge : 2 ≤ np ∨ 2 ≤ na)
    (hp : ∑ p : Fin np, x (Sum.inl p) = 1)
    (ha : ∑ a : Fin na, x (Sum.inr a) = 1) :
    LinearMap.ker (bipartiteInteractionMatrix A 1 0).mulVecLin ≤
      LinearMap.ker (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1)
        (bipartiteInteractionMatrix A 1 0) x).mulVecLin ∧
    1 ≤ Module.finrank ℝ
      (LinearMap.ker (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1)
        (bipartiteInteractionMatrix A 1 0) x).mulVecLin) ∧
    Polynomial.aeval (0 : ℂ)
      (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1)
        (bipartiteInteractionMatrix A 1 0) x).charpoly = 0 := by
  classical
  let B := bipartiteInteractionMatrix A 1 0
  let r := uniformGrowth np na 1
  let Jx := Dynamics.lotkaVolterraJacobian r B x
  have hg : r + B *ᵥ x = 0 := by
    ext (i | j)
    · simp only [Pi.add_apply, r, uniformGrowth_apply, B,
        bipartiteInteractionMatrix_one_zero_mulVec_inl, hp, add_neg_cancel, Pi.zero_apply]
    · simp only [Pi.add_apply, r, uniformGrowth_apply, B,
        bipartiteInteractionMatrix_one_zero_mulVec_inr, ha, add_neg_cancel, Pi.zero_apply]
  have hJx_eq : Jx = Matrix.diagonal x * B := by
    simp [Jx, Dynamics.lotkaVolterraJacobian_def, hg]
  have hle : LinearMap.ker B.mulVecLin ≤ LinearMap.ker Jx.mulVecLin := fun v hv ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [hJx_eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hB_dim : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = np + na - 2 :=
    (finrank_ker_bipartiteInteractionMatrix_one_zero A hnp hna).2
  have hJx_dim : 1 ≤ Module.finrank ℝ (LinearMap.ker Jx.mulVecLin) := by
    have hmono : Module.finrank ℝ (LinearMap.ker B.mulVecLin) ≤
        Module.finrank ℝ (LinearMap.ker Jx.mulVecLin) := Submodule.finrank_mono hle
    omega
  have hker_ne_bot : LinearMap.ker Jx.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hJx_dim
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_mem
  exact ⟨hle, hJx_dim, aeval_zero_charpoly_eq_zero_of_exists_mulVec_eq_zero hv_ne hv_mem⟩

end OrganizingCenter

/-! ### 4. Phase Boundary `B` (`¬ (-B).PosDef`, `c → 1⁻`) -/

section PhaseBoundaryB

private lemma dotProduct_mutualismBlock_mulVec {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (up : Fin np → ℝ) (ua : Fin na → ℝ) :
    Sum.elim up ua ⬝ᵥ mutualismBlock A *ᵥ Sum.elim up ua = 2 * (up ⬝ᵥ (A *ᵥ ua)) := by
  rw [dotProduct, Fintype.sum_sum_type]
  have hL : ∑ i : Fin np,
      Sum.elim up ua (Sum.inl i) * (mutualismBlock A *ᵥ Sum.elim up ua) (Sum.inl i) =
      up ⬝ᵥ (A *ᵥ ua) := by
    simp only [Sum.elim_inl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [Matrix.mulVec, dotProduct]
  have hR : ∑ j : Fin na,
      Sum.elim up ua (Sum.inr j) * (mutualismBlock A *ᵥ Sum.elim up ua) (Sum.inr j) =
      up ⬝ᵥ (A *ᵥ ua) := by
    have h1 : ∑ j : Fin na,
        Sum.elim up ua (Sum.inr j) * (mutualismBlock A *ᵥ Sum.elim up ua) (Sum.inr j) =
        ua ⬝ᵥ (Aᵀ *ᵥ up) := by
      simp only [Sum.elim_inr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [Matrix.mulVec, dotProduct]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  rw [hL, hR, two_mul]

private lemma dotProduct_neg_bipartiteInteractionMatrix_mulVec {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c m : ℝ) (up : Fin np → ℝ) (ua : Fin na → ℝ) :
    Sum.elim up ua ⬝ᵥ (-(bipartiteInteractionMatrix A c m)) *ᵥ Sum.elim up ua =
      (1 - c) * (∑ p : Fin np, up p ^ 2 + ∑ a : Fin na, ua a ^ 2) +
        c * ((∑ p : Fin np, up p) ^ 2 + (∑ a : Fin na, ua a) ^ 2) -
        2 * m * (up ⬝ᵥ (A *ᵥ ua)) := by
  have hdecomp : -(bipartiteInteractionMatrix A c m) =
      -(bipartiteInteractionMatrix A c 0) - m • mutualismBlock A := by
    rw [bipartiteInteractionMatrix_def, bipartiteInteractionMatrix_zero_m]
    module
  rw [hdecomp, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_neg_bipartiteInteractionMatrix_zero_m_mulVec,
    dotProduct_mutualismBlock_mulVec, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

private lemma exists_neg_quadForm_of_zeroSum_pair {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    {vp : Fin np → ℝ} {va : Fin na → ℝ} (hvp : ∑ p : Fin np, vp p = 0)
    (hva : ∑ a : Fin na, va a = 0) (hq : vp ⬝ᵥ (A *ᵥ va) ≠ 0) {c m : ℝ} (hc : c < 1) :
    let m₀ : ℝ :=
      (1 - c) * (Real.sqrt ((∑ p : Fin np, vp p ^ 2) * (∑ a : Fin na, va a ^ 2)) /
        |vp ⬝ᵥ (A *ᵥ va)|)
    0 < m₀ ∧
      ∃ u : Fin np ⊕ Fin na → ℝ, u ≠ 0 ∧
        (m₀ ≤ m → u ⬝ᵥ (-(bipartiteInteractionMatrix A c m)) *ᵥ u ≤ 0) ∧
        (m₀ < m → u ⬝ᵥ (-(bipartiteInteractionMatrix A c m)) *ᵥ u < 0) := by
  intro m₀
  let q : ℝ := vp ⬝ᵥ (A *ᵥ va)
  let Sp : ℝ := ∑ p : Fin np, vp p ^ 2
  let Sa : ℝ := ∑ a : Fin na, va a ^ 2
  have hvp_ne : vp ≠ 0 := fun h0 ↦ hq (by rw [h0, zero_dotProduct])
  have hva_ne : va ≠ 0 := fun h0 ↦ hq (by rw [h0, Matrix.mulVec_zero, dotProduct_zero])
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hvp_ne
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hva_ne
  have hSp_pos : 0 < Sp := lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
    (Finset.single_le_sum (fun p _ ↦ sq_nonneg (vp p)) (Finset.mem_univ p₀))
  have hSa_pos : 0 < Sa := lt_of_lt_of_le (sq_pos_of_ne_zero ha₀)
    (Finset.single_le_sum (fun a _ ↦ sq_nonneg (va a)) (Finset.mem_univ a₀))
  have hq_abs_pos : 0 < |q| := abs_pos.mpr hq
  have hsqrt_prod_pos : 0 < Real.sqrt (Sp * Sa) := Real.sqrt_pos.mpr (mul_pos hSp_pos hSa_pos)
  have hm₀_pos : 0 < m₀ := mul_pos (sub_pos.mpr hc) (div_pos hsqrt_prod_pos hq_abs_pos)
  let sgn : ℝ := if 0 < q then 1 else -1
  let up : Fin np → ℝ := Real.sqrt Sa • vp
  let ua : Fin na → ℝ := (sgn * Real.sqrt Sp) • va
  let u : Fin np ⊕ Fin na → ℝ := Sum.elim up ua
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hp := congrFun h0 (Sum.inl p₀)
    simp only [u, Sum.elim_inl, up, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hp
    rcases hp with hsqrt0 | hv0
    · exact (Real.sqrt_pos.mpr hSa_pos).ne' hsqrt0
    · exact hp₀ hv0
  have hup_sum : ∑ p : Fin np, up p = 0 := by
    simp only [up, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hvp, mul_zero]
  have hua_sum : ∑ a : Fin na, ua a = 0 := by
    simp only [ua, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hva, mul_zero]
  have hup_sq : ∑ p : Fin np, up p ^ 2 = Sa * Sp := by
    simp only [up, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      Real.sq_sqrt hSa_pos.le]
    rfl
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hua_sq : ∑ a : Fin na, ua a ^ 2 = Sp * Sa := by
    have hterm (a : Fin na) : ua a ^ 2 = (sgn ^ 2 * Real.sqrt Sp ^ 2) * va a ^ 2 := by
      simp only [ua, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum, hsgn_sq, one_mul, Real.sq_sqrt hSp_pos.le]
    rfl
  have hsgn_q : sgn * q = |q| := by
    dsimp only [sgn]
    split_ifs with hq_pos
    · rw [one_mul, abs_of_pos hq_pos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hq_pos) hq)]
  have hcross : up ⬝ᵥ (A *ᵥ ua) = Real.sqrt (Sp * Sa) * |q| := by
    calc up ⬝ᵥ (A *ᵥ ua)
        = (Real.sqrt Sa * (sgn * Real.sqrt Sp)) * (vp ⬝ᵥ (A *ᵥ va)) := by
          simp only [up, ua, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
      _ = (Real.sqrt Sp * Real.sqrt Sa) * (sgn * q) := by ring
      _ = Real.sqrt (Sp * Sa) * |q| := by rw [Real.sqrt_mul hSp_pos.le, hsgn_q]
  have hquad_eq : u ⬝ᵥ (-(bipartiteInteractionMatrix A c m)) *ᵥ u =
      2 * Real.sqrt (Sp * Sa) * ((1 - c) * Real.sqrt (Sp * Sa) - m * |q|) := by
    rw [show u = Sum.elim up ua from rfl, dotProduct_neg_bipartiteInteractionMatrix_mulVec,
      hup_sum, hua_sum, hup_sq, hua_sq, hcross]
    have hsq_rt : Real.sqrt (Sp * Sa) * Real.sqrt (Sp * Sa) = Sp * Sa :=
      Real.mul_self_sqrt (mul_nonneg hSp_pos.le hSa_pos.le)
    nlinarith
  have hm₀_mul : m₀ * |q| = (1 - c) * Real.sqrt (Sp * Sa) := by
    dsimp only [m₀, Sp, Sa, q]
    rw [mul_assoc, div_mul_cancel₀ _ hq_abs_pos.ne']
  refine ⟨hm₀_pos, u, hu_ne, fun hm_le ↦ ?_, fun hm_lt ↦ ?_⟩
  · rw [hquad_eq, ← hm₀_mul]
    have hnonpos : m₀ * |q| - m * |q| ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
  · rw [hquad_eq, ← hm₀_mul]
    have hneg : m₀ * |q| - m * |q| < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (by positivity) hneg

/-- **Phase boundary `B` from zero-sum dual-group test vectors**: for arbitrary `A`, `c < 1`, and
zero-sum vectors `vp` (plants) and `va` (animals) with `vp ⬝ᵥ (A *ᵥ va) ≠ 0`, above the
`(1 - c)`-proportional threshold
`m₀ = (1 - c) * √((∑ p, vp p ^ 2) * (∑ a, va a ^ 2)) / |vp ⬝ᵥ (A *ᵥ va)| > 0`,
`-bipartiteInteractionMatrix A c m` fails `PosDef` for `m₀ ≤ m` and fails `PosSemidef` for
`m₀ < m`. -/
theorem not_posDef_neg_bipartiteInteractionMatrix_of_zeroSum_pair {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) {vp : Fin np → ℝ} {va : Fin na → ℝ}
    (hvp : ∑ p : Fin np, vp p = 0) (hva : ∑ a : Fin na, va a = 0)
    (hq : vp ⬝ᵥ (A *ᵥ va) ≠ 0) {c : ℝ} (hc : c < 1) :
    let m₀ : ℝ :=
      (1 - c) * (Real.sqrt ((∑ p : Fin np, vp p ^ 2) * (∑ a : Fin na, va a ^ 2)) /
        |vp ⬝ᵥ (A *ᵥ va)|)
    0 < m₀ ∧
      (∀ m : ℝ, m₀ ≤ m → ¬ (-(bipartiteInteractionMatrix A c m)).PosDef) ∧
      (∀ m : ℝ, m₀ < m → ¬ (-(bipartiteInteractionMatrix A c m)).PosSemidef) := by
  intro m₀
  have hm₀_pos := (exists_neg_quadForm_of_zeroSum_pair A hvp hva hq hc (m := 0)).1
  refine ⟨hm₀_pos, fun m hm hpd ↦ ?_, fun m hm hpsd ↦ ?_⟩
  · obtain ⟨_, u, hu_ne, hle, _⟩ := exists_neg_quadForm_of_zeroSum_pair A hvp hva hq hc (m := m)
    have hpos := hpd.dotProduct_mulVec_pos hu_ne
    rw [star_trivial] at hpos
    linarith [hle hm]
  · obtain ⟨_, u, _, _, hlt⟩ := exists_neg_quadForm_of_zeroSum_pair A hvp hva hq hc (m := m)
    have hnonneg := hpsd.dotProduct_mulVec_nonneg u
    rw [star_trivial] at hnonneg
    linarith [hlt hm]

private lemma one_le_abs_of_mutualismAdjacency_sub_add_ne_zero {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    {i₁ i₂ : Fin np} {j₁ j₂ : Fin na}
    (hne : A i₁ j₁ - A i₁ j₂ - A i₂ j₁ + A i₂ j₂ ≠ 0) :
    1 ≤ |A i₁ j₁ - A i₁ j₂ - A i₂ j₁ + A i₂ j₂| := by
  have hmem : ∀ (i : Fin np) (j : Fin na), ∃ n : ℤ, A i j = n := fun i j ↦ by
    rcases hA i j with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩
  obtain ⟨n11, h11⟩ := hmem i₁ j₁
  obtain ⟨n12, h12⟩ := hmem i₁ j₂
  obtain ⟨n21, h21⟩ := hmem i₂ j₁
  obtain ⟨n22, h22⟩ := hmem i₂ j₂
  let k : ℤ := n11 - n12 - n21 + n22
  have heq : A i₁ j₁ - A i₁ j₂ - A i₂ j₁ + A i₂ j₂ = (k : ℝ) := by
    simp only [h11, h12, h21, h22, k]
    push_cast
    ring
  have hk_ne : k ≠ 0 := fun hk ↦ hne (by rw [heq, hk, Int.cast_zero])
  rw [heq, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hk_ne

/-- **Phase boundary `B` for non-rank-one mutualism networks**: if `IsMutualismAdjacency A` and
`A` has a non-vanishing `2 × 2` alternating sum `A i₁ j₁ - A i₁ j₂ - A i₂ j₁ + A i₂ j₂ ≠ 0`, then
for every `c < 1`:
1. `-(bipartiteInteractionMatrix A c m)` is not positive definite whenever `2 * (1 - c) ≤ m`;
2. `-(bipartiteInteractionMatrix A c m)` is not positive semidefinite whenever `2 * (1 - c) < m`,
   and every strictly positive equilibrium fails both Hurwitz stability and nonlinear Lyapunov
   stability. -/
theorem not_posDef_neg_bipartiteInteractionMatrix_of_non_rankOne {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    (hrank : ∃ i₁ i₂ : Fin np, ∃ j₁ j₂ : Fin na,
      A i₁ j₁ - A i₁ j₂ - A i₂ j₁ + A i₂ j₂ ≠ 0)
    {c : ℝ} (hc : c < 1) :
    (∀ m : ℝ, 2 * (1 - c) ≤ m → ¬ (-(bipartiteInteractionMatrix A c m)).PosDef) ∧
    (∀ m : ℝ, 2 * (1 - c) < m →
      ¬ (-(bipartiteInteractionMatrix A c m)).PosSemidef ∧
      ∀ x : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < x i) →
        Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1)
          (bipartiteInteractionMatrix A c m) x →
        ¬ (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1)
            (bipartiteInteractionMatrix A c m) x).IsHurwitzStable ∧
        ¬ ODE.IsLyapunovStable (lvNetField A c m 1) x) := by
  classical
  obtain ⟨i₁, i₂, j₁, j₂, hne⟩ := hrank
  have hi_ne : i₁ ≠ i₂ := by
    rintro rfl; apply hne; ring
  have hj_ne : j₁ ≠ j₂ := by
    rintro rfl; apply hne; ring
  let vp : Fin np → ℝ := fun p ↦ (if p = i₁ then 1 else 0) + (if p = i₂ then -1 else 0)
  let va : Fin na → ℝ := fun a ↦ (if a = j₁ then 1 else 0) + (if a = j₂ then -1 else 0)
  have hvp_sum : ∑ p : Fin np, vp p = 0 := by
    simp [vp, Finset.sum_add_distrib]
  have hva_sum : ∑ a : Fin na, va a = 0 := by
    simp [va, Finset.sum_add_distrib]
  have hvp_sq : ∑ p : Fin np, vp p ^ 2 = 2 := by
    have hsplit (p : Fin np) :
        vp p ^ 2 = (if p = i₁ then (1 : ℝ) else 0) + (if p = i₂ then 1 else 0) := by
      dsimp only [vp]; split_ifs with hp1 hp2
      · exact (hi_ne (hp1.symm.trans hp2)).elim
      all_goals norm_num
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hva_sq : ∑ a : Fin na, va a ^ 2 = 2 := by
    have hsplit (a : Fin na) :
        va a ^ 2 = (if a = j₁ then (1 : ℝ) else 0) + (if a = j₂ then 1 else 0) := by
      dsimp only [va]; split_ifs with ha1 ha2
      · exact (hj_ne (ha1.symm.trans ha2)).elim
      all_goals norm_num
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hq_eq : vp ⬝ᵥ (A *ᵥ va) = A i₁ j₁ - A i₁ j₂ - A i₂ j₁ + A i₂ j₂ := by
    have hmul (i : Fin np) : (A *ᵥ va) i = A i j₁ - A i j₂ := by
      rw [Matrix.mulVec, dotProduct]
      have hterm (a : Fin na) :
          A i a * va a = (if a = j₁ then A i a else 0) + (if a = j₂ then -A i a else 0) := by
        dsimp only [va]; split_ifs <;> ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [dotProduct]
    have hterm (p : Fin np) :
        vp p * (A *ᵥ va) p =
          (if p = i₁ then A p j₁ - A p j₂ else 0) +
            (if p = i₂ then -(A p j₁ - A p j₂) else 0) := by
      rw [hmul p]; dsimp only [vp]; split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hq_ne : vp ⬝ᵥ (A *ᵥ va) ≠ 0 := by rwa [hq_eq]
  have h1_le_abs : 1 ≤ |vp ⬝ᵥ (A *ᵥ va)| := by
    rw [hq_eq]
    exact one_le_abs_of_mutualismAdjacency_sub_add_ne_zero hA hne
  have hm₀_le :
      (1 - c) * (Real.sqrt ((∑ p : Fin np, vp p ^ 2) * (∑ a : Fin na, va a ^ 2)) /
        |vp ⬝ᵥ (A *ᵥ va)|) ≤ 2 * (1 - c) := by
    rw [hvp_sq, hva_sq, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hdiv : (2 : ℝ) / |vp ⬝ᵥ (A *ᵥ va)| ≤ 2 :=
      div_le_self zero_le_two h1_le_abs
    have hmul := mul_le_mul_of_nonneg_left hdiv (sub_pos.mpr hc).le
    linarith
  obtain ⟨_, hnot_pd, hnot_psd⟩ :=
    not_posDef_neg_bipartiteInteractionMatrix_of_zeroSum_pair A hvp_sum hva_sum hq_ne hc
  refine ⟨fun m hm ↦ hnot_pd m (hm₀_le.trans hm), fun m hm ↦ ?_⟩
  refine ⟨hnot_psd m (hm₀_le.trans_lt hm), fun x hx_pos hx_eq ↦ ?_⟩
  obtain ⟨_, u, _, _, hlt⟩ :=
    exists_neg_quadForm_of_zeroSum_pair A hvp_sum hva_sum hq_ne hc (m := m)
  have hu_pos : 0 < u ⬝ᵥ (bipartiteInteractionMatrix A c m) *ᵥ u := by
    have hlt' := hlt (hm₀_le.trans_lt hm)
    rw [Matrix.neg_mulVec, dotProduct_neg] at hlt'
    linarith
  have hx0 : Dynamics.lotkaVolterraField (uniformGrowth np na 1)
      (bipartiteInteractionMatrix A c m) x = 0 :=
    (Dynamics.isLotkaVolterraEquilibrium_iff).mp hx_eq
  rw [lvNetField_def]
  exact Dynamics.not_isHurwitzStable_and_not_lyapunovStable_of_not_posSemidef_neg
    hx0 (isSymm_bipartiteInteractionMatrix A c m) hx_pos ⟨u, hu_pos⟩

/-- **Collapse of the phase boundary `B` as `c → 1⁻`**: the threshold `2 * (1 - c)` converges to
`0` as `c → 1⁻`, so for any non-rank-one mutualism matrix `A` and any fixed `m > 0`,
`-(bipartiteInteractionMatrix A c m)` eventually fails positive semidefiniteness as `c → 1⁻`. -/
theorem tendsto_phaseBoundary_threshold_nhdsLT_one {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    (hrank : ∃ i₁ i₂ : Fin np, ∃ j₁ j₂ : Fin na,
      A i₁ j₁ - A i₁ j₂ - A i₂ j₁ + A i₂ j₂ ≠ 0) :
    Filter.Tendsto (fun c : ℝ ↦ 2 * (1 - c)) (𝓝[<] 1) (𝓝 0) ∧
    ∀ {m : ℝ}, 0 < m →
      ∀ᶠ c in 𝓝[<] (1 : ℝ), ¬ (-(bipartiteInteractionMatrix A c m)).PosSemidef := by
  have hlim : Filter.Tendsto (fun c : ℝ ↦ 2 * (1 - c)) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Filter.Tendsto (fun c : ℝ ↦ 2 * (1 - c)) (𝓝 1) (𝓝 (2 * (1 - 1))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto
    rw [sub_self, mul_zero] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  refine ⟨hlim, fun {m} hm ↦ ?_⟩
  have hev_lt : ∀ᶠ c in 𝓝[<] (1 : ℝ), 2 * (1 - c) < m := hlim.eventually (Iio_mem_nhds hm)
  filter_upwards [hev_lt, self_mem_nhdsWithin] with c hlt (hc : c < 1)
  exact ((not_posDef_neg_bipartiteInteractionMatrix_of_non_rankOne hA hrank hc).2 m hlt).1

end PhaseBoundaryB

/-! ### 5. Edge `c = 0` Survival Floor and Strong Mutualism Blowup -/

section PureMutualismEdge

private lemma mulVec_bipartiteInteractionMatrix_zero_c_ge_neg {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A) {m : ℝ} (hm : 0 ≤ m)
    {x : Fin np ⊕ Fin na → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin np ⊕ Fin na) :
    -x i ≤ (bipartiteInteractionMatrix A 0 m *ᵥ x) i := by
  rcases i with p | a
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hleft : ∑ k : Fin np,
        bipartiteInteractionMatrix A 0 m (Sum.inl p) (Sum.inl k) * x (Sum.inl k) =
        -x (Sum.inl p) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      have hother : ∑ k ∈ Finset.univ.erase p,
          bipartiteInteractionMatrix A 0 m (Sum.inl p) (Sum.inl k) * x (Sum.inl k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [bipartiteInteractionMatrix_inl_inl_of_ne A 0 m (Finset.ne_of_mem_erase hk).symm,
            neg_zero, zero_mul]
      rw [bipartiteInteractionMatrix_self, hother, add_zero]
      ring
    have hright : 0 ≤ ∑ k : Fin na,
        bipartiteInteractionMatrix A 0 m (Sum.inl p) (Sum.inr k) * x (Sum.inr k) :=
      Finset.sum_nonneg fun k _ ↦ by
        rw [bipartiteInteractionMatrix_inl_inr]
        exact mul_nonneg (mul_nonneg hm (hA.nonneg p k)) (hx (Sum.inr k))
    linarith
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hleft : 0 ≤ ∑ k : Fin np,
        bipartiteInteractionMatrix A 0 m (Sum.inr a) (Sum.inl k) * x (Sum.inl k) :=
      Finset.sum_nonneg fun k _ ↦ by
        rw [bipartiteInteractionMatrix_inr_inl]
        exact mul_nonneg (mul_nonneg hm (hA.nonneg k a)) (hx (Sum.inl k))
    have hright : ∑ k : Fin na,
        bipartiteInteractionMatrix A 0 m (Sum.inr a) (Sum.inr k) * x (Sum.inr k) =
        -x (Sum.inr a) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hother : ∑ k ∈ Finset.univ.erase a,
          bipartiteInteractionMatrix A 0 m (Sum.inr a) (Sum.inr k) * x (Sum.inr k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [bipartiteInteractionMatrix_inr_inr_of_ne A 0 m (Finset.ne_of_mem_erase hk).symm,
            neg_zero, zero_mul]
      rw [bipartiteInteractionMatrix_self, hother, add_zero]
      ring
    linarith

/-- **Survival abundance floor at `c = 0`**: when `IsMutualismAdjacency A` and `0 ≤ m`, every
surviving component (`0 < x i`) of any feasible Lotka–Volterra equilibrium `x` satisfies
`1 ≤ x i`. -/
theorem one_le_of_lvNetField_zero_c_eq_zero {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    {m : ℝ} (hm : 0 ≤ m) {x : Fin np ⊕ Fin na → ℝ} (hx : ∀ i, 0 ≤ x i)
    (heq : Dynamics.IsLotkaVolterraEquilibrium (uniformGrowth np na 1)
      (bipartiteInteractionMatrix A 0 m) x) :
    ∀ i, 0 < x i → 1 ≤ x i := by
  intro i hxi
  have h0 := (Dynamics.lotkaVolterraField_eq_zero_iff (uniformGrowth np na 1)
    (bipartiteInteractionMatrix A 0 m) x).mp ((Dynamics.isLotkaVolterraEquilibrium_iff).mp heq) i
  have hlin : 1 + (bipartiteInteractionMatrix A 0 m *ᵥ x) i = 0 := by
    simpa only [uniformGrowth_apply] using h0.resolve_left hxi.ne'
  have hge := mulVec_bipartiteInteractionMatrix_zero_c_ge_neg hA hm hx i
  linarith

/-- **Impossibility of extinction along the full-coexistence equation at `c = 0`**: when
`IsMutualismAdjacency A` and `0 ≤ m`, any feasible solution `x ≥ 0` of
`∀ i, 1 + (bipartiteInteractionMatrix A 0 m *ᵥ x) i = 0` satisfies `1 ≤ x i` for all `i`, so no
species can reach zero abundance at `c = 0`. -/
theorem one_le_of_one_add_bipartiteInteractionMatrix_zero_c_eq_zero {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    {m : ℝ} (hm : 0 ≤ m) {x : Fin np ⊕ Fin na → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hroot : ∀ i, 1 + (bipartiteInteractionMatrix A 0 m *ᵥ x) i = 0) :
    ∀ i, 1 ≤ x i := fun i ↦ by
  linarith [hroot i, mulVec_bipartiteInteractionMatrix_zero_c_ge_neg hA hm hx i]

/-- **Full-coexistence abundance floor `1 ≤ x*_∅` at `c = 0`**: whenever `IsMutualismAdjacency A`,
`0 ≤ m`, `survivingMatrix (bipartiteInteractionMatrix A 0 m) ∅` is invertible, and
`faceEquilibrium (bipartiteInteractionMatrix A 0 m) ∅` is feasible (`≥ 0`), every coordinate of
`faceEquilibrium (bipartiteInteractionMatrix A 0 m) ∅` is at least `1` (precluding transcritical
extinction at `c = 0`). -/
theorem one_le_faceEquilibrium_empty_zero_c {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    {m : ℝ} (hm : 0 ≤ m)
    (hunit : IsUnit (survivingMatrix (bipartiteInteractionMatrix A 0 m) ∅))
    (hx : ∀ i, 0 ≤ faceEquilibrium (bipartiteInteractionMatrix A 0 m) ∅ i) :
    ∀ i, 1 ≤ faceEquilibrium (bipartiteInteractionMatrix A 0 m) ∅ i :=
  one_le_of_one_add_bipartiteInteractionMatrix_zero_c_eq_zero hA hm hx fun i ↦
    one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit (Finset.notMem_empty i)

private lemma pos_of_hasDerivWithinAt_lvNetField_Icc {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c m : ℝ) {T : ℝ} (_hT : 0 ≤ T)
    {x : ℝ → Fin np ⊕ Fin na → ℝ} (hx0 : ∀ k, 0 < x 0 k)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (lvNetField A c m 1 (x t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ k, 0 < x t k :=
  Dynamics.pos_of_hasDerivWithinAt_lotkaVolterra_Icc hx0 hx_deriv

private lemma lvNetField_zero_c_inl_ge {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    {i₀ : Fin np} {j₀ : Fin na} (hlink : A i₀ j₀ = 1) {m : ℝ} (hm : 0 ≤ m)
    {y : Fin np ⊕ Fin na → ℝ} (hy : ∀ k, 0 ≤ y k) :
    y (Sum.inl i₀) * (1 - y (Sum.inl i₀) + m * y (Sum.inr j₀)) ≤
      lvNetField A 0 m 1 y (Sum.inl i₀) := by
  rw [lvNetField_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hleft : ∑ k : Fin np,
      bipartiteInteractionMatrix A 0 m (Sum.inl i₀) (Sum.inl k) * y (Sum.inl k) =
      -y (Sum.inl i₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hother : ∑ k ∈ Finset.univ.erase i₀,
        bipartiteInteractionMatrix A 0 m (Sum.inl i₀) (Sum.inl k) * y (Sum.inl k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [bipartiteInteractionMatrix_inl_inl_of_ne A 0 m (Finset.ne_of_mem_erase hk).symm,
          neg_zero, zero_mul]
    rw [bipartiteInteractionMatrix_self, hother, add_zero]
    ring
  have hright : m * y (Sum.inr j₀) ≤ ∑ k : Fin na,
      bipartiteInteractionMatrix A 0 m (Sum.inl i₀) (Sum.inr k) * y (Sum.inr k) := by
    have hterm : m * y (Sum.inr j₀) =
        bipartiteInteractionMatrix A 0 m (Sum.inl i₀) (Sum.inr j₀) * y (Sum.inr j₀) := by
      rw [bipartiteInteractionMatrix_inl_inr, hlink, mul_one]
    rw [hterm]
    have hnonneg : ∀ k : Fin na,
        0 ≤ bipartiteInteractionMatrix A 0 m (Sum.inl i₀) (Sum.inr k) * y (Sum.inr k) :=
      fun k ↦ by
        rw [bipartiteInteractionMatrix_inl_inr]
        exact mul_nonneg (mul_nonneg hm (hA.nonneg i₀ k)) (hy (Sum.inr k))
    exact Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j₀)
  rw [hleft]
  refine mul_le_mul_of_nonneg_left (by linarith) (hy (Sum.inl i₀))

private lemma lvNetField_zero_c_inr_ge {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    {i₀ : Fin np} {j₀ : Fin na} (hlink : A i₀ j₀ = 1) {m : ℝ} (hm : 0 ≤ m)
    {y : Fin np ⊕ Fin na → ℝ} (hy : ∀ k, 0 ≤ y k) :
    y (Sum.inr j₀) * (1 - y (Sum.inr j₀) + m * y (Sum.inl i₀)) ≤
      lvNetField A 0 m 1 y (Sum.inr j₀) := by
  rw [lvNetField_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hleft : m * y (Sum.inl i₀) ≤ ∑ k : Fin np,
      bipartiteInteractionMatrix A 0 m (Sum.inr j₀) (Sum.inl k) * y (Sum.inl k) := by
    have hterm : m * y (Sum.inl i₀) =
        bipartiteInteractionMatrix A 0 m (Sum.inr j₀) (Sum.inl i₀) * y (Sum.inl i₀) := by
      rw [bipartiteInteractionMatrix_inr_inl, hlink, mul_one]
    rw [hterm]
    have hnonneg : ∀ k : Fin np,
        0 ≤ bipartiteInteractionMatrix A 0 m (Sum.inr j₀) (Sum.inl k) * y (Sum.inl k) :=
      fun k ↦ by
        rw [bipartiteInteractionMatrix_inr_inl]
        exact mul_nonneg (mul_nonneg hm (hA.nonneg k j₀)) (hy (Sum.inl k))
    exact Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i₀)
  have hright : ∑ k : Fin na,
      bipartiteInteractionMatrix A 0 m (Sum.inr j₀) (Sum.inr k) * y (Sum.inr k) =
      -y (Sum.inr j₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hother : ∑ k ∈ Finset.univ.erase j₀,
        bipartiteInteractionMatrix A 0 m (Sum.inr j₀) (Sum.inr k) * y (Sum.inr k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [bipartiteInteractionMatrix_inr_inr_of_ne A 0 m (Finset.ne_of_mem_erase hk).symm,
          neg_zero, zero_mul]
    rw [bipartiteInteractionMatrix_self, hother, add_zero]
    ring
  rw [hright]
  refine mul_le_mul_of_nonneg_left (by linarith) (hy (Sum.inr j₀))

/-- **Strong mutualism blowup on `c = 0` (`m > 1`)**: if `IsMutualismAdjacency A`, `A i₀ j₀ = 1`,
`1 < m`, and `x₀ > 0` coordinatewise, then every local forward solution on `[0, T]` with
`x 0 = x₀` satisfies the finite lifetime bound
`T ≤ Real.log (1 + ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) / (2 * (m - 1)))`, and
therefore no global forward solution on `[0, ∞)` exists. -/
theorem not_exists_globalForwardODESol_zero_c_gt_one {np na : ℕ}
    {A : Matrix (Fin np) (Fin na) ℝ} (hA : IsMutualismAdjacency A)
    {i₀ : Fin np} {j₀ : Fin na} (hlink : A i₀ j₀ = 1)
    {m : ℝ} (hm : 1 < m) {x₀ : Fin np ⊕ Fin na → ℝ} (hx₀ : ∀ k, 0 < x₀ k) :
    (∀ (T : ℝ) (x : ℝ → Fin np ⊕ Fin na → ℝ), 0 ≤ T → x 0 = x₀ →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt x (lvNetField A 0 m 1 (x t)) (Set.Icc 0 T) t) →
      T ≤ Real.log (1 + ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) /
        (2 * (m - 1)))) ∧
    (¬ ∃ x : ℝ → Fin np ⊕ Fin na → ℝ, x 0 = x₀ ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt x (lvNetField A 0 m 1 (x t)) (Set.Ici 0) t) ∧
    (¬ ∃ x : ℝ → Fin np ⊕ Fin na → ℝ,
      ODE.IsGlobalForwardODESol (lvNetField A 0 m 1) Set.univ x₀ x) := by
  have hm0 : 0 ≤ m := by linarith
  have hlocal : ∀ (T : ℝ) (x : ℝ → Fin np ⊕ Fin na → ℝ), 0 ≤ T → x 0 = x₀ →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt x (lvNetField A 0 m 1 (x t)) (Set.Icc 0 T) t) →
      T ≤ Real.log (1 + ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) /
        (2 * (m - 1))) := by
    intro T x hT hx_init hx_deriv
    have hx_pos : ∀ t ∈ Set.Icc 0 T, ∀ k, 0 < x t k :=
      pos_of_hasDerivWithinAt_lvNetField_Icc A 0 m hT (fun k ↦ hx_init ▸ hx₀ k) hx_deriv
    let u : ℝ → ℝ := fun t ↦ x t (Sum.inl i₀)
    let v : ℝ → ℝ := fun t ↦ x t (Sum.inr j₀)
    let V : ℝ → ℝ := fun t ↦ (u t)⁻¹ + (v t)⁻¹ + 2 * (m - 1)
    let V' : ℝ → ℝ := fun t ↦
      -(lvNetField A 0 m 1 (x t) (Sum.inl i₀)) / u t ^ 2 +
        -(lvNetField A 0 m 1 (x t) (Sum.inr j₀)) / v t ^ 2
    have hV_deriv_Icc : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt V (V' t) (Set.Icc 0 T) t :=
      fun t ht ↦ by
        have hu_d : HasDerivWithinAt u (lvNetField A 0 m 1 (x t) (Sum.inl i₀)) (Set.Icc 0 T) t :=
          (hasDerivWithinAt_pi.mp (hx_deriv t ht)) (Sum.inl i₀)
        have hv_d : HasDerivWithinAt v (lvNetField A 0 m 1 (x t) (Sum.inr j₀)) (Set.Icc 0 T) t :=
          (hasDerivWithinAt_pi.mp (hx_deriv t ht)) (Sum.inr j₀)
        have hu_inv := hu_d.inv (hx_pos t ht (Sum.inl i₀)).ne'
        have hv_inv := hv_d.inv (hx_pos t ht (Sum.inr j₀)).ne'
        exact (hu_inv.add hv_inv).add_const (2 * (m - 1))
    have hV_cont : ContinuousOn V (Set.Icc 0 T) :=
      fun t ht ↦ (hV_deriv_Icc t ht).continuousWithinAt
    have hV_deriv_Ici : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s :=
      fun s hs ↦ (hV_deriv_Icc s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hs.2))
          fun w hw ↦ ⟨hs.1.trans hw.1, hw.2.le⟩)
    have hV_ineq : ∀ s ∈ Set.Ico 0 T, V' s ≤ -(1 : ℝ) * V s := fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
      have hus : 0 < u s := hx_pos s hsIcc (Sum.inl i₀)
      have hvs : 0 < v s := hx_pos s hsIcc (Sum.inr j₀)
      have hy_nonneg : ∀ k, 0 ≤ x s k := fun k ↦ (hx_pos s hsIcc k).le
      have hfu := lvNetField_zero_c_inl_ge hA hlink hm0 hy_nonneg
      have hfv := lvNetField_zero_c_inr_ge hA hlink hm0 hy_nonneg
      have hdiv_u : -(lvNetField A 0 m 1 (x s) (Sum.inl i₀)) / u s ^ 2 ≤
          -(u s)⁻¹ + 1 - m * (v s / u s) := by
        have hid : -(u s * (1 - u s + m * v s)) / u s ^ 2 = -(u s)⁻¹ + 1 - m * (v s / u s) := by
          field_simp [hus.ne']
          ring
        rw [← hid]
        exact div_le_div_of_nonneg_right (neg_le_neg hfu) (sq_nonneg (u s))
      have hdiv_v : -(lvNetField A 0 m 1 (x s) (Sum.inr j₀)) / v s ^ 2 ≤
          -(v s)⁻¹ + 1 - m * (u s / v s) := by
        have hid : -(v s * (1 - v s + m * u s)) / v s ^ 2 = -(v s)⁻¹ + 1 - m * (u s / v s) := by
          field_simp [hvs.ne']
          ring
        rw [← hid]
        exact div_le_div_of_nonneg_right (neg_le_neg hfv) (sq_nonneg (v s))
      have hamgm : 2 ≤ v s / u s + u s / v s := by
        have hsq : 0 ≤ (u s - v s) ^ 2 := sq_nonneg _
        have hmul : 2 * (u s * v s) ≤ v s * v s + u s * u s := by linarith
        have hpos : 0 < u s * v s := mul_pos hus hvs
        rw [div_add_div _ _ hus.ne' hvs.ne', le_div_iff₀ hpos]
        linarith
      have hm_amgm : 2 * m ≤ m * (v s / u s + u s / v s) := by nlinarith
      dsimp only [V, V']
      linarith
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv_Ici hV_ineq
      ⟨hT, le_rfl⟩
    simp only [sub_zero, one_mul] at hcomp
    have hVT_gt : 2 * (m - 1) < V T := by
      have huT := inv_pos.mpr (hx_pos T ⟨hT, le_rfl⟩ (Sum.inl i₀))
      have hvT := inv_pos.mpr (hx_pos T ⟨hT, le_rfl⟩ (Sum.inr j₀))
      dsimp only [V]
      linarith
    have hexp_mul : Real.exp T * (2 * (m - 1)) < V 0 := by
      have h1 : Real.exp T * (2 * (m - 1)) < Real.exp T * V T :=
        mul_lt_mul_of_pos_left hVT_gt (Real.exp_pos T)
      have h2 : Real.exp T * V T ≤ V 0 := by
        calc Real.exp T * V T ≤ Real.exp T * (V 0 * Real.exp (-T)) :=
              mul_le_mul_of_nonneg_left hcomp (Real.exp_pos T).le
          _ = V 0 * (Real.exp T * Real.exp (-T)) := by ring
          _ = V 0 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact h1.trans_le h2
    have h2m_pos : 0 < 2 * (m - 1) := by linarith
    have hexp_lt : Real.exp T <
        1 + ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) / (2 * (m - 1)) := by
      have hV0_eq : V 0 = ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) + 2 * (m - 1) := by
        simp [V, u, v, hx_init]
      rw [hV0_eq] at hexp_mul
      have hdiv := (lt_div_iff₀ h2m_pos).mpr hexp_mul
      rwa [add_div, div_self h2m_pos.ne', add_comm] at hdiv
    have hrhs_pos : 0 < 1 + ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) / (2 * (m - 1)) := by
      have hu0 := inv_pos.mpr (hx₀ (Sum.inl i₀))
      have hv0 := inv_pos.mpr (hx₀ (Sum.inr j₀))
      positivity
    exact ((Real.lt_log_iff_exp_lt hrhs_pos).mpr hexp_lt).le
  refine ⟨hlocal, ?_, ?_⟩
  · rintro ⟨x, hx_init, hx_deriv⟩
    let B : ℝ := Real.log (1 + ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) / (2 * (m - 1)))
    have hB_pos : 0 < B := Real.log_pos (by
      have hu0 := inv_pos.mpr (hx₀ (Sum.inl i₀))
      have hv0 := inv_pos.mpr (hx₀ (Sum.inr j₀))
      have h2m : 0 < 2 * (m - 1) := by linarith
      linarith [div_pos (add_pos hu0 hv0) h2m])
    have hle := hlocal (B + 1) x (by linarith) hx_init
      fun t ht ↦ (hx_deriv t ht.1).mono Set.Icc_subset_Ici_self
    linarith
  · rintro ⟨x, hx_glob⟩
    rw [ODE.isGlobalForwardODESol_iff] at hx_glob
    let B : ℝ := Real.log (1 + ((x₀ (Sum.inl i₀))⁻¹ + (x₀ (Sum.inr j₀))⁻¹) / (2 * (m - 1)))
    have hB_pos : 0 < B := Real.log_pos (by
      have hu0 := inv_pos.mpr (hx₀ (Sum.inl i₀))
      have hv0 := inv_pos.mpr (hx₀ (Sum.inr j₀))
      have h2m : 0 < 2 * (m - 1) := by linarith
      linarith [div_pos (add_pos hu0 hv0) h2m])
    have hle := hlocal (B + 1) x (by linarith) hx_glob.1
      fun t ht ↦ (hx_glob.2.2 t ht.1).mono Set.Icc_subset_Ici_self
    linarith

end PureMutualismEdge

end Papers.arxiv_2406_06897
