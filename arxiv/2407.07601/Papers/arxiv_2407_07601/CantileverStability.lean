module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v1),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2407_07601.KirchhoffRod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kirchhoff Cantilever Stability: Decoupling and Tangent Projection

Decoupling of `(r, n)` in the cantilever energy functional, quaternion tangent-subspace
projection `Π(q)` and projected second-variation Hessians `(P̄, C̄, Q̄, B̄)`, and the exact
tangent-projected second-variation equivalence for S. P. C. Dhanakoti, *Stability of
Cantilever-like Structures with Applications to Soft Robot Arms*, `arXiv:2407.07601v1`
(*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* `(r, n)` decoupling: `rodTotalEnergy_eq_decoupledRodEnergy`,
  `rodTotalEnergy_eq_decoupledRodEnergy_of_equilibrium`.
* Tangent subspace projection & projected second variation:
  `tangentBasisMatrix_mulVec_dot_self`, `orthogonal_tangent_proj_eq`,
  `tangent_proj_mulVec_injective`, `projected_strainHessian_eq_four_mul_diagonal`,
  `projected_strainHessian_posDef`, `rodStrainHessianQPrime_mulVec_self_eq_zero`,
  `not_posDef_rodStrainHessianQPrime`, `projected_strainHessian_ne_diagonal_unit`,
  `projectedPbar`, `projectedCbar`, `projectedQbar`, `projectedBbar`,
  `projectedPbar_isSymm`, `projectedQbar_isSymm`, `projectedBbar_isSymm`,
  `secondVariation_tangentProj_eq`, `oneTermQbar_ne_exactQbar`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`), Section 3.2
(`\label{sec:Elastic_rods_Jacobi_condition}`, lines 470–506):
* `\label{eqn:Energy_functional_}` (lines 472–476): `rodTotalEnergy_eq_decoupledRodEnergy`,
  `rodTotalEnergy_eq_decoupledRodEnergy_of_equilibrium`.
* Tangent frame projection and projected Hessians (lines 477–506):
  `tangentBasisMatrix_mulVec_dot_self`, `orthogonal_tangent_proj_eq`,
  `projected_strainHessian_eq_four_mul_diagonal`, `projected_strainHessian_posDef`,
  `secondVariation_tangentProj_eq`.

## Formalization Notes

* Factor `4` in `(Π(q))ᵀ L_{q'q'} Π(q) = 4 diag(K₁, K₂, K₃)` vs `diag(K₁, K₂, K₃)` in
  `Arxiv.tex` line 499 (`projected_strainHessian_eq_four_mul_diagonal`,
  `projected_strainHessian_ne_diagonal_unit`).
* Full four-term `Q̄ = (Π')ᵀ L_{q'q'} Π' + (Π')ᵀ L_{qq'}ᵀ Π + Πᵀ L_{qq'} Π' + Πᵀ L_{qq} Π` vs
  one-term printed `(Π')ᵀ L_{q'q'} Π'` in `Arxiv.tex` line 493 (`projectedQbar`,
  `oneTermQbar_ne_exactQbar`).
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped ContDiff Interval Matrix.Norms.Elementwise

namespace Papers.arxiv_2407_07601

/-! ### 1. Position and Force Decoupling `(r, n)` in the Energy Functional -/

section Decoupling

private lemma rodTotalEnergy_eq_decoupledRodEnergy_aux {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) {r : ℝ → Fin 3 → ℝ} {q : ℝ → Fin 4 → ℝ}
    (hr0 : r 0 = 0)
    (hr_hd : ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt r (director 2 (q s)) (Icc 0 l) s)
    (hFd : ContinuousOn (fun s ↦ F ⬝ᵥ director 2 (q s)) (Icc 0 l))
    (hW : IntervalIntegrable
      (fun s ↦ linearStrainEnergy K uHat (fun j ↦ quatStrain j (q s) (derivWithin q (Icc 0 l) s))
        s) volume 0 l) :
    rodTotalEnergy K uHat F Δ l r q = decoupledRodEnergy K uHat F Δ l q := by
  have hr_cont : ContinuousOn r (Icc 0 l) := fun s hs ↦ (hr_hd s hs).continuousWithinAt
  have hFd_cont : ContinuousOn (fun s ↦ F ⬝ᵥ r s) (Icc 0 l) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hr_cont) i)
  have hFr_deriv : ∀ s ∈ Ioo (0 : ℝ) l,
      HasDerivAt (fun τ ↦ F ⬝ᵥ r τ) (F ⬝ᵥ director 2 (q s)) s := fun s hs ↦ by
    have hr_at : HasDerivAt r (director 2 (q s)) s :=
      (hr_hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact HasDerivAt.fun_sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        s hr_at).const_mul (F i)
  have hFr_eq : ∫ s in (0 : ℝ)..l, (F ⬝ᵥ director 2 (q s)) = F ⬝ᵥ r l := by
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hFd_cont hFr_deriv
      (hFd.intervalIntegrable_of_Icc hl.le)
    rw [hr0, dotProduct_zero, sub_zero] at hibp
    exact hibp
  rw [rodTotalEnergy_def, decoupledRodEnergy_def, tipPotential_apply]
  simp only [decoupledRodLagrangian_apply]
  rw [intervalIntegral.integral_sub hW (hFd.intervalIntegrable_of_Icc hl.le),
    hFr_eq, dotProduct_add]
  ring

/-- Eliminating `r` via `r(0) = 0` and `r'(s) = d₃(q(s))` reduces `rodTotalEnergy` to
`decoupledRodEnergy` on `[0, l]`. -/
theorem rodTotalEnergy_eq_decoupledRodEnergy {K uHat : ℝ → Fin 3 → ℝ} {F Δ : Fin 3 → ℝ}
    {l : ℝ} (hl : 0 < l) {r : ℝ → Fin 3 → ℝ} {q : ℝ → Fin 4 → ℝ}
    (hr : ContDiffOn ℝ 1 r (Icc 0 l)) (hr0 : r 0 = 0)
    (hrd : ∀ s ∈ Icc (0 : ℝ) l, derivWithin r (Icc 0 l) s = director 2 (q s))
    (hFd : ContinuousOn (fun s ↦ F ⬝ᵥ director 2 (q s)) (Icc 0 l))
    (hW : IntervalIntegrable
      (fun s ↦ linearStrainEnergy K uHat (fun j ↦ quatStrain j (q s) (derivWithin q (Icc 0 l) s))
        s) volume 0 l) :
    rodTotalEnergy K uHat F Δ l r q = decoupledRodEnergy K uHat F Δ l q :=
  rodTotalEnergy_eq_decoupledRodEnergy_aux hl hr0
    (fun s hs ↦ by
      rw [← hrd s hs]
      exact (hr.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
    hFd hW

/-- Along any Hamiltonian rod equilibrium satisfying the clamped and natural boundary conditions
with unit initial quaternion `q₀ · q₀ = 1`, `n(s) = F` identically and `rodTotalEnergy` coincides
with `decoupledRodEnergy`. -/
theorem rodTotalEnergy_eq_decoupledRodEnergy_of_equilibrium {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) {q₀ : Fin 4 → ℝ} (hq₀ : q₀ ⬝ᵥ q₀ = 1)
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hcl : SatisfiesRodClampedBC q₀ r q) (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hW : IntervalIntegrable
      (fun s ↦ linearStrainEnergy K uHat (fun j ↦ quatStrain j (q s) (derivWithin q (Icc 0 l) s))
        s) volume 0 l) :
    (∀ s ∈ Icc (0 : ℝ) l, n s = F) ∧
      rodTotalEnergy K uHat F Δ l r q = decoupledRodEnergy K uHat F Δ l q := by
  have hcl' := satisfiesRodClampedBC_iff.1 hcl
  have heq' := heq; rw [isRodHamiltonianEquilibriumOn_def] at heq'
  obtain ⟨hrt, _, hqt, _⟩ := heq'
  have hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1 := fun s hs ↦ by
    rw [quat_norm_sq_eq_of_isRodHamiltonianEquilibriumOn hl heq hs, hcl'.2, hq₀]
  have hrd : ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt r (director 2 (q s)) (Icc 0 l) s :=
    fun s hs ↦ by
      rw [director_eq_directorPoly_of_unit 2 (hunit s hs)]
      exact hrt s hs
  have hq_cont : ContinuousOn q (Icc 0 l) := fun s hs ↦ (hqt s hs).continuousWithinAt
  have hpoly_cont : Continuous (directorPoly 2) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasFDerivAt_directorPoly_two x).continuousAt
  have hdir_cont : ContinuousOn (fun s ↦ director 2 (q s)) (Icc 0 l) :=
    (hpoly_cont.comp_continuousOn hq_cont).congr fun s hs ↦
      director_eq_directorPoly_of_unit 2 (hunit s hs)
  have hFd : ContinuousOn (fun s ↦ F ⬝ᵥ director 2 (q s)) (Icc 0 l) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hdir_cont) i)
  exact ⟨fun s hs ↦ internalForce_eq_tipLoad_of_equilibrium hl heq hnat hs,
    rodTotalEnergy_eq_decoupledRodEnergy_aux hl hcl'.1 hrd hFd hW⟩

end Decoupling

/-! ### 2. Tangent Subspace Projection and Projected Second Variation -/

section TangentProjection

/-- Every vector `Π(q) *ᵥ Λ` in the image of `tangentBasisMatrix q` is orthogonal to `q`. -/
@[simp]
theorem tangentBasisMatrix_mulVec_dot_self (q : Fin 4 → ℝ) (Λ : Fin 3 → ℝ) :
    q ⬝ᵥ (tangentBasisMatrix q *ᵥ Λ) = 0 := by
  have h : tangentBasisMatrix q *ᵥ Λ = ∑ j : Fin 3, Λ j • (quatGen j *ᵥ q) := by
    ext i
    simp [mulVec, dotProduct, tangentBasisMatrix_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  rw [h, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [dotProduct_smul, dot_quatGen_self, smul_zero]

/-- On the unit sphere `q · q = 1`, `Π(q) (Π(q)ᵀ δq) = δq` for every tangent perturbation
`δq` satisfying `q · δq = 0`. -/
theorem orthogonal_tangent_proj_eq {q δq : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1) (hdq : q ⬝ᵥ δq = 0) :
    tangentBasisMatrix q *ᵥ ((tangentBasisMatrix q)ᵀ *ᵥ δq) = δq := by
  have hdec := orthogonal_decomp_unit_quat hq δq
  rw [hdq, zero_smul, zero_add] at hdec
  calc tangentBasisMatrix q *ᵥ ((tangentBasisMatrix q)ᵀ *ᵥ δq)
      = ∑ j : Fin 3, (((tangentBasisMatrix q)ᵀ *ᵥ δq) j) • (quatGen j *ᵥ q) := by
          ext i
          simp [mulVec, dotProduct, tangentBasisMatrix_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, mul_comm]
    _ = ∑ j : Fin 3, ((quatGen j *ᵥ q) ⬝ᵥ δq) • (quatGen j *ᵥ q) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; simp [mulVec, dotProduct, tangentBasisMatrix_apply]
    _ = δq := hdec

/-- For a unit quaternion `q · q = 1`, the tangent projection `Λ ↦ Π(q) *ᵥ Λ` is injective. -/
theorem tangent_proj_mulVec_injective {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1) :
    Function.Injective (fun Λ : Fin 3 → ℝ ↦ tangentBasisMatrix q *ᵥ Λ) := by
  intro Λ₁ Λ₂ h
  have h' := congrArg ((tangentBasisMatrix q)ᵀ *ᵥ ·) h
  simpa only [Matrix.mulVec_mulVec, tangentBasisMatrix_transpose_mul_self_of_unit hq,
    one_mulVec] using h'

/-- On `q · q = 1`, the projected Hessian `Π(q)ᵀ L_{q'q'} Π(q)` equals `4 • diag(K(s))`. -/
theorem projected_strainHessian_eq_four_mul_diagonal (K : ℝ → Fin 3 → ℝ) {q : Fin 4 → ℝ}
    (hq : q ⬝ᵥ q = 1) (s : ℝ) :
    (tangentBasisMatrix q)ᵀ * rodStrainHessianQPrime K q s * tangentBasisMatrix q =
      (4 : ℝ) • Matrix.diagonal (K s) := by
  ext i k
  rw [Matrix.mul_apply]
  have h1 : ∑ x : Fin 4,
      ((tangentBasisMatrix q)ᵀ * rodStrainHessianQPrime K q s) i x * tangentBasisMatrix q x k =
      ∑ j : Fin 3, (4 * K s j) *
        (((quatGen i *ᵥ q) ⬝ᵥ (quatGen j *ᵥ q)) *
          ((quatGen j *ᵥ q) ⬝ᵥ (quatGen k *ᵥ q))) := by
    calc ∑ x : Fin 4,
        ((tangentBasisMatrix q)ᵀ * rodStrainHessianQPrime K q s) i x * tangentBasisMatrix q x k
        = ∑ x : Fin 4, ∑ a : Fin 4, ∑ j : Fin 3,
            4 * K s j * (quatGen i *ᵥ q) a * (quatGen j *ᵥ q) a *
              (quatGen j *ᵥ q) x * (quatGen k *ᵥ q) x := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, tangentBasisMatrix_apply,
            rodStrainHessianQPrime_apply, hq, one_pow, div_one, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin 3, ∑ a : Fin 4, ∑ x : Fin 4,
            4 * K s j * (quatGen i *ᵥ q) a * (quatGen j *ᵥ q) a *
              (quatGen j *ᵥ q) x * (quatGen k *ᵥ q) x := by
          rw [Finset.sum_comm]
          exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ j : Fin 3, (4 * K s j) *
            (((quatGen i *ᵥ q) ⬝ᵥ (quatGen j *ᵥ q)) *
              ((quatGen j *ᵥ q) ⬝ᵥ (quatGen k *ᵥ q))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dotProduct, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1]
  simp only [quatGen_mulVec_dot_quatGen_mulVec, hq]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- On `q · q = 1` with positive stiffnesses `∀ i, 0 < K s i`, the projected `3 × 3` Hessian
`Π(q)ᵀ L_{q'q'} Π(q)` is strictly positive definite (Legendre's strengthened condition). -/
theorem projected_strainHessian_posDef (K : ℝ → Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ⬝ᵥ q = 1)
    (s : ℝ) (hK : ∀ i : Fin 3, 0 < K s i) :
    ((tangentBasisMatrix q)ᵀ * rodStrainHessianQPrime K q s * tangentBasisMatrix q).PosDef := by
  rw [projected_strainHessian_eq_four_mul_diagonal K hq s]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; simp [Matrix.diagonal_apply]; by_cases hij : i = j <;> simp [hij, eq_comm]
  · rw [Matrix.smul_mulVec]
    simp only [star_trivial, dotProduct, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h; exact hx (by ext i; fin_cases i <;> tauto)
    rcases hne with h | h | h <;>
      nlinarith [mul_self_pos.mpr h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        hK 0, hK 1, hK 2]

/-- The radial vector `q` always lies in the kernel of the unprojected `4 × 4` Hessian
`rodStrainHessianQPrime K q s`. -/
theorem rodStrainHessianQPrime_mulVec_self_eq_zero (K : ℝ → Fin 3 → ℝ) (q : Fin 4 → ℝ) (s : ℝ) :
    rodStrainHessianQPrime K q s *ᵥ q = 0 := by
  ext a
  change (∑ b : Fin 4, rodStrainHessianQPrime K q s a b * q b) = 0
  simp_rw [rodStrainHessianQPrime_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hd : (∑ b : Fin 4,
      (4 / (q ⬝ᵥ q) ^ 2 * K s j * (quatGen j *ᵥ q) a * (quatGen j *ᵥ q) b) * q b) =
      (4 / (q ⬝ᵥ q) ^ 2 * K s j * (quatGen j *ᵥ q) a) * (q ⬝ᵥ (quatGen j *ᵥ q)) := by
    simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hd, dot_quatGen_self, mul_zero]

/-- Whenever `q ≠ 0`, the unprojected `4 × 4` Hessian `rodStrainHessianQPrime K q s` fails to be
positive definite (it is only positive semidefinite due to the radial null direction `q`). -/
theorem not_posDef_rodStrainHessianQPrime (K : ℝ → Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0)
    (s : ℝ) : ¬ (rodStrainHessianQPrime K q s).PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos hq
  rw [rodStrainHessianQPrime_mulVec_self_eq_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit counterexample showing the factor `4` discrepancy vs `Arxiv.tex` line 499: at
`K ≡ 1` and `q = ![0, 0, 0, 1]`, the projected Hessian equals `4 • I₃ ≠ diag(1, 1, 1)`. -/
theorem projected_strainHessian_ne_diagonal_unit :
    let K : ℝ → Fin 3 → ℝ := fun _ _ ↦ 1
    let q : Fin 4 → ℝ := ![0, 0, 0, 1]
    q ⬝ᵥ q = 1 ∧
      (tangentBasisMatrix q)ᵀ * rodStrainHessianQPrime K q 0 * tangentBasisMatrix q ≠
        Matrix.diagonal (K 0) := by
  intro K q
  have hq : q ⬝ᵥ q = 1 := by simp [q, dotProduct, Fin.sum_univ_four]
  refine ⟨hq, fun heq ↦ ?_⟩
  rw [projected_strainHessian_eq_four_mul_diagonal K hq 0] at heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [K] at h00

/-- Projected velocity-Hessian `P̄(s) = Π(s)ᵀ P(s) Π(s)` in tangent coordinates `Λ`. -/
def projectedPbar (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ) (P : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Proj s)ᵀ * P s * Proj s

theorem projectedPbar_def (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ) (P : ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (s : ℝ) : projectedPbar Proj P s = (Proj s)ᵀ * P s * Proj s := by rfl

/-- Projected mixed-Hessian `C̄(s) = (Π'(s))ᵀ P(s) Π(s) + Π(s)ᵀ C(s) Π(s)` under `δq = Π Λ`. -/
def projectedCbar (l : ℝ) (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ)
    (P C : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (derivWithin Proj (Icc 0 l) s)ᵀ * P s * Proj s + (Proj s)ᵀ * C s * Proj s

theorem projectedCbar_def (l : ℝ) (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ)
    (P C : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    projectedCbar l Proj P C s =
      (derivWithin Proj (Icc 0 l) s)ᵀ * P s * Proj s + (Proj s)ᵀ * C s * Proj s := by
  rfl

/-- Projected potential-Hessian
`Q̄(s) = (Π')ᵀ P Π' + (Π')ᵀ Cᵀ Π + Πᵀ C Π' + Πᵀ Q Π` under `δq = Π Λ`. -/
def projectedQbar (l : ℝ) (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ)
    (P C Q : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Proj' := derivWithin Proj (Icc 0 l) s
  Proj'ᵀ * P s * Proj' + Proj'ᵀ * (C s)ᵀ * Proj s +
    (Proj s)ᵀ * C s * Proj' + (Proj s)ᵀ * Q s * Proj s

theorem projectedQbar_def (l : ℝ) (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ)
    (P C Q : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    projectedQbar l Proj P C Q s =
      (derivWithin Proj (Icc 0 l) s)ᵀ * P s * derivWithin Proj (Icc 0 l) s +
        (derivWithin Proj (Icc 0 l) s)ᵀ * (C s)ᵀ * Proj s +
        (Proj s)ᵀ * C s * derivWithin Proj (Icc 0 l) s + (Proj s)ᵀ * Q s * Proj s := by rfl

/-- Projected terminal boundary Hessian `B̄ = Π(l)ᵀ B Π(l)`. -/
def projectedBbar (Proj_l : Matrix (Fin 4) (Fin 3) ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Proj_lᵀ * B * Proj_l

theorem projectedBbar_def (Proj_l : Matrix (Fin 4) (Fin 3) ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ) :
    projectedBbar Proj_l B = Proj_lᵀ * B * Proj_l := by rfl

/-- Symmetry of `projectedPbar` when `P(s)` is symmetric. -/
theorem projectedPbar_isSymm (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ)
    {P : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ} (hP : (P s).IsSymm) :
    (projectedPbar Proj P s).IsSymm := by
  rw [Matrix.IsSymm, projectedPbar_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]

/-- Symmetry of `projectedQbar` when `P(s)` and `Q(s)` are symmetric. -/
theorem projectedQbar_isSymm (l : ℝ) (Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ)
    {P C Q : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ} (hP : (P s).IsSymm) (hQ : (Q s).IsSymm) :
    (projectedQbar l Proj P C Q s).IsSymm := by
  rw [Matrix.IsSymm, projectedQbar_def]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hQ.eq,
    Matrix.mul_assoc]
  abel

/-- Symmetry of `projectedBbar` when `B` is symmetric. -/
theorem projectedBbar_isSymm (Proj_l : Matrix (Fin 4) (Fin 3) ℝ) {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B.IsSymm) : (projectedBbar Proj_l B).IsSymm := by
  rw [Matrix.IsSymm, projectedBbar_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hB.eq, Matrix.mul_assoc]

private lemma hasDerivWithinAt_mat_mulVec {m n : Type*} [Finite m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {x : ℝ → n → ℝ} {x' : n → ℝ}
    {S : Set ℝ} {s : ℝ} (hA : HasDerivWithinAt A A' S s) (hx : HasDerivWithinAt x x' S s) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ x τ) (A' *ᵥ x s + A s *ᵥ x') S s := by
  have : Fintype m := Fintype.ofFinite m
  have hAij : ∀ i j, HasDerivWithinAt (fun τ ↦ A τ i j) (A' i j) S s := fun i j ↦
    HasFDerivAt.comp_hasDerivWithinAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt
      (HasFDerivAt.comp_hasDerivWithinAt s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ n → ℝ) i).hasFDerivAt hA)
  have hxj : ∀ j, HasDerivWithinAt (fun τ ↦ x τ j) (x' j) S s := fun j ↦
    HasFDerivAt.comp_hasDerivWithinAt s
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt hx
  refine hasDerivWithinAt_pi.2 fun i ↦ ?_
  simpa only [mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    (HasDerivWithinAt.fun_sum fun j _ ↦ (hAij i j).mul (hxj j) :
      HasDerivWithinAt (fun τ ↦ ∑ j : n, A τ i j * x τ j)
        (∑ j : n, (A' i j * x s j + A s i j * x' j)) S s)

private lemma dot_mat_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) : u ⬝ᵥ (Aᵀ *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact tangent-subspace projection of the second variation quadratic functional: substituting
`δq(s) = Π(s) *ᵥ Λ(s)` with `δq'(s) = Π'(s) Λ(s) + Π(s) Λ'(s)` gives
`secondVariation l P C Q B δq = secondVariation l P̄ C̄ Q̄ B̄ Λ` whenever `P(s)` is symmetric. -/
theorem secondVariation_tangentProj_eq {l : ℝ} (hl : 0 < l)
    {Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ} (hProj : ContDiffOn ℝ 1 Proj (Icc 0 l))
    {P C Q : ℝ → Matrix (Fin 4) (Fin 4) ℝ} (hP_symm : ∀ s ∈ Icc (0 : ℝ) l, (P s).IsSymm)
    (B : Matrix (Fin 4) (Fin 4) ℝ) {Λ : ℝ → Fin 3 → ℝ} (hΛ : ContDiffOn ℝ 1 Λ (Icc 0 l)) :
    secondVariation l P C Q B (fun s ↦ Proj s *ᵥ Λ s) =
      secondVariation l (projectedPbar Proj P) (projectedCbar l Proj P C)
        (projectedQbar l Proj P C Q) (projectedBbar (Proj l) B) Λ := by
  have hud := uniqueDiffOn_Icc hl
  rw [secondVariation_def, secondVariation_def]
  have hbdy : (B *ᵥ (Proj l *ᵥ Λ l)) ⬝ᵥ (Proj l *ᵥ Λ l) =
      (projectedBbar (Proj l) B *ᵥ Λ l) ⬝ᵥ Λ l := by
    rw [projectedBbar_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm _ (Proj l *ᵥ Λ l), ← dot_mat_mulVec_transpose, dotProduct_comm]
  rw [hbdy]
  congr 1; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hl.le] at hs
  have hderiv : derivWithin (fun τ ↦ Proj τ *ᵥ Λ τ) (Icc 0 l) s =
      derivWithin Proj (Icc 0 l) s *ᵥ Λ s + Proj s *ᵥ derivWithin Λ (Icc 0 l) s :=
    (hasDerivWithinAt_mat_mulVec ((hProj.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      ((hΛ.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).derivWithin (hud s hs)
  simp only [secondVariationIntegrand_apply, hderiv]
  have hPs : (P s)ᵀ = P s := (hP_symm s hs).eq
  have hCT : (projectedCbar l Proj P C s)ᵀ =
      (Proj s)ᵀ * P s * derivWithin Proj (Icc 0 l) s + (Proj s)ᵀ * (C s)ᵀ * Proj s := by
    simp only [projectedCbar_def, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hPs, Matrix.mul_assoc]
  rw [projectedPbar_def, hCT, projectedCbar_def, projectedQbar_def]
  set Projs := Proj s; set Proj' := derivWithin Proj (Icc 0 l) s
  set u := Λ s; set u' := derivWithin Λ (Icc 0 l) s
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have t1 : (Proj' *ᵥ u) ⬝ᵥ (P s *ᵥ (Projs *ᵥ u')) = u ⬝ᵥ (Proj'ᵀ *ᵥ (P s *ᵥ (Projs *ᵥ u'))) := by
    rw [dot_mat_mulVec_transpose]
  have t2 : (Projs *ᵥ u') ⬝ᵥ (P s *ᵥ (Proj' *ᵥ u)) = u' ⬝ᵥ (Projsᵀ *ᵥ (P s *ᵥ (Proj' *ᵥ u))) := by
    rw [dot_mat_mulVec_transpose]
  have t3 : (Proj' *ᵥ u) ⬝ᵥ (P s *ᵥ (Proj' *ᵥ u)) = u ⬝ᵥ (Proj'ᵀ *ᵥ (P s *ᵥ (Proj' *ᵥ u))) := by
    rw [dot_mat_mulVec_transpose]
  have t4 : (Projs *ᵥ u') ⬝ᵥ (P s *ᵥ (Projs *ᵥ u')) = u' ⬝ᵥ (Projsᵀ *ᵥ (P s *ᵥ (Projs *ᵥ u'))) := by
    rw [dot_mat_mulVec_transpose]
  have t5 : (Projs *ᵥ u) ⬝ᵥ (C s *ᵥ (Proj' *ᵥ u)) = u ⬝ᵥ (Projsᵀ *ᵥ (C s *ᵥ (Proj' *ᵥ u))) := by
    rw [dot_mat_mulVec_transpose]
  have t6 : (Projs *ᵥ u) ⬝ᵥ (C s *ᵥ (Projs *ᵥ u')) = u ⬝ᵥ (Projsᵀ *ᵥ (C s *ᵥ (Projs *ᵥ u'))) := by
    rw [dot_mat_mulVec_transpose]
  have t7 : (Proj' *ᵥ u) ⬝ᵥ ((C s)ᵀ *ᵥ (Projs *ᵥ u)) =
      u ⬝ᵥ (Proj'ᵀ *ᵥ ((C s)ᵀ *ᵥ (Projs *ᵥ u))) :=
    (dot_mat_mulVec_transpose Proj' u ((C s)ᵀ *ᵥ (Projs *ᵥ u))).symm
  have t8 : (Projs *ᵥ u') ⬝ᵥ ((C s)ᵀ *ᵥ (Projs *ᵥ u)) =
      u' ⬝ᵥ (Projsᵀ *ᵥ ((C s)ᵀ *ᵥ (Projs *ᵥ u))) :=
    (dot_mat_mulVec_transpose Projs u' ((C s)ᵀ *ᵥ (Projs *ᵥ u))).symm
  have t9 : (Projs *ᵥ u) ⬝ᵥ (Q s *ᵥ (Projs *ᵥ u)) = u ⬝ᵥ (Projsᵀ *ᵥ (Q s *ᵥ (Projs *ᵥ u))) := by
    rw [dot_mat_mulVec_transpose]
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
  ring

/-- Counterexample to the single-term printed `Q̄ = (Π')ᵀ L_{q'q'} Π'` formula (`Arxiv.tex`
line 493): along the constant straight reference curve `q(s) ≡ [0, 0, 0, 1]`, `Π'(s) = 0` so the
one-term expression vanishes identically, whereas `projectedQbar` retains `Πᵀ L_{qq} Π ≠ 0`. -/
theorem oneTermQbar_ne_exactQbar :
    let q : ℝ → Fin 4 → ℝ := fun _ ↦ ![0, 0, 0, 1]
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime (fun _ _ ↦ 1) (q s) s
    let Q : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ Matrix.diagonal ![4, 4, 0, 0]
    (derivWithin Proj (Icc 0 1) 0)ᵀ * P 0 * derivWithin Proj (Icc 0 1) 0 ≠
      projectedQbar 1 Proj P 0 Q 0 := by
  intro q Proj P Q heq
  have hd : derivWithin Proj (Icc 0 1) 0 = 0 :=
    congrFun (derivWithin_const (Icc (0 : ℝ) 1) (tangentBasisMatrix ![0, 0, 0, 1])) 0
  simp only [projectedQbar_def, hd, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
    zero_add] at heq
  have h00 := congrFun (congrFun heq.symm 0) 0
  simp [Proj, q, Q, Matrix.mul_apply, tangentBasisMatrix_apply, quatGen_zero_def, Fin.sum_univ_four]
    at h00

end TangentProjection

end Papers.arxiv_2407_07601
