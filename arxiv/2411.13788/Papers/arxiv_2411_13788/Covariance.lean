module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Flow, Controllability Covariances, Dilation Scaling, and Positive Definiteness

Nilpotent exponential flow $E(t) = \exp(-t B^*)$, controllability covariances
$\mathcal{C}(t) = \int_0^t E(s) A E(s)^* \, ds$ and
$\mathcal{C}_{\mathrm{fwd}}(t) = \int_0^t E(-s) A E(-s)^* \, ds$, Lanconelli–Polidoro
quadratic identities, homogeneous dilation $\delta_\lambda$, synchronous coupling direction flow,
and strict positive definiteness of $\mathcal{C}(t)$ and $\mathcal{C}_{\mathrm{fwd}}(t)$ for
Bin Qian and Beibei Zhang, *Gradient bounds and Liouville property for a class of hypoelliptic
diffusion via coupling* (`arXiv:2411.13788`, `main.tex`).

## Main declarations

- `kolmogorovExp`, `kolmogorovExp_add`, `kolmogorovExp_eq_sum_range`, `det_kolmogorovExp`,
  `hasDerivAt_kolmogorovExp_neg_apply`: nilpotent flow $E(t) = \exp(-t B^*)$.
- `kolmogorovCouplingDir`, `kolmogorovExp_neg_kolmogorovCouplingDir`: synchronous coupling
  initial perturbation direction and its exact time evolution under $E(-t)$.
- `inner_kolmogorovExp_neg_diffMatrix_eq`, `inner_kolmogorovExp_diffMatrix_eq`:
  Lanconelli–Polidoro quadratic identities (`\eqref{iden}`).
- `kolmogorovCov`, `kolmogorovForwardCov`, `kolmogorovForwardCov_eq_conj`,
  `kolmogorovForwardCov_add`, `inner_kolmogorovForwardCov_eq_block_sum`,
  `inner_kolmogorovCov_eq_block_sum`: covariances, cocycle law, and block expansions.
- `kolmogorovDilation`, `kolmogorovCov_eq_kolmogorovDilation_conj`,
  `posDef_kolmogorovForwardCov`, `posDef_kolmogorovCov`: dilation scaling (`\eqref{scaling}`)
  and strict positive definiteness for $t > 0$.

## Source correspondence

- `main.tex`:
  - §1, lines 97–101: `kolmogorovExp`, `kolmogorovCov`, `kolmogorovForwardCov`,
    `posDef_kolmogorovCov`, `posDef_kolmogorovForwardCov`.
  - §2.2, lines 287–291 & 353–355:
    `kolmogorovCouplingDir`, `kolmogorovExp_neg_kolmogorovCouplingDir`,
    `inner_kolmogorovExp_neg_diffMatrix_eq`.
  - §3, lines 479–487 & 596–602: `inner_kolmogorovForwardCov_eq_block_sum`,
    `inner_kolmogorovCov_eq_block_sum`, `kolmogorovDilation`,
    `kolmogorovCov_eq_kolmogorovDilation_conj`.

## Formalization Notes

- **Erratum 1 (`\eqref{ABM}` vs `\eqref{C-M}`, lines 91 and 101)**: Line 91 assumes only
  positive semidefiniteness of $A_0$, whereas line 101 asserts $\mathcal{C}(t) > 0$ is positive
  definite for $t > 0$ (and line 107 inverts $\mathcal{C}(t)$). Matching Lanconelli–Polidoro
  (1994), `posDef_kolmogorovCov` and `posDef_kolmogorovForwardCov` assume `A₀.PosDef`, while
  algebraic identities hold for symmetric/semidefinite $A_0$. See
  `Papers/arxiv_2411_13788/README.md` and `Papers/arxiv_2411_13788/Errata.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators Matrix.Norms.Operator InnerProductSpace

namespace Papers.arxiv_2411_13788

section CovarianceAndDilation

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
  (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)

private lemma inner_toEuclideanLin_transpose_right {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₁) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
  change dotProduct y.ofLp (M.mulVec x.ofLp) = dotProduct (Mᵀ.mulVec y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-! ### 1. Matrix Exponential Flow $E(t) = \exp(-t B^*)$ -/

/-- Matrix exponential flow $E(t) = \exp(-t B^*)$ on `KolmogorovIndex m`. -/
noncomputable def kolmogorovExp (t : ℝ) : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
  NormedSpace.exp ((-t) • (kolmogorovDriftMatrix B)ᵀ)

lemma kolmogorovExp_def (t : ℝ) :
    kolmogorovExp B t = NormedSpace.exp ((-t) • (kolmogorovDriftMatrix B)ᵀ) := by rfl

@[simp, grind =] lemma kolmogorovExp_zero : kolmogorovExp B 0 = 1 := by simp [kolmogorovExp]

/-- One-parameter group law $E(s + t) = E(s) E(t)$. -/
theorem kolmogorovExp_add (s t : ℝ) :
    kolmogorovExp B (s + t) = kolmogorovExp B s * kolmogorovExp B t := by
  rw [kolmogorovExp_def, neg_add, add_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left (-s) |>.smul_right (-t)),
    ← kolmogorovExp_def, ← kolmogorovExp_def]

@[simp] lemma kolmogorovExp_neg_mul (t : ℝ) : kolmogorovExp B (-t) * kolmogorovExp B t = 1 := by
  rw [← kolmogorovExp_add, neg_add_cancel, kolmogorovExp_zero]

@[simp] lemma mul_kolmogorovExp_neg (t : ℝ) : kolmogorovExp B t * kolmogorovExp B (-t) = 1 := by
  rw [← kolmogorovExp_add, add_neg_cancel, kolmogorovExp_zero]

@[simp] lemma inv_kolmogorovExp (t : ℝ) : (kolmogorovExp B t)⁻¹ = kolmogorovExp B (-t) :=
  Matrix.inv_eq_right_inv (mul_kolmogorovExp_neg B t)

lemma isUnit_kolmogorovExp (t : ℝ) : IsUnit (kolmogorovExp B t) := Matrix.isUnit_exp _

lemma kolmogorovExp_transpose (t : ℝ) :
    (kolmogorovExp B t)ᵀ = NormedSpace.exp ((-t) • kolmogorovDriftMatrix B) := by
  rw [kolmogorovExp_def, ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]

/-- Exact finite nilpotent expansion $E(t) = \sum_{n=0}^r \frac{(-t)^n}{n!} (B^*)^n$. -/
theorem kolmogorovExp_eq_sum_range (t : ℝ) :
    kolmogorovExp B t = ∑ n ∈ Finset.range (r + 1),
      ((-t) ^ n / (n.factorial : ℝ)) • ((kolmogorovDriftMatrix B)ᵀ) ^ n := by
  rw [kolmogorovExp_def, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range (r + 1))]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_pow, smul_smul, div_eq_inv_mul]
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    rw [smul_pow, ← Matrix.transpose_pow, kolmogorovDriftMatrix_pow_eq_zero_of_le B hn,
      Matrix.transpose_zero, smul_zero, smul_zero]

/-- Exact finite nilpotent expansion $E(t)^* = \sum_{n=0}^r \frac{(-t)^n}{n!} B^n$. -/
theorem kolmogorovExp_transpose_eq_sum_range (t : ℝ) :
    (kolmogorovExp B t)ᵀ = ∑ n ∈ Finset.range (r + 1),
      ((-t) ^ n / (n.factorial : ℝ)) • (kolmogorovDriftMatrix B) ^ n := by
  rw [kolmogorovExp_eq_sum_range, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [Matrix.transpose_smul, ← Matrix.transpose_pow, Matrix.transpose_transpose]

lemma continuous_kolmogorovExp : Continuous (kolmogorovExp B) := by
  rw [funext (kolmogorovExp_eq_sum_range B)]; fun_prop

/-- Commutation $E(t) B^* = B^* E(t)$. -/
theorem kolmogorovExp_mul_driftMatrix_transpose (t : ℝ) :
    kolmogorovExp B t * (kolmogorovDriftMatrix B)ᵀ =
      (kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B t := by
  rw [kolmogorovExp_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']

/-- Entrywise derivative $\frac{d}{dt} (E(-t))_{ij} = (B^* E(-t))_{ij}$. -/
theorem hasDerivAt_kolmogorovExp_neg_apply (t : ℝ) (idx₁ idx₂ : KolmogorovIndex m) :
    HasDerivAt (fun s : ℝ ↦ kolmogorovExp B (-s) idx₁ idx₂)
      (((kolmogorovDriftMatrix B)ᵀ * kolmogorovExp B (-t)) idx₁ idx₂) t := by
  have hfun : (fun s : ℝ ↦ kolmogorovExp B (-s) idx₁ idx₂) = fun s ↦
      ∑ n ∈ Finset.range (r + 1),
        (s ^ n / (n.factorial : ℝ)) * (((kolmogorovDriftMatrix B)ᵀ) ^ n) idx₁ idx₂ :=
    funext fun s ↦ by
      rw [kolmogorovExp_eq_sum_range, neg_neg]
      simp [Matrix.sum_apply]
  rw [hfun]
  let c (n : ℕ) : ℝ := if n = 0 then 0 else t ^ (n - 1) / ((n - 1).factorial : ℝ)
  have hterm (n : ℕ) : HasDerivAt
      (fun s : ℝ ↦ (s ^ n / (n.factorial : ℝ)) * (((kolmogorovDriftMatrix B)ᵀ) ^ n) idx₁ idx₂)
      (c n * (((kolmogorovDriftMatrix B)ᵀ) ^ n) idx₁ idx₂) t := by
    cases n with
    | zero => simpa [c] using hasDerivAt_const t _
    | succ k =>
      have hc : c (k + 1) = t ^ k / (k.factorial : ℝ) := by simp [c]
      rw [hc]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / ((k + 1).factorial : ℝ))
          (t ^ k / (k.factorial : ℝ)) t := by
        have hp := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
        refine hp.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      exact hd.mul_const _
  refine (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range (r + 1)) ↦ hterm n).congr_deriv ?_
  rw [kolmogorovExp_eq_sum_range, neg_neg, Matrix.mul_sum, Matrix.sum_apply,
    Finset.sum_range_succ']
  simp only [c, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, Matrix.mul_smul, ← pow_succ',
    kolmogorovDriftMatrix_transpose_pow_succ_eq_zero, smul_zero, Matrix.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, ← pow_succ', Matrix.smul_apply, smul_eq_mul]

/-- Unimodularity $\det E(t) = 1$ of the nilpotent exponential flow. -/
@[simp] theorem det_kolmogorovExp (t : ℝ) : (kolmogorovExp B t).det = 1 := by
  let b : KolmogorovIndex m → Fin (r + 1) := Sigma.fst
  have htri : ((kolmogorovExp B t)ᵀ).BlockTriangular b := fun idx₁ idx₂ hlt ↦ by
    have hlt' : (idx₂.1 : ℕ) < (idx₁.1 : ℕ) := hlt
    rw [kolmogorovExp_transpose_eq_sum_range]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [kolmogorovDriftMatrix_pow_apply_of_ne B n (by omega), mul_zero]
  have hblk (k : Fin (r + 1)) : ((kolmogorovExp B t)ᵀ).toSquareBlock b k = 1 := by
    ext a c; rcases a with ⟨idx₁, h₁⟩; rcases c with ⟨idx₂, h₂⟩
    change (kolmogorovExp B t)ᵀ idx₁ idx₂ =
      if (⟨idx₁, h₁⟩ : {x : KolmogorovIndex m // b x = k}) = ⟨idx₂, h₂⟩ then 1 else 0
    rw [kolmogorovExp_transpose_eq_sum_range]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · by_cases h : idx₁ = idx₂
      · subst h; simp
      · simp [h, show (⟨idx₁, h₁⟩ : {x : KolmogorovIndex m // b x = k}) ≠ ⟨idx₂, h₂⟩ from
          fun heq ↦ h (congrArg Subtype.val heq)]
    · intro n _ hn0
      have h12 : (idx₁.1 : ℕ) = (idx₂.1 : ℕ) := congrArg Fin.val (h₁.trans h₂.symm)
      rw [kolmogorovDriftMatrix_pow_apply_of_ne B n (by omega), mul_zero]
    · simp
  rw [← Matrix.det_transpose, htri.det_fintype]
  exact Finset.prod_eq_one fun k _ ↦ by rw [hblk k, Matrix.det_one]

/-! ### 2. Synchronous Coupling Perturbation Direction and Lanconelli–Polidoro Identities -/

/-- Synchronous coupling initial perturbation vector
$w(\alpha, v) = \sum_{k=0}^r \alpha_k \, \iota_k((\prod_{j=1}^k B_j)^* v)$ (`\eqref{eq ini-2}`). -/
noncomputable def kolmogorovCouplingDir (α : Fin (r + 1) → ℝ)
    (v : EuclideanSpace ℝ (Fin (m 0))) : KolmogorovSpace m :=
  ∑ k : Fin (r + 1), α k • kolmogorovBlockIncl k ((kolmogorovBlockProd B k)ᵀ.toEuclideanLin v)

lemma kolmogorovCouplingDir_def (α : Fin (r + 1) → ℝ) (v : EuclideanSpace ℝ (Fin (m 0))) :
    kolmogorovCouplingDir B α v =
      ∑ k : Fin (r + 1),
        α k • kolmogorovBlockIncl k ((kolmogorovBlockProd B k)ᵀ.toEuclideanLin v) := by rfl

@[simp] lemma kolmogorovBlock_kolmogorovCouplingDir (α : Fin (r + 1) → ℝ)
    (v : EuclideanSpace ℝ (Fin (m 0))) (k : Fin (r + 1)) :
    kolmogorovBlock k (kolmogorovCouplingDir B α v) =
      α k • (kolmogorovBlockProd B k)ᵀ.toEuclideanLin v := by
  rw [kolmogorovCouplingDir_def, map_sum, Finset.sum_eq_single k]
  · simp
  · intro l _ hl; rw [map_smul, kolmogorovBlock_kolmogorovBlockIncl_of_ne hl.symm, smul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Inner product pairing $\langle g, w(\alpha, v) \rangle =
\langle \sum_k \alpha_k (\prod_{j=1}^k B_j) g^{(k+1)}, v \rangle$. -/
theorem inner_kolmogorovCouplingDir (g : KolmogorovSpace m) (α : Fin (r + 1) → ℝ)
    (v : EuclideanSpace ℝ (Fin (m 0))) :
    ⟪g, kolmogorovCouplingDir B α v⟫_ℝ =
      ⟪∑ k : Fin (r + 1),
        α k • (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k g), v⟫_ℝ := by
  rw [inner_eq_sum_kolmogorovBlock, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kolmogorovBlock_kolmogorovCouplingDir, real_inner_smul_right, real_inner_smul_left,
    ← inner_toEuclideanLin_transpose_right]

private lemma driftMatrix_transpose_pow_blockIncl_prod (k : Fin (r + 1)) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin (m 0))) :
    ((kolmogorovDriftMatrix B)ᵀ ^ n).toEuclideanLin
      (kolmogorovBlockIncl k ((kolmogorovBlockProd B k)ᵀ.toEuclideanLin v)) =
    if h : (k : ℕ) + n < r + 1 then
      kolmogorovBlockIncl ⟨(k : ℕ) + n, h⟩
        ((kolmogorovBlockProd B ⟨(k : ℕ) + n, h⟩)ᵀ.toEuclideanLin v)
    else 0 := by
  induction n with
  | zero => simp [k.isLt]
  | succ n ih =>
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply, ih]
    split_ifs with h₁ h₂
    · let j : Fin r := ⟨(k : ℕ) + n, by omega⟩
      have hcast : (⟨(k : ℕ) + n, h₁⟩ : Fin (r + 1)) = j.castSucc := Fin.ext rfl
      have hsucc : (⟨(k : ℕ) + (n + 1), h₂⟩ : Fin (r + 1)) = j.succ := Fin.ext (by simp [j]; omega)
      rw [hcast, kolmogorovDriftMatrix_transpose_kolmogorovBlockIncl_castSucc, hsucc,
        kolmogorovBlockProd_succ, Matrix.transpose_mul, Matrix.toLpLin_mul (q := 2),
        LinearMap.comp_apply]
    · have hlast : (⟨(k : ℕ) + n, h₁⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp; omega)
      rw [hlast, kolmogorovDriftMatrix_transpose_kolmogorovBlockIncl_last]
    · omega
    · simp

/-- Exact evolution of the synchronous coupling direction under $E(-t)$:
$E(-t) w(\alpha, v) = w(\tilde{\alpha}(t), v)$ with
$\tilde{\alpha}_k(t) = \sum_{i=0}^k \alpha_{k-i} \frac{t^i}{i!}$ (line 290). -/
theorem kolmogorovExp_neg_kolmogorovCouplingDir (t : ℝ) (α : Fin (r + 1) → ℝ)
    (v : EuclideanSpace ℝ (Fin (m 0))) :
    (kolmogorovExp B (-t)).toEuclideanLin (kolmogorovCouplingDir B α v) =
      kolmogorovCouplingDir B (fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
        α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) v := by
  rw [kolmogorovExp_eq_sum_range, neg_neg, map_sum, LinearMap.sum_apply, kolmogorovCouplingDir_def]
  ext ⟨l, j⟩
  simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hterm (k : Fin (r + 1)) :
      (∑ n ∈ Finset.range (r + 1), α k * (t ^ n / (n.factorial : ℝ) *
        (((kolmogorovDriftMatrix B)ᵀ ^ n).toEuclideanLin
          (kolmogorovBlockIncl k ((kolmogorovBlockProd B k)ᵀ.toEuclideanLin v))).ofLp ⟨l, j⟩)) =
      if (k : ℕ) ≤ (l : ℕ) then
        (α k * (t ^ ((l : ℕ) - (k : ℕ)) / (((l : ℕ) - (k : ℕ)).factorial : ℝ))) *
          ((kolmogorovBlockProd B l)ᵀ.toEuclideanLin v).ofLp j
      else 0 := by
    simp_rw [driftMatrix_transpose_pow_blockIncl_prod]
    by_cases hkl : (k : ℕ) ≤ (l : ℕ)
    · simp only [hkl, ↓reduceIte]
      rw [Finset.sum_eq_single ((l : ℕ) - (k : ℕ))]
      · have hlt : (k : ℕ) + ((l : ℕ) - (k : ℕ)) < r + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have hval : ∀ (l' : Fin (r + 1)), l' = l →
            ((kolmogorovBlockIncl l' ((kolmogorovBlockProd B l')ᵀ.toEuclideanLin v))).ofLp ⟨l, j⟩ =
              ((kolmogorovBlockProd B l)ᵀ.toEuclideanLin v).ofLp j := by
          intro l' hl'; subst hl'; exact kolmogorovBlockIncl_ofLp_same _ _ _
        rw [hval ⟨(k : ℕ) + ((l : ℕ) - (k : ℕ)), hlt⟩ (Fin.ext (by dsimp; omega))]; ring
      · intro n _ hne
        split_ifs with hlt
        · have hne' : l ≠ ⟨(k : ℕ) + n, hlt⟩ := fun heq ↦ hne (by
            have := congrArg Fin.val heq; simp at this; omega)
          rw [kolmogorovBlockIncl_ofLp_of_ne hne']; ring
        · simp
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
    · simp only [hkl, ↓reduceIte]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with hlt
      · have hne' : l ≠ ⟨(k : ℕ) + n, hlt⟩ := fun heq ↦ hkl (by
          have := congrArg Fin.val heq; simp at this; omega)
        rw [kolmogorovBlockIncl_ofLp_of_ne hne']; ring
      · simp
  simp_rw [hterm]
  have hrhs : (kolmogorovCouplingDir B (fun k ↦ ∑ i : Fin ((k : ℕ) + 1),
        α ⟨(k : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ))) v).ofLp ⟨l, j⟩ =
      ∑ i : Fin ((l : ℕ) + 1),
        α ⟨(l : ℕ) - (i : ℕ), by omega⟩ * (t ^ (i : ℕ) / ((i : ℕ).factorial : ℝ)) *
          ((kolmogorovBlockProd B l)ᵀ.toEuclideanLin v).ofLp j := by
    rw [kolmogorovCouplingDir_def, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single l]
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, kolmogorovBlockIncl_ofLp_same,
        Finset.sum_mul]
    · intro k _ hk; simp [kolmogorovBlockIncl_ofLp_of_ne hk.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hrhs, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk ↦ ⟨(l : ℕ) - (k : ℕ), by
      have := (Finset.mem_filter.mp hk).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      have hv := congrArg Fin.val heq; simp at hv; exact Fin.ext (by omega))
    (fun i _ ↦ ⟨⟨(l : ℕ) - (i : ℕ), by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by simp; omega)⟩)
    (fun k hk ↦ by
      have hkl := (Finset.mem_filter.mp hk).2
      have heq : (⟨(l : ℕ) - ((l : ℕ) - (k : ℕ)), by omega⟩ : Fin (r + 1)) = k :=
        Fin.ext (by dsimp; omega)
      rw [heq])

/-- **Lanconelli–Polidoro quadratic identity** (`\eqref{iden}`, line 353):
$\langle E(-t) A E(-t)^* v, v \rangle = \|\sum_{k=0}^r \frac{t^k}{k!} (\prod_{j=1}^k B_j)
v^{(k+1)}\|_{A_0}^2$. -/
theorem inner_kolmogorovExp_neg_diffMatrix_eq (t : ℝ) (v : KolmogorovSpace m) :
    ⟪(kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-t))ᵀ).toEuclideanLin v,
        v⟫_ℝ =
      kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
          (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v)) := by
  set M := kolmogorovExp B (-t)
  calc ⟪(M * kolmogorovDiffMatrix A₀ * Mᵀ).toEuclideanLin v, v⟫_ℝ
      = ⟪(kolmogorovDiffMatrix A₀).toEuclideanLin (Mᵀ.toEuclideanLin v),
          Mᵀ.toEuclideanLin v⟫_ℝ := by
        rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          inner_toEuclideanLin_transpose_right, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = kolmogorovNormA0Sq A₀ (kolmogorovBlock 0 (Mᵀ.toEuclideanLin v)) := by
        rw [kolmogorovDiffMatrix_toEuclideanLin_apply, inner_kolmogorovBlockIncl_left,
          kolmogorovNormA0Sq_apply]
    _ = _ := by
        congr 1
        have hM : Mᵀ = ∑ k : Fin (r + 1), (t ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
            (kolmogorovDriftMatrix B) ^ (k : ℕ) := by
          dsimp only [M]
          rw [kolmogorovExp_transpose_eq_sum_range, neg_neg, ← Fin.sum_univ_eq_sum_range]
        rw [hM, map_sum, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, LinearMap.smul_apply, map_smul,
            kolmogorovBlock_zero_kolmogorovDriftMatrix_pow]

/-- Companion quadratic identity at $+t$. -/
theorem inner_kolmogorovExp_diffMatrix_eq (t : ℝ) (v : KolmogorovSpace m) :
    ⟪(kolmogorovExp B t * kolmogorovDiffMatrix A₀ * (kolmogorovExp B t)ᵀ).toEuclideanLin v,
        v⟫_ℝ =
      kolmogorovNormA0Sq A₀
        (∑ k : Fin (r + 1), ((-t) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) •
          (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v)) := by
  simpa using inner_kolmogorovExp_neg_diffMatrix_eq A₀ B (-t) v

/-! ### 3. Controllability Covariances $\mathcal{C}(t)$ and $\mathcal{C}_{\mathrm{fwd}}(t)$ -/

/-- Controllability covariance matrix $\mathcal{C}(t) = \int_0^t E(s) A E(s)^* \, ds$. -/
noncomputable def kolmogorovCov (t : ℝ) : Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
  ∫ s in (0 : ℝ)..t, kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ

lemma kolmogorovCov_def (t : ℝ) : kolmogorovCov A₀ B t =
    ∫ s in (0 : ℝ)..t, kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ := by rfl

/-- Forward transition covariance matrix $\mathcal{C}_{\mathrm{fwd}}(t) =
\int_0^t E(-s) A E(-s)^* \, ds$. -/
noncomputable def kolmogorovForwardCov (t : ℝ) :
    Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
  ∫ s in (0 : ℝ)..t, kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ

lemma kolmogorovForwardCov_def (t : ℝ) :
    kolmogorovForwardCov A₀ B t =
      ∫ s in (0 : ℝ)..t,
        kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ := by rfl

@[simp] lemma kolmogorovCov_zero : kolmogorovCov A₀ B 0 = 0 := by simp [kolmogorovCov]

@[simp] lemma kolmogorovForwardCov_zero : kolmogorovForwardCov A₀ B 0 = 0 := by
  simp [kolmogorovForwardCov]

private lemma continuous_kolmogorovCov_integrand :
    Continuous (fun s : ℝ ↦ kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ) :=
  ((continuous_kolmogorovExp B).mul continuous_const).mul
    (continuous_kolmogorovExp B).matrix_transpose

private lemma continuous_kolmogorovForwardCov_integrand :
    Continuous (fun s : ℝ ↦
      kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) :=
  (continuous_kolmogorovCov_integrand A₀ B).comp continuous_neg

private lemma linear_intervalIntegral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →ₗ[ℝ] F) {g : ℝ → E} (hg : Continuous g) (a b : ℝ) :
    L (∫ s in a..b, g s) = ∫ s in a..b, L (g s) :=
  (L.toContinuousLinearMap.intervalIntegral_comp_comm (hg.intervalIntegrable a b)).symm

lemma kolmogorovCov_apply (t : ℝ) (idx₁ idx₂ : KolmogorovIndex m) :
    kolmogorovCov A₀ B t idx₁ idx₂ = ∫ s in (0 : ℝ)..t,
      (kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ) idx₁ idx₂ :=
  linear_intervalIntegral ⟨⟨fun M ↦ M idx₁ idx₂, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (continuous_kolmogorovCov_integrand A₀ B) 0 t

lemma kolmogorovForwardCov_apply (t : ℝ) (idx₁ idx₂ : KolmogorovIndex m) :
    kolmogorovForwardCov A₀ B t idx₁ idx₂ = ∫ s in (0 : ℝ)..t,
      (kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) idx₁ idx₂ :=
  linear_intervalIntegral ⟨⟨fun M ↦ M idx₁ idx₂, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (continuous_kolmogorovForwardCov_integrand A₀ B) 0 t

/-- Entrywise derivative $\frac{d}{dt} (\mathcal{C}(t))_{ij} = (E(t) A E(t)^*)_{ij}$. -/
theorem hasDerivAt_kolmogorovCov_apply (t : ℝ) (idx₁ idx₂ : KolmogorovIndex m) :
    HasDerivAt (fun s ↦ kolmogorovCov A₀ B s idx₁ idx₂)
      ((kolmogorovExp B t * kolmogorovDiffMatrix A₀ * (kolmogorovExp B t)ᵀ) idx₁ idx₂) t := by
  have hc : Continuous (fun s ↦
      (kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ) idx₁ idx₂) :=
    (continuous_apply_apply idx₁ idx₂).comp (continuous_kolmogorovCov_integrand A₀ B)
  have hfun : (fun s ↦ kolmogorovCov A₀ B s idx₁ idx₂) = fun s ↦ ∫ u in (0 : ℝ)..s,
      (kolmogorovExp B u * kolmogorovDiffMatrix A₀ * (kolmogorovExp B u)ᵀ) idx₁ idx₂ :=
    funext fun s ↦ kolmogorovCov_apply A₀ B s idx₁ idx₂
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- Entrywise derivative $\frac{d}{dt} (\mathcal{C}_{\mathrm{fwd}}(t))_{ij} =
(E(-t) A E(-t)^*)_{ij}$. -/
theorem hasDerivAt_kolmogorovForwardCov_apply (t : ℝ) (idx₁ idx₂ : KolmogorovIndex m) :
    HasDerivAt (fun s ↦ kolmogorovForwardCov A₀ B s idx₁ idx₂)
      ((kolmogorovExp B (-t) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-t))ᵀ) idx₁ idx₂) t := by
  have hc : Continuous (fun s ↦
      (kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ) idx₁ idx₂) :=
    (continuous_apply_apply idx₁ idx₂).comp (continuous_kolmogorovForwardCov_integrand A₀ B)
  have hfun : (fun s ↦ kolmogorovForwardCov A₀ B s idx₁ idx₂) = fun s ↦ ∫ u in (0 : ℝ)..s,
      (kolmogorovExp B (-u) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-u))ᵀ) idx₁ idx₂ :=
    funext fun s ↦ kolmogorovForwardCov_apply A₀ B s idx₁ idx₂
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

lemma continuous_kolmogorovCov : Continuous (kolmogorovCov A₀ B) :=
  continuous_pi fun idx₁ ↦ continuous_pi fun idx₂ ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_kolmogorovCov_apply A₀ B t idx₁ idx₂).continuousAt

lemma continuous_kolmogorovForwardCov : Continuous (kolmogorovForwardCov A₀ B) :=
  continuous_pi fun idx₁ ↦ continuous_pi fun idx₂ ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_kolmogorovForwardCov_apply A₀ B t idx₁ idx₂).continuousAt

/-- Scalar integral evaluation of $\langle \mathcal{C}(t) v, w \rangle$. -/
theorem inner_kolmogorovCov_eq_integral (t : ℝ) (v w : KolmogorovSpace m) :
    ⟪(kolmogorovCov A₀ B t).toEuclideanLin v, w⟫_ℝ = ∫ s in (0 : ℝ)..t,
      ⟪(kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ).toEuclideanLin v,
        w⟫_ℝ :=
  linear_intervalIntegral ⟨⟨fun M ↦ ⟪M.toEuclideanLin v, w⟫_ℝ, fun _ _ ↦ by simp [inner_add_left]⟩,
    fun _ _ ↦ by simp [real_inner_smul_left]⟩ (continuous_kolmogorovCov_integrand A₀ B) 0 t

/-- Scalar integral evaluation of $\langle \mathcal{C}_{\mathrm{fwd}}(t) v, w \rangle$. -/
theorem inner_kolmogorovForwardCov_eq_integral (t : ℝ) (v w : KolmogorovSpace m) :
    ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin v, w⟫_ℝ = ∫ s in (0 : ℝ)..t,
      ⟪(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-s))ᵀ).toEuclideanLin v, w⟫_ℝ :=
  linear_intervalIntegral ⟨⟨fun M ↦ ⟪M.toEuclideanLin v, w⟫_ℝ, fun _ _ ↦ by simp [inner_add_left]⟩,
    fun _ _ ↦ by simp [real_inner_smul_left]⟩ (continuous_kolmogorovForwardCov_integrand A₀ B) 0 t

private lemma matrix_conj_intervalIntegral {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) {g : ℝ → Matrix ι ι ℝ} (hg : Continuous g) (a b : ℝ) :
    P * (∫ s in a..b, g s) * Pᵀ = ∫ s in a..b, P * g s * Pᵀ := by
  classical
  exact linear_intervalIntegral
    ⟨⟨fun X ↦ P * X * Pᵀ, fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ ↦ by dsimp; rw [Matrix.mul_smul, Matrix.smul_mul]⟩ hg a b

/-- Conjugation relation $\mathcal{C}_{\mathrm{fwd}}(t) = E(-t) \mathcal{C}(t) E(-t)^*$. -/
theorem kolmogorovForwardCov_eq_conj (t : ℝ) :
    kolmogorovForwardCov A₀ B t =
      kolmogorovExp B (-t) * kolmogorovCov A₀ B t * (kolmogorovExp B (-t))ᵀ := by
  rw [kolmogorovCov_def, matrix_conj_intervalIntegral _ (continuous_kolmogorovCov_integrand A₀ B)]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u ↦ kolmogorovExp B (-u) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-u))ᵀ) t
    (a := 0) (b := t)
  rw [sub_self, sub_zero, ← kolmogorovForwardCov_def] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h1 : kolmogorovExp B (-t) * kolmogorovExp B s = kolmogorovExp B (-(t - s)) := by
    rw [← kolmogorovExp_add]; congr 1; ring
  rw [← h1, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Inverse conjugation relation $\mathcal{C}(t) = E(t) \mathcal{C}_{\mathrm{fwd}}(t) E(t)^*$. -/
theorem kolmogorovCov_eq_conj_forward (t : ℝ) :
    kolmogorovCov A₀ B t =
      kolmogorovExp B t * kolmogorovForwardCov A₀ B t * (kolmogorovExp B t)ᵀ := by
  rw [kolmogorovForwardCov_eq_conj]
  have htr : (kolmogorovExp B (-t))ᵀ * (kolmogorovExp B t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, mul_kolmogorovExp_neg, Matrix.transpose_one]
  symm
  calc kolmogorovExp B t *
          (kolmogorovExp B (-t) * kolmogorovCov A₀ B t * (kolmogorovExp B (-t))ᵀ) *
          (kolmogorovExp B t)ᵀ
      = (kolmogorovExp B t * kolmogorovExp B (-t)) *
          (kolmogorovCov A₀ B t * ((kolmogorovExp B (-t))ᵀ * (kolmogorovExp B t)ᵀ)) := by
        simp only [Matrix.mul_assoc]
    _ = kolmogorovCov A₀ B t := by rw [mul_kolmogorovExp_neg, htr, Matrix.one_mul, Matrix.mul_one]

/-- Determinant equality $\det \mathcal{C}_{\mathrm{fwd}}(t) = \det \mathcal{C}(t)$. -/
@[simp] theorem det_kolmogorovForwardCov (t : ℝ) :
    (kolmogorovForwardCov A₀ B t).det = (kolmogorovCov A₀ B t).det := by
  rw [kolmogorovForwardCov_eq_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_kolmogorovExp, one_mul, mul_one]

/-- Cocycle additivity $\mathcal{C}_{\mathrm{fwd}}(s + t) = \mathcal{C}_{\mathrm{fwd}}(s) +
E(-s) \mathcal{C}_{\mathrm{fwd}}(t) E(-s)^*$. -/
theorem kolmogorovForwardCov_add (s t : ℝ) :
    kolmogorovForwardCov A₀ B (s + t) =
      kolmogorovForwardCov A₀ B s +
        kolmogorovExp B (-s) * kolmogorovForwardCov A₀ B t * (kolmogorovExp B (-s))ᵀ := by
  have hcont := continuous_kolmogorovForwardCov_integrand A₀ B
  rw [kolmogorovForwardCov_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s (s + t)), ← kolmogorovForwardCov_def]
  congr 1; rw [kolmogorovForwardCov_def, matrix_conj_intervalIntegral _ hcont]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun u ↦ kolmogorovExp B (-u) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-u))ᵀ) s
    (a := 0) (b := t)
  rw [zero_add, add_comm t s] at hshift; rw [← hshift]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have h1 : kolmogorovExp B (-(u + s)) = kolmogorovExp B (-s) * kolmogorovExp B (-u) := by
    rw [← kolmogorovExp_add]; congr 1; ring
  rw [h1, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-! ### 4. Explicit Block Quadratic Expansions -/

private lemma symm_sum_fin {d : ℕ} (M : Fin d → Fin d → ℝ) (hM : ∀ i j, M i j = M j i) :
    (∑ i : Fin d, ∑ j : Fin d, M i j) =
      (∑ i : Fin d, M i i) + 2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), M i j := by
  have hrow (i : Fin d) : (∑ j : Fin d, M i j) = M i i +
      (∑ j ∈ Finset.univ.filter (i < ·), M i j) + (∑ j ∈ Finset.univ.filter (· < i), M i j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = i),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ i)) (i < ·)]
    have h1 : Finset.univ.filter (· = i) = {i} := by ext j; simp [eq_comm]
    have h2 : (Finset.univ.filter (· ≠ i)).filter (i < ·) = Finset.univ.filter (i < ·) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
    have h3 : (Finset.univ.filter (· ≠ i)).filter (fun j ↦ ¬ i < j) =
        Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_lt]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun h ↦ ⟨ne_of_lt h, le_of_lt h⟩⟩
    rw [h1, Finset.sum_singleton, h2, h3, add_assoc]
  simp_rw [hrow, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), M i j) =
      ∑ j : Fin d, ∑ i ∈ Finset.univ.filter (j < ·), M j i := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h; · exact hM i j
      · rfl
  rw [hswap, add_assoc, ← two_mul]

private lemma integral_kolmogorovNormA0Sq_poly {d m₀ : ℕ} {A₀ : Matrix (Fin m₀) (Fin m₀) ℝ}
    (hA₀ : A₀.IsSymm) (sgn : Fin d → ℝ) (hsgn : ∀ k, (sgn k) ^ 2 = 1)
    (u : Fin d → EuclideanSpace ℝ (Fin m₀)) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, kolmogorovNormA0Sq A₀
        (∑ k : Fin d, (sgn k * s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • u k)) =
      (∑ k : Fin d,
        t ^ (2 * (k : ℕ) + 1) / (((k : ℕ).factorial : ℝ) ^ 2 * (2 * (k : ℕ) + 1 : ℝ)) *
          kolmogorovNormA0Sq A₀ (u k)) +
      2 * ∑ k₁ : Fin d, ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
        sgn k₁ * sgn k₂ * t ^ ((k₁ : ℕ) + (k₂ : ℕ) + 1) /
          (((k₁ : ℕ).factorial : ℝ) * ((k₂ : ℕ).factorial : ℝ) *
            ((k₁ : ℕ) + (k₂ : ℕ) + 1 : ℝ)) *
          ⟪A₀.toEuclideanLin (u k₁), u k₂⟫_ℝ := by
  let f₁ (s : ℝ) : ℝ := ∑ k : Fin d,
    (1 / (((k : ℕ).factorial : ℝ) ^ 2) * kolmogorovNormA0Sq A₀ (u k)) * s ^ (2 * (k : ℕ))
  let f₂ (s : ℝ) : ℝ := ∑ k₁ : Fin d, ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
    (sgn k₁ * sgn k₂ / (((k₁ : ℕ).factorial : ℝ) * ((k₂ : ℕ).factorial : ℝ)) *
      ⟪A₀.toEuclideanLin (u k₁), u k₂⟫_ℝ) * s ^ ((k₁ : ℕ) + (k₂ : ℕ))
  have hexp (s : ℝ) : kolmogorovNormA0Sq A₀
      (∑ k : Fin d, (sgn k * s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • u k) =
      f₁ s + 2 * f₂ s := by
    let c (k : Fin d) : ℝ := sgn k * s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)
    rw [kolmogorovNormA0Sq_apply, map_sum, sum_inner]
    simp_rw [map_smul, real_inner_smul_left, inner_sum, real_inner_smul_right, Finset.mul_sum]
    rw [symm_sum_fin (fun k₁ k₂ ↦ c k₁ * (c k₂ * ⟪A₀.toEuclideanLin (u k₁), u k₂⟫_ℝ)) (fun i j ↦ by
      rw [inner_toEuclideanLin_transpose_right, hA₀.eq, real_inner_comm]; ring)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c, f₁]; rw [← kolmogorovNormA0Sq_apply, ← mul_assoc, ← sq, div_pow, mul_pow,
        hsgn k, one_mul, ← pow_mul, mul_comm (k : ℕ) 2]; ring
    · congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      dsimp only [c]; rw [← mul_assoc, div_mul_div_comm]
      rw [show sgn k₁ * s ^ (k₁ : ℕ) * (sgn k₂ * s ^ (k₂ : ℕ)) =
          sgn k₁ * sgn k₂ * s ^ ((k₁ : ℕ) + (k₂ : ℕ)) by rw [pow_add]; ring]; ring
  simp_rw [hexp]
  have hint_pow (n : ℕ) : IntervalIntegrable (fun s : ℝ ↦ s ^ n) volume 0 t :=
    (continuous_pow n).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add ((show Continuous f₁ by dsimp [f₁]; fun_prop).intervalIntegrable
      0 t) (((show Continuous f₂ by dsimp [f₂]; fun_prop).intervalIntegrable 0 t).const_mul 2),
    intervalIntegral.integral_const_mul]
  congr 1
  · dsimp only [f₁]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hint_pow _).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    have hf1 : ((k : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (2 * (k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  · congr 1; dsimp only [f₂]
    rw [intervalIntegral.integral_finsetSum fun k₁ _ ↦
      (show Continuous _ by fun_prop).intervalIntegrable 0 t]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k₂ _ ↦ (hint_pow _).const_mul _]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    have hf1 : ((k₁ : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((k₂ : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((k₁ : ℕ) + (k₂ : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp

/-- Explicit block quadratic expansion of $\langle \mathcal{C}_{\mathrm{fwd}}(t) v, v \rangle$
(repaired lines 480–481 of `main.tex`). -/
theorem inner_kolmogorovForwardCov_eq_block_sum {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.IsSymm) (t : ℝ) (v : KolmogorovSpace m) :
    ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin v, v⟫_ℝ =
      (∑ k : Fin (r + 1),
        t ^ (2 * (k : ℕ) + 1) / (((k : ℕ).factorial : ℝ) ^ 2 * (2 * (k : ℕ) + 1 : ℝ)) *
          kolmogorovNormA0Sq A₀ ((kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v))) +
      2 * ∑ k₁ : Fin (r + 1), ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
        t ^ ((k₁ : ℕ) + (k₂ : ℕ) + 1) /
          (((k₁ : ℕ).factorial : ℝ) * ((k₂ : ℕ).factorial : ℝ) *
            ((k₁ : ℕ) + (k₂ : ℕ) + 1 : ℝ)) *
          ⟪A₀.toEuclideanLin ((kolmogorovBlockProd B k₁).toEuclideanLin (kolmogorovBlock k₁ v)),
            (kolmogorovBlockProd B k₂).toEuclideanLin (kolmogorovBlock k₂ v)⟫_ℝ := by
  rw [inner_kolmogorovForwardCov_eq_integral]
  simp_rw [inner_kolmogorovExp_neg_diffMatrix_eq]
  simpa [one_mul] using integral_kolmogorovNormA0Sq_poly hA₀ (fun _ ↦ 1) (fun _ ↦ one_pow 2)
    (fun k ↦ (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v)) t

/-- Explicit block quadratic expansion of $\langle \mathcal{C}(t) v, v \rangle$
(repaired lines 485–486 of `main.tex`). -/
theorem inner_kolmogorovCov_eq_block_sum {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.IsSymm) (t : ℝ) (v : KolmogorovSpace m) :
    ⟪(kolmogorovCov A₀ B t).toEuclideanLin v, v⟫_ℝ =
      (∑ k : Fin (r + 1),
        t ^ (2 * (k : ℕ) + 1) / (((k : ℕ).factorial : ℝ) ^ 2 * (2 * (k : ℕ) + 1 : ℝ)) *
          kolmogorovNormA0Sq A₀ ((kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v))) +
      2 * ∑ k₁ : Fin (r + 1), ∑ k₂ ∈ Finset.univ.filter (k₁ < ·),
        (-1 : ℝ) ^ ((k₁ : ℕ) + (k₂ : ℕ)) * t ^ ((k₁ : ℕ) + (k₂ : ℕ) + 1) /
          (((k₁ : ℕ).factorial : ℝ) * ((k₂ : ℕ).factorial : ℝ) *
            ((k₁ : ℕ) + (k₂ : ℕ) + 1 : ℝ)) *
          ⟪A₀.toEuclideanLin ((kolmogorovBlockProd B k₁).toEuclideanLin (kolmogorovBlock k₁ v)),
            (kolmogorovBlockProd B k₂).toEuclideanLin (kolmogorovBlock k₂ v)⟫_ℝ := by
  rw [inner_kolmogorovCov_eq_integral]
  simp_rw [inner_kolmogorovExp_diffMatrix_eq]
  have h1 := integral_kolmogorovNormA0Sq_poly hA₀ (fun k : Fin (r + 1) ↦ (-1 : ℝ) ^ (k : ℕ))
    (fun k ↦ by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    (fun k ↦ (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v)) t
  simp_rw [← neg_pow, ← pow_add (-1 : ℝ)] at h1
  simpa [mul_assoc] using h1

/-! ### 5. Homogeneous Dilation $\delta_\lambda$ and Strict Positive Definiteness -/

/-- Homogeneous dilation matrix $\delta_\lambda = \mathrm{diag}(\lambda I_{m_0}, \lambda^3 I_{m_1},
\dots, \lambda^{2r+1} I_{m_r})$ (lines 596–598). -/
noncomputable def kolmogorovDilation (m : Fin (r + 1) → ℕ) (lam : ℝ) :
    Matrix (KolmogorovIndex m) (KolmogorovIndex m) ℝ :=
  Matrix.diagonal fun idx ↦ lam ^ (2 * (idx.1 : ℕ) + 1)

lemma kolmogorovDilation_def (m : Fin (r + 1) → ℕ) (lam : ℝ) :
    kolmogorovDilation m lam = Matrix.diagonal fun idx ↦ lam ^ (2 * (idx.1 : ℕ) + 1) := by rfl

@[simp] lemma kolmogorovDilation_transpose (m : Fin (r + 1) → ℕ) (lam : ℝ) :
    (kolmogorovDilation m lam)ᵀ = kolmogorovDilation m lam := by simp [kolmogorovDilation]

@[simp] lemma kolmogorovDilation_one (m : Fin (r + 1) → ℕ) : kolmogorovDilation m 1 = 1 := by
  simp [kolmogorovDilation]

@[simp] lemma kolmogorovDilation_zero (m : Fin (r + 1) → ℕ) : kolmogorovDilation m 0 = 0 := by
  ext idx₁ idx₂; by_cases h : idx₁ = idx₂
  · subst h; simp [kolmogorovDilation]
  · simp [kolmogorovDilation, Matrix.diagonal_apply_ne _ h]

@[simp] lemma kolmogorovBlock_kolmogorovDilation (lam : ℝ) (k : Fin (r + 1))
    (v : KolmogorovSpace m) : kolmogorovBlock k ((kolmogorovDilation m lam).toEuclideanLin v) =
      (lam ^ (2 * (k : ℕ) + 1)) • kolmogorovBlock k v := by
  ext j; simp [kolmogorovDilation, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

lemma kolmogorovDilation_mul_driftMatrix_transpose (lam : ℝ) :
    kolmogorovDilation m lam * (kolmogorovDriftMatrix B)ᵀ =
      (lam ^ 2) • ((kolmogorovDriftMatrix B)ᵀ * kolmogorovDilation m lam) := by
  ext idx₁ idx₂; simp only [kolmogorovDilation, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  by_cases h : (idx₂.1 : ℕ) + 1 = (idx₁.1 : ℕ)
  · rw [show 2 * (idx₁.1 : ℕ) + 1 = 2 + (2 * (idx₂.1 : ℕ) + 1) by omega, pow_add]; ring
  · rw [kolmogorovDriftMatrix_of_ne B h]; ring

lemma kolmogorovDilation_mul_kolmogorovExp (lam u : ℝ) :
    kolmogorovDilation m lam * kolmogorovExp B u =
      kolmogorovExp B (lam ^ 2 * u) * kolmogorovDilation m lam := by
  have hpow (n : ℕ) : kolmogorovDilation m lam * ((kolmogorovDriftMatrix B)ᵀ) ^ n =
      (lam ^ 2) ^ n • (((kolmogorovDriftMatrix B)ᵀ) ^ n * kolmogorovDilation m lam) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc,
        kolmogorovDilation_mul_driftMatrix_transpose, Matrix.mul_smul, smul_smul, ← pow_succ,
        ← Matrix.mul_assoc, ← pow_succ]
  rw [kolmogorovExp_eq_sum_range, kolmogorovExp_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_smul, hpow n, Matrix.smul_mul, smul_smul]
  congr 1; rw [show -(lam ^ 2 * u) = lam ^ 2 * (-u) by ring, mul_pow]; ring

lemma kolmogorovDilation_mul_diffMatrix_mul (lam : ℝ) :
    kolmogorovDilation m lam * kolmogorovDiffMatrix A₀ * kolmogorovDilation m lam =
      (lam ^ 2) • kolmogorovDiffMatrix A₀ := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; simp only [kolmogorovDilation, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h₁ : k₁ = 0 <;> by_cases h₂ : k₂ = 0
  · subst h₁; subst h₂; simp only [Fin.val_zero, mul_zero, zero_add, pow_one]; ring
  · rw [kolmogorovDiffMatrix_of_fst_ne_zero A₀ (Or.inr h₂)]; ring
  · rw [kolmogorovDiffMatrix_of_fst_ne_zero A₀ (Or.inl h₁)]; ring
  · rw [kolmogorovDiffMatrix_of_fst_ne_zero A₀ (Or.inl h₁)]; ring

/-- **Homogeneous dilation scaling identity** (`\eqref{scaling}`, line 601): for $t \ge 0$,
$\mathcal{C}(t) = \delta_{\sqrt{t}} \mathcal{C}(1) \delta_{\sqrt{t}}$. -/
theorem kolmogorovCov_eq_kolmogorovDilation_conj {t : ℝ} (ht : 0 ≤ t) :
    kolmogorovCov A₀ B t =
      kolmogorovDilation m (Real.sqrt t) * kolmogorovCov A₀ B 1 *
        kolmogorovDilation m (Real.sqrt t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · set lam := Real.sqrt t
    have hlam2 : lam ^ 2 = t := Real.sq_sqrt ht
    have hconj := matrix_conj_intervalIntegral (kolmogorovDilation m lam)
      (continuous_kolmogorovCov_integrand A₀ B) 0 1
    rw [kolmogorovDilation_transpose] at hconj; rw [kolmogorovCov_def A₀ B 1, hconj]
    have hint_eq : (fun u : ℝ ↦ kolmogorovDilation m lam *
          (kolmogorovExp B u * kolmogorovDiffMatrix A₀ * (kolmogorovExp B u)ᵀ) *
          kolmogorovDilation m lam) =
        fun u ↦ t • (kolmogorovExp B (t * u) * kolmogorovDiffMatrix A₀ *
          (kolmogorovExp B (t * u))ᵀ) := funext fun u ↦ by
      have hE := kolmogorovDilation_mul_kolmogorovExp B lam u
      have hET : (kolmogorovExp B u)ᵀ * kolmogorovDilation m lam =
          kolmogorovDilation m lam * (kolmogorovExp B (lam ^ 2 * u))ᵀ := by
        simpa [Matrix.transpose_mul, kolmogorovDilation_transpose] using
          congrArg Matrix.transpose hE
      calc kolmogorovDilation m lam *
              (kolmogorovExp B u * kolmogorovDiffMatrix A₀ * (kolmogorovExp B u)ᵀ) *
              kolmogorovDilation m lam
          = (kolmogorovDilation m lam * kolmogorovExp B u) * kolmogorovDiffMatrix A₀ *
              ((kolmogorovExp B u)ᵀ * kolmogorovDilation m lam) := by simp [Matrix.mul_assoc]
        _ = kolmogorovExp B (lam ^ 2 * u) *
              (kolmogorovDilation m lam * kolmogorovDiffMatrix A₀ * kolmogorovDilation m lam) *
              (kolmogorovExp B (lam ^ 2 * u))ᵀ := by rw [hE, hET]; simp [Matrix.mul_assoc]
        _ = t • (kolmogorovExp B (t * u) * kolmogorovDiffMatrix A₀ *
              (kolmogorovExp B (t * u))ᵀ) := by
              rw [kolmogorovDilation_mul_diffMatrix_mul, hlam2, Matrix.mul_smul, Matrix.smul_mul]
    rw [hint_eq, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left (fun s ↦
        kolmogorovExp B s * kolmogorovDiffMatrix A₀ * (kolmogorovExp B s)ᵀ) ht_pos.ne',
      mul_zero, mul_one, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, ← kolmogorovCov_def]

/-- Quadratic-form version of `\eqref{scaling}` for $t \ge 0$. -/
theorem inner_kolmogorovCov_eq_kolmogorovDilation {t : ℝ} (ht : 0 ≤ t) (v : KolmogorovSpace m) :
    ⟪(kolmogorovCov A₀ B t).toEuclideanLin v, v⟫_ℝ =
      ⟪(kolmogorovCov A₀ B 1).toEuclideanLin
          ((kolmogorovDilation m (Real.sqrt t)).toEuclideanLin v),
        (kolmogorovDilation m (Real.sqrt t)).toEuclideanLin v⟫_ℝ := by
  rw [kolmogorovCov_eq_kolmogorovDilation_conj A₀ B ht, Matrix.mul_assoc,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_transpose_right,
    kolmogorovDilation_transpose, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Strict positive definiteness of $\mathcal{C}_{\mathrm{fwd}}(t)$** (`\eqref{C-M}`, line 101)
for $t > 0$ under `A₀.PosDef` and full column rank `(B k).rank = m k.succ`. -/
theorem posDef_kolmogorovForwardCov {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t) :
    (kolmogorovForwardCov A₀ B t).PosDef := by
  have hA₀_symm : A₀.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA₀.isHermitian
  have hsymm : (kolmogorovForwardCov A₀ B t).IsHermitian := by
    ext idx₁ idx₂
    change kolmogorovForwardCov A₀ B t idx₂ idx₁ = kolmogorovForwardCov A₀ B t idx₁ idx₂
    rw [kolmogorovForwardCov_apply, kolmogorovForwardCov_apply]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hs : (kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ)ᵀ =
        kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ * (kolmogorovExp B (-s))ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (kolmogorovDiffMatrix_isSymm hA₀_symm).eq, Matrix.mul_assoc]
    exact congrFun (congrFun hs idx₁) idx₂
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let v : KolmogorovSpace m := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ (kolmogorovForwardCov A₀ B t *ᵥ x) =
      ⟪(kolmogorovForwardCov A₀ B t).toEuclideanLin v, v⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [v, dotProduct, Matrix.toLpLin_apply]
  rw [hquad, inner_kolmogorovForwardCov_eq_integral]
  let c (k : Fin (r + 1)) := (kolmogorovBlockProd B k).toEuclideanLin (kolmogorovBlock k v)
  let w (s : ℝ) := ∑ k : Fin (r + 1), (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k
  let φ (s : ℝ) := kolmogorovNormA0Sq A₀ (w s)
  rw [show (fun s : ℝ ↦ ⟪(kolmogorovExp B (-s) * kolmogorovDiffMatrix A₀ *
        (kolmogorovExp B (-s))ᵀ).toEuclideanLin v, v⟫_ℝ) = φ from
    funext fun s ↦ inner_kolmogorovExp_neg_diffMatrix_eq A₀ B s v]
  have hw_cont : Continuous w := by dsimp [w]; fun_prop
  have hφ_cont : Continuous φ := by
    have hφ_eq : φ = fun s ↦ ⟪A₀.toEuclideanLin (w s), w s⟫_ℝ :=
      funext fun s ↦ kolmogorovNormA0Sq_apply A₀ (w s)
    rw [hφ_eq]
    exact (A₀.toEuclideanLin.continuous_of_finiteDimensional.comp hw_cont).inner hw_cont
  have hφ_nn (s : ℝ) : 0 ≤ φ s := kolmogorovNormA0Sq_nonneg hA₀.posSemidef (w s)
  by_contra hnot_pos
  have hsupp_zero : volume (Function.support φ ∩ Set.Ioc 0 t) = 0 := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hφ_nn)
      (hφ_cont.intervalIntegrable 0 t)] at hnot_pos
    exact nonpos_iff_eq_zero.mp (not_lt.mp fun hpos ↦ hnot_pos ⟨ht, hpos⟩)
  have hw_zero : ∀ s ∈ Set.Ioo 0 t, w s = 0 := fun s hs ↦ by
    by_contra hne
    have hφ_ne : s ∈ Function.support φ := by
      rw [Function.mem_support]; refine ne_of_gt ?_
      dsimp only [φ]; rw [kolmogorovNormA0Sq_eq_dotProduct]
      simpa [star_trivial] using
        hA₀.dotProduct_mulVec_pos (fun h0 ↦ hne (WithLp.ofLp_injective 2 h0))
    have hpos_m : 0 < volume (Function.support φ ∩ Set.Ioo 0 t) :=
      (hφ_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume ⟨s, hφ_ne, hs⟩
    exact hpos_m.ne' <| measure_mono_null
      (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self) hsupp_zero
  have hc_step : ∀ (n : ℕ) (k : Fin (r + 1)), (k : ℕ) < n → c k = 0 := by
    intro n; induction n with
    | zero => intro _ hk; omega
    | succ n ih =>
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · exact ih k hlt
      · let g (s : ℝ) : EuclideanSpace ℝ (Fin (m 0)) :=
          ((1 / ((k : ℕ).factorial : ℝ)) • c k) + ∑ l ∈ Finset.univ.filter (k < ·),
            (s ^ ((l : ℕ) - (k : ℕ)) / ((l : ℕ).factorial : ℝ)) • c l
        have hg_cont : Continuous g := by dsimp [g]; fun_prop
        have hg0 : g 0 = (1 / ((k : ℕ).factorial : ℝ)) • c k := by
          dsimp [g]; rw [add_eq_left]; refine Finset.sum_eq_zero fun l hl ↦ ?_
          have : (k : ℕ) < (l : ℕ) := (Finset.mem_filter.mp hl).2
          rw [zero_pow (by omega), zero_div, zero_smul]
        have hg_eq_zero : ∀ s ∈ Set.Ioo 0 t, g s = 0 := fun s hs ↦ by
          have hmul : s ^ (k : ℕ) • g s = w s := by
            dsimp [g, w]; rw [smul_add, smul_smul, Finset.smul_sum, mul_one_div]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k),
              ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun l ↦ ¬ l < k)) (· = k)]
            have hlow : ∑ l ∈ Finset.univ.filter (· < k),
                (s ^ (l : ℕ) / ((l : ℕ).factorial : ℝ)) • c l = 0 :=
              Finset.sum_eq_zero fun l hl ↦ by
                have : (l : ℕ) < (k : ℕ) := (Finset.mem_filter.mp hl).2
                rw [ih l (by omega), smul_zero]
            have hmid : (Finset.univ.filter (fun l ↦ ¬ l < k)).filter (· = k) = {k} := by
              ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Finset.mem_singleton]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h.symm, h⟩⟩
            have hhi : (Finset.univ.filter (fun l ↦ ¬ l < k)).filter (· ≠ k) =
                Finset.univ.filter (k < ·) := by
              ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, ne_eq]
              exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle (Ne.symm hne),
                fun h ↦ ⟨le_of_lt h, ne_of_gt h⟩⟩
            rw [hlow, zero_add, hmid, Finset.sum_singleton, hhi]
            congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hkl : (k : ℕ) ≤ (l : ℕ) := le_of_lt (Finset.mem_filter.mp hl).2
            rw [smul_smul, ← mul_div_assoc, ← pow_add, Nat.add_sub_of_le hkl]
          rw [hw_zero s hs] at hmul
          exact (smul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hs.1.ne')
        have hIoo : Set.Ioo 0 t ∈ 𝓝[>] (0 : ℝ) :=
          mem_nhdsWithin.mpr ⟨Set.Iio t, isOpen_Iio, ht, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1⟩⟩
        have hg0_eq := tendsto_nhds_unique
          (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr'
            (EventuallyEq.symm (Filter.eventuallyEq_of_mem hIoo hg_eq_zero)))
        rw [hg0] at hg0_eq
        exact (smul_eq_zero.mp hg0_eq).resolve_left
          (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hv_block (k : Fin (r + 1)) : kolmogorovBlock k v = 0 :=
    injective_kolmogorovBlockProd hB k (by simpa [c] using hc_step (r + 1) k k.isLt)
  have hv_zero : v = 0 := by rw [← sum_kolmogorovBlockIncl_kolmogorovBlock v]; simp [hv_block]
  exact hx (congrArg (WithLp.ofLp (p := 2)) hv_zero)

/-- **Strict positive definiteness of $\mathcal{C}(t)$** (`\eqref{C-M}`, line 101) for $t > 0$
under `A₀.PosDef` and full column rank `(B k).rank = m k.succ`. -/
theorem posDef_kolmogorovCov {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t) :
    (kolmogorovCov A₀ B t).PosDef := by
  rw [kolmogorovCov_eq_conj_forward]
  have hinj : Function.Injective (kolmogorovExp B t).vecMul := fun u v huv ↦ by
    have hcongr := congrArg (fun w ↦ w ᵥ* kolmogorovExp B (-t)) huv
    simpa [Matrix.vecMul_vecMul] using hcongr
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_kolmogorovForwardCov hA₀ hB ht).mul_mul_conjTranspose_same hinj

/-- Inverse conjugation relation
$\mathcal{C}_{\mathrm{fwd}}(t)^{-1} = E(t)^* \mathcal{C}(t)^{-1} E(t)$. -/
theorem kolmogorovForwardCov_inv_eq {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosDef)
    {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t) :
    (kolmogorovForwardCov A₀ B t)⁻¹ =
      (kolmogorovExp B t)ᵀ * (kolmogorovCov A₀ B t)⁻¹ * kolmogorovExp B t := by
  have hC := posDef_kolmogorovCov hA₀ hB ht
  have hunit : IsUnit (kolmogorovCov A₀ B t).det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  have htr : (kolmogorovExp B (-t))ᵀ * (kolmogorovExp B t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, mul_kolmogorovExp_neg, Matrix.transpose_one]
  calc kolmogorovForwardCov A₀ B t *
          ((kolmogorovExp B t)ᵀ * (kolmogorovCov A₀ B t)⁻¹ * kolmogorovExp B t)
      = (kolmogorovExp B (-t) * kolmogorovCov A₀ B t * (kolmogorovExp B (-t))ᵀ) *
          ((kolmogorovExp B t)ᵀ * (kolmogorovCov A₀ B t)⁻¹ * kolmogorovExp B t) := by
        rw [kolmogorovForwardCov_eq_conj]
    _ = kolmogorovExp B (-t) *
          (kolmogorovCov A₀ B t * (((kolmogorovExp B (-t))ᵀ * (kolmogorovExp B t)ᵀ) *
            (kolmogorovCov A₀ B t)⁻¹)) * kolmogorovExp B t := by simp only [Matrix.mul_assoc]
    _ = kolmogorovExp B (-t) * (kolmogorovCov A₀ B t * (kolmogorovCov A₀ B t)⁻¹) *
          kolmogorovExp B t := by rw [htr, Matrix.one_mul]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one, kolmogorovExp_neg_mul]

/-- Dual quadratic-form identity
$\langle \mathcal{C}_{\mathrm{fwd}}(t)^{-1} E(-t) v, E(-t) v \rangle =
\langle \mathcal{C}(t)^{-1} v, v \rangle$. -/
theorem inner_kolmogorovForwardCov_inv_exp_neg {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosDef) {B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ}
    (hB : ∀ k : Fin r, (B k).rank = m k.succ) {t : ℝ} (ht : 0 < t) (v : KolmogorovSpace m) :
    ⟪(kolmogorovForwardCov A₀ B t)⁻¹.toEuclideanLin ((kolmogorovExp B (-t)).toEuclideanLin v),
        (kolmogorovExp B (-t)).toEuclideanLin v⟫_ℝ =
      ⟪(kolmogorovCov A₀ B t)⁻¹.toEuclideanLin v, v⟫_ℝ := by
  have hmul : (kolmogorovExp B t).toEuclideanLin ((kolmogorovExp B (-t)).toEuclideanLin v) = v := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_kolmogorovExp_neg,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [kolmogorovForwardCov_inv_eq hA₀ hB ht, Matrix.mul_assoc, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, inner_toEuclideanLin_transpose_right, Matrix.transpose_transpose,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, hmul]

/-- Weighted Cauchy–Schwarz inequality
$|\langle x, y \rangle| \le \sqrt{\langle C x, x \rangle} \sqrt{\langle C^{-1} y, y \rangle}$
for a real positive-definite matrix $C$. -/
theorem abs_inner_le_sqrt_posDef_mul_sqrt_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (x y : EuclideanSpace ℝ ι) :
    |⟪x, y⟫_ℝ| ≤ Real.sqrt ⟪C.toEuclideanLin x, x⟫_ℝ * Real.sqrt ⟪C⁻¹.toEuclideanLin y, y⟫_ℝ := by
  set S := posDefFactor hC
  have hxy : ⟪x, y⟫_ℝ = ⟪Sᵀ.toEuclideanLin x, S⁻¹.toEuclideanLin y⟫_ℝ := by
    rw [inner_toEuclideanLin_transpose_right, Matrix.transpose_transpose,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, posDefFactor_mul_inv hC,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hnx : ‖Sᵀ.toEuclideanLin x‖ ^ 2 = ⟪C.toEuclideanLin x, x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_right,
      Matrix.transpose_transpose, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      posDefFactor_mul_transpose hC, real_inner_comm]
  have hny : ‖S⁻¹.toEuclideanLin y‖ ^ 2 = ⟪C⁻¹.toEuclideanLin y, y⟫_ℝ := by
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    have hdot := dotProduct_posDefFactor_inv_mulVec hC y.ofLp
    simpa [dotProduct, sq, Matrix.toLpLin_apply, mul_comm] using hdot
  rw [hxy, ← hnx, ← hny, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

end CovarianceAndDilation

end Papers.arxiv_2411_13788
