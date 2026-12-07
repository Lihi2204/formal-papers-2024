module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Vankov Iliev, "On the Protection
   Against Noise for Measurement-Based Quantum Computation", arXiv:2412.11903 (v2),
   https://arxiv.org/abs/2412.11903. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11903.Operators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Product Eigenframes and Commuting Bipartite Observables on $\mathcal{H}^{\otimes 2}$

This module formalizes the two-qubit product eigenframes and commuting observables in Section 2
(`\label{5}`) of Valentin Vankov Iliev, *On the Protection Against Noise for Measurement-Based
Quantum Computation* (`arXiv:2412.11903v2`):

1. The product eigenframe $u_{\mu,\eta} u_{\nu,\zeta} = \{|u_{\mu,\eta}^{(k)}
   u_{\nu,\zeta}^{(\ell)}\rangle\}_{k,\ell \in \mathbb{Z}_2}$ (`prodEigenket`), its mutual
   orthonormality (`inner_prodEigenket`), frame expansion (`repr_prodEigenket`), and Parseval
   identity (`sum_norm_inner_prodEigenket_sq`).
2. The bipartite observables $\mathcal{A}_{\mu,\eta} = A_{\mu,\eta} \otimes
   \mathbb{I}_{\mathcal{H}}$ (`bipartiteLeftGate`) and $\mathcal{B}_{\nu,\zeta} =
   \mathbb{I}_{\mathcal{H}} \otimes A_{\nu,\zeta}$ (`bipartiteRightGate`), their
   self-adjointness, involutivity, commutativity
   (`commute_bipartiteLeftGate_bipartiteRightGate`), common eigenvector equations, and
   $\lambda_k$- / $\lambda_\ell$-eigenspace characterizations
   $\mathcal{H}_{\mathcal{A}_{\mu,\eta}}^{(k)} = H_{\mu,\eta}^{(k)} \otimes \mathcal{H}$ and
   $\mathcal{H}_{\mathcal{B}_{\nu,\zeta}}^{(\ell)} = \mathcal{H} \otimes H_{\nu,\zeta}^{(\ell)}$
   (`mem_leftEigenspace_iff`, `mem_rightEigenspace_iff`).

## Main declarations

- `Papers.arxiv_2412_11903.prodEigenket`,
  `Papers.arxiv_2412_11903.inner_prodEigenket`,
  `Papers.arxiv_2412_11903.repr_prodEigenket`,
  `Papers.arxiv_2412_11903.sum_norm_inner_prodEigenket_sq`:
  product eigenframe $u_{\mu,\eta} u_{\nu,\zeta}$ and Parseval identity on
  $\mathcal{H}^{\otimes 2}$.
- `Papers.arxiv_2412_11903.bipartiteLeftGate`, `Papers.arxiv_2412_11903.bipartiteRightGate`,
  `Papers.arxiv_2412_11903.commute_bipartiteLeftGate_bipartiteRightGate`,
  `Papers.arxiv_2412_11903.applyTwoMat_bipartiteLeftGate_prodEigenket`,
  `Papers.arxiv_2412_11903.applyTwoMat_bipartiteRightGate_prodEigenket`,
  `Papers.arxiv_2412_11903.mem_leftEigenspace_iff`,
  `Papers.arxiv_2412_11903.mem_rightEigenspace_iff`:
  commuting bipartite observables $\mathcal{A}_{\mu,\eta}, \mathcal{B}_{\nu,\zeta}$ and their
  joint spectral decomposition.

## Source correspondence

- `main.tex` (`arXiv:2412.11903v2`, `\label{5}`):
  - Product orthonormal frame $u_{\mu,\eta} u_{\nu,\zeta}$: `prodEigenket`,
    `inner_prodEigenket`, `repr_prodEigenket`, `sum_norm_inner_prodEigenket_sq`
  - Commuting operators $\mathcal{A}_{\mu,\eta}, \mathcal{B}_{\nu,\zeta}$ and eigenspaces
    $\mathcal{H}_{\mathcal{A}_{\mu,\eta}}^{(k)},
    \mathcal{H}_{\mathcal{B}_{\nu,\zeta}}^{(\ell)}$: `bipartiteLeftGate`,
    `bipartiteRightGate`, `isHermitian_bipartiteLeftGate`, `isHermitian_bipartiteRightGate`,
    `bipartiteLeftGate_mul_self`, `bipartiteRightGate_mul_self`,
    `commute_bipartiteLeftGate_bipartiteRightGate`,
    `applyTwoMat_bipartiteLeftGate_prodEigenket`,
    `applyTwoMat_bipartiteRightGate_prodEigenket`, `mem_leftEigenspace_iff`,
    `mem_rightEigenspace_iff`
-/

@[expose] public section

open Complex Matrix
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2412_11903

private lemma zmod_two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ k : ZMod 2, f k = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### Product eigenframe $u_{\mu,\eta} u_{\nu,\zeta}$ on $\mathcal{H}^{\otimes 2}$ -/

/-- Product eigenstate $|u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle \in
\mathcal{H}^{\otimes 2}$ for $(k, \ell) \in \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
noncomputable def prodEigenket (μ η ν ζ : ℝ) (k l : ZMod 2) : TwoQubit :=
  prodKet (blochEigenket μ η k) (blochEigenket ν ζ l)

/-- Definitional unfolding of `prodEigenket`. -/
lemma prodEigenket_def (μ η ν ζ : ℝ) (k l : ZMod 2) :
    prodEigenket μ η ν ζ k l = prodKet (blochEigenket μ η k) (blochEigenket ν ζ l) :=
  rfl

/-- The product eigenframe $u_{\mu,\eta} u_{\nu,\zeta}$ is orthonormal in
$\mathcal{H}^{\otimes 2}$. -/
@[simp]
theorem inner_prodEigenket (μ η ν ζ : ℝ) (k₁ l₁ k₂ l₂ : ZMod 2) :
    ⟪prodEigenket μ η ν ζ k₁ l₁, prodEigenket μ η ν ζ k₂ l₂⟫_ℂ =
      kroneckerDelta k₁ k₂ * kroneckerDelta l₁ l₂ := by
  rw [prodEigenket, prodEigenket, inner_prodKet, inner_blochEigenket, inner_blochEigenket]

/-- Expansion of any two-qubit state $\psi \in \mathcal{H}^{\otimes 2}$ in the product
orthonormal frame $\{|u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle\}$. -/
theorem repr_prodEigenket (μ η ν ζ : ℝ) (ψ : TwoQubit) :
    ∑ p : ZMod 2 × ZMod 2,
      ⟪prodEigenket μ η ν ζ p.1 p.2, ψ⟫_ℂ • prodEigenket μ η ν ζ p.1 p.2 = ψ := by
  ext ⟨a, b⟩
  let uA (l : ZMod 2) : SingleQubit := WithLp.toLp 2 (fun k ↦ ψ.ofLp (k, l))
  have h1 := congrArg (fun v : SingleQubit ↦ v.ofLp a) (repr_blochEigenket μ η (uA b))
  simp only [sum_zmod_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply] at h1
  let vK (k : ZMod 2) : SingleQubit :=
    WithLp.toLp 2 (fun l ↦ ∑ i : ZMod 2, ψ.ofLp (i, l) *
      starRingEnd ℂ ((blochEigenket μ η k).ofLp i))
  have h2_0 := congrArg (fun v : SingleQubit ↦ v.ofLp b) (repr_blochEigenket ν ζ (vK 0))
  have h2_1 := congrArg (fun v : SingleQubit ↦ v.ofLp b) (repr_blochEigenket ν ζ (vK 1))
  simp only [sum_zmod_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply] at h2_0 h2_1
  dsimp [vK, uA] at h1 h2_0 h2_1
  simp only [sum_zmod_two] at h2_0 h2_1
  simp only [Fintype.sum_prod_type, sum_zmod_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    prodEigenket, prodKet_apply, PiLp.inner_apply, RCLike.inner_apply, map_mul]
  linear_combination
    (blochEigenket μ η 0).ofLp a * h2_0 + (blochEigenket μ η 1).ofLp a * h2_1 + h1

/-- Parseval identity for the product eigenframe $u_{\mu,\eta} u_{\nu,\zeta}$ on
$\mathcal{H}^{\otimes 2}$:
$\sum_{k,\ell \in \mathbb{Z}_2} |\langle u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)} \mid \psi
\rangle|^2 = \|\psi\|^2$. -/
theorem sum_norm_inner_prodEigenket_sq (μ η ν ζ : ℝ) (ψ : TwoQubit) :
    ∑ p : ZMod 2 × ZMod 2, ‖⟪prodEigenket μ η ν ζ p.1 p.2, ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hinner :
      ⟪ψ, ψ⟫_ℂ =
        ∑ p : ZMod 2 × ZMod 2, ((‖⟪prodEigenket μ η ν ζ p.1 p.2, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← repr_prodEigenket μ η ν ζ ψ]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_prodEigenket,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [Fintype.sum_prod_type, sum_zmod_two, kroneckerDelta_self, kroneckerDelta_zero_one,
      kroneckerDelta_one_zero, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hre := congrArg Complex.re hinner
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq] at hre
  simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre.symm

/-! ### Commuting bipartite observables $\mathcal{A}_{\mu,\eta}, \mathcal{B}_{\nu,\zeta}$ -/

/-- First-subsystem bipartite observable $\mathcal{A}_{\mu,\eta} = A_{\mu,\eta} \otimes
\mathbb{I}_{\mathcal{H}}$ on $\mathcal{H}^{\otimes 2}$. -/
noncomputable def bipartiteLeftGate (μ η : ℝ) :
    Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  bipartiteOp (blochGate μ η) 1

/-- Second-subsystem bipartite observable $\mathcal{B}_{\nu,\zeta} = \mathbb{I}_{\mathcal{H}}
\otimes A_{\nu,\zeta}$ on $\mathcal{H}^{\otimes 2}$. -/
noncomputable def bipartiteRightGate (ν ζ : ℝ) :
    Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  bipartiteOp 1 (blochGate ν ζ)

/-- `bipartiteLeftGate μ η` is self-adjoint. -/
theorem isHermitian_bipartiteLeftGate (μ η : ℝ) : (bipartiteLeftGate μ η).IsHermitian := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  have hH := congrFun₂ (isHermitian_blochGate μ η) k₁ k₂
  simp only [Matrix.conjTranspose_apply, star_def] at hH
  simp only [bipartiteLeftGate, bipartiteOp_apply, Matrix.conjTranspose_apply, star_def,
    star_mul', ← hH, Matrix.one_apply]
  by_cases hl : l₁ = l₂ <;> simp [hl, eq_comm]

/-- `bipartiteRightGate ν ζ` is self-adjoint. -/
theorem isHermitian_bipartiteRightGate (ν ζ : ℝ) : (bipartiteRightGate ν ζ).IsHermitian := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  have hH := congrFun₂ (isHermitian_blochGate ν ζ) l₁ l₂
  simp only [Matrix.conjTranspose_apply, star_def] at hH
  simp only [bipartiteRightGate, bipartiteOp_apply, Matrix.conjTranspose_apply, star_def,
    star_mul', ← hH, Matrix.one_apply]
  by_cases hk : k₁ = k₂ <;> simp [hk, eq_comm]

/-- `bipartiteLeftGate μ η` is involutive: $\mathcal{A}_{\mu,\eta}^2 = 1$. -/
@[simp]
theorem bipartiteLeftGate_mul_self (μ η : ℝ) :
    bipartiteLeftGate μ η * bipartiteLeftGate μ η = 1 := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  have hsq := congrFun₂ (blochGate_mul_self μ η) k₁ k₂
  simp only [bipartiteLeftGate, bipartiteOp_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    sum_zmod_two, Matrix.one_apply, Prod.mk.injEq] at hsq ⊢
  rcases zmod_two_cases k₁ with rfl | rfl <;> rcases zmod_two_cases l₁ with rfl | rfl <;>
    rcases zmod_two_cases k₂ with rfl | rfl <;> rcases zmod_two_cases l₂ with rfl | rfl <;>
    simp_all

/-- `bipartiteRightGate ν ζ` is involutive: $\mathcal{B}_{\nu,\zeta}^2 = 1$. -/
@[simp]
theorem bipartiteRightGate_mul_self (ν ζ : ℝ) :
    bipartiteRightGate ν ζ * bipartiteRightGate ν ζ = 1 := by
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  have hsq := congrFun₂ (blochGate_mul_self ν ζ) l₁ l₂
  simp only [bipartiteRightGate, bipartiteOp_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    sum_zmod_two, Matrix.one_apply, Prod.mk.injEq] at hsq ⊢
  rcases zmod_two_cases k₁ with rfl | rfl <;> rcases zmod_two_cases l₁ with rfl | rfl <;>
    rcases zmod_two_cases k₂ with rfl | rfl <;> rcases zmod_two_cases l₂ with rfl | rfl <;>
    simp_all

/-- The bipartite observables $\mathcal{A}_{\mu,\eta}$ and $\mathcal{B}_{\nu,\zeta}$ commute on
$\mathcal{H}^{\otimes 2}$. -/
theorem commute_bipartiteLeftGate_bipartiteRightGate (μ η ν ζ : ℝ) :
    Commute (bipartiteLeftGate μ η) (bipartiteRightGate ν ζ) := by
  rw [Commute, SemiconjBy]
  ext ⟨k₁, l₁⟩ ⟨k₂, l₂⟩
  simp only [bipartiteLeftGate, bipartiteRightGate, bipartiteOp_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, sum_zmod_two, Matrix.one_apply]
  rcases zmod_two_cases k₁ with rfl | rfl <;> rcases zmod_two_cases l₁ with rfl | rfl <;>
    rcases zmod_two_cases k₂ with rfl | rfl <;> rcases zmod_two_cases l₂ with rfl | rfl <;>
    simp [mul_comm]

/-- Joint eigenvector equation for $\mathcal{A}_{\mu,\eta}$ on the product eigenframe:
$\mathcal{A}_{\mu,\eta} |u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle =
\lambda_k |u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle$. -/
theorem applyTwoMat_bipartiteLeftGate_prodEigenket (μ η ν ζ : ℝ) (k l : ZMod 2) :
    applyTwoMat (bipartiteLeftGate μ η) (prodEigenket μ η ν ζ k l) =
      (spinEigenvalue k : ℂ) • prodEigenket μ η ν ζ k l := by
  have hid : applySingleMat (1 : Matrix (ZMod 2) (ZMod 2) ℂ) (blochEigenket ν ζ l) =
      blochEigenket ν ζ l := by
    ext j
    simp [Matrix.one_apply]
  rw [bipartiteLeftGate, prodEigenket, applyTwoMat_bipartiteOp_prodKet,
    applySingleMat_blochGate_blochEigenket, hid]
  ext ⟨a, b⟩
  simp [mul_assoc]

/-- Joint eigenvector equation for $\mathcal{B}_{\nu,\zeta}$ on the product eigenframe:
$\mathcal{B}_{\nu,\zeta} |u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle =
\lambda_\ell |u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle$. -/
theorem applyTwoMat_bipartiteRightGate_prodEigenket (μ η ν ζ : ℝ) (k l : ZMod 2) :
    applyTwoMat (bipartiteRightGate ν ζ) (prodEigenket μ η ν ζ k l) =
      (spinEigenvalue l : ℂ) • prodEigenket μ η ν ζ k l := by
  have hid : applySingleMat (1 : Matrix (ZMod 2) (ZMod 2) ℂ) (blochEigenket μ η k) =
      blochEigenket μ η k := by
    ext j
    simp [Matrix.one_apply]
  rw [bipartiteRightGate, prodEigenket, applyTwoMat_bipartiteOp_prodKet, hid,
    applySingleMat_blochGate_blochEigenket]
  ext ⟨a, b⟩
  simp [mul_left_comm]

private lemma inner_applyTwoMat_of_isHermitian
    {M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ} (hM : M.IsHermitian)
    (φ ψ : TwoQubit) :
    ⟪applyTwoMat M φ, ψ⟫_ℂ = ⟪φ, applyTwoMat M ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, applyTwoMat_apply, RCLike.inner_apply, starRingEnd_apply,
    star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hH : star (M b a) = M a b := by
    simpa [Matrix.conjTranspose_apply] using congrFun₂ hM a b
  rw [hH]
  ring

/-- Characterization of the $\lambda_k$-eigenspace $\mathcal{H}_{\mathcal{A}_{\mu,\eta}}^{(k)} =
H_{\mu,\eta}^{(k)} \otimes \mathcal{H}$ as the span of
$\{|u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(0)}\rangle,
|u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(1)}\rangle\}$. -/
theorem mem_leftEigenspace_iff (μ η ν ζ : ℝ) (k : ZMod 2) (ψ : TwoQubit) :
    applyTwoMat (bipartiteLeftGate μ η) ψ = (spinEigenvalue k : ℂ) • ψ ↔
      ψ ∈ Submodule.span ℂ {prodEigenket μ η ν ζ k 0, prodEigenket μ η ν ζ k 1} := by
  constructor
  · intro hψ
    have hcoeff : ∀ l : ZMod 2, ⟪prodEigenket μ η ν ζ (k + 1) l, ψ⟫_ℂ = 0 := by
      intro l
      have h1 :
          ⟪applyTwoMat (bipartiteLeftGate μ η) (prodEigenket μ η ν ζ (k + 1) l), ψ⟫_ℂ =
            (spinEigenvalue (k + 1) : ℂ) * ⟪prodEigenket μ η ν ζ (k + 1) l, ψ⟫_ℂ := by
        rw [applyTwoMat_bipartiteLeftGate_prodEigenket, inner_smul_left, Complex.conj_ofReal]
      have h2 :
          ⟪prodEigenket μ η ν ζ (k + 1) l, applyTwoMat (bipartiteLeftGate μ η) ψ⟫_ℂ =
            (spinEigenvalue k : ℂ) * ⟪prodEigenket μ η ν ζ (k + 1) l, ψ⟫_ℂ := by
        rw [hψ, inner_smul_right]
      have heq :
          (spinEigenvalue (k + 1) : ℂ) * ⟪prodEigenket μ η ν ζ (k + 1) l, ψ⟫_ℂ =
            (spinEigenvalue k : ℂ) * ⟪prodEigenket μ η ν ζ (k + 1) l, ψ⟫_ℂ := by
        rw [← h1, ← h2, inner_applyTwoMat_of_isHermitian (isHermitian_bipartiteLeftGate μ η)]
      rw [spinEigenvalue_add_one, Complex.ofReal_neg, neg_mul] at heq
      have hne : (spinEigenvalue k : ℂ) ≠ 0 := by
        rcases zmod_two_cases k with rfl | rfl <;> simp
      have h2zero :
          (2 : ℂ) * ((spinEigenvalue k : ℂ) * ⟪prodEigenket μ η ν ζ (k + 1) l, ψ⟫_ℂ) = 0 := by
        linear_combination -heq
      have hmul0 : (spinEigenvalue k : ℂ) * ⟪prodEigenket μ η ν ζ (k + 1) l, ψ⟫_ℂ = 0 :=
        (mul_eq_zero.mp h2zero).resolve_left (by norm_num)
      exact (mul_eq_zero.mp hmul0).resolve_left hne
    have hsum := repr_prodEigenket μ η ν ζ ψ
    simp only [Fintype.sum_prod_type, sum_zmod_two] at hsum
    rw [Submodule.mem_span_pair]
    rcases zmod_two_cases k with rfl | rfl
    · refine ⟨⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ, ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ, ?_⟩
      have hc0 : ⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ = 0 := by simpa using hcoeff 0
      have hc1 : ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ = 0 := by simpa using hcoeff 1
      calc
        ⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 0 +
            ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 1
          = (⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 0 +
              ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 1) +
            (⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 0 +
              ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 1) := by
            rw [hc0, hc1]
            module
        _ = ψ := hsum
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      refine ⟨⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ, ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ, ?_⟩
      have hc0 : ⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ = 0 := by simpa [h11] using hcoeff 0
      have hc1 : ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ = 0 := by simpa [h11] using hcoeff 1
      calc
        ⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 0 +
            ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 1
          = (⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 0 +
              ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 1) +
            (⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 0 +
              ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 1) := by
            rw [hc0, hc1]
            module
        _ = ψ := hsum
  · intro hψ
    rw [Submodule.mem_span_pair] at hψ
    obtain ⟨c₀, c₁, rfl⟩ := hψ
    rw [map_add, map_smul, map_smul, applyTwoMat_bipartiteLeftGate_prodEigenket,
      applyTwoMat_bipartiteLeftGate_prodEigenket]
    module

/-- Characterization of the $\lambda_\ell$-eigenspace
$\mathcal{H}_{\mathcal{B}_{\nu,\zeta}}^{(\ell)} = \mathcal{H} \otimes H_{\nu,\zeta}^{(\ell)}$
as the span of $\{|u_{\mu,\eta}^{(0)} u_{\nu,\zeta}^{(\ell)}\rangle,
|u_{\mu,\eta}^{(1)} u_{\nu,\zeta}^{(\ell)}\rangle\}$. -/
theorem mem_rightEigenspace_iff (μ η ν ζ : ℝ) (l : ZMod 2) (ψ : TwoQubit) :
    applyTwoMat (bipartiteRightGate ν ζ) ψ = (spinEigenvalue l : ℂ) • ψ ↔
      ψ ∈ Submodule.span ℂ {prodEigenket μ η ν ζ 0 l, prodEigenket μ η ν ζ 1 l} := by
  constructor
  · intro hψ
    have hcoeff : ∀ k : ZMod 2, ⟪prodEigenket μ η ν ζ k (l + 1), ψ⟫_ℂ = 0 := by
      intro k
      have h1 :
          ⟪applyTwoMat (bipartiteRightGate ν ζ) (prodEigenket μ η ν ζ k (l + 1)), ψ⟫_ℂ =
            (spinEigenvalue (l + 1) : ℂ) * ⟪prodEigenket μ η ν ζ k (l + 1), ψ⟫_ℂ := by
        rw [applyTwoMat_bipartiteRightGate_prodEigenket, inner_smul_left, Complex.conj_ofReal]
      have h2 :
          ⟪prodEigenket μ η ν ζ k (l + 1), applyTwoMat (bipartiteRightGate ν ζ) ψ⟫_ℂ =
            (spinEigenvalue l : ℂ) * ⟪prodEigenket μ η ν ζ k (l + 1), ψ⟫_ℂ := by
        rw [hψ, inner_smul_right]
      have heq :
          (spinEigenvalue (l + 1) : ℂ) * ⟪prodEigenket μ η ν ζ k (l + 1), ψ⟫_ℂ =
            (spinEigenvalue l : ℂ) * ⟪prodEigenket μ η ν ζ k (l + 1), ψ⟫_ℂ := by
        rw [← h1, ← h2, inner_applyTwoMat_of_isHermitian (isHermitian_bipartiteRightGate ν ζ)]
      rw [spinEigenvalue_add_one, Complex.ofReal_neg, neg_mul] at heq
      have hne : (spinEigenvalue l : ℂ) ≠ 0 := by
        rcases zmod_two_cases l with rfl | rfl <;> simp
      have h2zero :
          (2 : ℂ) * ((spinEigenvalue l : ℂ) * ⟪prodEigenket μ η ν ζ k (l + 1), ψ⟫_ℂ) = 0 := by
        linear_combination -heq
      have hmul0 : (spinEigenvalue l : ℂ) * ⟪prodEigenket μ η ν ζ k (l + 1), ψ⟫_ℂ = 0 :=
        (mul_eq_zero.mp h2zero).resolve_left (by norm_num)
      exact (mul_eq_zero.mp hmul0).resolve_left hne
    have hsum := repr_prodEigenket μ η ν ζ ψ
    simp only [Fintype.sum_prod_type, sum_zmod_two] at hsum
    rw [Submodule.mem_span_pair]
    rcases zmod_two_cases l with rfl | rfl
    · refine ⟨⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ, ⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ, ?_⟩
      have hc0 : ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ = 0 := by simpa using hcoeff 0
      have hc1 : ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ = 0 := by simpa using hcoeff 1
      calc
        ⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 0 +
            ⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 0
          = (⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 0 +
              ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 1) +
            (⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 0 +
              ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 1) := by
            rw [hc0, hc1]
            module
        _ = ψ := hsum
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      refine ⟨⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ, ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ, ?_⟩
      have hc0 : ⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ = 0 := by simpa [h11] using hcoeff 0
      have hc1 : ⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ = 0 := by simpa [h11] using hcoeff 1
      calc
        ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 1 +
            ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 1
          = (⟪prodEigenket μ η ν ζ 0 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 0 +
              ⟪prodEigenket μ η ν ζ 0 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 0 1) +
            (⟪prodEigenket μ η ν ζ 1 0, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 0 +
              ⟪prodEigenket μ η ν ζ 1 1, ψ⟫_ℂ • prodEigenket μ η ν ζ 1 1) := by
            rw [hc0, hc1]
            module
        _ = ψ := hsum
  · intro hψ
    rw [Submodule.mem_span_pair] at hψ
    obtain ⟨c₀, c₁, rfl⟩ := hψ
    rw [map_add, map_smul, map_smul, applyTwoMat_bipartiteRightGate_prodEigenket,
      applyTwoMat_bipartiteRightGate_prodEigenket]
    module

end Papers.arxiv_2412_11903
