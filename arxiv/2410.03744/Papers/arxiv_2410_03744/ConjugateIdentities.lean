module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.CopolarAndGreedy
public import Papers.arxiv_2410_03744.ConjugateMatrix
public import PaperLib.Analysis.Matrix.SchurTriangular

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Spectral and Invariance Identities for Conjugate Matrices

Formalization of the spectral and invariance properties of any matrix conjugate `IsConjugateMatrix`
in Section 4.2 (L1330–1385) of Petr Blaschke's *Coval description of the boundary of a numerical
range and the secondary values of a matrix* (`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.diag_eq_star_diag_of_isConjugateMatrix`:
  simultaneously upper-triangular conjugate pairs have conjugate diagonals.
- `Papers.arxiv_2410_03744.det_linear_sub_isConjugateMatrix`,
  `Papers.arxiv_2410_03744.mvPolynomial_det_linear_sub_isConjugateMatrix`:
  $\det(xI - y\bar{A} - zA) = \prod_j (x - y\bar{\lambda}_j - z\lambda_j)$.
- `Papers.arxiv_2410_03744.trace_pow_mul_isConjugateMatrix`,
  `Papers.arxiv_2410_03744.nonNormalityTrace_one_eq_normalityDepartureSq`,
  `Papers.arxiv_2410_03744.nonNormalityTrace_indep`,
  `Papers.arxiv_2410_03744.isConjugateMatrix_eq_conjTranspose_of_isStarNormal`,
  `Papers.arxiv_2410_03744.trace_adjugate_mul_isConjugateMatrix_eq_sum`:
  trace formulas, departure from normality $t_1(A) = \Delta_{\mathrm{F}}^2(A)$, independence from
  the choice of conjugate, and the resolvent adjugate trace identity.

## Source correspondence

- `covalnumrange3rev.tex` §4.2 (L1330–1385).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix

/-! ### Invariance and Spectral Identities for Arbitrary `IsConjugateMatrix A Abar` -/

section IsConjugateMatrixIdentities

private lemma pow_sub_mulVec_eq_zero_of_isConjugateMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A Abar : Matrix n n ℂ} (hcomm : Commute Abar A)
    (heig : ∀ (v : n → ℂ) (μ : ℂ), A *ᵥ v = μ • v → Abar *ᵥ v = star μ • v) :
    ∀ (k : ℕ) (μ : ℂ) (v : n → ℂ),
      (A - μ • (1 : Matrix n n ℂ)) ^ k *ᵥ v = 0 →
      (Abar - star μ • (1 : Matrix n n ℂ)) ^ k *ᵥ v = 0 := by
  intro k
  induction k with
  | zero =>
    intro μ v hv
    simpa using hv
  | succ k ih =>
    intro μ v hv
    have hcomm_sub : Commute (Abar - star μ • (1 : Matrix n n ℂ))
        (A - μ • (1 : Matrix n n ℂ)) :=
      (hcomm.sub_right (Commute.smul_right (Commute.one_right _) _)).sub_left
        (Commute.smul_left (Commute.one_left _) _)
    have hv' : (A - μ • (1 : Matrix n n ℂ)) ^ k *ᵥ ((A - μ • (1 : Matrix n n ℂ)) *ᵥ v) = 0 := by
      rwa [mulVec_mulVec, ← pow_succ]
    have hih := ih μ ((A - μ • (1 : Matrix n n ℂ)) *ᵥ v) hv'
    rw [mulVec_mulVec, hcomm_sub.pow_left k, ← mulVec_mulVec] at hih
    have heig_z : A *ᵥ ((Abar - star μ • (1 : Matrix n n ℂ)) ^ k *ᵥ v) =
        μ • ((Abar - star μ • (1 : Matrix n n ℂ)) ^ k *ᵥ v) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hih
      exact hih
    have hres := heig _ μ heig_z
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hres, sub_self]

private lemma upperTriangular_pow_sub_mulVec_diag {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsUpperTriangular) (k : Fin N) :
    ∀ (m : ℕ) (ν : ℂ) (v : Fin N → ℂ),
      (∀ j, k < j → v j = 0) →
      (∀ j, k < j → ((M - ν • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ m *ᵥ v) j = 0) ∧
      ((M - ν • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ m *ᵥ v) k = (M k k - ν) ^ m * v k := by
  have hstep : ∀ (ν : ℂ) (v : Fin N → ℂ), (∀ j, k < j → v j = 0) →
      (∀ j, k < j → ((M - ν • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v) j = 0) ∧
      ((M - ν • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v) k = (M k k - ν) * v k := by
    intro ν v hv
    have htri : (M - ν • (1 : Matrix (Fin N) (Fin N) ℂ)).IsUpperTriangular := by
      intro i j hji
      have hji' : j < i := hji
      simp [hM hji', one_apply_ne (ne_of_gt hji')]
    refine ⟨fun j hkj ↦ ?_, ?_⟩
    · rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases lt_or_ge l j with hlj | hjl
      · rw [htri hlj, zero_mul]
      · rw [hv l (lt_of_lt_of_le hkj hjl), mul_zero]
    · rw [mulVec, dotProduct]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        rcases lt_or_ge l k with hlk' | hkl
        · rw [htri hlk', zero_mul]
        · rw [hv l (lt_of_le_of_ne hkl hlk.symm), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ k) h
  intro m
  induction m with
  | zero =>
    intro ν v hv
    exact ⟨fun j hj ↦ by simpa using hv j hj, by simp⟩
  | succ m ih =>
    intro ν v hv
    obtain ⟨hw1, hw2⟩ := hstep ν v hv
    obtain ⟨hz1, hz2⟩ := ih ν ((M - ν • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v) hw1
    rw [pow_succ, ← mulVec_mulVec]
    refine ⟨hz1, ?_⟩
    rw [hz2, hw2]
    ring

/-- If two upper-triangular matrices `T` and `Tbar` satisfy `IsConjugateMatrix T Tbar`, then
every diagonal entry of `Tbar` is the complex conjugate of the corresponding diagonal entry of
`T`. -/
theorem diag_eq_star_diag_of_isConjugateMatrix {N : ℕ} {T Tbar : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsUpperTriangular) (hTbar : Tbar.IsUpperTriangular)
    (hconj : IsConjugateMatrix T Tbar) :
    ∀ k : Fin N, Tbar k k = star (T k k) := by
  intro k
  rw [isConjugateMatrix_iff] at hconj
  let Vk : Submodule ℂ (Fin N → ℂ) :=
    { carrier := {v | ∀ j, k < j → v j = 0}
      add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ ha j hj ↦ by simp [ha j hj] }
  have hVk_inv : ∀ v ∈ Vk, T.mulVecLin v ∈ Vk := fun v hv j hj ↦ by
    rw [Matrix.mulVecLin_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases lt_or_ge l j with hlj | hjl
    · rw [hT hlj, zero_mul]
    · rw [hv l (lt_of_lt_of_le hj hjl), mul_zero]
  let TV : Module.End ℂ ↥Vk := T.mulVecLin.restrict hVk_inv
  have hsup : ⨆ ν : ℂ, TV.maxGenEigenspace ν = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top TV
  let e_k : ↥Vk := ⟨Pi.single k 1, fun j hj ↦ Pi.single_eq_of_ne (ne_of_gt hj) 1⟩
  have he_mem : e_k ∈ ⨆ ν : ℂ, TV.maxGenEigenspace ν := hsup.symm ▸ Submodule.mem_top
  obtain ⟨f, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp _ _).mp he_mem
  have hpow_restr : ∀ (m : ℕ) (ν : ℂ) (x : ↥Vk),
      (((TV - ν • (1 : Module.End ℂ ↥Vk)) ^ m) x : Fin N → ℂ) =
        (T - ν • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ m *ᵥ (x : Fin N → ℂ) := by
    intro m ν x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', ← mulVec_mulVec, ← ih]
      simp only [TV, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.restrict_apply,
        Matrix.mulVecLin_apply, one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul,
        sub_mulVec, smul_mulVec, one_mulVec]
  have hf_k_zero : ∀ ν : ℂ, ν ≠ T k k → ((f ν : ↥Vk) : Fin N → ℂ) k = 0 := by
    intro ν hν
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace TV ν (f ν)).mp (f ν).2
    have hm_vec : ((T - ν • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ m *ᵥ
        ((f ν : ↥Vk) : Fin N → ℂ)) k = 0 := by
      have h0 := congrArg (fun x : ↥Vk ↦ (x : Fin N → ℂ) k) hm
      rwa [hpow_restr m ν (f ν)] at h0
    rw [(upperTriangular_pow_sub_mulVec_diag hT k m ν _ ((f ν : ↥Vk)).2).2] at hm_vec
    rcases mul_eq_zero.mp hm_vec with hpow0 | hfk0
    · exact absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)).symm hν
    · exact hfk0
  have hsum_k : ((f (T k k) : ↥Vk) : Fin N → ℂ) k = 1 := by
    have h1 : (e_k : Fin N → ℂ) k = 1 := by simp [e_k]
    have hsum_vec : (∑ ν ∈ f.support, ((f ν : ↥Vk) : Fin N → ℂ)) k = (e_k : Fin N → ℂ) k := by
      have hcoe := congrArg (fun x : ↥Vk ↦ (x : Fin N → ℂ) k) hf_sum
      simpa only [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum,
        Submodule.coe_sum, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype] using hcoe
    rw [h1, Finset.sum_apply] at hsum_vec
    by_cases hmem : T k k ∈ f.support
    · have hzero : ∑ ν ∈ f.support.erase (T k k), ((f ν : ↥Vk) : Fin N → ℂ) k = 0 :=
        Finset.sum_eq_zero fun ν hν ↦ hf_k_zero ν (Finset.mem_erase.mp hν).1
      rw [← Finset.add_sum_erase _ _ hmem, hzero, add_zero] at hsum_vec
      exact hsum_vec
    · rw [Finset.sum_eq_zero (fun ν hν ↦ hf_k_zero ν (fun heq ↦ hmem (heq ▸ hν)))] at hsum_vec
      exact absurd hsum_vec zero_ne_one
  let w : Fin N → ℂ := ((f (T k k) : ↥Vk) : Fin N → ℂ)
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace TV (T k k) (f (T k k))).mp (f (T k k)).2
  have hw_pow : (T - T k k • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ m *ᵥ w = 0 := by
    have hcoe := congrArg (fun x : ↥Vk ↦ (x : Fin N → ℂ)) hm
    simpa [hpow_restr m (T k k) (f (T k k)), w] using hcoe
  have hw_bar : (Tbar - star (T k k) • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ m *ᵥ w = 0 :=
    pow_sub_mulVec_eq_zero_of_isConjugateMatrix hconj.1 hconj.2 m (T k k) w hw_pow
  have hk_bar := congrFun hw_bar k
  have hw_k : w k = 1 := hsum_k
  rw [(upperTriangular_pow_sub_mulVec_diag hTbar k m (star (T k k)) w ((f (T k k) : ↥Vk)).2).2,
    hw_k, mul_one, Pi.zero_apply] at hk_bar
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hk_bar)

private lemma isConjugateMatrix_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : n ≃ m) {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    IsConjugateMatrix (reindex e e A) (reindex e e Abar) := by
  classical
  let φ := reindexAlgEquiv ℂ ℂ e
  rw [isConjugateMatrix_iff] at hconj ⊢
  refine ⟨hconj.1.map φ.toRingHom, fun v μ hv ↦ ?_⟩
  have hmulVec (M : Matrix n n ℂ) (w : m → ℂ) (i : n) :
      (M *ᵥ (w ∘ e)) i = (reindex e e M *ᵥ w) (e i) := by
    rw [mulVec, dotProduct, mulVec, dotProduct,
      ← e.sum_comp fun y ↦ (reindex e e M) (e i) y * w y]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [reindex_apply]
  have hv' : A *ᵥ (v ∘ e) = μ • (v ∘ e) := by
    ext i
    rw [hmulVec A v i]
    exact congrFun hv (e i)
  have hbar' := hconj.2 (v ∘ e) μ hv'
  ext j
  have hj := congrFun hbar' (e.symm j)
  rw [hmulVec Abar v (e.symm j), e.apply_symm_apply] at hj
  simpa using hj

private lemma diag_eq_star_diag_of_isConjugateMatrix_linearOrder {n : Type*} [Fintype n]
    [LinearOrder n] {T Tbar : Matrix n n ℂ} (hT : T.IsUpperTriangular)
    (hTbar : Tbar.IsUpperTriangular) (hconj : IsConjugateMatrix T Tbar) :
    ∀ k : n, Tbar k k = star (T k k) := by
  let e : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  let T' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    reindex e.toEquiv e.toEquiv T
  let Tbar' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    reindex e.toEquiv e.toEquiv Tbar
  have hT' : T'.IsUpperTriangular := hT.submatrix_of_strictMono e.symm.strictMono
  have hTbar' : Tbar'.IsUpperTriangular := hTbar.submatrix_of_strictMono e.symm.strictMono
  have hconj' : IsConjugateMatrix T' Tbar' := isConjugateMatrix_reindex e.toEquiv hconj
  intro k
  have h := diag_eq_star_diag_of_isConjugateMatrix hT' hTbar' hconj' (e k)
  simpa [T', Tbar', reindex_apply] using h

private lemma exists_unitary_schur_isConjugateMatrix {n : Type*} [Fintype n] [LinearOrder n]
    {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    ∃ U ∈ unitaryGroup n ℂ,
      (star U * A * U).IsUpperTriangular ∧
      (star U * Abar * U).IsUpperTriangular ∧
      ∀ k : n, (star U * Abar * U) k k = star ((star U * A * U) k k) := by
  let F : Bool → Matrix n n ℂ := fun b ↦ if b then Abar else A
  have hpair : Pairwise fun b₁ b₂ : Bool ↦ Commute (F b₁) (F b₂) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact ((isConjugateMatrix_iff).mp hconj).1.symm
    · exact ((isConjugateMatrix_iff).mp hconj).1
    · exact absurd rfl hne
  obtain ⟨U, hU, htri⟩ :=
    Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute F hpair
  have hTA : (star U * A * U).IsUpperTriangular := htri false
  have hTAbar : (star U * Abar * U).IsUpperTriangular := htri true
  have hdiag := diag_eq_star_diag_of_isConjugateMatrix_linearOrder hTA hTAbar
    (isConjugateMatrix_conj_unitary hconj hU)
  exact ⟨U, hU, hTA, hTAbar, hdiag⟩

section ConjugateIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Determinant formula (L1380)** for any matrix conjugate `Abar`:
$\det(xI - y\bar{A} - zA) = \prod_{j=1}^n (x - y\bar{\lambda}_j - z\lambda_j)$. -/
theorem det_linear_sub_isConjugateMatrix {A Abar : Matrix n n ℂ}
    (hconj : IsConjugateMatrix A Abar) (x y z : ℂ) :
    (x • (1 : Matrix n n ℂ) - y • Abar - z • A).det =
      (A.charpoly.roots.map fun lam ↦ x - y * star lam - z * lam).prod := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' := reindex e e A
  let Abar' := reindex e e Abar
  obtain ⟨U, hU, hTA, hTAbar, hdiag⟩ :=
    exists_unitary_schur_isConjugateMatrix (isConjugateMatrix_reindex e hconj)
  let T := star U * A' * U
  let Tbar := star U * Abar' * U
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hconj_lin : star U * (x • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) -
        y • Abar' - z • A') * U =
      x • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - y • Tbar - z • T := by
    simp only [T, Tbar, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
  have htri_lin : (x • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) -
        y • Tbar - z • T).IsUpperTriangular := by
    intro i j hji
    have hji' : j < i := hji
    have hT0 : T i j = 0 := hTA hji'
    have hTbar0 : Tbar i j = 0 := hTAbar hji'
    have h10 : (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) i j = 0 :=
      Matrix.one_apply_ne (ne_of_gt hji')
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hT0, hTbar0, h10, mul_zero,
      sub_zero]
  have hre_mat : reindex e e (x • (1 : Matrix n n ℂ) - y • Abar - z • A) =
      x • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) - y • Abar' - z • A' := by
    ext i j
    by_cases hij : i = j <;> simp [A', Abar', reindex_apply, hij]
  have hdet_eq : (x • (1 : Matrix n n ℂ) - y • Abar - z • A).det =
      (x • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) -
        y • Tbar - z • T).det := by
    rw [← det_reindex_self e, hre_mat, ← hconj_lin, det_mul, det_mul, mul_right_comm, ← det_mul,
      hUU, det_one, one_mul]
  have hroots : A.charpoly.roots = Finset.univ.val.map fun k ↦ T k k := by
    rw [← charpoly_reindex e A]
    exact Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hTA
  rw [hdet_eq, Matrix.det_of_isUpperTriangular htri_lin, hroots, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : Tbar k k = star (T k k) := hdiag k
  simp only [Function.comp_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  rw [hk]

/-- Multivariate polynomial determinant identity for any `IsConjugateMatrix A Abar`:
$\det(X_0 I - X_1 \bar{A} - X_2 A) = \prod_{j=1}^n (X_0 - \bar{\lambda}_j X_1 - \lambda_j X_2)$. -/
theorem mvPolynomial_det_linear_sub_isConjugateMatrix {A Abar : Matrix n n ℂ}
    (hconj : IsConjugateMatrix A Abar) :
    Matrix.det ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
          (1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) -
        (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) • Abar.map MvPolynomial.C -
        (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) • A.map MvPolynomial.C) =
      (A.charpoly.roots.map fun lam ↦
        MvPolynomial.X 0 - MvPolynomial.C (star lam) * MvPolynomial.X 1 -
          MvPolynomial.C lam * MvPolynomial.X 2).prod := by
  apply sub_eq_zero.mp
  apply mvPolynomial_eq_zero_of_real_eval
  intro v
  rw [map_sub]
  have hlhs : MvPolynomial.eval (fun i ↦ (v i : ℂ))
      (Matrix.det ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
          (1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) -
        (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) • Abar.map MvPolynomial.C -
        (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) • A.map MvPolynomial.C)) =
      ((v 0 : ℂ) • (1 : Matrix n n ℂ) - (v 1 : ℂ) • Abar - (v 2 : ℂ) • A).det := by
    let φ : MvPolynomial (Fin 3) ℂ →+* ℂ := MvPolynomial.eval fun i ↦ (v i : ℂ)
    have hmap := RingHom.map_det φ
      ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
          (1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) -
        (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) • Abar.map MvPolynomial.C -
        (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) • A.map MvPolynomial.C)
    rw [show (MvPolynomial.eval fun i ↦ (v i : ℂ)) (Matrix.det _) = φ (Matrix.det _) from rfl,
      hmap]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [φ, hij]
  have hrhs : MvPolynomial.eval (fun i ↦ (v i : ℂ))
      (A.charpoly.roots.map fun lam ↦
        MvPolynomial.X 0 - MvPolynomial.C (star lam) * MvPolynomial.X 1 -
          MvPolynomial.C lam * MvPolynomial.X 2).prod =
      (A.charpoly.roots.map fun lam ↦
        (v 0 : ℂ) - (v 1 : ℂ) * star lam - (v 2 : ℂ) * lam).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun lam _ ↦ ?_
    simp only [Function.comp_apply, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring
  rw [hlhs, hrhs, det_linear_sub_isConjugateMatrix hconj, sub_self]

/-- Trace formula (L1334, L1344) for any matrix conjugate `Abar`:
$\mathrm{tr}(A^k \bar{A}) = \sum_{j=1}^n \lambda_j^k \bar{\lambda}_j$. -/
theorem trace_pow_mul_isConjugateMatrix {A Abar : Matrix n n ℂ}
    (hconj : IsConjugateMatrix A Abar) (k : ℕ) :
    (A ^ k * Abar).trace = (A.charpoly.roots.map fun lam ↦ lam ^ k * star lam).sum := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' := reindex e e A
  let Abar' := reindex e e Abar
  obtain ⟨U, hU, hTA, hTAbar, hdiag⟩ :=
    exists_unitary_schur_isConjugateMatrix (isConjugateMatrix_reindex e hconj)
  let T := star U * A' * U
  let Tbar := star U * Abar' * U
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hpow : star U * A' ^ k * U = T ^ k := by
    induction k with
    | zero => simp [hU_left]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [T, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
  have hconj_mul : star U * (A' ^ k * Abar') * U = T ^ k * Tbar := by
    calc
      star U * (A' ^ k * Abar') * U
          = (star U * A' ^ k) * (U * star U) * (Abar' * U) := by
            rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (star U * A' ^ k * U) * (star U * Abar' * U) := by simp only [Matrix.mul_assoc]
      _ = T ^ k * Tbar := by rw [hpow]
  have hTpow : (T ^ k).IsUpperTriangular := hTA.pow k
  have htr : (A ^ k * Abar).trace = (T ^ k * Tbar).trace := by
    calc
      (A ^ k * Abar).trace = (reindex e e (A ^ k * Abar)).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply]
            exact (e.symm.sum_comp _).symm
      _ = (A' ^ k * Abar').trace := by
            congr 1; exact (reindexAlgEquiv ℂ ℂ e).map_mul (A ^ k) Abar ▸
              congrArg (· * Abar') ((reindexAlgEquiv ℂ ℂ e).map_pow A k)
      _ = (star U * (A' ^ k * Abar') * U).trace := by
            rw [trace_mul_cycle, hU_right, Matrix.one_mul]
      _ = (T ^ k * Tbar).trace := by rw [hconj_mul]
  have hroots : A.charpoly.roots = Finset.univ.val.map fun i ↦ T i i := by
    rw [← charpoly_reindex e A]
    exact Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hTA
  rw [htr, hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, mul_apply_diag_of_isUpperTriangular hTpow hTAbar i,
    pow_apply_diag_of_isUpperTriangular hTA k i, hdiag i]; rfl

omit [DecidableEq n] in
/-- Trace formula (L1334): $\mathrm{tr}(\bar{A}) = \overline{\mathrm{tr}(A)}$. -/
theorem trace_isConjugateMatrix {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    Abar.trace = star A.trace := by
  classical
  have h := trace_pow_mul_isConjugateMatrix hconj 0
  simp only [pow_zero, Matrix.one_mul] at h
  rw [h, Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly),
    Complex.star_def, map_multiset_sum]
  simp only [one_mul]

/-- Bilinear trace formula (L1334): $\mathrm{tr}(A \bar{A}) = \sum_{j=1}^n |\lambda_j|^2$. -/
theorem trace_mul_isConjugateMatrix {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    (A * Abar).trace = (A.charpoly.roots.map fun lam ↦ lam * star lam).sum := by
  simpa only [pow_one] using trace_pow_mul_isConjugateMatrix hconj 1

/-- Order-0 non-normality trace vanishes: $t_0(A) = 0$. -/
theorem nonNormalityTrace_zero_eq_zero {A Abar : Matrix n n ℂ}
    (hconj : IsConjugateMatrix A Abar) :
    nonNormalityTrace 0 A Abar = 0 := by
  rw [nonNormalityTrace_def, pow_zero, Matrix.one_mul, Matrix.trace_sub, trace_conjTranspose,
    trace_isConjugateMatrix hconj, sub_self]

/-- Order-1 non-normality trace equals Schur's squared departure from normality (L1349):
$t_1(A) = \Delta_{\mathrm{F}}^2(A)$. -/
theorem nonNormalityTrace_one_eq_normalityDepartureSq {A Abar : Matrix n n ℂ}
    (hconj : IsConjugateMatrix A Abar) :
    nonNormalityTrace 1 A Abar = (A.normalityDepartureSq : ℂ) := by
  rw [nonNormalityTrace_def, pow_one, Matrix.mul_sub, Matrix.trace_sub,
    trace_mul_isConjugateMatrix hconj, Matrix.normalityDepartureSq_def, Complex.ofReal_sub]
  have h1 : (A * Aᴴ).trace = ((∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have h2 : (A.charpoly.roots.map fun lam ↦ lam * star lam).sum =
      ((A.charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum : ℂ) := by
    rw [← Complex.coe_algebraMap, map_multiset_sum, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun lam _ ↦ ?_
    simp only [Function.comp_apply, Complex.coe_algebraMap, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h1, h2]

/-- Order-1 non-normality trace is real and nonnegative (L1349): $t_1(A) \ge 0$. -/
theorem nonNormalityTrace_one_nonneg {A Abar : Matrix n n ℂ} (hconj : IsConjugateMatrix A Abar) :
    0 ≤ (nonNormalityTrace 1 A Abar).re ∧ (nonNormalityTrace 1 A Abar).im = 0 := by
  rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Matrix.normalityDepartureSq_nonneg A, rfl⟩

/-- Order-1 non-normality trace vanishes if and only if $A$ is normal (L1349). -/
theorem nonNormalityTrace_one_eq_zero_iff_isStarNormal {A Abar : Matrix n n ℂ}
    (hconj : IsConjugateMatrix A Abar) :
    nonNormalityTrace 1 A Abar = 0 ↔ IsStarNormal A := by
  rw [nonNormalityTrace_one_eq_normalityDepartureSq hconj, Complex.ofReal_eq_zero,
    Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal]

/-- Higher-order non-normality traces $t_k(A)$ are independent of the choice of conjugate `Abar`. -/
theorem nonNormalityTrace_indep {A Abar₁ Abar₂ : Matrix n n ℂ}
    (h₁ : IsConjugateMatrix A Abar₁) (h₂ : IsConjugateMatrix A Abar₂) (k : ℕ) :
    nonNormalityTrace k A Abar₁ = nonNormalityTrace k A Abar₂ := by
  rw [nonNormalityTrace_def, nonNormalityTrace_def, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, trace_pow_mul_isConjugateMatrix h₁ k,
    trace_pow_mul_isConjugateMatrix h₂ k]

omit [DecidableEq n] in
/-- For a normal matrix $A$, the only matrix satisfying `IsConjugateMatrix A Abar` is $A^*$. -/
theorem isConjugateMatrix_eq_conjTranspose_of_isStarNormal {A Abar : Matrix n n ℂ}
    (hnorm : IsStarNormal A) (hconj : IsConjugateMatrix A Abar) :
    Abar = Aᴴ := by
  classical
  obtain ⟨U, hU, d, hA⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp hnorm
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hUAU : star U * A * U = diagonal d := by
    rw [hA]
    simp only [Matrix.mul_assoc]
    rw [hU_left, Matrix.mul_one, ← Matrix.mul_assoc (star U) U, hU_left, Matrix.one_mul]
  have hconj_diag : IsConjugateMatrix (diagonal d) (star U * Abar * U) :=
    hUAU ▸ isConjugateMatrix_conj_unitary hconj hU
  have hB : star U * Abar * U = diagonal (star d) := by
    ext i j
    have heig : diagonal d *ᵥ Pi.single j (1 : ℂ) = d j • Pi.single j (1 : ℂ) := by
      ext a
      by_cases haj : a = j <;> simp [Matrix.mulVec_diagonal, haj]
    have hbar := ((isConjugateMatrix_iff).mp hconj_diag).2 (Pi.single j 1) (d j) heig
    have hi := congrFun hbar i
    rw [Matrix.mulVec_single] at hi
    by_cases hij : i = j
    · subst hij; simpa [diagonal_apply] using hi
    · simpa [diagonal_apply, hij] using hi
  have hAbar_conj : star U * Abar * U = star U * Aᴴ * U := by
    rw [hB, ← diagonal_conjTranspose, ← hUAU]
    simp [star_eq_conjTranspose, Matrix.mul_assoc]
  calc
    Abar = (U * star U) * Abar * (U * star U) := by
          rw [hU_right, Matrix.one_mul, Matrix.mul_one]
    _ = U * (star U * Abar * U) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (star U * Aᴴ * U) * star U := by rw [hAbar_conj]
    _ = (U * star U) * Aᴴ * (U * star U) := by simp only [Matrix.mul_assoc]
    _ = Aᴴ := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]

/-- Resolvent adjugate trace formula (L1338): if $U \in \mathrm{U}(n)$ simultaneously
upper-triangularizes `A` and `Abar` with `T = U^* A U` and $x \notin \sigma(A)$, then
$\mathrm{tr}(\mathrm{adj}(xI - A)\bar{A}) = \det(xI - A) \sum_i \frac{\bar{T}_{ii}}{x - T_{ii}}$.
-/
theorem trace_adjugate_mul_isConjugateMatrix_eq_sum {m : Type*} [Fintype m] [LinearOrder m]
    {A Abar U : Matrix m m ℂ} (hconj : IsConjugateMatrix A Abar) (hU : U ∈ unitaryGroup m ℂ)
    (hTA : (star U * A * U).IsUpperTriangular)
    (hTAbar : (star U * Abar * U).IsUpperTriangular) {x : ℂ} (hx : A.charpoly.eval x ≠ 0) :
    ((x • (1 : Matrix m m ℂ) - A).adjugate * Abar).trace =
      (x • (1 : Matrix m m ℂ) - A).det *
        ∑ i : m, star ((star U * A * U) i i) / (x - (star U * A * U) i i) := by
  let T := star U * A * U
  let Tbar := star U * Abar * U
  have hdiag : ∀ i : m, Tbar i i = star (T i i) :=
    diag_eq_star_diag_of_isConjugateMatrix_linearOrder hTA hTAbar
      (isConjugateMatrix_conj_unitary hconj hU)
  have hU_left : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU_right : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  let K := x • (1 : Matrix m m ℂ) - A
  let M := x • (1 : Matrix m m ℂ) - T
  have hK_det_eq : K.det = A.charpoly.eval x := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [K, hij]
  have hK_unit : IsUnit K.det := (hK_det_eq ▸ hx).isUnit
  have hMK : star U * K * U = M := by
    simp only [K, M, T, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU_left]
  have hM_det : M.det = K.det := by
    rw [← hMK, det_mul, det_mul, mul_right_comm, ← det_mul, hU_left, det_one, one_mul]
  have hM_unit : IsUnit M.det := hM_det ▸ hK_unit
  have hM_tri : M.IsUpperTriangular := by
    intro i j hji
    have hji' : j < i := hji
    have hT0 : T i j = 0 := hTA hji'
    have h10 : (1 : Matrix m m ℂ) i j = 0 := Matrix.one_apply_ne (ne_of_gt hji')
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hT0, h10, mul_zero, sub_zero]
  have hM_diag_ne : ∀ i : m, M i i ≠ 0 := by
    have hprod : ∏ i : m, M i i ≠ 0 := by
      rw [← Matrix.det_of_isUpperTriangular hM_tri]
      exact hM_unit.ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  let Dinv : Matrix m m ℂ := diagonal fun i ↦ (M i i)⁻¹
  let U₁ : Matrix m m ℂ := Dinv * M
  have hU₁_unitri : U₁.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · have hji' : j < i := hji
      simp [U₁, Dinv, hM_tri hji']
    · simp [U₁, Dinv, inv_mul_cancel₀ (hM_diag_ne i)]
  have hU₁_inv_unitri : U₁⁻¹.IsUpperUnitriangular := hU₁_unitri.inv
  have hU₁_inv_mul : U₁⁻¹ * U₁ = 1 := Matrix.nonsing_inv_mul U₁ hU₁_unitri.isUnit_det
  have hMinv_eq : M⁻¹ = U₁⁻¹ * Dinv := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (U₁⁻¹ * Dinv) * M = U₁⁻¹ * (Dinv * M) := Matrix.mul_assoc _ _ _
      _ = U₁⁻¹ * U₁ := rfl
      _ = 1 := hU₁_inv_mul
  have hMinv_tri : M⁻¹.IsUpperTriangular := by
    rw [hMinv_eq]
    intro i j hji
    have hji' : j < i := hji
    simp [Dinv, hU₁_inv_unitri.isUpperTriangular hji']
  have hMinv_diag : ∀ i : m, M⁻¹ i i = (x - T i i)⁻¹ := fun i ↦ by
    rw [hMinv_eq, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [Dinv, hU₁_inv_unitri.apply_diag i, M]
    · intro k _ hki
      simp [Dinv, hki]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hK_adj : K.adjugate = K.det • K⁻¹ := by
    rw [Matrix.nonsing_inv_apply K hK_unit, smul_smul, IsUnit.mul_val_inv, one_smul]
  have hKinv_conj : star U * K⁻¹ * U = M⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_ |>.symm
    calc
      (star U * K⁻¹ * U) * M = (star U * K⁻¹ * U) * (star U * K * U) := by rw [hMK]
      _ = star U * (K⁻¹ * (U * star U) * K) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (K⁻¹ * K) * U := by rw [hU_right, Matrix.mul_one]
      _ = star U * 1 * U := by rw [Matrix.nonsing_inv_mul K hK_unit]
      _ = 1 := by rw [Matrix.mul_one, hU_left]
  have htr : (K⁻¹ * Abar).trace = (M⁻¹ * Tbar).trace := by
    calc
      (K⁻¹ * Abar).trace = (star U * (K⁻¹ * Abar) * U).trace := by
            rw [trace_mul_cycle, hU_right, Matrix.one_mul]
      _ = ((star U * K⁻¹ * U) * (star U * Abar * U)).trace := by
            congr 1
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U (star U), hU_right, Matrix.one_mul]
      _ = (M⁻¹ * Tbar).trace := by rw [hKinv_conj]
  rw [show ((x • (1 : Matrix m m ℂ) - A).adjugate * Abar) = K.adjugate * Abar from rfl, hK_adj,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag' : (star U * Abar * U) i i = star (T i i) := hdiag i
  change (M⁻¹ * (star U * Abar * U)) i i = star (T i i) / (x - T i i)
  rw [mul_apply_diag_of_isUpperTriangular hMinv_tri hTAbar i, hMinv_diag i, hdiag',
    div_eq_inv_mul]

end ConjugateIdentities

end IsConjugateMatrixIdentities

end Papers.arxiv_2410_03744
