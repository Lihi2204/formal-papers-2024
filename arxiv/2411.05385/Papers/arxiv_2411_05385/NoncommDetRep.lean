module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert J. Groenewald, Sanne ter Horst,
   Hugo J. Woerdeman, "Indefinite determinantal representations versus nonsingularities on the
   noncommutative d-torus", arXiv:2411.05385, https://arxiv.org/abs/2411.05385v1, DOI:
   https://doi.org/10.1016/j.laa.2025.04.024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.GramFactorization
public import PaperLib.LinearAlgebra.Matrix.IndefiniteDeterminantalRepresentation
public import Papers.arxiv_2411_05385.SteinInertia
public import Papers.arxiv_2411_05385.ExtremeRays

/-!
# Noncommutative Determinantal Representations and Main Equivalence Theorem

Commutative and noncommutative multivariable determinantal representations
$$p(z_1, \ldots, z_d) = p(0) \det\left(I_N - K \left(\bigoplus_{j=1}^d z_j I_{n_j}\right)\right)$$
and
$$p(U_1, \ldots, U_d) = p(0) \det\left(I_N \otimes I_m - (K \otimes I_m)
  \left(\bigoplus_{j=1}^d I_{n_j} \otimes U_j\right)\right),$$
Section 1 properties (polydisk and $d$-torus root-freeness, restriction $m = 1$, structural
similarity invariance, and the Jackson–Woerdeman conjecture), Lemma 2.3 characterizing unitary
roots via $\mathcal{W}_K^\perp \cap \mathrm{PSD}$ and cokernel vectorization $\mathrm{vec}(X^*)$,
and Theorem 1.2 together with the Remark 2.7 size bound $1 \le m \le \max(1, N - 1)$.

## Main declarations

- `commPencil`, `detRepDet`, `IsDetRep`, `detRepDet_zero`, `detRepDet_eq_indefDetRepDet`,
  `isDetRep_iff_hasIndefDetRep`: commutative determinantal representations (`\eqref{DetRep}`).
- `detRepDet_ne_zero_of_isContraction`, `eval_ne_zero_of_isDetRep_of_isContraction`,
  `detRepDet_ne_zero_of_isStrictContraction`, `eval_ne_zero_of_isDetRep_of_isStrictContraction`,
  `detRepDet_ne_zero_of_isStrictJContraction`, `eval_ne_zero_of_isDetRep_of_isStrictJContraction`,
  `jacksonWoerdemanConjecture_iff`: root-freeness on the open polydisk $\mathbb{D}^d$, closed
  polydisk $\overline{\mathbb{D}}^d$, and $d$-torus $\mathbb{T}^d$, and bridge to
  `Matrix.JacksonWoerdemanConjecture`.
- `ncBlockDiag`, `ncPencil`, `ncDetRepDet`, `ncDetRepEval`, `ncDetRepDet_one_eq_detRepDet`,
  `ncDetRepEval_one_eq_eval`, `ncDetRepDet_eq_of_isStructurallySimilar`,
  `ncDetRepEval_eq_of_isStructurallySimilar`: noncommutative determinantal extension
  (`\eqref{NC-DetRep}`), $m = 1$ specialization, and structural similarity invariance.
- `transposeUnitary`, `vecMul_ncPencil_transpose_eq_zero_of_rowBlock_unitary`,
  `ncDetRepDet_transpose_eq_zero_of_rowBlock_unitary`,
  `ncDetRepEval_transpose_eq_zero_of_rowBlock_unitary`,
  `exists_mem_hermOrthPsdCone_of_ncDetRepDet_eq_zero`,
  `exists_unitary_ncDetRepDet_eq_zero_iff_exists_mem_hermOrthPsdCone_rank_le`: unitary zero
  characterization and cokernel vectorization.
- `tfae_ncDetRepEval_ne_zero_isStructurallySimilar`,
  `tfae_ncDetRepEval_ne_zero_isStructurallySimilar'`,
  `ncDetRepEval_eq_zero_of_eval_zero_eq_zero`: main equivalence theorem
  including the Remark 2.7 matrix-size bound $1 \le m \le \max(1, N - 1)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.05385`), Sections 1–2:
- `\eqref{DetRep}` and lines 115–118: `commPencil`, `detRepDet`, `IsDetRep`,
  `eval_ne_zero_of_isDetRep_of_isContraction`, `eval_ne_zero_of_isDetRep_of_isStrictContraction`,
  `eval_ne_zero_of_isDetRep_of_isStrictJContraction`.
- `\label{JW}` (lines 119–123): `jacksonWoerdemanConjecture_iff`.
- `\eqref{NC-DetRep}` and line 129: `ncBlockDiag`, `ncPencil`, `ncDetRepDet`, `ncDetRepEval`,
  `ncDetRepEval_one_eq_eval`, `ncDetRepEval_eq_of_isStructurallySimilar`.
- `\label{L:pzeroes}` (lines 219–236): `vecMul_ncPencil_transpose_eq_zero_of_rowBlock_unitary`,
  `ncDetRepDet_transpose_eq_zero_of_rowBlock_unitary`,
  `exists_mem_hermOrthPsdCone_of_ncDetRepDet_eq_zero`,
  `exists_unitary_ncDetRepDet_eq_zero_iff_exists_mem_hermOrthPsdCone_rank_le`.
- `\label{T:main}` (lines 132–145, 240–246) and Remark 2.7 (lines 307–309):
  `tfae_ncDetRepEval_ne_zero_isStructurallySimilar`,
  `tfae_ncDetRepEval_ne_zero_isStructurallySimilar'`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2411_05385

open Matrix

/-! ### 1. Commutative Determinantal Representations and Polydisk / Torus Root-Freeness -/

section CommutativeDetRep

variable {d N : ℕ} {n : Fin d → ℕ}

/-- The commutative linear matrix pencil $I_N - K \left(\bigoplus_{j=1}^d z_j I_{n_j}\right)$. -/
def commPencil (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) (z : Fin d → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 - K * BlockScalar.blockDiagMatrix (partEquiv hn)
    (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))

theorem commPencil_def (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin d → ℂ) :
    commPencil hn K z = 1 - K * BlockScalar.blockDiagMatrix (partEquiv hn)
      (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) := rfl

/-- The normalized commutative determinantal polynomial
$\det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j})$. -/
noncomputable def detRepDet (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin d → ℂ) : ℂ :=
  (commPencil hn K z).det

theorem detRepDet_def (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin d → ℂ) :
    detRepDet hn K z = (commPencil hn K z).det := rfl

/-- Bridge between `detRepDet` and `Matrix.indefDetRepDet`. -/
theorem detRepDet_eq_indefDetRepDet (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin d → ℂ) :
    detRepDet hn K z = Matrix.indefDetRepDet hn K z := by
  rw [detRepDet_def, commPencil_def, Matrix.indefDetRepDet_def, partEquiv_def]

@[simp, grind =]
theorem detRepDet_zero (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    detRepDet hn K 0 = 1 := by
  rw [detRepDet_eq_indefDetRepDet, Matrix.indefDetRepDet_zero]

/-- A multivariable polynomial $p(z_1, \ldots, z_d)$ has a *determinantal representation*
generated by $K \in \mathbb{C}^{N \times N}$ along $N = \sum_{j=1}^d n_j$ if
$p(z) = p(0) \det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j})$ for all $z \in \mathbb{C}^d$. -/
def IsDetRep (hn : N = ∑ j : Fin d, n j) (p : MvPolynomial (Fin d) ℂ)
    (K : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ z : Fin d → ℂ, MvPolynomial.eval z p = MvPolynomial.eval 0 p * detRepDet hn K z

theorem isDetRep_def (hn : N = ∑ j : Fin d, n j) (p : MvPolynomial (Fin d) ℂ)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    IsDetRep hn p K =
      ∀ z : Fin d → ℂ, MvPolynomial.eval z p = MvPolynomial.eval 0 p * detRepDet hn K z := rfl

/-- Bridge between `IsDetRep` and `Matrix.HasIndefDetRep`. -/
theorem isDetRep_iff_hasIndefDetRep (hn : N = ∑ j : Fin d, n j) (p : MvPolynomial (Fin d) ℂ)
    (K : Matrix (Fin N) (Fin N) ℂ) :
    IsDetRep hn p K ↔ Matrix.HasIndefDetRep hn p K := by
  rw [isDetRep_def, Matrix.hasIndefDetRep_def]
  simp_rw [detRepDet_eq_indefDetRepDet]

private lemma re_dotProduct_self_eq_sum_norm_sq {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ x : α, ‖v x‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma blockDiagScalar_mulVec_apply (hn : N = ∑ j : Fin d, n j) (z : Fin d → ℂ)
    (v : Fin N → ℂ) (x : Fin N) :
    (BlockScalar.blockDiagMatrix (partEquiv hn)
      (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ)) *ᵥ v) x =
      z ((partEquiv hn).symm x).1 * v x := by
  let e := partEquiv hn
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
  simp only [Matrix.mulVec, dotProduct]
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · simp [e]
    · intro b _ hba; simp [e, hba.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · intro j _ hji
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [BlockScalar.blockDiagMatrix_apply_ne e _ hji.symm, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- If `K` is a contraction, then $\det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j}) \neq 0$ for every
$z$ in the open polydisk $\mathbb{D}^d$ (`∀ j, ‖z j‖ < 1`). -/
theorem detRepDet_ne_zero_of_isContraction (hn : N = ∑ j : Fin d, n j)
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : IsContraction K) {z : Fin d → ℂ}
    (hz : ∀ j : Fin d, ‖z j‖ < 1) :
    detRepDet hn K z ≠ 0 := by
  intro hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let D : Matrix (Fin N) (Fin N) ℂ := BlockScalar.blockDiagMatrix (partEquiv hn)
    (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))
  let w : Fin N → ℂ := D *ᵥ v
  have hKw : K *ᵥ w = v := by
    have hsub : v - K *ᵥ w = 0 := by
      dsimp only [w, D]
      rw [Matrix.mulVec_mulVec]
      simpa only [commPencil, Matrix.sub_mulVec, Matrix.one_mulVec] using hv_ker
    exact (sub_eq_zero.mp hsub).symm
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin N, v x ≠ 0 := by
    by_contra! hall; exact hv_ne (funext hall)
  have hw_lt : (star w ⬝ᵥ w).re < (star v ⬝ᵥ v).re := by
    rw [re_dotProduct_self_eq_sum_norm_sq, re_dotProduct_self_eq_sum_norm_sq]
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · have hwx : w x = z ((partEquiv hn).symm x).1 * v x := blockDiagScalar_mulVec_apply hn z v x
      rw [hwx, norm_mul, mul_pow]
      have hz_le : ‖z ((partEquiv hn).symm x).1‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (z ((partEquiv hn).symm x).1), hz ((partEquiv hn).symm x).1]
      nlinarith [sq_nonneg ‖v x‖]
    · have hwx : w x₀ = z ((partEquiv hn).symm x₀).1 * v x₀ :=
        blockDiagScalar_mulVec_apply hn z v x₀
      rw [hwx, norm_mul, mul_pow]
      have hz_lt : ‖z ((partEquiv hn).symm x₀).1‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (z ((partEquiv hn).symm x₀).1), hz ((partEquiv hn).symm x₀).1]
      have hv_pos : 0 < ‖v x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
      nlinarith
  have hle := IsContraction.re_dotProduct_mulVec_le hK w
  rw [hKw] at hle
  linarith

/-- A polynomial `p` with `p(0) ≠ 0` admitting a contractive determinantal representation has no
zeros in the open polydisk $\mathbb{D}^d$. -/
theorem eval_ne_zero_of_isDetRep_of_isContraction (hn : N = ∑ j : Fin d, n j)
    {p : MvPolynomial (Fin d) ℂ} (hp0 : MvPolynomial.eval 0 p ≠ 0)
    {K : Matrix (Fin N) (Fin N) ℂ} (hp : IsDetRep hn p K) (hK : IsContraction K)
    {z : Fin d → ℂ} (hz : ∀ j : Fin d, ‖z j‖ < 1) :
    MvPolynomial.eval z p ≠ 0 := by
  rw [hp z]
  exact mul_ne_zero hp0 (detRepDet_ne_zero_of_isContraction hn hK hz)

/-- If `K` is a strict contraction, then $\det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j}) \neq 0$ for
every $z$ in the closed polydisk $\overline{\mathbb{D}}^d$ (`∀ j, ‖z j‖ ≤ 1`). -/
theorem detRepDet_ne_zero_of_isStrictContraction (hn : N = ∑ j : Fin d, n j)
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : IsStrictContraction K) {z : Fin d → ℂ}
    (hz : ∀ j : Fin d, ‖z j‖ ≤ 1) :
    detRepDet hn K z ≠ 0 := by
  intro hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let D : Matrix (Fin N) (Fin N) ℂ := BlockScalar.blockDiagMatrix (partEquiv hn)
    (fun j ↦ z j • (1 : Matrix (Fin (n j)) (Fin (n j)) ℂ))
  let w : Fin N → ℂ := D *ᵥ v
  have hKw : K *ᵥ w = v := by
    have hsub : v - K *ᵥ w = 0 := by
      dsimp only [w, D]
      rw [Matrix.mulVec_mulVec]
      simpa only [commPencil, Matrix.sub_mulVec, Matrix.one_mulVec] using hv_ker
    exact (sub_eq_zero.mp hsub).symm
  have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne (by rw [← hKw, h0, Matrix.mulVec_zero])
  have hw_le : (star w ⬝ᵥ w).re ≤ (star v ⬝ᵥ v).re := by
    rw [re_dotProduct_self_eq_sum_norm_sq, re_dotProduct_self_eq_sum_norm_sq]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hwx : w x = z ((partEquiv hn).symm x).1 * v x := blockDiagScalar_mulVec_apply hn z v x
    rw [hwx, norm_mul, mul_pow]
    have hz_le : ‖z ((partEquiv hn).symm x).1‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (z ((partEquiv hn).symm x).1), hz ((partEquiv hn).symm x).1]
    nlinarith [sq_nonneg ‖v x‖]
  have hlt := IsStrictContraction.re_dotProduct_mulVec_lt hK hw_ne
  rw [hKw] at hlt
  linarith

/-- A polynomial `p` with `p(0) ≠ 0` admitting a strictly contractive determinantal representation
has no zeros in the closed polydisk $\overline{\mathbb{D}}^d$. -/
theorem eval_ne_zero_of_isDetRep_of_isStrictContraction (hn : N = ∑ j : Fin d, n j)
    {p : MvPolynomial (Fin d) ℂ} (hp0 : MvPolynomial.eval 0 p ≠ 0)
    {K : Matrix (Fin N) (Fin N) ℂ} (hp : IsDetRep hn p K) (hK : IsStrictContraction K)
    {z : Fin d → ℂ} (hz : ∀ j : Fin d, ‖z j‖ ≤ 1) :
    MvPolynomial.eval z p ≠ 0 := by
  rw [hp z]
  exact mul_ne_zero hp0 (detRepDet_ne_zero_of_isStrictContraction hn hK hz)

/-- If `K` is a strict `J`-contraction for a diagonal signature matrix `J`, then
$\det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j}) \neq 0$ for every $z \in \mathbb{T}^d$. -/
theorem detRepDet_ne_zero_of_isStrictJContraction (hn : N = ∑ j : Fin d, n j)
    {J K : Matrix (Fin N) (Fin N) ℂ} (hJ : IsDiagSignature J) (hK : IsStrictJContraction J K)
    {z : Fin d → ℂ} (hz : ∀ j : Fin d, ‖z j‖ = 1) :
    detRepDet hn K z ≠ 0 := by
  rw [detRepDet_eq_indefDetRepDet]
  exact Matrix.indefDetRepDet_ne_zero_on_torus hn
    ((Matrix.isDiagonalSignature_iff).mpr ⟨hJ.1, hJ.2.1, hJ.2.2⟩)
    (Matrix.isStrictJContraction_iff.mpr (isStrictJContraction_iff.mp hK)) hz

/-- A polynomial `p` with `p(0) ≠ 0` admitting a strict `J`-contractive determinantal
representation for a diagonal signature matrix `J` has no zeros on $\mathbb{T}^d$. -/
theorem eval_ne_zero_of_isDetRep_of_isStrictJContraction (hn : N = ∑ j : Fin d, n j)
    {p : MvPolynomial (Fin d) ℂ} (hp0 : MvPolynomial.eval 0 p ≠ 0)
    {J K : Matrix (Fin N) (Fin N) ℂ} (hp : IsDetRep hn p K) (hJ : IsDiagSignature J)
    (hK : IsStrictJContraction J K) {z : Fin d → ℂ} (hz : ∀ j : Fin d, ‖z j‖ = 1) :
    MvPolynomial.eval z p ≠ 0 := by
  rw [hp z]
  exact mul_ne_zero hp0 (detRepDet_ne_zero_of_isStrictJContraction hn hJ hK hz)

/-- Reformulation of `Matrix.JacksonWoerdemanConjecture` (Conjecture 1.1 / [JW, Conjecture 3.1])
in terms of `IsDiagSignature`, `IsStrictJContraction`, and `IsDetRep`. -/
theorem jacksonWoerdemanConjecture_iff :
    Matrix.JacksonWoerdemanConjecture ↔
      ∀ (n : Fin 2 → ℕ) (N : ℕ) (hn : N = ∑ j : Fin 2, n j) (p : MvPolynomial (Fin 2) ℂ),
        p ≠ 0 → p.degreeOf 0 = n 0 → p.degreeOf 1 = n 1 →
          ((MvPolynomial.eval 0 p ≠ 0 ∧
              ∀ z : Fin 2 → ℂ, (∀ j : Fin 2, ‖z j‖ = 1) → MvPolynomial.eval z p ≠ 0) ↔
            ∃ (J K : Matrix (Fin N) (Fin N) ℂ),
              IsDiagSignature J ∧ IsStrictJContraction J K ∧ IsDetRep hn p K) := by
  rw [Matrix.jacksonWoerdemanConjecture_def]
  refine forall_congr' fun n ↦ forall_congr' fun N ↦ forall_congr' fun hn ↦
    forall_congr' fun p ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  refine iff_congr Iff.rfl ?_
  refine exists_congr fun J ↦ exists_congr fun K ↦ ?_
  rw [isDiagSignature_iff, isSignatureMatrix_iff, Matrix.isDiagonalSignature_iff,
    isStrictJContraction_iff, Matrix.isStrictJContraction_iff, isDetRep_iff_hasIndefDetRep]

end CommutativeDetRep

/-! ### 2. Noncommutative Determinantal Representations (`\eqref{NC-DetRep}`) -/

section NoncommutativeDetRep

variable {d N : ℕ} {n : Fin d → ℕ}

/-- The block-diagonal matrix $\bigoplus_{j=1}^d (I_{n_j} \otimes U_j)$ on `Fin N × Fin m`
along an ordered partition `hn : N = ∑ j : Fin d, n j`. -/
def ncBlockDiag (hn : N = ∑ j : Fin d, n j) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then U ((partEquiv hn).symm p.1).1 p.2 q.2 else 0

theorem ncBlockDiag_def (hn : N = ∑ j : Fin d, n j) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncBlockDiag hn U =
      Matrix.of fun p q ↦ if p.1 = q.1 then U ((partEquiv hn).symm p.1).1 p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem ncBlockDiag_apply (hn : N = ∑ j : Fin d, n j) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) (p q : Fin N × Fin m) :
    ncBlockDiag hn U p q = if p.1 = q.1 then U ((partEquiv hn).symm p.1).1 p.2 q.2 else 0 := rfl

@[simp, grind =]
theorem ncBlockDiag_one (hn : N = ∑ j : Fin d, n j) {m : ℕ} :
    ncBlockDiag hn (fun _ : Fin d ↦ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [ncBlockDiag_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hxy : x = y <;> by_cases hrs : r = s <;> simp [hxy, hrs]

@[simp, grind =]
theorem ncBlockDiag_mul (hn : N = ∑ j : Fin d, n j) {m : ℕ}
    (U V : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncBlockDiag hn U * ncBlockDiag hn V = ncBlockDiag hn (fun j ↦ U j * V j) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ncBlockDiag_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hzx
      exact Finset.sum_eq_zero fun t _ ↦ by simp [hzx.symm]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hxz : x = z
    · subst hxz; simp [hxy]
    · simp [hxz]

@[simp, grind =]
theorem ncBlockDiag_conjTranspose (hn : N = ∑ j : Fin d, n j) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    (ncBlockDiag hn U)ᴴ = ncBlockDiag hn (fun j ↦ (U j)ᴴ) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.conjTranspose_apply, ncBlockDiag_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

@[simp, grind =]
theorem ncBlockDiag_transpose (hn : N = ∑ j : Fin d, n j) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    (ncBlockDiag hn U)ᵀ = ncBlockDiag hn (fun j ↦ (U j)ᵀ) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.transpose_apply, ncBlockDiag_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

/-- The noncommutative linear matrix pencil
$I_N \otimes I_m - (K \otimes I_m) \left(\bigoplus_{j=1}^d I_{n_j} \otimes U_j\right)$. -/
def ncPencil (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ :=
  1 - (K ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ncBlockDiag hn U

theorem ncPencil_def (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncPencil hn K U = 1 - (K ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ncBlockDiag hn U := rfl

/-- The normalized noncommutative determinantal pencil determinant
$\det(I_N \otimes I_m - (K \otimes I_m) (\bigoplus_{j=1}^d I_{n_j} \otimes U_j))$. -/
noncomputable def ncDetRepDet (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  (ncPencil hn K U).det

theorem ncDetRepDet_def (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncDetRepDet hn K U = (ncPencil hn K U).det := rfl

/-- Noncommutative evaluation of a determinantal representation (`\eqref{NC-DetRep}`):
$$p(U_1, \ldots, U_d) = p(0, \ldots, 0) \det\left(I_N \otimes I_m - (K \otimes I_m)
  \left(\bigoplus_{j=1}^d I_{n_j} \otimes U_j\right)\right).$$ -/
noncomputable def ncDetRepEval (hn : N = ∑ j : Fin d, n j) (p : MvPolynomial (Fin d) ℂ)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (U : Fin d → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  MvPolynomial.eval 0 p * ncDetRepDet hn K U

theorem ncDetRepEval_def (hn : N = ∑ j : Fin d, n j) (p : MvPolynomial (Fin d) ℂ)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncDetRepEval hn p K U = MvPolynomial.eval 0 p * ncDetRepDet hn K U := rfl

/-- Restricting the noncommutative determinantal pencil to $1 \times 1$ matrices $U_j \in
\mathbb{C}^{1 \times 1}$ recovers $\det(I_N - K \bigoplus_{j=1}^d (U_j)_{0,0} I_{n_j})$. -/
theorem ncDetRepDet_one_eq_detRepDet (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (U : Fin d → Matrix (Fin 1) (Fin 1) ℂ) :
    ncDetRepDet hn K U = detRepDet hn K (fun j ↦ U j 0 0) := by
  let e : (Fin N × Fin 1) ≃ Fin N := Equiv.prodUnique (Fin N) (Fin 1)
  rw [ncDetRepDet_def, detRepDet_def, ← Matrix.det_reindex_self e]
  congr 1
  ext x y
  change ncPencil hn K U (x, 0) (y, 0) = commPencil hn K (fun j ↦ U j 0 0) x y
  simp only [ncPencil_def, commPencil_def, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ncBlockDiag_apply, Prod.mk.injEq, and_true]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · obtain ⟨⟨j, a⟩, rfl⟩ := (partEquiv hn).surjective z
    obtain ⟨⟨j', b⟩, rfl⟩ := (partEquiv hn).surjective y
    by_cases hjj : j = j'
    · subst hjj
      by_cases hab : a = b
      · subst hab; simp
      · have hne : partEquiv hn ⟨j, a⟩ ≠ partEquiv hn ⟨j, b⟩ :=
          fun h ↦ hab (eq_of_heq (Sigma.mk.inj ((partEquiv hn).injective h)).2)
        simp [hne, hab]
    · have hne : partEquiv hn ⟨j, a⟩ ≠ partEquiv hn ⟨j', b⟩ :=
        fun h ↦ hjj (Sigma.mk.inj ((partEquiv hn).injective h)).1
      simp [hne, BlockScalar.blockDiagMatrix_apply_ne (partEquiv hn) _ hjj]
  · intro r _ hr; exact False.elim (hr (Subsingleton.elim r 0))
  · intro hr; exact False.elim (hr (Finset.mem_univ (0 : Fin 1)))

/-- Restricting the noncommutative evaluation $p(U_1, \ldots, U_d)$ to $m = 1$ recovers the
commutative polynomial evaluation $p(z_1, \ldots, z_d)$ with $z_j = (U_j)_{0,0}$. -/
theorem ncDetRepEval_one_eq_eval (hn : N = ∑ j : Fin d, n j) {p : MvPolynomial (Fin d) ℂ}
    {K : Matrix (Fin N) (Fin N) ℂ} (hp : IsDetRep hn p K)
    (U : Fin d → Matrix (Fin 1) (Fin 1) ℂ) :
    ncDetRepEval hn p K U = MvPolynomial.eval (fun j ↦ U j 0 0) p := by
  rw [ncDetRepEval_def, ncDetRepDet_one_eq_detRepDet, ← hp]

private lemma commute_blockDiagMatrix_kronecker_one_ncBlockDiag (hn : N = ∑ j : Fin d, n j)
    {m : ℕ} (S : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    (BlockScalar.blockDiagMatrix (partEquiv hn) S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        ncBlockDiag hn U =
      ncBlockDiag hn U *
        (BlockScalar.blockDiagMatrix (partEquiv hn) S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, ncBlockDiag_apply,
    Matrix.one_apply]
  have hlhs :
      (∑ z : Fin N, ∑ t : Fin m,
        BlockScalar.blockDiagMatrix (partEquiv hn) S x z * (if r = t then 1 else 0) *
          if z = y then U ((partEquiv hn).symm z).1 t s else 0) =
      BlockScalar.blockDiagMatrix (partEquiv hn) S x y *
        U ((partEquiv hn).symm y).1 r s := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro t _ htr; simp [htr.symm]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · intro z _ hzy; exact Finset.sum_eq_zero fun t _ ↦ by simp [hzy]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  have hrhs :
      (∑ z : Fin N, ∑ t : Fin m,
        (if x = z then U ((partEquiv hn).symm x).1 r t else 0) *
          (BlockScalar.blockDiagMatrix (partEquiv hn) S z y * (if t = s then 1 else 0))) =
      U ((partEquiv hn).symm x).1 r s *
        BlockScalar.blockDiagMatrix (partEquiv hn) S x y := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [hts]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
    · intro z _ hzx; exact Finset.sum_eq_zero fun t _ ↦ by simp [hzx.symm]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  rw [hlhs, hrhs]
  obtain ⟨⟨i, a⟩, rfl⟩ := (partEquiv hn).surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (partEquiv hn).surjective y
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [BlockScalar.blockDiagMatrix_apply_ne (partEquiv hn) S hij]

/-- Structurally similar generating matrices $K_1, K_2$ induce identical noncommutative
determinantal pencil determinants for all matrix sizes $m \in \mathbb{N}$. -/
theorem ncDetRepDet_eq_of_isStructurallySimilar (hn : N = ∑ j : Fin d, n j)
    {K₁ K₂ : Matrix (Fin N) (Fin N) ℂ} (hsim : IsStructurallySimilar hn K₁ K₂) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncDetRepDet hn K₂ U = ncDetRepDet hn K₁ U := by
  rcases hsim with ⟨S, rfl⟩
  let G := BlockScalar.blockDiagGLHom (partEquiv hn) S
  let Gmat : Matrix (Fin N) (Fin N) ℂ := (G : Matrix (Fin N) (Fin N) ℂ)
  let Ginv : Matrix (Fin N) (Fin N) ℂ :=
    ((G⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
  let I_m : Matrix (Fin m) (Fin m) ℂ := 1
  let A : Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ := Ginv ⊗ₖ I_m
  let B : Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ := Gmat ⊗ₖ I_m
  have hAB : A * B = 1 := by
    dsimp only [A, B, Ginv, Gmat, I_m]
    rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  have hBcomm : B * ncBlockDiag hn U = ncBlockDiag hn U * B := by
    have hGmat : Gmat =
        BlockScalar.blockDiagMatrix (partEquiv hn)
          (fun j ↦ (S j : Matrix (Fin (n j)) (Fin (n j)) ℂ)) :=
      BlockScalar.coe_blockDiagGLHom (partEquiv hn) S
    dsimp only [B, I_m]
    rw [hGmat]
    exact commute_blockDiagMatrix_kronecker_one_ncBlockDiag (n := n) hn
      (fun j ↦ (S j : Matrix (Fin (n j)) (Fin (n j)) ℂ)) U
  have hconj : ncPencil hn (Ginv * K₁ * Gmat) U = A * ncPencil hn K₁ U * B := by
    calc ncPencil hn (Ginv * K₁ * Gmat) U
        = 1 - ((Ginv * K₁ * Gmat) ⊗ₖ I_m) * ncBlockDiag hn U := rfl
      _ = A * B - (A * (K₁ ⊗ₖ I_m) * B) * ncBlockDiag hn U := by
          have hkr : (Ginv * K₁ * Gmat) ⊗ₖ I_m = A * (K₁ ⊗ₖ I_m) * B := by
            dsimp only [A, B, I_m]
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
              Matrix.one_mul]
          rw [hAB, hkr]
      _ = A * B - A * (K₁ ⊗ₖ I_m) * (B * ncBlockDiag hn U) := by
          simp only [Matrix.mul_assoc]
      _ = A * B - A * (K₁ ⊗ₖ I_m) * (ncBlockDiag hn U * B) := by
          rw [hBcomm]
      _ = A * (1 - (K₁ ⊗ₖ I_m) * ncBlockDiag hn U) * B := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [ncDetRepDet_def, ncDetRepDet_def, hconj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (B.det),
    ← mul_assoc, ← Matrix.det_mul, Matrix.det_mul_comm B A, hAB, Matrix.det_one, one_mul]

/-- Structurally similar generating matrices $K_1, K_2$ induce identical noncommutative polynomial
evaluations $p(U_1, \ldots, U_d)$ for all $m \in \mathbb{N}$. -/
theorem ncDetRepEval_eq_of_isStructurallySimilar (hn : N = ∑ j : Fin d, n j)
    (p : MvPolynomial (Fin d) ℂ) {K₁ K₂ : Matrix (Fin N) (Fin N) ℂ}
    (hsim : IsStructurallySimilar hn K₁ K₂) {m : ℕ}
    (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncDetRepEval hn p K₂ U = ncDetRepEval hn p K₁ U := by
  rw [ncDetRepEval_def, ncDetRepEval_def, ncDetRepDet_eq_of_isStructurallySimilar hn hsim U]

end NoncommutativeDetRep

/-! ### 3. Unitary Zero Characterization and Cokernel Vectorization -/

section UnitaryZeroes

variable {d N : ℕ} {n : Fin d → ℕ}

/-- Transpose of a complex unitary matrix as an element of `Matrix.unitaryGroup (Fin m) ℂ`. -/
def transposeUnitary {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    Matrix.unitaryGroup (Fin m) ℂ :=
  ⟨(U : Matrix (Fin m) (Fin m) ℂ)ᵀ, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.prop
    have hconjT : ((U : Matrix (Fin m) (Fin m) ℂ)ᵀ)ᴴ = ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ := by
      ext i j; rfl
    calc (U : Matrix (Fin m) (Fin m) ℂ)ᵀ * ((U : Matrix (Fin m) (Fin m) ℂ)ᵀ)ᴴ
        = (U : Matrix (Fin m) (Fin m) ℂ)ᵀ * ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ)ᵀ := by
            rw [hconjT]
      _ = ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ))ᵀ :=
            (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [hU, Matrix.transpose_one]⟩

@[simp, grind =]
theorem coe_transposeUnitary {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (transposeUnitary U : Matrix (Fin m) (Fin m) ℂ) = (U : Matrix (Fin m) (Fin m) ℂ)ᵀ := rfl

private lemma ncBlockDiag_mulVec_vecCol_conjTranspose (hn : N = ∑ j : Fin d, n j) {m : ℕ}
    (X : Matrix (Fin N) (Fin m) ℂ) (V : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncBlockDiag hn (fun j ↦ (V j)ᴴ) *ᵥ vecCol Xᴴ =
      vecCol (fromRowBlocks hn (fun j ↦ rowBlock hn X j * V j))ᴴ := by
  ext ⟨x, r⟩
  obtain ⟨⟨j, a⟩, rfl⟩ := (partEquiv hn).surjective x
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ncBlockDiag_apply, vecCol_apply,
    Matrix.conjTranspose_apply, fromRowBlocks_partEquiv, Matrix.mul_apply]
  rw [Finset.sum_eq_single (partEquiv hn ⟨j, a⟩)]
  · simp [star_sum, star_mul', mul_comm]
  · intro y _ hy
    exact Finset.sum_eq_zero fun s _ ↦ by simp [hy.symm]
  · intro hx; exact False.elim (hx (Finset.mem_univ _))

private lemma vecMul_ncPencil_transpose_iff_rowBlock (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (X : Matrix (Fin N) (Fin m) ℂ)
    (V : Fin d → Matrix.unitaryGroup (Fin m) ℂ) :
    vecCol Xᴴ ᵥ* ncPencil hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ) = 0 ↔
      ∀ j : Fin d,
        rowBlock hn (Kᴴ * X) j = rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ) := by
  let Vmat : Fin d → Matrix (Fin m) (Fin m) ℂ := fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)
  let Vadj : Fin d → Matrix (Fin m) (Fin m) ℂ := fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᴴ
  have hV_unit : ncBlockDiag hn Vmat * ncBlockDiag hn Vadj = 1 := by
    rw [ncBlockDiag_mul]
    have h1 : (fun j : Fin d ↦ Vmat j * Vadj j) = fun _ ↦ 1 := by
      funext j
      simpa only [Vmat, Vadj, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (V j).prop
    rw [h1, ncBlockDiag_one]
  have hV_unit' : ncBlockDiag hn Vadj * ncBlockDiag hn Vmat = 1 := by
    rw [ncBlockDiag_mul]
    have h1 : (fun j : Fin d ↦ Vadj j * Vmat j) = fun _ ↦ 1 := by
      funext j
      simpa only [Vmat, Vadj, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (V j).prop
    rw [h1, ncBlockDiag_one]
  have htrans :
      (ncPencil hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ))ᵀ =
        1 - ncBlockDiag hn Vmat * (Kᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    have hkrT : (K ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᵀ =
        Kᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext ⟨x, r⟩ ⟨y, s⟩
      by_cases hrs : r = s <;> simp [Matrix.kroneckerMap_apply, hrs, Ne.symm]
    rw [ncPencil_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      ncBlockDiag_transpose, hkrT]
    simp only [Matrix.transpose_transpose]
    rfl
  have hmulVec_eq :
      (ncPencil hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ))ᵀ *ᵥ vecCol Xᴴ =
        ncBlockDiag hn Vmat *ᵥ
          (vecCol (fromRowBlocks hn (fun j ↦ rowBlock hn X j * Vmat j))ᴴ -
            vecCol (Kᴴ * X)ᴴ) := by
    rw [htrans, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hKvec : (Kᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ vecCol Xᴴ = vecCol (Kᴴ * X)ᴴ := by
      have h1 := mulVec_kronecker_vecCol (1 : Matrix (Fin m) (Fin m) ℂ) Xᴴ K
      rw [Matrix.one_mul] at h1
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h1
    have h1vec : vecCol Xᴴ =
        ncBlockDiag hn Vmat *ᵥ vecCol (fromRowBlocks hn (fun j ↦ rowBlock hn X j * Vmat j))ᴴ := by
      rw [← ncBlockDiag_mulVec_vecCol_conjTranspose hn X Vmat, Matrix.mulVec_mulVec, hV_unit,
        Matrix.one_mulVec]
    rw [hKvec, h1vec, ← Matrix.mulVec_sub]
  have hvecMul :
      vecCol Xᴴ ᵥ* ncPencil hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ) =
        (ncPencil hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ))ᵀ *ᵥ vecCol Xᴴ := by
    rw [Matrix.mulVec_transpose]
  rw [hvecMul, hmulVec_eq]
  refine ⟨fun h0 ↦ ?_, fun hrow ↦ ?_⟩
  · have hmul0 := congrArg (fun w ↦ ncBlockDiag hn Vadj *ᵥ w) h0
    simp only [Matrix.mulVec_mulVec, hV_unit', Matrix.one_mulVec, Matrix.mulVec_zero, sub_eq_zero,
      vecCol_inj] at hmul0
    have hEq := congrArg Matrix.conjTranspose hmul0
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at hEq
    intro j
    have hj := congrArg (fun M ↦ rowBlock hn M j) hEq.symm
    simpa only [rowBlock_fromRowBlocks] using hj
  · have hfrom : fromRowBlocks hn (fun j ↦ rowBlock hn X j * Vmat j) = Kᴴ * X := by
      rw [rowBlock_ext_iff hn]
      intro j
      rw [rowBlock_fromRowBlocks]
      exact (hrow j).symm
    rw [hfrom, sub_self, Matrix.mulVec_zero]

/-- Cokernel vectorization in Lemma 2.3: if $X \in \mathbb{C}^{N \times m}$
and unitary matrices $V_1, \dots, V_d \in \mathrm{U}_m(\mathbb{C})$ satisfy $(K^* X)_j = X_j V_j$
for every $j$, then $\mathrm{vec}(X^*)$ lies in the left kernel (cokernel) of
$I_N \otimes I_m - (K \otimes I_m)(\bigoplus_{j=1}^d I_{n_j} \otimes V_j^T)$. -/
theorem vecMul_ncPencil_transpose_eq_zero_of_rowBlock_unitary (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (X : Matrix (Fin N) (Fin m) ℂ)
    (V : Fin d → Matrix.unitaryGroup (Fin m) ℂ)
    (hV : ∀ j : Fin d,
      rowBlock hn (Kᴴ * X) j = rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ)) :
    vecCol Xᴴ ᵥ* ncPencil hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ) = 0 :=
  (vecMul_ncPencil_transpose_iff_rowBlock hn K X V).mpr hV

/-- Forward direction of Lemma 2.3: if $0 \neq L = X X^* \in
\mathcal{W}_K^\perp \cap \mathrm{PSD}$ and $V_1, \dots, V_d \in \mathrm{U}_m(\mathbb{C})$ satisfy
$(K^* X)_j = X_j V_j$, then $\mathrm{vec}(X^*) \neq 0$ and
$\det(I_N \otimes I_m - (K \otimes I_m)(\bigoplus_{j=1}^d I_{n_j} \otimes V_j^T)) = 0$. -/
theorem ncDetRepDet_transpose_eq_zero_of_rowBlock_unitary (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} {L : Matrix.HermFrobenius (Fin N)} (hLne : L ≠ 0)
    (X : Matrix (Fin N) (Fin m) ℂ) (hXX : L.toMatrix = X * Xᴴ)
    (V : Fin d → Matrix.unitaryGroup (Fin m) ℂ)
    (hV : ∀ j : Fin d,
      rowBlock hn (Kᴴ * X) j = rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ)) :
    ncDetRepDet hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ) = 0 := by
  have hXne : Xᴴ ≠ 0 := by
    intro h0
    apply hLne
    apply HermFrobenius.toMatrix_injective
    rw [hXX, h0, Matrix.mul_zero, map_zero]
  have hv_ne : vecCol Xᴴ ≠ 0 := fun h0 ↦ hXne (vecCol_eq_zero_iff.mp h0)
  have hcoker := vecMul_ncPencil_transpose_eq_zero_of_rowBlock_unitary hn K X V hV
  rw [ncDetRepDet_def]
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨vecCol Xᴴ, hv_ne, hcoker⟩

/-- Noncommutative polynomial vanishing $p(V_1^T, \ldots, V_d^T) = 0$ in Lemma 2.3. -/
theorem ncDetRepEval_transpose_eq_zero_of_rowBlock_unitary (hn : N = ∑ j : Fin d, n j)
    (p : MvPolynomial (Fin d) ℂ) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    {L : Matrix.HermFrobenius (Fin N)} (hLne : L ≠ 0)
    (X : Matrix (Fin N) (Fin m) ℂ) (hXX : L.toMatrix = X * Xᴴ)
    (V : Fin d → Matrix.unitaryGroup (Fin m) ℂ)
    (hV : ∀ j : Fin d,
      rowBlock hn (Kᴴ * X) j = rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ)) :
    ncDetRepEval hn p K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ) = 0 := by
  rw [ncDetRepEval_def,
    ncDetRepDet_transpose_eq_zero_of_rowBlock_unitary hn K hLne X hXX V hV, mul_zero]

/-- Converse direction of Lemma 2.3: whenever a unitary $d$-tuple
$(U_1, \dots, U_d) \in \mathrm{U}_m(\mathbb{C})^d$ satisfies
$\det(I_N \otimes I_m - (K \otimes I_m)(\bigoplus_{j=1}^d I_{n_j} \otimes U_j)) = 0$, choosing a
nonzero cokernel vector $v = \mathrm{vec}(X^*)$ and $V_j = U_j^T$ yields
$0 \neq L = X X^* \in \mathcal{W}_K^\perp \cap \mathrm{PSD}$ with $(K^* X)_j = X_j V_j$. -/
theorem exists_mem_hermOrthPsdCone_of_ncDetRepDet_eq_zero (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (U : Fin d → Matrix.unitaryGroup (Fin m) ℂ)
    (hdet0 : ncDetRepDet hn K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) = 0) :
    ∃ (X : Matrix (Fin N) (Fin m) ℂ) (L : Matrix.HermFrobenius (Fin N)),
      L ≠ 0 ∧ L ∈ hermOrthPsdCone hn K ∧ L.toMatrix = X * Xᴴ ∧
        ∀ j : Fin d,
          rowBlock hn (Kᴴ * X) j =
            rowBlock hn X j * (transposeUnitary (U j) : Matrix (Fin m) (Fin m) ℂ) := by
  rw [ncDetRepDet_def] at hdet0
  obtain ⟨v, hv_ne, hv_coker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  let X : Matrix (Fin N) (Fin m) ℂ := ((vecColLinearEquiv (Fin m) (Fin N) ℂ).symm v)ᴴ
  have hvecX : vecCol Xᴴ = v := by
    dsimp only [X]
    rw [Matrix.conjTranspose_conjTranspose]
    exact (vecColLinearEquiv (Fin m) (Fin N) ℂ).apply_symm_apply v
  let V : Fin d → Matrix.unitaryGroup (Fin m) ℂ := fun j ↦ transposeUnitary (U j)
  have hV_trans : (fun j : Fin d ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ) =
      fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ) := by
    funext j; exact Matrix.transpose_transpose _
  have hcoker' :
      vecCol Xᴴ ᵥ* ncPencil hn K (fun j ↦ (V j : Matrix (Fin m) (Fin m) ℂ)ᵀ) = 0 := by
    rw [hvecX, hV_trans]; exact hv_coker
  have hrow := (vecMul_ncPencil_transpose_iff_rowBlock hn K X V).mp hcoker'
  have hXX_psd : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
  let L : HermFrobenius (Fin N) := HermFrobenius.ofIsHermitian (X * Xᴴ) hXX_psd.isHermitian
  have hL_orth : L ∈ (hermSubspaceWK hn K)ᗮ :=
    (mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock hn K L X rfl).mpr ⟨V, hrow⟩
  have hL_ne : L ≠ 0 := by
    intro hL0
    have hX0 : X = 0 := by
      have hXX0 : X * Xᴴ = 0 := by
        simpa only [L, HermFrobenius.toMatrix_ofIsHermitian, map_zero] using
          congrArg HermFrobenius.toMatrix hL0
      ext i r
      have hdiag : (X * Xᴴ) i i = 0 := congrFun (congrFun hXX0 i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hdiag
      have hre : ∑ s : Fin m, Complex.normSq (X i s) = 0 := by
        have hre' := congrArg Complex.re hdiag
        rw [Complex.re_sum, Complex.zero_re] at hre'
        refine (Finset.sum_congr rfl fun s _ ↦ ?_).symm.trans hre'
        rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hnsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ Complex.normSq_nonneg _)).mp
        hre r (Finset.mem_univ r)
      exact Complex.normSq_eq_zero.mp hnsq0
    apply hv_ne
    rw [← hvecX, hX0, Matrix.conjTranspose_zero, vecCol_zero]
  exact ⟨X, L, hL_ne, ⟨hL_orth, hXX_psd⟩, rfl, hrow⟩

/-- Complete characterization of unitary roots of the noncommutative determinantal pencil
(`Lemma 2.3`): there exists a unitary $d$-tuple of size $m \ge 1$ at which
$\det(I_N \otimes I_m - (K \otimes I_m)(\bigoplus_{j=1}^d I_{n_j} \otimes U_j)) = 0$ if and only
if $\mathcal{W}_K^\perp \cap \mathrm{PSD}$ contains a nonzero matrix $L$ of rank at most $m$. -/
theorem exists_unitary_ncDetRepDet_eq_zero_iff_exists_mem_hermOrthPsdCone_rank_le
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (_hm : 1 ≤ m) :
    (∃ U : Fin d → Matrix.unitaryGroup (Fin m) ℂ,
        ncDetRepDet hn K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) = 0) ↔
      ∃ L ∈ hermOrthPsdCone hn K, L ≠ 0 ∧ L.toMatrix.rank ≤ m := by
  refine ⟨fun ⟨U, hdet0⟩ ↦ ?_, fun ⟨L, hL_mem, hL_ne, hrk⟩ ↦ ?_⟩
  · obtain ⟨X, L, hL_ne, hL_mem, hXX, _⟩ :=
      exists_mem_hermOrthPsdCone_of_ncDetRepDet_eq_zero hn K U hdet0
    refine ⟨L, hL_mem, hL_ne, ?_⟩
    rw [hXX]
    exact (rank_mul_le_left X Xᴴ).trans (by simpa using X.rank_le_card_width)
  · have hrk' : L.toMatrix.rank ≤ Fintype.card (Fin m) := by rwa [Fintype.card_fin]
    obtain ⟨A, hA⟩ := Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le hL_mem.2 hrk'
    let X : Matrix (Fin N) (Fin m) ℂ := Aᴴ
    have hXX : L.toMatrix = X * Xᴴ := by
      simpa only [X, Matrix.conjTranspose_conjTranspose] using hA
    obtain ⟨V, hV⟩ :=
      (mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock hn K L X hXX).mp hL_mem.1
    exact ⟨fun j ↦ transposeUnitary (V j),
      ncDetRepDet_transpose_eq_zero_of_rowBlock_unitary hn K hL_ne X hXX V hV⟩

end UnitaryZeroes

/-! ### 4. Main Equivalence Theorem and Remark 2.7 -/

section MainTheorem

variable {d N : ℕ} {n : Fin d → ℕ}

/-- **Main Theorem** (`Theorem 1.2`, together with `Remark 2.7`):
Let $p(z_1, \ldots, z_d)$ be a multivariable polynomial with $p(0) \neq 0$ given by a determinantal
representation $p(z) = p(0) \det(I_N - K \bigoplus_{j=1}^d z_j I_{n_j})$ along
$N = \sum_{j=1}^d n_j$. Then the following four conditions are equivalent:
1. $p(U_1, \ldots, U_d) \neq 0$ for all $d$-tuples of unitary matrices
   $(U_1, \ldots, U_d) \in \mathrm{U}_m(\mathbb{C})^d$ of arbitrary size $m \ge 1$.
2. $p(U_1, \ldots, U_d) \neq 0$ for all $d$-tuples of unitary matrices
   $(U_1, \ldots, U_d) \in \mathrm{U}_m(\mathbb{C})^d$ with $1 \le m \le N$.
3. $p(U_1, \ldots, U_d) \neq 0$ for all $d$-tuples of unitary matrices
   $(U_1, \ldots, U_d) \in \mathrm{U}_m(\mathbb{C})^d$ with $1 \le m \le \max(1, N - 1)$
   (`Remark 2.7`).
4. There exist invertible diagonal blocks $S_j \in \mathrm{GL}_{n_j}(\mathbb{C})$ and a diagonal
   signature matrix $J$ such that $(\bigoplus_{j=1}^d S_j)^{-1} K (\bigoplus_{j=1}^d S_j)$ is a
   strict $J$-contraction. -/
theorem tfae_ncDetRepEval_ne_zero_isStructurallySimilar (hn : N = ∑ j : Fin d, n j)
    {p : MvPolynomial (Fin d) ℂ} (hp0 : MvPolynomial.eval 0 p ≠ 0)
    {K : Matrix (Fin N) (Fin N) ℂ} (_hp : IsDetRep hn p K) :
    List.TFAE
      [∀ (m : ℕ) (_ : 1 ≤ m) (U : Fin d → Matrix.unitaryGroup (Fin m) ℂ),
          ncDetRepEval hn p K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0,
        ∀ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ N) (U : Fin d → Matrix.unitaryGroup (Fin m) ℂ),
          ncDetRepEval hn p K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0,
        ∀ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ max 1 (N - 1))
            (U : Fin d → Matrix.unitaryGroup (Fin m) ℂ),
          ncDetRepEval hn p K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0,
        ∃ (S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ)
            (J : Matrix (Fin N) (Fin N) ℂ),
          IsDiagSignature J ∧
            IsStrictJContraction J
              ((((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
                  Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K *
                (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ))] := by
  tfae_have 1 → 2 := fun h m hm1 _ U ↦ h m hm1 U
  tfae_have 2 → 3 := fun h m hm1 hm_max U ↦ by
    rcases eq_or_ne N 0 with rfl | hN0
    · rw [ncDetRepEval_def, ncDetRepDet_def,
        Matrix.det_eq_one_of_card_eq_zero (by simp), mul_one]
      exact hp0
    · have hmN : m ≤ N := by
        rcases le_max_iff.mp hm_max with h1 | hN1 <;> omega
      exact h m hm1 hmN U
  tfae_have 3 → 4 := by
    intro h
    rw [exists_strictJContraction_iff_forall_mem_orthogonal_posSemidef_eq_zero hn K]
    by_contra! hex
    obtain ⟨L₀, hL₀_orth, hL₀_psd, hL₀_ne⟩ := hex
    obtain ⟨L, hL_mem, hL_ne, hrk_pos, hrk_max⟩ :=
      exists_mem_hermOrthPsdCone_rank_le_max hn K ⟨L₀, ⟨hL₀_orth, hL₀_psd⟩, hL₀_ne⟩
    obtain ⟨U, hdet0⟩ :=
      (exists_unitary_ncDetRepDet_eq_zero_iff_exists_mem_hermOrthPsdCone_rank_le hn K hrk_pos).mpr
        ⟨L, hL_mem, hL_ne, le_rfl⟩
    exact h L.toMatrix.rank hrk_pos hrk_max U (by rw [ncDetRepEval_def, hdet0, mul_zero])
  tfae_have 4 → 1 := by
    intro hstruct m hm1 U
    have horth :=
      (exists_strictJContraction_iff_forall_mem_orthogonal_posSemidef_eq_zero hn K).mp hstruct
    rw [ncDetRepEval_def]
    refine mul_ne_zero hp0 fun hdet0 ↦ ?_
    obtain ⟨L, hL_mem, hL_ne, _⟩ :=
      (exists_unitary_ncDetRepDet_eq_zero_iff_exists_mem_hermOrthPsdCone_rank_le hn K hm1).mp
        ⟨U, hdet0⟩
    exact hL_ne (horth L hL_mem.1 hL_mem.2)
  tfae_finish

/-- Variant of `tfae_ncDetRepEval_ne_zero_isStructurallySimilar` phrased directly in terms of
`IsStructurallySimilar`. -/
theorem tfae_ncDetRepEval_ne_zero_isStructurallySimilar' (hn : N = ∑ j : Fin d, n j)
    {p : MvPolynomial (Fin d) ℂ} (hp0 : MvPolynomial.eval 0 p ≠ 0)
    {K : Matrix (Fin N) (Fin N) ℂ} (hp : IsDetRep hn p K) :
    List.TFAE
      [∀ (m : ℕ) (_ : 1 ≤ m) (U : Fin d → Matrix.unitaryGroup (Fin m) ℂ),
          ncDetRepEval hn p K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0,
        ∀ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ N) (U : Fin d → Matrix.unitaryGroup (Fin m) ℂ),
          ncDetRepEval hn p K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0,
        ∀ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ max 1 (N - 1))
            (U : Fin d → Matrix.unitaryGroup (Fin m) ℂ),
          ncDetRepEval hn p K (fun j ↦ (U j : Matrix (Fin m) (Fin m) ℂ)) ≠ 0,
        ∃ K' : Matrix (Fin N) (Fin N) ℂ,
          IsStructurallySimilar hn K K' ∧
            ∃ J : Matrix (Fin N) (Fin N) ℂ, IsDiagSignature J ∧ IsStrictJContraction J K'] := by
  have h1 := tfae_ncDetRepEval_ne_zero_isStructurallySimilar hn hp0 hp
  tfae_have 1 ↔ 4 := (h1.out 1 4).trans
    (exists_isStructurallySimilar_strictJContraction_iff hn K).symm
  tfae_have 2 ↔ 4 := (h1.out 2 4).trans
    (exists_isStructurallySimilar_strictJContraction_iff hn K).symm
  tfae_have 3 ↔ 4 := (h1.out 3 4).trans
    (exists_isStructurallySimilar_strictJContraction_iff hn K).symm
  tfae_finish

/-- Role of the standing normalization $p(0) \neq 0$: when $p(0) = 0$, the noncommutative
extension $p(U_1, \ldots, U_d) = p(0) \det(\cdots)$ vanishes identically for every $K$ and every
unitary tuple. -/
theorem ncDetRepEval_eq_zero_of_eval_zero_eq_zero (hn : N = ∑ j : Fin d, n j)
    {p : MvPolynomial (Fin d) ℂ} (hp0 : MvPolynomial.eval 0 p = 0)
    (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (U : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    ncDetRepEval hn p K U = 0 := by
  rw [ncDetRepEval_def, hp0, zero_mul]

end MainTheorem

end Papers.arxiv_2411_05385
