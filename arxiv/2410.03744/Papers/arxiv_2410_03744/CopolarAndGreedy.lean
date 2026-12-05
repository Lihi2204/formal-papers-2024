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
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.NumericalRangeTwo
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-!
# Copolar Description of Numerical Ranges, 2x2 Case, and Greedy Algorithm

Formalization of Section 4.1 and Proposition `\label{n2prop}` (Section 1) of
Petr Blaschke's *Coval description of the boundary of a numerical range and the secondary values of
a matrix* (`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.numericalRange_eq_Icc_of_isHermitian`,
  `Papers.arxiv_2410_03744.re_image_numericalRange_eq_Icc`:
  characterization of the numerical range of a Hermitian matrix as the real eigenvalue interval
  and its projection formula $\mathrm{Re}(W(A)) = W(\mathrm{Re}(A))$.
- `Papers.arxiv_2410_03744.rayleigh_pedalMatrix_eq_pedalCoord`,
  `Papers.arxiv_2410_03744.numericalRange_pedalMatrix`,
  `Papers.arxiv_2410_03744.trace_pedalMatrix`:
  Rayleigh quotient, numerical range, and trace identities for the pedal matrix `p(A)`.
- `Papers.arxiv_2410_03744.posSemidef_pedalMatrix_iff_forall_numericalRange`,
  `Papers.arxiv_2410_03744.posSemidef_and_det_zero_iff_supporting_line`,
  `Papers.arxiv_2410_03744.posSemidef_and_det_zero_iff_eq_sSup`,
  `Papers.arxiv_2410_03744.det_leadingPrincipalMinor_pedalMatrix_nonneg`:
  copolar semidefinite characterization of $\partial W(A)$ and principal minor inequalities.
- `Papers.arxiv_2410_03744.det_pedalMatrix_fin_two`,
  `Papers.arxiv_2410_03744.n2prop_ellipse`,
  `Papers.arxiv_2410_03744.n2prop_strict_pos_counterexample`:
  $2 \times 2$ pedal determinant, elliptical range formula with sharp constant
  $C = \sqrt{\Delta_{\mathrm{F}}^2(A) + |a - b|^2}$, coval equation, and scalar erratum.
- `Papers.arxiv_2410_03744.swapConjPoly`,
  `Papers.arxiv_2410_03744.greedy_case1`, `Papers.arxiv_2410_03744.greedy_case2`,
  `Papers.arxiv_2410_03744.greedy_case3`, `Papers.arxiv_2410_03744.greedyalglemma`:
  conjugation-swap symmetry, homogeneity equivalence, and the three-case greedy reduction lemma.

## Source correspondence

- `covalnumrange3rev.tex` §1 & §4.1 (`arXiv:2410.03744v1`): Proposition `\label{n2prop}`
  (L155–164, second proof L1106–1128), Proposition `\label{numrangecopolar}` (L1014–1025,
  proof L1036–1078), Remark `\label{copolarineq}` (L1026–1034), Proposition (L1132–1150),
  Lemma `\label{greedyalglemma}` (L1206–1296).

## Formalization notes

- In Proposition `\label{n2prop}` (L155–161), the claim that the ellipse constant satisfies $C > 0$
  fails for scalar $2 \times 2$ matrices (e.g., $A = 0$ gives $C = 0$, formalized in
  `n2prop_strict_pos_counterexample`); the sharp repair `n2prop_ellipse` holds with $C \ge 0$
  unconditionally and $C > 0$ whenever $A$ is not a scalar multiple of the identity.
  See `Papers/arxiv_2410_03744/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### Numerical Range of a Hermitian Matrix -/

section HermitianNumericalRange

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The numerical range of a real-valued diagonal matrix `diagonal (fun i ↦ (d i : ℂ))` is the
closed real interval `[⨅ i, d i, ⨆ i, d i]` embedded in `ℂ`. -/
theorem numericalRange_diagonal_ofReal [Nonempty n] (d : n → ℝ) :
    (diagonal fun i ↦ (d i : ℂ)).numericalRange =
      Complex.ofReal '' Set.Icc (⨅ i, d i) (⨆ i, d i) := by
  let D : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ)
  have hquad (x : EuclideanSpace ℂ n) :
      ⟪x, D.toEuclideanLin x⟫_ℂ = ((∑ i : n, ‖x i‖ ^ 2 * d i : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [D, toLpLin_apply, mulVec_diagonal, RCLike.inner_apply]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      mul_comm (d i)]
  ext z; rw [Matrix.mem_numericalRange_iff]; simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx_sq : ∑ i : n, ‖x i‖ ^ 2 = 1 := by
      simpa [EuclideanSpace.norm_sq_eq, hx] using (EuclideanSpace.norm_sq_eq x).symm
    refine ⟨∑ i : n, ‖x i‖ ^ 2 * d i, ⟨?_, ?_⟩, (hquad x).symm⟩
    · have hle : ∑ i : n, ‖x i‖ ^ 2 * ⨅ j, d j ≤ ∑ i : n, ‖x i‖ ^ 2 * d i := Finset.sum_le_sum
        fun i _ ↦ mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) i) (sq_nonneg _)
      rwa [← Finset.sum_mul, hx_sq, one_mul] at hle
    · have hle : ∑ i : n, ‖x i‖ ^ 2 * d i ≤ ∑ i : n, ‖x i‖ ^ 2 * ⨆ j, d j := Finset.sum_le_sum
        fun i _ ↦ mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range _) i) (sq_nonneg _)
      rwa [← Finset.sum_mul, hx_sq, one_mul] at hle
  · rintro ⟨r, ⟨hlo, hhi⟩, rfl⟩
    obtain ⟨i_min, hi_min⟩ := Finite.exists_min d; obtain ⟨i_max, hi_max⟩ := Finite.exists_max d
    rw [le_antisymm (ciInf_le (Finite.bddBelow_range _) i_min) (le_ciInf hi_min)] at hlo
    rw [le_antisymm (ciSup_le hi_max) (le_ciSup (Finite.bddAbove_range _) i_max)] at hhi
    by_cases hflat : d i_min = d i_max
    · have hr : r = d i_min := le_antisymm (hhi.trans hflat.symm.le) hlo
      refine ⟨EuclideanSpace.single i_min 1, by simp, ?_⟩; rw [hquad, hr]; congr 1
      rw [Finset.sum_eq_single i_min (fun j _ hj ↦ by simp [EuclideanSpace.single, hj])
        (fun h ↦ absurd (Finset.mem_univ i_min) h)]
      simp [EuclideanSpace.single]
    · have hne : i_min ≠ i_max := fun h ↦ hflat (congrArg d h)
      have hden : 0 < d i_max - d i_min := sub_pos.mpr (lt_of_le_of_ne (hi_min i_max) hflat)
      set t : ℝ := (r - d i_min) / (d i_max - d i_min)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      let x : EuclideanSpace ℂ n := (Real.sqrt (1 - t) : ℂ) • EuclideanSpace.single i_min 1 +
        (Real.sqrt t : ℂ) • EuclideanSpace.single i_max 1
      have hx_coord (j : n) :
          ‖x j‖ ^ 2 = (if j = i_min then 1 - t else 0) + (if j = i_max then t else 0) := by
        by_cases hj1 : j = i_min <;> by_cases hj2 : j = i_max
        · exact absurd (hj1.symm.trans hj2) hne
        · subst hj1; simp [x, EuclideanSpace.single, hne, Real.sq_sqrt (sub_nonneg.mpr ht1)]
        · subst hj2; simp [x, EuclideanSpace.single, hne.symm, Real.sq_sqrt ht0]
        · simp [x, EuclideanSpace.single, hj1, hj2]
      have hx_norm_sq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [hx_coord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      refine ⟨x, by nlinarith [norm_nonneg x], ?_⟩; rw [hquad]; congr 1
      simp_rw [hx_coord, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      dsimp only [t]; field_simp [hden.ne']; ring

/-- A Hermitian complex matrix has numerical range equal to the real closed interval between its
smallest and largest eigenvalues. -/
theorem numericalRange_eq_Icc_of_isHermitian [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.numericalRange =
      Complex.ofReal '' Set.Icc (⨅ i, hH.eigenvalues i) (⨆ i, hH.eigenvalues i) := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hdiag : Uᴴ * H * U = diagonal fun i ↦ (hH.eigenvalues i : ℂ) := by
    simpa [U, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [← Matrix.numericalRange_conjTranspose_mul_mul_unitary (SetLike.coe_mem _) H, hdiag]
  exact numericalRange_diagonal_ofReal hH.eigenvalues

/-- Sorted-eigenvalue form (`eigenvalues₀`) of `numericalRange_eq_Icc_of_isHermitian`:
$W(H) = [\lambda_{\min}(H), \lambda_{\max}(H)]$. -/
theorem numericalRange_eq_Icc_eigenvalues₀_of_isHermitian [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    H.numericalRange =
      Complex.ofReal ''
        Set.Icc (hH.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
          (hH.eigenvalues₀ 0) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
  have hinf : ⨅ i, hH.eigenvalues i =
      hH.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
    rw [show ⨅ i, hH.eigenvalues i = ⨅ j, hH.eigenvalues₀ j by
      simpa [IsHermitian.eigenvalues] using e.iInf_congr fun _ ↦ rfl]
    exact le_antisymm (ciInf_le (Finite.bddBelow_range _) _) (le_ciInf fun j ↦
      hH.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.isLt)))
  have hsup : ⨆ i, hH.eigenvalues i = hH.eigenvalues₀ 0 := by
    rw [show ⨆ i, hH.eigenvalues i = ⨆ j, hH.eigenvalues₀ j by
      simpa [IsHermitian.eigenvalues] using e.iSup_congr fun _ ↦ rfl]
    exact le_antisymm (ciSup_le fun j ↦ hH.eigenvalues₀_antitone (Fin.zero_le j))
      (le_ciSup (Finite.bddAbove_range _) 0)
  rw [numericalRange_eq_Icc_of_isHermitian hH, hinf, hsup]

/-- Real-part projection of the numerical range (L1042):
$\mathrm{Re}(W(A)) = W(\mathrm{Re}(A)) =
[\min\sigma(\mathrm{Re}(A)), \max\sigma(\mathrm{Re}(A))]$. -/
theorem re_image_numericalRange_eq_Icc [Nonempty n] (A : Matrix n n ℂ) :
    Complex.re '' A.numericalRange =
      Set.Icc (⨅ i, (isHermitian_realPartMatrix A).eigenvalues i)
        (⨆ i, (isHermitian_realPartMatrix A).eigenvalues i) := by
  have hpart : Complex.re '' A.numericalRange = Complex.re '' (realPartMatrix A).numericalRange :=
    realPartMatrix_def A ▸ Matrix.image_re_numericalRange_eq_hermitianPart A
  rw [hpart, numericalRange_eq_Icc_of_isHermitian (isHermitian_realPartMatrix A), Set.image_image]
  simp

end HermitianNumericalRange

/-! ### Properties of the Pedal Matrix `p(A)` (Proposition L1132–1139) -/

section PedalMatrixProps

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma star_dotProduct_self_eq_ofReal (u : n → ℂ) :
    star u ⬝ᵥ u = ((∑ i : n, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum]

omit [DecidableEq n] in
private lemma star_dotProduct_self_pos {u : n → ℂ} (hu : u ≠ 0) :
    0 < ∑ i : n, ‖u i‖ ^ 2 :=
  let ⟨i, hi⟩ := Function.ne_iff.mp hu
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
    (Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

omit [DecidableEq n] in
private lemma star_dotProduct_self_ne_zero {u : n → ℂ} (hu : u ≠ 0) :
    star u ⬝ᵥ u ≠ 0 := by
  rw [star_dotProduct_self_eq_ofReal, Complex.ofReal_ne_zero]
  exact (star_dotProduct_self_pos hu).ne'

omit [DecidableEq n] in
private lemma star_dotProduct_mulVec (A : Matrix n n ℂ) (u : n → ℂ) :
    star (star u ⬝ᵥ A *ᵥ u) = star u ⬝ᵥ Aᴴ *ᵥ u := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Rayleigh quotient identity for the pedal matrix (L1135):
$\frac{u^* p(A) u}{u^* u} = p\left(\frac{u^* A u}{u^* u}\right)$. -/
theorem rayleigh_pedalMatrix_eq_pedalCoord (p θ : ℝ) (A : Matrix n n ℂ) {u : n → ℂ} (hu : u ≠ 0) :
    (star u ⬝ᵥ (pedalMatrix p θ A) *ᵥ u) / (star u ⬝ᵥ u) =
      (pedalCoord p θ ((star u ⬝ᵥ A *ᵥ u) / (star u ⬝ᵥ u)) : ℂ) := by
  have hden : star u ⬝ᵥ u ≠ 0 := star_dotProduct_self_ne_zero hu
  have hden_star : star (star u ⬝ᵥ u) = star u ⬝ᵥ u := by
    rw [star_dotProduct_self_eq_ofReal, Complex.star_def, Complex.conj_ofReal]
  have hquad : star u ⬝ᵥ (pedalMatrix p θ A) *ᵥ u =
      (p : ℂ) * (star u ⬝ᵥ u) -
        (Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)) * (star u ⬝ᵥ Aᴴ *ᵥ u) +
        (Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)) * (star u ⬝ᵥ A *ᵥ u) := by
    rw [pedalMatrix_def, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [hquad, ofReal_pedalCoord_eq, star_div₀, hden_star, star_dotProduct_mulVec]
  field_simp [hden]

/-- Unit-vector inner product form of `rayleigh_pedalMatrix_eq_pedalCoord`:
$\langle x, p(A) x \rangle = p(\langle x, A x \rangle)$ whenever $\|x\| = 1$. -/
theorem inner_pedalMatrix_eq_pedalCoord (p θ : ℝ) (A : Matrix n n ℂ)
    {x : EuclideanSpace ℂ n} (hx : ‖x‖ = 1) :
    ⟪x, (pedalMatrix p θ A).toEuclideanLin x⟫_ℂ =
      (pedalCoord p θ ⟪x, A.toEuclideanLin x⟫_ℂ : ℂ) := by
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ by
    have : x = 0 := WithLp.ofLp_injective 2 h0; simp [this] at hx
  have hxx : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [star_dotProduct_self_eq_ofReal]
    have hnorm := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow] at hnorm
    change ((∑ i : n, ‖x i‖ ^ 2 : ℝ) : ℂ) = 1; rw [← hnorm, Complex.ofReal_one]
  have hinner (M : Matrix n n ℂ) : ⟪x, M.toEuclideanLin x⟫_ℂ = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct, Pi.star_apply,
      Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, hinner]; simpa [hxx] using rayleigh_pedalMatrix_eq_pedalCoord p θ A hx_ne

/-- Numerical range of the pedal matrix (L1136):
$W(p(A)) = \{p(z) : z \in W(A)\}$. -/
theorem numericalRange_pedalMatrix (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ A).numericalRange =
      (fun z : ℂ ↦ (pedalCoord p θ z : ℂ)) '' A.numericalRange := by
  ext w; simp only [Matrix.mem_numericalRange_iff, Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟪x, A.toEuclideanLin x⟫_ℂ, ⟨x, hx, rfl⟩,
    h ▸ (inner_pedalMatrix_eq_pedalCoord p θ A hx).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h ▸ inner_pedalMatrix_eq_pedalCoord p θ A hx⟩⟩

/-- Diagonal sum identity for `trace (pedalMatrix p θ A)` without nonemptiness hypothesis. -/
theorem trace_pedalMatrix_eq_sum (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ A).trace = ∑ i : n, (pedalCoord p θ (A i i) : ℂ) := by
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, pedalMatrix_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, conjTranspose_apply, smul_eq_mul, mul_one,
    ofReal_pedalCoord_eq]

/-- Trace formula for the pedal matrix (L1137):
$\mathrm{tr}(p(A)) = n \, p\left(\frac{\mathrm{tr}(A)}{n}\right)$. -/
theorem trace_pedalMatrix [Nonempty n] (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ A).trace =
      (Fintype.card n : ℂ) * (pedalCoord p θ (A.trace / Fintype.card n) : ℂ) := by
  have hn_ne : (Fintype.card n : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [trace_pedalMatrix_eq_sum, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul]
  congr 1
  simp only [pedalCoord_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hre : (A.trace / ((Fintype.card n : ℝ) : ℂ)).re = (∑ i : n, (A i i).re) / Fintype.card n :=
    by rw [Complex.div_ofReal_re, Matrix.trace, Complex.re_sum]; rfl
  have him : (A.trace / ((Fintype.card n : ℝ) : ℂ)).im = (∑ i : n, (A i i).im) / Fintype.card n :=
    by rw [Complex.div_ofReal_im, Matrix.trace, Complex.im_sum]; rfl
  rw [hre, him]; field_simp [hn_ne]

end PedalMatrixProps

/-! ### Copolar Representation of $\partial W(A)$ and Principal Minor Inequalities -/

section CopolarRepresentation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Positivity of the pedal matrix is equivalent to nonnegativity of `pedalCoord p θ` on
`A.numericalRange`: $p(A) \ge 0 \iff \forall z \in W(A),\, p(z) \ge 0$. -/
theorem posSemidef_pedalMatrix_iff_forall_numericalRange (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ A).PosSemidef ↔ ∀ z ∈ A.numericalRange, 0 ≤ pedalCoord p θ z := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ z hz ↦ ?_, fun hge ↦ ⟨isHermitian_pedalMatrix p θ A, fun u ↦ ?_⟩⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_numericalRange_iff_rayleighQuotient A z).mp hz
    have hnonneg := (Complex.nonneg_iff.mp (hpos u)).1
    have hray := congrArg Complex.re (rayleigh_pedalMatrix_eq_pedalCoord p θ A hu)
    rw [Complex.ofReal_re] at hray
    rw [← hray, star_dotProduct_self_eq_ofReal, Complex.div_ofReal_re]
    exact div_nonneg hnonneg (star_dotProduct_self_pos hu).le
  · by_cases hu : u = 0
    · simp [hu]
    · have hnonneg : 0 ≤ pedalCoord p θ ((star u ⬝ᵥ A *ᵥ u) / (star u ⬝ᵥ u)) :=
        hge _ ((mem_numericalRange_iff_rayleighQuotient A _).mpr ⟨u, hu, rfl⟩)
      have hmul := (div_eq_iff (star_dotProduct_self_ne_zero hu)).mp
        (rayleigh_pedalMatrix_eq_pedalCoord p θ A hu)
      rw [star_dotProduct_self_eq_ofReal] at hnonneg
      rw [hmul, star_dotProduct_self_eq_ofReal, ← Complex.ofReal_mul, Complex.nonneg_iff,
        Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg hnonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), rfl⟩

/-- Any point $z \in W(A)$ on a supporting line $p(z) = 0$ with $p \ge 0$ on $W(A)$ belongs to the
boundary $\partial W(A) = \mathrm{frontier}\,W(A)$. -/
theorem mem_frontier_numericalRange_of_supporting_line {A : Matrix n n ℂ} {p θ : ℝ} {z : ℂ}
    (hge : ∀ w ∈ A.numericalRange, 0 ≤ pedalCoord p θ w) (hz : z ∈ A.numericalRange)
    (hz0 : pedalCoord p θ z = 0) : z ∈ frontier A.numericalRange := by
  refine ⟨subset_closure hz, fun hz_int ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
  let dir : ℂ := ⟨Real.sin θ, -Real.cos θ⟩
  have hdir_sq : ‖dir‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [dir]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hdir_norm : ‖dir‖ = 1 := by nlinarith [norm_nonneg dir]
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  let z' : ℂ := z + (ε : ℂ) * dir
  have hz'_mem : z' ∈ A.numericalRange := interior_subset <| hr_sub <| by
    rw [Metric.mem_ball, dist_eq_norm, show z' - z = (ε : ℂ) * dir by simp only [z']; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le, hdir_norm, mul_one]
    dsimp only [ε]; linarith
  have hcoord : pedalCoord p θ z' = -ε := by
    rw [pedalCoord_def, show z'.re = z.re + ε * Real.sin θ by simp [z', dir],
      show z'.im = z.im - ε * Real.cos θ by simp [z', dir]; ring]
    have hc := pedalCoord_def p θ z
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination -hc + hz0 - ε * htrig
  linarith [hge z' hz'_mem]

/-- **Proposition (`numrangecopolar`, L1014–1025)**: `pedalMatrix p θ A` is positive semidefinite
and singular if and only if $(p, \theta)$ defines a supporting tangent line to $\partial W(A)$:
$p(w) \ge 0$ for all $w \in W(A)$ and $p(z) = 0$ for some boundary point $z \in \partial W(A)$. -/
theorem posSemidef_and_det_zero_iff_supporting_line [Nonempty n] (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ A).PosSemidef ∧ (pedalMatrix p θ A).det = 0 ↔
      (∀ w ∈ A.numericalRange, 0 ≤ pedalCoord p θ w) ∧
        ∃ z ∈ frontier A.numericalRange, pedalCoord p θ z = 0 := by
  let M : Matrix n n ℂ := pedalMatrix p θ A
  have hM : M.IsHermitian := isHermitian_pedalMatrix p θ A
  constructor
  · rintro ⟨hPSD, hdet⟩
    refine ⟨(posSemidef_pedalMatrix_iff_forall_numericalRange p θ A).mp hPSD, ?_⟩
    rw [hM.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet
    obtain ⟨i, _, hi⟩ := hdet
    let v : n → ℂ := (hM.eigenvectorBasis i).ofLp
    have hv_norm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have : hM.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0; simp [this] at hv_norm
    have hi0 : hM.eigenvalues i = 0 := by simpa using hi
    have hv_eig : M *ᵥ v = 0 := by
      have hmul := hM.mulVec_eigenvectorBasis i; rwa [hi0, zero_smul] at hmul
    let z : ℂ := (star v ⬝ᵥ A *ᵥ v) / (star v ⬝ᵥ v)
    have hz_mem : z ∈ A.numericalRange :=
      (mem_numericalRange_iff_rayleighQuotient A z).mpr ⟨v, hv_ne, rfl⟩
    have hz_zero : pedalCoord p θ z = 0 := by
      have hray := rayleigh_pedalMatrix_eq_pedalCoord p θ A hv_ne
      change (star v ⬝ᵥ M *ᵥ v) / (star v ⬝ᵥ v) = (pedalCoord p θ z : ℂ) at hray
      rw [hv_eig, dotProduct_zero, zero_div] at hray
      exact Complex.ofReal_eq_zero.mp hray.symm
    exact ⟨z, mem_frontier_numericalRange_of_supporting_line
      ((posSemidef_pedalMatrix_iff_forall_numericalRange p θ A).mp hPSD) hz_mem hz_zero, hz_zero⟩
  · rintro ⟨hge, z, hz_fr, hz0⟩
    have hPSD : M.PosSemidef := (posSemidef_pedalMatrix_iff_forall_numericalRange p θ A).mpr hge
    have hz_mem : z ∈ A.numericalRange :=
      A.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz_fr
    have hzero_mem : (0 : ℂ) ∈ M.numericalRange := by
      rw [show (0 : ℂ) = (pedalCoord p θ z : ℂ) by rw [hz0, Complex.ofReal_zero],
        numericalRange_pedalMatrix]
      exact ⟨z, hz_mem, rfl⟩
    rw [numericalRange_eq_Icc_of_isHermitian hM] at hzero_mem
    obtain ⟨r, ⟨hr_lo, _⟩, hr_eq⟩ := hzero_mem
    have hinf_zero : ⨅ i, hM.eigenvalues i = 0 :=
      le_antisymm (Complex.ofReal_eq_zero.mp hr_eq ▸ hr_lo)
        (le_ciInf fun i ↦ hPSD.eigenvalues_nonneg i)
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min hM.eigenvalues
    have heig_i₀ : hM.eigenvalues i₀ = 0 :=
      (le_antisymm (le_ciInf hi₀) (ciInf_le (Finite.bddBelow_range _) i₀)).trans hinf_zero
    refine ⟨hPSD, ?_⟩
    rw [hM.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [heig_i₀])

omit [Fintype n] [DecidableEq n] in
/-- Matrix identity connecting the rotated real part $\mathrm{Re}(e^{i(\pi/2 - \theta)} A)$ and
$-\mathrm{Im}(e^{-i\theta} A)$ (L1054, L1065). -/
theorem realPartMatrix_exp_mul_I_eq_neg_imagPartMatrix (θ : ℝ) (A : Matrix n n ℂ) :
    realPartMatrix (Complex.exp (Complex.I * ((Real.pi / 2 - θ : ℝ) : ℂ)) • A) =
      -imagPartMatrix (Complex.exp (-(Complex.I * (θ : ℂ))) • A) := by
  have hpi : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 - θ : ℝ) : ℂ)) =
      Complex.I * Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add, hpi]
  have hexp_conj : (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi / 2 - θ : ℝ) : ℂ))) =
      -Complex.I * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [hexp_pos, map_mul, Complex.conj_I, ← Complex.exp_conj]; simp [Complex.conj_I]
  have hexp_neg_conj : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (θ : ℂ)))) =
      Complex.exp (Complex.I * (θ : ℂ)) := by rw [← Complex.exp_conj]; simp [Complex.conj_I]
  rw [realPartMatrix_def, imagPartMatrix_def, conjTranspose_smul, conjTranspose_smul,
    Complex.star_def, hexp_conj, hexp_pos, hexp_neg_conj]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    conjTranspose_apply, smul_eq_mul]
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Explicit support-function formula for the copolar distance `p` (L1054, L1065):
`p(A) ≥ 0 ∧ det(p(A)) = 0` holds if and only if
$p = \sup_{z \in W(A)} (\sin\theta\,\mathrm{Re}(z) - \cos\theta\,\mathrm{Im}(z))$. -/
theorem posSemidef_and_det_zero_iff_eq_sSup [Nonempty n] (p θ : ℝ) (A : Matrix n n ℂ) :
    (pedalMatrix p θ A).PosSemidef ∧ (pedalMatrix p θ A).det = 0 ↔
      p = sSup ((fun z : ℂ ↦ Real.sin θ * z.re - Real.cos θ * z.im) '' A.numericalRange) := by
  let g : ℂ → ℝ := fun z ↦ Real.sin θ * z.re - Real.cos θ * z.im
  have hK : IsCompact (g '' A.numericalRange) := A.isCompact_numericalRange.image <|
    (continuous_const.mul Complex.continuous_re).sub (continuous_const.mul Complex.continuous_im)
  have hne : (g '' A.numericalRange).Nonempty :=
    ((Matrix.numericalRange_nonempty_iff (A := A)).mpr inferInstance).image g
  have hcoord (z : ℂ) : pedalCoord p θ z = p - g z := by rw [pedalCoord_def]; dsimp only [g]; ring
  rw [posSemidef_and_det_zero_iff_supporting_line]
  constructor
  · rintro ⟨hge, z, hz_fr, hz0⟩
    have hz_mem : z ∈ A.numericalRange :=
      A.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz_fr
    exact le_antisymm
      (by rw [show p = g z by linarith [hz0, hcoord z]]
          exact le_csSup hK.bddAbove ⟨z, hz_mem, rfl⟩)
      (csSup_le hne fun _ ⟨w, hw, hweq⟩ ↦ by rw [← hweq]; linarith [hge w hw, hcoord w])
  · rintro rfl
    obtain ⟨z, hz_mem, hz_eq⟩ := hK.sSup_mem hne
    have hge : ∀ w ∈ A.numericalRange, 0 ≤ pedalCoord (sSup (g '' A.numericalRange)) θ w :=
      fun w hw ↦ by rw [hcoord]; exact sub_nonneg.mpr (le_csSup hK.bddAbove ⟨w, hw, rfl⟩)
    have hz0 : pedalCoord (sSup (g '' A.numericalRange)) θ z = 0 := by rw [hcoord, hz_eq, sub_self]
    exact ⟨hge, z, mem_frontier_numericalRange_of_supporting_line hge hz_mem hz0, hz0⟩

/-- Spectral maximum characterization (L1065):
$\sup_{z \in W(A)} (\sin\theta\,\mathrm{Re}(z) - \cos\theta\,\mathrm{Im}(z)) =
\max \sigma(-\mathrm{Im}(e^{-i\theta} A))$. -/
theorem sSup_pedalDir_eq_iSup_eigenvalues [Nonempty n] (θ : ℝ) (A : Matrix n n ℂ)
    (hH : (-imagPartMatrix (Complex.exp (-(Complex.I * (θ : ℂ))) • A)).IsHermitian) :
    sSup ((fun z : ℂ ↦ Real.sin θ * z.re - Real.cos θ * z.im) '' A.numericalRange) =
      ⨆ i, hH.eigenvalues i := by
  let φ : ℝ := Real.pi / 2 - θ
  let B : Matrix n n ℂ := Complex.exp (Complex.I * (φ : ℂ)) • A
  have hrot (z : ℂ) : (Complex.exp (Complex.I * (φ : ℂ)) * z).re =
      Real.sin θ * z.re - Real.cos θ * z.im := by
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [φ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have himg : (fun z : ℂ ↦ Real.sin θ * z.re - Real.cos θ * z.im) '' A.numericalRange =
      Complex.re '' B.numericalRange := by
    rw [show B = Complex.exp (Complex.I * (φ : ℂ)) • A from rfl, Matrix.numericalRange_smul,
      Set.image_image]
    exact Set.image_congr fun z _ ↦ (hrot z).symm
  rw [himg, re_image_numericalRange_eq_Icc B]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  rw [csSup_Icc ((ciInf_le (Finite.bddBelow_range _) i₀).trans
    (le_ciSup (Finite.bddAbove_range _) i₀)),
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff (isHermitian_realPartMatrix B) hH).mpr
      (congrArg Matrix.charpoly (realPartMatrix_exp_mul_I_eq_neg_imagPartMatrix θ A))]

/-- Every angle $\theta \in \mathbb{R}$ yields a supporting tangent line with
$p = \sup_{z \in W(A)} (\sin\theta\,\mathrm{Re}(z) - \cos\theta\,\mathrm{Im}(z))$ satisfying
$p(A) \ge 0$, $\det(p(A)) = 0$, and $p(z) = 0$ at some boundary point $z \in \partial W(A)$. -/
theorem exists_frontier_supporting_line [Nonempty n] (θ : ℝ) (A : Matrix n n ℂ) :
    let p := sSup ((fun z : ℂ ↦ Real.sin θ * z.re - Real.cos θ * z.im) '' A.numericalRange)
    (pedalMatrix p θ A).PosSemidef ∧ (pedalMatrix p θ A).det = 0 ∧
      ∃ z ∈ frontier A.numericalRange, pedalCoord p θ z = 0 := by
  intro p
  have h1 : (pedalMatrix p θ A).PosSemidef ∧ (pedalMatrix p θ A).det = 0 :=
    (posSemidef_and_det_zero_iff_eq_sSup p θ A).mpr rfl
  exact ⟨h1.1, h1.2, ((posSemidef_and_det_zero_iff_supporting_line p θ A).mp h1).2⟩

omit [Fintype n] in
/-- **Remark (`copolarineq`, L1026–1034)**: every principal submatrix of a positive semidefinite
pedal matrix is positive semidefinite. -/
theorem submatrix_pedalMatrix_posSemidef {m : Type*} {p θ : ℝ} {A : Matrix n n ℂ}
    (hPSD : (pedalMatrix p θ A).PosSemidef) (f : m → n) :
    ((pedalMatrix p θ A).submatrix f f).PosSemidef := hPSD.submatrix f

omit [Fintype n] in
/-- Every principal minor of a positive semidefinite pedal matrix is real and nonnegative. -/
theorem det_submatrix_pedalMatrix_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {p θ : ℝ} {A : Matrix n n ℂ} (hPSD : (pedalMatrix p θ A).PosSemidef) (f : m → n) :
    0 ≤ ((pedalMatrix p θ A).submatrix f f).det.re ∧
      ((pedalMatrix p θ A).submatrix f f).det.im = 0 :=
  let h := Complex.nonneg_iff.mp (hPSD.submatrix f).det_nonneg; ⟨h.1, h.2.symm⟩

omit [Fintype n] in
/-- `Finset`-indexed principal minor inequality for `pedalMatrix p θ A`. -/
theorem det_finset_submatrix_pedalMatrix_nonneg {p θ : ℝ} {A : Matrix n n ℂ}
    (hPSD : (pedalMatrix p θ A).PosSemidef) (s : Finset n) :
    0 ≤ ((pedalMatrix p θ A).submatrix (Subtype.val : s → n) Subtype.val).det.re ∧
      ((pedalMatrix p θ A).submatrix (Subtype.val : s → n) Subtype.val).det.im = 0 :=
  det_submatrix_pedalMatrix_nonneg hPSD (Subtype.val : s → n)

/-- Leading principal minor inequalities (L1029): $\det(p(A)_i) \ge 0$ for all $i \le N$. -/
theorem det_leadingPrincipalMinor_pedalMatrix_nonneg {N : ℕ} {p θ : ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hPSD : (pedalMatrix p θ A).PosSemidef)
    (i : ℕ) (hi : i ≤ N) :
    0 ≤ ((pedalMatrix p θ A).submatrix (Fin.castLE hi) (Fin.castLE hi)).det.re ∧
      ((pedalMatrix p θ A).submatrix (Fin.castLE hi) (Fin.castLE hi)).det.im = 0 :=
  det_submatrix_pedalMatrix_nonneg hPSD (Fin.castLE hi)

end CopolarRepresentation

/-! ### The $2 \times 2$ Case (`Prop n2prop` L155–161, L1106–1128) and Erratum -/

section FinTwoCase

private lemma trace_conjTranspose_mul_self_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Aᴴ * A).trace = ((∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [conjTranspose_apply, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.star_def, Complex.ofReal_add]
  apply Complex.ext <;> simp <;> ring

private lemma roots_fin_two_pair {a b c d : ℂ} (h : ({a, b} : Multiset ℂ) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Multiset ℂ) := by rw [← h]; exact Multiset.mem_cons_self a {b}
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
  · obtain rfl := Multiset.mem_singleton.mp ha'
    rw [Multiset.pair_comm c a] at h
    exact Or.inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩

/-- Squared departure from normality of a $2 \times 2$ matrix (L1126):
$\Delta_{\mathrm{F}}^2(A) = \mathrm{tr}(A^* A) - (|a|^2 + |b|^2)$. -/
theorem normalityDepartureSq_fin_two_eq_trace (A : Matrix (Fin 2) (Fin 2) ℂ) {a b : ℂ}
    (hroots : A.charpoly.roots = {a, b}) :
    A.normalityDepartureSq = (Aᴴ * A).trace.re - (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [Matrix.normalityDepartureSq_def, trace_conjTranspose_mul_self_fin_two, Complex.ofReal_re,
    hroots]
  simp [Multiset.insert_eq_cons]

private lemma det_pedalMatrix_upperTriangular_fin_two (p θ : ℝ) {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.IsUpperTriangular) :
    (pedalMatrix p θ T).det =
      (pedalCoord p θ (T 0 0) : ℂ) * (pedalCoord p θ (T 1 1) : ℂ) -
        ((‖T 0 1‖ ^ 2 / 4 : ℝ) : ℂ) := by
  have h10 : T 1 0 = 0 := hT (show (0 : Fin 2) < 1 by decide)
  let α : ℂ := Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)
  let β : ℂ := Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)
  have hdiag (i : Fin 2) : pedalMatrix p θ T i i = (pedalCoord p θ (T i i) : ℂ) := by
    simp only [pedalMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, conjTranspose_apply, smul_eq_mul, mul_one, ofReal_pedalCoord_eq]
  have h01 : pedalMatrix p θ T 0 1 = β * T 0 1 := by simp [pedalMatrix_def, h10, β]
  have h10_p : pedalMatrix p θ T 1 0 = -α * star (T 0 1) := by simp [pedalMatrix_def, h10, α]
  have hαβ : α * β = -(1 / 4 : ℂ) := by
    dsimp only [α, β]
    rw [div_mul_div_comm, ← Complex.exp_add,
      show Complex.I * (θ : ℂ) + -(Complex.I * (θ : ℂ)) = 0 by ring, Complex.exp_zero,
      show (2 * Complex.I) * (2 * Complex.I) = -4 by linear_combination 4 * Complex.I_sq]; ring
  have hnorm_sq : T 0 1 * star (T 0 1) = ((‖T 0 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Matrix.det_fin_two, hdiag 0, hdiag 1, h01, h10_p,
    show (pedalCoord p θ (T 0 0) : ℂ) * (pedalCoord p θ (T 1 1) : ℂ) -
        (β * T 0 1) * (-α * star (T 0 1)) =
      (pedalCoord p θ (T 0 0) : ℂ) * (pedalCoord p θ (T 1 1) : ℂ) +
        (α * β) * (T 0 1 * star (T 0 1)) by ring,
    hαβ, hnorm_sq, Complex.ofReal_div]
  push_cast; ring

/-- Determinant of the $2 \times 2$ pedal matrix (L1118):
$\det(p(A)) = p(a)\,p(b) - \frac{\Delta_{\mathrm{F}}^2(A)}{4}$. -/
theorem det_pedalMatrix_fin_two (p θ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) {a b : ℂ}
    (hroots : A.charpoly.roots = {a, b}) :
    (pedalMatrix p θ A).det =
      (pedalCoord p θ a : ℂ) * (pedalCoord p θ b : ℂ) -
        ((A.normalityDepartureSq / 4 : ℝ) : ℂ) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T : Matrix (Fin 2) (Fin 2) ℂ := star U * A * U
  have hroots_T : A.charpoly.roots = {T 0 0, T 1 1} := by
    rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
    simp [T, Fin.univ_succ, Multiset.insert_eq_cons]
  have hprod : (pedalCoord p θ a : ℂ) * (pedalCoord p θ b : ℂ) =
      (pedalCoord p θ (T 0 0) : ℂ) * (pedalCoord p θ (T 1 1) : ℂ) := by
    rcases roots_fin_two_pair (hroots.symm.trans hroots_T) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hdep : A.normalityDepartureSq = ‖T 0 1‖ ^ 2 := by
    rw [Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT]
    have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
    rw [hfilt, Finset.sum_singleton]
  rw [← det_pedalMatrix_conj_unitary hU p θ A, det_pedalMatrix_upperTriangular_fin_two p θ hT,
    hprod, hdep]

/-- Supporting lines to a $2 \times 2$ numerical range satisfy the ellipse coval equation
$p(a) p(b) = \Delta_{\mathrm{F}}^2(A) / 4$ (L1122). -/
theorem coval_fin_two_of_supporting_line {p θ : ℝ} {A : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hroots : A.charpoly.roots = {a, b}) (_hPSD : (pedalMatrix p θ A).PosSemidef)
    (hdet : (pedalMatrix p θ A).det = 0) :
    pedalCoord p θ a * pedalCoord p θ b = A.normalityDepartureSq / 4 := by
  have h := det_pedalMatrix_fin_two p θ A hroots; rw [hdet] at h
  simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using
    congrArg Complex.re (sub_eq_zero.mp h.symm)

/-- Characterization of supporting tangent lines in the $2 \times 2$ case via the ellipse coval
equation and trace nonnegativity $p(a) + p(b) \ge 0$. -/
theorem posSemidef_and_det_zero_fin_two_iff {p θ : ℝ} {A : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hroots : A.charpoly.roots = {a, b}) :
    (pedalMatrix p θ A).PosSemidef ∧ (pedalMatrix p θ A).det = 0 ↔
      pedalCoord p θ a * pedalCoord p θ b = A.normalityDepartureSq / 4 ∧
        0 ≤ pedalCoord p θ a + pedalCoord p θ b := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := pedalMatrix p θ A
  have hM : M.IsHermitian := isHermitian_pedalMatrix p θ A
  have htr : M.trace = (pedalCoord p θ a + pedalCoord p θ b : ℝ) := by
    have htr_roots : A.trace = a + b := by
      have h := Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly)
      rw [hroots] at h; simpa using h
    rw [trace_pedalMatrix p θ A, Fintype.card_fin, htr_roots,
      show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_inj]
    rw [pedalCoord_def, pedalCoord_def, pedalCoord_def,
      show ((a + b) / ((2 : ℝ) : ℂ)).re = (a.re + b.re) / 2 by
        rw [Complex.div_ofReal_re, Complex.add_re],
      show ((a + b) / ((2 : ℝ) : ℂ)).im = (a.im + b.im) / 2 by
        rw [Complex.div_ofReal_im, Complex.add_im]]; ring
  have hsum_r : hM.eigenvalues 0 + hM.eigenvalues 1 = pedalCoord p θ a + pedalCoord p θ b :=
    Complex.ofReal_injective <| by
      rw [← htr, hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two]; push_cast; rfl
  constructor
  · rintro ⟨hPSD, hdet⟩
    refine ⟨coval_fin_two_of_supporting_line hroots hPSD hdet, ?_⟩
    linarith [hPSD.eigenvalues_nonneg 0, hPSD.eigenvalues_nonneg 1]
  · rintro ⟨hcoval, hsum_nn⟩
    have hdet : M.det = 0 := by
      rw [show M = pedalMatrix p θ A from rfl, det_pedalMatrix_fin_two p θ A hroots,
        ← Complex.ofReal_mul, hcoval, sub_self]
    refine ⟨?_, hdet⟩
    rw [hM.posSemidef_iff_eigenvalues_nonneg]
    have hprod_r : hM.eigenvalues 0 * hM.eigenvalues 1 = 0 := Complex.ofReal_eq_zero.mp <| by
      rw [← hdet, hM.det_eq_prod_eigenvalues, Fin.prod_univ_two]; push_cast; rfl
    have h0' : 0 ≤ hM.eigenvalues 0 := by rcases mul_eq_zero.mp hprod_r with h0 | h1 <;> linarith
    have h1' : 0 ≤ hM.eigenvalues 1 := by rcases mul_eq_zero.mp hprod_r with h0 | h1 <;> linarith
    intro i; fin_cases i <;> first | exact h0' | exact h1'

private lemma frontier_upperTriangular_fin_two_ellipse {a₀ b₀ c : ℂ} (hc : c ≠ 0)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT00 : T 0 0 = a₀) (hT11 : T 1 1 = b₀)
    (hT01 : T 0 1 = c) (hT10 : T 1 0 = 0) {z : ℂ} (hz : z ∈ frontier T.numericalRange) :
    ovalDist z a₀ + ovalDist z b₀ = Real.sqrt (‖c‖ ^ 2 + ‖a₀ - b₀‖ ^ 2) := by
  have hT_nn : ¬ IsStarNormal T := fun _ ↦ hc <| by
    have hcomm : (Tᴴ * T) 0 0 = (T * Tᴴ) 0 0 := by rw [← star_eq_conjTranspose, star_comm_self']
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hcomm
    simp only [conjTranspose_apply, hT00, hT01, hT10, star_zero, mul_zero, add_zero] at hcomm
    have hcc : c * star c = 0 := by linear_combination -hcomm
    rw [Complex.star_def, Complex.mul_conj] at hcc
    exact Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hcc)
  have hz_mem : z ∈ T.numericalRange :=
    T.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz
  simp only [Matrix.numericalRange_eq_image_blochLinear_sphere, Set.mem_image,
    Metric.mem_sphere, dist_zero_right] at hz_mem
  obtain ⟨r, hr_sphere, hz_eq⟩ := hz_mem
  let u : ℂ := (a₀ - b₀) / c; let r_ker : EuclideanSpace ℝ (Fin 3) := !₂[1, -u.re, -u.im]
  have hr_ker_ne : r_ker ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp [r_ker] at h0'
  have hr_ker_val : Matrix.blochLinear T r_ker = 0 := by
    rw [Matrix.blochLinear_apply]
    change (1 : ℂ) * ((T 0 0 - T 1 1) / 2) + ((-u.re : ℝ) : ℂ) * ((T 0 1 + T 1 0) / 2) +
      ((-u.im : ℝ) : ℂ) * (Complex.I * (T 0 1 - T 1 0) / 2) = 0
    have hre_im : ((-u.re : ℝ) : ℂ) + ((-u.im : ℝ) : ℂ) * Complex.I = -u := by
      apply Complex.ext <;> simp
    rw [hT00, hT11, hT01, hT10, show (1 : ℂ) * ((a₀ - b₀) / 2) +
        ((-u.re : ℝ) : ℂ) * ((c + 0) / 2) +
        ((-u.im : ℝ) : ℂ) * (Complex.I * (c - 0) / 2) =
      (a₀ - b₀) / 2 + (((-u.re : ℝ) : ℂ) + ((-u.im : ℝ) : ℂ) * Complex.I) * (c / 2) by ring,
      hre_im]
    dsimp only [u]; field_simp [hc]; ring
  have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hinner_zero : ⟪r, r_ker⟫_ℝ = 0 := by
    let w_unit : EuclideanSpace ℝ (Fin 3) := ‖r_ker‖⁻¹ • r_ker
    have hw_ne : w_unit ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hr_ker_ne)) hr_ker_ne
    have hw_norm : ‖w_unit‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hr_ker_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr_ker_ne)]
    have hw_ker : Matrix.blochLinear T w_unit = 0 := by simp [w_unit, hr_ker_val]
    let t : ℝ := ⟪r, w_unit⟫_ℝ; let r' : EuclideanSpace ℝ (Fin 3) := r - (2 * t) • w_unit
    have hr'_norm : ‖r'‖ = 1 := by
      have hsq : ‖r'‖ ^ 2 = 1 := by
        rw [show r' = r + (-(2 * t)) • w_unit by simp only [r', sub_eq_add_neg, neg_smul],
          norm_add_sq_real, real_inner_smul_right, norm_smul, hw_norm, mul_one,
          Real.norm_eq_abs, sq_abs, hr_sphere]
        dsimp only [t]; ring
      nlinarith [norm_nonneg r']
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {s | ‖s‖ = 1 ∧ T.trace / 2 + T.blochLinear s = z}
    have hS_sub : S.Subsingleton := Set.encard_le_one_iff_subsingleton.mp <| by
      rw [← Matrix.encard_numericalRangeProjFiber_eq_bloch_fiber T z,
        Matrix.encard_numericalRangeProjFiber_eq_one_of_mem_frontier hT_nn hz]
    have hrr' : r = r' := hS_sub ⟨hr_sphere, hz_eq⟩
      ⟨hr'_norm, by simpa [r', map_sub, map_smul, hw_ker] using hz_eq⟩
    have hsmul0 : (2 * t) • w_unit = 0 := by
      have hsub := congrArg (fun x ↦ r - x) hrr'; simpa [r'] using hsub.symm
    have ht0 : t = 0 := (smul_eq_zero.mp hsmul0).elim (fun h ↦ by linarith) (fun h ↦ absurd h hw_ne)
    exact (mul_eq_zero.mp (by simpa [t, w_unit, real_inner_smul_right] using ht0)).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr hr_ker_ne))
  let r₀ : ℝ := r 0; let w : ℂ := ⟨r 1, r 2⟩
  have hr_sq : r₀ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq r; rw [hr_sphere, one_pow, Fin.sum_univ_three] at h
    have hw_sq : ‖w‖ ^ 2 = r 1 ^ 2 + r 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w, sq]
    simp only [Real.norm_eq_abs, sq_abs] at h; linarith
  have hr₀_eq : r₀ = (u * star w).re := by
    have hdot : ⟪r, r_ker⟫_ℝ = r 0 * 1 + r 1 * (-u.re) + r 2 * (-u.im) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change r_ker 0 * r 0 + r_ker 1 * r 1 + r_ker 2 * r 2 = _; simp [r_ker]; ring
    rw [hinner_zero] at hdot; dsimp only [r₀, w]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; linarith
  have h1mr : 0 ≤ 1 - r₀ := by nlinarith [sq_nonneg ‖w‖]
  have h1pr : 0 ≤ 1 + r₀ := by nlinarith [sq_nonneg ‖w‖]
  let m : ℂ := c / 2
  have hm_norm : ‖m‖ = ‖c‖ / 2 := by
    dsimp only [m]; rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hz_expr : z = (a₀ + b₀) / 2 + (r₀ : ℂ) * ((a₀ - b₀) / 2) + w * m := by
    rw [← hz_eq, Matrix.blochLinear_apply, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, hT00, hT11, hT01, hT10, add_zero, sub_zero]
    rw [← show (r 1 : ℂ) + (r 2 : ℂ) * Complex.I = w by apply Complex.ext <;> simp [w]]; ring
  have huc : u * m = (a₀ - b₀) / 2 := by dsimp only [u, m]; field_simp [hc]
  have hza : z - a₀ = m * (((r₀ - 1 : ℝ) : ℂ) * u + w) := by
    rw [hz_expr]; push_cast; linear_combination -((r₀ : ℂ) - 1) * huc
  have hzb : z - b₀ = m * (((r₀ + 1 : ℝ) : ℂ) * u + w) := by
    rw [hz_expr]; push_cast; linear_combination -((r₀ : ℂ) + 1) * huc
  have hnorm_combo (ε : ℝ) : ‖((r₀ + ε : ℝ) : ℂ) * u + w‖ ^ 2 =
      (r₀ + ε) ^ 2 * ‖u‖ ^ 2 + 2 * (r₀ + ε) * r₀ + (1 - r₀ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      mul_assoc ((r₀ + ε : ℝ) : ℂ), Complex.re_ofReal_mul, ← Complex.star_def,
      hr₀_eq.symm, show ‖w‖ ^ 2 = 1 - r₀ ^ 2 by linarith]; ring
  have hrad_minus : ‖((r₀ - 1 : ℝ) : ℂ) * u + w‖ = (1 - r₀) * Real.sqrt (‖u‖ ^ 2 + 1) := by
    have hsq : ‖((r₀ - 1 : ℝ) : ℂ) * u + w‖ ^ 2 = (1 - r₀) ^ 2 * (‖u‖ ^ 2 + 1) := by
      have h := hnorm_combo (-1); rw [show r₀ + -1 = r₀ - 1 by ring] at h; linarith [h]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1mr]
  have hrad_plus : ‖((r₀ + 1 : ℝ) : ℂ) * u + w‖ = (1 + r₀) * Real.sqrt (‖u‖ ^ 2 + 1) := by
    have hsq : ‖((r₀ + 1 : ℝ) : ℂ) * u + w‖ ^ 2 = (1 + r₀) ^ 2 * (‖u‖ ^ 2 + 1) := by
      linarith [hnorm_combo 1]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1pr]
  have hsqrt_id : ‖c‖ * Real.sqrt (‖u‖ ^ 2 + 1) = Real.sqrt (‖c‖ ^ 2 + ‖a₀ - b₀‖ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; dsimp only [u]; rw [norm_div, div_pow]; field_simp [hc_norm.ne']; ring
  rw [ovalDist_def, ovalDist_def, hza, hzb, norm_mul, norm_mul, hrad_minus, hrad_plus, hm_norm,
    ← hsqrt_id]; ring

/-- **Proposition (`n2prop`, L155–161, L1106–1128)**, with sharp erratum repair:
for every $2 \times 2$ complex matrix $A$ with characteristic roots $\{a, b\}$, every point
$z \in \partial W(A)$ satisfies $|z - a| + |z - b| = C$ where
$C = \sqrt{\Delta_{\mathrm{F}}^2(A) + |a - b|^2} \ge 0$, and $C > 0$ whenever $A$ is not a
scalar multiple of the identity. -/
theorem n2prop_ellipse (A : Matrix (Fin 2) (Fin 2) ℂ) {a b : ℂ}
    (hroots : A.charpoly.roots = {a, b}) :
    let C := Real.sqrt (A.normalityDepartureSq + ‖a - b‖ ^ 2)
    0 ≤ C ∧ ((∀ c : ℂ, A ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) → 0 < C) ∧
      ∀ z ∈ frontier A.numericalRange, ovalDist z a + ovalDist z b = C := by
  intro C
  refine ⟨Real.sqrt_nonneg _, fun hns ↦ ?_, fun z hz ↦ ?_⟩
  · apply Real.sqrt_pos.mpr
    by_cases hnorm : IsStarNormal A
    · obtain ⟨U, hU, d, hAd⟩ :=
        (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp hnorm
      have hd : star U * A * U = diagonal d := by
        calc star U * A * U = (star U * U) * diagonal d * (star U * U) := by
              rw [hAd]; simp only [Matrix.mul_assoc]
          _ = diagonal d := by rw [mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, Matrix.mul_one]
      have hd_ne : d 0 ≠ d 1 := fun heq ↦ hns (d 0) <| by
        have hdiag : diagonal d = d 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
        rw [hAd, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          mem_unitaryGroup_iff.mp hU]
      have hroots_d : A.charpoly.roots = {d 0, d 1} := by
        have htri : (diagonal d).IsUpperTriangular := fun i j hji ↦ diagonal_apply_ne d hji.ne'
        rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU (hd ▸ htri)]
        simp [hd, Fin.univ_succ, Multiset.insert_eq_cons]
      have hab_ne : a ≠ b := by
        rcases roots_fin_two_pair (hroots.symm.trans hroots_d) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hd_ne, hd_ne.symm]
      have hpos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne))
      linarith [Matrix.normalityDepartureSq_nonneg A]
    · have hdep_pos : 0 < A.normalityDepartureSq := lt_of_le_of_ne
        (Matrix.normalityDepartureSq_nonneg A)
        (Ne.symm (mt (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mp hnorm))
      linarith [sq_nonneg ‖a - b‖]
  · obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
    let T : Matrix (Fin 2) (Fin 2) ℂ := star U * A * U
    have hroots_T : A.charpoly.roots = {T 0 0, T 1 1} := by
      rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
      simp [T, Fin.univ_succ, Multiset.insert_eq_cons]
    have hoval_symm : ovalDist z a + ovalDist z b = ovalDist z (T 0 0) + ovalDist z (T 1 1) ∧
        ‖a - b‖ = ‖T 0 0 - T 1 1‖ := by
      rcases roots_fin_two_pair (hroots.symm.trans hroots_T) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨rfl, rfl⟩, ⟨add_comm _ _, norm_sub_rev _ _⟩]
    have hdep : A.normalityDepartureSq = ‖T 0 1‖ ^ 2 := by
      rw [Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT]
      have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
      rw [hfilt, Finset.sum_singleton]
    have hW_eq : T.numericalRange = A.numericalRange := by
      simpa [T, star_eq_conjTranspose] using
        Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A
    rw [hoval_symm.1, show C = Real.sqrt (‖T 0 1‖ ^ 2 + ‖T 0 0 - T 1 1‖ ^ 2) by
      dsimp only [C]; rw [hdep, hoval_symm.2]]
    by_cases hc : T 0 1 = 0
    · have h10 : T 1 0 = 0 := hT (show (0 : Fin 2) < 1 by decide)
      have hdiag : T = diagonal ![T 0 0, T 1 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hc, h10]
      have hz_T : z ∈ T.numericalRange :=
        hW_eq ▸ A.isCompact_numericalRange.isClosed.closure_eq ▸ frontier_subset_closure hz
      rw [hdiag, Matrix.numericalRange_diagonal_fin_two, segment_eq_image] at hz_T
      obtain ⟨t, ⟨ht0, ht1⟩, hzt⟩ := hz_T
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hzt
      have hza : z - T 0 0 = (t : ℂ) * (T 1 1 - T 0 0) := by rw [← hzt]; push_cast; ring
      have hzb : z - T 1 1 = ((1 - t : ℝ) : ℂ) * (T 0 0 - T 1 1) := by
        rw [← hzt]; push_cast; ring
      rw [ovalDist_def, ovalDist_def, hza, hzb, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ht0, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
        norm_sub_rev (T 1 1) (T 0 0), hc, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (norm_nonneg _)]
      ring
    · rw [← hW_eq] at hz
      exact frontier_upperTriangular_fin_two_ellipse hc rfl rfl rfl
        (hT (show (0 : Fin 2) < 1 by decide)) hz

/-- **Erratum counterexample for `Prop n2prop` (L155–161)**: for the scalar matrix
`A = 0 : Matrix (Fin 2) (Fin 2) ℂ`, any constant `C` satisfying
`∀ z ∈ frontier A.numericalRange, |z - a| + |z - b| = C` must satisfy `C = 0`, refuting `C > 0`. -/
theorem n2prop_strict_pos_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∃ a b : ℂ, A.charpoly.roots = {a, b} ∧
      ∀ C : ℝ, (∀ z ∈ frontier A.numericalRange, ovalDist z a + ovalDist z b = C) → ¬ (0 < C) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hroots : A.charpoly.roots = {(0 : ℂ), 0} := by simp [A, Matrix.charpoly_zero]; rfl
  have h0_fr : (0 : ℂ) ∈ frontier A.numericalRange := by
    rw [Matrix.numericalRange_eq_singleton_iff.mpr (show A = (0 : ℂ) • 1 by simp [A]),
      ← Metric.closedBall_zero, frontier_closedBall' (0 : ℂ) 0, Metric.mem_sphere,
      dist_zero_right, norm_zero]
  refine ⟨A, 0, 0, hroots, fun C hC hpos ↦ ?_⟩
  have hC0 := hC 0 h0_fr; simp only [ovalDist_self, add_zero] at hC0; linarith

end FinTwoCase

/-! ### Greedy Algorithm Lemma (`Lemma greedyalglemma`, L1206–1296) -/

section GreedyAlgorithm

open MvPolynomial

/-- Conjugation-and-swap involution on `MvPolynomial (Fin 3) ℂ`: conjugates coefficients and
swaps variables `X 1` and `X 2`, fixing `X 0`. -/
def swapConjPoly : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 3) ℂ :=
  (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)).toRingHom.comp
    (MvPolynomial.map (starRingEnd ℂ))

theorem swapConjPoly_def :
    swapConjPoly = (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)).toRingHom.comp
      (MvPolynomial.map (starRingEnd ℂ)) := by rfl

@[simp]
theorem swapConjPoly_C (c : ℂ) : swapConjPoly (MvPolynomial.C c) = MvPolynomial.C (star c) := by
  simp [swapConjPoly_def]

@[simp]
theorem swapConjPoly_X (i : Fin 3) :
    swapConjPoly (MvPolynomial.X i) = MvPolynomial.X (Equiv.swap (1 : Fin 3) 2 i) := by
  simp [swapConjPoly_def]

@[simp]
theorem swapConjPoly_swapConjPoly (f : MvPolynomial (Fin 3) ℂ) :
    swapConjPoly (swapConjPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem swapConjPoly_isHomogeneous_iff (f : MvPolynomial (Fin 3) ℂ) (m : ℕ) :
    (swapConjPoly f).IsHomogeneous m ↔ f.IsHomogeneous m := by
  rw [swapConjPoly_def, RingHom.comp_apply]
  change (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)
    (MvPolynomial.map (starRingEnd ℂ) f)).IsHomogeneous m ↔ f.IsHomogeneous m
  rw [MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff (Equiv.swap (1 : Fin 3) 2).injective]
  exact ⟨fun h ↦ h.of_map (starRingEnd ℂ).injective, fun h ↦ h.map (starRingEnd ℂ)⟩

theorem eval_swapConjPoly (f : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval v (swapConjPoly f) =
      star (MvPolynomial.eval (fun i ↦ star (v (Equiv.swap (1 : Fin 3) 2 i))) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm]

theorem eval_real_swapConjPoly (f : MvPolynomial (Fin 3) ℂ) (x y z : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (swapConjPoly f) =
      star (MvPolynomial.eval ![(x : ℂ), (z : ℂ), (y : ℂ)] f) := by
  rw [eval_swapConjPoly]; exact congrArg star <| congrArg (fun v ↦ MvPolynomial.eval v f) <| by
    ext i; fin_cases i <;> simp [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := map_sum (Polynomial.evalRingHom x) g s

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  simp only [← Polynomial.lcoeff_apply, map_sum]

private lemma polynomial_eq_zero_of_nat_pos_eval {q : Polynomial ℂ}
    (hq : ∀ k : ℕ, q.eval (((k + 1 : ℕ) : ℝ) : ℂ) = 0) : q = 0 := by
  by_contra hne
  let f : ℕ → ℂ := fun k ↦ (((k + 1 : ℕ) : ℝ) : ℂ)
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Nat.succ.inj (Nat.cast_injective (Complex.ofReal_injective h))
  let s : Finset ℂ := (Finset.range (q.natDegree + 1)).image f
  have hs_sub : s ⊆ q.roots.toFinset := fun w hw ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hq k))
  have hs_card : s.card = q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hle := (Finset.card_le_card hs_sub).trans (Multiset.toFinset_card_le q.roots)
  have hdeg := Polynomial.card_roots' q; omega

private lemma polynomial_eq_zero_of_real_eval {q : Polynomial ℂ}
    (hq : ∀ x : ℝ, q.eval (x : ℂ) = 0) : q = 0 :=
  polynomial_eq_zero_of_nat_pos_eval fun k ↦ by simpa using hq ((k : ℝ) + 1)

/-- A multivariate polynomial in `MvPolynomial (Fin n) ℂ` that vanishes on all real points is the
zero polynomial. -/
theorem mvPolynomial_eq_zero_of_real_eval {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : ∀ v : Fin n → ℝ, MvPolynomial.eval (fun i ↦ (v i : ℂ)) p = 0) : p = 0 := by
  induction n with
  | zero =>
    have hc : p = MvPolynomial.C (MvPolynomial.eval (fun _ : Fin 0 ↦ (0 : ℂ)) p) := by
      rw [MvPolynomial.eq_C_of_isEmpty p]; simp
    rw [hc, show (fun _ : Fin 0 ↦ (0 : ℂ)) = (fun _ : Fin 0 ↦ ((0 : ℝ) : ℂ)) from rfl,
      hp (fun _ ↦ 0), map_zero]
  | succ n ih =>
    let q := MvPolynomial.finSuccEquiv ℂ n p
    have hq0 : q = 0 := by
      ext1; ext1 k; rw [Polynomial.coeff_zero]; apply ih; intro w
      let Q : Polynomial ℂ := q.map (MvPolynomial.eval (fun i ↦ (w i : ℂ)))
      have hQ_eval : ∀ x : ℝ, Q.eval (x : ℂ) = 0 := fun x ↦ by
        have hev := MvPolynomial.eval_eq_eval_mv_eval' (fun i ↦ (w i : ℂ)) (x : ℂ) p
        have hvec : Fin.cons (x : ℂ) (fun i ↦ (w i : ℂ)) =
            fun i ↦ ((@Fin.cons n (fun _ ↦ ℝ) x w i : ℝ) : ℂ) := by
          ext i; cases i using Fin.cases <;> rfl
        rw [hvec] at hev; change Polynomial.eval (x : ℂ) Q = 0
        rw [← hev]; exact hp (@Fin.cons n (fun _ ↦ ℝ) x w)
      simpa [Q] using congrArg (fun r : Polynomial ℂ ↦ r.coeff k)
        (polynomial_eq_zero_of_real_eval hQ_eval)
    exact (MvPolynomial.finSuccEquiv ℂ n).injective (hq0.trans (map_zero _).symm)

private lemma eval_smul_isHomogeneous {n : ℕ} {f : MvPolynomial (Fin n) ℂ} {m : ℕ}
    (hf : f.IsHomogeneous m) (t : ℂ) (v : Fin n → ℂ) :
    MvPolynomial.eval (t • v) f = t ^ m * MvPolynomial.eval v f := by
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i : Fin n, d i = m := by
    have h := hf (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply] at h; simpa [Finsupp.sum_fintype] using h
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
  rw [show d.prod (fun i e ↦ (t * v i) ^ e) = d.prod (fun _ e ↦ t ^ e) * d.prod (fun i e ↦ v i ^ e)
    by simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib],
    show d.prod (fun _ e ↦ t ^ e) = t ^ (∑ i : Fin n, d i) by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finset.prod_pow_eq_pow_sum],
    hdeg]; ring

/-- Homogeneity of degree `m` for `f : MvPolynomial (Fin 3) ℂ` is equivalent to the real-variable
scaling identity $f(tx, ty, tz) = t^m f(x, y, z)$ for all $t, x, y, z \in \mathbb{R}$. -/
theorem isHomogeneous_iff_real_scaling (f : MvPolynomial (Fin 3) ℂ) (m : ℕ) :
    f.IsHomogeneous m ↔
      ∀ t x y z : ℝ,
        MvPolynomial.eval ![(t * x : ℂ), (t * y : ℂ), (t * z : ℂ)] f =
          (t : ℂ) ^ m * MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f := by
  constructor
  · intro hf t x y z
    rw [show ![(t * x : ℂ), (t * y : ℂ), (t * z : ℂ)] =
      (t : ℂ) • ![(x : ℂ), (y : ℂ), (z : ℂ)] by ext i; fin_cases i <;> simp,
      eval_smul_isHomogeneous hf]
  · intro hscale
    have hcomp_zero : ∀ k : ℕ, k ≠ m → MvPolynomial.homogeneousComponent k f = 0 := by
      intro k hkm; apply mvPolynomial_eq_zero_of_real_eval; intro v
      let x := v 0; let y := v 1; let z := v 2
      rw [show (fun i : Fin 3 ↦ (v i : ℂ)) = ![(x : ℂ), (y : ℂ), (z : ℂ)] by
        ext i; fin_cases i <;> rfl]
      let P : Polynomial ℂ := (∑ j ∈ Finset.range (f.totalDegree + 1),
          Polynomial.C (MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)]
            (MvPolynomial.homogeneousComponent j f)) * Polynomial.X ^ j) -
        Polynomial.C (MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f) * Polynomial.X ^ m
      have hP0 : P = 0 := polynomial_eq_zero_of_real_eval fun t ↦ by
        have heval_sum : MvPolynomial.eval ![(t * x : ℂ), (t * y : ℂ), (t * z : ℂ)] f =
            ∑ j ∈ Finset.range (f.totalDegree + 1),
              MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)]
                (MvPolynomial.homogeneousComponent j f) * (t : ℂ) ^ j := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ![(t * x : ℂ), (t * y : ℂ), (t * z : ℂ)] =
            (t : ℂ) • ![(x : ℂ), (y : ℂ), (z : ℂ)] by ext i; fin_cases i <;> simp,
            eval_smul_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j f), mul_comm]
        simp only [P, Polynomial.eval_sub, poly_eval_sum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← heval_sum, hscale t x y z, mul_comm, sub_self]
      by_cases hk_le : k < f.totalDegree + 1
      · have hcoeff := congrArg (fun r : Polynomial ℂ ↦ r.coeff k) hP0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, poly_coeff_sum,
          Polynomial.coeff_C_mul_X_pow] at hcoeff
        have hsum_k : (∑ j ∈ Finset.range (f.totalDegree + 1), if k = j then MvPolynomial.eval
            ![(x : ℂ), (y : ℂ), (z : ℂ)] (MvPolynomial.homogeneousComponent j f) else 0) =
            MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)]
              (MvPolynomial.homogeneousComponent k f) := by simp [hk_le]
        rwa [hsum_k, ite_eq_right_iff.mpr fun h ↦ absurd h hkm, sub_zero] at hcoeff
      · exact (MvPolynomial.homogeneousComponent_eq_zero k f (by omega)).symm ▸ map_zero _
    rw [← MvPolynomial.sum_homogeneousComponent f]
    by_cases hm : m < f.totalDegree + 1
    · rw [Finset.sum_eq_single m (fun j _ hjm ↦ hcomp_zero j hjm) (fun h ↦ absurd (by simp [hm]) h)]
      exact MvPolynomial.homogeneousComponent_isHomogeneous m f
    · rw [Finset.sum_eq_zero fun j hj ↦ hcomp_zero j (by rw [Finset.mem_range] at hj; omega)]
      exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ m

/-- Symmetry in the last two variables under conjugation
($\overline{f(x, y, z)} = f(x, z, y)$ on $\mathbb{R}^3$) is equivalent to `swapConjPoly f = f`. -/
theorem swapConjPoly_eq_self_iff_real_eval (f : MvPolynomial (Fin 3) ℂ) :
    swapConjPoly f = f ↔
      ∀ x y z : ℝ,
        star (MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f) =
          MvPolynomial.eval ![(x : ℂ), (z : ℂ), (y : ℂ)] f := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ sub_eq_zero.mp <| mvPolynomial_eq_zero_of_real_eval fun v ↦ ?_⟩
  · have hev := congrArg (MvPolynomial.eval ![(x : ℂ), (z : ℂ), (y : ℂ)]) h
    rwa [eval_real_swapConjPoly] at hev
  · rw [show (fun i : Fin 3 ↦ (v i : ℂ)) = ![(v 0 : ℂ), (v 1 : ℂ), (v 2 : ℂ)] by
      ext i; fin_cases i <;> rfl, map_sub, eval_real_swapConjPoly, h (v 0) (v 2) (v 1), sub_self]

private lemma coeff_swapConjPoly (f : MvPolynomial (Fin 3) ℂ) (d : Fin 3 →₀ ℕ) :
    (swapConjPoly f).coeff d = star (f.coeff (d.equivMapDomain (Equiv.swap (1 : Fin 3) 2))) := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
  have hmap : (d.equivMapDomain σ).mapDomain σ = d := by
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      show (⇑σ ∘ ⇑σ) = id by ext x; simp [σ], Finsupp.mapDomain_id]
  rw [swapConjPoly_def, RingHom.comp_apply]
  change (MvPolynomial.rename σ (MvPolynomial.map (starRingEnd ℂ) f)).coeff d = _
  nth_rw 1 [← hmap]
  rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective, MvPolynomial.coeff_map, starRingEnd_apply]

private lemma degree_three_eq {h : MvPolynomial (Fin 3) ℂ} {m : ℕ} (hh : h.IsHomogeneous m)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ h.support) : d 0 + d 1 + d 2 = m := by
  have := hh (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply] at this; simpa [Finsupp.sum_fintype, Fin.sum_univ_three] using this

private lemma dvd_X1_mul_X2_of_homogeneous_eval_zero {h : MvPolynomial (Fin 3) ℂ} {m : ℕ}
    (hh_hom : h.IsHomogeneous m) (hh_sym : swapConjPoly h = h)
    (hh_zero : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] h = 0) :
    ∃ fTilde : MvPolynomial (Fin 3) ℂ,
      h = MvPolynomial.X 1 * MvPolynomial.X 2 * fTilde ∧
        fTilde.IsHomogeneous (m - 2) ∧ swapConjPoly fTilde = fTilde := by
  have hvanish1 : ∀ α ∈ h.support, 1 ≤ α 1 := by
    let P : Polynomial ℂ := ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (h.coeff (Finsupp.single 0 k + Finsupp.single 2 (m - k))) * Polynomial.X ^ k
    have hP_eval : ∀ x : ℂ, P.eval x = MvPolynomial.eval ![x, 0, 1] h := fun x ↦ by
      simp only [P, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      conv_rhs => rw [← h.support_sum_monomial_coeff, map_sum]
      have hterm (d : Fin 3 →₀ ℕ) :
          MvPolynomial.eval ![x, 0, 1] (MvPolynomial.monomial d (h.coeff d)) =
            if d 1 = 0 then h.coeff d * x ^ d 0 else 0 := by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        by_cases h1 : d 1 = 0 <;> simp [h1]
      have hsum_rhs : (∑ d ∈ h.support, MvPolynomial.eval ![x, 0, 1]
          (MvPolynomial.monomial d (h.coeff d))) =
          ∑ d ∈ h.support.filter (fun d ↦ d 1 = 0), h.coeff d * x ^ d 0 := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun d _ ↦ hterm d
      let S : Finset ℕ := (Finset.range (m + 1)).filter
        (fun k ↦ Finsupp.single 0 k + Finsupp.single 2 (m - k) ∈ h.support)
      have hsum_lhs : (∑ k ∈ Finset.range (m + 1),
          h.coeff (Finsupp.single 0 k + Finsupp.single 2 (m - k)) * x ^ k) =
          ∑ k ∈ S, h.coeff (Finsupp.single 0 k + Finsupp.single 2 (m - k)) * x ^ k := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkS ↦ ?_).symm
        have hnot : Finsupp.single 0 k + Finsupp.single 2 (m - k) ∉ h.support := fun hmem ↦
          hkS (Finset.mem_filter.mpr ⟨‹_›, hmem⟩)
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
      rw [hsum_lhs, hsum_rhs]
      refine Finset.sum_nbij' (fun k ↦ Finsupp.single 0 k + Finsupp.single 2 (m - k))
        (fun d ↦ d 0) (fun k hk ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, by simp⟩)
        (fun d hd ↦ ?_) (fun k _ ↦ by simp) (fun d hd ↦ ?_) (fun k _ ↦ by simp)
      · have hd_mem := (Finset.mem_filter.mp hd).1; have hd1 := (Finset.mem_filter.mp hd).2
        have hdeg := degree_three_eq hh_hom hd_mem
        have hd_eq : Finsupp.single 0 (d 0) + Finsupp.single 2 (m - d 0) = d := by
          ext i; fin_cases i <;> simp [hd1]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hd_eq]⟩
      · have hd_mem := (Finset.mem_filter.mp hd).1; have hd1 := (Finset.mem_filter.mp hd).2
        have hdeg := degree_three_eq hh_hom hd_mem
        ext i; fin_cases i <;> simp [hd1]; omega
    have hP0 : P = 0 := polynomial_eq_zero_of_real_eval fun x ↦ (hP_eval x).trans (hh_zero x)
    intro α hα; by_contra hlt
    have hα1 : α 1 = 0 := by omega
    have hdeg := degree_three_eq hh_hom hα; have hk : α 0 < m + 1 := by omega
    have hα_eq : α = Finsupp.single 0 (α 0) + Finsupp.single 2 (m - α 0) := by
      ext i; fin_cases i <;> simp [hα1]; omega
    have hcoeff0 := congrArg (fun r : Polynomial ℂ ↦ r.coeff (α 0)) hP0
    simp only [P, Polynomial.coeff_zero, poly_coeff_sum, Polynomial.coeff_C_mul_X_pow] at hcoeff0
    have hsum_k : (∑ k ∈ Finset.range (m + 1), if α 0 = k then
        h.coeff (Finsupp.single 0 k + Finsupp.single 2 (m - k)) else 0) =
        h.coeff (Finsupp.single 0 (α 0) + Finsupp.single 2 (m - α 0)) := by simp [hk]
    rw [hsum_k, ← hα_eq] at hcoeff0; exact (MvPolynomial.mem_support_iff.mp hα) hcoeff0
  have hvanish2 : ∀ α ∈ h.support, 1 ≤ α 2 := fun α hα ↦ by
    let β := α.equivMapDomain (Equiv.swap (1 : Fin 3) 2)
    have hβ_coeff : h.coeff β = star (h.coeff α) := by
      have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff α) hh_sym
      rw [coeff_swapConjPoly] at hc; exact (congrArg star hc).symm.trans (star_star _) |>.symm
    have hβ1 := hvanish1 β <| MvPolynomial.mem_support_iff.mpr
      (hβ_coeff ▸ star_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hα))
    have hval : β 1 = α 2 := by
      rw [Finsupp.equivMapDomain_apply]; change α (Equiv.swap (1 : Fin 3) 2 1) = α 2; simp
    omega
  let s12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  let fTilde : MvPolynomial (Fin 3) ℂ :=
    ∑ α ∈ h.support, MvPolynomial.monomial (α - s12) (h.coeff α)
  have hX12 : MvPolynomial.X (R := ℂ) 1 * MvPolynomial.X 2 = MvPolynomial.monomial s12 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hmul : MvPolynomial.X 1 * MvPolynomial.X 2 * fTilde = h := by
    rw [hX12, Finset.mul_sum]; conv_rhs => rw [← h.support_sum_monomial_coeff]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, show s12 + (α - s12) = α by
      have h1 := hvanish1 α hα; have h2 := hvanish2 α hα
      apply Finsupp.ext; intro i; fin_cases i <;> simp [s12] <;> omega]
  have hfTilde_hom : fTilde.IsHomogeneous (m - 2) := by
    apply MvPolynomial.IsHomogeneous.sum; intro α hα; apply MvPolynomial.isHomogeneous_monomial
    have h1 := hvanish1 α hα; have h2 := hvanish2 α hα; have hdeg := degree_three_eq hh_hom hα
    change ∑ i ∈ (α - s12).support, (α - s12) i = m - 2
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_three]; simp [s12]; omega
  have hfTilde_sym : swapConjPoly fTilde = fTilde := by
    have hswap12 : swapConjPoly (MvPolynomial.X 1 * MvPolynomial.X 2) =
        MvPolynomial.X 1 * MvPolynomial.X 2 := by simp [map_mul, mul_comm]
    refine mul_left_cancel₀ (hX12 ▸ MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero) ?_
    conv_lhs => rw [← hswap12, ← map_mul, hmul, hh_sym, ← hmul]
  exact ⟨fTilde, hmul.symm, hfTilde_hom, hfTilde_sym⟩

private lemma hlin_isHomogeneous (a b : ℂ) :
    (MvPolynomial.X (0 : Fin 3) - MvPolynomial.C a * MvPolynomial.X 1 -
      MvPolynomial.C b * MvPolynomial.X 2).IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).sub
    (MvPolynomial.isHomogeneous_C_mul_X a (1 : Fin 3))).sub
    (MvPolynomial.isHomogeneous_C_mul_X b (2 : Fin 3))

private lemma hlin_prod_isHomogeneous {k : ℕ} (lam : Fin k → ℂ) :
    (∏ j : Fin k, (MvPolynomial.X (0 : Fin 3) - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
      MvPolynomial.C (lam j) * MvPolynomial.X 2)).IsHomogeneous k := by
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1)
    (fun j _ ↦ hlin_isHomogeneous (star (lam j)) (lam j))

private lemma hlin_prod_swapConjPoly {k : ℕ} (lam : Fin k → ℂ) :
    swapConjPoly (∏ j : Fin k, (MvPolynomial.X (0 : Fin 3) -
        MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
        MvPolynomial.C (lam j) * MvPolynomial.X 2)) =
      ∏ j : Fin k, (MvPolynomial.X (0 : Fin 3) - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
        MvPolynomial.C (lam j) * MvPolynomial.X 2) := by
  rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_sub, map_mul, swapConjPoly_X, swapConjPoly_C, star_star,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; ring

/-- Finite set of `d`-th roots of `-γ`: $\{\beta \in \mathbb{C} \mid \beta^d = -\gamma\}$. -/
def negRootsFinset (γ : ℂ) (d : ℕ) : Finset ℂ :=
  (Polynomial.X ^ d + Polynomial.C γ).roots.toFinset

theorem negRootsFinset_def (γ : ℂ) (d : ℕ) :
    negRootsFinset γ d = (Polynomial.X ^ d + Polynomial.C γ).roots.toFinset := by rfl

private lemma polynomial_X_pow_add_C_ne_zero {γ : ℂ} {d : ℕ} (hd : d ≠ 0) :
    Polynomial.X ^ d + Polynomial.C γ ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff d) h0; simp [Polynomial.coeff_C, hd] at hc

theorem mem_negRootsFinset_iff {γ : ℂ} {d : ℕ} (hd : d ≠ 0) {β : ℂ} :
    β ∈ negRootsFinset γ d ↔ β ^ d = -γ := by
  rw [negRootsFinset_def, Multiset.mem_toFinset,
    Polynomial.mem_roots (polynomial_X_pow_add_C_ne_zero hd)]
  simp [add_eq_zero_iff_eq_neg]

private lemma negRootsFinset_nodup {γ : ℂ} {d : ℕ} (hd : d ≠ 0) (hγ : γ ≠ 0) :
    (Polynomial.X ^ d + Polynomial.C γ).roots.Nodup := by
  rw [show Polynomial.X ^ d + Polynomial.C γ = Polynomial.X ^ d - Polynomial.C (-γ) by
    rw [map_neg, sub_neg_eq_add]]
  exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C (-γ)
    (Nat.cast_ne_zero.mpr hd) (neg_ne_zero.mpr hγ))

theorem card_negRootsFinset {γ : ℂ} {d : ℕ} (hd : d ≠ 0) (hγ : γ ≠ 0) :
    (negRootsFinset γ d).card = d := by
  let Q : Polynomial ℂ := Polynomial.X ^ d + Polynomial.C γ
  have hlt : (Polynomial.C γ).degree < (Polynomial.X ^ d : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero hd)
  have hQ_deg : Q.natDegree = d := by
    rw [show Q = Polynomial.X ^ d + Polynomial.C γ from rfl,
      Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hcard := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Q)
  rw [negRootsFinset_def, Multiset.toFinset_card_of_nodup (negRootsFinset_nodup hd hγ),
    hcard, hQ_deg]

theorem prod_neg_negRootsFinset {γ : ℂ} {d : ℕ} (hd : d ≠ 0) (hγ : γ ≠ 0) :
    ∏ β ∈ negRootsFinset γ d, (-β) = γ := by
  let Q : Polynomial ℂ := Polynomial.X ^ d + Polynomial.C γ
  have hlt : (Polynomial.C γ).degree < (Polynomial.X ^ d : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero hd)
  have hQ_finset : Q = ∏ β ∈ negRootsFinset γ d, (Polynomial.X - Polynomial.C β) := by
    rw [negRootsFinset_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      (negRootsFinset_nodup hd hγ).dedup]
    exact (IsAlgClosed.splits Q).eq_prod_roots_of_monic ((Polynomial.monic_X_pow d).add_of_left hlt)
  have hev := congrArg (Polynomial.eval 0) hQ_finset
  simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hd, zero_add,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, zero_sub] at hev
  exact hev.symm

private lemma negRoots_prod_isHomogeneous {γ : ℂ} {d : ℕ} (hd : d ≠ 0) (hγ : γ ≠ 0) :
    (∏ β ∈ negRootsFinset γ d,
      (-MvPolynomial.C (star β) * MvPolynomial.X (1 : Fin 3) -
        MvPolynomial.C β * MvPolynomial.X 2)).IsHomogeneous d := by
  have hfac : ∀ β : ℂ, (-MvPolynomial.C (star β) * MvPolynomial.X (1 : Fin 3) -
      MvPolynomial.C β * MvPolynomial.X 2).IsHomogeneous 1 := fun β ↦ by
    rw [show -MvPolynomial.C (star β) * MvPolynomial.X (1 : Fin 3) =
      MvPolynomial.C (-star β) * MvPolynomial.X 1 by simp]
    exact (MvPolynomial.isHomogeneous_C_mul_X _ (1 : Fin 3)).sub
      (MvPolynomial.isHomogeneous_C_mul_X β (2 : Fin 3))
  have hp := MvPolynomial.IsHomogeneous.prod (negRootsFinset γ d) _ (fun _ ↦ 1) (fun β _ ↦ hfac β)
  simpa [Finset.sum_const, smul_eq_mul, mul_one, card_negRootsFinset hd hγ] using hp

private lemma negRoots_prod_swapConjPoly (γ : ℂ) (d : ℕ) :
    swapConjPoly (∏ β ∈ negRootsFinset γ d,
        (-MvPolynomial.C (star β) * MvPolynomial.X (1 : Fin 3) -
          MvPolynomial.C β * MvPolynomial.X 2)) =
      ∏ β ∈ negRootsFinset γ d,
        (-MvPolynomial.C (star β) * MvPolynomial.X (1 : Fin 3) -
          MvPolynomial.C β * MvPolynomial.X 2) := by
  rw [map_prod]; refine Finset.prod_congr rfl fun β _ ↦ ?_
  simp only [map_sub, map_neg, map_mul, swapConjPoly_C, swapConjPoly_X, star_star,
    Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private lemma eval_eval₂Hom_fin3 (v : Fin 3 → Polynomial ℂ) (f : MvPolynomial (Fin 3) ℂ) (t : ℂ) :
    (MvPolynomial.eval₂Hom Polynomial.C v f).eval t =
      MvPolynomial.eval (fun i ↦ (v i).eval t) f := by
  have h : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C v) =
      MvPolynomial.eval (fun i ↦ (v i).eval t) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  exact RingHom.congr_fun h f

/-- **Greedy algorithm, Case 1 (L1214–1215)**: if $f(x, 0, 1) = 0$ for all $x$, then
$f(x, y, z) = y z \, \tilde{f}(x, y, z)$ for a homogeneous polynomial $\tilde{f}$ of degree
$m - 2$ satisfying $\overline{\tilde{f}(x, y, z)} = \tilde{f}(x, z, y)$. -/
theorem greedy_case1 {f : MvPolynomial (Fin 3) ℂ} {m : ℕ} (hf_hom : f.IsHomogeneous m)
    (hf_sym : swapConjPoly f = f) (hzero : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f = 0) :
    ∃ fTilde : MvPolynomial (Fin 3) ℂ,
      f = MvPolynomial.X 1 * MvPolynomial.X 2 * fTilde ∧
        fTilde.IsHomogeneous (m - 2) ∧ swapConjPoly fTilde = fTilde :=
  dvd_X1_mul_X2_of_homogeneous_eval_zero hf_hom hf_sym hzero

/-- **Greedy algorithm, Case 2 (L1216–1218)**: if
$f(x, 0, 1) = \gamma \prod_{j=1}^m (x - \lambda_j)$ with $\gamma \neq 0$, then
$\gamma = f(1, 0, 0) \in \mathbb{R}$ and subtracting
$f(1, 0, 0) \prod_{j=1}^m (x - \bar{\lambda}_j y - \lambda_j z)$ leaves a multiple of $y z$. -/
theorem greedy_case2 {f : MvPolynomial (Fin 3) ℂ} {m : ℕ} (hf_hom : f.IsHomogeneous m)
    (hf_sym : swapConjPoly f = f) {γ : ℂ} (_hγ : γ ≠ 0) (lam : Fin m → ℂ)
    (hcase : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f = γ * ∏ j : Fin m, (x - lam j)) :
    γ = MvPolynomial.eval ![1, 0, 0] f ∧ star γ = γ ∧
      ∃ fTilde : MvPolynomial (Fin 3) ℂ,
        f - MvPolynomial.C (MvPolynomial.eval ![1, 0, 0] f) *
            ∏ j : Fin m, (MvPolynomial.X 0 - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
              MvPolynomial.C (lam j) * MvPolynomial.X 2) =
          MvPolynomial.X 1 * MvPolynomial.X 2 * fTilde ∧
        fTilde.IsHomogeneous (m - 2) ∧ swapConjPoly fTilde = fTilde := by
  let p_t : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![1, 0, Polynomial.X] f
  let q_t : Polynomial ℂ := Polynomial.C γ * ∏ j : Fin m, (1 - Polynomial.C (lam j) * Polynomial.X)
  have heval_pt (t : ℂ) : p_t.eval t = MvPolynomial.eval ![1, 0, t] f := by
    rw [eval_eval₂Hom_fin3]
    exact congrArg (fun v ↦ MvPolynomial.eval v f) (by ext i; fin_cases i <;> simp)
  have hp_eq : ∀ t : ℂ, t ≠ 0 → p_t.eval t = q_t.eval t := fun t ht ↦ by
    have hvec : ![1, 0, t] = t • ![t⁻¹, 0, 1] := by ext i; fin_cases i <;> simp [ht]
    rw [heval_pt, hvec, eval_smul_isHomogeneous hf_hom, hcase t⁻¹]
    simp only [q_t, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [← mul_assoc, mul_comm (t ^ m) γ, mul_assoc]; congr 1
    rw [show t ^ m = ∏ _j : Fin m, t by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [ht]
  have hpq : p_t = q_t := sub_eq_zero.mp <| polynomial_eq_zero_of_nat_pos_eval fun k ↦ by
    have hk_ne : (((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by norm_cast
    rw [Polynomial.eval_sub, hp_eq _ hk_ne, sub_self]
  have hγ_val : γ = MvPolynomial.eval ![1, 0, 0] f := by
    have hev0 := congrArg (Polynomial.eval 0) hpq
    rw [heval_pt 0, show q_t.eval 0 = γ by simp [q_t, Polynomial.eval_prod]] at hev0
    exact hev0.symm
  have hγ_real : star γ = γ := by
    simpa [hγ_val] using (swapConjPoly_eq_self_iff_real_eval f).mp hf_sym 1 0 0
  let G : MvPolynomial (Fin 3) ℂ := MvPolynomial.C (MvPolynomial.eval ![1, 0, 0] f) *
    ∏ j : Fin m, (MvPolynomial.X 0 - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
      MvPolynomial.C (lam j) * MvPolynomial.X 2)
  have hG_sym : swapConjPoly G = G := by
    dsimp only [G]; rw [map_mul, swapConjPoly_C, ← hγ_val, hγ_real, hlin_prod_swapConjPoly]
  obtain ⟨fTilde, hmul, hfTilde_hom, hfTilde_sym⟩ := dvd_X1_mul_X2_of_homogeneous_eval_zero
    (hf_hom.sub ((hlin_prod_isHomogeneous lam).C_mul _)) (by rw [map_sub, hf_sym, hG_sym])
    fun x ↦ by rw [map_sub, hcase x]; simp [← hγ_val]
  exact ⟨hγ_val, hγ_real, fTilde, hmul, hfTilde_hom, hfTilde_sym⟩

/-- **Greedy algorithm, Case 3 (L1219–1222)**: if
$f(x, 0, 1) = \gamma \prod_{j=1}^k (x - \lambda_j)$ with $\gamma \neq 0$ and $k < m$, then
subtracting $\prod_{j=1}^k (x - \bar{\lambda}_j y - \lambda_j z)
\prod_{\beta^{m-k} = -\gamma} (-\bar{\beta} y - \beta z)$ leaves a multiple of $y z$. -/
theorem greedy_case3 {f : MvPolynomial (Fin 3) ℂ} {m k : ℕ} (hk : k < m)
    (hf_hom : f.IsHomogeneous m) (hf_sym : swapConjPoly f = f) {γ : ℂ} (hγ : γ ≠ 0)
    (lam : Fin k → ℂ)
    (hcase : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f = γ * ∏ j : Fin k, (x - lam j)) :
    ∃ fTilde : MvPolynomial (Fin 3) ℂ,
      f - (∏ j : Fin k, (MvPolynomial.X 0 - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
            MvPolynomial.C (lam j) * MvPolynomial.X 2)) *
          (∏ β ∈ negRootsFinset γ (m - k),
            (-MvPolynomial.C (star β) * MvPolynomial.X 1 - MvPolynomial.C β * MvPolynomial.X 2)) =
        MvPolynomial.X 1 * MvPolynomial.X 2 * fTilde ∧
      fTilde.IsHomogeneous (m - 2) ∧ swapConjPoly fTilde = fTilde := by
  have hd_ne : m - k ≠ 0 := Nat.sub_ne_zero_of_lt hk
  let P1 : MvPolynomial (Fin 3) ℂ := ∏ j : Fin k,
    (MvPolynomial.X 0 - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
      MvPolynomial.C (lam j) * MvPolynomial.X 2)
  let P2 : MvPolynomial (Fin 3) ℂ := ∏ β ∈ negRootsFinset γ (m - k),
    (-MvPolynomial.C (star β) * MvPolynomial.X 1 - MvPolynomial.C β * MvPolynomial.X 2)
  have hm : k + (m - k) = m := by omega
  have hG_hom : (P1 * P2).IsHomogeneous m :=
    hm ▸ (hlin_prod_isHomogeneous lam).mul (negRoots_prod_isHomogeneous hd_ne hγ)
  have hG_eval : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] (f - P1 * P2) = 0 := fun x ↦ by
    have hp1 : MvPolynomial.eval ![x, 0, 1] P1 = ∏ j : Fin k, (x - lam j) := by simp [P1, map_prod]
    have hp2 : MvPolynomial.eval ![x, 0, 1] P2 = γ := by
      simp only [P2, map_prod, map_sub, map_neg, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_one, Matrix.cons_val_two]
      simpa using prod_neg_negRootsFinset hd_ne hγ
    rw [map_sub, map_mul, hcase x, hp1, hp2, mul_comm γ _, sub_self]
  exact dvd_X1_mul_X2_of_homogeneous_eval_zero (hf_hom.sub hG_hom)
    (by rw [map_sub, map_mul, hf_sym, hlin_prod_swapConjPoly, negRoots_prod_swapConjPoly]) hG_eval

/-- **Lemma (`greedyalglemma`, L1206–1296)**: unified real-variable formulation of the three-case
greedy polynomial reduction. Any complex polynomial $f(x, y, z)$ that is homogeneous of degree $m$
and satisfies $\overline{f(x, y, z)} = f(x, z, y)$ on $\mathbb{R}^3$ reduces via one of the three
rules to $f_{\mathrm{sub}} + y z \tilde{f}$, where $\tilde{f}$ is homogeneous of degree $m - 2$ and
satisfies $\overline{\tilde{f}(x, y, z)} = \tilde{f}(x, z, y)$ on $\mathbb{R}^3$. -/
theorem greedyalglemma (f : MvPolynomial (Fin 3) ℂ) (m : ℕ)
    (h_hom : ∀ t x y z : ℝ,
      MvPolynomial.eval ![(t * x : ℂ), (t * y : ℂ), (t * z : ℂ)] f =
        (t : ℂ) ^ m * MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f)
    (h_sym : ∀ x y z : ℝ,
      star (MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f) =
        MvPolynomial.eval ![(x : ℂ), (z : ℂ), (y : ℂ)] f) :
    ∃ fTilde fSub : MvPolynomial (Fin 3) ℂ,
      f - fSub = MvPolynomial.X 1 * MvPolynomial.X 2 * fTilde ∧
      fSub.IsHomogeneous m ∧
      fTilde.IsHomogeneous (m - 2) ∧
      swapConjPoly fTilde = fTilde ∧
      (∀ t x y z : ℝ,
        MvPolynomial.eval ![(t * x : ℂ), (t * y : ℂ), (t * z : ℂ)] fTilde =
          (t : ℂ) ^ (m - 2) * MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] fTilde) ∧
      (∀ x y z : ℝ,
        star (MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] fTilde) =
          MvPolynomial.eval ![(x : ℂ), (z : ℂ), (y : ℂ)] fTilde) ∧
      ((fSub = 0 ∧ ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f = 0) ∨
        (∃ (γ : ℂ) (lam : Fin m → ℂ), γ ≠ 0 ∧ γ = MvPolynomial.eval ![1, 0, 0] f ∧
          (∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f = γ * ∏ j : Fin m, (x - lam j)) ∧
          fSub = MvPolynomial.C (MvPolynomial.eval ![1, 0, 0] f) *
            ∏ j : Fin m, (MvPolynomial.X 0 - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
              MvPolynomial.C (lam j) * MvPolynomial.X 2)) ∨
        (∃ (k : ℕ) (γ : ℂ) (lam : Fin k → ℂ), k < m ∧ γ ≠ 0 ∧
          (∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f = γ * ∏ j : Fin k, (x - lam j)) ∧
          fSub = (∏ j : Fin k,
            (MvPolynomial.X 0 - MvPolynomial.C (star (lam j)) * MvPolynomial.X 1 -
              MvPolynomial.C (lam j) * MvPolynomial.X 2)) *
            ∏ β ∈ negRootsFinset γ (m - k),
              (-MvPolynomial.C (star β) * MvPolynomial.X 1 -
                MvPolynomial.C β * MvPolynomial.X 2))) := by
  have hf_hom : f.IsHomogeneous m := (isHomogeneous_iff_real_scaling f m).mpr h_hom
  have hf_sym : swapConjPoly f = f := (swapConjPoly_eq_self_iff_real_eval f).mpr h_sym
  let px : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1] f
  have hpx_eval : ∀ x : ℂ, px.eval x = MvPolynomial.eval ![x, 0, 1] f := fun x ↦ by
    rw [eval_eval₂Hom_fin3]
    exact congrArg (fun v ↦ MvPolynomial.eval v f) (by ext i; fin_cases i <;> simp)
  have hpx_deg : px.natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    have hcoeff_sum : px = ∑ d ∈ f.support,
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1]
          (MvPolynomial.monomial d (f.coeff d)) := by
      dsimp only [px]; conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
    have hv0 : (![Polynomial.X, 0, 1] : Fin 3 → Polynomial ℂ) 0 = Polynomial.X := rfl
    have hv1 : (![Polynomial.X, 0, 1] : Fin 3 → Polynomial ℂ) 1 = 0 := rfl
    have hv2 : (![Polynomial.X, 0, 1] : Fin 3 → Polynomial ℂ) 2 = 1 := rfl
    rw [hcoeff_sum, poly_coeff_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_three]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', hv0, hv1, hv2, one_pow, mul_one]
    by_cases h1 : d 1 = 0
    · rw [h1, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro hkd; have hdeg := degree_three_eq hf_hom hd; omega
    · rw [zero_pow h1, mul_zero, mul_zero, Polynomial.coeff_zero]
  by_cases hpx0 : px = 0
  · have hzero : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f = 0 :=
      fun x ↦ by rw [← hpx_eval x, hpx0, Polynomial.eval_zero]
    obtain ⟨fTilde, hmul, hfTilde_hom, hfTilde_sym⟩ := greedy_case1 hf_hom hf_sym hzero
    exact ⟨fTilde, 0, by simpa using hmul, MvPolynomial.isHomogeneous_zero (Fin 3) ℂ m,
      hfTilde_hom, hfTilde_sym,
      (isHomogeneous_iff_real_scaling fTilde (m - 2)).mp hfTilde_hom,
      (swapConjPoly_eq_self_iff_real_eval fTilde).mp hfTilde_sym, Or.inl ⟨rfl, hzero⟩⟩
  · obtain ⟨k, hk_def⟩ : ∃ k, px.natDegree = k := ⟨px.natDegree, rfl⟩
    obtain ⟨γ, hγ_def⟩ : ∃ γ, px.leadingCoeff = γ := ⟨px.leadingCoeff, rfl⟩
    have hγ : γ ≠ 0 := hγ_def ▸ Polynomial.leadingCoeff_ne_zero.mpr hpx0
    let rootsList : List ℂ := px.roots.toList
    have hlen : rootsList.length = k := by
      rw [Multiset.length_toList, ← hk_def]
      exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits px)
    let lam : Fin k → ℂ := fun j ↦ rootsList.get (Fin.cast hlen.symm j)
    have hpx_eval_prod : ∀ x : ℂ, MvPolynomial.eval ![x, 0, 1] f =
        γ * ∏ j : Fin k, (x - lam j) := fun x ↦ by
      rw [← hpx_eval x]; conv_lhs => rw [(IsAlgClosed.splits px).eq_prod_roots, hγ_def]
      rw [Polynomial.eval_mul, Polynomial.eval_C]; congr 1
      have hmap : (rootsList.map fun z ↦ Polynomial.X - Polynomial.C z).map
          (Polynomial.evalRingHom x) = List.ofFn fun j : Fin k ↦ x - lam j := by
        apply List.ext_getElem (by simp [hlen]); intro i _ _; simp [lam]
      rw [← Fin.prod_ofFn, ← hmap, ← map_list_prod,
        show px.roots = (rootsList : Multiset ℂ) from (Multiset.coe_toList px.roots).symm,
        Multiset.map_coe, Multiset.prod_coe]; rfl
    by_cases hkm : k = m
    · subst hkm
      obtain ⟨hγ_eq, _, fTilde, hmul, hfTilde_hom, hfTilde_sym⟩ :=
        greedy_case2 hf_hom hf_sym hγ lam hpx_eval_prod
      exact ⟨fTilde, _, hmul, (hlin_prod_isHomogeneous lam).C_mul _, hfTilde_hom, hfTilde_sym,
        (isHomogeneous_iff_real_scaling fTilde (k - 2)).mp hfTilde_hom,
        (swapConjPoly_eq_self_iff_real_eval fTilde).mp hfTilde_sym,
        Or.inr (Or.inl ⟨γ, lam, hγ, hγ_eq, hpx_eval_prod, rfl⟩)⟩
    · have hk_lt : k < m := lt_of_le_of_ne (hk_def ▸ hpx_deg) hkm
      obtain ⟨fTilde, hmul, hfTilde_hom, hfTilde_sym⟩ :=
        greedy_case3 hk_lt hf_hom hf_sym hγ lam hpx_eval_prod
      have hm : k + (m - k) = m := by omega
      exact ⟨fTilde, _, hmul, Eq.mp (congrArg (MvPolynomial.IsHomogeneous _) hm)
          ((hlin_prod_isHomogeneous lam).mul
            (negRoots_prod_isHomogeneous (Nat.sub_ne_zero_of_lt hk_lt) hγ)),
        hfTilde_hom, hfTilde_sym,
        (isHomogeneous_iff_real_scaling fTilde (m - 2)).mp hfTilde_hom,
        (swapConjPoly_eq_self_iff_real_eval fTilde).mp hfTilde_sym,
        Or.inr (Or.inr ⟨k, γ, lam, hk_lt, hγ, hpx_eval_prod, rfl⟩)⟩

end GreedyAlgorithm

end Papers.arxiv_2410_03744
