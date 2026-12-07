module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v3), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20570.StructuredPseudospectra
public import Papers.arxiv_2410_20570.WaveSystems

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.Normal

/-!
# Orthogonal Mode Reduction for Quasicrystal Wave Systems

Exact orthogonal frame conjugation of the $6 \times 6$ and $9 \times 9$ quasicrystal plane-wave
evolution operators along an arbitrary unit propagation direction $\mathbf{n} \in S^2$, general
$6 \times 6$ spectral stability thresholds and conservative $k_0 \to 0^+$, $k_0 \to +\infty$
limits (Sections 7.1–7.2), and exact $9 \times 9$ spectral/pseudospectral splitting into
$3 \times 3$ longitudinal and transverse modal blocks (Sections 7.3–7.4) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2410_20570.unitVecOrthogonalFrame`: orthogonal frame $Q \in O(3)$ with first
  column $\mathbf{n}$ simultaneously diagonalizing all $a I + b (\mathbf{n} \otimes \mathbf{n})$.
- `Papers.arxiv_2410_20570.waveMatrix6ModeBlock`, `quasicrystalModeBlock`: canonical
  $2 \times 2$ and $3 \times 3$ longitudinal/transverse modal blocks.
- `Papers.arxiv_2410_20570.spectrum_stiffnessNoSelf_toComplex`,
  `spectrum_stiffnessConservative_toComplex`,
  `waveMatrix6_stiffnessNoSelf_isSpectrallyStable_iff`,
  `waveMatrix6_stiffnessConservative_isSpectrallyStable_iff`,
  `tendsto_stiffnessConservative_nhdsGT_zero`, `tendsto_stiffnessConservative_atTop`:
  general $6 \times 6$ stability thresholds and conservative $k_0 \to 0^+$, $k_0 \to +\infty$
  limits.
- `Papers.arxiv_2410_20570.waveMatrix9Complete_orth_conj_blockDiag`,
  `waveMatrix9Complete_spectral_and_pseudospectrum_split`, `charpoly_quasicrystalModeBlock`:
  exact $9 \times 9$ block reduction and modal cubic characteristic polynomial.

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v3`), Sections 7.1–7.4 (lines 882–1201).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open Filter Matrix Polynomial Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### Orthogonal Frame Completion and Modal Blocks -/

/-- Orthogonal matrix $Q \in O(3)$ whose first column is a given unit vector `n : Vec3`. -/
def unitVecOrthogonalFrame {n : Vec3} (hn : ‖n‖ = 1) : Mat3 :=
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ n)ᗮ).reindex (finCongr (finrank_orthogonal_span_unit hn))
  Matrix.of fun i j ↦ match j with
    | 0 => n i
    | 1 => (b 0 : Vec3) i
    | 2 => (b 1 : Vec3) i

theorem unitVecOrthogonalFrame_col_zero {n : Vec3} (hn : ‖n‖ = 1) (i : Fin 3) :
    unitVecOrthogonalFrame hn i 0 = n i := by rfl

private lemma unitVecOrthogonalFrame_col_orthonormal {n : Vec3} (hn : ‖n‖ = 1) :
    let Q := unitVecOrthogonalFrame hn
    Orthonormal ℝ (fun j : Fin 3 ↦ WithLp.toLp 2 (fun i ↦ Q i j)) := by
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ n)ᗮ).reindex (finCongr (finrank_orthogonal_span_unit hn))
  let v : Fin 3 → Vec3 := fun j ↦ match j with
    | 0 => n
    | 1 => (b 0 : Vec3)
    | 2 => (b 1 : Vec3)
  have hv_eq (j : Fin 3) : WithLp.toLp 2 (fun i ↦ unitVecOrthogonalFrame hn i j) = v j := by
    fin_cases j <;> ext i <;> rfl
  have horth_n (k : Fin 2) : ⟪n, (b k : Vec3)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b k).2
  have hnorm_b (k : Fin 2) : ‖(b k : Vec3)‖ = 1 := b.orthonormal.1 k
  have horth_b : ⟪(b 0 : Vec3), (b 1 : Vec3)⟫_ℝ = 0 :=
    b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  simp_rw [hv_eq]
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j <;> simp [v, hn, hnorm_b]
  · fin_cases i <;> fin_cases j <;> simp at hij <;> simp [v, horth_n, horth_b, real_inner_comm]

/-- `unitVecOrthogonalFrame hn` belongs to the orthogonal group `O(3)`. -/
theorem unitVecOrthogonalFrame_mem_orthogonalGroup {n : Vec3} (hn : ‖n‖ = 1) :
    unitVecOrthogonalFrame hn ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  let Q := unitVecOrthogonalFrame hn
  have horth := unitVecOrthogonalFrame_col_orthonormal hn
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j
    have hij : (Qᵀ * Q) i j =
        ⟪WithLp.toLp 2 (fun k ↦ Q k i), WithLp.toLp 2 (fun k ↦ Q k j)⟫_ℝ := by
      rw [Matrix.mul_apply, PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
    rw [hij]
    by_cases heq : i = j
    · subst heq; rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow, Matrix.one_apply_eq]
    · rw [horth.2 heq, Matrix.one_apply_ne heq]
  exact (Matrix.mem_orthogonalGroup_iff _ _).mpr (mul_eq_one_comm.mp hQtQ)

theorem unitVecOrthogonalFrame_transpose_mul {n : Vec3} (hn : ‖n‖ = 1) :
    (unitVecOrthogonalFrame hn)ᵀ * unitVecOrthogonalFrame hn = 1 :=
  mul_eq_one_comm.mp
    ((Matrix.mem_orthogonalGroup_iff _ _).mp (unitVecOrthogonalFrame_mem_orthogonalGroup hn))

/-- Conjugating $a I + b (\mathbf{n} \otimes \mathbf{n})$ by `unitVecOrthogonalFrame hn` yields
the diagonal matrix $\mathrm{diag}(a + b, a, a)$. -/
theorem unitVecOrthogonalFrame_conj_affine_dirProj {n : Vec3} (hn : ‖n‖ = 1) (a b : ℝ) :
    (unitVecOrthogonalFrame hn)ᵀ * (a • (1 : Mat3) + b • dirProj n) *
        unitVecOrthogonalFrame hn =
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then a + b else a := by
  let Q := unitVecOrthogonalFrame hn
  have horth := unitVecOrthogonalFrame_col_orthonormal hn
  have hQtQ : Qᵀ * Q = 1 := unitVecOrthogonalFrame_transpose_mul hn
  have hdir : Qᵀ * dirProj n * Q = Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 1 else 0 := by
    ext i j
    have hdot (k : Fin 3) : ∑ m : Fin 3, n m * Q m k =
        ⟪WithLp.toLp 2 (fun r ↦ Q r 0), WithLp.toLp 2 (fun r ↦ Q r k)⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [RCLike.inner_apply, Q, unitVecOrthogonalFrame_col_zero, mul_comm]
    have hlhs : (Qᵀ * dirProj n * Q) i j =
        (∑ m : Fin 3, n m * Q m i) * (∑ l : Fin 3, n l * Q l j) := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, transpose_apply, dirProj_apply]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have horth_inner (a b : Fin 3) :
        ⟪WithLp.toLp 2 (fun r ↦ Q r a), WithLp.toLp 2 fun r ↦ Q r b⟫_ℝ =
          if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          real_inner_self_eq_norm_sq, horth.1 a, one_pow]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]; exact horth.2 hab
    rw [hlhs, hdot i, hdot j, horth_inner 0 i, horth_inner 0 j]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
      simp [hi, hj, hij, Ne.symm]
  calc Qᵀ * (a • (1 : Mat3) + b • dirProj n) * Q
      = a • (Qᵀ * Q) + b • (Qᵀ * dirProj n * Q) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
    _ = a • (1 : Mat3) + b • Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0 := by
          rw [hQtQ, hdir]
    _ = Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then a + b else a := by
          ext i j; by_cases hij : i = j
          · subst hij; by_cases hi : i = 0 <;> simp [hi]
          · simp [hij]

/-- Single-mode $2 \times 2$ wave block $\begin{pmatrix} 0 & 1 \\ r & 0 \end{pmatrix}$. -/
def waveMatrix6ModeBlock (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1
    | 1, 0 => r
    | _, _ => 0

theorem waveMatrix6ModeBlock_def (r : ℝ) :
    waveMatrix6ModeBlock r = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1
      | 1, 0 => r
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem waveMatrix6ModeBlock_apply (r : ℝ) (i j : Fin 2) :
    waveMatrix6ModeBlock r i j = match i, j with
      | 0, 1 => 1
      | 1, 0 => r
      | _, _ => 0 := by rfl

/-- Single-mode $3 \times 3$ quasicrystal wave-diffusion block
$\begin{pmatrix} 0 & 1 & 0 \\ c_1 & 0 & c_2 / \rho \\ c_2 / \varsigma & 0 & c_3 \end{pmatrix}$.
-/
def quasicrystalModeBlock (c₁ c₂ c₃ rho ς : ℝ) : Mat3 :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1
    | 1, 0 => c₁
    | 1, 2 => c₂ / rho
    | 2, 0 => c₂ / ς
    | 2, 2 => c₃
    | _, _ => 0

theorem quasicrystalModeBlock_def (c₁ c₂ c₃ rho ς : ℝ) :
    quasicrystalModeBlock c₁ c₂ c₃ rho ς = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1
      | 1, 0 => c₁
      | 1, 2 => c₂ / rho
      | 2, 0 => c₂ / ς
      | 2, 2 => c₃
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem quasicrystalModeBlock_apply (c₁ c₂ c₃ rho ς : ℝ) (i j : Fin 3) :
    quasicrystalModeBlock c₁ c₂ c₃ rho ς i j = match i, j with
      | 0, 1 => 1
      | 1, 0 => c₁
      | 1, 2 => c₂ / rho
      | 2, 0 => c₂ / ς
      | 2, 2 => c₃
      | _, _ => 0 := by rfl

/-- Modal index equivalence `Idx9 ≃ Fin 3 ⊕ (Fin 3 ⊕ Fin 3)` separating longitudinal (`0`) and
two transverse (`1`, `2`) 3D wave–phason modes. -/
def idx9BlockEquiv : Idx9 ≃ Fin 3 ⊕ (Fin 3 ⊕ Fin 3) where
  toFun
    | .inl (.inl 0) => .inl 0
    | .inl (.inr 0) => .inl 1
    | .inr 0 => .inl 2
    | .inl (.inl 1) => .inr (.inl 0)
    | .inl (.inr 1) => .inr (.inl 1)
    | .inr 1 => .inr (.inl 2)
    | .inl (.inl 2) => .inr (.inr 0)
    | .inl (.inr 2) => .inr (.inr 1)
    | .inr 2 => .inr (.inr 2)
  invFun
    | .inl 0 => .inl (.inl 0)
    | .inl 1 => .inl (.inr 0)
    | .inl 2 => .inr 0
    | .inr (.inl 0) => .inl (.inl 1)
    | .inr (.inl 1) => .inl (.inr 1)
    | .inr (.inl 2) => .inr 1
    | .inr (.inr 0) => .inl (.inl 2)
    | .inr (.inr 1) => .inl (.inr 2)
    | .inr (.inr 2) => .inr 2
  left_inv x := by rcases x with ((i | i) | i) <;> fin_cases i <;> rfl
  right_inv y := by rcases y with i | (i | i) <;> fin_cases i <;> rfl

/-! ### Sections 7.1–7.2: $6 \times 6$ Spectral Dichotomy, Thresholds, and Asymptotic Limits -/

private lemma spectrum_smul_add_affine_dirProj {n : Vec3} (hn : ‖n‖ = 1) (c a b : ℝ) :
    spectrum ℂ (c • (a • (1 : Mat3) + b • dirProj n)).toComplex =
      {((c * a : ℝ) : ℂ), ((c * (a + b) : ℝ) : ℂ)} := by
  have heq : c • (a • (1 : Mat3) + b • dirProj n) = (c * a) • (1 : Mat3) + (c * b) • dirProj n := by
    ext i j; simp; ring
  rw [heq, spectrum_affine_dirProj_toComplex hn, show c * a + c * b = c * (a + b) by ring]

/-- Closed-form spectrum of `stiffnessNoSelf` along any unit direction `‖n‖ = 1`. -/
theorem spectrum_stiffnessNoSelf_toComplex (lam mu zeta gamma chi alpha rho k : ℝ) {n : Vec3}
    (hn : ‖n‖ = 1) :
    spectrum ℂ (stiffnessNoSelf lam mu zeta gamma chi alpha rho k n).toComplex =
      {((-(k ^ 2 / rho) * (mu - chi ^ 2 / zeta) : ℝ) : ℂ),
        ((-(k ^ 2 / rho) * (lam + 2 * mu - (alpha + chi) ^ 2 / (zeta + gamma)) : ℝ) : ℂ)} := by
  rw [stiffnessNoSelf_def, spectrum_smul_add_affine_dirProj hn]
  congr 2; ring_nf

/-- Closed-form spectrum of `stiffnessConservative` along any unit direction `‖n‖ = 1`. -/
theorem spectrum_stiffnessConservative_toComplex (lam mu zeta gamma chi alpha k0 rho k : ℝ)
    {n : Vec3} (hn : ‖n‖ = 1) :
    spectrum ℂ (stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n).toComplex =
      {((-(k ^ 2 / rho) * (mu - chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2)) : ℝ) : ℂ),
        ((-(k ^ 2 / rho) *
          (lam + 2 * mu -
            k ^ 2 * (alpha + chi) ^ 2 / (k0 + k ^ 2 * (zeta + gamma))) : ℝ) : ℂ)} := by
  rw [stiffnessConservative_def, spectrum_smul_add_affine_dirProj hn]
  congr 2; ring_nf

private lemma waveMatrix6_affine_dirProj_stable_iff {c a b : ℝ} (hc : c < 0) {n : Vec3}
    (hn : ‖n‖ = 1) :
    IsSpectrallyStable (waveMatrix6 (c • (a • (1 : Mat3) + b • dirProj n))) ↔
      0 ≤ a ∧ 0 ≤ a + b := by
  have hsymm : (c • (a • (1 : Mat3) + b • dirProj n)).IsSymm :=
    ((Matrix.isSymm_one.smul a).add ((isSymm_dirProj n).smul b)).smul c
  rw [isSpectrallyStable_iff]
  have hspec := spectrum_smul_add_affine_dirProj hn c a b
  rw [← not_iff_not, not_and_or, not_le, not_le]
  constructor
  · intro h
    obtain ⟨z, hz, hz_gt⟩ : ∃ z ∈ spectrum ℂ (waveMatrix6 _).toComplex, 0 < z.re := by
      by_contra hnot; push Not at hnot; exact h hnot
    have hpos : 0 < (waveMatrix6 _).spectralAbscissa :=
      hz_gt.trans_le (Matrix.re_le_spectralAbscissa hz)
    obtain ⟨μ, hμ, hμ_pos⟩ := (waveMatrix6_spectrallyUnstable_iff hsymm).1.mp hpos
    rw [hspec, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl <;> simp only [Complex.ofReal_re] at hμ_pos
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  · intro hor hall
    have habs_le : (waveMatrix6 (c • (a • (1 : Mat3) + b • dirProj n))).spectralAbscissa ≤ 0 :=
      (Matrix.spectralAbscissa_le_iff_forall_re_le _ 0).mpr hall
    have hnot_ex : ¬ ∃ μ ∈ spectrum ℂ (c • (a • (1 : Mat3) + b • dirProj n)).toComplex, 0 < μ.re :=
      fun h ↦ habs_le.not_gt ((waveMatrix6_spectrallyUnstable_iff hsymm).1.mpr h)
    apply hnot_ex
    rcases hor with ha | hab
    · exact ⟨_, hspec ▸ Set.mem_insert _ _, by simp [mul_pos_of_neg_of_neg hc ha]⟩
    · exact ⟨_, hspec ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _),
        by simp [mul_pos_of_neg_of_neg hc hab]⟩

/-- Exact spectral stability criterion for `waveMatrix6 (stiffnessNoSelf ...)` (Section 7.1):
stable iff $\chi^2 \le \mu\zeta$ and $(\alpha+\chi)^2 \le (\lambda+2\mu)(\zeta+\gamma)$. -/
theorem waveMatrix6_stiffnessNoSelf_isSpectrallyStable_iff
    {lam mu zeta gamma chi alpha rho k : ℝ} (hrho : 0 < rho) (hk : k ≠ 0)
    (hzeta : 0 < zeta) (hzg : 0 < zeta + gamma) {n : Vec3} (hn : ‖n‖ = 1) :
    IsSpectrallyStable (waveMatrix6 (stiffnessNoSelf lam mu zeta gamma chi alpha rho k n)) ↔
      chi ^ 2 ≤ mu * zeta ∧ (alpha + chi) ^ 2 ≤ (lam + 2 * mu) * (zeta + gamma) := by
  have hc : -(k ^ 2 / rho) < 0 := neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hk) hrho)
  rw [stiffnessNoSelf_def, waveMatrix6_affine_dirProj_stable_iff hc hn]
  have h1 : 0 ≤ mu - chi ^ 2 / zeta ↔ chi ^ 2 ≤ mu * zeta := by
    rw [sub_nonneg, div_le_iff₀ hzeta]
  have h2 : 0 ≤ (mu - chi ^ 2 / zeta) + (lam + mu - (alpha + chi) ^ 2 / (zeta + gamma) +
      chi ^ 2 / zeta) ↔ (alpha + chi) ^ 2 ≤ (lam + 2 * mu) * (zeta + gamma) := by
    rw [show (mu - chi ^ 2 / zeta) + (lam + mu - (alpha + chi) ^ 2 / (zeta + gamma) +
        chi ^ 2 / zeta) = (lam + 2 * mu) - (alpha + chi) ^ 2 / (zeta + gamma) by ring,
      sub_nonneg, div_le_iff₀ hzg]
  exact and_congr h1 h2

/-- Exact spectral instability criterion for `waveMatrix6 (stiffnessNoSelf ...)` (Section 7.1). -/
theorem waveMatrix6_stiffnessNoSelf_isSpectrallyUnstable_iff
    {lam mu zeta gamma chi alpha rho k : ℝ} (hrho : 0 < rho) (hk : k ≠ 0)
    (hzeta : 0 < zeta) (hzg : 0 < zeta + gamma) {n : Vec3} (hn : ‖n‖ = 1) :
    IsSpectrallyUnstable (waveMatrix6 (stiffnessNoSelf lam mu zeta gamma chi alpha rho k n)) ↔
      mu * zeta < chi ^ 2 ∨ (lam + 2 * mu) * (zeta + gamma) < (alpha + chi) ^ 2 := by
  rw [← not_isSpectrallyStable_iff,
    waveMatrix6_stiffnessNoSelf_isSpectrallyStable_iff hrho hk hzeta hzg hn]
  simp only [not_and_or, not_le]

/-- Exact spectral stability criterion for `waveMatrix6 (stiffnessConservative ...)` (Section
7.2): stable iff $\chi^2 \le \mu (\zeta + k_0/k^2)$ and $(\alpha+\chi)^2 \le (\lambda+2\mu)
(\zeta+\gamma+k_0/k^2)$. -/
theorem waveMatrix6_stiffnessConservative_isSpectrallyStable_iff
    {lam mu zeta gamma chi alpha k0 rho k : ℝ} (hrho : 0 < rho) (hk : k ≠ 0)
    (hz1 : 0 < k0 + zeta * k ^ 2) (hz2 : 0 < k0 + k ^ 2 * (zeta + gamma)) {n : Vec3}
    (hn : ‖n‖ = 1) :
    IsSpectrallyStable
        (waveMatrix6 (stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n)) ↔
      chi ^ 2 ≤ mu * (zeta + k0 / k ^ 2) ∧
        (alpha + chi) ^ 2 ≤ (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) := by
  have hc : -(k ^ 2 / rho) < 0 := neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hk) hrho)
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  rw [stiffnessConservative_def, waveMatrix6_affine_dirProj_stable_iff hc hn]
  have h1 : 0 ≤ mu - chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2) ↔
      chi ^ 2 ≤ mu * (zeta + k0 / k ^ 2) := by
    rw [sub_nonneg, div_le_iff₀ hz1,
      show mu * (zeta + k0 / k ^ 2) = mu * (k0 + zeta * k ^ 2) / k ^ 2 by field_simp [hk]; ring,
      le_div_iff₀ hk2]
  have h2 : 0 ≤ (mu - chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2)) +
      (lam + mu - k ^ 2 * ((alpha + chi) ^ 2 / (k0 + k ^ 2 * (zeta + gamma)) -
        chi ^ 2 / (k0 + zeta * k ^ 2))) ↔
      (alpha + chi) ^ 2 ≤ (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) := by
    rw [show (mu - chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2)) +
        (lam + mu - k ^ 2 * ((alpha + chi) ^ 2 / (k0 + k ^ 2 * (zeta + gamma)) -
          chi ^ 2 / (k0 + zeta * k ^ 2))) =
        (lam + 2 * mu) - (alpha + chi) ^ 2 * k ^ 2 / (k0 + k ^ 2 * (zeta + gamma)) by ring,
      sub_nonneg, div_le_iff₀ hz2,
      show (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) =
        (lam + 2 * mu) * (k0 + k ^ 2 * (zeta + gamma)) / k ^ 2 by field_simp [hk]; ring,
      le_div_iff₀ hk2]
  exact and_congr h1 h2

/-- Conservative self-action ($k_0 > 0$) strictly expands the stable $(\chi, \alpha)$ region
relative to $\mathbf{z} = 0$ (Section 7.2). -/
theorem conservativeSelfAction_strictly_widens_stability_range
    {lam mu zeta gamma chi alpha k0 rho k : ℝ} (hrho : 0 < rho) (hk : k ≠ 0) (hmu : 0 < mu)
    (hlm : 0 < lam + 2 * mu) (hzeta : 0 < zeta) (hzg : 0 < zeta + gamma) (hk0 : 0 < k0)
    {n : Vec3} (hn : ‖n‖ = 1) (hgap : mu * zeta < chi ^ 2)
    (hcons1 : chi ^ 2 ≤ mu * (zeta + k0 / k ^ 2))
    (hcons2 : (alpha + chi) ^ 2 ≤ (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2)) :
    mu * zeta < mu * (zeta + k0 / k ^ 2) ∧
      (lam + 2 * mu) * (zeta + gamma) < (lam + 2 * mu) * (zeta + gamma + k0 / k ^ 2) ∧
      IsSpectrallyUnstable (waveMatrix6 (stiffnessNoSelf lam mu zeta gamma chi alpha rho k n)) ∧
      IsSpectrallyStable
        (waveMatrix6 (stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n)) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hk0k : 0 < k0 / k ^ 2 := div_pos hk0 hk2
  have hz1 : 0 < k0 + zeta * k ^ 2 := by positivity
  have hz2 : 0 < k0 + k ^ 2 * (zeta + gamma) := by positivity
  exact ⟨mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hk0k) hmu,
    mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hk0k) hlm,
    (waveMatrix6_stiffnessNoSelf_isSpectrallyUnstable_iff hrho hk hzeta hzg hn).mpr (Or.inl hgap),
    (waveMatrix6_stiffnessConservative_isSpectrallyStable_iff hrho hk hz1 hz2 hn).mpr
      ⟨hcons1, hcons2⟩⟩

/-- Small-$k_0$ limit of `stiffnessConservative` as $k_0 \to 0^+$ equals `stiffnessNoSelf`
(Section 7.2, line 950). -/
theorem tendsto_stiffnessConservative_nhdsGT_zero (lam mu zeta gamma chi alpha rho : ℝ)
    {k : ℝ} (hk : k ≠ 0) (hzeta : zeta ≠ 0) (hzg : zeta + gamma ≠ 0) (n : Vec3) :
    Tendsto (fun k0 ↦ stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n)
      (𝓝[>] 0) (𝓝 (stiffnessNoSelf lam mu zeta gamma chi alpha rho k n)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hc : ContinuousAt
      (fun k0 ↦ stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n i j) 0 := by
    simp only [stiffnessConservative_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      dirProj_apply, smul_eq_mul]
    have h1 : zeta * k ^ 2 ≠ 0 := mul_ne_zero hzeta (pow_ne_zero 2 hk)
    have h2 : k ^ 2 * (zeta + gamma) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hk) hzg
    fun_prop (disch := simp [h1, h2])
  rw [← stiffnessConservative_zero_eq_noSelf lam mu zeta gamma chi alpha rho hk n]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Large-$k_0$ simple-body limit of `stiffnessConservative` as $k_0 \to +\infty$ equals
`waveK1` (Section 7.2, line 950). -/
theorem tendsto_stiffnessConservative_atTop (lam mu zeta gamma chi alpha rho k : ℝ) (n : Vec3) :
    Tendsto (fun k0 ↦ stiffnessConservative lam mu zeta gamma chi alpha k0 rho k n)
      atTop (𝓝 (waveK1 lam mu rho k n)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [stiffnessConservative_def, waveK1_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, dirProj_apply, smul_eq_mul]
  have hinv1 : Tendsto (fun k0 : ℝ ↦ k0 + zeta * k ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hinv2 : Tendsto (fun k0 : ℝ ↦ k0 + k ^ 2 * (zeta + gamma)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have ht1 : Tendsto (fun k0 : ℝ ↦ chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinv1
  have ht2 : Tendsto (fun k0 : ℝ ↦ (alpha + chi) ^ 2 / (k0 + k ^ 2 * (zeta + gamma))) atTop
      (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinv2
  have ht3 : Tendsto (fun k0 : ℝ ↦ chi ^ 2 / (k0 + zeta * k ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinv1
  have hlim : Tendsto
      (fun k0 : ℝ ↦ -(k ^ 2 / rho) * ((mu - chi ^ 2 * k ^ 2 / (k0 + zeta * k ^ 2)) *
          (if i = j then (1 : ℝ) else 0) +
        (lam + mu - k ^ 2 * ((alpha + chi) ^ 2 / (k0 + k ^ 2 * (zeta + gamma)) -
          chi ^ 2 / (k0 + zeta * k ^ 2))) * (n i * n j)))
      atTop
      (𝓝 (-(k ^ 2 / rho) * ((mu - 0) * (if i = j then (1 : ℝ) else 0) +
        (lam + mu - k ^ 2 * (0 - 0)) * (n i * n j)))) :=
    tendsto_const_nhds.mul
      (((tendsto_const_nhds.sub ht1).mul tendsto_const_nhds).add
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (ht2.sub ht3))).mul tendsto_const_nhds))
  rw [show -(k ^ 2 / rho) * ((mu - 0) * (if i = j then (1 : ℝ) else 0) +
      (lam + mu - k ^ 2 * (0 - 0)) * (n i * n j)) =
      -k ^ 2 * ((mu / rho) * (if i = j then (1 : ℝ) else 0) +
        ((lam + mu) / rho) * (n i * n j)) by ring] at hlim
  exact hlim.congr fun k0 ↦ by ring

/-- When both stiffness eigenvalues of `stiffnessNoSelf` are negative, every eigenvalue of
`waveMatrix6 (stiffnessNoSelf ...)` is purely imaginary (undamped oscillations, Section 7.1). -/
theorem waveMatrix6_noSelf_pure_imag_spectrum {lam mu zeta gamma chi alpha rho k : ℝ}
    {n : Vec3} (hn : ‖n‖ = 1) (ht : 0 < (k ^ 2 / rho) * (mu - chi ^ 2 / zeta))
    (hl : 0 < (k ^ 2 / rho) * (lam + 2 * mu - (alpha + chi) ^ 2 / (zeta + gamma))) :
    ∀ z ∈ spectrum ℂ (waveMatrix6 (stiffnessNoSelf lam mu zeta gamma chi alpha rho k n)).toComplex,
      z.re = 0 := by
  intro z hz
  rw [spectrum_waveMatrix6_toComplex] at hz
  change z ^ 2 ∈ spectrum ℂ (stiffnessNoSelf lam mu zeta gamma chi alpha rho k n).toComplex at hz
  rw [spectrum_stiffnessNoSelf_toComplex lam mu zeta gamma chi alpha rho k hn,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  have hsq_neg : ∃ r : ℝ, 0 < r ∧ z ^ 2 = (-(r : ℂ)) := by
    rcases hz with h | h
    · refine ⟨(k ^ 2 / rho) * (mu - chi ^ 2 / zeta), ht, ?_⟩; rw [h]; push_cast; ring
    · refine ⟨(k ^ 2 / rho) * (lam + 2 * mu - (alpha + chi) ^ 2 / (zeta + gamma)), hl, ?_⟩
      rw [h]; push_cast; ring
  obtain ⟨r, hr, hzr⟩ := hsq_neg
  have him : (z ^ 2).im = 0 := by rw [hzr]; simp
  have hre : (z ^ 2).re = -r := by rw [hzr]; simp
  rw [sq, Complex.mul_im] at him; rw [sq, Complex.mul_re] at hre
  rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with h | h
  · exact h
  · exfalso; rw [h] at hre; nlinarith [sq_nonneg z.re]

/-! ### Exact $9 \times 9$ Orthogonal Block Diagonalization and Spectral/Pseudospectral Split -/

/-- The $9 \times 9$ block-diagonal orthogonal matrix `diag(Q, Q, Q)` on `Idx9`. -/
def unitVecOrthogonalFrame9 {n : Vec3} (hn : ‖n‖ = 1) : Mat9 :=
  blockMatrix3x3 (unitVecOrthogonalFrame hn) 0 0 0 (unitVecOrthogonalFrame hn) 0 0 0
    (unitVecOrthogonalFrame hn)

private lemma blockDiag3_transpose_mul_blockMatrix3x3_mul_blockDiag3
    (Q B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ : Mat3) :
    (blockMatrix3x3 Q 0 0 0 Q 0 0 0 Q)ᵀ *
        blockMatrix3x3 B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ *
        blockMatrix3x3 Q 0 0 0 Q 0 0 0 Q =
      blockMatrix3x3 (Qᵀ * B₁₁ * Q) (Qᵀ * B₁₂ * Q) (Qᵀ * B₁₃ * Q)
        (Qᵀ * B₂₁ * Q) (Qᵀ * B₂₂ * Q) (Qᵀ * B₂₃ * Q)
        (Qᵀ * B₃₁ * Q) (Qᵀ * B₃₂ * Q) (Qᵀ * B₃₃ * Q) := by
  rw [blockMatrix3x3_def, blockMatrix3x3_def, blockMatrix3x3_def]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp only [fromRows_zero, fromCols_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl, fromRows_apply_inr,
      fromCols_apply_inl, fromCols_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type,
      transpose_apply, Matrix.zero_apply, mul_zero, zero_mul, add_zero, zero_add,
      Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum, mul_assoc] <;>
    exact Finset.sum_comm

theorem unitVecOrthogonalFrame9_mem_orthogonalGroup {n : Vec3} (hn : ‖n‖ = 1) :
    unitVecOrthogonalFrame9 hn ∈ Matrix.orthogonalGroup Idx9 ℝ := by
  have hQ : (unitVecOrthogonalFrame hn)ᵀ * unitVecOrthogonalFrame hn = 1 :=
    unitVecOrthogonalFrame_transpose_mul hn
  have hQtQ : (unitVecOrthogonalFrame9 hn)ᵀ * unitVecOrthogonalFrame9 hn = 1 := by
    have h1 := blockDiag3_transpose_mul_blockMatrix3x3_mul_blockDiag3
      (unitVecOrthogonalFrame hn) 1 0 0 0 1 0 0 0 1
    have hid : blockMatrix3x3 (1 : Mat3) 0 0 0 1 0 0 0 1 = 1 := by
      rw [blockMatrix3x3_def]
      ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.one_apply]
    rw [hid, Matrix.mul_one] at h1
    rw [unitVecOrthogonalFrame9, h1]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, hQ]
    exact hid
  exact (Matrix.mem_orthogonalGroup_iff _ _).mpr (mul_eq_one_comm.mp hQtQ)

theorem unitVecOrthogonalFrame9_toComplex_mem_unitaryGroup {n : Vec3} (hn : ‖n‖ = 1) :
    (unitVecOrthogonalFrame9 hn).toComplex ∈ unitaryGroup Idx9 ℂ := by
  have hQ : (unitVecOrthogonalFrame9 hn)ᵀ * unitVecOrthogonalFrame9 hn = 1 :=
    mul_eq_one_comm.mp
      ((Matrix.mem_orthogonalGroup_iff _ _).mp
        (unitVecOrthogonalFrame9_mem_orthogonalGroup hn))
  have hstar : star (unitVecOrthogonalFrame9 hn).toComplex =
      (unitVecOrthogonalFrame9 hn)ᵀ.toComplex := by
    ext i j; simp [toComplex_apply]
  have hprod : star (unitVecOrthogonalFrame9 hn).toComplex *
      (unitVecOrthogonalFrame9 hn).toComplex = 1 := by
    rw [hstar, ← Matrix.toComplex_mul, hQ, Matrix.toComplex_one]
  exact Matrix.mem_unitaryGroup_iff.mpr (mul_eq_one_comm.mp hprod)

/-- Exact $9 \times 9$ orthogonal block diagonalization of `quasicrystalBlockMatrix` for arbitrary
affine-projector blocks $K_m = a_m I + b_m (\mathbf{n}\otimes\mathbf{n})$. -/
theorem quasicrystalBlockMatrix_orth_conj_blockDiag {n : Vec3} (hn : ‖n‖ = 1)
    (rho ς a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    let Q₉ := unitVecOrthogonalFrame9 hn
    let K₁ := a₁ • (1 : Mat3) + b₁ • dirProj n
    let K₂ := a₂ • (1 : Mat3) + b₂ • dirProj n
    let K₃ := a₃ • (1 : Mat3) + b₃ • dirProj n
    let M_L := quasicrystalModeBlock (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) rho ς
    let M_T := quasicrystalModeBlock a₁ a₂ a₃ rho ς
    Matrix.reindex idx9BlockEquiv idx9BlockEquiv
        (Q₉ᵀ * quasicrystalBlockMatrix rho ς K₁ K₂ K₃ * Q₉) =
      Matrix.fromBlocks M_L 0 0 (Matrix.fromBlocks M_T 0 0 M_T) := by
  dsimp only
  have hQ : (unitVecOrthogonalFrame hn)ᵀ * unitVecOrthogonalFrame hn = 1 :=
    unitVecOrthogonalFrame_transpose_mul hn
  have hD₁ := unitVecOrthogonalFrame_conj_affine_dirProj hn a₁ b₁
  have hD₂ := unitVecOrthogonalFrame_conj_affine_dirProj hn a₂ b₂
  have hD₃ := unitVecOrthogonalFrame_conj_affine_dirProj hn a₃ b₃
  have hconj : (unitVecOrthogonalFrame9 hn)ᵀ *
      quasicrystalBlockMatrix rho ς (a₁ • 1 + b₁ • dirProj n)
        (a₂ • 1 + b₂ • dirProj n) (a₃ • 1 + b₃ • dirProj n) *
      unitVecOrthogonalFrame9 hn =
      quasicrystalBlockMatrix rho ς
        (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then a₁ + b₁ else a₁)
        (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then a₂ + b₂ else a₂)
        (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then a₃ + b₃ else a₃) := by
    rw [unitVecOrthogonalFrame9, quasicrystalBlockMatrix_def, quasicrystalBlockMatrix_def,
      blockDiag3_transpose_mul_blockMatrix3x3_mul_blockDiag3]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, hQ,
      Matrix.mul_smul, Matrix.smul_mul, hD₁, hD₂, hD₃]
  rw [hconj]
  ext (i | (i | i)) (j | (j | j)) <;>
    fin_cases i <;> fin_cases j <;>
    simp [idx9BlockEquiv, quasicrystalBlockMatrix_def, blockMatrix3x3_def,
      quasicrystalModeBlock_def, Matrix.fromBlocks] <;> ring

/-- Exact $9 \times 9$ orthogonal block diagonalization of `waveMatrix9Complete` for ANY unit
direction `‖n‖ = 1` and ANY parameters. -/
theorem waveMatrix9Complete_orth_conj_blockDiag
    (lam mu zeta gamma chi alpha k0 rho ς k : ℝ) {n : Vec3} (hn : ‖n‖ = 1) :
    let Q₉ := unitVecOrthogonalFrame9 hn
    let M_L := quasicrystalModeBlock
      (-(k ^ 2) * ((lam + 2 * mu) / rho)) (-(k ^ 2) * (chi + alpha))
      (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) rho ς
    let M_T := quasicrystalModeBlock
      (-(k ^ 2) * (mu / rho)) (-(k ^ 2) * chi) (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) rho ς
    Matrix.reindex idx9BlockEquiv idx9BlockEquiv
        (Q₉ᵀ * waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n * Q₉) =
      Matrix.fromBlocks M_L 0 0 (Matrix.fromBlocks M_T 0 0 M_T) := by
  dsimp only
  have heq : waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n =
      quasicrystalBlockMatrix rho ς
        ((-(k ^ 2) * (mu / rho)) • (1 : Mat3) + (-(k ^ 2) * ((lam + mu) / rho)) • dirProj n)
        ((-(k ^ 2) * chi) • (1 : Mat3) + (-(k ^ 2) * alpha) • dirProj n)
        ((-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) • (1 : Mat3) +
          (-(k ^ 2) * (gamma / ς)) • dirProj n) := by
    rw [waveMatrix9Complete_def, waveK1_def, waveK2_def, waveK3Complete_def]
    congr 1 <;> ext i j <;> simp <;> ring
  rw [heq, quasicrystalBlockMatrix_orth_conj_blockDiag hn rho ς
    (-(k ^ 2) * (mu / rho)) (-(k ^ 2) * ((lam + mu) / rho))
    (-(k ^ 2) * chi) (-(k ^ 2) * alpha)
    (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) (-(k ^ 2) * (gamma / ς))]
  congr 1; congr 1 <;> ring

private lemma toComplex_reindex {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (Matrix.reindex e e M).toComplex = Matrix.reindex e e M.toComplex := by
  ext i j; simp [Matrix.toComplex_apply]

private lemma pseudospectrum_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) (ε : ℝ) :
    (Matrix.reindex e e M).pseudospectrum ε = M.pseudospectrum ε := by
  ext z
  simp only [Matrix.mem_pseudospectrum_iff_exists_norm_one]
  refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx1, hxlt⟩ ↦ ?_, fun ⟨y, hy1, hylt⟩ ↦ ?_⟩
  · let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
    have hnorm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.sum_comp (fun k ↦ ‖x.ofLp k‖ ^ 2)
    have hpt (i : ι) : ((z • (1 : Matrix ι ι ℂ) - M).toEuclideanLin y).ofLp i =
        ((z • (1 : Matrix κ κ ℂ) - Matrix.reindex e e M).toEuclideanLin x).ofLp (e i) := by
      change ((z • (1 : Matrix ι ι ℂ) - M) *ᵥ y.ofLp) i =
        ((z • (1 : Matrix κ κ ℂ) - Matrix.reindex e e M) *ᵥ x.ofLp) (e i)
      simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, y]
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [e.injective.eq_iff]
    have hact : ‖(z • 1 - M).toEuclideanLin y‖ =
        ‖(z • 1 - Matrix.reindex e e M).toEuclideanLin x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← e.sum_comp fun k ↦ ‖((z • 1 - Matrix.reindex e e M).toEuclideanLin x).ofLp k‖ ^ 2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpt i]
    exact ⟨y, hnorm.trans hx1, hact.trans_lt hxlt⟩
  · let x : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun k ↦ y.ofLp (e.symm k))
    have hnorm : ‖x‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.symm.sum_comp (fun i ↦ ‖y.ofLp i‖ ^ 2)
    have hpt (k : κ) :
        ((z • (1 : Matrix κ κ ℂ) - Matrix.reindex e e M).toEuclideanLin x).ofLp k =
          ((z • (1 : Matrix ι ι ℂ) - M).toEuclideanLin y).ofLp (e.symm k) := by
      change ((z • (1 : Matrix κ κ ℂ) - Matrix.reindex e e M) *ᵥ x.ofLp) k =
        ((z • (1 : Matrix ι ι ℂ) - M) *ᵥ y.ofLp) (e.symm k)
      simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, x]
      rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [e.symm.injective.eq_iff]
    have hact : ‖(z • 1 - Matrix.reindex e e M).toEuclideanLin x‖ =
        ‖(z • 1 - M).toEuclideanLin y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← e.symm.sum_comp fun i ↦ ‖((z • 1 - M).toEuclideanLin y).ofLp i‖ ^ 2]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hpt k]
    exact ⟨x, hnorm.trans hy1, hact.trans_lt hylt⟩

/-- Characteristic polynomial, spectrum, spectral abscissa, Hurwitz stability, and pseudospectrum
of `waveMatrix9Complete` split cleanly into the longitudinal block $M_L$ and two identical
transverse blocks $M_T$ for any unit propagation direction `‖n‖ = 1`. -/
theorem waveMatrix9Complete_spectral_and_pseudospectrum_split
    (lam mu zeta gamma chi alpha k0 rho ς k : ℝ) {n : Vec3} (hn : ‖n‖ = 1) (ε : ℝ) :
    let A := waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n
    let M_L := quasicrystalModeBlock
      (-(k ^ 2) * ((lam + 2 * mu) / rho)) (-(k ^ 2) * (chi + alpha))
      (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) rho ς
    let M_T := quasicrystalModeBlock
      (-(k ^ 2) * (mu / rho)) (-(k ^ 2) * chi) (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) rho ς
    A.charpoly = M_L.charpoly * M_T.charpoly ^ 2 ∧
      spectrum ℂ A.toComplex = spectrum ℂ M_L.toComplex ∪ spectrum ℂ M_T.toComplex ∧
      A.spectralAbscissa = max M_L.spectralAbscissa M_T.spectralAbscissa ∧
      (A.IsHurwitzStable ↔ M_L.IsHurwitzStable ∧ M_T.IsHurwitzStable) ∧
      A.toComplex.pseudospectrum ε =
        M_L.toComplex.pseudospectrum ε ∪ M_T.toComplex.pseudospectrum ε := by
  dsimp only
  set A := waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n
  set M_L := quasicrystalModeBlock
    (-(k ^ 2) * ((lam + 2 * mu) / rho)) (-(k ^ 2) * (chi + alpha))
    (-(k ^ 2) * ((zeta + gamma + k0 / k ^ 2) / ς)) rho ς
  set M_T := quasicrystalModeBlock
    (-(k ^ 2) * (mu / rho)) (-(k ^ 2) * chi) (-(k ^ 2) * ((zeta + k0 / k ^ 2) / ς)) rho ς
  set Q₉ := unitVecOrthogonalFrame9 hn
  have hQ₉_r : Q₉ * Q₉ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (unitVecOrthogonalFrame9_mem_orthogonalGroup hn)
  have hconj := waveMatrix9Complete_orth_conj_blockDiag lam mu zeta gamma chi alpha k0 rho ς k hn
  have hchar : A.charpoly = M_L.charpoly * M_T.charpoly ^ 2 := by
    have h1 : (Q₉ᵀ * A * Q₉).charpoly = A.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₉_r, Matrix.one_mul]
    rw [← h1, ← Matrix.charpoly_reindex idx9BlockEquiv, hconj, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_fromBlocks_zero₁₂, sq]
    congr 1
    · congr 2 <;> ring
    · rw [show quasicrystalModeBlock (-(k * k) * (mu / rho)) (-(k * k) * chi)
          (-(k * k) * ((zeta + k0 / (k * k)) / ς)) rho ς = M_T by
        dsimp [M_T]; congr 1 <;> ring]
      ring
  have hspec : spectrum ℂ A.toComplex = spectrum ℂ M_L.toComplex ∪ spectrum ℂ M_T.toComplex := by
    ext z
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero, hchar, map_mul, map_pow, mul_eq_zero,
      pow_eq_zero_iff (by decide : 2 ≠ 0), Set.mem_union,
      Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
      Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
  have habs : A.spectralAbscissa = max M_L.spectralAbscissa M_T.spectralAbscissa := by
    obtain ⟨zA, hzA, hreA⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa A
    obtain ⟨zL, hzL, hreL⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa M_L
    obtain ⟨zT, hzT, hreT⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa M_T
    refine le_antisymm ?_ (max_le ?_ ?_)
    · rw [← hreA]; rw [hspec] at hzA
      exact hzA.elim (fun h ↦ (Matrix.re_le_spectralAbscissa h).trans (le_max_left _ _))
        (fun h ↦ (Matrix.re_le_spectralAbscissa h).trans (le_max_right _ _))
    · rw [← hreL]; exact Matrix.re_le_spectralAbscissa (hspec ▸ Set.mem_union_left _ hzL)
    · rw [← hreT]; exact Matrix.re_le_spectralAbscissa (hspec ▸ Set.mem_union_right _ hzT)
  have hhurw : A.IsHurwitzStable ↔ M_L.IsHurwitzStable ∧ M_T.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
      Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero,
      Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero, habs, max_lt_iff]
  have hpseudo : A.toComplex.pseudospectrum ε =
      M_L.toComplex.pseudospectrum ε ∪ M_T.toComplex.pseudospectrum ε := by
    let uQ : unitaryGroup Idx9 ℂ :=
      ⟨Q₉.toComplex, unitVecOrthogonalFrame9_toComplex_mem_unitaryGroup hn⟩
    have hconjC : (Matrix.reindex idx9BlockEquiv idx9BlockEquiv
        ((star (uQ : Matrix Idx9 Idx9 ℂ)) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ))) =
        Matrix.fromBlocks M_L.toComplex 0 0
          (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex) := by
      have hstar : star (uQ : Matrix Idx9 Idx9 ℂ) = Q₉ᵀ.toComplex := by
        ext i j; simp [uQ, toComplex_apply]
      rw [hstar, ← Matrix.toComplex_mul, ← Matrix.toComplex_mul, ← toComplex_reindex, hconj]
      ext (i | (i | i)) (j | (j | j)) <;>
        simp [Matrix.fromBlocks, toComplex_apply, M_L, M_T, quasicrystalModeBlock_apply]
    have h1 := Matrix.pseudospectrum_conj_unitary (star uQ) A.toComplex ε
    have hconj_eq : ((star uQ : unitaryGroup Idx9 ℂ) : Matrix Idx9 Idx9 ℂ) * A.toComplex *
        ((star uQ : unitaryGroup Idx9 ℂ) : Matrix Idx9 Idx9 ℂ)ᴴ =
        (star (uQ : Matrix Idx9 Idx9 ℂ)) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ) := by
      simp [Matrix.star_eq_conjTranspose]
    rw [hconj_eq] at h1
    rw [← h1, ← pseudospectrum_reindex idx9BlockEquiv _ ε, hconjC,
      Matrix.pseudospectrum_fromBlocks_zero, Matrix.pseudospectrum_fromBlocks_zero,
      Set.union_self]
  exact ⟨hchar, hspec, habs, hhurw, hpseudo⟩

/-- Exact cubic characteristic polynomial of `quasicrystalModeBlock c₁ c₂ c₃ rho ς`:
$\chi_M(X) = X^3 - c_3 X^2 - c_1 X + (c_1 c_3 - c_2^2 / (\rho \varsigma))$. -/
theorem charpoly_quasicrystalModeBlock (c₁ c₂ c₃ rho ς : ℝ) :
    (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly =
      X ^ 3 - C c₃ * X ^ 2 - C c₁ * X + C (c₁ * c₃ - c₂ ^ 2 / (rho * ς)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, quasicrystalModeBlock_apply, diagonal_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, map_zero, zero_sub,
    div_eq_mul_inv, mul_inv, map_sub, map_mul, map_pow, map_one]
  ring

end Papers.arxiv_2410_20570

end
