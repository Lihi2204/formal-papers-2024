module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Papers.arxiv_2401_04196.SymmetricConjugate

import PaperLib.Analysis.Matrix.IsolatedSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Perturbation and Imaginary-Part Superconvergence

Spectral representations, uniform multi-step approximation bounds, simple-spectrum smooth
unitary diagonalization, and imaginary-part superconvergence for symmetric-conjugate operator
splitting methods applied to linear evolution equations $u'(t) = (A + B) u(t)$ governed by real
symmetric matrices $A, B \in \mathbb{R}^{M \times M}$, formalizing the second half of Section 3
and Table 2 of Blanes, Casas, González, and Thalhammer (`arXiv:2401.04196v1`).

## Main declarations

- **Spectral representations and uniform multi-step bounds**:
  - `exactRealMatOp_pow_eq_spectral`: $(\mathcal{E}_h)^k = U_0 \exp(k h D_0) U_0^{\mathsf{T}}$.
  - `SplittingScheme.matStepOp_pow_eq_spectral`: $(\mathcal{S}_h)^k = U_h \exp(k h D_h)
    U_h^{\mathsf{H}}$.
  - `SplittingScheme.diagonal_eigenvalues_effectiveGenerator_sub_isBigO`:
    $D_h - D_0 = \mathcal{O}(h^p)$.
  - `SplittingScheme.exists_uniform_matStepOp_pow_sub_spectral_bound`: uniform multi-step spectral
    approximation $(\mathcal{S}_h)^k = U_0 \exp(k h D_h) U_0^{\mathsf{T}} + \mathcal{O}(h^p)$
    across $0 \le k \le N$.
- **Simple-spectrum unitary eigenbasis perturbation**:
  - `SplittingScheme.exists_unitary_diag_perturbation_of_injective`: when $A + B$ has simple
    spectrum, existence of unitary $U_h$ with $U_0 = U_0^{(\mathbb{R})}$,
    $U_h - U_0 = \mathcal{O}(h^p)$, $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$, and
    $\mathrm{Im}(U_h) = \mathcal{O}(h^{p+1})$ for even $p$.
- **Imaginary-part error bounds and even-order superconvergence**:
  - `vecImPart`: Euclidean imaginary-part projection vector.
  - `SplittingScheme.exists_imPart_bound_of_odd`: uniform $\mathcal{O}(h^p)$ imaginary-part error
    for odd classical order $p$.
  - `SplittingScheme.exists_imPart_superconvergence_of_even`: uniform $\mathcal{O}(h^{p+1})$
    imaginary-part superconvergence for even classical order $p$.

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`, Section 3 and Table 2):
  - Spectral diagonalization, uniform multi-step approximation, simple-spectrum smooth unitary
    eigenbasis perturbation, and imaginary-part superconvergence `\label{eq:ES}`,
    `\label{tab:Table2}` (lines 686–748, 1174–1191):
    `exactRealMatOp_pow_eq_spectral`, `SplittingScheme.matStepOp_pow_eq_spectral`,
    `SplittingScheme.diagonal_eigenvalues_effectiveGenerator_sub_isBigO`,
    `SplittingScheme.exists_uniform_matStepOp_pow_sub_spectral_bound`,
    `SplittingScheme.exists_unitary_diag_perturbation_of_injective`, `vecImPart`,
    `SplittingScheme.exists_imPart_bound_of_odd`,
    `SplittingScheme.exists_imPart_superconvergence_of_even`.

## Formalization Notes

- Section 3 (`CCParabolic.tex`, lines 686–702, `arXiv:2401.04196v1`): for a symmetric-conjugate
  splitting method of classical order $p$ on real symmetric matrices $A, B$, the unitary
  diagonalization $H_h = U_h D_h U_h^{\mathsf{H}}$ is stated to satisfy
  $U_h = U_0 + \mathcal{O}(h^p)$ and $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$ without assuming simple
  spectrum of $A + B$. Under `Function.Injective hAB.eigenvalues`, this holds via
  `SplittingScheme.exists_unitary_diag_perturbation_of_injective`; without simple spectrum,
  $3 \times 3$ negative-definite counterexamples are proved in
  `Papers.arxiv_2401_04196.DegenerateSpectrum`
  (`not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum`,
  `not_exists_unitary_diag_perturbation_degenerateSpectrum`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology BigOperators ContDiff
open Asymptotics Filter

namespace Papers.arxiv_2401_04196

section SpectralTheory

private lemma isHermitian_map_ofReal {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofReal).IsHermitian := by ext i j; simp [← hM.apply j i]

private lemma map_ofReal_exp {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    (NormedSpace.exp X).map Complex.ofReal = NormedSpace.exp (X.map Complex.ofReal) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hcont : Continuous (RingHom.mapMatrix (m := n) Complex.ofRealHom) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  exact NormedSpace.map_exp (RingHom.mapMatrix (m := n) Complex.ofRealHom) hcont X

private lemma norm_unitary_le_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma exp_unitary_conj {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (D : Matrix n n 𝕜) :
    NormedSpace.exp (U * D * Uᴴ) = U * NormedSpace.exp D * Uᴴ := by
  let u : (Matrix n n 𝕜)ˣ :=
    ⟨U, Uᴴ, Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU⟩
  exact Matrix.exp_units_conj u D

private lemma eigenvalues_map_ofReal_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (isHermitian_map_ofReal hM).eigenvalues =
      (Matrix.isHermitian_iff_isSymm.mpr hM).eigenvalues := by
  let hMR := Matrix.isHermitian_iff_isSymm.mpr hM
  let hMC := isHermitian_map_ofReal hM
  have hchar : (M.map Complex.ofReal).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (hMR.eigenvalues i : ℂ)) := by
    have hmap : M.map Complex.ofReal = Matrix.map M (Complex.ofRealHom : ℝ →+* ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, hMR.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp
  have hrootsC : (M.map Complex.ofReal).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ hMR.eigenvalues) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmult : ((M.map Complex.ofReal).charpoly.roots.map RCLike.re) =
      (M.charpoly.roots.map RCLike.re) := by
    rw [hrootsC, hMR.roots_charpoly_eq_eigenvalues]; simp [Multiset.map_map]
  have heig0 : hMC.eigenvalues₀ = hMR.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hMC.sort_roots_charpoly_eq_eigenvalues₀,
      ← hMR.sort_roots_charpoly_eq_eigenvalues₀, hmult]
  ext j
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.apply_symm_apply j, hMC.eigenvalues_apply_equivOfCardEq,
    hMR.eigenvalues_apply_equivOfCardEq, heig0]

private lemma abs_eigenvalues_sub_le_norm {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (j : n) :
    |hX.eigenvalues j - hY.eigenvalues j| ≤ ‖X - Y‖ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.apply_symm_apply j, hX.eigenvalues_apply_equivOfCardEq,
    hY.eigenvalues_apply_equivOfCardEq]
  exact hX.abs_eigenvalues₀_sub_le_norm hY (e.symm j)

private lemma norm_diagonal_eigenvalues_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ‖Matrix.diagonal hX.eigenvalues - Matrix.diagonal hY.eigenvalues‖ ≤ ‖X - Y‖ := by
  have hsub : Matrix.diagonal hX.eigenvalues - Matrix.diagonal hY.eigenvalues =
      Matrix.diagonal (hX.eigenvalues - hY.eigenvalues) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
    simpa [Real.norm_eq_abs] using abs_eigenvalues_sub_le_norm hX hY j

private lemma norm_matrix_le_sum_norm_entry {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (M : Matrix n n 𝕜) : ‖M‖ ≤ ∑ i : n, ∑ j : n, ‖M i j‖ := by
  have hsingle : ∀ (i j : n) (c : 𝕜), ‖Matrix.single i j c‖ ≤ ‖c‖ := fun i j c ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
    rw [← WithLp.toLp_ofLp (p := 2) x, Matrix.toEuclideanCLM_toLp]
    have hmv : Matrix.single i j c *ᵥ x.ofLp = Pi.single i (c * x.ofLp j) := by
      ext k; simp only [Matrix.mulVec, dotProduct, Matrix.single, Pi.single_apply, Matrix.of_apply]
      by_cases hki : i = k
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    rw [hmv, PiLp.toLp_single, PiLp.norm_single, norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg c)
  have hM : M = ∑ i : n, ∑ j : n, Matrix.single i j (M i j) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by
        change (if a = i ∧ b = j then M a b else 0) = 0
        split_ifs with h
        · exact absurd h.1 hai
        · rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hM]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hsingle i j (M i j)))

/-- Spectral representation $(\mathcal{E}_h)^k = U_0 \exp(k h D_0) U_0^{\mathsf{T}}$ of powers of
the exact real evolution matrix for real symmetric $A, B$. -/
theorem exactRealMatOp_pow_eq_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) (k : ℕ) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
    (exactRealMatOp A B h) ^ k =
      U₀ * NormedSpace.exp (((k : ℝ) * h) • Matrix.diagonal hAB.eigenvalues) * U₀ᵀ := by
  dsimp only
  let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
  let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
  have hspec : A + B = U₀ * Matrix.diagonal hAB.eigenvalues * U₀ᴴ := by
    simpa [U₀, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hAB.spectral_theorem
  rw [exactRealMatOp_pow, exactRealMatOp_def]
  conv_lhs => rw [hspec]
  rw [show ((k : ℝ) * h) • (U₀ * Matrix.diagonal hAB.eigenvalues * U₀ᴴ) =
      U₀ * (((k : ℝ) * h) • Matrix.diagonal hAB.eigenvalues) * U₀ᴴ by simp,
    exp_unitary_conj hAB.eigenvectorUnitary.prop, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Spectral representation $(\mathcal{S}_h)^k = U_h \exp(k h D_h) U_h^{\mathsf{H}}$ of powers of
the symmetric-conjugate numerical step matrix, demonstrating exact unitary conjugacy to the real
diagonal flow $\exp(k h D_h)$. -/
theorem SplittingScheme.matStepOp_pow_eq_spectral {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) (k : ℕ) :
    let hH := S.effectiveGenerator_isHermitian hS hA hB h
    let U_h : Matrix n n ℂ := ↑hH.eigenvectorUnitary
    (S.matStepOp A B h) ^ k =
      U_h * NormedSpace.exp (((k : ℝ) * h : ℂ) • (Matrix.diagonal hH.eigenvalues).map
        Complex.ofReal) * U_hᴴ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  dsimp only
  let hH := S.effectiveGenerator_isHermitian hS hA hB h
  let U_h : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  have hpow : (S.matStepOp A B h) ^ k =
      NormedSpace.exp (((k : ℝ) * h : ℂ) • S.effectiveGenerator A B h) := by
    rw [← S.exp_smul_effectiveGenerator hS hA hB h, ← NormedSpace.exp_nsmul]
    congr 1; rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rfl
  have hdiag_map : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      (Matrix.diagonal hH.eigenvalues).map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspec : S.effectiveGenerator A B h =
      U_h * (Matrix.diagonal hH.eigenvalues).map Complex.ofReal * U_hᴴ := by
    rw [← hdiag_map]
    simpa [U_h, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  rw [hpow]
  conv_lhs => rw [hspec]
  rw [show ((k : ℝ) * h : ℂ) • (U_h * (Matrix.diagonal hH.eigenvalues).map Complex.ofReal * U_hᴴ) =
      U_h * (((k : ℝ) * h : ℂ) • (Matrix.diagonal hH.eigenvalues).map Complex.ofReal) * U_hᴴ by
        simp,
    exp_unitary_conj hH.eigenvectorUnitary.prop]

/-- Weyl eigenvalue perturbation bound $D_h - D_0 = \mathcal{O}(h^p)$ for the diagonal eigenvalue
matrix of $H_h$ relative to that of $A + B$. -/
theorem SplittingScheme.diagonal_eigenvalues_effectiveGenerator_sub_isBigO {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {p : ℕ}
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    (fun h : ℝ ↦ Matrix.diagonal (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues -
      Matrix.diagonal hAB.eigenvalues) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
  dsimp only
  let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
  have hH := (S.hasClassicalOrderOn_iff_effectiveGenerator_isBigO hS hA hB p).mp hord
  refine (IsBigO.of_bound (1 : ℝ) (Filter.Eventually.of_forall fun h ↦ ?_)).trans hH
  rw [one_mul, ← eigenvalues_map_ofReal_eq (hA.add hB)]
  exact norm_diagonal_eigenvalues_sub_le (S.effectiveGenerator_isHermitian hS hA hB h)
    (isHermitian_map_ofReal (hA.add hB))

/-- Uniform multi-step spectral approximation
$(\mathcal{S}_h)^k = U_0 \exp(k h D_h) U_0^{\mathsf{T}} + \mathcal{O}(h^p)$ across all grid
steps $0 \le k \le N$ on $[t_0, T]$, with implicit constant independent of $k$ and $N$. -/
theorem SplittingScheme.exists_uniform_matStepOp_pow_sub_spectral_bound {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {t₀ T : ℝ} (hT : t₀ < T) {p : ℕ}
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
    ∃ C > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (k : ℕ), k ≤ N →
        let h := uniformTimeStep t₀ T N
        let hH := S.effectiveGenerator_isHermitian hS hA hB h
        ‖(S.matStepOp A B h) ^ k -
            (U₀.map Complex.ofReal) *
              (NormedSpace.exp (((k : ℝ) * h) • Matrix.diagonal hH.eigenvalues)).map
                Complex.ofReal *
              (U₀ᵀ.map Complex.ofReal)‖ ≤
          C * h ^ p := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  dsimp only
  let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
  let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
  set AB_C : Matrix n n ℂ := (A + B).map Complex.ofReal
  set D₀ : Matrix n n ℝ := Matrix.diagonal hAB.eigenvalues
  obtain ⟨c, hc⟩ := isBigO_iff.mp ((S.hasClassicalOrderOn_iff_effectiveGenerator_isBigO
    hS hA hB p).mp hord)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hc
  set c' := max c 1; set h₀ := min (ε / 2) 1
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hε) zero_lt_one
  set M₁ := Real.exp ((T - t₀) * (‖AB_C‖ + c'))
  set M₂ := Real.exp ((T - t₀) * (‖D₀‖ + c'))
  set C := (T - t₀) * (M₁ + M₂) * c'
  have hC_pos : 0 < C := by
    have hsub : 0 < T - t₀ := sub_pos.mpr hT
    have hM₁ : 0 < M₁ := Real.exp_pos _; have hM₂ : 0 < M₂ := Real.exp_pos _
    have hc' : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right c 1); positivity
  have hU₀_unitary : U₀.map Complex.ofReal ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have horth : U₀ᵀ * U₀ = 1 := by
      simpa [U₀, Matrix.star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem hAB.eigenvectorUnitary.2
    have hconj : star (U₀.map Complex.ofReal) = U₀ᵀ.map Complex.ofReal := by ext i j; simp
    rw [hconj]
    change U₀ᵀ.map Complex.ofRealHom * U₀.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, horth]; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hU₀_norm : ‖U₀.map Complex.ofReal‖ ≤ 1 := norm_unitary_le_one hU₀_unitary
  have hU₀T_norm : ‖U₀ᵀ.map Complex.ofReal‖ ≤ 1 := by
    have hconj : U₀ᵀ.map Complex.ofReal = (U₀.map Complex.ofReal)ᴴ := by ext i j; simp
    rw [hconj, Matrix.l2_opNorm_conjTranspose]; exact hU₀_norm
  refine ⟨C, hC_pos, h₀, hh₀_pos, fun N hN hh_le k hk ↦ ?_⟩
  set h := uniformTimeStep t₀ T N; set t := (k : ℝ) * h
  let hH := S.effectiveGenerator_isHermitian hS hA hB h
  set D_h : Matrix n n ℝ := Matrix.diagonal hH.eigenvalues
  have hh_pos : 0 < h := uniformTimeStep_pos hT hN
  have ht_nonneg : 0 ≤ t := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have ht_le : t ≤ T - t₀ := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
      _ = T - t₀ := by dsimp [h]; rw [uniformTimeStep_def, mul_div_cancel₀ _ hN']
  have hH_diff : ‖S.effectiveGenerator A B h - AB_C‖ ≤ c' * h ^ p := by
    have hlt_ε : dist h 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact lt_of_le_of_lt (hh_le.trans (min_le_left _ _)) (half_lt_self hε)
    have hb := hball hlt_ε
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (by positivity))
  have hh_le_one : h ≤ 1 := hh_le.trans (min_le_right _ _)
  have hH_bdd : ‖S.effectiveGenerator A B h - AB_C‖ ≤ c' :=
    hH_diff.trans (mul_le_of_le_one_right (le_trans zero_le_one (le_max_right c 1))
      (pow_le_one₀ hh_pos.le hh_le_one))
  have hD_diff : ‖D_h - D₀‖ ≤ c' * h ^ p := by
    have hw : ‖D_h - D₀‖ ≤ ‖S.effectiveGenerator A B h - AB_C‖ := by
      dsimp [D_h, D₀, AB_C]; rw [← eigenvalues_map_ofReal_eq (hA.add hB)]
      exact norm_diagonal_eigenvalues_sub_le hH (isHermitian_map_ofReal (hA.add hB))
    exact hw.trans hH_diff
  have hD_bdd : ‖D_h - D₀‖ ≤ c' :=
    hD_diff.trans (mul_le_of_le_one_right (le_trans zero_le_one (le_max_right c 1))
      (pow_le_one₀ hh_pos.le hh_le_one))
  have hpow_S : (S.matStepOp A B h) ^ k =
      NormedSpace.exp ((t : ℂ) • (AB_C + (S.effectiveGenerator A B h - AB_C))) := by
    rw [add_sub_cancel, ← S.exp_smul_effectiveGenerator hS hA hB h, ← NormedSpace.exp_nsmul]
    congr 1; rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; dsimp [t]
    ext i j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hexact_spec : NormedSpace.exp ((t : ℂ) • AB_C) =
      (U₀.map Complex.ofReal) * (NormedSpace.exp (t • D₀)).map Complex.ofReal *
        (U₀ᵀ.map Complex.ofReal) := by
    have hreal_spec := exactRealMatOp_pow_eq_spectral hA hB h k; dsimp only at hreal_spec
    have hmap := congr_arg (Matrix.map · Complex.ofRealHom) hreal_spec
    rw [Matrix.map_mul, Matrix.map_mul] at hmap
    have hlhs : ((exactRealMatOp A B h) ^ k).map Complex.ofRealHom =
        NormedSpace.exp ((t : ℂ) • AB_C) := by
      rw [exactRealMatOp_pow, exactRealMatOp_def]
      change (NormedSpace.exp (t • (A + B))).map Complex.ofReal = _
      rw [map_ofReal_exp]; congr 1; ext i j; simp [AB_C, mul_add]
    rw [hlhs] at hmap; exact hmap
  have hbound1 : ‖(S.matStepOp A B h) ^ k - NormedSpace.exp ((t : ℂ) • AB_C)‖ ≤
      (T - t₀) * M₁ * c' * h ^ p := by
    rw [hpow_S]
    have hp := NormedSpace.norm_exp_smul_add_sub_exp_smul_le (t : ℂ) AB_C
      (S.effectiveGenerator A B h - AB_C)
    rw [Complex.norm_real, Real.norm_of_nonneg ht_nonneg] at hp
    have hexp1 : Real.exp (t * (‖AB_C‖ + ‖S.effectiveGenerator A B h - AB_C‖)) ≤ M₁ :=
      Real.exp_le_exp.mpr (mul_le_mul ht_le (add_le_add_right hH_bdd ‖AB_C‖)
        (by positivity) (sub_pos.mpr hT).le)
    calc ‖NormedSpace.exp ((t : ℂ) • (AB_C + (S.effectiveGenerator A B h - AB_C))) -
            NormedSpace.exp ((t : ℂ) • AB_C)‖
        ≤ t * Real.exp (t * (‖AB_C‖ + ‖S.effectiveGenerator A B h - AB_C‖)) *
            ‖S.effectiveGenerator A B h - AB_C‖ := hp
      _ ≤ (T - t₀) * M₁ * (c' * h ^ p) := by gcongr
      _ = (T - t₀) * M₁ * c' * h ^ p := by ring
  have hdiag_norm_eq : ∀ d : n → ℝ,
      ‖(Matrix.diagonal d).map Complex.ofReal‖ = ‖Matrix.diagonal d‖ := fun d ↦ by
    have hmap : (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun i ↦ by
        rw [Complex.norm_real]; exact norm_le_pi_norm d i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
        rw [← Complex.norm_real]; exact norm_le_pi_norm (fun j ↦ (d j : ℂ)) i)
  have hbound2 :
      ‖NormedSpace.exp ((t : ℂ) • AB_C) -
        (U₀.map Complex.ofReal) * (NormedSpace.exp (t • D_h)).map Complex.ofReal *
          (U₀ᵀ.map Complex.ofReal)‖ ≤
      (T - t₀) * M₂ * c' * h ^ p := by
    rw [hexact_spec]
    have hsub_mul :
        (U₀.map Complex.ofReal) * (NormedSpace.exp (t • D₀)).map Complex.ofReal *
            (U₀ᵀ.map Complex.ofReal) -
          (U₀.map Complex.ofReal) * (NormedSpace.exp (t • D_h)).map Complex.ofReal *
            (U₀ᵀ.map Complex.ofReal) =
        (U₀.map Complex.ofReal) *
          ((NormedSpace.exp (t • D₀)).map Complex.ofReal -
            (NormedSpace.exp (t • D_h)).map Complex.ofReal) *
          (U₀ᵀ.map Complex.ofReal) := by rw [mul_sub, sub_mul]
    have hexp_D : ∀ X : Matrix n n ℝ,
        (NormedSpace.exp (t • X)).map Complex.ofReal =
          NormedSpace.exp ((t : ℂ) • X.map Complex.ofReal) := fun X ↦ by
      rw [map_ofReal_exp]; congr 1; ext i j; simp
    have hD_add : D_h.map Complex.ofReal =
        D₀.map Complex.ofReal + (D_h - D₀).map Complex.ofReal := by ext i j; simp
    have hD₀_norm : ‖D₀.map Complex.ofReal‖ = ‖D₀‖ := hdiag_norm_eq hAB.eigenvalues
    have hDdiff_norm : ‖(D_h - D₀).map Complex.ofReal‖ = ‖D_h - D₀‖ := by
      have hd : D_h - D₀ = Matrix.diagonal (hH.eigenvalues - hAB.eigenvalues) := by
        simp [D_h, D₀, Matrix.diagonal_sub]
      rw [hd]; exact hdiag_norm_eq _
    have hp := NormedSpace.norm_exp_smul_add_sub_exp_smul_le (t : ℂ) (D₀.map Complex.ofReal)
      ((D_h - D₀).map Complex.ofReal)
    rw [Complex.norm_real, Real.norm_of_nonneg ht_nonneg, ← hD_add, hD₀_norm, hDdiff_norm] at hp
    have hexp2 : Real.exp (t * (‖D₀‖ + ‖D_h - D₀‖)) ≤ M₂ :=
      Real.exp_le_exp.mpr (mul_le_mul ht_le (add_le_add_right hD_bdd ‖D₀‖)
        (by positivity) (sub_pos.mpr hT).le)
    have hmul_u : ‖(U₀.map Complex.ofReal) *
        ((NormedSpace.exp (t • D₀)).map Complex.ofReal -
          (NormedSpace.exp (t • D_h)).map Complex.ofReal) *
        (U₀ᵀ.map Complex.ofReal)‖ ≤
        ‖NormedSpace.exp ((t : ℂ) • D_h.map Complex.ofReal) -
          NormedSpace.exp ((t : ℂ) • D₀.map Complex.ofReal)‖ := by
      rw [hexp_D D₀, hexp_D D_h]
      have h1 : ‖(U₀.map Complex.ofReal *
            (NormedSpace.exp ((t : ℂ) • D₀.map Complex.ofReal) -
              NormedSpace.exp ((t : ℂ) • D_h.map Complex.ofReal))) *
            (U₀ᵀ.map Complex.ofReal)‖ ≤
          ‖U₀.map Complex.ofReal *
            (NormedSpace.exp ((t : ℂ) • D₀.map Complex.ofReal) -
              NormedSpace.exp ((t : ℂ) • D_h.map Complex.ofReal))‖ :=
        (norm_mul_le _ (U₀ᵀ.map Complex.ofReal)).trans
          (mul_le_of_le_one_right (norm_nonneg _) hU₀T_norm)
      have h2 : ‖U₀.map Complex.ofReal *
            (NormedSpace.exp ((t : ℂ) • D₀.map Complex.ofReal) -
              NormedSpace.exp ((t : ℂ) • D_h.map Complex.ofReal))‖ ≤
          ‖NormedSpace.exp ((t : ℂ) • D₀.map Complex.ofReal) -
            NormedSpace.exp ((t : ℂ) • D_h.map Complex.ofReal)‖ :=
        (norm_mul_le (U₀.map Complex.ofReal) _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hU₀_norm)
      exact (h1.trans h2).trans_eq (norm_sub_rev _ _)
    rw [hsub_mul]
    calc ‖(U₀.map Complex.ofReal) *
            ((NormedSpace.exp (t • D₀)).map Complex.ofReal -
              (NormedSpace.exp (t • D_h)).map Complex.ofReal) *
            (U₀ᵀ.map Complex.ofReal)‖
        ≤ ‖NormedSpace.exp ((t : ℂ) • D_h.map Complex.ofReal) -
            NormedSpace.exp ((t : ℂ) • D₀.map Complex.ofReal)‖ := hmul_u
      _ ≤ t * Real.exp (t * (‖D₀‖ + ‖D_h - D₀‖)) * ‖D_h - D₀‖ := hp
      _ ≤ (T - t₀) * M₂ * (c' * h ^ p) := by gcongr
      _ = (T - t₀) * M₂ * c' * h ^ p := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hbound1 hbound2).trans_eq (by dsimp [C]; ring))

section SimpleSpectrumPerturbation

private noncomputable def matRePart {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (M i j).re

private noncomputable def matImPart {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (M i j).im

private lemma matImPart_mul {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    matImPart (X * Y) = matRePart X * matImPart Y + matImPart X * matRePart Y := by
  ext i j
  simp [matRePart, matImPart, Matrix.mul_apply, Complex.im_sum, Complex.mul_im,
    Finset.sum_add_distrib]

private lemma norm_matRePart_le {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    ‖matRePart X‖ ≤ ((Fintype.card n : ℝ) ^ 2) * ‖X‖ := by
  refine (norm_matrix_le_sum_norm_entry _).trans ?_
  calc ∑ i : n, ∑ j : n, ‖matRePart X i j‖
      ≤ ∑ _i : n, ∑ _j : n, ‖X‖ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [matRePart, Matrix.of_apply, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm X i j)
    _ = ((Fintype.card n : ℝ) ^ 2) * ‖X‖ := by simp [sq, mul_assoc]

private noncomputable def lagrangeSubPoly {n : Type*} (d : n → ℝ) (j : n) (t : Finset n) :
    Polynomial ℝ :=
  ∏ i ∈ t, Polynomial.C ((d j - d i)⁻¹) * (Polynomial.X - Polynomial.C (d i))

private noncomputable def lagrangeProj {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (d : n → ℝ) (j : n) (t : Finset n) : Matrix n n ℂ :=
  Polynomial.aeval (R := ℝ) M (lagrangeSubPoly d j t)

private lemma lagrangeProj_empty {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (d : n → ℝ) (j : n) : lagrangeProj M d j ∅ = 1 := by
  simp [lagrangeProj, lagrangeSubPoly]

private lemma lagrangeProj_insert {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (d : n → ℝ) (j i : n) {t : Finset n} (hi : i ∉ t) :
    lagrangeProj M d j (insert i t) =
      (((d j - d i)⁻¹ : ℝ) • (M - (d i : ℂ) • (1 : Matrix n n ℂ))) * lagrangeProj M d j t := by
  rw [lagrangeProj, lagrangeSubPoly, Finset.prod_insert hi, map_mul, ← lagrangeSubPoly,
    ← lagrangeProj]
  congr 1
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (d i)]
  rfl

private lemma aeval_unitary_diagonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval (R := ℝ) (V * (Matrix.diagonal d).map Complex.ofReal * Vᴴ) q =
      V * (Matrix.diagonal (fun m ↦ Polynomial.eval (d m) q)).map Complex.ofReal * Vᴴ := by
  let ψ : (n → ℝ) →ₐ[ℝ] Matrix n n ℂ :=
    { toFun := fun f ↦ V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ
      map_one' := by
        have hd1 : (Matrix.diagonal (1 : n → ℝ)).map Complex.ofReal = 1 := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        rw [hd1, mul_one, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hV]
      map_mul' := fun f g ↦ by
        have hdm : (Matrix.diagonal (f * g)).map Complex.ofReal =
            (Matrix.diagonal f).map Complex.ofReal * (Matrix.diagonal g).map Complex.ofReal := by
          ext a b
          simp only [Matrix.map_apply, Pi.mul_apply, Matrix.diagonal_apply, Matrix.mul_apply]
          by_cases hab : a = b
          · subst hab
            rw [Finset.sum_eq_single a]
            · simp [Complex.ofReal_mul]
            · intro c _ hca; simp [Ne.symm hca]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · simp only [hab, ↓reduceIte, Complex.ofReal_zero]
            symm
            exact Finset.sum_eq_zero fun c _ ↦ by
              by_cases hac : a = c
              · subst hac; simp [hab]
              · simp [hac]
        rw [hdm]
        have hVV : Vᴴ * V = 1 := by
          rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hV
        calc V * ((Matrix.diagonal f).map Complex.ofReal *
              (Matrix.diagonal g).map Complex.ofReal) * Vᴴ
            = V * (Matrix.diagonal f).map Complex.ofReal * (Vᴴ * V) *
                (Matrix.diagonal g).map Complex.ofReal * Vᴴ := by
              rw [hVV, mul_one]; simp only [mul_assoc]
          _ = (V * (Matrix.diagonal f).map Complex.ofReal * Vᴴ) *
                (V * (Matrix.diagonal g).map Complex.ofReal * Vᴴ) := by simp only [mul_assoc]
      map_zero' := by
        have hd0 : (Matrix.diagonal (0 : n → ℝ)).map Complex.ofReal = 0 := by ext a b; simp
        rw [hd0, mul_zero, zero_mul]
      map_add' := fun f g ↦ by
        have hda : (Matrix.diagonal (f + g)).map Complex.ofReal =
            (Matrix.diagonal f).map Complex.ofReal + (Matrix.diagonal g).map Complex.ofReal := by
          ext a b; by_cases hab : a = b <;> simp [hab]
        rw [hda, mul_add, add_mul]
      commutes' := fun r ↦ by
        have hdr : (Matrix.diagonal (algebraMap ℝ (n → ℝ) r)).map Complex.ofReal =
            algebraMap ℝ (Matrix n n ℂ) r := by
          ext a b
          simp only [Matrix.map_apply, Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one,
            Matrix.smul_apply, Matrix.one_apply]
          by_cases hab : a = b
          · subst hab; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          · simp [hab]
        rw [hdr]
        have hcomm : V * algebraMap ℝ (Matrix n n ℂ) r = algebraMap ℝ (Matrix n n ℂ) r * V :=
          (Algebra.commutes r V).symm
        rw [hcomm, mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hV,
          mul_one] }
  have hcomp := Polynomial.aeval_algHom_apply ψ d q
  have heval : Polynomial.aeval d q = fun m ↦ Polynomial.eval (d m) q := by
    ext m
    rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    simp [Finset.sum_apply, Pi.pow_apply]
  rw [heval] at hcomp; exact hcomp

private lemma lagrangeProj_univ_erase_eq_rank_one {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) {d : n → ℝ} {j : n}
    (hd : ∀ i : n, i ≠ j → d j ≠ d i) :
    lagrangeProj (V * (Matrix.diagonal d).map Complex.ofReal * Vᴴ) d j (Finset.univ.erase j) =
      V * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * Vᴴ := by
  rw [lagrangeProj, aeval_unitary_diagonal_conj hV d]
  have hf : (fun m ↦ Polynomial.eval (d m) (lagrangeSubPoly d j (Finset.univ.erase j))) =
      Pi.single j (1 : ℝ) := by
    ext m
    rw [lagrangeSubPoly, Polynomial.eval_prod]
    by_cases hmj : m = j
    · subst hmj; rw [Pi.single_eq_same]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hsub_ne : d m - d i ≠ 0 := sub_ne_zero.mpr (hd i (Finset.ne_of_mem_erase hi))
      simp [Polynomial.eval_mul, Polynomial.eval_sub, inv_mul_cancel₀ hsub_ne]
    · rw [Pi.single_eq_of_ne hmj]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (by simp)
  rw [hf]

private lemma exists_uniform_eigenvalue_gap {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (S : SplittingScheme s) (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hinj : Function.Injective (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues) :
    ∃ δ > 0, ∃ M > 0, ∀ h : ℝ, |h| < δ →
      ‖S.effectiveGenerator A B h - S.effectiveGenerator A B 0‖ ≤ 1 ∧
      ∀ i j : n, i ≠ j →
        M⁻¹ ≤ |(S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues j -
          (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues i| := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcont : ContinuousAt (S.effectiveGenerator A B) 0 :=
    (S.analyticAt_effectiveGenerator hS hcons hA hB).continuousAt
  obtain ⟨δ₀, hδ₀, hb0⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun q : n × n ↦ q.1 ≠ q.2)
  by_cases hpairs : pairs.Nonempty
  · let eig0 := (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues
    let gap := pairs.inf' hpairs (fun q ↦ |eig0 q.2 - eig0 q.1|)
    have hgap_pos : 0 < gap := by
      rw [Finset.lt_inf'_iff]; intro q hq
      exact abs_pos.mpr (sub_ne_zero.mpr (fun heq ↦ (Finset.mem_filter.mp hq).2 (hinj heq.symm)))
    obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < gap / 3)))
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, 3 / gap, by positivity, fun h hh ↦ ⟨?_, fun i j hij ↦ ?_⟩⟩
    · have hd0 := hb0 (by rw [Real.dist_eq, sub_zero]; exact hh.trans_le (min_le_left _ _))
      exact (dist_eq_norm (S.effectiveGenerator A B h) (S.effectiveGenerator A B 0) ▸ hd0).le
    · have hd1 := hb1 (by rw [Real.dist_eq, sub_zero]; exact hh.trans_le (min_le_right _ _))
      have hnorm_lt : ‖S.effectiveGenerator A B h - S.effectiveGenerator A B 0‖ < gap / 3 := by
        simpa [dist_eq_norm] using hd1
      have h0_eq : (S.effectiveGenerator_isHermitian hS hA hB 0).eigenvalues = eig0 := by
        have hgen0 := S.effectiveGenerator_zero A B
        have heq_eig : (S.effectiveGenerator_isHermitian hS hA hB 0).eigenvalues =
            (isHermitian_map_ofReal (hA.add hB)).eigenvalues := by
          rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, hgen0]
        exact heq_eig.trans (eigenvalues_map_ofReal_eq (hA.add hB))
      have hgap_le : gap ≤ |eig0 j - eig0 i| :=
        Finset.inf'_le (f := fun q : n × n ↦ |eig0 q.2 - eig0 q.1|)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
      have hwj : |(S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues j - eig0 j| ≤
          ‖S.effectiveGenerator A B h - S.effectiveGenerator A B 0‖ := by
        rw [← h0_eq]; exact abs_eigenvalues_sub_le_norm _ _ j
      have hwi : |(S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues i - eig0 i| ≤
          ‖S.effectiveGenerator A B h - S.effectiveGenerator A B 0‖ := by
        rw [← h0_eq]; exact abs_eigenvalues_sub_le_norm _ _ i
      rw [inv_div]
      set lj := (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues j
      set li := (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues i
      have htri : |eig0 j - eig0 i| ≤ |lj - li| + |lj - eig0 j| + |li - eig0 i| := by
        have h_id : eig0 j - eig0 i = (lj - li) - (lj - eig0 j) + (li - eig0 i) := by ring
        calc |eig0 j - eig0 i|
            = |(lj - li) - (lj - eig0 j) + (li - eig0 i)| := by rw [h_id]
          _ ≤ |(lj - li) - (lj - eig0 j)| + |li - eig0 i| := abs_add_le _ _
          _ ≤ |lj - li| + |lj - eig0 j| + |li - eig0 i| := by gcongr; exact abs_sub _ _
      linarith
  · refine ⟨δ₀, hδ₀, 1, zero_lt_one, fun h hh ↦ ⟨?_, fun i j hij ↦ ?_⟩⟩
    · have hd0 := hb0 (by rwa [Real.dist_eq, sub_zero])
      exact (dist_eq_norm (S.effectiveGenerator A B h) (S.effectiveGenerator A B 0) ▸ hd0).le
    · exfalso; exact hpairs ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩

private lemma lagrangeProj_isBigO_and_im {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (S : SplittingScheme s) (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hinj : Function.Injective (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues)
    {p : ℕ} (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p)
    (j : n) (t : Finset n) (hjt : j ∉ t) :
    let eig := fun h : ℝ ↦ (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues
    let P := fun h : ℝ ↦ lagrangeProj (S.effectiveGenerator A B h) (eig h) j t
    ContinuousAt P 0 ∧ P =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (fun h : ℝ ↦ P h - P 0) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) ∧
      ∀ {q : ℕ}, (fun h : ℝ ↦ S.effectiveSkewError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) →
        (fun h : ℝ ↦ matImPart (P h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨δ, hδ, M, hM, hgap⟩ := exists_uniform_eigenvalue_gap S hS hcons hA hB hinj
  have hH_cont : ContinuousAt (S.effectiveGenerator A B) 0 :=
    (S.analyticAt_effectiveGenerator hS hcons hA hB).continuousAt
  have hH_O := (S.hasClassicalOrderOn_iff_effectiveGenerator_isBigO hS hA hB p).mp hord
  rw [← S.effectiveGenerator_zero A B] at hH_O
  set eig := fun h : ℝ ↦ (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues
  have heig_cont : ∀ k : n, ContinuousAt (fun h : ℝ ↦ eig h k) 0 := fun k ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ', hδ', hb'⟩ := Metric.continuousAt_iff.mp hH_cont ε hε
    refine ⟨δ', hδ', fun {h} hh ↦ ?_⟩; rw [Real.dist_eq]
    exact (abs_eigenvalues_sub_le_norm _ _ k).trans_lt
      (dist_eq_norm (S.effectiveGenerator A B h) (S.effectiveGenerator A B 0) ▸ hb' hh)
  induction t using Finset.induction with
  | empty =>
    refine ⟨?_, ?_, ?_, fun _ ↦ ?_⟩
    · simp only [lagrangeProj_empty]; exact continuousAt_const
    · simp only [lagrangeProj_empty]; exact isBigO_const_one ℝ (1 : Matrix n n ℂ) (𝓝 0)
    · simp only [lagrangeProj_empty, sub_self]; exact isBigO_zero _ _
    · have him0 : matImPart (1 : Matrix n n ℂ) = 0 := by
        ext a b; by_cases hab : a = b <;> simp [matImPart, hab]
      simp only [lagrangeProj_empty, him0]; exact isBigO_zero _ _
  | @insert i r hi ih =>
    have hij : i ≠ j := fun h ↦ hjt (h ▸ Finset.mem_insert_self i r)
    obtain ⟨hQ_cont, hQ_O1, hQ_Op, hQ_im⟩ := ih (fun h ↦ hjt (Finset.mem_insert_of_mem h))
    set Q := fun h : ℝ ↦ lagrangeProj (S.effectiveGenerator A B h) (eig h) j r
    set F := fun h : ℝ ↦
      (((eig h j - eig h i)⁻¹ : ℝ) •
        (S.effectiveGenerator A B h - (eig h i : ℂ) • (1 : Matrix n n ℂ)))
    have hstep_eq : ∀ h : ℝ, lagrangeProj (S.effectiveGenerator A B h) (eig h) j (insert i r) =
        F h * Q h := fun h ↦ lagrangeProj_insert _ _ j i hi
    have hsub0_ne : eig 0 j - eig 0 i ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hM) ((hgap 0 (by simp [hδ])).2 i j hij))
    have hF_cont : ContinuousAt F 0 :=
      (((heig_cont j).sub (heig_cont i)).inv₀ hsub0_ne).smul
        (hH_cont.sub ((Complex.continuous_ofReal.continuousAt.comp (heig_cont i)).smul
          continuousAt_const))
    have hF_O1 : F =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := hF_cont.isBigO_one ℝ
    have hF_Op : (fun h : ℝ ↦ F h - F 0) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
      have hinv_Op : (fun h : ℝ ↦ (eig h j - eig h i)⁻¹ - (eig 0 j - eig 0 i)⁻¹) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ p) := by
        refine (IsBigO.of_bound (2 * M ^ 2) ?_).trans hH_O
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        have hg_h := (hgap h hh).2 i j hij; have hg_0 := (hgap 0 (by simp [hδ])).2 i j hij
        have hne_h : eig h j - eig h i ≠ 0 :=
          abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hM) hg_h)
        have hinv_le_h : |eig h j - eig h i|⁻¹ ≤ M :=
          (inv_le_comm₀ (abs_pos.mpr hne_h) hM).mpr hg_h
        have hinv_le_0 : |eig 0 j - eig 0 i|⁻¹ ≤ M :=
          (inv_le_comm₀ (abs_pos.mpr hsub0_ne) hM).mpr hg_0
        rw [inv_sub_inv hne_h hsub0_ne, Real.norm_eq_abs, abs_div, abs_mul, div_eq_mul_inv, mul_inv]
        have hnum : |(eig 0 j - eig 0 i) - (eig h j - eig h i)| ≤
            2 * ‖S.effectiveGenerator A B h - S.effectiveGenerator A B 0‖ := by
          have hid : (eig 0 j - eig 0 i) - (eig h j - eig h i) =
              -(eig h j - eig 0 j) + (eig h i - eig 0 i) := by ring
          rw [hid]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]
          linarith [abs_eigenvalues_sub_le_norm (S.effectiveGenerator_isHermitian hS hA hB h)
            (S.effectiveGenerator_isHermitian hS hA hB 0) j,
            abs_eigenvalues_sub_le_norm (S.effectiveGenerator_isHermitian hS hA hB h)
            (S.effectiveGenerator_isHermitian hS hA hB 0) i]
        calc |(eig 0 j - eig 0 i) - (eig h j - eig h i)| *
              (|eig h j - eig h i|⁻¹ * |eig 0 j - eig 0 i|⁻¹)
            ≤ (2 * ‖S.effectiveGenerator A B h - S.effectiveGenerator A B 0‖) * (M * M) :=
              mul_le_mul hnum (mul_le_mul hinv_le_h hinv_le_0 (by positivity) hM.le)
                (by positivity) (by positivity)
          _ = 2 * M ^ 2 * ‖S.effectiveGenerator A B h - S.effectiveGenerator A B 0‖ := by ring
      have hmat_Op : (fun h : ℝ ↦
          (S.effectiveGenerator A B h - (eig h i : ℂ) • (1 : Matrix n n ℂ)) -
            (S.effectiveGenerator A B 0 - (eig 0 i : ℂ) • (1 : Matrix n n ℂ))) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ p) := by
        refine (IsBigO.of_bound 2 (Filter.Eventually.of_forall fun h ↦ ?_)).trans hH_O
        have hid : (S.effectiveGenerator A B h - (eig h i : ℂ) • (1 : Matrix n n ℂ)) -
            (S.effectiveGenerator A B 0 - (eig 0 i : ℂ) • (1 : Matrix n n ℂ)) =
            (S.effectiveGenerator A B h - S.effectiveGenerator A B 0) -
              ((eig h i - eig 0 i : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
          push_cast; rw [sub_smul]; abel
        rw [hid]; refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
        have heig_le := abs_eigenvalues_sub_le_norm (S.effectiveGenerator_isHermitian hS hA hB h)
          (S.effectiveGenerator_isHermitian hS hA hB 0) i
        nlinarith [abs_nonneg (eig h i - eig 0 i)]
      have hdecomp : (fun h : ℝ ↦ F h - F 0) = fun h : ℝ ↦
          ((eig h j - eig h i)⁻¹ - (eig 0 j - eig 0 i)⁻¹) •
            (S.effectiveGenerator A B h - (eig h i : ℂ) • (1 : Matrix n n ℂ)) +
          (eig 0 j - eig 0 i)⁻¹ •
            ((S.effectiveGenerator A B h - (eig h i : ℂ) • (1 : Matrix n n ℂ)) -
              (S.effectiveGenerator A B 0 - (eig 0 i : ℂ) • (1 : Matrix n n ℂ))) := by
        funext h; dsimp [F]; simp only [sub_smul, smul_sub]; abel
      rw [hdecomp]
      have hmat_O1 : (fun h : ℝ ↦ S.effectiveGenerator A B h -
          (eig h i : ℂ) • (1 : Matrix n n ℂ)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (hH_cont.sub ((Complex.continuous_ofReal.continuousAt.comp (heig_cont i)).smul
          continuousAt_const)).isBigO_one ℝ
      have ht1 : (fun h : ℝ ↦ ((eig h j - eig h i)⁻¹ - (eig 0 j - eig 0 i)⁻¹) •
          (S.effectiveGenerator A B h - (eig h i : ℂ) • (1 : Matrix n n ℂ))) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ p) := by simpa using hinv_Op.smul hmat_O1
      have ht2 : (fun h : ℝ ↦ (eig 0 j - eig 0 i)⁻¹ •
          ((S.effectiveGenerator A B h - (eig h i : ℂ) • (1 : Matrix n n ℂ)) -
            (S.effectiveGenerator A B 0 - (eig 0 i : ℂ) • (1 : Matrix n n ℂ)))) =O[𝓝 0]
          (fun h : ℝ ↦ h ^ p) :=
        hmat_Op.const_smul_left (eig 0 j - eig 0 i)⁻¹
      exact ht1.add ht2
    have hFQ_cont : ContinuousAt (fun h : ℝ ↦ F h * Q h) 0 := hF_cont.mul hQ_cont
    have hFQ_Op : (fun h : ℝ ↦ F h * Q h - F 0 * Q 0) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
      have hid : (fun h : ℝ ↦ F h * Q h - F 0 * Q 0) =
          fun h : ℝ ↦ (F h - F 0) * Q h + F 0 * (Q h - Q 0) := funext fun h ↦ by noncomm_ring
      rw [hid]
      have hp1 : (fun h : ℝ ↦ (F h - F 0) * Q h) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
        simpa using hF_Op.mul hQ_O1
      have hp2 : (fun h : ℝ ↦ F 0 * (Q h - Q 0)) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) :=
        (IsBigO.of_bound ‖F 0‖ (Filter.Eventually.of_forall fun h ↦ norm_mul_le _ _)).trans hQ_Op
      exact hp1.add hp2
    refine ⟨by simpa only [funext hstep_eq] using hFQ_cont,
      by simpa only [funext hstep_eq] using hFQ_cont.isBigO_one ℝ,
      by simpa only [hstep_eq] using hFQ_Op, fun {q} hskew_q ↦ ?_⟩
    have hFim : ∀ h : ℝ, matImPart (F h) =
        ((eig h j - eig h i)⁻¹ : ℝ) • S.effectiveSkewError A B h := fun h ↦ by
      ext a b
      rw [matImPart, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        SplittingScheme.effectiveSkewError_def, Matrix.of_apply]
      dsimp only [F]
      rw [Matrix.smul_apply, Complex.real_smul, Complex.im_ofReal_mul, Matrix.sub_apply,
        Complex.sub_im]
      have hdiag_im : (((eig h i : ℂ) • (1 : Matrix n n ℂ)) a b).im = 0 := by
        rw [Matrix.smul_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp
        · simp [Matrix.one_apply_ne hab]
      rw [hdiag_im, sub_zero]
    have hFim_Oq : (fun h : ℝ ↦ matImPart (F h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
      refine (IsBigO.of_bound M ?_).trans hskew_q
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hg_h := (hgap h hh).2 i j hij
      have hne_h : eig h j - eig h i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hM) hg_h)
      rw [hFim h, norm_smul, Real.norm_eq_abs, abs_inv]
      exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ (abs_pos.mpr hne_h) hM).mpr hg_h)
        (norm_nonneg _)
    have hFre_O1 : (fun h : ℝ ↦ matRePart (F h)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (IsBigO.of_bound ((Fintype.card n : ℝ) ^ 2)
        (Filter.Eventually.of_forall fun h ↦ norm_matRePart_le (F h))).trans hF_O1
    have hQre_O1 : (fun h : ℝ ↦ matRePart (Q h)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (IsBigO.of_bound ((Fintype.card n : ℝ) ^ 2)
        (Filter.Eventually.of_forall fun h ↦ norm_matRePart_le (Q h))).trans hQ_O1
    have him_eq : (fun h : ℝ ↦ matImPart (lagrangeProj (S.effectiveGenerator A B h)
        (eig h) j (insert i r))) =
        fun h : ℝ ↦ matRePart (F h) * matImPart (Q h) + matImPart (F h) * matRePart (Q h) :=
      funext fun h ↦ by rw [hstep_eq h, matImPart_mul]
    rw [him_eq]
    have ht1 : (fun h : ℝ ↦ matRePart (F h) * matImPart (Q h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
      simpa using hFre_O1.mul (hQ_im hskew_q)
    have ht2 : (fun h : ℝ ↦ matImPart (F h) * matRePart (Q h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
      simpa using hFim_Oq.mul hQre_O1
    exact ht1.add ht2

/-- When $A + B$ has simple spectrum (`Function.Injective hAB.eigenvalues`), there exists a family
of complex matrices $U_h$ with $U_0 = U_0^{(\mathbb{R})}$ that unitarily diagonalizes the effective
generator $H_h = U_h D_h U_h^{\mathsf{H}}$ for all sufficiently small $h$, satisfies
$U_h - U_0 = \mathcal{O}(h^p)$ and $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$, and exhibits imaginary
superconvergence $\mathrm{Im}(U_h) = \mathcal{O}(h^{p+1})$ whenever $p$ is even. -/
theorem SplittingScheme.exists_unitary_diag_perturbation_of_injective {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    (hcons : S.IsConsistent) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hinj : Function.Injective (Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)).eigenvalues)
    {p : ℕ} (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
    let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
    ∃ U : ℝ → Matrix n n ℂ,
      U 0 = U₀.map Complex.ofReal ∧
      (∀ᶠ h in 𝓝 (0 : ℝ), U h ∈ Matrix.unitaryGroup n ℂ ∧
        S.effectiveGenerator A B h =
          U h * (Matrix.diagonal (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues).map
            Complex.ofReal * (U h)ᴴ) ∧
      (fun h : ℝ ↦ U h - U 0) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) ∧
      (fun h : ℝ ↦ Matrix.of fun i j ↦ (U h i j).im) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) ∧
      (Even p →
        (fun h : ℝ ↦ Matrix.of fun i j ↦ (U h i j).im) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1))) := by
  classical
  dsimp only
  let hAB := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)
  let U₀ : Matrix n n ℝ := ↑hAB.eigenvectorUnitary
  let U₀_C : Matrix n n ℂ := U₀.map Complex.ofReal
  let eig := fun h : ℝ ↦ (S.effectiveGenerator_isHermitian hS hA hB h).eigenvalues
  let P := fun (h : ℝ) (j : n) ↦
    lagrangeProj (S.effectiveGenerator A B h) (eig h) j (Finset.univ.erase j)
  let w : ℝ → n → EuclideanSpace ℂ n := fun h j ↦ WithLp.toLp 2 (P h j *ᵥ Matrix.col U₀_C j)
  have hU₀_unitary : U₀_C ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have horth : U₀ᵀ * U₀ = 1 := by
      simpa [U₀, Matrix.star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem hAB.eigenvectorUnitary.2
    have hconj : star U₀_C = U₀ᵀ.map Complex.ofReal := by ext i j; simp [U₀_C]
    rw [hconj]
    change U₀ᵀ.map Complex.ofRealHom * U₀.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, horth]; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  obtain ⟨δ, hδ, M, hM, hgap⟩ := exists_uniform_eigenvalue_gap S hS hcons hA hB hinj
  have heig_inj : ∀ {h : ℝ}, |h| < δ → ∀ j i : n, i ≠ j → eig h j ≠ eig h i :=
    fun {h} hh j i hij ↦ sub_ne_zero.mp (abs_pos.mp
      (lt_of_lt_of_le (inv_pos.mpr hM) ((hgap h hh).2 i j hij)))
  have h0_eig : eig 0 = hAB.eigenvalues := by
    have heq_eig : eig 0 = (isHermitian_map_ofReal (hA.add hB)).eigenvalues := by
      rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, S.effectiveGenerator_zero A B]
    exact heq_eig.trans (eigenvalues_map_ofReal_eq (hA.add hB))
  have hP0_rank1 : ∀ j : n, P 0 j =
      U₀_C * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * U₀_Cᴴ := fun j ↦ by
    have hspecR : A + B = U₀ * Matrix.diagonal hAB.eigenvalues * U₀ᵀ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa [U₀, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hAB.spectral_theorem
    have hspecC : S.effectiveGenerator A B 0 =
        U₀_C * (Matrix.diagonal (eig 0)).map Complex.ofReal * U₀_Cᴴ := by
      rw [S.effectiveGenerator_zero A B, h0_eig]
      change (A + B).map Complex.ofRealHom = _
      conv_lhs => rw [hspecR]
      rw [Matrix.map_mul, Matrix.map_mul]
      have htr : U₀ᵀ.map Complex.ofRealHom = U₀_Cᴴ := by ext a b; simp [U₀_C]
      rw [htr]; rfl
    dsimp [P]; rw [hspecC]
    exact lagrangeProj_univ_erase_eq_rank_one hU₀_unitary (heig_inj (by simp [hδ]) j)
  have hw0_eq : ∀ j : n, (w 0 j).ofLp = Matrix.col U₀_C j := fun j ↦ by
    change P 0 j *ᵥ Matrix.col U₀_C j = Matrix.col U₀_C j
    rw [hP0_rank1 j, ← Matrix.mulVec_single_one U₀_C j]
    have hUU : U₀_Cᴴ * U₀_C = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU₀_unitary
    have hd_single : (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal *ᵥ
        Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply,
        Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · by_cases hkj : k = j <;> simp [hkj]
      · intro b _ hbj; simp [hbj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [Matrix.mulVec_mulVec]
    have hassoc :
        U₀_C * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * U₀_Cᴴ * U₀_C =
          U₀_C * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal *
            (U₀_Cᴴ * U₀_C) := by
      simp only [mul_assoc]
    rw [hassoc, hUU, mul_one, ← Matrix.mulVec_mulVec, hd_single]
  have hw0_norm : ∀ j : n, ‖w 0 j‖ = 1 := fun j ↦ by
    have hUU : (U₀_Cᴴ * U₀_C) j j = 1 := by
      have h1 : U₀_Cᴴ * U₀_C = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU₀_unitary
      rw [h1, Matrix.one_apply_eq]
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : n, ‖(w 0 j).ofLp i‖ ^ 2 = 1 := by
      rw [hw0_eq j]
      have hre := congr_arg Complex.re hUU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re,
        ← starRingEnd_apply] at hre
      have hterm : ∀ i : n, ((starRingEnd ℂ) (U₀_C i j) * U₀_C i j).re = ‖U₀_C i j‖ ^ 2 :=
        fun i ↦ by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hterm] at hre; simpa [Matrix.col] using hre
    rw [hsum, Real.sqrt_one]
  have hP_props := fun j : n ↦ lagrangeProj_isBigO_and_im S hS hcons hA hB hinj hord j
    (Finset.univ.erase j) (Finset.notMem_erase j _)
  have hw_cont : ∀ j : n, ContinuousAt (fun h : ℝ ↦ ‖w h j‖) 0 := fun j ↦ by
    have hcol_cont : ∀ i : n, ContinuousAt (fun h : ℝ ↦ (w h j).ofLp i) 0 := fun i ↦ by
      have heq : (fun h : ℝ ↦ (w h j).ofLp i) =
          fun h : ℝ ↦ ∑ k : n, P h j i k * U₀_C k j := by
        funext h; simp [w, Matrix.mulVec, dotProduct, Matrix.col]
      rw [heq]
      refine Finset.induction_on Finset.univ (by simp [continuousAt_const]) fun k₀ t₀ hk₀ ih₀ ↦ ?_
      have hterm_c : ContinuousAt (fun h : ℝ ↦ P h j i k₀ * U₀_C k₀ j) 0 :=
        ((continuous_apply_apply i k₀).continuousAt.comp (hP_props j).1).mul continuousAt_const
      have hins : (fun h : ℝ ↦ ∑ k ∈ insert k₀ t₀, P h j i k * U₀_C k j) =
          fun h : ℝ ↦ P h j i k₀ * U₀_C k₀ j + ∑ k ∈ t₀, P h j i k * U₀_C k j :=
        funext fun h ↦ Finset.sum_insert hk₀
      rw [hins]; exact hterm_c.add ih₀
    have hLp : ContinuousAt (fun h : ℝ ↦ w h j) 0 :=
      (PiLp.continuous_toLp 2 (fun _ : n ↦ ℂ)).continuousAt.comp
        (continuousAt_pi.mpr hcol_cont)
    exact continuous_norm.continuousAt.comp hLp
  have hev_half : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ j : n, (1 / 2 : ℝ) < ‖w h j‖ :=
    Filter.eventually_all.mpr fun j ↦
      (hw_cont j).eventually (Ioi_mem_nhds (by dsimp only; rw [hw0_norm j]; norm_num))
  obtain ⟨δ₁_raw, hδ₁_raw, hball_w⟩ := Metric.eventually_nhds_iff.mp hev_half
  set δ₁ := min δ δ₁_raw; have hδ₁ : 0 < δ₁ := lt_min hδ hδ₁_raw
  let U : ℝ → Matrix n n ℂ := fun h ↦ if |h| < δ₁ then
    Matrix.of fun i j ↦ (((‖w h j‖⁻¹ : ℝ) : ℂ) * (w h j).ofLp i) else U₀_C
  have hU0 : U 0 = U₀_C := by
    dsimp [U]
    have hlt0 : |(0 : ℝ)| < δ₁ := by simpa using hδ₁
    split_ifs
    ext i j; simp [hw0_norm j, hw0_eq j, Matrix.col]
  have him_entry_bound : ∀ {q : ℕ},
      (fun h : ℝ ↦ S.effectiveSkewError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) →
      (fun h : ℝ ↦ Matrix.of fun i j ↦ (U h i j).im) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
    intro q hskew_q
    have hentry_im : ∀ i j : n, (fun h : ℝ ↦ (U h i j).im) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) :=
      fun i j ↦ by
        refine (IsBigO.of_bound (2 * ∑ k : n, |U₀ k j|) ?_).trans ((hP_props j).2.2.2 hskew_q)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with h hh_ball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
        have hh_w : (1 / 2 : ℝ) < ‖w h j‖ := hball_w
          (by rw [Real.dist_eq, sub_zero]; exact hh_ball.trans_le (min_le_right _ _)) j
        have hw_pos : 0 < ‖w h j‖ := lt_trans (by norm_num) hh_w
        have hinv_le : ‖w h j‖⁻¹ ≤ 2 := by
          rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
          exact (inv_le_inv₀ hw_pos (by norm_num)).mpr hh_w.le
        have hUh_im : (U h i j).im = ‖w h j‖⁻¹ * ∑ k : n, matImPart (P h j) i k * U₀ k j := by
          have hUh : U h i j = ((‖w h j‖⁻¹ : ℝ) : ℂ) * (w h j).ofLp i := by
            dsimp [U]; split_ifs; simp
          rw [hUh]
          simp [w, U₀_C, matImPart, Matrix.mulVec, dotProduct, Matrix.col, Complex.im_sum,
            Complex.mul_im]
        rw [hUh_im, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]
        have hsum_le : |∑ k : n, matImPart (P h j) i k * U₀ k j| ≤
            (∑ k : n, |U₀ k j|) * ‖matImPart (P h j)‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ ↦ ?_; rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_l2_opNorm (matImPart (P h j)) i k)
            (abs_nonneg _)
        calc ‖w h j‖⁻¹ * |∑ k : n, matImPart (P h j) i k * U₀ k j|
            ≤ 2 * ((∑ k : n, |U₀ k j|) * ‖matImPart (P h j)‖) :=
              mul_le_mul hinv_le hsum_le (abs_nonneg _) zero_le_two
          _ = (2 * ∑ k : n, |U₀ k j|) * ‖matImPart (P h j)‖ := by ring
    have hsum_fin : ∀ (s : Finset n) (f : n → ℝ → ℝ),
        (∀ i ∈ s, f i =O[𝓝 0] (fun h : ℝ ↦ h ^ q)) →
        (fun h : ℝ ↦ ∑ i ∈ s, f i h) =O[𝓝 0] (fun h : ℝ ↦ h ^ q) := by
      intro s f hf
      induction s using Finset.induction with
      | empty =>
        simpa using (isBigO_zero (g := fun h : ℝ ↦ h ^ q) (l := 𝓝 0) :
          (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝 0] (fun h : ℝ ↦ h ^ q))
      | @insert a t ha ih =>
        have hadd := (hf a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        simpa only [Finset.sum_insert ha] using hadd
    have hsum_O : (fun h : ℝ ↦ ∑ i : n, ∑ j : n, ‖(U h i j).im‖) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ q) :=
      hsum_fin Finset.univ (fun i h ↦ ∑ j : n, ‖(U h i j).im‖) fun i _ ↦
        hsum_fin Finset.univ (fun j h ↦ ‖(U h i j).im‖) fun j _ ↦ (hentry_im i j).norm_left
    exact (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact norm_matrix_le_sum_norm_entry
        (Matrix.of fun i j ↦ (U h i j).im))).trans hsum_O
  refine ⟨U, hU0, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with h hh_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
    have hh_δ : |h| < δ := hh_ball.trans_le (min_le_left _ _)
    have hh_w : ∀ j : n, 1 / 2 < ‖w h j‖ :=
      hball_w (by rw [Real.dist_eq, sub_zero]; exact hh_ball.trans_le (min_le_right _ _))
    have hUh_eq : U h = Matrix.of fun i j ↦ (((‖w h j‖⁻¹ : ℝ) : ℂ) * (w h j).ofLp i) := by
      dsimp [U]; split_ifs; rfl
    let hH := S.effectiveGenerator_isHermitian hS hA hB h
    let V : Matrix n n ℂ := ↑hH.eigenvectorUnitary
    have hV_unit : V ∈ Matrix.unitaryGroup n ℂ := hH.eigenvectorUnitary.2
    have hH_spec : S.effectiveGenerator A B h =
        V * (Matrix.diagonal (eig h)).map Complex.ofReal * Vᴴ := by
      have hd_map : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
          (Matrix.diagonal (eig h)).map Complex.ofReal := by
        ext a b; by_cases hab : a = b <;> simp [eig, hab]
      rw [← hd_map]
      simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    have hP_rank1 : ∀ j : n, P h j =
        V * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * Vᴴ := fun j ↦ by
      dsimp [P]; rw [hH_spec]; exact lagrangeProj_univ_erase_eq_rank_one hV_unit (heig_inj hh_δ j)
    have hP_herm : ∀ j : n, (P h j)ᴴ = P h j := fun j ↦ by
      rw [hP_rank1 j]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
      congr 2; ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]
    have hP_orth : ∀ j k : n, j ≠ k → P h j * P h k = 0 := fun j k hjk ↦ by
      rw [hP_rank1 j, hP_rank1 k]
      have hVV : Vᴴ * V = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hV_unit
      have hd_zero : (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal *
          (Matrix.diagonal (Pi.single k (1 : ℝ))).map Complex.ofReal = 0 := by
        ext a b; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply,
          Pi.single_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hac : a = c
        · subst hac; by_cases hcb : a = b
          · subst hcb; by_cases haj : a = j
            · subst haj; simp [hjk]
            · simp [haj]
          · simp [hcb]
        · simp [hac]
      calc V * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * Vᴴ *
            (V * (Matrix.diagonal (Pi.single k (1 : ℝ))).map Complex.ofReal * Vᴴ)
          = V * ((Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * (Vᴴ * V) *
              (Matrix.diagonal (Pi.single k (1 : ℝ))).map Complex.ofReal) * Vᴴ := by
            simp only [mul_assoc]
        _ = V * ((Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal *
              (Matrix.diagonal (Pi.single k (1 : ℝ))).map Complex.ofReal) * Vᴴ := by
            rw [hVV, mul_one]
        _ = 0 := by rw [hd_zero, mul_zero, zero_mul]
    have hHP_eig : ∀ j : n, S.effectiveGenerator A B h * P h j = (eig h j : ℂ) • P h j :=
      fun j ↦ by
        rw [hH_spec, hP_rank1 j]
        have hVV : Vᴴ * V = 1 := by
          rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hV_unit
        have hd_eig : (Matrix.diagonal (eig h)).map Complex.ofReal *
            (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal =
            (eig h j : ℂ) • (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply, Pi.single_apply,
            Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single a]
          · by_cases hab : a = b
            · subst hab; by_cases haj : a = j
              · subst haj; simp
              · simp [haj]
            · simp [hab]
          · intro c _ hca; simp [Ne.symm hca]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        calc V * (Matrix.diagonal (eig h)).map Complex.ofReal * Vᴴ *
              (V * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * Vᴴ)
            = V * ((Matrix.diagonal (eig h)).map Complex.ofReal * (Vᴴ * V) *
                (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal) * Vᴴ := by
              simp only [mul_assoc]
          _ = V * ((Matrix.diagonal (eig h)).map Complex.ofReal *
                (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal) * Vᴴ := by
              rw [hVV, mul_one]
          _ = (eig h j : ℂ) •
                (V * (Matrix.diagonal (Pi.single j (1 : ℝ))).map Complex.ofReal * Vᴴ) := by
              rw [hd_eig, Matrix.mul_smul, Matrix.smul_mul]
    have hUh_unit : U h ∈ Matrix.unitaryGroup n ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext j k; rw [hUh_eq, Matrix.mul_apply]
      by_cases hjk : j = k
      · subst hjk; rw [Matrix.one_apply_eq]
        have hpos_w : 0 < ‖w h j‖ := lt_trans (by norm_num) (hh_w j)
        have hnorm_sq : ∑ i : n, ‖(w h j).ofLp i‖ ^ 2 = ‖w h j‖ ^ 2 := by
          rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hterm : ∀ i : n,
            (Matrix.of fun a b ↦ ((‖w h b‖⁻¹ : ℝ) : ℂ) * (w h b).ofLp a)ᴴ j i *
              (Matrix.of fun a b ↦ ((‖w h b‖⁻¹ : ℝ) : ℂ) * (w h b).ofLp a) i j =
            (((‖w h j‖⁻¹) ^ 2 * ‖(w h j).ofLp i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
            Complex.star_def, Complex.conj_ofReal]
          have hconj : star ((w h j).ofLp i) * (w h j).ofLp i =
              ((‖(w h j).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [← Complex.star_def]
          calc ((‖w h j‖⁻¹ : ℝ) : ℂ) * star ((w h j).ofLp i) *
                (((‖w h j‖⁻¹ : ℝ) : ℂ) * (w h j).ofLp i)
              = ((‖w h j‖⁻¹ : ℝ) : ℂ) * ((‖w h j‖⁻¹ : ℝ) : ℂ) *
                  (star ((w h j).ofLp i) * (w h j).ofLp i) := by ring
            _ = (((‖w h j‖⁻¹) ^ 2 * ‖(w h j).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
                rw [hconj]; push_cast; ring
        simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, hnorm_sq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hpos_w.ne'), Complex.ofReal_one]
      · rw [Matrix.one_apply_ne hjk]
        have hdot0 : star (w h j).ofLp ⬝ᵥ (w h k).ofLp = 0 := by
          change star (P h j *ᵥ Matrix.col U₀_C j) ⬝ᵥ (P h k *ᵥ Matrix.col U₀_C k) = 0
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP_herm j,
            hP_orth j k hjk, Matrix.vecMul_zero, zero_dotProduct]
        have hsum_eq : ∑ i : n,
            (Matrix.of fun a b ↦ ((‖w h b‖⁻¹ : ℝ) : ℂ) * (w h b).ofLp a)ᴴ j i *
              (Matrix.of fun a b ↦ ((‖w h b‖⁻¹ : ℝ) : ℂ) * (w h b).ofLp a) i k =
            (((‖w h j‖⁻¹ : ℝ) : ℂ) * ((‖w h k‖⁻¹ : ℝ) : ℂ)) *
              (star (w h j).ofLp ⬝ᵥ (w h k).ofLp) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, star_mul',
            Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.star_def]; ring
        rw [hsum_eq, hdot0, mul_zero]
    refine ⟨hUh_unit, ?_⟩
    have hHU_eq : S.effectiveGenerator A B h * U h =
        U h * (Matrix.diagonal (eig h)).map Complex.ofReal := by
      ext i j
      have hcol_eig : (S.effectiveGenerator A B h *ᵥ (w h j).ofLp) i =
          (eig h j : ℂ) * (w h j).ofLp i := by
        change (S.effectiveGenerator A B h *ᵥ (P h j *ᵥ Matrix.col U₀_C j)) i = _
        rw [Matrix.mulVec_mulVec, hHP_eig j, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      have hlhs : (S.effectiveGenerator A B h * U h) i j =
          ((‖w h j‖⁻¹ : ℝ) : ℂ) * (S.effectiveGenerator A B h *ᵥ (w h j).ofLp) i := by
        rw [hUh_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [Matrix.of_apply]; ring
      have hrhs : (U h * (Matrix.diagonal (eig h)).map Complex.ofReal) i j =
          ((‖w h j‖⁻¹ : ℝ) : ℂ) * ((eig h j : ℂ) * (w h j).ofLp i) := by
        rw [hUh_eq, Matrix.mul_apply, Finset.sum_eq_single j]
        · simp only [Matrix.of_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]; ring
        · intro b _ hbj; simp [hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hlhs, hcol_eig, hrhs]
    have hUUh : U h * (U h)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hUh_unit
    calc S.effectiveGenerator A B h
        = S.effectiveGenerator A B h * (U h * (U h)ᴴ) := by rw [hUUh, mul_one]
      _ = (S.effectiveGenerator A B h * U h) * (U h)ᴴ := (mul_assoc _ _ _).symm
      _ = U h * (Matrix.diagonal (eig h)).map Complex.ofReal * (U h)ᴴ := by rw [hHU_eq]
  · have hentry_O : ∀ i j : n, (fun h : ℝ ↦ U h i j - U 0 i j) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) :=
      fun i j ↦ by
        have hw_Op : (fun h : ℝ ↦ w h j - w 0 j) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
          refine (IsBigO.of_bound ‖WithLp.toLp 2 (Matrix.col U₀_C j)‖
            (Filter.Eventually.of_forall fun h ↦ ?_)).trans (hP_props j).2.2.1
          have hsub : w h j - w 0 j =
              Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (P h j - P 0 j)
                (WithLp.toLp 2 (Matrix.col U₀_C j)) := by
            ext k; simp [w]
          rw [hsub]
          exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by
            rw [Matrix.l2_opNorm_toEuclideanCLM, mul_comm])
        have hcoord_Op : (fun h : ℝ ↦ (w h j).ofLp i - (w 0 j).ofLp i) =O[𝓝 0]
            (fun h : ℝ ↦ h ^ p) :=
          (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by
            rw [one_mul]; exact PiLp.norm_apply_le (w h j - w 0 j) i)).trans hw_Op
        have hnorm_Op : (fun h : ℝ ↦ ((‖w h j‖⁻¹ : ℝ) : ℂ) - 1) =O[𝓝 0]
            (fun h : ℝ ↦ h ^ p) := by
          refine (IsBigO.of_bound 2 ?_).trans hw_Op
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with h hh_ball
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
          have hh_w := hball_w
            (by rw [Real.dist_eq, sub_zero]; exact hh_ball.trans_le (min_le_right _ _)) j
          have hw_pos : 0 < ‖w h j‖ := lt_trans (by norm_num) hh_w
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            show ‖w h j‖⁻¹ - 1 = (1 - ‖w h j‖) / ‖w h j‖ by field_simp,
            abs_div, abs_of_pos hw_pos, abs_sub_comm, ← hw0_norm j, div_le_iff₀ hw_pos]
          have hrev := abs_norm_sub_norm_le (w h j) (w 0 j)
          nlinarith [norm_nonneg (w h j - w 0 j)]
        have hev_decomp : (fun h : ℝ ↦ U h i j - U 0 i j) =ᶠ[𝓝 0] fun h : ℝ ↦
            ((‖w h j‖⁻¹ : ℝ) : ℂ) * ((w h j).ofLp i - (w 0 j).ofLp i) +
              (((‖w h j‖⁻¹ : ℝ) : ℂ) - 1) * (w 0 j).ofLp i := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with h hh_ball
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
          have hUh : U h i j = ((‖w h j‖⁻¹ : ℝ) : ℂ) * (w h j).ofLp i := by
            dsimp [U]; split_ifs; simp
          have hU0_ij : U 0 i j = (w 0 j).ofLp i := by rw [hU0, hw0_eq j]; rfl
          rw [hUh, hU0_ij]; ring
        have hinv_bdd : (fun h : ℝ ↦ ((‖w h j‖⁻¹ : ℝ) : ℂ)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
          refine IsBigO.of_bound 2 ?_
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with h hh_ball
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
          have hh_w : (1 / 2 : ℝ) < ‖w h j‖ := hball_w
            (by rw [Real.dist_eq, sub_zero]; exact hh_ball.trans_le (min_le_right _ _)) j
          have hw_pos : 0 < ‖w h j‖ := lt_trans (by norm_num) hh_w
          rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, norm_one, mul_one,
            show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
          exact (inv_le_inv₀ hw_pos (by norm_num)).mpr hh_w.le
        have ht1 : (fun h : ℝ ↦ ((‖w h j‖⁻¹ : ℝ) : ℂ) * ((w h j).ofLp i - (w 0 j).ofLp i)) =O[𝓝 0]
            (fun h : ℝ ↦ h ^ p) := by simpa using hinv_bdd.mul hcoord_Op
        have hconst : (fun _ : ℝ ↦ (w 0 j).ofLp i) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
          isBigO_const_one ℝ ((w 0 j).ofLp i) (𝓝 0)
        have ht2 : (fun h : ℝ ↦ (((‖w h j‖⁻¹ : ℝ) : ℂ) - 1) * (w 0 j).ofLp i) =O[𝓝 0]
            (fun h : ℝ ↦ h ^ p) := by simpa using hnorm_Op.mul hconst
        exact (ht1.add ht2).congr' hev_decomp.symm EventuallyEq.rfl
    have hsum_fin : ∀ (s : Finset n) (f : n → ℝ → ℝ),
        (∀ i ∈ s, f i =O[𝓝 0] (fun h : ℝ ↦ h ^ p)) →
        (fun h : ℝ ↦ ∑ i ∈ s, f i h) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
      intro s f hf
      induction s using Finset.induction with
      | empty =>
        simpa using (isBigO_zero (g := fun h : ℝ ↦ h ^ p) (l := 𝓝 0) :
          (fun _ : ℝ ↦ (0 : ℝ)) =O[𝓝 0] (fun h : ℝ ↦ h ^ p))
      | @insert a t ha ih =>
        have hadd := (hf a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        simpa only [Finset.sum_insert ha] using hadd
    have hsum_O : (fun h : ℝ ↦ ∑ i : n, ∑ j : n, ‖U h i j - U 0 i j‖) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ p) :=
      hsum_fin Finset.univ (fun i h ↦ ∑ j : n, ‖U h i j - U 0 i j‖) fun i _ ↦
        hsum_fin Finset.univ (fun j h ↦ ‖U h i j - U 0 i j‖) fun j _ ↦ (hentry_O i j).norm_left
    exact (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by
      rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact norm_matrix_le_sum_norm_entry (U h - U 0))).trans hsum_O
  · exact him_entry_bound (S.effectiveSymmError_and_skewError_base_isBigO hS hA hB hord).2
  · intro hp_even
    exact him_entry_bound
      (S.effectiveSymmError_and_skewError_isBigO_of_even hS hcons hA hB hp_even hord).2

end SimpleSpectrumPerturbation

section ImaginaryPartSuperconvergence

/-- Euclidean vector of entrywise imaginary parts of a complex vector $v : n \to \mathbb{C}$. -/
def vecImPart {n : Type*} (v : n → ℂ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ (v i).im)

lemma vecImPart_def {n : Type*} (v : n → ℂ) :
    vecImPart v = WithLp.toLp 2 (fun i ↦ (v i).im) := rfl

@[simp, grind =] lemma vecImPart_apply {n : Type*} (v : n → ℂ) (i : n) :
    (vecImPart v).ofLp i = (v i).im := rfl

private lemma norm_vecImPart_le {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    ‖vecImPart v.ofLp‖ ≤ ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [vecImPart_apply, Real.norm_eq_abs, ← sq_abs, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

private lemma exists_imPart_bound_of_skew_isBigO {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {t₀ T : ℝ} (hT : t₀ < T) {q : ℕ}
    (hsymm_O : (fun h : ℝ ↦ S.effectiveSymmError A B h) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hskew_O : (fun h : ℝ ↦ S.effectiveSkewError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ q)) :
    ∃ C > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (k : ℕ), k ≤ N → ∀ (u₀ : EuclideanSpace ℝ n),
        ‖vecImPart (((S.matStepOp A B (uniformTimeStep t₀ T N)) ^ k) *ᵥ
            fun i ↦ (u₀.ofLp i : ℂ))‖ ≤
          C * (uniformTimeStep t₀ T N) ^ q * ‖u₀‖ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨c₁, hc₁⟩ := isBigO_iff.mp hsymm_O
  obtain ⟨c₂, hc₂⟩ := isBigO_iff.mp hskew_O
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hc₁
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hc₂
  set h₀ := min (min (ε₁ / 2) (ε₂ / 2)) 1
  have hh₀_pos : 0 < h₀ := lt_min (lt_min (half_pos hε₁) (half_pos hε₂)) zero_lt_one
  set d := (Fintype.card n : ℝ) ^ 2; set c₁' := max c₁ 1; set c₂' := max c₂ 1
  set R_max := ‖(A + B).map Complex.ofReal‖ + d * c₁'; set K_max := d * c₂'
  set C := (T - t₀) * Real.exp ((T - t₀) * (R_max + K_max)) * (d * c₂' + 1)
  have hC_pos : 0 < C := by
    have hsub : 0 < T - t₀ := sub_pos.mpr hT
    have hexp : 0 < Real.exp ((T - t₀) * (R_max + K_max)) := Real.exp_pos _
    have hc2_pos : 0 < d * c₂' + 1 := by
      have : 0 ≤ c₂' := le_trans zero_le_one (le_max_right c₂ 1); positivity
    positivity
  have hmap_norm_le : ∀ X : Matrix n n ℝ, ‖X.map Complex.ofReal‖ ≤ d * ‖X‖ := fun X ↦ by
    refine (norm_matrix_le_sum_norm_entry _).trans ?_
    calc ∑ i : n, ∑ j : n, ‖(X.map Complex.ofReal) i j‖
        ≤ ∑ _i : n, ∑ _j : n, ‖X‖ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [Matrix.map_apply, Complex.norm_real]; exact Matrix.norm_apply_le_l2_opNorm X i j
      _ = d * ‖X‖ := by simp [d, sq, mul_assoc]
  refine ⟨C, hC_pos, h₀, hh₀_pos, fun N hN hh_le k hk u₀ ↦ ?_⟩
  set h := uniformTimeStep t₀ T N; set t := (k : ℝ) * h
  have hh_pos : 0 < h := uniformTimeStep_pos hT hN
  have ht_nonneg : 0 ≤ t := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have ht_le : t ≤ T - t₀ := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
      _ = T - t₀ := by dsimp [h]; rw [uniformTimeStep_def, mul_div_cancel₀ _ hN']
  have hh_le_one : h ≤ 1 := hh_le.trans (min_le_right _ _)
  have hsymm_bdd : ‖S.effectiveSymmError A B h‖ ≤ c₁' := by
    have hd1 : dist h 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact lt_of_le_of_lt ((hh_le.trans (min_le_left _ _)).trans (min_le_left _ _))
        (half_lt_self hε₁)
    have hb := hb₁ hd1
    rw [norm_one, mul_one] at hb; exact hb.trans (le_max_left c₁ 1)
  have hskew_bound : ‖S.effectiveSkewError A B h‖ ≤ c₂' * h ^ q := by
    have hd2 : dist h 0 < ε₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact lt_of_le_of_lt ((hh_le.trans (min_le_left _ _)).trans (min_le_right _ _))
        (half_lt_self hε₂)
    have hb := hb₂ hd2
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left c₂ 1) (by positivity))
  have hskew_bdd : ‖S.effectiveSkewError A B h‖ ≤ c₂' :=
    hskew_bound.trans (mul_le_of_le_one_right (le_trans zero_le_one (le_max_right c₂ 1))
      (pow_le_one₀ hh_pos.le hh_le_one))
  set R_h : Matrix n n ℝ := (A + B) + S.effectiveSymmError A B h
  set R_C : Matrix n n ℂ := R_h.map Complex.ofReal
  set K_C : Matrix n n ℂ := Complex.I • (S.effectiveSkewError A B h).map Complex.ofReal
  have hH_decomp : S.effectiveGenerator A B h = R_C + K_C := by
    rw [(S.effectiveGenerator_decomp hS hA hB h).1]
    have hadd_map : (A + B).map Complex.ofReal + (S.effectiveSymmError A B h).map Complex.ofReal =
        R_C := by ext i j; simp [R_C, R_h]
    rw [hadd_map]
  have hpow_eq : (S.matStepOp A B h) ^ k = NormedSpace.exp ((t : ℂ) • (R_C + K_C)) := by
    rw [← hH_decomp, ← S.exp_smul_effectiveGenerator hS hA hB h, ← NormedSpace.exp_nsmul]
    congr 1; rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; dsimp [t]
    ext i j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hexp_RC : NormedSpace.exp ((t : ℂ) • R_C) =
      (NormedSpace.exp (t • R_h)).map Complex.ofReal := by
    rw [map_ofReal_exp]; congr 1; ext i j; simp [R_C]
  set u_C : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i ↦ (u₀.ofLp i : ℂ))
  have hu_norm : ‖u_C‖ = ‖u₀‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u_C]
  have him_sub : vecImPart (((S.matStepOp A B h) ^ k) *ᵥ u_C.ofLp) =
      vecImPart (((NormedSpace.exp ((t : ℂ) • (R_C + K_C)) -
        NormedSpace.exp ((t : ℂ) • R_C)) *ᵥ u_C.ofLp)) := by
    rw [hpow_eq]; ext i
    rw [Matrix.sub_mulVec, vecImPart_apply, vecImPart_apply, Pi.sub_apply, Complex.sub_im, hexp_RC]
    have him_zero : (((NormedSpace.exp (t • R_h)).map Complex.ofReal *ᵥ u_C.ofLp) i).im = 0 := by
      simp [u_C, Matrix.mulVec, dotProduct, Complex.im_sum]
    rw [him_zero, sub_zero]
  have hRC_le : ‖R_C‖ ≤ R_max := by
    have hadd_map : R_C = (A + B).map Complex.ofReal +
        (S.effectiveSymmError A B h).map Complex.ofReal := by ext i j; simp [R_C, R_h]
    rw [hadd_map]; refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    exact (hmap_norm_le _).trans (mul_le_mul_of_nonneg_left hsymm_bdd (by positivity))
  have hKC_bound : ‖K_C‖ ≤ (d * c₂' + 1) * h ^ q := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((hmap_norm_le _).trans (mul_le_mul_of_nonneg_left hskew_bound (by positivity))).trans
      (by nlinarith [pow_pos hh_pos q])
  have hKC_le : ‖K_C‖ ≤ K_max := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (hmap_norm_le _).trans (mul_le_mul_of_nonneg_left hskew_bdd (by positivity))
  have hexp_pert := NormedSpace.norm_exp_smul_add_sub_exp_smul_le (t : ℂ) R_C K_C
  rw [Complex.norm_real, Real.norm_of_nonneg ht_nonneg] at hexp_pert
  have hexp_M : Real.exp (t * (‖R_C‖ + ‖K_C‖)) ≤ Real.exp ((T - t₀) * (R_max + K_max)) :=
    Real.exp_le_exp.mpr (mul_le_mul ht_le (add_le_add hRC_le hKC_le)
      (by positivity) (sub_pos.mpr hT).le)
  let Δ := NormedSpace.exp ((t : ℂ) • (R_C + K_C)) - NormedSpace.exp ((t : ℂ) • R_C)
  have hΔ_le : ‖Δ‖ ≤ C * h ^ q := by
    calc ‖Δ‖ ≤ t * Real.exp (t * (‖R_C‖ + ‖K_C‖)) * ‖K_C‖ := hexp_pert
      _ ≤ (T - t₀) * Real.exp ((T - t₀) * (R_max + K_max)) * ((d * c₂' + 1) * h ^ q) := by gcongr
      _ = C * h ^ q := by dsimp [C]; ring
  change ‖vecImPart (((S.matStepOp A B h) ^ k) *ᵥ u_C.ofLp)‖ ≤ C * h ^ q * ‖u₀‖
  rw [him_sub]
  have hvec_le : ‖vecImPart (Δ *ᵥ u_C.ofLp)‖ ≤ ‖Δ‖ * ‖u₀‖ := by
    have h1 := norm_vecImPart_le (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Δ u_C)
    have h2 : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Δ u_C).ofLp = Δ *ᵥ u_C.ofLp := rfl
    rw [h2] at h1
    exact h1.trans ((ContinuousLinearMap.le_opNorm _ _).trans_eq
      (by rw [Matrix.l2_opNorm_toEuclideanCLM, hu_norm]))
  exact hvec_le.trans (mul_le_mul_of_nonneg_right hΔ_le (norm_nonneg u₀))

/-- For an odd-order consistent symmetric-conjugate splitting scheme on real symmetric matrices,
the Euclidean imaginary-part error of the numerical approximation $u_k = (\mathcal{S}_h)^k u_0$
for real initial data $u_0$ is uniformly $\mathcal{O}(h^p)$ across all steps $0 \le k \le N$. -/
theorem SplittingScheme.exists_imPart_bound_of_odd {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (S : SplittingScheme s) (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {t₀ T : ℝ} (hT : t₀ < T)
    {p : ℕ} (hp : Odd p)
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    ∃ C > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (k : ℕ), k ≤ N → ∀ (u₀ : EuclideanSpace ℝ n),
        ‖vecImPart (((S.matStepOp A B (uniformTimeStep t₀ T N)) ^ k) *ᵥ
            fun i ↦ (u₀.ofLp i : ℂ))‖ ≤
          C * (uniformTimeStep t₀ T N) ^ p * ‖u₀‖ :=
  exists_imPart_bound_of_skew_isBigO S hS hA hB hT
    ((S.analyticAt_effectiveSymmError hS hcons hA hB).continuousAt.isBigO_one ℝ)
    (S.effectiveSymmError_and_skewError_isBigO_of_odd hS hcons hA hB hp hord).2

/-- **Even-order imaginary-part superconvergence**: for an even-order consistent
symmetric-conjugate splitting scheme on real symmetric matrices, the Euclidean imaginary-part error
of the numerical approximation $u_k = (\mathcal{S}_h)^k u_0$ for real initial data $u_0$ is
uniformly $\mathcal{O}(h^{p+1})$ (one order higher than the classical solution order $p$) across
all steps $0 \le k \le N$. -/
theorem SplittingScheme.exists_imPart_superconvergence_of_even {s : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (S : SplittingScheme s) (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {t₀ T : ℝ} (hT : t₀ < T)
    {p : ℕ} (hp : Even p)
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    ∃ C > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep t₀ T N ≤ h₀ →
      ∀ (k : ℕ), k ≤ N → ∀ (u₀ : EuclideanSpace ℝ n),
        ‖vecImPart (((S.matStepOp A B (uniformTimeStep t₀ T N)) ^ k) *ᵥ
            fun i ↦ (u₀.ofLp i : ℂ))‖ ≤
          C * (uniformTimeStep t₀ T N) ^ (p + 1) * ‖u₀‖ :=
  exists_imPart_bound_of_skew_isBigO S hS hA hB hT
    ((S.analyticAt_effectiveSymmError hS hcons hA hB).continuousAt.isBigO_one ℝ)
    (S.effectiveSymmError_and_skewError_isBigO_of_even hS hcons hA hB hp hord).2

end ImaginaryPartSuperconvergence

end SpectralTheory

end Papers.arxiv_2401_04196
