module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Near-Field
   Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks", arXiv:2408.01684
   (v1), https://arxiv.org/abs/2408.01684v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01684.DownlinkModel

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# WMMSE Variational Equivalence and Eq. (16a) Analysis for Near-Field SIM-MIMO

This module formalizes the weighted minimum mean-square error (WMMSE) reformulation and
variational equivalence with weighted sum-rate maximization for near-field Stacked Intelligent
Metasurface (SIM)-assisted multi-user MIMO downlink systems, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for `arXiv:2408.01684v1` (Section IV.A through Eq.
(21)).

## Main declarations

* Trace positivity and congruence cancellation via `CFC.sqrt`: `trace_mul_posSemidef_nonneg`,
  `trace_mul_posSemidef_eq_zero_iff`, `conjTranspose_mul_posDef_mul_eq_zero_iff`.
* Optimal linear receive combining and MMSE matrix: `optCombiningFromCov`, `optMseFromCov`,
  `posDef_optMseFromCov`, `optMseFromCov_eq`, `mseMatrixFromCov_eq_opt_add_quad`,
  `posSemidef_mseMatrixFromCov_sub_opt`, `mseMatrixFromCov_eq_optMseFromCov_iff`,
  `trace_mul_optMseFromCov_le`, `trace_mul_mseMatrixFromCov_eq_iff`.
* Optimal auxiliary weight matrix, Woodbury identities, and canonical `Matrix.logDetDiv`
  variational bound: `wmmseUserObjFromCov`, `optWeightFromCov`, `posDef_optWeightFromCov`,
  `inv_add_self_mul_conjTranspose_mul_one_add`, `optMseFromCov_mul_one_add`,
  `one_add_mul_optMseFromCov`, `optWeightFromCov_eq`, `det_optWeightFromCov_eq`,
  `wmmseUserObjFromCov_opt_eq_achievableRate`, `logDetDiv_inv_right_eq`,
  `log_det_sub_trace_add_le`, `eq_inv_of_log_det_sub_trace_add_eq`,
  `wmmseUserObjFromCov_le_achievableRate`, `wmmseUserObjFromCov_eq_achievableRate_iff`.
* System-level WMMSE equivalence and Eq. (16a) unboundedness witness: `userWmmseObj`,
  `weightedWmmseObj`, `userOptCombining`, `userOptMse`, `userOptWeight`, `posDef_userOptMse`,
  `posDef_userOptWeight`, `userWmmseObj_opt_eq_userAchievableRate`,
  `userWmmseObj_le_userAchievableRate`, `weightedWmmseObj_max_eq_weightedSumRate`,
  `wmmseUserObjFromCov_unbounded_below`, `weightedWmmseObj_unbounded_below`.

## Source correspondence

* Section IV.A, Eqs. (16a)–(18): `wmmseUserObjFromCov`, `userWmmseObj`, `weightedWmmseObj`.
* Section IV.A.1, Eq. (19): `optCombiningFromCov`, `optMseFromCov`, `optMseFromCov_eq`,
  `mseMatrixFromCov_eq_opt_add_quad`, `trace_mul_optMseFromCov_le`, `userOptCombining`,
  `userOptMse`.
* Section IV.A.2, Eqs. (20)–(21): `optWeightFromCov`, `optWeightFromCov_eq`,
  `det_optWeightFromCov_eq`, `wmmseUserObjFromCov_opt_eq_achievableRate`,
  `wmmseUserObjFromCov_le_achievableRate`, `weightedWmmseObj_max_eq_weightedSumRate`,
  `userOptWeight`.

## Formalization notes

* In Eqs. (19) and (21) of `arXiv:2408_01684v1`, the displayed desired-signal channel factor omits
  the SIM transfer matrix $\mathbf{G}$, whereas Eqs. (10), (13), and (18) include $\mathbf{G}$
  via $\mathbf{F}_{k,i} = \mathbf{H}_k \mathbf{G} \mathbf{W}_i^1 \mathbf{P}_i$. Parameterizing
  `optCombiningFromCov`, `optMseFromCov`, `optWeightFromCov`, and `wmmseUserObjFromCov` by a
  general desired channel $\mathbf{F}$ covers both the full SIM model and $\mathbf{G} =
  \mathbf{I}_N$.
* In Eq. (16a) (`NearFieldSIM.tex:222`), Problem $(\mathcal{P}2)$
  prints $\min_{\mathbf{Z}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi}} \sum_{i=1}^K \eta_i
  g_i(\mathbf{Z}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi})$ with $g_i = \log|\mathbf{Z}_i| -
  \mathrm{tr}(\mathbf{Z}_i \mathbf{E}_i) + M$. Because $g_i$ is concave in $(\mathbf{Z}_i,
  \mathbf{U}_i)$ and attains its maximum $R_i$ at $(\mathbf{Z}_i^{\mathrm{opt}},
  \mathbf{U}_i^{\mathrm{opt}})$, literal minimization over $\mathbf{Z}_i \succ \mathbf{0}$ is
  unbounded below (`wmmseUserObjFromCov_unbounded_below` and `weightedWmmseObj_unbounded_below`).
-/

public section

namespace Matrix

open scoped ComplexOrder MatrixOrder

/-- Matrix log-determinant divergence (Stein's loss):
$D_{\mathrm{ld}}(A, B) = \mathrm{Re}\,\mathrm{tr}(A B^{-1}) -
\log \mathrm{Re}\,\det(A B^{-1}) - |n|$. -/
noncomputable def logDetDiv {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A B : Matrix n n 𝕜) : ℝ :=
  RCLike.re (A * B⁻¹).trace - Real.log (RCLike.re (A * B⁻¹).det) - (Fintype.card n : ℝ)

private theorem posDef_conj_sqrt_inv {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (CFC.sqrt B⁻¹ * A * CFC.sqrt B⁻¹).PosDef := by
  set S : Matrix n n 𝕜 := CFC.sqrt B⁻¹
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B⁻¹)
  have hSS : S * S = B⁻¹ := CFC.sqrt_mul_sqrt_self B⁻¹ hB.inv.posSemidef.nonneg
  have hS_unit : IsUnit S := by
    have hdet_prod : IsUnit (S.det * S.det) := by
      rw [← Matrix.det_mul, hSS]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hB.inv.isUnit
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet_prod)
  have hS_inj : Function.Injective S.mulVec := by
    intro u v huv
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
    have h1 := congrArg (S⁻¹ *ᵥ ·) huv
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd] using h1
  simpa [hS_psd.isHermitian.eq] using hA.conjTranspose_mul_mul_same hS_inj

private theorem logDetDiv_eq_sum_eigenvalues {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    let hC := posDef_conj_sqrt_inv hA hB
    logDetDiv A B = ∑ i : n, (hC.isHermitian.eigenvalues i -
      Real.log (hC.isHermitian.eigenvalues i) - 1) := by
  intro hC
  set S : Matrix n n 𝕜 := CFC.sqrt B⁻¹
  have hSS : S * S = B⁻¹ := CFC.sqrt_mul_sqrt_self B⁻¹ hB.inv.posSemidef.nonneg
  have htr : (A * B⁻¹).trace = (S * A * S).trace := by
    rw [Matrix.trace_mul_cycle, hSS, Matrix.trace_mul_comm]
  have hdet : (A * B⁻¹).det = (S * A * S).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, mul_comm S.det A.det,
      mul_assoc, ← Matrix.det_mul S S, hSS]
  have htr_re : RCLike.re (A * B⁻¹).trace = ∑ i : n, hC.isHermitian.eigenvalues i := by
    rw [htr, hC.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp [RCLike.ofReal_re]
  have hdet_re : RCLike.re (A * B⁻¹).det = ∏ i : n, hC.isHermitian.eigenvalues i := by
    rw [hdet, hC.isHermitian.det_eq_prod_eigenvalues]
    rw [show (∏ i : n, (hC.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hC.isHermitian.eigenvalues i : ℝ) : 𝕜) by
      simp [map_prod (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal], RCLike.ofReal_re]
  have hlog : Real.log (RCLike.re (A * B⁻¹).det) =
      ∑ i : n, Real.log (hC.isHermitian.eigenvalues i) := by
    rw [hdet_re, Real.log_prod fun i _ ↦ (hC.eigenvalues_pos i).ne']
  rw [logDetDiv, htr_re, hlog]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Decomposition of `Matrix.logDetDiv A B` into trace and difference of log-determinants for
positive definite matrices. -/
theorem PosDef.logDetDiv_eq_sub_log_det {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    logDetDiv A B = RCLike.re (A * B⁻¹).trace -
      (Real.log (RCLike.re A.det) - Real.log (RCLike.re B.det)) - (Fintype.card n : ℝ) := by
  have hdet_eq : ∀ {M : Matrix n n 𝕜} (hM : M.PosDef),
      M.det = (∏ i : n, hM.isHermitian.eigenvalues i : ℝ) := fun hM ↦ by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    simp [map_prod (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal]
  have hAdet : A.det = (RCLike.re A.det : 𝕜) := by rw [hdet_eq hA, RCLike.ofReal_re]
  have hBdet : B.det = (RCLike.re B.det : 𝕜) := by rw [hdet_eq hB, RCLike.ofReal_re]
  have hApos : 0 < RCLike.re A.det := by
    rw [hdet_eq hA, RCLike.ofReal_re]
    exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i
  have hBpos : 0 < RCLike.re B.det := by
    rw [hdet_eq hB, RCLike.ofReal_re]
    exact Finset.prod_pos fun i _ ↦ hB.eigenvalues_pos i
  have hBinv_det : (B⁻¹).det = (((RCLike.re B.det)⁻¹ : ℝ) : 𝕜) := by
    have h1 : B.det * (B⁻¹).det = 1 := by
      rw [← Matrix.det_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit), Matrix.det_one]
    have h2 : (B⁻¹).det = (B.det)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, RCLike.ofReal_inv, ← hBdet]
  have hmul_re : RCLike.re (A * B⁻¹).det = RCLike.re A.det * (RCLike.re B.det)⁻¹ := by
    calc RCLike.re (A * B⁻¹).det
        = RCLike.re (A.det * (B⁻¹).det) := by rw [Matrix.det_mul]
      _ = RCLike.re (((RCLike.re A.det : ℝ) : 𝕜) * (((RCLike.re B.det)⁻¹ : ℝ) : 𝕜)) :=
            congrArg RCLike.re (congrArg₂ (· * ·) hAdet hBinv_det)
      _ = RCLike.re (((RCLike.re A.det * (RCLike.re B.det)⁻¹ : ℝ) : 𝕜)) := by
            rw [RCLike.ofReal_mul]
      _ = RCLike.re A.det * (RCLike.re B.det)⁻¹ := RCLike.ofReal_re _
  rw [logDetDiv, hmul_re, Real.log_mul hApos.ne' (inv_ne_zero hBpos.ne'), Real.log_inv]
  ring

/-- Nonnegativity of `Matrix.logDetDiv A B` for positive definite matrices `A` and `B`. -/
theorem PosDef.logDetDiv_nonneg {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) : 0 ≤ logDetDiv A B := by
  rw [logDetDiv_eq_sum_eigenvalues hA hB]
  exact Finset.sum_nonneg fun i _ ↦ by
    have hle := Real.log_le_sub_one_of_pos ((posDef_conj_sqrt_inv hA hB).eigenvalues_pos i)
    linarith

/-- `Matrix.logDetDiv A B = 0` iff `A = B` for positive definite matrices `A` and `B`. -/
theorem PosDef.logDetDiv_eq_zero_iff {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) : logDetDiv A B = 0 ↔ A = B := by
  constructor
  · intro h0
    rw [logDetDiv_eq_sum_eigenvalues hA hB] at h0
    set hC := posDef_conj_sqrt_inv hA hB
    have hterm : ∀ i ∈ (Finset.univ : Finset n),
        hC.isHermitian.eigenvalues i - Real.log (hC.isHermitian.eigenvalues i) - 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        have hle := Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)
        linarith).mp h0
    have heig1 : ∀ i : n, hC.isHermitian.eigenvalues i = 1 := fun i ↦ by
      have hi := hterm i (Finset.mem_univ i)
      have hpos := hC.eigenvalues_pos i
      have hlog : Real.log (hC.isHermitian.eigenvalues i) = hC.isHermitian.eigenvalues i - 1 := by
        linarith
      by_contra hne
      have hlt : Real.log (hC.isHermitian.eigenvalues i) < hC.isHermitian.eigenvalues i - 1 :=
        Real.log_lt_sub_one_of_pos hpos hne
      linarith
    set S : Matrix n n 𝕜 := CFC.sqrt B⁻¹
    have hC1 : S * A * S = 1 := by
      have hspec := hC.isHermitian.spectral_theorem
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues : n → 𝕜) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [heig1]
        · simp [hij]
      simpa [S, hdiag] using hspec
    have hSS : S * S = B⁻¹ := CFC.sqrt_mul_sqrt_self B⁻¹ hB.inv.posSemidef.nonneg
    have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
    have hS_unit : IsUnit S := by
      have hdet_prod : IsUnit (S.det * S.det) := by
        rw [← Matrix.det_mul, hSS]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hB.inv.isUnit
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet_prod)
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
    have hmul : A * B⁻¹ = 1 := by
      have h1 : S * (A * B⁻¹) = S := by
        calc S * (A * B⁻¹)
            = S * (A * (S * S)) := by rw [hSS]
          _ = (S * A * S) * S := by simp only [Matrix.mul_assoc]
          _ = 1 * S := by rw [hC1]
          _ = S := Matrix.one_mul _
      calc A * B⁻¹ = (S⁻¹ * S) * (A * B⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
        _ = S⁻¹ * (S * (A * B⁻¹)) := by rw [Matrix.mul_assoc]
        _ = S⁻¹ * S := by rw [h1]
        _ = 1 := Matrix.nonsing_inv_mul _ hS_det
    calc A = A * (B⁻¹ * B) := by rw [Matrix.nonsing_inv_mul _ hB_det, Matrix.mul_one]
      _ = (A * B⁻¹) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [hmul, Matrix.one_mul]
  · rintro rfl
    have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
    rw [logDetDiv, Matrix.mul_nonsing_inv _ hA_det, Matrix.trace_one, Matrix.det_one]
    simp

end Matrix

namespace Papers.arxiv_2408_01684

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

private theorem isUnit_det_of_posDef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef) :
    IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

/-! ### Trace Positivity and Congruence Cancellation via `CFC.sqrt` -/

/-- For $\mathbf{Z} \succ \mathbf{0}$ and $\mathbf{A} \succeq \mathbf{0}$,
$\mathrm{Re}\,\mathrm{tr}(\mathbf{Z} \mathbf{A}) \ge 0$. -/
theorem trace_mul_posSemidef_nonneg {M : ℕ} {Z A : Matrix (Fin M) (Fin M) ℂ}
    (hZ : Z.PosDef) (hA : A.PosSemidef) : 0 ≤ ((Z * A).trace).re := by
  classical
  have hR_psd : (CFC.sqrt Z).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Z)
  have hRAR : ((CFC.sqrt Z)ᴴ * A * CFC.sqrt Z).PosSemidef :=
    hA.conjTranspose_mul_mul_same (CFC.sqrt Z)
  have htr : (Z * A).trace = ((CFC.sqrt Z)ᴴ * A * CFC.sqrt Z).trace := by
    rw [hR_psd.isHermitian.eq, hZ.posSemidef.trace_sqrt_mul_mul_sqrt A, Matrix.trace_mul_comm]
  rw [htr]
  exact (RCLike.nonneg_iff.mp hRAR.trace_nonneg).1

/-- For $\mathbf{Z} \succ \mathbf{0}$ and $\mathbf{A} \succeq \mathbf{0}$,
$\mathrm{Re}\,\mathrm{tr}(\mathbf{Z} \mathbf{A}) = 0$ if and only if $\mathbf{A} = \mathbf{0}$. -/
theorem trace_mul_posSemidef_eq_zero_iff {M : ℕ} {Z A : Matrix (Fin M) (Fin M) ℂ}
    (hZ : Z.PosDef) (hA : A.PosSemidef) : ((Z * A).trace).re = 0 ↔ A = 0 := by
  classical
  have hR_psd : (CFC.sqrt Z).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Z)
  have hRAR : ((CFC.sqrt Z)ᴴ * A * CFC.sqrt Z).PosSemidef :=
    hA.conjTranspose_mul_mul_same (CFC.sqrt Z)
  have htr : (Z * A).trace = ((CFC.sqrt Z)ᴴ * A * CFC.sqrt Z).trace := by
    rw [hR_psd.isHermitian.eq, hZ.posSemidef.trace_sqrt_mul_mul_sqrt A, Matrix.trace_mul_comm]
  refine ⟨fun hre ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [htr] at hre
  have him : (((CFC.sqrt Z)ᴴ * A * CFC.sqrt Z).trace).im = 0 :=
    (RCLike.nonneg_iff.mp hRAR.trace_nonneg).2
  have hRAR0 : (CFC.sqrt Z)ᴴ * A * CFC.sqrt Z = 0 :=
    hRAR.trace_eq_zero_iff.mp (Complex.ext hre him)
  rw [hR_psd.isHermitian.eq] at hRAR0
  have hRR : CFC.sqrt Z * CFC.sqrt Z = Z := CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg
  have hZdet : IsUnit Z.det := isUnit_det_of_posDef hZ
  calc
    A = Z⁻¹ * Z * A * (Z * Z⁻¹) := by
      rw [Z.nonsing_inv_mul hZdet, Z.mul_nonsing_inv hZdet, one_mul, mul_one]
    _ = Z⁻¹ * (CFC.sqrt Z * CFC.sqrt Z) * A * ((CFC.sqrt Z * CFC.sqrt Z) * Z⁻¹) := by rw [hRR]
    _ = (Z⁻¹ * CFC.sqrt Z) * (CFC.sqrt Z * A * CFC.sqrt Z) * (CFC.sqrt Z * Z⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hRAR0, mul_zero, zero_mul]

/-- If $\mathbf{S} \succ \mathbf{0}$, then
$\mathbf{\Delta}^{\mathsf{H}} \mathbf{S} \mathbf{\Delta} = \mathbf{0}$ if and only if
$\mathbf{\Delta} = \mathbf{0}$. -/
theorem conjTranspose_mul_posDef_mul_eq_zero_iff {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosDef) (Δ : Matrix (Fin M) (Fin M) ℂ) : Δᴴ * S * Δ = 0 ↔ Δ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have htr : (S * (Δ * Δᴴ)).trace = 0 := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (S * Δ) Δᴴ, ← Matrix.mul_assoc, h, trace_zero]
  have hΔΔ : Δ * Δᴴ = 0 :=
    (trace_mul_posSemidef_eq_zero_iff hS (posSemidef_self_mul_conjTranspose Δ)).mp (by simp [htr])
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp (by simp [hΔΔ])

/-! ### Optimal Receive Combining and MMSE Matrix -/

/-- Optimal MMSE linear combining matrix
$\mathbf{U}_k^{\mathrm{opt}} = (\mathbf{Q} + \mathbf{F} \mathbf{F}^{\mathsf{H}})^{-1}
\mathbf{F}$. -/
noncomputable def optCombiningFromCov {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (Q + F * Fᴴ)⁻¹ * F

/-- Definitional equation for `optCombiningFromCov`. -/
theorem optCombiningFromCov_def {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    optCombiningFromCov Q F = (Q + F * Fᴴ)⁻¹ * F := by rfl

/-- Entrywise evaluation of `optCombiningFromCov`. -/
@[simp, grind =]
theorem optCombiningFromCov_apply {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M) :
    optCombiningFromCov Q F a b = ((Q + F * Fᴴ)⁻¹ * F) a b := by rfl

/-- Minimum mean-square error (MMSE) matrix $\mathbf{E}_k^{\mathrm{opt}} =
\mathbf{E}_k(\mathbf{U}_k^{\mathrm{opt}})$ obtained at $\mathbf{U}_k^{\mathrm{opt}}$. -/
noncomputable def optMseFromCov {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  mseMatrixFromCov Q F (optCombiningFromCov Q F)

/-- Definitional equation for `optMseFromCov`. -/
theorem optMseFromCov_def {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    optMseFromCov Q F = mseMatrixFromCov Q F (optCombiningFromCov Q F) := by rfl

/-- Entrywise evaluation of `optMseFromCov`. -/
@[simp, grind =]
theorem optMseFromCov_apply {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M) :
    optMseFromCov Q F a b =
      ((((optCombiningFromCov Q F)ᴴ * F - 1) * ((optCombiningFromCov Q F)ᴴ * F - 1)ᴴ +
        (optCombiningFromCov Q F)ᴴ * Q * optCombiningFromCov Q F :
          Matrix (Fin M) (Fin M) ℂ) a b) := by
  rw [optMseFromCov_def, mseMatrixFromCov_apply]

/-- Whenever $\mathbf{Q} \succ \mathbf{0}$, the MMSE matrix $\mathbf{E}_k^{\mathrm{opt}}$ is
strictly positive definite. -/
theorem posDef_optMseFromCov {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) : (optMseFromCov Q F).PosDef := by
  rw [optMseFromCov_def]
  exact posDef_mseMatrixFromCov hQ F (optCombiningFromCov Q F)

/-- Closed-form MMSE matrix identity: $\mathbf{E}_k(\mathbf{U}_k^{\mathrm{opt}}) = \mathbf{I}_M -
\mathbf{F}^{\mathsf{H}} (\mathbf{Q} + \mathbf{F} \mathbf{F}^{\mathsf{H}})^{-1} \mathbf{F}$. -/
theorem optMseFromCov_eq {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    optMseFromCov Q F = 1 - Fᴴ * (Q + F * Fᴴ)⁻¹ * F := by
  set S := Q + F * Fᴴ
  have hS : S.PosDef := posDef_add_self_mul_conjTranspose hQ F
  have hS_det : IsUnit S.det := isUnit_det_of_posDef hS
  have hU_H : (optCombiningFromCov Q F)ᴴ = Fᴴ * S⁻¹ := by
    rw [optCombiningFromCov_def, conjTranspose_mul, hS.inv.isHermitian.eq]
  rw [optMseFromCov_def, mseMatrixFromCov_eq_expanded, hU_H, optCombiningFromCov_def]
  change Fᴴ * S⁻¹ * S * (S⁻¹ * F) - Fᴴ * S⁻¹ * F - Fᴴ * (S⁻¹ * F) + 1 = 1 - Fᴴ * S⁻¹ * F
  rw [Matrix.mul_assoc Fᴴ S⁻¹ S, nonsing_inv_mul S hS_det, mul_one, ← Matrix.mul_assoc Fᴴ S⁻¹ F]
  abel

/-- Completion-of-square decomposition for the MSE matrix $\mathbf{E}_k(\mathbf{U}_k)$:
$\mathbf{E}_k(\mathbf{U}_k) = \mathbf{E}_k(\mathbf{U}_k^{\mathrm{opt}}) + (\mathbf{U}_k -
\mathbf{U}_k^{\mathrm{opt}})^{\mathsf{H}} (\mathbf{Q} + \mathbf{F} \mathbf{F}^{\mathsf{H}})
(\mathbf{U}_k - \mathbf{U}_k^{\mathrm{opt}})$. -/
theorem mseMatrixFromCov_eq_opt_add_quad {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    mseMatrixFromCov Q F U_k = optMseFromCov Q F +
      (U_k - optCombiningFromCov Q F)ᴴ * (Q + F * Fᴴ) * (U_k - optCombiningFromCov Q F) := by
  set S := Q + F * Fᴴ
  have hS : S.PosDef := posDef_add_self_mul_conjTranspose hQ F
  have hS_det : IsUnit S.det := isUnit_det_of_posDef hS
  have hU_H : (optCombiningFromCov Q F)ᴴ = Fᴴ * S⁻¹ := by
    rw [optCombiningFromCov_def, conjTranspose_mul, hS.inv.isHermitian.eq]
  rw [mseMatrixFromCov_eq_expanded, optMseFromCov_eq hQ F]
  change U_kᴴ * S * U_k - U_kᴴ * F - Fᴴ * U_k + 1 =
    1 - Fᴴ * S⁻¹ * F + (U_k - optCombiningFromCov Q F)ᴴ * S * (U_k - optCombiningFromCov Q F)
  rw [conjTranspose_sub, hU_H, optCombiningFromCov_def]
  change U_kᴴ * S * U_k - U_kᴴ * F - Fᴴ * U_k + 1 =
    1 - Fᴴ * S⁻¹ * F + (U_kᴴ - Fᴴ * S⁻¹) * S * (U_k - S⁻¹ * F)
  simp only [sub_mul, mul_sub]
  have h1 : U_kᴴ * S * (S⁻¹ * F) = U_kᴴ * F := by
    rw [← Matrix.mul_assoc (U_kᴴ * S) S⁻¹ F, Matrix.mul_assoc U_kᴴ S S⁻¹,
      mul_nonsing_inv S hS_det, mul_one]
  have h2 : Fᴴ * S⁻¹ * S * U_k = Fᴴ * U_k := by
    rw [Matrix.mul_assoc Fᴴ S⁻¹ S, nonsing_inv_mul S hS_det, mul_one]
  have h3 : Fᴴ * S⁻¹ * S * (S⁻¹ * F) = Fᴴ * S⁻¹ * F := by
    rw [Matrix.mul_assoc Fᴴ S⁻¹ S, nonsing_inv_mul S hS_det, mul_one, Matrix.mul_assoc]
  rw [h1, h2, h3]
  abel

/-- Loewner-order optimality of $\mathbf{U}_k^{\mathrm{opt}}$: for every combining matrix
$\mathbf{U}_k$, $\mathbf{E}_k(\mathbf{U}_k) - \mathbf{E}_k(\mathbf{U}_k^{\mathrm{opt}})$ is
positive semidefinite. -/
theorem posSemidef_mseMatrixFromCov_sub_opt {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    (mseMatrixFromCov Q F U_k - optMseFromCov Q F).PosSemidef := by
  rw [mseMatrixFromCov_eq_opt_add_quad hQ F U_k, add_sub_cancel_left]
  exact (posDef_add_self_mul_conjTranspose hQ F).posSemidef.conjTranspose_mul_mul_same _

/-- The MSE matrix $\mathbf{E}_k(\mathbf{U}_k)$ equals the MMSE matrix
$\mathbf{E}_k(\mathbf{U}_k^{\mathrm{opt}})$ if and only if $\mathbf{U}_k =
\mathbf{U}_k^{\mathrm{opt}}$. -/
theorem mseMatrixFromCov_eq_optMseFromCov_iff {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    mseMatrixFromCov Q F U_k = optMseFromCov Q F ↔ U_k = optCombiningFromCov Q F := by
  rw [mseMatrixFromCov_eq_opt_add_quad hQ F U_k, add_eq_left,
    conjTranspose_mul_posDef_mul_eq_zero_iff (posDef_add_self_mul_conjTranspose hQ F),
    sub_eq_zero]

/-- For any positive definite weight matrix $\mathbf{Z}_k \succ \mathbf{0}$, the weighted MSE
trace is minimized uniquely at $\mathbf{U}_k = \mathbf{U}_k^{\mathrm{opt}}$:
$\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_k \mathbf{E}_k(\mathbf{U}_k^{\mathrm{opt}})) \le
\mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_k \mathbf{E}_k(\mathbf{U}_k))$. -/
theorem trace_mul_optMseFromCov_le {M : ℕ} {Q Z_k : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (hZ : Z_k.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    ((Z_k * optMseFromCov Q F).trace).re ≤ ((Z_k * mseMatrixFromCov Q F U_k).trace).re := by
  rw [← sub_nonneg, ← Complex.sub_re, ← trace_sub, ← mul_sub]
  exact trace_mul_posSemidef_nonneg hZ (posSemidef_mseMatrixFromCov_sub_opt hQ F U_k)

/-- For $\mathbf{Z}_k \succ \mathbf{0}$, equality holds in `trace_mul_optMseFromCov_le` if and
only if $\mathbf{U}_k = \mathbf{U}_k^{\mathrm{opt}}$. -/
theorem trace_mul_mseMatrixFromCov_eq_iff {M : ℕ} {Q Z_k : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (hZ : Z_k.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    ((Z_k * mseMatrixFromCov Q F U_k).trace).re = ((Z_k * optMseFromCov Q F).trace).re ↔
      U_k = optCombiningFromCov Q F := by
  rw [← sub_eq_zero, ← Complex.sub_re, ← trace_sub, ← mul_sub,
    trace_mul_posSemidef_eq_zero_iff hZ (posSemidef_mseMatrixFromCov_sub_opt hQ F U_k),
    sub_eq_zero, mseMatrixFromCov_eq_optMseFromCov_iff hQ F U_k]

/-! ### Optimal Weight Matrix, Woodbury Identity, and Canonical `Matrix.logDetDiv` Bound -/

/-- WMMSE user objective function $g_k(\mathbf{Z}_k, \mathbf{U}_k) = \log
\mathrm{Re}\,\det(\mathbf{Z}_k) - \mathrm{Re}\,\mathrm{tr}(\mathbf{Z}_k \mathbf{E}_k) + M$. -/
noncomputable def wmmseUserObjFromCov {M : ℕ} (Q F Z_k U_k : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.log (Z_k.det).re - ((Z_k * mseMatrixFromCov Q F U_k).trace).re + (M : ℝ)

/-- Definitional equation for `wmmseUserObjFromCov`. -/
theorem wmmseUserObjFromCov_def {M : ℕ} (Q F Z_k U_k : Matrix (Fin M) (Fin M) ℂ) :
    wmmseUserObjFromCov Q F Z_k U_k =
      Real.log (Z_k.det).re - ((Z_k * mseMatrixFromCov Q F U_k).trace).re + (M : ℝ) := by
  rfl

/-- Optimal WMMSE auxiliary weight matrix $\mathbf{Z}_k^{\mathrm{opt}} =
(\mathbf{E}_k^{\mathrm{opt}})^{-1}$. -/
noncomputable def optWeightFromCov {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (optMseFromCov Q F)⁻¹

/-- Definitional equation for `optWeightFromCov`. -/
theorem optWeightFromCov_def {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) :
    optWeightFromCov Q F = (optMseFromCov Q F)⁻¹ := by rfl

/-- Entrywise evaluation of `optWeightFromCov`. -/
@[simp, grind =]
theorem optWeightFromCov_apply {M : ℕ} (Q F : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M) :
    optWeightFromCov Q F a b = (optMseFromCov Q F)⁻¹ a b := by rfl

/-- Whenever $\mathbf{Q} \succ \mathbf{0}$, the optimal weight matrix
$\mathbf{Z}_k^{\mathrm{opt}}$ is strictly positive definite. -/
theorem posDef_optWeightFromCov {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) : (optWeightFromCov Q F).PosDef := by
  rw [optWeightFromCov_def]
  exact (posDef_optMseFromCov hQ F).inv

/-- Push-through identity $(\mathbf{Q} + \mathbf{F} \mathbf{F}^{\mathsf{H}})^{-1} \mathbf{F}
(\mathbf{I}_M + \mathbf{F}^{\mathsf{H}} \mathbf{Q}^{-1} \mathbf{F}) = \mathbf{Q}^{-1} \mathbf{F}$
underlying the Woodbury matrix identity. -/
theorem inv_add_self_mul_conjTranspose_mul_one_add {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    (Q + F * Fᴴ)⁻¹ * F * (1 + Fᴴ * Q⁻¹ * F) = Q⁻¹ * F := by
  have hQ_det : IsUnit Q.det := isUnit_det_of_posDef hQ
  have hS_det : IsUnit (Q + F * Fᴴ).det :=
    isUnit_det_of_posDef (posDef_add_self_mul_conjTranspose hQ F)
  have hmul : (Q + F * Fᴴ) * (Q⁻¹ * F) = F * (1 + Fᴴ * Q⁻¹ * F) := by
    calc
      (Q + F * Fᴴ) * (Q⁻¹ * F) = (Q * Q⁻¹) * F + F * (Fᴴ * Q⁻¹ * F) := by
        simp only [add_mul, Matrix.mul_assoc]
      _ = F * (1 + Fᴴ * Q⁻¹ * F) := by
        rw [mul_nonsing_inv Q hQ_det, one_mul, mul_add, mul_one]
  calc
    (Q + F * Fᴴ)⁻¹ * F * (1 + Fᴴ * Q⁻¹ * F)
        = (Q + F * Fᴴ)⁻¹ * (F * (1 + Fᴴ * Q⁻¹ * F)) := by rw [Matrix.mul_assoc]
    _ = (Q + F * Fᴴ)⁻¹ * ((Q + F * Fᴴ) * (Q⁻¹ * F)) := by rw [← hmul]
    _ = Q⁻¹ * F := nonsing_inv_mul_cancel_left (Q + F * Fᴴ) (Q⁻¹ * F) hS_det

/-- Right inverse Woodbury identity for the MMSE matrix: $\mathbf{E}_k^{\mathrm{opt}}
(\mathbf{I}_M + \mathbf{F}^{\mathsf{H}} \mathbf{Q}^{-1} \mathbf{F}) = \mathbf{I}_M$. -/
theorem optMseFromCov_mul_one_add {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    optMseFromCov Q F * (1 + Fᴴ * Q⁻¹ * F) = 1 := by
  rw [optMseFromCov_eq hQ F, sub_mul, one_mul]
  have hpush : Fᴴ * (Q + F * Fᴴ)⁻¹ * F * (1 + Fᴴ * Q⁻¹ * F) = Fᴴ * Q⁻¹ * F := by
    calc
      Fᴴ * (Q + F * Fᴴ)⁻¹ * F * (1 + Fᴴ * Q⁻¹ * F)
          = Fᴴ * ((Q + F * Fᴴ)⁻¹ * F * (1 + Fᴴ * Q⁻¹ * F)) := by
            simp only [Matrix.mul_assoc]
      _ = Fᴴ * (Q⁻¹ * F) := by rw [inv_add_self_mul_conjTranspose_mul_one_add hQ F]
      _ = Fᴴ * Q⁻¹ * F := by rw [Matrix.mul_assoc]
  rw [hpush, add_sub_cancel_right]

/-- Left inverse Woodbury identity for the MMSE matrix: $(\mathbf{I}_M + \mathbf{F}^{\mathsf{H}}
\mathbf{Q}^{-1} \mathbf{F}) \mathbf{E}_k^{\mathrm{opt}} = \mathbf{I}_M$. -/
theorem one_add_mul_optMseFromCov {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    (1 + Fᴴ * Q⁻¹ * F) * optMseFromCov Q F = 1 :=
  mul_eq_one_comm.mp (optMseFromCov_mul_one_add hQ F)

/-- Woodbury matrix inversion identity for the optimal WMMSE weight matrix:
$\mathbf{Z}_k^{\mathrm{opt}} = (\mathbf{E}_k^{\mathrm{opt}})^{-1} = \mathbf{I}_M +
\mathbf{F}^{\mathsf{H}} \mathbf{Q}^{-1} \mathbf{F}$. -/
theorem optWeightFromCov_eq {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    optWeightFromCov Q F = 1 + Fᴴ * Q⁻¹ * F := by
  have hE_det : IsUnit (optMseFromCov Q F).det := isUnit_det_of_posDef (posDef_optMseFromCov hQ F)
  calc
    optWeightFromCov Q F = 1 * (optMseFromCov Q F)⁻¹ := by rw [optWeightFromCov_def, one_mul]
    _ = ((1 + Fᴴ * Q⁻¹ * F) * optMseFromCov Q F) * (optMseFromCov Q F)⁻¹ := by
      rw [one_add_mul_optMseFromCov hQ F]
    _ = 1 + Fᴴ * Q⁻¹ * F :=
      mul_nonsing_inv_cancel_right (optMseFromCov Q F) (1 + Fᴴ * Q⁻¹ * F) hE_det

/-- Weinstein-Aronszajn / Sylvester determinant identity for the optimal weight matrix:
$\det(\mathbf{Z}_k^{\mathrm{opt}}) = \det(\mathbf{I}_M + \mathbf{F}^{\mathsf{H}} \mathbf{Q}^{-1}
\mathbf{F}) = \det(\mathbf{I}_M + \mathbf{F} \mathbf{F}^{\mathsf{H}} \mathbf{Q}^{-1})$. -/
theorem det_optWeightFromCov_eq {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    (optWeightFromCov Q F).det = (1 + F * Fᴴ * Q⁻¹).det := by
  rw [optWeightFromCov_eq hQ F, det_one_add_mul_comm (Fᴴ * Q⁻¹) F, ← Matrix.mul_assoc]

/-- Evaluating the WMMSE user objective $g_k$ at the optimal pair $(\mathbf{Z}_k^{\mathrm{opt}},
\mathbf{U}_k^{\mathrm{opt}})$ recovers the achievable rate:
$g_k(\mathbf{Z}_k^{\mathrm{opt}}, \mathbf{U}_k^{\mathrm{opt}}) =
\log \mathrm{Re}\,\det((\mathbf{E}_k^{\mathrm{opt}})^{-1}) = R(\mathbf{Q}, \mathbf{F})$. -/
theorem wmmseUserObjFromCov_opt_eq_achievableRate {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (F : Matrix (Fin M) (Fin M) ℂ) :
    wmmseUserObjFromCov Q F (optWeightFromCov Q F) (optCombiningFromCov Q F) =
      achievableRateFromCov Q F := by
  have hE_det : IsUnit (optMseFromCov Q F).det := isUnit_det_of_posDef (posDef_optMseFromCov hQ F)
  rw [wmmseUserObjFromCov_def, achievableRateFromCov_def, ← optMseFromCov_def,
    optWeightFromCov_def, nonsing_inv_mul (optMseFromCov Q F) hE_det, trace_one, Fintype.card_fin,
    Complex.natCast_re, sub_add_cancel, ← optWeightFromCov_def, det_optWeightFromCov_eq hQ F]

/-- Bridge between the canonical matrix log-determinant divergence `Matrix.logDetDiv` and the
WMMSE weight-vs-MSE variational gap for positive definite matrices $\mathbf{E}, \mathbf{Z} \succ
\mathbf{0}$. -/
theorem logDetDiv_inv_right_eq {M : ℕ} {E Z : Matrix (Fin M) (Fin M) ℂ}
    (hE : E.PosDef) (hZ : Z.PosDef) :
    Matrix.logDetDiv Z E⁻¹ =
      Real.log (E⁻¹.det).re - (Real.log (Z.det).re - ((Z * E).trace).re + (M : ℝ)) := by
  have hE_det : IsUnit E.det := isUnit_det_of_posDef hE
  rw [hZ.logDetDiv_eq_sub_log_det hE.inv, E.nonsing_inv_nonsing_inv hE_det, Fintype.card_fin]
  simp only [RCLike.re_eq_complex_re]
  ring

/-- Fundamental log-determinant variational inequality for positive definite matrices: for all
$\mathbf{E} \succ \mathbf{0}$ and $\mathbf{Z} \succ \mathbf{0}$,
$\log \mathrm{Re}\,\det(\mathbf{Z}) - \mathrm{Re}\,\mathrm{tr}(\mathbf{Z} \mathbf{E}) + M \le
\log \mathrm{Re}\,\det(\mathbf{E}^{-1})$. -/
theorem log_det_sub_trace_add_le {M : ℕ} {E Z : Matrix (Fin M) (Fin M) ℂ}
    (hE : E.PosDef) (hZ : Z.PosDef) :
    Real.log (Z.det).re - ((Z * E).trace).re + (M : ℝ) ≤ Real.log (E⁻¹.det).re := by
  linarith [hZ.logDetDiv_nonneg hE.inv, logDetDiv_inv_right_eq hE hZ]

/-- Equality holds in `log_det_sub_trace_add_le` if and only if $\mathbf{Z} = \mathbf{E}^{-1}$. -/
theorem eq_inv_of_log_det_sub_trace_add_eq {M : ℕ} {E Z : Matrix (Fin M) (Fin M) ℂ}
    (hE : E.PosDef) (hZ : Z.PosDef)
    (heq : Real.log (Z.det).re - ((Z * E).trace).re + (M : ℝ) = Real.log (E⁻¹.det).re) :
    Z = E⁻¹ := by
  have hdiv : Matrix.logDetDiv Z E⁻¹ = 0 := by
    rw [logDetDiv_inv_right_eq hE hZ, heq, sub_self]
  exact (hZ.logDetDiv_eq_zero_iff hE.inv).mp hdiv

/-- Joint WMMSE variational inequality: for any positive definite interference-plus-noise
covariance $\mathbf{Q} \succ \mathbf{0}$, any desired channel $\mathbf{F}$, any weight matrix
$\mathbf{Z}_k \succ \mathbf{0}$, and any linear combining matrix $\mathbf{U}_k$,
$g_k(\mathbf{Z}_k, \mathbf{U}_k) \le R(\mathbf{Q}, \mathbf{F})$. -/
theorem wmmseUserObjFromCov_le_achievableRate {M : ℕ} {Q Z_k : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (hZ : Z_k.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    wmmseUserObjFromCov Q F Z_k U_k ≤ achievableRateFromCov Q F := by
  calc
    wmmseUserObjFromCov Q F Z_k U_k
        = Real.log (Z_k.det).re - ((Z_k * mseMatrixFromCov Q F U_k).trace).re + (M : ℝ) := by
          rw [wmmseUserObjFromCov_def]
    _ ≤ Real.log (Z_k.det).re - ((Z_k * optMseFromCov Q F).trace).re + (M : ℝ) := by
          linarith [trace_mul_optMseFromCov_le hQ hZ F U_k]
    _ ≤ Real.log ((optMseFromCov Q F)⁻¹.det).re :=
          log_det_sub_trace_add_le (posDef_optMseFromCov hQ F) hZ
    _ = achievableRateFromCov Q F := by
          rw [← optWeightFromCov_def, det_optWeightFromCov_eq hQ F, achievableRateFromCov_def]

/-- Characterization of equality in the joint WMMSE variational bound: for
$\mathbf{Q} \succ \mathbf{0}$ and $\mathbf{Z}_k \succ \mathbf{0}$,
$g_k(\mathbf{Z}_k, \mathbf{U}_k) = R(\mathbf{Q}, \mathbf{F})$ if and only if
$\mathbf{U}_k = \mathbf{U}_k^{\mathrm{opt}}$ and $\mathbf{Z}_k = \mathbf{Z}_k^{\mathrm{opt}}$. -/
theorem wmmseUserObjFromCov_eq_achievableRate_iff {M : ℕ} {Q Z_k : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosDef) (hZ : Z_k.PosDef) (F U_k : Matrix (Fin M) (Fin M) ℂ) :
    wmmseUserObjFromCov Q F Z_k U_k = achievableRateFromCov Q F ↔
      U_k = optCombiningFromCov Q F ∧ Z_k = optWeightFromCov Q F := by
  refine ⟨fun heq ↦ ?_, fun ⟨hU, hZ_eq⟩ ↦ ?_⟩
  · have htr_le := trace_mul_optMseFromCov_le hQ hZ F U_k
    have hlog_le := log_det_sub_trace_add_le (posDef_optMseFromCov hQ F) hZ
    have hrate : Real.log ((optMseFromCov Q F)⁻¹.det).re = achievableRateFromCov Q F := by
      rw [← optWeightFromCov_def, det_optWeightFromCov_eq hQ F, achievableRateFromCov_def]
    rw [wmmseUserObjFromCov_def] at heq
    have htr_eq : ((Z_k * mseMatrixFromCov Q F U_k).trace).re =
        ((Z_k * optMseFromCov Q F).trace).re := by linarith
    have hlog_eq : Real.log (Z_k.det).re - ((Z_k * optMseFromCov Q F).trace).re + (M : ℝ) =
        Real.log ((optMseFromCov Q F)⁻¹.det).re := by linarith
    exact ⟨(trace_mul_mseMatrixFromCov_eq_iff hQ hZ F U_k).mp htr_eq,
      eq_inv_of_log_det_sub_trace_add_eq (posDef_optMseFromCov hQ F) hZ hlog_eq⟩
  · rw [hU, hZ_eq, wmmseUserObjFromCov_opt_eq_achievableRate hQ F]

/-! ### System-Level WMMSE Equivalence and Eq. (16a) Unboundedness Analysis -/

/-- System-level WMMSE objective $g_k(\mathbf{Z}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi})$ for
user $k$. -/
noncomputable def userWmmseObj {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : ℝ :=
  wmmseUserObjFromCov (interferenceNoiseCov (H k) G W1 P σ k)
    (effectiveUserChannel (H k) G (W1 k) (P k)) (Z k) (U k)

/-- Definitional equation for `userWmmseObj`. -/
theorem userWmmseObj_def {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ)
    (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K) :
    userWmmseObj H G W1 P σ Z U k =
      wmmseUserObjFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) (Z k) (U k) := by
  rfl

/-- Weighted WMMSE objective $\sum_{k=1}^K \eta_k g_k(\mathbf{Z}, \mathbf{U}, \mathbf{P},
\mathbf{\Phi})$. -/
noncomputable def weightedWmmseObj {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ k : Fin K, η k * userWmmseObj H G W1 P σ Z U k

/-- Definitional equation for `weightedWmmseObj`. -/
theorem weightedWmmseObj_def {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (σ : ℝ) (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    weightedWmmseObj η H G W1 P σ Z U =
      ∑ k : Fin K, η k * userWmmseObj H G W1 P σ Z U k := by
  rfl

/-- Optimal receive combining matrix $\mathbf{U}_k^{\mathrm{opt}}$ for user $k$ in the
SIM-assisted downlink system. -/
noncomputable def userOptCombining {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    Matrix (Fin M) (Fin M) ℂ :=
  optCombiningFromCov (interferenceNoiseCov (H k) G W1 P σ k)
    (effectiveUserChannel (H k) G (W1 k) (P k))

/-- Definitional equation for `userOptCombining`. -/
theorem userOptCombining_def {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    userOptCombining H G W1 P σ k =
      optCombiningFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) := by
  rfl

/-- Entrywise evaluation of `userOptCombining`. -/
@[simp, grind =]
theorem userOptCombining_apply {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) (a b : Fin M) :
    userOptCombining H G W1 P σ k a b =
      ((interferenceNoiseCov (H k) G W1 P σ k +
          effectiveUserChannel (H k) G (W1 k) (P k) *
            (effectiveUserChannel (H k) G (W1 k) (P k))ᴴ)⁻¹ *
        effectiveUserChannel (H k) G (W1 k) (P k)) a b := by
  rw [userOptCombining_def, optCombiningFromCov_apply]

/-- Optimal MMSE matrix $\mathbf{E}_k^{\mathrm{opt}}$ for user $k$ in the SIM-assisted downlink
system. -/
noncomputable def userOptMse {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    Matrix (Fin M) (Fin M) ℂ :=
  optMseFromCov (interferenceNoiseCov (H k) G W1 P σ k)
    (effectiveUserChannel (H k) G (W1 k) (P k))

/-- Definitional equation for `userOptMse`. -/
theorem userOptMse_def {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    userOptMse H G W1 P σ k =
      optMseFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) := by
  rfl

/-- Entrywise evaluation of `userOptMse`. -/
@[simp, grind =]
theorem userOptMse_apply {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) (a b : Fin M) :
    userOptMse H G W1 P σ k a b =
      ((((userOptCombining H G W1 P σ k)ᴴ * effectiveUserChannel (H k) G (W1 k) (P k) - 1) *
          ((userOptCombining H G W1 P σ k)ᴴ * effectiveUserChannel (H k) G (W1 k) (P k) - 1)ᴴ +
        (userOptCombining H G W1 P σ k)ᴴ * interferenceNoiseCov (H k) G W1 P σ k *
          userOptCombining H G W1 P σ k : Matrix (Fin M) (Fin M) ℂ) a b) := by
  rw [userOptMse_def, optMseFromCov_apply, userOptCombining_def]

/-- Optimal auxiliary weight matrix $\mathbf{Z}_k^{\mathrm{opt}} =
(\mathbf{E}_k^{\mathrm{opt}})^{-1}$ for user $k$ in the SIM-assisted downlink system. -/
noncomputable def userOptWeight {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    Matrix (Fin M) (Fin M) ℂ :=
  optWeightFromCov (interferenceNoiseCov (H k) G W1 P σ k)
    (effectiveUserChannel (H k) G (W1 k) (P k))

/-- Definitional equation for `userOptWeight`. -/
theorem userOptWeight_def {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) :
    userOptWeight H G W1 P σ k =
      optWeightFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) := by
  rfl

/-- Entrywise evaluation of `userOptWeight`. -/
@[simp, grind =]
theorem userOptWeight_apply {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) (σ : ℝ) (k : Fin K) (a b : Fin M) :
    userOptWeight H G W1 P σ k a b = (userOptMse H G W1 P σ k)⁻¹ a b := by
  rw [userOptWeight_def, optWeightFromCov_apply, userOptMse_def]

/-- Whenever $\sigma > 0$, each user's optimal MMSE matrix `userOptMse` is strictly positive
definite. -/
theorem posDef_userOptMse {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    (userOptMse H G W1 P σ k).PosDef := by
  rw [userOptMse_def]
  exact posDef_optMseFromCov (posDef_interferenceNoiseCov (H k) G W1 P k hσ) _

/-- Whenever $\sigma > 0$, each user's optimal weight matrix `userOptWeight` is strictly positive
definite. -/
theorem posDef_userOptWeight {K M N : ℕ} (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P : Fin K → Matrix (Fin M) (Fin M) ℂ) {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    (userOptWeight H G W1 P σ k).PosDef := by
  rw [userOptWeight_def]
  exact posDef_optWeightFromCov (posDef_interferenceNoiseCov (H k) G W1 P k hσ) _

/-- For $\sigma > 0$, substituting $(\mathbf{Z}^{\mathrm{opt}}, \mathbf{U}^{\mathrm{opt}})$ into
`userWmmseObj` yields `userAchievableRate` for every user $k$. -/
theorem userWmmseObj_opt_eq_userAchievableRate {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (k : Fin K) :
    userWmmseObj H G W1 P σ (userOptWeight H G W1 P σ) (userOptCombining H G W1 P σ) k =
      userAchievableRate H G W1 P σ k := by
  rw [userWmmseObj_def, userOptWeight_def, userOptCombining_def, userAchievableRate_def]
  exact wmmseUserObjFromCov_opt_eq_achievableRate
    (posDef_interferenceNoiseCov (H k) G W1 P k hσ) _

/-- For $\sigma > 0$ and $\mathbf{Z}_k \succ \mathbf{0}$, `userWmmseObj` is bounded above by
`userAchievableRate`. -/
theorem userWmmseObj_le_userAchievableRate {K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (Z U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin K)
    (hZ : (Z k).PosDef) :
    userWmmseObj H G W1 P σ Z U k ≤ userAchievableRate H G W1 P σ k := by
  rw [userWmmseObj_def, userAchievableRate_def]
  exact wmmseUserObjFromCov_le_achievableRate
    (posDef_interferenceNoiseCov (H k) G W1 P k hσ) hZ _ _

/-- Equivalence between the weighted sum-rate objective and the maximum over
$(\mathbf{Z}, \mathbf{U})$ of the weighted WMMSE objective: for any $\sigma > 0$ and access
priorities $\eta_k \ge 0$,
$\sum_{k=1}^K \eta_k g_k(\mathbf{Z}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi}) \le
\sum_{k=1}^K \eta_k R_k(\mathbf{P}, \mathbf{\Phi})$ for all $\mathbf{Z}_k \succ \mathbf{0}$
and $\mathbf{U}_k$, with equality achieved at
$(\mathbf{Z}_k^{\mathrm{opt}}, \mathbf{U}_k^{\mathrm{opt}})$. -/
theorem weightedWmmseObj_max_eq_weightedSumRate {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (P : Fin K → Matrix (Fin M) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k) :
    (∀ Z U : Fin K → Matrix (Fin M) (Fin M) ℂ, (∀ k, (Z k).PosDef) →
      weightedWmmseObj η H G W1 P σ Z U ≤ weightedSumRate η H G W1 P σ) ∧
    (∀ k, (userOptWeight H G W1 P σ k).PosDef) ∧
    weightedWmmseObj η H G W1 P σ (userOptWeight H G W1 P σ) (userOptCombining H G W1 P σ) =
      weightedSumRate η H G W1 P σ := by
  refine ⟨fun Z U hZ ↦ ?_, fun k ↦ posDef_userOptWeight H G W1 P hσ k, ?_⟩
  · rw [weightedWmmseObj_def, weightedSumRate_def]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hη k)
    exact userWmmseObj_le_userAchievableRate H G W1 P hσ Z U k (hZ k)
  · rw [weightedWmmseObj_def, weightedSumRate_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userWmmseObj_opt_eq_userAchievableRate H G W1 P hσ k]

/-- Global solution equivalence between Problem $(\mathcal{P}1)$ (`weightedSumRate` maximization
over $(\mathbf{G}, \mathbf{P}) \in S_G \times S_P$) and the maximization-sense WMMSE
reformulation $(\mathcal{P}2)$ (`weightedWmmseObj` maximization over positive definite
$\mathbf{Z}_k \succ \mathbf{0}$, $\mathbf{U}$, and $(\mathbf{G}, \mathbf{P}) \in S_G \times
S_P$). -/
theorem isMaxOn_weightedSumRate_iff_isMaxOn_weightedWmmseObj {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    (S_G : Set (Matrix (Fin N) (Fin N) ℂ)) (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    {G_star : Matrix (Fin N) (Fin N) ℂ} {P_star : Fin K → Matrix (Fin M) (Fin M) ℂ} :
    IsMaxOn (fun gp : Matrix (Fin N) (Fin N) ℂ × (Fin K → Matrix (Fin M) (Fin M) ℂ) ↦
        weightedSumRate η H gp.1 W1 gp.2 σ) (S_G ×ˢ S_P) (G_star, P_star) ↔
      IsMaxOn
        (fun q : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → Matrix (Fin M) (Fin M) ℂ) ×
            Matrix (Fin N) (Fin N) ℂ × (Fin K → Matrix (Fin M) (Fin M) ℂ) ↦
          weightedWmmseObj η H q.2.2.1 W1 q.2.2.2 σ q.1 q.2.1)
        ({Z | ∀ k, (Z k).PosDef} ×ˢ Set.univ ×ˢ S_G ×ˢ S_P)
        (userOptWeight H G_star W1 P_star σ, userOptCombining H G_star W1 P_star σ,
          G_star, P_star) := by
  have hstar_eq :
      weightedWmmseObj η H G_star W1 P_star σ (userOptWeight H G_star W1 P_star σ)
          (userOptCombining H G_star W1 P_star σ) =
        weightedSumRate η H G_star W1 P_star σ :=
    (weightedWmmseObj_max_eq_weightedSumRate η H G_star W1 P_star hσ hη).2.2
  constructor
  · intro hmax q hq
    rcases q with ⟨Z, U, G, P⟩
    rcases hq with ⟨hZ, -, hGq, hPq⟩
    have h1 := (weightedWmmseObj_max_eq_weightedSumRate η H G W1 P hσ hη).1 Z U hZ
    have h2 := hmax ⟨hGq, hPq⟩
    exact h1.trans (h2.trans_eq hstar_eq.symm)
  · intro hmax gp hgp
    rcases gp with ⟨G, P⟩
    rcases hgp with ⟨hGq, hPq⟩
    have hopt := weightedWmmseObj_max_eq_weightedSumRate η H G W1 P hσ hη
    have hmem :
        (userOptWeight H G W1 P σ, userOptCombining H G W1 P σ, G, P) ∈
          ({Z | ∀ k, (Z k).PosDef} ×ˢ Set.univ ×ˢ S_G ×ˢ S_P) :=
      ⟨hopt.2.1, Set.mem_univ _, hGq, hPq⟩
    have h1 := hmax hmem
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    exact hopt.2.2.symm.trans_le (h1.trans_eq hstar_eq)

/-- Any global maximizer $(\mathbf{Z}^*, \mathbf{U}^*, \mathbf{G}^*, \mathbf{P}^*)$ of
`weightedWmmseObj` over $\{ \mathbf{Z}_k \succ \mathbf{0} \} \times \mathcal{U} \times S_G
\times S_P$ projects to a global maximizer $(\mathbf{G}^*, \mathbf{P}^*)$ of `weightedSumRate`
over $S_G \times S_P$ achieving the exact same optimal objective value. -/
theorem isMaxOn_weightedSumRate_of_isMaxOn_weightedWmmseObj {K M N : ℕ} (η : Fin K → ℝ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hη : ∀ k, 0 ≤ η k)
    (S_G : Set (Matrix (Fin N) (Fin N) ℂ)) (S_P : Set (Fin K → Matrix (Fin M) (Fin M) ℂ))
    {Z_star U_star : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {G_star : Matrix (Fin N) (Fin N) ℂ} {P_star : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hZ : ∀ k, (Z_star k).PosDef) (hG : G_star ∈ S_G) (hP : P_star ∈ S_P)
    (hmax : IsMaxOn
      (fun q : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → Matrix (Fin M) (Fin M) ℂ) ×
          Matrix (Fin N) (Fin N) ℂ × (Fin K → Matrix (Fin M) (Fin M) ℂ) ↦
        weightedWmmseObj η H q.2.2.1 W1 q.2.2.2 σ q.1 q.2.1)
      ({Z | ∀ k, (Z k).PosDef} ×ˢ Set.univ ×ˢ S_G ×ˢ S_P) (Z_star, U_star, G_star, P_star)) :
    IsMaxOn (fun gp : Matrix (Fin N) (Fin N) ℂ × (Fin K → Matrix (Fin M) (Fin M) ℂ) ↦
        weightedSumRate η H gp.1 W1 gp.2 σ) (S_G ×ˢ S_P) (G_star, P_star) ∧
      weightedWmmseObj η H G_star W1 P_star σ Z_star U_star =
        weightedSumRate η H G_star W1 P_star σ := by
  have hopt := weightedWmmseObj_max_eq_weightedSumRate η H G_star W1 P_star hσ hη
  have hle1 : weightedWmmseObj η H G_star W1 P_star σ Z_star U_star ≤
      weightedSumRate η H G_star W1 P_star σ := hopt.1 Z_star U_star hZ
  have hle2 : weightedSumRate η H G_star W1 P_star σ ≤
      weightedWmmseObj η H G_star W1 P_star σ Z_star U_star := by
    have hmem :
        (userOptWeight H G_star W1 P_star σ, userOptCombining H G_star W1 P_star σ,
          G_star, P_star) ∈ ({Z | ∀ k, (Z k).PosDef} ×ˢ Set.univ ×ˢ S_G ×ˢ S_P) :=
      ⟨hopt.2.1, Set.mem_univ _, hG, hP⟩
    have hm := hmax hmem
    simp only [Set.mem_ofPred_eq] at hm
    exact hopt.2.2.symm.trans_le hm
  have heq : weightedWmmseObj η H G_star W1 P_star σ Z_star U_star =
      weightedSumRate η H G_star W1 P_star σ := le_antisymm hle1 hle2
  refine ⟨fun gp hgp ↦ ?_, heq⟩
  rcases gp with ⟨G, P⟩
  rcases hgp with ⟨hGq, hPq⟩
  have hopt_gp := weightedWmmseObj_max_eq_weightedSumRate η H G W1 P hσ hη
  have hmem : (userOptWeight H G W1 P σ, userOptCombining H G W1 P σ, G, P) ∈
      ({Z | ∀ k, (Z k).PosDef} ×ˢ Set.univ ×ˢ S_G ×ˢ S_P) :=
    ⟨hopt_gp.2.1, Set.mem_univ _, hGq, hPq⟩
  have hm := hmax hmem
  simp only [Set.mem_ofPred_eq] at hm ⊢
  exact hopt_gp.2.2.symm.trans_le (hm.trans_eq heq)

/-- Unboundedness witness for the printed minimization sense: for any nonzero antenna count
$M \ge 1$, covariance $\mathbf{Q}$, desired channel $\mathbf{F}$, combining matrix
$\mathbf{U}_k$, and real threshold $B$, there exists a strictly positive definite weight matrix
$\mathbf{Z}_k \succ \mathbf{0}$ such that $g_k(\mathbf{Z}_k, \mathbf{U}_k) < B$, proving that
minimizing the WMMSE user objective over $\mathbf{Z}_k \succ \mathbf{0}$ is unbounded below. -/
theorem wmmseUserObjFromCov_unbounded_below {M : ℕ} [NeZero M]
    (Q F U_k : Matrix (Fin M) (Fin M) ℂ) (B : ℝ) :
    ∃ Z_k : Matrix (Fin M) (Fin M) ℂ, Z_k.PosDef ∧ wmmseUserObjFromCov Q F Z_k U_k < B := by
  let E := mseMatrixFromCov Q F U_k
  let trE : ℝ := (E.trace).re
  let c : ℝ := max 0 (-trE)
  let t : ℝ := Real.exp (min 0 ((B - (M : ℝ) - c - 1) / (M : ℝ)))
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_le_one : t ≤ 1 := Real.exp_le_one_iff.mpr (min_le_left _ _)
  let Z_k : Matrix (Fin M) (Fin M) ℂ := t • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hZ_pos : Z_k.PosDef := Matrix.PosDef.one.smul ht_pos
  have hsmul : Z_k = ((t : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    ext i j; simp [Z_k, Complex.real_smul]
  have hZ_det : (Z_k.det).re = t ^ M := by
    rw [hsmul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hZ_tr : ((Z_k * E).trace).re = t * trE := by
    have hmul : Z_k * E = (t : ℂ) • E := by
      rw [hsmul, smul_mul_assoc, one_mul]
    rw [hmul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog : (M : ℝ) * Real.log t ≤ B - (M : ℝ) - c - 1 := by
    rw [Real.log_exp]
    have hmin : min 0 ((B - (M : ℝ) - c - 1) / (M : ℝ)) ≤ (B - (M : ℝ) - c - 1) / (M : ℝ) :=
      min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hmin hM_pos.le
    rwa [mul_div_cancel₀ _ hM_pos.ne'] at hmul
  have htr_bound : -(t * trE) ≤ c := by
    have hc_ge : -trE ≤ c := le_max_right _ _
    have hc_nn : 0 ≤ c := le_max_left _ _
    calc
      -(t * trE) = t * (-trE) := by ring
      _ ≤ t * c := mul_le_mul_of_nonneg_left hc_ge ht_pos.le
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right ht_le_one hc_nn
      _ = c := one_mul c
  refine ⟨Z_k, hZ_pos, ?_⟩
  rw [wmmseUserObjFromCov_def, hZ_det, hZ_tr, Real.log_pow]
  linarith

/-- System-level unboundedness witness for the printed minimization sense: for non-negative user
weights $\eta_k \ge 0$ with at least one $\eta_{k_0} > 0$, $M \ge 1$, and $P_{\max} \ge 0$, the
weighted WMMSE objective $\sum_{k=1}^K \eta_k g_k$ is unbounded below over feasible allocations
$(\mathbf{Z}, \mathbf{U}, \mathbf{P})$ satisfying $\mathbf{Z}_k \succ \mathbf{0}$ and the
total transmit power constraint. -/
theorem weightedWmmseObj_unbounded_below {K M N : ℕ} [NeZero M] (η : Fin K → ℝ)
    (hη_nn : ∀ k, 0 ≤ η k) (hη_pos : ∃ k₀, 0 < η k₀)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (W1 : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ P_max : ℝ) (hP_max : 0 ≤ P_max) (B : ℝ) :
    ∃ Z U P : Fin K → Matrix (Fin M) (Fin M) ℂ,
      (∀ k, (Z k).PosDef) ∧ SatisfiesPowerConstraint P P_max ∧
        weightedWmmseObj η H G W1 P σ Z U < B := by
  classical
  obtain ⟨k₀, hk₀⟩ := hη_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let t : ℝ := Real.exp (B / (η k₀ * (M : ℝ)) - 2)
  have ht_pos : 0 < t := Real.exp_pos _
  let P : Fin K → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ 0
  let U : Fin K → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ 0
  let Z : Fin K → Matrix (Fin M) (Fin M) ℂ := fun _ ↦ t • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hZ_pd : ∀ k, (Z k).PosDef := fun _ ↦ Matrix.PosDef.one.smul ht_pos
  have hP_feas : SatisfiesPowerConstraint P P_max := by
    rw [satisfiesPowerConstraint_iff]
    simpa [P] using hP_max
  have hsmul : t • (1 : Matrix (Fin M) (Fin M) ℂ) =
      ((t : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    ext i j; simp [Complex.real_smul]
  have hZ_det : ((t • (1 : Matrix (Fin M) (Fin M) ℂ)).det).re = t ^ M := by
    rw [hsmul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have huser (k : Fin K) : userWmmseObj H G W1 P σ Z U k = (M : ℝ) * (Real.log t - t + 1) := by
    have hmse : mseMatrixFromCov (interferenceNoiseCov (H k) G W1 P σ k)
        (effectiveUserChannel (H k) G (W1 k) (P k)) (U k) = 1 := by
      rw [mseMatrixFromCov_def]
      simp [U]
    have htr : ((Z k * 1).trace).re = t * (M : ℝ) := by
      rw [mul_one, show Z k = (t : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) from hsmul,
        Matrix.trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [userWmmseObj_def, wmmseUserObjFromCov_def, hmse, htr]
    dsimp only [Z]
    rw [hZ_det, Real.log_pow]
    ring
  have hle0 : (M : ℝ) * (Real.log t - t + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hM_pos.le (by linarith [Real.log_le_sub_one_of_pos ht_pos])
  have hother : ∑ k ∈ Finset.univ.erase k₀, η k * userWmmseObj H G W1 P σ Z U k ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rw [huser k]
    exact mul_nonpos_of_nonneg_of_nonpos (hη_nn k) hle0
  have hk₀_lt : η k₀ * userWmmseObj H G W1 P σ Z U k₀ < B := by
    rw [huser k₀]
    have hlog : Real.log t - t + 1 < B / (η k₀ * (M : ℝ)) - 1 := by
      have hlt : Real.log t = B / (η k₀ * (M : ℝ)) - 2 := Real.log_exp _
      linarith
    have hηM_pos : 0 < η k₀ * (M : ℝ) := mul_pos hk₀ hM_pos
    have hmul := mul_lt_mul_of_pos_left hlog hηM_pos
    rw [mul_sub, mul_div_cancel₀ _ hηM_pos.ne', mul_one] at hmul
    nlinarith
  refine ⟨Z, U, P, hZ_pd, hP_feas, ?_⟩
  rw [weightedWmmseObj_def, ← Finset.add_sum_erase Finset.univ
    (fun k ↦ η k * userWmmseObj H G W1 P σ Z U k) (Finset.mem_univ k₀)]
  linarith

end Papers.arxiv_2408_01684
