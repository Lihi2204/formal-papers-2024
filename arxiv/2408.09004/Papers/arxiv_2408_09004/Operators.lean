module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v1), https://arxiv.org/abs/2408.09004v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.Sobolev

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Fourier Linear Operator Classes and Symmetrized Real Fourier Basis Functions

This module formalizes the operator classes of Section 3 and Appendix D
of `arXiv:2408.09004v1`:

* rank-one Fourier operators $\varphi_m \otimes \varphi_{-m}$, bounded Fourier linear operators
  $T = \sum_{m \in \mathbb{Z}^d} \lambda_m (\varphi_m \otimes \varphi_{-m})$, finite-rank
  truncated operators $T_K$, and the operator classes $\mathcal{T}$ and $\mathcal{T}_K$;
* canonical mode extraction `opModeCoeff` recovering $\lambda_m$ from $T$;
* symmetrized real Fourier basis functions $\psi_m \in \mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ of
  unit $L^2$ norm (`main.tex:382`, `1092`).

## Main declarations

* `Papers.arxiv_2408_09004.FourierOp`, `Papers.arxiv_2408_09004.fourierRankOne`,
  `Papers.arxiv_2408_09004.fourierLinearOp`, `Papers.arxiv_2408_09004.truncatedFourierOp`,
  `Papers.arxiv_2408_09004.fourierOpClass`, `Papers.arxiv_2408_09004.truncatedFourierOpClass`.
* `Papers.arxiv_2408_09004.opModeCoeff`: canonical multiplier extraction from `FourierOp d`.
* `Papers.arxiv_2408_09004.symmFourierFun`, `Papers.arxiv_2408_09004.symmFourierL2`,
  `Papers.arxiv_2408_09004.symmFourierSobolev`: symmetrized real Fourier basis functions $\psi_m$.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v1`), Section 3 (`main.tex:282-356`),
  Section 3.3 (`main.tex:382-391`), Appendix D (`main.tex:848`), and Appendix E
  (`main.tex:1091-1095`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Rank-One and Multiplier Fourier Linear Operators -/

/-- Space of continuous real-linear operators $L^2(\mathbb{T}^d, \mathbb{R}) \to
L^2(\mathbb{T}^d, \mathbb{C})$. -/
abbrev FourierOp (d : ℕ) : Type :=
  L2RealTorus d →L[ℝ] L2ComplexTorus d

/-- The $m$-th Fourier character $\varphi_m(x) = e^{2\pi i \langle m, x\rangle}$ as an element of
$L^2(\mathbb{T}^d, \mathbb{C})$. -/
def fourierModeL2 {d : ℕ} (m : Fin d → ℤ) : L2ComplexTorus d :=
  ContinuousMap.toLp 2 volume ℂ (mFourier m)

@[simp]
theorem mFourierCoeff_fourierModeL2 {d : ℕ} (m k : Fin d → ℤ) :
    mFourierCoeff (fourierModeL2 m) k = if k = m then 1 else 0 := by
  have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (mFourier m)
  rw [fourierModeL2, mFourierCoeff_congr_ae_vol hae, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  simp [Pi.single_apply, eq_comm]

@[simp]
theorem norm_fourierModeL2 {d : ℕ} (m : Fin d → ℤ) : ‖fourierModeL2 m‖ = 1 := by
  have h := hasSum_norm_sq_mFourierCoeff (fourierModeL2 m)
  have h1 : HasSum (fun k : Fin d → ℤ ↦ ‖mFourierCoeff (fourierModeL2 m) k‖ ^ 2) 1 := by
    refine (hasSum_ite_eq m (1 : ℝ)).congr_fun fun k ↦ ?_
    rw [mFourierCoeff_fourierModeL2]
    split_ifs <;> simp
  have hsq : ‖fourierModeL2 m‖ ^ 2 = 1 := h.unique h1
  nlinarith [norm_nonneg (fourierModeL2 m)]

/-- Rank-one Fourier operator $\varphi_m \otimes \varphi_{-m} : u \mapsto
\langle \varphi_{-m}, u \rangle_{L^2} \varphi_m = (\mathcal{F}u)(m)\,\varphi_m$
(`main.tex:296`). -/
def fourierRankOne {d : ℕ} (m : Fin d → ℤ) : FourierOp d :=
  ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (fourierModeL2 m)).restrictScalars ℝ).comp
    (realFourierCoeffCLM m)

@[simp]
theorem fourierRankOne_apply {d : ℕ} (m : Fin d → ℤ) (u : L2RealTorus d) :
    fourierRankOne m u = realFourierCoeff u m • fourierModeL2 m := by
  simp [fourierRankOne]

theorem mFourierCoeff_fourierRankOne {d : ℕ} (m : Fin d → ℤ) (u : L2RealTorus d)
    (k : Fin d → ℤ) :
    mFourierCoeff (fourierRankOne m u) k = if k = m then realFourierCoeff u m else 0 := by
  rw [fourierRankOne_apply]
  have hae := Lp.coeFn_smul (realFourierCoeff u m) (fourierModeL2 m)
  rw [mFourierCoeff_congr_ae_vol hae, mFourierCoeff_smul, mFourierCoeff_fourierModeL2, smul_eq_mul]
  split_ifs <;> ring

/-- Bounded Fourier linear operator $T = \sum_{m \in \mathbb{Z}^d} \lambda_m
(\varphi_m \otimes \varphi_{-m})$ associated with a bounded multiplier sequence
$\lambda \in \ell^\infty(\mathbb{Z}^d, \mathbb{C})$ (`main.tex:300-301`). -/
def fourierLinearOp {d : ℕ} (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) : FourierOp d :=
  ((UnitAddTorus.scalarMultiplierCLM lam hlam).restrictScalars ℝ).comp realToComplexCLM

@[simp]
theorem mFourierCoeff_fourierLinearOp {d : ℕ} (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) (u : L2RealTorus d) (m : Fin d → ℤ) :
    mFourierCoeff (fourierLinearOp lam hlam u) m = lam m * realFourierCoeff u m := by
  simp [fourierLinearOp, UnitAddTorus.mFourierCoeff_scalarMultiplierCLM, realFourierCoeff_def]

theorem norm_fourierLinearOp_le {d : ℕ} (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) :
    ‖fourierLinearOp lam hlam‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  have h1 := UnitAddTorus.norm_scalarMultiplierCLM_le lam hlam hC hbound
  have heq : fourierLinearOp lam hlam u =
      UnitAddTorus.scalarMultiplierCLM lam hlam (realToComplexL2 u) := by
    simp [fourierLinearOp]
  rw [heq]
  calc
    ‖UnitAddTorus.scalarMultiplierCLM lam hlam (realToComplexL2 u)‖ ≤
        ‖UnitAddTorus.scalarMultiplierCLM lam hlam‖ * ‖realToComplexL2 u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖u‖ := by
      rw [realToComplexL2.norm_map]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg u)

theorem eq_of_mFourierCoeff_fourierOp_eq {d : ℕ} {T₁ T₂ : FourierOp d}
    (h : ∀ (u : L2RealTorus d) (m : Fin d → ℤ),
      mFourierCoeff (T₁ u) m = mFourierCoeff (T₂ u) m) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun u ↦ UnitAddTorus.eq_of_mFourierCoeff_eq (h u)

/-- Parseval residual expansion $\|Tv - w\|_{L^2}^2 = \sum_{m \in \mathbb{Z}^d}
|\lambda_m (\mathcal{F}v)(m) - (\mathcal{F}w)(m)|^2$ (`main.tex:352-354`). -/
theorem hasSum_fourierLinearOp_sub_sq {d : ℕ} (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) (v w : L2RealTorus d) :
    HasSum (fun m : Fin d → ℤ ↦ ‖lam m * realFourierCoeff v m - realFourierCoeff w m‖ ^ 2)
      (‖fourierLinearOp lam hlam v - realToComplexL2 w‖ ^ 2) := by
  refine (hasSum_norm_sq_mFourierCoeff (fourierLinearOp lam hlam v - realToComplexL2 w)).congr_fun
    fun m ↦ ?_
  have hsub := Lp.coeFn_sub (fourierLinearOp lam hlam v) (realToComplexL2 w)
  have hm : mFourierCoeff (fourierLinearOp lam hlam v - realToComplexL2 w) m =
      lam m * realFourierCoeff v m - realFourierCoeff w m := by
    rw [mFourierCoeff_congr_ae_vol hsub]
    have hi1 := (Lp.memLp (fourierLinearOp lam hlam v)).integrable one_le_two
    have hi2 := (Lp.memLp (realToComplexL2 w)).integrable one_le_two
    rw [show (⇑(fourierLinearOp lam hlam v) - ⇑(realToComplexL2 w) : UnitAddTorus (Fin d) → ℂ) =
        ⇑(fourierLinearOp lam hlam v) + (-1 : ℂ) • ⇑(realToComplexL2 w) by
          ext x; simp [sub_eq_add_neg],
      mFourierCoeff_add hi1 (hi2.smul (-1 : ℂ)), mFourierCoeff_smul,
      mFourierCoeff_fourierLinearOp, ← realFourierCoeff_def, smul_eq_mul]
    ring
  rw [hm]

/-- Finite-rank truncated Fourier operator $T_K = \sum_{m \in \mathbb{Z}^d_{\le K}} \lambda_m
(\varphi_m \otimes \varphi_{-m})$ (`main.tex:329`). -/
def truncatedFourierOp {d : ℕ} (K : ℕ) (lam : (Fin d → ℤ) → ℂ) : FourierOp d :=
  ∑ m ∈ modesLe d K,
    ((lam m • ContinuousLinearMap.id ℂ (L2ComplexTorus d)).restrictScalars ℝ).comp
      (fourierRankOne m)

theorem truncatedFourierOp_apply {d : ℕ} (K : ℕ) (lam : (Fin d → ℤ) → ℂ) (u : L2RealTorus d) :
    truncatedFourierOp K lam u =
      ∑ m ∈ modesLe d K, (lam m * realFourierCoeff u m) • fourierModeL2 m := by
  simp [truncatedFourierOp, mul_smul]

theorem truncatedFourierOp_eq_fourierLinearOp {d : ℕ} (K : ℕ) (lam : (Fin d → ℤ) → ℂ) :
    truncatedFourierOp K lam =
      fourierLinearOp (fun m ↦ if m ∈ modesLe d K then lam m else 0)
        ⟨∑ m ∈ modesLe d K, ‖lam m‖, fun m ↦ by
          by_cases hm : m ∈ modesLe d K
          · simp only [hm, ↓reduceIte]
            exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hm
          · simp only [hm, ↓reduceIte, norm_zero]
            exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩ := by
  apply eq_of_mFourierCoeff_fourierOp_eq
  intro u k
  rw [mFourierCoeff_fourierLinearOp, truncatedFourierOp_apply]
  have hcoeff_sum : ∀ s : Finset (Fin d → ℤ),
      mFourierCoeff (⇑(∑ m ∈ s, (lam m * realFourierCoeff u m) • fourierModeL2 m :
        L2ComplexTorus d)) k =
        ∑ m ∈ s, if k = m then lam m * realFourierCoeff u m else 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have hae : ((0 : L2ComplexTorus d) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] 0 :=
        Lp.coeFn_zero _ _ _
      rw [mFourierCoeff_congr_ae_vol hae]
      simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      set f1 : L2ComplexTorus d := (lam a * realFourierCoeff u a) • fourierModeL2 a
      set f2 : L2ComplexTorus d := ∑ m ∈ s, (lam m * realFourierCoeff u m) • fourierModeL2 m
      have hae_add := Lp.coeFn_add f1 f2
      rw [mFourierCoeff_congr_ae_vol hae_add,
        mFourierCoeff_add ((Lp.memLp f1).integrable one_le_two)
          ((Lp.memLp f2).integrable one_le_two), ih]
      have hae_smul := Lp.coeFn_smul (lam a * realFourierCoeff u a) (fourierModeL2 a)
      rw [show mFourierCoeff (⇑f1) k =
          mFourierCoeff (⇑((lam a * realFourierCoeff u a) • fourierModeL2 a)) k from rfl,
        mFourierCoeff_congr_ae_vol hae_smul, mFourierCoeff_smul, mFourierCoeff_fourierModeL2,
        smul_eq_mul]
      split_ifs <;> ring
  rw [hcoeff_sum]
  by_cases hk : k ∈ modesLe d K
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ (h hk).elim)]
    simp [hk]
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      have hkm : k ≠ m := fun hkm ↦ hk (hkm ▸ hm)
      simp [hkm]]
    simp [hk]

@[simp]
theorem mFourierCoeff_truncatedFourierOp {d : ℕ} (K : ℕ) (lam : (Fin d → ℤ) → ℂ)
    (u : L2RealTorus d) (m : Fin d → ℤ) :
    mFourierCoeff (truncatedFourierOp K lam u) m =
      if m ∈ modesLe d K then lam m * realFourierCoeff u m else 0 := by
  rw [truncatedFourierOp_eq_fourierLinearOp, mFourierCoeff_fourierLinearOp]
  split_ifs <;> ring

/-- Full $\ell^\infty$-constrained Fourier linear operator class
$\mathcal{T} = \{\sum_{m \in \mathbb{Z}^d} \lambda_m (\varphi_m \otimes \varphi_{-m}) :
|\lambda|_{\ell^\infty} \le C\}$ (`main.tex:301`). -/
def fourierOpClass (d : ℕ) (C : ℝ) : Set (FourierOp d) :=
  {T | ∃ (lam : (Fin d → ℤ) → ℂ) (hlam : ∃ M : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ M),
    (∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) ∧ T = fourierLinearOp lam hlam}

theorem mem_fourierOpClass_iff {d : ℕ} {C : ℝ} {T : FourierOp d} :
    T ∈ fourierOpClass d C ↔
      ∃ (lam : (Fin d → ℤ) → ℂ) (hlam : ∃ M : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ M),
        (∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) ∧ T = fourierLinearOp lam hlam := by rfl

/-- Truncated Fourier linear operator class
$\mathcal{T}_K = \{\sum_{m \in \mathbb{Z}^d_{\le K}} \lambda_m (\varphi_m \otimes \varphi_{-m}) :
\sup_{m \in \mathbb{Z}^d_{\le K}} |\lambda_m| \le C\}$ (`main.tex:848`). -/
def truncatedFourierOpClass (d K : ℕ) (C : ℝ) : Set (FourierOp d) :=
  {T | ∃ lam : (Fin d → ℤ) → ℂ,
    (∀ m ∈ modesLe d K, ‖lam m‖ ≤ C) ∧ T = truncatedFourierOp K lam}

theorem mem_truncatedFourierOpClass_iff {d K : ℕ} {C : ℝ} {T : FourierOp d} :
    T ∈ truncatedFourierOpClass d K C ↔
      ∃ lam : (Fin d → ℤ) → ℂ,
        (∀ m ∈ modesLe d K, ‖lam m‖ ≤ C) ∧ T = truncatedFourierOp K lam := by rfl

theorem zero_mem_fourierOpClass {d : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    (0 : FourierOp d) ∈ fourierOpClass d C := by
  refine ⟨0, ⟨0, fun _ ↦ by simp⟩, fun _ ↦ by simpa using hC, ?_⟩
  apply eq_of_mFourierCoeff_fourierOp_eq
  intro u m
  have hae : ((0 : L2ComplexTorus d) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] 0 :=
    Lp.coeFn_zero _ _ _
  rw [zero_apply, mFourierCoeff_congr_ae_vol hae,
    mFourierCoeff_fourierLinearOp]
  simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

theorem zero_mem_truncatedFourierOpClass {d K : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    (0 : FourierOp d) ∈ truncatedFourierOpClass d K C := by
  refine ⟨0, fun _ _ ↦ by simpa using hC, ?_⟩
  exact ContinuousLinearMap.ext fun u ↦ by simp [truncatedFourierOp_apply]

theorem truncatedFourierOpClass_subset_fourierOpClass {d K : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    truncatedFourierOpClass d K C ⊆ fourierOpClass d C := by
  rintro T ⟨lam, hlam, rfl⟩
  refine ⟨fun m ↦ if m ∈ modesLe d K then lam m else 0, ⟨C, fun m ↦ ?_⟩, fun m ↦ ?_, ?_⟩
  · by_cases hm : m ∈ modesLe d K
    · simp only [hm, ↓reduceIte]; exact hlam m hm
    · simp only [hm, ↓reduceIte, norm_zero]; exact hC
  · by_cases hm : m ∈ modesLe d K
    · simp only [hm, ↓reduceIte]; exact hlam m hm
    · simp only [hm, ↓reduceIte, norm_zero]; exact hC
  · exact truncatedFourierOp_eq_fourierLinearOp K lam

/-! ### 2. Canonical Multiplier Extraction and Symmetrized Real Modes $\psi_m$ -/

/-- Real cosine mode $x \mapsto \mathrm{Re}(\varphi_m(x))$ in
$L^2(\mathbb{T}^d, \mathbb{R})$. -/
def cosModeL2 {d : ℕ} (m : Fin d → ℤ) : L2RealTorus d :=
  ContinuousMap.toLp 2 volume ℝ ⟨fun z ↦ (mFourier m z).re,
    Complex.continuous_re.comp (mFourier m).continuous⟩

/-- Real sine mode $x \mapsto \mathrm{Im}(\varphi_m(x))$ in
$L^2(\mathbb{T}^d, \mathbb{R})$. -/
def sinModeL2 {d : ℕ} (m : Fin d → ℤ) : L2RealTorus d :=
  ContinuousMap.toLp 2 volume ℝ ⟨fun z ↦ (mFourier m z).im,
    Complex.continuous_im.comp (mFourier m).continuous⟩

private theorem realFourierCoeff_cos_add_I_sin {d : ℕ} (m k : Fin d → ℤ) :
    realFourierCoeff (cosModeL2 m) k + I * realFourierCoeff (sinModeL2 m) k =
      if k = m then 1 else 0 := by
  have haec := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ)
    ⟨fun z ↦ (mFourier m z).re, Complex.continuous_re.comp (mFourier m).continuous⟩
  have haes := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ)
    ⟨fun z ↦ (mFourier m z).im, Complex.continuous_im.comp (mFourier m).continuous⟩
  have h1 : realFourierCoeff (cosModeL2 m) k =
      ∫ x : UnitAddTorus (Fin d), mFourier (-k) x * ((mFourier m x).re : ℂ) := by
    rw [realFourierCoeff_eq_integral]
    exact integral_congr_ae (haec.mono fun x hx ↦ by
      have hx' : (cosModeL2 m : UnitAddTorus (Fin d) → ℝ) x = (mFourier m x).re := hx
      dsimp only; rw [hx'])
  have h2 : realFourierCoeff (sinModeL2 m) k =
      ∫ x : UnitAddTorus (Fin d), mFourier (-k) x * ((mFourier m x).im : ℂ) := by
    rw [realFourierCoeff_eq_integral]
    exact integral_congr_ae (haes.mono fun x hx ↦ by
      have hx' : (sinModeL2 m : UnitAddTorus (Fin d) → ℝ) x = (mFourier m x).im := hx
      dsimp only; rw [hx'])
  have hi1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
      mFourier (-k) x * ((mFourier m x).re : ℂ)) :=
    ((mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp (mFourier m).continuous))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
      mFourier (-k) x * ((mFourier m x).im : ℂ)) :=
    ((mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp (mFourier m).continuous))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [h1, h2, ← integral_const_mul, ← integral_add hi1 (hi2.const_mul I)]
  have hcomb : (∫ x : UnitAddTorus (Fin d), mFourier (-k) x * ((mFourier m x).re : ℂ) +
      I * (mFourier (-k) x * ((mFourier m x).im : ℂ))) = mFourierCoeff (mFourier m) k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im (mFourier m x)]
    ring
  rw [hcomb, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  simp [Pi.single_apply, eq_comm]

/-- Canonical extraction of the $m$-th multiplier $\lambda_m \in \mathbb{C}$ from any operator
$T : L^2(\mathbb{T}^d, \mathbb{R}) \to L^2(\mathbb{T}^d, \mathbb{C})$. -/
def opModeCoeff {d : ℕ} (T : FourierOp d) (m : Fin d → ℤ) : ℂ :=
  mFourierCoeff (T (cosModeL2 m)) m + I * mFourierCoeff (T (sinModeL2 m)) m

@[simp]
theorem opModeCoeff_fourierLinearOp {d : ℕ} (lam : (Fin d → ℤ) → ℂ)
    (hlam : ∃ C : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ C) (m : Fin d → ℤ) :
    opModeCoeff (fourierLinearOp lam hlam) m = lam m := by
  rw [opModeCoeff, mFourierCoeff_fourierLinearOp, mFourierCoeff_fourierLinearOp,
    ← mul_left_comm (lam m), ← mul_add, realFourierCoeff_cos_add_I_sin]
  simp

@[simp]
theorem opModeCoeff_truncatedFourierOp {d : ℕ} (K : ℕ) (lam : (Fin d → ℤ) → ℂ)
    (m : Fin d → ℤ) :
    opModeCoeff (truncatedFourierOp K lam) m = if m ∈ modesLe d K then lam m else 0 := by
  rw [truncatedFourierOp_eq_fourierLinearOp, opModeCoeff_fourierLinearOp]

/-- Symmetrized real-valued $m$-th Fourier mode $\psi_m : \mathbb{T}^d \to \mathbb{R}$
(`main.tex:382`, `1092`): $\psi_0(x) = 1$, and $\psi_m(x) = \frac{1}{\sqrt{2}}(\varphi_{-m}(x) +
\varphi_m(x)) = \sqrt{2}\mathrm{Re}(\varphi_m(x))$ for $m \neq 0$. -/
def symmFourierFun {d : ℕ} (m : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ℝ :=
  if m = 0 then 1 else Real.sqrt 2 * (mFourier m x).re

theorem symmFourierFun_def {d : ℕ} (m : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    symmFourierFun m x = if m = 0 then 1 else Real.sqrt 2 * (mFourier m x).re := by rfl

theorem isSmoothTorusFun_symmFourierFun {d : ℕ} (m : Fin d → ℤ) :
    IsSmoothTorusFun (symmFourierFun m) := by
  by_cases hm : m = 0
  · subst hm
    rw [isSmoothTorusFun_def]
    simpa [symmFourierFun] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) _)
  · have h : symmFourierFun m = fun x ↦ Real.sqrt 2 * (mFourier m x).re := by
      ext x; simp [symmFourierFun, hm]
    rw [isSmoothTorusFun_def, h]
    exact contDiff_const.mul (isSmoothTorusFun_re_mFourier m).contDiff_lift

/-- Symmetrized real Fourier mode $\psi_m$ in $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$. -/
def symmFourierSobolev {d : ℕ} (s : ℕ) (m : Fin d → ℤ) : SobolevTorus d s :=
  SobolevTorus.ofSmoothFun (symmFourierFun m) (isSmoothTorusFun_symmFourierFun m)

/-- Symmetrized real Fourier mode $\psi_m$ in $L^2(\mathbb{T}^d, \mathbb{R})$. -/
def symmFourierL2 {d : ℕ} (m : Fin d → ℤ) : L2RealTorus d :=
  ContinuousMap.toLp 2 volume ℝ
    ⟨symmFourierFun m, (isSmoothTorusFun_symmFourierFun m).continuous_torus⟩

@[simp]
theorem symmFourierSobolev_toL2 {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    (symmFourierSobolev s m).toL2 = symmFourierL2 m := by
  simp [symmFourierSobolev, symmFourierL2]

@[simp]
theorem eval_symmFourierSobolev {d : ℕ} (s : ℕ) (m : Fin d → ℤ) :
    (symmFourierSobolev s m).eval = symmFourierFun m :=
  SobolevTorus.eval_ofSmoothFun (symmFourierFun m) (isSmoothTorusFun_symmFourierFun m)

theorem realFourierCoeff_symmFourierL2 {d : ℕ} (m k : Fin d → ℤ) :
    realFourierCoeff (symmFourierL2 m) k =
      if m = 0 then (if k = 0 then 1 else 0)
      else ((if k = m then (1 : ℂ) else 0) + (if k = -m then (1 : ℂ) else 0)) /
        (Real.sqrt 2 : ℂ) := by
  have hcont : Continuous (symmFourierFun m) := (isSmoothTorusFun_symmFourierFun m).continuous_torus
  have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℝ) ⟨symmFourierFun m, hcont⟩
  have hint : realFourierCoeff (symmFourierL2 m) k =
      mFourierCoeff (fun z ↦ (symmFourierFun m z : ℂ)) k := by
    rw [realFourierCoeff_eq_integral, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    have hz' : (symmFourierL2 m : UnitAddTorus (Fin d) → ℝ) z = symmFourierFun m z := hz
    dsimp only
    rw [hz', smul_eq_mul]
  rw [hint]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    have hfun : (fun z : UnitAddTorus (Fin d) ↦ (symmFourierFun 0 z : ℂ)) = mFourier 0 := by
      ext z
      rw [mFourier_zero]
      simp [symmFourierFun]
    rw [hfun, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    simp [Pi.single_apply]
  · simp only [hm, ↓reduceIte]
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
    have hfun : (fun z : UnitAddTorus (Fin d) ↦ (symmFourierFun m z : ℂ)) =
        (1 / (Real.sqrt 2 : ℂ)) • (mFourier m : UnitAddTorus (Fin d) → ℂ) +
          (1 / (Real.sqrt 2 : ℂ)) • (mFourier (-m) : UnitAddTorus (Fin d) → ℂ) := by
      ext z
      have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hneg : mFourier (-m) z = conj (mFourier m z) := by rw [← mFourier_neg]
      simp only [symmFourierFun, hm, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hneg]
      field_simp [hsqrt_ne]
      push_cast
      rw [mul_right_comm, hsq]
      (apply Complex.ext <;> simp); ring
    have hi1 : Integrable ((1 / (Real.sqrt 2 : ℂ)) • (mFourier m : UnitAddTorus (Fin d) → ℂ)) :=
      (continuous_const.smul (mFourier m).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hi2 : Integrable ((1 / (Real.sqrt 2 : ℂ)) • (mFourier (-m) : UnitAddTorus (Fin d) → ℂ)) :=
      (continuous_const.smul (mFourier (-m)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hfun, mFourierCoeff_add hi1 hi2, mFourierCoeff_smul, mFourierCoeff_smul,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    simp only [Pi.single_apply, smul_eq_mul, eq_comm]
    field_simp [hsqrt_ne]

@[simp]
theorem norm_symmFourierL2 {d : ℕ} (m : Fin d → ℤ) : ‖symmFourierL2 m‖ = 1 := by
  have h := hasSum_norm_sq_realFourierCoeff (symmFourierL2 m)
  by_cases hm : m = 0
  · subst hm
    have h1 : HasSum (fun k : Fin d → ℤ ↦ ‖realFourierCoeff (symmFourierL2 0) k‖ ^ 2) 1 := by
      refine (hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)).congr_fun fun k ↦ ?_
      rw [realFourierCoeff_symmFourierL2]
      simp only [↓reduceIte]
      by_cases hk : k = 0 <;> simp [hk]
    have hsq : ‖symmFourierL2 (0 : Fin d → ℤ)‖ ^ 2 = 1 := h.unique h1
    nlinarith [norm_nonneg (symmFourierL2 (0 : Fin d → ℤ))]
  · have hm_ne_neg : m ≠ -m := fun hmeq ↦ hm <| by
      ext i
      have hi := congrFun hmeq i
      simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
      omega
    have h1 : HasSum (fun k : Fin d → ℤ ↦ ‖realFourierCoeff (symmFourierL2 m) k‖ ^ 2)
        (1 / 2 + 1 / 2) := by
      refine ((hasSum_ite_eq m (1 / 2 : ℝ)).add (hasSum_ite_eq (-m) (1 / 2 : ℝ))).congr_fun
        fun k ↦ ?_
      rw [realFourierCoeff_symmFourierL2]
      simp only [hm, ↓reduceIte]
      by_cases hk1 : k = m
      · subst hk1
        simp [hm_ne_neg]
      · by_cases hk2 : k = -m
        · subst hk2
          simp [hm_ne_neg.symm]
        · simp [hk1, hk2]
    have hsq : ‖symmFourierL2 m‖ ^ 2 = 1 := (h.unique h1).trans (by ring)
    nlinarith [norm_nonneg (symmFourierL2 m)]

end Papers.arxiv_2408_09004
