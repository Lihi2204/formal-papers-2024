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

public import PaperLib.Analysis.Fourier.TorusMultiplier

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Mode $\ell^\infty$ Norms, Periodic $L^2(\mathbb{T}^d)$ Spaces, and Fourier Transform

This module formalizes Sections 2.1 and 2.2 of `arXiv:2408.09004v1`: the $\ell^\infty$ norm
$|m|_\infty$ on lattice modes $\mathbb{Z}^d$, the low- and high-frequency mode sets
$\mathbb{Z}^d_{\le K}$ and $\mathbb{Z}^d_{> K}$, real and complex $L^2(\mathbb{T}^d)$ spaces on
`UnitAddTorus (Fin d)`, the isometric Fourier transform $\mathcal{F}$, Parseval's identity, and
real conjugate-symmetric Fourier synthesis.

## Main declarations

* `Papers.arxiv_2408_09004.maxNormInt`, `Papers.arxiv_2408_09004.modesLe`,
  `Papers.arxiv_2408_09004.modesGt`: $\ell^\infty$ mode norm and frequency truncation sets.
* `Papers.arxiv_2408_09004.L2RealTorus`, `Papers.arxiv_2408_09004.L2ComplexTorus`,
  `Papers.arxiv_2408_09004.realToComplexL2`, `Papers.arxiv_2408_09004.realFourierCoeff`:
  real and complex $L^2(\mathbb{T}^d)$ spaces, isometric complexification, and Fourier coefficients.
* `Papers.arxiv_2408_09004.torusFourierEquiv`,
  `Papers.arxiv_2408_09004.hasSum_norm_sq_realFourierCoeff`,
  `Papers.arxiv_2408_09004.ofConjSymmCoeffsL2`: isometric Fourier transform, Parseval's identity,
  and real $L^2$ synthesis from conjugate-symmetric Fourier coefficients.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v1`), Sections 2.1–2.2
  (`main.tex:209-229`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Mode $\ell^\infty$ Norms and Truncation Sets -/

/-- The integer $\ell^\infty$ norm $|m|_\infty = \max_{1 \le i \le d} |m_i|$ of a mode
`m : Fin d → ℤ` (`0` when `d = 0`). -/
def maxNormInt {d : ℕ} (m : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (m i).natAbs

theorem maxNormInt_def {d : ℕ} (m : Fin d → ℤ) :
    maxNormInt m = Finset.univ.sup fun i : Fin d ↦ (m i).natAbs := by rfl

@[simp]
theorem maxNormInt_zero (d : ℕ) : maxNormInt (0 : Fin d → ℤ) = 0 := by
  simp [maxNormInt_def]

@[simp]
theorem maxNormInt_neg {d : ℕ} (m : Fin d → ℤ) : maxNormInt (-m) = maxNormInt m := by
  simp [maxNormInt_def]

theorem natAbs_le_maxNormInt {d : ℕ} (m : Fin d → ℤ) (i : Fin d) :
    (m i).natAbs ≤ maxNormInt m := by
  rw [maxNormInt_def]
  exact Finset.le_sup (f := fun j : Fin d ↦ (m j).natAbs) (Finset.mem_univ i)

theorem maxNormInt_le_iff {d : ℕ} {m : Fin d → ℤ} {K : ℕ} :
    maxNormInt m ≤ K ↔ ∀ i : Fin d, (m i).natAbs ≤ K := by
  rw [maxNormInt_def]
  exact Finset.sup_le_iff.trans ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem maxNormInt_eq_zero_iff {d : ℕ} {m : Fin d → ℤ} :
    maxNormInt m = 0 ↔ m = 0 := by
  rw [← Nat.le_zero, maxNormInt_le_iff]
  simp [funext_iff]

theorem maxNormInt_pos_iff {d : ℕ} {m : Fin d → ℤ} :
    0 < maxNormInt m ↔ m ≠ 0 :=
  Nat.pos_iff_ne_zero.trans maxNormInt_eq_zero_iff.not

/-- Every nonzero mode `m : Fin d → ℤ` attains `maxNormInt m` at some nonzero coordinate. -/
theorem exists_natAbs_eq_maxNormInt {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) :
    ∃ i : Fin d, (m i).natAbs = maxNormInt m ∧ m i ≠ 0 := by
  have hd : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hm (Subsingleton.elim m 0)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun j : Fin d ↦ (m j).natAbs
  refine ⟨i, ?_, ?_⟩
  · rw [maxNormInt_def, hi]
  · have hpos : 0 < maxNormInt m := maxNormInt_pos_iff.2 hm
    rw [maxNormInt_def, hi] at hpos
    exact Int.natAbs_pos.1 hpos

/-- Triangle inequality for `maxNormInt`. -/
theorem maxNormInt_add_le {d : ℕ} (m n : Fin d → ℤ) :
    maxNormInt (m + n) ≤ maxNormInt m + maxNormInt n := by
  rw [maxNormInt_le_iff]
  intro i
  exact (Int.natAbs_add_le (m i) (n i)).trans
    (Nat.add_le_add (natAbs_le_maxNormInt m i) (natAbs_le_maxNormInt n i))

theorem maxNormInt_nsmul {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    maxNormInt (N • m) = N * maxNormInt m := by
  apply le_antisymm
  · rw [maxNormInt_le_iff]
    intro i
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left N (natAbs_le_maxNormInt m i)
  · rcases Nat.eq_zero_or_pos N with rfl | _
    · simp
    · rcases eq_or_ne m 0 with rfl | hm
      · simp
      · obtain ⟨i, hi, -⟩ := exists_natAbs_eq_maxNormInt hm
        calc
          N * maxNormInt m = ((N • m) i).natAbs := by
            simp [Pi.smul_apply, Int.natAbs_mul, hi]
          _ ≤ maxNormInt (N • m) := natAbs_le_maxNormInt (N • m) i

/-- The finite low-frequency mode box $\mathbb{Z}^d_{\le K} = \{m \in \mathbb{Z}^d : |m|_\infty
\le K\}$. -/
def modesLe (d K : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

@[simp]
theorem mem_modesLe_iff {d K : ℕ} {m : Fin d → ℤ} :
    m ∈ modesLe d K ↔ maxNormInt m ≤ K := by
  simp only [modesLe, Fintype.mem_piFinset, Finset.mem_Icc, maxNormInt_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← abs_le, Int.abs_eq_natAbs]
  exact Int.ofNat_le

/-- The high-frequency mode set $\mathbb{Z}^d_{> K} = \mathbb{Z}^d \setminus \mathbb{Z}^d_{\le K}
= \{m \in \mathbb{Z}^d : |m|_\infty > K\}$. -/
def modesGt (d K : ℕ) : Set (Fin d → ℤ) :=
  {m : Fin d → ℤ | K < maxNormInt m}

@[simp]
theorem mem_modesGt_iff {d K : ℕ} {m : Fin d → ℤ} :
    m ∈ modesGt d K ↔ K < maxNormInt m := by rfl

/-- `modesGt d K` is the set-complement of `modesLe d K`. -/
theorem modesGt_eq_compl_modesLe (d K : ℕ) :
    modesGt d K = ((modesLe d K : Set (Fin d → ℤ)))ᶜ := by
  ext m
  simp [not_le]

/-! ### 2. Real and Complex $L^2(\mathbb{T}^d)$ Spaces and Fourier Transform -/

/-- Real $L^2$ Hilbert space $L^2(\mathbb{T}^d, \mathbb{R})$ on the unit torus with Haar
probability measure `volume`. -/
abbrev L2RealTorus (d : ℕ) : Type :=
  Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- Complex $L^2$ Hilbert space $L^2(\mathbb{T}^d, \mathbb{C})$ on the unit torus with Haar
probability measure `volume`. -/
abbrev L2ComplexTorus (d : ℕ) : Type :=
  Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

theorem mFourierCoeff_congr_ae_vol {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (h : f =ᵐ[volume] g) (m : Fin d → ℤ) :
    mFourierCoeff f m = mFourierCoeff g m := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Continuous real-linear embedding $L^2(\mathbb{T}^d, \mathbb{R}) \to
L^2(\mathbb{T}^d, \mathbb{C})$. -/
def realToComplexCLM {d : ℕ} : L2RealTorus d →L[ℝ] L2ComplexTorus d :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d)))

private theorem inner_realToComplexCLM {d : ℕ} (u v : L2RealTorus d) :
    ⟪realToComplexCLM u, realToComplexCLM v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner u v)]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u, Complex.ofRealCLM.coeFn_compLpL v]
    with x hu hv
  dsimp only [realToComplexCLM] at hu hv ⊢
  simp only [hu, hv, RCLike.inner_apply, Complex.ofRealCLM_apply, conj_ofReal, conj_trivial,
    ← ofReal_mul, mul_comm]

/-- Canonical real-linear isometric embedding $L^2(\mathbb{T}^d, \mathbb{R}) \hookrightarrow
L^2(\mathbb{T}^d, \mathbb{C})$. -/
def realToComplexL2 {d : ℕ} : L2RealTorus d →ₗᵢ[ℝ] L2ComplexTorus d where
  toLinearMap := realToComplexCLM.toLinearMap
  norm_map' u := by
    have h := congrArg Complex.re (inner_realToComplexCLM u u)
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re,
      ofReal_re, real_inner_self_eq_norm_sq] at h
    change ‖realToComplexCLM u‖ = ‖u‖
    nlinarith [norm_nonneg (realToComplexCLM u), norm_nonneg u]

@[simp]
theorem realToComplexCLM_apply {d : ℕ} (u : L2RealTorus d) :
    realToComplexCLM u = realToComplexL2 u := by rfl

theorem coeFn_realToComplexL2 {d : ℕ} (u : L2RealTorus d) :
    (realToComplexL2 u : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun x ↦ (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

theorem inner_realToComplexL2 {d : ℕ} (u v : L2RealTorus d) :
    ⟪realToComplexL2 u, realToComplexL2 v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) :=
  inner_realToComplexCLM u v

/-- The $m$-th complex Fourier coefficient $(\mathcal{F}u)(m) = \int_{\mathbb{T}^d} u(x)
e^{-2\pi i \langle m, x\rangle}\,dx$ of $u \in L^2(\mathbb{T}^d, \mathbb{R})$. -/
def realFourierCoeff {d : ℕ} (u : L2RealTorus d) (m : Fin d → ℤ) : ℂ :=
  mFourierCoeff (realToComplexL2 u) m

theorem realFourierCoeff_def {d : ℕ} (u : L2RealTorus d) (m : Fin d → ℤ) :
    realFourierCoeff u m = mFourierCoeff (realToComplexL2 u) m := by rfl

theorem realFourierCoeff_eq_integral {d : ℕ} (u : L2RealTorus d) (m : Fin d → ℤ) :
    realFourierCoeff u m = ∫ x : UnitAddTorus (Fin d), mFourier (-m) x * (u x : ℂ) := by
  rw [realFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae ((coeFn_realToComplexL2 u).mono fun x hx ↦ by
    dsimp only at hx ⊢; rw [hx, smul_eq_mul])

/-- Continuous real-linear functional $u \mapsto (\mathcal{F}u)(m)$ on
$L^2(\mathbb{T}^d, \mathbb{R})$. -/
def realFourierCoeffCLM {d : ℕ} (m : Fin d → ℤ) : L2RealTorus d →L[ℝ] ℂ :=
  (innerSL ℂ (ContinuousMap.toLp 2 volume ℂ (mFourier m))).restrictScalars ℝ |>.comp
    realToComplexCLM

@[simp]
theorem realFourierCoeffCLM_apply {d : ℕ} (m : Fin d → ℤ) (u : L2RealTorus d) :
    realFourierCoeffCLM m u = realFourierCoeff u m := by
  change ⟪ContinuousMap.toLp 2 volume ℂ (mFourier m), realToComplexL2 u⟫_ℂ = _
  rw [L2.inner_def, realFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae
    ((ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (mFourier m)).mono fun x hx ↦ ?_)
  have hx' : (ContinuousMap.toLp 2 volume ℂ (mFourier m) : UnitAddTorus (Fin d) → ℂ) x =
      mFourier m x := hx
  dsimp only
  rw [RCLike.inner_apply, hx', ← mFourier_neg, smul_eq_mul, mul_comm]

@[simp]
theorem realFourierCoeff_zero_fun {d : ℕ} (m : Fin d → ℤ) :
    realFourierCoeff (0 : L2RealTorus d) m = 0 := by
  rw [← realFourierCoeffCLM_apply, map_zero]

theorem realFourierCoeff_add {d : ℕ} (u v : L2RealTorus d) (m : Fin d → ℤ) :
    realFourierCoeff (u + v) m = realFourierCoeff u m + realFourierCoeff v m := by
  simp only [← realFourierCoeffCLM_apply, map_add]

@[simp]
theorem realFourierCoeff_smul {d : ℕ} (c : ℝ) (u : L2RealTorus d) (m : Fin d → ℤ) :
    realFourierCoeff (c • u) m = (c : ℂ) * realFourierCoeff u m := by
  rw [← realFourierCoeffCLM_apply, ← realFourierCoeffCLM_apply, map_smul, Complex.real_smul]

@[simp]
theorem realFourierCoeff_neg_fun {d : ℕ} (u : L2RealTorus d) (m : Fin d → ℤ) :
    realFourierCoeff (-u) m = -realFourierCoeff u m := by
  simpa using realFourierCoeff_smul (-1 : ℝ) u m

theorem realFourierCoeff_sub {d : ℕ} (u v : L2RealTorus d) (m : Fin d → ℤ) :
    realFourierCoeff (u - v) m = realFourierCoeff u m - realFourierCoeff v m := by
  simp only [← realFourierCoeffCLM_apply, map_sub]

/-- Conjugate symmetry $(\mathcal{F}u)(-m) = \overline{(\mathcal{F}u)(m)}$ for real-valued
$u \in L^2(\mathbb{T}^d, \mathbb{R})$. -/
theorem realFourierCoeff_neg_mode {d : ℕ} (u : L2RealTorus d) (m : Fin d → ℤ) :
    realFourierCoeff u (-m) = conj (realFourierCoeff u m) := by
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-m) x * (u x : ℂ)) := by
    have hu : Integrable (fun x : UnitAddTorus (Fin d) ↦ (u x : ℂ)) :=
      Complex.ofRealCLM.integrable_comp ((Lp.memLp u).integrable one_le_two)
    refine hu.bdd_smul 1 (mFourier (-m)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    exact ((mFourier (-m)).norm_coe_le_norm x).trans_eq mFourier_norm
  let J : ℂ →L[ℝ] ℂ := (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  have hJ (z : ℂ) : conj z = J z := rfl
  rw [realFourierCoeff_eq_integral, realFourierCoeff_eq_integral, neg_neg, hJ,
    ← J.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change mFourier m x * (u x : ℂ) = conj (mFourier (-m) x * (u x : ℂ))
  rw [map_mul, ← mFourier_neg, neg_neg, conj_ofReal]

@[simp]
theorem norm_realFourierCoeff_neg_mode {d : ℕ} (u : L2RealTorus d) (m : Fin d → ℤ) :
    ‖realFourierCoeff u (-m)‖ = ‖realFourierCoeff u m‖ := by
  rw [realFourierCoeff_neg_mode, RCLike.norm_conj]

private def lpCastMeasure {d : ℕ} {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (m : Fin d → ℤ) :
    mFourierCoeff (lpCastMeasure h f) m = mFourierCoeff f m := by
  subst h; rfl

/-- Isometric Fourier transform $\mathcal{F} : L^2(\mathbb{T}^d, \mathbb{C}) \simeq
\ell^2(\mathbb{Z}^d, \mathbb{C})$. -/
def torusFourierEquiv (d : ℕ) : L2ComplexTorus d ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).trans
    mFourierBasis.repr

@[simp]
theorem torusFourierEquiv_apply {d : ℕ} (f : L2ComplexTorus d) (m : Fin d → ℤ) :
    torusFourierEquiv d f m = mFourierCoeff f m :=
  (mFourierBasis_repr _ m).trans (mFourierCoeff_lpCastMeasure _ f m)

/-- Parseval's identity on $L^2(\mathbb{T}^d, \mathbb{C})$. -/
theorem hasSum_inner_mFourierCoeff {d : ℕ} (f g : L2ComplexTorus d) :
    HasSum (fun m : Fin d → ℤ ↦ ⟪mFourierCoeff f m, mFourierCoeff g m⟫_ℂ) ⟪f, g⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (torusFourierEquiv d f) (torusFourierEquiv d g)
  rw [(torusFourierEquiv d).inner_map_map f g] at h
  exact h.congr_fun fun m ↦ by simp

/-- Plancherel's identity $\|f\|_{L^2}^2 = \sum_{m \in \mathbb{Z}^d} |(\mathcal{F}f)(m)|^2$ on
$L^2(\mathbb{T}^d, \mathbb{C})$. -/
theorem hasSum_norm_sq_mFourierCoeff {d : ℕ} (f : L2ComplexTorus d) :
    HasSum (fun m : Fin d → ℤ ↦ ‖mFourierCoeff f m‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner_mFourierCoeff f f)
  have hL : (fun m : Fin d → ℤ ↦
      Complex.reCLM ⟪mFourierCoeff f m, mFourierCoeff f m⟫_ℂ) =
      fun m ↦ ‖mFourierCoeff f m‖ ^ 2 := funext fun m ↦ by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have hR : Complex.reCLM ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

/-- Parseval's identity $\|u\|_{L^2}^2 = \sum_{m \in \mathbb{Z}^d} |(\mathcal{F}u)(m)|^2$ on
$L^2(\mathbb{T}^d, \mathbb{R})$. -/
theorem hasSum_norm_sq_realFourierCoeff {d : ℕ} (u : L2RealTorus d) :
    HasSum (fun m : Fin d → ℤ ↦ ‖realFourierCoeff u m‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [realFourierCoeff_def, realToComplexL2.norm_map] using
    hasSum_norm_sq_mFourierCoeff (realToComplexL2 u)

/-- Real Parseval inner-product identity on $L^2(\mathbb{T}^d, \mathbb{R})$. -/
theorem hasSum_inner_realFourierCoeff {d : ℕ} (u v : L2RealTorus d) :
    HasSum (fun m : Fin d → ℤ ↦
      (⟪realFourierCoeff u m, realFourierCoeff v m⟫_ℂ).re) ⟪u, v⟫_ℝ := by
  have h := Complex.reCLM.hasSum
    (hasSum_inner_mFourierCoeff (realToComplexL2 u) (realToComplexL2 v))
  rwa [inner_realToComplexL2, Complex.reCLM_apply, ofReal_re] at h

theorem eq_of_realFourierCoeff_eq {d : ℕ} {u v : L2RealTorus d}
    (h : ∀ m : Fin d → ℤ, realFourierCoeff u m = realFourierCoeff v m) : u = v :=
  realToComplexL2.injective (UnitAddTorus.eq_of_mFourierCoeff_eq h)

/-- Every Fourier coefficient of $u \in L^2(\mathbb{T}^d, \mathbb{R})$ is bounded in norm by
$\|u\|_{L^2}$. -/
theorem norm_realFourierCoeff_le {d : ℕ} (u : L2RealTorus d) (m : Fin d → ℤ) :
    ‖realFourierCoeff u m‖ ≤ ‖u‖ := by
  have h := (hasSum_norm_sq_realFourierCoeff u).summable
  have hsq : ‖realFourierCoeff u m‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← (hasSum_norm_sq_realFourierCoeff u).tsum_eq]
    exact Summable.le_tsum h m fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (realFourierCoeff u m), norm_nonneg u]

/-- Synthesize a real $L^2(\mathbb{T}^d, \mathbb{R})$ function from a square-summable sequence. -/
def ofConjSymmCoeffsL2 {d : ℕ} (c : (Fin d → ℤ) → ℂ)
    (hsum : Summable fun m : Fin d → ℤ ↦ ‖c m‖ ^ 2) : L2RealTorus d := by
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  let w : L2ComplexTorus d := (torusFourierEquiv d).symm ⟨c, hmem⟩
  exact Complex.reCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin d))) w

@[simp]
theorem realFourierCoeff_ofConjSymmCoeffsL2 {d : ℕ} (c : (Fin d → ℤ) → ℂ)
    (hconj : ∀ m : Fin d → ℤ, c (-m) = conj (c m))
    (hsum : Summable fun m : Fin d → ℤ ↦ ‖c m‖ ^ 2) (m : Fin d → ℤ) :
    realFourierCoeff (ofConjSymmCoeffsL2 c hsum) m = c m := by
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  let w : L2ComplexTorus d := (torusFourierEquiv d).symm ⟨c, hmem⟩
  have hw_coeff (n : Fin d → ℤ) : mFourierCoeff w n = c n := by
    have h1 := torusFourierEquiv_apply w n
    dsimp [w] at h1
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    exact h1.symm
  let J : ℂ →L[ℝ] ℂ := (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  let wBar : L2ComplexTorus d := J.compLpL 2 volume w
  have hwBar_coeff (n : Fin d → ℤ) : mFourierCoeff wBar n = c n := by
    have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier n x * (w x : ℂ)) :=
      ((Lp.memLp w).integrable one_le_two).bdd_smul 1 (mFourier n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ((mFourier n).norm_coe_le_norm x).trans_eq mFourier_norm)
    have hae : (wBar : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun a ↦ J (w a) :=
      J.coeFn_compLpL (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d)))) w
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have heq : (∫ x, mFourier (-n) x • wBar x) =
        J (∫ x, mFourier n x * w x) := by
      rw [← J.integral_comp_comm hint]
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      have hx' : (wBar : UnitAddTorus (Fin d) → ℂ) x = conj (w x) := hx
      change mFourier (-n) x * (wBar : UnitAddTorus (Fin d) → ℂ) x =
        conj (mFourier n x * w x)
      rw [hx', map_mul, ← mFourier_neg]
    rw [heq]
    have hneg : (∫ x, mFourier n x * w x) = mFourierCoeff w (-n) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg]
      rfl
    change conj (∫ x, mFourier n x * w x) = c n
    rw [hneg, hw_coeff (-n), hconj n, conj_conj]
  have hwBar_eq : wBar = w := UnitAddTorus.eq_of_mFourierCoeff_eq fun n ↦
    (hwBar_coeff n).trans (hw_coeff n).symm
  have hae_real : (realToComplexL2 (ofConjSymmCoeffsL2 c hsum) :
      UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] w := by
    have h1 := coeFn_realToComplexL2 (ofConjSymmCoeffsL2 c hsum)
    have h2 : (ofConjSymmCoeffsL2 c hsum : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
        fun a ↦ (w a).re :=
      Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d)))) w
    have h3 : (wBar : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] fun a ↦ conj (w a) :=
      J.coeFn_compLpL (p := 2) (μ := (volume : Measure (UnitAddTorus (Fin d)))) w
    rw [hwBar_eq] at h3
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    have hx1' : (realToComplexL2 (ofConjSymmCoeffsL2 c hsum) :
        UnitAddTorus (Fin d) → ℂ) x = ((ofConjSymmCoeffsL2 c hsum :
        UnitAddTorus (Fin d) → ℝ) x : ℂ) := hx1
    have hx2' : (ofConjSymmCoeffsL2 c hsum : UnitAddTorus (Fin d) → ℝ) x = (w x).re := hx2
    have hx3' : (w : UnitAddTorus (Fin d) → ℂ) x = conj (w x) := hx3
    rw [hx1', hx2']
    have him : (w x).im = 0 := by
      have h_im := congrArg Complex.im hx3'
      simp only [conj_im] at h_im
      linarith
    exact Complex.ext rfl him.symm
  rw [realFourierCoeff_def, mFourierCoeff_congr_ae_vol hae_real, hw_coeff]

end Papers.arxiv_2408_09004
