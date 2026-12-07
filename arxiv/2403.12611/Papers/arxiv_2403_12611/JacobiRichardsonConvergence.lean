module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.JacobiRichardson

/-!
# Spectral Convergence and Minimal-Norm Characterization of WJR Iteration

Global convergence and minimal Euclidean $2$-norm analysis of the weighted Jacobi-Richardson
(WJR) iteration for the regularized parallel MRI SENSE normal equations:

1. **Unconditional convergence for $0 < \beta < N^2$**: `tendsto_wjrIter_of_beta_mem_Ioo` proves
   convergence of `wjrIter` for arbitrary $k$-space data to the unique solution of the regularized
   SENSE normal equations.
2. **Consistent systems and $\beta = 0$ minimal Euclidean $2$-norm limit**:
   `tendsto_wjrIter_of_consistent` and `tendsto_wjrIter_zero_minimal_l2_norm_of_consistent` handle
   $0 \le \beta < N^2$, even when the normal matrix is singular and blind-coil pixels $\Lambda_0$
   are nonempty.
3. **Multi-coil forward and trigonometric sensitivity models**:
   `senseNormalMatrix_mulVec_normImage`, `tendsto_wjrIter_of_kSpaceData`,
   `tendsto_wjrIter_zero_minimal_l2_norm_of_kSpaceData`, `tendsto_wjrIter_of_beta_mem_Ico`,
   `tendsto_wjrIter_samplingProj_of_beta_mem_Ico`, `tendsto_wjrIter_zero_minimal_l2_norm`,
   `tendsto_wjrIter_zero_samplingProj_minimal_l2_norm`, and `tendsto_toLp_wjrIter_iff`.

## Main declarations

- `Papers.«arxiv-2403.12611».tendsto_wjrIter_of_beta_mem_Ioo`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_of_consistent`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_zero_minimal_l2_norm_of_consistent`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix_mulVec_normImage`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_of_kSpaceData`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_zero_minimal_l2_norm_of_kSpaceData`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_of_beta_mem_Ico`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_samplingProj_of_beta_mem_Ico`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_zero_minimal_l2_norm`,
  `Papers.«arxiv-2403.12611».tendsto_wjrIter_zero_samplingProj_minimal_l2_norm`,
  `Papers.«arxiv-2403.12611».tendsto_toLp_wjrIter_iff`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 4.2 (`\label{sec:ana2}`), Theorem 4.4 (`\label{theoB}`):
  global convergence of Algorithm 3.4 for $0 \le \beta < N^2$, blind-coil reduction on
  $\Lambda_0$, and minimal Euclidean $2$-norm characterization for $\beta = 0$.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2403_12611

/-! ### Global Convergence and Minimal Euclidean $2$-Norm Solution -/

section WJRConvergence

private lemma inner_eigenvectorBasis_wjrScaledMatrix_zero {N Nc : ℕ}
    (ΛP : Finset (Grid2D N)) (sTil : Fin Nc → Grid2D N → ℂ)
    (i : Grid2D N) (v : Grid2D N → ℂ) :
    let hQ₀ := isHermitian_wjrScaledMatrix 0 ΛP sTil
    ⟪hQ₀.eigenvectorBasis i, WithLp.toLp 2 (wjrScaledMatrix 0 ΛP sTil *ᵥ v)⟫_ℂ =
      ((hQ₀.eigenvalues i : ℂ)) * ⟪hQ₀.eigenvectorBasis i, WithLp.toLp 2 v⟫_ℂ := by
  intro hQ₀
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ₀)
    (hQ₀.eigenvectorBasis i) (WithLp.toLp 2 v)
  change ⟪WithLp.toLp 2 (wjrScaledMatrix 0 ΛP sTil *ᵥ ⇑(hQ₀.eigenvectorBasis i)),
    WithLp.toLp 2 v⟫_ℂ =
      ⟪hQ₀.eigenvectorBasis i, WithLp.toLp 2 (wjrScaledMatrix 0 ΛP sTil *ᵥ v)⟫_ℂ at hsym
  rw [← hsym, hQ₀.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ),
    WithLp.toLp_smul, WithLp.toLp_ofLp, inner_smul_left, RCLike.conj_ofReal]; rfl

private lemma inner_eigenvectorBasis_wjrIterMatrix {N Nc : ℕ} (β : ℝ)
    (ΛP : Finset (Grid2D N)) (sTil : Fin Nc → Grid2D N → ℂ)
    (i : Grid2D N) (v : Grid2D N → ℂ) :
    let hQ₀ := isHermitian_wjrScaledMatrix 0 ΛP sTil
    ⟪hQ₀.eigenvectorBasis i, WithLp.toLp 2 (wjrIterMatrix β ΛP sTil *ᵥ v)⟫_ℂ =
      ((1 - (β / (N : ℝ) ^ 2 + hQ₀.eigenvalues i) : ℝ) : ℂ) *
        ⟪hQ₀.eigenvectorBasis i, WithLp.toLp 2 v⟫_ℂ := by
  intro hQ₀
  rw [wjrIterMatrix_eq_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    WithLp.toLp_sub, WithLp.toLp_smul, inner_sub_right, inner_smul_right,
    inner_eigenvectorBasis_wjrScaledMatrix_zero]; push_cast; ring

private lemma scalar_wjr_recurrence {μ : ℝ} {b : ℂ} {c : ℕ → ℂ}
    (hc0 : c 0 = b) (hcs : ∀ κ : ℕ, c (κ + 1) = ((1 - μ : ℝ) : ℂ) * c κ + b)
    (hμ : μ ≠ 0) (κ : ℕ) :
    c κ = (((1 - (1 - μ) ^ (κ + 1)) / μ : ℝ) : ℂ) * b := by
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  induction κ with
  | zero => rw [hc0, pow_one]; push_cast; field_simp [hμC]; ring
  | succ κ ih => rw [hcs κ, ih]; push_cast; field_simp [hμC]; ring

private lemma tendsto_scalar_wjr {μ : ℝ} {b : ℂ} {c : ℕ → ℂ}
    (hc0 : c 0 = b) (hcs : ∀ κ : ℕ, c (κ + 1) = ((1 - μ : ℝ) : ℂ) * c κ + b)
    (hμ₀ : 0 ≤ μ) (hμ₂ : μ < 2) (hb0 : μ = 0 → b = 0) :
    Filter.Tendsto c Filter.atTop (nhds (if μ = 0 then 0 else b / (μ : ℂ))) := by
  by_cases hμ : μ = 0
  · subst hμ
    have hb : b = 0 := hb0 rfl
    have hzero : ∀ κ : ℕ, c κ = 0 := fun κ ↦ by
      induction κ with
      | zero => exact hc0.trans hb
      | succ κ ih => simp [hcs κ, ih, hb]
    have hc_eq : c = fun _ ↦ 0 := funext hzero
    simp only [eq_self, ↓reduceIte, hc_eq]; exact tendsto_const_nhds
  · simp only [hμ, ↓reduceIte]
    have habs : |1 - μ| < 1 := by
      have hpos : 0 < μ := lt_of_le_of_ne hμ₀ (Ne.symm hμ)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hpow : Filter.Tendsto (fun κ : ℕ ↦ (1 - μ) ^ (κ + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp (Filter.tendsto_add_atTop_nat 1)
    have hreal : Filter.Tendsto (fun κ : ℕ ↦ (1 - (1 - μ) ^ (κ + 1)) / μ) Filter.atTop
        (nhds ((1 - 0) / μ)) :=
      (tendsto_const_nhds.sub hpow).div_const μ
    have hcomp : Filter.Tendsto
        (fun κ : ℕ ↦ (((1 - (1 - μ) ^ (κ + 1)) / μ : ℝ) : ℂ) * b) Filter.atTop
        (nhds ((((1 - 0) / μ : ℝ) : ℂ) * b)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).mul tendsto_const_nhds
    have hlim : ((((1 - 0) / μ : ℝ) : ℂ) * b) = b / (μ : ℂ) := by push_cast; ring
    rw [← hlim]
    exact hcomp.congr fun κ ↦ (scalar_wjr_recurrence hc0 hcs hμ κ).symm

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun κ ↦ ∑ i ∈ s, f i κ) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    Continuous (fun v : ι → ℂ ↦ A *ᵥ v) :=
  continuous_pi fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum_finset Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma senseRegMatrix_eq_of_tendsto_wjrIter {N Nc : ℕ} [NeZero N] {β : ℝ}
    {ΛP : Finset (Grid2D N)} {sTil yP : Fin Nc → Grid2D N → ℂ} {mSol : Grid2D N → ℂ}
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    (htend : Filter.Tendsto (wjrIter β ΛP sTil yP) Filter.atTop (nhds mSol)) :
    senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hlhs : Filter.Tendsto (fun κ : ℕ ↦ wjrIter β ΛP sTil yP (κ + 1)) Filter.atTop
      (nhds mSol) := htend.comp (Filter.tendsto_add_atTop_nat 1)
  have hrhs : Filter.Tendsto
      (fun κ : ℕ ↦ wjrIterMatrix β ΛP sTil *ᵥ wjrIter β ΛP sTil yP κ +
        (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP)
      Filter.atTop
      (nhds (wjrIterMatrix β ΛP sTil *ᵥ mSol + (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP)) :=
    (((continuous_mulVec (wjrIterMatrix β ΛP sTil)).tendsto mSol).comp htend).add
      tendsto_const_nhds
  simp_rw [← wjrIter_succ_eq_iterMatrix β ΛP hsTil yP] at hrhs
  have hfix : mSol =
      wjrIterMatrix β ΛP sTil *ᵥ mSol + (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP :=
    tendsto_nhds_unique hlhs hrhs
  rw [wjrIterMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec] at hfix
  have hscaled : wjrScaledMatrix β ΛP sTil *ᵥ mSol =
      (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP := by
    funext n
    have hn := congrFun hfix n
    simp only [Pi.add_apply, Pi.sub_apply] at hn ⊢
    linear_combination hn
  have hmul : ((N : ℂ) ^ 2) • (wjrScaledMatrix β ΛP sTil *ᵥ mSol) =
      ((N : ℂ) ^ 2) • ((((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP) :=
    congrArg (((N : ℂ) ^ 2) • ·) hscaled
  rwa [wjrScaledMatrix_def, Matrix.smul_mulVec, smul_smul, smul_smul,
    mul_inv_cancel₀ hN2, one_smul, one_smul] at hmul

private lemma exists_tendsto_wjrIter_of_kernel_orthog {N Nc : ℕ} [NeZero N] {β : ℝ}
    (ΛP : Finset (Grid2D N)) {sTil : Fin Nc → Grid2D N → ℂ} (yP : Fin Nc → Grid2D N → ℂ)
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    (hβ₀ : 0 ≤ β) (hβN : β < (N : ℝ) ^ 2)
    (hker : ∀ i : Grid2D N,
      β / (N : ℝ) ^ 2 + (isHermitian_wjrScaledMatrix 0 ΛP sTil).eigenvalues i = 0 →
        ⟪(isHermitian_wjrScaledMatrix 0 ΛP sTil).eigenvectorBasis i,
          WithLp.toLp 2 ((((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP)⟫_ℂ = 0) :
    ∃ mSol : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter β ΛP sTil yP) Filter.atTop (nhds mSol) ∧
        senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP := by
  have hNpos : 0 < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2
  have hsTil_le : ∀ n : Grid2D N, coilSumSq sTil n ≤ 1 := fun n ↦ by
    rcases hsTil n with h1 | h0 <;> linarith
  let hQ₀ := isHermitian_wjrScaledMatrix 0 ΛP sTil
  let e := hQ₀.eigenvectorBasis
  let b : Grid2D N → ℂ := (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP
  let μ : Grid2D N → ℝ := fun i ↦ β / (N : ℝ) ^ 2 + hQ₀.eigenvalues i
  let bCoord : Grid2D N → ℂ := fun i ↦ ⟪e i, WithLp.toLp 2 b⟫_ℂ
  let limCoord : Grid2D N → ℂ := fun i ↦ if μ i = 0 then 0 else bCoord i / (μ i : ℂ)
  let mSol : Grid2D N → ℂ := fun n ↦ ∑ i : Grid2D N, limCoord i * (e i) n
  have hcoord_tendsto : ∀ i : Grid2D N,
      Filter.Tendsto (fun κ : ℕ ↦ ⟪e i, WithLp.toLp 2 (wjrIter β ΛP sTil yP κ)⟫_ℂ)
        Filter.atTop (nhds (limCoord i)) := fun i ↦ by
    have hlam0 : 0 ≤ hQ₀.eigenvalues i := by
      simpa using eigenvalues_wjrScaledMatrix_ge 0 ΛP sTil i
    have hlam1 : hQ₀.eigenvalues i ≤ 1 := by
      simpa using eigenvalues_wjrScaledMatrix_le 0 ΛP hsTil_le i
    have hβdiv₀ : 0 ≤ β / (N : ℝ) ^ 2 := div_nonneg hβ₀ hNpos.le
    have hβdiv₁ : β / (N : ℝ) ^ 2 < 1 := (div_lt_one hNpos).mpr hβN
    refine tendsto_scalar_wjr ?_ ?_ (by dsimp [μ]; linarith) (by dsimp [μ]; linarith) (hker i)
    · rw [wjrIter_zero, wjrInitImage_eq_smul_senseRHS]
    · intro κ
      rw [wjrIter_succ_eq_iterMatrix β ΛP hsTil yP κ, WithLp.toLp_add, inner_add_right,
        inner_eigenvectorBasis_wjrIterMatrix]
  have hsum_repr : ∀ (κ : ℕ) (n : Grid2D N),
      wjrIter β ΛP sTil yP κ n =
        ∑ i : Grid2D N, ⟪e i, WithLp.toLp 2 (wjrIter β ΛP sTil yP κ)⟫_ℂ * (e i) n := fun κ n ↦ by
    have hrepr := congrArg (fun u : EuclideanSpace ℂ (Grid2D N) ↦ u n)
      (e.sum_repr' (WithLp.toLp 2 (wjrIter β ΛP sTil yP κ)))
    simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hrepr.symm
  have htend : Filter.Tendsto (wjrIter β ΛP sTil yP) Filter.atTop (nhds mSol) := by
    rw [tendsto_pi_nhds]
    intro n
    have hfun : (fun κ ↦ wjrIter β ΛP sTil yP κ n) =
        fun κ ↦ ∑ i : Grid2D N, ⟪e i, WithLp.toLp 2 (wjrIter β ΛP sTil yP κ)⟫_ℂ * (e i) n :=
      funext fun κ ↦ hsum_repr κ n
    rw [hfun]
    dsimp only [mSol]
    exact tendsto_sum_finset Finset.univ
      (fun i κ ↦ ⟪e i, WithLp.toLp 2 (wjrIter β ΛP sTil yP κ)⟫_ℂ * (e i) n)
      (fun i ↦ limCoord i * (e i) n)
      fun i _ ↦ (hcoord_tendsto i).mul tendsto_const_nhds
  exact ⟨mSol, htend, senseRegMatrix_eq_of_tendsto_wjrIter hsTil htend⟩

/-- For strictly positive regularization $0 < \beta < N^2$ and sensitivity profiles satisfying
`coilSumSq sTil n ∈ {0, 1}`, the weighted Jacobi-Richardson iteration converges for **any**
$k$-space data `yP` (including noisy or inconsistent measurements) to the unique solution of the
regularized SENSE normal equations. -/
theorem tendsto_wjrIter_of_beta_mem_Ioo {N Nc : ℕ} [NeZero N] {β : ℝ}
    (ΛP : Finset (Grid2D N)) {sTil : Fin Nc → Grid2D N → ℂ} (yP : Fin Nc → Grid2D N → ℂ)
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    (hβ₀ : 0 < β) (hβN : β < (N : ℝ) ^ 2) :
    ∃! mSol : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter β ΛP sTil yP) Filter.atTop (nhds mSol) ∧
        senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP := by
  have hNpos : 0 < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2
  obtain ⟨mSol, htend, hsol⟩ :=
    exists_tendsto_wjrIter_of_kernel_orthog ΛP yP hsTil hβ₀.le hβN fun i hi ↦ by
      have hlam0 : 0 ≤ (isHermitian_wjrScaledMatrix 0 ΛP sTil).eigenvalues i := by
        simpa using eigenvalues_wjrScaledMatrix_ge 0 ΛP sTil i
      have hpos : 0 < β / (N : ℝ) ^ 2 := div_pos hβ₀ hNpos
      linarith
  exact ⟨mSol, ⟨htend, hsol⟩, fun m' hm' ↦ tendsto_nhds_unique hm'.1 htend⟩

/-- For $0 \le \beta < N^2$ and sensitivity profiles satisfying `coilSumSq sTil n ∈ {0, 1}`,
whenever the unregularized SENSE normal system is consistent (`senseRHS` lies in the column space
of `senseNormalMatrix`), `wjrIter` converges to a solution of the regularized SENSE system. -/
theorem tendsto_wjrIter_of_consistent {N Nc : ℕ} [NeZero N] {β : ℝ}
    (ΛP : Finset (Grid2D N)) {sTil : Fin Nc → Grid2D N → ℂ} (yP : Fin Nc → Grid2D N → ℂ)
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    (hcons : ∃ mTil : Grid2D N → ℂ, senseNormalMatrix ΛP sTil *ᵥ mTil = senseRHS ΛP sTil yP)
    (hβ₀ : 0 ≤ β) (hβN : β < (N : ℝ) ^ 2) :
    ∃ mSol : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter β ΛP sTil yP) Filter.atTop (nhds mSol) ∧
        senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP := by
  have hNpos : 0 < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2
  rcases hcons with ⟨mTil, hmTil⟩
  refine exists_tendsto_wjrIter_of_kernel_orthog ΛP yP hsTil hβ₀ hβN fun i hi ↦ ?_
  have hlam0 : 0 ≤ (isHermitian_wjrScaledMatrix 0 ΛP sTil).eigenvalues i := by
    simpa using eigenvalues_wjrScaledMatrix_ge 0 ΛP sTil i
  have hβdiv₀ : 0 ≤ β / (N : ℝ) ^ 2 := div_nonneg hβ₀ hNpos.le
  have hlam_zero : (isHermitian_wjrScaledMatrix 0 ΛP sTil).eigenvalues i = 0 := by linarith
  have hb : (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP = wjrScaledMatrix 0 ΛP sTil *ᵥ mTil := by
    rw [← hmTil, wjrScaledMatrix_zero, Matrix.smul_mulVec]
  rw [hb, inner_eigenvectorBasis_wjrScaledMatrix_zero, hlam_zero]
  simp

private lemma inner_wjrIter_zero_eq_zero_of_ker {N Nc : ℕ} [NeZero N]
    (ΛP : Finset (Grid2D N)) {sTil : Fin Nc → Grid2D N → ℂ} (yP : Fin Nc → Grid2D N → ℂ)
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    {mTil d : Grid2D N → ℂ} (hmTil : senseNormalMatrix ΛP sTil *ᵥ mTil = senseRHS ΛP sTil yP)
    (hd : senseNormalMatrix ΛP sTil *ᵥ d = 0) (κ : ℕ) :
    ⟪WithLp.toLp 2 (wjrIter 0 ΛP sTil yP κ), WithLp.toLp 2 d⟫_ℂ = 0 := by
  have hQd : wjrScaledMatrix 0 ΛP sTil *ᵥ d = 0 := by
    rw [wjrScaledMatrix_zero, Matrix.smul_mulVec, hd, smul_zero]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_wjrScaledMatrix 0 ΛP sTil)
  have hQ_orth : ∀ u : Grid2D N → ℂ,
      ⟪WithLp.toLp 2 (wjrScaledMatrix 0 ΛP sTil *ᵥ u), WithLp.toLp 2 d⟫_ℂ = 0 := fun u ↦ by
    have h := hsym (WithLp.toLp 2 u) (WithLp.toLp 2 d)
    change ⟪WithLp.toLp 2 (wjrScaledMatrix 0 ΛP sTil *ᵥ u), WithLp.toLp 2 d⟫_ℂ =
      ⟪WithLp.toLp 2 u, WithLp.toLp 2 (wjrScaledMatrix 0 ΛP sTil *ᵥ d)⟫_ℂ at h
    rw [h, hQd, WithLp.toLp_zero, inner_zero_right]
  have hb : (((N : ℂ) ^ 2)⁻¹) • senseRHS ΛP sTil yP = wjrScaledMatrix 0 ΛP sTil *ᵥ mTil := by
    rw [← hmTil, wjrScaledMatrix_zero, Matrix.smul_mulVec]
  induction κ with
  | zero =>
    rw [wjrIter_zero, wjrInitImage_eq_smul_senseRHS, hb]
    exact hQ_orth mTil
  | succ κ ih =>
    rw [wjrIter_succ_eq_iterMatrix 0 ΛP hsTil yP κ, wjrIterMatrix_def, Matrix.sub_mulVec,
      Matrix.one_mulVec, hb, WithLp.toLp_add, WithLp.toLp_sub, inner_add_left, inner_sub_left,
      ih, hQ_orth (wjrIter 0 ΛP sTil yP κ), hQ_orth mTil]
    simp

/-- For $\beta = 0$, whenever `coilSumSq sTil n ∈ {0, 1}` and the unregularized SENSE normal
system is consistent, `wjrIter 0 ΛP sTil yP` converges to the unique minimal Euclidean $2$-norm
solution `mMin`, satisfying $\|m_{\min}\|_2 \le \|x\|_2$ with equality iff $x = m_{\min}$. -/
theorem tendsto_wjrIter_zero_minimal_l2_norm_of_consistent {N Nc : ℕ} [NeZero N]
    (ΛP : Finset (Grid2D N)) {sTil : Fin Nc → Grid2D N → ℂ} (yP : Fin Nc → Grid2D N → ℂ)
    (hsTil : ∀ n : Grid2D N, coilSumSq sTil n = 1 ∨ coilSumSq sTil n = 0)
    (hcons : ∃ mTil : Grid2D N → ℂ, senseNormalMatrix ΛP sTil *ᵥ mTil = senseRHS ΛP sTil yP) :
    ∃! mMin : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter 0 ΛP sTil yP) Filter.atTop (nhds mMin) ∧
        senseRegMatrix 0 ΛP sTil *ᵥ mMin = senseRHS ΛP sTil yP ∧
        ∀ x : Grid2D N → ℂ,
          senseRegMatrix 0 ΛP sTil *ᵥ x = senseRHS ΛP sTil yP →
            ((∑ n : Grid2D N, ‖mMin n‖ ^ 2) ≤ ∑ n : Grid2D N, ‖x n‖ ^ 2) ∧
              ‖WithLp.toLp 2 mMin‖ ≤ ‖WithLp.toLp 2 x‖ ∧
              (((∑ n : Grid2D N, ‖x n‖ ^ 2) = ∑ n : Grid2D N, ‖mMin n‖ ^ 2) ↔ x = mMin) ∧
              (‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 mMin‖ ↔ x = mMin) := by
  have hNpos : 0 < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2
  obtain ⟨mMin, htend, hsol⟩ :=
    tendsto_wjrIter_of_consistent ΛP yP hsTil hcons (le_refl 0) hNpos
  rcases hcons with ⟨mTil, hmTil⟩
  have htoLp_tend : Filter.Tendsto (fun κ : ℕ ↦ WithLp.toLp 2 (wjrIter 0 ΛP sTil yP κ))
      Filter.atTop (nhds (WithLp.toLp 2 mMin)) :=
    ((PiLp.continuous_toLp 2 fun _ : Grid2D N ↦ ℂ).tendsto mMin).comp htend
  refine ⟨mMin, ⟨htend, hsol, fun x hx ↦ ?_⟩, fun m' hm' ↦ tendsto_nhds_unique hm'.1 htend⟩
  have hd : senseNormalMatrix ΛP sTil *ᵥ (x - mMin) = 0 := by
    rw [Matrix.mulVec_sub, ← senseRegMatrix_zero, hx, hsol, sub_self]
  have horth_iter : ∀ κ : ℕ,
      ⟪WithLp.toLp 2 (wjrIter 0 ΛP sTil yP κ), WithLp.toLp 2 (x - mMin)⟫_ℂ = 0 :=
    inner_wjrIter_zero_eq_zero_of_ker ΛP yP hsTil hmTil hd
  have horth : ⟪WithLp.toLp 2 mMin, WithLp.toLp 2 (x - mMin)⟫_ℂ = 0 := by
    have hcont : Filter.Tendsto
        (fun κ : ℕ ↦ ⟪WithLp.toLp 2 (wjrIter 0 ΛP sTil yP κ), WithLp.toLp 2 (x - mMin)⟫_ℂ)
        Filter.atTop (nhds ⟪WithLp.toLp 2 mMin, WithLp.toLp 2 (x - mMin)⟫_ℂ) :=
      (continuous_inner.tendsto _).comp (htoLp_tend.prodMk_nhds tendsto_const_nhds)
    simp_rw [horth_iter] at hcont
    exact tendsto_nhds_unique hcont tendsto_const_nhds
  have hpyth : ‖WithLp.toLp 2 x‖ ^ 2 =
      ‖WithLp.toLp 2 mMin‖ ^ 2 + ‖WithLp.toLp 2 (x - mMin)‖ ^ 2 := by
    have hadd : WithLp.toLp 2 x = WithLp.toLp 2 mMin + WithLp.toLp 2 (x - mMin) := by
      rw [← WithLp.toLp_add, add_sub_cancel]
    rw [hadd]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hdiff_nonneg : 0 ≤ ‖WithLp.toLp 2 (x - mMin)‖ ^ 2 := sq_nonneg _
  have hsq_le : ‖WithLp.toLp 2 mMin‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by linarith
  have hsum_le : (∑ n : Grid2D N, ‖mMin n‖ ^ 2) ≤ ∑ n : Grid2D N, ‖x n‖ ^ 2 := by
    rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq_le
  have hnorm_le : ‖WithLp.toLp 2 mMin‖ ≤ ‖WithLp.toLp 2 x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hsq_eq_iff : ‖WithLp.toLp 2 x‖ ^ 2 = ‖WithLp.toLp 2 mMin‖ ^ 2 ↔ x = mMin := by
    constructor
    · intro heq
      have h0 : ‖WithLp.toLp 2 (x - mMin)‖ ^ 2 = 0 := by linarith
      have hnorm0 : ‖WithLp.toLp 2 (x - mMin)‖ = 0 := sq_eq_zero_iff.mp h0
      have hlp0 : WithLp.toLp 2 (x - mMin) = 0 := norm_eq_zero.mp hnorm0
      exact sub_eq_zero.mp (congrArg WithLp.ofLp hlp0)
    · rintro rfl; rfl
  have hsum_eq_iff : ((∑ n : Grid2D N, ‖x n‖ ^ 2) = ∑ n : Grid2D N, ‖mMin n‖ ^ 2) ↔ x = mMin := by
    rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
    exact hsq_eq_iff
  have hnorm_eq_iff : ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 mMin‖ ↔ x = mMin := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hsq_eq_iff
  exact ⟨hsum_le, hnorm_le, hsum_eq_iff, hnorm_eq_iff⟩

/-- Under $y_{\mathcal P}^{(j)} = \mathcal{P} \mathcal{F}(m \circ s^{(j)})$ on
$\Lambda_{\mathcal P}$ and $\mathrm{coilSumSq}\, s\, n > 0$ for all $n \in S_N(m)$, the
SOS-rescaled image $\tilde{m}_n = (\mathrm{coilSumSq}\, s\, n)^{1/2} m_n$ is an exact solution of
the unregularized SENSE normal equations with `normCoilSensitivity 0 s`. -/
theorem senseNormalMatrix_mulVec_normImage {N Nc : ℕ} (ΛP : Finset (Grid2D N))
    (m : Grid2D N → ℂ) (s : Fin Nc → Grid2D N → ℂ) {yP : Fin Nc → Grid2D N → ℂ}
    (hyP : ∀ j, samplingProj ΛP *ᵥ yP j = samplingProj ΛP *ᵥ kSpaceData m (s j))
    (hpos : ∀ n : Grid2D N, m n ≠ 0 → 0 < coilSumSq s n) :
    senseNormalMatrix ΛP (normCoilSensitivity 0 s) *ᵥ
      (fun n ↦ m n * (Real.sqrt (coilSumSq s n) : ℂ)) =
        senseRHS ΛP (normCoilSensitivity 0 s) yP := by
  have hprod : ∀ j : Fin Nc,
      normCoilSensitivity 0 s j * (fun n ↦ m n * (Real.sqrt (coilSumSq s n) : ℂ)) =
        m * s j := fun j ↦ by
    funext n
    simp only [Pi.mul_apply]
    by_cases hm : m n = 0
    · simp [hm]
    · have hcs : 0 < coilSumSq s n := hpos n hm
      have hsqrt : (Real.sqrt (coilSumSq s n) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hcs).ne'
      rw [normCoilSensitivity_of_lt j hcs]
      calc ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹ * s j n) * (m n * (Real.sqrt (coilSumSq s n) : ℂ))
        _ = m n * s j n * ((Real.sqrt (coilSumSq s n) : ℂ)⁻¹ *
            (Real.sqrt (coilSumSq s n) : ℂ)) := by ring
        _ = m n * s j n := by rw [inv_mul_cancel₀ hsqrt, mul_one]
  rw [senseNormalMatrix_mulVec, senseRHS_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [senseCoilMatrix_mulVec, hprod j, ← kSpaceData_def, ← hyP j]

/-- Convergence of `wjrIter` for $0 \le \beta < N^2$ under the discrete multi-coil forward model
with arbitrary spatial sensitivity profiles `s` satisfying $\sum_j |s_n^{(j)}|^2 > 0$ on the
support of $m$. -/
theorem tendsto_wjrIter_of_kSpaceData {N Nc : ℕ} [NeZero N] {β : ℝ}
    (ΛP : Finset (Grid2D N)) (m : Grid2D N → ℂ) (s : Fin Nc → Grid2D N → ℂ)
    {yP : Fin Nc → Grid2D N → ℂ}
    (hyP : ∀ j, samplingProj ΛP *ᵥ yP j = samplingProj ΛP *ᵥ kSpaceData m (s j))
    (hpos : ∀ n : Grid2D N, m n ≠ 0 → 0 < coilSumSq s n)
    (hβ₀ : 0 ≤ β) (hβN : β < (N : ℝ) ^ 2) :
    ∃ mSol : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter β ΛP (normCoilSensitivity 0 s) yP) Filter.atTop (nhds mSol) ∧
        senseRegMatrix β ΛP (normCoilSensitivity 0 s) *ᵥ mSol =
          senseRHS ΛP (normCoilSensitivity 0 s) yP :=
  tendsto_wjrIter_of_consistent ΛP yP (coilSumSq_normCoilSensitivity_eq_one_or_zero (le_refl 0) s)
    ⟨_, senseNormalMatrix_mulVec_normImage ΛP m s hyP hpos⟩ hβ₀ hβN

/-- Unique minimal Euclidean $2$-norm convergence of `wjrIter 0` under the discrete multi-coil
forward model with sensitivity profiles `s` satisfying $\sum_j |s_n^{(j)}|^2 > 0$ on the support
of $m$. -/
theorem tendsto_wjrIter_zero_minimal_l2_norm_of_kSpaceData {N Nc : ℕ} [NeZero N]
    (ΛP : Finset (Grid2D N)) (m : Grid2D N → ℂ) (s : Fin Nc → Grid2D N → ℂ)
    {yP : Fin Nc → Grid2D N → ℂ}
    (hyP : ∀ j, samplingProj ΛP *ᵥ yP j = samplingProj ΛP *ᵥ kSpaceData m (s j))
    (hpos : ∀ n : Grid2D N, m n ≠ 0 → 0 < coilSumSq s n) :
    let sTil := normCoilSensitivity 0 s
    ∃! mMin : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter 0 ΛP sTil yP) Filter.atTop (nhds mMin) ∧
        senseRegMatrix 0 ΛP sTil *ᵥ mMin = senseRHS ΛP sTil yP ∧
        ∀ x : Grid2D N → ℂ,
          senseRegMatrix 0 ΛP sTil *ᵥ x = senseRHS ΛP sTil yP →
            ((∑ n : Grid2D N, ‖mMin n‖ ^ 2) ≤ ∑ n : Grid2D N, ‖x n‖ ^ 2) ∧
              ‖WithLp.toLp 2 mMin‖ ≤ ‖WithLp.toLp 2 x‖ ∧
              (((∑ n : Grid2D N, ‖x n‖ ^ 2) = ∑ n : Grid2D N, ‖mMin n‖ ^ 2) ↔ x = mMin) ∧
              (‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 mMin‖ ↔ x = mMin) :=
  tendsto_wjrIter_zero_minimal_l2_norm_of_consistent ΛP yP
    (coilSumSq_normCoilSensitivity_eq_one_or_zero (le_refl 0) s)
    ⟨_, senseNormalMatrix_mulVec_normImage ΛP m s hyP hpos⟩

/-- Global convergence of the weighted Jacobi-Richardson iteration for $0 \le \beta < N^2$ under
the discrete multi-coil $k$-space model $\mathbf{y}^{(j)} = \mathcal{F}(\mathbf{m} \circ
\mathbf{s}^{(j)})$ and bivariate trigonometric polynomial sensitivity model
$\mathbf{s}^{(j)} = \mathbf{W} \mathbf{c}^{(j)}$ with $\sum_{j=0}^{N_c-1} |s_n^{(j)}|^2 > 0$ on
the support of $\mathbf{m}$. -/
theorem tendsto_wjrIter_of_beta_mem_Ico {N L Nc : ℕ} [NeZero N] {β : ℝ}
    (ΛP : Finset (Grid2D N)) (m : Grid2D N → ℂ) (c : Fin Nc → Grid2D L → ℂ)
    {y : Fin Nc → Grid2D N → ℂ}
    (hy : ∀ j, y j = kSpaceData m (coilSensitivity (N := N) (c j)))
    (hpos : ∀ n : Grid2D N,
      m n ≠ 0 → 0 < coilSumSq (fun j ↦ coilSensitivity (N := N) (c j)) n)
    (hβ₀ : 0 ≤ β) (hβN : β < (N : ℝ) ^ 2) :
    let sTil := normCoilSensitivity 0 (fun j ↦ coilSensitivity (N := N) (c j))
    ∃ mSol : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter β ΛP sTil y) Filter.atTop (nhds mSol) ∧
        senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil y :=
  tendsto_wjrIter_of_kSpaceData ΛP m (fun j ↦ coilSensitivity (N := N) (c j))
    (fun j ↦ by rw [hy j]) hpos hβ₀ hβN

/-- Global convergence of the weighted Jacobi-Richardson iteration for $0 \le \beta < N^2$ from
subsampled $k$-space measurements $\mathbf{y}_{\mathcal P}^{(j)} = \mathcal{P} \mathbf{y}^{(j)}$
under the trigonometric polynomial coil sensitivity model. -/
theorem tendsto_wjrIter_samplingProj_of_beta_mem_Ico {N L Nc : ℕ} [NeZero N] {β : ℝ}
    (ΛP : Finset (Grid2D N)) (m : Grid2D N → ℂ) (c : Fin Nc → Grid2D L → ℂ)
    {yP : Fin Nc → Grid2D N → ℂ}
    (hyP : ∀ j, samplingProj ΛP *ᵥ yP j =
      samplingProj ΛP *ᵥ kSpaceData m (coilSensitivity (N := N) (c j)))
    (hpos : ∀ n : Grid2D N,
      m n ≠ 0 → 0 < coilSumSq (fun j ↦ coilSensitivity (N := N) (c j)) n)
    (hβ₀ : 0 ≤ β) (hβN : β < (N : ℝ) ^ 2) :
    let sTil := normCoilSensitivity 0 (fun j ↦ coilSensitivity (N := N) (c j))
    ∃ mSol : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter β ΛP sTil yP) Filter.atTop (nhds mSol) ∧
        senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP :=
  tendsto_wjrIter_of_kSpaceData ΛP m (fun j ↦ coilSensitivity (N := N) (c j)) hyP hpos hβ₀ hβN

/-- For $\beta = 0$, under the discrete multi-coil $k$-space model and trigonometric polynomial
coil sensitivity model with $\sum_{j=0}^{N_c-1} |s_n^{(j)}|^2 > 0$ on the support of $\mathbf{m}$,
the weighted Jacobi-Richardson iteration converges to the unique solution of the unregularized
SENSE normal equations of minimal Euclidean $2$-norm, even when the normal matrix is singular and
$\Lambda_0$ is nonempty. -/
theorem tendsto_wjrIter_zero_minimal_l2_norm {N L Nc : ℕ} [NeZero N]
    (ΛP : Finset (Grid2D N)) (m : Grid2D N → ℂ) (c : Fin Nc → Grid2D L → ℂ)
    {y : Fin Nc → Grid2D N → ℂ}
    (hy : ∀ j, y j = kSpaceData m (coilSensitivity (N := N) (c j)))
    (hpos : ∀ n : Grid2D N,
      m n ≠ 0 → 0 < coilSumSq (fun j ↦ coilSensitivity (N := N) (c j)) n) :
    let sTil := normCoilSensitivity 0 (fun j ↦ coilSensitivity (N := N) (c j))
    ∃! mMin : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter 0 ΛP sTil y) Filter.atTop (nhds mMin) ∧
        senseRegMatrix 0 ΛP sTil *ᵥ mMin = senseRHS ΛP sTil y ∧
        ∀ x : Grid2D N → ℂ,
          senseRegMatrix 0 ΛP sTil *ᵥ x = senseRHS ΛP sTil y →
            ((∑ n : Grid2D N, ‖mMin n‖ ^ 2) ≤ ∑ n : Grid2D N, ‖x n‖ ^ 2) ∧
              ‖WithLp.toLp 2 mMin‖ ≤ ‖WithLp.toLp 2 x‖ ∧
              (((∑ n : Grid2D N, ‖x n‖ ^ 2) = ∑ n : Grid2D N, ‖mMin n‖ ^ 2) ↔ x = mMin) ∧
              (‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 mMin‖ ↔ x = mMin) :=
  tendsto_wjrIter_zero_minimal_l2_norm_of_kSpaceData ΛP m
    (fun j ↦ coilSensitivity (N := N) (c j)) (fun j ↦ by rw [hy j]) hpos

/-- Subsampled-measurement counterpart of minimal Euclidean $2$-norm WJR convergence for
$\beta = 0$ from incomplete $k$-space data $\mathbf{y}_{\mathcal P}^{(j)}$ agreeing with
$\mathcal{F}(\mathbf{m} \circ \mathbf{W} \mathbf{c}^{(j)})$ on $\Lambda_{\mathcal P}$. -/
theorem tendsto_wjrIter_zero_samplingProj_minimal_l2_norm {N L Nc : ℕ} [NeZero N]
    (ΛP : Finset (Grid2D N)) (m : Grid2D N → ℂ) (c : Fin Nc → Grid2D L → ℂ)
    {yP : Fin Nc → Grid2D N → ℂ}
    (hyP : ∀ j, samplingProj ΛP *ᵥ yP j =
      samplingProj ΛP *ᵥ kSpaceData m (coilSensitivity (N := N) (c j)))
    (hpos : ∀ n : Grid2D N,
      m n ≠ 0 → 0 < coilSumSq (fun j ↦ coilSensitivity (N := N) (c j)) n) :
    let sTil := normCoilSensitivity 0 (fun j ↦ coilSensitivity (N := N) (c j))
    ∃! mMin : Grid2D N → ℂ,
      Filter.Tendsto (wjrIter 0 ΛP sTil yP) Filter.atTop (nhds mMin) ∧
        senseRegMatrix 0 ΛP sTil *ᵥ mMin = senseRHS ΛP sTil yP ∧
        ∀ x : Grid2D N → ℂ,
          senseRegMatrix 0 ΛP sTil *ᵥ x = senseRHS ΛP sTil yP →
            ((∑ n : Grid2D N, ‖mMin n‖ ^ 2) ≤ ∑ n : Grid2D N, ‖x n‖ ^ 2) ∧
              ‖WithLp.toLp 2 mMin‖ ≤ ‖WithLp.toLp 2 x‖ ∧
              (((∑ n : Grid2D N, ‖x n‖ ^ 2) = ∑ n : Grid2D N, ‖mMin n‖ ^ 2) ↔ x = mMin) ∧
              (‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 mMin‖ ↔ x = mMin) :=
  tendsto_wjrIter_zero_minimal_l2_norm_of_kSpaceData ΛP m
    (fun j ↦ coilSensitivity (N := N) (c j)) hyP hpos

/-- Convergence of `wjrIter` in `EuclideanSpace ℂ (Grid2D N)` (`ℓ²` topology via `WithLp.toLp 2`)
is equivalent to convergence in `Grid2D N → ℂ`. -/
@[simp] theorem tendsto_toLp_wjrIter_iff {N Nc : ℕ} {β : ℝ}
    {ΛP : Finset (Grid2D N)} {sTil yP : Fin Nc → Grid2D N → ℂ} {mSol : Grid2D N → ℂ} :
    Filter.Tendsto (fun κ ↦ WithLp.toLp 2 (wjrIter β ΛP sTil yP κ)) Filter.atTop
      (nhds (WithLp.toLp 2 mSol)) ↔
      Filter.Tendsto (wjrIter β ΛP sTil yP) Filter.atTop (nhds mSol) :=
  ⟨fun h ↦ ((PiLp.continuous_ofLp 2 fun _ : Grid2D N ↦ ℂ).tendsto (WithLp.toLp 2 mSol)).comp h,
    fun h ↦ ((PiLp.continuous_toLp 2 fun _ : Grid2D N ↦ ℂ).tendsto mSol).comp h⟩

end WJRConvergence

end Papers.arxiv_2403_12611
