module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, "Partial
   reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility",
   arXiv:2410.04475 (v1), https://arxiv.org/abs/2410.04475v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2410_04475.PrecodingCarriers

import Mathlib.Tactic.LinearCombination

/-!
# Wideband Covariance Eigenvector Prediction and Prediction Error Bounds

Formalizes Section III-A (`bare_jrnl.tex:521-552`) and Appendix A (`bare_jrnl.tex:754-818`) of
`arXiv:2410.04475v1`: asymptotic exponential-weight eigenvector estimation (`Theorem 1`,
`Appendix Theorem 1`) on both full and JADD-truncated 3GPP multipath channels, time-dependent
asymptotic path-gain Gram convergence under antenna-dependent delays and Dopplers, and normalized
squared prediction error bounds (`1 - η` for orthogonal or single-antenna channels, and the sharp
multi-antenna repair `(tr S / χ) * (1 - η)` accounting for cross-antenna Gram coupling), all
under standard Lean axioms. For Prony Hankel recovery and periodic exponential weight
interpolation from `N_svd ≥ 2 * L` samples, see `Papers.arxiv_2410_04475.PronyInterpolation`.

## Main declarations

- `Papers.arxiv_2410_04475.tendsto_norm_linearCombChannel_sub_exponentialWeight_zero`,
  `Papers.arxiv_2410_04475.tendsto_truncatedDftChannel_sub_exponentialWeight_zero`,
  `Papers.arxiv_2410_04475.tendsto_fullDftChannel_sub_exponentialWeight_zero`,
  `Papers.arxiv_2410_04475.tendsto_truncatedDftChannel_eigenvector_exponentialWeight_zero`:
  asymptotic `(N_t, N_f) → ∞` filter limits for exponential-weight approximation of linear
  combinations and truncated wideband eigenvectors.
- `Papers.arxiv_2410_04475.asymptoticPathGram`,
  `Papers.arxiv_2410_04475.asymptoticTimeDependentPathGram`,
  `Papers.arxiv_2410_04475.tendsto_channelGramMatrix_multipathChannel`,
  `Papers.arxiv_2410_04475.tendsto_channelGramMatrix_multipathChannel_timeDependent`,
  `Papers.arxiv_2410_04475.tendsto_multipath_eigenvector_exponentialWeight`,
  `Papers.arxiv_2410_04475.tendsto_truncated_multipath_eigenvector_exponentialWeight`:
  3GPP multipath Gram convergence (for shared and antenna-dependent delays/Dopplers) and
  unconditional simple-eigenvector exponential-weight convergence on full and JADD-truncated
  multipath channels as `(N_t, N_f) → ∞`.
- `Papers.arxiv_2410_04475.normalizedSqError`,
  `Papers.arxiv_2410_04475.normalizedSqError_le_one_sub_eta_of_orthogonal`,
  `Papers.arxiv_2410_04475.empiricalMean_normalizedSqError_le_one_sub_eta_of_orthogonal`,
  `Papers.arxiv_2410_04475.empiricalMean_normalizedSqError_le_one_sub_eta_fin_one`,
  `Papers.arxiv_2410_04475.normalizedSqError_le_trace_div_eigenvalue_mul_one_sub_eta`,
  `Papers.arxiv_2410_04475.empiricalMean_normalizedSqError_le_mul_one_sub_eta`: single-subframe
  and `N_L`-subframe empirical normalized prediction error bounds in orthogonal/single-antenna
  and correlated multi-antenna regimes.

## Source correspondence

- `Theorem 1`, `theorem Ns equation`, `Appendix Theorem 1` (`bare_jrnl.tex:541-550, 754-818`):
  `tendsto_truncatedDftChannel_sub_exponentialWeight_zero`,
  `tendsto_multipath_eigenvector_exponentialWeight`,
  `tendsto_truncated_multipath_eigenvector_exponentialWeight`,
  `normalizedSqError_le_one_sub_eta_of_orthogonal`,
  `empiricalMean_normalizedSqError_le_one_sub_eta_of_orthogonal`,
  `empiricalMean_normalizedSqError_le_one_sub_eta_fin_one`,
  `normalizedSqError_le_trace_div_eigenvalue_mul_one_sub_eta`,
  `empiricalMean_normalizedSqError_le_mul_one_sub_eta`.

## Formalization notes

- For `N_r ≥ 2` correlated UE antenna channels, cross-antenna Gram coupling can cause the literal
  Theorem 1 normalized prediction error bound `1 - η` (`bare_jrnl.tex:546, 813-815`) to be
  exceeded; the bound holds for `N_r = 1` or pairwise orthogonal antenna channels and repairs to
  `(tr S / χ) * (1 - η)` in `normalizedSqError_le_trace_div_eigenvalue_mul_one_sub_eta` (see
  `Papers/arxiv_2410_04475/Counterexamples.lean` and `Papers/arxiv_2410_04475/README.md`).
-/

public section

namespace Papers.arxiv_2410_04475

open Matrix MeasureTheory Filter
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder Topology

/-! ### Section 1: Asymptotic Exponential-Weight Eigenvector Estimation -/

private lemma tendsto_sum {α β γ : Type*} [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {l : Filter α} (s : Finset γ) {f : γ → α → β} {g : γ → β}
    (hf : ∀ c ∈ s, Tendsto (f c) l (𝓝 (g c))) :
    Tendsto (fun a ↦ ∑ c ∈ s, f c a) l (𝓝 (∑ c ∈ s, g c)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert c s hcs ih =>
    simpa [Finset.sum_insert hcs] using
      (hf c (Finset.mem_insert_self c s)).add (ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))

/-- Totalized 2D Kronecker DFT basis agreeing with `twoDimDftBasis` when `N_f, N_t ≠ 0`. -/
noncomputable def twoDimDftBasisTotal (N_f N_t : ℕ) :
    OrthonormalBasis (Fin N_f × Fin N_t) ℂ (EuclideanSpace ℂ (Fin N_f × Fin N_t)) :=
  if h : N_f ≠ 0 ∧ N_t ≠ 0 then
    have : NeZero N_f := ⟨h.1⟩; have : NeZero N_t := ⟨h.2⟩; twoDimDftBasis N_f N_t
  else EuclideanSpace.basisFun (Fin N_f × Fin N_t) ℂ
@[simp] theorem twoDimDftBasisTotal_eq (N_f N_t : ℕ) [NeZero N_f] [NeZero N_t] :
    twoDimDftBasisTotal N_f N_t = twoDimDftBasis N_f N_t := by
  simp [twoDimDftBasisTotal, NeZero.ne N_f, NeZero.ne N_t]

/-- General filter limit for exponential-weight approximation of channel linear combinations. -/
theorem tendsto_norm_linearCombChannel_sub_exponentialWeight_zero {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ a, Fintype (ι a)] {N_r : ℕ} {L : Fin N_r → ℕ}
    {h : (a : α) → Fin N_r → EuclideanSpace ℂ (ι a)} {lam : α → Fin N_r → ℂ}
    (b : (j : Fin N_r) → Fin (L j) → ℂ) (w : (j : Fin N_r) → Fin (L j) → ℝ) (t : ℝ)
    (hbound : ∀ j, ∃ B : ℝ, ∀ᶠ a in l, ‖h a j‖ ≤ B)
    (hlam : ∀ j, Tendsto (fun a ↦ lam a j) l (𝓝 (exponentialWeight (b j) (w j) t))) :
    Tendsto (fun a ↦ ‖linearCombChannel (h a) (lam a) -
      linearCombChannel (h a) (fun j ↦ exponentialWeight (b j) (w j) t)‖) l (𝓝 0) := by
  choose B hB using hbound
  have hlim : Tendsto (fun a ↦ ∑ j, ‖lam a j - exponentialWeight (b j) (w j) t‖ * max (B j) 0) l
      (𝓝 0) := by
    simpa using tendsto_sum Finset.univ fun j _ ↦ (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (hlam j))).mul_const _
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_all.mpr fun j ↦
    (hB j).mono fun a ha ↦ ha.trans (le_max_left _ 0)).mono fun a ha ↦ ?_) hlim
  rw [← linearCombChannel_sub_right, linearCombChannel_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (ha j) (norm_nonneg _))

section AsymptoticDftWeights
variable {N_r : ℕ} {L : Fin N_r → ℕ} {g : (nm : ℕ × ℕ) → Fin N_r → Fin nm.2 × Fin nm.1 → ℂ}
  {lam : ℕ × ℕ → Fin N_r → ℂ} (b : (j : Fin N_r) → Fin (L j) → ℂ)
  (w : (j : Fin N_r) → Fin (L j) → ℝ) (t : ℝ)
/-- Asymptotic `(N_t, N_f) → ∞` exponential-weight estimation of truncated eigenvectors. -/
theorem tendsto_truncatedDftChannel_sub_exponentialWeight_zero
    {S : (nm : ℕ × ℕ) → Fin N_r → Finset (Fin nm.2 × Fin nm.1)}
    (hpow : ∀ j, ∃ B : ℝ, ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, ∑ n ∈ S nm j, ‖g nm j n‖ ^ 2 ≤ B ^ 2)
    (hlam : ∀ j, Tendsto (fun nm : ℕ × ℕ ↦ lam nm j) (atTop ×ˢ atTop)
      (𝓝 (exponentialWeight (b j) (w j) t))) :
    Tendsto (fun nm : ℕ × ℕ ↦ ‖linearCombChannel (fun j ↦ truncatedDftChannel
        (twoDimDftBasisTotal nm.2 nm.1) (S nm j) (g nm j)) (lam nm) - linearCombChannel
      (fun j ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j) (g nm j))
      (fun j ↦ exponentialWeight (b j) (w j) t)‖) (atTop ×ˢ atTop) (𝓝 0) := by
  refine tendsto_norm_linearCombChannel_sub_exponentialWeight_zero b w t (fun j ↦ ?_) hlam
  obtain ⟨B, hB⟩ := hpow j; refine ⟨Real.sqrt (B ^ 2), hB.mono fun nm hnm ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_truncatedDftChannel]; exact Real.sqrt_le_sqrt hnm

/-- Asymptotic `(N_t, N_f) → ∞` exponential-weight estimation of full downlink eigenvectors. -/
theorem tendsto_fullDftChannel_sub_exponentialWeight_zero (hpow : ∀ j, ∃ B : ℝ, ∀ᶠ nm : ℕ × ℕ in
      atTop ×ˢ atTop, ∑ n : Fin nm.2 × Fin nm.1, ‖g nm j n‖ ^ 2 ≤ B ^ 2)
    (hlam : ∀ j, Tendsto (fun nm : ℕ × ℕ ↦ lam nm j) (atTop ×ˢ atTop)
      (𝓝 (exponentialWeight (b j) (w j) t))) :
    Tendsto (fun nm : ℕ × ℕ ↦ ‖linearCombChannel
        (fun j ↦ fullDftChannel (twoDimDftBasisTotal nm.2 nm.1) (g nm j)) (lam nm) -
      linearCombChannel (fun j ↦ fullDftChannel (twoDimDftBasisTotal nm.2 nm.1) (g nm j))
        (fun j ↦ exponentialWeight (b j) (w j) t)‖) (atTop ×ˢ atTop) (𝓝 0) := by
  simpa only [truncatedDftChannel_univ] using tendsto_truncatedDftChannel_sub_exponentialWeight_zero
    (S := fun _ _ ↦ Finset.univ) b w t hpow hlam

/-- Asymptotic `(N_t, N_f) → ∞` exponential-weight convergence for eigenvectors of the truncated
wideband covariance matrix whenever their canonical channel weights converge to `exponentialWeight`.
-/
theorem tendsto_truncatedDftChannel_eigenvector_exponentialWeight_zero
    {S : (nm : ℕ × ℕ) → Fin N_r → Finset (Fin nm.2 × Fin nm.1)} {χ : ℕ × ℕ → ℂ}
    {u_tilde : (nm : ℕ × ℕ) → EuclideanSpace ℂ (Fin nm.2 × Fin nm.1)}
    (hpow : ∀ j, ∃ B : ℝ, ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, ∑ n ∈ S nm j, ‖g nm j n‖ ^ 2 ≤ B ^ 2)
    (hev : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop,
      let h_tr := fun j ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j) (g nm j)
      χ nm ≠ 0 ∧ (widebandMatrix h_tr).toEuclideanLin (u_tilde nm) = χ nm • u_tilde nm)
    (hlam : ∀ j, Tendsto (fun nm : ℕ × ℕ ↦
      let h_tr := fun j ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j) (g nm j)
      canonicalChannelWeight h_tr (χ nm) (u_tilde nm) j) (atTop ×ˢ atTop)
      (𝓝 (exponentialWeight (b j) (w j) t))) :
    Tendsto (fun nm : ℕ × ℕ ↦
      let h_tr := fun j ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j) (g nm j)
      ‖u_tilde nm - linearCombChannel h_tr (fun j ↦ exponentialWeight (b j) (w j) t)‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
  let lam_can (nm : ℕ × ℕ) : Fin N_r → ℂ :=
    let h_tr := fun j ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j) (g nm j)
    canonicalChannelWeight h_tr (χ nm) (u_tilde nm)
  refine (tendsto_truncatedDftChannel_sub_exponentialWeight_zero (lam := lam_can) b w t hpow
    hlam).congr' (hev.mono fun nm ⟨hχ, heig⟩ ↦ ?_)
  dsimp only [lam_can]
  rw [linearCombChannel_canonicalChannelWeight_of_eigenvector hχ heig]
end AsymptoticDftWeights

/-- Asymptotic `(N_t, N_f) → ∞` multi-antenna path-gain Gram matrix. -/
def asymptoticPathGram {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ) : Matrix (Fin N_r) (Fin N_r) ℂ :=
  Matrix.of fun j₁ j₂ ↦ ∑ p : Fin P, star (β j₁ p) * β j₂ p
theorem asymptoticPathGram_def {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ) :
    asymptoticPathGram β = Matrix.of fun j₁ j₂ ↦ ∑ p : Fin P, star (β j₁ p) * β j₂ p := by rfl
@[simp] theorem asymptoticPathGram_apply {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ) (j₁ j₂ : Fin N_r) :
    asymptoticPathGram β j₁ j₂ = ∑ p : Fin P, star (β j₁ p) * β j₂ p := by rfl
/-- The asymptotic path-gain Gram matrix `asymptoticPathGram β` is Hermitian. -/
theorem isHermitian_asymptoticPathGram {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ) :
    (asymptoticPathGram β).IsHermitian := by ext j₁ j₂; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Asymptotic `(N_t, N_f) → ∞` time-dependent multi-antenna path-gain Gram matrix for
antenna-dependent path delays `τ : Fin N_r → Fin P → ℝ` and Doppler frequencies
`w : Fin N_r → Fin P → ℝ`. -/
noncomputable def asymptoticTimeDependentPathGram {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ)
    (f₀ : ℝ) (τ w : Fin N_r → Fin P → ℝ) (t : ℝ) : Matrix (Fin N_r) (Fin N_r) ℂ :=
  Matrix.of fun j₁ j₂ ↦ ∑ p : Fin P,
    star (β j₁ p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ j₁ p : ℂ)) *
      Complex.exp (Complex.I * (w j₁ p : ℂ) * (t : ℂ))) *
    (β j₂ p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ j₂ p : ℂ)) *
      Complex.exp (Complex.I * (w j₂ p : ℂ) * (t : ℂ)))

theorem asymptoticTimeDependentPathGram_def {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ)
    (f₀ : ℝ) (τ w : Fin N_r → Fin P → ℝ) (t : ℝ) :
    asymptoticTimeDependentPathGram β f₀ τ w t = Matrix.of fun j₁ j₂ ↦ ∑ p : Fin P,
      star (β j₁ p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ j₁ p : ℂ)) *
        Complex.exp (Complex.I * (w j₁ p : ℂ) * (t : ℂ))) *
      (β j₂ p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ j₂ p : ℂ)) *
        Complex.exp (Complex.I * (w j₂ p : ℂ) * (t : ℂ))) := by rfl

@[simp] theorem asymptoticTimeDependentPathGram_apply {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ)
    (f₀ : ℝ) (τ w : Fin N_r → Fin P → ℝ) (t : ℝ) (j₁ j₂ : Fin N_r) :
    asymptoticTimeDependentPathGram β f₀ τ w t j₁ j₂ = ∑ p : Fin P,
      star (β j₁ p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ j₁ p : ℂ)) *
        Complex.exp (Complex.I * (w j₁ p : ℂ) * (t : ℂ))) *
      (β j₂ p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ j₂ p : ℂ)) *
        Complex.exp (Complex.I * (w j₂ p : ℂ) * (t : ℂ))) := by rfl

/-- The asymptotic time-dependent path-gain Gram matrix is Hermitian. -/
theorem isHermitian_asymptoticTimeDependentPathGram {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ)
    (f₀ : ℝ) (τ w : Fin N_r → Fin P → ℝ) (t : ℝ) :
    (asymptoticTimeDependentPathGram β f₀ τ w t).IsHermitian := by
  ext j₁ j₂; simp [Matrix.conjTranspose_apply, mul_comm]

private lemma multipath_phase_eq {P : ℕ} (f₀ : ℝ) (τ w : Fin P → ℝ) (t : ℝ) (p : Fin P) :
    Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ p : ℂ)) * Complex.exp (Complex.I *
      (w p : ℂ) * (t : ℂ)) = Complex.exp (Complex.I * ((-2 * Real.pi * f₀ * τ p + w p * t : ℝ) :
        ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Finite-dimensional Hermitian simple-eigenvector perturbation convergence. -/
theorem tendsto_eigenvector_of_tendsto_isHermitian_simple {α : Type*} {l : Filter α} {N_r : ℕ}
    {S_inf : Matrix (Fin N_r) (Fin N_r) ℂ} (hH : S_inf.IsHermitian) {χ_inf : ℝ}
    (hχ_pos : 0 < χ_inf) (hsimple : Module.finrank ℂ (Module.End.eigenspace S_inf.toEuclideanLin
      (χ_inf : ℂ)) = 1) {v_inf : EuclideanSpace ℂ (Fin N_r)}
    (hv_eig : S_inf.toEuclideanLin v_inf = (χ_inf : ℂ) • v_inf) (hv_norm : ‖v_inf‖ ^ 2 = χ_inf⁻¹)
    {S : α → Matrix (Fin N_r) (Fin N_r) ℂ} {χ : α → ℝ} {v : α → EuclideanSpace ℂ (Fin N_r)}
    (hS : Tendsto S l (𝓝 S_inf)) (hχ : Tendsto χ l (𝓝 χ_inf))
    (hev : ∀ᶠ a in l, (S a).toEuclideanLin (v a) = (χ a : ℂ) • v a ∧ ‖v a‖ ^ 2 = (χ a)⁻¹ ∧
      0 ≤ RCLike.re ⟪v_inf, v a⟫_ℂ ∧ RCLike.im ⟪v_inf, v a⟫_ℂ = 0) : Tendsto v l (𝓝 v_inf) := by
  classical
  have hv_ne : v_inf ≠ 0 := fun h ↦ (inv_pos.mpr hχ_pos).ne (by simpa [h] using hv_norm)
  let c : α → ℂ := fun a ↦ ⟪v_inf, v a⟫_ℂ / (‖v_inf‖ : ℂ) ^ 2
  let w : α → EuclideanSpace ℂ (Fin N_r) := fun a ↦ v a - c a • v_inf
  have hw_orth (a) : ⟪v_inf, w a⟫_ℂ = 0 := by
    simp [w, c, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, div_mul_cancel₀ _
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne)))]
  let b := hH.eigenvectorBasis; let μ := hH.eigenvalues
  let clm := Matrix.toEuclideanCLM (n := Fin N_r) (𝕜 := ℂ)
  let T := S_inf.toEuclideanLin - (χ_inf : ℂ) • LinearMap.id
  have hb_eig (k : Fin N_r) : S_inf.toEuclideanLin (b k) = (μ k : ℂ) • b k := by
    ext i; simpa [b, μ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Complex.real_smul] using
      congrFun (hH.mulVec_eigenvectorBasis k) i
  have hTw : Tendsto (fun a ↦ ‖T (w a)‖) l (𝓝 0) := by
    let M := Real.sqrt ((χ_inf / 2)⁻¹)
    have hS0 : Tendsto (fun a ↦ S_inf - S a) l (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := S_inf)).sub hS
    have hclm : Tendsto (fun a ↦ ‖clm (S_inf - S a)‖) l (𝓝 0) := by
      simpa [Function.comp_def] using ((continuous_norm.comp (Matrix.continuous_toEuclideanCLM
        (ι := Fin N_r) (𝕜 := ℂ))).tendsto 0).comp hS0
    have hχ0 : Tendsto (fun a ↦ |χ a - χ_inf|) l (𝓝 0) := by
      simpa using tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hχ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ((hev.and (hχ.eventually
      (Ici_mem_nhds (half_lt_self hχ_pos)))).mono fun a ⟨⟨hSa, hva_norm, _, _⟩, hχa⟩ ↦ ?_)
      (by simpa only [zero_add, zero_mul] using (hclm.add hχ0).mul_const M)
    have hv_le : ‖v a‖ ≤ M := by
      rw [← Real.sqrt_sq (norm_nonneg _), hva_norm]
      exact Real.sqrt_le_sqrt (inv_anti₀ (half_pos hχ_pos) hχa)
    rw [show T (w a) = clm (S_inf - S a) (v a) + ((χ a - χ_inf : ℝ) : ℂ) • v a by
      rw [show T (w a) = S_inf.toEuclideanLin (v a) - (χ_inf : ℂ) • v a by
          simp [w, T, hv_eig, smul_sub, smul_comm (c a)],
        Matrix.toEuclideanCLM_apply, map_sub, LinearMap.sub_apply, hSa, Complex.ofReal_sub,
        sub_smul]; abel]
    exact ((norm_add_le _ _).trans (add_le_add ((clm (S_inf - S a)).le_opNorm _) (by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]))).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left hv_le
        (add_nonneg (norm_nonneg (clm (S_inf - S a))) (abs_nonneg (χ a - χ_inf))))
  have hw_tendsto : Tendsto (fun a ↦ ‖w a‖) l (𝓝 0) := by
    let D := insert 1 (Finset.univ.image fun k ↦ if μ k = χ_inf then 1 else |μ k - χ_inf|)
    let δ := D.min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact zero_lt_one
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      split_ifs with hk <;> [exact zero_lt_one; exact abs_pos.mpr (sub_ne_zero.mpr hk)]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ (le_inv_mul_iff₀ hδ_pos).mpr ?_)
      (by simpa using hTw.const_mul δ⁻¹)
    have hsq_le : (δ * ‖w a‖) ^ 2 ≤ ‖T (w a)‖ ^ 2 := by
      rw [mul_pow, ← b.repr.norm_map (w a), ← b.repr.norm_map (T (w a)),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show (b.repr (T (w a))).ofLp k = ((μ k - χ_inf : ℝ) : ℂ) * ⟪b k, w a⟫_ℂ by
        rw [b.repr_apply_apply]; simp only [T, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, inner_sub_right, inner_smul_right,
          ← (isSymmetric_toEuclideanLin_iff.mpr hH) (b k) (w a), hb_eig k, inner_smul_left,
          Complex.conj_ofReal]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow]
      by_cases hk : μ k = χ_inf
      · obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (by
          rw [Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (Module.End.mem_eigenspace_iff.mpr hv_eig))) (by
            rw [finrank_span_singleton hv_ne, hsimple])]
          exact Module.End.mem_eigenspace_iff.mpr (hk ▸ hb_eig k) :
          b k ∈ Submodule.span ℂ ({v_inf} : Set (EuclideanSpace ℂ (Fin N_r))))
        simp [b.repr_apply_apply, ← hz, inner_smul_left, hw_orth]
      · have hδ_le : δ ≤ |μ k - χ_inf| := by
          simpa [hk] using D.min'_le _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
        simpa [b.repr_apply_apply] using
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le hδ_le 2) (sq_nonneg _)
    simpa [abs_of_nonneg (mul_nonneg hδ_pos.le (norm_nonneg _)),
      abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq_le
  let r : α → ℝ := fun a ↦ RCLike.re ⟪v_inf, v a⟫_ℂ / χ_inf⁻¹
  have hc_eq (a) (him : RCLike.im ⟪v_inf, v a⟫_ℂ = 0) : c a = (r a : ℂ) := by
    dsimp only [c]; rw [(Complex.ext rfl (by simpa using him) : ⟪v_inf, v a⟫_ℂ =
      (RCLike.re ⟪v_inf, v a⟫_ℂ : ℂ)), ← Complex.ofReal_pow, hv_norm, ← Complex.ofReal_div]
  have hc_tendsto : Tendsto c l (𝓝 1) :=
    (show Tendsto (fun a ↦ (Real.sqrt (((χ a)⁻¹ - ‖w a‖ ^ 2) * χ_inf) : ℂ)) l (𝓝 1) by
      simpa only [Function.comp_def, Real.sqrt_one, Complex.ofReal_one] using
        ((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto 1).comp (by
          simpa [hχ_pos.ne'] using ((hχ.inv₀ hχ_pos.ne').sub (hw_tendsto.pow 2)).mul_const χ_inf)
      ).congr' (hev.mono fun a ⟨_, hva_norm, hre_nn, him_eq⟩ ↦ by
        have hr_nn : 0 ≤ r a := div_nonneg hre_nn (inv_nonneg.mpr hχ_pos.le)
        have hpyth : (χ a)⁻¹ = (r a) ^ 2 * χ_inf⁻¹ + ‖w a‖ ^ 2 := by
          rw [← hva_norm, show v a = c a • v_inf + w a by simp [w], norm_add_sq (𝕜 := ℂ),
            inner_smul_left, hw_orth, mul_zero, map_zero, mul_zero, add_zero, norm_smul,
            hc_eq a him_eq, Complex.norm_real, Real.norm_of_nonneg hr_nn, mul_pow, hv_norm]
        rw [hc_eq a him_eq, ← show (r a) ^ 2 = ((χ a)⁻¹ - ‖w a‖ ^ 2) * χ_inf by
          rw [← show (r a) ^ 2 * χ_inf⁻¹ = (χ a)⁻¹ - ‖w a‖ ^ 2 by linarith, mul_assoc,
            inv_mul_cancel₀ hχ_pos.ne', mul_one], Real.sqrt_sq hr_nn])
  rw [show v = fun a ↦ c a • v_inf + w a from funext fun a ↦ by simp [w]]
  simpa using (hc_tendsto.smul_const v_inf).add (tendsto_zero_iff_norm_tendsto_zero.mpr hw_tendsto)

/-- Unconditional `(N_t, N_f) → ∞` convergence of the 3GPP multipath channel Gram matrix under
antenna-dependent path delays `τ` and Doppler frequencies `w`. -/
theorem tendsto_channelGramMatrix_multipathChannel_timeDependent {P N_r : ℕ}
    (β : Fin N_r → Fin P → ℂ) (f₀ : ℝ) (τ w : Fin N_r → Fin P → ℝ) (ψ τPhase : Fin P → ℝ) (t : ℝ)
    (hdist : Pairwise fun p₁ p₂ : Fin P ↦ Complex.exp (Complex.I * ((ψ p₂ - ψ p₁ : ℝ) : ℂ)) ≠ 1 ∨
      Complex.exp (Complex.I * ((τPhase p₂ - τPhase p₁ : ℝ) : ℂ)) ≠ 1) :
    Tendsto (fun nm : ℕ × ℕ ↦ channelGramMatrix
        (fun j ↦ multipathChannel (β j) f₀ (τ j) (w j)
          (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t))
      (atTop ×ˢ atTop) (𝓝 (asymptoticTimeDependentPathGram β f₀ τ w t)) := by
  refine tendsto_pi_nhds.mpr fun j₁ ↦ tendsto_pi_nhds.mpr fun j₂ ↦ ?_
  let α : Fin N_r → Fin P → ℂ := fun j p ↦
    β j p * Complex.exp (-2 * Real.pi * Complex.I * (f₀ : ℂ) * (τ j p : ℂ)) *
      Complex.exp (Complex.I * (w j p : ℂ) * (t : ℂ))
  simp_rw [show ∀ nm : ℕ × ℕ, channelGramMatrix (fun j ↦ multipathChannel (β j) f₀ (τ j) (w j)
      (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t) j₁ j₂ = ∑ p₁, ∑ p₂,
      star (α j₁ p₁) * (α j₂ p₂ * ⟪angleDelayVec nm.1 nm.2 (ψ p₁) (τPhase p₁),
        angleDelayVec nm.1 nm.2 (ψ p₂) (τPhase p₂)⟫_ℂ) by
    intro nm; rw [channelGramMatrix_apply, multipathChannel_def, multipathChannel_def, sum_inner]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_; rw [inner_smul_left, inner_smul_right]; rfl]
  rw [show asymptoticTimeDependentPathGram β f₀ τ w t j₁ j₂ =
    ∑ p₁, ∑ p₂, if p₁ = p₂ then star (α j₁ p₁) * α j₂ p₂ else 0 by simp [α]]
  refine tendsto_sum Finset.univ fun p₁ _ ↦ tendsto_sum Finset.univ fun p₂ _ ↦ ?_
  by_cases hp : p₁ = p₂
  · subst hp; simp only [↓reduceIte]; refine tendsto_const_nhds.congr'
      (((eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)).mono fun nm ⟨h1, h2⟩ ↦ ?_)
    have : NeZero nm.1 := ⟨Nat.ne_of_gt h1⟩; have : NeZero nm.2 := ⟨Nat.ne_of_gt h2⟩
    change star (α j₁ p₁) * α j₂ p₁ = star (α j₁ p₁) * (α j₂ p₁ * _)
    rw [inner_self_eq_norm_sq_to_K, norm_angleDelayVec]; simp
  · simp only [hp, ↓reduceIte]; simpa using ((tendsto_inner_angleDelayVec_zero
      (hdist hp)).const_mul (α j₂ p₂)).const_mul (star (α j₁ p₁))

section MultipathAsymptotics
variable {P N_r : ℕ} (β : Fin N_r → Fin P → ℂ) (f₀ : ℝ) (τ w ψ τPhase : Fin P → ℝ) (t : ℝ)
  (hdist : Pairwise fun p₁ p₂ : Fin P ↦ Complex.exp (Complex.I * ((ψ p₂ - ψ p₁ : ℝ) : ℂ)) ≠ 1 ∨
    Complex.exp (Complex.I * ((τPhase p₂ - τPhase p₁ : ℝ) : ℂ)) ≠ 1)
include hdist
/-- Unconditional `(N_t, N_f) → ∞` convergence of the 3GPP multipath channel Gram matrix. -/
theorem tendsto_channelGramMatrix_multipathChannel : Tendsto (fun nm : ℕ × ℕ ↦ channelGramMatrix
    (fun j ↦ multipathChannel (β j) f₀ τ w (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t))
    (atTop ×ˢ atTop) (𝓝 (asymptoticPathGram β)) := by
  refine tendsto_pi_nhds.mpr fun j₁ ↦ tendsto_pi_nhds.mpr fun j₂ ↦ ?_
  let φ : Fin P → ℂ := fun p ↦ Complex.exp (Complex.I * ((-2 * Real.pi * f₀ * τ p + w p * t : ℝ)))
  simp_rw [show ∀ nm : ℕ × ℕ, channelGramMatrix (fun j ↦ multipathChannel (β j) f₀ τ w
      (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t) j₁ j₂ = ∑ p₁, ∑ p₂,
      star (β j₁ p₁ * φ p₁) * ((β j₂ p₂ * φ p₂) * ⟪angleDelayVec nm.1 nm.2 (ψ p₁) (τPhase p₁),
        angleDelayVec nm.1 nm.2 (ψ p₂) (τPhase p₂)⟫_ℂ) by
    intro nm; rw [channelGramMatrix_apply, multipathChannel_def, multipathChannel_def, sum_inner]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_; rw [mul_assoc (β j₁ p₁), multipath_phase_eq,
      mul_assoc (β j₂ p₂), multipath_phase_eq, inner_smul_left, inner_smul_right]; rfl]
  rw [show asymptoticPathGram β j₁ j₂ =
    ∑ p₁, ∑ p₂, if p₁ = p₂ then star (β j₁ p₁) * β j₂ p₂ else 0 by simp]
  refine tendsto_sum Finset.univ fun p₁ _ ↦ tendsto_sum Finset.univ fun p₂ _ ↦ ?_
  by_cases hp : p₁ = p₂
  · subst hp; simp only [↓reduceIte]; refine tendsto_const_nhds.congr'
      (((eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)).mono fun nm ⟨h1, h2⟩ ↦ ?_)
    have : NeZero nm.1 := ⟨Nat.ne_of_gt h1⟩; have : NeZero nm.2 := ⟨Nat.ne_of_gt h2⟩
    have hφ : star (φ p₁) * φ p₁ = 1 := by
      rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]; simp
    change star (β j₁ p₁) * β j₂ p₁ = star (β j₁ p₁ * φ p₁) * ((β j₂ p₁ * φ p₁) * _)
    rw [inner_self_eq_norm_sq_to_K, norm_angleDelayVec]; push_cast; simp only [one_pow, mul_one,
      star_mul']; linear_combination -(star (β j₁ p₁) * β j₂ p₁) * hφ
  · simp only [hp, ↓reduceIte]; simpa using ((tendsto_inner_angleDelayVec_zero
      (hdist hp)).const_mul (β j₂ p₂ * φ p₂)).const_mul (star (β j₁ p₁ * φ p₁))

/-- Unconditional asymptotic exponential-weight approximation of 3GPP multipath eigenvectors. -/
theorem tendsto_multipath_eigenvector_exponentialWeight {χ_inf : ℝ} (hχ_pos : 0 < χ_inf)
    (hsimple : Module.finrank ℂ (Module.End.eigenspace (asymptoticPathGram β).toEuclideanLin
      (χ_inf : ℂ)) = 1) {v_inf : EuclideanSpace ℂ (Fin N_r)}
    (hv_eig : (asymptoticPathGram β).toEuclideanLin v_inf = (χ_inf : ℂ) • v_inf)
    (hv_norm : ‖v_inf‖ ^ 2 = χ_inf⁻¹) {χ : ℕ × ℕ → ℝ} (hχ : Tendsto χ (atTop ×ˢ atTop) (𝓝 χ_inf))
    {u : (nm : ℕ × ℕ) → EuclideanSpace ℂ (Fin nm.1 × Fin nm.2)}
    (hu : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop,
      let h_mp := fun j ↦
        multipathChannel (β j) f₀ τ w (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t
      (widebandMatrix h_mp).toEuclideanLin (u nm) = (χ nm : ℂ) • u nm ∧ ‖u nm‖ = 1 ∧
        0 ≤ RCLike.re ⟪v_inf, WithLp.toLp 2 (canonicalChannelWeight h_mp (χ nm : ℂ) (u nm))⟫_ℂ ∧
        RCLike.im ⟪v_inf, WithLp.toLp 2 (canonicalChannelWeight h_mp (χ nm : ℂ) (u nm))⟫_ℂ = 0) :
    Tendsto (fun nm : ℕ × ℕ ↦
      let h_mp := fun j ↦
        multipathChannel (β j) f₀ τ w (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t
      ‖u nm - linearCombChannel h_mp (fun j ↦ exponentialWeight (fun _ : Fin 1 ↦ v_inf.ofLp j)
        0 t)‖) (atTop ×ˢ atTop) (𝓝 0) := by
  let h_mp (nm : ℕ × ℕ) (j : Fin N_r) : EuclideanSpace ℂ (Fin nm.1 × Fin nm.2) :=
    multipathChannel (β j) f₀ τ w (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t
  have hχ_ev := hχ.eventually (Ioi_mem_nhds hχ_pos)
  have hv_tendsto : Tendsto (fun nm ↦ WithLp.toLp 2 (canonicalChannelWeight (h_mp nm) (χ nm : ℂ)
      (u nm))) (atTop ×ˢ atTop) (𝓝 v_inf) := by
    refine tendsto_eigenvector_of_tendsto_isHermitian_simple (isHermitian_asymptoticPathGram β)
      hχ_pos hsimple hv_eig hv_norm
      (tendsto_channelGramMatrix_multipathChannel β f₀ τ w ψ τPhase t hdist) hχ
      ((hu.and hχ_ev).mono fun nm ⟨⟨heig, hunorm, hre, him⟩, hχnm⟩ ↦ ?_)
    have hnsq := norm_sq_eq_mul_norm_sq_canonicalChannelWeight hχnm.ne' heig
    rw [hunorm, one_pow] at hnsq; exact ⟨channelGramMatrix_canonicalChannelWeight_of_eigenvector
      (Complex.ofReal_ne_zero.mpr hχnm.ne') heig, eq_inv_of_mul_eq_one_right hnsq.symm, hre, him⟩
  have hbound (j : Fin N_r) : ∃ B : ℝ, ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, ‖h_mp nm j‖ ≤ B := by
    refine ⟨∑ p, ‖β j p‖, (((eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)).mono
      fun nm ⟨h1, h2⟩ ↦ ?_)⟩
    have : NeZero nm.1 := ⟨Nat.ne_of_gt h1⟩; have : NeZero nm.2 := ⟨Nat.ne_of_gt h2⟩
    dsimp only [h_mp]; rw [multipathChannel_def]; refine (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun p _ ↦ ?_); rw [mul_assoc, multipath_phase_eq, norm_smul, norm_mul,
      norm_angleDelayVec, mul_one, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (tendsto_norm_linearCombChannel_sub_exponentialWeight_zero (h := h_mp)
    (lam := fun nm ↦ canonicalChannelWeight (h_mp nm) (χ nm : ℂ) (u nm))
    (fun j _ ↦ v_inf.ofLp j) (fun _ ↦ 0) t hbound fun j ↦ by
      rw [show exponentialWeight (fun _ : Fin 1 ↦ v_inf.ofLp j) 0 t = v_inf.ofLp j by simp]
      exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).tendsto v_inf |>.comp
        hv_tendsto).congr' ((hu.and hχ_ev).mono fun nm ⟨⟨heig, _, _, _⟩, hχnm⟩ ↦ ?_)
  rw [linearCombChannel_canonicalChannelWeight_of_eigenvector
    (Complex.ofReal_ne_zero.mpr hχnm.ne') heig]

/-- Unconditional `(N_t, N_f) → ∞` asymptotic exponential-weight approximation of eigenvectors
`u_tilde` of `widebandMatrix (h_tr nm)` on JADD-truncated 3GPP multipath channels whenever the
truncation residual `h_mp nm j - h_tr nm j` tends to `0` in norm. -/
theorem tendsto_truncated_multipath_eigenvector_exponentialWeight
    {S : (nm : ℕ × ℕ) → Fin N_r → Finset (Fin nm.2 × Fin nm.1)} {χ_inf : ℝ} (hχ_pos : 0 < χ_inf)
    (hsimple : Module.finrank ℂ (Module.End.eigenspace (asymptoticPathGram β).toEuclideanLin
      (χ_inf : ℂ)) = 1) {v_inf : EuclideanSpace ℂ (Fin N_r)}
    (hv_eig : (asymptoticPathGram β).toEuclideanLin v_inf = (χ_inf : ℂ) • v_inf)
    (hv_norm : ‖v_inf‖ ^ 2 = χ_inf⁻¹) {χ_tilde : ℕ × ℕ → ℝ}
    (hχ : Tendsto χ_tilde (atTop ×ˢ atTop) (𝓝 χ_inf))
    {u_tilde : (nm : ℕ × ℕ) → EuclideanSpace ℂ (Fin nm.2 × Fin nm.1)}
    (hres : ∀ j, Tendsto (fun nm : ℕ × ℕ ↦
      let h_mp : Fin N_r → EuclideanSpace ℂ (Fin nm.2 × Fin nm.1) := fun j' ↦
        WithLp.toLp 2 fun k ↦ (multipathChannel (β j') f₀ τ w
          (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t).ofLp k.swap
      let h_tr := fun j' ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j')
        (fun n ↦ ⟪twoDimDftBasisTotal nm.2 nm.1 n, h_mp j'⟫_ℂ)
      ‖h_mp j - h_tr j‖) (atTop ×ˢ atTop) (𝓝 0))
    (hu : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop,
      let h_mp : Fin N_r → EuclideanSpace ℂ (Fin nm.2 × Fin nm.1) := fun j' ↦
        WithLp.toLp 2 fun k ↦ (multipathChannel (β j') f₀ τ w
          (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t).ofLp k.swap
      let h_tr := fun j' ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j')
        (fun n ↦ ⟪twoDimDftBasisTotal nm.2 nm.1 n, h_mp j'⟫_ℂ)
      (widebandMatrix h_tr).toEuclideanLin (u_tilde nm) = (χ_tilde nm : ℂ) • u_tilde nm ∧
        ‖u_tilde nm‖ = 1 ∧
        0 ≤ RCLike.re ⟪v_inf, WithLp.toLp 2 (canonicalChannelWeight h_tr (χ_tilde nm : ℂ)
          (u_tilde nm))⟫_ℂ ∧
        RCLike.im ⟪v_inf, WithLp.toLp 2 (canonicalChannelWeight h_tr (χ_tilde nm : ℂ)
          (u_tilde nm))⟫_ℂ = 0) :
    Tendsto (fun nm : ℕ × ℕ ↦
      let h_mp : Fin N_r → EuclideanSpace ℂ (Fin nm.2 × Fin nm.1) := fun j' ↦
        WithLp.toLp 2 fun k ↦ (multipathChannel (β j') f₀ τ w
          (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t).ofLp k.swap
      let h_tr := fun j' ↦ truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j')
        (fun n ↦ ⟪twoDimDftBasisTotal nm.2 nm.1 n, h_mp j'⟫_ℂ)
      ‖u_tilde nm - linearCombChannel h_tr
        (fun j ↦ exponentialWeight (fun _ : Fin 1 ↦ v_inf.ofLp j) 0 t)‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
  let h_mp_raw (nm : ℕ × ℕ) (j : Fin N_r) : EuclideanSpace ℂ (Fin nm.1 × Fin nm.2) :=
    multipathChannel (β j) f₀ τ w (fun p ↦ angleDelayVec nm.1 nm.2 (ψ p) (τPhase p)) t
  let h_mp (nm : ℕ × ℕ) (j : Fin N_r) : EuclideanSpace ℂ (Fin nm.2 × Fin nm.1) :=
    WithLp.toLp 2 fun k ↦ (h_mp_raw nm j).ofLp k.swap
  let h_tr (nm : ℕ × ℕ) (j : Fin N_r) : EuclideanSpace ℂ (Fin nm.2 × Fin nm.1) :=
    truncatedDftChannel (twoDimDftBasisTotal nm.2 nm.1) (S nm j)
      (fun n ↦ ⟪twoDimDftBasisTotal nm.2 nm.1 n, h_mp nm j⟫_ℂ)
  have hgram_mp_eq (nm : ℕ × ℕ) : channelGramMatrix (h_mp nm) =
    channelGramMatrix (h_mp_raw nm) := by
    ext j₁ j₂
    simp only [channelGramMatrix_apply, h_mp, PiLp.inner_apply]
    exact Equiv.sum_comp (Equiv.prodComm (Fin nm.2) (Fin nm.1))
      (fun k : Fin nm.1 × Fin nm.2 ↦ ⟪(h_mp_raw nm j₁).ofLp k, (h_mp_raw nm j₂).ofLp k⟫_ℂ)
  have hnorm_mp_eq (nm : ℕ × ℕ) (j : Fin N_r) : ‖h_mp nm j‖ = ‖h_mp_raw nm j‖ := by
    have hsq : ‖h_mp nm j‖ ^ 2 = ‖h_mp_raw nm j‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← channelGramMatrix_apply (h_mp nm), ← channelGramMatrix_apply (h_mp_raw nm),
        hgram_mp_eq nm]
    nlinarith [norm_nonneg (h_mp nm j), norm_nonneg (h_mp_raw nm j)]
  have hbound_mp (j : Fin N_r) : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, ‖h_mp nm j‖ ≤ ∑ p, ‖β j p‖ := by
    refine ((eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)).mono fun nm ⟨h1, h2⟩ ↦ ?_
    have : NeZero nm.1 := ⟨Nat.ne_of_gt h1⟩; have : NeZero nm.2 := ⟨Nat.ne_of_gt h2⟩
    rw [hnorm_mp_eq]; dsimp only [h_mp_raw]; rw [multipathChannel_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [mul_assoc, multipath_phase_eq, norm_smul, norm_mul, norm_angleDelayVec, mul_one,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hbound_tr (j : Fin N_r) :
      ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, ‖h_tr nm j‖ ≤ (∑ p, ‖β j p‖) + 1 := by
    refine ((hbound_mp j).and ((hres j).eventually (Iio_mem_nhds zero_lt_one))).mono
      fun nm ⟨hmpj, hresj⟩ ↦ ?_
    have htri : ‖h_tr nm j‖ ≤ ‖h_mp nm j‖ + ‖h_mp nm j - h_tr nm j‖ := by
      calc ‖h_tr nm j‖ = ‖h_mp nm j + (h_tr nm j - h_mp nm j)‖ := by rw [add_sub_cancel]
        _ ≤ ‖h_mp nm j‖ + ‖h_tr nm j - h_mp nm j‖ := norm_add_le _ _
        _ = ‖h_mp nm j‖ + ‖h_mp nm j - h_tr nm j‖ := by rw [norm_sub_rev]
    linarith
  have hgram_tr : Tendsto (fun nm ↦ channelGramMatrix (h_tr nm))
      (atTop ×ˢ atTop) (𝓝 (asymptoticPathGram β)) := by
    have hdiff : Tendsto (fun nm ↦ channelGramMatrix (h_tr nm) - channelGramMatrix (h_mp nm))
        (atTop ×ˢ atTop) (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun j₁ ↦ tendsto_pi_nhds.mpr fun j₂ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.zero_apply]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let B₁ := (∑ p, ‖β j₁ p‖) + 1; let B₂ := (∑ p, ‖β j₂ p‖) + 1
      have hlim : Tendsto (fun nm ↦ ‖h_mp nm j₁ - h_tr nm j₁‖ * B₂ +
          B₁ * ‖h_mp nm j₂ - h_tr nm j₂‖) (atTop ×ˢ atTop) (𝓝 0) := by
        simpa using ((hres j₁).mul_const B₂).add ((hres j₂).const_mul B₁)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (((hbound_mp j₁).and (hbound_tr j₂)).mono fun nm ⟨h1, h2⟩ ↦ ?_) hlim
      have hid : channelGramMatrix (h_tr nm) j₁ j₂ - channelGramMatrix (h_mp nm) j₁ j₂ =
          ⟪h_tr nm j₁ - h_mp nm j₁, h_tr nm j₂⟫_ℂ + ⟪h_mp nm j₁, h_tr nm j₂ - h_mp nm j₂⟫_ℂ := by
        simp only [channelGramMatrix_apply, inner_sub_left, inner_sub_right]; ring
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖⟪h_tr nm j₁ - h_mp nm j₁, h_tr nm j₂⟫_ℂ‖
          _ ≤ ‖h_tr nm j₁ - h_mp nm j₁‖ * ‖h_tr nm j₂‖ := norm_inner_le_norm _ _
          _ = ‖h_mp nm j₁ - h_tr nm j₁‖ * ‖h_tr nm j₂‖ := by rw [norm_sub_rev]
          _ ≤ ‖h_mp nm j₁ - h_tr nm j₁‖ * B₂ :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      · calc ‖⟪h_mp nm j₁, h_tr nm j₂ - h_mp nm j₂⟫_ℂ‖
          _ ≤ ‖h_mp nm j₁‖ * ‖h_tr nm j₂ - h_mp nm j₂‖ := norm_inner_le_norm _ _
          _ = ‖h_mp nm j₁‖ * ‖h_mp nm j₂ - h_tr nm j₂‖ := by rw [norm_sub_rev]
          _ ≤ B₁ * ‖h_mp nm j₂ - h_tr nm j₂‖ :=
              mul_le_mul_of_nonneg_right (h1.trans (le_add_of_nonneg_right zero_le_one))
                (norm_nonneg _)
    have hmp_lim : Tendsto (fun nm ↦ channelGramMatrix (h_mp nm))
        (atTop ×ˢ atTop) (𝓝 (asymptoticPathGram β)) := by
      simp_rw [hgram_mp_eq]
      exact tendsto_channelGramMatrix_multipathChannel β f₀ τ w ψ τPhase t hdist
    simpa using hdiff.add hmp_lim
  have hχ_ev := hχ.eventually (Ioi_mem_nhds hχ_pos)
  have hv_tendsto : Tendsto (fun nm ↦ WithLp.toLp 2 (canonicalChannelWeight (h_tr nm)
      (χ_tilde nm : ℂ) (u_tilde nm))) (atTop ×ˢ atTop) (𝓝 v_inf) := by
    refine tendsto_eigenvector_of_tendsto_isHermitian_simple (isHermitian_asymptoticPathGram β)
      hχ_pos hsimple hv_eig hv_norm hgram_tr hχ
      ((hu.and hχ_ev).mono fun nm ⟨⟨heig, hunorm, hre, him⟩, hχnm⟩ ↦ ?_)
    have hnsq := norm_sq_eq_mul_norm_sq_canonicalChannelWeight hχnm.ne' heig
    rw [hunorm, one_pow] at hnsq; exact ⟨channelGramMatrix_canonicalChannelWeight_of_eigenvector
      (Complex.ofReal_ne_zero.mpr hχnm.ne') heig, eq_inv_of_mul_eq_one_right hnsq.symm, hre, him⟩
  refine (tendsto_norm_linearCombChannel_sub_exponentialWeight_zero (h := h_tr)
    (lam := fun nm ↦ canonicalChannelWeight (h_tr nm) (χ_tilde nm : ℂ) (u_tilde nm))
    (fun j _ ↦ v_inf.ofLp j) (fun _ ↦ 0) t (fun j ↦ ⟨(∑ p, ‖β j p‖) + 1, hbound_tr j⟩)
    fun j ↦ by
      rw [show exponentialWeight (fun _ : Fin 1 ↦ v_inf.ofLp j) 0 t = v_inf.ofLp j by simp]
      exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).tendsto v_inf |>.comp
        hv_tendsto).congr' ((hu.and hχ_ev).mono fun nm ⟨⟨heig, _, _, _⟩, hχnm⟩ ↦ ?_)
  rw [linearCombChannel_canonicalChannelWeight_of_eigenvector
    (Complex.ofReal_ne_zero.mpr hχnm.ne') heig]
end MultipathAsymptotics

/-! ### Section 2: Normalized Mean-Square Prediction Error Bounds -/

section PredictionError
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Normalized squared vector estimation error `‖u - u_est‖^2 / ‖u‖^2`. -/
noncomputable def normalizedSqError (u u_est : EuclideanSpace ℂ ι) : ℝ := ‖u - u_est‖ ^ 2 / ‖u‖ ^ 2
theorem normalizedSqError_def (u u_est : EuclideanSpace ℂ ι) :
    normalizedSqError u u_est = ‖u - u_est‖ ^ 2 / ‖u‖ ^ 2 := by rfl
@[simp] theorem normalizedSqError_apply (u u_est : EuclideanSpace ℂ ι) :
    normalizedSqError u u_est = ‖u - u_est‖ ^ 2 / ‖u‖ ^ 2 := by rfl

/-- Decomposition of full minus truncated channel linear combinations into the residual. -/
theorem linearCombChannel_fullDftChannel_sub_truncatedDftChannel {N_r : ℕ}
    (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (S : Fin N_r → Finset ι)
    (g : Fin N_r → ι → ℂ) (lam : Fin N_r → ℂ) :
    linearCombChannel (fun j ↦ fullDftChannel q (g j)) lam - linearCombChannel
      (fun j ↦ truncatedDftChannel q (S j) (g j)) lam =
    linearCombChannel (fun j ↦ residualDftChannel q (S j) (g j)) lam := by
  rw [funext fun j ↦ fullDftChannel_eq_truncated_add_residual q (S j) (g j),
    linearCombChannel_add_left, add_sub_cancel_left]

/-- Cauchy-Schwarz upper bound `‖∑ j, lam j • h j‖^2 ≤ ‖lam‖_2^2 * ∑ j, ‖h j‖^2`. -/
theorem norm_sq_linearCombChannel_le_mul_sum {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam : Fin N_r → ℂ) :
    ‖linearCombChannel h lam‖ ^ 2 ≤ ‖WithLp.toLp 2 lam‖ ^ 2 * ∑ j : Fin N_r, ‖h j‖ ^ 2 := by
  have h1 : ‖linearCombChannel h lam‖ ≤ ∑ j : Fin N_r, ‖lam j‖ * ‖h j‖ := by
    rw [linearCombChannel_def]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul])
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans <| (Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun j ↦ ‖lam j‖) (fun j ↦ ‖h j‖)).trans_eq (by rw [EuclideanSpace.norm_sq_eq])

private lemma norm_sq_linearCombChannel_of_pairwise_orthogonal {N_r : ℕ}
    {h : Fin N_r → EuclideanSpace ℂ ι} (horth : Pairwise fun i j ↦ ⟪h i, h j⟫_ℂ = 0)
    (lam : Fin N_r → ℂ) :
    ‖linearCombChannel h lam‖ ^ 2 = ∑ j : Fin N_r, ‖lam j‖ ^ 2 * ‖h j‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), linearCombChannel_def, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc,
      Complex.conj_mul']; simp [RCLike.re_to_complex, sq]
  · intro k _ hkj; rw [inner_smul_left, inner_smul_right, horth hkj.symm, mul_zero, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Under disjoint supports `S j`, `‖u_est‖^2 = ∑ j, ‖lam j‖^2 * ∑ n ∈ S j, ‖g j n‖^2`. -/
theorem norm_sq_linearCombChannel_truncatedDftChannel_of_pairwise_disjoint {N_r : ℕ}
    (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) {S : Fin N_r → Finset ι}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) (g : Fin N_r → ι → ℂ) (lam : Fin N_r → ℂ) :
    ‖linearCombChannel (fun j ↦ truncatedDftChannel q (S j) (g j)) lam‖ ^ 2 =
      ∑ j, ‖lam j‖ ^ 2 * ∑ n ∈ S j, ‖g j n‖ ^ 2 ∧
    ‖linearCombChannel (fun j ↦ truncatedDftChannel q (S j) (g j)) lam‖ ^ 2 ≤
      ∑ j, ‖lam j‖ ^ 2 * ∑ n ∈ S j, ‖g j n‖ ^ 2 := by
  classical
  have heq : ‖linearCombChannel (fun j ↦ truncatedDftChannel q (S j) (g j)) lam‖ ^ 2 =
      ∑ j, ‖lam j‖ ^ 2 * ∑ n ∈ S j, ‖g j n‖ ^ 2 := by
    rw [norm_sq_linearCombChannel_of_pairwise_orthogonal fun i j hij ↦ by
      dsimp only; rw [inner_truncatedDftChannel, Finset.disjoint_iff_inter_eq_empty.mp (hdisj hij),
        Finset.sum_empty]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sq_truncatedDftChannel]
  exact ⟨heq, heq.le⟩

/-- Orthogonal-antenna `1 - η` normalized squared prediction error bound. -/
theorem normalizedSqError_le_one_sub_eta_of_orthogonal {N_r : ℕ}
    {h_full h_trunc h_res : Fin N_r → EuclideanSpace ℂ ι} {lam : Fin N_r → ℂ} {η : ℝ}
    (hu : linearCombChannel h_full lam ≠ 0)
    (horth_full : Pairwise fun i j ↦ ⟪h_full i, h_full j⟫_ℂ = 0)
    (horth_res : Pairwise fun i j ↦ ⟪h_res i, h_res j⟫_ℂ = 0)
    (hdecomp : ∀ j, h_full j = h_trunc j + h_res j)
    (hres : ∀ j, ‖h_res j‖ ^ 2 ≤ (1 - η) * ‖h_full j‖ ^ 2) :
    normalizedSqError (linearCombChannel h_full lam) (linearCombChannel h_trunc lam) ≤ 1 - η := by
  rw [normalizedSqError_apply, show linearCombChannel h_full lam - linearCombChannel h_trunc lam =
      linearCombChannel h_res lam by rw [funext hdecomp, linearCombChannel_add_left,
      add_sub_cancel_left], div_le_iff₀ (pow_pos (norm_pos_iff.mpr hu) 2),
    norm_sq_linearCombChannel_of_pairwise_orthogonal horth_res,
    norm_sq_linearCombChannel_of_pairwise_orthogonal horth_full, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    (mul_le_mul_of_nonneg_left (hres j) (sq_nonneg _)).trans_eq (by ring)

/-- Empirical average of `normalizedSqError` across `N_L > 0` subframes. -/
theorem empiricalMean_normalizedSqError_le {N_L : ℕ} (hNL : 0 < N_L)
    {u u_est : Fin N_L → EuclideanSpace ℂ ι} {B : ℝ}
    (hle : ∀ l, normalizedSqError (u l) (u_est l) ≤ B) :
    ((N_L : ℝ)⁻¹) * (∑ l, normalizedSqError (u l) (u_est l)) ≤ B := by
  have hpos : (0 : ℝ) < N_L := Nat.cast_pos.mpr hNL
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun l _ ↦ hle l).trans_eq
    (by simp [nsmul_eq_mul])) (inv_nonneg.mpr hpos.le)).trans_eq (inv_mul_cancel_left₀ hpos.ne' B)

/-- Empirical `N_L`-subframe orthogonal-antenna `1 - η` normalized squared prediction error
bound when full and residual UE channels are pairwise orthogonal across antennas at each
subframe. -/
theorem empiricalMean_normalizedSqError_le_one_sub_eta_of_orthogonal {N_L N_r : ℕ} (hNL : 0 < N_L)
    {h_full h_trunc h_res : Fin N_L → Fin N_r → EuclideanSpace ℂ ι}
    {lam : Fin N_L → Fin N_r → ℂ} {η : ℝ}
    (hu : ∀ l, linearCombChannel (h_full l) (lam l) ≠ 0)
    (horth_full : ∀ l, Pairwise fun i j ↦ ⟪h_full l i, h_full l j⟫_ℂ = 0)
    (horth_res : ∀ l, Pairwise fun i j ↦ ⟪h_res l i, h_res l j⟫_ℂ = 0)
    (hdecomp : ∀ l j, h_full l j = h_trunc l j + h_res l j)
    (hres : ∀ l j, ‖h_res l j‖ ^ 2 ≤ (1 - η) * ‖h_full l j‖ ^ 2) :
    ((N_L : ℝ)⁻¹) * (∑ l, normalizedSqError
      (linearCombChannel (h_full l) (lam l)) (linearCombChannel (h_trunc l) (lam l))) ≤ 1 - η :=
  empiricalMean_normalizedSqError_le hNL fun l ↦
    normalizedSqError_le_one_sub_eta_of_orthogonal
      (hu l) (horth_full l) (horth_res l) (hdecomp l) (hres l)

section ReciprocityBounds
variable (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
  (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))

section SingleAntennaReciprocity
variable {a_u a_d : Fin 1 → ι → Fin 1 → ℂ} {w_u w_d : Fin 1 → ι → Fin 1 → ℝ} {f_u f_d : ℝ}
  {tSample : Ω → ℝ} {η : ℝ} {S : Fin 1 → Finset ι}
  (hrec : ∀ j, HasPartialReciprocity (a_u j) (a_d j) (w_u j) (w_d j) f_u f_d)
  (hret : ∀ j, IsJaddPowerRetaining μ q
    (fun ω ↦ dopplerAmplitude (a_u j) (w_u j) (tSample ω)) η (S j))
include hrec hret
/-- Single-antenna (`N_r = 1`) normalized squared prediction error bound `≤ 1 - η`. -/
theorem normalizedSqError_le_one_sub_eta_fin_one {lam : Fin 1 → ℂ} {t : ℝ}
    (hu : linearCombChannel (fun j ↦ fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) t)) lam ≠
      0) : normalizedSqError
      (linearCombChannel (fun j ↦ fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) t)) lam)
      (linearCombChannel (fun j ↦ truncatedDftChannel q (S j) (dopplerAmplitude (a_d j) (w_d j) t))
        lam) ≤ 1 - η :=
  normalizedSqError_le_one_sub_eta_of_orthogonal
    (h_res := fun j ↦ residualDftChannel q (S j) (dopplerAmplitude (a_d j) (w_d j) t)) hu
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun j ↦ fullDftChannel_eq_truncated_add_residual q (S j) _)
    (fun j ↦ norm_sq_dl_residual_le_of_partialReciprocity μ q (hrec j) (hret j) t)

/-- Empirical `N_L`-subframe single-antenna normalized squared error bound `≤ 1 - η`. -/
theorem empiricalMean_normalizedSqError_le_one_sub_eta_fin_one {N_L : ℕ} (hNL : 0 < N_L)
    {lam : Fin N_L → Fin 1 → ℂ} {tSub : Fin N_L → ℝ} (hu : ∀ l, linearCombChannel
      (fun j ↦ fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) (tSub l))) (lam l) ≠ 0) :
    ((N_L : ℝ)⁻¹) * (∑ l, normalizedSqError (linearCombChannel (fun j ↦ fullDftChannel q
        (dopplerAmplitude (a_d j) (w_d j) (tSub l))) (lam l)) (linearCombChannel
      (fun j ↦ truncatedDftChannel q (S j) (dopplerAmplitude (a_d j) (w_d j) (tSub l)))
      (lam l))) ≤ 1 - η :=
  empiricalMean_normalizedSqError_le hNL fun l ↦
    normalizedSqError_le_one_sub_eta_fin_one μ q hrec hret (hu l)
end SingleAntennaReciprocity

section MultiAntennaReciprocity
variable [DecidableEq ι] {N_r : ℕ} {a_u a_d : Fin N_r → ι → Fin 1 → ℂ}
  {w_u w_d : Fin N_r → ι → Fin 1 → ℝ} {f_u f_d : ℝ} {tSample : Ω → ℝ} {η : ℝ}
  {S : Fin N_r → Finset ι}
  (hrec : ∀ j, HasPartialReciprocity (a_u j) (a_d j) (w_u j) (w_d j) f_u f_d)
  (hret : ∀ j, IsJaddPowerRetaining μ q
    (fun ω ↦ dopplerAmplitude (a_u j) (w_u j) (tSample ω)) η (S j))
include hrec hret
/-- Sharp multi-antenna error bound `(re (trace (channelGramMatrix h_full)) / χ) * (1 - η)`. -/
theorem normalizedSqError_le_trace_div_eigenvalue_mul_one_sub_eta {t χ : ℝ}
    {u : EuclideanSpace ℂ ι} (hχ : 0 < χ) (hu : u ≠ 0) (heig : (widebandMatrix (fun j ↦
      fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) t))).toEuclideanLin u = (χ : ℂ) • u) :
    let h_full := fun j ↦ fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) t)
    normalizedSqError u (linearCombChannel (fun j ↦ truncatedDftChannel q (S j)
        (dopplerAmplitude (a_d j) (w_d j) t)) (canonicalChannelWeight h_full (χ : ℂ) u)) ≤
      (RCLike.re (channelGramMatrix h_full).trace / χ) * (1 - η) := by
  intro h_full; let lam := canonicalChannelWeight h_full (χ : ℂ) u
  have hu_eq := linearCombChannel_canonicalChannelWeight_of_eigenvector
    (Complex.ofReal_ne_zero.mpr hχ.ne') heig
  have hres_sum : ∑ j, ‖residualDftChannel q (S j) (dopplerAmplitude (a_d j) (w_d j) t)‖ ^ 2 ≤
      (1 - η) * RCLike.re (channelGramMatrix h_full).trace := by
    rw [trace_channelGramMatrix_re, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦
      norm_sq_dl_residual_le_of_partialReciprocity μ q (hrec j) (hret j) t
  rw [normalizedSqError_apply, show u - linearCombChannel (fun j ↦ truncatedDftChannel q (S j)
      (dopplerAmplitude (a_d j) (w_d j) t)) lam = linearCombChannel (fun j ↦ residualDftChannel q
      (S j) (dopplerAmplitude (a_d j) (w_d j) t)) lam by rw [← hu_eq]; exact
      linearCombChannel_fullDftChannel_sub_truncatedDftChannel q S _ _,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr hu) 2)]
  have hlam_norm : ‖u‖ ^ 2 = χ * ‖WithLp.toLp 2 lam‖ ^ 2 :=
    norm_sq_eq_mul_norm_sq_canonicalChannelWeight hχ.ne' heig
  exact ((norm_sq_linearCombChannel_le_mul_sum _ lam).trans (mul_le_mul_of_nonneg_left hres_sum
    (sq_nonneg _))).trans_eq (by rw [hlam_norm]; field_simp [hχ.ne'])

/-- Empirical `N_L`-subframe multi-antenna normalized squared error bound `≤ C * (1 - η)`. -/
theorem empiricalMean_normalizedSqError_le_mul_one_sub_eta {N_L : ℕ} (hNL : 0 < N_L) {C : ℝ}
    {tSub χ : Fin N_L → ℝ} {u : Fin N_L → EuclideanSpace ℂ ι} (hχ : ∀ l, 0 < χ l)
    (hu : ∀ l, u l ≠ 0) (heig : ∀ l, (widebandMatrix (fun j ↦ fullDftChannel q (dopplerAmplitude
      (a_d j) (w_d j) (tSub l)))).toEuclideanLin (u l) = (χ l : ℂ) • u l)
    (hratio : ∀ l, RCLike.re (channelGramMatrix (fun j ↦ fullDftChannel q (dopplerAmplitude
      (a_d j) (w_d j) (tSub l)))).trace / χ l ≤ C) :
    ((N_L : ℝ)⁻¹) * (∑ l, normalizedSqError (u l) (linearCombChannel (fun j ↦ truncatedDftChannel q
        (S j) (dopplerAmplitude (a_d j) (w_d j) (tSub l))) (canonicalChannelWeight (fun j ↦
      fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) (tSub l))) (χ l : ℂ) (u l)))) ≤
      C * (1 - η) := by
  refine empiricalMean_normalizedSqError_le hNL fun l ↦ ?_
  have hu_eq := linearCombChannel_canonicalChannelWeight_of_eigenvector
    (Complex.ofReal_ne_zero.mpr (hχ l).ne') (heig l)
  obtain ⟨j, hj⟩ : ∃ j, fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) (tSub l)) ≠ 0 := by
    by_contra! hall; exact hu l (hu_eq ▸ by simp [linearCombChannel_def, hall])
  have hres := norm_sq_dl_residual_le_of_partialReciprocity μ q (hrec j) (hret j) (tSub l)
  have h1_eta_nn : 0 ≤ 1 - η := by
    have : 0 < ‖fullDftChannel q (dopplerAmplitude (a_d j) (w_d j) (tSub l))‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hj) 2
    have : 0 ≤ ‖residualDftChannel q (S j) (dopplerAmplitude (a_d j) (w_d j) (tSub l))‖ ^ 2 :=
      sq_nonneg _
    nlinarith
  exact (normalizedSqError_le_trace_div_eigenvalue_mul_one_sub_eta μ q hrec hret (hχ l) (hu l)
    (heig l)).trans (mul_le_mul_of_nonneg_right (hratio l) h1_eta_nn)
end MultiAntennaReciprocity
end ReciprocityBounds
end PredictionError

end Papers.arxiv_2410_04475
