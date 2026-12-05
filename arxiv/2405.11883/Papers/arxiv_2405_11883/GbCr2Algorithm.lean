module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.EncodingScheme
public import Papers.arxiv_2405_11883.ChiSquaredBounds
public import Papers.arxiv_2405_11883.NeymanPearsonDetection
public import Papers.arxiv_2405_11883.ComplexityAndMetrics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Max

/-!
# GB-CR² Channel Reconstruction and Collision Resolution Algorithm

Formalization of Section 3.3 (GB-CR² algorithm for frequency-selective fading channels) of
Tianya Li et al., "Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword
Collisions" (`arXiv:2405.11883v1`), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`, `ll. 299–408`)

* `\label{equ-30}` (`ll. 301–305`): `reconstructFdChannelOneBased`, `reconstructFdChannel`,
  `reconstructFdChannelOneBased_eq_toDelayDiag_mul`, `reconstructFdChannel_equivChannelMatrix`.
* `\label{pic-3}` (`ll. 306–317`), `\label{equ-33}`:
  `CollisionGraph`, `cfoGridPhase`, `cfoGridPhase_eq_cfoPhaseApprox`, `norm_cfoGridPhase_eq_one`,
  `cfoGridPhase_ne_zero`, `gbcCompensatedChannel`, `gbcEdgeWeight`, `gbcPathWeight`,
  `gbcPathWeight_nonneg`, `gbcPathWeight_eq_zero_iff`, `gbcFindMinWeightPath`,
  `gbcFindMinWeightPath_spec`.
* `\label{equ-34}`, `Remark 2`,
  `\label{line-14-2}` (`ll. 332–408`): `gbcValidPath`, `gbcMinEnergySlot`, `gbcNonCollidedSlots`,
  `gbcMinEnergySlot_mem_nonCollidedSlots`, `gbcAvgChannel`, `gbcSicUpdate`, `GbCr2RecoveredPath`,
  `gbCr2FsfStep`, `gbCr2FsfStepPrune`, `gbCr2FsfRun`, `gbCr2FsfRunPrune`, termination and exact
  recovery theorems, plus `Remark 2` (`ll. 372–374`) decoupled CFO search linearity and
  relative-energy collision-threshold theorems (`remark2_cfoSearch_card_linear`,
  `remark2_fsfGbCr2_isLittleO_quadratic_Q`, `remark2_flatGbCr2_isLittleO_quadratic_Q`,
  `remark2_gbcNonCollidedSlots_phase_invariant`, `remark2_relativeThreshold_scale_invariant`,
  `remark2_relativeThreshold_vs_absolute`). Concrete `pic-3` and `pic-5` witnesses live in
  `GbCr2Witnesses.lean`.

## Source notes

* `main.tex:303` uses 1-based tap ceiling `\lceil I / N \rceil` matching
  1-based `toDelayDiag p 1 * reconstructFdChannel ...`, while `equ-8` (`main.tex:184`) and
  `equ-4` (`main.tex:128`) use 0-based tap indices `0, ..., L - 1`.
* `main.tex:367` prints a transpose `^T` on
  `\widehat{\underline{\mathbf{X}}}_i`, whereas `alg-2` line 13 (`main.tex:400`) subtracts
  `q^i(\hat{\epsilon}_k)\widehat{\mathbf{H}}_k` directly from `S × M` matrix
  `\widehat{\mathbf{X}}^i_{v_{i, n_i}}`; we formalize `equ-39` with matching `S × M` dimensions.
-/

public section

namespace Papers.arxiv_2405_11883

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Frequency-Domain Channel Reconstruction (`equ-30`) -/

/-- Literal 1-based FD channel reconstruction (`equ-30`, `main.tex:303`) summing over active
linear indices `I ∈ active ⊆ Fin (p.L * N)` whose codeword index `(I : ℕ) % N` equals `n` with
1-based tap index `(I : ℕ) / N + 1` (`= ⌈(I + 1) / N⌉`). -/
noncomputable def reconstructFdChannelOneBased (p : OfdmSystemParams) {N M : ℕ}
    (active : Finset (Fin (p.L * N))) (Xhat : Matrix (Fin (p.L * N)) (Fin M) ℂ)
    (n : Fin N) : Matrix (Fin p.S) (Fin M) ℂ :=
  Matrix.of fun s m ↦ ∑ I ∈ active,
    if (I : ℕ) % N = (n : ℕ) then
      Xhat I m * Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
        (((I : ℕ) / N + 1 : ℕ) : ℂ) / (p.Nc : ℂ))
    else 0

theorem reconstructFdChannelOneBased_def (p : OfdmSystemParams) {N M : ℕ}
    (active : Finset (Fin (p.L * N))) (Xhat : Matrix (Fin (p.L * N)) (Fin M) ℂ) (n : Fin N) :
    reconstructFdChannelOneBased p active Xhat n = Matrix.of fun s m ↦ ∑ I ∈ active,
      if (I : ℕ) % N = (n : ℕ) then
        Xhat I m * Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
          (((I : ℕ) / N + 1 : ℕ) : ℂ) / (p.Nc : ℂ))
      else 0 := by rfl

@[simp, grind =]
theorem reconstructFdChannelOneBased_apply (p : OfdmSystemParams) {N M : ℕ}
    (active : Finset (Fin (p.L * N))) (Xhat : Matrix (Fin (p.L * N)) (Fin M) ℂ)
    (n : Fin N) (s : Fin p.S) (m : Fin M) :
    reconstructFdChannelOneBased p active Xhat n s m = ∑ I ∈ active,
      if (I : ℕ) % N = (n : ℕ) then
        Xhat I m * Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
          (((I : ℕ) / N + 1 : ℕ) : ℂ) / (p.Nc : ℂ))
      else 0 := by rfl

/-- Exact ceiling identity `⌈(I + 1) / N⌉ = I / N + 1` linking 1-based `equ-30` to `Nat.div`. -/
theorem nat_div_add_one_eq_ceil {I N : ℕ} (hN : 0 < N) :
    Nat.ceil (((I : ℝ) + 1) / (N : ℝ)) = I / N + 1 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  have hlt := Nat.mod_lt I hN
  have hmod := Nat.div_add_mod I N
  have hle : I / N * N ≤ I := by
    rw [Nat.mul_comm]; exact Nat.le.intro hmod
  have hlt' : I + 1 ≤ (I / N + 1) * N := by
    rw [Nat.add_one_mul, Nat.mul_comm (I / N) N]; omega
  have h1 : ((I / N : ℕ) : ℝ) * (N : ℝ) < (I : ℝ) + 1 := by
    exact_mod_cast Nat.lt_succ_of_le hle
  have h2 : (I : ℝ) + 1 ≤ ((I / N + 1 : ℕ) : ℝ) * (N : ℝ) := by
    exact_mod_cast hlt'
  refine ⟨?_, ?_⟩
  · push_cast; rwa [lt_div_iff₀ hNR]
  · rwa [div_le_iff₀ hNR]

/-- Zero-based FD channel reconstruction over `(Fin p.L × Fin N)` using `unnormDftLCol p l s`. -/
noncomputable def reconstructFdChannel (p : OfdmSystemParams) {N M : ℕ}
    (active : Finset (Fin p.L × Fin N)) (Xhat : Matrix (Fin p.L × Fin N) (Fin M) ℂ)
    (n : Fin N) : Matrix (Fin p.S) (Fin M) ℂ :=
  Matrix.of fun s m ↦ ∑ l : Fin p.L,
    if (l, n) ∈ active then Xhat (l, n) m * unnormDftLCol p l s else 0

theorem reconstructFdChannel_def (p : OfdmSystemParams) {N M : ℕ}
    (active : Finset (Fin p.L × Fin N)) (Xhat : Matrix (Fin p.L × Fin N) (Fin M) ℂ) (n : Fin N) :
    reconstructFdChannel p active Xhat n = Matrix.of fun s m ↦ ∑ l : Fin p.L,
      if (l, n) ∈ active then Xhat (l, n) m * unnormDftLCol p l s else 0 := by rfl

@[simp, grind =]
theorem reconstructFdChannel_apply (p : OfdmSystemParams) {N M : ℕ}
    (active : Finset (Fin p.L × Fin N)) (Xhat : Matrix (Fin p.L × Fin N) (Fin M) ℂ)
    (n : Fin N) (s : Fin p.S) (m : Fin M) :
    reconstructFdChannel p active Xhat n s m = ∑ l : Fin p.L,
      if (l, n) ∈ active then Xhat (l, n) m * unnormDftLCol p l s else 0 := by rfl

/-- The literal 1-based `equ-30` reconstruction equals `toDelayDiag p 1` times the 0-based
`reconstructFdChannel` on the reindexed matrix. -/
theorem reconstructFdChannelOneBased_eq_toDelayDiag_mul (p : OfdmSystemParams) {N M : ℕ}
    (active : Finset (Fin (p.L * N))) (Xhat : Matrix (Fin (p.L * N)) (Fin M) ℂ) (n : Fin N) :
    reconstructFdChannelOneBased p active Xhat n =
      toDelayDiag p 1 * reconstructFdChannel p (active.image finProdFinEquiv.symm)
        (Xhat.submatrix finProdFinEquiv id) n := by
  ext s m
  rw [reconstructFdChannelOneBased_apply, toDelayDiag_def, Matrix.diagonal_mul,
    reconstructFdChannel_apply, Finset.mul_sum]
  have hact : (∑ I ∈ active, if (I : ℕ) % N = (n : ℕ) then
      Xhat I m * Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
        (((I : ℕ) / N + 1 : ℕ) : ℂ) / (p.Nc : ℂ)) else 0) =
      ∑ I : Fin (p.L * N), if I ∈ active then
        if (I : ℕ) % N = (n : ℕ) then
          Xhat I m * Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
            (((I : ℕ) / N + 1 : ℕ) : ℂ) / (p.Nc : ℂ))
        else 0 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hact, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · have hval : (finProdFinEquiv (l, n) : ℕ) = (n : ℕ) + N * (l : ℕ) := by rfl
    have hmod : (finProdFinEquiv (l, n) : ℕ) % N = (n : ℕ) := by
      rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt n.isLt]
    have hdiv : (finProdFinEquiv (l, n) : ℕ) / N = (l : ℕ) := by
      rw [hval, Nat.add_mul_div_left _ _ n.pos, Nat.div_eq_of_lt n.isLt, zero_add]
    have hmem : finProdFinEquiv (l, n) ∈ active ↔
        (l, n) ∈ active.image finProdFinEquiv.symm := by
      simp only [Finset.mem_image]
      exact ⟨fun h ↦ ⟨_, h, finProdFinEquiv.symm_apply_apply (l, n)⟩,
        fun ⟨I, hI, hIe⟩ ↦ by rwa [← hIe, finProdFinEquiv.apply_symm_apply]⟩
    simp only [hmem, hmod, ↓reduceIte, hdiv, Matrix.submatrix_apply, id_eq, unnormDftLCol_apply]
    split_ifs with h
    · rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp
  · intro n' _ hne
    have hval : (finProdFinEquiv (l, n') : ℕ) = (n' : ℕ) + N * (l : ℕ) := by rfl
    have hmod : (finProdFinEquiv (l, n') : ℕ) % N = (n' : ℕ) := by
      rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt n'.isLt]
    have hne' : (n' : ℕ) ≠ (n : ℕ) := fun h ↦ hne (Fin.ext h)
    rw [hmod]
    simp [hne']
  · intro hmem; exact absurd (Finset.mem_univ n) hmem

/-- On `equivChannelMatrix d pVec hDd`, when `active` contains every nonzero tap `(l, n)`,
`reconstructFdChannel` recovers the exact superimposed user FD channels for codeword `n`. -/
theorem reconstructFdChannel_equivChannelMatrix (p : OfdmSystemParams) {N Ka M : ℕ}
    (active : Finset (Fin p.L × Fin N)) (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ)
    (hDd : Fin Ka → Fin p.L → Fin M → ℂ) (n : Fin N)
    (hact : ∀ l : Fin p.L,
      (∃ m : Fin M, equivChannelMatrix d pVec hDd (l, n) m ≠ 0) → (l, n) ∈ active) :
    reconstructFdChannel p active (equivChannelMatrix d pVec hDd) n =
      ∑ k ∈ Finset.univ.filter (fun k ↦ d k = n), pVec k • fdUserChannelFromDd p hDd k := by
  ext s m
  rw [reconstructFdChannel_apply, Matrix.sum_apply]
  have hdrop : (∑ l : Fin p.L, if (l, n) ∈ active then
      equivChannelMatrix d pVec hDd (l, n) m * unnormDftLCol p l s else 0) =
      ∑ l : Fin p.L, equivChannelMatrix d pVec hDd (l, n) m * unnormDftLCol p l s := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hmem
    · rfl
    · have hz : equivChannelMatrix d pVec hDd (l, n) m = 0 := by
        by_contra hne; exact hmem (hact l ⟨m, hne⟩)
      rw [hz, zero_mul]
  rw [hdrop]
  simp_rw [equivChannelMatrix_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, fdUserChannelFromDd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### Section 2: Collision Graph, CFO Grid Phase, Weights, and MWP (`pic-3`, `equ-31`–`equ-33`)
-/

/-- Multi-stage collision graph with `Tp` stages, `Nt t` nodes per stage, codeword indices
`Fin N`, `S × M` FD node channel matrices, and tree-spliced candidate paths (`main.tex:312`). -/
@[ext]
structure CollisionGraph (S M Tp N : ℕ) where
  /-- Number of detected nodes `N_t` at stage `t`. -/
  Nt : Fin Tp → ℕ
  /-- Codeword index `v_{t, n_t} ∈ Fin N` associated with each node. -/
  nodeCodeword : ∀ t : Fin Tp, Fin (Nt t) → Fin N
  /-- Estimated `S × M` frequency-domain channel matrix at each node. -/
  nodeChannel : ∀ t : Fin Tp, Fin (Nt t) → Matrix (Fin S) (Fin M) ℂ
  /-- Candidate tree-spliced paths `p ∈ \mathcal{P}`. -/
  paths : Finset (∀ t : Fin Tp, Fin (Nt t))

/-- Quantized CFO grid phase `q^t(ε) = exp(2πi · ε · ((L + Nc)t - (Nc + 1)/2) / Nc)`
(`main.tex:322`, 1-based stage `t`). -/
noncomputable def cfoGridPhase (Nc L t : ℕ) (ε : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ε * (((L + Nc : ℝ) * t - ((Nc : ℝ) + 1) / 2)) / Nc)

theorem cfoGridPhase_def (Nc L t : ℕ) (ε : ℝ) :
    cfoGridPhase Nc L t ε = Complex.exp
      (2 * Real.pi * Complex.I * ε * (((L + Nc : ℝ) * t - ((Nc : ℝ) + 1) / 2)) / Nc) := by rfl

/-- Zero CFO gives unit grid phase `q^t(0) = 1`. -/
@[simp]
theorem cfoGridPhase_zero (Nc L t : ℕ) : cfoGridPhase Nc L t 0 = 1 := by
  simp [cfoGridPhase_def]

/-- `cfoGridPhase` equals the accumulated CFO phase approximation `cfoPhaseApprox_eq` from
`SystemModel.lean` (`equ-6`, `main.tex:153`). -/
theorem cfoGridPhase_eq_cfoPhaseApprox (Nc L t : ℕ) (ε : ℝ) :
    cfoGridPhase Nc L t ε =
      cfoAccPhase Nc L t ε * Complex.exp (Complex.I * Real.pi * ε * (Nc - 1) / Nc) :=
  (cfoPhaseApprox_eq Nc L t ε).symm

/-- Every quantized CFO grid phase lies on the unit circle. -/
theorem norm_cfoGridPhase_eq_one (Nc L t : ℕ) (ε : ℝ) : ‖cfoGridPhase Nc L t ε‖ = 1 := by
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) *
      (((L + Nc : ℝ) : ℂ) * (t : ℂ) - (((Nc : ℝ) : ℂ) + 1) / 2) / (Nc : ℂ) =
      ((2 * Real.pi * ε * (((L + Nc : ℝ) * t - ((Nc : ℝ) + 1) / 2)) / Nc : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [cfoGridPhase_def, hexp]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every quantized CFO grid phase is nonzero. -/
theorem cfoGridPhase_ne_zero (Nc L t : ℕ) (ε : ℝ) : cfoGridPhase Nc L t ε ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_cfoGridPhase_eq_one]; exact one_ne_zero)

/-- Phase-compensated FD channel matrix `\widehat{\underline{X}}_i = X̂^i_{p_i} / q^{i+1}(ε)`
at stage `i : Fin Tp` (`main.tex:337`). -/
noncomputable def gbcCompensatedChannel {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) (i : Fin Tp) :
    Matrix (Fin S) (Fin M) ℂ :=
  (cfoGridPhase Nc L ((i : ℕ) + 1) ε)⁻¹ • g.nodeChannel i (p i)

theorem gbcCompensatedChannel_def {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) (i : Fin Tp) :
    gbcCompensatedChannel g Nc L p ε i =
      (cfoGridPhase Nc L ((i : ℕ) + 1) ε)⁻¹ • g.nodeChannel i (p i) := by rfl

@[simp]
theorem gbcCompensatedChannel_zero_cfo {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (i : Fin Tp) :
    gbcCompensatedChannel g Nc L p 0 i = g.nodeChannel i (p i) := by
  simp [gbcCompensatedChannel_def]

/-- Pairwise edge weight `w_{j, n_j}^{i, n_i}(ε)` (`equ-31`, `main.tex:320`). -/
noncomputable def gbcEdgeWeight {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) (i j : Fin Tp) : ℝ :=
  ‖gbcCompensatedChannel g Nc L p ε i - gbcCompensatedChannel g Nc L p ε j‖ ^ 2

theorem gbcEdgeWeight_def {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) (i j : Fin Tp) :
    gbcEdgeWeight g Nc L p ε i j =
      ‖gbcCompensatedChannel g Nc L p ε i - gbcCompensatedChannel g Nc L p ε j‖ ^ 2 := by rfl

/-- Nonnegativity of `gbcEdgeWeight`. -/
theorem gbcEdgeWeight_nonneg {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) (i j : Fin Tp) :
    0 ≤ gbcEdgeWeight g Nc L p ε i j := sq_nonneg _

private lemma frobenius_norm_sq_eq_zero_iff {S M : ℕ} (A : Matrix (Fin S) (Fin M) ℂ) :
    ‖A‖ ^ 2 = 0 ↔ A = 0 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h; ext s m
    have hm := h (s, m) (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  · intro h p _; simp [h]

/-- An edge weight vanishes iff the compensated channels at slots `i` and `j` agree. -/
theorem gbcEdgeWeight_eq_zero_iff {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) (i j : Fin Tp) :
    gbcEdgeWeight g Nc L p ε i j = 0 ↔
      gbcCompensatedChannel g Nc L p ε i = gbcCompensatedChannel g Nc L p ε j := by
  rw [gbcEdgeWeight_def, frobenius_norm_sq_eq_zero_iff, sub_eq_zero]

/-- Total path weight `\Omega(p, ε) = ∑_{i < j} w_{j, n_j}^{i, n_i}(ε)`
(`equ-32`, `main.tex:324`). -/
noncomputable def gbcPathWeight {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin Tp × Fin Tp)).filter (fun ij ↦ ij.1 < ij.2),
    gbcEdgeWeight g Nc L p ε ij.1 ij.2

theorem gbcPathWeight_def {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) :
    gbcPathWeight g Nc L p ε =
      ∑ ij ∈ (Finset.univ : Finset (Fin Tp × Fin Tp)).filter (fun ij ↦ ij.1 < ij.2),
        gbcEdgeWeight g Nc L p ε ij.1 ij.2 := by rfl

/-- Number of ordered stage pairs `(i, j)` with `i < j` equals `Nat.choose Tp 2` (`C_{Tp}^2`,
`main.tex:312` footnote for `Tp = 4`). -/
theorem card_strictPairs_eq_choose (Tp : ℕ) :
    ((Finset.univ : Finset (Fin Tp × Fin Tp)).filter (fun ij ↦ ij.1 < ij.2)).card =
      Tp.choose 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hrow (j : Fin Tp) : (∑ i : Fin Tp, if i < j then 1 else 0) = (j : ℕ) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter fun i : Fin Tp ↦ i < j) =
        (Finset.range (j : ℕ)).attach.map
          ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.isLt⟩,
            (by intro a b h; exact Subtype.ext (Fin.mk.inj h))⟩ := by
      ext i
      rw [Finset.mem_filter, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨(i : ℕ), Finset.mem_range.mpr hi.2⟩, Finset.mem_attach _ _, Fin.ext rfl⟩,
        fun ⟨⟨a, ha⟩, _, hae⟩ ↦ ⟨Finset.mem_univ i, by rw [← hae]; exact Finset.mem_range.mp ha⟩⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) Tp, Finset.sum_range_id, Nat.choose_two_right]

/-- Nonnegativity of `gbcPathWeight`. -/
theorem gbcPathWeight_nonneg {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) :
    0 ≤ gbcPathWeight g Nc L p ε :=
  Finset.sum_nonneg fun _ _ ↦ gbcEdgeWeight_nonneg g Nc L p ε _ _

/-- Total path weight vanishes iff compensated node channels agree pairwise across all stages. -/
theorem gbcPathWeight_eq_zero_iff {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) :
    gbcPathWeight g Nc L p ε = 0 ↔
      ∀ i j : Fin Tp,
        gbcCompensatedChannel g Nc L p ε i = gbcCompensatedChannel g Nc L p ε j := by
  rw [gbcPathWeight_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun ij _ ↦ gbcEdgeWeight_nonneg g Nc L p ε ij.1 ij.2)]
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (gbcEdgeWeight_eq_zero_iff g Nc L p ε i j).mp (h (i, j) (by simp [hij]))
    · rfl
    · exact ((gbcEdgeWeight_eq_zero_iff g Nc L p ε j i).mp (h (j, i) (by simp [hji]))).symm
  · intro h ij _
    exact (gbcEdgeWeight_eq_zero_iff g Nc L p ε ij.1 ij.2).mpr (h ij.1 ij.2)

/-- Minimum-weight path search (`equ-33`, `main.tex:328`) returning `(p̂, ε̂) ∈ P × q` minimizing
`gbcPathWeight g Nc L p ε`. -/
noncomputable def gbcFindMinWeightPath {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (P : Finset (∀ t : Fin Tp, Fin (g.Nt t))) (hP : P.Nonempty)
    (q : Finset ℝ) (hq : q.Nonempty) : (∀ t : Fin Tp, Fin (g.Nt t)) × ℝ :=
  Classical.choose (Finset.exists_min_image (P ×ˢ q)
    (fun pε ↦ gbcPathWeight g Nc L pε.1 pε.2) (hP.product hq))

/-- Specification of `gbcFindMinWeightPath`: `(p̂, ε̂) ∈ P × q` attains global minimum weight. -/
theorem gbcFindMinWeightPath_spec {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (P : Finset (∀ t : Fin Tp, Fin (g.Nt t))) (hP : P.Nonempty)
    (q : Finset ℝ) (hq : q.Nonempty) :
    let res := gbcFindMinWeightPath g Nc L P hP q hq
    res.1 ∈ P ∧ res.2 ∈ q ∧
      ∀ p ∈ P, ∀ ε ∈ q, gbcPathWeight g Nc L res.1 res.2 ≤ gbcPathWeight g Nc L p ε := by
  have hspec := Classical.choose_spec (Finset.exists_min_image (P ×ˢ q)
    (fun pε ↦ gbcPathWeight g Nc L pε.1 pε.2) (hP.product hq))
  change (gbcFindMinWeightPath g Nc L P hP q hq) ∈ P ×ˢ q ∧ _ at hspec
  refine ⟨(Finset.mem_product.mp hspec.1).1, (Finset.mem_product.mp hspec.1).2,
    fun p hp ε hε ↦ ?_⟩
  exact hspec.2 (p, ε) (Finset.mem_product.mpr ⟨hp, hε⟩)

/-! ### Section 3: Path Validation, Collision Threshold, Averaging, and FSF Loop -/

/-- Path validity criterion (`equ-34`, `main.tex:335`): every pair of distinct stages satisfies
`‖X̄_i - X̄_j‖_F^2 < max ‖X̄_i‖_F^2 ‖X̄_j‖_F^2`. -/
def gbcValidPath {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) : Prop :=
  ∀ i j : Fin Tp, i ≠ j →
    ‖gbcCompensatedChannel g Nc L p ε i - gbcCompensatedChannel g Nc L p ε j‖ ^ 2 <
      max (‖gbcCompensatedChannel g Nc L p ε i‖ ^ 2) (‖gbcCompensatedChannel g Nc L p ε j‖ ^ 2)

theorem gbcValidPath_def {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) :
    gbcValidPath g Nc L p ε ↔ ∀ i j : Fin Tp, i ≠ j →
      ‖gbcCompensatedChannel g Nc L p ε i - gbcCompensatedChannel g Nc L p ε j‖ ^ 2 <
        max (‖gbcCompensatedChannel g Nc L p ε i‖ ^ 2)
          (‖gbcCompensatedChannel g Nc L p ε j‖ ^ 2) := by rfl

/-- Reference slot `j₀` on `p` minimizing compensated channel energy `‖X̄_j‖_F^2`
(`main.tex:361`). -/
noncomputable def gbcMinEnergySlot {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) : Fin Tp :=
  Classical.choose (Finset.univ.exists_min_image
    (fun j : Fin Tp ↦ ‖gbcCompensatedChannel g Nc L p ε j‖ ^ 2) ⟨⟨0, hTp⟩, Finset.mem_univ _⟩)

/-- Minimality of the reference slot `gbcMinEnergySlot`. -/
theorem gbcMinEnergySlot_le {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) (j : Fin Tp) :
    ‖gbcCompensatedChannel g Nc L p ε (gbcMinEnergySlot g hTp Nc L p ε)‖ ^ 2 ≤
      ‖gbcCompensatedChannel g Nc L p ε j‖ ^ 2 := by
  have hspec := Classical.choose_spec (Finset.univ.exists_min_image
    (fun k : Fin Tp ↦ ‖gbcCompensatedChannel g Nc L p ε k‖ ^ 2) ⟨⟨0, hTp⟩, Finset.mem_univ _⟩)
  exact hspec.2 j (Finset.mem_univ j)

/-- Non-collided slot set `\mathcal{V}_p` (`equ-37`, `main.tex:359`): stages `i` within Frobenius
distance squared `≤ γc` of the minimum-energy reference slot `j₀`. -/
noncomputable def gbcNonCollidedSlots {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ) : Finset (Fin Tp) :=
  @Finset.filter (Fin Tp)
    (fun i : Fin Tp ↦
      ‖gbcCompensatedChannel g Nc L p ε i -
        gbcCompensatedChannel g Nc L p ε (gbcMinEnergySlot g hTp Nc L p ε)‖ ^ 2 ≤ γc)
    (Classical.decPred _) Finset.univ

theorem gbcNonCollidedSlots_def {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ) :
    gbcNonCollidedSlots g hTp Nc L p ε γc =
      @Finset.filter (Fin Tp)
        (fun i : Fin Tp ↦
          ‖gbcCompensatedChannel g Nc L p ε i -
            gbcCompensatedChannel g Nc L p ε (gbcMinEnergySlot g hTp Nc L p ε)‖ ^ 2 ≤ γc)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_gbcNonCollidedSlots_iff {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ) (i : Fin Tp) :
    i ∈ gbcNonCollidedSlots g hTp Nc L p ε γc ↔
      ‖gbcCompensatedChannel g Nc L p ε i -
        gbcCompensatedChannel g Nc L p ε (gbcMinEnergySlot g hTp Nc L p ε)‖ ^ 2 ≤ γc := by
  rw [gbcNonCollidedSlots_def, Finset.mem_filter]
  simp

/-- The minimum-energy reference slot always belongs to `gbcNonCollidedSlots` when `0 ≤ γc`,
guarding division by `|V_p|` in `equ-39`. -/
theorem gbcMinEnergySlot_mem_nonCollidedSlots {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ)
    {γc : ℝ} (hγc : 0 ≤ γc) :
    gbcMinEnergySlot g hTp Nc L p ε ∈ gbcNonCollidedSlots g hTp Nc L p ε γc := by
  rw [mem_gbcNonCollidedSlots_iff, sub_self, norm_zero, sq]
  simpa using hγc

/-- At least one non-collided slot exists whenever `0 ≤ γc`. -/
theorem card_gbcNonCollidedSlots_pos {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ)
    {γc : ℝ} (hγc : 0 ≤ γc) :
    0 < (gbcNonCollidedSlots g hTp Nc L p ε γc).card :=
  Finset.card_pos.mpr ⟨_, gbcMinEnergySlot_mem_nonCollidedSlots g hTp Nc L p ε hγc⟩

/-- With the Neyman–Pearson threshold `γc = npCriticalThreshold S M σeSq ζ` (`equ-38`),
`1 ≤ |V_p|` holds unconditionally for positive `S, M, σeSq` and `ζ ∈ (0, 1)`. -/
theorem card_gbcNonCollidedSlots_pos_of_npCriticalThreshold {S M Tp N : ℕ}
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (hS : 0 < S) (hM : 0 < M)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ)
    {σeSq ζ : ℝ} (hσe : 0 < σeSq) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ (gbcNonCollidedSlots g hTp Nc L p ε (npCriticalThreshold S M σeSq ζ)).card :=
  card_gbcNonCollidedSlots_pos g hTp Nc L p ε (npCriticalThreshold_pos hS hM hσe hζ).le

/-- Non-collided channel averaging (`equ-39`, `main.tex:367`):
`Ĥ_k = (1 / |V_p|) ∑_{i ∈ V_p} \widehat{\underline{X}}_i`. -/
noncomputable def gbcAvgChannel {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ) :
    Matrix (Fin S) (Fin M) ℂ :=
  let Vp := gbcNonCollidedSlots g hTp Nc L p ε γc
  (1 / (Vp.card : ℂ)) • ∑ i ∈ Vp, gbcCompensatedChannel g Nc L p ε i

theorem gbcAvgChannel_def {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ) :
    gbcAvgChannel g hTp Nc L p ε γc =
      let Vp := gbcNonCollidedSlots g hTp Nc L p ε γc
      (1 / (Vp.card : ℂ)) • ∑ i ∈ Vp, gbcCompensatedChannel g Nc L p ε i := by rfl

/-- Averaging identical compensated channel estimates over `Vp` recovers `H` whenever `0 ≤ γc`. -/
theorem gbcAvgChannel_eq_of_const {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ)
    {γc : ℝ} (hγc : 0 ≤ γc) (H : Matrix (Fin S) (Fin M) ℂ)
    (hconst : ∀ i ∈ gbcNonCollidedSlots g hTp Nc L p ε γc,
      gbcCompensatedChannel g Nc L p ε i = H) :
    gbcAvgChannel g hTp Nc L p ε γc = H := by
  rw [gbcAvgChannel_def]
  dsimp only
  have hcard : ((gbcNonCollidedSlots g hTp Nc L p ε γc).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_gbcNonCollidedSlots_pos g hTp Nc L p ε hγc).ne'
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ _ H,
    smul_smul, one_div, inv_mul_cancel₀ hcard, one_smul]

/-- Channel update table for `gbcSicUpdate` subtracting `q^{t+1}(ε̂) • Ĥ` on collided slots. -/
noncomputable def gbcSicUpdateChannel {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ)
    (Hhat : Matrix (Fin S) (Fin M) ℂ) (t : Fin Tp) (v : Fin (g.Nt t)) :
    Matrix (Fin S) (Fin M) ℂ :=
  if t ∉ gbcNonCollidedSlots g hTp Nc L p ε γc ∧ v = p t then
    g.nodeChannel t v - cfoGridPhase Nc L ((t : ℕ) + 1) ε • Hhat
  else g.nodeChannel t v

/-- In-place successive interference cancellation (`alg-2` line 13, `main.tex:400`): subtracts
`q^{t+1}(ε̂) • Ĥ` from every collided node `p t` (`t ∉ Vp`), propagating across shared nodes. -/
@[expose] noncomputable def gbcSicUpdate {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ)
    (Hhat : Matrix (Fin S) (Fin M) ℂ) : CollisionGraph S M Tp N where
  Nt := g.Nt
  nodeCodeword := g.nodeCodeword
  nodeChannel := gbcSicUpdateChannel g hTp Nc L p ε γc Hhat
  paths := g.paths

@[simp]
theorem gbcSicUpdate_nodeChannel_apply {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ)
    (Hhat : Matrix (Fin S) (Fin M) ℂ) (t : Fin Tp) (v : Fin (g.Nt t)) :
    (gbcSicUpdate g hTp Nc L p ε γc Hhat).nodeChannel t v =
      if t ∉ gbcNonCollidedSlots g hTp Nc L p ε γc ∧ v = p t then
        g.nodeChannel t v - cfoGridPhase Nc L ((t : ℕ) + 1) ε • Hhat
      else g.nodeChannel t v := by rfl

/-- Record of one recovered user path, reconstructed `S × M` FD channel, and estimated CFO. -/
@[ext]
structure GbCr2RecoveredPath (S M Tp : ℕ) (Nt : Fin Tp → ℕ) where
  /-- Recovered multi-stage path `p̂_k`. -/
  path : ∀ t : Fin Tp, Fin (Nt t)
  /-- Reconstructed FD channel matrix `\widehat{H}_k`. -/
  channel : Matrix (Fin S) (Fin M) ℂ
  /-- Estimated CFO `\hat{\epsilon}_k`. -/
  cfo : ℝ

private noncomputable def gbCr2FsfStepAux {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    Option (GbCr2RecoveredPath S M Tp g.Nt) × CollisionGraph S M Tp N :=
  if hP : g.paths.Nonempty then
    let pε := gbcFindMinWeightPath g Nc L g.paths hP q hq
    @ite _ (gbcValidPath g Nc L pε.1 pε.2) (Classical.propDecidable _)
      (let Hhat := gbcAvgChannel g hTp Nc L pε.1 pε.2 γc
       let Vp := gbcNonCollidedSlots g hTp Nc L pε.1 pε.2 γc
       let nextPaths :=
         if prune then g.paths.filter fun p ↦ p ≠ pε.1 ∧ ∀ t ∈ Vp, p t ≠ pε.1 t
         else g.paths.erase pε.1
       (some ⟨pε.1, Hhat, pε.2⟩,
         ⟨g.Nt, g.nodeCodeword,
           (gbcSicUpdate g hTp Nc L pε.1 pε.2 γc Hhat).nodeChannel, nextPaths⟩))
      (none, ⟨g.Nt, g.nodeCodeword, g.nodeChannel, g.paths.erase pε.1⟩)
  else (none, g)

/-- Single FSF iteration of `alg-2` (lines 6–13): extracts minimum-weight `(p̂, ε̂)`, removes
`p̂` from `paths`, and if valid recovers `\widehat{H}_k` and applies SIC. -/
noncomputable def gbCr2FsfStep {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    Option (GbCr2RecoveredPath S M Tp g.Nt) × CollisionGraph S M Tp N :=
  gbCr2FsfStepAux false g hTp Nc L q hq γc

/-- Pruning FSF step variant (`main.tex:369`): removes `p̂` and all remaining paths sharing any
non-collided node of `p̂`. -/
noncomputable def gbCr2FsfStepPrune {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    Option (GbCr2RecoveredPath S M Tp g.Nt) × CollisionGraph S M Tp N :=
  gbCr2FsfStepAux true g hTp Nc L q hq γc

private lemma gbCr2FsfStepAux_nt {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty)
    (γc : ℝ) :
    (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2.Nt = g.Nt := by
  classical
  dsimp only [gbCr2FsfStepAux]
  split_ifs <;> rfl

/-- Node counts `Nt` are preserved by `gbCr2FsfStep`. -/
theorem gbCr2FsfStep_nt {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    (gbCr2FsfStep g hTp Nc L q hq γc).2.Nt = g.Nt :=
  gbCr2FsfStepAux_nt false g hTp Nc L q hq γc

/-- Node counts `Nt` are preserved by `gbCr2FsfStepPrune`. -/
theorem gbCr2FsfStepPrune_nt {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    (gbCr2FsfStepPrune g hTp Nc L q hq γc).2.Nt = g.Nt :=
  gbCr2FsfStepAux_nt true g hTp Nc L q hq γc

private lemma gbCr2FsfStepAux_paths_card_lt {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty)
    (γc : ℝ) (hP : g.paths.Nonempty) :
    (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2.paths.card < g.paths.card := by
  dsimp only [gbCr2FsfStepAux]
  rw [dite_eq_left hP]
  set pε := gbcFindMinWeightPath g Nc L g.paths hP q hq
  have hp_mem : pε.1 ∈ g.paths := (gbcFindMinWeightPath_spec g Nc L g.paths hP q hq).1
  by_cases hv : gbcValidPath g Nc L pε.1 pε.2
  · rw [ite_eq_left hv]
    cases prune
    · exact Finset.card_erase_lt_of_mem hp_mem
    · have hsub : (g.paths.filter fun p ↦ p ≠ pε.1 ∧
          ∀ t ∈ gbcNonCollidedSlots g hTp Nc L pε.1 pε.2 γc, p t ≠ pε.1 t) ⊆
          g.paths.erase pε.1 := fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        exact Finset.mem_erase.mpr ⟨hp.2.1, hp.1⟩
      exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hp_mem)
  · rw [ite_eq_right hv]
    exact Finset.card_erase_lt_of_mem hp_mem

/-- Strict termination measure decrease for `gbCr2FsfStep` whenever `g.paths.Nonempty`. -/
theorem gbCr2FsfStep_paths_card_lt {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) :
    (gbCr2FsfStep g hTp Nc L q hq γc).2.paths.card < g.paths.card :=
  gbCr2FsfStepAux_paths_card_lt false g hTp Nc L q hq γc hP

/-- Strict termination measure decrease for `gbCr2FsfStepPrune` whenever `g.paths.Nonempty`. -/
theorem gbCr2FsfStepPrune_paths_card_lt {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) :
    (gbCr2FsfStepPrune g hTp Nc L q hq γc).2.paths.card < g.paths.card :=
  gbCr2FsfStepAux_paths_card_lt true g hTp Nc L q hq γc hP

private lemma gbCr2FsfStepAux_eq_some_of_valid {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hv : gbcValidPath g Nc L p₀ ε₀)
    {Hhat : Matrix (Fin S) (Fin M) ℂ}
    (hH : gbcAvgChannel g hTp Nc L p₀ ε₀ γc = Hhat)
    {nextChan : ∀ t : Fin Tp, Fin (g.Nt t) → Matrix (Fin S) (Fin M) ℂ}
    (hChan : (gbcSicUpdate g hTp Nc L p₀ ε₀ γc Hhat).nodeChannel = nextChan)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths :
      (prune = false → ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) ∧
      (prune = true → ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀ ∧
        ∀ t ∈ gbcNonCollidedSlots g hTp Nc L p₀ ε₀ γc, p t ≠ p₀ t)) :
    gbCr2FsfStepAux prune g hTp Nc L q hq γc =
      (some ⟨p₀, Hhat, ε₀⟩, ⟨g.Nt, g.nodeCodeword, nextChan, nextPaths⟩) := by
  dsimp only [gbCr2FsfStepAux]
  rw [dite_eq_left hP, hm]
  dsimp only
  rw [ite_eq_left hv, hH, hChan]
  cases prune
  · have hpaths : g.paths.erase p₀ = nextPaths := by
      ext p; rw [Finset.mem_erase, hPaths.1 rfl p, and_comm]
    rw [ite_eq_right Bool.false_ne_true, hpaths]
  · have hpaths : (g.paths.filter fun p ↦ p ≠ p₀ ∧
        ∀ t ∈ gbcNonCollidedSlots g hTp Nc L p₀ ε₀ γc, p t ≠ p₀ t) = nextPaths := by
      ext p; rw [Finset.mem_filter, hPaths.2 rfl p]
    rw [ite_eq_left rfl, hpaths]

private lemma gbCr2FsfStepAux_eq_none_of_invalid {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hinv : ¬ gbcValidPath g Nc L p₀ ε₀)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) :
    gbCr2FsfStepAux prune g hTp Nc L q hq γc =
      (none, ⟨g.Nt, g.nodeCodeword, g.nodeChannel, nextPaths⟩) := by
  dsimp only [gbCr2FsfStepAux]
  rw [dite_eq_left hP, hm]
  dsimp only
  rw [ite_eq_right hinv]
  have hpaths : g.paths.erase p₀ = nextPaths := by
    ext p; rw [Finset.mem_erase, hPaths p, and_comm]
  rw [hpaths]

/-- Explicit characterization of a valid `gbCr2FsfStep` iteration. -/
theorem gbCr2FsfStep_eq_some_of_valid {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hv : gbcValidPath g Nc L p₀ ε₀)
    {Hhat : Matrix (Fin S) (Fin M) ℂ}
    (hH : gbcAvgChannel g hTp Nc L p₀ ε₀ γc = Hhat)
    {nextChan : ∀ t : Fin Tp, Fin (g.Nt t) → Matrix (Fin S) (Fin M) ℂ}
    (hChan : (gbcSicUpdate g hTp Nc L p₀ ε₀ γc Hhat).nodeChannel = nextChan)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) :
    gbCr2FsfStep g hTp Nc L q hq γc =
      (some ⟨p₀, Hhat, ε₀⟩, ⟨g.Nt, g.nodeCodeword, nextChan, nextPaths⟩) :=
  gbCr2FsfStepAux_eq_some_of_valid false g hTp Nc L q hq γc hP hm hv hH hChan
    ⟨fun _ ↦ hPaths, fun h ↦ by contradiction⟩

/-- Explicit characterization of a valid `gbCr2FsfStepPrune` iteration. -/
theorem gbCr2FsfStepPrune_eq_some_of_valid {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hv : gbcValidPath g Nc L p₀ ε₀)
    {Hhat : Matrix (Fin S) (Fin M) ℂ}
    (hH : gbcAvgChannel g hTp Nc L p₀ ε₀ γc = Hhat)
    {nextChan : ∀ t : Fin Tp, Fin (g.Nt t) → Matrix (Fin S) (Fin M) ℂ}
    (hChan : (gbcSicUpdate g hTp Nc L p₀ ε₀ γc Hhat).nodeChannel = nextChan)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀ ∧
      ∀ t ∈ gbcNonCollidedSlots g hTp Nc L p₀ ε₀ γc, p t ≠ p₀ t) :
    gbCr2FsfStepPrune g hTp Nc L q hq γc =
      (some ⟨p₀, Hhat, ε₀⟩, ⟨g.Nt, g.nodeCodeword, nextChan, nextPaths⟩) :=
  gbCr2FsfStepAux_eq_some_of_valid true g hTp Nc L q hq γc hP hm hv hH hChan
    ⟨fun h ↦ by contradiction, fun _ ↦ hPaths⟩

/-- Explicit characterization of an invalid `gbCr2FsfStep` iteration. -/
theorem gbCr2FsfStep_eq_none_of_invalid {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hinv : ¬ gbcValidPath g Nc L p₀ ε₀)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) :
    gbCr2FsfStep g hTp Nc L q hq γc =
      (none, ⟨g.Nt, g.nodeCodeword, g.nodeChannel, nextPaths⟩) :=
  gbCr2FsfStepAux_eq_none_of_invalid false g hTp Nc L q hq γc hP hm hinv hPaths

/-- Explicit characterization of an invalid `gbCr2FsfStepPrune` iteration. -/
theorem gbCr2FsfStepPrune_eq_none_of_invalid {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) {p₀ : ∀ t : Fin Tp, Fin (g.Nt t)} {ε₀ : ℝ}
    (hm : gbcFindMinWeightPath g Nc L g.paths hP q hq = (p₀, ε₀))
    (hinv : ¬ gbcValidPath g Nc L p₀ ε₀)
    {nextPaths : Finset (∀ t : Fin Tp, Fin (g.Nt t))}
    (hPaths : ∀ p, p ∈ nextPaths ↔ p ∈ g.paths ∧ p ≠ p₀) :
    gbCr2FsfStepPrune g hTp Nc L q hq γc =
      (none, ⟨g.Nt, g.nodeCodeword, g.nodeChannel, nextPaths⟩) :=
  gbCr2FsfStepAux_eq_none_of_invalid true g hTp Nc L q hq γc hP hm hinv hPaths

private noncomputable def gbCr2FsfRunAux {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    List (GbCr2RecoveredPath S M Tp g.Nt) :=
  if _hP : g.paths.Nonempty then
    match (gbCr2FsfStepAux prune g hTp Nc L q hq γc).1 with
    | some r => r :: (gbCr2FsfStepAux_nt prune g hTp Nc L q hq γc ▸
        gbCr2FsfRunAux prune (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 hTp Nc L q hq γc)
    | none => gbCr2FsfStepAux_nt prune g hTp Nc L q hq γc ▸
        gbCr2FsfRunAux prune (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 hTp Nc L q hq γc
  else []
termination_by g.paths.card
decreasing_by
  all_goals exact gbCr2FsfStepAux_paths_card_lt prune g hTp Nc L q hq γc (by assumption)

private lemma gbCr2FsfRunAux_unfold {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    gbCr2FsfRunAux prune g hTp Nc L q hq γc =
      if _hP : g.paths.Nonempty then
        match (gbCr2FsfStepAux prune g hTp Nc L q hq γc).1 with
        | some r => r :: (gbCr2FsfStepAux_nt prune g hTp Nc L q hq γc ▸
            gbCr2FsfRunAux prune
              (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 hTp Nc L q hq γc)
        | none => gbCr2FsfStepAux_nt prune g hTp Nc L q hq γc ▸
            gbCr2FsfRunAux prune
              (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 hTp Nc L q hq γc
      else [] := by
  conv_lhs => unfold gbCr2FsfRunAux

/-- Well-founded repeat-until execution of the GB-CR² FSF loop (`alg-2`, `main.tex:390–402`),
returning the ordered list of recovered valid `(path, channel, cfo)` tuples. -/
noncomputable def gbCr2FsfRun {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    List (GbCr2RecoveredPath S M Tp g.Nt) :=
  gbCr2FsfRunAux false g hTp Nc L q hq γc

/-- Well-founded execution of the pruning GB-CR² FSF variant (`main.tex:369`). -/
noncomputable def gbCr2FsfRunPrune {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    List (GbCr2RecoveredPath S M Tp g.Nt) :=
  gbCr2FsfRunAux true g hTp Nc L q hq γc

private lemma gbCr2FsfRunAux_of_not_nonempty {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : ¬ g.paths.Nonempty) :
    gbCr2FsfRunAux prune g hTp Nc L q hq γc = [] := by
  rw [gbCr2FsfRunAux_unfold, dite_eq_right hP]

private lemma gbCr2FsfRunAux_eq_cons_of_step {S M Tp N : ℕ} (prune : Bool)
    (g g' : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    (r : GbCr2RecoveredPath S M Tp g.Nt) (hNt : g'.Nt = g.Nt)
    (hstep : gbCr2FsfStepAux prune g hTp Nc L q hq γc = (some r, g')) :
    gbCr2FsfRunAux prune g hTp Nc L q hq γc =
      r :: (hNt ▸ gbCr2FsfRunAux prune g' hTp Nc L q hq γc) := by
  rw [gbCr2FsfRunAux_unfold, dite_eq_left hP]
  have h1 : (gbCr2FsfStepAux prune g hTp Nc L q hq γc).1 = some r := congrArg Prod.fst hstep
  have h2 : (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 = g' := congrArg Prod.snd hstep
  simp only [h1]
  congr 1
  subst h2
  rfl

private lemma gbCr2FsfRunAux_eq_of_step_none {S M Tp N : ℕ} (prune : Bool)
    (g g' : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) (hP : g.paths.Nonempty)
    (hNt : g'.Nt = g.Nt)
    (hstep : gbCr2FsfStepAux prune g hTp Nc L q hq γc = (none, g')) :
    gbCr2FsfRunAux prune g hTp Nc L q hq γc =
      hNt ▸ gbCr2FsfRunAux prune g' hTp Nc L q hq γc := by
  rw [gbCr2FsfRunAux_unfold, dite_eq_left hP]
  have h1 : (gbCr2FsfStepAux prune g hTp Nc L q hq γc).1 = none := congrArg Prod.fst hstep
  have h2 : (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 = g' := congrArg Prod.snd hstep
  simp only [h1]
  subst h2
  rfl

/-- Base case for `gbCr2FsfRun` when `g.paths` is empty. -/
theorem gbCr2FsfRun_of_not_nonempty {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : ¬ g.paths.Nonempty) :
    gbCr2FsfRun g hTp Nc L q hq γc = [] :=
  gbCr2FsfRunAux_of_not_nonempty false g hTp Nc L q hq γc hP

/-- Base case for `gbCr2FsfRunPrune` when `g.paths` is empty. -/
theorem gbCr2FsfRunPrune_of_not_nonempty {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : ¬ g.paths.Nonempty) :
    gbCr2FsfRunPrune g hTp Nc L q hq γc = [] :=
  gbCr2FsfRunAux_of_not_nonempty true g hTp Nc L q hq γc hP

/-- Unfolding `gbCr2FsfRun` on a valid step `gbCr2FsfStep ... = (some r, g')`. -/
theorem gbCr2FsfRun_eq_cons_of_step {S M Tp N : ℕ} (g g' : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) (r : GbCr2RecoveredPath S M Tp g.Nt) (hNt : g'.Nt = g.Nt)
    (hstep : gbCr2FsfStep g hTp Nc L q hq γc = (some r, g')) :
    gbCr2FsfRun g hTp Nc L q hq γc = r :: (hNt ▸ gbCr2FsfRun g' hTp Nc L q hq γc) :=
  gbCr2FsfRunAux_eq_cons_of_step false g g' hTp Nc L q hq γc hP r hNt hstep

/-- Unfolding `gbCr2FsfRunPrune` on a valid step `gbCr2FsfStepPrune ... = (some r, g')`. -/
theorem gbCr2FsfRunPrune_eq_cons_of_step {S M Tp N : ℕ} (g g' : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) (r : GbCr2RecoveredPath S M Tp g.Nt) (hNt : g'.Nt = g.Nt)
    (hstep : gbCr2FsfStepPrune g hTp Nc L q hq γc = (some r, g')) :
    gbCr2FsfRunPrune g hTp Nc L q hq γc =
      r :: (hNt ▸ gbCr2FsfRunPrune g' hTp Nc L q hq γc) :=
  gbCr2FsfRunAux_eq_cons_of_step true g g' hTp Nc L q hq γc hP r hNt hstep

/-- Unfolding `gbCr2FsfRun` on an invalid step `gbCr2FsfStep ... = (none, g')`. -/
theorem gbCr2FsfRun_eq_of_step_none {S M Tp N : ℕ} (g g' : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) (hNt : g'.Nt = g.Nt)
    (hstep : gbCr2FsfStep g hTp Nc L q hq γc = (none, g')) :
    gbCr2FsfRun g hTp Nc L q hq γc = hNt ▸ gbCr2FsfRun g' hTp Nc L q hq γc :=
  gbCr2FsfRunAux_eq_of_step_none false g g' hTp Nc L q hq γc hP hNt hstep

/-- Unfolding `gbCr2FsfRunPrune` on an invalid step `gbCr2FsfStepPrune ... = (none, g')`. -/
theorem gbCr2FsfRunPrune_eq_of_step_none {S M Tp N : ℕ} (g g' : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ)
    (hP : g.paths.Nonempty) (hNt : g'.Nt = g.Nt)
    (hstep : gbCr2FsfStepPrune g hTp Nc L q hq γc = (none, g')) :
    gbCr2FsfRunPrune g hTp Nc L q hq γc = hNt ▸ gbCr2FsfRunPrune g' hTp Nc L q hq γc :=
  gbCr2FsfRunAux_eq_of_step_none true g g' hTp Nc L q hq γc hP hNt hstep

private lemma list_length_eqRec {α : Type*} {a b : α} (h : a = b) (f : α → Type*)
    (l : List (f a)) : (h ▸ l).length = l.length := by
  subst h; rfl

private lemma gbCr2FsfRunAux_length_le {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    (gbCr2FsfRunAux prune g hTp Nc L q hq γc).length ≤ g.paths.card := by
  rw [gbCr2FsfRunAux_unfold]
  split_ifs with hP
  · have hlt := gbCr2FsfStepAux_paths_card_lt prune g hTp Nc L q hq γc hP
    have ih := gbCr2FsfRunAux_length_le prune
      (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 hTp Nc L q hq γc
    cases hopt : (gbCr2FsfStepAux prune g hTp Nc L q hq γc).1 with
    | none =>
      dsimp only
      rw [list_length_eqRec (gbCr2FsfStepAux_nt prune g hTp Nc L q hq γc)]
      exact Nat.le_trans ih hlt.le
    | some r =>
      dsimp only
      rw [List.length_cons, list_length_eqRec (gbCr2FsfStepAux_nt prune g hTp Nc L q hq γc)]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)
  · simp
termination_by g.paths.card
decreasing_by exact gbCr2FsfStepAux_paths_card_lt prune g hTp Nc L q hq γc hP

/-- The recovered user count `\hat{K}_a` is bounded above by `g.paths.card`. -/
theorem gbCr2FsfRun_length_le {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    (gbCr2FsfRun g hTp Nc L q hq γc).length ≤ g.paths.card :=
  gbCr2FsfRunAux_length_le false g hTp Nc L q hq γc

/-- The recovered user count `\hat{K}_a` in the pruning variant is bounded by `g.paths.card`. -/
theorem gbCr2FsfRunPrune_length_le {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    (gbCr2FsfRunPrune g hTp Nc L q hq γc).length ≤ g.paths.card :=
  gbCr2FsfRunAux_length_le true g hTp Nc L q hq γc

private lemma mem_list_eqRec {S M Tp : ℕ} {Nt₁ Nt₂ : Fin Tp → ℕ} (h : Nt₁ = Nt₂)
    (r : GbCr2RecoveredPath S M Tp Nt₂) (l : List (GbCr2RecoveredPath S M Tp Nt₁)) :
    r ∈ (h ▸ l) → ∃ r' ∈ l, r.channel = r'.channel ∧ r.cfo = r'.cfo ∧
      ∀ t, r.path t = Fin.cast (congrFun h t) (r'.path t) := by
  subst h
  intro hr
  exact ⟨r, hr, rfl, rfl, fun _ ↦ rfl⟩

private lemma gbCr2FsfRunAux_valid {S M Tp N : ℕ} (prune : Bool)
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    ∀ r ∈ gbCr2FsfRunAux prune g hTp Nc L q hq γc,
      ∃ (gStep : CollisionGraph S M Tp N) (hNt : gStep.Nt = g.Nt),
        let p' : ∀ t : Fin Tp, Fin (gStep.Nt t) :=
          fun t ↦ Fin.cast (congrFun hNt.symm t) (r.path t)
        p' ∈ gStep.paths ∧ r.cfo ∈ q ∧ gbcValidPath gStep Nc L p' r.cfo ∧
          r.channel = gbcAvgChannel gStep hTp Nc L p' r.cfo γc := by
  intro r hr
  rw [gbCr2FsfRunAux_unfold] at hr
  split_ifs at hr with hP
  · have ih := gbCr2FsfRunAux_valid prune
      (gbCr2FsfStepAux prune g hTp Nc L q hq γc).2 hTp Nc L q hq γc
    have hstep := gbCr2FsfStepAux_nt prune g hTp Nc L q hq γc
    cases hopt : (gbCr2FsfStepAux prune g hTp Nc L q hq γc).1 with
    | none =>
      simp only [hopt] at hr
      obtain ⟨r', hr'm, hc, he, hp⟩ := mem_list_eqRec hstep r _ hr
      obtain ⟨gStep, hNt, hmem, hq', hv, ha⟩ := ih r' hr'm
      have hp' : (fun t ↦ Fin.cast (congrFun (hNt.trans hstep).symm t) (r.path t)) =
          (fun t ↦ Fin.cast (congrFun hNt.symm t) (r'.path t)) := by
        funext t; ext; simp [hp t]
      refine ⟨gStep, hNt.trans hstep, ?_, he ▸ hq', ?_, ?_⟩
      · rwa [hp']
      · rwa [hp', he]
      · rwa [hp', he, hc]
    | some r0 =>
      simp only [hopt, List.mem_cons] at hr
      rcases hr with rfl | hmem
      · refine ⟨g, rfl, ?_⟩
        dsimp only [gbCr2FsfStepAux] at hopt
        rw [dite_eq_left hP] at hopt
        by_cases hv : gbcValidPath g Nc L
            (gbcFindMinWeightPath g Nc L g.paths hP q hq).1
            (gbcFindMinWeightPath g Nc L g.paths hP q hq).2
        · rw [ite_eq_left hv] at hopt
          cases hopt
          have hspec := gbcFindMinWeightPath_spec g Nc L g.paths hP q hq
          exact ⟨hspec.1, hspec.2.1, hv, rfl⟩
        · rw [ite_eq_right hv] at hopt
          cases hopt
      · obtain ⟨r', hr'm, hc, he, hp⟩ := mem_list_eqRec hstep r _ hmem
        obtain ⟨gStep, hNt, hmem', hq', hv, ha⟩ := ih r' hr'm
        have hp' : (fun t ↦ Fin.cast (congrFun (hNt.trans hstep).symm t) (r.path t)) =
            (fun t ↦ Fin.cast (congrFun hNt.symm t) (r'.path t)) := by
          funext t; ext; simp [hp t]
        refine ⟨gStep, hNt.trans hstep, ?_, he ▸ hq', ?_, ?_⟩
        · rwa [hp']
        · rwa [hp', he]
        · rwa [hp', he, hc]
  · simp at hr
termination_by g.paths.card
decreasing_by exact gbCr2FsfStepAux_paths_card_lt prune g hTp Nc L q hq γc hP

/-- Every path emitted by `gbCr2FsfRun` satisfied `gbcValidPath` and `gbcAvgChannel` at the
iteration graph where it was extracted. -/
theorem gbCr2FsfRun_all_valid {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    ∀ r ∈ gbCr2FsfRun g hTp Nc L q hq γc,
      ∃ (gStep : CollisionGraph S M Tp N) (hNt : gStep.Nt = g.Nt),
        let p' : ∀ t : Fin Tp, Fin (gStep.Nt t) :=
          fun t ↦ Fin.cast (congrFun hNt.symm t) (r.path t)
        p' ∈ gStep.paths ∧ r.cfo ∈ q ∧ gbcValidPath gStep Nc L p' r.cfo ∧
          r.channel = gbcAvgChannel gStep hTp Nc L p' r.cfo γc :=
  gbCr2FsfRunAux_valid false g hTp Nc L q hq γc

/-- Every path emitted by `gbCr2FsfRunPrune` satisfied `gbcValidPath` and `gbcAvgChannel` at the
iteration graph where it was extracted. -/
theorem gbCr2FsfRunPrune_all_valid {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (q : Finset ℝ) (hq : q.Nonempty) (γc : ℝ) :
    ∀ r ∈ gbCr2FsfRunPrune g hTp Nc L q hq γc,
      ∃ (gStep : CollisionGraph S M Tp N) (hNt : gStep.Nt = g.Nt),
        let p' : ∀ t : Fin Tp, Fin (gStep.Nt t) :=
          fun t ↦ Fin.cast (congrFun hNt.symm t) (r.path t)
        p' ∈ gStep.paths ∧ r.cfo ∈ q ∧ gbcValidPath gStep Nc L p' r.cfo ∧
          r.channel = gbcAvgChannel gStep hTp Nc L p' r.cfo γc :=
  gbCr2FsfRunAux_valid true g hTp Nc L q hq γc

/-- Exact recovery for a collision-free path: when every stage of `p` carries `q^{t+1}(ε) • H`
with `H ≠ 0` and `0 ≤ γc`, `p` has zero path weight, satisfies `gbcValidPath`, marks all slots
non-collided, and `gbcAvgChannel` recovers `H` identically. -/
theorem gbcExactRecovery_of_collisionFree {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ)
    (γc : ℝ) (hγc : 0 ≤ γc) (H : Matrix (Fin S) (Fin M) ℂ) (hH : H ≠ 0)
    (hchan : ∀ t : Fin Tp, g.nodeChannel t (p t) = cfoGridPhase Nc L ((t : ℕ) + 1) ε • H) :
    (∀ t : Fin Tp, gbcCompensatedChannel g Nc L p ε t = H) ∧
      gbcPathWeight g Nc L p ε = 0 ∧
      gbcValidPath g Nc L p ε ∧
      gbcNonCollidedSlots g hTp Nc L p ε γc = Finset.univ ∧
      gbcAvgChannel g hTp Nc L p ε γc = H := by
  have hcomp : ∀ t : Fin Tp, gbcCompensatedChannel g Nc L p ε t = H := fun t ↦ by
    rw [gbcCompensatedChannel_def, hchan t, smul_smul,
      inv_mul_cancel₀ (cfoGridPhase_ne_zero Nc L ((t : ℕ) + 1) ε), one_smul]
  have hnorm_pos : 0 < ‖H‖ ^ 2 := by
    rw [sq_pos_iff]
    exact fun h0 ↦ hH ((frobenius_norm_sq_eq_zero_iff H).mp (by simp [h0]))
  have hw0 : gbcPathWeight g Nc L p ε = 0 :=
    (gbcPathWeight_eq_zero_iff g Nc L p ε).mpr fun i j ↦ by rw [hcomp i, hcomp j]
  have hvalid : gbcValidPath g Nc L p ε := by
    rw [gbcValidPath_def]
    intro i j _
    simpa [hcomp i, hcomp j] using hnorm_pos
  have hVp : gbcNonCollidedSlots g hTp Nc L p ε γc = Finset.univ := by
    ext i
    simp [mem_gbcNonCollidedSlots_iff, hcomp, hγc]
  have havg : gbcAvgChannel g hTp Nc L p ε γc = H :=
    gbcAvgChannel_eq_of_const g hTp Nc L p ε hγc H fun i _ ↦ hcomp i
  exact ⟨hcomp, hw0, hvalid, hVp, havg⟩

/-- Exact partial-collision resolution and SIC cancellation: when non-collided slots `Snc` carry
compensated channel `H` and collided slots `t ∉ Snc` carry `H + I_t` with `‖H‖² < ‖H + I_t‖²` and
`γc < ‖I_t‖²`, `gbcNonCollidedSlots` identifies `Snc`, `gbcAvgChannel` recovers `H`, and
`gbcSicUpdate` strips `q^{t+1}(ε) • H` from collided nodes so `p t` retains pure residual
`q^{t+1}(ε) • I_t` (shared by all other paths passing through `p t`). -/
theorem gbcSicRecovery_of_partiallyCollided {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (hTp : 0 < Tp) (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ) (hγc : 0 ≤ γc)
    (Snc : Finset (Fin Tp)) (hSnc : Snc.Nonempty)
    (H : Matrix (Fin S) (Fin M) ℂ) (I : Fin Tp → Matrix (Fin S) (Fin M) ℂ)
    (hnc : ∀ t ∈ Snc, gbcCompensatedChannel g Nc L p ε t = H)
    (hcol : ∀ t ∉ Snc, gbcCompensatedChannel g Nc L p ε t = H + I t)
    (he_lt : ∀ t ∉ Snc, ‖H‖ ^ 2 < ‖H + I t‖ ^ 2)
    (hI_gt : ∀ t ∉ Snc, γc < ‖I t‖ ^ 2) :
    gbcNonCollidedSlots g hTp Nc L p ε γc = Snc ∧
      gbcAvgChannel g hTp Nc L p ε γc = H ∧
      (∀ t ∉ Snc, (gbcSicUpdate g hTp Nc L p ε γc H).nodeChannel t (p t) =
        cfoGridPhase Nc L ((t : ℕ) + 1) ε • I t) ∧
      (∀ t ∈ Snc, (gbcSicUpdate g hTp Nc L p ε γc H).nodeChannel t (p t) =
        g.nodeChannel t (p t)) ∧
      (∀ t v, v ≠ p t →
        (gbcSicUpdate g hTp Nc L p ε γc H).nodeChannel t v = g.nodeChannel t v) := by
  have hj₀_mem : gbcMinEnergySlot g hTp Nc L p ε ∈ Snc := by
    by_contra hmem
    obtain ⟨t0, ht0⟩ := hSnc
    have hmin := gbcMinEnergySlot_le g hTp Nc L p ε t0
    rw [hcol _ hmem, hnc _ ht0] at hmin
    exact (he_lt _ hmem).not_ge hmin
  have hj₀ : gbcCompensatedChannel g Nc L p ε (gbcMinEnergySlot g hTp Nc L p ε) = H :=
    hnc _ hj₀_mem
  have hVp : gbcNonCollidedSlots g hTp Nc L p ε γc = Snc := by
    ext t
    rw [mem_gbcNonCollidedSlots_iff, hj₀]
    by_cases ht : t ∈ Snc
    · simp [ht, hnc t ht, hγc]
    · simp only [ht, iff_false, not_le]
      rw [hcol t ht, add_sub_cancel_left]
      exact hI_gt t ht
  have havg : gbcAvgChannel g hTp Nc L p ε γc = H :=
    gbcAvgChannel_eq_of_const g hTp Nc L p ε hγc H fun t ht ↦ hnc t (hVp ▸ ht)
  refine ⟨hVp, havg, ?_, ?_, ?_⟩
  · intro t ht
    rw [gbcSicUpdate_nodeChannel_apply, ite_eq_left ⟨by rwa [hVp], rfl⟩]
    have hcomp := hcol t ht
    rw [gbcCompensatedChannel_def] at hcomp
    have hq := cfoGridPhase_ne_zero Nc L ((t : ℕ) + 1) ε
    have hmul := congrArg (cfoGridPhase Nc L ((t : ℕ) + 1) ε • ·) hcomp
    rw [smul_smul, mul_inv_cancel₀ hq, one_smul, smul_add] at hmul
    rw [hmul, add_sub_cancel_left]
  · intro t ht
    rw [gbcSicUpdate_nodeChannel_apply, ite_eq_right fun h ↦ h.1 (hVp ▸ ht)]
  · intro t v hne
    rw [gbcSicUpdate_nodeChannel_apply, ite_eq_right fun h ↦ hne h.2]

/-! ### Section 6: Decoupled Search Linearity and Relative-Energy Threshold (`Remark 2`) -/

/-- `Remark 2` (`main.tex:372-374`), part 1: the decoupled multi-slot path/CFO search domain
`P ×ˢ q` of `gbcFindMinWeightPath` (`equ-33`) scales linearly in the CFO quantization grid size
`q.card`, keeping the codebook dimension `N` of `g : CollisionGraph S M Tp N` unexpanded. -/
theorem remark2_cfoSearch_card_linear {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (P : Finset (∀ t : Fin Tp, Fin (g.Nt t))) (q : Finset ℝ) :
    (P ×ˢ q).card = P.card * q.card :=
  Finset.card_product P q

/-- `Remark 2` (`main.tex:372-374`), part 2a: for fixed `M, N, D > 0`, the FSF GB-CR² complexity
`fsfGbCr2Mults M N Q = M * N * Q` grows linearly in the quantization level `Q` and is strictly
`o(Q²)` relative to the quadratic codebook-enlargement scaling `sgampComplexityRef M N D Q`. -/
theorem remark2_fsfGbCr2_isLittleO_quadratic_Q {M N D : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hD : 0 < D) :
    (fun Q : ℕ ↦ (fsfGbCr2Mults M N Q : ℝ)) =o[Filter.atTop]
      fun Q : ℕ ↦ (sgampComplexityRef M N D Q : ℝ) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt c⁻¹
  filter_upwards [Filter.eventually_ge_atTop (max K 1)] with Q hQ
  have hQ_ge : (max K 1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hcQ : 1 ≤ c * (Q : ℝ) := by
    have hKc : c⁻¹ < (max K 1 : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
    have h1 : 1 < c * (max K 1 : ℝ) :=
      mul_comm (max K 1 : ℝ) c ▸ (inv_lt_iff_one_lt_mul₀ hc).mp hKc
    nlinarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hQ0 : (0 : ℝ) ≤ Q := by positivity
  rw [fsfGbCr2Mults_def, sgampComplexityRef_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  have hMD : (1 : ℝ) ≤ (M : ℝ) * (D : ℝ) ^ 2 := by nlinarith
  have hbase : 0 ≤ (M : ℝ) * N * Q := by positivity
  have hstep1 : (M : ℝ) * N * Q ≤ (c * (Q : ℝ)) * ((M : ℝ) * N * Q) := by nlinarith
  have hstep2 : (c * (Q : ℝ)) * ((M : ℝ) * N * Q) ≤
      (c * (Q : ℝ)) * ((M : ℝ) * N * Q) * ((M : ℝ) * (D : ℝ) ^ 2) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ c * (Q : ℝ)) hbase]
  linarith

/-- `Remark 2` (`main.tex:372-374`), part 2b: for fixed `M, N, D > 0`, the flat-fading GB-CR²
complexity `flatGbCr2Mults M N D Q = M * N * D * Q` also grows linearly in `Q` and is strictly
`o(Q²)` relative to `sgampComplexityRef M N D Q`. -/
theorem remark2_flatGbCr2_isLittleO_quadratic_Q {M N D : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hD : 0 < D) :
    (fun Q : ℕ ↦ (flatGbCr2Mults M N D Q : ℝ)) =o[Filter.atTop]
      fun Q : ℕ ↦ (sgampComplexityRef M N D Q : ℝ) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt c⁻¹
  filter_upwards [Filter.eventually_ge_atTop (max K 1)] with Q hQ
  have hQ_ge : (max K 1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hcQ : 1 ≤ c * (Q : ℝ) := by
    have hKc : c⁻¹ < (max K 1 : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
    have h1 : 1 < c * (max K 1 : ℝ) :=
      mul_comm (max K 1 : ℝ) c ▸ (inv_lt_iff_one_lt_mul₀ hc).mp hKc
    nlinarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hMD : (1 : ℝ) ≤ (M : ℝ) * (D : ℝ) := by nlinarith
  rw [flatGbCr2Mults_def, sgampComplexityRef_def, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  have hbase : 0 ≤ (M : ℝ) * N * D * Q := by positivity
  have hstep1 : (M : ℝ) * N * D * Q ≤ (c * (Q : ℝ)) * ((M : ℝ) * N * D * Q) := by nlinarith
  have hstep2 : (c * (Q : ℝ)) * ((M : ℝ) * N * D * Q) ≤
      (c * (Q : ℝ)) * ((M : ℝ) * N * D * Q) * ((M : ℝ) * (D : ℝ)) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ c * (Q : ℝ)) hbase]
  linarith

/-- `Remark 2` (`main.tex:372-374`), part 3a: global unit-modulus phase scaling `u • X`
(`‖u‖ = 1`) preserves `gbcCompensatedChannel` norms, path validity (`equ-34`), and the relative
non-collided slot set `gbcNonCollidedSlots` (`equ-37`). -/
theorem remark2_gbcNonCollidedSlots_phase_invariant {S M Tp N : ℕ}
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    let g' : CollisionGraph S M Tp N :=
      { g with nodeChannel := fun t v ↦ u • g.nodeChannel t v }
    (gbcValidPath g' Nc L p ε ↔ gbcValidPath g Nc L p ε) ∧
      gbcNonCollidedSlots g' hTp Nc L p ε γc = gbcNonCollidedSlots g hTp Nc L p ε γc := by
  intro g'
  have hcomp : ∀ t : Fin Tp,
      gbcCompensatedChannel g' Nc L p ε t = u • gbcCompensatedChannel g Nc L p ε t := fun t ↦ by
    rw [gbcCompensatedChannel_def, gbcCompensatedChannel_def]
    exact smul_comm _ _ _
  have hnorm : ∀ t : Fin Tp,
      ‖gbcCompensatedChannel g' Nc L p ε t‖ = ‖gbcCompensatedChannel g Nc L p ε t‖ := fun t ↦ by
    rw [hcomp t, norm_smul, hu, one_mul]
  have hdiff : ∀ i j : Fin Tp,
      ‖gbcCompensatedChannel g' Nc L p ε i - gbcCompensatedChannel g' Nc L p ε j‖ =
        ‖gbcCompensatedChannel g Nc L p ε i - gbcCompensatedChannel g Nc L p ε j‖ := fun i j ↦ by
    rw [hcomp i, hcomp j, ← smul_sub, norm_smul, hu, one_mul]
  constructor
  · simp only [gbcValidPath_def, hnorm, hdiff]
  · have hmin : gbcMinEnergySlot g' hTp Nc L p ε = gbcMinEnergySlot g hTp Nc L p ε := by
      unfold gbcMinEnergySlot
      congr 1
      ext k
      simp only [hnorm]
    ext i
    simp only [mem_gbcNonCollidedSlots_iff, hmin, hdiff]

/-- `Remark 2` (`main.tex:372-374`), part 3b: baseline large-scale channel rescaling invariance of
the relative-energy collision criterion (`equ-37`). Rescaling the user's baseline channel `H` by
any positive gain `c > 0` leaves `gbcNonCollidedSlots` unchanged and recovers `c • H` whenever
collided slots satisfy `‖c • H‖² < ‖c • H + I t‖²` and `γc < ‖I t‖²` (the threshold condition
`γc < ‖I t‖²` depends solely on relative interference energy, independent of `c`). -/
theorem remark2_relativeThreshold_scale_invariant {S M Tp N : ℕ}
    (g : CollisionGraph S M Tp N) (hTp : 0 < Tp) (Nc L : ℕ)
    (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε γc c : ℝ) (hγc : 0 ≤ γc)
    (Snc : Finset (Fin Tp)) (hSnc : Snc.Nonempty)
    (H : Matrix (Fin S) (Fin M) ℂ) (I : Fin Tp → Matrix (Fin S) (Fin M) ℂ)
    (hnc : ∀ t ∈ Snc, gbcCompensatedChannel g Nc L p ε t = (c : ℂ) • H)
    (hcol : ∀ t ∉ Snc, gbcCompensatedChannel g Nc L p ε t = (c : ℂ) • H + I t)
    (he_lt : ∀ t ∉ Snc, ‖(c : ℂ) • H‖ ^ 2 < ‖(c : ℂ) • H + I t‖ ^ 2)
    (hI_gt : ∀ t ∉ Snc, γc < ‖I t‖ ^ 2) :
    gbcNonCollidedSlots g hTp Nc L p ε γc = Snc ∧
      gbcAvgChannel g hTp Nc L p ε γc = (c : ℂ) • H := by
  have hrec := gbcSicRecovery_of_partiallyCollided g hTp Nc L p ε γc hγc Snc hSnc
    ((c : ℂ) • H) I hnc hcol he_lt hI_gt
  exact ⟨hrec.1, hrec.2.1⟩

private lemma frobenius_norm_sq_single_complex {S M : ℕ} (s₀ : Fin S) (m₀ : Fin M) (z : ℂ) :
    ‖Matrix.single s₀ m₀ z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  rw [Finset.sum_eq_single s₀]
  · rw [Finset.sum_eq_single m₀]
    · simp [Matrix.single, Complex.normSq_eq_norm_sq]
    · intro m _ hm
      simp [Matrix.single, hm.symm]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp [Matrix.single, hs.symm]
  · intro h; exact absurd (Finset.mem_univ s₀) h

/-- `Remark 2` (`main.tex:372-374`), part 3c: separation between the relative-energy criterion
`equ-37` (`gbcNonCollidedSlots`) and any fixed absolute-energy threshold `τ_abs > 0` across
large-scale fading regimes.
1. *Strong-channel regime (`0 < τ_abs`, `0 ≤ γc`)*: there exists a partially collided path with
   non-collided slot `{0}` whose every slot has absolute energy `τ_abs < ‖X̄_t‖²` (so absolute
   thresholding `{t | ‖X̄_t‖² ≤ τ_abs}` returns `∅`), yet `gbcNonCollidedSlots` recovers `{0}` and
   `gbcAvgChannel` recovers `H` exactly.
2. *Weak-channel regime (`0 ≤ γc < τ_abs`)*: there exists a partially collided path with
   non-collided slot `{0}` whose every slot (including collided slots `t ≠ 0`) has absolute energy
   `‖X̄_t‖² < τ_abs` (so absolute thresholding returns `Finset.univ`), yet `gbcNonCollidedSlots`
   still recovers `{0}` and `gbcAvgChannel` recovers `H` exactly. -/
theorem remark2_relativeThreshold_vs_absolute {S M Tp : ℕ}
    (hS : 0 < S) (hM : 0 < M) (hTp : 2 ≤ Tp) (Nc L : ℕ) {γc τ_abs : ℝ}
    (hγc : 0 ≤ γc) (hτ : 0 < τ_abs) :
    (∃ (g : CollisionGraph S M Tp 1) (p : ∀ t : Fin Tp, Fin (g.Nt t))
        (H : Matrix (Fin S) (Fin M) ℂ),
        gbcNonCollidedSlots g (by omega) Nc L p 0 γc = {⟨0, by omega⟩} ∧
        gbcAvgChannel g (by omega) Nc L p 0 γc = H ∧
        ∀ t : Fin Tp, τ_abs < ‖gbcCompensatedChannel g Nc L p 0 t‖ ^ 2) ∧
    (γc < τ_abs →
      ∃ (g : CollisionGraph S M Tp 1) (p : ∀ t : Fin Tp, Fin (g.Nt t))
          (H : Matrix (Fin S) (Fin M) ℂ),
          gbcNonCollidedSlots g (by omega) Nc L p 0 γc = {⟨0, by omega⟩} ∧
          gbcAvgChannel g (by omega) Nc L p 0 γc = H ∧
          ∀ t : Fin Tp, ‖gbcCompensatedChannel g Nc L p 0 t‖ ^ 2 < τ_abs) := by
  have hTp0 : 0 < Tp := by omega
  let s₀ : Fin S := ⟨0, hS⟩
  let m₀ : Fin M := ⟨0, hM⟩
  let t₀ : Fin Tp := ⟨0, hTp0⟩
  have hbuild : ∀ (a b : ℝ), 0 ≤ a → 0 < b → γc < b ^ 2 →
      ∃ (g : CollisionGraph S M Tp 1) (p : ∀ t : Fin Tp, Fin (g.Nt t))
        (H : Matrix (Fin S) (Fin M) ℂ),
        gbcNonCollidedSlots g hTp0 Nc L p 0 γc = {t₀} ∧
        gbcAvgChannel g hTp0 Nc L p 0 γc = H ∧
        ‖gbcCompensatedChannel g Nc L p 0 t₀‖ ^ 2 = a ^ 2 ∧
        ∀ t : Fin Tp, t ≠ t₀ → ‖gbcCompensatedChannel g Nc L p 0 t‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b _ hb hb_gt
    let H : Matrix (Fin S) (Fin M) ℂ := Matrix.single s₀ m₀ (a : ℂ)
    let I : Matrix (Fin S) (Fin M) ℂ := Matrix.single s₀ m₀ ((b : ℂ) * Complex.I)
    let p : ∀ _ : Fin Tp, Fin 1 := fun _ ↦ 0
    let g : CollisionGraph S M Tp 1 :=
      { Nt := fun _ ↦ 1
        nodeCodeword := fun _ _ ↦ 0
        nodeChannel := fun t _ ↦ if t = t₀ then H else H + I
        paths := {p} }
    have hcomp : ∀ t : Fin Tp,
        gbcCompensatedChannel g Nc L p 0 t = if t = t₀ then H else H + I := fun t ↦ by
      simp [gbcCompensatedChannel_def, cfoGridPhase_def, g]
    have hH_norm : ‖H‖ ^ 2 = a ^ 2 := by
      simpa [H] using frobenius_norm_sq_single_complex s₀ m₀ (a : ℂ)
    have hI_norm : ‖I‖ ^ 2 = b ^ 2 := by
      simpa [I, Complex.norm_mul, Complex.norm_I] using
        frobenius_norm_sq_single_complex s₀ m₀ ((b : ℂ) * Complex.I)
    have hHI_eq : H + I = Matrix.single s₀ m₀ ((a : ℂ) + (b : ℂ) * Complex.I) := by
      ext s m; simp [H, I, Matrix.single]; split_ifs <;> simp
    have hHI_norm : ‖H + I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [hHI_eq, frobenius_norm_sq_single_complex]
      have hz : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      exact hz
    have hrec := gbcSicRecovery_of_partiallyCollided g hTp0 Nc L p 0 γc hγc {t₀}
      (Finset.singleton_nonempty t₀) H (fun _ ↦ I)
      (fun t ht ↦ by simp [Finset.mem_singleton.mp ht, hcomp])
      (fun t ht ↦ by simp [Finset.mem_singleton.not.mp ht, hcomp])
      (fun t _ ↦ by rw [hH_norm, hHI_norm]; nlinarith)
      (fun t _ ↦ by rw [hI_norm]; exact hb_gt)
    refine ⟨g, p, H, hrec.1, hrec.2.1, ?_, ?_⟩
    · simp [hcomp, hH_norm]
    · intro t ht; simp [hcomp, ht, hHI_norm]
  constructor
  · obtain ⟨g, p, H, hVp, havg, h0, hne⟩ := hbuild (Real.sqrt (τ_abs + 1)) (Real.sqrt (γc + 1))
      (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by linarith))
      (by rw [Real.sq_sqrt (by linarith)]; linarith)
    refine ⟨g, p, H, hVp, havg, fun t ↦ ?_⟩
    by_cases ht : t = t₀
    · rw [ht, h0, Real.sq_sqrt (by linarith)]; linarith
    · rw [hne t ht, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; linarith
  · intro hlt
    obtain ⟨g, p, H, hVp, havg, h0, hne⟩ := hbuild (Real.sqrt ((τ_abs - γc) / 4))
      (Real.sqrt ((τ_abs + γc) / 2)) (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by linarith))
      (by rw [Real.sq_sqrt (by linarith)]; linarith)
    refine ⟨g, p, H, hVp, havg, fun t ↦ ?_⟩
    by_cases ht : t = t₀
    · rw [ht, h0, Real.sq_sqrt (by linarith)]; linarith
    · rw [hne t ht, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; linarith

end Papers.arxiv_2405_11883
