module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Onorati, J. Kitzinger, J. Helsen, M.
   Ioannou, A. H. Werner, I. Roth, J. Eisert, "Noise-mitigated randomized measurements and
   self-calibrating shadow estimation", arXiv:2403.04751 (v1), https://arxiv.org/abs/2403.04751.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.CliffordTwirl

/-!
# Core Definitions, Frame Operators, and Uncalibrated Bias (`arXiv:2403.04751v1`)

Formalizes the preliminaries, gate-independent noisy implementation model, non-commutative
Fourier transform representation of frame operators, decay parameters (`λ_triv`, `λ_Z`, `λ_adj`,
`λ_ort`), ideal and physical Clifford frame operators, calibrated frame operators and their
inverses, and Lemma 1 (`lemma:diff_uncalibrated_inv`, error bias of the uncalibrated frame
operator) from E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou, A. H. Werner, I. Roth, and
J. Eisert, *Noise-mitigated randomized measurements and self-calibrating shadow estimation*,
`arXiv:2403.04751v1`.

## Main declarations
* `Papers.arxiv_2403_04751.hsInner`: Hilbert–Schmidt inner product `⟨⟨A|B⟩⟩ = Tr(Aᴴ B)`.
* `Papers.arxiv_2403_04751.noisyImpl`: gate-independent noisy implementation `φ(g) = Λ Ad(g)`.
* `Papers.arxiv_2403_04751.fourierTransformAd`: non-commutative Fourier transform
  `φ_FT[Ad](B) = 𝔼_G Ad†(g) B φ(g)`.
* `Papers.arxiv_2403_04751.idealFrameOp`, `Papers.arxiv_2403_04751.idealFrameOpInv`,
  `Papers.arxiv_2403_04751.physicalFrameOp`, `Papers.arxiv_2403_04751.calibratedFrameOp`,
  `Papers.arxiv_2403_04751.calibratedFrameOpInv`: shadow frame operators and inverses.
* `Papers.arxiv_2403_04751.lambdaTriv`, `Papers.arxiv_2403_04751.lambdaZ`,
  `Papers.arxiv_2403_04751.lambdaAdj`, `Papers.arxiv_2403_04751.lambdaOrt`: decay parameters.
* `Papers.arxiv_2403_04751.physicalFrameOp_clifford`: `ℳ♮ = Π_triv + (λ_Z(Λ) / (d + 1)) Π_adj`.
* `Papers.arxiv_2403_04751.lemma_diff_uncalibrated_inv`: Lemma 1 (`lemma:diff_uncalibrated_inv`),
  `ℳ_ideal⁻¹ ℳ♮ - 1 = (λ_Z(Λ) - 1) Π_adj`.
-/

public section
noncomputable section

open scoped Matrix
open Matrix

namespace Papers.arxiv_2403_04751

/-! ### 1. Superoperators, Hilbert–Schmidt inner product, and noisy gate implementations -/

/-- Superoperators on `ι`-qubit complex matrices `M_{2^|ι|}(ℂ)`. -/
abbrev SuperOp (ι : Type*) :=
  Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ →ₗ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ

/-- Hilbert–Schmidt inner product `⟨⟨A|B⟩⟩ = Tr(Aᴴ B)` corresponding to vectorized bra-kets
in `RobustShadowPRLFinal.tex`, Section Preliminaries (`app:notation`). -/
def hsInner {d : Type*} [Fintype d] (A B : Matrix d d ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Definitional expansion of `hsInner`. -/
theorem hsInner_def {d : Type*} [Fintype d] (A B : Matrix d d ℂ) :
    hsInner A B = (Aᴴ * B).trace := by rfl

/-- Linearity of `hsInner` in the right argument (addition). -/
@[simp]
theorem hsInner_add_right {d : Type*} [Fintype d] (A B₁ B₂ : Matrix d d ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp only [hsInner_def, Matrix.mul_add, trace_add]

/-- Linearity of `hsInner` in the right argument (scalar multiplication). -/
@[simp]
theorem hsInner_smul_right {d : Type*} [Fintype d] (A B : Matrix d d ℂ) (c : ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp only [hsInner_def, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- Right-side sum distribution for `hsInner`. -/
theorem hsInner_sum_right {d α : Type*} [Fintype d] (A : Matrix d d ℂ)
    (s : Finset α) (f : α → Matrix d d ℂ) :
    hsInner A (∑ a ∈ s, f a) = ∑ a ∈ s, hsInner A (f a) := by
  simp only [hsInner_def, Matrix.mul_sum, trace_sum]

/-- Gate-independent noisy implementation `φ(g) = Λ ∘ Ad(g)` of a unitary `U`
(`eq:channel_implementation`, `eq:noise_model`). -/
def noisyImpl {d : Type*} [Fintype d]
    (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U : Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  Λ ∘ₗ unitaryChannel U

/-- Definitional expansion of `noisyImpl`. -/
theorem noisyImpl_def {d : Type*} [Fintype d]
    (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U : Matrix d d ℂ) :
    noisyImpl Λ U = Λ ∘ₗ unitaryChannel U := by rfl

/-- Evaluation of `noisyImpl` on a matrix `X`. -/
@[simp]
theorem noisyImpl_apply {d : Type*} [Fintype d]
    (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U X : Matrix d d ℂ) :
    noisyImpl Λ U X = Λ (U * X * Uᴴ) := by
  rw [noisyImpl_def, LinearMap.comp_apply, unitaryChannel_apply]

/-- Non-commutative Fourier transform `φ_FT[Ad](B) = 𝔼_{g ∈ S} Ad†(g) ∘ B ∘ φ(g)`
(`eq:M_FT_connection`, `def:noisy_frame_operator`, `eq:real_M`). -/
def fourierTransformAd {d : Type*} [Fintype d]
    (S : Finset (Matrix d d ℂ))
    (φ : Matrix d d ℂ → (Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ))
    (B : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * B (φ U X) * U
  map_add' X Y := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply,
      smul_smul, mul_comm]

/-- Definitional expansion of `fourierTransformAd`. -/
theorem fourierTransformAd_def {d : Type*} [Fintype d]
    (S : Finset (Matrix d d ℂ))
    (φ : Matrix d d ℂ → (Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ))
    (B : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    fourierTransformAd S φ B =
      { toFun := fun X ↦ (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * B (φ U X) * U
        map_add' := fun X Y ↦ by
          simp only [map_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
        map_smul' := fun c X ↦ by
          simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
            RingHom.id_apply, smul_smul, mul_comm] } := by rfl

/-- Evaluation of `fourierTransformAd` on a matrix `X`. -/
@[simp]
theorem fourierTransformAd_apply {d : Type*} [Fintype d]
    (S : Finset (Matrix d d ℂ))
    (φ : Matrix d d ℂ → (Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ))
    (B : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (X : Matrix d d ℂ) :
    fourierTransformAd S φ B X = (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * B (φ U X) * U := by rfl

/-- Under gate-independent noise `φ(g) = Λ Ad(g)`, the Fourier transform `φ_FT[Ad](B)`
equals the channel twirl `channelTwirl S (B ∘ₗ Λ)`. -/
theorem fourierTransformAd_noisyImpl_eq_channelTwirl {d : Type*} [Fintype d]
    (S : Finset (Matrix d d ℂ)) (B Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    fourierTransformAd S (noisyImpl Λ) B = channelTwirl S (B ∘ₗ Λ) := by
  apply LinearMap.ext; intro X
  simp only [fourierTransformAd_apply, noisyImpl_apply, channelTwirl_apply, LinearMap.comp_apply]

/-! ### 2. Decay parameters and frame operators -/

section FrameOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma two_pow_card_add_one_ne_zero : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := by
  have h : (0 : ℕ) < 2 ^ Fintype.card ι + 1 := Nat.succ_pos _
  exact_mod_cast h.ne'

omit [DecidableEq ι] in
private lemma two_pow_card_sub_one_ne_zero [Nonempty ι] :
    ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h2 : 2 ≤ 2 ^ Fintype.card ι := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Fintype.card ι := Nat.pow_le_pow_right (by omega) h1
  intro h0
  have heq : (2 ^ Fintype.card ι : ℕ) = 1 :=
    Nat.cast_injective (by simpa [sub_eq_zero] using h0 : ((2 ^ Fintype.card ι : ℕ) : ℂ) = (1 : ℕ))
  omega

/-- Trivial-irrep decay parameter `λ_triv(Λ) = Tr[Π_triv Λ]` (`RobustShadowPRLFinal.tex:1873`). -/
def lambdaTriv (Λ : SuperOp ι) : ℂ :=
  superopTrace (trivProj (ι → ZMod 2) ∘ₗ Λ)

/-- Definitional expansion of `lambdaTriv`. -/
theorem lambdaTriv_def (Λ : SuperOp ι) :
    lambdaTriv Λ = superopTrace (trivProj (ι → ZMod 2) ∘ₗ Λ) := by rfl

/-- For a trace-preserving channel `Λ`, `λ_triv(Λ) = 1`. -/
theorem lambdaTriv_of_tp {Λ : SuperOp ι} (hΛ : IsTracePreservingMap Λ) :
    lambdaTriv Λ = 1 :=
  superopTrace_trivProj_comp_of_tp hΛ

/-- The `$Z$-parameter` `λ_Z(Λ) = Tr[Π_Z Λ] / Tr[Π_Z]` (`eq:lambda_Z`,
`eq:Z-par_independent_noise`). -/
def lambdaZ (Λ : SuperOp ι) : ℂ :=
  superopTrace (pauliZProj (ι → ZMod 2) ∘ₗ Λ) / superopTrace (pauliZProj (ι → ZMod 2))

/-- Definitional expansion of `lambdaZ`. -/
theorem lambdaZ_def (Λ : SuperOp ι) :
    lambdaZ Λ =
      superopTrace (pauliZProj (ι → ZMod 2) ∘ₗ Λ) / superopTrace (pauliZProj (ι → ZMod 2)) := by
  rfl

/-- `λ_Z(Λ) = Tr[Π_Z Λ] / (d - 1)` where `d = 2^|ι|` (`eq:lambda_Z`). -/
theorem lambdaZ_eq_div_d_sub_one (Λ : SuperOp ι) :
    lambdaZ Λ =
      superopTrace (pauliZProj (ι → ZMod 2) ∘ₗ Λ) / (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) := by
  rw [lambdaZ_def, superopTrace_pauliZProj, Fintype.card_fun, ZMod.card]

/-- `λ_Z(Λ) = Tr[Π_adj B Λ] / (d - 1)` (`eq:Z-par_independent_noise`). -/
theorem lambdaZ_eq_adj_dephasing (Λ : SuperOp ι) :
    lambdaZ Λ =
      superopTrace (adjProj (ι → ZMod 2) ∘ₗ computationalDephasing (ι → ZMod 2) ∘ₗ Λ) /
        (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) := by
  rw [lambdaZ_eq_div_d_sub_one, pauliZProj_eq_adjProj_comp_computationalDephasing,
    LinearMap.comp_assoc]

/-- For a trace-preserving channel `Λ`, `λ_Z(Λ) = (∑_b ⟨b|Λ(|b⟩⟨b|)|b⟩ - 1) / (d - 1)`. -/
theorem lambdaZ_of_tp {Λ : SuperOp ι} (hΛ : IsTracePreservingMap Λ) :
    lambdaZ Λ =
      ((∑ b : ι → ZMod 2, Λ (Matrix.single b b 1) b b) - 1) /
        (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) := by
  rw [lambdaZ_eq_div_d_sub_one, superopTrace_pauliZProj_comp_of_tp hΛ]

/-- Adjoint-irrep Clifford RB decay parameter `λ_adj(Λ) = Tr[Π_adj Λ] / Tr[Π_adj]`
(`eq:RB_parameter`). -/
def lambdaAdj (Λ : SuperOp ι) : ℂ :=
  superopTrace (adjProj (ι → ZMod 2) ∘ₗ Λ) / superopTrace (adjProj (ι → ZMod 2))

/-- Definitional expansion of `lambdaAdj`. -/
theorem lambdaAdj_def (Λ : SuperOp ι) :
    lambdaAdj Λ =
      superopTrace (adjProj (ι → ZMod 2) ∘ₗ Λ) / superopTrace (adjProj (ι → ZMod 2)) := by
  rfl

/-- For a trace-preserving channel `Λ`, `λ_adj(Λ) = (Tr[Λ] - 1) / (d² - 1)`
(`eq:RB_parameter`). -/
theorem lambdaAdj_of_tp {Λ : SuperOp ι} (hΛ : IsTracePreservingMap Λ) :
    lambdaAdj Λ = (superopTrace Λ - 1) / (((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1) := by
  rw [lambdaAdj_def, superopTrace_adjProj, Fintype.card_fun, ZMod.card, adjProj_def,
    LinearMap.sub_comp, LinearMap.id_comp]
  have hsub : superopTrace (Λ - trivProj (ι → ZMod 2) ∘ₗ Λ) =
      superopTrace Λ - superopTrace (trivProj (ι → ZMod 2) ∘ₗ Λ) := by
    rw [sub_eq_add_neg, superopTrace_add, ← neg_one_smul ℂ (trivProj (ι → ZMod 2) ∘ₗ Λ),
      superopTrace_smul]
    ring
  rw [hsub, superopTrace_trivProj_comp_of_tp hΛ]

omit [DecidableEq ι] in
/-- Orthogonal CNOT-dihedral irrep decay parameter `λ_ort(Λ) = Tr[Π_ort Λ] / Tr[Π_ort]`. -/
def lambdaOrt (Λ : SuperOp ι) : ℂ :=
  superopTrace (cnotDihedralOrtProj (ι → ZMod 2) ∘ₗ Λ) /
    superopTrace (cnotDihedralOrtProj (ι → ZMod 2))

omit [DecidableEq ι] in
/-- Definitional expansion of `lambdaOrt`. -/
theorem lambdaOrt_def (Λ : SuperOp ι) :
    lambdaOrt Λ =
      superopTrace (cnotDihedralOrtProj (ι → ZMod 2) ∘ₗ Λ) /
        superopTrace (cnotDihedralOrtProj (ι → ZMod 2)) := by rfl

/-- Ideal shadow frame operator `ℳ_ideal(S) = 𝔼_{g ∈ S} Ad†(g) B Ad(g)`
(`def:frame_operator`, `eq:uncalibrated_frame`). -/
def idealFrameOp {d : Type*} [Fintype d] [DecidableEq d] (S : Finset (Matrix d d ℂ)) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  channelTwirl S (computationalDephasing d)

/-- Definitional expansion of `idealFrameOp`. -/
theorem idealFrameOp_def {d : Type*} [Fintype d] [DecidableEq d] (S : Finset (Matrix d d ℂ)) :
    idealFrameOp S = channelTwirl S (computationalDephasing d) := by rfl

/-- Exact formula for the ideal Clifford frame operator `ℳ_ideal = Π_triv + (d + 1)⁻¹ Π_adj`
(`eq:uncalibrated_frame`, `eq:ideal_frame`). -/
theorem idealFrameOp_clifford [Nonempty ι] :
    idealFrameOp (cliffordFinset ι) =
      trivProj (ι → ZMod 2) +
        (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)⁻¹ • adjProj (ι → ZMod 2) :=
  channelTwirl_cliffordFinset_computationalDephasing

variable (ι) in
/-- Inverse of the ideal Clifford frame operator `ℳ_ideal⁻¹ = Π_triv + (d + 1) Π_adj`. -/
def idealFrameOpInv : SuperOp ι :=
  trivProj (ι → ZMod 2) + (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) • adjProj (ι → ZMod 2)

/-- Definitional expansion of `idealFrameOpInv`. -/
theorem idealFrameOpInv_def :
    idealFrameOpInv ι =
      trivProj (ι → ZMod 2) + (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) • adjProj (ι → ZMod 2) := by
  rfl

/-- `idealFrameOpInv ι` is the left inverse of `idealFrameOp (cliffordFinset ι)`. -/
theorem idealFrameOpInv_comp_idealFrameOp [Nonempty ι] :
    idealFrameOpInv ι ∘ₗ idealFrameOp (cliffordFinset ι) = LinearMap.id := by
  rw [idealFrameOpInv_def, idealFrameOp_clifford]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    trivProj_comp_trivProj, trivProj_comp_adjProj, adjProj_comp_trivProj, adjProj_comp_adjProj,
    smul_zero, add_zero, zero_add, smul_smul, inv_mul_cancel₀ two_pow_card_add_one_ne_zero,
    one_smul, trivProj_add_adjProj]

/-- `idealFrameOpInv ι` is the right inverse of `idealFrameOp (cliffordFinset ι)`. -/
theorem idealFrameOp_comp_idealFrameOpInv [Nonempty ι] :
    idealFrameOp (cliffordFinset ι) ∘ₗ idealFrameOpInv ι = LinearMap.id := by
  rw [idealFrameOpInv_def, idealFrameOp_clifford]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    trivProj_comp_trivProj, trivProj_comp_adjProj, adjProj_comp_trivProj, adjProj_comp_adjProj,
    smul_zero, add_zero, zero_add, smul_smul, mul_inv_cancel₀ two_pow_card_add_one_ne_zero,
    one_smul, trivProj_add_adjProj]

/-- Physical (noisy) shadow frame operator `ℳ♮ = 𝔼_{g ∈ S} Ad†(g) B φ(g)` under gate-independent
noise `φ(g) = Λ Ad(g)` (`eq:real_M`, `eq_app:natM`). -/
def physicalFrameOp (S : Finset (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) (Λ : SuperOp ι) :
    SuperOp ι :=
  fourierTransformAd S (noisyImpl Λ) (computationalDephasing (ι → ZMod 2))

/-- Definitional expansion of `physicalFrameOp`. -/
theorem physicalFrameOp_def (S : Finset (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) (Λ : SuperOp ι) :
    physicalFrameOp S Λ =
      fourierTransformAd S (noisyImpl Λ) (computationalDephasing (ι → ZMod 2)) := by rfl

/-- Under gate-independent noise, `physicalFrameOp S Λ = channelTwirl S (B ∘ₗ Λ)`. -/
theorem physicalFrameOp_eq_channelTwirl (S : Finset (Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ))
    (Λ : SuperOp ι) :
    physicalFrameOp S Λ = channelTwirl S (computationalDephasing (ι → ZMod 2) ∘ₗ Λ) :=
  fourierTransformAd_noisyImpl_eq_channelTwirl S (computationalDephasing _) Λ

/-- Calibrated Clifford frame operator `ℳ̂(λ) = Π_triv + (λ / (d + 1)) Π_adj`
(`eq:RB_calibrated_frame`, `eq:global_frame_M`, `eq:RB_calibrated_frame_onego`,
`eq:self-calibrated_Clifford`). -/
def calibratedFrameOp (lam : ℂ) : SuperOp ι :=
  trivProj (ι → ZMod 2) + (lam / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) • adjProj (ι → ZMod 2)

/-- Definitional expansion of `calibratedFrameOp`. -/
theorem calibratedFrameOp_def (lam : ℂ) :
    calibratedFrameOp (ι := ι) lam =
      trivProj (ι → ZMod 2) +
        (lam / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) • adjProj (ι → ZMod 2) := by rfl

/-- Inverse of the calibrated Clifford frame operator `ℳ̂(λ)⁻¹ = Π_triv + ((d + 1) / λ) Π_adj`. -/
def calibratedFrameOpInv (lam : ℂ) : SuperOp ι :=
  trivProj (ι → ZMod 2) + ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / lam) • adjProj (ι → ZMod 2)

/-- Definitional expansion of `calibratedFrameOpInv`. -/
theorem calibratedFrameOpInv_def (lam : ℂ) :
    calibratedFrameOpInv (ι := ι) lam =
      trivProj (ι → ZMod 2) +
        ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / lam) • adjProj (ι → ZMod 2) := by rfl

/-- `calibratedFrameOpInv lam` is the left inverse of `calibratedFrameOp lam` when `lam ≠ 0`. -/
theorem calibratedFrameOpInv_comp_calibratedFrameOp {lam : ℂ} (hlam : lam ≠ 0) :
    calibratedFrameOpInv (ι := ι) lam ∘ₗ calibratedFrameOp (ι := ι) lam = LinearMap.id := by
  rw [calibratedFrameOpInv_def, calibratedFrameOp_def]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    trivProj_comp_trivProj, trivProj_comp_adjProj, adjProj_comp_trivProj, adjProj_comp_adjProj,
    smul_zero, add_zero, zero_add, smul_smul]
  have h1 : lam / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
      ((((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / lam) = 1 := by
    have hd := two_pow_card_add_one_ne_zero (ι := ι)
    field_simp
  rw [h1, one_smul, trivProj_add_adjProj]

/-- `calibratedFrameOpInv lam` is the right inverse of `calibratedFrameOp lam` when `lam ≠ 0`. -/
theorem calibratedFrameOp_comp_calibratedFrameOpInv {lam : ℂ} (hlam : lam ≠ 0) :
    calibratedFrameOp (ι := ι) lam ∘ₗ calibratedFrameOpInv (ι := ι) lam = LinearMap.id := by
  rw [calibratedFrameOpInv_def, calibratedFrameOp_def]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    trivProj_comp_trivProj, trivProj_comp_adjProj, adjProj_comp_trivProj, adjProj_comp_adjProj,
    smul_zero, add_zero, zero_add, smul_smul]
  have h1 : (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) / lam *
      (lam / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1)) = 1 := by
    have hd := two_pow_card_add_one_ne_zero (ι := ι)
    field_simp
  rw [h1, one_smul, trivProj_add_adjProj]

/-- Exact formula for the physical global-Clifford frame operator (`eq_app:natM`, `eq:natM`):
for a trace-preserving noise channel `Λ`,
`ℳ♮ = Π_triv + (λ_Z(Λ) / (d + 1)) Π_adj = calibratedFrameOp (lambdaZ Λ)`. -/
theorem physicalFrameOp_clifford [Nonempty ι] {Λ : SuperOp ι} (hΛ : IsTracePreservingMap Λ) :
    physicalFrameOp (cliffordFinset ι) Λ = calibratedFrameOp (ι := ι) (lambdaZ Λ) := by
  rw [physicalFrameOp_eq_channelTwirl, channelTwirl_cliffordFinset, calibratedFrameOp_def]
  have htp : IsTracePreservingMap (computationalDephasing (ι → ZMod 2) ∘ₗ Λ) := fun A ↦ by
    rw [LinearMap.comp_apply,
      computationalDephasing_isQuantumChannel.isTracePreservingMap (Λ A), hΛ A]
  rw [superopTrace_trivProj_comp_of_tp htp, one_smul]
  congr 2
  rw [← LinearMap.comp_assoc, ← pauliZProj_eq_adjProj_comp_computationalDephasing,
    lambdaZ_eq_div_d_sub_one, superopTrace_adjProj, Fintype.card_fun, ZMod.card]
  have hsub : ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := two_pow_card_sub_one_ne_zero
  have hadd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero
  rw [show ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1 =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) * (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) by ring]
  field_simp

/-! ### 3. Lemma 1: Error bias for the uncalibrated frame operator -/

/-- **Lemma 1** (`lemma:diff_uncalibrated_inv`, `RobustShadowPRLFinal.tex:1577-1586`, and
`eq:uncalibrated_bias`, `RobustShadowPRLFinal.tex:464-466`): for any trace-preserving noise
channel `Λ`, the uncalibrated global-Clifford frame operator has bias
`ℳ_ideal⁻¹ ℳ♮ - 1 = (λ_Z(Λ) - 1) Π_adj`. -/
theorem lemma_diff_uncalibrated_inv [Nonempty ι] {Λ : SuperOp ι} (hΛ : IsTracePreservingMap Λ) :
    idealFrameOpInv ι ∘ₗ physicalFrameOp (cliffordFinset ι) Λ - LinearMap.id =
      (lambdaZ Λ - 1) • adjProj (ι → ZMod 2) := by
  rw [physicalFrameOp_clifford hΛ, idealFrameOpInv_def, calibratedFrameOp_def]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    trivProj_comp_trivProj, trivProj_comp_adjProj, adjProj_comp_trivProj, adjProj_comp_adjProj,
    smul_zero, add_zero, zero_add, smul_smul]
  have hmul : lambdaZ Λ / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
      (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) = lambdaZ Λ :=
    div_mul_cancel₀ _ two_pow_card_add_one_ne_zero
  rw [hmul, ← trivProj_add_adjProj (d := ι → ZMod 2), sub_smul, one_smul]
  abel

/-- Non-vacuity witness on a single qubit (`Fin 1`) with the noiseless identity channel:
the standing hypotheses are inhabited, `λ_Z(id) = λ_adj(id) = 1`, and the uncalibrated
bias vanishes. -/
theorem nonvacuity_defs_id :
    IsQuantumChannel (LinearMap.id : SuperOp (Fin 1)) ∧
      lambdaZ (LinearMap.id : SuperOp (Fin 1)) = 1 ∧
      lambdaAdj (LinearMap.id : SuperOp (Fin 1)) = 1 ∧
      idealFrameOpInv (Fin 1) ∘ₗ physicalFrameOp (cliffordFinset (Fin 1)) LinearMap.id -
        LinearMap.id = 0 := by
  have hZ : lambdaZ (LinearMap.id : SuperOp (Fin 1)) = 1 := by
    rw [lambdaZ_def, LinearMap.comp_id, div_self]
    rw [superopTrace_pauliZProj (d := Fin 1 → ZMod 2), Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
    norm_num
  have hA : lambdaAdj (LinearMap.id : SuperOp (Fin 1)) = 1 := by
    rw [lambdaAdj_def, LinearMap.comp_id, div_self]
    rw [superopTrace_adjProj (d := Fin 1 → ZMod 2), Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
    norm_num
  refine ⟨IsQuantumChannel.id, hZ, hA, ?_⟩
  rw [lemma_diff_uncalibrated_inv IsQuantumChannel.id.isTracePreservingMap, hZ, sub_self, zero_smul]

end FrameOperators

end Papers.arxiv_2403_04751
