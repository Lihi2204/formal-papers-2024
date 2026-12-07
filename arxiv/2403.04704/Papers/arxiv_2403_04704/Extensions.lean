module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei
   Zhang, Xin Wang, "Quantum Algorithm for Reversing Unknown Unitary Evolutions",
   arXiv:2403.04704, https://arxiv.org/abs/2403.04704. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04704.QuraCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B (Control Gates), Appendix C (Multi-Qudit QURA), and Non-Vacuity Witnesses

This module formalizes the two extensions in Appendices B and C of `arXiv:2403.04704`, together
with concrete non-degenerate intended-domain witnesses instantiating the main theorems:

* **Appendix B (Control Gates, `main.tex:1188-1206`)**: `selectGate`
  ($\mathrm{SEL}_{U_\cdot} = \sum_j U_j \otimes \ket{j}\bra{j}$), 1-call gate
  decompositions of $\mathrm{SEL}_{E(U_\cdot)}$ and $\mathrm{SEL}_{D(U_\cdot)}$ in
  terms of $\mathrm{SEL}_{U_\cdot}^*$ and $\mathrm{SEL}_{U_\cdot}$, the factorization
  of $\mathrm{SEL}_{\mathcal{A}_{\alpha,\theta}(U_\cdot)}$, and **Corollary S8**
  (`cor_control_gate`, `main.tex:1191-1205`).
* **Appendix C (Multi-Qudit Case, `main.tex:1208-1246`)**: tensor-product Hilbert space
  $\mathcal{H}_d = \bigotimes_{s=1}^n \mathcal{H}_{d_s}$ (`MultiQudit dims`), local tensor-product
  operators (`multiTensorOp`, `multiQFT`), product bicharacter `multiBichar dims`,
  $\check{E}_{\mathrm{FT}}$, $\check{E}$, $\check{D}$, $\check{\mathcal{A}}$,
  $\check{\mathcal{A}}_{\alpha,\theta}$, **Lemma S9** (`lem_multi_qudit_dual_relations`,
  `main.tex:1222-1239`), and the multi-qudit inversion equation (`thm_multi_qudit_conclusion`,
  `main.tex:1244`).
* **Intended-domain non-vacuity witnesses**: non-diagonal, non-Hermitian unitaries in $SU(2)$ and
  $U(3)$, distinct controlled unitaries in $U(2)$, and a two-qubit (`dims = ![2, 2]`) instance.

## Main definitions

* `Papers.arxiv_2403_04704.selectGate`: controlled select gate
  $\mathrm{SEL}_{U_\cdot} = \sum_j U_j \otimes \ket{j}\bra{j}$.
* `Papers.arxiv_2403_04704.MultiQudit`, `multiTensorOp`, `multiQFT`, `multiBichar`: multi-qudit
  factorization $\mathcal{H}_d = \bigotimes_{s=1}^n \mathcal{H}_{d_s}$ and tensor-product QFT.
* `Papers.arxiv_2403_04704.multiEncoderFT`, `multiEncoder`, `multiDecoder`, `multiAmp`,
  `multiAmpMod`: multi-qudit encoder, decoder, and duality-based amplifiers.

## Main results

* `Papers.arxiv_2403_04704.selectEncoder_eq_one_call`, `selectDecoder_eq_one_call`,
  `selectAmpMod_eq_prod`, `cor_control_gate`: Appendix B Corollary S8 (`main.tex:1191-1205`).
* `Papers.arxiv_2403_04704.lem_multi_qudit_dual_relations`: Appendix C Lemma S9
  (`main.tex:1222-1239`).
* `Papers.arxiv_2403_04704.thm_multi_qudit_conclusion`: Appendix C multi-qudit inversion
  (`main.tex:1244`).
* `Papers.arxiv_2403_04704.witness_thm1_su2`, `witness_thm1_u3`, `witness_cor_control_gate`,
  `witness_multi_qudit_two_qubits`: non-degenerate intended-domain instantiations.
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix Finset
open scoped Kronecker

/-! ### Appendix B: Modification for control gates (`main.tex:1188-1206`) -/

section ControlGates

/-- Controlled select gate `SEL_{M_·} = ∑_j M_j ⊗ |j⟩⟨j|` (`main.tex:1194`). -/
def selectGate {ι κ : Type*} [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  fun ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ ↦ if c₁ = c₂ then M c₁ i₁ i₂ else 0

@[simp]
theorem selectGate_apply {ι κ : Type*} [DecidableEq κ] (M : κ → Matrix ι ι ℂ)
    (i₁ i₂ : ι) (c₁ c₂ : κ) :
    selectGate M (i₁, c₁) (i₂, c₂) = if c₁ = c₂ then M c₁ i₁ i₂ else 0 := by
  rfl

theorem selectGate_eq_sum_kronecker {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : κ → Matrix ι ι ℂ) :
    selectGate M = ∑ j : κ, M j ⊗ₖ ketBra (basisVec j) (basisVec j) := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  rw [selectGate_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_single c₁]
  · by_cases h : c₁ = c₂
    · subst h; simp [Matrix.kroneckerMap_apply, ketBra_apply, basisVec_apply]
    · have h' : c₂ ≠ c₁ := Ne.symm h
      simp [Matrix.kroneckerMap_apply, ketBra_apply, basisVec_apply, h, h']
  · intro j _ hj
    have hne : c₁ ≠ j := Ne.symm hj
    simp [Matrix.kroneckerMap_apply, ketBra_apply, basisVec_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem selectGate_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    selectGate (fun _ : κ ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  by_cases h : c₁ = c₂ <;> simp [Matrix.one_apply, h]

theorem selectGate_const {ι κ : Type*} [DecidableEq κ] (A : Matrix ι ι ℂ) :
    selectGate (fun _ : κ ↦ A) = A ⊗ₖ (1 : Matrix κ κ ℂ) := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  by_cases h : c₁ = c₂ <;> simp [Matrix.kroneckerMap_apply, h]

theorem selectGate_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M₁ M₂ : κ → Matrix ι ι ℂ) :
    selectGate M₁ * selectGate M₂ = selectGate fun j ↦ M₁ j * M₂ j := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, selectGate_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single c₁]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : c₁ = c
    · subst h1; simp [hc]
    · simp [h1]

theorem selectGate_pow {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : κ → Matrix ι ι ℂ) (k : ℕ) :
    (selectGate M) ^ k = selectGate fun j ↦ (M j) ^ k := by
  induction k with
  | zero => simp [selectGate_one]
  | succ k ih => rw [pow_succ, ih, selectGate_mul]; simp_rw [← pow_succ]

theorem selectGate_conjTranspose {ι κ : Type*} [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    (selectGate M)ᴴ = selectGate fun j ↦ (M j)ᴴ := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  simp only [Matrix.conjTranspose_apply, selectGate_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp
  · have hc' : c₂ ≠ c₁ := Ne.symm hc; simp [hc, hc']

theorem selectGate_map_star {ι κ : Type*} [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    (selectGate M).map star = selectGate fun j ↦ (M j).map star := by
  ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
  by_cases hc : c₁ = c₂ <;> simp [hc]

theorem selectGate_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {U : κ → Matrix ι ι ℂ} (hU : ∀ j, U j ∈ unitaryGroup ι ℂ) :
    selectGate U ∈ unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, selectGate_conjTranspose,
    selectGate_mul]
  have h1 : (fun j ↦ U j * (U j)ᴴ) = fun _ ↦ (1 : Matrix ι ι ℂ) := by
    funext j
    exact Matrix.mem_unitaryGroup_iff.mp (hU j)
  rw [h1, selectGate_one]

/-- One-call decomposition of `SEL_{E(U_·)}` (`main.tex:1204`): `SEL_{E(U_·)}` consumes exactly
one call of `SEL_{U_·}^*` conjugated by fixed `U`-independent unitaries `encoderPostMatrix d ⊗ 𝟙`
and `encoderPreMatrix d ⊗ 𝟙`. -/
theorem selectEncoder_eq_one_call {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : κ → Matrix (ZMod d) (ZMod d) ℂ) :
    selectGate (fun j ↦ encoder (U j)) =
      (encoderPostMatrix d ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ (selectGate U).map star).submatrix
          (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)
          (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)) *
        (encoderPreMatrix d ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  have hmid :
      (((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ (selectGate U).map star).submatrix
        (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)
        (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)) =
      selectGate fun j ↦
        (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ (U j).map star := by
    ext ⟨⟨p₁, i₁⟩, c₁⟩ ⟨⟨p₂, i₂⟩, c₂⟩
    by_cases hc : c₁ = c₂ <;> simp [Matrix.kroneckerMap_apply, hc]
  rw [hmid, ← selectGate_const (encoderPostMatrix d), ← selectGate_const (encoderPreMatrix d),
    selectGate_mul, selectGate_mul]
  congr 1
  funext j
  exact encoder_eq_post_mul_pre (U j)

/-- One-call decomposition of `SEL_{D(U_·)}` (`main.tex:1204`): `SEL_{D(U_·)}` consumes exactly
one call of `SEL_{U_·}` conjugated by fixed `U`-independent unitaries `decoderPostMatrix d ⊗ 𝟙`
and `decoderPreMatrix d ⊗ 𝟙`. -/
theorem selectDecoder_eq_one_call {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : κ → Matrix (ZMod d) (ZMod d) ℂ) :
    selectGate (fun j ↦ selectDecoder (U j)) =
      (decoderPostMatrix d ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ selectGate U).submatrix
          (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)
          (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)) *
        (decoderPreMatrix d ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  have hmid :
      (((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ selectGate U).submatrix
        (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)
        (Equiv.prodAssoc (ZMod d × ZMod d) (ZMod d) κ)) =
      selectGate fun j ↦ (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U j := by
    ext ⟨⟨p₁, i₁⟩, c₁⟩ ⟨⟨p₂, i₂⟩, c₂⟩
    by_cases hc : c₁ = c₂ <;> simp [Matrix.kroneckerMap_apply, hc]
  rw [hmid, ← selectGate_const (decoderPostMatrix d), ← selectGate_const (decoderPreMatrix d),
    selectGate_mul, selectGate_mul]
  congr 1
  funext j
  exact selectDecoder_eq_post_mul_pre (U j)

/-- Controlled tunable amplifier decomposition (`main.tex:1202`):
`SEL_{A_{α,θ}(U_·)} = (𝟙 ⊗ SEL_{E(U_·)}) · (G_α'' ⊗ 𝟙) · (X ⊗ SEL_{D(U_·)}) · (G_α' ⊗ 𝟙)`. -/
theorem selectAmpMod_eq_prod {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) (α θ : ℝ)
    (U : κ → Matrix (ZMod d) (ZMod d) ℂ) :
    selectGate (fun j ↦ ampMod F Fα α θ (U j)) =
      selectGate (fun j ↦ (1 : Matrix Bool Bool ℂ) ⊗ₖ encoder (U j)) *
        (liftLeft (gateGDoublePrime F (modAngle α θ)) ⊗ₖ (1 : Matrix κ κ ℂ)) *
        selectGate (fun j ↦ Cslib.Quantum.pauliX ⊗ₖ selectDecoder (U j)) *
        (liftLeft (gateGPrime Fα) ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  rw [← selectGate_const (liftLeft (gateGDoublePrime F (modAngle α θ))),
    ← selectGate_const (liftLeft (gateGPrime Fα)),
    selectGate_mul, selectGate_mul, selectGate_mul]
  congr 1
  funext j
  rw [ampMod_eq_ampModOp, ampModOp_eq_mul]

/-- **Appendix B, Corollary S8 (`main.tex:1191-1205`)**:
For any family `U : κ → Matrix (ZMod d) (ZMod d) ℂ` of `d`-dimensional unitaries (`d ≥ 2`),
applying QURA with `SEL_{E(U_·)}` and `SEL_{D(U_·)}` reverses the entire controlled select gate
`SEL_{U_·} = ∑_j U_j ⊗ |j⟩⟨j|` using the `d`-dimensional step count `m = ⌈π / (2 Δ_d)⌉ - 1`
(independent of `|κ|`):
$$\mathrm{SEL}_{\mathcal{A}_{\alpha, m\Delta_d}(U_\cdot)} \cdot
\mathrm{SEL}_{\mathcal{A}(U_\cdot)}^{m-1} \cdot
(\mathbbm{1} \otimes \mathrm{SEL}_{E(U_\cdot)}) \cdot
(\ket{0} \otimes \ket{0}_{d^2} \otimes \mathbbm{1}) =
\ket{0} \otimes \ket{0}_{d^2} \otimes \mathrm{SEL}_{U_\cdot}^\dagger.$$ -/
theorem cor_control_gate {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : κ → Matrix (ZMod d) (ZMod d) ℂ}
    (hU : ∀ j, U j ∈ unitaryGroup (ZMod d) ℂ)
    {F Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF : F ∈ unitaryGroup (ZMod d × ZMod d) ℂ)
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d))
    (hFα0 : Fα *ᵥ zeroVec (ZMod d × ZMod d) =
      (Real.sqrt (1 - quraAlpha d ^ 2) : ℂ) • zeroVec (ZMod d × ZMod d) +
        (quraAlpha d : ℂ) • zeroPerpVec (ZMod d)) :
    selectGate (fun j ↦ ampMod F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d) (U j)) *
      (selectGate (fun j ↦ amp F (U j))) ^ (quraSteps d - 1) *
      selectGate (fun j ↦ (1 : Matrix Bool Bool ℂ) ⊗ₖ encoder (U j)) *
      ((ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
        ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      ((ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
        ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (selectGate U)ᴴ := by
  rw [selectGate_pow, selectGate_mul, selectGate_mul, selectGate_conjTranspose]
  ext ⟨p, c₁⟩ ⟨i, c₂⟩
  conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hc : c₁ = c₂
  · subst hc
    have hlhs :
        ∑ q : Bool × ((ZMod d × ZMod d) × ZMod d), ∑ c : κ,
          selectGate (fun j ↦
            ampMod F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d) (U j) *
              amp F (U j) ^ (quraSteps d - 1) *
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder (U j))) (p, c₁) (q, c) *
          ((ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) ⊗ₖ (1 : Matrix κ κ ℂ))
            (q, c) (i, c₁) =
        (ampMod F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d) (U c₁) *
          amp F (U c₁) ^ (quraSteps d - 1) *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder (U c₁)) *
          (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))) p i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single c₁]
      · simp [Matrix.kroneckerMap_apply]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs :
        ∑ k : ZMod d, ∑ c : κ,
          ((ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) ⊗ₖ (1 : Matrix κ κ ℂ))
            (p, c₁) (k, c) *
          selectGate (fun j ↦ (U j)ᴴ) (k, c) (i, c₁) =
        (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
          (ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) * (U c₁)ᴴ)) p i := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single c₁]
      · simp [Matrix.kroneckerMap_apply]
      · intro c _ hc; simp [Matrix.kroneckerMap_apply, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs, thm_conclusion hd (hU c₁) hF hF0 hFα0]
  · have hlhs :
        ∑ q : Bool × ((ZMod d × ZMod d) × ZMod d), ∑ c : κ,
          selectGate (fun j ↦
            ampMod F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d) (U j) *
              amp F (U j) ^ (quraSteps d - 1) *
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder (U j))) (p, c₁) (q, c) *
          ((ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) ⊗ₖ (1 : Matrix κ κ ℂ))
            (q, c) (i, c₂) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases h1 : c₁ = c
      · subst h1; simp [Matrix.kroneckerMap_apply, hc]
      · simp [h1]
    have hrhs :
        ∑ k : ZMod d, ∑ c : κ,
          ((ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) ⊗ₖ (1 : Matrix κ κ ℂ))
            (p, c₁) (k, c) *
          selectGate (fun j ↦ (U j)ᴴ) (k, c) (i, c₂) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases h1 : c₁ = c
      · subst h1; simp [hc]
      · simp [Matrix.kroneckerMap_apply, h1]
    rw [hlhs, hrhs]

end ControlGates

/-! ### Appendix C: Modification for multi-qudit case (`main.tex:1208-1246`) -/

section MultiQuditCase

/-- Multi-qudit computational basis type `∀ s : Fin n, ZMod (dims s)` for the factorized Hilbert
space $\mathcal{H}_d = \bigotimes_{s=1}^n \mathcal{H}_{d_s}$ (`main.tex:1211`). -/
abbrev MultiQudit {n : ℕ} (dims : Fin n → ℕ) := ∀ s : Fin n, ZMod (dims s)

theorem card_multiQudit {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)] :
    Fintype.card (MultiQudit dims) = ∏ s : Fin n, dims s := by
  simp [MultiQudit, Fintype.card_pi, ZMod.card]

/-- Tensor product $\bigotimes_{s=1}^n M_s$ of local single-qudit operators acting on
`MultiQudit dims`. -/
def multiTensorOp {n : ℕ} {dims : Fin n → ℕ}
    (M : ∀ s : Fin n, Matrix (ZMod (dims s)) (ZMod (dims s)) ℂ) :
    Matrix (MultiQudit dims) (MultiQudit dims) ℂ :=
  fun a b ↦ ∏ s : Fin n, M s (a s) (b s)

theorem multiTensorOp_apply {n : ℕ} {dims : Fin n → ℕ}
    (M : ∀ s : Fin n, Matrix (ZMod (dims s)) (ZMod (dims s)) ℂ)
    (a b : MultiQudit dims) :
    multiTensorOp M a b = ∏ s : Fin n, M s (a s) (b s) := by
  rfl

theorem multiTensorOp_mul {n : ℕ} {dims : Fin n → ℕ} [∀ s, NeZero (dims s)]
    (A B : ∀ s : Fin n, Matrix (ZMod (dims s)) (ZMod (dims s)) ℂ) :
    multiTensorOp A * multiTensorOp B = multiTensorOp fun s ↦ A s * B s := by
  ext a c
  rw [Matrix.mul_apply, multiTensorOp_apply]
  simp only [multiTensorOp_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (s : Fin n) (b : ZMod (dims s)) ↦ A s (a s) b * B s b (c s)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_apply]

theorem multiTensorOp_conjTranspose {n : ℕ} {dims : Fin n → ℕ}
    (M : ∀ s : Fin n, Matrix (ZMod (dims s)) (ZMod (dims s)) ℂ) :
    (multiTensorOp M)ᴴ = multiTensorOp fun s ↦ (M s)ᴴ := by
  ext a b
  simp [Matrix.conjTranspose_apply, multiTensorOp_apply, star_prod]

/-- Local tensor-product Fourier transform $\bigotimes_{s=1}^n \mathrm{FT}_{d_s}$
(`main.tex:1227`), reusing `Cslib.Quantum.qft`. -/
noncomputable def multiQFT {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)] :
    Matrix (MultiQudit dims) (MultiQudit dims) ℂ :=
  multiTensorOp fun s ↦ (Cslib.Quantum.qft (dims s) : Matrix (ZMod (dims s)) (ZMod (dims s)) ℂ)

/-- Product bicharacter $\chi(j, k) = \prod_{s=1}^n \omega_{d_s}^{j_s k_s}$ on
`MultiQudit dims`. -/
noncomputable def multiBichar {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)] :
    Bicharacter (MultiQudit dims) where
  eval j k := ∏ s : Fin n, (stdBichar (dims s)).eval (j s) (k s)
  map_add_left a b c := by
    simp only [Pi.add_apply, (stdBichar _).map_add_left, Finset.prod_mul_distrib]
  symm a b := Finset.prod_congr rfl fun s _ ↦ (stdBichar (dims s)).symm (a s) (b s)
  map_neg_left a b := by
    simp only [Pi.neg_apply, (stdBichar _).map_neg_left, star_prod]
  sum_eval x := by
    rw [← Fintype.prod_sum fun (s : Fin n) (j : ZMod (dims s)) ↦
      (stdBichar (dims s)).eval j (x s)]
    simp_rw [(stdBichar _).sum_eval]
    by_cases hx : x = 0
    · subst hx
      simp [ZMod.card, Nat.cast_prod]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      have hex : ∃ s : Fin n, x s ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      simp [hs₀]

/-- Multi-qudit select encoder $\check{E}_{\mathrm{FT}}(V)$ (`main.tex:1226`). -/
noncomputable def multiEncoderFT {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (V : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    Matrix ((MultiQudit dims × MultiQudit dims) × MultiQudit dims)
      ((MultiQudit dims × MultiQudit dims) × MultiQudit dims) ℂ :=
  ctrlBlockDiag fun jk ↦
    multiTensorOp (fun s ↦ clockOpPow (dims s) (jk.1 s) * shiftOpPow (dims s) (jk.2 s)) * V *
      multiTensorOp (fun s ↦ clockOpPow (dims s) (-jk.1 s) * shiftOpPow (dims s) (jk.2 s))

/-- Multi-qudit intrinsic encoder $\check{E}(U)$ (`main.tex:1227`). -/
noncomputable def multiEncoder {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    Matrix ((MultiQudit dims × MultiQudit dims) × MultiQudit dims)
      ((MultiQudit dims × MultiQudit dims) × MultiQudit dims) ℂ :=
  (((multiQFT dims)ᴴ ⊗ₖ (multiQFT dims)ᴴ) ⊗ₖ
      (1 : Matrix (MultiQudit dims) (MultiQudit dims) ℂ)) *
    multiEncoderFT dims (U.map star) *
    (((multiQFT dims)ᴴ ⊗ₖ (multiQFT dims)ᴴ) ⊗ₖ
      (1 : Matrix (MultiQudit dims) (MultiQudit dims) ℂ))

/-- Multi-qudit shifted decoder $\check{D}(U)$ (`main.tex:1228-1229`). -/
noncomputable def multiDecoder {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    Matrix ((MultiQudit dims × MultiQudit dims) × MultiQudit dims)
      ((MultiQudit dims × MultiQudit dims) × MultiQudit dims) ℂ :=
  ctrlBlockDiag fun jk ↦
    multiTensorOp (fun s ↦ shiftOpPow (dims s) (-jk.1 s) * clockOpPow (dims s) (-jk.2 s)) * U *
      multiTensorOp (fun s ↦ shiftOpPow (dims s) (-jk.1 s) * clockOpPow (dims s) (jk.2 s))

/-- Multi-qudit constant duality-based amplifier $\check{\mathcal{A}}(U)$ (`main.tex:1241`). -/
noncomputable def multiAmp {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (F : Matrix (MultiQudit dims × MultiQudit dims) (MultiQudit dims × MultiQudit dims) ℂ)
    (U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    Matrix (Bool × ((MultiQudit dims × MultiQudit dims) × MultiQudit dims))
      (Bool × ((MultiQudit dims × MultiQudit dims) × MultiQudit dims)) ℂ :=
  ampGeneralOp F (multiEncoder dims U) (multiDecoder dims U)

/-- Multi-qudit tunable amplifier $\check{\mathcal{A}}_{\alpha,\theta}(U)$ (`main.tex:1241`). -/
noncomputable def multiAmpMod {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (F Fα : Matrix (MultiQudit dims × MultiQudit dims) (MultiQudit dims × MultiQudit dims) ℂ)
    (α θ : ℝ) (U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    Matrix (Bool × ((MultiQudit dims × MultiQudit dims) × MultiQudit dims))
      (Bool × ((MultiQudit dims × MultiQudit dims) × MultiQudit dims)) ℂ :=
  ampModOp F Fα (modAngle α θ) (multiEncoder dims U) (multiDecoder dims U)

private theorem multiTensorOp_clockOpPow {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (j : MultiQudit dims) :
    multiTensorOp (fun s ↦ clockOpPow (dims s) (j s)) = (multiBichar dims).clockOp j := by
  ext a b
  rw [multiTensorOp_apply, Bicharacter.clockOp_apply]
  by_cases hab : a = b
  · subst hab
    simp [multiBichar, clockOpPow_apply]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    have hex : ∃ s : Fin n, a s ≠ b s := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    simp [clockOpPow_apply, hs₀]

private theorem multiTensorOp_shiftOpPow {n : ℕ} (dims : Fin n → ℕ)
    (k : MultiQudit dims) :
    multiTensorOp (fun s ↦ shiftOpPow (dims s) (k s)) =
      Bicharacter.shiftOp (G := MultiQudit dims) k := by
  ext a b
  rw [multiTensorOp_apply, Bicharacter.shiftOp_apply]
  by_cases hab : a = b + k
  · subst hab
    simp [shiftOpPow_apply]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    have hex : ∃ s : Fin n, a s ≠ b s + k s := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    simp [shiftOpPow_apply, hs₀]

private theorem multiQFT_eq_bichar {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)] :
    multiQFT dims = (multiBichar dims).qftMatrix := by
  ext j k
  rw [multiQFT, multiTensorOp_apply, Bicharacter.qftMatrix_apply]
  simp only [Cslib.Quantum.qft_apply, Finset.prod_mul_distrib, multiBichar, stdBichar_eval]
  congr 1
  have hprod_sqrt :
      (∏ s : Fin n, ((Real.sqrt (dims s) : ℝ)⁻¹ : ℂ)) =
        (((Real.sqrt (∏ s : Fin n, dims s))⁻¹ : ℝ) : ℂ) := by
    have hreal : (∏ s : Fin n, (Real.sqrt (dims s))⁻¹) =
        (Real.sqrt (∏ s : Fin n, dims s))⁻¹ := by
      rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun s _ ↦ Nat.cast_nonneg (dims s))]
    simpa [Complex.ofReal_prod, Complex.ofReal_inv] using congr_arg Complex.ofReal hreal
  rw [card_multiQudit]
  simpa [Complex.ofReal_inv] using hprod_sqrt

private theorem multiEncoderFT_eq_bichar {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (V : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    multiEncoderFT dims V = (multiBichar dims).encoderFT V := by
  unfold multiEncoderFT
  rw [Bicharacter.encoderFT_eq_ctrlBlockDiag]
  congr 1
  funext jk
  rw [← multiTensorOp_mul, ← multiTensorOp_mul,
    multiTensorOp_clockOpPow, multiTensorOp_clockOpPow,
    multiTensorOp_shiftOpPow]
  simp only [Matrix.mul_assoc]
  rfl

private theorem multiDecoder_eq_bichar {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    multiDecoder dims U = (multiBichar dims).decoder U := by
  unfold multiDecoder
  rw [Bicharacter.decoder_eq_ctrlBlockDiag]
  congr 1
  funext jk
  rw [← multiTensorOp_mul, ← multiTensorOp_mul,
    multiTensorOp_shiftOpPow, multiTensorOp_clockOpPow, multiTensorOp_clockOpPow]
  simp only [Matrix.mul_assoc]
  rfl

private theorem multiEncoder_eq_bichar {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    multiEncoder dims U = (multiBichar dims).encoder U := by
  unfold multiEncoder
  rw [Bicharacter.encoder_eq_qftMatrix_mul, multiQFT_eq_bichar, multiEncoderFT_eq_bichar]

/-- **Appendix C, Lemma S9 (`main.tex:1222-1239`)**:
For any multi-qudit factorization $\mathcal{H}_d = \bigotimes_{s=1}^n \mathcal{H}_{d_s}$ and any
operator $U$ on $\mathcal{H}_d$, the tensor-product encoder $\check{E}(U)$ and decoder
$\check{D}(U)$ satisfy the simplified dual relations:
$$\check{E}(U) (\ket{0}_{d^2} \otimes \mathbbm{1}) =
  \check{D}(U)^\dagger (\ket{+}_{d^2} \otimes \mathbbm{1}), \qquad
\check{D}(U) (\ket{+}_{d^2} \otimes \mathbbm{1}) =
  \check{E}(U)^\dagger (\ket{0}_{d^2} \otimes \mathbbm{1}).$$ -/
theorem lem_multi_qudit_dual_relations {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ) :
    multiEncoder dims U * ketTensorId (ι := MultiQudit dims)
        (zeroVec (MultiQudit dims × MultiQudit dims)) =
      (multiDecoder dims U)ᴴ * ketTensorId (ι := MultiQudit dims)
        (plusVec (MultiQudit dims × MultiQudit dims)) ∧
    multiDecoder dims U * ketTensorId (ι := MultiQudit dims)
        (plusVec (MultiQudit dims × MultiQudit dims)) =
      (multiEncoder dims U)ᴴ * ketTensorId (ι := MultiQudit dims)
        (zeroVec (MultiQudit dims × MultiQudit dims)) := by
  rw [multiEncoder_eq_bichar, multiDecoder_eq_bichar]
  exact ⟨(multiBichar dims).simplified_dual_relation_encoder U,
    (multiBichar dims).simplified_dual_relation_decoder U⟩

/-- **Appendix C, multi-qudit inversion (`main.tex:1244`)**:
Replacing $E(U), D(U)$ with the multi-qudit tensor-product circuits $\check{E}(U), \check{D}(U)$
implements exact unitary inversion $U^\dagger$ on $\mathcal{H}_d = \bigotimes_{s=1}^n
\mathcal{H}_{d_s}$ whenever $d = \prod_{s=1}^n d_s \ge 2$:
$$\check{\mathcal{A}}_{\alpha, m\Delta_d}(U) \cdot \check{\mathcal{A}}(U)^{m-1} \cdot
(\mathbbm{1} \otimes \check{E}(U)) \cdot (\ket{0} \otimes \ket{0}_{d^2} \otimes \mathbbm{1}) =
\ket{0} \otimes \ket{0}_{d^2} \otimes U^\dagger.$$ -/
theorem thm_multi_qudit_conclusion {n : ℕ} (dims : Fin n → ℕ) [∀ s, NeZero (dims s)]
    (hd : 2 ≤ ∏ s : Fin n, dims s)
    {U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ}
    (hU : U ∈ unitaryGroup (MultiQudit dims) ℂ)
    {F Fα : Matrix (MultiQudit dims × MultiQudit dims) (MultiQudit dims × MultiQudit dims) ℂ}
    (hF : F ∈ unitaryGroup (MultiQudit dims × MultiQudit dims) ℂ)
    (hF0 : F *ᵥ zeroVec (MultiQudit dims × MultiQudit dims) = zeroPerpVec (MultiQudit dims))
    (hFα0 : Fα *ᵥ zeroVec (MultiQudit dims × MultiQudit dims) =
      (Real.sqrt (1 - quraAlpha (∏ s, dims s) ^ 2) : ℂ) •
          zeroVec (MultiQudit dims × MultiQudit dims) +
        (quraAlpha (∏ s, dims s) : ℂ) • zeroPerpVec (MultiQudit dims)) :
    multiAmpMod dims F Fα (quraAlpha (∏ s, dims s))
        ((quraSteps (∏ s, dims s) : ℝ) * deltaAngle (∏ s, dims s)) U *
      (multiAmp dims F U) ^ (quraSteps (∏ s, dims s) - 1) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ multiEncoder dims U) *
      (ketTensorId (ι := (MultiQudit dims × MultiQudit dims) × MultiQudit dims) (ketBool false) *
        ketTensorId (ι := MultiQudit dims) (zeroVec (MultiQudit dims × MultiQudit dims))) =
      ketTensorId (ι := (MultiQudit dims × MultiQudit dims) × MultiQudit dims) (ketBool false) *
        (ketTensorId (ι := MultiQudit dims) (zeroVec (MultiQudit dims × MultiQudit dims)) *
          Uᴴ) := by
  have hcard : 2 ≤ Fintype.card (MultiQudit dims) := by rwa [card_multiQudit]
  have hD : multiDecoder dims U ∈
      unitaryGroup ((MultiQudit dims × MultiQudit dims) × MultiQudit dims) ℂ := by
    rw [multiDecoder_eq_bichar]
    exact (multiBichar dims).decoder_mem_unitaryGroup hU
  have hED : multiEncoder dims U *
      ketTensorId (ι := MultiQudit dims) (zeroVec (MultiQudit dims × MultiQudit dims)) =
      (1 : ℂ) • ((multiDecoder dims U)ᴴ *
        ketTensorId (ι := MultiQudit dims) (plusVec (MultiQudit dims × MultiQudit dims))) := by
    rw [one_smul]
    exact (lem_multi_qudit_dual_relations dims U).1
  have hDE : multiEncoder dims U * multiDecoder dims U *
      ketTensorId (ι := MultiQudit dims) (plusVec (MultiQudit dims × MultiQudit dims)) =
      (1 : ℂ) • ketTensorId (ι := MultiQudit dims)
        (zeroVec (MultiQudit dims × MultiQudit dims)) := by
    rw [one_smul, Matrix.mul_assoc, (lem_multi_qudit_dual_relations dims U).2, ← Matrix.mul_assoc,
      multiEncoder_eq_bichar, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp ((multiBichar dims).encoder_mem_unitaryGroup hU),
      Matrix.one_mul]
  have hD0 : (multiDecoder dims U)ᴴ *
      ketTensorId (ι := MultiQudit dims) (zeroVec (MultiQudit dims × MultiQudit dims)) =
      ketTensorId (ι := MultiQudit dims) (zeroVec (MultiQudit dims × MultiQudit dims)) * Uᴴ := by
    rw [multiDecoder_eq_bichar]
    exact (multiBichar dims).decoder_conjTranspose_zero U
  have h := thm_conclusion_phase (c := 1) hcard hU hD hF hF0
    (by simpa only [card_multiQudit] using hFα0) hED hDE hD0
  unfold multiAmpMod multiAmp
  simpa only [card_multiQudit, one_pow, one_smul] using h

end MultiQuditCase

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete non-diagonal, non-Hermitian rotation matrix in $SU(2)$ on `ZMod 2`:
$U = R_y(\pi / 3) \in SU(2)$ (`U ≠ 1`, `U ≠ Uᴴ`). -/
noncomputable def witnessSU2 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (ryGate (Real.pi / 3)).submatrix (fun i : ZMod 2 ↦ i ≠ 0) (fun j : ZMod 2 ↦ j ≠ 0)

/-- Non-vacuity witness for **Theorem 1 (`thm_unitary_inv_cir_exist`)** on a non-diagonal,
non-Hermitian $SU(2)$ gate (`d = 2`, `5` oracle calls, exact state and channel inversion). -/
theorem witness_thm1_su2 :
    witnessSU2 ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ ∧
      witnessSU2 ≠ 1 ∧
      witnessSU2 ≠ witnessSU2ᴴ ∧
      ∃ C : QuditOracleCircuit (QuraCtrlAnc 2) 2 1,
        queryCount C = 5 ∧
        ∀ φ : ZMod 2 → ℂ,
          (evalCircuit C witnessSU2).submatrix (quraSplitEquiv 2).symm (quraSplitEquiv 2).symm *ᵥ
            tensorVec (quraInitAnc 2) φ =
            tensorVec (quraInitAnc 2) (witnessSU2ᴴ *ᵥ φ) := by
  let e : ZMod 2 ≃ Bool :=
    { toFun := fun i ↦ i ≠ 0
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  have hU_mem : witnessSU2 ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hry : ryGate (Real.pi / 3) * (ryGate (Real.pi / 3))ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (ryGate_mem_unitaryGroup (Real.pi / 3))
    have hsub : witnessSU2 = (ryGate (Real.pi / 3)).submatrix e e := rfl
    rw [Matrix.star_eq_conjTranspose, hsub, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ e e e, hry, Matrix.submatrix_one_equiv]
  have hdet : witnessSU2.det = 1 := by
    have h2 : witnessSU2.det =
        witnessSU2 0 0 * witnessSU2 1 1 - witnessSU2 0 1 * witnessSU2 1 0 := by
      rw [Matrix.det_apply]
      have hperm : (Finset.univ : Finset (Equiv.Perm (ZMod 2))) =
          {Equiv.refl (ZMod 2), Equiv.swap (0 : ZMod 2) 1} := by decide
      rw [hperm, Finset.sum_pair (by decide : Equiv.refl (ZMod 2) ≠ Equiv.swap (0 : ZMod 2) 1)]
      have hfin : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      simp [hfin, Equiv.Perm.sign_swap (by decide : (0 : ZMod 2) ≠ 1)]
      ring
    rw [h2]
    have h00 : witnessSU2 0 0 = (Real.cos ((Real.pi / 3) / 2) : ℂ) := by
      simp [witnessSU2]
    have h11 : witnessSU2 1 1 = (Real.cos ((Real.pi / 3) / 2) : ℂ) := by
      simp [witnessSU2]
    have h01 : witnessSU2 0 1 = -(Real.sin ((Real.pi / 3) / 2) : ℂ) := by
      simp [witnessSU2]
    have h10 : witnessSU2 1 0 = (Real.sin ((Real.pi / 3) / 2) : ℂ) := by
      simp [witnessSU2]
    rw [h00, h11, h01, h10]
    have htrig : ((Real.cos ((Real.pi / 3) / 2) : ℂ) ^ 2) +
        ((Real.sin ((Real.pi / 3) / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq ((Real.pi / 3) / 2)
    linear_combination htrig
  have hSU : witnessSU2 ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ := ⟨hU_mem, hdet⟩
  have hsin_val : Real.sin ((Real.pi / 3) / 2) = 1 / 2 := by
    have harg : (Real.pi / 3) / 2 = Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_div_six]
  have hne1 : witnessSU2 ≠ 1 := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    have hval : witnessSU2 1 0 = (1 / 2 : ℂ) := by
      simp [witnessSU2, hsin_val]
    rw [hval] at h10
    have h0 : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) 1 0 = 0 := by
      simp
    rw [h0] at h10
    norm_num at h10
  have hneH : witnessSU2 ≠ witnessSU2ᴴ := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    have hlhs : witnessSU2 1 0 = (1 / 2 : ℂ) := by simp [witnessSU2, hsin_val]
    have hrhs : witnessSU2ᴴ 1 0 = -(1 / 2 : ℂ) := by
      simp [Matrix.conjTranspose_apply, witnessSU2, hsin_val]
    rw [hlhs, hrhs] at h10
    norm_num at h10
  obtain ⟨C, hq, _, _, hSU_eval⟩ := thm_unitary_inv_cir_exist 2
  have hq5 : queryCount C = 5 := by
    rw [hq, ← queryCount_quraCircuit 2, rem_qura_queryCount_two]
  exact ⟨hSU, hne1, hneH, C, hq5, hSU_eval hSU⟩

/-- Non-vacuity witness for **Theorem 1 (`thm_unitary_inv_cir_exist`)** on a non-diagonal,
non-$SU(3)$ unitary $U = i X_3 \in U(3) \setminus SU(3)$ (`d = 3`, where `quraAlpha 3 < 1`
strictly): exact deterministic channel inversion via `Cslib.Quantum.partialTraceLeft` despite
nontrivial global phase `U.det ≠ 1`. -/
theorem witness_thm1_u3 :
    let U : Matrix (ZMod 3) (ZMod 3) ℂ := Complex.I • shiftOpPow 3 1
    U ∈ unitaryGroup (ZMod 3) ℂ ∧
      U ≠ 1 ∧
      U ≠ Uᴴ ∧
      ∃ C : QuditOracleCircuit (QuraCtrlAnc 3) 3 2,
        queryCount C = 3 * Nat.ceil (Real.pi / (2 * deltaAngle 3)) - 1 ∧
        ∀ ρ : Matrix (ZMod 3) (ZMod 3) ℂ,
          let V := (evalCircuit C U).submatrix (quraSplitEquiv 3).symm (quraSplitEquiv 3).symm
          Cslib.Quantum.partialTraceLeft
            (V * (ketBra (quraInitAnc 3) (quraInitAnc 3) ⊗ₖ ρ) * Vᴴ) = Uᴴ * ρ * U := by
  intro U
  have hX : shiftOpPow 3 1 ∈ unitaryGroup (ZMod 3) ℂ := shiftOpPow_mem_unitaryGroup 1
  have hU : U ∈ unitaryGroup (ZMod 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [U, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp hX
  have hne1 : U ≠ 1 := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [U, shiftOpPow_apply] at h10
  have hneH : U ≠ Uᴴ := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    have hlhs : U 1 0 = Complex.I := by simp [U, shiftOpPow_apply]
    have hrhs : Uᴴ 1 0 = 0 := by
      simp only [U, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, shiftOpPow_apply]
      have h02 : (0 : ZMod 3) ≠ 1 + 1 := by decide
      simp [h02]
    rw [hlhs, hrhs] at h10
    exact Complex.I_ne_zero h10
  obtain ⟨C, hq, _, hU_eval, _⟩ := thm_unitary_inv_cir_exist 3
  exact ⟨hU, hne1, hneH, C, hq, (hU_eval hU).2⟩

/-- Non-vacuity witness for **Appendix B Corollary S8 (`cor_control_gate`)** on two distinct
non-identity qubit unitaries `U 0 = X_2` and `U 1 = Z_2`. -/
theorem witness_cor_control_gate :
    let U : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ :=
      fun c ↦ if c = 0 then shiftOpPow 2 1 else clockOpPow 2 1
    U 0 ≠ U 1 ∧
      (∀ c, U c ∈ unitaryGroup (ZMod 2) ℂ) ∧
      selectGate (fun j ↦
          ampMod (statePrepMatrix (ZMod 2) 1) (statePrepMatrix (ZMod 2) (quraAlpha 2))
            (quraAlpha 2) ((quraSteps 2 : ℝ) * deltaAngle 2) (U j)) *
        (selectGate (fun j ↦ amp (statePrepMatrix (ZMod 2) 1) (U j))) ^ (quraSteps 2 - 1) *
        selectGate (fun j ↦ (1 : Matrix Bool Bool ℂ) ⊗ₖ encoder (U j)) *
        ((ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
          ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2))) ⊗ₖ
          (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) =
        ((ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
          ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2))) ⊗ₖ
          (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *
          (selectGate U)ᴴ := by
  intro U
  have hne : U 0 ≠ U 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [U, shiftOpPow_apply, clockOpPow_apply] at h00
  have hU : ∀ c, U c ∈ unitaryGroup (ZMod 2) ℂ := fun c ↦ by
    by_cases hc : c = 0
    · simp only [U, hc, ↓reduceIte]; exact shiftOpPow_mem_unitaryGroup 1
    · simp only [U, hc, ↓reduceIte]; exact clockOpPow_mem_unitaryGroup 1
  have hcard : 2 ≤ Fintype.card (ZMod 2) := by simp [ZMod.card]
  have hF : statePrepMatrix (ZMod 2) 1 ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ :=
    statePrepMatrix_mem_unitaryGroup hcard (by norm_num) (by norm_num)
  have hF0 : statePrepMatrix (ZMod 2) 1 *ᵥ zeroVec (ZMod 2 × ZMod 2) = zeroPerpVec (ZMod 2) :=
    statePrepMatrix_one_mulVec_zero hcard
  have hFα0 : statePrepMatrix (ZMod 2) (quraAlpha 2) *ᵥ zeroVec (ZMod 2 × ZMod 2) =
      (Real.sqrt (1 - quraAlpha 2 ^ 2) : ℂ) • zeroVec (ZMod 2 × ZMod 2) +
        (quraAlpha 2 : ℂ) • zeroPerpVec (ZMod 2) :=
    statePrepMatrix_mulVec_zero hcard (quraAlpha 2)
  exact ⟨hne, hU, cor_control_gate (d := 2) (by omega) hU hF hF0 hFα0⟩

/-- Non-vacuity witness for **Appendix C Lemma S9 & multi-qudit inversion** on a two-qubit
Hilbert space $\mathcal{H}_4 = \mathcal{H}_2 \otimes \mathcal{H}_2$ with non-identity unitary
$U = X_2 \otimes Z_2$. -/
theorem witness_multi_qudit_two_qubits :
    let dims : Fin 2 → ℕ := fun _ ↦ 2
    let U : Matrix (MultiQudit dims) (MultiQudit dims) ℂ :=
      multiTensorOp (dims := dims) (fun s ↦ if s = 0 then shiftOpPow 2 1 else clockOpPow 2 1)
    U ≠ 1 ∧
      U ∈ unitaryGroup (MultiQudit dims) ℂ ∧
      (multiEncoder dims U * ketTensorId (ι := MultiQudit dims)
          (zeroVec (MultiQudit dims × MultiQudit dims)) =
        (multiDecoder dims U)ᴴ * ketTensorId (ι := MultiQudit dims)
          (plusVec (MultiQudit dims × MultiQudit dims))) ∧
      (multiAmpMod dims (statePrepMatrix (MultiQudit dims) 1)
          (statePrepMatrix (MultiQudit dims) (quraAlpha 4))
          (quraAlpha 4) ((quraSteps 4 : ℝ) * deltaAngle 4) U *
        (multiAmp dims (statePrepMatrix (MultiQudit dims) 1) U) ^ (quraSteps 4 - 1) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ multiEncoder dims U) *
        (ketTensorId (ι := (MultiQudit dims × MultiQudit dims) × MultiQudit dims) (ketBool false) *
          ketTensorId (ι := MultiQudit dims) (zeroVec (MultiQudit dims × MultiQudit dims))) =
        ketTensorId (ι := (MultiQudit dims × MultiQudit dims) × MultiQudit dims) (ketBool false) *
          (ketTensorId (ι := MultiQudit dims) (zeroVec (MultiQudit dims × MultiQudit dims)) *
            Uᴴ)) := by
  intro dims U
  have hprod : (∏ s : Fin 2, dims s) = 4 := by decide
  have hU_mem : U ∈ unitaryGroup (MultiQudit dims) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [U, multiTensorOp_conjTranspose, multiTensorOp_mul]
    ext a b
    rw [multiTensorOp_apply, Matrix.one_apply]
    have hmul : ∀ s : Fin 2,
        ((if s = 0 then shiftOpPow 2 1 else clockOpPow 2 1) :
            Matrix (ZMod (dims s)) (ZMod (dims s)) ℂ) *
          ((if s = 0 then shiftOpPow 2 1 else clockOpPow 2 1) :
            Matrix (ZMod (dims s)) (ZMod (dims s)) ℂ)ᴴ =
        1 := fun s ↦ by
      fin_cases s
      · simpa [dims, Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (shiftOpPow_mem_unitaryGroup (d := 2) 1)
      · simpa [dims, Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (clockOpPow_mem_unitaryGroup (d := 2) 1)
    simp_rw [hmul]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      have hex : ∃ s : Fin 2, a s ≠ b s := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      simp [hs₀]
  have hne1 : U ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h (0 : MultiQudit dims)) (0 : MultiQudit dims)
    have hlhs : U 0 0 = 0 := by
      simp only [U, multiTensorOp_apply, Fin.prod_univ_two, ↓reduceIte, shiftOpPow_apply,
        Pi.zero_apply, zero_add, zero_ne_one, zero_mul]
    rw [hlhs, Matrix.one_apply_eq] at h00
    exact zero_ne_one h00
  have hcard : 2 ≤ Fintype.card (MultiQudit dims) := by
    rw [card_multiQudit, hprod]; omega
  have hF : statePrepMatrix (MultiQudit dims) 1 ∈
      unitaryGroup (MultiQudit dims × MultiQudit dims) ℂ :=
    statePrepMatrix_mem_unitaryGroup hcard (by norm_num) (by norm_num)
  have hF0 : statePrepMatrix (MultiQudit dims) 1 *ᵥ zeroVec (MultiQudit dims × MultiQudit dims) =
      zeroPerpVec (MultiQudit dims) :=
    statePrepMatrix_one_mulVec_zero hcard
  have hFα0 : statePrepMatrix (MultiQudit dims) (quraAlpha 4) *ᵥ
      zeroVec (MultiQudit dims × MultiQudit dims) =
      (Real.sqrt (1 - quraAlpha 4 ^ 2) : ℂ) • zeroVec (MultiQudit dims × MultiQudit dims) +
        (quraAlpha 4 : ℂ) • zeroPerpVec (MultiQudit dims) :=
    statePrepMatrix_mulVec_zero hcard (quraAlpha 4)
  have hconc := thm_multi_qudit_conclusion dims (by rw [hprod]; omega) hU_mem hF hF0
    (by simpa only [hprod] using hFα0)
  simp only [hprod] at hconc
  exact ⟨hne1, hU_mem, (lem_multi_qudit_dual_relations dims U).1, hconc⟩

end NonVacuityWitnesses

end Papers.arxiv_2403_04704
