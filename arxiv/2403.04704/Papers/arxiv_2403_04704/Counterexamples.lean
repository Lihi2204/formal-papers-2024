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

public import Papers.arxiv_2403_04704.Amplifier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization-Note Counterexamples for Lemma S6

This module provides compiling witnesses under standard Lean axioms for the two Case-1
statement-level repairs to Lemma S6 (`\label{lem:mod}`, `main.tex:1094-1115`) documented in
`Papers/arxiv_2403_04704/README.md`:

1. The literal parenthesization of $G_\alpha''$ at `main.tex:1102`,
   `((Z · (R_y(t) - 𝟙)) ⊗ |0⟩⟨0| + 𝟙) · (|1⟩⟨1| ⊗ F† + |0⟩⟨0| ⊗ 𝟙)`, is non-unitary whenever
   $\cos(t/2) \ne 1$ and falsifies the stated Lemma S6 transition at $d = 2, U = \mathbbm{1},
   \theta = \pi/4, \alpha = 0$.
2. Even with the repaired unitary parenthesization of $G_\alpha''$, the single-argument formula
   $t = -2 \arctan\bigl(1 / (\tan\theta \sqrt{1-\alpha^2})\bigr)$ at `main.tex:1105` flips the
   output sign on $\theta \in (\pi, 2\pi)$ (explicitly witnessed at the nonsingular point
   $d = 2, U = \mathbbm{1}, \theta = 5\pi/4, \alpha = 0$ where $\tan\theta \sqrt{1-\alpha^2} = 1$).

## Main definitions

* `Papers.arxiv_2403_04704.literalGateGDoublePrime`: the literal gate $G_\alpha''$ as printed at
  `main.tex:1102`.
* `Papers.arxiv_2403_04704.literalAmpMod`: the tunable amplifier $\mathcal{A}_{\alpha,\theta}(U)$
  built from `literalGateGDoublePrime`.

## Main results

* `Papers.arxiv_2403_04704.literalGateGDoublePrime_not_unitary`: `literalGateGDoublePrime F t` is
  not unitary whenever $F$ is unitary and $\cos(t/2) \ne 1$.
* `Papers.arxiv_2403_04704.literal_lem_mod_parenthesization_counterexample`: refutation of the
  literal parenthesization of Lemma S6 under all standing hypotheses at $d = 2, U = \mathbbm{1},
  \theta = \pi/4, \alpha = 0$.
* `Papers.arxiv_2403_04704.literal_lem_mod_arctan_sign_counterexample`: refutation of the
  single-argument `arctan` angle formula of Lemma S6 under all standing hypotheses at $d = 2,
  U = \mathbbm{1}, \theta = 5\pi/4, \alpha = 0$.
-/

namespace Papers.arxiv_2403_04704

open Matrix
open scoped Matrix ComplexOrder Kronecker

public section

section LiteralLemmaS6

variable {G : Type*} [Fintype G] [Zero G] [DecidableEq G]

/-- Literal printed form of $G_\alpha''$ at `main.tex:1102`:
`((Z · (R_y(t) - 𝟙)) ⊗ |0⟩⟨0| + 𝟙) · (|1⟩⟨1| ⊗ F† + |0⟩⟨0| ⊗ 𝟙)`. -/
noncomputable def literalGateGDoublePrime (F : Matrix (G × G) (G × G) ℂ) (t : ℝ) :
    Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ :=
  ((Cslib.Quantum.pauliZ * (ryGate t - 1)) ⊗ₖ
      ketBra (zeroVec (G × G)) (zeroVec (G × G)) + 1) *
    ctrlGateOnOne Fᴴ

/-- Literal printed form of $\mathcal{A}_{\alpha,\theta}(U)$ using `literalGateGDoublePrime`. -/
noncomputable def literalAmpMod (F Fα : Matrix (G × G) (G × G) ℂ) (t : ℝ)
    (E D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    Matrix (Bool × ((G × G) × G)) (Bool × ((G × G) × G)) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
    liftLeft (literalGateGDoublePrime F t) *
    (Cslib.Quantum.pauliX ⊗ₖ D) *
    liftLeft (gateGPrime Fα)

private theorem literalGateGDoublePrime_eq_add
    (F : Matrix (G × G) (G × G) ℂ) (t : ℝ) :
    literalGateGDoublePrime F t =
      gateGDoublePrime F t +
        ((2 : ℂ) • (projBool true ⊗ₖ ketBra (zeroVec (G × G)) (zeroVec (G × G)))) *
          ctrlGateOnOne Fᴴ := by
  unfold literalGateGDoublePrime
  rw [gateGDoublePrime_eq_mul, ctrlQubitOnZero_eq_sub_add_one, ← Matrix.add_mul]
  congr 1
  ext ⟨b₁, p₁⟩ ⟨b₂, p₂⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.mul_apply, Fintype.sum_bool, smul_eq_mul]
  cases b₁ <;> cases b₂ <;> by_cases h1 : p₁ = 0 <;> by_cases h2 : p₂ = 0 <;>
    simp [h1, h2]
  ring

/-- The literal `main.tex:1102` expression `literalGateGDoublePrime F t` fails to be unitary
whenever $F$ is unitary and $\cos(t / 2) \ne 1$. -/
theorem literalGateGDoublePrime_not_unitary
    {F : Matrix (G × G) (G × G) ℂ} (hF : F ∈ unitaryGroup (G × G) ℂ)
    {t : ℝ} (ht : Real.cos (t / 2) ≠ 1) :
    literalGateGDoublePrime F t ∉ unitaryGroup (Bool × (G × G)) ℂ := by
  intro hmem
  set M : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ :=
    (Cslib.Quantum.pauliZ * (ryGate t - 1)) ⊗ₖ
      ketBra (zeroVec (G × G)) (zeroVec (G × G)) + 1
  have hC : ctrlGateOnOne F ∈ unitaryGroup (Bool × (G × G)) ℂ :=
    ctrlGateOnOne_mem_unitaryGroup hF
  have hM_eq : M = literalGateGDoublePrime F t * ctrlGateOnOne F := by
    unfold literalGateGDoublePrime
    rw [Matrix.mul_assoc]
    have hCC : ctrlGateOnOne Fᴴ * ctrlGateOnOne F = 1 := by
      rw [← ctrlGateOnOne_conjTranspose, ← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hC
    rw [hCC, Matrix.mul_one]
  have hM_mem : M ∈ unitaryGroup (Bool × (G × G)) ℂ := by
    rw [hM_eq]
    exact mul_mem hmem hC
  have hMM : (Mᴴ * M) (true, (0 : G × G)) (true, (0 : G × G)) = 1 := by
    have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hM_mem)
      (true, (0 : G × G))) (true, (0 : G × G))
    simpa [Matrix.star_eq_conjTranspose] using h
  have hentry : ∀ b : Bool, ∀ p : G × G,
      M (b, p) (true, (0 : G × G)) =
        if p = (0 : G × G) then
          if b then ((2 - Real.cos (t / 2) : ℝ) : ℂ) else ((-Real.sin (t / 2) : ℝ) : ℂ)
        else 0 := by
    intro b p
    simp only [M, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ketBra_apply, zeroVec_apply, Prod.mk.injEq]
    by_cases hp : p = (0 : G × G)
    · subst hp
      cases b
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]; ring
    · simp [hp]
  have hdiag : (Mᴴ * M) (true, (0 : G × G)) (true, (0 : G × G)) =
      ((5 - 4 * Real.cos (t / 2) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, hentry]
    rw [Fintype.sum_bool]
    have hsum1 :
        ∑ p : G × G,
          star (if p = (0 : G × G) then ((2 - Real.cos (t / 2) : ℝ) : ℂ) else 0) *
            (if p = (0 : G × G) then ((2 - Real.cos (t / 2) : ℝ) : ℂ) else 0) =
        (((2 - Real.cos (t / 2)) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single (0 : G × G)]
      · simp only [↓reduceIte]
        rw [Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 :
        ∑ p : G × G,
          star (if p = (0 : G × G) then ((-Real.sin (t / 2) : ℝ) : ℂ) else 0) *
            (if p = (0 : G × G) then ((-Real.sin (t / 2) : ℝ) : ℂ) else 0) =
        ((Real.sin (t / 2) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single (0 : G × G)]
      · simp only [↓reduceIte]
        rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, neg_sq]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hsum1, hsum2, ← Complex.ofReal_add]
    congr 1
    have hsc : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  rw [hdiag] at hMM
  have hre := congr_arg Complex.re hMM
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  exact ht (by linarith)

/-- Helper computing the state right before `ctrlQubitOnZero` at `α = 0` for any angle `θ`. -/
private theorem pre_qubit_rotation_at_alpha_zero (θ : ℝ) :
    liftLeft (ctrlGateOnOne (statePrepMatrix (ZMod 2) 1)ᴴ) *
      ((Cslib.Quantum.pauliX ⊗ₖ selectDecoder (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *
        (liftLeft (gateGPrime (statePrepMatrix (ZMod 2) 0)) *
          ((Real.sin θ : ℂ) • psiZero (1 : Matrix (ZMod 2) (ZMod 2) ℂ) +
            (Real.cos θ : ℂ) • psiPerp (1 : Matrix (ZMod 2) (ZMod 2) ℂ)))) =
      ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2)
        ((Real.sin θ : ℂ) • ketBool false + (Real.cos θ : ℂ) • ketBool true) *
        ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)) := by
  have hG2 : 2 ≤ Fintype.card (ZMod 2) := by simp [ZMod.card]
  have hG1 : 1 ≤ Fintype.card (ZMod 2) := by omega
  have hU : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ∈ unitaryGroup (ZMod 2) ℂ := one_mem _
  have hD : selectDecoder (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ∈
      unitaryGroup ((ZMod 2 × ZMod 2) × ZMod 2) ℂ :=
    selectDecoder_mem_unitaryGroup hU
  have hD0 := selectDecoder_conjTranspose_zero (1 : Matrix (ZMod 2) (ZMod 2) ℂ)
  have hD0' := decoder_mul_ketTensorId_zero hU hD hD0
  have hDD : selectDecoder (1 : Matrix (ZMod 2) (ZMod 2) ℂ) *
      (selectDecoder (1 : Matrix (ZMod 2) (ZMod 2) ℂ))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hD
  have hF : statePrepMatrix (ZMod 2) 1 ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ :=
    statePrepMatrix_mem_unitaryGroup hG2 (by norm_num) (by norm_num)
  have hF0 : statePrepMatrix (ZMod 2) 1 *ᵥ zeroVec (ZMod 2 × ZMod 2) = zeroPerpVec (ZMod 2) :=
    statePrepMatrix_one_mulVec_zero hG2
  have hFstar0 :
      (statePrepMatrix (ZMod 2) 1)ᴴ *ᵥ zeroPerpVec (ZMod 2) = zeroVec (ZMod 2 × ZMod 2) := by
    rw [← hF0, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hF, Matrix.one_mulVec]
  have hF00 : statePrepMatrix (ZMod 2) 0 *ᵥ zeroVec (ZMod 2 × ZMod 2) =
      zeroVec (ZMod 2 × ZMod 2) := by
    simpa using statePrepMatrix_mulVec_zero hG2 0
  have hstep1 :
      liftLeft (gateGPrime (statePrepMatrix (ZMod 2) 0)) *
        ((Real.sin θ : ℂ) • psiZero (1 : Matrix (ZMod 2) (ZMod 2) ℂ) +
          (Real.cos θ : ℂ) • psiPerp (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) =
      (Real.sin θ : ℂ) •
        (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool true) *
          ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2))) +
      (Real.cos θ : ℂ) •
        (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
          ((selectDecoder (1 : Matrix (ZMod 2) (ZMod 2) ℂ))ᴴ *
            ketTensorId (ι := ZMod 2) (zeroPerpVec (ZMod 2)))) := by
    rw [gateGPrime_eq_mul, psiZero_eq, psiPerp_eq, Matrix.conjTranspose_one,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, liftLeft_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, liftLeft_ctrlQubitOnZero_mul_ket0, pauliX_mulVec_ketBool_false,
      liftLeft_ctrlGateOnOne_mul_true, ← Matrix.mul_assoc (statePrepMatrix (ZMod 2) 0 ⊗ₖ _),
      kronecker_one_mul_ketTensorId, hF00, Matrix.mul_one,
      liftLeft_ctrlQubitOnZero_mul_orth _ _ _
        (decoder_conjTranspose_mul_zeroPerp_zero_row hG1 hU hD hD0),
      liftLeft_ctrlGateOnOne_mul_false]
  rw [hstep1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, kronecker_mul_ketTensorId_mul,
    kronecker_mul_ketTensorId_mul, pauliX_mulVec_ketBool_true, pauliX_mulVec_ketBool_false,
    hD0', Matrix.mul_one, ← Matrix.mul_assoc (selectDecoder (1 : Matrix (ZMod 2) (ZMod 2) ℂ)),
    hDD, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    liftLeft_ctrlGateOnOne_mul_false, liftLeft_ctrlGateOnOne_mul_true,
    kronecker_one_mul_ketTensorId, hFstar0, ketTensorId_add, ketTensorId_smul, ketTensorId_smul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

/-- **Formalization-note witness 1 (`main.tex:1102`)**: under all standing hypotheses of Lemma S6
at $d = 2, U = \mathbbm{1}, \theta = \pi/4 \in [0, 2\pi), \alpha = 0 \in [0, 1]$ (where the
angle formula $t = -2\arctan(1/(\tan\theta\sqrt{1-\alpha^2})) = -\pi/2$ is nonsingular), the
literal parenthesization `literalGateGDoublePrime` is non-unitary and `literalAmpMod` does not
satisfy the Lemma S6 equation. -/
theorem literal_lem_mod_parenthesization_counterexample :
    let U : Matrix (ZMod 2) (ZMod 2) ℂ := 1
    let F : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ := statePrepMatrix (ZMod 2) 1
    let Fα : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ := statePrepMatrix (ZMod 2) 0
    let θ : ℝ := Real.pi / 4
    let α : ℝ := 0
    let t : ℝ := -2 * Real.arctan (1 / (Real.tan θ * Real.sqrt (1 - α ^ 2)))
    U ∈ unitaryGroup (ZMod 2) ℂ ∧
      (0 ≤ θ ∧ θ < 2 * Real.pi) ∧
      (0 ≤ α ∧ α ≤ 1) ∧
      (F ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ ∧
        F *ᵥ zeroVec (ZMod 2 × ZMod 2) = zeroPerpVec (ZMod 2)) ∧
      (Fα ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ ∧
        Fα *ᵥ zeroVec (ZMod 2 × ZMod 2) =
          (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (ZMod 2 × ZMod 2) +
            (α : ℂ) • zeroPerpVec (ZMod 2)) ∧
      literalGateGDoublePrime F t ∉ unitaryGroup (Bool × (ZMod 2 × ZMod 2)) ℂ ∧
      literalAmpMod F Fα t (encoder U) (selectDecoder U) *
          ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U) ≠
        (Real.sin (Real.arcsin (α * Real.sin θ) + deltaAngle 2) : ℂ) • psiZero U +
          (Real.cos (Real.arcsin (α * Real.sin θ) + deltaAngle 2) : ℂ) • psiPerp U := by
  intro U F Fα θ α t
  have hG2 : 2 ≤ Fintype.card (ZMod 2) := by simp [ZMod.card]
  have hU : U ∈ unitaryGroup (ZMod 2) ℂ := one_mem _
  have hF : F ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ :=
    statePrepMatrix_mem_unitaryGroup hG2 (by norm_num) (by norm_num)
  have hF0 : F *ᵥ zeroVec (ZMod 2 × ZMod 2) = zeroPerpVec (ZMod 2) :=
    statePrepMatrix_one_mulVec_zero hG2
  have hFα : Fα ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ :=
    statePrepMatrix_mem_unitaryGroup hG2 (by norm_num) (by norm_num)
  have hFα0 : Fα *ᵥ zeroVec (ZMod 2 × ZMod 2) =
      (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (ZMod 2 × ZMod 2) +
        (α : ℂ) • zeroPerpVec (ZMod 2) :=
    statePrepMatrix_mulVec_zero hG2 α
  have ht_val : t = -(Real.pi / 2) := by
    simp only [t, θ, α, Real.tan_pi_div_four]
    norm_num [Real.arctan_one]
    ring
  have hcos_ne : Real.cos (t / 2) ≠ 1 := by
    rw [ht_val]
    have hdiv : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
    rw [hdiv, Real.cos_neg, Real.cos_pi_div_four]
    intro h
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [h]
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  refine ⟨hU, ⟨by simp only [θ]; positivity, by simp only [θ]; linarith [Real.pi_pos]⟩,
    ⟨by norm_num, by norm_num⟩, ⟨hF, hF0⟩, ⟨hFα, hFα0⟩,
    literalGateGDoublePrime_not_unitary hF hcos_ne, ?_⟩
  intro heq
  have hrep := lem_mod_paper_arctan (d := 2) (by omega) hU hF hF0
    (α := α) (θ := θ) (by norm_num) (by norm_num) (by simp only [θ]; positivity)
    (by simp only [θ]; linarith [Real.pi_pos]) (by simp only [θ]; linarith [Real.pi_pos]) hFα0
  have hdiff :
      (literalAmpMod F Fα t (encoder U) (selectDecoder U) -
        ampModOp F Fα t (encoder U) (selectDecoder U)) *
        ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U) = 0 := by
    rw [Matrix.sub_mul, heq, hrep, sub_self]
  have hsub_op :
      literalAmpMod F Fα t (encoder U) (selectDecoder U) -
        ampModOp F Fα t (encoder U) (selectDecoder U) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
        liftLeft (((2 : ℂ) •
          (projBool true ⊗ₖ ketBra (zeroVec (ZMod 2 × ZMod 2)) (zeroVec (ZMod 2 × ZMod 2)))) *
          ctrlGateOnOne Fᴴ) *
        (Cslib.Quantum.pauliX ⊗ₖ selectDecoder U) *
        liftLeft (gateGPrime Fα) := by
    unfold literalAmpMod
    rw [ampModOp_eq_mul, literalGateGDoublePrime_eq_add, liftLeft_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, add_sub_cancel_left]
  rw [hsub_op] at hdiff
  have hmid := pre_qubit_rotation_at_alpha_zero θ
  have hstep :
      liftLeft (((2 : ℂ) •
          (projBool true ⊗ₖ ketBra (zeroVec (ZMod 2 × ZMod 2)) (zeroVec (ZMod 2 × ZMod 2)))) *
          ctrlGateOnOne Fᴴ) *
        ((Cslib.Quantum.pauliX ⊗ₖ selectDecoder U) *
          (liftLeft (gateGPrime Fα) *
            ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U))) =
      (2 * Real.cos θ : ℂ) •
        (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool true) *
          ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2))) := by
    rw [liftLeft_mul, Matrix.mul_assoc, hmid]
    have hsmul :
        liftLeft ((2 : ℂ) •
          (projBool true ⊗ₖ ketBra (zeroVec (ZMod 2 × ZMod 2)) (zeroVec (ZMod 2 × ZMod 2)))) =
        (2 : ℂ) • (projBool true ⊗ₖ
          (ketBra (zeroVec (ZMod 2 × ZMod 2)) (zeroVec (ZMod 2 × ZMod 2)) ⊗ₖ
            (1 : Matrix (ZMod 2) (ZMod 2) ℂ))) := by
      ext ⟨b₁, p₁, i₁⟩ ⟨b₂, p₂, i₂⟩
      simp [liftLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [hsmul, Matrix.smul_mul, kronecker_mul_ketTensorId_mul, kronecker_one_mul_ketTensorId,
      ketBra_mulVec, star_zeroVec_dot_zeroVec, one_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, projBool_mulVec_true_false, projBool_mulVec_self, smul_zero, zero_add,
      ketTensorId_smul, Matrix.smul_mul, smul_smul]
  have hzero :
      (2 * Real.cos θ : ℂ) •
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
          (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool true) *
            ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)))) = 0 := by
    simpa only [Matrix.mul_assoc, hstep, Matrix.mul_smul] using hdiff
  have hcos_ne0 : (2 * Real.cos θ : ℂ) ≠ 0 := by
    have hpos : 0 < 2 * Real.cos θ := by
      simp only [θ, Real.cos_pi_div_four]
      positivity
    exact_mod_cast hpos.ne'
  have hzero' :
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
        (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool true) *
          ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2))) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left hcos_ne0
  have hE_unit : ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) ∈
      unitaryGroup (Bool × ((ZMod 2 × ZMod 2) × ZMod 2)) ℂ :=
    kronecker_mem_unitaryGroup (one_mem _) (encoder_mem_unitaryGroup hU)
  have hket_zero :
      ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool true) *
        ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)) = 0 := by
    have h := congr_arg (((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U)ᴴ * ·) hzero'
    rw [Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hE_unit, Matrix.one_mul] at h
    exact h
  have h10 := congr_fun (congr_fun hket_zero (true, ((0, 0), 0))) 0
  simp [Matrix.mul_apply] at h10

/-- **Formalization-note witness 2 (`main.tex:1095, 1105`)**: even with the repaired unitary
parenthesization `gateGDoublePrime`, the single-argument angle formula
$t = -2\arctan\bigl(1 / (\tan\theta \sqrt{1 - \alpha^2})\bigr)$ fails at the nonsingular
point $d = 2, U = \mathbbm{1}, \theta = 5\pi/4 \in [0, 2\pi), \alpha = 0 \in [0, 1]$ (where
$\tan\theta \sqrt{1-\alpha^2} = 1 \ne 0$), producing the exact negative of the claimed state. -/
theorem literal_lem_mod_arctan_sign_counterexample :
    let U : Matrix (ZMod 2) (ZMod 2) ℂ := 1
    let F : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ := statePrepMatrix (ZMod 2) 1
    let Fα : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ := statePrepMatrix (ZMod 2) 0
    let θ : ℝ := 5 * Real.pi / 4
    let α : ℝ := 0
    let t : ℝ := -2 * Real.arctan (1 / (Real.tan θ * Real.sqrt (1 - α ^ 2)))
    U ∈ unitaryGroup (ZMod 2) ℂ ∧
      (0 ≤ θ ∧ θ < 2 * Real.pi) ∧
      (0 ≤ α ∧ α ≤ 1) ∧
      Real.tan θ * Real.sqrt (1 - α ^ 2) ≠ 0 ∧
      (F ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ ∧
        F *ᵥ zeroVec (ZMod 2 × ZMod 2) = zeroPerpVec (ZMod 2)) ∧
      (Fα ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ ∧
        Fα *ᵥ zeroVec (ZMod 2 × ZMod 2) =
          (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (ZMod 2 × ZMod 2) +
            (α : ℂ) • zeroPerpVec (ZMod 2)) ∧
      ampModOp F Fα t (encoder U) (selectDecoder U) *
          ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U) ≠
        (Real.sin (Real.arcsin (α * Real.sin θ) + deltaAngle 2) : ℂ) • psiZero U +
          (Real.cos (Real.arcsin (α * Real.sin θ) + deltaAngle 2) : ℂ) • psiPerp U := by
  intro U F Fα θ α t
  have hG2 : 2 ≤ Fintype.card (ZMod 2) := by simp [ZMod.card]
  have hU : U ∈ unitaryGroup (ZMod 2) ℂ := one_mem _
  have hF : F ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ :=
    statePrepMatrix_mem_unitaryGroup hG2 (by norm_num) (by norm_num)
  have hF0 : F *ᵥ zeroVec (ZMod 2 × ZMod 2) = zeroPerpVec (ZMod 2) :=
    statePrepMatrix_one_mulVec_zero hG2
  have hFα : Fα ∈ unitaryGroup (ZMod 2 × ZMod 2) ℂ :=
    statePrepMatrix_mem_unitaryGroup hG2 (by norm_num) (by norm_num)
  have hFα0 : Fα *ᵥ zeroVec (ZMod 2 × ZMod 2) =
      (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (ZMod 2 × ZMod 2) +
        (α : ℂ) • zeroPerpVec (ZMod 2) :=
    statePrepMatrix_mulVec_zero hG2 α
  have hθ_eq : θ = Real.pi / 4 + Real.pi := by simp only [θ]; ring
  have htan : Real.tan θ = 1 := by
    rw [hθ_eq, Real.tan_add_pi, Real.tan_pi_div_four]
  have hdenom : Real.tan θ * Real.sqrt (1 - α ^ 2) = 1 := by
    rw [htan]; norm_num [α]
  have ht_val : t = -(Real.pi / 2) := by
    simp only [t, hdenom]
    norm_num [Real.arctan_one]
    ring
  refine ⟨hU, ⟨by simp only [θ]; positivity, by simp only [θ]; linarith [Real.pi_pos]⟩,
    ⟨by norm_num, by norm_num⟩, by rw [hdenom]; norm_num, ⟨hF, hF0⟩, ⟨hFα, hFα0⟩, ?_⟩
  intro heq
  have hsinθ : Real.sin θ = -(Real.sqrt 2 / 2) := by
    rw [hθ_eq, Real.sin_add_pi, Real.sin_pi_div_four]
  have hcosθ : Real.cos θ = -(Real.sqrt 2 / 2) := by
    rw [hθ_eq, Real.cos_add_pi, Real.cos_pi_div_four]
  have hrot :
      (Cslib.Quantum.pauliZ * ryGate t) *ᵥ
        ((Real.sin θ : ℂ) • ketBool false + (Real.cos θ : ℂ) • ketBool true) =
      (-1 : ℂ) • ketBool false := by
    rw [ht_val]
    have hhalf : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
    ext b
    rw [← Matrix.mulVec_mulVec, Cslib.Quantum.pauliZ_mulVec]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct,
        Fintype.sum_bool, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ryGate_apply_ff,
        ryGate_apply_ft, ketBool_apply, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add,
        hhalf, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
        hsinθ, hcosθ]
      push_cast
      have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linear_combination -(1 / 2 : ℂ) * hsq
    · simp only [↓reduceIte, neg_mul, one_mul, Matrix.mulVec, dotProduct, Fintype.sum_bool,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ryGate_apply_tf, ryGate_apply_tt,
        ketBool_apply, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero,
        zero_add, hhalf, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
        hsinθ, hcosθ]
      push_cast
      ring
  have hmid := pre_qubit_rotation_at_alpha_zero θ
  have hlhs :
      ampModOp F Fα t (encoder U) (selectDecoder U) *
        ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U) =
      -(((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
        (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
          ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)))) := by
    calc
      ampModOp F Fα t (encoder U) (selectDecoder U) *
          ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U)
          = ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
              (liftLeft (ctrlQubitOnZero (ZMod 2) (Cslib.Quantum.pauliZ * ryGate t)) *
                (liftLeft (ctrlGateOnOne Fᴴ) *
                  ((Cslib.Quantum.pauliX ⊗ₖ selectDecoder U) *
                    (liftLeft (gateGPrime Fα) *
                      ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U))))) := by
            rw [ampModOp_eq_mul, gateGDoublePrime_eq_mul, liftLeft_mul]
            simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
            (liftLeft (ctrlQubitOnZero (ZMod 2) (Cslib.Quantum.pauliZ * ryGate t)) *
              (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2)
                ((Real.sin θ : ℂ) • ketBool false + (Real.cos θ : ℂ) • ketBool true) *
                (ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)) *
                  (1 : Matrix (ZMod 2) (ZMod 2) ℂ)))) := by
            rw [hmid, Matrix.mul_one]
      _ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
            (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) ((-1 : ℂ) • ketBool false) *
              ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2))) := by
            rw [liftLeft_ctrlQubitOnZero_mul_ket0, hrot, Matrix.mul_one]
      _ = -(((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
            (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
              ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)))) := by
            rw [ketTensorId_smul, Matrix.smul_mul, Matrix.mul_smul, neg_one_smul]
  have hrhs :
      (Real.sin (Real.arcsin (α * Real.sin θ) + deltaAngle 2) : ℂ) • psiZero U +
        (Real.cos (Real.arcsin (α * Real.sin θ) + deltaAngle 2) : ℂ) • psiPerp U =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
        (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
          ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2))) := by
    have h1 := cor_amp_pow (d := 2) (by omega) hU hF hF0 (m := 1) le_rfl
    simp only [α, zero_mul, Real.arcsin_zero, zero_add, Nat.sub_self, pow_zero, Matrix.one_mul,
      Nat.cast_one, one_mul] at h1 ⊢
    exact h1.symm
  rw [hlhs, hrhs] at heq
  set W := ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
    (ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
      ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)))
  have hW_zero : W = 0 := by
    have h2 : (2 : ℂ) • W = 0 := by
      have hadd : W + W = 0 := by
        calc
          W + W = -W + W := by rw [heq]
          _ = 0 := neg_add_cancel W
      simpa [two_smul] using hadd
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hE_unit : ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) ∈
      unitaryGroup (Bool × ((ZMod 2 × ZMod 2) × ZMod 2)) ℂ :=
    kronecker_mem_unitaryGroup (one_mem _) (encoder_mem_unitaryGroup hU)
  have hket_zero :
      ketTensorId (ι := (ZMod 2 × ZMod 2) × ZMod 2) (ketBool false) *
        ketTensorId (ι := ZMod 2) (zeroVec (ZMod 2 × ZMod 2)) = 0 := by
    have h := congr_arg (((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U)ᴴ * ·) hW_zero
    rw [Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hE_unit, Matrix.one_mul] at h
    exact h
  have h10 := congr_fun (congr_fun hket_zero (false, ((0, 0), 0))) 0
  simp [Matrix.mul_apply] at h10

end LiteralLemmaS6

end

end Papers.arxiv_2403_04704
