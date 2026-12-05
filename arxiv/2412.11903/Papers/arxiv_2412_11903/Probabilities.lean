module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Vankov Iliev, "On the Protection
   Against Noise for Measurement-Based Quantum Computation", arXiv:2412.11903 (v1),
   https://arxiv.org/abs/2412.11903. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2412_11903.BipartiteFrame

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sample Space $S(\psi;\mathcal{A},\mathcal{B})$ and Bell-State Joint Probabilities

This module formalizes Subsections 2.1 (`\label{5.1}`) and 2.2 (`\label{5.5}`) of Valentin Vankov
Iliev, *On the Protection Against Noise for Measurement-Based Quantum Computation*
(`arXiv:2412.11903v1`):

1. The finite sample space $S(\psi;\mathcal{A},\mathcal{B})$ with outcomes indexed by
   $(k, \ell) \in \mathbb{Z}_2 \times \mathbb{Z}_2$ (corresponding to the orthonormal frame
   $u_{\mu,\eta} u_{\nu,\zeta}$), Born probability assignment
   $p_{k,\ell} = |\langle u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)} \mid \psi \rangle|^2$
   (`jointOutcomeProb`), canonical `PMF (ZMod 2 × ZMod 2)` (`jointOutcomePMF`), random variables
   $\mathcal{A}_{\mu,\eta}, \mathcal{B}_{\nu,\zeta}$ (`obsARV`, `obsBRV`), and marginal
   probabilities (`leftMarginalProb`, `rightMarginalProb`).
2. **Proposition 2.1.1** (`\label{5.1.1}`, `jointOutcomeProb_symm_iff_marginals_eq`): equivalence
   between $p_{0,0} = p_{1,1} \land p_{0,1} = p_{1,0}$ and equality of all marginal probabilities
   $\pr(\mathcal{A}_{\mu,\eta} = \lambda_k) = \pr(\mathcal{B}_{\nu,\zeta} = \lambda_\ell)$.
3. **Theorem 2.1.2** (`\label{5.1.5}`, `jointOutcomeProb_bellState`): explicit trigonometric
   expansion of $p_{k,\ell}$ when $\psi = \psi_{s,t}$ is a Bell state.
4. **Theorem 2.2.1** (`\label{5.5.1}`, `bellState_leftMarginalProb_eq_half`,
   `bellState_rightMarginalProb_eq_half`, `jointOutcomeProb_bellState_diag`,
   `jointOutcomeProb_bellState_offDiag`): uniform marginals $\frac{1}{2}$ and closed-form
   expressions for $p_{0,0} = p_{1,1}$ and $p_{0,1} = p_{1,0}$ in terms of
   $\frac{\mu + (-1)^s \nu}{2}$, $\frac{\eta + (-1)^t \zeta}{2}$, and
   $P(\frac{\mu}{2}, \frac{\nu}{2})$.

## Main declarations

- `Papers.arxiv_2412_11903.jointOutcomeProb`,
  `Papers.arxiv_2412_11903.jointOutcomePMF`,
  `Papers.arxiv_2412_11903.obsARV`, `Papers.arxiv_2412_11903.obsBRV`,
  `Papers.arxiv_2412_11903.leftMarginalProb`, `Papers.arxiv_2412_11903.rightMarginalProb`:
  sample space $S(\psi;\mathcal{A},\mathcal{B})$ and marginal distributions.
- `Papers.arxiv_2412_11903.jointOutcomeProb_symm_iff_marginals_eq`:
  Proposition 2.1.1 (`\label{5.1.1}`).
- `Papers.arxiv_2412_11903.jointOutcomeProb_bellState`:
  Theorem 2.1.2 (`\label{5.1.5}`).
- `Papers.arxiv_2412_11903.bellState_leftMarginalProb_eq_half`,
  `Papers.arxiv_2412_11903.bellState_rightMarginalProb_eq_half`,
  `Papers.arxiv_2412_11903.jointOutcomeProb_bellState_diag`,
  `Papers.arxiv_2412_11903.jointOutcomeProb_bellState_offDiag`:
  Theorem 2.2.1 (`\label{5.5.1}`).

## Source correspondence

- `main.tex` (`arXiv:2412.11903v1`, `\label{5.1}`, `\label{5.5}`):
  - Sample space $S(\psi;\mathcal{A},\mathcal{B})$ and marginals: `jointOutcomeProb`,
    `jointOutcomePMF`, `obsARV`, `obsBRV`, `leftMarginalProb`, `rightMarginalProb`
  - Proposition 2.1.1 (`\label{5.1.1}`): `jointOutcomeProb_symm_iff_marginals_eq`
  - Theorem 2.1.2 (`\label{5.1.5}`): `jointOutcomeProb_bellState`
  - Theorem 2.2.1 (`\label{5.5.1}`): `bellState_leftMarginalProb_eq_half`,
    `bellState_rightMarginalProb_eq_half`, `jointOutcomeProb_bellState_diag`,
    `jointOutcomeProb_bellState_offDiag`
-/

@[expose] public section

open Complex Matrix
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2412_11903

private lemma zmod_two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ k : ZMod 2, f k = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### Sample space $S(\psi;\mathcal{A},\mathcal{B})$ and marginal distributions (`\label{5.1}`) -/

/-- Born probability assignment $p_{k,\ell} = |\langle u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}
\mid \psi \rangle|^2$ on the sample space $S(\psi;\mathcal{A},\mathcal{B})$. -/
noncomputable def jointOutcomeProb (μ η ν ζ : ℝ) (ψ : TwoQubit) (k l : ZMod 2) : ℝ :=
  ‖⟪prodEigenket μ η ν ζ k l, ψ⟫_ℂ‖ ^ 2

/-- Every joint outcome probability $p_{k,\ell}$ is nonnegative. -/
lemma jointOutcomeProb_nonneg (μ η ν ζ : ℝ) (ψ : TwoQubit) (k l : ZMod 2) :
    0 ≤ jointOutcomeProb μ η ν ζ ψ k l :=
  sq_nonneg _

/-- For any normalized two-qubit state $\psi \in \mathcal{U}^{(2)}$, the joint outcome
probabilities sum to $1$. -/
theorem sum_jointOutcomeProb_eq_one (μ η ν ζ : ℝ) {ψ : TwoQubit}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑ p : ZMod 2 × ZMod 2, jointOutcomeProb μ η ν ζ ψ p.1 p.2 = 1 := by
  rw [QuantumInformation.isNormalizedState_iff] at hψ
  calc
    ∑ p : ZMod 2 × ZMod 2, jointOutcomeProb μ η ν ζ ψ p.1 p.2
      = ‖ψ‖ ^ 2 := sum_norm_inner_prodEigenket_sq μ η ν ζ ψ
    _ = 1 ^ 2 := by rw [hψ]
    _ = 1 := one_pow 2

/-- The probability distribution on $S(\psi;\mathcal{A},\mathcal{B})$ packaged as a canonical
`PMF (ZMod 2 × ZMod 2)` for any normalized state $\psi \in \mathcal{U}^{(2)}$. -/
noncomputable def jointOutcomePMF (μ η ν ζ : ℝ) (ψ : TwoQubit)
    (hψ : QuantumInformation.IsNormalizedState ψ) : PMF (ZMod 2 × ZMod 2) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (jointOutcomeProb μ η ν ζ ψ p.1 p.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ jointOutcomeProb_nonneg μ η ν ζ ψ p.1 p.2),
      sum_jointOutcomeProb_eq_one μ η ν ζ hψ, ENNReal.ofReal_one])

/-- Evaluating `jointOutcomePMF` at `(k, l)` recovers `jointOutcomeProb μ η ν ζ ψ k l`. -/
@[simp, grind =]
lemma jointOutcomePMF_apply_toReal (μ η ν ζ : ℝ) (ψ : TwoQubit)
    (hψ : QuantumInformation.IsNormalizedState ψ) (k l : ZMod 2) :
    (jointOutcomePMF μ η ν ζ ψ hψ (k, l)).toReal = jointOutcomeProb μ η ν ζ ψ k l := by
  simp [jointOutcomePMF, ENNReal.toReal_ofReal (jointOutcomeProb_nonneg μ η ν ζ ψ k l)]

/-- Random variable $\mathcal{A}_{\mu,\eta} \colon u_{\mu,\eta}u_{\nu,\zeta} \to \mathbb{R}$
taking value $\lambda_k = (-1)^k$ at $|u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle$. -/
def obsARV (p : ZMod 2 × ZMod 2) : ℝ :=
  spinEigenvalue p.1

/-- Random variable $\mathcal{B}_{\nu,\zeta} \colon u_{\mu,\eta}u_{\nu,\zeta} \to \mathbb{R}$
taking value $\lambda_\ell = (-1)^\ell$ at $|u_{\mu,\eta}^{(k)} u_{\nu,\zeta}^{(\ell)}\rangle$. -/
def obsBRV (p : ZMod 2 × ZMod 2) : ℝ :=
  spinEigenvalue p.2

/-- Marginal probability $\pr(\mathcal{A}_{\mu,\eta} = \lambda_k) = p_{k,0} + p_{k,1}$. -/
noncomputable def leftMarginalProb (μ η ν ζ : ℝ) (ψ : TwoQubit) (k : ZMod 2) : ℝ :=
  jointOutcomeProb μ η ν ζ ψ k 0 + jointOutcomeProb μ η ν ζ ψ k 1

/-- Marginal probability $\pr(\mathcal{B}_{\nu,\zeta} = \lambda_\ell) = p_{0,\ell} + p_{1,\ell}$. -/
noncomputable def rightMarginalProb (μ η ν ζ : ℝ) (ψ : TwoQubit) (l : ZMod 2) : ℝ :=
  jointOutcomeProb μ η ν ζ ψ 0 l + jointOutcomeProb μ η ν ζ ψ 1 l

/-- `leftMarginalProb` agrees with the first marginal `PMF.map Prod.fst` of `jointOutcomePMF`. -/
lemma leftMarginalProb_eq_map_fst_toReal (μ η ν ζ : ℝ) (ψ : TwoQubit)
    (hψ : QuantumInformation.IsNormalizedState ψ) (k : ZMod 2) :
    leftMarginalProb μ η ν ζ ψ k = ((jointOutcomePMF μ η ν ζ ψ hψ).map Prod.fst k).toReal := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [sum_zmod_two]
  rcases zmod_two_cases k with rfl | rfl
  · simp only [leftMarginalProb, ↓reduceIte, h01, add_zero]
    rw [ENNReal.toReal_add ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _)
      ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _),
      jointOutcomePMF_apply_toReal, jointOutcomePMF_apply_toReal]
  · simp only [leftMarginalProb, ↓reduceIte, h10, zero_add]
    rw [ENNReal.toReal_add ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _)
      ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _),
      jointOutcomePMF_apply_toReal, jointOutcomePMF_apply_toReal]

/-- `rightMarginalProb` agrees with the second marginal `PMF.map Prod.snd` of `jointOutcomePMF`. -/
lemma rightMarginalProb_eq_map_snd_toReal (μ η ν ζ : ℝ) (ψ : TwoQubit)
    (hψ : QuantumInformation.IsNormalizedState ψ) (l : ZMod 2) :
    rightMarginalProb μ η ν ζ ψ l = ((jointOutcomePMF μ η ν ζ ψ hψ).map Prod.snd l).toReal := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [sum_zmod_two]
  rcases zmod_two_cases l with rfl | rfl
  · simp only [rightMarginalProb, ↓reduceIte, h01, add_zero]
    rw [ENNReal.toReal_add ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _)
      ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _),
      jointOutcomePMF_apply_toReal, jointOutcomePMF_apply_toReal]
  · simp only [rightMarginalProb, ↓reduceIte, h10, zero_add]
    rw [ENNReal.toReal_add ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _)
      ((jointOutcomePMF μ η ν ζ ψ hψ).apply_ne_top _),
      jointOutcomePMF_apply_toReal, jointOutcomePMF_apply_toReal]

/-- **Proposition 2.1.1 (`\label{5.1.1}`)**: Diagonal/off-diagonal symmetry
$p_{0,0} = p_{1,1} \land p_{0,1} = p_{1,0}$ holds if and only if all marginal probabilities
$\pr(\mathcal{A}_{\mu,\eta} = \lambda_k)$ and $\pr(\mathcal{B}_{\nu,\zeta} = \lambda_\ell)$ are
equal for all $k, \ell \in \mathbb{Z}_2$. -/
theorem jointOutcomeProb_symm_iff_marginals_eq (μ η ν ζ : ℝ) (ψ : TwoQubit) :
    (jointOutcomeProb μ η ν ζ ψ 0 0 = jointOutcomeProb μ η ν ζ ψ 1 1 ∧
      jointOutcomeProb μ η ν ζ ψ 0 1 = jointOutcomeProb μ η ν ζ ψ 1 0) ↔
      ∀ k l : ZMod 2, leftMarginalProb μ η ν ζ ψ k = rightMarginalProb μ η ν ζ ψ l := by
  constructor
  · rintro ⟨hdiag, hoff⟩ k l
    rcases zmod_two_cases k with rfl | rfl <;> rcases zmod_two_cases l with rfl | rfl <;>
      simp only [leftMarginalProb, rightMarginalProb] <;> linarith
  · intro hmarg
    have h00 := hmarg 0 0
    have h01 := hmarg 0 1
    simp only [leftMarginalProb, rightMarginalProb] at h00 h01
    exact ⟨by linarith, by linarith⟩

/-! ### Explicit Bell-state joint probabilities (`\label{5.1.5}`, `\label{5.5.1}`) -/

private lemma star_exp_neg_I_mul_ofReal (φ : ℝ) :
    star (Complex.exp (-Complex.I * (φ : ℂ))) = Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma star_exp_I_mul_ofReal (φ : ℝ) :
    star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma norm_exp_neg_I_mul_ofReal (φ : ℝ) :
    ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
  have h : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg]
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-φ)

private lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma star_kroneckerDelta (k l : ZMod 2) :
    star (kroneckerDelta k l) = kroneckerDelta k l := by
  by_cases h : k = l <;> simp [h]

private lemma inner_blochEigenket_basisKet (μ η : ℝ) (k j : ZMod 2) :
    ⟪blochEigenket μ η k, basisKet j⟫_ℂ =
      (spinEigenvalue k : ℂ) * Complex.exp (Complex.I * (η : ℂ)) *
          (trigIdx k (μ / 2) : ℂ) * kroneckerDelta 0 j +
        (trigIdx (k + 1) (μ / 2) : ℂ) * kroneckerDelta 1 j := by
  rw [inner_basisKet_right]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_cases k with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  all_goals
    simp only [h11, h01, h10, ↓reduceIte, zero_add, blochEigenket_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, ket0_def, ket1_def, basisKet_apply, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero, map_add, map_mul,
      Complex.conj_ofReal, Complex.ofReal_one, Complex.ofReal_neg, map_one, map_zero, map_neg]
    rw [← Complex.star_def, star_exp_neg_I_mul_ofReal]

/-- **Theorem 2.1.2 (`\label{5.1.5}`)**: For a Bell state $\psi = \psi_{s,t}$ ($s, t \in
\mathbb{Z}_2$) and any $k, \ell \in \mathbb{Z}_2$,
$$p_{k,\ell} = \frac{1}{2}\Big|
(-1)^{k+\ell}e^{-\mathrm{i}(\eta+\zeta)}
\mathrm{tr}_k\frac{\mu}{2}\mathrm{tr}_\ell\frac{\nu}{2}\delta_{0,t} +
(-1)^ke^{-\mathrm{i}\eta}\mathrm{tr}_k\frac{\mu}{2}\mathrm{tr}_{\ell+1}\frac{\nu}{2}\delta_{1,t} +
(-1)^{s+\ell}e^{-\mathrm{i}\zeta}
\mathrm{tr}_{k+1}\frac{\mu}{2}\mathrm{tr}_\ell\frac{\nu}{2}\delta_{0,t+1} +
(-1)^s\mathrm{tr}_{k+1}\frac{\mu}{2}\mathrm{tr}_{\ell+1}\frac{\nu}{2}\delta_{1,t+1}\Big|^2.$$ -/
theorem jointOutcomeProb_bellState (μ η ν ζ : ℝ) (s t k l : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) k l =
      (1 / 2 : ℝ) * ‖
        (spinEigenvalue (k + l) : ℂ) * Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
          (trigIdx k (μ / 2) : ℂ) * (trigIdx l (ν / 2) : ℂ) * kroneckerDelta 0 t +
        (spinEigenvalue k : ℂ) * Complex.exp (-Complex.I * (η : ℂ)) *
          (trigIdx k (μ / 2) : ℂ) * (trigIdx (l + 1) (ν / 2) : ℂ) * kroneckerDelta 1 t +
        (spinEigenvalue (s + l) : ℂ) * Complex.exp (-Complex.I * (ζ : ℂ)) *
          (trigIdx (k + 1) (μ / 2) : ℂ) * (trigIdx l (ν / 2) : ℂ) * kroneckerDelta 0 (t + 1) +
        (spinEigenvalue s : ℂ) *
          (trigIdx (k + 1) (μ / 2) : ℂ) * (trigIdx (l + 1) (ν / 2) : ℂ) *
            kroneckerDelta 1 (t + 1)‖ ^ 2 := by
  have hinner :
      ⟪prodEigenket μ η ν ζ k l, bellState s t⟫_ℂ =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (⟪blochEigenket μ η k, basisKet 0⟫_ℂ * ⟪blochEigenket ν ζ l, basisKet t⟫_ℂ +
            (spinEigenvalue s : ℂ) *
              ⟪blochEigenket μ η k, basisKet 1⟫_ℂ * ⟪blochEigenket ν ζ l, basisKet (t + 1)⟫_ℂ) := by
    rw [bellState_def, prodEigenket_def, inner_smul_right, inner_add_right, inner_smul_right,
      prodBasisKet_def, prodBasisKet_def, inner_prodKet, inner_prodKet]
    simp only [Complex.ofReal_inv]
    ring
  rw [jointOutcomeProb, hinner, ← norm_star, star_mul, norm_mul, mul_pow]
  have hnorm_half : ‖star (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hnorm_half, mul_comm _ (1 / 2 : ℝ)]
  refine congrArg (fun z : ℂ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ?_
  rw [inner_blochEigenket_basisKet μ η k 0, inner_blochEigenket_basisKet μ η k 1,
    inner_blochEigenket_basisKet ν ζ l t, inner_blochEigenket_basisKet ν ζ l (t + 1)]
  simp only [kroneckerDelta_self, kroneckerDelta_zero_one, kroneckerDelta_one_zero, mul_one,
    mul_zero, add_zero, zero_add, star_add, star_mul, star_ofReal_complex,
    star_exp_I_mul_ofReal, star_kroneckerDelta]
  have hkl : (spinEigenvalue (k + l) : ℂ) = (spinEigenvalue k : ℂ) * (spinEigenvalue l : ℂ) := by
    rw [spinEigenvalue_mul, Complex.ofReal_mul]
  have hsl : (spinEigenvalue (s + l) : ℂ) = (spinEigenvalue s : ℂ) * (spinEigenvalue l : ℂ) := by
    rw [spinEigenvalue_mul, Complex.ofReal_mul]
  rw [hkl, hsl]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

private lemma norm_exp_neg_I_mul_eq (φ : ℝ) (z : ℂ) :
    ‖Complex.exp (-Complex.I * (φ : ℂ)) * z‖ = ‖z‖ := by
  rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul]

/-- For every Bell state $\psi_{s,t}$, $p_{0,0} = p_{1,1}$. -/
theorem jointOutcomeProb_bellState_zero_zero_eq_one_one (μ η ν ζ : ℝ) (s t : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) 0 0 =
      jointOutcomeProb μ η ν ζ (bellState s t) 1 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hexp1 :
      Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((η + ζ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp2 :
      Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) * Complex.exp (Complex.I * (η : ℂ)) =
        Complex.exp (-Complex.I * (ζ : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_add]; congr 1; ring
  have hexp3 :
      Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) * Complex.exp (Complex.I * (ζ : ℂ)) =
        Complex.exp (-Complex.I * (η : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_add]; congr 1; ring
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ)]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = (Real.cos (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ) *
            (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((η + ζ : ℝ) : ℂ))) +
          Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
            ((Real.sin (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ)) := by ring
      _ = _ := by rw [hexp1]; ring
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ), ← norm_neg]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = -((Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) *
              (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (η : ℂ)))) -
          (Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ) *
            (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (ζ : ℂ))) := by ring
      _ = _ := by rw [hexp2, hexp3]; ring
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ), ← norm_neg]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_neg, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = -((Real.cos (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ) *
              (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((η + ζ : ℝ) : ℂ)))) +
          Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
            ((Real.sin (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ)) := by ring
      _ = _ := by rw [hexp1]; ring
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ)]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_neg, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = (Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) *
            (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (η : ℂ))) -
          (Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ) *
            (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (ζ : ℂ))) := by ring
      _ = _ := by rw [hexp2, hexp3]; ring

/-- For every Bell state $\psi_{s,t}$, $p_{0,1} = p_{1,0}$. -/
theorem jointOutcomeProb_bellState_zero_one_eq_one_zero (μ η ν ζ : ℝ) (s t : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) 0 1 =
      jointOutcomeProb μ η ν ζ (bellState s t) 1 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hexp1 :
      Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((η + ζ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp2 :
      Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) * Complex.exp (Complex.I * (η : ℂ)) =
        Complex.exp (-Complex.I * (ζ : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_add]; congr 1; ring
  have hexp3 :
      Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) * Complex.exp (Complex.I * (ζ : ℂ)) =
        Complex.exp (-Complex.I * (η : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_add]; congr 1; ring
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ), ← norm_neg]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_neg, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = (Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) *
            (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((η + ζ : ℝ) : ℂ))) -
          Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
            ((Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ)) := by ring
      _ = _ := by rw [hexp1]; ring
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ)]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_neg, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = (Real.cos (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ) *
              (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (η : ℂ))) -
          (Real.sin (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) *
            (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (ζ : ℂ))) := by ring
      _ = _ := by rw [hexp2, hexp3]; ring
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ)]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_neg, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = -((Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) *
              (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((η + ζ : ℝ) : ℂ)))) -
          Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
            ((Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ)) := by ring
      _ = _ := by rw [hexp1]; ring
  · simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero]
    congr 2; rw [← norm_star, ← norm_exp_neg_I_mul_eq (η + ζ), ← norm_neg]; congr 1
    simp only [star_add, star_mul, star_zero, star_one, star_neg, star_ofReal_complex,
      star_exp_neg_I_mul_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
    calc
      _ = -((Real.cos (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ) *
              (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (η : ℂ)))) -
          (Real.sin (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) *
            (Complex.exp (-Complex.I * ((η + ζ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (ζ : ℂ))) := by ring
      _ = _ := by rw [hexp2, hexp3]; ring

/-- **Theorem 2.2.1(i) (`\label{5.5.1}`)**: For any Bell state $\psi_{s,t}$ and any
$k \in \mathbb{Z}_2$, the first marginal probability is $\pr(\mathcal{A}_{\mu,\eta} = \lambda_k)
= \frac{1}{2}$. -/
theorem bellState_leftMarginalProb_eq_half (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    leftMarginalProb μ η ν ζ (bellState s t) k = 1 / 2 := by
  have hsum := sum_jointOutcomeProb_eq_one μ η ν ζ (isNormalizedState_bellState s t)
  simp only [Fintype.sum_prod_type, sum_zmod_two] at hsum
  have hd := jointOutcomeProb_bellState_zero_zero_eq_one_one μ η ν ζ s t
  have ho := jointOutcomeProb_bellState_zero_one_eq_one_zero μ η ν ζ s t
  rcases zmod_two_cases k with rfl | rfl <;> simp only [leftMarginalProb] <;> linarith

/-- **Theorem 2.2.1(i) (`\label{5.5.1}`)**: For any Bell state $\psi_{s,t}$ and any
$\ell \in \mathbb{Z}_2$, the second marginal probability is
$\pr(\mathcal{B}_{\nu,\zeta} = \lambda_\ell) = \frac{1}{2}$. -/
theorem bellState_rightMarginalProb_eq_half (μ η ν ζ : ℝ) (s t l : ZMod 2) :
    rightMarginalProb μ η ν ζ (bellState s t) l = 1 / 2 := by
  have hmarg := (jointOutcomeProb_symm_iff_marginals_eq μ η ν ζ (bellState s t)).mp
    ⟨jointOutcomeProb_bellState_zero_zero_eq_one_one μ η ν ζ s t,
      jointOutcomeProb_bellState_zero_one_eq_one_zero μ η ν ζ s t⟩ 0 l
  rw [← hmarg, bellState_leftMarginalProb_eq_half]

private lemma norm_sq_exp_neg_I_mul_add (φ a b : ℝ) :
    ‖Complex.exp (-(Complex.I * (φ : ℂ))) * (a : ℂ) + (b : ℂ)‖ ^ 2 =
      a ^ 2 + b ^ 2 + 2 * Real.cos φ * a * b := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hexp :
      Complex.exp (-(Complex.I * (φ : ℂ))) =
        (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    have h1 : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_neg]
      ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hexp]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
  have hpyth := Real.cos_sq_add_sin_sq φ
  linear_combination (a ^ 2) * hpyth

private lemma trigProd_eq_quarter_diff_sq (μ ν : ℝ) (s t : ZMod 2) :
    trigProd (μ / 2) (ν / 2) =
      (1 / 4 : ℝ) * spinEigenvalue (s + t + 1) *
        (trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 -
          trigIdx t ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hadd : (μ + ν) / 2 = μ / 2 + ν / 2 := by ring
  have hsub : (μ + -ν) / 2 = μ / 2 - ν / 2 := by ring
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  all_goals
    simp only [h11, add_zero, zero_add, trigProd_def, trigIdx_zero, trigIdx_one,
      spinEigenvalue_zero, spinEigenvalue_one, one_mul, neg_mul, hadd, hsub]
    simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring

/-- **Theorem 2.2.1(ii) (`\label{5.5.1}`)**: First closed-form expression for
$p_{0,0} = p_{1,1}$ on $\psi_{s,t}$. -/
theorem jointOutcomeProb_bellState_zero_zero_eq_first (μ η ν ζ : ℝ) (s t : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) 0 0 =
      (1 / 2 : ℝ) * trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 +
        2 * spinEigenvalue (s + t) *
          trigIdx t ((η + spinEigenvalue t * ζ) / 2) ^ 2 * trigProd (μ / 2) (ν / 2) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hcos_half (α : ℝ) : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
  have hcos_half' (α : ℝ) : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
    rw [Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq α
  have hadd : (μ + ν) / 2 = μ / 2 + ν / 2 := by ring
  have hsub : (μ + -ν) / 2 = μ / 2 - ν / 2 := by ring
  have hexp_diff :
      Complex.exp (Complex.I * (ζ : ℂ)) * Complex.exp (-(Complex.I * (η : ℂ))) =
        Complex.exp (-(Complex.I * ((η - ζ : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  have hnorm_zeta (z : ℂ) : ‖Complex.exp (Complex.I * (ζ : ℂ)) * z‖ = ‖z‖ := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  rcases zmod_two_cases s with rfl | rfl <;> rcases zmod_two_cases t with rfl | rfl
  all_goals
    simp only [jointOutcomeProb_bellState, h11, add_zero, zero_add, spinEigenvalue_zero,
      spinEigenvalue_one, trigIdx_zero, trigIdx_one, trigProd_def, kroneckerDelta_self,
      kroneckerDelta_zero_one, kroneckerDelta_one_zero, one_mul, neg_mul, mul_one, mul_zero,
      add_zero, zero_add, hadd, hsub]
    simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  · simp only [Complex.ofReal_one, one_mul, mul_assoc, ← Complex.ofReal_mul]
    rw [norm_sq_exp_neg_I_mul_add]
    have hφ : η + ζ = 2 * ((η + ζ) / 2) := by ring
    conv_lhs => rw [hφ, hcos_half]
    ring
  · simp only [Complex.ofReal_one, one_mul]
    have hrew :
        ‖Complex.exp (-(Complex.I * (η : ℂ))) * (Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) +
            Complex.exp (-(Complex.I * (ζ : ℂ))) *
              (Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ)‖ ^ 2 =
          ‖Complex.exp (-(Complex.I * ((η - ζ : ℝ) : ℂ))) *
              ((Real.cos (μ / 2) * Real.sin (ν / 2) : ℝ) : ℂ) +
            ((Real.sin (μ / 2) * Real.cos (ν / 2) : ℝ) : ℂ)‖ ^ 2 := by
      congr 1
      rw [← hnorm_zeta]
      congr 1
      simp only [Complex.ofReal_mul]
      linear_combination
        ((Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ)) * hexp_diff +
        ((Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ)) * (by
          rw [← Complex.exp_add]
          simp : Complex.exp (Complex.I * (ζ : ℂ)) * Complex.exp (-(Complex.I * (ζ : ℂ))) = 1)
    rw [hrew, norm_sq_exp_neg_I_mul_add]
    have hφ : η - ζ = 2 * ((η + -ζ) / 2) := by ring
    conv_lhs => rw [hφ, hcos_half']
    ring
  · simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, mul_assoc, ← Complex.ofReal_mul]
    have hneg :
        (-1 : ℂ) * ((Real.sin (μ / 2) * Real.sin (ν / 2) : ℝ) : ℂ) =
          ((- (Real.sin (μ / 2) * Real.sin (ν / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]
      ring
    rw [hneg, norm_sq_exp_neg_I_mul_add]
    have hφ : η + ζ = 2 * ((η + ζ) / 2) := by ring
    conv_lhs => rw [hφ, hcos_half]
    ring
  · simp only [Complex.ofReal_one, one_mul]
    have hrew :
        ‖Complex.exp (-(Complex.I * (η : ℂ))) * (Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ) +
            (Complex.ofReal (-1)) * Complex.exp (-(Complex.I * (ζ : ℂ))) *
              (Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ)‖ ^ 2 =
          ‖Complex.exp (-(Complex.I * ((η - ζ : ℝ) : ℂ))) *
              ((Real.cos (μ / 2) * Real.sin (ν / 2) : ℝ) : ℂ) +
            ((-(Real.sin (μ / 2) * Real.cos (ν / 2)) : ℝ) : ℂ)‖ ^ 2 := by
      congr 1
      rw [← hnorm_zeta]
      congr 1
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
      linear_combination
        ((Real.cos (μ / 2) : ℂ) * (Real.sin (ν / 2) : ℂ)) * hexp_diff -
        ((Real.sin (μ / 2) : ℂ) * (Real.cos (ν / 2) : ℂ)) * (by
          rw [← Complex.exp_add]
          simp : Complex.exp (Complex.I * (ζ : ℂ)) * Complex.exp (-(Complex.I * (ζ : ℂ))) = 1)
    rw [hrew, norm_sq_exp_neg_I_mul_add]
    have hφ : η - ζ = 2 * ((η + -ζ) / 2) := by ring
    conv_lhs => rw [hφ, hcos_half']
    ring

/-- **Theorem 2.2.1(ii) (`\label{5.5.1}`)**: Second closed-form expression for
$p_{0,0} = p_{1,1}$ on $\psi_{s,t}$. -/
theorem jointOutcomeProb_bellState_zero_zero_eq_second (μ η ν ζ : ℝ) (s t : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) 0 0 =
      (1 / 2 : ℝ) * trigIdx t ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2 +
        2 * spinEigenvalue (s + t + 1) *
          trigIdx (t + 1) ((η + spinEigenvalue t * ζ) / 2) ^ 2 * trigProd (μ / 2) (ν / 2) := by
  rw [jointOutcomeProb_bellState_zero_zero_eq_first]
  have hP := trigProd_eq_quarter_diff_sq μ ν s t
  have htr := trigIdx_sq_add_trigIdx_add_one_sq t ((η + spinEigenvalue t * ζ) / 2)
  have hsign1 : spinEigenvalue (s + t + 1) = -spinEigenvalue (s + t) :=
    spinEigenvalue_add_one (s + t)
  rw [hsign1]
  have hP' :
      trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 -
        trigIdx t ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2 =
      -4 * spinEigenvalue (s + t) * trigProd (μ / 2) (ν / 2) := by
    calc
      trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 -
          trigIdx t ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2
        = 4 * spinEigenvalue (s + t + 1) *
            ((1 / 4 : ℝ) * spinEigenvalue (s + t + 1) *
              (trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 -
                trigIdx t ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2)) := by
            have hsq : spinEigenvalue (s + t + 1) ^ 2 = 1 := spinEigenvalue_sq _
            linear_combination
              (trigIdx t ((μ + spinEigenvalue s * ν) / 2) ^ 2 -
                trigIdx t ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2) * hsq.symm
      _ = 4 * spinEigenvalue (s + t + 1) * trigProd (μ / 2) (ν / 2) := by rw [← hP]
      _ = -4 * spinEigenvalue (s + t) * trigProd (μ / 2) (ν / 2) := by rw [hsign1]; ring
  linear_combination
    (1 / 2 : ℝ) * hP' + 2 * spinEigenvalue (s + t) * trigProd (μ / 2) (ν / 2) * htr

/-- **Theorem 2.2.1(iii) (`\label{5.5.1}`)**: First closed-form expression for
$p_{0,1} = p_{1,0}$ on $\psi_{s,t}$. -/
theorem jointOutcomeProb_bellState_zero_one_eq_first (μ η ν ζ : ℝ) (s t : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) 0 1 =
      (1 / 2 : ℝ) * trigIdx (t + 1) ((μ + spinEigenvalue s * ν) / 2) ^ 2 +
        2 * spinEigenvalue (s + t + 1) *
          trigIdx t ((η + spinEigenvalue t * ζ) / 2) ^ 2 * trigProd (μ / 2) (ν / 2) := by
  have hmarg :
      jointOutcomeProb μ η ν ζ (bellState s t) 0 0 +
        jointOutcomeProb μ η ν ζ (bellState s t) 0 1 = 1 / 2 :=
    bellState_leftMarginalProb_eq_half μ η ν ζ s t 0
  have h00 := jointOutcomeProb_bellState_zero_zero_eq_first μ η ν ζ s t
  have htr := trigIdx_sq_add_trigIdx_add_one_sq t ((μ + spinEigenvalue s * ν) / 2)
  have hsign : spinEigenvalue (s + t + 1) = -spinEigenvalue (s + t) :=
    spinEigenvalue_add_one (s + t)
  rw [hsign]
  linear_combination hmarg - h00 - (1 / 2 : ℝ) * htr

/-- **Theorem 2.2.1(iii) (`\label{5.5.1}`)**: Second closed-form expression for
$p_{0,1} = p_{1,0}$ on $\psi_{s,t}$. -/
theorem jointOutcomeProb_bellState_zero_one_eq_second (μ η ν ζ : ℝ) (s t : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) 0 1 =
      (1 / 2 : ℝ) * trigIdx (t + 1) ((μ + spinEigenvalue (s + 1) * ν) / 2) ^ 2 +
        2 * spinEigenvalue (s + t) *
          trigIdx (t + 1) ((η + spinEigenvalue t * ζ) / 2) ^ 2 * trigProd (μ / 2) (ν / 2) := by
  have hmarg :
      jointOutcomeProb μ η ν ζ (bellState s t) 0 0 +
        jointOutcomeProb μ η ν ζ (bellState s t) 0 1 = 1 / 2 :=
    bellState_leftMarginalProb_eq_half μ η ν ζ s t 0
  have h00 := jointOutcomeProb_bellState_zero_zero_eq_second μ η ν ζ s t
  have htr := trigIdx_sq_add_trigIdx_add_one_sq t ((μ + spinEigenvalue (s + 1) * ν) / 2)
  have hsign : spinEigenvalue (s + t + 1) = -spinEigenvalue (s + t) :=
    spinEigenvalue_add_one (s + t)
  rw [hsign] at h00
  linear_combination hmarg - h00 - (1 / 2 : ℝ) * htr

/-- Diagonal outcome probabilities $p_{k,k}$ ($k \in \mathbb{Z}_2$) on $\psi_{s,t}$ equal
$p_{0,0}$. -/
theorem jointOutcomeProb_bellState_diag (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) k k =
      jointOutcomeProb μ η ν ζ (bellState s t) 0 0 := by
  rcases zmod_two_cases k with rfl | rfl
  · rfl
  · exact (jointOutcomeProb_bellState_zero_zero_eq_one_one μ η ν ζ s t).symm

/-- Off-diagonal outcome probabilities $p_{k,k+1}$ ($k \in \mathbb{Z}_2$) on $\psi_{s,t}$ equal
$\frac{1}{2} - p_{k,k}$. -/
theorem jointOutcomeProb_bellState_offDiag (μ η ν ζ : ℝ) (s t k : ZMod 2) :
    jointOutcomeProb μ η ν ζ (bellState s t) k (k + 1) =
      1 / 2 - jointOutcomeProb μ η ν ζ (bellState s t) k k := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hmarg0 := bellState_leftMarginalProb_eq_half μ η ν ζ s t 0
  have hmarg1 := bellState_leftMarginalProb_eq_half μ η ν ζ s t 1
  simp only [leftMarginalProb] at hmarg0 hmarg1
  rcases zmod_two_cases k with rfl | rfl
  · simp only [zero_add]; linarith
  · simp only [h11]; linarith

end Papers.arxiv_2412_11903
