module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00709.CorrectorFourthMoment
public import Papers.arxiv_2404_00709.ResiduumSDE

/-!
# Second-Moment Evolution and Main A Priori Bound for the Residuum $f$

Formalizes Step 4 of Section 3 (`\label{sec:proofs}`) and Main Proposition 1.1
(`\label{proposition}` / `\label{adda10}`) of Morfe–Otto–Wagner:
1. `residuum_secondMoment_le` (`\label{add07}`): Itô calculus for $|f|^2 = \mathrm{tr}(f^T f)$
   combined with point-reflection parity (`\label{wr13}`), isotropy (`\label{wr18b}`),
   rank-1 outer-product norm (`\label{wr32}`), and the 3-tensor Frobenius identity
   (`\label{fosw01}`, `\label{wr26}`) yields
   $$\mathbb{E}|f_t|^2 - \mathbb{E}|f_s|^2
     \le \int_s^t \left(\frac{\varepsilon^2}{2\tilde\lambda(v)^2}\mathbb{E}|f_v|^2 +
       \frac{8\varepsilon^2\bigl(\mathbb{E}|\tilde\phi_v|^2 +
         \mathbb{E}|\varepsilon\psi_v\tilde\phi_v - \tilde\sigma_v|^2\bigr)}
         {L(v)^2 \tilde\lambda(v)^2} +
       \frac{2\varepsilon^2}{L(v)^2}\mathbb{E}|\tilde\phi_v|^2\right) dv.$$
2. `residuum_secondMoment_bound` (**Proposition 1.1**, `\label{proposition}` / `\label{adda10}`):
   combining Steps 1–4 with $\mathbb{E}[\psi_v^4] = 3 v^2$ and integrating the half-power
   integrating factor $\tilde\lambda(v)^{-1} = (1 + \varepsilon^2 v)^{-1/2}$ gives
   $$\mathbb{E}|f_s|^2 \le 6368\,\varepsilon^2 \tilde\lambda(s)$$
   for all $0 \le \varepsilon^2 \le 1$ and $s \ge 0$.

## Main declarations

* `Papers.«arxiv-2404.00709».residuum_secondMoment_le`,
  `Papers.«arxiv-2404.00709».residuum_secondMoment_bound`.

## Source correspondence

* `7009527.tex`: Section 1 (Proposition `\label{proposition}` /
  `\label{adda10}`) and Section 3 (`\label{add07}`, `\label{fosw01}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

section StepFour

private lemma frobNormSq_sub_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  simp only [frobNormSq_apply, Matrix.sub_apply]
  nlinarith [sq_nonneg (A 0 0 + B 0 0), sq_nonneg (A 0 1 + B 0 1),
    sq_nonneg (A 1 0 + B 1 0), sq_nonneg (A 1 1 + B 1 1)]

private lemma frobNormSq_add_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  simp only [frobNormSq_apply, Matrix.add_apply]
  nlinarith [sq_nonneg (A 0 0 - B 0 0), sq_nonneg (A 0 1 - B 0 1),
    sq_nonneg (A 1 0 - B 1 0), sq_nonneg (A 1 1 - B 1 1)]

private lemma frobNormSq_mul_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  simp only [frobNormSq_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hrem : 0 ≤
      (A 0 0 * B 1 0 - A 0 1 * B 0 0) ^ 2 + (A 0 0 * B 1 1 - A 0 1 * B 0 1) ^ 2 +
      (A 1 0 * B 1 0 - A 1 1 * B 0 0) ^ 2 + (A 1 0 * B 1 1 - A 1 1 * B 0 1) ^ 2 := by
    positivity
  calc (A 0 0 * B 0 0 + A 0 1 * B 1 0) ^ 2 + (A 0 0 * B 0 1 + A 0 1 * B 1 1) ^ 2 +
        (A 1 0 * B 0 0 + A 1 1 * B 1 0) ^ 2 + (A 1 0 * B 0 1 + A 1 1 * B 1 1) ^ 2
      ≤ (A 0 0 * B 0 0 + A 0 1 * B 1 0) ^ 2 + (A 0 0 * B 0 1 + A 0 1 * B 1 1) ^ 2 +
          (A 1 0 * B 0 0 + A 1 1 * B 1 0) ^ 2 + (A 1 0 * B 0 1 + A 1 1 * B 1 1) ^ 2 +
          ((A 0 0 * B 1 0 - A 0 1 * B 0 0) ^ 2 + (A 0 0 * B 1 1 - A 0 1 * B 0 1) ^ 2 +
           (A 1 0 * B 1 0 - A 1 1 * B 0 0) ^ 2 + (A 1 0 * B 1 1 - A 1 1 * B 0 1) ^ 2) :=
        le_add_of_nonneg_right hrem
    _ = (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) *
          (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) := by ring

private lemma frobInner_residuum_cross_zero {κ : Type*} [Fintype κ] (ε : ℝ)
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (F : Matrix (Fin 2) (Fin 2) ℝ) (ψ_val : ℝ) (φ σ : Fin 2 → ℝ) (v : ℝ≥0) :
    ∑ k : κ, frobInner (F * gradDφ k v)
      ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
       Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) = 0 := by
  obtain ⟨_, _, _, hpar_gp, hpar_gψ, _, _⟩ := hIso v
  let T (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
    φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ_val) • rot90) - σ i • rot90
  have hp1 (m b i c d : Fin 2) :
      ∑ k : κ, gradDφ k v m b * gradPartialDφ i k v c d = 0 := by
    simpa only [covRate_apply] using hpar_gp i m b c d
  have hp2 (m b i a_idx b_idx : Fin 2) :
      ∑ k : κ, gradDφ k v m b *
        (Matrix.vecMulVec (rot90.mulVec (fun r ↦ gradDψ r k v))
          (Pi.single i 1)) a_idx b_idx = 0 := by
    simpa only [covRate_apply] using hpar_gψ i m b a_idx b_idx
  have hterm (k : κ) :
      frobInner (F * gradDφ k v)
        ((∑ i : Fin 2, T i * gradPartialDφ i k v) -
         Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ m : Fin 2,
        (F a m * (∑ i : Fin 2, ∑ c : Fin 2, T i a c *
            (gradDφ k v m b * gradPartialDφ i k v c b)) -
         F a m * (∑ i : Fin 2, φ i *
            (gradDφ k v m b *
              (Matrix.vecMulVec (rot90.mulVec (fun r ↦ gradDψ r k v))
                (Pi.single i 1)) a b))) := by
    simp only [frobInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases b <;>
      (simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply,
        Matrix.vecMulVec, Matrix.of_apply, Pi.single_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, h01, h10, ↓reduceIte, mul_one, mul_zero]; ring)
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [Finset.sum_sub_distrib]
  have hs1 :
      ∑ k : κ, F a m * (∑ i : Fin 2, ∑ c : Fin 2, T i a c *
        (gradDφ k v m b * gradPartialDφ i k v c b)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have inner1 (i : Fin 2) :
        ∑ k : κ, ∑ c : Fin 2, T i a c * (gradDφ k v m b * gradPartialDφ i k v c b) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [← Finset.mul_sum, hp1, mul_zero]
    simp only [inner1, sum_const_zero, mul_zero]
  have hs2 :
      ∑ k : κ, F a m * (∑ i : Fin 2, φ i *
        (gradDφ k v m b *
          (Matrix.vecMulVec (rot90.mulVec (fun r ↦ gradDψ r k v))
            (Pi.single i 1)) a b)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have inner2 (i : Fin 2) :
        ∑ k : κ, φ i * (gradDφ k v m b *
          (Matrix.vecMulVec (rot90.mulVec (fun r ↦ gradDψ r k v))
            (Pi.single i 1)) a b) = 0 := by
      rw [← Finset.mul_sum, hp2, mul_zero]
    simp only [inner2, sum_const_zero, mul_zero]
  rw [hs1, hs2, sub_self]

private lemma frobNormSq_residuum_C_sum_le {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (ψ_val : ℝ) (φ σ : Fin 2 → ℝ) (v : ℝ≥0) :
    ∑ k : κ, frobNormSq
      ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
       Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) ≤
      8 * (vecNormSq φ + vecNormSq (fun i ↦ ε * ψ_val * φ i - σ i)) /
        ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
      2 / (scaleL (v : ℝ)) ^ 2 * vecNormSq φ := by
  let T (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
    φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ_val) • rot90) - σ i • rot90
  have hC_pt (k : κ) :
      frobNormSq
        ((∑ i : Fin 2, T i * gradPartialDφ i k v) -
         Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) ≤
        4 * (frobNormSq (T 0) + frobNormSq (T 1)) *
          (frobNormSq (gradPartialDφ 0 k v) + frobNormSq (gradPartialDφ 1 k v)) +
        2 * vecNormSq (fun m ↦ gradDψ m k v) * vecNormSq φ := by
    have hsub_le := frobNormSq_sub_le (∑ i : Fin 2, T i * gradPartialDφ i k v)
      (Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)
    rw [Fin.sum_univ_two] at hsub_le
    have hadd_le := frobNormSq_add_le (T 0 * gradPartialDφ 0 k v) (T 1 * gradPartialDφ 1 k v)
    have hm0 := frobNormSq_mul_le (T 0) (gradPartialDφ 0 k v)
    have hm1 := frobNormSq_mul_le (T 1) (gradPartialDφ 1 k v)
    have hcross_nn :
        0 ≤ frobNormSq (T 0) * frobNormSq (gradPartialDφ 1 k v) +
          frobNormSq (T 1) * frobNormSq (gradPartialDφ 0 k v) :=
      add_nonneg (mul_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
        (mul_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
    have hvec :
        frobNormSq (Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) =
        vecNormSq (fun m ↦ gradDψ m k v) * vecNormSq φ := by
      rw [frobNormSq_vecMulVec, vecNormSq_rot90_mulVec]
    rw [Fin.sum_univ_two]
    linarith [hsub_le, hadd_le, hm0, hm1, hcross_nn, hvec]
  have h26 := quadVar_gradPartialDφ_eq hH hIso hSh v
  have h35 := quadVar_gradDψ_eq hIso hSh v
  have hL_ne : (scaleL (v : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (scaleL_pos (v : ℝ)).ne'
  have hlam_ne : (effDiffProxy ε (v : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
  have hsum_gp :
      ∑ k : κ, (frobNormSq (gradPartialDφ 0 k v) + frobNormSq (gradPartialDφ 1 k v)) =
      1 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hL_ne hlam_ne)]
    have h26' : (effDiffProxy ε (v : ℝ)) ^ 2 * (scaleL (v : ℝ)) ^ 2 *
        ∑ k : κ, (frobNormSq (gradPartialDφ 0 k v) + frobNormSq (gradPartialDφ 1 k v)) = 1 := by
      simpa only [Fin.sum_univ_two, Finset.sum_add_distrib] using h26
    linarith
  have hsum_gψ :
      ∑ k : κ, vecNormSq (fun m ↦ gradDψ m k v) = 1 / (scaleL (v : ℝ)) ^ 2 := by
    rw [eq_div_iff hL_ne]
    simp only [vecNormSq_apply, Finset.sum_add_distrib]
    have h35' : (scaleL (v : ℝ)) ^ 2 *
        (∑ k : κ, gradDψ 0 k v ^ 2 + ∑ k : κ, gradDψ 1 k v ^ 2) = 1 := by
      simpa only [Fin.sum_univ_two, Finset.sum_add_distrib] using h35
    linarith [h35']
  have hT_eq :
      frobNormSq (T 0) + frobNormSq (T 1) =
      2 * (vecNormSq φ + vecNormSq (fun i ↦ ε * ψ_val * φ i - σ i)) := by
    simpa only [frobNormSq3_def, Fin.sum_univ_two, T] using
      threeTensor_frobNormSq_eq ε ψ_val φ σ
  calc ∑ k : κ, frobNormSq
        ((∑ i : Fin 2, T i * gradPartialDφ i k v) -
         Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)
      ≤ ∑ k : κ, (4 * (frobNormSq (T 0) + frobNormSq (T 1)) *
          (frobNormSq (gradPartialDφ 0 k v) + frobNormSq (gradPartialDφ 1 k v)) +
          2 * vecNormSq (fun m ↦ gradDψ m k v) * vecNormSq φ) :=
        Finset.sum_le_sum fun k _ ↦ hC_pt k
    _ = 4 * (frobNormSq (T 0) + frobNormSq (T 1)) *
          ∑ k : κ, (frobNormSq (gradPartialDφ 0 k v) + frobNormSq (gradPartialDφ 1 k v)) +
        2 * (∑ k : κ, vecNormSq (fun m ↦ gradDψ m k v)) * vecNormSq φ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = 8 * (vecNormSq φ + vecNormSq (fun i ↦ ε * ψ_val * φ i - σ i)) /
          ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
        2 / (scaleL (v : ℝ)) ^ 2 * vecNormSq φ := by
        rw [hT_eq, hsum_gp, hsum_gψ]
        ring

private lemma residuum_drift_pointwise_le {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (F : Matrix (Fin 2) (Fin 2) ℝ) (ψ_val : ℝ) (φ σ : Fin 2 → ℝ) (v : ℝ≥0) :
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
      (ε * ((F * gradDφ k v +
        (∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
        Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) a b)) ^ 2 ≤
      ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * frobNormSq F +
        8 * ε ^ 2 * (vecNormSq φ + vecNormSq (fun i ↦ ε * ψ_val * φ i - σ i)) /
          ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
        2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 * vecNormSq φ := by
  have hrew_sum :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
        (ε * ((F * gradDφ k v +
          ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
           Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)) a b)) ^ 2) =
      ε ^ 2 * ∑ k : κ, frobNormSq
        (F * gradDφ k v +
          ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
           Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)) := by
    rw [Finset.mul_sum]
    simp only [Fin.sum_univ_two, frobNormSq_apply, Matrix.add_apply]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcross_zero := frobInner_residuum_cross_zero ε hIso F ψ_val φ σ v
  have horth_sum :
      ∑ k : κ, frobNormSq
        (F * gradDφ k v +
          ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
           Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)) =
      ∑ k : κ, frobNormSq (F * gradDφ k v) +
        ∑ k : κ, frobNormSq
          ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
           Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) := by
    have hpt (k : κ) :
        frobNormSq
          (F * gradDφ k v +
            ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
             Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)) =
        frobNormSq (F * gradDφ k v) +
          2 * frobInner (F * gradDφ k v)
            ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
             Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) +
          frobNormSq
            ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
             Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) := by
      simp only [frobNormSq_apply, frobInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.add_apply, Fin.sum_univ_two]
      ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross_zero]
    ring
  have hlam_ne : (effDiffProxy ε (v : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg)
  have h18b00 := quadVar_partialDφ_eq hH hIso hSh v 0 0
  have h18b01 := quadVar_partialDφ_eq hH hIso hSh v 0 1
  have h18b11 := quadVar_partialDφ_eq hH hIso hSh v 1 1
  have hg00 : ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b00
  have hg11 : ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hlam_ne), mul_comm]
    simpa only [Fin.sum_univ_two, sq, ite_true] using h18b11
  have hg01 : ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) = 0 := by
    have h0 : (0 : Fin 2) ≠ 1 := by decide
    have h := h18b01
    simp only [Fin.sum_univ_two, h0, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hlam_ne)
  have hA_sum :
      ∑ k : κ, frobNormSq (F * gradDφ k v) =
      1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * frobNormSq F := by
    have hexp :
        ∑ k : κ, frobNormSq (F * gradDφ k v) =
        (F 0 0 ^ 2 + F 1 0 ^ 2) * ∑ k : κ, (gradDφ k v 0 0 ^ 2 + gradDφ k v 0 1 ^ 2) +
        (F 0 1 ^ 2 + F 1 1 ^ 2) * ∑ k : κ, (gradDφ k v 1 0 ^ 2 + gradDφ k v 1 1 ^ 2) +
        2 * (F 0 0 * F 0 1 + F 1 0 * F 1 1) *
          ∑ k : κ, (gradDφ k v 0 0 * gradDφ k v 1 0 + gradDφ k v 0 1 * gradDφ k v 1 1) := by
      simp only [frobNormSq_apply, Matrix.mul_apply, Fin.sum_univ_two, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexp, hg00, hg11, hg01]
    simp only [frobNormSq_apply]
    ring
  have hC_sum := frobNormSq_residuum_C_sum_le hH hIso hSh ψ_val φ σ v
  have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hadd_sub :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
        (ε * ((F * gradDφ k v +
          (∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ) a b)) ^ 2) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
        (ε * ((F * gradDφ k v +
          ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
           Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)) a b)) ^ 2 := by
    simp only [add_sub_assoc]
  rw [hadd_sub]
  calc ∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
        (ε * ((F * gradDφ k v +
          ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
           Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)) a b)) ^ 2
      = ε ^ 2 * (∑ k : κ, frobNormSq (F * gradDφ k v) +
          ∑ k : κ, frobNormSq
            ((∑ i : Fin 2, (φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ_val) • rot90) - σ i • rot90) * gradPartialDφ i k v) -
             Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) φ)) := by
        rw [hrew_sum, horth_sum]
    _ ≤ ε ^ 2 * (1 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * frobNormSq F +
          (8 * (vecNormSq φ + vecNormSq (fun i ↦ ε * ψ_val * φ i - σ i)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 / (scaleL (v : ℝ)) ^ 2 * vecNormSq φ)) := by
        rw [hA_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hC_sum _) hε2_nn
    _ = ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * frobNormSq F +
          8 * ε ^ 2 * (vecNormSq φ + vecNormSq (fun i ↦ ε * ψ_val * φ i - σ i)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 * vecNormSq φ := by ring

private theorem isMultiItoProcess_frobNormSq_residuum {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    {f : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : IsResiduumSDE ε gradDψ gradDφ gradPartialDφ ψ φTil σTil f)
    (hf2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ frobNormSq (f s ω)) 2 (multiWienerMeasure κ))
    (hf2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ frobNormSq (f s ω)))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hres_lin_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (fun i ↦ ε * ψ s ω * φTil s ω i - σTil s ω i)))
    (hf_diff_bi : ∀ (a b : Fin 2) (k : κ),
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * f s ω a b * (ε * ((f s ω * gradDφ k s +
          (∑ i : Fin 2, (φTil s ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ s ω) • rot90) - σTil s ω i • rot90) * gradPartialDφ i k s) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) a b)))) :
    IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun v ω ↦ frobNormSq (f v ω)) (fun _ ↦ 0)
      (fun v ω ↦ ∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
        (ε * ((f v ω * gradDφ k v +
          (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2)
      (fun k v ω ↦ ∑ a : Fin 2, ∑ b : Fin 2, 2 * f v ω a b *
        (ε * ((f v ω * gradDφ k v +
          (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b))) := by
  let P := multiWienerMeasure κ
  let b_f (a b : Fin 2) (k : κ) (v : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    ε * ((f v ω * gradDφ k v +
      (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
      Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)
  have hsq_loc (a b : Fin 2) := isMultiLocalItoProcess_sq (hf a b)
  have hsum_loc :=
    ((hsq_loc 0 0).add (hsq_loc 0 1)).add ((hsq_loc 1 0).add (hsq_loc 1 1))
  let drift_f (v : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ, (b_f a b k v ω) ^ 2
  have hfrob_eq : (fun v ω ↦ frobNormSq (f v ω)) =
      fun v ω ↦ ((f v ω 0 0) ^ 2 + (f v ω 0 1) ^ 2) + ((f v ω 1 0) ^ 2 + (f v ω 1 1) ^ 2) := by
    ext v ω; simp only [frobNormSq_apply]; ring
  have hdrift_eq :
      (fun v ω ↦
        ((2 * f v ω 0 0 * 0 + ∑ k : κ, (b_f 0 0 k v ω) ^ 2) +
         (2 * f v ω 0 1 * 0 + ∑ k : κ, (b_f 0 1 k v ω) ^ 2)) +
        ((2 * f v ω 1 0 * 0 + ∑ k : κ, (b_f 1 0 k v ω) ^ 2) +
         (2 * f v ω 1 1 * 0 + ∑ k : κ, (b_f 1 1 k v ω) ^ 2))) = drift_f := by
    ext v ω; dsimp only [drift_f]; simp only [Fin.sum_univ_two]; ring
  have hdiff_eq (k : κ) :
      (fun v ω ↦
        ((2 * f v ω 0 0 * b_f 0 0 k v ω) + (2 * f v ω 0 1 * b_f 0 1 k v ω)) +
        ((2 * f v ω 1 0 * b_f 1 0 k v ω) + (2 * f v ω 1 1 * b_f 1 1 k v ω))) =
      fun v ω ↦ ∑ a : Fin 2, ∑ b : Fin 2, 2 * f v ω a b * b_f a b k v ω := by
    ext v ω; simp only [Fin.sum_univ_two]
  have hpred_X : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ frobNormSq (f v ω)) := by
    convert hsum_loc.isStronglyPredictable_X using 1
  have hpred_drift : IsStronglyPredictable (multiWienerFiltration κ) drift_f := by
    convert hsum_loc.isStronglyPredictable_drift using 1
    exact hdrift_eq.symm
  have hpred_diff (k : κ) : IsStronglyPredictable (multiWienerFiltration κ)
      (fun v ω ↦ ∑ a : Fin 2, ∑ b : Fin 2, 2 * f v ω a b * b_f a b k v ω) := by
    convert (hsum_loc.locallyBrownianIntegrable_diff k).isStronglyPredictable using 1
    exact (hdiff_eq k).symm
  have hdrift_bi : BrownianIntegrable (multiWienerFiltration κ) P drift_f := by
    refine ⟨hpred_drift, fun T ↦ ?_⟩
    have hc1 :
        ContinuousOn (fun v : ℝ≥0 ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2)) (Icc 0 T) := by
      refine continuousOn_const.div ?_ fun (v : ℝ≥0) _ ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg))
      exact continuousOn_const.mul ((Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2)
    have hc2 : ContinuousOn
        (fun v : ℝ≥0 ↦ 8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2) (Icc 0 T) := by
      refine (continuousOn_const.div ?_ fun (v : ℝ≥0) _ ↦
        mul_ne_zero (pow_ne_zero 2 (scaleL_pos (v : ℝ)).ne')
          (pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg))).add
        (continuousOn_const.div ?_ fun (v : ℝ≥0) _ ↦ pow_ne_zero 2 (scaleL_pos (v : ℝ)).ne')
      · exact ((Real.continuous_exp.comp NNReal.continuous_coe).continuousOn.pow 2).mul
          ((Real.continuous_sqrt.comp (continuous_const.add
            (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2)
      · exact (Real.continuous_exp.comp NNReal.continuous_coe).continuousOn.pow 2
    have hc3 : ContinuousOn
        (fun v : ℝ≥0 ↦ 8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2))
        (Icc 0 T) := by
      refine continuousOn_const.div ?_ fun (v : ℝ≥0) _ ↦
        mul_ne_zero (pow_ne_zero 2 (scaleL_pos (v : ℝ)).ne')
          (pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg))
      exact ((Real.continuous_exp.comp NNReal.continuous_coe).continuousOn.pow 2).mul
        ((Real.continuous_sqrt.comp (continuous_const.add
          (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2)
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
    obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hc3
    let M : ℝ := max (max (|C₁| + 1) (|C₂| + 1)) (|C₃| + 1)
    have hM0 : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ |C₁| + 1)
      (le_trans (le_max_left _ _) (le_max_left _ _))
    have hsum_mem :=
      (((hf2_bi.memLp_timeMeasure T).add (hφ2_bi.memLp_timeMeasure T)).add
        (hres_lin_bi.memLp_timeMeasure T)).const_mul M
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine hsum_mem.mono
      ((hpred_drift.mono (Filtration.predictable_le_prod _)).aestronglyMeasurable) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)] with
      ⟨v, ω⟩ hv
    have hv_mem : v ∈ Icc (0 : ℝ≥0) T := ⟨zero_le (a := v), hv.2⟩
    have hdrift_nn : 0 ≤ drift_f v ω :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hpt := residuum_drift_pointwise_le hH hIso hSh (f v ω) (ψ v ω) (φTil v ω) (σTil v ω) v
    have h1 : ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) ≤ M :=
      (le_abs_self _).trans ((hC₁ v hv_mem).trans ((le_abs_self C₁).trans (by
        have : |C₁| ≤ M := le_trans (by linarith)
          (le_trans (le_max_left _ _) (le_max_left _ _))
        exact this)))
    have h2 : 8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
        2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 ≤ M :=
      (le_abs_self _).trans ((hC₂ v hv_mem).trans ((le_abs_self C₂).trans (by
        have : |C₂| ≤ M := le_trans (by linarith)
          (le_trans (le_max_right _ _) (le_max_left _ _))
        exact this)))
    have h3 : 8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) ≤ M :=
      (le_abs_self _).trans ((hC₃ v hv_mem).trans ((le_abs_self C₃).trans (by
        have : |C₃| ≤ M := le_trans (by linarith) (le_max_right _ _)
        exact this)))
    have hrew_pt :
        ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * frobNormSq (f v ω) +
          8 * ε ^ 2 * (vecNormSq (φTil v ω) +
            vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 * vecNormSq (φTil v ω) =
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2)) * frobNormSq (f v ω) +
          (8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
            2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2) * vecNormSq (φTil v ω) +
          (8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2)) *
            vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) := by ring
    have hbound_val :
        drift_f v ω ≤ M * (frobNormSq (f v ω) + vecNormSq (φTil v ω) +
          vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)) := by
      have hf_nn := frobNormSq_nonneg (f v ω)
      have hφ_nn := vecNormSq_nonneg (φTil v ω)
      have hr_nn := vecNormSq_nonneg (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)
      nlinarith [hpt, hrew_pt, h1, h2, h3]
    dsimp only [Function.uncurry_apply_pair, Pi.add_apply]
    rw [Real.norm_of_nonneg hdrift_nn,
      Real.norm_of_nonneg (mul_nonneg hM0
        (add_nonneg (add_nonneg (frobNormSq_nonneg _) (vecNormSq_nonneg _)) (vecNormSq_nonneg _)))]
    exact hbound_val
  refine isMultiLocalItoProcess_to_isMultiItoProcess
    (hsum_loc.congr_ae hpred_X hpred_drift hpred_diff
      (.of_forall fun ω v ↦ by
        dsimp only [Pi.add_apply]
        exact (congrFun (congrFun hfrob_eq v) ω).symm)
      (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun v ↦ congrFun (congrFun hdrift_eq v) ω)
      (fun k _ ↦ .of_forall fun ω ↦ .of_forall fun v ↦ congrFun (congrFun (hdiff_eq k) v) ω))
    stronglyMeasurable_const (memLp_const _) hf2_lp hdrift_bi (fun k ↦ ?_)
  have hsum_bi := ((hf_diff_bi 0 0 k).add (hf_diff_bi 0 1 k)).add
    ((hf_diff_bi 1 0 k).add (hf_diff_bi 1 1 k))
  refine ⟨hpred_diff k, fun T ↦ ?_⟩
  convert hsum_bi.memLp T using 1
  ext ⟨v, ω⟩
  simp only [Fin.sum_univ_two]

private lemma integrableOn_residuum_rhs {κ : Type*} [Fintype κ] {ε : ℝ}
    {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    {f : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ frobNormSq (f s ω)))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hres_lin_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (fun i ↦ ε * ψ s ω * φTil s ω i - σTil s ω i)))
    {s t : ℝ≥0} (_hst : s ≤ t) :
    IntegrableOn
      (fun v : ℝ≥0 ↦
        ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) *
            (∫ ω, frobNormSq (f v ω) ∂multiWienerMeasure κ) +
          8 * ε ^ 2 * ((∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ) +
            (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)
              ∂multiWienerMeasure κ)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 *
            (∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ))
      (Ioc s t) nnvolume := by
  let P := multiWienerMeasure κ
  have hsub_le : Set.Ioc s t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left (zero_le (a := s))
  have hm_f2 := (hf2_bi.memLp_timeMeasure t).integrable one_le_two
  have hm_φ2 := (hφ2_bi.memLp_timeMeasure t).integrable one_le_two
  have hm_rl := (hres_lin_bi.memLp_timeMeasure t).integrable one_le_two
  rw [timeMeasure_eq_nnvolume_restrict] at hm_f2 hm_φ2 hm_rl
  have hf2_int : IntegrableOn (fun v : ℝ≥0 ↦ ∫ ω, frobNormSq (f v ω) ∂P) (Ioc s t) nnvolume := by
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub_le]
    exact (hm_f2.integral_prod_left.integrableOn (s := Ioc 0 t)).mono_set hsub_le
  have hφ2_int : IntegrableOn (fun v : ℝ≥0 ↦ ∫ ω, vecNormSq (φTil v ω) ∂P) (Ioc s t) nnvolume := by
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub_le]
    exact (hm_φ2.integral_prod_left.integrableOn (s := Ioc 0 t)).mono_set hsub_le
  have hrl_int : IntegrableOn
      (fun v : ℝ≥0 ↦ ∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ∂P)
      (Ioc s t) nnvolume := by
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub_le]
    exact (hm_rl.integral_prod_left.integrableOn (s := Ioc 0 t)).mono_set hsub_le
  have hc_a :
      ContinuousOn (fun v : ℝ≥0 ↦ ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2)) (Icc 0 t) := by
    refine continuousOn_const.div ?_ fun v _ ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg))
    exact continuousOn_const.mul ((Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2)
  have hc_b : ContinuousOn
      (fun v : ℝ≥0 ↦ 8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2))
      (Icc 0 t) := by
    refine continuousOn_const.div ?_ fun v _ ↦
      mul_ne_zero (pow_ne_zero 2 (scaleL_pos (v : ℝ)).ne')
        (pow_ne_zero 2 (effDiffProxy_ne_zero v.coe_nonneg))
    exact ((Real.continuous_exp.comp NNReal.continuous_coe).continuousOn.pow 2).mul
      ((Real.continuous_sqrt.comp (continuous_const.add
        (continuous_const.mul NNReal.continuous_coe))).continuousOn.pow 2)
  have hc_c : ContinuousOn (fun v : ℝ≥0 ↦ 2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2) (Icc 0 t) :=
    continuousOn_const.div ((Real.continuous_exp.comp NNReal.continuous_coe).continuousOn.pow 2)
      fun v _ ↦ pow_ne_zero 2 (scaleL_pos (v : ℝ)).ne'
  obtain ⟨Ca, hCa⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_a
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_b
  obtain ⟨Cc, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_c
  have hi_a := hf2_int.bdd_mul
    ((hc_a.aestronglyMeasurable measurableSet_Icc).mono_set
      (hsub_le.trans Ioc_subset_Icc_self))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hCa v ⟨zero_le (a := v), hv.2⟩)
  have hi_b := (hφ2_int.add hrl_int).bdd_mul
    ((hc_b.aestronglyMeasurable measurableSet_Icc).mono_set
      (hsub_le.trans Ioc_subset_Icc_self))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hCb v ⟨zero_le (a := v), hv.2⟩)
  have hi_c := hφ2_int.bdd_mul
    ((hc_c.aestronglyMeasurable measurableSet_Icc).mono_set
      (hsub_le.trans Ioc_subset_Icc_self))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ hCc v ⟨zero_le (a := v), hv.2⟩)
  refine IntegrableOn.congr_fun ((hi_a.add hi_b).add hi_c) (fun v _ ↦ ?_) measurableSet_Ioc
  dsimp only [Pi.add_apply]; ring

/-- **Step 4: Second-moment evolution inequality for the residuum $f$ (`\label{add07}`)**:
for all $0 \le s \le t$,
$$\mathbb{E}|f_t|^2 - \mathbb{E}|f_s|^2
  \le \int_s^t \left(\frac{\varepsilon^2}{2\tilde\lambda(v)^2}\mathbb{E}|f_v|^2 +
    \frac{8\varepsilon^2\bigl(\mathbb{E}|\tilde\phi_v|^2 +
      \mathbb{E}|\varepsilon\psi_v\tilde\phi_v - \tilde\sigma_v|^2\bigr)}
      {L(v)^2 \tilde\lambda(v)^2} +
    \frac{2\varepsilon^2}{L(v)^2}\mathbb{E}|\tilde\phi_v|^2\right) dv.$$ -/
theorem residuum_secondMoment_le {κ : Type*} [Fintype κ] {ε : ℝ}
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    {f : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hf : IsResiduumSDE ε gradDψ gradDφ gradPartialDφ ψ φTil σTil f)
    (hf2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ frobNormSq (f s ω)) 2 (multiWienerMeasure κ))
    (hf2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ frobNormSq (f s ω)))
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hres_lin_lp : ∀ s : ℝ≥0,
      MemLp (fun ω ↦ vecNormSq (fun i ↦ ε * ψ s ω * φTil s ω i - σTil s ω i)) 2
        (multiWienerMeasure κ))
    (hres_lin_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (fun i ↦ ε * ψ s ω * φTil s ω i - σTil s ω i)))
    (hf_diff_bi : ∀ (a b : Fin 2) (k : κ),
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * f s ω a b * (ε * ((f s ω * gradDφ k s +
          (∑ i : Fin 2, (φTil s ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ s ω) • rot90) - σTil s ω i • rot90) * gradPartialDφ i k s) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) a b))))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, frobNormSq (f t ω) ∂multiWienerMeasure κ) -
      (∫ ω, frobNormSq (f s ω) ∂multiWienerMeasure κ) ≤
      ∫ v in Ioc s t,
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) *
            (∫ ω, frobNormSq (f v ω) ∂multiWienerMeasure κ) +
          8 * ε ^ 2 * ((∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ) +
            (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)
              ∂multiWienerMeasure κ)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 *
            (∫ ω, vecNormSq (φTil v ω) ∂multiWienerMeasure κ)) ∂nnvolume := by
  let P := multiWienerMeasure κ
  have hito_f := isMultiItoProcess_frobNormSq_residuum hH hIso hSh hf
    hf2_lp hf2_bi hφ2_bi hres_lin_bi hf_diff_bi
  have hsub := integral_sub_eq_of_isMultiItoProcess hito_f hst
  have hsub_le : Set.Ioc s t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left (zero_le (a := s))
  have hm_drift := (hito_f.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
  rw [timeMeasure_eq_nnvolume_restrict] at hm_drift
  have hint_lhs : IntegrableOn
      (fun v : ℝ≥0 ↦ ∫ ω, (∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
        (ε * ((f v ω * gradDφ k v +
          (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2) ∂P)
      (Ioc s t) nnvolume := by
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub_le]
    exact (hm_drift.integral_prod_left.integrableOn (s := Ioc 0 t)).mono_set hsub_le
  have hint_rhs := integrableOn_residuum_rhs hf2_bi hφ2_bi hres_lin_bi hst
  have hpt_int : ∀ v ∈ Ioc s t,
      (∫ ω, (∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
        (ε * ((f v ω * gradDφ k v +
          (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2) ∂P) ≤
        ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, frobNormSq (f v ω) ∂P) +
          8 * ε ^ 2 * ((∫ ω, vecNormSq (φTil v ω) ∂P) +
            (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ∂P)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P) := by
    intro v _
    have hint_f : Integrable (fun ω ↦ frobNormSq (f v ω)) P := (hf2_lp v).integrable one_le_two
    have hint_φ : Integrable (fun ω ↦ vecNormSq (φTil v ω)) P := (hφ2_lp v).integrable one_le_two
    have hint_rl : Integrable
        (fun ω ↦ vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)) P :=
      (hres_lin_lp v).integrable one_le_two
    let c1 : ℝ := ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2)
    let c2 : ℝ := 8 * ε ^ 2 / ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2)
    let c3 : ℝ := 2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2
    have h_dom : Integrable (fun ω ↦ c1 * frobNormSq (f v ω) +
        c2 * (vecNormSq (φTil v ω) + vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)) +
        c3 * vecNormSq (φTil v ω)) P :=
      ((hint_f.const_mul c1).add ((hint_φ.add hint_rl).const_mul c2)).add (hint_φ.const_mul c3)
    have hp' (ω : MultiWienerSpace κ) :
        (∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
          (ε * ((f v ω * gradDφ k v +
            (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2) ≤
        c1 * frobNormSq (f v ω) +
          c2 * (vecNormSq (φTil v ω) + vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)) +
          c3 * vecNormSq (φTil v ω) := by
      have hp := residuum_drift_pointwise_le hH hIso hSh (f v ω) (ψ v ω) (φTil v ω) (σTil v ω) v
      dsimp only [c1, c2, c3]
      rw [div_mul_eq_mul_div (8 * ε ^ 2) _ _]
      exact hp
    have h_drift_int : Integrable (fun ω ↦
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ k : κ,
          (ε * ((f v ω * gradDφ k v +
            (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
              (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
            Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2) P := by
      refine h_dom.mono' ?_ (.of_forall fun ω ↦ ?_)
      · have hb_sm (a b : Fin 2) (k : κ) : StronglyMeasurable (fun ω ↦
            (ε * ((f v ω * gradDφ k v +
              (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
                (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
              Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2) :=
          ((((hf a b).locallyBrownianIntegrable_diff k).isStronglyPredictable.mono
            (Filtration.predictable_le_prod _)).comp_measurable
            (measurable_const.prodMk measurable_id)).pow 2
        have hsum_k (a b : Fin 2) : StronglyMeasurable (fun ω ↦ ∑ k : κ,
            (ε * ((f v ω * gradDφ k v +
              (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
                (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
              Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2) := by
          rw [show (fun ω ↦ ∑ k : κ,
              (ε * ((f v ω * gradDφ k v +
                (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
                  (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
                Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2) =
              ∑ k : κ, fun ω ↦
              (ε * ((f v ω * gradDφ k v +
                (∑ i : Fin 2, (φTil v ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
                  (ε * ψ v ω) • rot90) - σTil v ω i • rot90) * gradPartialDφ i k v) -
                Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k v)) (φTil v ω)) a b)) ^ 2 by
            ext ω; simp]
          exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦ hb_sm a b k
        convert (((hsum_k 0 0).add (hsum_k 0 1)).add
          ((hsum_k 1 0).add (hsum_k 1 1))).aestronglyMeasurable using 1
        ext ω
        simp only [Fin.sum_univ_two, Pi.add_apply]
      · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
        exact hp' ω
    have hmono := integral_mono h_drift_int h_dom hp'
    have hadd1 := integral_add
      (f := fun ω ↦ c1 * frobNormSq (f v ω) +
        c2 * (vecNormSq (φTil v ω) + vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)))
      (g := fun ω ↦ c3 * vecNormSq (φTil v ω))
      ((hint_f.const_mul c1).add ((hint_φ.add hint_rl).const_mul c2))
      (hint_φ.const_mul c3)
    have hadd2 := integral_add
      (f := fun ω ↦ c1 * frobNormSq (f v ω))
      (g := fun ω ↦ c2 * (vecNormSq (φTil v ω) +
        vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)))
      (hint_f.const_mul c1) ((hint_φ.add hint_rl).const_mul c2)
    have hadd3 := integral_add
      (f := fun ω ↦ vecNormSq (φTil v ω))
      (g := fun ω ↦ vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i))
      hint_φ hint_rl
    rw [hadd1, hadd2,
      integral_const_mul c1 (fun ω ↦ frobNormSq (f v ω)),
      integral_const_mul c2
        (fun ω ↦ vecNormSq (φTil v ω) + vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i)),
      hadd3,
      integral_const_mul c3 (fun ω ↦ vecNormSq (φTil v ω))] at hmono
    dsimp only [c1, c2, c3] at hmono
    rw [div_mul_eq_mul_div (8 * ε ^ 2) _ _] at hmono
    exact hmono
  have hmono_int := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt_int
  linarith [hsub, hmono_int]

/-- **Main Proposition 1.1 (`\label{proposition}` / `\label{adda10}`)**:
for $0 \le \varepsilon^2 \le 1$, the scale-by-scale residuum $f_s$ satisfies the uniform
second-moment bound
$$\mathbb{E}|f_s|^2 \le 6368\,\varepsilon^2 \tilde\lambda(s) \qquad \forall s \ge 0.$$ -/
theorem residuum_secondMoment_bound {κ : Type*} [Fintype κ] {ε : ℝ} (hε : ε ^ 2 ≤ 1)
    {dψ : κ → ℝ≥0 → ℝ} {gradDψ dφ lapDφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (hSh : IsShellCovarianceDriver ε dψ gradDψ dφ lapDφ gradDφ gradPartialDφ dσ gradDσ)
    (hpar_dσ : ∀ (v : ℝ≥0) (i m j : Fin 2), covRate (dσ i) (fun k u ↦ gradDφ k u m j) v = 0)
    {ψ : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {φTil σTil : ℝ≥0 → MultiWienerSpace κ → Fin 2 → ℝ}
    {f : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    (hψ : IsMultiLocalItoProcess ψ (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k s _ ↦ dψ k s))
    (hφ : IsProxyCorrectorSDE ε dφ gradDφ φTil)
    (hσ : IsProxyFluxCorrectorSDE ε dψ gradDφ dσ φTil σTil)
    (hf : IsResiduumSDE ε gradDψ gradDφ gradPartialDφ ψ φTil σTil f)
    (hψ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (ψ s ω) ^ 2) 2 (multiWienerMeasure κ))
    (hψ4_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (ψ s ω) ^ 4) 2 (multiWienerMeasure κ))
    (hψ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ (ψ s ω) ^ 2))
    (hψdψ_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * ψ s ω * dψ k s))
    (hψ3dψ_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * (ψ s ω) ^ 2 * (2 * ψ s ω * dψ k s)))
    (hφ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (φTil s ω)) 2 (multiWienerMeasure κ))
    (hφ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (φTil s ω)))
    (hφ4_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ (vecNormSq (φTil s ω)) ^ 2) 2 (multiWienerMeasure κ))
    (hφ4_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ (vecNormSq (φTil s ω)) ^ 2))
    (hφ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * φTil s ω j *
          (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j))))
    (hφ4_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * vecNormSq (φTil s ω) *
          (∑ j : Fin 2, 2 * φTil s ω j *
            (ε * (dφ j k s + ∑ i : Fin 2, φTil s ω i * gradDφ k s i j)))))
    (hσ2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ vecNormSq (σTil s ω)) 2 (multiWienerMeasure κ))
    (hσ2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (σTil s ω)))
    (hσ_diff_bi : ∀ k : κ,
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ ∑ j : Fin 2, 2 * σTil s ω j *
          (ε * (dσ j k s + ∑ i : Fin 2, σTil s ω i * gradDφ k s i j +
            dψ k s * φTil s ω j))))
    (hψφ_int : ∀ s : ℝ≥0,
      Integrable (fun ω ↦ (ψ s ω) ^ 2 * vecNormSq (φTil s ω)) (multiWienerMeasure κ))
    (hf2_lp : ∀ s : ℝ≥0, MemLp (fun ω ↦ frobNormSq (f s ω)) 2 (multiWienerMeasure κ))
    (hf2_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ frobNormSq (f s ω)))
    (hres_lin_lp : ∀ s : ℝ≥0,
      MemLp (fun ω ↦ vecNormSq (fun i ↦ ε * ψ s ω * φTil s ω i - σTil s ω i)) 2
        (multiWienerMeasure κ))
    (hres_lin_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ vecNormSq (fun i ↦ ε * ψ s ω * φTil s ω i - σTil s ω i)))
    (hf_diff_bi : ∀ (a b : Fin 2) (k : κ),
      BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ 2 * f s ω a b * (ε * ((f s ω * gradDφ k s +
          (∑ i : Fin 2, (φTil s ω i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (ε * ψ s ω) • rot90) - σTil s ω i • rot90) * gradPartialDφ i k s) -
          Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k s)) (φTil s ω)) a b))))
    (s : ℝ≥0) :
    (∫ ω, frobNormSq (f s ω) ∂multiWienerMeasure κ) ≤
      6368 * ε ^ 2 * effDiffProxy ε (s : ℝ) := by
  let P := multiWienerMeasure κ
  have hito_f := isMultiItoProcess_frobNormSq_residuum hH hIso hSh hf
    hf2_lp hf2_bi hφ2_bi hres_lin_bi hf_diff_bi
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hM0_val : ∫ ω, frobNormSq (f 0 ω) ∂P = 0 := by
    have heq := hito_f.integral_eq hW_cont 0
    rw [Set.Ioc_self, setIntegral_empty] at heq
    simpa only [zero_add, add_zero, sq, zero_mul, integral_zero] using heq
  rcases eq_or_ne ε 0 with rfl | hε_ne
  · have hsub := residuum_secondMoment_le hH hIso hSh hf
      hf2_lp hf2_bi hφ2_lp hφ2_bi hres_lin_lp hres_lin_bi hf_diff_bi (zero_le (a := s))
    rw [hM0_val, sub_zero] at hsub
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, mul_zero, zero_div, add_zero, integral_zero] using hsub
  have hdψ_norm : ∀ v : ℝ≥0, covRate dψ dψ v = 1 := fun v ↦ (hIso v).1
  let M (r : ℝ) : ℝ := ∫ ω, frobNormSq (f r.toNNReal ω) ∂P
  let R (r : ℝ) : ℝ := 3184 * ε ^ 4 / (effDiffProxy ε r) ^ 2
  have hM0 : M 0 = 0 := by dsimp only [M]; rw [Real.toNNReal_zero]; exact hM0_val
  have hM_cont : ContinuousOn M (Ici 0) :=
    ((continuous_integral_of_isMultiItoProcess hito_f).comp continuous_real_toNNReal).continuousOn
  have hR_cont : ContinuousOn R (Ici 0) := by
    refine continuousOn_const.div ?_ fun r hr ↦ pow_ne_zero 2 (effDiffProxy_ne_zero hr)
    exact (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.pow 2
  have hM_le : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ →
      M r₂ - M r₁ ≤ ∫ v in r₁..r₂, ((1 / 2 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) := by
    intro r₁ r₂ hr₁ hr₁₂
    have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
    let s₁ : ℝ≥0 := r₁.toNNReal
    let s₂ : ℝ≥0 := r₂.toNNReal
    have hs₁₂ : s₁ ≤ s₂ := Real.toNNReal_le_toNNReal hr₁₂
    have hsub := residuum_secondMoment_le hH hIso hSh hf
      hf2_lp hf2_bi hφ2_lp hφ2_bi hres_lin_lp hres_lin_bi hf_diff_bi hs₁₂
    have hpt_le : ∀ v ∈ Ioc s₁ s₂,
        (ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, frobNormSq (f v ω) ∂P) +
          8 * ε ^ 2 * ((∫ ω, vecNormSq (φTil v ω) ∂P) +
            (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ∂P)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) +
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P)) ≤
        (1 / 2 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ) := by
      intro v _
      have hlam2_sq : (effDiffProxy ε (v : ℝ)) ^ 2 = 1 + ε ^ 2 * (v : ℝ) :=
        effDiffProxy_sq v.coe_nonneg
      have h1_le_lam2 : 1 ≤ (effDiffProxy ε (v : ℝ)) ^ 2 := one_le_effDiffProxy_sq v.coe_nonneg
      have hlam2_pos : 0 < (effDiffProxy ε (v : ℝ)) ^ 2 :=
        sq_pos_of_pos (effDiffProxy_pos v.coe_nonneg)
      have hL2_pos : 0 < (scaleL (v : ℝ)) ^ 2 := sq_pos_of_pos (scaleL_pos (v : ℝ))
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
      have hφ_bd := proxyCorrector_secondMoment_le hε hH hIso hSh hφ hφ2_lp hφ2_bi hφ_diff_bi v
      have hφ_le_8L : (∫ ω, vecNormSq (φTil v ω) ∂P) ≤ 8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := by
        have h1 : 8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2 ≤
            8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / 1 := by gcongr
        linarith
      have hσ_bd := proxyFluxCorrector_secondMoment_le hε hH hIso hSh hpar_dσ hφ hσ
        hφ2_lp hφ2_bi hφ_diff_bi hσ2_lp hσ2_bi hσ_diff_bi v
      have hcross_bd :
          2 * ε ^ 2 * (∫ ω, (ψ v ω) ^ 2 * vecNormSq (φTil v ω) ∂P) ≤
            334 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := by
        rcases eq_or_ne v 0 with rfl | hv_ne
        · have hψ4_0 := (psi_second_and_fourth_moment hψ hdψ_norm hψ2_lp hψ4_lp
            hψ2_bi hψdψ_bi hψ3dψ_bi 0).2
          simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero] at hψ4_0
          have hae4 : (fun ω ↦ (ψ 0 ω) ^ 4) =ᵐ[P] 0 :=
            (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ω ↦ by positivity)
              ((hψ4_lp 0).integrable one_le_two)).mp hψ4_0
          have hint0 : ∫ ω, (ψ 0 ω) ^ 2 * vecNormSq (φTil 0 ω) ∂P = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hae4] with ω hω
            have hψ0 : ψ 0 ω = 0 := (pow_eq_zero_iff (by norm_num)).mp hω
            simp [hψ0]
          rw [hint0, mul_zero]
          positivity
        · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_ne)
          let t : ℝ := 48 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / ((effDiffProxy ε (v : ℝ)) ^ 2 * (v : ℝ))
          have ht_pos : 0 < t := by positivity
          have hpt_amgm (ω : MultiWienerSpace κ) :
              2 * (ψ v ω) ^ 2 * vecNormSq (φTil v ω) ≤
              t * (ψ v ω) ^ 4 + t⁻¹ * (vecNormSq (φTil v ω)) ^ 2 := by
            have hsq : 0 ≤ (t * (ψ v ω) ^ 2 - vecNormSq (φTil v ω)) ^ 2 := sq_nonneg _
            have hmul : 0 ≤ t⁻¹ * (t * (ψ v ω) ^ 2 - vecNormSq (φTil v ω)) ^ 2 :=
              mul_nonneg (inv_nonneg.mpr ht_pos.le) hsq
            have hid : t⁻¹ * (t * (ψ v ω) ^ 2 - vecNormSq (φTil v ω)) ^ 2 =
                (t⁻¹ * t) * t * (ψ v ω) ^ 4 - 2 * (t⁻¹ * t) * (ψ v ω) ^ 2 * vecNormSq (φTil v ω) +
                t⁻¹ * (vecNormSq (φTil v ω)) ^ 2 := by ring
            rw [hid, inv_mul_cancel₀ ht_pos.ne'] at hmul
            linarith
          have hint_amgm :
              (∫ ω, (ψ v ω) ^ 2 * vecNormSq (φTil v ω) ∂P) ≤
              (1 / 2) * (t * (∫ ω, (ψ v ω) ^ 4 ∂P) +
                t⁻¹ * (∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P)) := by
            have hint_sum_am : Integrable
                (fun ω ↦ t * (ψ v ω) ^ 4 + t⁻¹ * (vecNormSq (φTil v ω)) ^ 2) P :=
              (((hψ4_lp v).integrable one_le_two).const_mul t).add
                (((hφ4_lp v).integrable one_le_two).const_mul t⁻¹)
            have h1 := integral_mono ((hψφ_int v).const_mul 2) hint_sum_am
              (fun ω ↦ by
                have hp := hpt_amgm ω
                linarith)
            have hadd_am := integral_add
              (f := fun ω ↦ t * (ψ v ω) ^ 4)
              (g := fun ω ↦ t⁻¹ * (vecNormSq (φTil v ω)) ^ 2)
              (((hψ4_lp v).integrable one_le_two).const_mul t)
              (((hφ4_lp v).integrable one_le_two).const_mul t⁻¹)
            rw [integral_const_mul 2 (fun ω ↦ (ψ v ω) ^ 2 * vecNormSq (φTil v ω)),
              hadd_am,
              integral_const_mul t (fun ω ↦ (ψ v ω) ^ 4),
              integral_const_mul t⁻¹ (fun ω ↦ (vecNormSq (φTil v ω)) ^ 2)] at h1
            linarith
          have hψ4_v := (psi_second_and_fourth_moment hψ hdψ_norm hψ2_lp hψ4_lp
            hψ2_bi hψdψ_bi hψ3dψ_bi v).2
          have hφ4_v := proxyCorrector_fourthMoment_bound hε hH hIso hSh hφ
            hφ2_lp hφ2_bi hφ4_lp hφ4_bi hφ_diff_bi hφ4_diff_bi v
          have hratio_le : ε ^ 2 * (v : ℝ) / (effDiffProxy ε (v : ℝ)) ^ 2 ≤ 1 := by
            rw [div_le_one hlam2_pos, hlam2_sq]
            linarith
          have ht1 :
              ε ^ 2 * (t * (∫ ω, (ψ v ω) ^ 4 ∂P)) ≤ 144 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := by
            rw [hψ4_v]
            have heq : ε ^ 2 * (t * (3 * (v : ℝ) ^ 2)) =
                144 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 *
                  (ε ^ 2 * (v : ℝ) / (effDiffProxy ε (v : ℝ)) ^ 2) := by
              dsimp only [t]
              field_simp [hlam2_pos.ne', hv_pos.ne']
              ring
            rw [heq]
            have hle := mul_le_mul_of_nonneg_left hratio_le
              (by positivity : 0 ≤ 144 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2)
            linarith
          have ht2 :
              ε ^ 2 * (t⁻¹ * (∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P)) ≤
                (379 / 2) * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := by
            have hmul_le :
                ε ^ 2 * (t⁻¹ * (∫ ω, (vecNormSq (φTil v ω)) ^ 2 ∂P)) ≤
                ε ^ 2 * (t⁻¹ * (9096 * ε ^ 4 * (scaleL (v : ℝ)) ^ 4 /
                  (effDiffProxy ε (v : ℝ)) ^ 4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hφ4_v (inv_nonneg.mpr ht_pos.le)) hε2_pos.le
            have heq :
                ε ^ 2 * (t⁻¹ * (9096 * ε ^ 4 * (scaleL (v : ℝ)) ^ 4 /
                  (effDiffProxy ε (v : ℝ)) ^ 4)) =
                (379 / 2) * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 *
                  (ε ^ 2 * (v : ℝ) / (effDiffProxy ε (v : ℝ)) ^ 2) := by
              dsimp only [t]
              field_simp [hε2_pos.ne', hL2_pos.ne', hlam2_pos.ne', hv_pos.ne']
              ring
            rw [heq] at hmul_le
            have hle := mul_le_mul_of_nonneg_left hratio_le
              (by positivity : 0 ≤ (379 / 2) * ε ^ 2 * (scaleL (v : ℝ)) ^ 2)
            linarith
          nlinarith [hint_amgm, ht1, ht2, sq_nonneg ε, sq_nonneg (scaleL (v : ℝ))]
      have hrl_bd :
          (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ∂P) ≤
            388 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 := by
        have hpt_rl (ω : MultiWienerSpace κ) :
            vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ≤
            2 * ε ^ 2 * (ψ v ω) ^ 2 * vecNormSq (φTil v ω) + 2 * vecNormSq (σTil v ω) := by
          simp only [vecNormSq_apply]
          nlinarith [sq_nonneg (ε * ψ v ω * φTil v ω 0 + σTil v ω 0),
            sq_nonneg (ε * ψ v ω * φTil v ω 1 + σTil v ω 1)]
        have hint_sum_rl : Integrable
            (fun ω ↦ 2 * ε ^ 2 * ((ψ v ω) ^ 2 * vecNormSq (φTil v ω)) + 2 * vecNormSq (σTil v ω))
            P :=
          ((hψφ_int v).const_mul (2 * ε ^ 2)).add (((hσ2_lp v).integrable one_le_two).const_mul 2)
        have hint_rl := integral_mono ((hres_lin_lp v).integrable one_le_two) hint_sum_rl
          (fun ω ↦ by
            have hp := hpt_rl ω
            linarith)
        have hadd_rl := integral_add
          (f := fun ω ↦ 2 * ε ^ 2 * ((ψ v ω) ^ 2 * vecNormSq (φTil v ω)))
          (g := fun ω ↦ 2 * vecNormSq (σTil v ω))
          ((hψφ_int v).const_mul (2 * ε ^ 2))
          (((hσ2_lp v).integrable one_le_two).const_mul 2)
        rw [hadd_rl,
          integral_const_mul (2 * ε ^ 2) (fun ω ↦ (ψ v ω) ^ 2 * vecNormSq (φTil v ω)),
          integral_const_mul 2 (fun ω ↦ vecNormSq (σTil v ω))] at hint_rl
        linarith [hint_rl, hcross_bd, hσ_bd]
      have hsrc1 :
          8 * ε ^ 2 * ((∫ ω, vecNormSq (φTil v ω) ∂P) +
            (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ∂P)) /
            ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) ≤
          3168 * ε ^ 4 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
        have hnum :
            8 * ε ^ 2 * ((∫ ω, vecNormSq (φTil v ω) ∂P) +
              (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ∂P)) ≤
            3168 * ε ^ 4 * (scaleL (v : ℝ)) ^ 2 := by
          nlinarith [hφ_le_8L, hrl_bd, hε2_pos]
        calc 8 * ε ^ 2 * ((∫ ω, vecNormSq (φTil v ω) ∂P) +
              (∫ ω, vecNormSq (fun i ↦ ε * ψ v ω * φTil v ω i - σTil v ω i) ∂P)) /
              ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2)
            ≤ (3168 * ε ^ 4 * (scaleL (v : ℝ)) ^ 2) /
                ((scaleL (v : ℝ)) ^ 2 * (effDiffProxy ε (v : ℝ)) ^ 2) := by
              gcongr
          _ = 3168 * ε ^ 4 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
              field_simp [hL2_pos.ne', hlam2_pos.ne']
      have hsrc2 :
          2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P) ≤
          16 * ε ^ 4 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
        calc 2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 * (∫ ω, vecNormSq (φTil v ω) ∂P)
            ≤ 2 * ε ^ 2 / (scaleL (v : ℝ)) ^ 2 *
                (8 * ε ^ 2 * (scaleL (v : ℝ)) ^ 2 / (effDiffProxy ε (v : ℝ)) ^ 2) := by
              gcongr
          _ = 16 * ε ^ 4 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
              field_simp [hL2_pos.ne', hlam2_pos.ne']; ring
      dsimp only [M, R]
      rw [Real.toNNReal_coe]
      have hcoeff_f :
          ε ^ 2 / (2 * (effDiffProxy ε (v : ℝ)) ^ 2) * (∫ ω, frobNormSq (f v ω) ∂P) =
          (1 / 2 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * (∫ ω, frobNormSq (f v ω) ∂P) := by
        rw [hlam2_sq]
        field_simp [(one_add_sq_mul_pos v.coe_nonneg).ne']
      have h3184 :
          3168 * ε ^ 4 / (effDiffProxy ε (v : ℝ)) ^ 2 +
            16 * ε ^ 4 / (effDiffProxy ε (v : ℝ)) ^ 2 =
          3184 * ε ^ 4 / (effDiffProxy ε (v : ℝ)) ^ 2 := by
        rw [← add_div]; ring_nf
      linarith [hcoeff_f, hsrc1, hsrc2, h3184]
    have hint_lhs_int := integrableOn_residuum_rhs hf2_bi hφ2_bi hres_lin_bi hs₁₂
    have hcont_rhs : ContinuousOn (fun v : ℝ ↦
        (1 / 2 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v) (Icc 0 (s₂ : ℝ)) := by
      refine ((continuousOn_const.div ?_ fun v (hv : v ∈ Icc 0 (s₂ : ℝ)) ↦
        (one_add_sq_mul_pos hv.1).ne').mul (hM_cont.mono Icc_subset_Ici_self)).add
        (hR_cont.mono Icc_subset_Ici_self)
      fun_prop
    have hint_rhs_int : IntegrableOn
        (fun v : ℝ≥0 ↦ (1 / 2 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ))
        (Ioc s₁ s₂) nnvolume := by
      have hc_nn : ContinuousOn
          (fun v : ℝ≥0 ↦ (1 / 2 : ℝ) * ε ^ 2 / (1 + ε ^ 2 * (v : ℝ)) * M (v : ℝ) + R (v : ℝ))
          (Icc 0 s₂) :=
        hcont_rhs.comp NNReal.continuous_coe.continuousOn fun v hv ↦
          ⟨v.coe_nonneg, NNReal.coe_le_coe.mpr hv.2⟩
      exact hc_nn.integrableOn_Icc.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (zero_le (a := s₁))))
    have hmono := setIntegral_mono_on hint_lhs_int hint_rhs_int measurableSet_Ioc hpt_le
    have hconv := setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le hs₁₂ hcont_rhs
    dsimp only [M, s₁, s₂] at hsub hmono hconv ⊢
    rw [Real.coe_toNNReal r₁ hr₁, Real.coe_toNNReal r₂ hr₂] at hconv
    linarith [hsub, hmono, hconv]
  have hcomp := rpow_ode_integral_le_bound hε_ne (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hM0 hM_cont hR_cont hM_le (s : ℝ) s.coe_nonneg
  have hM_s : M (s : ℝ) = ∫ ω, frobNormSq (f s ω) ∂P := by
    dsimp only [M]; rw [Real.toNNReal_coe]
  rw [hM_s] at hcomp
  let x : ℝ := (effDiffProxy ε (s : ℝ)) ^ 2
  have hx1 : 1 ≤ x := one_le_effDiffProxy_sq s.coe_nonneg
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
  have hx_rpow : x ^ (1 / 2 : ℝ) = effDiffProxy ε (s : ℝ) := by
    dsimp only [x]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (effDiffProxy_pos s.coe_nonneg).le]
  have hint_rew :
      x ^ (1 / 2 : ℝ) *
        ∫ y in (1 : ℝ)..x, y ^ (-(1 / 2 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) =
      (3184 * ε ^ 2 * effDiffProxy ε (s : ℝ)) *
        ∫ y in (1 : ℝ)..x, y ^ (-(3 / 2 : ℝ)) := by
    rw [hx_rpow, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx1] at hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    have hsub_nn : 0 ≤ (y - 1) / ε ^ 2 := div_nonneg (sub_nonneg.mpr hy.1) hε2_pos.le
    dsimp only [R]
    have hlam2_y : (effDiffProxy ε ((y - 1) / ε ^ 2)) ^ 2 = y := by
      rw [effDiffProxy_sq hsub_nn]
      field_simp [hε2_pos.ne']; ring
    rw [hlam2_y]
    have hy_pow : y ^ (-(1 / 2 : ℝ)) * y⁻¹ = y ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy_pos]
      congr 1; ring
    calc effDiffProxy ε (s : ℝ) *
          (y ^ (-(1 / 2 : ℝ)) * ((ε ^ 2)⁻¹ * (3184 * ε ^ 4 / y)))
        = (3184 * ε ^ 2 * effDiffProxy ε (s : ℝ)) *
            (y ^ (-(1 / 2 : ℝ)) * y⁻¹) * ((ε ^ 2)⁻¹ * ε ^ 2) := by ring
      _ = (3184 * ε ^ 2 * effDiffProxy ε (s : ℝ)) * y ^ (-(3 / 2 : ℝ)) * 1 := by
          rw [hy_pow, inv_mul_cancel₀ hε2_pos.ne']
      _ = (3184 * ε ^ 2 * effDiffProxy ε (s : ℝ)) * y ^ (-(3 / 2 : ℝ)) := mul_one _
  have hker := integral_rpow_neg_three_halves_le hx1
  have hpref_nn : 0 ≤ 3184 * ε ^ 2 * effDiffProxy ε (s : ℝ) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hε2_pos.le) (effDiffProxy_pos s.coe_nonneg).le
  calc (∫ ω, frobNormSq (f s ω) ∂P)
      ≤ (3184 * ε ^ 2 * effDiffProxy ε (s : ℝ)) *
          ∫ y in (1 : ℝ)..x, y ^ (-(3 / 2 : ℝ)) := by
        change (∫ ω, frobNormSq (f s ω) ∂P) ≤
          x ^ (1 / 2 : ℝ) *
            ∫ y in (1 : ℝ)..x, y ^ (-(1 / 2 : ℝ)) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) at hcomp
        rw [hint_rew] at hcomp
        exact hcomp
    _ ≤ (3184 * ε ^ 2 * effDiffProxy ε (s : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left hker hpref_nn
    _ = 6368 * ε ^ 2 * effDiffProxy ε (s : ℝ) := by ring

end StepFour

end Papers.arxiv_2404_00709
