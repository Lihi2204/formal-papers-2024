module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2405_11195.Defs

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Verifier Risk, Stratified Sampling, Literal Eq. (32) Counterexample, and Unbiasedness

Class-conditional verifier risks, class-stratified sampling, the literal Eq. (32) normalization
discrepancy with a compiling bias counterexample, and the repaired $U$-statistic empirical risk
with exact unbiasedness and uniform bounds from Appendix A.2 of `arXiv:2405.11195v1`.

## Main declarations

- `Papers.arxiv_2405_11195.verifierLoss`, `Papers.arxiv_2405_11195.symVerifierLoss`,
  `Papers.arxiv_2405_11195.abs_symVerifierLoss_le`,
  `Papers.arxiv_2405_11195.abs_symVerifierLoss_sub_le`: binary verifier loss
  $\ell(z, v) = z l(v) + (1 - z) l(1 - v)$ and its Boolean wrapper.
- `Papers.arxiv_2405_11195.trueDiffRisk`, `Papers.arxiv_2405_11195.trueSameRisk`,
  `Papers.arxiv_2405_11195.trueVerifierRisk`: true class-conditional verifier risk $R(V)$.
- `Papers.arxiv_2405_11195.stratifiedSampleMeasure`,
  `Papers.arxiv_2405_11195.flatSampleEquiv`,
  `Papers.arxiv_2405_11195.measurePreserving_flatSampleEquiv`: independent class-stratified
  sample law on `Fin k → Fin m → 𝒳` and its flattened coordinate equivalence.
- `Papers.arxiv_2405_11195.empDiffRisk`, `Papers.arxiv_2405_11195.literalEmpSameRisk`,
  `Papers.arxiv_2405_11195.literalEmpVerifierRisk`,
  `Papers.arxiv_2405_11195.literalEmpVerifierRisk_biased_counterexample`: literal Eq. (32)
  empirical risk with denominator $(n/k)^2 - n$ and compiling counterexample refuting unbiasedness.
- `Papers.arxiv_2405_11195.empSameRisk`, `Papers.arxiv_2405_11195.empVerifierRisk`,
  `Papers.arxiv_2405_11195.integral_empVerifierRisk_eq_trueVerifierRisk`: repaired $U$-statistic
  empirical risk with denominator $m(m - 1)$ and exact unbiasedness proof.
- `Papers.arxiv_2405_11195.abs_empVerifierRisk_le`,
  `Papers.arxiv_2405_11195.abs_trueVerifierRisk_le`: uniform $2B$ bounds on empirical and true
  verifier risks.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11195v1`), Appendix
`\label{APP_PAC}` (lines 989–1022):
- Eq. (28) (lines 993–995): `verifierLoss`, `symVerifierLoss`, boundedness and Lipschitz lemmas.
- Eq. (29) (lines 999–1003): `trueDiffRisk`, `trueSameRisk`, `trueVerifierRisk`.
- Eqs. (30)–(31) (lines 1008–1014): `stratifiedSampleMeasure`.
- Eq. (32) & unbiasedness claim (lines 1016–1021): `empDiffRisk`, `literalEmpSameRisk`,
  `literalEmpVerifierRisk`, `literalEmpVerifierRisk_biased_counterexample`, `empSameRisk`,
  `empVerifierRisk`, `integral_empVerifierRisk_eq_trueVerifierRisk`.

## Formalization Notes

See `README.md#formalization-notes`: literal Eq. (32) uses denominator $(n/k)^2 - n = m^2 - km$
in $\hat{R}_{\mathcal{S}}^{(\mathrm{same})}(V)$ instead of $m(m - 1) = (n/k)(n/k - 1)$, making it
strictly biased (`literalEmpVerifierRisk_biased_counterexample`). The repaired `empSameRisk` uses
$m(m - 1)$ and satisfies exact unbiasedness (`integral_empVerifierRisk_eq_trueVerifierRisk`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_11195

/-! ### 1. Symmetric Verifier Loss and Class-Conditional True Risk -/

section VerifierLossAndTrueRisk

/-- Binary verifier loss $\ell(z, v) = z \, l(v) + (1 - z) \, l(1 - v)$ from Eq. (28). -/
def verifierLoss (l : ℝ → ℝ) (z v : ℝ) : ℝ :=
  z * l v + (1 - z) * l (1 - v)

/-- Definitional expansion of `verifierLoss`. -/
theorem verifierLoss_def (l : ℝ → ℝ) (z v : ℝ) :
    verifierLoss l z v = z * l v + (1 - z) * l (1 - v) := by rfl

@[simp]
theorem verifierLoss_zero (l : ℝ → ℝ) (v : ℝ) : verifierLoss l 0 v = l (1 - v) := by
  rw [verifierLoss_def]; ring

@[simp]
theorem verifierLoss_one (l : ℝ → ℝ) (v : ℝ) : verifierLoss l 1 v = l v := by
  rw [verifierLoss_def]; ring

/-- Boolean-indexed wrapper for the symmetric verifier loss (`false` $\mapsto z = 0$,
`true` $\mapsto z = 1$). -/
def symVerifierLoss (l : ℝ → ℝ) : Bool → ℝ → ℝ
  | false, v => verifierLoss l 0 v
  | true, v => verifierLoss l 1 v

/-- Definitional expansion of `symVerifierLoss` at `false`. -/
@[simp]
theorem symVerifierLoss_false (l : ℝ → ℝ) (v : ℝ) :
    symVerifierLoss l false v = l (1 - v) := by
  change verifierLoss l 0 v = l (1 - v); exact verifierLoss_zero l v

/-- Definitional expansion of `symVerifierLoss` at `true`. -/
@[simp]
theorem symVerifierLoss_true (l : ℝ → ℝ) (v : ℝ) :
    symVerifierLoss l true v = l v := by
  change verifierLoss l 1 v = l v; exact verifierLoss_one l v

/-- Boundedness of `l` on `[0, 1]` transfers to `symVerifierLoss l b`. -/
theorem abs_symVerifierLoss_le {l : ℝ → ℝ} {B : ℝ} (hl : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ B)
    (b : Bool) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    |symVerifierLoss l b v| ≤ B := by
  cases b
  · rw [symVerifierLoss_false]
    exact hl (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  · rw [symVerifierLoss_true]; exact hl v hv

/-- `L`-Lipschitz continuity of `l` on `[0, 1]` transfers to `symVerifierLoss l b` on `[0, 1]`. -/
theorem abs_symVerifierLoss_sub_le {l : ℝ → ℝ} {L : ℝ}
    (hl : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |l u₁ - l u₂| ≤ L * |u₁ - u₂|)
    (b : Bool) {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Icc (0 : ℝ) 1) :
    |symVerifierLoss l b v₁ - symVerifierLoss l b v₂| ≤ L * |v₁ - v₂| := by
  cases b
  · rw [symVerifierLoss_false, symVerifierLoss_false]
    refine (hl (1 - v₁) ⟨by linarith [hv₁.2], by linarith [hv₁.1]⟩
      (1 - v₂) ⟨by linarith [hv₂.2], by linarith [hv₂.1]⟩).trans_eq ?_
    rw [show (1 - v₁) - (1 - v₂) = -(v₁ - v₂) by ring, abs_neg]
  · rw [symVerifierLoss_true, symVerifierLoss_true]; exact hl v₁ hv₁ v₂ hv₂

/-- Different-class true verifier risk $R^{(\mathrm{diff})}(V)$ from Eq. (29). -/
def trueDiffRisk {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) - 1))⁻¹ *
    ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ∫ p : 𝒳 × 𝒳, ell false (V p.1 p.2) ∂((D i).prod (D j))

/-- Definitional expansion of `trueDiffRisk`. -/
theorem trueDiffRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) :
    trueDiffRisk D ell V =
      ((k : ℝ) * ((k : ℝ) - 1))⁻¹ *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ∫ p : 𝒳 × 𝒳, ell false (V p.1 p.2) ∂((D i).prod (D j)) := by rfl

/-- Same-class true verifier risk $R^{(\mathrm{same})}(V)$ from Eq. (29). -/
def trueSameRisk {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, ∫ p : 𝒳 × 𝒳, ell true (V p.1 p.2) ∂((D i).prod (D i))

/-- Definitional expansion of `trueSameRisk`. -/
theorem trueSameRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) :
    trueSameRisk D ell V =
      (k : ℝ)⁻¹ * ∑ i : Fin k, ∫ p : 𝒳 × 𝒳, ell true (V p.1 p.2) ∂((D i).prod (D i)) := by rfl

/-- Total true verifier risk $R(V) = R^{(\mathrm{diff})}(V) + R^{(\mathrm{same})}(V)$
from Eq. (29). -/
def trueVerifierRisk {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  trueDiffRisk D ell V + trueSameRisk D ell V

/-- Definitional expansion of `trueVerifierRisk`. -/
theorem trueVerifierRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (ell : Bool → ℝ → ℝ) (V : 𝒳 → 𝒳 → ℝ) :
    trueVerifierRisk D ell V = trueDiffRisk D ell V + trueSameRisk D ell V := by rfl

end VerifierLossAndTrueRisk

/-! ### 2. Stratified Sample Measure, Literal Eq. (32) Counterexample, and Unbiasedness -/

section EmpiricalRiskAndUnbiasedness

/-- Real-cast cardinality of `Finset.univ.erase i` in `Fin n` for `1 ≤ n`. -/
theorem card_erase_univ_cast {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hn, Nat.cast_one]

/-- Independent class-stratified sample measure on `Fin k → Fin m → 𝒳` with $m$ i.i.d. draws
from each class-conditional distribution `D i`. -/
def stratifiedSampleMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (m : ℕ) : Measure (Fin k → Fin m → 𝒳) :=
  Measure.pi fun i : Fin k ↦ Measure.pi fun _ : Fin m ↦ D i

/-- Definitional expansion of `stratifiedSampleMeasure`. -/
theorem stratifiedSampleMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ}
    (D : Fin k → Measure 𝒳) (m : ℕ) :
    stratifiedSampleMeasure D m =
      Measure.pi fun i : Fin k ↦ Measure.pi fun _ : Fin m ↦ D i := by rfl

instance instIsProbabilityMeasureStratifiedSampleMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k : ℕ} (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)] (m : ℕ) :
    IsProbabilityMeasure (stratifiedSampleMeasure D m) := by
  rw [stratifiedSampleMeasure_def]; infer_instance

/-- Empirical different-class verifier risk $\hat{R}_{\mathcal{S}}^{(\mathrm{diff})}(V)$
from Eq. (32). -/
def empDiffRisk {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) - 1))⁻¹ *
    ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell false (V (S i q) (S j r))

/-- Definitional expansion of `empDiffRisk`. -/
theorem empDiffRisk_def {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) :
    empDiffRisk ell S V =
      ((k : ℝ) * ((k : ℝ) - 1))⁻¹ *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell false (V (S i q) (S j r)) := by rfl

/-- Literal same-class empirical risk $\hat{R}_{\mathcal{S}}^{(\mathrm{same})}(V)$ from Eq. (32)
using the denominator $(n/k)^2 - n = m^2 - k m$. -/
def literalEmpSameRisk {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, (((m : ℝ) ^ 2 - (k : ℝ) * (m : ℝ)))⁻¹ *
    ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r))

/-- Definitional expansion of `literalEmpSameRisk`. -/
theorem literalEmpSameRisk_def {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) :
    literalEmpSameRisk ell S V =
      (k : ℝ)⁻¹ * ∑ i : Fin k, (((m : ℝ) ^ 2 - (k : ℝ) * (m : ℝ)))⁻¹ *
        ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r)) := by rfl

/-- Literal total empirical risk from Eq. (32). -/
def literalEmpVerifierRisk {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  empDiffRisk ell S V + literalEmpSameRisk ell S V

/-- Definitional expansion of `literalEmpVerifierRisk`. -/
theorem literalEmpVerifierRisk_def {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) :
    literalEmpVerifierRisk ell S V = empDiffRisk ell S V + literalEmpSameRisk ell S V := by rfl

/-- Compiling counterexample showing that the literal Eq. (32) empirical risk is strictly biased
even when $k = 2$, $m = 3$, $n = 6 > 4 = k^2$, $(n/k)^2 - n = 3 > 0$, on a constant unit loss
and constant verifier $V \equiv 1/2$ on `EuclideanSpace ℝ (Fin 1)`. -/
theorem literalEmpVerifierRisk_biased_counterexample :
    let k : ℕ := 2
    let m : ℕ := 3
    let D : Fin k → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Measure.dirac 0
    let ell : Bool → ℝ → ℝ := fun _ _ ↦ 1
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1 / 2
    0 < (m : ℝ) ^ 2 - (k : ℝ) * (m : ℝ) ∧
      trueVerifierRisk D ell V = 2 ∧
      (∫ S, literalEmpVerifierRisk ell S V ∂stratifiedSampleMeasure D m) = 3 ∧
      (∫ S, literalEmpVerifierRisk ell S V ∂stratifiedSampleMeasure D m) ≠
        trueVerifierRisk D ell V := by
  dsimp
  have hden : (0 : ℝ) < ((3 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) := by norm_num
  have htrue :
      trueVerifierRisk (k := 2) (fun _ ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ _ ↦ 1) (fun _ _ ↦ 1 / 2) = 2 := by
    rw [trueVerifierRisk_def, trueDiffRisk_def, trueSameRisk_def]
    simp only [Measure.prod_dirac, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    norm_num
  have hlit_const : ∀ S : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 1),
      literalEmpVerifierRisk (fun _ _ ↦ 1) S (fun _ _ ↦ 1 / 2) = 3 := fun S ↦ by
    rw [literalEmpVerifierRisk_def, empDiffRisk_def, literalEmpSameRisk_def]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hint :
      (∫ S, literalEmpVerifierRisk (fun _ _ ↦ 1) S (fun _ _ ↦ 1 / 2)
        ∂stratifiedSampleMeasure (k := 2) (fun _ ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
          3) = 3 := by
    simp_rw [hlit_const]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hden, htrue, hint, ?_⟩
  rw [hint, htrue]; norm_num

/-- Repaired same-class empirical risk $\hat{R}_{\mathcal{S}}^{(\mathrm{same})}(V)$ using the
unbiased $U$-statistic denominator $m(m - 1) = (n/k)(n/k - 1)$ over ordered distinct pairs. -/
def empSameRisk {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, (((m : ℝ) * ((m : ℝ) - 1)))⁻¹ *
    ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r))

/-- Definitional expansion of `empSameRisk`. -/
theorem empSameRisk_def {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) :
    empSameRisk ell S V =
      (k : ℝ)⁻¹ * ∑ i : Fin k, (((m : ℝ) * ((m : ℝ) - 1)))⁻¹ *
        ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r)) := by rfl

/-- Repaired total empirical verifier risk $\hat{R}_{\mathcal{S}}(V) =
\hat{R}_{\mathcal{S}}^{(\mathrm{diff})}(V) + \hat{R}_{\mathcal{S}}^{(\mathrm{same})}(V)$. -/
def empVerifierRisk {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) : ℝ :=
  empDiffRisk ell S V + empSameRisk ell S V

/-- Definitional expansion of `empVerifierRisk`. -/
theorem empVerifierRisk_def {𝒳 : Type*} {k m : ℕ} (ell : Bool → ℝ → ℝ)
    (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) :
    empVerifierRisk ell S V = empDiffRisk ell S V + empSameRisk ell S V := by rfl

section MarginalAndUnbiased

private def prodToSigma (k m : ℕ) : (Fin k × Fin m) ≃ ((_ : Fin k) × Fin m) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Measurable flattening equivalence `(Fin k × Fin m → 𝒳) ≃ᵐ (Fin k → Fin m → 𝒳)`. -/
def flatSampleEquiv (𝒳 : Type*) (k m : ℕ) [MeasurableSpace 𝒳] :
    (Fin k × Fin m → 𝒳) ≃ᵐ (Fin k → Fin m → 𝒳) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ 𝒳) (prodToSigma k m)).trans
    (MeasurableEquiv.piCurry (fun _ _ ↦ 𝒳))

@[simp]
theorem flatSampleEquiv_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (x : Fin k × Fin m → 𝒳) (i : Fin k) (q : Fin m) :
    flatSampleEquiv 𝒳 k m x i q = x (i, q) := by
  rw [flatSampleEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCurry,
    MeasurableEquiv.coe_piCongrLeft]
  rfl

@[simp]
theorem flatSampleEquiv_symm_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {k m : ℕ}
    (S : Fin k → Fin m → 𝒳) (p : Fin k × Fin m) :
    (flatSampleEquiv 𝒳 k m).symm S p = S p.1 p.2 := by
  rw [← flatSampleEquiv_apply ((flatSampleEquiv 𝒳 k m).symm S) p.1 p.2,
    (flatSampleEquiv 𝒳 k m).apply_symm_apply S]

/-- Flattening `flatSampleEquiv 𝒳 k m` pushes the product measure `Measure.pi (fun p ↦ D p.1)`
to `stratifiedSampleMeasure D m`. -/
theorem measurePreserving_flatSampleEquiv {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)] :
    MeasurePreserving (flatSampleEquiv 𝒳 k m)
      (Measure.pi fun p : Fin k × Fin m ↦ D p.1) (stratifiedSampleMeasure D m) := by
  have hm₁ := measurePreserving_piCongrLeft (fun p : (_ : Fin k) × Fin m ↦ D p.1) (prodToSigma k m)
  have hm₂ : MeasurePreserving (MeasurableEquiv.piCurry (fun _ _ ↦ 𝒳))
      (Measure.pi fun p : (_ : Fin k) × Fin m ↦ D p.1) (stratifiedSampleMeasure D m) := by
    rw [stratifiedSampleMeasure_def]
    exact TauCeti.measurePreserving_piCurry fun (i : Fin k) (_ : Fin m) ↦ D i
  exact hm₂.comp hm₁

private lemma measurePreserving_stratifiedSample_pair {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {i j : Fin k} {q r : Fin m} (hne : (i, q) ≠ (j, r)) :
    MeasurePreserving (fun S : Fin k → Fin m → 𝒳 ↦ (S i q, S j r))
      (stratifiedSampleMeasure D m) ((D i).prod (D j)) := by
  have hm₁ := TauCeti.measurePreserving_eval_pair (fun p : Fin k × Fin m ↦ D p.1) hne
  have hm₂ := (measurePreserving_flatSampleEquiv D (m := m)).symm
  have hcomp : (fun S : Fin k → Fin m → 𝒳 ↦ (S i q, S j r)) =
      (fun x : Fin k × Fin m → 𝒳 ↦ (x (i, q), x (j, r))) ∘ (flatSampleEquiv 𝒳 k m).symm :=
    funext fun S ↦ Prod.ext (flatSampleEquiv_symm_apply S (i, q)).symm
      (flatSampleEquiv_symm_apply S (j, r)).symm
  rw [hcomp]; exact hm₁.comp hm₂

private lemma integrable_stratified_pair {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {g : 𝒳 × 𝒳 → ℝ} (hg : Measurable g) {B : ℝ} (hbdd : ∀ p, |g p| ≤ B)
    {i j : Fin k} {q r : Fin m} (hne : (i, q) ≠ (j, r)) :
    Integrable (fun S : Fin k → Fin m → 𝒳 ↦ g (S i q, S j r))
      (stratifiedSampleMeasure D m) :=
  Integrable.of_bound
    ((hg.comp (measurePreserving_stratifiedSample_pair D hne).measurable).aestronglyMeasurable)
    B (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hbdd _))

private lemma integral_stratified_pair {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {g : 𝒳 × 𝒳 → ℝ} (hg : Measurable g) {i j : Fin k} {q r : Fin m} (hne : (i, q) ≠ (j, r)) :
    (∫ S : Fin k → Fin m → 𝒳, g (S i q, S j r) ∂stratifiedSampleMeasure D m) =
      ∫ p : 𝒳 × 𝒳, g p ∂((D i).prod (D j)) := by
  have mp := measurePreserving_stratifiedSample_pair D hne
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma integrable_empDiffRisk {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : Measurable fun p : 𝒳 × 𝒳 ↦ ell false (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ x y, |ell false (V x y)| ≤ B) :
    Integrable (fun S : Fin k → Fin m → 𝒳 ↦ empDiffRisk ell S V)
      (stratifiedSampleMeasure D m) := by
  simp_rw [empDiffRisk_def]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum (Finset.univ.erase i) fun j hj ↦
      (integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun r _ ↦
        integrable_stratified_pair D hmeas (fun p ↦ hbdd p.1 p.2)
          fun h ↦ (Finset.mem_erase.mp hj).1.symm (congrArg Prod.fst h)).const_mul _).const_mul _

private lemma integrable_empSameRisk {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : Measurable fun p : 𝒳 × 𝒳 ↦ ell true (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ x y, |ell true (V x y)| ≤ B) :
    Integrable (fun S : Fin k → Fin m → 𝒳 ↦ empSameRisk ell S V)
      (stratifiedSampleMeasure D m) := by
  simp_rw [empSameRisk_def]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_finsetSum Finset.univ fun q _ ↦
      integrable_finsetSum (Finset.univ.erase q) fun r hr ↦
        integrable_stratified_pair D hmeas (fun p ↦ hbdd p.1 p.2)
          fun h ↦ (Finset.mem_erase.mp hr).1.symm (congrArg Prod.snd h)).const_mul _).const_mul _

/-- Exact unbiasedness of the different-class empirical risk `empDiffRisk` for `trueDiffRisk`. -/
theorem integral_empDiffRisk_eq_trueDiffRisk {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (hm : 1 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : Measurable fun p : 𝒳 × 𝒳 ↦ ell false (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ x y, |ell false (V x y)| ≤ B) :
    (∫ S : Fin k → Fin m → 𝒳, empDiffRisk ell S V ∂stratifiedSampleMeasure D m) =
      trueDiffRisk D ell V := by
  have hp : ∀ (i j : Fin k) (q r : Fin m), i ≠ j →
      Integrable (fun S : Fin k → Fin m → 𝒳 ↦ ell false (V (S i q) (S j r)))
        (stratifiedSampleMeasure D m) := fun i j q r hij ↦
    integrable_stratified_pair D hmeas (fun p ↦ hbdd p.1 p.2)
      (fun h ↦ hij (congrArg Prod.fst h))
  have hi : ∀ i j : Fin k, i ≠ j →
      Integrable (fun S : Fin k → Fin m → 𝒳 ↦
        ((m : ℝ) ^ 2)⁻¹ * ∑ q : Fin m, ∑ r : Fin m, ell false (V (S i q) (S j r)))
        (stratifiedSampleMeasure D m) := fun i j hij ↦
    (integrable_finsetSum Finset.univ fun q _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦ hp i j q r hij).const_mul _
  simp_rw [empDiffRisk_def, trueDiffRisk_def, integral_const_mul]
  congr 1
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum (Finset.univ.erase i) fun j hj ↦ hi i j (Finset.mem_erase.mp hj).1.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum (Finset.univ.erase i) fun j hj ↦
    hi i j (Finset.mem_erase.mp hj).1.symm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ hp i j q r hij]
  have hsum : ∑ q : Fin m, ∫ S : Fin k → Fin m → 𝒳,
      ∑ r : Fin m, ell false (V (S i q) (S j r)) ∂stratifiedSampleMeasure D m =
      (m : ℝ) ^ 2 * ∫ p : 𝒳 × 𝒳, ell false (V p.1 p.2) ∂((D i).prod (D j)) := by
    have hq : ∀ q : Fin m, ∫ S : Fin k → Fin m → 𝒳,
        ∑ r : Fin m, ell false (V (S i q) (S j r)) ∂stratifiedSampleMeasure D m =
        (m : ℝ) * ∫ p : 𝒳 × 𝒳, ell false (V p.1 p.2) ∂((D i).prod (D j)) := fun q ↦ by
      rw [integral_finsetSum Finset.univ fun r _ ↦ hp i j q r hij]
      simp_rw [integral_stratified_pair D hmeas (fun h ↦ hij (congrArg Prod.fst h)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum]; field_simp

/-- Exact unbiasedness of the repaired same-class empirical risk `empSameRisk` for
`trueSameRisk`. -/
theorem integral_empSameRisk_eq_trueSameRisk {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : Measurable fun p : 𝒳 × 𝒳 ↦ ell true (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ x y, |ell true (V x y)| ≤ B) :
    (∫ S : Fin k → Fin m → 𝒳, empSameRisk ell S V ∂stratifiedSampleMeasure D m) =
      trueSameRisk D ell V := by
  have hp : ∀ (i : Fin k) (q r : Fin m), q ≠ r →
      Integrable (fun S : Fin k → Fin m → 𝒳 ↦ ell true (V (S i q) (S i r)))
        (stratifiedSampleMeasure D m) := fun i q r hqr ↦
    integrable_stratified_pair D hmeas (fun p ↦ hbdd p.1 p.2)
      (fun h ↦ hqr (congrArg Prod.snd h))
  have hi : ∀ i : Fin k,
      Integrable (fun S : Fin k → Fin m → 𝒳 ↦
        (((m : ℝ) * ((m : ℝ) - 1)))⁻¹ *
          ∑ q : Fin m, ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r)))
        (stratifiedSampleMeasure D m) := fun i ↦
    (integrable_finsetSum Finset.univ fun q _ ↦
      integrable_finsetSum (Finset.univ.erase q) fun r hr ↦
        hp i q r (Finset.mem_erase.mp hr).1.symm).const_mul _
  simp_rw [empSameRisk_def, trueSameRisk_def, integral_const_mul]
  congr 1
  rw [integral_finsetSum Finset.univ fun i _ ↦ hi i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦
    integrable_finsetSum (Finset.univ.erase q) fun r hr ↦
      hp i q r (Finset.mem_erase.mp hr).1.symm]
  have hq : ∀ q : Fin m, ∫ S : Fin k → Fin m → 𝒳,
      ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r)) ∂stratifiedSampleMeasure D m =
      ((m : ℝ) - 1) * ∫ p : 𝒳 × 𝒳, ell true (V p.1 p.2) ∂((D i).prod (D i)) := fun q ↦ by
    rw [integral_finsetSum (Finset.univ.erase q) fun r hr ↦
        hp i q r (Finset.mem_erase.mp hr).1.symm,
      Finset.sum_congr rfl (fun r hr ↦ integral_stratified_pair D hmeas fun h ↦
        (Finset.mem_erase.mp hr).1.symm (congrArg Prod.snd h)),
      Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast (by omega : 1 ≤ m)]
  simp_rw [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  field_simp

/-- Exact unbiasedness of the repaired total empirical verifier risk `empVerifierRisk` for
`trueVerifierRisk`. -/
theorem integral_empVerifierRisk_eq_trueVerifierRisk {𝒳 : Type*} [MeasurableSpace 𝒳]
    {k m : ℕ} (hm : 2 ≤ m) (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ b x y, |ell b (V x y)| ≤ B) :
    (∫ S : Fin k → Fin m → 𝒳, empVerifierRisk ell S V ∂stratifiedSampleMeasure D m) =
      trueVerifierRisk D ell V := by
  simp_rw [empVerifierRisk_def, trueVerifierRisk_def]
  rw [integral_add (integrable_empDiffRisk D (hmeas false) (hbdd false))
      (integrable_empSameRisk D (hmeas true) (hbdd true)),
    integral_empDiffRisk_eq_trueDiffRisk (by omega : 1 ≤ m) D (hmeas false) (hbdd false),
    integral_empSameRisk_eq_trueSameRisk hm D (hmeas true) (hbdd true)]

/-- Uniform bound on normalized finite-set averages. -/
theorem abs_avg_le_const {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    (hcard : (s.card : ℝ) = c) (f : ι → ℝ) {B : ℝ} (hf : ∀ i ∈ s, |f i| ≤ B) :
    |c⁻¹ * ∑ i ∈ s, f i| ≤ B := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hf)) (inv_nonneg.mpr hc.le)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ hc.ne']

/-- Uniform bound on product-measure integrals of uniformly bounded measurable functions. -/
theorem abs_integral_prod_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : 𝒳 × 𝒳 → ℝ} (hg : Measurable g) {B : ℝ} (hbdd : ∀ x y, |g (x, y)| ≤ B) :
    |∫ p : 𝒳 × 𝒳, g p ∂(μ.prod ν)| ≤ B := by
  have hint : Integrable g (μ.prod ν) := Integrable.of_bound hg.aestronglyMeasurable B
    (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (hbdd p.1 p.2))
  calc |∫ p : 𝒳 × 𝒳, g p ∂(μ.prod ν)|
      ≤ ∫ p : 𝒳 × 𝒳, |g p| ∂(μ.prod ν) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
    _ ≤ ∫ _ : 𝒳 × 𝒳, B ∂(μ.prod ν) :=
          integral_mono hint.abs (integrable_const B) fun p ↦ hbdd p.1 p.2
    _ = B := by simp

/-- Uniform boundedness of `empDiffRisk` by `B` whenever `2 ≤ k`, `1 ≤ m`, and
`|ell b (V x y)| ≤ B`. -/
theorem abs_empDiffRisk_le {𝒳 : Type*} {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ell : Bool → ℝ → ℝ) (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) {B : ℝ}
    (hbdd : ∀ b x y, |ell b (V x y)| ≤ B) :
    |empDiffRisk ell S V| ≤ B := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [show empDiffRisk ell S V = (k : ℝ)⁻¹ * ∑ i : Fin k, ((k : ℝ) - 1)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, (m : ℝ)⁻¹ * ∑ q : Fin m, (m : ℝ)⁻¹ *
        ∑ r : Fin m, ell false (V (S i q) (S j r)) by
    rw [empDiffRisk_def]; simp_rw [← Finset.mul_sum]
    have hk_ne := hk0.ne'; have hk1_ne := hk1.ne'; have hm_ne := hm0.ne'; field_simp]
  refine abs_avg_le_const Finset.univ hk0 (by simp) _ fun i _ ↦
    abs_avg_le_const (Finset.univ.erase i) hk1 (card_erase_univ_cast (by omega : 1 ≤ k) i) _
      fun j _ ↦ abs_avg_le_const Finset.univ hm0 (by simp) _ fun q _ ↦
        abs_avg_le_const Finset.univ hm0 (by simp) _ fun r _ ↦ hbdd false (S i q) (S j r)

/-- Uniform boundedness of `empSameRisk` by `B` whenever `1 ≤ k`, `2 ≤ m`, and
`|ell b (V x y)| ≤ B`. -/
theorem abs_empSameRisk_le {𝒳 : Type*} {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (ell : Bool → ℝ → ℝ) (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) {B : ℝ}
    (hbdd : ∀ b x y, |ell b (V x y)| ≤ B) :
    |empSameRisk ell S V| ≤ B := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  rw [show empSameRisk ell S V = (k : ℝ)⁻¹ * ∑ i : Fin k, (m : ℝ)⁻¹ * ∑ q : Fin m,
      ((m : ℝ) - 1)⁻¹ * ∑ r ∈ Finset.univ.erase q, ell true (V (S i q) (S i r)) by
    rw [empSameRisk_def]; simp_rw [← Finset.mul_sum]
    have hk_ne := hk0.ne'; have hm_ne := hm0.ne'; have hm1_ne := hm1.ne'; field_simp]
  refine abs_avg_le_const Finset.univ hk0 (by simp) _ fun i _ ↦
    abs_avg_le_const Finset.univ hm0 (by simp) _ fun q _ ↦
      abs_avg_le_const (Finset.univ.erase q) hm1 (card_erase_univ_cast (by omega : 1 ≤ m) q) _
        fun r _ ↦ hbdd true (S i q) (S i r)

/-- Uniform boundedness of `empVerifierRisk` by `2 * B` whenever `2 ≤ k`, `2 ≤ m`, and
`|ell b (V x y)| ≤ B`. -/
theorem abs_empVerifierRisk_le {𝒳 : Type*} {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (ell : Bool → ℝ → ℝ) (S : Fin k → Fin m → 𝒳) (V : 𝒳 → 𝒳 → ℝ) {B : ℝ}
    (hbdd : ∀ b x y, |ell b (V x y)| ≤ B) :
    |empVerifierRisk ell S V| ≤ 2 * B := by
  rw [empVerifierRisk_def]
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_empDiffRisk_le hk (by omega : 1 ≤ m) ell S V hbdd)
    (abs_empSameRisk_le (by omega : 1 ≤ k) hm ell S V hbdd)).trans_eq (by ring))

/-- Uniform boundedness of `trueDiffRisk` by `B` whenever `2 ≤ k`, `ell false ∘ V` is product
measurable, and `|ell false (V x y)| ≤ B`. -/
theorem abs_trueDiffRisk_le {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ} (hk : 2 ≤ k)
    (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : Measurable fun p : 𝒳 × 𝒳 ↦ ell false (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ x y, |ell false (V x y)| ≤ B) :
    |trueDiffRisk D ell V| ≤ B := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  rw [show trueDiffRisk D ell V = (k : ℝ)⁻¹ * ∑ i : Fin k, ((k : ℝ) - 1)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, ∫ p : 𝒳 × 𝒳, ell false (V p.1 p.2) ∂((D i).prod (D j)) by
    rw [trueDiffRisk_def]; simp_rw [← Finset.mul_sum]
    have hk_ne := hk0.ne'; have hk1_ne := hk1.ne'; field_simp]
  refine abs_avg_le_const Finset.univ hk0 (by simp) _ fun i _ ↦
    abs_avg_le_const (Finset.univ.erase i) hk1 (card_erase_univ_cast (by omega : 1 ≤ k) i) _
      fun j _ ↦ abs_integral_prod_le (D i) (D j) hmeas hbdd

/-- Uniform boundedness of `trueSameRisk` by `B` whenever `1 ≤ k`, `ell true ∘ V` is product
measurable, and `|ell true (V x y)| ≤ B`. -/
theorem abs_trueSameRisk_le {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ} (hk : 1 ≤ k)
    (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : Measurable fun p : 𝒳 × 𝒳 ↦ ell true (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ x y, |ell true (V x y)| ≤ B) :
    |trueSameRisk D ell V| ≤ B := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [trueSameRisk_def]
  exact abs_avg_le_const Finset.univ hk0 (by simp) _ fun i _ ↦
    abs_integral_prod_le (D i) (D i) hmeas hbdd

/-- Uniform boundedness of `trueVerifierRisk` by `2 * B` whenever `2 ≤ k`, `ell b ∘ V` is
product measurable, and `|ell b (V x y)| ≤ B`. -/
theorem abs_trueVerifierRisk_le {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ} (hk : 2 ≤ k)
    (D : Fin k → Measure 𝒳) [∀ i, IsProbabilityMeasure (D i)]
    {ell : Bool → ℝ → ℝ} {V : 𝒳 → 𝒳 → ℝ}
    (hmeas : ∀ b, Measurable fun p : 𝒳 × 𝒳 ↦ ell b (V p.1 p.2))
    {B : ℝ} (hbdd : ∀ b x y, |ell b (V x y)| ≤ B) :
    |trueVerifierRisk D ell V| ≤ 2 * B := by
  rw [trueVerifierRisk_def]
  exact (abs_add_le _ _).trans ((add_le_add
    (abs_trueDiffRisk_le hk D (hmeas false) (hbdd false))
    (abs_trueSameRisk_le (by omega : 1 ≤ k) D (hmeas true) (hbdd true))).trans_eq (by ring))

end MarginalAndUnbiased

end EmpiricalRiskAndUnbiasedness

end Papers.arxiv_2405_11195
