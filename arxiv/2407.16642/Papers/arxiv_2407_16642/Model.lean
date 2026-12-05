module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, Ariel Avital, "Sharp
   bounds on aggregate expert error", arXiv:2407.16642 (v1), https://arxiv.org/abs/2407.16642v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conditionally Independent Binary Expert Model and Bayes-Optimal Rule

Formalizes the Naive Bayes / conditionally independent binary expert aggregation setup of
Kontorovich and Avital (`arXiv:2407.16642v1`, Section 1 and Section 4.1) on canonical `PMF`
and `MeasureTheory` carriers (`Bool`, `Fin n → Bool`, `ProbabilityTheory.IsProbDist.toPMF`,
and `ProbabilityTheory.prodPMF`).

## Main declarations

- `Papers.arxiv_2407_16642.compProb`: probability complement $\bar{\varphi} = 1 - \varphi$.
- `Papers.arxiv_2407_16642.balancedAccuracy`: balanced accuracy
  $\pi_i = (\psi_i + \eta_i) / 2$.
- `Papers.arxiv_2407_16642.bernoulliPMF`: Bernoulli `PMF Bool` with parameter $p \in [0, 1]$.
- `Papers.arxiv_2407_16642.prodBernoulliPMF`: $n$-fold product Bernoulli `PMF (Fin n → Bool)`.
- `Papers.arxiv_2407_16642.jointExpertPMF`: joint distribution of $(Y, X)$ on
  `Bool × (Fin n → Bool)` with prior $\theta$ and conditionally independent sensitivities $\psi$
  and specificities $\eta$.
- `Papers.arxiv_2407_16642.errorProb`: error probability $\mathbb{P}(f(X) \neq Y)$ of a
  decision rule $f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathrm{Bool}$.
- `Papers.arxiv_2407_16642.logLikelihoodScore` and `Papers.arxiv_2407_16642.bayesOptimalRule`:
  log-likelihood-ratio score and Bayes-optimal decision rule $f^{\mathrm{OPT}}$.

## Source correspondence

- `alt2025.tex`, Section 1 (`eq:psi`, `eq:eta`, `eq:fopt`) and Section 4.1 (`eq:NP-prod`,
  `eq:NP-log`).

## Formalization Notes

- In `alt2025.tex` (`eq:fopt`, lines 324–340), the unscaled $\log(\theta / (1 - \theta))$ term is
  added directly to $\sum_{i=1}^n ((2 X_i - 1)\log \alpha_i + \log \beta_i)$, which omits a
  factor of $2$ in front of $\log(\theta / (1 - \theta))$ when $\theta \neq 1/2$, and uses
  $\mathrm{sign} \in \{-1, +1\}$ rather than the $\{0, 1\}$-valued indicator
  $\mathbf{1}[\cdot \ge 0]$ used in `eq:NP-log` (lines 865–870). We define `bayesOptimalRule`
  via the exact log-likelihood ratio `eq:NP-log` and prove the identity relating it to
  $\alpha_i, \beta_i$.
-/

public section

namespace Papers.arxiv_2407_16642

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Probability complement $\bar{\varphi} := 1 - \varphi$. -/
def compProb (p : ℝ) : ℝ := 1 - p

lemma compProb_def (p : ℝ) : compProb p = 1 - p := by
  unfold compProb
  rfl

@[simp]
lemma compProb_apply (p : ℝ) : compProb p = 1 - p := by
  unfold compProb
  rfl

lemma compProb_zero : compProb 0 = 1 := by simp [compProb]

lemma compProb_one : compProb 1 = 0 := by simp [compProb]

lemma compProb_compProb (p : ℝ) : compProb (compProb p) = p := by
  simp [compProb]

lemma compProb_pos_iff {p : ℝ} : 0 < compProb p ↔ p < 1 := by
  simp [compProb]

lemma compProb_lt_one_iff {p : ℝ} : compProb p < 1 ↔ 0 < p := by
  simp [compProb]

lemma compProb_nonneg_iff {p : ℝ} : 0 ≤ compProb p ↔ p ≤ 1 := by
  simp [compProb]

lemma compProb_le_one_iff {p : ℝ} : compProb p ≤ 1 ↔ 0 ≤ p := by
  simp [compProb]

lemma compProb_half : compProb (1 / 2 : ℝ) = 1 / 2 := by
  norm_num [compProb]

/-- Balanced accuracy $\pi_i := (\psi_i + \eta_i) / 2$ of expert $i$. -/
noncomputable def balancedAccuracy {n : ℕ} (ψ η : Fin n → ℝ) (i : Fin n) : ℝ :=
  (ψ i + η i) / 2

lemma balancedAccuracy_def {n : ℕ} (ψ η : Fin n → ℝ) (i : Fin n) :
    balancedAccuracy ψ η i = (ψ i + η i) / 2 := by
  unfold balancedAccuracy
  rfl

@[simp]
lemma balancedAccuracy_apply {n : ℕ} (ψ η : Fin n → ℝ) (i : Fin n) :
    balancedAccuracy ψ η i = (ψ i + η i) / 2 := by
  unfold balancedAccuracy
  rfl

lemma balancedAccuracy_self {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    balancedAccuracy p p i = p i := by
  simp [balancedAccuracy]

lemma balancedAccuracy_mem_Ioo {n : ℕ} {ψ η : Fin n → ℝ}
    (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (i : Fin n) :
    0 < balancedAccuracy ψ η i ∧ balancedAccuracy ψ η i < 1 := by
  constructor <;> linarith [hψ0 i, hψ1 i, hη0 i, hη1 i, balancedAccuracy_apply ψ η i]

lemma balancedAccuracy_mem_Icc {n : ℕ} {ψ η : Fin n → ℝ}
    (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (i : Fin n) :
    0 ≤ balancedAccuracy ψ η i ∧ balancedAccuracy ψ η i ≤ 1 := by
  constructor <;> linarith [hψ0 i, hψ1 i, hη0 i, hη1 i, balancedAccuracy_apply ψ η i]

lemma four_mul_balancedAccuracy_mul_compProb (ψ η : ℝ) :
    4 * ((ψ + η) / 2) * compProb ((ψ + η) / 2) = 1 - (ψ - compProb η) ^ 2 := by
  simp only [compProb]
  ring

lemma four_mul_balancedAccuracy_eq_prod (ψ η : ℝ) :
    4 * ((ψ + η) / 2) * compProb ((ψ + η) / 2) = (ψ + η) * (2 - ψ - η) := by
  simp only [compProb]
  ring

private lemma isProbDist_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (fun b : Bool ↦ if b then p else compProb p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b
    · exact compProb_nonneg_iff.mpr hp1
    · exact hp0
  · rw [Fintype.sum_bool]
    simp [compProb]

/-- Bernoulli probability mass function on `Bool` with success probability $p \in [0, 1]$. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (isProbDist_bernoulliBool hp0 hp1).toPMF

@[simp]
lemma bernoulliPMF_apply_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
  rw [bernoulliPMF, ProbabilityTheory.IsProbDist.toPMF_apply]
  simp

@[simp]
lemma bernoulliPMF_apply_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (compProb p) := by
  rw [bernoulliPMF, ProbabilityTheory.IsProbDist.toPMF_apply]
  simp

lemma bernoulliPMF_toProbDist_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1).toProbDist true = p := by
  rw [bernoulliPMF, ProbabilityTheory.IsProbDist.toProbDist_toPMF]
  simp

lemma bernoulliPMF_toProbDist_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1).toProbDist false = compProb p := by
  rw [bernoulliPMF, ProbabilityTheory.IsProbDist.toProbDist_toPMF]
  simp

lemma bernoulliPMF_toProbDist_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < (bernoulliPMF p hp0.le hp1.le).toProbDist b := by
  cases b
  · rw [bernoulliPMF_toProbDist_false]
    exact compProb_pos_iff.mpr hp1
  · rw [bernoulliPMF_toProbDist_true]
    exact hp0

/-- Product Bernoulli probability mass function $\mathrm{Ber}(p)$ on `Fin n → Bool`. -/
noncomputable def prodBernoulliPMF {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : PMF (Fin n → Bool) :=
  ProbabilityTheory.prodPMF fun i ↦ bernoulliPMF (p i) (hp0 i) (hp1 i)

lemma prodBernoulliPMF_def {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    prodBernoulliPMF p hp0 hp1 =
      ProbabilityTheory.prodPMF fun i ↦ bernoulliPMF (p i) (hp0 i) (hp1 i) := by
  unfold prodBernoulliPMF
  rfl

lemma prodBernoulliPMF_toProbDist_apply {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (x : Fin n → Bool) :
    (prodBernoulliPMF p hp0 hp1).toProbDist x =
      ∏ i : Fin n, if x i then p i else compProb (p i) := by
  rw [prodBernoulliPMF, ProbabilityTheory.toProbDist_prodPMF,
    ProbabilityTheory.prodTypeDist_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact bernoulliPMF_toProbDist_false (p i) (hp0 i) (hp1 i)
  · simp only [↓reduceIte]
    exact bernoulliPMF_toProbDist_true (p i) (hp0 i) (hp1 i)

lemma prodBernoulliPMF_toProbDist_pos {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (x : Fin n → Bool) :
    0 < (prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist x := by
  rw [prodBernoulliPMF_toProbDist_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  cases x i
  · simp [hp1 i]
  · simp [hp0 i]

lemma prodBernoulliPMF_zero (p : Fin 0 → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (x : Fin 0 → Bool) :
    (prodBernoulliPMF p hp0 hp1).toProbDist x = 1 := by
  rw [prodBernoulliPMF_toProbDist_apply]
  simp

lemma prodBernoulliPMF_succ {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (x : Fin (n + 1) → Bool) :
    (prodBernoulliPMF p hp0 hp1).toProbDist x =
      (if x 0 then p 0 else compProb (p 0)) *
        (prodBernoulliPMF (Fin.tail p) (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ)).toProbDist
          (Fin.tail x) := by
  have htail0 : ∀ i : Fin n, 0 ≤ Fin.tail p i := fun i ↦ hp0 i.succ
  have htail1 : ∀ i : Fin n, Fin.tail p i ≤ 1 := fun i ↦ hp1 i.succ
  rw [prodBernoulliPMF_toProbDist_apply p hp0 hp1 x,
    prodBernoulliPMF_toProbDist_apply (Fin.tail p) htail0 htail1 (Fin.tail x),
    Fin.prod_univ_succ]
  rfl

/-- Joint probability mass function of the true label $Y \in \mathrm{Bool}$ and expert votes
$X \in \mathrm{Fin}\, n \to \mathrm{Bool}$ with prior $\theta$, sensitivities $\psi$, and
specificities $\eta$. -/
noncomputable def jointExpertPMF {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) : PMF (Bool × (Fin n → Bool)) :=
  (bernoulliPMF θ hθ0 hθ1).bind fun y ↦
    if y then
      (prodBernoulliPMF ψ hψ0 hψ1).map fun x ↦ (true, x)
    else
      (prodBernoulliPMF (fun i ↦ compProb (η i))
        (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
        (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).map fun x ↦ (false, x)

lemma jointExpertPMF_def {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) :
    jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 =
      (bernoulliPMF θ hθ0 hθ1).bind fun y ↦
        if y then
          (prodBernoulliPMF ψ hψ0 hψ1).map fun x ↦ (true, x)
        else
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
            (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).map fun x ↦ (false, x) := by
  unfold jointExpertPMF
  rfl

lemma jointExpertPMF_apply_true {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (x : Fin n → Bool) :
    jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 (true, x) =
      ENNReal.ofReal θ * prodBernoulliPMF ψ hψ0 hψ1 x := by
  rw [jointExpertPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.map_apply]

lemma jointExpertPMF_apply_false {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (x : Fin n → Bool) :
    jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 (false, x) =
      ENNReal.ofReal (compProb θ) *
        prodBernoulliPMF (fun i ↦ compProb (η i))
          (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
          (fun i ↦ compProb_le_one_iff.mpr (hη0 i)) x := by
  rw [jointExpertPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.map_apply]

lemma jointExpertPMF_toProbDist_true {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (x : Fin n → Bool) :
    (jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1).toProbDist (true, x) =
      θ * (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x := by
  simp [PMF.toProbDist_apply, jointExpertPMF_apply_true, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hθ0]

lemma jointExpertPMF_toProbDist_false {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (x : Fin n → Bool) :
    (jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1).toProbDist (false, x) =
      compProb θ *
        (prodBernoulliPMF (fun i ↦ compProb (η i))
          (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
          (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x := by
  rw [PMF.toProbDist_apply, jointExpertPMF_apply_false, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (compProb_nonneg_iff.mpr hθ1), PMF.toProbDist_apply]

/-- The marginal distribution of $Y$ under `jointExpertPMF` is `bernoulliPMF θ`. -/
lemma map_fst_jointExpertPMF {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) :
    (jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1).map Prod.fst = bernoulliPMF θ hθ0 hθ1 := by
  rw [jointExpertPMF, PMF.map_bind]
  have hfun : (fun y : Bool ↦
      (if y then (prodBernoulliPMF ψ hψ0 hψ1).map (fun x ↦ (true, x))
       else (prodBernoulliPMF (fun i ↦ compProb (η i))
         (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
         (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).map (fun x ↦ (false, x))).map Prod.fst) =
      pure := by
    funext y
    cases y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [PMF.map_comp]
      exact PMF.map_const _ false
    · simp only [↓reduceIte]
      rw [PMF.map_comp]
      exact PMF.map_const _ true
  rw [hfun]
  exact PMF.bind_pure (bernoulliPMF θ hθ0 hθ1)

/-- Sensitivity identity (`eq:psi`): $\mathbb{P}(X_i = 1 \mid Y = 1) = \psi_i$. -/
lemma cond_sensitivity_eq {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (i : Fin n) :
    (∑ x : Fin n → Bool, if x i = true then
      (jointExpertPMF θ hθ0.le hθ1 ψ η hψ0 hψ1 hη0 hη1).toProbDist (true, x) else 0) / θ =
      ψ i := by
  have hsum :
      (∑ x : Fin n → Bool, if x i = true then
        (jointExpertPMF θ hθ0.le hθ1 ψ η hψ0 hψ1 hη0 hη1).toProbDist (true, x) else 0) =
      θ * ψ i := by
    let P := prodBernoulliPMF ψ hψ0 hψ1
    have hmap : P.map (fun x ↦ x i) = bernoulliPMF (ψ i) (hψ0 i) (hψ1 i) :=
      ProbabilityTheory.map_eval_prodPMF
        (fun j ↦ bernoulliPMF (ψ j) (hψ0 j) (hψ1 j)) i
    have htrue := DFunLike.congr_fun hmap true
    rw [PMF.map_apply, tsum_fintype] at htrue
    have hreal := congrArg ENNReal.toReal htrue
    rw [bernoulliPMF_apply_true, ENNReal.toReal_ofReal (hψ0 i)] at hreal
    have htoReal :
        (∑ a : Fin n → Bool, if true = a i then P.toProbDist a else 0) = ψ i := by
      rw [← hreal, ENNReal.toReal_sum (fun b _ ↦ by
        by_cases hb : true = b i
        · simp [hb, P.apply_ne_top]
        · simp [hb])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hai : true = a i <;> simp [hai, PMF.toProbDist_apply]
    calc
      (∑ x : Fin n → Bool, if x i = true then
          (jointExpertPMF θ hθ0.le hθ1 ψ η hψ0 hψ1 hη0 hη1).toProbDist (true, x) else 0)
        = ∑ x : Fin n → Bool, θ * (if true = x i then P.toProbDist x else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [jointExpertPMF_toProbDist_true]
          by_cases hxi : x i = true <;> simp [hxi, P]
      _ = θ * ∑ x : Fin n → Bool, if true = x i then P.toProbDist x else 0 := by
          rw [← Finset.mul_sum]
      _ = θ * ψ i := by rw [htoReal]
  rw [hsum, mul_div_cancel_left₀ _ hθ0.ne']

/-- Specificity identity (`eq:eta`): $\mathbb{P}(X_i = 0 \mid Y = 0) = \eta_i$. -/
lemma cond_specificity_eq {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) (i : Fin n) :
    (∑ x : Fin n → Bool, if x i = false then
      (jointExpertPMF θ hθ0 hθ1.le ψ η hψ0 hψ1 hη0 hη1).toProbDist (false, x) else 0) /
        compProb θ = η i := by
  let q : Fin n → ℝ := fun j ↦ compProb (η j)
  have hq0 : ∀ j, 0 ≤ q j := fun j ↦ compProb_nonneg_iff.mpr (hη1 j)
  have hq1 : ∀ j, q j ≤ 1 := fun j ↦ compProb_le_one_iff.mpr (hη0 j)
  have hsum :
      (∑ x : Fin n → Bool, if x i = false then
        (jointExpertPMF θ hθ0 hθ1.le ψ η hψ0 hψ1 hη0 hη1).toProbDist (false, x) else 0) =
      compProb θ * η i := by
    let Q := prodBernoulliPMF q hq0 hq1
    have hmap : Q.map (fun x ↦ x i) = bernoulliPMF (q i) (hq0 i) (hq1 i) :=
      ProbabilityTheory.map_eval_prodPMF
        (fun j ↦ bernoulliPMF (q j) (hq0 j) (hq1 j)) i
    have hfalse := DFunLike.congr_fun hmap false
    rw [PMF.map_apply, tsum_fintype] at hfalse
    have hreal := congrArg ENNReal.toReal hfalse
    rw [bernoulliPMF_apply_false, ENNReal.toReal_ofReal (compProb_nonneg_iff.mpr (hq1 i)),
      compProb_compProb] at hreal
    have htoReal :
        (∑ a : Fin n → Bool, if false = a i then Q.toProbDist a else 0) = η i := by
      rw [← hreal, ENNReal.toReal_sum (fun b _ ↦ by
        by_cases hb : false = b i
        · simp [hb, Q.apply_ne_top]
        · simp [hb])]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hai : false = a i <;> simp [hai, PMF.toProbDist_apply]
    calc
      (∑ x : Fin n → Bool, if x i = false then
          (jointExpertPMF θ hθ0 hθ1.le ψ η hψ0 hψ1 hη0 hη1).toProbDist (false, x) else 0)
        = ∑ x : Fin n → Bool, compProb θ * (if false = x i then Q.toProbDist x else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [jointExpertPMF_toProbDist_false]
          by_cases hxi : x i = false <;> simp [hxi, Q, q]
      _ = compProb θ * ∑ x : Fin n → Bool, if false = x i then Q.toProbDist x else 0 := by
          rw [← Finset.mul_sum]
      _ = compProb θ * η i := by rw [htoReal]
  rw [hsum, mul_div_cancel_left₀ _ (compProb_pos_iff.mpr hθ1).ne']

/-- Error probability $\mathbb{P}(f(X) \neq Y)$ of a decision rule
$f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
noncomputable def errorProb {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1)
    (f : (Fin n → Bool) → Bool) : ℝ :=
  ((jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1).toMeasure {ω | f ω.2 ≠ ω.1}).toReal

lemma errorProb_def {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    errorProb θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 f =
      ((jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1).toMeasure {ω | f ω.2 ≠ ω.1}).toReal := by
  unfold errorProb
  rfl

lemma errorProb_eq_sum_pointwise {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    errorProb θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 f =
      ∑ x : Fin n → Bool,
        if f x = true then
          compProb θ *
            (prodBernoulliPMF (fun i ↦ compProb (η i))
              (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
              (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x
        else
          θ * (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x := by
  let μ := jointExpertPMF θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1
  have hmeas : μ.toMeasure {ω | f ω.2 ≠ ω.1} =
      ∑ ω : Bool × (Fin n → Bool), {ω' | f ω'.2 ≠ ω'.1}.indicator (fun a ↦ μ a) ω := by
    rw [PMF.toMeasure_apply_fintype μ {ω | f ω.2 ≠ ω.1}]
  rw [errorProb, hmeas, ENNReal.toReal_sum (fun ω _ ↦ by
    by_cases hω : ω ∈ {ω' : Bool × (Fin n → Bool) | f ω'.2 ≠ ω'.1} <;>
      simp [hω, μ.apply_ne_top])]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases hfx : f x
  · simp only [hfx, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true,
      Set.mem_ofPred_eq, Set.indicator_of_mem, not_true_eq_false, Set.indicator_of_notMem,
      ENNReal.toReal_zero, zero_add]
    rw [← PMF.toProbDist_apply]
    exact jointExpertPMF_toProbDist_true θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 x
  · simp only [hfx, ↓reduceIte, ne_eq, not_true_eq_false, Set.mem_ofPred_eq,
      Set.indicator_of_notMem, ENNReal.toReal_zero, Bool.true_eq_false, not_false_eq_true,
      Set.indicator_of_mem, add_zero]
    rw [← PMF.toProbDist_apply]
    exact jointExpertPMF_toProbDist_false θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 x

lemma errorProb_eq_sum {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ψ η : Fin n → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1)
    (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    errorProb θ hθ0 hθ1 ψ η hψ0 hψ1 hη0 hη1 f =
      θ * (∑ x : Fin n → Bool,
        if f x = false then (prodBernoulliPMF ψ hψ0 hψ1).toProbDist x else 0) +
      compProb θ * (∑ x : Fin n → Bool,
        if f x = true then
          (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ compProb_nonneg_iff.mpr (hη1 i))
            (fun i ↦ compProb_le_one_iff.mpr (hη0 i))).toProbDist x
        else 0) := by
  rw [errorProb_eq_sum_pointwise, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases f x <;> simp

/-- Log-odds coefficient $\alpha_i := \frac{\psi_i \eta_i}{(1 - \psi_i)(1 - \eta_i)}$. -/
noncomputable def expertAlpha (ψ η : ℝ) : ℝ :=
  (ψ * η) / (compProb ψ * compProb η)

lemma expertAlpha_def (ψ η : ℝ) :
    expertAlpha ψ η = (ψ * η) / (compProb ψ * compProb η) := by
  unfold expertAlpha
  rfl

lemma expertAlpha_apply (ψ η : ℝ) :
    expertAlpha ψ η = (ψ * η) / (compProb ψ * compProb η) := by
  unfold expertAlpha
  rfl

/-- Asymmetry coefficient $\beta_i := \frac{\psi_i (1 - \psi_i)}{\eta_i (1 - \eta_i)}$. -/
noncomputable def expertBeta (ψ η : ℝ) : ℝ :=
  (ψ * compProb ψ) / (η * compProb η)

lemma expertBeta_def (ψ η : ℝ) :
    expertBeta ψ η = (ψ * compProb ψ) / (η * compProb η) := by
  unfold expertBeta
  rfl

lemma expertBeta_apply (ψ η : ℝ) :
    expertBeta ψ η = (ψ * compProb ψ) / (η * compProb η) := by
  unfold expertBeta
  rfl

/-- Log-likelihood-ratio discriminant score (`eq:NP-log`):
$\log \frac{\theta}{\bar{\theta}} + \sum_{i=1}^n x_i \log \frac{\psi_i}{\bar{\eta}_i} +
\sum_{i=1}^n \bar{x}_i \log \frac{\bar{\psi}_i}{\eta_i}$. -/
noncomputable def logLikelihoodScore {n : ℕ} (θ : ℝ) (ψ η : Fin n → ℝ)
    (x : Fin n → Bool) : ℝ :=
  Real.log (θ / compProb θ) +
    ∑ i : Fin n,
      if x i then Real.log (ψ i / compProb (η i)) else Real.log (compProb (ψ i) / η i)

lemma logLikelihoodScore_def {n : ℕ} (θ : ℝ) (ψ η : Fin n → ℝ) (x : Fin n → Bool) :
    logLikelihoodScore θ ψ η x =
      Real.log (θ / compProb θ) +
        ∑ i : Fin n,
          if x i then Real.log (ψ i / compProb (η i)) else Real.log (compProb (ψ i) / η i) := by
  unfold logLikelihoodScore
  rfl

/-- Exact algebraic relation between `logLikelihoodScore` and the $(\alpha_i, \beta_i)$
parameterization in `eq:fopt` (accounting for the factor of $2$ on
$\log(\theta / \bar{\theta})$). -/
lemma two_mul_logLikelihoodScore_eq_alpha_beta {n : ℕ} (θ : ℝ)
    {ψ η : Fin n → ℝ} (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (x : Fin n → Bool) :
    2 * logLikelihoodScore θ ψ η x =
      2 * Real.log (θ / compProb θ) +
        ∑ i : Fin n,
          ((if x i then (1 : ℝ) else -1) * Real.log (expertAlpha (ψ i) (η i)) +
            Real.log (expertBeta (ψ i) (η i))) := by
  rw [logLikelihoodScore, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hψp : 0 < ψ i := hψ0 i
  have hψc : 0 < compProb (ψ i) := compProb_pos_iff.mpr (hψ1 i)
  have hηp : 0 < η i := hη0 i
  have hηc : 0 < compProb (η i) := compProb_pos_iff.mpr (hη1 i)
  have hα : 0 < expertAlpha (ψ i) (η i) := by
    unfold expertAlpha
    positivity
  have hβ : 0 < expertBeta (ψ i) (η i) := by
    unfold expertBeta
    positivity
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    have hdiv :
        expertBeta (ψ i) (η i) / expertAlpha (ψ i) (η i) =
          (compProb (ψ i) / η i) ^ 2 := by
      unfold expertAlpha expertBeta
      field_simp [hψp.ne', hψc.ne', hηp.ne', hηc.ne']
    rw [← sub_eq_neg_add, ← Real.log_div hβ.ne' hα.ne', hdiv,
      Real.log_pow, Nat.cast_ofNat]
  · simp only [↓reduceIte, one_mul]
    have hmul :
        expertAlpha (ψ i) (η i) * expertBeta (ψ i) (η i) =
          (ψ i / compProb (η i)) ^ 2 := by
      unfold expertAlpha expertBeta
      field_simp [hψp.ne', hψc.ne', hηp.ne', hηc.ne']
    rw [← Real.log_mul hα.ne' hβ.ne', hmul, Real.log_pow, Nat.cast_ofNat]

/-- Equivalence between `logLikelihoodScore ≥ 0` (`eq:NP-log`) and the likelihood-ratio product
inequality $\theta P(x) \ge \bar{\theta} Q(x)$ (`eq:NP-prod`). -/
lemma logLikelihoodScore_nonneg_iff {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ψ η : Fin n → ℝ} (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (x : Fin n → Bool) :
    0 ≤ logLikelihoodScore θ ψ η x ↔
      compProb θ *
        (prodBernoulliPMF (fun i ↦ compProb (η i))
          (fun i ↦ (compProb_pos_iff.mpr (hη1 i)).le)
          (fun i ↦ (compProb_lt_one_iff.mpr (hη0 i)).le)).toProbDist x ≤
        θ * (prodBernoulliPMF ψ (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)).toProbDist x := by
  have hθc : 0 < compProb θ := compProb_pos_iff.mpr hθ1
  have hPpos := prodBernoulliPMF_toProbDist_pos hψ0 hψ1 x
  have hQpos := prodBernoulliPMF_toProbDist_pos
    (fun i ↦ compProb_pos_iff.mpr (hη1 i))
    (fun i ↦ compProb_lt_one_iff.mpr (hη0 i)) x
  have hscore_eq :
      logLikelihoodScore θ ψ η x =
        Real.log
          ((θ * (prodBernoulliPMF ψ (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)).toProbDist x) /
          (compProb θ * (prodBernoulliPMF (fun i ↦ compProb (η i))
            (fun i ↦ (compProb_pos_iff.mpr (hη1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hη0 i)).le)).toProbDist x)) := by
    rw [logLikelihoodScore, prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply]
    have hdiv_prod :
        (∏ i : Fin n, if x i then ψ i else compProb (ψ i)) /
          (∏ i : Fin n, if x i then compProb (η i) else compProb (compProb (η i))) =
        ∏ i : Fin n, if x i then ψ i / compProb (η i) else compProb (ψ i) / η i := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp
    have hprod_pos :
        0 < ∏ i : Fin n, if x i then ψ i / compProb (η i) else compProb (ψ i) / η i := by
      refine Finset.prod_pos fun i _ ↦ ?_
      cases x i
      · exact div_pos (compProb_pos_iff.mpr (hψ1 i)) (hη0 i)
      · exact div_pos (hψ0 i) (compProb_pos_iff.mpr (hη1 i))
    have hmul_div :
        (θ * ∏ i : Fin n, if x i then ψ i else compProb (ψ i)) /
          (compProb θ *
            ∏ i : Fin n, if x i then compProb (η i) else compProb (compProb (η i))) =
        (θ / compProb θ) *
          (∏ i : Fin n, if x i then ψ i / compProb (η i) else compProb (ψ i) / η i) := by
      rw [mul_div_mul_comm, hdiv_prod]
    rw [hmul_div, Real.log_mul (div_pos hθ0 hθc).ne' hprod_pos.ne',
      Real.log_prod (fun i _ ↦ by
        cases x i
        · exact (div_pos (compProb_pos_iff.mpr (hψ1 i)) (hη0 i)).ne'
        · exact (div_pos (hψ0 i) (compProb_pos_iff.mpr (hη1 i))).ne')]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> rfl
  rw [hscore_eq, Real.log_nonneg_iff (div_pos (mul_pos hθ0 hPpos) (mul_pos hθc hQpos)),
    one_le_div (mul_pos hθc hQpos)]

/-- Bayes-optimal decision rule $f^{\mathrm{OPT}} : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to
\mathrm{Bool}$ predicting `true` when `0 ≤ logLikelihoodScore θ ψ η x`. -/
noncomputable def bayesOptimalRule {n : ℕ} (θ : ℝ) (ψ η : Fin n → ℝ)
    (x : Fin n → Bool) : Bool :=
  decide (0 ≤ logLikelihoodScore θ ψ η x)

lemma bayesOptimalRule_def {n : ℕ} (θ : ℝ) (ψ η : Fin n → ℝ) (x : Fin n → Bool) :
    bayesOptimalRule θ ψ η x = decide (0 ≤ logLikelihoodScore θ ψ η x) := by
  unfold bayesOptimalRule
  rfl

lemma bayesOptimalRule_eq_true_iff {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ψ η : Fin n → ℝ} (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) (x : Fin n → Bool) :
    bayesOptimalRule θ ψ η x = true ↔
      compProb θ *
        (prodBernoulliPMF (fun i ↦ compProb (η i))
          (fun i ↦ (compProb_pos_iff.mpr (hη1 i)).le)
          (fun i ↦ (compProb_lt_one_iff.mpr (hη0 i)).le)).toProbDist x ≤
        θ * (prodBernoulliPMF ψ (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)).toProbDist x := by
  rw [bayesOptimalRule, decide_eq_true_eq,
    logLikelihoodScore_nonneg_iff hθ0 hθ1 hψ0 hψ1 hη0 hη1]

/-- Intended-domain non-vacuity check: there exists a non-degenerate asymmetric expert model
($n = 2$, $\theta = 1/3$, $\psi = (3/4, 2/3)$, $\eta = (4/5, 3/5)$) satisfying all standing
hypotheses where `bayesOptimalRule` takes both `true` and `false` values. -/
theorem exists_nondegenerate_expertModel :
    ∃ (θ : ℝ) (ψ η : Fin 2 → ℝ),
      (0 < θ ∧ θ < 1) ∧
      (∀ i, 0 < ψ i ∧ ψ i < 1) ∧
      (∀ i, 0 < η i ∧ η i < 1) ∧
      bayesOptimalRule θ ψ η ![true, false] = true ∧
      bayesOptimalRule θ ψ η ![false, false] = false := by
  refine ⟨1 / 3, ![3 / 4, 2 / 3], ![4 / 5, 3 / 5], by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · rw [bayesOptimalRule_eq_true_iff (by norm_num) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [compProb]
  · rw [Bool.eq_false_iff, ne_eq, bayesOptimalRule_eq_true_iff (by norm_num) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [compProb]

end Papers.arxiv_2407_16642
