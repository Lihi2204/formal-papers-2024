module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v1),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.Defs

import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Combined Batch and Online Learning

Core sequence splitting, block conditional KL divergences, combined min-max regret, Bayesian
mixture predictor, conditional mutual information, and combined conditional capacity for
Section V-A (`Combined Batch and Online Learning`, `main.tex:671-703`) of `arXiv:2405.07252v1`.

## Source correspondence

* Section V-A (`main.tex:671-703`): `combPrefix`, `combSuffix`, `combJoin`, `combSplitEquiv`,
  `combPrefixPMF`, `combCondProb`, `combModelCondKernel`, `combPrefixBindKernel`, `combCondKLDiv`,
  `combCondKLDivModel`, `combCondSetDiv`, `combRegret`, `minimaxCombRegret`,
  `combMixtureJointPMF`, `combMixturePredictor`, `combPriorCondMutualInfo`, `combRegretObjective`,
  `combCondCapacity`.

## Formalization Notes

None in the definitions in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2405_07252

section CombinedSequences

variable {Y : Type*}

/-- Training prefix $y^N \in Y^N$ of a combined sequence $y^{N+L} \in Y^{N+L}$. -/
@[expose] def combPrefix (N L : ℕ) (y : Fin (N + L) → Y) : Fin N → Y :=
  fun i ↦ y (Fin.castAdd L i)

lemma combPrefix_def (N L : ℕ) (y : Fin (N + L) → Y) :
    combPrefix N L y = fun i ↦ y (Fin.castAdd L i) := rfl

@[simp] lemma combPrefix_apply (N L : ℕ) (y : Fin (N + L) → Y) (i : Fin N) :
    combPrefix N L y i = y (Fin.castAdd L i) := rfl

/-- Future online block $y^L \in Y^L$ of a combined sequence $y^{N+L} \in Y^{N+L}$. -/
@[expose] def combSuffix (N L : ℕ) (y : Fin (N + L) → Y) : Fin L → Y :=
  fun j ↦ y (Fin.natAdd N j)

lemma combSuffix_def (N L : ℕ) (y : Fin (N + L) → Y) :
    combSuffix N L y = fun j ↦ y (Fin.natAdd N j) := rfl

@[simp] lemma combSuffix_apply (N L : ℕ) (y : Fin (N + L) → Y) (j : Fin L) :
    combSuffix N L y j = y (Fin.natAdd N j) := rfl

/-- Concatenate a training prefix $u \in Y^N$ and future block $v \in Y^L$ into $Y^{N+L}$. -/
@[expose] def combJoin (N L : ℕ) (u : Fin N → Y) (v : Fin L → Y) : Fin (N + L) → Y :=
  Fin.addCases u v

lemma combJoin_def (N L : ℕ) (u : Fin N → Y) (v : Fin L → Y) :
    combJoin N L u v = Fin.addCases u v := rfl

@[simp] lemma combPrefix_combJoin (N L : ℕ) (u : Fin N → Y) (v : Fin L → Y) :
    combPrefix N L (combJoin N L u v) = u := by ext i; simp [combPrefix, combJoin]

@[simp] lemma combSuffix_combJoin (N L : ℕ) (u : Fin N → Y) (v : Fin L → Y) :
    combSuffix N L (combJoin N L u v) = v := by ext j; simp [combSuffix, combJoin]

@[simp] lemma combJoin_combPrefix_combSuffix (N L : ℕ) (y : Fin (N + L) → Y) :
    combJoin N L (combPrefix N L y) (combSuffix N L y) = y := by
  ext k; by_cases hk : k.1 < N
  · rw [show k = Fin.castAdd L ⟨k.1, hk⟩ from Fin.ext rfl, combJoin, Fin.addCases_left]; rfl
  · rw [show k = Fin.natAdd N ⟨k.1 - N, by omega⟩ from Fin.ext (by simp; omega),
      combJoin, Fin.addCases_right]; rfl

/-- Equivalence splitting `Fin (N + L) → Y` into `(Fin N → Y) × (Fin L → Y)`. -/
@[expose] def combSplitEquiv (N L : ℕ) : (Fin (N + L) → Y) ≃ (Fin N → Y) × (Fin L → Y) where
  toFun y := (combPrefix N L y, combSuffix N L y)
  invFun p := combJoin N L p.1 p.2
  left_inv y := combJoin_combPrefix_combSuffix N L y
  right_inv p := by simp

@[simp] lemma combSplitEquiv_apply (N L : ℕ) (y : Fin (N + L) → Y) :
    combSplitEquiv N L y = (combPrefix N L y, combSuffix N L y) := rfl

@[simp] lemma combSplitEquiv_symm_apply (N L : ℕ) (p : (Fin N → Y) × (Fin L → Y)) :
    (combSplitEquiv N L).symm p = combJoin N L p.1 p.2 := rfl

end CombinedSequences

section CombinedDivergence

variable {Y : Type*}

/-- Prefix marginal $P(y^N)$ of a sequence distribution $P \in \mathrm{PMF}(Y^{N+L})$. -/
@[expose] def combPrefixPMF (N L : ℕ) (P : PMF (Fin (N + L) → Y)) : PMF (Fin N → Y) :=
  P.map (combPrefix N L)

lemma combPrefixPMF_def (N L : ℕ) (P : PMF (Fin (N + L) → Y)) :
    combPrefixPMF N L P = P.map (combPrefix N L) := rfl

lemma combPrefixPMF_apply_eq_sum [Fintype Y] (N L : ℕ) (P : PMF (Fin (N + L) → Y))
    (u : Fin N → Y) : combPrefixPMF N L P u = ∑ v : Fin L → Y, P (combJoin N L u v) := by
  classical
  rw [combPrefixPMF_def, PMF.map_apply]
  refine (tsum_eq_sum (s := Finset.univ.image (combJoin N L u)) fun y hy ↦ ?_).trans ?_
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    exact ite_eq_right fun h ↦ False.elim (hy (combSuffix N L y)
      (by rw [h, combJoin_combPrefix_combSuffix]))
  · rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ by simpa using congrArg (combSuffix N L) h)]
    exact Finset.sum_congr rfl fun v _ ↦ by simp

lemma combPrefixPMF_ne_zero_of_ne_zero (N L : ℕ) {P : PMF (Fin (N + L) → Y)}
    {y : Fin (N + L) → Y} (hy : P y ≠ 0) : combPrefixPMF N L P (combPrefix N L y) ≠ 0 := by
  classical
  rw [combPrefixPMF_def, PMF.map_apply]; intro hsum
  have hz := tsum_eq_zero_iff.mp hsum y; rw [ite_eq_left rfl] at hz; exact hy hz

/-- Conditional probability $P(y^L \mid y^N) = P(y^{N+L}) / P(y^N)$ (`0` off support). -/
@[expose] def combCondProb (N L : ℕ) (P : PMF (Fin (N + L) → Y)) (y : Fin (N + L) → Y) : ℝ :=
  (P y).toReal / (combPrefixPMF N L P (combPrefix N L y)).toReal

lemma combCondProb_def (N L : ℕ) (P : PMF (Fin (N + L) → Y)) (y : Fin (N + L) → Y) :
    combCondProb N L P y = (P y).toReal / (combPrefixPMF N L P (combPrefix N L y)).toReal := rfl

lemma combCondProb_nonneg (N L : ℕ) (P : PMF (Fin (N + L) → Y)) (y : Fin (N + L) → Y) :
    0 ≤ combCondProb N L P y := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma combCondProb_pos_of_ne_zero (N L : ℕ) {P : PMF (Fin (N + L) → Y)}
    {y : Fin (N + L) → Y} (hy : P y ≠ 0) : 0 < combCondProb N L P y :=
  div_pos (ENNReal.toReal_pos hy (PMF.apply_ne_top P y))
    (ENNReal.toReal_pos (combPrefixPMF_ne_zero_of_ne_zero N L hy) (PMF.apply_ne_top _ _))

lemma sum_combCondProb_combJoin [Fintype Y] (N L : ℕ) (P : PMF (Fin (N + L) → Y))
    {u : Fin N → Y} (hu : combPrefixPMF N L P u ≠ 0) :
    ∑ v : Fin L → Y, combCondProb N L P (combJoin N L u v) = 1 := by
  simp only [combCondProb_def, combPrefix_combJoin, ← Finset.sum_div]
  have hs :
      ∑ v : Fin L → Y, (P (combJoin N L u v)).toReal = (combPrefixPMF N L P u).toReal := by
    rw [combPrefixPMF_apply_eq_sum, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top P _)]
  rw [hs, div_self (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _)).ne']

/-- Canonical conditional predictive kernel $P(y^L \mid y^N)$ induced by
$P \in \mathrm{PMF}(Y^{N+L})$, defaulting to uniform on $Y^L$ on zero-probability prefixes. -/
@[expose] def combModelCondKernel [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P : PMF (Fin (N + L) → Y)) (u : Fin N → Y) : PMF (Fin L → Y) :=
  if hu : combPrefixPMF N L P u = 0 then PMF.uniformFintype (Fin L → Y)
  else PMF.ofFintype (fun v ↦ ENNReal.ofReal (combCondProb N L P (combJoin N L u v))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ combCondProb_nonneg N L P _),
      sum_combCondProb_combJoin N L P hu, ENNReal.ofReal_one])

lemma combModelCondKernel_def [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P : PMF (Fin (N + L) → Y)) (u : Fin N → Y) :
    combModelCondKernel N L P u =
      if hu : combPrefixPMF N L P u = 0 then PMF.uniformFintype (Fin L → Y)
      else PMF.ofFintype (fun v ↦ ENNReal.ofReal (combCondProb N L P (combJoin N L u v))) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ combCondProb_nonneg N L P _),
          sum_combCondProb_combJoin N L P hu, ENNReal.ofReal_one]) := rfl

lemma toReal_combModelCondKernel_of_prefix_ne_zero [Fintype Y] [Nonempty Y] (N L : ℕ)
    {P : PMF (Fin (N + L) → Y)} {u : Fin N → Y} (hu : combPrefixPMF N L P u ≠ 0)
    (v : Fin L → Y) :
    (combModelCondKernel N L P u v).toReal = combCondProb N L P (combJoin N L u v) := by
  rw [combModelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hu h)), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (combCondProb_nonneg N L P _)]

/-- Joint distribution $P(y^N) Q(y^L \mid y^N)$ pairing prefix marginal of $P$ with
predictive kernel $Q : Y^N \to \mathrm{PMF}(Y^L)$. -/
@[expose] def combPrefixBindKernel (N L : ℕ) (P : PMF (Fin (N + L) → Y))
    (Q : (Fin N → Y) → PMF (Fin L → Y)) : PMF (Fin (N + L) → Y) :=
  (combPrefixPMF N L P).bind fun u ↦ (Q u).map (combJoin N L u)

lemma combPrefixBindKernel_def (N L : ℕ) (P : PMF (Fin (N + L) → Y))
    (Q : (Fin N → Y) → PMF (Fin L → Y)) : combPrefixBindKernel N L P Q =
      (combPrefixPMF N L P).bind fun u ↦ (Q u).map (combJoin N L u) := rfl

lemma combPrefixBindKernel_apply (N L : ℕ) (P : PMF (Fin (N + L) → Y))
    (Q : (Fin N → Y) → PMF (Fin L → Y)) (y : Fin (N + L) → Y) :
    combPrefixBindKernel N L P Q y =
      combPrefixPMF N L P (combPrefix N L y) * Q (combPrefix N L y) (combSuffix N L y) := by
  classical
  rw [combPrefixBindKernel_def, PMF.bind_apply]
  refine (tsum_eq_single (combPrefix N L y) fun u hu ↦ ?_).trans ?_
  · have hz : ((Q u).map (combJoin N L u)) y = 0 := by
      rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun v ↦ ite_eq_right fun h ↦
        False.elim (hu (by rw [h, combPrefix_combJoin]))
    simp [hz]
  · congr 1; rw [PMF.map_apply]
    exact (tsum_eq_single (combSuffix N L y) fun v hv ↦ ite_eq_right fun h ↦
      False.elim (hv (by rw [h, combSuffix_combJoin]))).trans (by simp)

lemma combPrefixBindKernel_combModelCondKernel [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P : PMF (Fin (N + L) → Y)) : combPrefixBindKernel N L P (combModelCondKernel N L P) = P := by
  ext y; rw [combPrefixBindKernel_apply]
  by_cases hy : P y = 0
  · by_cases hu : combPrefixPMF N L P (combPrefix N L y) = 0
    · simp [hy, hu]
    · rw [combModelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hu h)), PMF.ofFintype_apply,
        combCondProb_def, combJoin_combPrefix_combSuffix, hy, ENNReal.toReal_zero, zero_div,
        ENNReal.ofReal_zero, mul_zero]
  · have hu := combPrefixPMF_ne_zero_of_ne_zero N L hy
    rw [combModelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hu h)), PMF.ofFintype_apply,
      combCondProb_def, combJoin_combPrefix_combSuffix,
      ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _)),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.mul_div_cancel hu (PMF.apply_ne_top _ _)]

/-- Block conditional KL divergence $D_{c,N,L}(P_\phi \Vert Q)$ (`arXiv:2405.07252v1`, eq. 38). -/
@[expose] def combCondKLDiv (N L : ℕ) (P : PMF (Fin (N + L) → Y))
    (Q : (Fin N → Y) → PMF (Fin L → Y)) : ℝ≥0∞ :=
  @klDiv (Fin (N + L) → Y) ⊤ (@PMF.toMeasure (Fin (N + L) → Y) ⊤ P)
    (@PMF.toMeasure (Fin (N + L) → Y) ⊤ (combPrefixBindKernel N L P Q))

lemma combCondKLDiv_def (N L : ℕ) (P : PMF (Fin (N + L) → Y))
    (Q : (Fin N → Y) → PMF (Fin L → Y)) : combCondKLDiv N L P Q =
      @klDiv (Fin (N + L) → Y) ⊤ (@PMF.toMeasure (Fin (N + L) → Y) ⊤ P)
        (@PMF.toMeasure (Fin (N + L) → Y) ⊤ (combPrefixBindKernel N L P Q)) := rfl

/-- Block conditional KL divergence $D_{c,N,L}(P_\phi \Vert P_\theta)$ (`arXiv:2405.07252v1`). -/
@[expose] def combCondKLDivModel [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P_φ P_θ : PMF (Fin (N + L) → Y)) : ℝ≥0∞ :=
  combCondKLDiv N L P_φ (combModelCondKernel N L P_θ)

lemma combCondKLDivModel_def [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P_φ P_θ : PMF (Fin (N + L) → Y)) :
    combCondKLDivModel N L P_φ P_θ = combCondKLDiv N L P_φ (combModelCondKernel N L P_θ) := rfl

@[simp] lemma combCondKLDivModel_self [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P : PMF (Fin (N + L) → Y)) : combCondKLDivModel N L P P = 0 := by
  let m : MeasurableSpace (Fin (N + L) → Y) := ⊤
  rw [combCondKLDivModel_def, combCondKLDiv_def, combPrefixBindKernel_combModelCondKernel]
  exact @klDiv_self (Fin (N + L) → Y) m (@PMF.toMeasure (Fin (N + L) → Y) m P) _

/-- Block conditional KL divergence $D_{c,N,L}(P_\phi \Vert \Theta) = \inf_{P_\theta \in \Theta}
D_{c,N,L}(P_\phi \Vert P_\theta)$ (`arXiv:2405.07252v1`, `main.tex:683`). -/
@[expose] def combCondSetDiv [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P_φ : PMF (Fin (N + L) → Y)) (Θ : Set (PMF (Fin (N + L) → Y))) : ℝ≥0∞ :=
  ⨅ P_θ ∈ Θ, combCondKLDivModel N L P_φ P_θ

lemma combCondSetDiv_def [Fintype Y] [Nonempty Y] (N L : ℕ) (P_φ : PMF (Fin (N + L) → Y))
    (Θ : Set (PMF (Fin (N + L) → Y))) :
    combCondSetDiv N L P_φ Θ = ⨅ P_θ ∈ Θ, combCondKLDivModel N L P_φ P_θ := rfl

lemma combCondSetDiv_eq_zero_of_mem [Fintype Y] [Nonempty Y] (N L : ℕ)
    {P : PMF (Fin (N + L) → Y)} {Θ : Set (PMF (Fin (N + L) → Y))} (hP : P ∈ Θ) :
    combCondSetDiv N L P Θ = 0 := by
  rw [combCondSetDiv_def, ← le_zero_iff]
  exact (iInf₂_le P hP).trans_eq (combCondKLDivModel_self N L P)

lemma combCondSetDiv_le_of_mem [Fintype Y] [Nonempty Y] (N L : ℕ)
    (P_φ : PMF (Fin (N + L) → Y)) {P_θ : PMF (Fin (N + L) → Y)}
    {Θ : Set (PMF (Fin (N + L) → Y))} (hθ : P_θ ∈ Θ) :
    combCondSetDiv N L P_φ Θ ≤ combCondKLDivModel N L P_φ P_θ := iInf₂_le P_θ hθ

end CombinedDivergence

section CombinedRegretAndCapacity

variable {Y : Type*}

/-- Normalized combined batch-online log-loss regret
$\frac{1}{L}(D_{c,N,L}(P_\phi \Vert Q) - D_{c,N,L}(P_\phi \Vert P_\theta))$ (`main.tex:677`). -/
@[expose] def combRegret [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (_hL : 1 ≤ L)
    (P_φ P_θ : PMF (Fin (N + L) → Y)) (Q : (Fin N → Y) → PMF (Fin L → Y)) : EReal :=
  (((L : ℝ)⁻¹ : ℝ) : EReal) *
    ((combCondKLDiv N L P_φ Q : EReal) - (combCondKLDivModel N L P_φ P_θ : EReal))

lemma combRegret_def [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (P_φ P_θ : PMF (Fin (N + L) → Y)) (Q : (Fin N → Y) → PMF (Fin L → Y)) :
    combRegret N hL P_φ P_θ Q = (((L : ℝ)⁻¹ : ℝ) : EReal) *
      ((combCondKLDiv N L P_φ Q : EReal) - (combCondKLDivModel N L P_φ P_θ : EReal)) := rfl

/-- Min-max combined batch-online regret $R^*_{N,L}(\Theta, \Phi)$ (`main.tex:677`). -/
@[expose] def minimaxCombRegret [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (Θ Φ : Set (PMF (Fin (N + L) → Y))) : EReal :=
  ⨅ Q : (Fin N → Y) → PMF (Fin L → Y), ⨆ P_φ ∈ Φ, ⨆ P_θ ∈ Θ, combRegret N hL P_φ P_θ Q

lemma minimaxCombRegret_def [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (Θ Φ : Set (PMF (Fin (N + L) → Y))) :
    minimaxCombRegret N hL Θ Φ = ⨅ Q : (Fin N → Y) → PMF (Fin L → Y),
      ⨆ P_φ ∈ Φ, ⨆ P_θ ∈ Θ, combRegret N hL P_φ P_θ Q := rfl

/-- Mixture marginal distribution $Q_\pi(y^{N+L}) = \sum_\phi \pi(\phi) P_\phi(y^{N+L})$. -/
@[expose] def combMixtureJointPMF (N L : ℕ) (p : PMF (PMF (Fin (N + L) → Y))) :
    PMF (Fin (N + L) → Y) := mixtureJointPMF p

lemma combMixtureJointPMF_def (N L : ℕ) (p : PMF (PMF (Fin (N + L) → Y))) :
    combMixtureJointPMF N L p = mixtureJointPMF p := rfl

/-- Combined universal Bayesian mixture predictor $Q_\pi(y^L \mid y^N)$ (`main.tex:699`). -/
@[expose] def combMixturePredictor [Fintype Y] [Nonempty Y] (N L : ℕ)
    (p : PMF (PMF (Fin (N + L) → Y))) : (Fin N → Y) → PMF (Fin L → Y) :=
  combModelCondKernel N L (combMixtureJointPMF N L p)

lemma combMixturePredictor_def [Fintype Y] [Nonempty Y] (N L : ℕ)
    (p : PMF (PMF (Fin (N + L) → Y))) :
    combMixturePredictor N L p = combModelCondKernel N L (combMixtureJointPMF N L p) := rfl

/-- Conditional mutual information $I_\pi(Y^L; \Phi \mid Y^N)$ (`main.tex:693`). -/
def combPriorCondMutualInfo [Fintype Y] [Nonempty Y] (N L : ℕ)
    (p : PMF (PMF (Fin (N + L) → Y))) : ℝ≥0∞ := by
  classical
  by_cases hfin : p.support.Finite
  · have _ : Nonempty hfin.toFinset :=
      ⟨⟨p.support_nonempty.choose, hfin.mem_toFinset.mpr p.support_nonempty.choose_spec⟩⟩
    let _ : MeasurableSpace hfin.toFinset := ⊤; let _ : MeasurableSpace (Fin (N + L) → Y) := ⊤
    let _ : MeasurableSpace (Fin N → Y) := ⊤; let _ : MeasurableSpace (Fin L → Y) := ⊤
    exact condMutualInfoRV (fun ω : hfin.toFinset × (Fin (N + L) → Y) ↦ combSuffix N L ω.2)
      Prod.fst (fun ω : hfin.toFinset × (Fin (N + L) → Y) ↦ combPrefix N L ω.2)
      (priorSupportJointPMF p hfin).toMeasure
  · exact 0

/-- Public representation of `combPriorCondMutualInfo` for a finitely supported prior `p`. -/
lemma combPriorCondMutualInfo_of_finite [Fintype Y] [Nonempty Y] (N L : ℕ)
    (p : PMF (PMF (Fin (N + L) → Y))) (hp : p.support.Finite) :
    let _ : MeasurableSpace hp.toFinset := ⊤; let _ : MeasurableSpace (Fin (N + L) → Y) := ⊤
    let _ : MeasurableSpace (Fin N → Y) := ⊤; let _ : MeasurableSpace (Fin L → Y) := ⊤
    have _ : Nonempty hp.toFinset := by
      obtain ⟨P, hP⟩ := p.support_nonempty; exact ⟨⟨P, hp.mem_toFinset.mpr hP⟩⟩
    combPriorCondMutualInfo N L p =
      condMutualInfoRV (fun ω : hp.toFinset × (Fin (N + L) → Y) ↦ combSuffix N L ω.2)
        Prod.fst (fun ω : hp.toFinset × (Fin (N + L) → Y) ↦ combPrefix N L ω.2)
        (priorSupportJointPMF p hp).toMeasure := by
  classical
  dsimp only; rw [combPriorCondMutualInfo, dite_eq_left hp]

/-- Normalized combined regret objective
$\frac{1}{L}(I_\pi(Y^L; \Phi \mid Y^N) - E_\pi[D_{c,N,L}(P_\phi \Vert \Theta)])$
(`main.tex:693`). -/
@[expose] def combRegretObjective [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (_hL : 1 ≤ L)
    (Θ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) : EReal :=
  (((L : ℝ)⁻¹ : ℝ) : EReal) * ((combPriorCondMutualInfo N L p : EReal) -
    (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal))

lemma combRegretObjective_def [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (Θ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) :
    combRegretObjective N hL Θ p = (((L : ℝ)⁻¹ : ℝ) : EReal) *
      ((combPriorCondMutualInfo N L p : EReal) -
        (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal)) := rfl

/-- Combined conditional capacity $C_{c,N,L}(\Phi) = \sup_\pi I_\pi(Y^L; \Phi \mid Y^N)$. -/
@[expose] def combCondCapacity [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Φ : Set (PMF (Fin (N + L) → Y))) : ℝ≥0∞ :=
  ⨆ (p : PMF (PMF (Fin (N + L) → Y))) (_ : IsFinPriorOn Φ p), combPriorCondMutualInfo N L p

lemma combCondCapacity_def [Fintype Y] [Nonempty Y] (N L : ℕ) (Φ : Set (PMF (Fin (N + L) → Y))) :
    combCondCapacity N L Φ = ⨆ (p : PMF (PMF (Fin (N + L) → Y))) (_ : IsFinPriorOn Φ p),
      combPriorCondMutualInfo N L p := rfl

end CombinedRegretAndCapacity

end Papers.arxiv_2405_07252
