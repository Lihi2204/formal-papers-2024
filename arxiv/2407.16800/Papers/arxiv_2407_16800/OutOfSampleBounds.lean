module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pallage, Antoine Lesage-Landry,
   "Wasserstein Distributionally Robust Shallow Convex Neural Networks", arXiv:2407.16800 (v3),
   https://arxiv.org/abs/2407.16800. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16800.LinearRegressionAndDRO
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Out-of-Sample Performance Guarantees for WaDiRo-SCNNs

Formalization of Section 4 (`\label{sec:osp}`, `main.tex:552–643`) of `arXiv:2407.16800v3`:

1. **Assumptions 2, 3, and 4, loss classes, a priori weight bounds, and pointwise bounds**:
   `modifiedSampleDist`, `IsBoundedModifiedSample`, a priori dual-norm bounds
   on `IsWDR1Optimal` and `IsWDR2Optimal`, `IsBoundedOriginalSample`, loss classes
   `modLinearLossClass` (`\mathcal{H}`) and `scnnLossClass`
   (`\mathcal{G}`), constants `psi1`, `psi2`, `ospSlack`, and the pointwise chains
   (`main.tex:607–624`).
2. **One-sided Rademacher complexity and truncated PAC generalization pipeline**:
   Hilbert-space linear Rademacher complexity bound via sign-flip orthogonality and one-sided
   symmetrization + McDiarmid concentration on a.e.-bounded sample distributions.
3. **Proposition 2 (`\label{pr:osp1}`, `main.tex:566–579`)**: exact expected out-of-sample error and
   Markov tail guarantees on $\mathbb{F}^{\mathcal{S}}$ for `WDR2-SCNNT`, together with the sharp
   $\sqrt{2Pd + 1}$-repaired guarantees for `WDR1-SCNNT`.
4. **Proposition 3 (`\label{pr:osp2}`, `main.tex:598–640`)**: out-of-sample
   and Markov tail guarantees on $\mathbb{P}^{\mathcal{S}}$ for `WDR2-SCNNT` ($l = 2$) and the sharp
   $\sqrt{2Pd + 1}$-repaired guarantees for `WDR1-SCNNT` ($l = 1$).

See `Papers/arxiv_2407_16800/OutOfSampleCounterexamples.lean` for the accompanying Section 4 errata
counterexamples (`main.tex:627–628` and un-repaired `WDR1-SCNNT` Proposition 2 / Proposition 3) and
intended-domain `WDR2-SCNNT` witness.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_16800

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace ENNReal Topology

noncomputable section

/-! ### 1. Assumptions 2–4, Loss Classes, A Priori Bounds, and Pointwise Inequalities -/

/-- Pushforward distribution $\mathbb{F}^{\mathcal{S}}$ of modified samples `modifiedSampleLp p S`
induced by an underlying data distribution `P₀` (`main.tex:472, 556, 569`). -/
def modifiedSampleDist (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Measure (PiLp p (fun _ : Fin (2 * (P * d) + 1) ↦ ℝ)) :=
  P₀.map (fun z ↦ modifiedSampleLp p S z.1 z.2)

/-- Definitional expansion of `modifiedSampleDist`. -/
lemma modifiedSampleDist_def (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    modifiedSampleDist p S P₀ = P₀.map (fun z ↦ modifiedSampleLp p S z.1 z.2) := by rfl

/-- `modifiedSampleDist p S P₀` is a probability measure whenever `P₀` is. -/
instance instIsProbabilityMeasureModifiedSampleDist (p : ℝ≥0∞) {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P₀] :
    IsProbabilityMeasure (modifiedSampleDist p S P₀) := by
  rw [modifiedSampleDist_def]; infer_instance

/-- Change-of-variables identity equating expected loss under `modifiedSampleDist p S P₀`
($\mathbb{F}^{\mathcal{S}}$) with expected loss under `P₀` ($\mathbb{P}^{\mathcal{S}}$). -/
theorem integral_modifiedSampleDist_abs_dotProduct (p : ℝ≥0∞) {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (β : Fin (2 * (P * d) + 1) → ℝ) :
    (∫ zHat, |dotProduct β (WithLp.ofLp zHat)| ∂modifiedSampleDist p S P₀) =
      ∫ z, |dotProduct β (modifiedSample S z.1 z.2)| ∂P₀ := by
  have hm : Measurable (fun zHat : PiLp p (fun _ : Fin (2 * (P * d) + 1) ↦ ℝ) ↦
      |dotProduct β (WithLp.ofLp zHat)|) := by
    refine continuous_abs.measurable.comp ?_
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp (WithLp.measurable_ofLp p _))
  rw [modifiedSampleDist_def,
    integral_map (measurable_modifiedSampleLp p S).aemeasurable hm.aestronglyMeasurable]
  simp only [ofLp_modifiedSampleLp]

/-- **Assumption 2 (`\label{as:boundZ}`, `main.tex:555–557`)**: modified samples drawn from `P₀`
have `PiLp p` norm bounded above almost everywhere by `Rhat ≥ 0`. -/
def IsBoundedModifiedSample (p : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (Rhat : ℝ) : Prop :=
  0 ≤ Rhat ∧ ∀ᵐ z ∂P₀, ‖modifiedSampleLp p S z.1 z.2‖ ≤ Rhat

/-- Definitional characterization of `IsBoundedModifiedSample`. -/
@[simp] theorem isBoundedModifiedSample_iff (p : ℝ≥0∞) {P d : ℕ}
    {S : Fin P → EuclideanSpace ℝ (Fin d)}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {Rhat : ℝ} :
    IsBoundedModifiedSample p S P₀ Rhat ↔
      0 ≤ Rhat ∧ ∀ᵐ z ∂P₀, ‖modifiedSampleLp p S z.1 z.2‖ ≤ Rhat := by rfl

/-- Every SCNN regression weight vector `scnnRegWeight ν ω` has `PiLp q` dual norm at least `1`
(`1 ≤ q`), since its final coordinate equals `-1`. -/
theorem one_le_norm_scnnRegWeight (q : ℝ≥0∞) [Fact (1 ≤ q)] {P d : ℕ}
    (ν ω : Fin P → EuclideanSpace ℝ (Fin d)) :
    1 ≤ ‖WithLp.toLp q (scnnRegWeight ν ω)‖ := by
  simpa [Real.norm_eq_abs, scnnRegWeight_last] using
    PiLp.norm_apply_le (WithLp.toLp q (scnnRegWeight ν ω)) (Fin.last (2 * (P * d)))

/-- Zero-weight tuple `(0, 0, 1, fun j ↦ |y j|)` is feasible for `WDR1-SCNNT`. -/
theorem wdr1Feasible_zero {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    WDR1Feasible X y S 0 0 1 (fun j ↦ |y j|) := by
  have hβ : ∀ k : Fin (2 * (P * d) + 1),
      |scnnRegWeight (0 : Fin P → EuclideanSpace ℝ (Fin d)) 0 k| ≤ 1 := by
    refine Fin.lastCases (by rw [scnnRegWeight_last]; norm_num) fun idx ↦ ?_
    rw [scnnRegWeight_castSucc]
    obtain ⟨s, rfl⟩ := (modFeatureIdxEquiv P d).surjective idx
    rcases s with ⟨i, k⟩ | ⟨i, k⟩ <;> simp
  have hres : ∀ j : Fin N,
      dotProduct (scnnRegWeight 0 0) (modifiedSample S (X j) (y j)) = -y j := fun j ↦ by
    rw [dotProduct_scnnRegWeight_modifiedSample, scnnPredict_zero, zero_sub]
  rw [wdr1Feasible_iff]
  exact ⟨fun k ↦ (le_abs_self _).trans (hβ k), fun k ↦ (neg_le_abs _).trans (hβ k),
    fun j ↦ by rw [hres j]; exact neg_le_abs (y j),
    fun j ↦ by rw [hres j, neg_neg]; exact le_abs_self (y j),
    scnnConeFeasible_zero X S⟩

/-- Zero-weight tuple `(0, 0, 1, fun j ↦ |y j|)` is feasible for `WDR2-SCNNT`. -/
theorem wdr2Feasible_zero {N P d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) :
    WDR2Feasible X y S 0 0 1 (fun j ↦ |y j|) := by
  have hnorm :
      ‖WithLp.toLp 2 (scnnRegWeight (0 : Fin P → EuclideanSpace ℝ (Fin d)) 0)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp [scnnRegWeight_last, scnnRegWeight_castSucc, sum_modFeatureIdx]
  have h0 := wdr1Feasible_iff.mp (wdr1Feasible_zero X y S)
  rw [wdr2Feasible_iff]
  exact ⟨by linarith, zero_le_one, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩

/-- Automatic a priori `ℓ_∞` dual-norm bound on any optimal `WDR1-SCNNT` solution when `0 < ε`
(connecting `IsWDR1Optimal` to Assumption 3, `main.tex:527–533, 560`). -/
theorem IsWDR1Optimal.norm_scnnRegWeight_le {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {y : Fin N → ℝ} {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {ε a : ℝ} {c : Fin N → ℝ}
    (hε : 0 < ε) (hopt : IsWDR1Optimal X y S ε ν ω a c) :
    ‖WithLp.toLp ⊤ (scnnRegWeight ν ω)‖ ≤ 1 + ((N : ℝ)⁻¹ * ∑ j : Fin N, |y j|) / ε := by
  have hopt' := isWDR1Optimal_iff.mp hopt
  obtain ⟨_, hβa, hc⟩ := hopt'.1.bounds
  have hle := hopt'.2.2 ⟨(0, 0, 1, fun j ↦ |y j|), wdr1Feasible_zero X y S, rfl⟩
  simp only [wdrSlackObj_apply, mul_one] at hle
  have hcsum : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, c j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun j _ ↦ (abs_nonneg _).trans (hc j))
  have hmul : ε * a ≤ ε * (1 + ((N : ℝ)⁻¹ * ∑ j : Fin N, |y j|) / ε) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
    linarith
  exact hβa.trans (le_of_mul_le_mul_left hmul hε)

/-- Automatic a priori `ℓ_2` dual-norm bound on any optimal `WDR2-SCNNT` solution when `0 < ε`
(connecting `IsWDR2Optimal` to Assumption 3, `main.tex:537–543, 560`). -/
theorem IsWDR2Optimal.norm_scnnRegWeight_le {N P d : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    {y : Fin N → ℝ} {S ν ω : Fin P → EuclideanSpace ℝ (Fin d)} {ε a : ℝ} {c : Fin N → ℝ}
    (hε : 0 < ε) (hopt : IsWDR2Optimal X y S ε ν ω a c) :
    ‖WithLp.toLp 2 (scnnRegWeight ν ω)‖ ≤ 1 + ((N : ℝ)⁻¹ * ∑ j : Fin N, |y j|) / ε := by
  have hopt' := isWDR2Optimal_iff.mp hopt
  obtain ⟨_, hβa, hc⟩ := hopt'.1.bounds
  have hle := hopt'.2.2 ⟨(0, 0, 1, fun j ↦ |y j|), wdr2Feasible_zero X y S, rfl⟩
  simp only [wdrSlackObj_apply, mul_one] at hle
  have hcsum : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, c j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun j _ ↦ (abs_nonneg _).trans (hc j))
  have hmul : ε * a ≤ ε * (1 + ((N : ℝ)⁻¹ * ∑ j : Fin N, |y j|) / ε) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
    linarith
  exact hβa.trans (le_of_mul_le_mul_left hmul hε)

/-- **Assumption 4 (`\label{as:boundss}`, `main.tex:584–586`)**: original samples `z = (x, y)`,
features `x`, and labels `y` have `PiLp p` norms bounded above a.e. by `R`, `S_bd`, and `T`. -/
def IsBoundedOriginalSample (p : ℝ≥0∞) {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (R S_bd T : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ S_bd ∧ 0 ≤ T ∧
    ∀ᵐ z ∂P₀,
      ‖WithLp.toLp p (Fin.snoc (WithLp.ofLp z.1) z.2 : Fin (d + 1) → ℝ)‖ ≤ R ∧
        ‖WithLp.toLp p (WithLp.ofLp z.1)‖ ≤ S_bd ∧ |z.2| ≤ T

/-- Definitional characterization of `IsBoundedOriginalSample`. -/
@[simp] theorem isBoundedOriginalSample_iff (p : ℝ≥0∞) {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {R S_bd T : ℝ} :
    IsBoundedOriginalSample p P₀ R S_bd T ↔
      0 ≤ R ∧ 0 ≤ S_bd ∧ 0 ≤ T ∧
        ∀ᵐ z ∂P₀,
          ‖WithLp.toLp p (Fin.snoc (WithLp.ofLp z.1) z.2 : Fin (d + 1) → ℝ)‖ ≤ R ∧
            ‖WithLp.toLp p (WithLp.ofLp z.1)‖ ≤ S_bd ∧ |z.2| ≤ T := by rfl

/-- Euclidean (`p = 2`) concatenated sample norm `‖(x, y)‖_2 = √(‖x‖_2^2 + y^2)`. -/
theorem norm_toLp_two_snoc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) y : Fin (d + 1) → ℝ)‖ =
      Real.sqrt (‖x‖ ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- `ℓ_1` (`p = 1`) concatenated sample norm `‖(x, y)‖_1 = ‖x‖_1 + |y|`. -/
theorem norm_toLp_one_snoc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ‖WithLp.toLp 1 (Fin.snoc (WithLp.ofLp x) y : Fin (d + 1) → ℝ)‖ =
      ‖WithLp.toLp 1 (WithLp.ofLp x)‖ + |y| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_castSucc, PiLp.norm_eq_of_L1]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs]

/-- Euclidean (`p = 2`) characterization of `IsBoundedOriginalSample`. -/
theorem isBoundedOriginalSample_two_iff {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {R S_bd T : ℝ} :
    IsBoundedOriginalSample 2 P₀ R S_bd T ↔
      0 ≤ R ∧ 0 ≤ S_bd ∧ 0 ≤ T ∧
        ∀ᵐ z ∂P₀, Real.sqrt (‖z.1‖ ^ 2 + z.2 ^ 2) ≤ R ∧ ‖z.1‖ ≤ S_bd ∧ |z.2| ≤ T := by
  simp_rw [isBoundedOriginalSample_iff, norm_toLp_two_snoc]

/-- Modified-space linear absolute loss class $\mathcal{H}$ (`main.tex:578`) under dual-norm bound
`‖β‖_q ≤ Bstar`. -/
def modLinearLossClass (p q : ℝ≥0∞) {m : ℕ} (Bstar : ℝ) :
    Set (PiLp p (fun _ : Fin m ↦ ℝ) → ℝ) :=
  (fun β (zHat : PiLp p (fun _ : Fin m ↦ ℝ)) ↦ |dotProduct β (WithLp.ofLp zHat)|) ''
    {β : Fin m → ℝ | ‖WithLp.toLp q β‖ ≤ Bstar}

/-- Original-space SCNN absolute loss class $\mathcal{G}$ (`main.tex:590`) under dual-norm bound
`‖β‖_q ≤ Bstar` for sampling vectors `S`. -/
def scnnLossClass (q : ℝ≥0∞) {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d)) (Bstar : ℝ) :
    Set ((EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) :=
  (fun β (z : EuclideanSpace ℝ (Fin d) × ℝ) ↦ |dotProduct β (modifiedSample S z.1 z.2)|) ''
    {β : Fin (2 * (P * d) + 1) → ℝ | ‖WithLp.toLp q β‖ ≤ Bstar}

/-- Definitional membership characterization for `scnnLossClass`. -/
@[simp] theorem mem_scnnLossClass_iff {q : ℝ≥0∞} {P d : ℕ}
    {S : Fin P → EuclideanSpace ℝ (Fin d)} {Bstar : ℝ}
    {g : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ} :
    g ∈ scnnLossClass q S Bstar ↔
      ∃ β : Fin (2 * (P * d) + 1) → ℝ, ‖WithLp.toLp q β‖ ≤ Bstar ∧
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ |dotProduct β (modifiedSample S z.1 z.2)|) = g := by
  rfl

/-- Upper-bound constant `ψ₁ = B_* (2 P) R` for `WDR1-SCNNT` (`main.tex:596`). -/
def psi1 (Bstar : ℝ) (P : ℕ) (R : ℝ) : ℝ := Bstar * (2 * (P : ℝ)) * R

/-- Definitional expansion of `psi1`. -/
lemma psi1_def (Bstar : ℝ) (P : ℕ) (R : ℝ) :
    psi1 Bstar P R = Bstar * (2 * (P : ℝ)) * R := by rfl

/-- Upper-bound constant `ψ₂ = B_* √(2 P) R` for `WDR2-SCNNT` (`main.tex:596`). -/
def psi2 (Bstar : ℝ) (P : ℕ) (R : ℝ) : ℝ := Bstar * Real.sqrt (2 * (P : ℝ)) * R

/-- Definitional expansion of `psi2`. -/
lemma psi2_def (Bstar : ℝ) (P : ℕ) (R : ℝ) :
    psi2 Bstar P R = Bstar * Real.sqrt (2 * (P : ℝ)) * R := by rfl

/-- Generalization slack `2 B_* R̂ / √N + B_* R̂ √(8 ln(2/δ) / N)` in Proposition 2
(`main.tex:569, 573`). -/
def ospSlack (Bstar Rhat δ : ℝ) (N : ℕ) : ℝ :=
  2 * Bstar * Rhat / Real.sqrt N + Bstar * Rhat * Real.sqrt (8 * Real.log (2 / δ) / N)

/-- Definitional expansion of `ospSlack`. -/
lemma ospSlack_def (Bstar Rhat δ : ℝ) (N : ℕ) :
    ospSlack Bstar Rhat δ N =
      2 * Bstar * Rhat / Real.sqrt N + Bstar * Rhat * Real.sqrt (8 * Real.log (2 / δ) / N) := by
  rfl

/-- Hölder's inequality for `(β, z)` on `PiLp p` / `PiLp q` (`main.tex:608, 618`). -/
theorem abs_dotProduct_le_norm_mul_norm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {m : ℕ} (β v : Fin m → ℝ) :
    |dotProduct β v| ≤ ‖WithLp.toLp q β‖ * ‖WithLp.toLp p v‖ := by
  have h := (Optimization.piLpDotFunctional p β).le_opNorm (WithLp.toLp p v)
  simpa only [Optimization.piLpDotFunctional_apply, WithLp.ofLp_toLp, Real.norm_eq_abs,
    Optimization.norm_piLpDotFunctional_eq (p := p) (q := q)] using h

/-- Norm comparison `‖WithLp.toLp 2 β‖ ≤ √m * ‖WithLp.toLp ⊤ β‖` on `Fin m → ℝ`. -/
theorem norm_toLp_two_le_sqrt_card_mul_top {m : ℕ} (β : Fin m → ℝ) :
    ‖WithLp.toLp 2 β‖ ≤ Real.sqrt m * ‖WithLp.toLp ⊤ β‖ := by
  simpa [dist_zero_right, PiLp.norm_toLp, Fintype.card_fin] using
    PiLp.dist_le_sqrt_card_mul_dist_ofLp (WithLp.toLp 2 β) 0

/-- Norm comparison `‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 1 v‖` on `Fin m → ℝ`. -/
theorem norm_toLp_two_le_one {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 1 v‖ := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 1 v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.norm_eq_of_L1]
    simp_rw [Real.norm_eq_abs]
    have heq : (∑ i : Fin m, (v i) ^ 2) = ∑ i : Fin m, |v i| ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).symm
    rw [heq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by linarith)

/-- Exact squared `ℓ_2` norm expansion of `modifiedSampleLp 2 S x y` (`main.tex:609`). -/
theorem norm_modifiedSampleLp_two_sq {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ‖modifiedSampleLp 2 S x y‖ ^ 2 =
      (∑ i : Fin P, ∑ k : Fin d, 2 * (x k * actBit x (S i)) ^ 2) + y ^ 2 := by
  rw [modifiedSampleLp_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp_rw [modifiedSample_last, modifiedSample_castSucc, sum_modFeatureIdx,
    modifiedFeature_inl, modifiedFeature_inr, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Full-activation `ℓ_2` norm bound `‖ẑ‖_2 ≤ √(2 P ‖x‖_2^2 + y^2)` (`main.tex:610–611`). -/
theorem norm_modifiedSampleLp_two_le_sqrt {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ‖modifiedSampleLp 2 S x y‖ ≤ Real.sqrt (2 * (P : ℝ) * ‖x‖ ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_modifiedSampleLp_two_sq]
  have hle : (∑ i : Fin P, ∑ k : Fin d, 2 * (x k * actBit x (S i)) ^ 2) ≤
      2 * (P : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin P, ∑ k : Fin d, 2 * (x k * actBit x (S i)) ^ 2
        ≤ ∑ _i : Fin P, ∑ k : Fin d, 2 * (x k) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [mul_pow, actBit_sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (sq_nonneg (x k)) (actBit_le_one x (S i))) zero_le_two
      _ = 2 * (P : ℝ) * ‖x‖ ^ 2 := by
          simp_rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

/-- Pointwise `ℓ_2` modified-sample norm bound in terms of `(S_bd, T)` (`main.tex:609–612`). -/
theorem norm_modifiedSampleLp_two_le_sqrt_add {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {S_bd T : ℝ} (hx : ‖x‖ ≤ S_bd) (hy : |y| ≤ T) :
    ‖modifiedSampleLp 2 S x y‖ ≤ Real.sqrt (2 * (P : ℝ) * S_bd ^ 2 + T ^ 2) := by
  have h1 := norm_modifiedSampleLp_two_le_sqrt S x y
  have hx2 : ‖x‖ ^ 2 ≤ S_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hy2 : y ^ 2 ≤ T ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  exact h1.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) P]))

/-- Pointwise `ℓ_2` modified-sample norm chain (`main.tex:610–613`) under `0 < P`. -/
theorem norm_modifiedSampleLp_two_chain {P d : ℕ} (hP : 0 < P)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {R : ℝ} (hz : ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) y : Fin (d + 1) → ℝ)‖ ≤ R) :
    ‖modifiedSampleLp 2 S x y‖ ≤ Real.sqrt (2 * (P : ℝ)) * R := by
  have h1 := norm_modifiedSampleLp_two_le_sqrt S x y
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hz
  have hP1 : (1 : ℝ) ≤ 2 * (P : ℝ) := by
    have : (1 : ℝ) ≤ (P : ℝ) := Nat.one_le_cast.mpr hP; linarith
  have hz2 : ‖x‖ ^ 2 + y ^ 2 ≤ R ^ 2 := by
    rw [norm_toLp_two_snoc] at hz
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
    rwa [Real.sq_sqrt (by positivity)] at this
  calc ‖modifiedSampleLp 2 S x y‖
      ≤ Real.sqrt (2 * (P : ℝ) * ‖x‖ ^ 2 + y ^ 2) := h1
    _ ≤ Real.sqrt (2 * (P : ℝ) * R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
    _ = Real.sqrt (2 * (P : ℝ)) * R := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR0]

/-- Pointwise `ψ₂` loss bound (`main.tex:608–614`): when `0 < P`, `‖β‖_2 ≤ Bstar`, and
`‖(x, y)‖_2 ≤ R`, `|β^\top ẑ| ≤ psi2 Bstar P R`. -/
theorem abs_dotProduct_modifiedSample_le_psi2 {P d : ℕ} (hP : 0 < P)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {β : Fin (2 * (P * d) + 1) → ℝ} {Bstar R : ℝ}
    (hB0 : 0 ≤ Bstar) (hβ : ‖WithLp.toLp 2 β‖ ≤ Bstar)
    {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hz : ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) y : Fin (d + 1) → ℝ)‖ ≤ R) :
    |dotProduct β (modifiedSample S x y)| ≤ psi2 Bstar P R := by
  have : ENNReal.HolderConjugate 2 2 := ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
  have hmod := norm_modifiedSampleLp_two_chain hP S x y hz
  rw [modifiedSampleLp_def] at hmod
  calc |dotProduct β (modifiedSample S x y)|
      ≤ ‖WithLp.toLp 2 β‖ * ‖WithLp.toLp 2 (modifiedSample S x y)‖ :=
        abs_dotProduct_le_norm_mul_norm (p := 2) (q := 2) β (modifiedSample S x y)
    _ ≤ Bstar * (Real.sqrt (2 * (P : ℝ)) * R) :=
        mul_le_mul hβ hmod (norm_nonneg _) hB0
    _ = psi2 Bstar P R := by rw [psi2_def, mul_assoc]

/-- Exact `ℓ_1` norm expansion of `modifiedSampleLp 1 S x y` (`main.tex:619`). -/
theorem norm_modifiedSampleLp_one_eq {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ‖modifiedSampleLp 1 S x y‖ =
      (∑ i : Fin P, ∑ k : Fin d, 2 * |x k * actBit x (S i)|) + |y| := by
  rw [modifiedSampleLp_def, PiLp.norm_eq_of_L1, Fin.sum_univ_castSucc]
  simp_rw [Real.norm_eq_abs, modifiedSample_last, modifiedSample_castSucc,
    sum_modFeatureIdx, modifiedFeature_inl, modifiedFeature_inr, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Full-activation `ℓ_1` norm bound `‖ẑ‖_1 ≤ 2 P ‖x‖_1 + |y|` (`main.tex:620`). -/
theorem norm_modifiedSampleLp_one_le {P d : ℕ} (S : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ‖modifiedSampleLp 1 S x y‖ ≤ 2 * (P : ℝ) * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ + |y| := by
  rw [norm_modifiedSampleLp_one_eq]
  have hle : (∑ i : Fin P, ∑ k : Fin d, 2 * |x k * actBit x (S i)|) ≤
      2 * (P : ℝ) * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ := by
    calc ∑ i : Fin P, ∑ k : Fin d, 2 * |x k * actBit x (S i)|
        ≤ ∑ _i : Fin P, ∑ k : Fin d, 2 * |x k| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_actBit]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (abs_nonneg (x k)) (actBit_le_one x (S i))) zero_le_two
      _ = 2 * (P : ℝ) * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ := by
          simp_rw [← Finset.mul_sum, PiLp.norm_eq_of_L1, Real.norm_eq_abs,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith

/-- Pointwise `ℓ_1` modified-sample norm bound in terms of `(S_bd, T)` (`main.tex:619–621`). -/
theorem norm_modifiedSampleLp_one_le_add {P d : ℕ}
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {S_bd T : ℝ} (hx : ‖WithLp.toLp 1 (WithLp.ofLp x)‖ ≤ S_bd) (hy : |y| ≤ T) :
    ‖modifiedSampleLp 1 S x y‖ ≤ 2 * (P : ℝ) * S_bd + T :=
  (norm_modifiedSampleLp_one_le S x y).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) P])

/-- Pointwise `ℓ_1` modified-sample norm chain (`main.tex:620–622`) under `0 < P`. -/
theorem norm_modifiedSampleLp_one_chain {P d : ℕ} (hP : 0 < P)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    {R : ℝ} (hz : ‖WithLp.toLp 1 (Fin.snoc (WithLp.ofLp x) y : Fin (d + 1) → ℝ)‖ ≤ R) :
    ‖modifiedSampleLp 1 S x y‖ ≤ 2 * (P : ℝ) * R := by
  have h1 := norm_modifiedSampleLp_one_le S x y
  have hP1 : (1 : ℝ) ≤ 2 * (P : ℝ) := by
    have : (1 : ℝ) ≤ (P : ℝ) := Nat.one_le_cast.mpr hP; linarith
  rw [norm_toLp_one_snoc] at hz
  nlinarith [abs_nonneg y, norm_nonneg (WithLp.toLp 1 (WithLp.ofLp x))]

/-- Pointwise `ψ₁` loss bound (`main.tex:618–624`): when `0 < P`, `‖β‖_∞ ≤ Bstar`, and
`‖(x, y)‖_1 ≤ R`, `|β^\top ẑ| ≤ psi1 Bstar P R`. -/
theorem abs_dotProduct_modifiedSample_le_psi1 {P d : ℕ} (hP : 0 < P)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {β : Fin (2 * (P * d) + 1) → ℝ} {Bstar R : ℝ}
    (hB0 : 0 ≤ Bstar) (hβ : ‖WithLp.toLp ⊤ β‖ ≤ Bstar)
    {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hz : ‖WithLp.toLp 1 (Fin.snoc (WithLp.ofLp x) y : Fin (d + 1) → ℝ)‖ ≤ R) :
    |dotProduct β (modifiedSample S x y)| ≤ psi1 Bstar P R := by
  have hmod := norm_modifiedSampleLp_one_chain hP S x y hz
  rw [modifiedSampleLp_def] at hmod
  calc |dotProduct β (modifiedSample S x y)|
      ≤ ‖WithLp.toLp ⊤ β‖ * ‖WithLp.toLp 1 (modifiedSample S x y)‖ :=
        abs_dotProduct_le_norm_mul_norm (p := 1) (q := ⊤) β (modifiedSample S x y)
    _ ≤ Bstar * (2 * (P : ℝ) * R) :=
        mul_le_mul hβ hmod (norm_nonneg _) hB0
    _ = psi1 Bstar P R := by rw [psi1_def]; ring

/-- Assumption 4 (`p = 2`, `0 < P`) implies Assumption 2 with `Rhat = √(2 P) R`. -/
theorem IsBoundedOriginalSample.isBoundedModifiedSample_two {P d : ℕ} (hP : 0 < P)
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {R S_bd T : ℝ}
    (h : IsBoundedOriginalSample 2 P₀ R S_bd T) :
    IsBoundedModifiedSample 2 S P₀ (Real.sqrt (2 * (P : ℝ)) * R) := by
  obtain ⟨hR0, _, _, hae⟩ := h
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hR0, ?_⟩
  filter_upwards [hae] with z ⟨hz, _, _⟩
  exact norm_modifiedSampleLp_two_chain hP S z.1 z.2 hz

/-- Assumption 4 (`p = 1`, `0 < P`) implies Assumption 2 with `Rhat = 2 P R`. -/
theorem IsBoundedOriginalSample.isBoundedModifiedSample_one {P d : ℕ} (hP : 0 < P)
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {R S_bd T : ℝ}
    (h : IsBoundedOriginalSample 1 P₀ R S_bd T) :
    IsBoundedModifiedSample 1 S P₀ (2 * (P : ℝ) * R) := by
  obtain ⟨hR0, _, _, hae⟩ := h
  refine ⟨by positivity, ?_⟩
  filter_upwards [hae] with z ⟨hz, _, _⟩
  exact norm_modifiedSampleLp_one_chain hP S z.1 z.2 hz

/-! ### 2. Hilbert-Space Linear Rademacher Complexity and One-Sided Truncated PAC Engine -/

private lemma finset_expect_le_sqrt_expect_sq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) :
    Finset.expect s g ≤ Real.sqrt (Finset.expect s fun i ↦ (g i) ^ 2) := by
  have hc0 : 0 ≤ Finset.expect s g := Finset.expect_nonneg hg
  have hvar : 0 ≤ Finset.expect s (fun i ↦ (g i - Finset.expect s g) ^ 2) :=
    Finset.expect_nonneg fun i _ ↦ sq_nonneg (g i - Finset.expect s g)
  have hexp : Finset.expect s (fun i ↦ (g i - Finset.expect s g) ^ 2) =
      Finset.expect s (fun i ↦ (g i) ^ 2) - (Finset.expect s g) ^ 2 := by
    have hsub : (fun i ↦ (g i - Finset.expect s g) ^ 2) =
        fun i ↦ (g i) ^ 2 - 2 * Finset.expect s g * g i + (Finset.expect s g) ^ 2 := by
      funext i; ring
    rw [hsub, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.mul_expect, Finset.expect_const hs]
    ring
  rw [← Real.sqrt_sq hc0]
  exact Real.sqrt_le_sqrt (by linarith)

private def flipSignCoord {N : ℕ} (j : Fin N) : (Fin N → ℤˣ) ≃ (Fin N → ℤˣ) where
  toFun ε := Function.update ε j (-ε j)
  invFun ε := Function.update ε j (-ε j)
  left_inv ε := by ext l; by_cases h : l = j <;> simp [h]
  right_inv ε := by ext l; by_cases h : l = j <;> simp [h]

private lemma expect_sign_prod_eq {N : ℕ} (j l : Fin N) :
    Finset.expect (Finset.univ : Finset (Fin N → ℤˣ))
      (fun ε ↦ ((ε j : ℤ) : ℝ) * ((ε l : ℤ) : ℝ)) = if j = l then 1 else 0 := by
  by_cases h : j = l
  · subst h
    have h1 : ∀ ε : Fin N → ℤˣ, ((ε j : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε j) with hε | hε <;> simp [hε]
    simp [h1, Finset.expect_const Finset.univ_nonempty]
  · simp only [h, ↓reduceIte]
    have hneg :
        Finset.expect (Finset.univ : Finset (Fin N → ℤˣ))
          (fun ε ↦ ((ε j : ℤ) : ℝ) * ((ε l : ℤ) : ℝ)) =
        -Finset.expect (Finset.univ : Finset (Fin N → ℤˣ))
          (fun ε ↦ ((ε j : ℤ) : ℝ) * ((ε l : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv (flipSignCoord j) _ _ fun ε ↦ ?_
      have hlj : l ≠ j := Ne.symm h
      simp [flipSignCoord, hlj]
    linarith

private lemma expect_norm_sum_rademacher_sq {N m : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin m)) :
    Finset.expect (Finset.univ : Finset (Fin N → ℤˣ))
      (fun ε ↦ ‖∑ j : Fin N, ((ε j : ℤ) : ℝ) • v j‖ ^ 2) =
      ∑ j : Fin N, ‖v j‖ ^ 2 := by
  have hexpand : ∀ ε : Fin N → ℤˣ,
      ‖∑ j : Fin N, ((ε j : ℤ) : ℝ) • v j‖ ^ 2 =
        ∑ j : Fin N, ∑ l : Fin N, (((ε j : ℤ) : ℝ) * ((ε l : ℤ) : ℝ)) * ⟪v j, v l⟫_ℝ := fun ε ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [hexpand, Finset.expect_sum_comm, ← Finset.expect_mul, expect_sign_prod_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma univ_pi_units_fin_congr (N : ℕ) (d₁ d₂ : DecidableEq (Fin N)) :
    @Finset.univ (Fin N → ℤˣ) (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (Fin N → ℤˣ) (@Pi.instFintype (Fin N) (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext; simp

/-- Empirical Rademacher complexity of an `ℓ_2`-ball linear class on bounded vectors `‖v j‖_2 ≤ R₂`
is at most `B₂ * R₂ / √N`. -/
theorem empiricalRademacherComplexity_linear_ball_le {α : Type*} {N m : ℕ} (hN : 0 < N)
    {B₂ R₂ : ℝ} (hB₂ : 0 ≤ B₂) (hR₂ : 0 ≤ R₂) (ψ : α → Fin m → ℝ) (z : Fin N → α)
    (hv : ∀ j : Fin N, ‖WithLp.toLp 2 (ψ (z j))‖ ≤ R₂) :
    empiricalRademacherComplexity
      ((fun (β : Fin m → ℝ) (w : α) ↦ dotProduct β (ψ w)) ''
        {β : Fin m → ℝ | ‖WithLp.toLp 2 β‖ ≤ B₂}) z ≤
      B₂ * R₂ / Real.sqrt N := by
  let v : Fin N → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (ψ (z j))
  have h0_mem : (0 : Fin m → ℝ) ∈ {β : Fin m → ℝ | ‖WithLp.toLp 2 β‖ ≤ B₂} := by
    simp [Set.mem_ofPred_eq, hB₂]
  have hpt : ∀ ε : Fin N → ℤˣ,
      sSup ((fun f : α → ℝ ↦ ((Fintype.card (Fin N) : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin N, ((ε j : ℤ) : ℝ) * f (z j)) ''
          ((fun (β : Fin m → ℝ) (w : α) ↦ dotProduct β (ψ w)) ''
            {β : Fin m → ℝ | ‖WithLp.toLp 2 β‖ ≤ B₂})) ≤
        (N : ℝ)⁻¹ * B₂ * ‖∑ j : Fin N, ((ε j : ℤ) : ℝ) • v j‖ := fun ε ↦ by
    refine csSup_le (Set.Nonempty.image _ (Set.Nonempty.image _ ⟨0, h0_mem⟩)) ?_
    rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    dsimp only
    rw [Fintype.card_fin]
    have hsum : (∑ j : Fin N, ((ε j : ℤ) : ℝ) * dotProduct β (ψ (z j))) =
        ⟪WithLp.toLp 2 β, ∑ j : Fin N, ((ε j : ℤ) : ℝ) • v j⟫_ℝ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct_comm]
    rw [hsum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  have hrw : empiricalRademacherComplexity
      ((fun (β : Fin m → ℝ) (w : α) ↦ dotProduct β (ψ w)) ''
        {β : Fin m → ℝ | ‖WithLp.toLp 2 β‖ ≤ B₂}) z =
      Finset.expect (Finset.univ : Finset (Fin N → ℤˣ)) fun ε ↦
        sSup ((fun f : α → ℝ ↦ ((Fintype.card (Fin N) : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin N, ((ε j : ℤ) : ℝ) * f (z j)) ''
            ((fun (β : Fin m → ℝ) (w : α) ↦ dotProduct β (ψ w)) ''
              {β : Fin m → ℝ | ‖WithLp.toLp 2 β‖ ≤ B₂})) := by
    rw [empiricalRademacherComplexity_def]
    rw [univ_pi_units_fin_congr N (Classical.decEq (Fin N)) inferInstance]
  rw [hrw]
  have hexp_le := Finset.expect_le_expect (s := Finset.univ) fun ε (_ : ε ∈ Finset.univ) ↦ hpt ε
  rw [← Finset.mul_expect] at hexp_le
  have hcs := finset_expect_le_sqrt_expect_sq (s := (Finset.univ : Finset (Fin N → ℤˣ)))
    Finset.univ_nonempty (fun ε _ ↦ norm_nonneg (∑ j : Fin N, ((ε j : ℤ) : ℝ) • v j))
  rw [expect_norm_sum_rademacher_sq] at hcs
  have hsum_sq : ∑ j : Fin N, ‖v j‖ ^ 2 ≤ (N : ℝ) * R₂ ^ 2 := by
    calc ∑ j : Fin N, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin N, R₂ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg (v j)) (hv j) 2
      _ = (N : ℝ) * R₂ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt_le : Real.sqrt (∑ j : Fin N, ‖v j‖ ^ 2) ≤ Real.sqrt N * R₂ := by
    calc Real.sqrt (∑ j : Fin N, ‖v j‖ ^ 2)
        ≤ Real.sqrt ((N : ℝ) * R₂ ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt N * R₂ := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hR₂]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_sqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hcoeff : 0 ≤ (N : ℝ)⁻¹ * B₂ := mul_nonneg (inv_nonneg.mpr hN_pos.le) hB₂
  calc Finset.expect (Finset.univ : Finset (Fin N → ℤˣ)) _
      ≤ (N : ℝ)⁻¹ * B₂ * Real.sqrt (∑ j : Fin N, ‖v j‖ ^ 2) :=
        hexp_le.trans (mul_le_mul_of_nonneg_left hcs hcoeff)
    _ ≤ (N : ℝ)⁻¹ * B₂ * (Real.sqrt N * R₂) :=
        mul_le_mul_of_nonneg_left hsqrt_le hcoeff
    _ = B₂ * R₂ / Real.sqrt N := by
        have hpow : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
        calc (N : ℝ)⁻¹ * B₂ * (Real.sqrt N * R₂)
            = B₂ * R₂ * (Real.sqrt N / N) := by ring
          _ = B₂ * R₂ * (1 / Real.sqrt N) := by
              congr 1; rw [eq_div_iff hN_sqrt_ne]; field_simp [hN_pos.ne']; exact hpow
          _ = B₂ * R₂ / Real.sqrt N := by ring

private lemma isIIDSample_map_pi_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {P₀ : Measure E} {N : ℕ} {Z : Fin N → Ω → E}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ) :
    μ.map (fun ω j ↦ Z j ω) = Measure.pi (fun _ : Fin N ↦ P₀) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  have haem : ∀ j : Fin N, AEMeasurable (Z j) μ := fun j ↦ (hZ.measurable j).aemeasurable
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map haem).mp hZ.iIndepFun
  have hcongr : (fun j : Fin N ↦ μ.map (Z j)) = fun _ : Fin N ↦ P₀ :=
    funext fun j ↦ hZ.map_eq j
  exact hpi.trans (by rw [hcongr])

private lemma pi_compl_forall_mem_eq_zero_of_measurable {α : Type*} [MeasurableSpace α]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {N : ℕ} {A : Set α} (hA : MeasurableSet A)
    (hA_ae : ∀ᵐ w ∂P₀, w ∈ A) :
    (Measure.pi fun _ : Fin N ↦ P₀) {z : Fin N → α | ∀ j : Fin N, z j ∈ A}ᶜ = 0 := by
  have hsub : {z : Fin N → α | ∀ j : Fin N, z j ∈ A}ᶜ ⊆
      ⋃ j : Fin N, (fun z : Fin N → α ↦ z j) ⁻¹' Aᶜ := by
    intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hz
    obtain ⟨j, hj⟩ := hz; exact Set.mem_iUnion.mpr ⟨j, hj⟩
  refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun j ↦ ?_)
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ P₀) j
  rw [hmp.measure_preimage hA.compl.nullMeasurableSet]
  exact hA_ae

private lemma measureReal_compl_ge_one_sub' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {E B : Set α} (hB : MeasurableSet B) (hcover : ∀ x, x ∈ E ∨ x ∈ B)
    {δ : ℝ} (hle : ν.real B ≤ δ) :
    1 - δ ≤ ν.real E := by
  have hsub : Bᶜ ⊆ E := fun x hx ↦ (hcover x).resolve_right hx
  have hmono : ν.real Bᶜ ≤ ν.real E :=
    ENNReal.toReal_mono (measure_ne_top ν E) (measure_mono hsub)
  rw [measureReal_compl hB, probReal_univ] at hmono
  linarith

private lemma markov_tail_bound {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf_nn : ∀ w, 0 ≤ f w) (hf_int : Integrable f ν)
    {emp slack ζ : ℝ} (hslack : slack < ζ) (hmean : ∫ w, f w ∂ν ≤ emp + slack) :
    ν.real {w | emp + ζ ≤ f w} ≤ (emp + slack) / (emp + ζ) := by
  have hpos : 0 < emp + ζ := by
    have : 0 ≤ emp + slack := (integral_nonneg hf_nn).trans hmean
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν hf_nn) hf_int (emp + ζ)
  exact (le_div_iff₀' hpos).mpr (hmarkov.trans hmean)

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Master one-sided uniform PAC + Markov generalization bound for truncated absolute linear losses
`w ↦ |β^\top (φ w)|` over i.i.d. samples `Z` with common marginal law `P₀`, separate `L2`
Rademacher radii `(B₂, R₂)`, and `(q, p)` McDiarmid oscillation radii `(B_q, R_p)`. -/
private theorem measureReal_uniform_modAbsLoss_pac_ge {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {P₀ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {N m : ℕ} (hN : 0 < N) {Z : Fin N → Ω → α}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    {φ : α → Fin m → ℝ} (hφ : Measurable φ) {B₂ R₂ B_q R_p δ : ℝ}
    (hB₂ : 0 ≤ B₂) (hR₂ : 0 ≤ R₂) (hBq : 0 ≤ B_q) (hRp : 0 ≤ R_p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA_ae : ∀ᵐ w ∂P₀, ‖WithLp.toLp 2 (φ w)‖ ≤ R₂ ∧ ‖WithLp.toLp p (φ w)‖ ≤ R_p)
    (βStar : Ω → Fin m → ℝ)
    (hβ₂ : ∀ ω, ‖WithLp.toLp 2 (βStar ω)‖ ≤ B₂)
    (hβq : ∀ ω, ‖WithLp.toLp q (βStar ω)‖ ≤ B_q) :
    let slack := 2 * B₂ * R₂ / Real.sqrt N +
      B_q * R_p * Real.sqrt (8 * Real.log (2 / δ) / N)
    1 - δ ≤ μ.real {ω : Ω |
      (∫ w, |dotProduct (βStar ω) (φ w)| ∂P₀ ≤
        (N : ℝ)⁻¹ * (∑ j : Fin N, |dotProduct (βStar ω) (φ (Z j ω))|) + slack) ∧
      (∀ ζ : ℝ, slack < ζ →
        P₀.real {w | (N : ℝ)⁻¹ * (∑ j : Fin N, |dotProduct (βStar ω) (φ (Z j ω))|) + ζ ≤
          |dotProduct (βStar ω) (φ w)|} ≤
          ((N : ℝ)⁻¹ * (∑ j : Fin N, |dotProduct (βStar ω) (φ (Z j ω))|) + slack) /
            ((N : ℝ)⁻¹ * (∑ j : Fin N, |dotProduct (βStar ω) (φ (Z j ω))|) + ζ))} := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : IsProbabilityMeasure P₀ := hZ.isProbabilityMeasure_right
  let A : Set α := {w : α | ‖WithLp.toLp 2 (φ w)‖ ≤ R₂ ∧ ‖WithLp.toLp p (φ w)‖ ≤ R_p}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le (continuous_norm.measurable.comp ((WithLp.measurable_toLp 2 _).comp hφ))
      measurable_const).inter
    (measurableSet_le (continuous_norm.measurable.comp ((WithLp.measurable_toLp p _).comp hφ))
      measurable_const)
  let W : Set (Fin m → ℝ) :=
    {β : Fin m → ℝ | ‖WithLp.toLp 2 β‖ ≤ B₂ ∧ ‖WithLp.toLp q β‖ ≤ B_q}
  let C : ℝ := B_q * R_p
  have hC0 : 0 ≤ C := mul_nonneg hBq hRp
  let hfn : (Fin m → ℝ) → α → ℝ := fun β w ↦ A.indicator (fun u ↦ |dotProduct β (φ u)|) w
  let ℋ : Set (α → ℝ) := hfn '' W
  let ℱ : Set (α → ℝ) := (-·) '' ℋ
  have hW0 : (0 : Fin m → ℝ) ∈ W := by
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    refine ⟨?_, ?_⟩
    · change ‖(0 : PiLp 2 (fun _ : Fin m ↦ ℝ))‖ ≤ B₂; simp [hB₂]
    · change ‖(0 : PiLp q (fun _ : Fin m ↦ ℝ))‖ ≤ B_q; simp [hBq]
  have hdot_meas : ∀ β : Fin m → ℝ, Measurable (fun u : α ↦ dotProduct β (φ u)) := fun β ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp hφ)
  have hh_meas : ∀ β : Fin m → ℝ, Measurable (hfn β) := fun β ↦
    (continuous_abs.measurable.comp (hdot_meas β)).indicator hA_meas
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨_, ⟨β, _, rfl⟩, rfl⟩; exact (hh_meas β).neg
  have hh_bounds : ∀ β ∈ W, ∀ w : α, 0 ≤ hfn β w ∧ hfn β w ≤ C := fun β hβ w ↦ by
    by_cases hw : w ∈ A
    · simp only [hfn, Set.indicator_of_mem hw, abs_nonneg, true_and]
      exact (abs_dotProduct_le_norm_mul_norm (p := p) (q := q) β (φ w)).trans
        (mul_le_mul hβ.2 hw.2 (norm_nonneg _) hBq)
    · simp [hfn, Set.indicator_of_notMem hw, hC0]
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ w : α, |f w| ≤ C := by
    rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩ w
    obtain ⟨h0, hle⟩ := hh_bounds β hβ w
    change |-hfn β w| ≤ C
    rw [abs_neg, abs_of_nonneg h0]
    exact hle
  have hℱ_osc : ∀ f ∈ ℱ, ∀ a b : α, |f a - f b| ≤ C := by
    rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩ a b
    obtain ⟨ha0, haC⟩ := hh_bounds β hβ a
    obtain ⟨hb0, hbC⟩ := hh_bounds β hβ b
    change |-hfn β a - -hfn β b| ≤ C
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hℋ_sep : HasCountablePointwiseDense ℋ := by
    refine hasCountablePointwiseDense_image_of_continuous W hfn fun w ↦ ?_
    by_cases hw : w ∈ A
    · simp only [hfn, Set.indicator_of_mem hw]
      exact (continuous_finset_sum_real Finset.univ (fun k (β : Fin m → ℝ) ↦ β k * φ w k)
        fun k _ ↦ (continuous_apply k).mul continuous_const).abs
    · simp only [hfn, Set.indicator_of_notMem hw]; exact continuous_const
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℋ_sep.neg
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f := fun f hf ↦ hℱ_meas f (hsub hf)
  have hbd₀ : ∀ f ∈ ℱ₀, ∀ w : α, |f w| ≤ C := fun f hf ↦ hℱ_bdd f (hsub hf)
  have hosc₀ : ∀ f ∈ ℱ₀, ∀ a b : α, |f a - f b| ≤ C := fun f hf ↦ hℱ_osc f (hsub hf)
  have hrad_le : ∀ z : Fin N → α, empiricalRademacherComplexity ℱ z ≤ B₂ * R₂ / Real.sqrt N :=
    fun z ↦ by
    let ψ : α → Fin m → ℝ := A.indicator φ
    let linW : Set (α → ℝ) := (fun (β : Fin m → ℝ) (w : α) ↦ dotProduct β (ψ w)) '' W
    let linB₂ : Set (α → ℝ) :=
      (fun (β : Fin m → ℝ) (w : α) ↦ dotProduct β (ψ w)) ''
        {β : Fin m → ℝ | ‖WithLp.toLp 2 β‖ ≤ B₂}
    have hℋ_eq : ℋ = (fun f w ↦ |f w|) '' linW := by
      ext g; simp only [ℋ, linW, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨β, hβ, rfl⟩; refine ⟨_, ⟨β, hβ, rfl⟩, funext fun w ↦ ?_⟩
        by_cases hw : w ∈ A <;> simp [hfn, ψ, hw]
      · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩; refine ⟨β, hβ, funext fun w ↦ ?_⟩
        by_cases hw : w ∈ A <;> simp [hfn, ψ, hw]
    have hψ_le : ∀ j : Fin N, ‖WithLp.toLp 2 (ψ (z j))‖ ≤ R₂ := fun j ↦ by
      by_cases hj : z j ∈ A
      · simp only [ψ, Set.indicator_of_mem hj]; exact hj.1
      · simp [ψ, Set.indicator_of_notMem hj, hR₂]
    have hbdd_B₂ : ∃ M, ∀ f ∈ linB₂, ∀ j : Fin N, |f (z j)| ≤ M := by
      refine ⟨B₂ * R₂, ?_⟩
      rintro _ ⟨β, hβ, rfl⟩ j
      have : ENNReal.HolderConjugate 2 2 :=
        ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
      exact (abs_dotProduct_le_norm_mul_norm (p := 2) (q := 2) β (ψ (z j))).trans
        (mul_le_mul hβ (hψ_le j) (norm_nonneg _) hB₂)
    have hbdd_W : ∃ M, ∀ f ∈ linW, ∀ j : Fin N, |f (z j)| ≤ M := by
      obtain ⟨M, hM⟩ := hbdd_B₂
      exact ⟨M, fun f ⟨β, hβ, hEq⟩ j ↦ hM f ⟨β, hβ.1, hEq⟩ j⟩
    rw [empiricalRademacherComplexity_neg, hℋ_eq]
    have hcontr := empiricalRademacherComplexity_comp_lipschitz_le (ℱ := linW) (x := z) hbdd_W
      zero_le_one abs fun a b ↦ by simpa only [one_mul] using abs_abs_sub_abs_le_abs_sub a b
    rw [one_mul] at hcontr
    have hmono := empiricalRademacherComplexity_mono (ℱ := linW) (𝒢 := linB₂) (x := z)
      (Set.image_mono fun β hβ ↦ hβ.1) hbdd_B₂
    exact hcontr.trans (hmono.trans (empiricalRademacherComplexity_linear_ball_le hN hB₂ hR₂ ψ z
      hψ_le))
  have hpop_rad : populationRademacherComplexity (Fin N) P₀ ℱ ≤ B₂ * R₂ / Real.sqrt N := by
    rw [populationRademacherComplexity_eq_of_pointwiseDense P₀ (Fin N) hsub hℱ_bdd hlim,
      populationRademacherComplexity_def]
    calc ∫ z : Fin N → α, empiricalRademacherComplexity ℱ₀ z ∂Measure.pi (fun _ : Fin N ↦ P₀)
        ≤ ∫ _z : Fin N → α, (B₂ * R₂ / Real.sqrt N) ∂Measure.pi (fun _ : Fin N ↦ P₀) := by
          refine integral_mono
            (integrable_empiricalRademacherComplexity_of_bdd P₀ hcnt hm₀ hC0 hbd₀)
            (integrable_const _) fun z ↦ ?_
          rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hℱ_bdd hlim z]
          exact hrad_le z
      _ = B₂ * R₂ / Real.sqrt N := by simp
  have hpop_rad0 : populationRademacherComplexity (Fin N) P₀ ℱ₀ ≤ B₂ * R₂ / Real.sqrt N := by
    rw [← populationRademacherComplexity_eq_of_pointwiseDense P₀ (Fin N) hsub hℱ_bdd hlim]
    exact hpop_rad
  have hsym : ∫ z : Fin N → α, empiricalSupExcess P₀ ℱ₀ z ∂Measure.pi (fun _ : Fin N ↦ P₀) ≤
      2 * B₂ * R₂ / Real.sqrt N :=
    calc ∫ z : Fin N → α, empiricalSupExcess P₀ ℱ₀ z ∂Measure.pi (fun _ : Fin N ↦ P₀)
        ≤ 2 * populationRademacherComplexity (Fin N) P₀ ℱ₀ :=
          integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin N) P₀ hcnt hm₀ hC0 hbd₀
      _ ≤ 2 * (B₂ * R₂ / Real.sqrt N) := mul_le_mul_of_nonneg_left hpop_rad0 zero_le_two
      _ = 2 * B₂ * R₂ / Real.sqrt N := by ring
  let t : ℝ := C * Real.sqrt (8 * Real.log (2 / δ) / N)
  let slack : ℝ := 2 * B₂ * R₂ / Real.sqrt N + t
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (hδ1.trans (by norm_num)))
  have ht0 : 0 ≤ t := mul_nonneg hC0 (Real.sqrt_nonneg _)
  let BadExcess : Set (Fin N → α) := {z : Fin N → α | slack < empiricalSupExcess P₀ ℱ₀ z}
  have hBad_meas : MeasurableSet BadExcess :=
    measurableSet_lt measurable_const (measurable_empiricalSupExcess P₀ hcnt hm₀)
  have hBad_prob : (Measure.pi fun _ : Fin N ↦ P₀).real BadExcess ≤ δ := by
    rcases eq_or_lt_of_le hC0 with hC_eq | hC_pos
    · have hzero : ∀ z : Fin N → α, empiricalSupExcess P₀ ℱ₀ z = 0 := fun z ↦ by
        rw [← empiricalSupExcess_eq_of_pointwiseDense P₀ hsub hℱ_meas hℱ_bdd hlim z,
          empiricalSupExcess_def]
        have hf0 : ∀ f ∈ ℱ, f = 0 := fun f hf ↦
          funext fun w ↦ abs_nonpos_iff.mp ((hℱ_bdd f hf w).trans hC_eq.symm.le)
        have himg : (fun f ↦ empiricalExpectation z f - ∫ a, f a ∂P₀) '' ℱ = {0} := by
          ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨f, hf, rfl⟩; simp [hf0 f hf],
            fun hv ↦ ⟨0, ⟨hfn 0, ⟨0, hW0, rfl⟩, by ext; simp [hfn]⟩, by simp [hv]⟩⟩
        rw [himg, csSup_singleton]
      have hslack0 : 0 ≤ slack := by
        dsimp [slack]; exact add_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) ht0
      have hemp : BadExcess = ∅ := by
        ext z; simp only [BadExcess, Set.mem_ofPred_eq, hzero z, Set.mem_empty_iff_false, iff_false,
          not_lt]
        exact hslack0
      rw [hemp, measureReal_empty]; exact hδ.le
    · have hint₀ : ∀ f ∈ ℱ₀, Integrable f P₀ := fun f hf ↦
        Integrable.of_bound (hm₀ f hf).aestronglyMeasurable C
          (ae_of_all P₀ fun w ↦ (Real.norm_eq_abs _).trans_le (hbd₀ f hf w))
      have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin N) P₀ hcnt hm₀ hint₀
        hC_pos hosc₀ ht0
      have hsub_mc : BadExcess ⊆ {z : Fin N → α | t ≤ empiricalSupExcess P₀ ℱ₀ z -
          ∫ y, empiricalSupExcess P₀ ℱ₀ y ∂Measure.pi (fun _ : Fin N ↦ P₀)} := fun z hz ↦ by
        simp only [BadExcess, Set.mem_ofPred_eq] at hz ⊢
        dsimp [slack] at hz; linarith
      have hexp_le : Real.exp (-2 * (Fintype.card (Fin N) : ℝ) * t ^ 2 / C ^ 2) ≤ δ := by
        rw [Fintype.card_fin]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hC_ne : C ≠ 0 := hC_pos.ne'
        have harg_eq : -2 * (N : ℝ) * t ^ 2 / C ^ 2 = -16 * Real.log (2 / δ) := by
          dsimp [t]
          rw [mul_pow, Real.sq_sqrt (div_nonneg (by positivity) (Nat.cast_nonneg N))]
          field_simp; ring
        have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
        have hlog12 : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
          Real.log_le_log (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
        have hlog_inv : Real.log δ = -Real.log (1 / δ) := by
          rw [one_div, Real.log_inv, neg_neg]
        rw [harg_eq]
        calc Real.exp (-16 * Real.log (2 / δ))
            ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
          _ = δ := Real.exp_log hδ
      exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_mc)).trans hmc).trans
        hexp_le
  let BadPi : Set (Fin N → α) := BadExcess ∪ {z : Fin N → α | ∀ j : Fin N, z j ∈ A}ᶜ
  have hAllA_meas : MeasurableSet {z : Fin N → α | ∀ j : Fin N, z j ∈ A} := by
    have : {z : Fin N → α | ∀ j : Fin N, z j ∈ A} = ⋂ j : Fin N, (fun z ↦ z j) ⁻¹' A := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ hA_meas.preimage (measurable_pi_apply j)
  have hBadPi_meas : MeasurableSet BadPi := hBad_meas.union hAllA_meas.compl
  have hnull_pi := pi_compl_forall_mem_eq_zero_of_measurable (N := N) hA_meas hA_ae
  have hBadPi_prob : (Measure.pi fun _ : Fin N ↦ P₀).real BadPi ≤ δ := by
    have hle_m : (Measure.pi fun _ : Fin N ↦ P₀) BadPi ≤
        (Measure.pi fun _ : Fin N ↦ P₀) BadExcess := by
      calc (Measure.pi fun _ : Fin N ↦ P₀) BadPi
          ≤ (Measure.pi fun _ : Fin N ↦ P₀) BadExcess +
              (Measure.pi fun _ : Fin N ↦ P₀) {z : Fin N → α | ∀ j : Fin N, z j ∈ A}ᶜ :=
            measure_union_le _ _
        _ = (Measure.pi fun _ : Fin N ↦ P₀) BadExcess := by rw [hnull_pi, add_zero]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_m).trans hBad_prob
  let Zvec : Ω → Fin N → α := fun ω j ↦ Z j ω
  have hZvec_aem : AEMeasurable Zvec μ :=
    AEMeasurable.of_eval (fun j ↦ (hZ.measurable j).aemeasurable)
  have hmap_pi := isIIDSample_map_pi_eq hZ
  let BadΩ : Set Ω := toMeasurable μ (Zvec ⁻¹' BadPi)
  have hBadΩ_meas : MeasurableSet BadΩ := measurableSet_toMeasurable μ _
  have hBadΩ_prob : μ.real BadΩ ≤ δ := by
    have hm_eq : μ BadΩ = (Measure.pi fun _ : Fin N ↦ P₀) BadPi := by
      rw [measure_toMeasurable, ← hmap_pi,
        Measure.map_apply_of_aemeasurable hZvec_aem hBadPi_meas]
    simpa [Measure.real, hm_eq] using hBadPi_prob
  refine measureReal_compl_ge_one_sub' hBadΩ_meas ?_ hBadΩ_prob
  intro ω
  by_cases hω_bad : ω ∈ BadΩ
  · exact Or.inr hω_bad
  · refine Or.inl ?_
    have hω_not_pre : ω ∉ Zvec ⁻¹' BadPi := fun hmem ↦
      hω_bad (subset_toMeasurable μ (Zvec ⁻¹' BadPi) hmem)
    simp only [BadPi, Set.mem_preimage, Set.mem_union, BadExcess, Set.mem_ofPred_eq,
      Set.mem_compl_iff, not_or, not_lt, Classical.not_not] at hω_not_pre
    obtain ⟨hexcess_le, hZA⟩ := hω_not_pre
    rw [← empiricalSupExcess_eq_of_pointwiseDense P₀ hsub hℱ_meas hℱ_bdd hlim (Zvec ω)]
      at hexcess_le
    let β := βStar ω
    have hβ_mem : β ∈ W := ⟨hβ₂ ω, hβq ω⟩
    have hf_mem : -hfn β ∈ ℱ := ⟨hfn β, ⟨β, hβ_mem, rfl⟩, rfl⟩
    have hbdd_sup : BddAbove ((fun f ↦ empiricalExpectation (Zvec ω) f - ∫ a, f a ∂P₀) '' ℱ) :=
      bddAbove_empiricalSupExcess_of_osc P₀
        (fun f hf ↦ Integrable.of_bound (hℱ_meas f hf).aestronglyMeasurable C
          (ae_of_all P₀ fun w ↦ (Real.norm_eq_abs _).trans_le (hℱ_bdd f hf w)))
        hℱ_osc (Zvec ω)
    have hpt_le := (le_empiricalSupExcess hbdd_sup hf_mem).trans hexcess_le
    have hemp_eq : empiricalExpectation (Zvec ω) (-hfn β) =
        -((N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (φ (Z j ω))|) := by
      rw [Pi.neg_def, empiricalExpectation_neg, empiricalExpectation_def, Fintype.card_fin]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hfn, Zvec, Set.indicator_of_mem (hZA j)]
    have hint_ae : (fun u : α ↦ |dotProduct β (φ u)|) =ᵐ[P₀] hfn β := by
      filter_upwards [hA_ae] with u hu
      have huA : u ∈ A := hu
      exact (Set.indicator_of_mem huA (fun v ↦ |dotProduct β (φ v)|)).symm
    have hint_hfn : Integrable (hfn β) P₀ :=
      Integrable.of_bound (hh_meas β).aestronglyMeasurable C
        (ae_of_all P₀ fun u ↦ by
          obtain ⟨h0, hle⟩ := hh_bounds β hβ_mem u
          rw [Real.norm_of_nonneg h0]; exact hle)
    have hint_raw : Integrable (fun u : α ↦ |dotProduct β (φ u)|) P₀ :=
      hint_hfn.congr hint_ae.symm
    have hint_eq : ∫ a, (-hfn β) a ∂P₀ = -∫ u, |dotProduct β (φ u)| ∂P₀ := by
      rw [Pi.neg_def, integral_neg, integral_congr_ae hint_ae]
    rw [hemp_eq, hint_eq] at hpt_le
    have hpart1 : ∫ u, |dotProduct β (φ u)| ∂P₀ ≤
        (N : ℝ)⁻¹ * (∑ j : Fin N, |dotProduct β (φ (Z j ω))|) +
          (2 * B₂ * R₂ / Real.sqrt N + B_q * R_p * Real.sqrt (8 * Real.log (2 / δ) / N)) := by
      dsimp [slack, t, C] at hpt_le; linarith
    exact ⟨hpart1, fun ζ hζ ↦ markov_tail_bound (fun _ ↦ abs_nonneg _) hint_raw hζ hpart1⟩

/-! ### 3. Proposition 2: Out-of-Sample Guarantees on $\mathbb{F}^{\mathcal{S}}$ (`pr:osp1`) -/

/-- Joint out-of-sample expected loss and Markov tail event
on test distribution `Q` for parameter estimators `(νStar, ωStar)` with slack `slack`. -/
def IsOspPacEvent {Ω : Type*} {N P d : ℕ}
    (Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (slack : ℝ) : Set Ω :=
  {ω : Ω |
    let β := scnnRegWeight (νStar ω) (ωStar ω)
    let emp := (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
    (∫ z, |dotProduct β (modifiedSample S z.1 z.2)| ∂Q) ≤ emp + slack ∧
    (∀ ζ : ℝ, slack < ζ →
      Q.real {z | emp + ζ ≤ |dotProduct β (modifiedSample S z.1 z.2)|} ≤
        (emp + slack) / (emp + ζ))}

/-- Definitional characterization of `IsOspPacEvent`. -/
@[simp] theorem mem_isOspPacEvent_iff {Ω : Type*} {N P d : ℕ}
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    {S : Fin P → EuclideanSpace ℝ (Fin d)}
    {νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d)}
    {Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {slack : ℝ} {ω : Ω} :
    ω ∈ IsOspPacEvent Z S νStar ωStar Q slack ↔
      let β := scnnRegWeight (νStar ω) (ωStar ω)
      let emp := (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
      (∫ z, |dotProduct β (modifiedSample S z.1 z.2)| ∂Q) ≤ emp + slack ∧
      (∀ ζ : ℝ, slack < ζ →
        Q.real {z | emp + ζ ≤ |dotProduct β (modifiedSample S z.1 z.2)|} ≤
          (emp + slack) / (emp + ζ)) := by rfl

/-- Definitional expansion of `IsOspPacEvent`. -/
lemma isOspPacEvent_def {Ω : Type*} {N P d : ℕ}
    (Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ)
    (S : Fin P → EuclideanSpace ℝ (Fin d))
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (slack : ℝ) :
    IsOspPacEvent Z S νStar ωStar Q slack =
      {ω : Ω |
        let β := scnnRegWeight (νStar ω) (ωStar ω)
        let emp := (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
        (∫ z, |dotProduct β (modifiedSample S z.1 z.2)| ∂Q) ≤ emp + slack ∧
        (∀ ζ : ℝ, slack < ζ →
          Q.real {z | emp + ζ ≤ |dotProduct β (modifiedSample S z.1 z.2)|} ≤
            (emp + slack) / (emp + ζ))} := by rfl

private lemma ae_modifiedSample_of_isBoundedModifiedSample {p : ℝ≥0∞} [Fact (1 ≤ p)] {P d : ℕ}
    {S : Fin P → EuclideanSpace ℝ (Fin d)}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {Rhat : ℝ}
    (hb : IsBoundedModifiedSample p S P₀ Rhat) :
    ∀ᵐ zHat ∂(modifiedSampleDist p S P₀), ‖zHat‖ ≤ Rhat := by
  rw [modifiedSampleDist_def, ae_map_iff (measurable_modifiedSampleLp p S).aemeasurable
    (measurableSet_le continuous_norm.measurable measurable_const)]
  exact hb.2

private theorem wdr_modified_pac_core {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N P d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hN : 0 < N)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ) (S : Fin P → EuclideanSpace ℝ (Fin d))
    {B₂ R₂ B_q R_p δ : ℝ} (hB₂ : 0 ≤ B₂) (hR₂ : 0 ≤ R₂) (hBq : 0 ≤ B_q) (hRp : 0 ≤ R_p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA_ae : ∀ᵐ w ∂(modifiedSampleDist p S P₀),
      ‖WithLp.toLp 2 (WithLp.ofLp w)‖ ≤ R₂ ∧ ‖WithLp.toLp p (WithLp.ofLp w)‖ ≤ R_p)
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (hβ₂ : ∀ ω, ‖WithLp.toLp 2 (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ B₂)
    (hβq : ∀ ω, ‖WithLp.toLp q (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ B_q) :
    let F_S := modifiedSampleDist p S P₀
    let slack := 2 * B₂ * R₂ / Real.sqrt N +
      B_q * R_p * Real.sqrt (8 * Real.log (2 / δ) / N)
    1 - δ ≤ μ.real {ω : Ω |
      let β := scnnRegWeight (νStar ω) (ωStar ω)
      let emp := (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
      (∫ zHat, |dotProduct β (WithLp.ofLp zHat)| ∂F_S) ≤ emp + slack ∧
      (∀ ζ : ℝ, slack < ζ →
        F_S.real {zHat | emp + ζ ≤ |dotProduct β (WithLp.ofLp zHat)|} ≤
          (emp + slack) / (emp + ζ))} := by
  let Zhat : Fin N → Ω → PiLp p (fun _ : Fin (2 * (P * d) + 1) ↦ ℝ) :=
    fun j ω ↦ modifiedSampleLp p S (Z j ω).1 (Z j ω).2
  have hZhat : ProbabilityTheory.IsIIDSample Zhat (modifiedSampleDist p S P₀) μ :=
    isIIDSample_modifiedSampleLp p hZ S
  have hpac := measureReal_uniform_modAbsLoss_pac_ge (p := p) (q := q) hN hZhat
    (WithLp.measurable_ofLp p _) hB₂ hR₂ hBq hRp hδ hδ1 hA_ae
    (fun ω ↦ scnnRegWeight (νStar ω) (ωStar ω)) hβ₂ hβq
  dsimp only at hpac ⊢
  simpa only [Zhat, ofLp_modifiedSampleLp] using hpac

/-- **Proposition 2 (`\label{pr:osp1}`, `main.tex:566–579`) for `WDR2-SCNNT`**:
under Assumptions 1 (`ProbabilityTheory.IsIIDSample`), 2 (`IsBoundedModifiedSample 2`), and 3
(`‖scnnRegWeight (νStar ω) (ωStar ω)‖_2 ≤ Bstar`), with probability at least `1 - δ` over the
training draw, BOTH the expected out-of-sample error bound (Part 1) and the Markov tail bound
for all `ζ > ospSlack Bstar Rhat δ N` (Part 2) hold simultaneously on $\mathbb{F}^{\mathcal{S}}$. -/
theorem wdr2_outOfSample_modified_pac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N P d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hN : 0 < N)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {Rhat Bstar δ : ℝ}
    (hbZ : IsBoundedModifiedSample 2 S P₀ Rhat)
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (hB : ∀ ω, ‖WithLp.toLp 2 (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ Bstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let F_S := modifiedSampleDist 2 S P₀
    1 - δ ≤ μ.real {ω : Ω |
      let β := scnnRegWeight (νStar ω) (ωStar ω)
      let emp := (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
      (∫ zHat, |dotProduct β (WithLp.ofLp zHat)| ∂F_S) ≤ emp + ospSlack Bstar Rhat δ N ∧
      (∀ ζ : ℝ, ospSlack Bstar Rhat δ N < ζ →
        F_S.real {zHat | emp + ζ ≤ |dotProduct β (WithLp.ofLp zHat)|} ≤
          (emp + ospSlack Bstar Rhat δ N) / (emp + ζ))} := by
  have : ENNReal.HolderConjugate 2 2 := ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ Bstar := (norm_nonneg _).trans (hB ω₀)
  have hA_ae : ∀ᵐ w ∂(modifiedSampleDist 2 S P₀),
      ‖WithLp.toLp 2 (WithLp.ofLp w)‖ ≤ Rhat ∧ ‖WithLp.toLp 2 (WithLp.ofLp w)‖ ≤ Rhat := by
    filter_upwards [ae_modifiedSample_of_isBoundedModifiedSample hbZ] with w hw
    simpa [WithLp.toLp_ofLp] using hw
  simpa only [← ospSlack_def] using
    wdr_modified_pac_core (p := 2) (q := 2) hN hZ S hB0 hbZ.1 hB0 hbZ.1 hδ hδ1 hA_ae νStar ωStar
      hB hB

/-- **Sharp `√(2Pd + 1)`-repaired Proposition 2 for `WDR1-SCNNT`**:
replaces the unscaled `Rademacher` radius in `ospSlack` by `√(2Pd + 1) * Bstar * Rhat` using
`‖β‖_2 ≤ √(2Pd + 1) ‖β‖_∞` and `‖ẑ‖_2 ≤ ‖ẑ‖_1`, keeping the McDiarmid term uninflated. -/
theorem wdr1_outOfSample_modified_pac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N P d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hN : 0 < N)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {Rhat Bstar δ : ℝ}
    (hbZ : IsBoundedModifiedSample 1 S P₀ Rhat)
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (hB : ∀ ω, ‖WithLp.toLp ⊤ (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ Bstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let F_S := modifiedSampleDist 1 S P₀
    let slack := 2 * (Real.sqrt (2 * P * d + 1 : ℝ) * Bstar) * Rhat / Real.sqrt N +
      Bstar * Rhat * Real.sqrt (8 * Real.log (2 / δ) / N)
    1 - δ ≤ μ.real {ω : Ω |
      let β := scnnRegWeight (νStar ω) (ωStar ω)
      let emp := (N : ℝ)⁻¹ * ∑ j : Fin N, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
      (∫ zHat, |dotProduct β (WithLp.ofLp zHat)| ∂F_S) ≤ emp + slack ∧
      (∀ ζ : ℝ, slack < ζ →
        F_S.real {zHat | emp + ζ ≤ |dotProduct β (WithLp.ofLp zHat)|} ≤
          (emp + slack) / (emp + ζ))} := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ Bstar := (norm_nonneg _).trans (hB ω₀)
  have hdim : ((2 * (P * d) + 1 : ℕ) : ℝ) = (2 * P * d + 1 : ℝ) := by push_cast; ring
  have hB₂ : ∀ ω, ‖WithLp.toLp 2 (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤
      Real.sqrt (2 * P * d + 1 : ℝ) * Bstar := fun ω ↦
    (norm_toLp_two_le_sqrt_card_mul_top _).trans
      (by rw [hdim]; exact mul_le_mul_of_nonneg_left (hB ω) (Real.sqrt_nonneg _))
  have hA_ae : ∀ᵐ w ∂(modifiedSampleDist 1 S P₀),
      ‖WithLp.toLp 2 (WithLp.ofLp w)‖ ≤ Rhat ∧ ‖WithLp.toLp 1 (WithLp.ofLp w)‖ ≤ Rhat := by
    filter_upwards [ae_modifiedSample_of_isBoundedModifiedSample hbZ] with w hw
    exact ⟨(norm_toLp_two_le_one (WithLp.ofLp w)).trans (by simpa [WithLp.toLp_ofLp] using hw),
      by simpa [WithLp.toLp_ofLp] using hw⟩
  exact wdr_modified_pac_core (p := 1) (q := ⊤) hN hZ S
    (mul_nonneg (Real.sqrt_nonneg _) hB0) hbZ.1 hB0 hbZ.1 hδ hδ1 hA_ae νStar ωStar hB₂ hB

/-! ### 4. Proposition 3: Out-of-Sample Guarantees on $\mathbb{P}^{\mathcal{S}}$
(`pr:osp2`, `eq:rademachE`) -/

private lemma norm_toLp_two_scnnRegWeight_le {Ω : Type*} {P d : ℕ}
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d)) {Bstar : ℝ}
    (hB : ∀ ω, ‖WithLp.toLp ⊤ (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ Bstar) (ω : Ω) :
    ‖WithLp.toLp 2 (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤
      Real.sqrt (2 * P * d + 1 : ℝ) * Bstar := by
  have hdim : ((2 * (P * d) + 1 : ℕ) : ℝ) = (2 * P * d + 1 : ℝ) := by push_cast; ring
  exact (norm_toLp_two_le_sqrt_card_mul_top _).trans
    (by rw [hdim]; exact mul_le_mul_of_nonneg_left (hB ω) (Real.sqrt_nonneg _))

private lemma wdr2_original_ae_bound {P d : ℕ} (hP : 0 < P)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (S : Fin P → EuclideanSpace ℝ (Fin d))
    {R S_bd T Rmc : ℝ} (hb_mc : ∀ᵐ z ∂P₀, ‖modifiedSampleLp 2 S z.1 z.2‖ ≤ Rmc)
    (hbO : IsBoundedOriginalSample 2 P₀ R S_bd T) :
    0 ≤ Real.sqrt (2 * (P : ℝ)) * R ∧
    ∀ᵐ z ∂P₀,
      ‖WithLp.toLp 2 (modifiedSample S z.1 z.2)‖ ≤ Real.sqrt (2 * (P : ℝ)) * R ∧
      ‖WithLp.toLp 2 (modifiedSample S z.1 z.2)‖ ≤ Rmc := by
  have hbZ_orig := hbO.isBoundedModifiedSample_two hP S
  refine ⟨hbZ_orig.1, ?_⟩
  filter_upwards [hbZ_orig.2, hb_mc] with z hzo hzm
  simp only [modifiedSampleLp_def] at hzo hzm
  exact ⟨hzo, hzm⟩

private lemma wdr1_original_ae_bound {P d : ℕ} (hP : 0 < P)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (S : Fin P → EuclideanSpace ℝ (Fin d))
    {R S_bd T Rmc : ℝ} (hb_mc : ∀ᵐ z ∂P₀, ‖modifiedSampleLp 1 S z.1 z.2‖ ≤ Rmc)
    (hbO : IsBoundedOriginalSample 1 P₀ R S_bd T) :
    0 ≤ 2 * (P : ℝ) * R ∧
    ∀ᵐ z ∂P₀,
      ‖WithLp.toLp 2 (modifiedSample S z.1 z.2)‖ ≤ 2 * (P : ℝ) * R ∧
      ‖WithLp.toLp 1 (modifiedSample S z.1 z.2)‖ ≤ Rmc := by
  have hbZ_orig := hbO.isBoundedModifiedSample_one hP S
  refine ⟨hbZ_orig.1, ?_⟩
  filter_upwards [hbZ_orig.2, hb_mc] with z hzo hzm
  simp only [modifiedSampleLp_def] at hzo hzm
  exact ⟨(norm_toLp_two_le_one (modifiedSample S z.1 z.2)).trans hzo, hzm⟩

/-- **Proposition 3 for `WDR2-SCNNT` (`l = 2`) from Assumptions 1 + 3 + 4**:
both the expected out-of-sample error bound and the Markov tail bound hold on the original data
distribution `P₀` with probability at least `1 - δ`. -/
theorem wdr2_outOfSample_original_pac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N P d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hN : 0 < N) (hP : 0 < P)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {R S_bd T Bstar δ : ℝ}
    (hbO : IsBoundedOriginalSample 2 P₀ R S_bd T)
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (hB : ∀ ω, ‖WithLp.toLp 2 (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ Bstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real (IsOspPacEvent Z S νStar ωStar P₀
      (ospSlack Bstar (Real.sqrt (2 * (P : ℝ)) * R) δ N)) := by
  have : ENNReal.HolderConjugate 2 2 := ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ Bstar := (norm_nonneg _).trans (hB ω₀)
  have hbZ := hbO.isBoundedModifiedSample_two hP S
  obtain ⟨hR₂, hA_ae⟩ := wdr2_original_ae_bound hP S hbZ.2 hbO
  have hpac := measureReal_uniform_modAbsLoss_pac_ge (p := 2) (q := 2) hN hZ
    (measurable_modifiedSample S) hB0 hR₂ hB0 hbZ.1 hδ hδ1 hA_ae
    (fun ω ↦ scnnRegWeight (νStar ω) (ωStar ω)) hB hB
  have hslack : 2 * Bstar * (Real.sqrt (2 * (P : ℝ)) * R) / Real.sqrt N +
      Bstar * (Real.sqrt (2 * (P : ℝ)) * R) * Real.sqrt (8 * Real.log (2 / δ) / N) =
      ospSlack Bstar (Real.sqrt (2 * (P : ℝ)) * R) δ N := by
    rw [ospSlack_def]
  rw [isOspPacEvent_def]
  simpa only [hslack] using hpac

/-- **Literal `\label{eq:rademachE}` (`main.tex:601`, `l = 2`) for `WDR2-SCNNT`**: combines
Assumption 4 (`psi2 Bstar P R` in the Rademacher term) with Assumption 2 (`Bstar * Rhat` in the
McDiarmid term). -/
theorem wdr2_outOfSample_original_mixed_pac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N P d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hN : 0 < N) (hP : 0 < P)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {Rhat R S_bd T Bstar δ : ℝ}
    (hbZ : IsBoundedModifiedSample 2 S P₀ Rhat)
    (hbO : IsBoundedOriginalSample 2 P₀ R S_bd T)
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (hB : ∀ ω, ‖WithLp.toLp 2 (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ Bstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real (IsOspPacEvent Z S νStar ωStar P₀
      (2 * psi2 Bstar P R / Real.sqrt N +
        Bstar * Rhat * Real.sqrt (8 * Real.log (2 / δ) / N))) := by
  have : ENNReal.HolderConjugate 2 2 := ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ Bstar := (norm_nonneg _).trans (hB ω₀)
  obtain ⟨hR₂, hA_ae⟩ := wdr2_original_ae_bound hP S hbZ.2 hbO
  have hpac := measureReal_uniform_modAbsLoss_pac_ge (p := 2) (q := 2) hN hZ
    (measurable_modifiedSample S) hB0 hR₂ hB0 hbZ.1 hδ hδ1 hA_ae
    (fun ω ↦ scnnRegWeight (νStar ω) (ωStar ω)) hB hB
  rw [isOspPacEvent_def]
  simpa only [psi2_def, mul_assoc] using hpac

/-- **Sharp `√(2Pd + 1)`-repaired Proposition 3 (`l = 1`) for `WDR1-SCNNT`** under Assumptions
1 + 3 + 4 (`p = 1`). -/
theorem wdr1_outOfSample_original_pac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N P d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hN : 0 < N) (hP : 0 < P)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {R S_bd T Bstar δ : ℝ}
    (hbO : IsBoundedOriginalSample 1 P₀ R S_bd T)
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (hB : ∀ ω, ‖WithLp.toLp ⊤ (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ Bstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real (IsOspPacEvent Z S νStar ωStar P₀
      (2 * (Real.sqrt (2 * P * d + 1 : ℝ) * Bstar) * (2 * (P : ℝ) * R) / Real.sqrt N +
        psi1 Bstar P R * Real.sqrt (8 * Real.log (2 / δ) / N))) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ Bstar := (norm_nonneg _).trans (hB ω₀)
  have hbZ := hbO.isBoundedModifiedSample_one hP S
  obtain ⟨hR₂, hA_ae⟩ := wdr1_original_ae_bound hP S hbZ.2 hbO
  have hpac := measureReal_uniform_modAbsLoss_pac_ge (p := 1) (q := ⊤) hN hZ
    (measurable_modifiedSample S) (mul_nonneg (Real.sqrt_nonneg _) hB0) hR₂ hB0 hbZ.1 hδ hδ1 hA_ae
    (fun ω ↦ scnnRegWeight (νStar ω) (ωStar ω)) (norm_toLp_two_scnnRegWeight_le νStar ωStar hB) hB
  rw [isOspPacEvent_def]
  simpa only [psi1_def, mul_assoc] using hpac

/-- **Sharp `√(2Pd + 1)`-repaired literal `\label{eq:rademachE}` (`l = 1`) for `WDR1-SCNNT`**:
combines Assumption 4 (`psi1 Bstar P R` in the Rademacher term with the `√(2Pd + 1)` factor) and
Assumption 2 (`Bstar * Rhat` in the McDiarmid term). -/
theorem wdr1_outOfSample_original_mixed_pac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N P d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hN : 0 < N) (hP : 0 < P)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ : ProbabilityTheory.IsIIDSample Z P₀ μ)
    (S : Fin P → EuclideanSpace ℝ (Fin d)) {Rhat R S_bd T Bstar δ : ℝ}
    (hbZ : IsBoundedModifiedSample 1 S P₀ Rhat)
    (hbO : IsBoundedOriginalSample 1 P₀ R S_bd T)
    (νStar ωStar : Ω → Fin P → EuclideanSpace ℝ (Fin d))
    (hB : ∀ ω, ‖WithLp.toLp ⊤ (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ Bstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real (IsOspPacEvent Z S νStar ωStar P₀
      (2 * Real.sqrt (2 * P * d + 1 : ℝ) * psi1 Bstar P R / Real.sqrt N +
        Bstar * Rhat * Real.sqrt (8 * Real.log (2 / δ) / N))) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ Bstar := (norm_nonneg _).trans (hB ω₀)
  obtain ⟨hR₂, hA_ae⟩ := wdr1_original_ae_bound hP S hbZ.2 hbO
  have hpac := measureReal_uniform_modAbsLoss_pac_ge (p := 1) (q := ⊤) hN hZ
    (measurable_modifiedSample S) (mul_nonneg (Real.sqrt_nonneg _) hB0) hR₂ hB0 hbZ.1 hδ hδ1 hA_ae
    (fun ω ↦ scnnRegWeight (νStar ω) (ωStar ω)) (norm_toLp_two_scnnRegWeight_le νStar ωStar hB) hB
  have hconst : 2 * (Real.sqrt (2 * P * d + 1 : ℝ) * Bstar) * (2 * (P : ℝ) * R) / Real.sqrt N =
      2 * Real.sqrt (2 * P * d + 1 : ℝ) * psi1 Bstar P R / Real.sqrt N := by
    rw [psi1_def]; ring
  rw [isOspPacEvent_def]
  simpa only [hconst] using hpac

end

end Papers.arxiv_2407_16800

