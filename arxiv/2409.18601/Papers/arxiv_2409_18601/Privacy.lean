module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyang Xie, Yuan Zhang, Sheng Zhong, Qun
   Li, "Privacy-Preserving Quantum Annealing for Quadratic Unconstrained Binary Optimization
   (QUBO) Problems", arXiv:2409.18601, https://arxiv.org/abs/2409.18601. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Conditioning
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2409_18601.Defs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_18601.Protocol

/-!
# Privacy-Preserving QUBO Protocol: Combinatorial Counting and Theorem 4.1

Formalization of the combinatorial sign-alignment analysis and Bayesian privacy theorem
(`main.tex` §4.1, Theorem 4.1, L279–330) for `arXiv:2409.18601`.

## Main results

- `card_signAlignmentSet`: Exact cardinality $|\Sigma| = \alpha^{k-1} n!$ (`main.tex` L297–299).
- `card_recoveryKeySet`: Exact cardinality $|S_k \times \Sigma| = \alpha^{k-1} k! n!$
  (`main.tex` L299–304).
- `card_trialFiber_eq`: Constant-fiber bijection in the Bayesian positive-digit privacy model.
- `posterior_recoveryKey_eq_uniform`, `posterior_recoveryKey_apply`, `keyRecovery_prob_le`,
  `keyRecovery_prob_eq_of_supported`: Theorem 4.1 — exact posterior uniformity of the secret
  recovery key $(\sigma', (\sigma_{\sigma'(j)}^{-1})_j)$ on $S_k \times \Sigma(R_0)$ with exact
  recovery probability $\frac{1}{\alpha^{k-1} k! n!}$.
- `privacyProb_strictAnti_k`, `privacyProb_strictAnti_n`: Strict monotonicity of
  $\frac{1}{\alpha^{k-1} k! n!}$ in $k$ and $n$ (`main.tex` §4.1, L327).
-/

public section

namespace Papers.arxiv_2409_18601

open scoped BigOperators ENNReal NNReal

section CombinatorialCounting

/-- Every matrix has at least one automorphism (the identity permutation), so $\alpha \ge 1$. -/
theorem one_le_signAutCount {n : ℕ} {α : Type*} (S : Matrix (Fin n) (Fin n) α) :
    1 ≤ signAutCount S := by
  classical
  rw [signAutCount_eq_filter_card]
  exact Finset.card_pos.mpr ⟨1, by simp⟩

/-- The automorphism count $\alpha$ of any matrix is strictly positive. -/
theorem signAutCount_pos {n : ℕ} {α : Type*} (S : Matrix (Fin n) (Fin n) α) :
    0 < signAutCount S :=
  one_le_signAutCount S

/-- By Lagrange's theorem, the sign-matrix automorphism count $\alpha$ divides $n!$. -/
theorem signAutCount_dvd_factorial {n : ℕ} {α : Type*} (S : Matrix (Fin n) (Fin n) α) :
    signAutCount S ∣ n.factorial := by
  rw [signAutCount_eq_natCard]
  have hdvd : Nat.card (signAutomorphismGroup S) ∣ Nat.card (Equiv.Perm (Fin n)) :=
    Subgroup.card_subgroup_dvd_card (signAutomorphismGroup S)
  simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using hdvd

/-- Simultaneous row/column permutation preserves the automorphism count $\alpha$. -/
theorem signAutCount_permuteMatrix {n : ℕ} {α : Type*}
    (σ : Equiv.Perm (Fin n)) (S : Matrix (Fin n) (Fin n) α) :
    signAutCount (permuteMatrix σ S) = signAutCount S := by
  classical
  rw [signAutCount_eq_filter_card, signAutCount_eq_filter_card]
  refine Finset.card_bij (fun τ _ ↦ σ * τ * σ⁻¹) ?_ ?_ ?_
  · intro τ hτ
    have hEq : permuteMatrix τ (permuteMatrix σ S) = permuteMatrix σ S :=
      (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [permuteMatrix_permuteMatrix] at hEq
    calc
      permuteMatrix (σ * τ * σ⁻¹) S = permuteMatrix σ⁻¹ (permuteMatrix (σ * τ) S) :=
        (permuteMatrix_permuteMatrix (σ * τ) σ⁻¹ S).symm
      _ = permuteMatrix σ⁻¹ (permuteMatrix σ S) := by rw [hEq]
      _ = S := permuteMatrix_inv_self σ S
  · intro τ₁ _ τ₂ _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro γ hγ
    have hEq : permuteMatrix γ S = S := (Finset.mem_filter.mp hγ).2
    refine ⟨σ⁻¹ * γ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
    rw [permuteMatrix_permuteMatrix]
    have hmul : σ * (σ⁻¹ * γ * σ) = γ * σ := by group
    rw [hmul, ← permuteMatrix_permuteMatrix, hEq]

/-- Every coset of permutations mapping `S` to `permuteMatrix ρ S` has cardinality `signAutCount S`.
-/
theorem card_permuteMatrix_eq_coset {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Matrix (Fin n) (Fin n) α) (ρ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
      permuteMatrix τ S = permuteMatrix ρ S).card = signAutCount S := by
  rw [signAutCount_eq_filter_card]
  refine Finset.card_bij (fun τ _ ↦ τ * ρ⁻¹) ?_ ?_ ?_
  · intro τ hτ
    have hEq : permuteMatrix τ S = permuteMatrix ρ S := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← permuteMatrix_permuteMatrix, hEq, permuteMatrix_inv_self]
  · intro τ₁ _ τ₂ _ h
    exact mul_right_cancel h
  · intro γ hγ
    have hEq : permuteMatrix γ S = S := (Finset.mem_filter.mp hγ).2
    refine ⟨γ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
    rw [← permuteMatrix_permuteMatrix, hEq]

/-- Combinatorial core of Theorem 4.1 (`main.tex` §4.1, L297–299): for $k \ge 1$ permuted copies
$S_m^\sigma = S[\sigma_m(\cdot), \sigma_m(\cdot)]$ of a sign matrix $S$ with $\alpha$
automorphisms, the alignment set $\Sigma$ has exact cardinality $|\Sigma| = \alpha^{k-1} n!$. -/
theorem card_signAlignmentSet {n k : ℕ} {α : Type*} [DecidableEq α] (hk : 0 < k)
    (S : Matrix (Fin n) (Fin n) α) (σ : Fin k → Equiv.Perm (Fin n)) :
    (signAlignmentSet (fun m ↦ permuteMatrix (σ m) S)).card =
      signAutCount S ^ (k - 1) * n.factorial := by
  classical
  let m₀ : Fin k := ⟨0, hk⟩
  let Aut := {γ : Equiv.Perm (Fin n) // permuteMatrix γ S = S}
  let e :
      {τ : Fin k → Equiv.Perm (Fin n) // τ ∈ signAlignmentSet (fun m ↦ permuteMatrix (σ m) S)} ≃
        Equiv.Perm (Fin n) × ({m : Fin k // m ≠ m₀} → Aut) :=
    { toFun := fun ⟨τ, hτ⟩ ↦
        (τ m₀, fun m ↦ ⟨(σ m.1 * τ m.1) * (σ m₀ * τ m₀)⁻¹, by
          have halign := (mem_signAlignmentSet_iff _ _).mp hτ m.1 m₀
          rw [permuteMatrix_permuteMatrix, permuteMatrix_permuteMatrix] at halign
          rw [← permuteMatrix_permuteMatrix, halign, permuteMatrix_inv_self]⟩)
      invFun := fun ⟨τ₀, γ⟩ ↦
        ⟨fun m ↦ if h : m = m₀ then τ₀ else (σ m)⁻¹ * (γ ⟨m, h⟩).1 * (σ m₀ * τ₀), by
          rw [mem_signAlignmentSet_iff]
          have hval : ∀ m : Fin k,
              permuteMatrix
                (if h : m = m₀ then τ₀ else (σ m)⁻¹ * (γ ⟨m, h⟩).1 * (σ m₀ * τ₀))
                (permuteMatrix (σ m) S) = permuteMatrix (σ m₀ * τ₀) S := by
            intro m
            by_cases hm : m = m₀
            · subst hm
              simp [permuteMatrix_permuteMatrix]
            · simp only [hm, ↓reduceDIte, permuteMatrix_permuteMatrix]
              have hmul : σ m * ((σ m)⁻¹ * (γ ⟨m, hm⟩).1 * (σ m₀ * τ₀)) =
                  (γ ⟨m, hm⟩).1 * (σ m₀ * τ₀) := by group
              rw [hmul, ← permuteMatrix_permuteMatrix, (γ ⟨m, hm⟩).2]
          intro m₁ m₂
          rw [hval m₁, hval m₂]⟩
      left_inv := fun ⟨τ, _⟩ ↦ by
        ext m
        by_cases hm : m = m₀
        · subst hm; simp
        · simp only [hm, ↓reduceDIte]
          group
      right_inv := fun ⟨τ₀, γ⟩ ↦ by
        refine Prod.ext (by simp) ?_
        funext m
        ext
        simp only [m.2, ↓reduceDIte]
        group }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe] at hcard
  rw [hcard, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun]
  have hAut : Fintype.card Aut = signAutCount S := by
    rw [signAutCount_eq_filter_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hNe : Fintype.card {m : Fin k // m ≠ m₀} = k - 1 := by
    have hcompl := Fintype.card_subtype_compl (fun m : Fin k ↦ m = m₀)
    have heq1 : Fintype.card {m : Fin k // m = m₀} = 1 := by simp
    rw [hcompl, Fintype.card_fin, heq1]
  rw [hAut, hNe, mul_comm]

/-- Cardinality of the full candidate recovery-key space $S_k \times \Sigma$ (`main.tex` §4.1,
L299–304): $|S_k \times \Sigma| = \alpha^{k-1} k! n!$ for every $k \ge 1$. -/
theorem card_recoveryKeySet {n k : ℕ} {α : Type*} [DecidableEq α] (hk : 0 < k)
    (S : Matrix (Fin n) (Fin n) α) (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n)) :
    (recoveryKeySet (sendMatrices σ' σ (fun _ ↦ S))).card =
      signAutCount S ^ (k - 1) * k.factorial * n.factorial := by
  have hsend : sendMatrices σ' σ (fun _ ↦ S) = fun j ↦ permuteMatrix (σ (σ' j)) S := by
    funext j
    exact sendMatrices_apply σ' σ (fun _ ↦ S) j
  rw [hsend, recoveryKeySet_eq_product, Finset.card_product, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, card_signAlignmentSet hk S (fun j ↦ σ (σ' j))]
  ring

/-- The true inverse-permutation key $(\sigma', (\sigma_{\sigma'(j)}^{-1})_j)$ always belongs to
`recoveryKeySet`. -/
theorem trueKey_mem_recoveryKeySet {n k : ℕ} {α : Type*} [DecidableEq α]
    (S : Matrix (Fin n) (Fin n) α) (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n)) :
    (σ', fun j ↦ (σ (σ' j))⁻¹) ∈ recoveryKeySet (sendMatrices σ' σ (fun _ ↦ S)) := by
  rw [mem_recoveryKeySet_iff, mem_signAlignmentSet_iff]
  intro m₁ m₂
  simp [sendMatrices_apply]

end CombinatorialCounting

section BayesianPrivacyModel

/-- Complete random experiment trial for the Bayesian privacy model of `main.tex` §4.1
(Theorem 4.1):
- `signPerm`: uniform index permutation $\pi \in S_n$ generating the unknown private sign matrix
  $S = S_0[\pi(\cdot), \pi(\cdot)]$ uniformly on the $S_n$-orbit of $S_0$;
- `magnitudes`: i.i.d. uniform positive digit magnitudes in a finite nonempty type `D`;
- `orderPerm`: uniform sending-order permutation $\sigma' \in S_k$;
- `matrixPerms`: i.i.d. uniform matrix permutations $\sigma_1, \dots, \sigma_k \in S_n$. -/
@[ext]
structure PrivacyTrial (n k : ℕ) (D : Type*) where
  /-- Index relabeling generating the private sign matrix on the $S_n$-orbit of $S_0$. -/
  signPerm : Equiv.Perm (Fin n)
  /-- Entrywise i.i.d. uniform digit magnitudes drawn from `D`. -/
  magnitudes : Fin k → Matrix (Fin n) (Fin n) D
  /-- Random sending-order permutation $\sigma' \in S_k$. -/
  orderPerm : Equiv.Perm (Fin k)
  /-- Random row/column permutations $\sigma_1, \dots, \sigma_k \in S_n$. -/
  matrixPerms : Fin k → Equiv.Perm (Fin n)

/-- Equivalence between `PrivacyTrial n k D` and its underlying finite product type. -/
def privacyTrialEquiv (n k : ℕ) (D : Type*) :
    PrivacyTrial n k D ≃
      Equiv.Perm (Fin n) × (Fin k → Matrix (Fin n) (Fin n) D) ×
        Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) where
  toFun ω := (ω.signPerm, ω.magnitudes, ω.orderPerm, ω.matrixPerms)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit inverse formula for `privacyTrialEquiv`. -/
theorem privacyTrialEquiv_symm_apply (n k : ℕ) (D : Type*)
    (t : Equiv.Perm (Fin n) × (Fin k → Matrix (Fin n) (Fin n) D) ×
      Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))) :
    (privacyTrialEquiv n k D).symm t = ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ := by
  rfl

noncomputable instance instFintypePrivacyTrial (n k : ℕ) (D : Type*) [Fintype D] :
    Fintype (PrivacyTrial n k D) :=
  Fintype.ofEquiv _ (privacyTrialEquiv n k D).symm

instance instNonemptyPrivacyTrial (n k : ℕ) (D : Type*) [Nonempty D] :
    Nonempty (PrivacyTrial n k D) :=
  let ⟨d₀⟩ := ‹Nonempty D›
  ⟨⟨1, fun _ _ _ ↦ d₀, 1, fun _ ↦ 1⟩⟩

/-- Private sign matrix $S = S_0[\pi(\cdot), \pi(\cdot)]$ of a trial. -/
def trialSignMatrix {n k : ℕ} {D : Type*} (S₀ : Matrix (Fin n) (Fin n) SignType)
    (ω : PrivacyTrial n k D) : Matrix (Fin n) (Fin n) SignType :=
  permuteMatrix ω.signPerm S₀

/-- Formula for `trialSignMatrix`. -/
theorem trialSignMatrix_eq {n k : ℕ} {D : Type*} (S₀ : Matrix (Fin n) (Fin n) SignType)
    (ω : PrivacyTrial n k D) :
    trialSignMatrix S₀ ω = permuteMatrix ω.signPerm S₀ := by
  rfl

/-- Digit matrices $(M_1, \dots, M_k)$ generated in a trial by multiplying the sign matrix by
positive magnitudes `digitVal (ω.magnitudes m i j)`. -/
def trialDigitMatrices {n k : ℕ} {D : Type*} (S₀ : Matrix (Fin n) (Fin n) SignType)
    (digitVal : D → ℝ) (ω : PrivacyTrial n k D) : Fin k → Matrix (Fin n) (Fin n) ℝ :=
  fun m ↦ Matrix.of fun i j ↦ (trialSignMatrix S₀ ω i j : ℝ) * digitVal (ω.magnitudes m i j)

/-- Entrywise formula for `trialDigitMatrices`. -/
theorem trialDigitMatrices_apply {n k : ℕ} {D : Type*} (S₀ : Matrix (Fin n) (Fin n) SignType)
    (digitVal : D → ℝ) (ω : PrivacyTrial n k D) (m : Fin k) (i j : Fin n) :
    trialDigitMatrices S₀ digitVal ω m i j =
      (trialSignMatrix S₀ ω i j : ℝ) * digitVal (ω.magnitudes m i j) := by
  rfl

/-- Matrices $R = (M_{\sigma'(1)}^\sigma, \dots, M_{\sigma'(k)}^\sigma)$ observed by the server. -/
def trialSentMatrices {n k : ℕ} {D : Type*} (S₀ : Matrix (Fin n) (Fin n) SignType)
    (digitVal : D → ℝ) (ω : PrivacyTrial n k D) : Fin k → Matrix (Fin n) (Fin n) ℝ :=
  sendMatrices ω.orderPerm ω.matrixPerms (trialDigitMatrices S₀ digitVal ω)

/-- Formula for `trialSentMatrices`. -/
theorem trialSentMatrices_eq {n k : ℕ} {D : Type*} (S₀ : Matrix (Fin n) (Fin n) SignType)
    (digitVal : D → ℝ) (ω : PrivacyTrial n k D) :
    trialSentMatrices S₀ digitVal ω =
      sendMatrices ω.orderPerm ω.matrixPerms (trialDigitMatrices S₀ digitVal ω) := by
  rfl

/-- Secret recovery key $(\sigma', (\sigma_{\sigma'(j)}^{-1})_j)$ inverting `trialSentMatrices`. -/
def trialRecoveryKey {n k : ℕ} {D : Type*} (ω : PrivacyTrial n k D) :
    Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) :=
  (ω.orderPerm, fun j ↦ (ω.matrixPerms (ω.orderPerm j))⁻¹)

/-- Formula for `trialRecoveryKey`. -/
theorem trialRecoveryKey_eq {n k : ℕ} {D : Type*} (ω : PrivacyTrial n k D) :
    trialRecoveryKey ω = (ω.orderPerm, fun j ↦ (ω.matrixPerms (ω.orderPerm j))⁻¹) := by
  rfl

/-- Every digit matrix in a positive-digit trial has exact sign matrix `trialSignMatrix S₀ ω`. -/
theorem signMatrix_trialDigitMatrices {n k : ℕ} {D : Type*}
    (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ} (hpos : ∀ d, 0 < digitVal d)
    (ω : PrivacyTrial n k D) (m : Fin k) :
    signMatrix (trialDigitMatrices S₀ digitVal ω m) = trialSignMatrix S₀ ω := by
  ext i j
  rw [signMatrix_apply, trialDigitMatrices_apply]
  have hd : 0 < digitVal (ω.magnitudes m i j) := hpos _
  rcases SignType.trichotomy (trialSignMatrix S₀ ω i j) with h | h | h
  · rw [h, SignType.coe_neg_one, neg_one_mul]
    exact sign_neg (neg_lt_zero.mpr hd)
  · rw [h, SignType.coe_zero, zero_mul, sign_zero]
  · rw [h, SignType.coe_one, one_mul]
    exact sign_pos hd

/-- The sign matrices of the server's observed tuple are `sendMatrices` applied to the constant
tuple `fun _ ↦ trialSignMatrix S₀ ω`. -/
theorem signMatrix_trialSentMatrices {n k : ℕ} {D : Type*}
    (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ} (hpos : ∀ d, 0 < digitVal d)
    (ω : PrivacyTrial n k D) :
    (fun j ↦ signMatrix (trialSentMatrices S₀ digitVal ω j)) =
      sendMatrices ω.orderPerm ω.matrixPerms (fun _ ↦ trialSignMatrix S₀ ω) := by
  funext j
  rw [trialSentMatrices_eq, sendMatrices_apply, sendMatrices_apply, signMatrix_permuteMatrix,
    signMatrix_trialDigitMatrices S₀ hpos ω]

/-- Applying the true recovery key to the sent matrices recovers the exact digit matrices. -/
theorem applyRecoveryKey_trialSentMatrices {n k : ℕ} {D : Type*}
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ) (ω : PrivacyTrial n k D) :
    applyRecoveryKey (trialSentMatrices S₀ digitVal ω) (trialRecoveryKey ω) =
      trialDigitMatrices S₀ digitVal ω :=
  recover_digitMatrix_from_sent ω.orderPerm ω.matrixPerms (trialDigitMatrices S₀ digitVal ω)

/-- Uniform prior distribution over all trials in `PrivacyTrial n k D`. -/
noncomputable def privacyTrialPMF (n k : ℕ) (D : Type*) [Fintype D] [Nonempty D] :
    PMF (PrivacyTrial n k D) :=
  Cslib.Probability.PMF.uniformOfFintype (PrivacyTrial n k D)

/-- Formula for `privacyTrialPMF` as the uniform PMF on `PrivacyTrial n k D`. -/
theorem privacyTrialPMF_eq (n k : ℕ) (D : Type*) [Fintype D] [Nonempty D] :
    privacyTrialPMF n k D = Cslib.Probability.PMF.uniformOfFintype (PrivacyTrial n k D) := by
  rfl

/-- Joint distribution of `(server observation R, secret recovery key)` in the Bayesian model. -/
noncomputable def observedKeyJointPMF {n : ℕ} (k : ℕ) {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ) :
    PMF ((Fin k → Matrix (Fin n) (Fin n) ℝ) ×
      (Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)))) :=
  (privacyTrialPMF n k D).map fun ω ↦ (trialSentMatrices S₀ digitVal ω, trialRecoveryKey ω)

/-- Pushforward formula for `observedKeyJointPMF`. -/
theorem observedKeyJointPMF_eq {n : ℕ} (k : ℕ) {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ) :
    observedKeyJointPMF k S₀ digitVal =
      (privacyTrialPMF n k D).map fun ω ↦
        (trialSentMatrices S₀ digitVal ω, trialRecoveryKey ω) := by
  rfl

/-- Posterior distribution of the secret recovery key given the server's observed matrices `R`. -/
noncomputable def posteriorRecoveryKeyPMF {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ)
    (R : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    PMF (Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))) :=
  Cslib.Probability.PMF.conditionalSnd (observedKeyJointPMF k S₀ digitVal) R

/-- Conditioning formula for `posteriorRecoveryKeyPMF`. -/
theorem posteriorRecoveryKeyPMF_eq {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ)
    (R : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    posteriorRecoveryKeyPMF S₀ digitVal R =
      Cslib.Probability.PMF.conditionalSnd (observedKeyJointPMF k S₀ digitVal) R := by
  rfl

/-- Joint distribution of `(server observation R, true digit matrices M)` in the Bayesian model. -/
noncomputable def observedDigitMatricesJointPMF {n : ℕ} (k : ℕ) {D : Type*}
    [Fintype D] [Nonempty D] (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ) :
    PMF ((Fin k → Matrix (Fin n) (Fin n) ℝ) × (Fin k → Matrix (Fin n) (Fin n) ℝ)) :=
  (privacyTrialPMF n k D).map fun ω ↦
    (trialSentMatrices S₀ digitVal ω, trialDigitMatrices S₀ digitVal ω)

/-- Pushforward formula for `observedDigitMatricesJointPMF`. -/
theorem observedDigitMatricesJointPMF_eq {n : ℕ} (k : ℕ) {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ) :
    observedDigitMatricesJointPMF k S₀ digitVal =
      (privacyTrialPMF n k D).map fun ω ↦
        (trialSentMatrices S₀ digitVal ω, trialDigitMatrices S₀ digitVal ω) := by
  rfl

/-- Posterior distribution of the true digit matrices `(M_1, ..., M_k)` given observed `R`. -/
noncomputable def posteriorDigitMatricesPMF {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ)
    (R : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    PMF (Fin k → Matrix (Fin n) (Fin n) ℝ) :=
  Cslib.Probability.PMF.conditionalSnd (observedDigitMatricesJointPMF k S₀ digitVal) R

/-- Conditioning formula for `posteriorDigitMatricesPMF`. -/
theorem posteriorDigitMatricesPMF_eq {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ)
    (R : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    posteriorDigitMatricesPMF S₀ digitVal R =
      Cslib.Probability.PMF.conditionalSnd (observedDigitMatricesJointPMF k S₀ digitVal) R := by
  rfl

/-- Posterior distribution of the $k$-digit truncated normalized matrix
$Q^*_k = \sum_{m=1}^k r^{-m} M_m$ given observed `R`. -/
noncomputable def posteriorTruncatedQPMF {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (r : ℕ) (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ)
    (R : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    PMF (Matrix (Fin n) (Fin n) ℝ) :=
  (posteriorDigitMatricesPMF S₀ digitVal R).map (reconstructTruncated r)

/-- Pushforward formula for `posteriorTruncatedQPMF`. -/
theorem posteriorTruncatedQPMF_eq {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (r : ℕ) (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ)
    (R : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    posteriorTruncatedQPMF r S₀ digitVal R =
      (posteriorDigitMatricesPMF S₀ digitVal R).map (reconstructTruncated r) := by
  rfl

/-- Finset of zero-entry positions of a sign pattern `S₀`. -/
def zeroEntries {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) SignType) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ S₀ p.1 p.2 = 0

/-- Constant-fiber cardinality theorem: for every observable server tuple `R₀` and every key
`key ∈ recoveryKeySet (signMatrix ∘ R₀)`, the number of trials generating `(R₀, key)` is
$\alpha \cdot |D|^{k \cdot |\mathrm{zeroEntries}(S_0)|}$, completely independent of `key`. -/
theorem card_trialFiber_eq {n k : ℕ} {D : Type*} [Fintype D] (hk : 0 < k)
    (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ}
    (hpos : ∀ d, 0 < digitVal d) (hinj : Function.Injective digitVal)
    {R₀ : Fin k → Matrix (Fin n) (Fin n) ℝ}
    (hobs : ∃ ω₀ : PrivacyTrial n k D, trialSentMatrices S₀ digitVal ω₀ = R₀)
    (key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)))
    (hkey : key ∈ recoveryKeySet (fun j ↦ signMatrix (R₀ j))) :
    Nat.card {ω : PrivacyTrial n k D //
        trialSentMatrices S₀ digitVal ω = R₀ ∧ trialRecoveryKey ω = key} =
      signAutCount S₀ * (Fintype.card D) ^ (k * (zeroEntries S₀).card) := by
  classical
  rcases hobs with ⟨ω₀, hR₀⟩
  let m₀ : Fin k := ⟨0, hk⟩
  let τ' := key.1
  let τ := key.2
  let Mhat : Fin k → Matrix (Fin n) (Fin n) ℝ := applyRecoveryKey R₀ key
  let Shat : Matrix (Fin n) (Fin n) SignType := signMatrix (Mhat m₀)
  have hShat_all : ∀ m : Fin k, signMatrix (Mhat m) = Shat := by
    intro m
    have halign := (mem_signAlignmentSet_iff _ _).mp ((mem_recoveryKeySet_iff _ _).mp hkey)
      (τ'.symm m) (τ'.symm m₀)
    simpa [Mhat, Shat, applyRecoveryKey_apply, signMatrix_permuteMatrix] using halign
  let ρ₀ : Equiv.Perm (Fin n) :=
    ω₀.signPerm * ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m₀)) * τ (τ'.symm m₀)
  have hShat_eq : Shat = permuteMatrix ρ₀ S₀ := by
    have hsign_m₀ : signMatrix (R₀ (τ'.symm m₀)) =
        permuteMatrix (ω₀.signPerm * ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m₀))) S₀ := by
      rw [← hR₀]
      have hs := congrFun (signMatrix_trialSentMatrices S₀ hpos ω₀) (τ'.symm m₀)
      simpa [sendMatrices_apply, trialSignMatrix_eq, permuteMatrix_permuteMatrix] using hs
    have hMhat_m₀ : Mhat m₀ = permuteMatrix (τ (τ'.symm m₀)) (R₀ (τ'.symm m₀)) :=
      applyRecoveryKey_apply R₀ key m₀
    calc
      Shat = signMatrix (Mhat m₀) := rfl
      _ = signMatrix (permuteMatrix (τ (τ'.symm m₀)) (R₀ (τ'.symm m₀))) := by rw [hMhat_m₀]
      _ = permuteMatrix (τ (τ'.symm m₀)) (signMatrix (R₀ (τ'.symm m₀))) :=
        signMatrix_permuteMatrix _ _
      _ = permuteMatrix ρ₀ S₀ := by rw [hsign_m₀, permuteMatrix_permuteMatrix]
  let dhat : Fin k → Fin n → Fin n → D := fun m i j ↦
    ω₀.magnitudes (ω₀.orderPerm (τ'.symm m))
      (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) i))
      (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) j))
  have hMhat_eq : ∀ m i j, Mhat m i j = (Shat i j : ℝ) * digitVal (dhat m i j) := by
    intro m i j
    have hmEq : Mhat m i j =
        (trialSignMatrix S₀ ω₀
          (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) i))
          (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) j)) : ℝ) *
        digitVal (dhat m i j) := by
      simp only [Mhat, applyRecoveryKey_apply, permuteMatrix_apply, ← hR₀, trialSentMatrices_eq,
        sendMatrices_apply, trialDigitMatrices_apply, dhat, τ', τ]
    have hsgnEq :
        trialSignMatrix S₀ ω₀
          (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) i))
          (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) j)) = Shat i j := by
      have h1 := congrFun (congrFun (hShat_all m) i) j
      rw [signMatrix_apply, hmEq] at h1
      have hd : 0 < digitVal (dhat m i j) := hpos _
      set s := trialSignMatrix S₀ ω₀
        (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) i))
        (ω₀.matrixPerms (ω₀.orderPerm (τ'.symm m)) (τ (τ'.symm m) j))
      have hsign_s : SignType.sign ((s : ℝ) * digitVal (dhat m i j)) = s := by
        rcases SignType.trichotomy s with h | h | h
        · rw [h, SignType.coe_neg_one, neg_one_mul]; exact sign_neg (neg_lt_zero.mpr hd)
        · rw [h, SignType.coe_zero, zero_mul, sign_zero]
        · rw [h, SignType.coe_one, one_mul]; exact sign_pos hd
      exact hsign_s.symm.trans h1
    rw [hmEq, hsgnEq]
  let Aut := {γ : Equiv.Perm (Fin n) // permuteMatrix γ S₀ = S₀}
  let Z := {p : Fin n × Fin n // S₀ p.1 p.2 = 0}
  let e :
      {ω : PrivacyTrial n k D //
          trialSentMatrices S₀ digitVal ω = R₀ ∧ trialRecoveryKey ω = key} ≃
        Aut × (Fin k → Z → D) :=
    { toFun := fun ⟨ω, hR, hkEq⟩ ↦
        (⟨ω.signPerm * ρ₀⁻¹, by
          have hM : trialDigitMatrices S₀ digitVal ω = Mhat := by
            rw [← applyRecoveryKey_trialSentMatrices S₀ digitVal ω, hR, hkEq]
          have hS : permuteMatrix ω.signPerm S₀ = permuteMatrix ρ₀ S₀ := by
            calc
              permuteMatrix ω.signPerm S₀ = trialSignMatrix S₀ ω := rfl
              _ = signMatrix (trialDigitMatrices S₀ digitVal ω m₀) :=
                (signMatrix_trialDigitMatrices S₀ hpos ω m₀).symm
              _ = signMatrix (Mhat m₀) := by rw [hM]
              _ = Shat := rfl
              _ = permuteMatrix ρ₀ S₀ := hShat_eq
          rw [← permuteMatrix_permuteMatrix, hS, permuteMatrix_inv_self]⟩,
         fun m p ↦ ω.magnitudes m (ω.signPerm.symm p.1.1) (ω.signPerm.symm p.1.2))
      invFun := fun ⟨γ, freeVal⟩ ↦
        let ω : PrivacyTrial n k D :=
          { signPerm := γ.1 * ρ₀
            magnitudes := fun m i j ↦
              if h : S₀ ((γ.1 * ρ₀) i) ((γ.1 * ρ₀) j) = 0 then
                freeVal m ⟨((γ.1 * ρ₀) i, (γ.1 * ρ₀) j), h⟩
              else dhat m i j
            orderPerm := τ'
            matrixPerms := fun m ↦ (τ (τ'.symm m))⁻¹ }
        ⟨ω, by
          have hSω : trialSignMatrix S₀ ω = Shat := by
            rw [trialSignMatrix_eq]
            change permuteMatrix (γ.1 * ρ₀) S₀ = Shat
            rw [← permuteMatrix_permuteMatrix, γ.2, hShat_eq]
          have hMω : trialDigitMatrices S₀ digitVal ω = Mhat := by
            funext m
            ext i j
            rw [trialDigitMatrices_apply, hSω, hMhat_eq m i j]
            by_cases h0 : S₀ ((γ.1 * ρ₀) i) ((γ.1 * ρ₀) j) = 0
            · have hShat0 : Shat i j = 0 := by
                have := congrFun (congrFun hSω i) j
                rw [trialSignMatrix_eq, permuteMatrix_apply] at this
                exact this.symm.trans h0
              simp [hShat0]
            · change (Shat i j : ℝ) *
                  digitVal (if h : S₀ ((γ.1 * ρ₀) i) ((γ.1 * ρ₀) j) = 0 then
                    freeVal m ⟨((γ.1 * ρ₀) i, (γ.1 * ρ₀) j), h⟩
                  else dhat m i j) = (Shat i j : ℝ) * digitVal (dhat m i j)
              rw [dite_eq_right h0]
          refine ⟨?_, ?_⟩
          · funext j
            rw [trialSentMatrices_eq, sendMatrices_apply, hMω]
            change permuteMatrix (τ (τ'.symm (τ' j)))⁻¹ (Mhat (τ' j)) = R₀ j
            rw [Equiv.symm_apply_apply]
            have hMhat_j : Mhat (τ' j) = permuteMatrix (τ j) (R₀ j) := by
              simpa [Mhat, τ', τ] using applyRecoveryKey_apply R₀ key (τ' j)
            rw [hMhat_j, permuteMatrix_inv_self]
          · rw [trialRecoveryKey_eq]
            change (τ', fun j ↦ ((τ (τ'.symm (τ' j)))⁻¹)⁻¹) = key
            simp [τ', τ]⟩
      left_inv := fun ⟨ω, hR, hkEq⟩ ↦ by
        have hM : trialDigitMatrices S₀ digitVal ω = Mhat := by
          rw [← applyRecoveryKey_trialSentMatrices S₀ digitVal ω, hR, hkEq]
        have hSω : trialSignMatrix S₀ ω = Shat := by
          calc
            trialSignMatrix S₀ ω = signMatrix (trialDigitMatrices S₀ digitVal ω m₀) :=
              (signMatrix_trialDigitMatrices S₀ hpos ω m₀).symm
            _ = signMatrix (Mhat m₀) := by rw [hM]
            _ = Shat := rfl
        have hperm1 : ω.orderPerm = τ' := congrArg Prod.fst hkEq
        have hperm2 : ∀ j : Fin k, (ω.matrixPerms (ω.orderPerm j))⁻¹ = τ j :=
          congrFun (congrArg Prod.snd hkEq)
        refine Subtype.ext (PrivacyTrial.ext ?_ ?_ ?_ ?_)
        · dsimp only
          group
        · funext m i j
          dsimp only
          have hgp : (ω.signPerm * ρ₀⁻¹) * ρ₀ = ω.signPerm := by group
          simp only [hgp]
          by_cases h0 : S₀ (ω.signPerm i) (ω.signPerm j) = 0
          · simp [h0]
          · simp only [h0, ↓reduceDIte]
            have hShat_ne : Shat i j ≠ 0 := by
              have := congrFun (congrFun hSω i) j
              rw [trialSignMatrix_eq, permuteMatrix_apply] at this
              exact fun hs0 ↦ h0 (this.trans hs0)
            have hShatR_ne : (Shat i j : ℝ) ≠ 0 := by
              rcases SignType.trichotomy (Shat i j) with h | h | h
              · rw [h]; norm_num
              · exact absurd h hShat_ne
              · rw [h]; norm_num
            have hent := congrFun (congrFun (congrFun hM m) i) j
            rw [trialDigitMatrices_apply, hSω, hMhat_eq m i j] at hent
            exact hinj (mul_left_cancel₀ hShatR_ne hent).symm
        · exact hperm1.symm
        · funext m
          dsimp only
          have h := hperm2 (ω.orderPerm.symm m)
          rw [Equiv.apply_symm_apply] at h
          rw [← hperm1, ← h, inv_inv]
      right_inv := fun ⟨γ, freeVal⟩ ↦ by
        refine Prod.ext (by ext; simp) ?_
        funext m p
        dsimp only
        have hgp : (γ.1 * ρ₀) ((γ.1 * ρ₀).symm p.1.1) = p.1.1 := Equiv.apply_symm_apply _ _
        have hgp2 : (γ.1 * ρ₀) ((γ.1 * ρ₀).symm p.1.2) = p.1.2 := Equiv.apply_symm_apply _ _
        simp [hgp, hgp2, p.2] }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun]
  have hAut : Fintype.card Aut = signAutCount S₀ := by
    rw [signAutCount_eq_filter_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hZ : Fintype.card Z = (zeroEntries S₀).card := by
    unfold zeroEntries
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hAut, hZ, Fintype.card_fin, ← pow_mul, mul_comm (zeroEntries S₀).card k]

/-- Outside `recoveryKeySet`, no trial generates `(R₀, key)`. -/
theorem trialFiber_empty_of_notMem {n k : ℕ} {D : Type*}
    (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ} (hpos : ∀ d, 0 < digitVal d)
    (R₀ : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)))
    (hnot : key ∉ recoveryKeySet (fun j ↦ signMatrix (R₀ j))) :
    ∀ ω : PrivacyTrial n k D,
      ¬ (trialSentMatrices S₀ digitVal ω = R₀ ∧ trialRecoveryKey ω = key) := by
  intro ω ⟨hR, hkEq⟩
  apply hnot
  rw [← hkEq, ← hR, signMatrix_trialSentMatrices S₀ hpos ω]
  exact trueKey_mem_recoveryKeySet (trialSignMatrix S₀ ω) ω.orderPerm ω.matrixPerms

/-- **Theorem 4.1 (Exact Posterior Uniformity of Secret Recovery Keys)** (`main.tex` §4.1,
L285–305): Given any server observation $R_0$ in the support of the protocol under the Bayesian
positive-digit model, the posterior distribution of the secret recovery key
$(\sigma', (\sigma_{\sigma'(j)}^{-1})_j)$ is exact uniform on $S_k \times \Sigma(R_0)$. -/
theorem posterior_recoveryKey_eq_uniform {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (hk : 0 < k) (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ}
    (hpos : ∀ d, 0 < digitVal d) (hinj : Function.Injective digitVal)
    {R₀ : Fin k → Matrix (Fin n) (Fin n) ℝ}
    (hobs : ∃ ω₀ : PrivacyTrial n k D, trialSentMatrices S₀ digitVal ω₀ = R₀) :
    ∃ hne : (recoveryKeySet (fun j ↦ signMatrix (R₀ j))).Nonempty,
      posteriorRecoveryKeyPMF S₀ digitVal R₀ =
        Cslib.Probability.PMF.uniformOfFinset
          (recoveryKeySet (fun j ↦ signMatrix (R₀ j))) hne := by
  classical
  rcases hobs with ⟨ω₀, hR₀⟩
  let SRecv : Fin k → Matrix (Fin n) (Fin n) SignType := fun j ↦ signMatrix (R₀ j)
  have hne : (recoveryKeySet SRecv).Nonempty := by
    refine ⟨trialRecoveryKey ω₀, ?_⟩
    change trialRecoveryKey ω₀ ∈ recoveryKeySet (fun j ↦ signMatrix (R₀ j))
    rw [← hR₀, signMatrix_trialSentMatrices S₀ hpos ω₀]
    exact trueKey_mem_recoveryKeySet (trialSignMatrix S₀ ω₀) ω₀.orderPerm ω₀.matrixPerms
  refine ⟨hne, ?_⟩
  let f : PrivacyTrial n k D → Fin k → Matrix (Fin n) (Fin n) ℝ := trialSentMatrices S₀ digitVal
  have hsupp : R₀ ∈ ((observedKeyJointPMF k S₀ digitVal).map Prod.fst).support := by
    rw [observedKeyJointPMF_eq, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨ω₀, Cslib.Probability.PMF.mem_support_uniformOfFintype ω₀, hR₀⟩
  let C : ℕ := signAutCount S₀ * (Fintype.card D) ^ (k * (zeroEntries S₀).card)
  have hCpos : 0 < C := Nat.mul_pos (signAutCount_pos S₀) (pow_pos Fintype.card_pos _)
  have hjoint_apply : ∀ key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)),
      observedKeyJointPMF k S₀ digitVal (R₀, key) =
        (if key ∈ recoveryKeySet SRecv then (C : ℝ≥0∞) else 0) /
          (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) := by
    intro key
    rw [observedKeyJointPMF_eq, privacyTrialPMF, Cslib.Probability.PMF.uniformOfFintype_map_apply]
    congr 1
    by_cases hkMem : key ∈ recoveryKeySet SRecv
    · rw [ite_eq_left hkMem]
      have hcard := card_trialFiber_eq hk S₀ hpos hinj ⟨ω₀, hR₀⟩ key hkMem
      have heqSub :
          Nat.card {a : PrivacyTrial n k D // (f a, trialRecoveryKey a) = (R₀, key)} =
            Nat.card {ω : PrivacyTrial n k D //
              trialSentMatrices S₀ digitVal ω = R₀ ∧ trialRecoveryKey ω = key} := by
        refine Nat.card_congr
          { toFun := fun x ↦ ⟨x.1, Prod.mk.inj x.2⟩
            invFun := fun x ↦ ⟨x.1, Prod.ext x.2.1 x.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heqSub, hcard]
    · rw [ite_eq_right hkMem]
      have hempty :
          IsEmpty {a : PrivacyTrial n k D // (f a, trialRecoveryKey a) = (R₀, key)} :=
        ⟨fun ⟨ω, hω⟩ ↦ trialFiber_empty_of_notMem S₀ hpos R₀ key hkMem ω (Prod.mk.inj hω)⟩
      have hcard0 :
          Nat.card {a : PrivacyTrial n k D // (f a, trialRecoveryKey a) = (R₀, key)} = 0 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_eq_zero
      rw [hcard0, Nat.cast_zero]
  have hmarg : ((observedKeyJointPMF k S₀ digitVal).map Prod.fst) R₀ =
      ((recoveryKeySet SRecv).card : ℝ≥0∞) * (C : ℝ≥0∞) /
        (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) := by
    rw [Cslib.Probability.PMF.map_fst_apply, tsum_fintype]
    calc
      ∑ key, observedKeyJointPMF k S₀ digitVal (R₀, key)
          = ∑ key, (if key ∈ recoveryKeySet SRecv then (C : ℝ≥0∞) else 0) /
              (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun key _ ↦ hjoint_apply key
      _ = (∑ key, if key ∈ recoveryKeySet SRecv then (C : ℝ≥0∞) else 0) /
            (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = ((recoveryKeySet SRecv).card : ℝ≥0∞) * (C : ℝ≥0∞) /
            (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hN0 : (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hNtop : (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hC0 : (C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hCpos)
  have hCtop : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  ext key
  rw [posteriorRecoveryKeyPMF_eq, Cslib.Probability.PMF.conditionalSnd_apply _ _ hsupp,
    Cslib.Probability.PMF.uniformOfFinset_apply, hjoint_apply, hmarg]
  by_cases hkMem : key ∈ recoveryKeySet SRecv
  · rw [ite_eq_left hkMem, ite_eq_left hkMem]
    have hcard0 : ((recoveryKeySet SRecv).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt hne.card_pos)
    have hcardtop : ((recoveryKeySet SRecv).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hNtop))
        (Or.inl (ENNReal.inv_ne_top.mpr hN0)),
      inv_inv, ENNReal.mul_inv (Or.inl hcard0) (Or.inl hcardtop)]
    calc
      ((Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) *
          (((recoveryKeySet SRecv).card : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞)⁻¹)) *
          ((Fintype.card (PrivacyTrial n k D) : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞))
        = ((Fintype.card (PrivacyTrial n k D) : ℝ≥0∞) *
            (Fintype.card (PrivacyTrial n k D) : ℝ≥0∞)⁻¹) *
          ((C : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞)) * ((recoveryKeySet SRecv).card : ℝ≥0∞)⁻¹ := by ring
      _ = ((recoveryKeySet SRecv).card : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hN0 hNtop, ENNReal.inv_mul_cancel hC0 hCtop,
            one_mul, one_mul]
  · rw [ite_eq_right hkMem, ite_eq_right hkMem]
    simp

/-- **Theorem 4.1 (Exact Key-Recovery Probability Formula)** (`main.tex` §4.1, L285–305):
For every observable $R_0$ and every candidate recovery key in $S_k \times \Sigma(R_0)$, the
exact posterior probability equals $\frac{1}{\alpha^{k-1} k! n!}$. -/
theorem posterior_recoveryKey_apply {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (hk : 0 < k) (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ}
    (hpos : ∀ d, 0 < digitVal d) (hinj : Function.Injective digitVal)
    {R₀ : Fin k → Matrix (Fin n) (Fin n) ℝ}
    (hobs : ∃ ω₀ : PrivacyTrial n k D, trialSentMatrices S₀ digitVal ω₀ = R₀)
    {key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))}
    (hkey : key ∈ recoveryKeySet (fun j ↦ signMatrix (R₀ j))) :
    (posteriorRecoveryKeyPMF S₀ digitVal R₀ key).toReal =
      1 / ((signAutCount S₀ : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n.factorial : ℝ)) := by
  rcases hobs with ⟨ω₀, hR₀⟩
  rcases posterior_recoveryKey_eq_uniform hk S₀ hpos hinj ⟨ω₀, hR₀⟩ with ⟨hne, hpost⟩
  rw [hpost, Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left hkey,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  congr 1
  have hcard : (recoveryKeySet (fun j ↦ signMatrix (R₀ j))).card =
      signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial := by
    rw [← hR₀, signMatrix_trialSentMatrices S₀ hpos ω₀,
      card_recoveryKeySet hk (trialSignMatrix S₀ ω₀) ω₀.orderPerm ω₀.matrixPerms,
      trialSignMatrix_eq, signAutCount_permuteMatrix]
  rw [hcard]
  push_cast
  rfl

private theorem pmf_map_decide_eq_true {α : Type*} [DecidableEq α]
    (μ : PMF α) (x : α) :
    (μ.map fun a ↦ decide (a = x)) true = μ x := by
  rw [PMF.map_apply]
  have hterm : ∀ a : α,
      (@ite ℝ≥0∞ (true = decide (a = x)) (Classical.propDecidable _) (μ a) 0) =
        if a = x then μ a else 0 := by
    intro a
    by_cases ha : a = x <;> simp [ha]
  exact (tsum_congr hterm).trans (tsum_ite_eq x (fun a ↦ μ a))

/-- Upper bound for any randomized server adversary guessing the secret recovery key
$(\sigma', (\sigma_{\sigma'(j)}^{-1})_j)$: its overall success probability is at most
$\frac{1}{\alpha^{k-1} k! n!}$ (`main.tex` §4.1, Theorem 4.1). -/
theorem keyRecovery_prob_le {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (hk : 0 < k) (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ}
    (hpos : ∀ d, 0 < digitVal d) (hinj : Function.Injective digitVal)
    (adv : (Fin k → Matrix (Fin n) (Fin n) ℝ) →
      PMF (Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)))) :
    ((observedKeyJointPMF k S₀ digitVal).bind fun pair ↦
        (adv pair.1).map fun guess ↦ decide (guess = pair.2)) true ≤
      ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hpoint : ∀ (R₀ : Fin k → Matrix (Fin n) (Fin n) ℝ)
      (key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))),
      R₀ ∈ ((observedKeyJointPMF k S₀ digitVal).map Prod.fst).support →
      posteriorRecoveryKeyPMF S₀ digitVal R₀ key ≤
        ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
    intro R₀ key hRsupp
    rw [observedKeyJointPMF_eq, PMF.map_comp, PMF.mem_support_map_iff] at hRsupp
    rcases hRsupp with ⟨ω₀, -, hR₀⟩
    dsimp only [Function.comp_apply] at hR₀
    rcases posterior_recoveryKey_eq_uniform hk S₀ hpos hinj ⟨ω₀, hR₀⟩ with ⟨hne, hpost⟩
    rw [hpost, Cslib.Probability.PMF.uniformOfFinset_apply]
    have hcard : (recoveryKeySet (fun j ↦ signMatrix (R₀ j))).card =
        signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial := by
      rw [← hR₀, signMatrix_trialSentMatrices S₀ hpos ω₀,
        card_recoveryKeySet hk (trialSignMatrix S₀ ω₀) ω₀.orderPerm ω₀.matrixPerms,
        trialSignMatrix_eq, signAutCount_permuteMatrix]
    split_ifs
    · rw [hcard]
    · exact bot_le
  rw [← Cslib.Probability.PMF.bind_conditionalSnd (observedKeyJointPMF k S₀ digitVal),
    PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun R₀ hR₀ ↦ ?_
  rw [PMF.bind_map, PMF.bind_apply]
  calc
    ∑' key, Cslib.Probability.PMF.conditionalSnd (observedKeyJointPMF k S₀ digitVal) R₀ key *
        ((adv R₀).map fun guess ↦ decide (guess = key)) true
      ≤ ∑' key, ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ *
          ((adv R₀).map fun guess ↦ decide (guess = key)) true := by
        exact tsum_le_tsum fun key ↦ mul_le_mul_of_nonneg_right (hpoint R₀ key hR₀) bot_le
    _ = ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ *
          ∑' key, ((adv R₀).map fun guess ↦ decide (guess = key)) true := ENNReal.tsum_mul_left
    _ = ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
        have hsum1 : ∑' key, ((adv R₀).map fun guess ↦ decide (guess = key)) true = 1 := by
          simp only [pmf_map_decide_eq_true]
          exact (adv R₀).tsum_coe
        rw [hsum1, mul_one]

/-- Exact equality for any randomized adversary whose guesses always lie in the sign-consistent
candidate set $S_k \times \Sigma(R)$ (`main.tex` §4.1, Theorem 4.1). -/
theorem keyRecovery_prob_eq_of_supported {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (hk : 0 < k) (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ}
    (hpos : ∀ d, 0 < digitVal d) (hinj : Function.Injective digitVal)
    (adv : (Fin k → Matrix (Fin n) (Fin n) ℝ) →
      PMF (Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n))))
    (hsupp : ∀ R₀, R₀ ∈ ((observedKeyJointPMF k S₀ digitVal).map Prod.fst).support →
      ∀ key ∈ (adv R₀).support, key ∈ recoveryKeySet (fun j ↦ signMatrix (R₀ j))) :
    (((observedKeyJointPMF k S₀ digitVal).bind fun pair ↦
        (adv pair.1).map fun guess ↦ decide (guess = pair.2)) true).toReal =
      1 / ((signAutCount S₀ : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n.factorial : ℝ)) := by
  classical
  have hval :
      ((observedKeyJointPMF k S₀ digitVal).bind fun pair ↦
          (adv pair.1).map fun guess ↦ decide (guess = pair.2)) true =
        ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Cslib.Probability.PMF.bind_conditionalSnd (observedKeyJointPMF k S₀ digitVal),
      PMF.bind_bind]
    have hinner : ∀ R₀ ∈ ((observedKeyJointPMF k S₀ digitVal).map Prod.fst).support,
        (((Cslib.Probability.PMF.conditionalSnd (observedKeyJointPMF k S₀ digitVal) R₀).map
          (R₀, ·)).bind fun pair ↦ (adv pair.1).map fun guess ↦ decide (guess = pair.2)) true =
          ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
      intro R₀ hR₀
      have hR₀' := hR₀
      rw [observedKeyJointPMF_eq, PMF.map_comp, PMF.mem_support_map_iff] at hR₀'
      rcases hR₀' with ⟨ω₀, -, hR₀eq⟩
      dsimp only [Function.comp_apply] at hR₀eq
      rcases posterior_recoveryKey_eq_uniform hk S₀ hpos hinj ⟨ω₀, hR₀eq⟩ with ⟨hne, hpost⟩
      have hcard : (recoveryKeySet (fun j ↦ signMatrix (R₀ j))).card =
          signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial := by
        rw [← hR₀eq, signMatrix_trialSentMatrices S₀ hpos ω₀,
          card_recoveryKeySet hk (trialSignMatrix S₀ ω₀) ω₀.orderPerm ω₀.matrixPerms,
          trialSignMatrix_eq, signAutCount_permuteMatrix]
      rw [PMF.bind_map, PMF.bind_apply]
      have hterm : ∀ key,
          Cslib.Probability.PMF.conditionalSnd (observedKeyJointPMF k S₀ digitVal) R₀ key *
              ((adv R₀).map fun guess ↦ decide (guess = key)) true =
            ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ *
              adv R₀ key := by
        intro key
        rw [pmf_map_decide_eq_true]
        by_cases ha0 : adv R₀ key = 0
        · simp [ha0]
        · have hkMem := hsupp R₀ hR₀ key (by rwa [PMF.mem_support_iff])
          change posteriorRecoveryKeyPMF S₀ digitVal R₀ key * adv R₀ key = _
          rw [hpost, Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left hkMem, hcard]
      dsimp only [Function.comp_apply]
      exact (tsum_congr hterm).trans (by rw [ENNReal.tsum_mul_left, (adv R₀).tsum_coe, mul_one])
    rw [PMF.bind_apply]
    have hcongr : ∀ R₀,
        ((observedKeyJointPMF k S₀ digitVal).map Prod.fst) R₀ *
          (((Cslib.Probability.PMF.conditionalSnd (observedKeyJointPMF k S₀ digitVal) R₀).map
            (R₀, ·)).bind fun pair ↦ (adv pair.1).map fun guess ↦ decide (guess = pair.2)) true =
        ((observedKeyJointPMF k S₀ digitVal).map Prod.fst) R₀ *
          ((signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial : ℕ) : ℝ≥0∞)⁻¹ := by
      intro R₀
      by_cases h0 : ((observedKeyJointPMF k S₀ digitVal).map Prod.fst) R₀ = 0
      · simp [h0]
      · rw [hinner R₀ (by rwa [PMF.mem_support_iff])]
    simp only [hcongr, ENNReal.tsum_mul_right]
    rw [((observedKeyJointPMF k S₀ digitVal).map Prod.fst).tsum_coe, one_mul]
  rw [hval, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  push_cast
  rfl

end BayesianPrivacyModel

section PrivacyMonotonicity

/-- Monotonicity of the privacy recovery probability in $k$ (`main.tex` §4.1, L327): for any
$\alpha \ge 1$ and $1 \le k_1 < k_2$, increasing the number of digit matrices strictly decreases
$\frac{1}{\alpha^{k-1} k! n!}$. -/
theorem privacyProb_strictAnti_k {α n k₁ k₂ : ℕ} (hα : 1 ≤ α) (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    1 / ((α : ℝ) ^ (k₂ - 1) * (k₂.factorial : ℝ) * (n.factorial : ℝ)) <
      1 / ((α : ℝ) ^ (k₁ - 1) * (k₁.factorial : ℝ) * (n.factorial : ℝ)) := by
  have hαR : (1 : ℝ) ≤ α := Nat.one_le_cast.mpr hα
  have hpow : (α : ℝ) ^ (k₁ - 1) ≤ (α : ℝ) ^ (k₂ - 1) :=
    pow_le_pow_right₀ hαR (by omega)
  have hfac : k₁.factorial < k₂.factorial := (Nat.factorial_lt (by omega)).mpr hlt
  have hfacR : (k₁.factorial : ℝ) < (k₂.factorial : ℝ) := Nat.cast_lt.mpr hfac
  have hden1_pos : (0 : ℝ) < (α : ℝ) ^ (k₁ - 1) * (k₁.factorial : ℝ) * (n.factorial : ℝ) := by
    have hαpos : (0 : ℝ) < α := by linarith
    have hk1pos : (0 : ℝ) < k₁.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k₁)
    have hnpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  have hden_lt :
      (α : ℝ) ^ (k₁ - 1) * (k₁.factorial : ℝ) * (n.factorial : ℝ) <
        (α : ℝ) ^ (k₂ - 1) * (k₂.factorial : ℝ) * (n.factorial : ℝ) := by
    have hnpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hpow_pos : (0 : ℝ) < (α : ℝ) ^ (k₁ - 1) := pow_pos (by linarith) _
    have h1 : (α : ℝ) ^ (k₁ - 1) * (k₁.factorial : ℝ) <
        (α : ℝ) ^ (k₂ - 1) * (k₂.factorial : ℝ) := by
      calc
        (α : ℝ) ^ (k₁ - 1) * (k₁.factorial : ℝ)
          ≤ (α : ℝ) ^ (k₂ - 1) * (k₁.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ < (α : ℝ) ^ (k₂ - 1) * (k₂.factorial : ℝ) :=
            mul_lt_mul_of_pos_left hfacR (lt_of_lt_of_le hpow_pos hpow)
    exact mul_lt_mul_of_pos_right h1 hnpos
  exact one_div_lt_one_div_of_lt hden1_pos hden_lt

/-- Monotonicity of the privacy recovery probability in $n$ for fixed $\alpha \ge 1$ (`main.tex`
§4.1, L327): for $1 \le n_1 < n_2$, $\frac{1}{\alpha^{k-1} k! n!}$ strictly decreases. -/
theorem privacyProb_strictAnti_n {α k n₁ n₂ : ℕ} (hα : 1 ≤ α) (hn₁ : 1 ≤ n₁) (hlt : n₁ < n₂) :
    1 / ((α : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n₂.factorial : ℝ)) <
      1 / ((α : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n₁.factorial : ℝ)) := by
  have hαpos : (0 : ℝ) < α := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hn1pos : (0 : ℝ) < n₁.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n₁)
  have hfacR : (n₁.factorial : ℝ) < (n₂.factorial : ℝ) :=
    Nat.cast_lt.mpr ((Nat.factorial_lt (by omega)).mpr hlt)
  have hpref : (0 : ℝ) < (α : ℝ) ^ (k - 1) * (k.factorial : ℝ) := by positivity
  exact one_div_lt_one_div_of_lt (mul_pos hpref hn1pos) (mul_lt_mul_of_pos_left hfacR hpref)

end PrivacyMonotonicity

end Papers.arxiv_2409_18601
