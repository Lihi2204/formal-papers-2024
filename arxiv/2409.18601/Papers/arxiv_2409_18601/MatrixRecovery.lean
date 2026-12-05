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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_18601.Defs
public import Papers.arxiv_2409_18601.Privacy

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2409_18601.Protocol

/-!
# Matrix Recovery Multiplicity, Non-Vacuity Witnesses, and Formalization Notes

Exact posterior recovery probability for the digit-matrix tuple $(M_1, \dots, M_k)$ and the
$k$-digit truncated matrix $Q^*_k = \sum_{m=1}^k r^{-m} M_m$ in `arXiv:2409.18601`
(`main.tex` §4.1, Theorem 4.1, L285–305), together with non-degenerate joint-hypothesis witnesses
and standard-Lean-axioms counterexamples documenting the precise scope of Theorem 4.1.

## Main results

- `orbitOrderSymCount`, `card_applyRecoveryKey_fiber`, `posterior_digitMatrices_apply`:
  Exact fiber cardinality and posterior probability
  $\frac{\mathrm{orbitOrderSymCount}(M) \cdot \prod_m |\mathrm{Aut}(M_m)|}{\alpha^{k-1} k! n!}$
  for recovering $(M_1, \dots, M_k)$.
- `posterior_truncatedQ_eq_of_collisionFree`:
  Sharp matrix-recovery theorem — when the realized digit matrices are rigid
  ($\mathrm{Aut}(M_m) = \{1\}$) and lie in pairwise distinct $S_n$-orbits, the posterior
  probability of recovering $Q^*_k$ is exact $\frac{1}{\alpha^{k-1} k! n!}$.
- `privacy_nonvacuity_n2_k2_r4`:
  Concrete non-degenerate joint-hypothesis witness ($n = 2, k = 2, r = 4$) inhabiting both the
  key-recovery and collision-free matrix-recovery theorems simultaneously.
- `counterexample_zero_digit_breaks_sign_alignment`,
  `expectedUniformTruncatedQRecovery_gt_formula`, `counterexample_matrixRecovery_n1_k2`,
  `card_knownSignRecoveryKeys`, `counterexample_known_signMatrix_n2_k1`:
  Compiled counterexamples under standard Lean axioms documenting (1) zero digits breaking
  sign-matrix alignment, (2) digit-matrix collision multiplicity causing expected $Q^*_k$-recovery
  to strictly exceed $\frac{1}{\alpha^{k-1} k! n!}$ for every $k \ge 2$ (with exact value
  $\frac{3}{4} > \frac{1}{2}$ at $n = 1, k = 2, r = 3$), and (3) a known sign matrix reducing
  the consistent key space to $\alpha^k k!$.
-/

public section

namespace Papers.arxiv_2409_18601

open scoped BigOperators ENNReal NNReal

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem pmf_map_apply_eq_of_unique_preimage {α β : Type*}
    (μ : PMF α) (f : α → β) (a₀ : α)
    (huniq : ∀ a ∈ μ.support, f a = f a₀ → a = a₀) :
    (μ.map f) (f a₀) = μ a₀ := by
  classical
  rw [PMF.map_apply]
  have hterm : ∀ a : α,
      (@ite ℝ≥0∞ (f a₀ = f a) (Classical.propDecidable _) (μ a) 0) =
        if a = a₀ then μ a else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha; simp
    · rw [ite_eq_right ha]
      by_cases h0 : μ a = 0
      · simp [h0]
      · have hne : f a₀ ≠ f a := fun heq ↦
          ha (huniq a (by rwa [PMF.mem_support_iff]) heq.symm)
        simp [hne]
  exact (tsum_congr hterm).trans (tsum_ite_eq a₀ (fun a ↦ μ a))

section MatrixRecoveryMultiplicity

/-- Number of sending-order permutations $\rho' \in S_k$ that map each digit matrix $M_m$ into
the same $S_n$-orbit as $M_{\rho'(m)}$. -/
noncomputable def orbitOrderSymCount {n k : ℕ} {α : Type*}
    (M : Fin k → Matrix (Fin n) (Fin n) α) : ℕ :=
  Nat.card {ρ' : Equiv.Perm (Fin k) //
    ∀ m : Fin k, ∃ γ : Equiv.Perm (Fin n), permuteMatrix γ (M (ρ' m)) = M m}

/-- `orbitOrderSymCount M` is always at least `1` (witnessed by $\rho' = 1$). -/
theorem one_le_orbitOrderSymCount {n k : ℕ} {α : Type*}
    (M : Fin k → Matrix (Fin n) (Fin n) α) : 1 ≤ orbitOrderSymCount M := by
  classical
  rw [orbitOrderSymCount, Nat.card_eq_fintype_card]
  have : Nonempty {ρ' : Equiv.Perm (Fin k) //
      ∀ m : Fin k, ∃ γ : Equiv.Perm (Fin n), permuteMatrix γ (M (ρ' m)) = M m} :=
    ⟨⟨1, fun m ↦ ⟨1, permuteMatrix_one _⟩⟩⟩
  exact Fintype.card_pos

/-- Exact fiber cardinality of `applyRecoveryKey R₀` over a digit-matrix tuple `M` sharing a
common sign matrix:
$|\{(\tau', \tau) \in S_k \times \Sigma(R_0) : \mathrm{Rec}_{R_0}(\tau', \tau) = M\}| =
\mathrm{orbitOrderSymCount}(M) \cdot \prod_{m=1}^k |\mathrm{Aut}(M_m)|$. -/
theorem card_applyRecoveryKey_fiber {n k : ℕ}
    {S : Matrix (Fin n) (Fin n) SignType}
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hSign : ∀ m : Fin k, signMatrix (M m) = S)
    (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n)) :
    let R₀ := sendMatrices σ' σ M
    let SRecv := fun j ↦ signMatrix (R₀ j)
    Nat.card {key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) //
        key ∈ recoveryKeySet SRecv ∧ applyRecoveryKey R₀ key = M} =
      orbitOrderSymCount M * ∏ m : Fin k, signAutCount (M m) := by
  classical
  intro R₀ SRecv
  let ValidOrder := {ρ' : Equiv.Perm (Fin k) //
    ∀ m : Fin k, ∃ γ : Equiv.Perm (Fin n), permuteMatrix γ (M (ρ' m)) = M m}
  let target :=
    (ρ' : ValidOrder) ×
      (∀ m : Fin k, {γ : Equiv.Perm (Fin n) // permuteMatrix γ (M (ρ'.1 m)) = M m})
  let e :
      {key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) //
          key ∈ recoveryKeySet SRecv ∧ applyRecoveryKey R₀ key = M} ≃ target :=
    { toFun := fun ⟨⟨τ', τ⟩, _, hrec⟩ ↦
        let ρ' : Equiv.Perm (Fin k) := σ' * τ'⁻¹
        have hmatch : ∀ m : Fin k,
            permuteMatrix (σ (ρ' m) * τ (τ'.symm m)) (M (ρ' m)) = M m := by
          intro m
          have hm := congrFun hrec m
          simpa [R₀, applyRecoveryKey_apply, sendMatrices_apply, permuteMatrix_permuteMatrix,
            ρ', Equiv.Perm.mul_apply] using hm
        ⟨⟨ρ', fun m ↦ ⟨_, hmatch m⟩⟩, fun m ↦ ⟨σ (ρ' m) * τ (τ'.symm m), hmatch m⟩⟩
      invFun := fun ⟨⟨ρ', _⟩, γ⟩ ↦
        let τ' : Equiv.Perm (Fin k) := ρ'⁻¹ * σ'
        let τ : Fin k → Equiv.Perm (Fin n) := fun j ↦ (σ (σ' j))⁻¹ * (γ (τ' j)).1
        have hrec : applyRecoveryKey R₀ (τ', τ) = M := by
          funext m
          have hρm : σ' (τ'.symm m) = ρ' m := by
            change σ' ((ρ'⁻¹ * σ')⁻¹ m) = ρ' m
            simp [Equiv.Perm.mul_apply]
          have hτm : τ' (τ'.symm m) = m := Equiv.apply_symm_apply τ' m
          simp only [applyRecoveryKey_apply, R₀, sendMatrices_apply, permuteMatrix_permuteMatrix,
            τ, hρm]
          rw [hτm]
          have hmul : σ (ρ' m) * ((σ (ρ' m))⁻¹ * (γ m).1) = (γ m).1 := by group
          rw [hmul, (γ m).2]
        have hkeyMem : (τ', τ) ∈ recoveryKeySet SRecv := by
          rw [mem_recoveryKeySet_iff, mem_signAlignmentSet_iff]
          intro j₁ j₂
          have h1 : permuteMatrix (τ j₁) (SRecv j₁) = S := by
            have := congrArg signMatrix (congrFun hrec (τ' j₁))
            simpa [SRecv, applyRecoveryKey_apply, signMatrix_permuteMatrix, hSign] using this
          have h2 : permuteMatrix (τ j₂) (SRecv j₂) = S := by
            have := congrArg signMatrix (congrFun hrec (τ' j₂))
            simpa [SRecv, applyRecoveryKey_apply, signMatrix_permuteMatrix, hSign] using this
          rw [h1, h2]
        ⟨(τ', τ), hkeyMem, hrec⟩
      left_inv := fun ⟨⟨τ', τ⟩, _, _⟩ ↦ by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · dsimp only; group
        · funext j
          dsimp only
          have hτ' : (σ' * τ'⁻¹)⁻¹ * σ' = τ' := by group
          have hσ : (σ' * τ'⁻¹) (τ' j) = σ' j := by simp [Equiv.Perm.mul_apply]
          simp only [hτ', Equiv.symm_apply_apply, hσ]
          group
      right_inv := fun ⟨⟨ρ', _⟩, γ⟩ ↦ by
        have hρeq : σ' * (ρ'⁻¹ * σ')⁻¹ = ρ' := by group
        refine Sigma.ext (Subtype.ext hρeq) ?_
        refine Function.hfunext rfl fun m₁ m₂ hm ↦ ?_
        subst hm
        refine (Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hρeq]).mpr ?_
        have h1 : (ρ'⁻¹ * σ').symm m₁ = σ'.symm (ρ' m₁) := by
          change ((ρ'⁻¹ * σ')⁻¹) m₁ = σ'⁻¹ (ρ' m₁)
          simp [Equiv.Perm.mul_apply]
        have h2 : (ρ'⁻¹ * σ') (σ'.symm (ρ' m₁)) = m₁ := by
          change (ρ'⁻¹ * σ') (σ'⁻¹ (ρ' m₁)) = m₁
          simp [Equiv.Perm.mul_apply]
        dsimp only
        rw [hρeq, h1, Equiv.apply_symm_apply, h2]
        group }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  have hinner : ∀ ρ' : ValidOrder,
      Fintype.card (∀ m : Fin k, {γ : Equiv.Perm (Fin n) // permuteMatrix γ (M (ρ'.1 m)) = M m}) =
        ∏ m : Fin k, signAutCount (M m) := by
    intro ⟨ρ', hρ'⟩
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rcases hρ' m with ⟨γ₀, hγ₀⟩
    have hcard_eq : Fintype.card {γ : Equiv.Perm (Fin n) // permuteMatrix γ (M (ρ' m)) = M m} =
        signAutCount (M (ρ' m)) := by
      rw [← card_permuteMatrix_eq_coset (M (ρ' m)) γ₀, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.trans hγ₀.symm⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2.trans hγ₀⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq, ← signAutCount_permuteMatrix γ₀, hγ₀]
  simp only [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [orbitOrderSymCount, Nat.card_eq_fintype_card]

/-- The posterior distribution of `trialDigitMatrices` given `R₀` equals the pushforward of the
uniform key posterior by `applyRecoveryKey R₀`. -/
theorem posteriorDigitMatricesPMF_eq_map {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ)
    {R₀ : Fin k → Matrix (Fin n) (Fin n) ℝ}
    (hobs : ∃ ω₀ : PrivacyTrial n k D, trialSentMatrices S₀ digitVal ω₀ = R₀) :
    posteriorDigitMatricesPMF S₀ digitVal R₀ =
      (posteriorRecoveryKeyPMF S₀ digitVal R₀).map (applyRecoveryKey R₀) := by
  classical
  rcases hobs with ⟨ω₀, hR₀⟩
  have hjoint :
      observedDigitMatricesJointPMF k S₀ digitVal =
        (observedKeyJointPMF k S₀ digitVal).map fun pair ↦
          (pair.1, applyRecoveryKey pair.1 pair.2) := by
    rw [observedDigitMatricesJointPMF_eq, observedKeyJointPMF_eq, PMF.map_comp]
    congr 1
    funext ω
    exact Prod.ext rfl (applyRecoveryKey_trialSentMatrices S₀ digitVal ω).symm
  have hmarg :
      (observedDigitMatricesJointPMF k S₀ digitVal).map Prod.fst =
        (observedKeyJointPMF k S₀ digitVal).map Prod.fst := by
    rw [hjoint, PMF.map_comp]
    rfl
  have hsuppKey : R₀ ∈ ((observedKeyJointPMF k S₀ digitVal).map Prod.fst).support := by
    rw [observedKeyJointPMF_eq, privacyTrialPMF_eq, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨ω₀, Cslib.Probability.PMF.mem_support_uniformOfFintype ω₀, hR₀⟩
  have hsuppM : R₀ ∈ ((observedDigitMatricesJointPMF k S₀ digitVal).map Prod.fst).support := by
    rwa [hmarg]
  ext M
  rw [posteriorDigitMatricesPMF_eq, posteriorRecoveryKeyPMF_eq,
    Cslib.Probability.PMF.conditionalSnd_apply _ _ hsuppM, hmarg, PMF.map_apply]
  have hsum :
      observedDigitMatricesJointPMF k S₀ digitVal (R₀, M) =
        ∑' key, if M = applyRecoveryKey R₀ key then observedKeyJointPMF k S₀ digitVal (R₀, key)
          else 0 := by
    rw [hjoint, PMF.map_apply, tsum_prod', tsum_comm]
    refine tsum_congr fun key ↦ ?_
    have hite : ∀ R,
        (@ite ℝ≥0∞ ((R₀, M) = (R, applyRecoveryKey R key)) (Classical.propDecidable _)
            (observedKeyJointPMF k S₀ digitVal (R, key)) 0) =
          if R = R₀ then
            (if M = applyRecoveryKey R₀ key then
              observedKeyJointPMF k S₀ digitVal (R₀, key) else 0)
          else 0 := by
      intro R
      by_cases hR : R = R₀
      · subst hR; simp
      · have hne : (R₀, M) ≠ (R, applyRecoveryKey R key) :=
          fun h ↦ hR (Prod.mk.inj h).1.symm
        simp [hR, hne]
    exact (tsum_congr hite).trans
      (tsum_ite_eq R₀ (fun _ ↦ if M = applyRecoveryKey R₀ key then
        observedKeyJointPMF k S₀ digitVal (R₀, key) else 0))
  rw [hsum]
  simp only [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun key ↦ ?_
  rw [Cslib.Probability.PMF.conditionalSnd_apply _ _ hsuppKey, ENNReal.div_eq_inv_mul]
  by_cases hM : M = applyRecoveryKey R₀ key <;> simp [hM]

/-- Exact posterior probability of recovering the true digit-matrix tuple `(M_1, ..., M_k)` given
the observed matrices `R₀`: it equals
$\frac{\mathrm{orbitOrderSymCount}(M) \cdot \prod_m |\mathrm{Aut}(M_m)|}{\alpha^{k-1} k! n!}$. -/
theorem posterior_digitMatrices_apply {n k : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (hk : 0 < k) (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℝ}
    (hpos : ∀ d, 0 < digitVal d) (hinj : Function.Injective digitVal)
    (ω₀ : PrivacyTrial n k D) :
    let R₀ := trialSentMatrices S₀ digitVal ω₀
    let M₀ := trialDigitMatrices S₀ digitVal ω₀
    (posteriorDigitMatricesPMF S₀ digitVal R₀ M₀).toReal =
      ((orbitOrderSymCount M₀ * ∏ m : Fin k, signAutCount (M₀ m) : ℕ) : ℝ) /
        ((signAutCount S₀ : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n.factorial : ℝ)) := by
  classical
  intro R₀ M₀
  rw [posteriorDigitMatricesPMF_eq_map S₀ digitVal ⟨ω₀, rfl⟩]
  rcases posterior_recoveryKey_eq_uniform hk S₀ hpos hinj ⟨ω₀, rfl⟩ with ⟨hne, hpost⟩
  rw [hpost, PMF.map_apply, tsum_fintype]
  let SRecv : Fin k → Matrix (Fin n) (Fin n) SignType := fun j ↦ signMatrix (R₀ j)
  have hSRecv : SRecv = sendMatrices ω₀.orderPerm ω₀.matrixPerms (fun _ ↦ trialSignMatrix S₀ ω₀) :=
    signMatrix_trialSentMatrices S₀ hpos ω₀
  have hcardAll : (recoveryKeySet SRecv).card =
      signAutCount S₀ ^ (k - 1) * k.factorial * n.factorial := by
    rw [hSRecv, card_recoveryKeySet hk (trialSignMatrix S₀ ω₀) ω₀.orderPerm ω₀.matrixPerms,
      trialSignMatrix_eq, signAutCount_permuteMatrix]
  have hcardFiber :
      ((recoveryKeySet SRecv).filter fun key ↦ applyRecoveryKey R₀ key = M₀).card =
        orbitOrderSymCount M₀ * ∏ m : Fin k, signAutCount (M₀ m) := by
    have hnat := card_applyRecoveryKey_fiber M₀ (signMatrix_trialDigitMatrices S₀ hpos ω₀)
      ω₀.orderPerm ω₀.matrixPerms
    have hR₀eq : sendMatrices ω₀.orderPerm ω₀.matrixPerms M₀ = R₀ :=
      (trialSentMatrices_eq S₀ digitVal ω₀).symm
    rw [hR₀eq] at hnat
    rw [← hnat, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hsum :
      (∑ key, @ite ℝ≥0∞ (M₀ = applyRecoveryKey R₀ key) (Classical.propDecidable _)
          (Cslib.Probability.PMF.uniformOfFinset (recoveryKeySet SRecv) hne key) 0) =
        (((recoveryKeySet SRecv).filter fun key ↦ applyRecoveryKey R₀ key = M₀).card : ℝ≥0∞) *
          ((recoveryKeySet SRecv).card : ℝ≥0∞)⁻¹ := by
    calc
      (∑ key, @ite ℝ≥0∞ (M₀ = applyRecoveryKey R₀ key) (Classical.propDecidable _)
          (Cslib.Probability.PMF.uniformOfFinset (recoveryKeySet SRecv) hne key) 0)
        = ∑ key, if key ∈ (recoveryKeySet SRecv).filter (fun key ↦ applyRecoveryKey R₀ key = M₀)
            then ((recoveryKeySet SRecv).card : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun key _ ↦ ?_
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          by_cases h1 : key ∈ recoveryKeySet SRecv <;>
            by_cases h2 : applyRecoveryKey R₀ key = M₀ <;>
            simp [Finset.mem_filter, h1, h2, eq_comm]
      _ = (((recoveryKeySet SRecv).filter fun key ↦ applyRecoveryKey R₀ key = M₀).card : ℝ≥0∞) *
            ((recoveryKeySet SRecv).card : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcardFiber, hcardAll, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ← div_eq_mul_inv]
  push_cast
  rfl

/-- **Theorem 4.1 (Sharp Matrix/$Q^*_k$ Recovery Condition)** (`main.tex` §4.1, L285–305):
When the digit space consists of positive base-$r$ digits ($r \ge 2$,
$1 \le \mathrm{digitVal}(d) < r$) and the realized digit matrices $(M_1, \dots, M_k)$ are
collision-free (each $M_m$ has trivial automorphism group and the $M_m$ lie in pairwise distinct
$S_n$-orbits), the posterior probability of recovering the $k$-digit truncated matrix
$Q^*_k = \sum_{m=1}^k r^{-m} M_m$ given $R_0$ is **exactly** $\frac{1}{\alpha^{k-1} k! n!}$. -/
theorem posterior_truncatedQ_eq_of_collisionFree {n k r : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (hk : 0 < k) (hr : 2 ≤ r) (S₀ : Matrix (Fin n) (Fin n) SignType)
    {digitVal : D → ℕ} (hpos : ∀ d, 0 < digitVal d) (hlt : ∀ d, digitVal d < r)
    (hinj : Function.Injective digitVal)
    (ω₀ : PrivacyTrial n k D)
    (hRigid : ∀ m : Fin k,
      signAutomorphismGroup (trialDigitMatrices S₀ (fun d ↦ (digitVal d : ℝ)) ω₀ m) = ⊥)
    (hDistinct : ∀ m₁ m₂ : Fin k,
      (∃ γ : Equiv.Perm (Fin n),
        permuteMatrix γ (trialDigitMatrices S₀ (fun d ↦ (digitVal d : ℝ)) ω₀ m₁) =
          trialDigitMatrices S₀ (fun d ↦ (digitVal d : ℝ)) ω₀ m₂) → m₁ = m₂) :
    let dv : D → ℝ := fun d ↦ (digitVal d : ℝ)
    let R₀ := trialSentMatrices S₀ dv ω₀
    let QStarK := reconstructTruncated r (trialDigitMatrices S₀ dv ω₀)
    (posteriorTruncatedQPMF r S₀ dv R₀ QStarK).toReal =
      1 / ((signAutCount S₀ : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n.factorial : ℝ)) := by
  classical
  intro dv R₀ QStarK
  have hposR : ∀ d, 0 < dv d := fun d ↦ Nat.cast_pos.mpr (hpos d)
  have hinjR : Function.Injective dv := fun a b h ↦ hinj (Nat.cast_injective h)
  have hValid : ∀ M ∈ (posteriorDigitMatricesPMF S₀ dv R₀).support,
      ∀ i j, ∃ (s : SignType) (d : Fin k → ℕ),
        (∀ m, d m < r) ∧ ∀ m, M m i j = (s : ℝ) * (d m : ℝ) := by
    intro M hM
    rw [posteriorDigitMatricesPMF_eq_map S₀ dv ⟨ω₀, rfl⟩] at hM
    rcases posterior_recoveryKey_eq_uniform hk S₀ hposR hinjR ⟨ω₀, rfl⟩ with ⟨hne, hpost⟩
    rw [hpost, PMF.mem_support_map_iff] at hM
    rcases hM with ⟨key, hkeySupp, rfl⟩
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hkeySupp
    have hkeyAlign := (mem_signAlignmentSet_iff _ _).mp ((mem_recoveryKeySet_iff _ _).mp hkeySupp)
    intro i j
    let m₀ : Fin k := ⟨0, hk⟩
    refine ⟨signMatrix (applyRecoveryKey R₀ key m₀) i j,
      fun m ↦ digitVal (ω₀.magnitudes (ω₀.orderPerm (key.1.symm m))
        (ω₀.matrixPerms (ω₀.orderPerm (key.1.symm m)) (key.2 (key.1.symm m) i))
        (ω₀.matrixPerms (ω₀.orderPerm (key.1.symm m)) (key.2 (key.1.symm m) j))),
      fun m ↦ hlt _, fun m ↦ ?_⟩
    have halign_m : signMatrix (applyRecoveryKey R₀ key m) =
        signMatrix (applyRecoveryKey R₀ key m₀) := by
      have h := hkeyAlign (key.1.symm m) (key.1.symm m₀)
      simpa [applyRecoveryKey_apply, signMatrix_permuteMatrix] using h
    let dval : D := ω₀.magnitudes (ω₀.orderPerm (key.1.symm m))
      (ω₀.matrixPerms (ω₀.orderPerm (key.1.symm m)) (key.2 (key.1.symm m) i))
      (ω₀.matrixPerms (ω₀.orderPerm (key.1.symm m)) (key.2 (key.1.symm m) j))
    let s : SignType := trialSignMatrix S₀ ω₀
      (ω₀.matrixPerms (ω₀.orderPerm (key.1.symm m)) (key.2 (key.1.symm m) i))
      (ω₀.matrixPerms (ω₀.orderPerm (key.1.symm m)) (key.2 (key.1.symm m) j))
    have hent : applyRecoveryKey R₀ key m i j = (s : ℝ) * (digitVal dval : ℝ) := by
      simp only [R₀, applyRecoveryKey_apply, permuteMatrix_apply, trialSentMatrices_eq,
        sendMatrices_apply, trialDigitMatrices_apply, dv, s, dval]
    have hsgn : s = signMatrix (applyRecoveryKey R₀ key m₀) i j := by
      rw [← congrFun (congrFun halign_m i) j, signMatrix_apply, hent]
      have hd : (0 : ℝ) < digitVal dval := hposR dval
      rcases SignType.trichotomy s with h | h | h
      · rw [h, SignType.coe_neg_one, neg_one_mul]; exact (sign_neg (neg_lt_zero.mpr hd)).symm
      · rw [h, SignType.coe_zero, zero_mul, sign_zero]
      · rw [h, SignType.coe_one, one_mul]; exact (sign_pos hd).symm
    rw [hent, hsgn]
  have hValid₀ : ∀ i j, ∃ (s : SignType) (d : Fin k → ℕ),
      (∀ m, d m < r) ∧ ∀ m, trialDigitMatrices S₀ dv ω₀ m i j = (s : ℝ) * (d m : ℝ) := fun i j ↦
    ⟨trialSignMatrix S₀ ω₀ i j, fun m ↦ digitVal (ω₀.magnitudes m i j),
      fun m ↦ hlt _, fun m ↦ trialDigitMatrices_apply S₀ dv ω₀ m i j⟩
  have hmapEq :
      posteriorTruncatedQPMF r S₀ dv R₀ QStarK =
        posteriorDigitMatricesPMF S₀ dv R₀ (trialDigitMatrices S₀ dv ω₀) := by
    rw [posteriorTruncatedQPMF_eq]
    exact pmf_map_apply_eq_of_unique_preimage _ (reconstructTruncated r)
      (trialDigitMatrices S₀ dv ω₀) fun M hM hEq ↦
        reconstructTruncated_injective hr (hValid M hM) hValid₀ hEq
  rw [hmapEq, posterior_digitMatrices_apply hk S₀ hposR hinjR ω₀]
  have hAut1 : ∀ m : Fin k, signAutCount (trialDigitMatrices S₀ dv ω₀ m) = 1 := by
    intro m
    rw [signAutCount_eq_natCard, hRigid m]
    exact Nat.card_unique
  have hOrb1 : orbitOrderSymCount (trialDigitMatrices S₀ dv ω₀) = 1 := by
    rw [orbitOrderSymCount, Nat.card_eq_fintype_card]
    let _ : Unique {ρ' : Equiv.Perm (Fin k) //
        ∀ m : Fin k, ∃ γ : Equiv.Perm (Fin n),
          permuteMatrix γ (trialDigitMatrices S₀ dv ω₀ (ρ' m)) =
            trialDigitMatrices S₀ dv ω₀ m} :=
      { default := ⟨1, fun m ↦ ⟨1, permuteMatrix_one _⟩⟩
        uniq := fun ⟨ρ', hρ'⟩ ↦ by
          apply Subtype.ext
          ext m
          exact congrArg Fin.val (hDistinct (ρ' m) m (hρ' m)) }
    exact Fintype.card_unique
  simp only [hOrb1, hAut1, Finset.prod_const_one, mul_one, Nat.cast_one]

end MatrixRecoveryMultiplicity

section NonVacuityAndFormalizationNotes

/-- Asymmetric $2 \times 2$ sign matrix $\begin{pmatrix} +1 & +1 \\ -1 & -1 \end{pmatrix}$ with
trivial automorphism group ($\alpha = 1$). -/
def asymSign2 : Matrix (Fin 2) (Fin 2) SignType :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1

/-- `asymSign2` has automorphism count $\alpha = 1$. -/
theorem signAutCount_asymSign2 : signAutCount asymSign2 = 1 := by
  rw [signAutCount_eq_filter_card]
  have hfilt :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 2) ↦ permuteMatrix σ asymSign2 = asymSign2) =
        {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      rw [permuteMatrix_apply] at h00
      have hσ0 : σ 0 = 0 := by
        rcases fin2_eq_zero_or_one (σ 0) with h0 | h1
        · exact h0
        · rw [h1] at h00
          simp [asymSign2] at h00
      have hσ1 : σ 1 = 1 := by
        rcases fin2_eq_zero_or_one (σ 1) with h0 | h1
        · exact absurd (σ.injective (h0.trans hσ0.symm)) (by decide)
        · exact h1
      ext i
      fin_cases i <;> simp [hσ0, hσ1]
    · rintro rfl
      exact permuteMatrix_one _
  simp [hfilt]

/-- Concrete non-degenerate joint-hypothesis witness for Theorem 4.1 (`posterior_recoveryKey_apply`
and `posterior_truncatedQ_eq_of_collisionFree`) on $n = 2$, $k = 2$, $r = 4$ ($D = \{1, 2, 3\}$):
two collision-free digit matrices with distinct $S_2$-orbits and trivial automorphism groups,
yielding exact posterior recovery probability $\frac{1}{1^1 \cdot 2! \cdot 2!} = \frac{1}{4}$. -/
theorem privacy_nonvacuity_n2_k2_r4 :
    ∃ (ω₀ : PrivacyTrial 2 2 (Fin 3)),
      let dv : Fin 3 → ℝ := fun d ↦ ((d.val + 1 : ℕ) : ℝ)
      let R₀ := trialSentMatrices asymSign2 dv ω₀
      let QStarK := reconstructTruncated 4 (trialDigitMatrices asymSign2 dv ω₀)
      (posteriorRecoveryKeyPMF asymSign2 dv R₀ (trialRecoveryKey ω₀)).toReal = 1 / 4 ∧
      (posteriorTruncatedQPMF 4 asymSign2 dv R₀ QStarK).toReal = 1 / 4 := by
  let ω₀ : PrivacyTrial 2 2 (Fin 3) :=
    { signPerm := 1
      magnitudes := fun m i j ↦
        if m = 0 then (if i = 0 ∧ j = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩)
        else ⟨2, by omega⟩
      orderPerm := 1
      matrixPerms := fun _ ↦ 1 }
  refine ⟨ω₀, ?_⟩
  let dvNat : Fin 3 → ℕ := fun d ↦ d.val + 1
  have hposNat : ∀ d : Fin 3, 0 < dvNat d := fun d ↦ Nat.succ_pos _
  have hltNat : ∀ d : Fin 3, dvNat d < 4 := fun d ↦ Nat.succ_lt_succ d.isLt
  have hinjNat : Function.Injective dvNat := fun a b h ↦ Fin.ext (Nat.succ.inj h)
  have hposR : ∀ d : Fin 3, 0 < (dvNat d : ℝ) := fun d ↦ Nat.cast_pos.mpr (hposNat d)
  have hinjR : Function.Injective (fun d : Fin 3 ↦ (dvNat d : ℝ)) :=
    fun a b h ↦ hinjNat (Nat.cast_injective h)
  have hkeyMem : trialRecoveryKey ω₀ ∈
      recoveryKeySet (fun j ↦ signMatrix
        (trialSentMatrices asymSign2 (fun d ↦ (dvNat d : ℝ)) ω₀ j)) := by
    rw [signMatrix_trialSentMatrices asymSign2 hposR ω₀, trialRecoveryKey_eq]
    exact trueKey_mem_recoveryKeySet (trialSignMatrix asymSign2 ω₀) ω₀.orderPerm ω₀.matrixPerms
  have hRigid : ∀ m : Fin 2,
      signAutomorphismGroup (trialDigitMatrices asymSign2 (fun d ↦ (dvNat d : ℝ)) ω₀ m) = ⊥ := by
    intro m
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have hsign : permuteMatrix σ asymSign2 = asymSign2 := by
      have hs := congrArg signMatrix ((mem_signAutomorphismGroup_iff _ _).mp hσ)
      rw [signMatrix_permuteMatrix, signMatrix_trialDigitMatrices asymSign2 hposR ω₀ m,
        trialSignMatrix_eq] at hs
      simpa [ω₀] using hs
    have hmem : σ ∈
        Finset.univ.filter (fun τ : Equiv.Perm (Fin 2) ↦ permuteMatrix τ asymSign2 = asymSign2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsign⟩
    have h1mem : (1 : Equiv.Perm (Fin 2)) ∈
        Finset.univ.filter
          (fun τ : Equiv.Perm (Fin 2) ↦ permuteMatrix τ asymSign2 = asymSign2) := by
      simp
    have hcard1 : (Finset.univ.filter (fun τ : Equiv.Perm (Fin 2) ↦
        permuteMatrix τ asymSign2 = asymSign2)).card = 1 := by
      rw [← signAutCount_eq_filter_card, signAutCount_asymSign2]
    rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
    rw [ha, Finset.mem_singleton] at hmem h1mem
    exact hmem.trans h1mem.symm
  have hDistinct : ∀ m₁ m₂ : Fin 2,
      (∃ γ : Equiv.Perm (Fin 2),
        permuteMatrix γ (trialDigitMatrices asymSign2 (fun d ↦ (dvNat d : ℝ)) ω₀ m₁) =
          trialDigitMatrices asymSign2 (fun d ↦ (dvNat d : ℝ)) ω₀ m₂) → m₁ = m₂ := by
    intro m₁ m₂ ⟨γ, hγ⟩
    by_contra hne
    have h00 := congrFun (congrFun hγ 0) 0
    have hγ0 : γ 0 = 0 ∨ γ 0 = 1 := fin2_eq_zero_or_one (γ 0)
    fin_cases m₁ <;> fin_cases m₂
    · exact hne rfl
    · rcases hγ0 with h0 | h1
      · simp [permuteMatrix_apply, trialDigitMatrices_apply, trialSignMatrix_eq, asymSign2, ω₀,
          dvNat, h0] at h00
      · simp [permuteMatrix_apply, trialDigitMatrices_apply, trialSignMatrix_eq, asymSign2, ω₀,
          dvNat, h1] at h00
        norm_num at h00
    · rcases hγ0 with h0 | h1
      · simp [permuteMatrix_apply, trialDigitMatrices_apply, trialSignMatrix_eq, asymSign2, ω₀,
          dvNat, h0] at h00
      · simp [permuteMatrix_apply, trialDigitMatrices_apply, trialSignMatrix_eq, asymSign2, ω₀,
          dvNat, h1] at h00
        norm_num at h00
    · exact hne rfl
  have hkeyProb := posterior_recoveryKey_apply (by omega : 0 < 2) asymSign2 hposR hinjR
    ⟨ω₀, rfl⟩ hkeyMem
  have hqProb := posterior_truncatedQ_eq_of_collisionFree (by omega : 0 < 2) (by omega : 2 ≤ 4)
    asymSign2 hposNat hltNat hinjNat ω₀ hRigid hDistinct
  simp only [signAutCount_asymSign2, Nat.factorial_two] at hkeyProb hqProb
  norm_num at hkeyProb hqProb
  exact ⟨hkeyProb, hqProb⟩

/-- **Formalization Note 1 (Zero digits break sign-matrix invariance)** (`main.tex` §4.1, L292):
For $Q^* = \begin{pmatrix} 1/2 & 1/4 \\ 1/4 & 1/2 \end{pmatrix}$ in base $r = 2$ with $k = 2$,
every entry of $Q^*$ is strictly positive ($|Q^*[i,j]| < 1$), yet the first digit matrix
$M_1 = I_2$ and second digit matrix $M_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ have
non-conjugate sign matrices, so $\mathrm{sgn}(M_1) \neq \mathrm{sgn}(Q^*)$ and the sign-alignment
set $\Sigma$ is empty. -/
theorem counterexample_zero_digit_breaks_sign_alignment :
    let QStar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (1 : ℝ) / 2 else (1 : ℝ) / 4
    (∀ i j, |QStar i j| < 1) ∧
    signMatrix (digitMatrices QStar 2 2 0) ≠ signMatrix QStar ∧
    signAlignmentSet (fun m ↦ signMatrix (digitMatrices QStar 2 2 m)) = ∅ := by
  intro QStar
  have hbound : ∀ i j : Fin 2, |QStar i j| < 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [QStar] <;> norm_num
  have hfl_half : ⌊(1 / 2 : ℝ) * (2 : ℝ) ^ (0 + 1)⌋₊ = 1 := by norm_num
  have hfl_quarter : ⌊(1 / 4 : ℝ) * (2 : ℝ) ^ (0 + 1)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  have hfl_half2 : ⌊(1 / 2 : ℝ) * (2 : ℝ) ^ (1 + 1)⌋₊ = 2 := by norm_num
  have hM0_00 : digitMatrices QStar 2 2 0 0 0 = 1 := by
    rw [digitMatrices_apply, digitMatrix_apply, radixDigit_eq]
    have hq : QStar 0 0 = 1 / 2 := by simp [QStar]
    rw [hq, sign_pos (by norm_num), abs_of_pos (by norm_num)]
    change (1 : ℝ) * ((⌊(1 / 2 : ℝ) * (2 : ℝ) ^ (0 + 1)⌋₊ % 2 : ℕ) : ℝ) = 1
    rw [hfl_half]; norm_num
  have hM0_01 : digitMatrices QStar 2 2 0 0 1 = 0 := by
    rw [digitMatrices_apply, digitMatrix_apply, radixDigit_eq]
    have hq : QStar 0 1 = 1 / 4 := by simp [QStar]
    rw [hq, abs_of_pos (by norm_num)]
    change (SignType.sign (1 / 4 : ℝ) : ℝ) *
      ((⌊(1 / 4 : ℝ) * (2 : ℝ) ^ (0 + 1)⌋₊ % 2 : ℕ) : ℝ) = 0
    rw [hfl_quarter]; norm_num
  have hM1_00 : digitMatrices QStar 2 2 1 0 0 = 0 := by
    rw [digitMatrices_apply, digitMatrix_apply, radixDigit_eq]
    have hq : QStar 0 0 = 1 / 2 := by simp [QStar]
    rw [hq, abs_of_pos (by norm_num)]
    change (SignType.sign (1 / 2 : ℝ) : ℝ) *
      ((⌊(1 / 2 : ℝ) * (2 : ℝ) ^ (1 + 1)⌋₊ % 2 : ℕ) : ℝ) = 0
    rw [hfl_half2]; norm_num
  have hM1_11 : digitMatrices QStar 2 2 1 1 1 = 0 := by
    rw [digitMatrices_apply, digitMatrix_apply, radixDigit_eq]
    have hq : QStar 1 1 = 1 / 2 := by simp [QStar]
    rw [hq, abs_of_pos (by norm_num)]
    change (SignType.sign (1 / 2 : ℝ) : ℝ) *
      ((⌊(1 / 2 : ℝ) * (2 : ℝ) ^ (1 + 1)⌋₊ % 2 : ℕ) : ℝ) = 0
    rw [hfl_half2]; norm_num
  have hM0_11 : digitMatrices QStar 2 2 0 1 1 = 1 := by
    rw [digitMatrices_apply, digitMatrix_apply, radixDigit_eq]
    have hq : QStar 1 1 = 1 / 2 := by simp [QStar]
    rw [hq, sign_pos (by norm_num), abs_of_pos (by norm_num)]
    change (1 : ℝ) * ((⌊(1 / 2 : ℝ) * (2 : ℝ) ^ (0 + 1)⌋₊ % 2 : ℕ) : ℝ) = 1
    rw [hfl_half]; norm_num
  have hne : signMatrix (digitMatrices QStar 2 2 0) ≠ signMatrix QStar := by
    intro hEq
    have h01 := congrFun (congrFun hEq 0) 1
    rw [signMatrix_apply, signMatrix_apply, hM0_01, sign_zero] at h01
    have hposQ : (0 : ℝ) < QStar 0 1 := by simp [QStar]
    rw [sign_pos hposQ] at h01
    exact absurd h01 (by decide)
  have hempty : signAlignmentSet (fun m ↦ signMatrix (digitMatrices QStar 2 2 m)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro τ hτ
    have halign := (mem_signAlignmentSet_iff _ _).mp hτ 0 1
    have hdiag := congrFun (congrFun halign 0) 0
    simp only [permuteMatrix_apply, signMatrix_apply] at hdiag
    have hleft : digitMatrices QStar 2 2 0 (τ 0 0) (τ 0 0) = 1 := by
      rcases fin2_eq_zero_or_one (τ 0 0) with h | h <;> rw [h]
      · exact hM0_00
      · exact hM0_11
    have hright : digitMatrices QStar 2 2 1 (τ 1 0) (τ 1 0) = 0 := by
      rcases fin2_eq_zero_or_one (τ 1 0) with h | h <;> rw [h]
      · exact hM1_00
      · exact hM1_11
    rw [hleft, hright, sign_one, sign_zero] at hdiag
    exact absurd hdiag (by decide)
  exact ⟨hbound, hne, hempty⟩

/-- Average probability, over all trials in the Bayesian positive-digit model, that a uniform guess
from $S_k \times \Sigma(R)$ reconstructs the exact $k$-digit truncated matrix
$Q^*_k = \sum_{m=1}^k r^{-m} M_m$. -/
noncomputable def expectedUniformTruncatedQRecovery {n : ℕ} (r k : ℕ) {D : Type*}
    [Fintype D] [Nonempty D] (S₀ : Matrix (Fin n) (Fin n) SignType) (digitVal : D → ℝ) : ℝ :=
  (∑ ω : PrivacyTrial n k D,
      (posteriorTruncatedQPMF r S₀ digitVal (trialSentMatrices S₀ digitVal ω)
        (reconstructTruncated r (trialDigitMatrices S₀ digitVal ω))).toReal) /
    (Fintype.card (PrivacyTrial n k D) : ℝ)

/-- **Formalization Note 2 (General Strict Inequality for Recovering $Q^*_k$ when $k \ge 2$)**
(`main.tex` §4.1, Theorem 4.1, L285–289):
Even under strictly positive digits (so all sign matrices match $S$) and unknown sign-matrix
labeling $S \sim \mathrm{Unif}(\mathcal{O}(S_0))$, for **every** $n \ge 0$, $k \ge 2$, $r \in
\mathbb{N}$, nonempty positive digit space $D$, and sign pattern $S_0$, the expected probability
of recovering the $k$-digit truncated matrix $Q^*_k$ is **strictly greater** than
$\frac{1}{\alpha^{k-1} k! n!}$, due to digit-matrix collisions (e.g. $M_1 = \dots = M_k$). -/
theorem expectedUniformTruncatedQRecovery_gt_formula {n k r : ℕ} {D : Type*}
    [Fintype D] [Nonempty D] (hk : 2 ≤ k)
    (S₀ : Matrix (Fin n) (Fin n) SignType) {digitVal : D → ℕ}
    (hpos : ∀ d, 0 < digitVal d) (hinj : Function.Injective digitVal) :
    let dv : D → ℝ := fun d ↦ (digitVal d : ℝ)
    1 / ((signAutCount S₀ : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n.factorial : ℝ)) <
      expectedUniformTruncatedQRecovery r k S₀ dv := by
  classical
  intro dv
  have hk0 : 0 < k := by omega
  have hposR : ∀ d, 0 < dv d := fun d ↦ Nat.cast_pos.mpr (hpos d)
  have hinjR : Function.Injective dv := fun a b h ↦ hinj (Nat.cast_injective h)
  let den : ℝ := (signAutCount S₀ : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (n.factorial : ℝ)
  have hden_pos : 0 < den := by
    have hα : (0 : ℝ) < signAutCount S₀ := Nat.cast_pos.mpr (signAutCount_pos S₀)
    have hkf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hnf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  have hge : ∀ ω : PrivacyTrial n k D,
      1 / den ≤
        (posteriorTruncatedQPMF r S₀ dv (trialSentMatrices S₀ dv ω)
          (reconstructTruncated r (trialDigitMatrices S₀ dv ω))).toReal := by
    intro ω
    have hle_enn :
        posteriorDigitMatricesPMF S₀ dv (trialSentMatrices S₀ dv ω)
            (trialDigitMatrices S₀ dv ω) ≤
          posteriorTruncatedQPMF r S₀ dv (trialSentMatrices S₀ dv ω)
            (reconstructTruncated r (trialDigitMatrices S₀ dv ω)) := by
      rw [posteriorTruncatedQPMF_eq]
      exact Cslib.Probability.PMF.le_map_apply _ _ _
    have hle_real :
        (posteriorDigitMatricesPMF S₀ dv (trialSentMatrices S₀ dv ω)
            (trialDigitMatrices S₀ dv ω)).toReal ≤
          (posteriorTruncatedQPMF r S₀ dv (trialSentMatrices S₀ dv ω)
            (reconstructTruncated r (trialDigitMatrices S₀ dv ω))).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn
    rw [posterior_digitMatrices_apply hk0 S₀ hposR hinjR ω] at hle_real
    refine le_trans ?_ hle_real
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    have h1 : 1 ≤ orbitOrderSymCount (trialDigitMatrices S₀ dv ω) *
        ∏ m : Fin k, signAutCount (trialDigitMatrices S₀ dv ω m) :=
      Nat.mul_pos (one_le_orbitOrderSymCount _)
        (Finset.prod_pos fun m _ ↦ signAutCount_pos _)
    exact_mod_cast h1
  obtain ⟨d₀⟩ := ‹Nonempty D›
  let ωc : PrivacyTrial n k D := ⟨1, fun _ _ _ ↦ d₀, 1, fun _ ↦ 1⟩
  have hstrict :
      1 / den <
        (posteriorTruncatedQPMF r S₀ dv (trialSentMatrices S₀ dv ωc)
          (reconstructTruncated r (trialDigitMatrices S₀ dv ωc))).toReal := by
    have hle_real :
        (posteriorDigitMatricesPMF S₀ dv (trialSentMatrices S₀ dv ωc)
            (trialDigitMatrices S₀ dv ωc)).toReal ≤
          (posteriorTruncatedQPMF r S₀ dv (trialSentMatrices S₀ dv ωc)
            (reconstructTruncated r (trialDigitMatrices S₀ dv ωc))).toReal := by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      rw [posteriorTruncatedQPMF_eq]
      exact Cslib.Probability.PMF.le_map_apply _ _ _
    rw [posterior_digitMatrices_apply hk0 S₀ hposR hinjR ωc] at hle_real
    refine lt_of_lt_of_le ?_ hle_real
    refine div_lt_div_of_pos_right ?_ hden_pos
    have horb : orbitOrderSymCount (trialDigitMatrices S₀ dv ωc) = k.factorial := by
      rw [orbitOrderSymCount, Nat.card_eq_fintype_card]
      have hbi :
          {ρ' : Equiv.Perm (Fin k) //
            ∀ m : Fin k, ∃ γ : Equiv.Perm (Fin n),
              permuteMatrix γ (trialDigitMatrices S₀ dv ωc (ρ' m)) =
                trialDigitMatrices S₀ dv ωc m} ≃ Equiv.Perm (Fin k) :=
        { toFun := Subtype.val
          invFun := fun ρ' ↦ ⟨ρ', fun m ↦ ⟨1, by
            rw [permuteMatrix_one]
            ext i j
            simp [trialDigitMatrices_apply, ωc]⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr hbi, Fintype.card_perm, Fintype.card_fin]
    have hkf : 2 ≤ k.factorial := by
      have h2 := Nat.factorial_le hk
      simpa using h2
    have hprod : 1 ≤ ∏ m : Fin k, signAutCount (trialDigitMatrices S₀ dv ωc m) :=
      Finset.prod_pos fun m _ ↦ signAutCount_pos _
    have hnum : 2 ≤ orbitOrderSymCount (trialDigitMatrices S₀ dv ωc) *
        ∏ m : Fin k, signAutCount (trialDigitMatrices S₀ dv ωc m) := by
      rw [horb]
      exact Nat.le_trans hkf (Nat.le_mul_of_pos_right _ hprod)
    have hnumR : (2 : ℝ) ≤ ((orbitOrderSymCount (trialDigitMatrices S₀ dv ωc) *
        ∏ m : Fin k, signAutCount (trialDigitMatrices S₀ dv ωc m) : ℕ) : ℝ) := by
      exact_mod_cast hnum
    linarith
  rw [expectedUniformTruncatedQRecovery]
  have hNpos : (0 : ℝ) < Fintype.card (PrivacyTrial n k D) :=
    Nat.cast_pos.mpr Fintype.card_pos
  change 1 / den < _
  rw [lt_div_iff₀ hNpos]
  have hsum_lt :
      ∑ _ω : PrivacyTrial n k D, (1 / den) <
        ∑ ω : PrivacyTrial n k D,
          (posteriorTruncatedQPMF r S₀ dv (trialSentMatrices S₀ dv ω)
            (reconstructTruncated r (trialDigitMatrices S₀ dv ω))).toReal :=
    Finset.sum_lt_sum (fun ω _ ↦ hge ω) ⟨ωc, Finset.mem_univ _, hstrict⟩
  have hconst : ∑ _ω : PrivacyTrial n k D, (1 / den) =
      (1 / den) * (Fintype.card (PrivacyTrial n k D) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  linarith

/-- Exact rational computation on $n = 1, k = 2, r = 3, D = \{1, 2\}, S_0 = (+1)$:
the expected $Q^*_2$-recovery probability is exactly $\frac{3}{4} > \frac{1}{2} =
\frac{1}{\alpha^{k-1} k! n!}$. -/
theorem counterexample_matrixRecovery_n1_k2 :
    let S₀ : Matrix (Fin 1) (Fin 1) SignType := Matrix.of fun _ _ ↦ 1
    let dv : Fin 2 → ℝ := fun d ↦ ((d.val + 1 : ℕ) : ℝ)
    expectedUniformTruncatedQRecovery 3 2 S₀ dv = 3 / 4 ∧
    1 / ((signAutCount S₀ : ℝ) ^ (2 - 1) * ((2 : ℕ).factorial : ℝ) *
      ((1 : ℕ).factorial : ℝ)) = 1 / 2 := by
  classical
  intro S₀ dv
  have hAutS : signAutCount S₀ = 1 := by
    rw [signAutCount_eq_filter_card]
    have hall : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) ↦ permuteMatrix σ S₀ = S₀) =
        Finset.univ := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hform : 1 / ((signAutCount S₀ : ℝ) ^ (2 - 1) * ((2 : ℕ).factorial : ℝ) *
      ((1 : ℕ).factorial : ℝ)) = 1 / 2 := by
    rw [hAutS]
    norm_num [Nat.factorial]
  refine ⟨?_, hform⟩
  have hposNat : ∀ d : Fin 2, 0 < d.val + 1 := fun _ ↦ Nat.succ_pos _
  have hltNat : ∀ d : Fin 2, d.val + 1 < 3 := fun d ↦ Nat.succ_lt_succ d.isLt
  have hinjNat : Function.Injective (fun d : Fin 2 ↦ d.val + 1) :=
    fun a b h ↦ Fin.ext (Nat.succ.inj h)
  have hposR : ∀ d : Fin 2, 0 < dv d := fun d ↦ Nat.cast_pos.mpr (hposNat d)
  have hinjR : Function.Injective dv := fun a b h ↦ hinjNat (Nat.cast_injective h)
  have hpoint : ∀ ω : PrivacyTrial 1 2 (Fin 2),
      (posteriorTruncatedQPMF 3 S₀ dv (trialSentMatrices S₀ dv ω)
        (reconstructTruncated 3 (trialDigitMatrices S₀ dv ω))).toReal =
        if ω.magnitudes 0 0 0 = ω.magnitudes 1 0 0 then 1 else 1 / 2 := by
    intro ω
    have hmapEq :
        posteriorTruncatedQPMF 3 S₀ dv (trialSentMatrices S₀ dv ω)
            (reconstructTruncated 3 (trialDigitMatrices S₀ dv ω)) =
          posteriorDigitMatricesPMF S₀ dv (trialSentMatrices S₀ dv ω)
            (trialDigitMatrices S₀ dv ω) := by
      rw [posteriorTruncatedQPMF_eq]
      refine pmf_map_apply_eq_of_unique_preimage _ (reconstructTruncated 3)
        (trialDigitMatrices S₀ dv ω) fun M hsuppM hEq ↦ ?_
      rw [posteriorDigitMatricesPMF_eq_map S₀ dv ⟨ω, rfl⟩] at hsuppM
      rcases posterior_recoveryKey_eq_uniform (by omega : 0 < 2) S₀ hposR hinjR ⟨ω, rfl⟩
        with ⟨hne, hpost⟩
      rw [hpost, PMF.mem_support_map_iff] at hsuppM
      rcases hsuppM with ⟨key, -, rfl⟩
      have hValidM : ∀ i j, ∃ (s : SignType) (d : Fin 2 → ℕ),
          (∀ m, d m < 3) ∧ ∀ m, applyRecoveryKey (trialSentMatrices S₀ dv ω) key m i j =
            (s : ℝ) * (d m : ℝ) := fun i j ↦
        ⟨1, fun m ↦ (ω.magnitudes (ω.orderPerm (key.1.symm m)) 0 0).val + 1,
          fun m ↦ hltNat _, fun m ↦ by
            have hi : i = 0 := Fin.eq_zero i
            have hj : j = 0 := Fin.eq_zero j
            subst hi; subst hj
            simp [applyRecoveryKey_apply, trialSentMatrices_eq, sendMatrices_apply,
              trialDigitMatrices_apply, trialSignMatrix_eq, S₀, dv, Fin.eq_zero]⟩
      have hValid0 : ∀ i j, ∃ (s : SignType) (d : Fin 2 → ℕ),
          (∀ m, d m < 3) ∧ ∀ m, trialDigitMatrices S₀ dv ω m i j = (s : ℝ) * (d m : ℝ) :=
        fun i j ↦ ⟨1, fun m ↦ (ω.magnitudes m 0 0).val + 1, fun m ↦ hltNat _, fun m ↦ by
          have hi : i = 0 := Fin.eq_zero i
          have hj : j = 0 := Fin.eq_zero j
          subst hi; subst hj
          simp [trialDigitMatrices_apply, trialSignMatrix_eq, S₀, dv]⟩
      exact reconstructTruncated_injective (by omega : 2 ≤ 3) hValidM hValid0 hEq
    rw [hmapEq, posterior_digitMatrices_apply (by omega : 0 < 2) S₀ hposR hinjR ω, hAutS]
    have hAut1 : ∀ m : Fin 2, signAutCount (trialDigitMatrices S₀ dv ω m) = 1 := by
      intro m
      rw [signAutCount_eq_filter_card]
      have hall : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) ↦
          permuteMatrix σ (trialDigitMatrices S₀ dv ω m) = trialDigitMatrices S₀ dv ω m) =
            Finset.univ := by
        ext σ; simp [Subsingleton.elim σ 1]
      rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rfl
    have horb : orbitOrderSymCount (trialDigitMatrices S₀ dv ω) =
        if ω.magnitudes 0 0 0 = ω.magnitudes 1 0 0 then 2 else 1 := by
      rw [orbitOrderSymCount, Nat.card_eq_fintype_card]
      by_cases heq : ω.magnitudes 0 0 0 = ω.magnitudes 1 0 0
      · rw [ite_eq_left heq]
        have hbi :
            {ρ' : Equiv.Perm (Fin 2) //
              ∀ m : Fin 2, ∃ γ : Equiv.Perm (Fin 1),
                permuteMatrix γ (trialDigitMatrices S₀ dv ω (ρ' m)) =
                  trialDigitMatrices S₀ dv ω m} ≃ Equiv.Perm (Fin 2) :=
          { toFun := Subtype.val
            invFun := fun ρ' ↦ ⟨ρ', fun m ↦ ⟨1, by
              rw [permuteMatrix_one]
              ext i j
              have hi : i = 0 := Fin.eq_zero i
              have hj : j = 0 := Fin.eq_zero j
              subst hi; subst hj
              have hmag : ω.magnitudes (ρ' m) 0 0 = ω.magnitudes m 0 0 := by
                rcases fin2_eq_zero_or_one (ρ' m) with h1 | h1 <;>
                  rcases fin2_eq_zero_or_one m with h2 | h2
                · rw [h1, h2]
                · rw [h1, h2]; exact heq
                · rw [h1, h2]; exact heq.symm
                · rw [h1, h2]
              simp [trialDigitMatrices_apply, hmag]⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr hbi, Fintype.card_perm, Fintype.card_fin]
        rfl
      · rw [ite_eq_right heq]
        let _ : Unique {ρ' : Equiv.Perm (Fin 2) //
            ∀ m : Fin 2, ∃ γ : Equiv.Perm (Fin 1),
              permuteMatrix γ (trialDigitMatrices S₀ dv ω (ρ' m)) =
                trialDigitMatrices S₀ dv ω m} :=
          { default := ⟨1, fun m ↦ ⟨1, permuteMatrix_one _⟩⟩
            uniq := fun ⟨ρ', h⟩ ↦ by
              apply Subtype.ext
              rcases h 0 with ⟨γ, hγ⟩
              have h00 := congrFun (congrFun hγ 0) 0
              rw [permuteMatrix_apply, Subsingleton.elim γ 1, Equiv.Perm.one_apply,
                trialDigitMatrices_apply, trialDigitMatrices_apply] at h00
              simp only [trialSignMatrix_eq, permuteMatrix_apply, S₀, Matrix.of_apply,
                SignType.coe_one, one_mul] at h00
              have hmag := hinjR h00
              have hρ0 : ρ' 0 = 0 := by
                rcases fin2_eq_zero_or_one (ρ' 0) with h0 | h1
                · exact h0
                · rw [h1] at hmag; exact absurd hmag.symm heq
              have hρ1 : ρ' 1 = 1 := by
                rcases fin2_eq_zero_or_one (ρ' 1) with h0 | h1
                · exact absurd (ρ'.injective (h0.trans hρ0.symm)) (by decide)
                · exact h1
              ext m
              fin_cases m <;> simp [hρ0, hρ1] }
        exact Fintype.card_unique
    simp only [hAut1, Finset.prod_const_one, mul_one, horb]
    split_ifs <;> norm_num [Nat.factorial]
  rw [expectedUniformTruncatedQRecovery]
  simp only [hpoint]
  let eTrial : PrivacyTrial 1 2 (Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun ω ↦ (ω.magnitudes 0 0 0, ω.magnitudes 1 0 0, ω.orderPerm 0)
      invFun := fun p ↦
        ⟨1, fun m ↦ Matrix.of fun _ _ ↦ if m = 0 then p.1 else p.2.1,
          if p.2.2 = 0 then 1 else Equiv.swap 0 1, fun _ ↦ 1⟩
      left_inv := fun ω ↦ by
        rcases ω with ⟨a, A, σ', σ⟩
        refine PrivacyTrial.ext (Subsingleton.elim _ _) ?_ ?_ ?_
        · funext m i j
          have hi : i = 0 := Fin.eq_zero i
          have hj : j = 0 := Fin.eq_zero j
          subst hi; subst hj
          fin_cases m <;> rfl
        · rcases fin2_eq_zero_or_one (σ' 0) with h0 | h1
          · simp only [h0, ↓reduceIte]
            have h1' : σ' 1 = 1 := by
              rcases fin2_eq_zero_or_one (σ' 1) with h10 | h11
              · exact absurd (σ'.injective (h10.trans h0.symm)) (by decide)
              · exact h11
            ext m
            fin_cases m <;> simp [h0, h1']
          · simp only [h1, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
            have h1' : σ' 1 = 0 := by
              rcases fin2_eq_zero_or_one (σ' 1) with h10 | h11
              · exact h10
              · exact absurd (σ'.injective (h11.trans h1.symm)) (by decide)
            ext m
            fin_cases m <;> simp [h1, h1']
        · funext m
          exact Subsingleton.elim _ _
      right_inv := fun ⟨_, _, b⟩ ↦ by
        fin_cases b <;> rfl }
  have hsumEq :
      (∑ ω : PrivacyTrial 1 2 (Fin 2),
          if ω.magnitudes 0 0 0 = ω.magnitudes 1 0 0 then (1 : ℝ) else 1 / 2) = 6 := by
    rw [← Equiv.sum_comp eTrial.symm]
    have hval : ∀ p : Fin 2 × Fin 2 × Fin 2,
        (if (eTrial.symm p).magnitudes 0 0 0 = (eTrial.symm p).magnitudes 1 0 0 then (1 : ℝ)
          else 1 / 2) =
          if p.1 = p.2.1 then (1 : ℝ) else 1 / 2 := by
      intro ⟨_, _, _⟩; rfl
    simp_rw [hval, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    norm_num
  have hcardEq : Fintype.card (PrivacyTrial 1 2 (Fin 2)) = 8 := by
    rw [Fintype.card_congr eTrial]
    simp only [Fintype.card_prod, Fintype.card_fin]
  rw [hsumEq, hcardEq]
  norm_num

/-- **Formalization Note 3 (Known Sign Matrix Reduces Candidate Keys to $\alpha^k k!$)**
(`main.tex` §4.1, L285–305):
If the sign matrix $S_0$ of $Q$ is fixed and known to the server, the set of recovery keys mapping
every received sign matrix to $S_0$ specifically has exact cardinality $\alpha^k k!$ (missing the
$n! / \alpha$ orbit factor of $\alpha^{k-1} k! n!$). -/
theorem card_knownSignRecoveryKeys {n k : ℕ} {α : Type*} [DecidableEq α]
    (S₀ : Matrix (Fin n) (Fin n) α) (σ' : Equiv.Perm (Fin k)) (σ : Fin k → Equiv.Perm (Fin n)) :
    let SRecv := sendMatrices σ' σ (fun _ ↦ S₀)
    (Finset.univ.filter fun key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) ↦
        ∀ j : Fin k, permuteMatrix (key.2 j) (SRecv j) = S₀).card =
      signAutCount S₀ ^ k * k.factorial := by
  classical
  intro SRecv
  let target :=
    Equiv.Perm (Fin k) × (∀ j : Fin k, {τ : Equiv.Perm (Fin n) // permuteMatrix τ (SRecv j) = S₀})
  let e1 :
      {key // key ∈ Finset.univ.filter fun key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) ↦
          ∀ j : Fin k, permuteMatrix (key.2 j) (SRecv j) = S₀} ≃
        {key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) //
          ∀ j : Fin k, permuteMatrix (key.2 j) (SRecv j) = S₀} :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 :
      {key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) //
          ∀ j : Fin k, permuteMatrix (key.2 j) (SRecv j) = S₀} ≃ target :=
    { toFun := fun ⟨⟨τ', τ⟩, h⟩ ↦ (τ', fun j ↦ ⟨τ j, h j⟩)
      invFun := fun ⟨τ', f⟩ ↦ ⟨(τ', fun j ↦ (f j).1), fun j ↦ (f j).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard :
      (Finset.univ.filter fun key : Equiv.Perm (Fin k) × (Fin k → Equiv.Perm (Fin n)) ↦
          ∀ j : Fin k, permuteMatrix (key.2 j) (SRecv j) = S₀).card =
        Fintype.card target := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (e1.trans e2)
  rw [hcard, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  have hfactor : ∀ j : Fin k,
      Fintype.card {τ : Equiv.Perm (Fin n) // permuteMatrix τ (SRecv j) = S₀} =
        signAutCount S₀ := by
    intro j
    have hcoset := card_permuteMatrix_eq_coset (SRecv j) (σ (σ' j))⁻¹
    have hinv : permuteMatrix (σ (σ' j))⁻¹ (SRecv j) = S₀ := by
      simp [SRecv, sendMatrices_apply]
    have haut : signAutCount (SRecv j) = signAutCount S₀ := by
      simpa [SRecv, sendMatrices_apply] using signAutCount_permuteMatrix (σ (σ' j)) S₀
    rw [hinv, haut] at hcoset
    rw [← hcoset, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  simp [hfactor, mul_comm]

/-- Concrete specialization of `card_knownSignRecoveryKeys` on `asymSign2`
($n = 2, k = 1, \alpha = 1$): only $1$ key is consistent with the known sign matrix, strictly less
than $\alpha^{k-1} k! n! = 2$. -/
theorem counterexample_known_signMatrix_n2_k1 (σ' : Equiv.Perm (Fin 1))
    (σ : Fin 1 → Equiv.Perm (Fin 2)) :
    let SRecv := sendMatrices σ' σ (fun _ ↦ asymSign2)
    (Finset.univ.filter fun key : Equiv.Perm (Fin 1) × (Fin 1 → Equiv.Perm (Fin 2)) ↦
        ∀ j : Fin 1, permuteMatrix (key.2 j) (SRecv j) = asymSign2).card = 1 ∧
      (recoveryKeySet SRecv).card = 2 := by
  refine ⟨?_, ?_⟩
  · rw [card_knownSignRecoveryKeys asymSign2 σ' σ, signAutCount_asymSign2]
    norm_num [Nat.factorial]
  · rw [card_recoveryKeySet (by omega : 0 < 1) asymSign2 σ' σ, signAutCount_asymSign2]
    norm_num [Nat.factorial]

end NonVacuityAndFormalizationNotes

end Papers.arxiv_2409_18601
