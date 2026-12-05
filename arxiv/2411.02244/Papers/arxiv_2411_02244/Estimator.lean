module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Lvzhou Li, Jingquan Luo,
   "Tolerant Quantum Junta Testing", arXiv:2411.02244, https://arxiv.org/abs/2411.02244.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02244.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2411_02244.PauliInfluence
import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_02244.IntersectingFamilies
import Papers.arxiv_2411_02244.RhoInfluence

/-!
# Quantum Influence Estimator & `ρ`-Subset Influence Estimator (`arXiv:2411.02244`, Section 4.2)

This module formalizes Algorithms 1 and 2 and Lemmas `lemma:influence estimator` and
`lemma:rho-bound` from Section 4.2 of `arXiv:2411.02244`:

## Main definitions

* `bellTransform₁`, `partialBellMatrix`, `partialBellUnitary`: single-qubit and subset Bell-basis
  unitary transformations on `2n` qubits (`S ∪ S̃`).
* `influenceEstimatorPost`, `influenceEstimatorState`, `influenceEstimatorPMF`,
  `influenceEstimatorTester`: Algorithm 2 (`algorithm:influence estimator`, single-query CJ-state
  Bell-basis influence estimator).
* `rhoEstimatorQueries`, `rhoEstimatorSamplePMF`, `rhoEstimatorPMF`, `rhoInfluenceEstimate`:
  Algorithm 1 (`algorithm:rho influence estimator`).

## Main results

* `influenceEstimatorPMF_true_toReal`, `influenceEstimatorPMF_eq_bernoulli`,
  `lemma_influence_estimator` (`main.tex` Lemma `lemma:influence estimator`,
  Chen–Nadimpalli–Yuen 2023 Lemma 3.1): Algorithm 2 outputs `1` (`true`) with exact probability
  `Inf_U[S]`.
* `lemma_rho_bound` (`main.tex` Lemma `lemma:rho-bound`, repaired with `0 ≤ v_S^ρ`): simultaneous
  high-probability concentration (`≥ 1 - 3 / l^{5k}`) of `v_S^ρ` across all `S ⊆ [l]` of size
  `l - k`.
* `rhoInfluenceEstimate_eq_zero_of_one`: counterexample showing `v_S^ρ = 0` deterministically
  for `U = I`, refuting the literal strict lower bound `0 < v_S^ρ` in `main.tex:524`.
-/

public section

namespace Papers.arxiv_2411_02244

open Finset Matrix Cslib.Quantum Cslib.Probability.PMF
open scoped ENNReal Kronecker

/-! ### 1. Bell-Basis Unitary Transformations and Algorithm 2 (`algorithm:influence estimator`) -/

/-- Bijection between two-bit Bell-basis labels `Bool × Bool` and single-qubit Pauli indices
`Fin 4`, sending `(false, false)` (EPR pair `|Φ⁺⟩`) to `0` (`I`). -/
def pairToPauli : Bool × Bool → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

/-- Inverse of `pairToPauli`. -/
def pauliToPair : Fin 4 → Bool × Bool
  | ⟨0, _⟩ => (false, false)
  | ⟨1, _⟩ => (false, true)
  | ⟨2, _⟩ => (true, false)
  | ⟨3, _⟩ => (true, true)

/-- Equivalence `Bool × Bool ≃ Fin 4` realized by `pairToPauli`. -/
def pairToPauliEquiv : Bool × Bool ≃ Fin 4 where
  toFun := pairToPauli
  invFun := pauliToPair
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv a := by
    rcases a with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, hn => omega

/-- `pairToPauli p = 0` iff `p = (false, false)` (corresponding to `|EPR⟩`). -/
theorem pairToPauli_eq_zero_iff (p : Bool × Bool) :
    pairToPauli p = 0 ↔ p.1 = false ∧ p.2 = false := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- Single-qubit Bell-basis measurement unitary `B₁` on two qubits (`Bool × Bool`), whose row
`p` is `⟨Φ_p| = ⟨Φ⁺| (σ_{pairToPauli p} ⊗ I)` so that `(B₁ |Φ_p⟩) = |p⟩`. -/
noncomputable def bellTransform₁ : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliMatrix (pairToPauli p) q.2 q.1

/-- Entry formula for `bellTransform₁`. -/
theorem bellTransform₁_apply (p q : Bool × Bool) :
    bellTransform₁ p q =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliMatrix (pairToPauli p) q.2 q.1 := by rfl

/-- Single-qubit Pauli completeness identity for unitarity of `bellTransform₁`. -/
private lemma sum_pauli_pair_completeness (p r : Bool × Bool) :
    ∑ q : Bool × Bool,
      star (pauliMatrix (pairToPauli q) p.2 p.1) * pauliMatrix (pairToPauli q) r.2 r.1 =
      if p = r then (2 : ℂ) else 0 := by
  rcases p with ⟨p1, p2⟩
  rcases r with ⟨r1, r2⟩
  rw [Fintype.sum_prod_type]
  cases p1 <;> cases p2 <;> cases r1 <;> cases r2 <;>
    simp [pairToPauli, pauliMatrix_zero, pauliMatrix_one, pauliMatrix_two,
      pauliMatrix_three, pauliY_apply, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply] <;>
    ring

/-- `bellTransform₁` is a `4 × 4` unitary matrix. -/
theorem bellTransform₁_mem_unitaryGroup :
    bellTransform₁ ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext p r
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hc : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  calc ∑ q : Bool × Bool, bellTransform₁ᴴ p q * bellTransform₁ q r
      = ∑ q : Bool × Bool,
          (star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (star (pauliMatrix (pairToPauli q) p.2 p.1) *
              pauliMatrix (pairToPauli q) r.2 r.1) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Matrix.conjTranspose_apply, bellTransform₁_apply, bellTransform₁_apply, star_mul']
          ring
    _ = (2 : ℂ)⁻¹ * ∑ q : Bool × Bool,
          star (pauliMatrix (pairToPauli q) p.2 p.1) * pauliMatrix (pairToPauli q) r.2 r.1 := by
          rw [hc, ← Finset.mul_sum]
    _ = (2 : ℂ)⁻¹ * (if p = r then (2 : ℂ) else 0) := by rw [sum_pauli_pair_completeness]
    _ = if p = r then 1 else 0 := by
          split_ifs
          · exact inv_mul_cancel₀ (by norm_num)
          · exact mul_zero _

/-- The `2n`-qubit unitary applying `bellTransform₁` to each EPR pair `(i, ĩ)` for `i ∈ S`
and the identity to all complementary pairs `i ∉ S` (`main.tex` Algorithm 2, Step 2). -/
noncomputable def partialBellMatrix {n : ℕ} (S : Finset (Fin n)) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q =>
    ∏ i : Fin n,
      if i ∈ S then bellTransform₁ (p.1 i, p.2 i) (q.1 i, q.2 i)
      else (if (p.1 i, p.2 i) = (q.1 i, q.2 i) then 1 else 0)

/-- Entry formula for `partialBellMatrix`. -/
theorem partialBellMatrix_apply {n : ℕ} (S : Finset (Fin n))
    (p q : (Fin n → Bool) × (Fin n → Bool)) :
    partialBellMatrix S p q =
      ∏ i : Fin n,
        if i ∈ S then bellTransform₁ (p.1 i, p.2 i) (q.1 i, q.2 i)
        else (if (p.1 i, p.2 i) = (q.1 i, q.2 i) then 1 else 0) := by rfl

/-- Canonical pairing equivalence `((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool)`. -/
private def pairFnEquiv (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv f := by funext i; rfl

/-- `partialBellMatrix S` is unitary for every subset `S ⊆ [n]`. -/
theorem partialBellMatrix_mem_unitaryGroup {n : ℕ} (S : Finset (Fin n)) :
    partialBellMatrix S ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hB1 := (Matrix.mem_unitaryGroup_iff').mp bellTransform₁_mem_unitaryGroup
  ext p r
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  let factor (i : Fin n) (a b : Bool × Bool) : ℂ :=
    if i ∈ S then bellTransform₁ a b else (if a = b then 1 else 0)
  have hre : (∑ q : (Fin n → Bool) × (Fin n → Bool),
        (partialBellMatrix S)ᴴ p q * partialBellMatrix S q r) =
      ∑ f : Fin n → Bool × Bool,
        ∏ i : Fin n, star (factor i (f i) (p.1 i, p.2 i)) * factor i (f i) (r.1 i, r.2 i) := by
    refine Fintype.sum_equiv (pairFnEquiv n) _ _ fun q => ?_
    rw [Matrix.conjTranspose_apply, partialBellMatrix_apply, partialBellMatrix_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rfl
  rw [hre, ← Fintype.prod_sum (fun i a =>
    star (factor i a (p.1 i, p.2 i)) * factor i a (r.1 i, r.2 i))]
  have hcoord : ∀ i : Fin n,
      (∑ a : Bool × Bool,
          star (factor i a (p.1 i, p.2 i)) * factor i a (r.1 i, r.2 i)) =
        if (p.1 i, p.2 i) = (r.1 i, r.2 i) then (1 : ℂ) else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [factor, hi, ↓reduceIte]
      have h := congrFun (congrFun hB1 (p.1 i, p.2 i)) (r.1 i, r.2 i)
      simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] using h
    · simp only [factor, hi, ↓reduceIte]
      rw [Finset.sum_eq_single (p.1 i, p.2 i)]
      · simp
      · intro a _ hap
        simp [hap]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcoord]
  by_cases hpr : p = r
  · subst hpr; simp
  · simp only [hpr, ↓reduceIte]
    have hex : ∃ i : Fin n, (p.1 i, p.2 i) ≠ (r.1 i, r.2 i) := by
      by_contra hall
      push Not at hall
      apply hpr
      rcases p with ⟨p1, p2⟩
      rcases r with ⟨r1, r2⟩
      ext i
      · exact congrArg Prod.fst (hall i)
      · exact congrArg Prod.snd (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Bundled unitary `partialBellMatrix S` in `Matrix.unitaryGroup`. -/
noncomputable def partialBellUnitary {n : ℕ} (S : Finset (Fin n)) :
    Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  ⟨partialBellMatrix S, partialBellMatrix_mem_unitaryGroup S⟩

/-- Underlying matrix of `partialBellUnitary S`. -/
theorem partialBellUnitary_val {n : ℕ} (S : Finset (Fin n)) :
    (partialBellUnitary S : Matrix _ _ ℂ) = partialBellMatrix S := by rfl

/-- Classical post-processing of Algorithm 2 (`main.tex:574-577`): returns `false` (`0`) if
every measured pair `(i, ĩ)` for `i ∈ S` collapsed to `|EPR⟩` (label `(false, false)`),
and `true` (`1`) otherwise. -/
def influenceEstimatorPost {n : ℕ} (S : Finset (Fin n))
    (out : (Fin n → Bool) × (Fin n → Bool)) : Bool :=
  decide (∃ i ∈ S, out.1 i ≠ false ∨ out.2 i ≠ false)

/-- Characterization of `influenceEstimatorPost S out = true`. -/
theorem influenceEstimatorPost_eq_true_iff {n : ℕ} (S : Finset (Fin n))
    (out : (Fin n → Bool) × (Fin n → Bool)) :
    influenceEstimatorPost S out = true ↔ ∃ i ∈ S, out.1 i ≠ false ∨ out.2 i ≠ false := by
  simp [influenceEstimatorPost]

/-- Pre-measurement state of Algorithm 2: apply `partialBellUnitary S` to the CJ state
`|v(U)⟩ = (U ⊗ I) |Φ_{2^n}⟩`. -/
noncomputable def influenceEstimatorState {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  Matrix.toEuclideanLin
    ((partialBellUnitary S).1 * (U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
    (Cslib.Quantum.maxEntangled (Fin n → Bool))

/-- Linear-operator formula for `influenceEstimatorState`. -/
theorem influenceEstimatorState_eq {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    influenceEstimatorState U S =
      Matrix.toEuclideanLin
        ((partialBellUnitary S).1 * (U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
        (Cslib.Quantum.maxEntangled (Fin n → Bool)) := by rfl

/-- `influenceEstimatorState U S` has unit norm. -/
theorem norm_influenceEstimatorState {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    ‖influenceEstimatorState U S‖ = 1 := by
  rw [influenceEstimatorState_eq]
  have hM : (partialBellUnitary S).1 * (U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ∈
      Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
    (Matrix.unitaryGroup _ ℂ).mul_mem (partialBellUnitary S).2 (kronecker_one_mem_unitaryGroup U)
  exact norm_toEuclideanLin_of_mem_unitaryGroup hM (Cslib.Quantum.norm_maxEntangled)

/-- Output distribution `PMF Bool` of Algorithm 2 (`algorithm:influence estimator`,
`main.tex:562-579`). -/
noncomputable def influenceEstimatorPMF {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) : PMF Bool :=
  (Cslib.Quantum.measure (influenceEstimatorState U S) (norm_influenceEstimatorState U S)).map
    (influenceEstimatorPost S)

/-- Map formula for `influenceEstimatorPMF`. -/
theorem influenceEstimatorPMF_eq {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    influenceEstimatorPMF U S =
      (Cslib.Quantum.measure (influenceEstimatorState U S) (norm_influenceEstimatorState U S)).map
        (influenceEstimatorPost S) := by rfl

/-- Algorithm 2 packaged as a 1-query `NonAdaptiveUnitaryTester n`. -/
noncomputable def influenceEstimatorTester {n : ℕ} (S : Finset (Fin n)) :
    NonAdaptiveUnitaryTester n where
  Seed := Unit
  fintypeSeed := inferInstance
  decEqSeed := inferInstance
  queries := 1
  seedDist := PMF.pure ()
  prepState _ _ := Cslib.Quantum.maxEntangled (Fin n → Bool)
  prepState_norm _ _ := Cslib.Quantum.norm_maxEntangled
  measUnitary _ _ := partialBellUnitary S
  postprocess _ out := influenceEstimatorPost S (out 0)

/-- Running `influenceEstimatorTester S` produces `influenceEstimatorPMF U S`. -/
theorem influenceEstimatorTester_run {n : ℕ} (S : Finset (Fin n))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (influenceEstimatorTester S).run U = influenceEstimatorPMF U S := by
  have hq0 : (influenceEstimatorTester S).queryState U () (0 : Fin 1) =
      influenceEstimatorState U S :=
    (NonAdaptiveUnitaryTester.queryState_eq (influenceEstimatorTester S) U () (0 : Fin 1)).trans
      (influenceEstimatorState_eq U S).symm
  rw [NonAdaptiveUnitaryTester.run_eq, influenceEstimatorPMF_eq]
  change (PMF.pure ()).bind (fun _ : Unit =>
      (Cslib.Probability.PMF.pi fun i : Fin 1 =>
        Cslib.Quantum.measure ((influenceEstimatorTester S).queryState U () i)
          ((influenceEstimatorTester S).norm_queryState U () i)).map
        (fun out => influenceEstimatorPost S (out 0))) = _
  rw [PMF.pure_bind]
  have hpi : (Cslib.Probability.PMF.pi fun i : Fin 1 =>
        Cslib.Quantum.measure ((influenceEstimatorTester S).queryState U () i)
          ((influenceEstimatorTester S).norm_queryState U () i)).map (fun out => out 0) =
      Cslib.Quantum.measure (influenceEstimatorState U S) (norm_influenceEstimatorState U S) := by
    rw [Cslib.Probability.PMF.pi_map_eval]
    ext x
    simp only [Cslib.Quantum.measure_apply]
    congr 3
    exact congrArg (fun v => v.ofLp x) hq0
  rw [← hpi, PMF.map_comp]
  rfl

/-! ### 2. Proof of `lemma:influence estimator` (`main.tex:556-559`) -/

/-- Factoring full Bell transform into `Sᶜ` followed by `S`:
`partialBellMatrix univ = partialBellMatrix Sᶜ * partialBellMatrix S`. -/
private lemma partialBellMatrix_univ_eq_mul {n : ℕ} (S : Finset (Fin n)) :
    partialBellMatrix Finset.univ = partialBellMatrix Sᶜ * partialBellMatrix S := by
  ext p r
  rw [Matrix.mul_apply, partialBellMatrix_apply]
  let f1 (i : Fin n) (a b : Bool × Bool) : ℂ :=
    if i ∈ Sᶜ then bellTransform₁ a b else (if a = b then 1 else 0)
  let f2 (i : Fin n) (a b : Bool × Bool) : ℂ :=
    if i ∈ S then bellTransform₁ a b else (if a = b then 1 else 0)
  have hre : (∑ q : (Fin n → Bool) × (Fin n → Bool),
        partialBellMatrix Sᶜ p q * partialBellMatrix S q r) =
      ∑ g : Fin n → Bool × Bool,
        ∏ i : Fin n, f1 i (p.1 i, p.2 i) (g i) * f2 i (g i) (r.1 i, r.2 i) := by
    refine Fintype.sum_equiv (pairFnEquiv n) _ _ fun q => ?_
    rw [partialBellMatrix_apply, partialBellMatrix_apply, ← Finset.prod_mul_distrib]
    rfl
  rw [hre, ← Fintype.prod_sum (fun i a => f1 i (p.1 i, p.2 i) a * f2 i a (r.1 i, r.2 i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hi : i ∈ S
  · have hic : i ∉ Sᶜ := by simp [hi]
    simp only [f1, f2, hi, hic, ↓reduceIte]
    rw [Finset.sum_eq_single (p.1 i, p.2 i)]
    · simp
    · intro a _ hap; simp [Ne.symm hap]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hic : i ∈ Sᶜ := by simp [hi]
    simp only [f1, f2, hi, hic, ↓reduceIte]
    rw [Finset.sum_eq_single (r.1 i, r.2 i)]
    · simp
    · intro a _ har; simp [har]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Under the full Bell transform on all `n` pairs, the amplitude at `(a, b)` equals the
Pauli coefficient `Û(x)` where `x_i = pairToPauli (a_i, b_i)`. -/
private lemma influenceEstimatorState_univ_ofLp {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (a b : Fin n → Bool) :
    (influenceEstimatorState U Finset.univ).ofLp (a, b) =
      pauliCoeff U.1 (fun i => pairToPauli (a i, b i)) := by
  rw [influenceEstimatorState_eq]
  change (((partialBellUnitary Finset.univ).1 *
      (U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *ᵥ
    (Cslib.Quantum.maxEntangled (Fin n → Bool)).ofLp) (a, b) = _
  rw [← Matrix.mulVec_mulVec]
  have hchoi : ∀ c d : Fin n → Bool,
      ((U.1 ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
        (Cslib.Quantum.maxEntangled (Fin n → Bool)).ofLp) (c, d) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * U.1 c d := by
    intro c d
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single d]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
          Cslib.Quantum.maxEntangled_apply_self, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        push_cast
        ring
      · intro y _ hyd
        simp [Cslib.Quantum.maxEntangled_apply_of_ne (Ne.symm hyd)]
      · intro h; exact absurd (Finset.mem_univ d) h
    · intro x _ hxd
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy
        simp [Matrix.kroneckerMap_apply, Ne.symm hxd]
      · simp [Cslib.Quantum.maxEntangled_apply_of_ne hxy]
    · intro h; exact absurd (Finset.mem_univ d) h
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [hchoi, partialBellUnitary_val, partialBellMatrix_apply, Finset.mem_univ, ↓reduceIte,
    bellTransform₁_apply]
  let x : Fin n → Fin 4 := fun i => pairToPauli (a i, b i)
  have hsqrt_pow : (Real.sqrt 2) ^ n = Real.sqrt (2 ^ n : ℝ) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  have hsqrt_prod : (∏ _i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow, inv_pow,
      hsqrt_pow]
  have hinv_sq : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = ((2 ^ n : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hterm : ∀ c d : Fin n → Bool,
      (∏ i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliMatrix (x i) (d i) (c i)) *
        ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * U.1 c d) =
      ((2 ^ n : ℂ)⁻¹) * (pauliString x d c * U.1 c d) := by
    intro c d
    rw [Finset.prod_mul_distrib, hsqrt_prod, pauliString_apply]
    calc (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (∏ i, pauliMatrix (x i) (d i) (c i)) *
          ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * U.1 c d)
        = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((∏ i, pauliMatrix (x i) (d i) (c i)) * U.1 c d) := by ring
      _ = ((2 ^ n : ℂ)⁻¹) * ((∏ i, pauliMatrix (x i) (d i) (c i)) * U.1 c d) := by rw [hinv_sq]
  have hsum_eq :
      (∑ c : Fin n → Bool, ∑ d : Fin n → Bool,
        (∏ i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliMatrix (x i) (d i) (c i)) *
          ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * U.1 c d)) =
      ((2 ^ n : ℂ)⁻¹) * ∑ c : Fin n → Bool, ∑ d : Fin n → Bool, pauliString x d c * U.1 c d := by
    simp_rw [hterm, ← Finset.mul_sum]
  change (∑ c : Fin n → Bool, ∑ d : Fin n → Bool,
      (∏ i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * pauliMatrix (x i) (d i) (c i)) *
        ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * U.1 c d)) = _
  rw [hsum_eq, pauliCoeff_eq, hsInner_eq_trace, (pauliString_isHermitian x).eq, Matrix.trace,
    Finset.sum_comm]
  congr 1

/-- Measuring only `S ∪ S̃` in the Bell basis gives the exact same distribution of the `S`-pair
outcomes (and hence of `influenceEstimatorPost S`) as measuring all `n` pairs in the Bell basis. -/
private lemma sum_norm_sq_partialBell_eq_univ {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    (∑ out ∈ Finset.univ.filter (fun out => influenceEstimatorPost S out = true),
        ‖(influenceEstimatorState U S).ofLp out‖ ^ 2) =
      ∑ out ∈ Finset.univ.filter (fun out => influenceEstimatorPost S out = true),
        ‖(influenceEstimatorState U Finset.univ).ofLp out‖ ^ 2 := by
  let eSplit : ((Fin n → Bool) × (Fin n → Bool)) ≃
      ({i : Fin n // i ∈ S} → Bool × Bool) × ({i : Fin n // i ∉ S} → Bool × Bool) :=
    (pairFnEquiv n).trans
      (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Bool × Bool))
  let W : Matrix ({i : Fin n // i ∉ S} → Bool × Bool) ({i : Fin n // i ∉ S} → Bool × Bool) ℂ :=
    Matrix.of fun u v => ∏ i : {i : Fin n // i ∉ S}, bellTransform₁ (u i) (v i)
  have hW_unit : W ∈ Matrix.unitaryGroup ({i : Fin n // i ∉ S} → Bool × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hB1 := (Matrix.mem_unitaryGroup_iff').mp bellTransform₁_mem_unitaryGroup
    ext u v
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    simp only [W, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : {i : Fin n // i ∉ S}) (a : Bool × Bool) =>
      star (bellTransform₁ a (u i)) * bellTransform₁ a (v i))]
    have hcoord : ∀ i : {i : Fin n // i ∉ S},
        (∑ a : Bool × Bool, star (bellTransform₁ a (u i)) * bellTransform₁ a (v i)) =
          if u i = v i then (1 : ℂ) else 0 := by
      intro i
      have h := congrFun (congrFun hB1 (u i)) (v i)
      simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] using h
    simp_rw [hcoord]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      have hex : ∃ i : {i : Fin n // i ∉ S}, u i ≠ v i := by
        by_contra hall; push Not at hall; exact huv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  -- Relate `influenceEstimatorState U univ` and `influenceEstimatorState U S` via `W` on `Sᶜ`
  have hφ_eq : influenceEstimatorState U Finset.univ =
      Matrix.toEuclideanLin (partialBellMatrix Sᶜ) (influenceEstimatorState U S) := by
    rw [influenceEstimatorState_eq, influenceEstimatorState_eq, partialBellUnitary_val,
      partialBellUnitary_val, partialBellMatrix_univ_eq_mul, Matrix.mul_assoc]
    change Matrix.toLpLin 2 2 (partialBellMatrix Sᶜ * _) _ =
      Matrix.toLpLin 2 2 (partialBellMatrix Sᶜ) (Matrix.toLpLin 2 2 _ _)
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hslice_norm : ∀ xS : {i : Fin n // i ∈ S} → Bool × Bool,
      (∑ u : {i : Fin n // i ∉ S} → Bool × Bool,
          ‖(influenceEstimatorState U Finset.univ).ofLp (eSplit.symm (xS, u))‖ ^ 2) =
        ∑ v : {i : Fin n // i ∉ S} → Bool × Bool,
          ‖(influenceEstimatorState U S).ofLp (eSplit.symm (xS, v))‖ ^ 2 := by
    intro xS
    let vec : EuclideanSpace ℂ ({i : Fin n // i ∉ S} → Bool × Bool) :=
      WithLp.toLp 2 fun v => (influenceEstimatorState U S).ofLp (eSplit.symm (xS, v))
    have hcoord : ∀ u : {i : Fin n // i ∉ S} → Bool × Bool,
        (influenceEstimatorState U Finset.univ).ofLp (eSplit.symm (xS, u)) =
          (Matrix.toEuclideanLin W vec).ofLp u := by
      intro u
      rw [hφ_eq]
      change (partialBellMatrix Sᶜ *ᵥ (influenceEstimatorState U S).ofLp) (eSplit.symm (xS, u)) =
        (W *ᵥ vec.ofLp) u
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      have hsum := Fintype.sum_equiv eSplit
        (fun q => partialBellMatrix Sᶜ (eSplit.symm (xS, u)) q *
          (influenceEstimatorState U S).ofLp q)
        (fun p => if p.1 = xS then W u p.2 * vec.ofLp p.2 else 0) (by
          intro q
          rw [partialBellMatrix_apply]
          have hq_eq : eSplit.symm (eSplit q) = q := eSplit.symm_apply_apply q
          have hpair_symm_in : ∀ (i : Fin n) (hi : i ∈ S),
              ((eSplit.symm (xS, u)).1 i, (eSplit.symm (xS, u)).2 i) = xS ⟨i, hi⟩ := by
            intro i hi
            simp [eSplit, pairFnEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
          have hpair_symm_out : ∀ (i : Fin n) (hi : i ∉ S),
              ((eSplit.symm (xS, u)).1 i, (eSplit.symm (xS, u)).2 i) = u ⟨i, hi⟩ := by
            intro i hi
            simp [eSplit, pairFnEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
          have hq_in : ∀ (i : Fin n) (hi : i ∈ S),
              (q.1 i, q.2 i) = (eSplit q).1 ⟨i, hi⟩ := by
            intro i hi; rfl
          have hq_out : ∀ (i : Fin n) (hi : i ∉ S),
              (q.1 i, q.2 i) = (eSplit q).2 ⟨i, hi⟩ := by
            intro i hi; rfl
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
          have hprod_out : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ S),
              if i ∈ Sᶜ then
                bellTransform₁ ((eSplit.symm (xS, u)).1 i, (eSplit.symm (xS, u)).2 i) (q.1 i, q.2 i)
              else
                if ((eSplit.symm (xS, u)).1 i, (eSplit.symm (xS, u)).2 i) = (q.1 i, q.2 i)
                then 1 else 0) = W u (eSplit q).2 := by
            dsimp only [W, Matrix.of_apply]
            refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
              (fun i hi => ?_)
            have hni : i ∉ S := (Finset.mem_filter.mp hi).2
            have hmem : i ∈ Sᶜ := Finset.mem_compl.mpr hni
            simp only [hmem, ↓reduceIte, hpair_symm_out i hni, hq_out i hni]
          have hprod_in : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ S),
              if i ∈ Sᶜ then
                bellTransform₁ ((eSplit.symm (xS, u)).1 i, (eSplit.symm (xS, u)).2 i) (q.1 i, q.2 i)
              else
                if ((eSplit.symm (xS, u)).1 i, (eSplit.symm (xS, u)).2 i) = (q.1 i, q.2 i)
                then 1 else 0) = if (eSplit q).1 = xS then 1 else 0 := by
            by_cases hEq : (eSplit q).1 = xS
            · simp only [hEq, ↓reduceIte]
              refine Finset.prod_eq_one fun i hi => ?_
              have hiS : i ∈ S := (Finset.mem_filter.mp hi).2
              have hnotc : i ∉ Sᶜ := by simp [hiS]
              simp only [hnotc, ↓reduceIte, hpair_symm_in i hiS, hq_in i hiS, hEq]
            · simp only [hEq, ↓reduceIte]
              have hex : ∃ i : {i : Fin n // i ∈ S}, xS i ≠ (eSplit q).1 i := by
                by_contra hall; push Not at hall
                exact hEq (funext fun i => (hall i).symm)
              obtain ⟨⟨i₀, hi₀⟩, hne⟩ := hex
              refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩) ?_
              have hnotc : i₀ ∉ Sᶜ := by simp [hi₀]
              simp only [hnotc, ↓reduceIte, hpair_symm_in i₀ hi₀, hq_in i₀ hi₀, hne]
          rw [hprod_in, hprod_out]
          by_cases hEq : (eSplit q).1 = xS
          · simp only [hEq, ↓reduceIte, one_mul]
            congr 1
            change (influenceEstimatorState U S).ofLp q =
              (influenceEstimatorState U S).ofLp (eSplit.symm (xS, (eSplit q).2))
            rw [← hEq, Prod.mk.eta, hq_eq]
          · simp [hEq])
      rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single xS]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ xS) h
    simp_rw [hcoord]
    change ∑ u, ‖(Matrix.toEuclideanLin W vec).ofLp u‖ ^ 2 = ∑ v, ‖vec.ofLp v‖ ^ 2
    rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
    have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM W).mp hW_unit vec
    change ‖Matrix.toEuclideanCLM (n := {i : Fin n // i ∉ S} → Bool × Bool) (𝕜 := ℂ) W vec‖ ^ 2 = _
    rw [hnorm]
  -- Rewrite both filtered sums using `eSplit` and apply `hslice_norm`
  have hrewrite : ∀ ψ : EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)),
      (∑ out ∈ Finset.univ.filter (fun out => influenceEstimatorPost S out = true),
          ‖ψ.ofLp out‖ ^ 2) =
      ∑ xS ∈ Finset.univ.filter
          (fun xS : {i : Fin n // i ∈ S} → Bool × Bool =>
            ∃ i : {i : Fin n // i ∈ S}, (xS i).1 ≠ false ∨ (xS i).2 ≠ false),
        ∑ u : {i : Fin n // i ∉ S} → Bool × Bool, ‖ψ.ofLp (eSplit.symm (xS, u))‖ ^ 2 := by
    intro ψ
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsum := Fintype.sum_equiv eSplit
      (fun out => if influenceEstimatorPost S out = true then ‖ψ.ofLp out‖ ^ 2 else 0)
      (fun p => if ∃ i : {i : Fin n // i ∈ S}, (p.1 i).1 ≠ false ∨ (p.1 i).2 ≠ false then
        ‖ψ.ofLp (eSplit.symm p)‖ ^ 2 else 0) (by
        intro out
        have hiff : influenceEstimatorPost S out = true ↔
            ∃ i : {i : Fin n // i ∈ S}, ((eSplit out).1 i).1 ≠ false ∨
              ((eSplit out).1 i).2 ≠ false := by
          rw [influenceEstimatorPost_eq_true_iff]
          exact ⟨by rintro ⟨i, hi, h⟩; exact ⟨⟨i, hi⟩, h⟩,
            by rintro ⟨⟨i, hi⟩, h⟩; exact ⟨i, hi, h⟩⟩
        rw [Equiv.symm_apply_apply]
        by_cases h : influenceEstimatorPost S out = true
        · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
        · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte])
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xS _ => ?_
    split_ifs <;> simp
  rw [hrewrite, hrewrite]
  exact (Finset.sum_congr rfl fun xS _ => hslice_norm xS).symm

/-- Exact output probability of Algorithm 2 (`main.tex` Lemma `lemma:influence estimator`):
`Pr[X = 1] = Inf_U[S]`. -/
theorem influenceEstimatorPMF_true_toReal {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    ((influenceEstimatorPMF U S) true).toReal = influence U.1 S := by
  rw [influenceEstimatorPMF_eq, PMF.map_apply, tsum_fintype]
  have hfilt : (∑ b : (Fin n → Bool) × (Fin n → Bool),
        if true = influenceEstimatorPost S b then
          Cslib.Quantum.measure (influenceEstimatorState U S)
            (norm_influenceEstimatorState U S) b
        else 0) =
      ENNReal.ofReal (∑ out ∈ Finset.univ.filter (fun out => influenceEstimatorPost S out = true),
        ‖(influenceEstimatorState U S).ofLp out‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun out _ => ?_
    by_cases h : influenceEstimatorPost S out = true
    · simp [h, Cslib.Quantum.measure_apply]
    · simp [h]
  trans (ENNReal.ofReal
      (∑ out ∈ Finset.univ.filter (fun out => influenceEstimatorPost S out = true),
        ‖(influenceEstimatorState U S).ofLp out‖ ^ 2)).toReal
  · congr 1
    convert hfilt using 1
    refine Finset.sum_congr rfl fun out _ => ?_
    split_ifs <;> rfl
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    sum_norm_sq_partialBell_eq_univ U S]
  -- Reindex `((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Fin 4)` via `pairToPauliEquiv`
  let ePauli : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Fin 4) :=
    (pairFnEquiv n).trans (Equiv.arrowCongr (Equiv.refl (Fin n)) pairToPauliEquiv)
  rw [influence_eq_sum, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv ePauli _ _ fun out => ?_
  rcases out with ⟨a, b⟩
  have hval : ePauli (a, b) = fun i => pairToPauli (a i, b i) := rfl
  rw [hval, influenceEstimatorState_univ_ofLp]
  have hiff : influenceEstimatorPost S (a, b) = true ↔
      (pauliSupport (fun i => pairToPauli (a i, b i)) ∩ S).Nonempty := by
    rw [influenceEstimatorPost_eq_true_iff]
    constructor
    · rintro ⟨i, hiS, hne⟩
      refine ⟨i, Finset.mem_inter.mpr ⟨mem_pauliSupport_iff.mpr ?_, hiS⟩⟩
      intro h0
      have := (pairToPauli_eq_zero_iff (a i, b i)).mp h0
      rcases hne with h1 | h2
      · exact h1 this.1
      · exact h2 this.2
    · rintro ⟨i, hi⟩
      rcases Finset.mem_inter.mp hi with ⟨hisupp, hiS⟩
      have hne0 : pairToPauli (a i, b i) ≠ 0 := mem_pauliSupport_iff.mp hisupp
      refine ⟨i, hiS, ?_⟩
      by_contra hboth
      push Not at hboth
      exact hne0 ((pairToPauli_eq_zero_iff (a i, b i)).mpr hboth)
  by_cases h : influenceEstimatorPost S (a, b) = true
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
  · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]

/-- Algorithm 2 has exact Bernoulli law `Bernoulli(Inf_U[S])`. -/
theorem influenceEstimatorPMF_eq_bernoulli {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    influenceEstimatorPMF U S =
      bernoulliPMF (influence U.1 S) (influence_nonneg U.1 S) (influence_le_one U S) := by
  have htrue := influenceEstimatorPMF_true_toReal U S
  have hsum := Cslib.Probability.PMF.sum_toReal (influenceEstimatorPMF U S)
  rw [Fintype.sum_bool] at hsum
  have hfalse : ((influenceEstimatorPMF U S) false).toReal = 1 - influence U.1 S := by linarith
  ext b
  cases b
  · rw [bernoulliPMF_false, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hfalse]
  · rw [bernoulliPMF_true, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), htrue]

/-- **Lemma `lemma:influence estimator`** (`main.tex:556-559`, Chen–Nadimpalli–Yuen 2023
Lemma 3.1): the expected value of the `{0, 1}` output of Algorithm 2 on `U` and `S` equals
`Inf_U[S]`. -/
theorem lemma_influence_estimator {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    ∑ b : Bool, ((influenceEstimatorPMF U S) b).toReal * (if b then (1 : ℝ) else 0) =
      influence U.1 S := by
  rw [Fintype.sum_bool]
  simp [influenceEstimatorPMF_true_toReal]

/-! ### 3. Algorithm 1 (`algorithm:rho influence estimator`) and `lemma:rho-bound` -/

/-- Number of queries `m = ⌈144 k log l / (γ² β ρ (1 - ρ)^k)⌉` used by Algorithm 1
(`main.tex:499`). -/
noncomputable def rhoEstimatorQueries (k l : ℕ) (ρ β γ : ℝ) : ℕ :=
  Nat.ceil (144 * (k : ℝ) * Real.log (l : ℝ) / (γ ^ 2 * β * ρ * (1 - ρ) ^ k))

/-- Characterization of `rhoEstimatorQueries`. -/
theorem rhoEstimatorQueries_eq (k l : ℕ) (ρ β γ : ℝ) :
    rhoEstimatorQueries k l ρ β γ =
      Nat.ceil (144 * (k : ℝ) * Real.log (l : ℝ) / (γ ^ 2 * β * ρ * (1 - ρ) ^ k)) := by rfl

/-- One independent trial `(S^i, X^i)` of Algorithm 1: sample `S^i ~_ρ [l]` and execute
Algorithm 2 on `U` and `φ_ℐ(S^i)` (`main.tex:502-504`). -/
noncomputable def rhoEstimatorSamplePMF {n l : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (part : Fin n → Fin l)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : PMF (Finset (Fin l) × Bool) :=
  (rhoSubsetPMF Finset.univ ρ hρ0 hρ1).bind fun S' =>
    (influenceEstimatorPMF U (partUnion part S')).map fun b => (S', b)

/-- Bind formula for `rhoEstimatorSamplePMF`. -/
theorem rhoEstimatorSamplePMF_eq {n l : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (part : Fin n → Fin l)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    rhoEstimatorSamplePMF U part ρ hρ0 hρ1 =
      (rhoSubsetPMF Finset.univ ρ hρ0 hρ1).bind fun S' =>
        (influenceEstimatorPMF U (partUnion part S')).map fun b => (S', b) := by rfl

/-- Full sample distribution of `m` independent trials `(S^1, X^1), ..., (S^m, X^m)` of
Algorithm 1 (`main.tex:501-508`). -/
noncomputable def rhoEstimatorPMF {n l : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (part : Fin n → Fin l)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) : PMF (Fin m → Finset (Fin l) × Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin m => rhoEstimatorSamplePMF U part ρ hρ0 hρ1

/-- Product formula for `rhoEstimatorPMF`. -/
theorem rhoEstimatorPMF_eq {n l : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (part : Fin n → Fin l)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) :
    rhoEstimatorPMF U part ρ hρ0 hρ1 m =
      Cslib.Probability.PMF.pi fun _ : Fin m => rhoEstimatorSamplePMF U part ρ hρ0 hρ1 := by rfl

/-- Empirical `ρ`-subset influence estimate
`v_S^ρ = (1 / |𝒦_S|) ∑_{S^i ∈ 𝒦_S} X^i` computed by Algorithm 1 for a subset `S ⊆ [l]`
(`main.tex:510-514`). -/
noncomputable def rhoInfluenceEstimate {l m : ℕ} (S : Finset (Fin l))
    (samples : Fin m → Finset (Fin l) × Bool) : ℝ :=
  let KS := Finset.univ.filter fun i : Fin m => (samples i).1 ⊆ S
  (∑ i ∈ KS, if (samples i).2 then (1 : ℝ) else 0) / (KS.card : ℝ)

/-- Formula for `rhoInfluenceEstimate`. -/
theorem rhoInfluenceEstimate_eq {l m : ℕ} (S : Finset (Fin l))
    (samples : Fin m → Finset (Fin l) × Bool) :
    rhoInfluenceEstimate S samples =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (samples i).1 ⊆ S),
        if (samples i).2 then (1 : ℝ) else 0) /
      ((Finset.univ.filter (fun i : Fin m => (samples i).1 ⊆ S)).card : ℝ) := by rfl

/-- Nonnegativity of `rhoInfluenceEstimate`. -/
theorem rhoInfluenceEstimate_nonneg {l m : ℕ} (S : Finset (Fin l))
    (samples : Fin m → Finset (Fin l) × Bool) :
    0 ≤ rhoInfluenceEstimate S samples := by
  rw [rhoInfluenceEstimate_eq]
  refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  split_ifs <;> norm_num

/-- Two-stage factorization of a single trial projected to `(decide (S^i ⊆ S), X^i)`:
conditioned on `S^i ⊆ S` (which occurs w.p. `(1 - ρ)^k` when `|S| = l - k`), `X^i` has exact
law `Bernoulli(rhoSubsetInfluence U part S ρ)`. -/
private lemma single_trial_factorization {n k l : ℕ} (hkl : k ≤ l)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (part : Fin n → Fin l)
    {S : Finset (Fin l)} (hS : S.card = l - k)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let qHit : ℝ := (1 - ρ) ^ k
    let pS : ℝ := rhoSubsetInfluence U.1 part S ρ
    have hq0 : 0 ≤ qHit := pow_nonneg (sub_nonneg.mpr hρ1) k
    have hq1 : qHit ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ1) (by linarith)
    have hpS0 : 0 ≤ pS := by
      have h := (lemma_rho_influence_and_influence U.1 part S hρ0 hρ1).1
      exact (mul_nonneg (by positivity) (influence_nonneg U.1 _)).trans h
    have hpS1 : pS ≤ 1 :=
      (lemma_rho_influence_and_influence U.1 part S hρ0 hρ1).2.trans (influence_le_one U _)
    ∃ qFalse : PMF Bool,
      (rhoEstimatorSamplePMF U part ρ hρ0 hρ1).map (fun p => (decide (p.1 ⊆ S), p.2)) =
        (bernoulliPMF qHit hq0 hq1).bind fun hit =>
          (if hit then bernoulliPMF pS hpS0 hpS1 else qFalse).map fun b => (hit, b) := by
  intro qHit pS hq0 hq1 hpS0 hpS1
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  -- Compute exact probability mass of `(hit, b)` under the mapped single trial
  let μ := (rhoEstimatorSamplePMF U part ρ hρ0 hρ1).map (fun p => (decide (p.1 ⊆ S), p.2))
  have htrue_mass : ∀ b : Bool,
      μ (true, b) = bernoulliPMF qHit hq0 hq1 true * bernoulliPMF pS hpS0 hpS1 b := by
    intro b
    have hmass : μ (true, b) =
        ∑ T ∈ S.powerset,
          ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (l - T.card)) *
            influenceEstimatorPMF U (partUnion part T) b := by
      simp only [μ, rhoEstimatorSamplePMF, PMF.map_apply, PMF.bind_apply, tsum_fintype,
        Fintype.sum_prod_type]
      trans (∑ T : Finset (Fin l), if T ⊆ S then
          ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (l - T.card)) *
            influenceEstimatorPMF U (partUnion part T) b else 0)
      · refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_eq_single b]
        · by_cases hTS : T ⊆ S
          · simp only [hTS, decide_true, ↓reduceIte, rhoSubsetPMF_apply, Finset.subset_univ,
              Finset.card_univ, Fintype.card_fin]
            rw [Finset.sum_eq_single T]
            · congr 1
              rw [Finset.sum_eq_single b]
              · simp
              · intro b' _ hb'; simp [Ne.symm hb']
              · intro h; exact absurd (Finset.mem_univ b) h
            · intro T' _ hT'
              rw [Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hT'], mul_zero]
            · intro h; exact absurd (Finset.mem_univ T) h
          · simp only [hTS, decide_false, Prod.mk.injEq, Bool.true_eq_false, false_and, ↓reduceIte]
        · intro b' _ hb'
          simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · rw [← Finset.sum_filter]
        congr 1
        ext T; simp [Finset.mem_powerset]
    rw [hmass]
    -- Factor out `(1 - ρ)^k` from `(1 - ρ)^(l - |T|) = (1 - ρ)^k * (1 - ρ)^(|S| - |T|)`
    have hfactor : ∀ T ∈ S.powerset,
        ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (l - T.card)) *
          influenceEstimatorPMF U (partUnion part T) b =
        ENNReal.ofReal qHit *
          (ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (S.card - T.card)) *
            influenceEstimatorPMF U (partUnion part T) b) := by
      intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hTcard : T.card ≤ S.card := Finset.card_le_card hTS
      have hexp : l - T.card = k + (S.card - T.card) := by omega
      rw [hexp, pow_add, show ρ ^ T.card * ((1 - ρ) ^ k * (1 - ρ) ^ (S.card - T.card)) =
          qHit * (ρ ^ T.card * (1 - ρ) ^ (S.card - T.card)) by ring,
        ENNReal.ofReal_mul hq0, mul_assoc]
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, bernoulliPMF_true]
    congr 1
    -- Evaluate the inner sum over `T ∈ S.powerset` for `b = true` and `b = false`
    cases b
    · have hsum_wt : ∑ T ∈ S.powerset, ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) = 1 := by
        have h := rhoSubsetPMF_expect_influence (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          part S ρ hρ0 hρ1
        have htot := (rhoSubsetPMF S ρ hρ0 hρ1).tsum_coe
        rw [tsum_fintype] at htot
        have h1 : (∑ T : Finset (Fin l), (rhoSubsetPMF S ρ hρ0 hρ1 T).toReal) = 1 := by
          rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top _ _), htot, ENNReal.toReal_one]
        trans (∑ T : Finset (Fin l), (rhoSubsetPMF S ρ hρ0 hρ1 T).toReal)
        · refine (Finset.sum_congr rfl fun T hT => ?_).trans
            (Finset.sum_subset (Finset.subset_univ _) ?_)
          · have hTS : T ⊆ S := Finset.mem_powerset.mp hT
            simp only [rhoSubsetPMF_apply, hTS, ↓reduceIte]
            rw [ENNReal.toReal_ofReal (by positivity)]
          · intro T _ hT
            have hnot : ¬ T ⊆ S := by simpa [Finset.mem_powerset] using hT
            simp [rhoSubsetPMF_apply, hnot]
        · exact h1
      rw [bernoulliPMF_false]
      have hterm : ∀ T ∈ S.powerset,
          ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (S.card - T.card)) *
            influenceEstimatorPMF U (partUnion part T) false =
          ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) *
            (1 - influence U.1 (partUnion part T))) := by
        intro T _
        rw [influenceEstimatorPMF_eq_bernoulli, bernoulliPMF_false,
          ← ENNReal.ofReal_mul (by positivity)]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun T _ =>
        mul_nonneg (by positivity) (sub_nonneg.mpr (influence_le_one U _)))]
      congr 1
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hsum_wt, ← rhoSubsetInfluence_eq_sum]
    · rw [bernoulliPMF_true]
      have hterm : ∀ T ∈ S.powerset,
          ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (S.card - T.card)) *
            influenceEstimatorPMF U (partUnion part T) true =
          ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) *
            influence U.1 (partUnion part T)) := by
        intro T _
        rw [influenceEstimatorPMF_eq_bernoulli, bernoulliPMF_true,
          ← ENNReal.ofReal_mul (by positivity)]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun T _ =>
        mul_nonneg (by positivity) (influence_nonneg U.1 _)), ← rhoSubsetInfluence_eq_sum]
  -- Construct `qFalse : PMF Bool` matching `μ (false, b) = (1 - qHit) * qFalse b`
  by_cases hq_eq1 : qHit = 1
  · refine ⟨PMF.pure false, ?_⟩
    have hsum_true : μ (true, false) + μ (true, true) = 1 := by
      rw [htrue_mass, htrue_mass, ← mul_add, bernoulliPMF_true, hq_eq1, ENNReal.ofReal_one,
        one_mul]
      have htot := (bernoulliPMF pS hpS0 hpS1).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at htot
      exact htot
    have hsum_all :
        μ (true, false) + μ (true, true) + (μ (false, false) + μ (false, true)) = 1 := by
      have htot := μ.tsum_coe
      rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool] at htot
      rw [← htot]; ac_rfl
    have hfalse_zero : μ (false, false) + μ (false, true) = 0 := by
      rw [hsum_true] at hsum_all
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsum_all)
    have hf0 : μ (false, false) = 0 := (add_eq_zero.mp hfalse_zero).1
    have hf1 : μ (false, true) = 0 := (add_eq_zero.mp hfalse_zero).2
    ext ⟨hit, b⟩
    change μ (hit, b) = _
    conv_rhs => simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases hit
    · have hb0 : bernoulliPMF qHit hq0 hq1 false = 0 := by
        rw [bernoulliPMF_false, hq_eq1, sub_self, ENNReal.ofReal_zero]
      cases b <;> simp [hb0, hf0, hf1]
    · rw [htrue_mass]
      cases b <;> simp
  · have h1q_pos : 0 < 1 - qHit := sub_pos.mpr (lt_of_le_of_ne hq1 hq_eq1)
    have hsum_false : (μ (false, false)).toReal + (μ (false, true)).toReal = 1 - qHit := by
      have htot := Cslib.Probability.PMF.sum_toReal μ
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at htot
      have ht : (μ (true, false)).toReal + (μ (true, true)).toReal = qHit := by
        rw [htrue_mass, htrue_mass, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_add,
          bernoulliPMF_true, ENNReal.toReal_ofReal hq0]
        have hb := Cslib.Probability.PMF.sum_toReal (bernoulliPMF pS hpS0 hpS1)
        rw [Fintype.sum_bool] at hb
        rw [add_comm, hb, mul_one]
      linarith
    let r : ℝ := (μ (false, true)).toReal / (1 - qHit)
    have hr0 : 0 ≤ r := div_nonneg ENNReal.toReal_nonneg h1q_pos.le
    have hr1 : r ≤ 1 := by
      rw [div_le_one h1q_pos]
      linarith [ENNReal.toReal_nonneg (a := μ (false, false))]
    refine ⟨bernoulliPMF r hr0 hr1, ?_⟩
    ext ⟨hit, b⟩
    change μ (hit, b) = _
    conv_rhs => simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases hit
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, false_and,
          mul_zero, zero_add, add_zero, and_self, bernoulliPMF_false]
        rw [← ENNReal.ofReal_mul h1q_pos.le,
          show (1 - qHit) * (1 - r) = (μ (false, false)).toReal by
            dsimp only [r]; field_simp [h1q_pos.ne']; linarith,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Prod.mk.injEq, true_and,
          false_and, mul_zero, zero_add, add_zero, bernoulliPMF_false, bernoulliPMF_true]
        rw [← ENNReal.ofReal_mul h1q_pos.le,
          show (1 - qHit) * r = (μ (false, true)).toReal by
            dsimp only [r]; field_simp [h1q_pos.ne'],
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    · rw [htrue_mass]
      cases b <;> simp

/-- Product-of-two-stage factorization for `m` independent trials of Algorithm 1. -/
private lemma pi_bind_pair_zip {ι : Type*} [Fintype ι] {α β : Type*} [Finite α] [Finite β]
    (p : ι → PMF α) (k : ι → α → PMF β) :
    (Cslib.Probability.PMF.pi fun i => (p i).bind fun a => (k i a).map fun b => (a, b)) =
      (Cslib.Probability.PMF.pi p).bind fun a =>
        (Cslib.Probability.PMF.pi fun i => k i (a i)).map fun b => fun i => (a i, b i) := by
  have h := congrArg (PMF.map fun q : (ι → α) × (ι → β) => fun i => (q.1 i, q.2 i))
    (Cslib.Probability.PMF.pi_bind_pair p k)
  have hid : (fun x : ι → α × β => fun i => x i) = id := rfl
  simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, Prod.mk.eta, hid, PMF.map_id] using h

/-- Per-subset concentration bound for Algorithm 1: for a fixed `S ⊆ [l]` of size `l - k`,
the empirical estimate `v_S^ρ` fails the accuracy guarantee of `lemma:rho-bound` with
probability at most `3 / l^(6k)`. -/
private lemma rho_bound_single_subset {n k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hkl : k ≤ l)
    {ρ β γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (part : Fin n → Fin l) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {S : Finset (Fin l)} (hS : S.card = l - k) :
    let m := rhoEstimatorQueries k l ρ β γ
    let pS := rhoSubsetInfluence U.1 part S ρ
    ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure
      {samples : Fin m → Finset (Fin l) × Bool |
        ¬ ((ρ * β / 3 < pS →
              (1 - γ) * pS ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + γ) * pS) ∧
           (pS ≤ ρ * β / 4 →
              0 ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + γ) * (ρ * β / 4)))}).toReal ≤
      3 / (l : ℝ) ^ (6 * k) := by
  intro m pS
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hl_gt1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (show 1 < l by omega)
  have hlog_pos : 0 < Real.log (l : ℝ) := Real.log_pos hl_gt1
  have hdenom_pos : 0 < γ ^ 2 * β * ρ * (1 - ρ) ^ k := by positivity
  have hm_ge : 144 * (k : ℝ) * Real.log (l : ℝ) / (γ ^ 2 * β * ρ * (1 - ρ) ^ k) ≤ (m : ℝ) :=
    Nat.le_ceil _
  set qHit : ℝ := (1 - ρ) ^ k
  have hq0 : 0 ≤ qHit := by positivity
  have hq1 : qHit ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith)
  have hq_pos : 0 < qHit := by positivity
  have hm'_ge : 72 * (k : ℝ) * Real.log (l : ℝ) / (γ ^ 2 * β * ρ) ≤ (m : ℝ) * qHit / 2 := by
    have h1 := (div_le_iff₀ hdenom_pos).mp hm_ge
    have h2 : 144 * (k : ℝ) * Real.log (l : ℝ) ≤ (m : ℝ) * qHit * (γ ^ 2 * β * ρ) := by
      calc 144 * (k : ℝ) * Real.log (l : ℝ)
          ≤ (m : ℝ) * (γ ^ 2 * β * ρ * qHit) := h1
        _ = (m : ℝ) * qHit * (γ ^ 2 * β * ρ) := by ring
    have h3 : (0 : ℝ) < γ ^ 2 * β * ρ := by positivity
    rw [div_le_iff₀ h3]
    linarith
  have hm'_pos : 0 < (m : ℝ) * qHit / 2 := lt_of_lt_of_le (by positivity) hm'_ge
  -- Exponential bound `exp(-6 k log l) = 1 / l^(6k)`
  have hexp_eq : Real.exp (-(6 * (k : ℝ) * Real.log (l : ℝ))) = 1 / (l : ℝ) ^ (6 * k) := by
    rw [Real.exp_neg, show 6 * (k : ℝ) * Real.log (l : ℝ) = ((6 * k : ℕ) : ℝ) * Real.log (l : ℝ) by
      push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
  have hpS0 : 0 ≤ pS := by
    have h := (lemma_rho_influence_and_influence U.1 part S hρ0.le hρ1.le).1
    exact (mul_nonneg (by positivity) (influence_nonneg U.1 _)).trans h
  have hpS1 : pS ≤ 1 :=
    (lemma_rho_influence_and_influence U.1 part S hρ0.le hρ1.le).2.trans (influence_le_one U _)
  obtain ⟨qFalse, hfac⟩ := single_trial_factorization hkl U part hS hρ0.le hρ1.le
  -- Push forward `rhoEstimatorPMF` along `proj : ω ↦ (fun i => (decide ((ω i).1 ⊆ S), (ω i).2))`
  let proj : (Fin m → Finset (Fin l) × Bool) → (Fin m → Bool × Bool) :=
    fun samples i => (decide ((samples i).1 ⊆ S), (samples i).2)
  let estPair (ω : Fin m → Bool × Bool) : ℝ :=
    let KS := Finset.univ.filter fun i : Fin m => (ω i).1 = true
    (∑ i ∈ KS, if (ω i).2 then (1 : ℝ) else 0) / (KS.card : ℝ)
  have hest_eq : ∀ samples, rhoInfluenceEstimate S samples = estPair (proj samples) := by
    intro samples
    rw [rhoInfluenceEstimate_eq]
    dsimp only [estPair, proj]
    have hfilt : (Finset.univ.filter fun i : Fin m => (samples i).1 ⊆ S) =
        (Finset.univ.filter fun i : Fin m => decide ((samples i).1 ⊆ S) = true) := by
      ext i; simp
    rw [hfilt]
  let badPair : Set (Fin m → Bool × Bool) :=
    {ω | ¬ ((ρ * β / 3 < pS → (1 - γ) * pS ≤ estPair ω ∧ estPair ω ≤ (1 + γ) * pS) ∧
            (pS ≤ ρ * β / 4 → 0 ≤ estPair ω ∧ estPair ω ≤ (1 + γ) * (ρ * β / 4)))}
  have hpreimg :
      {samples : Fin m → Finset (Fin l) × Bool |
        ¬ ((ρ * β / 3 < pS →
              (1 - γ) * pS ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + γ) * pS) ∧
           (pS ≤ ρ * β / 4 →
              0 ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + γ) * (ρ * β / 4)))} =
      proj ⁻¹' badPair := by
    ext samples
    simp only [Set.mem_preimage, Set.mem_ofPred, badPair, hest_eq]
  rw [hpreimg]
  have hmap_outer :
      ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure (proj ⁻¹' badPair)).toReal =
      (((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).map proj).toOuterMeasure badPair).toReal := by
    rw [PMF.toOuterMeasure_map_apply]
  rw [hmap_outer]
  -- Rewrite `(rhoEstimatorPMF.map proj)` as two-stage `(pi bernoulli(qHit)).bind ...`
  have hlaw : (rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).map proj =
      (Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliPMF qHit hq0 hq1).bind fun hit =>
        (Cslib.Probability.PMF.pi fun i : Fin m =>
          if hit i then bernoulliPMF pS hpS0 hpS1 else qFalse).map fun val i => (hit i, val i) := by
    rw [rhoEstimatorPMF]
    have hmap : (Cslib.Probability.PMF.pi fun _ : Fin m =>
          rhoEstimatorSamplePMF U part ρ hρ0.le hρ1.le).map proj =
        Cslib.Probability.PMF.pi fun _ : Fin m =>
          (rhoEstimatorSamplePMF U part ρ hρ0.le hρ1.le).map (fun p => (decide (p.1 ⊆ S), p.2)) :=
      (Cslib.Probability.PMF.pi_map (fun _ : Fin m =>
        rhoEstimatorSamplePMF U part ρ hρ0.le hρ1.le)
        (fun _ p => (decide (p.1 ⊆ S), p.2))).symm
    rw [hmap]
    simp_rw [hfac]
    exact pi_bind_pair_zip (fun _ : Fin m => bernoulliPMF qHit hq0 hq1)
      (fun _ hit => if hit then bernoulliPMF pS hpS0 hpS1 else qFalse)
  rw [hlaw]
  -- Apply `toOuterMeasure_bind_failure_toReal_le` with precondition `|I(hit)| > m' = m qHit / 2`
  let pre : Set (Fin m → Bool) :=
    {hit | (m : ℝ) * qHit / 2 < (Finset.univ.filter fun i : Fin m => hit i = true).card}
  have hstep := toOuterMeasure_bind_failure_toReal_le
    (Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliPMF qHit hq0 hq1)
    (fun hit => (Cslib.Probability.PMF.pi fun i : Fin m =>
      if hit i then bernoulliPMF pS hpS0 hpS1 else qFalse).map fun val i => (hit i, val i))
    pre badPair (error := 2 / (l : ℝ) ^ (6 * k)) (by positivity) (by
      intro hit _ hpre
      have hI_gt : (m : ℝ) * qHit / 2 <
          ((Finset.univ.filter fun i : Fin m => hit i = true).card : ℝ) := Set.mem_ofPred.mp hpre
      set I := Finset.univ.filter fun i : Fin m => hit i = true
      have hI_pos : (0 : ℝ) < (I.card : ℝ) := lt_trans hm'_pos hI_gt
      let pCond : Fin m → PMF Bool := fun i =>
        if hit i then bernoulliPMF pS hpS0 hpS1 else qFalse
      let score (i : Fin m) (b : Bool) : ℝ :=
        if hit i then (if b then 1 else 0) else 0
      have hscore : ∀ i b, b ∈ (pCond i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
        intro i b _
        dsimp only [score]
        split_ifs <;> norm_num
      have hmean : (∑ i : Fin m, ∑ b : Bool, (pCond i b).toReal * score i b) =
          (I.card : ℝ) * pS := by
        have hcoord : ∀ i : Fin m,
            (∑ b : Bool, (pCond i b).toReal * score i b) = if hit i = true then pS else 0 := by
          intro i
          rw [Fintype.sum_bool]
          by_cases hhi : hit i = true
          · simp [pCond, score, hhi, bernoulliPMF_true, ENNReal.toReal_ofReal hpS0]
          · simp [pCond, score, hhi]
        simp_rw [hcoord]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsum_val : ∀ val : Fin m → Bool,
          (∑ i : Fin m, score i (val i)) =
            ∑ i ∈ I, if val i then (1 : ℝ) else 0 :=
        fun val => (Finset.sum_filter _ _).symm
      rw [PMF.toOuterMeasure_map_apply]
      -- Case split on `pS > ρ β / 3`, `pS ≤ ρ β / 4`, or intermediate
      by_cases hhi : ρ * β / 3 < pS
      · have hnotlo : ¬ pS ≤ ρ * β / 4 := by linarith [mul_pos hρ0 hβ0]
        have hsub : (fun (val : Fin m → Bool) i => (hit i, val i)) ⁻¹' badPair ⊆
            {val : Fin m → Bool |
              γ * ((I.card : ℝ) * pS) ≤
                |∑ i : Fin m, score i (val i) - (I.card : ℝ) * pS|} := by
          intro val hval
          rw [Set.mem_preimage, Set.mem_ofPred] at hval
          rw [Set.mem_ofPred, hsum_val]
          by_contra hlt
          push Not at hlt
          apply hval
          refine ⟨fun _ => ?_, fun h => absurd h hnotlo⟩
          have habs := abs_lt.mp hlt
          have hest_val : estPair (fun i => (hit i, val i)) =
              (∑ i ∈ I, if val i then (1 : ℝ) else 0) / (I.card : ℝ) := rfl
          rw [hest_val]
          constructor
          · rw [le_div_iff₀ hI_pos]; linarith
          · rw [div_le_iff₀ hI_pos]; linarith
        have hch := pi_sum_abs_sub_mean_ge_mul pCond score hscore hγ0.le hγ1.le
        rw [hmean] at hch
        have hexp_le : Real.exp (-(γ ^ 2 * ((I.card : ℝ) * pS) / 3)) ≤ 1 / (l : ℝ) ^ (6 * k) := by
          rw [← hexp_eq, Real.exp_le_exp, neg_le_neg_iff]
          have h1 : γ ^ 2 * ((m : ℝ) * qHit / 2) * (ρ * β / 3) ≤
              γ ^ 2 * ((I.card : ℝ) * pS) := by
            have hIp : ((m : ℝ) * qHit / 2) * (ρ * β / 3) ≤ (I.card : ℝ) * pS :=
              mul_le_mul hI_gt.le hhi.le (by positivity) hI_pos.le
            nlinarith [sq_nonneg γ]
          have h2 : 72 * (k : ℝ) * Real.log (l : ℝ) ≤
              ((m : ℝ) * qHit / 2) * (γ ^ 2 * β * ρ) :=
            (div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2 * β * ρ)).mp hm'_ge
          have h1' : ((m : ℝ) * qHit / 2) * (γ ^ 2 * β * ρ) / 3 =
              γ ^ 2 * ((m : ℝ) * qHit / 2) * (ρ * β / 3) := by ring
          have hklog : 0 ≤ (k : ℝ) * Real.log (l : ℝ) := by positivity
          linarith
        calc (((Cslib.Probability.PMF.pi pCond).toOuterMeasure
                ((fun (val : Fin m → Bool) i => (hit i, val i)) ⁻¹' badPair)).toReal)
            ≤ ((Cslib.Probability.PMF.pi pCond).toOuterMeasure
                {val | γ * ((I.card : ℝ) * pS) ≤
                  |∑ i, score i (val i) - (I.card : ℝ) * pS|}).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                ((Cslib.Probability.PMF.pi pCond).toOuterMeasure.mono hsub)
          _ ≤ 2 * Real.exp (-(γ ^ 2 * ((I.card : ℝ) * pS) / 3)) := hch
          _ ≤ 2 * (1 / (l : ℝ) ^ (6 * k)) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
          _ = 2 / (l : ℝ) ^ (6 * k) := by ring
      · by_cases hlo : pS ≤ ρ * β / 4
        · have hsub : (fun (val : Fin m → Bool) i => (hit i, val i)) ⁻¹' badPair ⊆
              {val : Fin m → Bool |
                (1 + γ) * ((I.card : ℝ) * (ρ * β / 4)) ≤ ∑ i : Fin m, score i (val i)} := by
            intro val hval
            rw [Set.mem_preimage, Set.mem_ofPred] at hval
            rw [Set.mem_ofPred, hsum_val]
            by_contra hlt
            push Not at hlt
            apply hval
            refine ⟨fun h => absurd h hhi, fun _ => ?_⟩
            have hest_val : estPair (fun i => (hit i, val i)) =
                (∑ i ∈ I, if val i then (1 : ℝ) else 0) / (I.card : ℝ) := rfl
            rw [hest_val]
            refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              hI_pos.le, ?_⟩
            rw [div_le_iff₀ hI_pos]
            linarith
          have hμ_le : (∑ i : Fin m, ∑ b : Bool, (pCond i b).toReal * score i b) ≤
              (I.card : ℝ) * (ρ * β / 4) := by
            rw [hmean]
            exact mul_le_mul_of_nonneg_left hlo hI_pos.le
          have hch := pi_sum_ge_one_add_mul_of_le_one pCond score hscore hμ_le hγ0.le hγ1.le
          have hexp_le : Real.exp (-(γ ^ 2 * ((I.card : ℝ) * (ρ * β / 4)) / 3)) ≤
              1 / (l : ℝ) ^ (6 * k) := by
            rw [← hexp_eq, Real.exp_le_exp, neg_le_neg_iff]
            have h1 : 72 * (k : ℝ) * Real.log (l : ℝ) ≤
                γ ^ 2 * β * ρ * ((m : ℝ) * qHit / 2) := by
              rw [mul_comm (γ ^ 2 * β * ρ)]
              exact (div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2 * β * ρ)).mp hm'_ge
            have h2 : γ ^ 2 * β * ρ * ((m : ℝ) * qHit / 2) ≤
                γ ^ 2 * β * ρ * (I.card : ℝ) :=
              mul_le_mul_of_nonneg_left hI_gt.le (by positivity)
            have h3 : γ ^ 2 * ((I.card : ℝ) * (ρ * β / 4)) / 3 =
                γ ^ 2 * β * ρ * (I.card : ℝ) / 12 := by ring
            have hklog : 0 ≤ (k : ℝ) * Real.log (l : ℝ) := by positivity
            linarith
          calc (((Cslib.Probability.PMF.pi pCond).toOuterMeasure
                  ((fun (val : Fin m → Bool) i => (hit i, val i)) ⁻¹' badPair)).toReal)
              ≤ ((Cslib.Probability.PMF.pi pCond).toOuterMeasure
                  {val | (1 + γ) * ((I.card : ℝ) * (ρ * β / 4)) ≤
                    ∑ i, score i (val i)}).toReal :=
                ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                  ((Cslib.Probability.PMF.pi pCond).toOuterMeasure.mono hsub)
            _ ≤ Real.exp (-(γ ^ 2 * ((I.card : ℝ) * (ρ * β / 4)) / 3)) := hch
            _ ≤ 1 / (l : ℝ) ^ (6 * k) := hexp_le
            _ ≤ 2 / (l : ℝ) ^ (6 * k) :=
                div_le_div_of_nonneg_right (by norm_num) (by positivity)
        · -- Neither `pS > ρ β / 3` nor `pS ≤ ρ β / 4`: event is vacuously true!
          have hempty : (fun (val : Fin m → Bool) i => (hit i, val i)) ⁻¹' badPair = ∅ := by
            ext val
            simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false,
              not_not, badPair]
            exact ⟨fun h => absurd h hhi, fun h => absurd h hlo⟩
          rw [hempty]
          simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
          positivity)
  -- Bound the first-stage failure probability `Pr[|I| ≤ m qHit / 2] ≤ 1 / l^(6k)`
  have hfirst : (((Cslib.Probability.PMF.pi fun _ : Fin m =>
      bernoulliPMF qHit hq0 hq1).toOuterMeasure preᶜ).toReal) ≤ 1 / (l : ℝ) ^ (6 * k) := by
    let score1 (_ : Fin m) (b : Bool) : ℝ := if b then 1 else 0
    have hscore1 : ∀ i b, b ∈ (bernoulliPMF qHit hq0 hq1).support →
        score1 i b ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ b _; dsimp only [score1]; split_ifs <;> norm_num
    have hmean1 : (∑ _i : Fin m, ∑ b : Bool, (bernoulliPMF qHit hq0 hq1 b).toReal * score1 _i b) =
        (m : ℝ) * qHit := by
      have hcoord : ∀ _i : Fin m,
          (∑ b : Bool, (bernoulliPMF qHit hq0 hq1 b).toReal * score1 _i b) = qHit := by
        intro _
        rw [Fintype.sum_bool]
        simp [score1, bernoulliPMF_true, ENNReal.toReal_ofReal hq0]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub1 : preᶜ ⊆
        {hit : Fin m → Bool | ∑ i : Fin m, score1 i (hit i) ≤ (1 - 1 / 2) * ((m : ℝ) * qHit)} := by
      intro hit hhit
      rw [Set.mem_compl_iff, Set.mem_ofPred, not_lt] at hhit
      rw [Set.mem_ofPred]
      have hsum_eq : (∑ i : Fin m, score1 i (hit i)) =
          ((Finset.univ.filter fun i : Fin m => hit i = true).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      linarith
    have hch1 := pi_sum_le_one_sub_mul (fun _ : Fin m => bernoulliPMF qHit hq0 hq1)
      score1 hscore1 (μ := (m : ℝ) * qHit) (δ := 1 / 2) (le_of_eq hmean1.symm) (by norm_num)
    have hexp1 : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((m : ℝ) * qHit) / 2)) ≤
        1 / (l : ℝ) ^ (6 * k) := by
      rw [← hexp_eq, Real.exp_le_exp, neg_le_neg_iff]
      have h1 : 72 * (k : ℝ) * Real.log (l : ℝ) ≤
          ((m : ℝ) * qHit / 2) * (γ ^ 2 * β * ρ) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2 * β * ρ)).mp hm'_ge
      have hprod_le1 : γ ^ 2 * β * ρ ≤ 1 := by
        have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
        have hβρ : β * ρ ≤ 1 := by nlinarith
        nlinarith
      have h2 : γ ^ 2 * β * ρ * ((m : ℝ) * qHit / 2) ≤ (m : ℝ) * qHit / 2 :=
        mul_le_of_le_one_left hm'_pos.le hprod_le1
      linarith
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub1)).trans (hch1.trans hexp1)
  calc (((Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliPMF qHit hq0 hq1).bind fun hit =>
          (Cslib.Probability.PMF.pi fun i : Fin m =>
            if hit i then bernoulliPMF pS hpS0 hpS1 else qFalse).map
            fun val i => (hit i, val i)).toOuterMeasure badPair).toReal
      ≤ ((Cslib.Probability.PMF.pi fun _ : Fin m =>
          bernoulliPMF qHit hq0 hq1).toOuterMeasure preᶜ).toReal + 2 / (l : ℝ) ^ (6 * k) := hstep
    _ ≤ 1 / (l : ℝ) ^ (6 * k) + 2 / (l : ℝ) ^ (6 * k) := add_le_add hfirst le_rfl
    _ = 3 / (l : ℝ) ^ (6 * k) := by ring

/-- **Lemma `lemma:rho-bound`** (`main.tex:519-553`, repaired with `0 ≤ v_S^ρ` in item 2):
for `k ≥ 1`, `l ≥ 2`, `k ≤ l`, `ρ, β, γ ∈ (0, 1)`, Algorithm 1 with
`m = ⌈144 k log l / (γ² β ρ (1 - ρ)^k)⌉` queries simultaneously approximates the `ρ`-subset
influence of ALL `S ⊆ [l]` of size `l - k` with failure probability at most `3 / l^(5k)`
(`= o(1)` as `l → ∞`, and `< 1/6` for every `l ≥ 2, k ≥ 1`). -/
theorem lemma_rho_bound {n k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hkl : k ≤ l)
    {ρ β γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (part : Fin n → Fin l) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    let m := rhoEstimatorQueries k l ρ β γ
    1 - 3 / (l : ℝ) ^ (5 * k) ≤
      ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure
        {samples : Fin m → Finset (Fin l) × Bool |
          ∀ S : Finset (Fin l), S.card = l - k →
            (ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ →
              (1 - γ) * rhoSubsetInfluence U.1 part S ρ ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + γ) * rhoSubsetInfluence U.1 part S ρ) ∧
            (rhoSubsetInfluence U.1 part S ρ ≤ ρ * β / 4 →
              0 ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + γ) * (ρ * β / 4))}).toReal := by
  intro m
  let good : Set (Fin m → Finset (Fin l) × Bool) :=
    {samples |
      ∀ S : Finset (Fin l), S.card = l - k →
        (ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ →
          (1 - γ) * rhoSubsetInfluence U.1 part S ρ ≤ rhoInfluenceEstimate S samples ∧
          rhoInfluenceEstimate S samples ≤ (1 + γ) * rhoSubsetInfluence U.1 part S ρ) ∧
        (rhoSubsetInfluence U.1 part S ρ ≤ ρ * β / 4 →
          0 ≤ rhoInfluenceEstimate S samples ∧
          rhoInfluenceEstimate S samples ≤ (1 + γ) * (ρ * β / 4))}
  let badAt (S : Finset (Fin l)) : Set (Fin m → Finset (Fin l) × Bool) :=
    {samples |
      ¬ ((ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ →
            (1 - γ) * rhoSubsetInfluence U.1 part S ρ ≤ rhoInfluenceEstimate S samples ∧
            rhoInfluenceEstimate S samples ≤ (1 + γ) * rhoSubsetInfluence U.1 part S ρ) ∧
         (rhoSubsetInfluence U.1 part S ρ ≤ ρ * β / 4 →
            0 ≤ rhoInfluenceEstimate S samples ∧
            rhoInfluenceEstimate S samples ≤ (1 + γ) * (ρ * β / 4)))}
  have hsub : goodᶜ ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin l)).powersetCard (l - k), badAt S := by
    intro samples hbad
    rw [Set.mem_compl_iff, Set.mem_ofPred, not_forall] at hbad
    obtain ⟨S, hS⟩ := hbad
    rw [not_imp] at hS
    obtain ⟨hScard, hSfail⟩ := hS
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    exact Set.mem_ofPred.mpr hSfail
  have hfail_le : ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure goodᶜ).toReal ≤
      3 / (l : ℝ) ^ (5 * k) := by
    have h1 := (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure.mono hsub)).trans
      (fact_union_bound (rhoEstimatorPMF U part ρ hρ0.le hρ1.le m)
        ((Finset.univ : Finset (Fin l)).powersetCard (l - k)) badAt)
    have h2 : (∑ S ∈ (Finset.univ : Finset (Fin l)).powersetCard (l - k),
          ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure (badAt S)).toReal) ≤
        (Nat.choose l k : ℝ) * (3 / (l : ℝ) ^ (6 * k)) := by
      calc (∑ S ∈ (Finset.univ : Finset (Fin l)).powersetCard (l - k),
              ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure (badAt S)).toReal)
          ≤ ∑ _S ∈ (Finset.univ : Finset (Fin l)).powersetCard (l - k),
              (3 / (l : ℝ) ^ (6 * k)) :=
              Finset.sum_le_sum fun S hS =>
                rho_bound_single_subset hk hl hkl hρ0 hρ1 hβ0 hβ1 hγ0 hγ1 part U
                  (Finset.mem_powersetCard.mp hS).2
        _ = (((Finset.univ : Finset (Fin l)).powersetCard (l - k)).card : ℝ) *
              (3 / (l : ℝ) ^ (6 * k)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.choose l k : ℝ) * (3 / (l : ℝ) ^ (6 * k)) := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hkl]
    have hchoose_le : (Nat.choose l k : ℝ) ≤ (l : ℝ) ^ k := by
      have hnat : Nat.choose l k ≤ l ^ k := by
        have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
        have hd := Nat.descFactorial_eq_factorial_mul_choose l k
        exact (show Nat.choose l k ≤ l.descFactorial k by nlinarith).trans
          (Nat.descFactorial_le_pow l k)
      exact_mod_cast hnat
    have h3 : (Nat.choose l k : ℝ) * (3 / (l : ℝ) ^ (6 * k)) ≤ 3 / (l : ℝ) ^ (5 * k) := by
      calc (Nat.choose l k : ℝ) * (3 / (l : ℝ) ^ (6 * k))
          ≤ (l : ℝ) ^ k * (3 / (l : ℝ) ^ (6 * k)) :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ = 3 / (l : ℝ) ^ (5 * k) := by
            have hl_ne : (l : ℝ) ≠ 0 := by positivity
            have hpow : (l : ℝ) ^ (6 * k) = (l : ℝ) ^ k * (l : ℝ) ^ (5 * k) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            field_simp [hl_ne]
    exact h1.trans (h2.trans h3)
  have htot := toOuterMeasure_toReal_add_compl (rhoEstimatorPMF U part ρ hρ0.le hρ1.le m) good
  linarith

/-- For every `k ≥ 1` and `l ≥ 2`, the high-probability bound `1 - 3 / l^(5k)` exceeds `5 / 6`
(in fact `≥ 29 / 32`). -/
theorem one_sub_three_div_pow_ge_five_sixths {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) :
    (5 / 6 : ℝ) ≤ 1 - 3 / (l : ℝ) ^ (5 * k) := by
  have hpow : (32 : ℝ) ≤ (l : ℝ) ^ (5 * k) := by
    have h1 : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ (5 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (5 * k) ≤ (l : ℝ) ^ (5 * k) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hl) (5 * k)
    have h3 : (2 : ℝ) ^ 5 = (32 : ℝ) := by norm_num
    linarith
  have hdiv : 3 / (l : ℝ) ^ (5 * k) ≤ 3 / 32 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
  linarith

/-! ### 4. Counterexample Witness for Literal `0 < v_S^ρ` (`main.tex:524`) -/

/-- The identity unitary has zero influence on every subset `S ⊆ [n]`. -/
theorem influence_one_eq_zero {n : ℕ} (S : Finset (Fin n)) :
    influence (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) S = 0 := by
  rw [influence_eq_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hne0 : x ≠ 0 := by
    intro h0
    rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩
    have := mem_pauliSupport_iff.mp (Finset.mem_inter.mp hi).1
    exact this (by rw [h0]; rfl)
  have h1eq : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliString 0 := by
    ext a b
    rw [pauliString_apply, Matrix.one_apply]
    simp only [Pi.zero_apply, pauliMatrix_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      have hex : ∃ i : Fin n, a i ≠ b i := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [pauliCoeff_eq, h1eq, hsInner_pauliString]
  simp [hne0]

/-- **Counterexample witness to literal `0 < v_S^ρ` in `main.tex:524`**: for the identity
unitary `U = 1`, `Inf_1[·] = 0`, so `rhoSubsetInfluence 1 part S ρ = 0 ≤ ρ β / 4`, yet EVERY
sample transcript in the support of Algorithm 1 produces `v_S^ρ = 0` (violating strict
`0 < v_S^ρ`). -/
theorem rhoInfluenceEstimate_eq_zero_of_one {n l m : ℕ} (part : Fin n → Fin l)
    (S : Finset (Fin l)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {samples : Fin m → Finset (Fin l) × Bool}
    (hsupp : samples ∈ (rhoEstimatorPMF (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ)
      part ρ hρ0 hρ1 m).support) :
    rhoSubsetInfluence (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) part S ρ = 0 ∧
      rhoInfluenceEstimate S samples = 0 := by
  constructor
  · rw [rhoSubsetInfluence_eq_sum]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [influence_one_eq_zero, mul_zero]
  · rw [rhoInfluenceEstimate_eq]
    have hfalse : ∀ i : Fin m, (samples i).2 = false := by
      intro i
      have hi_supp : samples i ∈ (rhoEstimatorSamplePMF (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ)
          part ρ hρ0 hρ1).support :=
        (Cslib.Probability.PMF.mem_support_pi_iff _ samples).mp hsupp i
      rcases (PMF.mem_support_bind_iff _ _ _).mp hi_supp with ⟨S', _, hmap⟩
      rcases (PMF.mem_support_map_iff _ _ _).mp hmap with ⟨b, hb_supp, hEq⟩
      have hb_false : b = false := by
        by_contra hne
        have hbt : b = true := Bool.eq_true_of_not_eq_false hne
        subst hbt
        have hzero : influenceEstimatorPMF (1 : Matrix.unitaryGroup (Fin n → Bool) ℂ)
            (partUnion part S') true = 0 := by
          rw [influenceEstimatorPMF_eq_bernoulli, bernoulliPMF_true]
          have h1val : ((1 : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := rfl
          rw [h1val, influence_one_eq_zero, ENNReal.ofReal_zero]
        exact (PMF.mem_support_iff _ _).mp hb_supp hzero
      rw [← hEq, hb_false]
    have hnum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => (samples i).1 ⊆ S),
        if (samples i).2 then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hfalse i]
    rw [hnum, zero_div]

end Papers.arxiv_2411_02244
