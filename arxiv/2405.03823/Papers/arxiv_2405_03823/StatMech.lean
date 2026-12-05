module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Lotito, Miriam Aquaro, Chiara
   Marullo, "Learning in Associative Networks through Pavlovian Dynamics", arXiv:2405.03823
   (v1), https://arxiv.org/abs/2405.03823. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2405_03823.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Statistical Mechanics, Rademacher Summation, and Master-Equation Kernel

Equilibrium statistical mechanics, exact Rademacher coupling summation, quenched and annealed
cumulant identities, mean-field linearization, and synchronous master-equation kernel for
Lotito–Aquaro–Marullo, *Learning in Associative Networks through Pavlovian Dynamics*
(`arXiv:2405.03823v1`).

## Main declarations
- `pavlovHamiltonian_eq_offDiagSum`, `pavlovHamiltonian_eq_upperSum`,
  `quenchedPartition_zero_eq_isingPartition`, `sum_annealedGibbsWeight_eq_annealedPartition`,
  `annealedGibbsMeasure_real_singleton`, `annealedExpect_eq_sum`
- `annealedPartition_eq_cosh_prod`, `real_tanh_isingSpin_mul`,
  `real_tanh_isingSpin_mul_isingSpin`, `hasDerivAt_log_annealedPartition_T`,
  `hasDerivAt_log_annealedPartition_T_tanh`, `deriv_log_annealedPartition_T_zero`,
  `annealedExpect_coupling_eq_spin_mul_tanh`
- `hasDerivAt_log_quenchedPartition_t`, `deriv_log_quenchedPartition_t_zero`,
  `spin_fluctuation_identity`, `meanFieldQuenchedPartition_eq_prod_cosh`,
  `hasDerivAt_log_meanFieldQuenchedPartition_t`, `deriv_log_meanFieldQuenchedPartition_t_zero`
- `pavlovTransitionKernel_pos`, `pavlovTransitionKernel_nonneg`,
  `pavlovTransitionKernel_sum_eq_one`, `pavlovTransitionKernel_expect_spin`,
  `pavlovTransitionKernel_expect_coupling`, `masterEquation_rhs_spin`,
  `masterEquation_rhs_coupling`, `allPairsTransitionKernel_sum_zero`,
  `allPairsTransitionKernel_sum_ne_one_of_one`, `allPairsTransitionKernel_sum_ne_one_of_two`,
  `allPairsTransitionKernel_sum_ne_one_of_pos`, `exists_nondegenerate_statMech_model`

## Source correspondence
In `Arxiv-NEURCOMP-D-24-00105-Source.tex` (`arXiv:2405.03823v1`):
- Sec. `\ref{sec:SM}` (`eq:H`, `PNB`, `PartitionFunction`, `starting`, `eq:inducingZ`, `eq:a`,
  `eq:b`, lines 115–200).
- App. `\ref{sec:appA}` (`master`, `eq:process1`, `exps`, `preMFT`, lines 661–719).
- App. `\ref{sec:app0}` (`eq:starting_J`, `eq:mf`, lines 724–752).

## Formalization Notes
Lines 669/686 (Case 1): literal all-pairs product `\prod_{l,m}` fails normalization (`≠ 1` for
all `N > 0` at `β = 0`), repaired by `pavlovTransitionKernel` over `UpperPair N`. See
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2405_03823

open Finset Matrix MeasureTheory ProbabilityTheory

public section

section Helpers

private lemma sum_pi_bool_exp_eq_prod_cosh {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) :
    ∑ c : α → Bool, Real.exp (∑ p : α, a p * isingSpin (c p)) =
      ∏ p : α, (2 * Real.cosh (a p)) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun p (b : Bool) ↦ Real.exp (a p * isingSpin b))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one, Real.cosh_eq]
  ring

private lemma sum_pi_bool_coord_mul_prod {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Bool → ℝ) (i : α) (hf : ∀ k, ∑ b : Bool, f k b = 1) (w : Bool → ℝ) :
    ∑ c : α → Bool, w (c i) * ∏ k : α, f k (c k) = ∑ b : Bool, w b * f i b := by
  let g : α → Bool → ℝ := fun k b ↦ if k = i then w b * f k b else f k b
  have hprod : ∀ c : α → Bool, w (c i) * ∏ k : α, f k (c k) = ∏ k : α, g k (c k) := fun c ↦ by
    conv_lhs => rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (c k)) (Finset.mem_univ i)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (c k)) (Finset.mem_univ i)]
    have hgi : g i (c i) = w (c i) * f i (c i) := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    have hge : ∏ k ∈ Finset.univ.erase i, f k (c k) = ∏ k ∈ Finset.univ.erase i, g k (c k) :=
      Finset.prod_congr rfl fun k hk ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)).symm
    rw [hgi, ← hge, mul_assoc]
  simp_rw [hprod]
  rw [← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ b : Bool, g k b) (Finset.mem_univ i)]
  have hgi_sum : ∑ b : Bool, g i b = ∑ b : Bool, w b * f i b :=
    Finset.sum_congr rfl fun b _ ↦ ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hge_prod : ∏ k ∈ Finset.univ.erase i, ∑ b : Bool, g k b = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp_rw [show ∀ b, g k b = f k b from fun b ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)]
      exact hf k
  rw [hgi_sum, hge_prod, mul_one]

private lemma sum_pi_bool_prod_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Bool → ℝ) (hf : ∀ k, ∑ b : Bool, f k b = 1) :
    ∑ c : α → Bool, ∏ k : α, f k (c k) = 1 := by
  rw [← Fintype.prod_sum f]
  exact Finset.prod_eq_one fun k _ ↦ hf k

private lemma sum_quad_swap {α β : Type*} [Fintype α] [Fintype β]
    (w P : α → β → ℝ) (K : α → α → β → β → ℝ) :
    (∑ σ : α, ∑ c : β, w σ c * ∑ σ' : α, ∑ c' : β, P σ' c' * K σ' σ c' c) =
      ∑ σ' : α, ∑ c' : β, P σ' c' * ∑ σ : α, ∑ c : β, w σ c * K σ' σ c' c := by
  have hl : (∑ σ : α, ∑ c : β, w σ c * ∑ σ' : α, ∑ c' : β, P σ' c' * K σ' σ c' c) =
      ∑ x : α × β, ∑ y : α × β, w x.1 x.2 * (P y.1 y.2 * K y.1 x.1 y.2 x.2) := by
    rw [← Fintype.sum_prod_type' (fun σ c ↦ w σ c * ∑ σ' : α, ∑ c' : β, P σ' c' * K σ' σ c' c)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Fintype.sum_prod_type' (fun σ' c' ↦ P σ' c' * K σ' x.1 c' x.2), Finset.mul_sum]
  have hr : (∑ σ' : α, ∑ c' : β, P σ' c' * ∑ σ : α, ∑ c : β, w σ c * K σ' σ c' c) =
      ∑ y : α × β, ∑ x : α × β, P y.1 y.2 * (w x.1 x.2 * K y.1 x.1 y.2 x.2) := by
    rw [← Fintype.sum_prod_type' (fun σ' c' ↦ P σ' c' * ∑ σ : α, ∑ c : β, w σ c * K σ' σ c' c)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Fintype.sum_prod_type' (fun σ c ↦ w σ c * K y.1 σ y.2 c), Finset.mul_sum]
  rw [hl, hr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Helpers

section HamiltonianAndGibbs

/-- Two-point Pavlovian Hamiltonian expressed via off-diagonal neuron pairs `j ≠ i`. -/
theorem pavlovHamiltonian_eq_offDiagSum {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : IsCouplingMatrix J) (u : ℝ) (h : Fin N → ℝ) (σ : Fin N → Bool) :
    pavlovHamiltonian J u h σ =
      -(1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        J i j * isingSpin (σ i) * isingSpin (σ j)) - u * ∑ i : Fin N, h i * isingSpin (σ i) := by
  rw [pavlovHamiltonian_def, isingHamiltonian_def]
  have hquad : ∀ i : Fin N, (∑ j : Fin N, J i j * isingSpin (σ i) * isingSpin (σ j)) =
      ∑ j ∈ Finset.univ.erase i, J i j * isingSpin (σ i) * isingSpin (σ j) := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hJ.diag_zero i]; ring
  have hlin : (∑ i : Fin N, (u • h) i * isingSpin (σ i)) =
      u * ∑ i : Fin N, h i * isingSpin (σ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp_rw [hquad, hlin]

/-- Two-point Pavlovian Hamiltonian summed over strictly upper-triangular pairs `i < j`. -/
theorem pavlovHamiltonian_eq_upperSum {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : IsCouplingMatrix J) (u : ℝ) (h : Fin N → ℝ) (σ : Fin N → Bool) :
    pavlovHamiltonian J u h σ =
      -(∑ p : UpperPair N, J p.1.1 p.1.2 * isingSpin (σ p.1.1) * isingSpin (σ p.1.2)) -
        u * ∑ i : Fin N, h i * isingSpin (σ i) := by
  rw [pavlovHamiltonian_def, isingHamiltonian_def]
  let f : Fin N → Fin N → ℝ := fun i j ↦ J i j * isingSpin (σ i) * isingSpin (σ j)
  have hsym : ∀ i j, f j i = f i j := fun i j ↦ by simp only [f, hJ.apply_comm j i]; ring
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, f i j) =
      2 * ∑ p : UpperPair N, f p.1.1 p.1.2 := by
    have hprod : (∑ i : Fin N, ∑ j : Fin N, f i j) =
        ∑ x : Fin N × Fin N, ((if x.1 < x.2 then f x.1 x.2 else 0) +
          (if x.2 < x.1 then f x.1 x.2 else 0)) := by
      rw [← Fintype.sum_prod_type' (fun i j ↦ f i j)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [heq, f, hJ.diag_zero]
      · simp [hgt, not_lt_of_gt hgt]
    have hupper : (∑ x : Fin N × Fin N, if x.1 < x.2 then f x.1 x.2 else 0) =
        ∑ p : UpperPair N, f p.1.1 p.1.2 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
        (p := fun p : Fin N × Fin N ↦ p.1 < p.2)
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) (fun x ↦ f x.1 x.2)
    have hlower : (∑ x : Fin N × Fin N, if x.2 < x.1 then f x.1 x.2 else 0) =
        ∑ x : Fin N × Fin N, if x.1 < x.2 then f x.1 x.2 else 0 := by
      rw [← Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [hsym]
    rw [hprod, Finset.sum_add_distrib, hlower, hupper, two_mul]
  have hlin : (∑ i : Fin N, (u • h) i * isingSpin (σ i)) =
      u * ∑ i : Fin N, h i * isingSpin (σ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsplit, hlin]; ring

/-- At zero sources `t = 0` and `T = 0`, `quenchedPartition` reduces to `isingPartition`. -/
theorem quenchedPartition_zero_eq_isingPartition {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) :
    quenchedPartition β u h 0 0 J = isingPartition β J (u • h) := by
  rw [quenchedPartition_def, isingPartition_def,
    Subsingleton.elim (Fintype.ofFinite (Fin N → Bool)) inferInstance]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [quenchedSourceWeight_def, isingBoltzmannWeight_def, pavlovHamiltonian_def]; simp

/-- The sum of all annealed Gibbs weights equals `annealedPartition β u h 0 0`. -/
theorem sum_annealedGibbsWeight_eq_annealedPartition {N : ℕ} (β u : ℝ) (h : Fin N → ℝ) :
    (∑ ω : (Fin N → Bool) × (UpperPair N → Bool), annealedGibbsWeight β u h ω) =
      annealedPartition β u h 0 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, annealedPartition_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [quenchedPartition_def]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [annealedGibbsWeight_def, quenchedSourceWeight_def]; simp

/-- Real singleton probability under the joint annealed Boltzmann–Gibbs measure. -/
theorem annealedGibbsMeasure_real_singleton {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (σ : Fin N → Bool) (c : UpperPair N → Bool) :
    (annealedGibbsMeasure β u h).real {(σ, c)} =
      annealedGibbsWeight β u h (σ, c) / annealedPartition β u h 0 0 := by
  classical
  rw [annealedGibbsMeasure_def, latticeGibbsMeasure_real_apply
      (fun ω ↦ (annealedGibbsWeight_pos β u h ω).le),
    sum_annealedGibbsWeight_eq_annealedPartition]
  simp

/-- Finite-sum formula for `annealedExpect` normalized by `annealedPartition β u h 0 0`. -/
theorem annealedExpect_eq_sum {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (f : (Fin N → Bool) × (UpperPair N → Bool) → ℝ) :
    annealedExpect β u h f =
      (∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        annealedGibbsWeight β u h (σ, c) * f (σ, c)) / annealedPartition β u h 0 0 := by
  rw [annealedExpect_def, annealedGibbsMeasure_def,
    integral_latticeGibbsMeasure (fun ω ↦ (annealedGibbsWeight_pos β u h ω).le),
    Fintype.sum_prod_type, sum_annealedGibbsWeight_eq_annealedPartition]

end HamiltonianAndGibbs

section RademacherPartition

private lemma sum_c_quenchedSourceWeight_rademacherCoupling {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) (σ : Fin N → Bool) :
    ∑ c : UpperPair N → Bool, quenchedSourceWeight β u h t T (rademacherCoupling c) σ =
      Real.exp (∑ i : Fin N, (β * u * h i + t i) * isingSpin (σ i)) *
        ∏ p : UpperPair N,
          (2 * Real.cosh (β * isingSpin (σ p.1.1) * isingSpin (σ p.1.2) + T p)) := by
  have hterm : ∀ c : UpperPair N → Bool,
      quenchedSourceWeight β u h t T (rademacherCoupling c) σ =
        Real.exp (∑ i : Fin N, (β * u * h i + t i) * isingSpin (σ i)) *
          Real.exp (∑ p : UpperPair N,
            (β * isingSpin (σ p.1.1) * isingSpin (σ p.1.2) + T p) * isingSpin (c p)) := by
    intro c
    rw [quenchedSourceWeight_def,
      pavlovHamiltonian_eq_upperSum (isCouplingMatrix_rademacherCoupling c), ← Real.exp_add]
    congr 1
    simp_rw [fun p : UpperPair N ↦ rademacherCoupling_apply_lt c p.2]
    have h1 : (∑ i : Fin N, (β * u * h i + t i) * isingSpin (σ i)) =
        β * (u * ∑ i : Fin N, h i * isingSpin (σ i)) + ∑ i : Fin N, t i * isingSpin (σ i) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have h2 : (∑ p : UpperPair N,
          (β * isingSpin (σ p.1.1) * isingSpin (σ p.1.2) + T p) * isingSpin (c p)) =
        β * (∑ p : UpperPair N, isingSpin (c p) * isingSpin (σ p.1.1) * isingSpin (σ p.1.2)) +
          ∑ p : UpperPair N, T p * isingSpin (c p) := by
      simp_rw [add_mul]; rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h1, h2]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_pi_bool_exp_eq_prod_cosh]

/-- Exact Rademacher coupling summation expressing `annealedPartition` via `cosh` products. -/
theorem annealedPartition_eq_cosh_prod {N : ℕ} (β u : ℝ) (h t : Fin N → ℝ)
    (T : UpperPair N → ℝ) :
    annealedPartition β u h t T =
      ∑ σ : Fin N → Bool,
        Real.exp (∑ i : Fin N, (β * u * h i + t i) * isingSpin (σ i)) *
          ∏ p : UpperPair N,
            (2 * Real.cosh (β * isingSpin (σ p.1.1) * isingSpin (σ p.1.2) + T p)) := by
  rw [annealedPartition_def]; simp_rw [quenchedPartition_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ ↦ sum_c_quenchedSourceWeight_rademacherCoupling β u h t T σ

end RademacherPartition

section AnnealedCouplingDerivative

/-- Pulling an Ising spin factor `±1` out of `Real.tanh`. -/
theorem real_tanh_isingSpin_mul (b : Bool) (x : ℝ) :
    Real.tanh (isingSpin b * x) = isingSpin b * Real.tanh x := by
  cases b <;> simp [Real.tanh_neg]

/-- Pulling a product of two Ising spin factors `±1` out of `Real.tanh`. -/
theorem real_tanh_isingSpin_mul_isingSpin (b₁ b₂ : Bool) (x : ℝ) :
    Real.tanh (x * isingSpin b₁ * isingSpin b₂) =
      isingSpin b₁ * isingSpin b₂ * Real.tanh x := by
  cases b₁ <;> cases b₂ <;> simp [Real.tanh_neg]

/-- Derivative of `log (annealedPartition β u h 0 (update 0 p s))` at `s = 0` equals `⟨J_p⟩`. -/
theorem hasDerivAt_log_annealedPartition_T {N : ℕ} (β u : ℝ) (h : Fin N → ℝ) (p : UpperPair N) :
    HasDerivAt (fun s : ℝ ↦ Real.log (annealedPartition β u h 0 (Function.update 0 p s)))
      (annealedExpect β u h (fun ω ↦ isingSpin (ω.2 p))) 0 := by
  have hfun : (fun s : ℝ ↦ annealedPartition β u h 0 (Function.update 0 p s)) =
      fun s ↦ ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        annealedGibbsWeight β u h (σ, c) * Real.exp (s * isingSpin (c p)) := by
    ext s; rw [annealedPartition_def]; simp_rw [quenchedPartition_def]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [quenchedSourceWeight_def, annealedGibbsWeight_def, ← Real.exp_add]; congr 1
    have hT : (∑ q : UpperPair N, Function.update (0 : UpperPair N → ℝ) p s q *
          rademacherCoupling c q.1.1 q.1.2) = s * isingSpin (c p) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Function.update_self,
        rademacherCoupling_apply_lt c p.2]
      have h0 : ∀ q ∈ Finset.univ.erase p, Function.update (0 : UpperPair N → ℝ) p s q *
          rademacherCoupling c q.1.1 q.1.2 = 0 := fun q hq ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hq), Pi.zero_apply, zero_mul]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]
    simp [hT]
  have hd : HasDerivAt (fun s : ℝ ↦ annealedPartition β u h 0 (Function.update 0 p s))
      (∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        annealedGibbsWeight β u h (σ, c) * isingSpin (c p)) 0 := by
    rw [hfun]
    refine HasDerivAt.fun_sum fun σ _ ↦ HasDerivAt.fun_sum fun c _ ↦ ?_
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (isingSpin (c p))).exp.const_mul
      (annealedGibbsWeight β u h (σ, c)))
  refine (hd.log (annealedPartition_pos β u h 0 _).ne').congr_deriv ?_
  have hup : Function.update (0 : UpperPair N → ℝ) p 0 = 0 := by simp
  rw [hup, annealedExpect_eq_sum]

/-- Derivative of `log (annealedPartition β u h 0 (update 0 p s))` at `s = 0` equals
`⟨σ_i σ_j⟩ tanh β`. -/
theorem hasDerivAt_log_annealedPartition_T_tanh {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (p : UpperPair N) :
    HasDerivAt (fun s : ℝ ↦ Real.log (annealedPartition β u h 0 (Function.update 0 p s)))
      (annealedExpect β u h (fun ω ↦ isingSpin (ω.1 p.1.1) * isingSpin (ω.1 p.1.2)) *
        Real.tanh β) 0 := by
  let w : (Fin N → Bool) → ℝ := fun σ ↦ Real.exp (∑ i : Fin N, (β * u * h i) * isingSpin (σ i))
  let a : (Fin N → Bool) → UpperPair N → ℝ :=
    fun σ q ↦ β * isingSpin (σ q.1.1) * isingSpin (σ q.1.2)
  have hfun : (fun s : ℝ ↦ annealedPartition β u h 0 (Function.update 0 p s)) =
      fun s ↦ ∑ σ : Fin N → Bool,
        (w σ * ∏ q ∈ Finset.univ.erase p, (2 * Real.cosh (a σ q))) *
          (2 * Real.cosh (a σ p + s)) := by
    ext s; rw [annealedPartition_eq_cosh_prod]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpi : (∏ q : UpperPair N,
          (2 * Real.cosh (a σ q + Function.update (0 : UpperPair N → ℝ) p s q))) =
        (2 * Real.cosh (a σ p + s)) * ∏ q ∈ Finset.univ.erase p, (2 * Real.cosh (a σ q)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun q hq ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hq), Pi.zero_apply, add_zero]
    simp only [w, a, Pi.zero_apply, add_zero] at hpi ⊢; rw [hpi]; ring
  have hd : HasDerivAt (fun s : ℝ ↦ annealedPartition β u h 0 (Function.update 0 p s))
      (∑ σ : Fin N → Bool, Real.tanh (a σ p) *
        (∑ c : UpperPair N → Bool, annealedGibbsWeight β u h (σ, c))) 0 := by
    rw [hfun]; refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    have hcosh : HasDerivAt (fun s : ℝ ↦ 2 * Real.cosh (a σ p + s))
        (2 * Real.sinh (a σ p)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ a σ p + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      simpa using ((Real.hasDerivAt_cosh (a σ p + 0)).comp 0 h1).const_mul 2
    refine (hcosh.const_mul _).congr_deriv ?_
    have hsumc : (∑ c : UpperPair N → Bool, annealedGibbsWeight β u h (σ, c)) =
        w σ * ∏ q : UpperPair N, (2 * Real.cosh (a σ q)) := by
      have hq := sum_c_quenchedSourceWeight_rademacherCoupling β u h 0 0 σ
      have hl : (∑ c : UpperPair N → Bool, annealedGibbsWeight β u h (σ, c)) =
          ∑ c : UpperPair N → Bool, quenchedSourceWeight β u h 0 0 (rademacherCoupling c) σ :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [annealedGibbsWeight_def, quenchedSourceWeight_def]; simp
      rw [hl, hq]; simp [w, a]
    rw [hsumc, ← Finset.mul_prod_erase Finset.univ (fun q ↦ 2 * Real.cosh (a σ q))
      (Finset.mem_univ p)]
    have hsinh : 2 * Real.sinh (a σ p) = Real.tanh (a σ p) * (2 * Real.cosh (a σ p)) := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (a σ p)).ne']
    rw [hsinh]; ring
  refine (hd.log (annealedPartition_pos β u h 0 _).ne').congr_deriv ?_
  have hup : Function.update (0 : UpperPair N → ℝ) p 0 = 0 := by simp
  rw [hup, annealedExpect_eq_sum, div_mul_eq_mul_div]; congr 1; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [real_tanh_isingSpin_mul_isingSpin (σ p.1.1) (σ p.1.2) β, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp; ring

/-- Derivative of `log (annealedPartition β u h 0 (update 0 p s))` at `s = 0` equals `⟨J_p⟩`. -/
theorem deriv_log_annealedPartition_T_zero {N : ℕ} (β u : ℝ) (h : Fin N → ℝ) (p : UpperPair N) :
    deriv (fun s : ℝ ↦ Real.log (annealedPartition β u h 0 (Function.update 0 p s))) 0 =
      annealedExpect β u h (fun ω ↦ isingSpin (ω.2 p)) :=
  (hasDerivAt_log_annealedPartition_T β u h p).deriv

/-- Annealed equilibrium coupling identity `⟨J_{ij}⟩ = ⟨σ_i σ_j⟩ tanh β`. -/
theorem annealedExpect_coupling_eq_spin_mul_tanh {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (p : UpperPair N) :
    annealedExpect β u h (fun ω ↦ isingSpin (ω.2 p)) =
      annealedExpect β u h (fun ω ↦ isingSpin (ω.1 p.1.1) * isingSpin (ω.1 p.1.2)) *
        Real.tanh β :=
  (hasDerivAt_log_annealedPartition_T β u h p).unique
    (hasDerivAt_log_annealedPartition_T_tanh β u h p)

end AnnealedCouplingDerivative

section QuenchedAndMeanField

/-- Derivative of `log (quenchedPartition β u h (update 0 i s) 0 J)` at `s = 0` equals
`⟨σ_i⟩_{J fixed}`. -/
theorem hasDerivAt_log_quenchedPartition_t {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    HasDerivAt (fun s : ℝ ↦ Real.log (quenchedPartition β u h (Function.update 0 i s) 0 J))
      (quenchedExpect β u J h (fun σ ↦ isingSpin (σ i))) 0 := by
  have hfun : (fun s : ℝ ↦ quenchedPartition β u h (Function.update 0 i s) 0 J) =
      fun s ↦ ∑ σ : Fin N → Bool,
        isingBoltzmannWeight β J (u • h) σ * Real.exp (s * isingSpin (σ i)) := by
    ext s; rw [quenchedPartition_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [quenchedSourceWeight_def, isingBoltzmannWeight_def, pavlovHamiltonian_def, ← Real.exp_add]
    congr 1
    have ht : (∑ k : Fin N, Function.update (0 : Fin N → ℝ) i s k * isingSpin (σ k)) =
        s * isingSpin (σ i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have h0 : ∀ k ∈ Finset.univ.erase i,
          Function.update (0 : Fin N → ℝ) i s k * isingSpin (σ k) = 0 := fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Pi.zero_apply, zero_mul]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, add_zero]
    simp [ht]
  have hd : HasDerivAt (fun s : ℝ ↦ quenchedPartition β u h (Function.update 0 i s) 0 J)
      (∑ σ : Fin N → Bool, isingBoltzmannWeight β J (u • h) σ * isingSpin (σ i)) 0 := by
    rw [hfun]; refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (isingSpin (σ i))).exp.const_mul
      (isingBoltzmannWeight β J (u • h) σ))
  refine (hd.log (quenchedPartition_pos β u h _ 0 J).ne').congr_deriv ?_
  have hup : Function.update (0 : Fin N → ℝ) i 0 = 0 := by simp
  rw [hup, quenchedPartition_zero_eq_isingPartition, quenchedExpect_def, isingExpect_eq_sum,
    Subsingleton.elim (Fintype.ofFinite (Fin N → Bool)) inferInstance]

/-- Derivative of `log (quenchedPartition β u h (update 0 i s) 0 J)` at `s = 0` equals
`⟨σ_i⟩_{J fixed}`. -/
theorem deriv_log_quenchedPartition_t_zero {N : ℕ} (β u : ℝ) (h : Fin N → ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    deriv (fun s : ℝ ↦ Real.log (quenchedPartition β u h (Function.update 0 i s) 0 J)) 0 =
      quenchedExpect β u J h (fun σ ↦ isingSpin (σ i)) :=
  (hasDerivAt_log_quenchedPartition_t β u h J i).deriv

/-- Algebraic fluctuation decomposition for spin products `s₁ * s₂`. -/
theorem spin_fluctuation_identity (s₁ s₂ m₁ m₂ : ℝ) :
    s₁ * s₂ = (s₁ - m₁) * (s₂ - m₂) + s₁ * m₂ + m₁ * s₂ - m₁ * m₂ := by
  ring

/-- Factorization of `meanFieldQuenchedPartition` as a product of hyperbolic cosines. -/
theorem meanFieldQuenchedPartition_eq_prod_cosh {N : ℕ} (β u : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (h t m : Fin N → ℝ) :
    meanFieldQuenchedPartition β u J h t m =
      ∏ k : Fin N,
        (2 * Real.cosh (β * (∑ l ∈ Finset.univ.erase k, J k l * m l + u * h k) + t k)) := by
  rw [meanFieldQuenchedPartition_def]
  exact sum_pi_bool_exp_eq_prod_cosh
    (fun k : Fin N ↦ β * (∑ l ∈ Finset.univ.erase k, J k l * m l + u * h k) + t k)

/-- Derivative of `log (meanFieldQuenchedPartition β u J h (update 0 i s) m)` at `s = 0`. -/
theorem hasDerivAt_log_meanFieldQuenchedPartition_t {N : ℕ} (β u : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (h m : Fin N → ℝ) (i : Fin N) :
    HasDerivAt
      (fun s : ℝ ↦ Real.log (meanFieldQuenchedPartition β u J h (Function.update 0 i s) m))
      (Real.tanh (β * (∑ l ∈ Finset.univ.erase i, J i l * m l + u * h i))) 0 := by
  let a : Fin N → ℝ := fun k ↦ β * (∑ l ∈ Finset.univ.erase k, J k l * m l + u * h k)
  have hlog : (fun s : ℝ ↦
        Real.log (meanFieldQuenchedPartition β u J h (Function.update 0 i s) m)) =
      fun s ↦ (Real.log 2 + Real.log (Real.cosh (a i + s))) +
        ∑ k ∈ Finset.univ.erase i, Real.log (2 * Real.cosh (a k)) := by
    ext s
    rw [meanFieldQuenchedPartition_eq_prod_cosh,
      Real.log_prod (fun k _ ↦ mul_ne_zero two_ne_zero (Real.cosh_pos _).ne'),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      Real.log_mul two_ne_zero (Real.cosh_pos _).ne']
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Pi.zero_apply, add_zero]
  rw [hlog]
  have h1 : HasDerivAt (fun s : ℝ ↦ a i + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (a i)
  have h2 := (Real.hasDerivAt_log_cosh (a i + 0)).comp 0 h1
  exact ((h2.const_add (Real.log 2)).add_const _).congr_deriv (by simp [a])

/-- `deriv` form of the mean-field quenched spin self-consistency derivative at `t = 0`. -/
theorem deriv_log_meanFieldQuenchedPartition_t_zero {N : ℕ} (β u : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (h m : Fin N → ℝ) (i : Fin N) :
    deriv
      (fun s : ℝ ↦ Real.log (meanFieldQuenchedPartition β u J h (Function.update 0 i s) m)) 0 =
      Real.tanh (β * (∑ l ∈ Finset.univ.erase i, J i l * m l + u * h i)) :=
  (hasDerivAt_log_meanFieldQuenchedPartition_t β u J h m i).deriv

end QuenchedAndMeanField

section MasterEquationKernel

private lemma one_add_isingSpin_mul_tanh_pos (b : Bool) (x : ℝ) :
    0 < (1 / 2 : ℝ) * (1 + isingSpin b * Real.tanh x) := by
  refine mul_pos (by norm_num) ?_
  cases b
  · simp only [isingSpin_false, neg_one_mul, ← sub_eq_add_neg, Real.one_sub_tanh]
    exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
  · simp only [isingSpin_true, one_mul, Real.one_add_tanh]
    exact div_pos (Real.exp_pos _) (Real.cosh_pos _)

private lemma sum_bool_half_one_add_tanh (x : ℝ) :
    ∑ b : Bool, (1 / 2 : ℝ) * (1 + isingSpin b * Real.tanh x) = 1 := by
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false]; ring

private lemma sum_bool_isingSpin_mul_half_one_add_tanh (x : ℝ) :
    ∑ b : Bool, isingSpin b * ((1 / 2 : ℝ) * (1 + isingSpin b * Real.tanh x)) =
      Real.tanh x := by
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false]; ring

/-- Strict positivity of the synchronous master-equation transition kernel. -/
theorem pavlovTransitionKernel_pos {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' σ : Fin N → Bool) (c' c : UpperPair N → Bool) :
    0 < pavlovTransitionKernel β h σ' σ c' c := by
  rw [pavlovTransitionKernel_def]
  refine mul_pos (Finset.prod_pos fun p _ ↦ ?_) (Finset.prod_pos fun i _ ↦ ?_)
  · rw [show β * isingSpin (c p) * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2) =
        isingSpin (c p) * (β * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2)) by ring,
      real_tanh_isingSpin_mul]
    exact one_add_isingSpin_mul_tanh_pos _ _
  · exact one_add_isingSpin_mul_tanh_pos _ _

/-- Nonnegativity of the synchronous master-equation transition kernel. -/
theorem pavlovTransitionKernel_nonneg {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' σ : Fin N → Bool) (c' c : UpperPair N → Bool) :
    0 ≤ pavlovTransitionKernel β h σ' σ c' c :=
  (pavlovTransitionKernel_pos β h σ' σ c' c).le

private lemma pavlovCouplingProd_eq {N : ℕ} (β : ℝ) (σ' : Fin N → Bool)
    (c : UpperPair N → Bool) :
    (∏ p : UpperPair N, (1 / 2 : ℝ) *
      (1 + Real.tanh (β * isingSpin (c p) * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2)))) =
    ∏ p : UpperPair N, (1 / 2 : ℝ) *
      (1 + isingSpin (c p) * Real.tanh (β * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2))) :=
  Finset.prod_congr rfl fun p _ ↦ by
    rw [show β * isingSpin (c p) * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2) =
      isingSpin (c p) * (β * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2)) by ring,
      real_tanh_isingSpin_mul]

private lemma sum_c_pavlovCouplingFactor_eq_one {N : ℕ} (β : ℝ) (σ' : Fin N → Bool) :
    ∑ c : UpperPair N → Bool, ∏ p : UpperPair N, (1 / 2 : ℝ) *
        (1 + Real.tanh (β * isingSpin (c p) * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2))) =
      1 := by
  simp_rw [pavlovCouplingProd_eq]
  exact sum_pi_bool_prod_eq_one (fun (p : UpperPair N) (b : Bool) ↦ (1 / 2 : ℝ) *
    (1 + isingSpin b * Real.tanh (β * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2))))
    fun _ ↦ sum_bool_half_one_add_tanh _

private lemma sum_σ_pavlovSpinFactor_eq_one {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' : Fin N → Bool) (c' : UpperPair N → Bool) :
    ∑ σ : Fin N → Bool, ∏ i : Fin N, (1 / 2 : ℝ) * (1 + isingSpin (σ i) *
        Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i)) =
      1 :=
  sum_pi_bool_prod_eq_one (fun (i : Fin N) (b : Bool) ↦ (1 / 2 : ℝ) * (1 + isingSpin b *
    Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i)))
    fun _ ↦ sum_bool_half_one_add_tanh _

/-- Normalization of the synchronous master-equation transition kernel over `(σ, c)`. -/
theorem pavlovTransitionKernel_sum_eq_one {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' : Fin N → Bool) (c' : UpperPair N → Bool) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool, pavlovTransitionKernel β h σ' σ c' c = 1 := by
  have hprod : (∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        pavlovTransitionKernel β h σ' σ c' c) =
      (∑ σ : Fin N → Bool, ∏ i : Fin N, (1 / 2 : ℝ) * (1 + isingSpin (σ i) *
        Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i))) *
      (∑ c : UpperPair N → Bool, ∏ p : UpperPair N, (1 / 2 : ℝ) *
        (1 + Real.tanh (β * isingSpin (c p) * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2)))) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      rw [pavlovTransitionKernel_def, mul_comm]
  rw [hprod, sum_σ_pavlovSpinFactor_eq_one, sum_c_pavlovCouplingFactor_eq_one, mul_one]

/-- Conditional expectation of neuron spin `σ_i` under `pavlovTransitionKernel`. -/
theorem pavlovTransitionKernel_expect_spin {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' : Fin N → Bool) (c' : UpperPair N → Bool) (i : Fin N) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        isingSpin (σ i) * pavlovTransitionKernel β h σ' σ c' c =
      Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i) := by
  have hprod : (∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        isingSpin (σ i) * pavlovTransitionKernel β h σ' σ c' c) =
      (∑ σ : Fin N → Bool, isingSpin (σ i) * ∏ k : Fin N, (1 / 2 : ℝ) * (1 + isingSpin (σ k) *
        Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' k j * isingSpin (σ' j)) + β * h k))) *
      (∑ c : UpperPair N → Bool, ∏ p : UpperPair N, (1 / 2 : ℝ) *
        (1 + Real.tanh (β * isingSpin (c p) * isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2)))) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      rw [pavlovTransitionKernel_def]; ring
  rw [hprod, sum_c_pavlovCouplingFactor_eq_one, mul_one,
    sum_pi_bool_coord_mul_prod (fun (k : Fin N) (b : Bool) ↦ (1 / 2 : ℝ) * (1 + isingSpin b *
      Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' k j * isingSpin (σ' j)) + β * h k)))
      i (fun _ ↦ sum_bool_half_one_add_tanh _) isingSpin,
    sum_bool_isingSpin_mul_half_one_add_tanh]

/-- Conditional expectation of upper-triangular coupling `J_p` under `pavlovTransitionKernel`. -/
theorem pavlovTransitionKernel_expect_coupling {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (σ' : Fin N → Bool) (c' : UpperPair N → Bool) (p : UpperPair N) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        rademacherCoupling c p.1.1 p.1.2 * pavlovTransitionKernel β h σ' σ c' c =
      isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2) * Real.tanh β := by
  have hprod : (∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
        rademacherCoupling c p.1.1 p.1.2 * pavlovTransitionKernel β h σ' σ c' c) =
      (∑ σ : Fin N → Bool, ∏ i : Fin N, (1 / 2 : ℝ) * (1 + isingSpin (σ i) *
        Real.tanh (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i))) *
      (∑ c : UpperPair N → Bool, isingSpin (c p) * ∏ q : UpperPair N, (1 / 2 : ℝ) *
        (1 + isingSpin (c q) * Real.tanh (β * isingSpin (σ' q.1.1) * isingSpin (σ' q.1.2)))) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [pavlovTransitionKernel_def, rademacherCoupling_apply_lt c p.2, pavlovCouplingProd_eq]
    ring
  rw [hprod, sum_σ_pavlovSpinFactor_eq_one, one_mul,
    sum_pi_bool_coord_mul_prod (fun (q : UpperPair N) (b : Bool) ↦ (1 / 2 : ℝ) *
      (1 + isingSpin b * Real.tanh (β * isingSpin (σ' q.1.1) * isingSpin (σ' q.1.2))))
      p (fun _ ↦ sum_bool_half_one_add_tanh _) isingSpin,
    sum_bool_isingSpin_mul_half_one_add_tanh]
  exact real_tanh_isingSpin_mul_isingSpin (σ' p.1.1) (σ' p.1.2) β

private lemma masterEquation_rhs_general {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (w P : (Fin N → Bool) → (UpperPair N → Bool) → ℝ) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool, w σ c *
        (∑ σ' : Fin N → Bool, ∑ c' : UpperPair N → Bool,
          (P σ' c' * pavlovTransitionKernel β h σ' σ c' c -
            P σ c * pavlovTransitionKernel β h σ σ' c c')) =
      -(∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool, w σ c * P σ c) +
        ∑ σ' : Fin N → Bool, ∑ c' : UpperPair N → Bool, P σ' c' *
          ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
            w σ c * pavlovTransitionKernel β h σ' σ c' c := by
  have h1 : ∀ σ c, (∑ σ' : Fin N → Bool, ∑ c' : UpperPair N → Bool,
      P σ c * pavlovTransitionKernel β h σ σ' c c') = P σ c := fun σ c ↦ by
    simp_rw [← Finset.mul_sum, pavlovTransitionKernel_sum_eq_one, mul_one]
  simp_rw [Finset.sum_sub_distrib, h1, mul_sub, Finset.sum_sub_distrib]
  rw [sum_quad_swap w P (pavlovTransitionKernel β h)]; ring

/-- Master-equation expectation step for neuron spin `σ_i`. -/
theorem masterEquation_rhs_spin {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (P : (Fin N → Bool) → (UpperPair N → Bool) → ℝ) (i : Fin N) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool, isingSpin (σ i) *
        (∑ σ' : Fin N → Bool, ∑ c' : UpperPair N → Bool,
          (P σ' c' * pavlovTransitionKernel β h σ' σ c' c -
            P σ c * pavlovTransitionKernel β h σ σ' c c')) =
      -(∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool, isingSpin (σ i) * P σ c) +
        ∑ σ' : Fin N → Bool, ∑ c' : UpperPair N → Bool, P σ' c' * Real.tanh
          (β * (∑ j : Fin N, rademacherCoupling c' i j * isingSpin (σ' j)) + β * h i) := by
  rw [masterEquation_rhs_general]
  congr 1; refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [pavlovTransitionKernel_expect_spin]

/-- Master-equation expectation step for upper-triangular synaptic coupling `J_p`. -/
theorem masterEquation_rhs_coupling {N : ℕ} (β : ℝ) (h : Fin N → ℝ)
    (P : (Fin N → Bool) → (UpperPair N → Bool) → ℝ) (p : UpperPair N) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool, rademacherCoupling c p.1.1 p.1.2 *
        (∑ σ' : Fin N → Bool, ∑ c' : UpperPair N → Bool,
          (P σ' c' * pavlovTransitionKernel β h σ' σ c' c -
            P σ c * pavlovTransitionKernel β h σ σ' c c')) =
      -(∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
          rademacherCoupling c p.1.1 p.1.2 * P σ c) +
        ∑ σ' : Fin N → Bool, ∑ c' : UpperPair N → Bool,
          P σ' c' * (isingSpin (σ' p.1.1) * isingSpin (σ' p.1.2) * Real.tanh β) := by
  rw [masterEquation_rhs_general]
  congr 1; refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [pavlovTransitionKernel_expect_coupling]

/-- Total mass of the literal all-pairs kernel at `β = 0`. -/
theorem allPairsTransitionKernel_sum_zero {N : ℕ} (h : Fin N → ℝ) (σ' : Fin N → Bool)
    (c' : UpperPair N → Bool) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool, allPairsTransitionKernel 0 h σ' σ c' c =
      (2 : ℝ) ^ Fintype.card (UpperPair N) * (1 / 2 : ℝ) ^ (N * N) := by
  have heval : ∀ σ c, allPairsTransitionKernel 0 h σ' σ c' c =
      (1 / 2 : ℝ) ^ (N * N) * (1 / 2 : ℝ) ^ N := fun σ c ↦ by
    rw [allPairsTransitionKernel_def]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  calc
    (2 : ℝ) ^ N * ((2 : ℝ) ^ Fintype.card (UpperPair N) * ((1 / 2 : ℝ) ^ (N * N) *
        (1 / 2 : ℝ) ^ N))
      = ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) *
          ((2 : ℝ) ^ Fintype.card (UpperPair N) * (1 / 2 : ℝ) ^ (N * N)) := by ring
    _ = (2 : ℝ) ^ Fintype.card (UpperPair N) * (1 / 2 : ℝ) ^ (N * N) := by rw [hpow, one_mul]

/-- Erratum counterexample (`N = 1`): the literal all-pairs formula sums to `1 / 2 ≠ 1`. -/
theorem allPairsTransitionKernel_sum_ne_one_of_one (h : Fin 1 → ℝ) (σ' : Fin 1 → Bool)
    (c' : UpperPair 1 → Bool) :
    (∑ σ : Fin 1 → Bool, ∑ c : UpperPair 1 → Bool,
        allPairsTransitionKernel 0 h σ' σ c' c) = 1 / 2 ∧
      (∑ σ : Fin 1 → Bool, ∑ c : UpperPair 1 → Bool,
        allPairsTransitionKernel 0 h σ' σ c' c) ≠ 1 := by
  have hempty : IsEmpty (UpperPair 1) := ⟨fun ⟨⟨a, b⟩, hab⟩ ↦ by omega⟩
  rw [allPairsTransitionKernel_sum_zero, Fintype.card_eq_zero]; norm_num

/-- Erratum counterexample (`N = 2`): the literal all-pairs formula sums to `1 / 8 ≠ 1`. -/
theorem allPairsTransitionKernel_sum_ne_one_of_two (h : Fin 2 → ℝ) (σ' : Fin 2 → Bool)
    (c' : UpperPair 2 → Bool) :
    (∑ σ : Fin 2 → Bool, ∑ c : UpperPair 2 → Bool,
        allPairsTransitionKernel 0 h σ' σ c' c) = 1 / 8 ∧
      (∑ σ : Fin 2 → Bool, ∑ c : UpperPair 2 → Bool,
        allPairsTransitionKernel 0 h σ' σ c' c) ≠ 1 := by
  have heqv : UpperPair 2 ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨(0, 1), by decide⟩,
      fun ⟨⟨a, b⟩, hab⟩ ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by revert hab; decide),
      fun _ ↦ rfl⟩
  rw [allPairsTransitionKernel_sum_zero, Fintype.card_congr heqv, Fintype.card_unit]; norm_num

/-- Erratum counterexample (`N > 0`): the literal all-pairs formula fails normalization at
`β = 0`. -/
theorem allPairsTransitionKernel_sum_ne_one_of_pos {N : ℕ} (hN : 0 < N) (h : Fin N → ℝ)
    (σ' : Fin N → Bool) (c' : UpperPair N → Bool) :
    ∑ σ : Fin N → Bool, ∑ c : UpperPair N → Bool,
      allPairsTransitionKernel 0 h σ' σ c' c ≠ 1 := by
  rw [allPairsTransitionKernel_sum_zero]
  have hlt : Fintype.card (UpperPair N) < N * N := by
    have hsub := Fintype.card_subtype_lt (p := fun x : Fin N × Fin N ↦ x.1 < x.2)
      (x := (⟨0, hN⟩, ⟨0, hN⟩)) (by simp)
    exact hsub.trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])
  have hlt_pow : (2 : ℝ) ^ Fintype.card (UpperPair N) < (2 : ℝ) ^ (N * N) :=
    pow_lt_pow_right₀ (by norm_num) hlt
  have hprod_lt : (2 : ℝ) ^ Fintype.card (UpperPair N) * (1 / 2 : ℝ) ^ (N * N) < 1 := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (N * N) := by positivity
    have h1 : (2 : ℝ) ^ (N * N) * (1 / 2 : ℝ) ^ (N * N) = 1 := by rw [← mul_pow]; norm_num
    linarith [mul_lt_mul_of_pos_right hlt_pow hpos]
  exact hprod_lt.ne

end MasterEquationKernel

section NonVacuity

/-- Non-vacuity witness for `N = 2` with non-degenerate parameters `β ≠ 0`, `u ≠ 0`, `h ≠ 0`,
and `J 0 1 ≠ 0` satisfying the annealed, quenched, mean-field, and master-equation identities. -/
theorem exists_nondegenerate_statMech_model :
    ∃ (β u : ℝ) (h : Fin 2 → ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin 2 → ℝ)
      (p : UpperPair 2) (σ' : Fin 2 → Bool) (c' : UpperPair 2 → Bool),
      β ≠ 0 ∧ u ≠ 0 ∧ h ≠ 0 ∧ IsCouplingMatrix J ∧ J 0 1 ≠ 0 ∧
        annealedExpect β u h (fun ω ↦ isingSpin (ω.2 p)) =
          annealedExpect β u h (fun ω ↦ isingSpin (ω.1 p.1.1) * isingSpin (ω.1 p.1.2)) *
            Real.tanh β ∧
        deriv (fun s : ℝ ↦ Real.log (quenchedPartition β u h (Function.update 0 0 s) 0 J)) 0 =
          quenchedExpect β u J h (fun σ ↦ isingSpin (σ 0)) ∧
        deriv (fun s : ℝ ↦
            Real.log (meanFieldQuenchedPartition β u J h (Function.update 0 0 s) m)) 0 =
          Real.tanh (β * (∑ l ∈ Finset.univ.erase 0, J 0 l * m l + u * h 0)) ∧
        ∑ σ : Fin 2 → Bool, ∑ c : UpperPair 2 → Bool,
            pavlovTransitionKernel β h σ' σ c' c = 1 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := rademacherCoupling (fun _ ↦ true)
  refine ⟨1, 1, fun _ ↦ 1, J, fun _ ↦ 1 / 2, ⟨(0, 1), by decide⟩,
    fun _ ↦ true, fun _ ↦ true, one_ne_zero, one_ne_zero, ?_,
    isCouplingMatrix_rademacherCoupling _, ?_,
    annealedExpect_coupling_eq_spin_mul_tanh 1 1 (fun _ ↦ 1) ⟨(0, 1), by decide⟩,
    deriv_log_quenchedPartition_t_zero 1 1 (fun _ ↦ 1) J 0,
    deriv_log_meanFieldQuenchedPartition_t_zero 1 1 J (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0,
    pavlovTransitionKernel_sum_eq_one 1 (fun _ ↦ 1) (fun _ ↦ true) (fun _ ↦ true)⟩
  · intro h0; have hval := congrFun h0 0; norm_num at hval
  · have hlt : (0 : Fin 2) < 1 := by decide
    simp [J, hlt]

end NonVacuity

end

end Papers.arxiv_2405_03823
