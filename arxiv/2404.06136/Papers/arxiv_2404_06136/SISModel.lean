module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Robin Sieber, Efe Balta,
   Dominic Liao-McPherson, John Lygeros, "Inexact Policy Iteration Methods for Large-Scale
   Markov Decision Processes", arXiv:2404.06136, https://arxiv.org/abs/2404.06136. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06136.MinResGMRES

/-!
# Dynamic SIS Infectious Disease MDP Model

This module formalizes Section 5.1 (`\label{subsec: SIS_model}`, `\label{eq: SIS_dynamics}`) of
Matilde Gargiani, Robin Sieber, Efe Balta, Dominic Liao-McPherson, and John Lygeros, *Inexact Policy
Iteration Methods for Large-Scale Markov Decision Processes* (`arXiv:2404.06136v1`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.06136».SISEpidemic`: dynamic
  Susceptible–Infectious–Susceptible (SIS) epidemic MDP over `Fin (N + 1)` susceptible counts and
  action space `A`.
- `Papers.«arxiv-2404.06136».SISEpidemic.sisStageCost`,
  `Papers.«arxiv-2404.06136».SISEpidemic.sisInfectionProb`,
  `Papers.«arxiv-2404.06136».SISEpidemic.sisTransition`,
  `Papers.«arxiv-2404.06136».SISEpidemic.isMDPTransitionKernel_sisTransition`,
  `Papers.«arxiv-2404.06136».SISEpidemic.sisTransition_last_last`,
  `Papers.«arxiv-2404.06136».SISEpidemic.toDiscountedMDP`: multi-objective stage cost, exponential
  infection probability `q(s, a)`, Binomial driving-event transition kernel, disease-free absorbing
  state `Fin.last N`, and canonical `DiscountedMDP` instantiation.
- `Papers.«arxiv-2404.06136».SISAction`,
  `Papers.«arxiv-2404.06136».exampleSISEpidemic`,
  `Papers.«arxiv-2404.06136».exampleSISMDP`,
  `Papers.«arxiv-2404.06136».exampleSISMDP_nondegenerate`: concrete `Fin 5 × Fin 4` hygiene and
  social-distancing action space and joint non-vacuity witness for `N ≥ 2` and `γ ∈ (0, 1)`.

## Source correspondence

- `sn-article.tex:1434-1458` (`\label{subsec: SIS_model}`, `\label{eq: SIS_dynamics}`):
  `SISEpidemic`, Binomial transition kernel, absorbing disease-free state `N`, and `Fin 5 × Fin 4`
  non-degenerate instance.
-/

@[expose] public section

namespace Papers.arxiv_2404_06136

open Finset ProbabilityTheory

/-! ### Dynamic SIS Infectious Disease MDP and Joint Non-Vacuity -/

/-- Dynamic Susceptible–Infectious–Susceptible (SIS) infectious disease epidemic over population
`N` (`Fin (N + 1)` susceptible counts) and action space `A`, with `beta (Fin.last N) = 0` so the
disease-free state `s = N` is absorbing. -/
structure SISEpidemic (N : ℕ) (A : Type*) where
  /-- Financial cost weight `w_f ≥ 0`. -/
  w_f : ℝ
  /-- Quality-of-life weight `w_q ≥ 0`. -/
  w_q : ℝ
  /-- Medical treatment cost weight `w_h ≥ 0`. -/
  w_h : ℝ
  /-- Financial cost `c_f : A → ℝ` of hygiene and social distancing measures. -/
  c_f : A → ℝ
  /-- Quality-of-life score `c_q : A → [0, 1]`. -/
  c_q : A → ℝ
  /-- Medical treatment cost `c_h : Fin (N + 1) → ℝ`. -/
  c_h : Fin (N + 1) → ℝ
  /-- Per-contact transmission probability `ψ(a) ≥ 0`. -/
  psi : A → ℝ
  /-- Contact rate `λ(a) ≥ 0`. -/
  lam : A → ℝ
  /-- Infectious-interaction probability factor `β(s) ≥ 0`. -/
  beta : Fin (N + 1) → ℝ
  /-- Non-negativity `0 ≤ w_f`. -/
  w_f_nonneg : 0 ≤ w_f
  /-- Non-negativity `0 ≤ w_q`. -/
  w_q_nonneg : 0 ≤ w_q
  /-- Non-negativity `0 ≤ w_h`. -/
  w_h_nonneg : 0 ≤ w_h
  /-- Range condition `c_q(a) ∈ [0, 1]`. -/
  c_q_mem : ∀ a, c_q a ∈ Set.Icc (0 : ℝ) 1
  /-- Non-negativity `0 ≤ ψ(a)`. -/
  psi_nonneg : ∀ a, 0 ≤ psi a
  /-- Non-negativity `0 ≤ λ(a)`. -/
  lam_nonneg : ∀ a, 0 ≤ lam a
  /-- Non-negativity `0 ≤ β(s)`. -/
  beta_nonneg : ∀ s, 0 ≤ beta s
  /-- Disease-free boundary condition `β(N) = 0`. -/
  beta_last : beta (Fin.last N) = 0

namespace SISEpidemic

variable {N : ℕ} {A : Type*} (P : SISEpidemic N A)

/-- Multi-objective stage cost `g(s, a) = w_f c_f(a) - w_q c_q(a) + w_h c_h(s)`. -/
def sisStageCost (s : Fin (N + 1)) (a : A) : ℝ :=
  P.w_f * P.c_f a - P.w_q * P.c_q a + P.w_h * P.c_h s
/-- Definitional unfolding of `SISEpidemic.sisStageCost`. -/
theorem sisStageCost_def (s : Fin (N + 1)) (a : A) :
    P.sisStageCost s a = P.w_f * P.c_f a - P.w_q * P.c_q a + P.w_h * P.c_h s := rfl
/-- Per-susceptible infection probability `q(s, a) = 1 - exp(-λ(a) β(s) ψ(a))`. -/
noncomputable def sisInfectionProb (s : Fin (N + 1)) (a : A) : ℝ :=
  1 - Real.exp (-P.lam a * P.beta s * P.psi a)
/-- Definitional unfolding of `SISEpidemic.sisInfectionProb`. -/
theorem sisInfectionProb_def (s : Fin (N + 1)) (a : A) :
    P.sisInfectionProb s a = 1 - Real.exp (-P.lam a * P.beta s * P.psi a) := rfl

/-- Every SIS infection probability lies in `[0, 1]`. -/
theorem sisInfectionProb_mem_Icc (s : Fin (N + 1)) (a : A) :
    P.sisInfectionProb s a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sisInfectionProb_def]
  have hprod : 0 ≤ P.lam a * P.beta s * P.psi a :=
    mul_nonneg (mul_nonneg (P.lam_nonneg a) (P.beta_nonneg s)) (P.psi_nonneg a)
  have hexp_le : Real.exp (-P.lam a * P.beta s * P.psi a) ≤ 1 := by
    rw [show -P.lam a * P.beta s * P.psi a = -(P.lam a * P.beta s * P.psi a) by ring]
    exact Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨sub_nonneg.mpr hexp_le, by linarith [Real.exp_pos (-P.lam a * P.beta s * P.psi a)]⟩

/-- At the disease-free state `Fin.last N`, the infection probability vanishes. -/
@[simp] theorem sisInfectionProb_last (a : A) : P.sisInfectionProb (Fin.last N) a = 0 := by
  simp [sisInfectionProb_def, P.beta_last]

/-- State transition kernel `P(s, a, s') = P(I(t) = N - s' | s, a)` under unit-time recovery
and Binomial driving-event distribution `I(t) ~ Bin(s, q(s, a))`. -/
noncomputable def sisTransition (s : Fin (N + 1)) (a : A) (s' : Fin (N + 1)) : ℝ :=
  if N - s'.val ≤ s.val then
    (Nat.choose s.val (N - s'.val) : ℝ) * (P.sisInfectionProb s a) ^ (N - s'.val) *
      (1 - P.sisInfectionProb s a) ^ (s.val - (N - s'.val))
  else 0
/-- Definitional unfolding of `SISEpidemic.sisTransition`. -/
theorem sisTransition_def (s : Fin (N + 1)) (a : A) (s' : Fin (N + 1)) :
    P.sisTransition s a s' =
      if N - s'.val ≤ s.val then
        (Nat.choose s.val (N - s'.val) : ℝ) * (P.sisInfectionProb s a) ^ (N - s'.val) *
          (1 - P.sisInfectionProb s a) ^ (s.val - (N - s'.val))
      else 0 := rfl

/-- `P.sisTransition` is a valid row-stochastic MDP transition kernel via the Binomial theorem. -/
theorem isMDPTransitionKernel_sisTransition : IsMDPTransitionKernel P.sisTransition := by
  rw [isMDPTransitionKernel_iff]; intro a; refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [sisTransition_def]; split_ifs
    · obtain ⟨_, hq1⟩ := P.sisInfectionProb_mem_Icc s a
      have h1q : 0 ≤ 1 - P.sisInfectionProb s a := sub_nonneg.mpr hq1; positivity
    · exact le_rfl
  · set q := P.sisInfectionProb s a
    have hbij : ∑ s' : Fin (N + 1), P.sisTransition s a s' =
        ∑ k ∈ Finset.range (N + 1),
          if k ≤ s.val then (Nat.choose s.val k : ℝ) * q ^ k * (1 - q) ^ (s.val - k) else 0 :=
      Finset.sum_bij (fun (s' : Fin (N + 1)) _ ↦ N - s'.val)
        (fun _ _ ↦ Finset.mem_range.mpr (by omega))
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨N - k, by rw [Finset.mem_range] at hk; omega⟩, Finset.mem_univ _, by
          rw [Finset.mem_range] at hk; dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    have hsub : (∑ k ∈ Finset.range (N + 1),
        if k ≤ s.val then (Nat.choose s.val k : ℝ) * q ^ k * (1 - q) ^ (s.val - k) else 0) =
        ∑ k ∈ Finset.range (s.val + 1),
          (Nat.choose s.val k : ℝ) * q ^ k * (1 - q) ^ (s.val - k) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : s.val + 1 ≤ N + 1))]
      · exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (by rw [Finset.mem_range] at hk; omega) h
      · exact fun k _ hnot ↦ ite_eq_right_iff.mpr fun hle ↦
          absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hbij, hsub]
    calc
      ∑ k ∈ Finset.range (s.val + 1), (Nat.choose s.val k : ℝ) * q ^ k * (1 - q) ^ (s.val - k)
        = ∑ k ∈ Finset.range (s.val + 1),
            q ^ k * (1 - q) ^ (s.val - k) * (Nat.choose s.val k : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (q + (1 - q)) ^ s.val := (add_pow q (1 - q) s.val).symm
      _ = 1 := by ring

/-- Disease-free state `Fin.last N` is absorbing (`P(N, a, N) = 1` and `P(N, a, s') = 0` for
`s' ≠ N`). -/
theorem sisTransition_last_last (a : A) :
    P.sisTransition (Fin.last N) a (Fin.last N) = 1 ∧
      ∀ s' : Fin (N + 1), s' ≠ Fin.last N → P.sisTransition (Fin.last N) a s' = 0 := by
  refine ⟨?_, fun s' hs' ↦ ?_⟩
  · rw [sisTransition_def, P.sisInfectionProb_last a]; simp [Fin.last]
  · have hlt : s'.val < N := lt_of_le_of_ne (Nat.le_of_lt_succ s'.isLt) (Fin.val_ne_of_ne hs')
    rw [sisTransition_def, P.sisInfectionProb_last a, zero_pow (by omega : N - s'.val ≠ 0)]; simp

/-- Canonical `DiscountedMDP (Fin (N + 1)) A` constructed from `SISEpidemic N A` and
`γ ∈ (0, 1)`. -/
noncomputable def toDiscountedMDP [Fintype A] [Nonempty A] (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    DiscountedMDP (Fin (N + 1)) A where
  P := P.sisTransition
  g := P.sisStageCost
  R := 1 + Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (N + 1) × A ↦ |P.sisStageCost p.1 p.2|)
  γ := γ
  isKernel := P.isMDPTransitionKernel_sisTransition
  cost_le s a := by
    linarith [Finset.le_sup' (fun p : Fin (N + 1) × A ↦ |P.sisStageCost p.1 p.2|)
      (Finset.mem_univ (s, a))]
  R_pos := by
    obtain ⟨p₀, hp₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (Fin (N + 1) × A)).Nonempty)
    linarith [(abs_nonneg _).trans
      (Finset.le_sup' (fun p : Fin (N + 1) × A ↦ |P.sisStageCost p.1 p.2|) hp₀)]
  γ_pos := hγ0
  γ_lt_one := hγ1

end SISEpidemic

/-- Five-level hygiene and four-level social distancing action space `Fin 5 × Fin 4`. -/
abbrev SISAction : Type := Fin 5 × Fin 4

/-- Concrete `SISEpidemic N SISAction` with infectious fraction `β(s) = (N - s) / N`. -/
noncomputable def exampleSISEpidemic (N : ℕ) : SISEpidemic N SISAction where
  w_f := 1
  w_q := 1 / 2
  w_h := 2
  c_f a := (a.1.val : ℝ) + 2 * (a.2.val : ℝ)
  c_q a := 1 - ((a.1.val : ℝ) + (a.2.val : ℝ)) / 10
  c_h s := (N - s.val : ℝ)
  psi a := 1 / (2 + (a.1.val : ℝ))
  lam a := 4 - (a.2.val : ℝ)
  beta s := if N = 0 then 0 else (N - s.val : ℝ) / (N : ℝ)
  w_f_nonneg := by norm_num
  w_q_nonneg := by norm_num
  w_h_nonneg := by norm_num
  c_q_mem a := by
    have h1 : (a.1.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ a.1.isLt
    have h2 : (a.2.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ a.2.isLt
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) a.1.val],
      by linarith [Nat.cast_nonneg (α := ℝ) a.1.val, Nat.cast_nonneg (α := ℝ) a.2.val]⟩
  psi_nonneg _ := by positivity
  lam_nonneg a := by
    have h2 : (a.2.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ a.2.isLt
    linarith
  beta_nonneg s := by
    split_ifs with hN
    · exact le_rfl
    · have hs : (s.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ s.isLt
      exact div_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg N)
  beta_last := by simp [Fin.last]

/-- Concrete dynamic SIS `DiscountedMDP (Fin (N + 1)) SISAction` with `γ ∈ (0, 1)`. -/
noncomputable def exampleSISMDP (N : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    DiscountedMDP (Fin (N + 1)) SISAction :=
  (exampleSISEpidemic N).toDiscountedMDP γ hγ0 hγ1

/-- Joint non-vacuity and non-degeneracy of `exampleSISMDP` for `N ≥ 2` and `γ ∈ (0, 1)`. -/
theorem exampleSISMDP_nondegenerate {N : ℕ} (hN : 2 ≤ N) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let M := exampleSISMDP N γ hγ0 hγ1
    Fintype.card SISAction = 20 ∧
    (∃ s : Fin (N + 1), ∃ a₁ a₂ : SISAction, M.g s a₁ ≠ M.g s a₂) ∧
    (∃ s s' : Fin (N + 1), ∃ a₁ a₂ : SISAction, M.P s a₁ s' ≠ M.P s a₂ s') ∧
    (∀ a : SISAction, M.P (Fin.last N) a (Fin.last N) = 1) ∧
    (∀ (π : Fin (N + 1) → SISAction) (θ₀ : EuclideanSpace ℝ (Fin (N + 1))) (i : ℕ),
      ‖WithLp.toLp 2 (M.policyEvalResidual π (M.peGmresIterate π θ₀ i).ofLp)‖ ≤
        Real.sqrt (N + 1) * γ ^ i *
          ‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖) := by
  intro M
  refine ⟨by decide, ?_, ?_, fun a ↦ ((exampleSISEpidemic N).sisTransition_last_last a).1,
    fun π θ₀ i ↦ ?_⟩
  · refine ⟨0, (0, 0), (1, 0), ?_⟩
    change (exampleSISEpidemic N).sisStageCost 0 (0, 0) ≠
      (exampleSISEpidemic N).sisStageCost 0 (1, 0)
    simp [SISEpidemic.sisStageCost, exampleSISEpidemic]; norm_num
  · let s₁ : Fin (N + 1) := ⟨1, by omega⟩
    refine ⟨s₁, Fin.last N, (0, 0), (1, 0), ?_⟩
    change (exampleSISEpidemic N).sisTransition s₁ (0, 0) (Fin.last N) ≠
      (exampleSISEpidemic N).sisTransition s₁ (1, 0) (Fin.last N)
    have hN0 : N ≠ 0 := by omega
    have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hb_eq : (exampleSISEpidemic N).beta s₁ = ((N : ℝ) - 1) / (N : ℝ) := by
      simp [exampleSISEpidemic, s₁, hN0]
    have hb_pos : 0 < ((N : ℝ) - 1) / (N : ℝ) := div_pos (by linarith) (by linarith)
    simp only [SISEpidemic.sisTransition_def, Fin.last, Nat.sub_self, Nat.zero_le, ite_true,
      s₁, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, pow_one,
      SISEpidemic.sisInfectionProb_def, sub_sub_cancel, hb_eq]
    intro heq
    have hexp := Real.exp_injective heq
    have hpsi0 : (exampleSISEpidemic N).psi (0, 0) = 1 / 2 := by simp [exampleSISEpidemic]
    have hpsi1 : (exampleSISEpidemic N).psi (1, 0) = 1 / 3 := by
      simp [exampleSISEpidemic]; norm_num
    have hlam0 : (exampleSISEpidemic N).lam (0, 0) = 4 := by simp [exampleSISEpidemic]
    have hlam1 : (exampleSISEpidemic N).lam (1, 0) = 4 := by simp [exampleSISEpidemic]
    rw [hpsi0, hpsi1, hlam0, hlam1] at hexp
    nlinarith [hb_pos]
  · simpa [M, exampleSISMDP, SISEpidemic.toDiscountedMDP] using
      M.gmres_general_contraction π (M.isGMRESSeq_peGmresIterate π θ₀) i

end Papers.arxiv_2404_06136
