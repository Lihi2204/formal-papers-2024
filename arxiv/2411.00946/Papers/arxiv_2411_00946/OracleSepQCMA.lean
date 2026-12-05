module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.OracleSepQCMAAvoid
public import Papers.arxiv_2411_00946.QCPCPReduction
public import Papers.arxiv_2411_00946.ClassContainments

import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Separation `QCMA^O ⊄ BQP^{NP^O}` (`prop:OracleSep`, `thm:2_ext`, `cor:QCIP_oracle`)

Completes Section 2.2, Section 1.3, and Section 5.1 of Buhrman–Le Gall–Weggemans
(`arXiv:2411.00946`) unconditionally under standard Lean axioms:

* **`prop:OracleSep`** (`prop_OracleSep`, `main.tex:258`): constructs an OR ∘ Forrelation oracle
  `O` by stage-by-stage diagonalization defeating every `(F, p_NP, M)` pair (`BQP^{NP^O}`
  algorithm) via the generalized BBBV hybrid argument (`OracleBBBV`), the `AC⁰` circuit simulation
  of `NP^O` (`npRowLanguage_exists_circuit`), and Raz–Tal (`lem_forr`), while `orForrProblem O ∈
  QCMA_O O` via `orForrProblem_mem_QCMA_O`.
* **`thm:2_ext`** (`thm_2_ext`, `main.tex:126,868`): for every `q : ℕ`, there exists an oracle `O`
  with `QCPCP[q]^O ⊆ QCPCP_Q[q]^O ⊂ QCMA^O`.
* **`cor:QCIP_oracle`** (`cor_QCIP_oracle`, `main.tex:181`): for every `k ≥ 1`, there exists an
  oracle `O` with `QCIP[k]^O ⊄ (BQ · NP^O)^O` (and `QCIP[k]^O ⊄ (BQ · NP)^O`).

## Main results

* `Papers.arxiv_2411_00946.prop_OracleSep` (`prop:OracleSep`)
* `Papers.arxiv_2411_00946.thm_2_ext` (`thm:2_ext`)
* `Papers.arxiv_2411_00946.cor_QCIP_oracle` (`cor:QCIP_oracle`)
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Circuits
open Cslib.Circuits.Boolean Turing.MultiTapeTM
open scoped BigOperators

/-! ### Single-Stage Defeat of Any `BQP^{NP^O}` Candidate `(F, p_NP, M)` -/

/-- Reindexing expectation over uniform `(X, z)` via the involution
`(X, z) ↦ (Function.update X x_star z, X x_star)` whenever the first argument is invariant under
updating coordinate `x_star`. -/
private theorem expect_update_invariant {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (x_star : ι) (g : (ι → α) → (ι → α) → ℝ)
    (hinv : ∀ X z Y, g (Function.update X x_star z) Y = g X Y) :
    Finset.univ.expect (fun X : ι → α => Finset.univ.expect fun z : α =>
      g X (Function.update X x_star z)) =
    Finset.univ.expect (fun X : ι → α => g X X) := by
  let inv : ((ι → α) × α) ≃ ((ι → α) × α) :=
    { toFun := fun p => (Function.update p.1 x_star p.2, p.1 x_star)
      invFun := fun p => (Function.update p.1 x_star p.2, p.1 x_star)
      left_inv := fun ⟨X, z⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun ⟨X, z⟩ => Prod.ext (by simp) (by simp) }
  have hpair :
      Finset.univ.expect (fun p : (ι → α) × α => g p.1 (Function.update p.1 x_star p.2)) =
      Finset.univ.expect (fun p : (ι → α) × α => g p.1 p.1) := by
    simp only [Finset.expect_eq_sum_div_card]
    congr 1
    refine (Finset.sum_congr rfl fun ⟨X, z⟩ _ => ?_).trans
      (Equiv.sum_comp inv (fun p : (ι → α) × α => g p.1 p.1))
    dsimp only [inv, Equiv.coe_fn_mk]
    exact (hinv X z (Function.update X x_star z)).symm
  have hLHS :
      Finset.univ.expect (fun X : ι → α => Finset.univ.expect fun z : α =>
        g X (Function.update X x_star z)) =
      Finset.univ.expect (fun p : (ι → α) × α => g p.1 (Function.update p.1 x_star p.2)) := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul, ← Finset.sum_div, div_div, Fintype.sum_prod_type]
    rw [mul_comm (Fintype.card α : ℝ)]
  have hRHS :
      Finset.univ.expect (fun p : (ι → α) × α => g p.1 p.1) =
      Finset.univ.expect (fun X : ι → α => g X X) := by
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hne : (Fintype.card α : ℝ) ≠ 0 := by positivity
    rw [mul_comm (Fintype.card (ι → α) : ℝ), mul_div_mul_left _ _ hne]
  rw [hLHS, hpair, hRHS]

private theorem expect_expect_sum_mul_sum {α β γ ι : Type*}
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset ι)
    (c : ℝ) (w : γ → ℝ) (f : α → β → γ → ι → ℝ) :
    s₁.expect (fun a : α => s₂.expect fun b : β =>
      ∑ g ∈ s₃, w g * (c * ∑ i ∈ s₄, f a b g i)) =
    c * ∑ i ∈ s₄, s₁.expect (fun a : α => s₂.expect fun b : β =>
      ∑ g ∈ s₃, w g * f a b g i) := by
  have hinner (a : α) (b : β) :
      (∑ g ∈ s₃, w g * (c * ∑ i ∈ s₄, f a b g i)) =
      ∑ i ∈ s₄, c * ∑ g ∈ s₃, w g * f a b g i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
  conv_lhs =>
    arg 2; ext a; arg 2; ext b; rw [hinner a b]
  conv_lhs =>
    arg 2; ext a; rw [Finset.expect_sum_comm]
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect]
  rw [← Finset.mul_sum]

private theorem qcma_err_poly_bound {n T R_w N K_ℓ D_F K_R D_R K_S D_S K_tot D_tot : ℕ}
    (hT_le : T ≤ K_ℓ * (n + 1) ^ D_F) (hRw_le : R_w ≤ K_R * (n + 1) ^ D_R)
    (hKS_pos : 1 ≤ K_S) (hN_pos : 1 ≤ N)
    (hKtot : 64 * K_ℓ ^ 2 * ((2 + 8 * K_ℓ ^ 2) * K_R +
      2 ^ 77 * 3 ^ 14 * 8 * (17 * K_S) ^ 8 * (2 * K_S ^ 2)) ≤ K_tot)
    (hDtot : D_tot = 2 * D_F + max (2 * D_F + D_R) (28 + 10 * D_S)) :
    let S_max := K_S * (n + 1) ^ D_S
    let B_forr : ℝ :=
      ((2 : ℝ) ^ 77 * (((n ^ 2 : ℕ) : ℝ) + 2) ^ 14 *
        (8 * (16 * (S_max : ℝ) + 1) ^ 8 * ((S_max : ℝ) ^ 2 + 1))) / Real.sqrt (N : ℝ)
    16 * (4 * (T : ℝ) ^ 2 * ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr)) ≤
      (K_tot : ℝ) * ((n + 1 : ℝ) ^ D_tot) / Real.sqrt (N : ℝ) := by
  intro S_max B_forr
  have hTR : (T : ℝ) ≤ (K_ℓ : ℝ) * (n + 1 : ℝ) ^ D_F := by exact_mod_cast hT_le
  have hRR : (R_w : ℝ) ≤ (K_R : ℝ) * (n + 1 : ℝ) ^ D_R := by exact_mod_cast hRw_le
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge_sqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [sq]; exact le_mul_of_one_le_left (by positivity) hN1
  have hterm1 : (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) ≤
      ((2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) * (n + 1 : ℝ) ^ (2 * D_F + D_R)) /
        Real.sqrt (N : ℝ) := by
    have h1 : 2 + 8 * (T : ℝ) ^ 2 ≤ (2 + 8 * (K_ℓ : ℝ) ^ 2) * (n + 1 : ℝ) ^ (2 * D_F) := by
      have hp1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (2 * D_F) := one_le_pow₀ (by linarith)
      have hTsq : (T : ℝ) ^ 2 ≤ (K_ℓ : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * D_F) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg T) hTR 2
        rw [mul_pow, ← pow_mul, mul_comm D_F 2] at this; exact this
      nlinarith
    have hnum : (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) ≤
        (2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) * (n + 1 : ℝ) ^ (2 * D_F + D_R) := by
      calc (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ)
          ≤ ((2 + 8 * (K_ℓ : ℝ) ^ 2) * (n + 1 : ℝ) ^ (2 * D_F)) *
              ((K_R : ℝ) * (n + 1 : ℝ) ^ D_R) :=
            mul_le_mul h1 hRR (by positivity) (by positivity)
        _ = (2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) * (n + 1 : ℝ) ^ (2 * D_F + D_R) := by
            rw [pow_add]; ring
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge_sqrt).trans
      (div_le_div_of_nonneg_right hnum (by positivity))
  have hterm2 : B_forr ≤
      ((2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2) *
        (n + 1 : ℝ) ^ (28 + 10 * D_S)) / Real.sqrt (N : ℝ) := by
    dsimp only [B_forr]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hn2 : (((n ^ 2 : ℕ) : ℝ) + 2) ≤ 3 * (n + 1 : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast; nlinarith
    have h14 : (((n ^ 2 : ℕ) : ℝ) + 2) ^ 14 ≤ 3 ^ 14 * (n + 1 : ℝ) ^ 28 := by
      have := pow_le_pow_left₀ (by positivity) hn2 14
      rw [mul_pow, ← pow_mul] at this; exact this
    have hk1 : (1 : ℝ) ≤ (K_S : ℝ) := by exact_mod_cast hKS_pos
    have hS1 : 16 * (S_max : ℝ) + 1 ≤ 17 * (K_S : ℝ) * (n + 1 : ℝ) ^ D_S := by
      have hS_eq : (S_max : ℝ) = (K_S : ℝ) * (n + 1 : ℝ) ^ D_S := by
        dsimp only [S_max]; push_cast; rfl
      have hge1 : (1 : ℝ) ≤ (K_S : ℝ) * (n + 1 : ℝ) ^ D_S :=
        one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ (by linarith))
      linarith
    have h8 : (16 * (S_max : ℝ) + 1) ^ 8 ≤ (17 * (K_S : ℝ)) ^ 8 * (n + 1 : ℝ) ^ (8 * D_S) := by
      have := pow_le_pow_left₀ (by positivity) hS1 8
      rw [mul_pow, ← pow_mul, mul_comm D_S 8] at this; exact this
    have hS2 : (S_max : ℝ) ^ 2 + 1 ≤ 2 * (K_S : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * D_S) := by
      have hS_eq : (S_max : ℝ) = (K_S : ℝ) * (n + 1 : ℝ) ^ D_S := by
        dsimp only [S_max]; push_cast; rfl
      have hge1 : (1 : ℝ) ≤ (K_S : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * D_S) :=
        one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ (by linarith))
      rw [hS_eq, mul_pow, ← pow_mul, mul_comm D_S 2]; linarith
    calc (2 : ℝ) ^ 77 * (((n ^ 2 : ℕ) : ℝ) + 2) ^ 14 *
          (8 * (16 * (S_max : ℝ) + 1) ^ 8 * ((S_max : ℝ) ^ 2 + 1))
        ≤ (2 : ℝ) ^ 77 * (3 ^ 14 * (n + 1 : ℝ) ^ 28) *
            (8 * ((17 * (K_S : ℝ)) ^ 8 * (n + 1 : ℝ) ^ (8 * D_S)) *
              (2 * (K_S : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * D_S))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h14 (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left h8 (by norm_num)) hS2
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2) *
            ((n + 1 : ℝ) ^ 28 * (n + 1 : ℝ) ^ (8 * D_S) * (n + 1 : ℝ) ^ (2 * D_S)) := by ring
      _ = (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2) *
            (n + 1 : ℝ) ^ (28 + 10 * D_S) := by
          rw [← pow_add, ← pow_add]; congr 2; omega
  have hsum_inner :
      (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr ≤
        (((2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) +
          (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2)) *
          (n + 1 : ℝ) ^ max (2 * D_F + D_R) (28 + 10 * D_S)) / Real.sqrt (N : ℝ) := by
    have hp1 : (n + 1 : ℝ) ^ (2 * D_F + D_R) ≤
        (n + 1 : ℝ) ^ max (2 * D_F + D_R) (28 + 10 * D_S) :=
      pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    have hp2 : (n + 1 : ℝ) ^ (28 + 10 * D_S) ≤
        (n + 1 : ℝ) ^ max (2 * D_F + D_R) (28 + 10 * D_S) :=
      pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    have ha : (2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) * (n + 1 : ℝ) ^ (2 * D_F + D_R) ≤
        (2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) *
          (n + 1 : ℝ) ^ max (2 * D_F + D_R) (28 + 10 * D_S) :=
      mul_le_mul_of_nonneg_left hp1 (by positivity)
    have hb : (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2) *
          (n + 1 : ℝ) ^ (28 + 10 * D_S) ≤
        (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2) *
          (n + 1 : ℝ) ^ max (2 * D_F + D_R) (28 + 10 * D_S) :=
      mul_le_mul_of_nonneg_left hp2 (by positivity)
    calc (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr
        ≤ ((2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) * (n + 1 : ℝ) ^ (2 * D_F + D_R)) /
            Real.sqrt (N : ℝ) +
          ((2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2) *
            (n + 1 : ℝ) ^ (28 + 10 * D_S)) / Real.sqrt (N : ℝ) := add_le_add hterm1 hterm2
      _ ≤ _ := by rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
  have h64T : 64 * (T : ℝ) ^ 2 ≤ 64 * (K_ℓ : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * D_F) := by
    have hTsq := pow_le_pow_left₀ (Nat.cast_nonneg T) hTR 2
    rw [mul_pow, ← pow_mul, mul_comm D_F 2] at hTsq; linarith
  calc 16 * (4 * (T : ℝ) ^ 2 * ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr))
      = (64 * (T : ℝ) ^ 2) * ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr) := by ring
    _ ≤ (64 * (K_ℓ : ℝ) ^ 2 * (n + 1 : ℝ) ^ (2 * D_F)) *
          ((((2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) +
            (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2)) *
            (n + 1 : ℝ) ^ max (2 * D_F + D_R) (28 + 10 * D_S)) / Real.sqrt (N : ℝ)) :=
        mul_le_mul h64T hsum_inner (by positivity) (by positivity)
    _ = (64 * (K_ℓ : ℝ) ^ 2 * ((2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) +
          (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2)) *
          (n + 1 : ℝ) ^ D_tot) / Real.sqrt (N : ℝ) := by
        rw [hDtot, pow_add]; ring
    _ ≤ (K_tot : ℝ) * ((n + 1 : ℝ) ^ D_tot) / Real.sqrt (N : ℝ) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        have hK : (64 : ℝ) * (K_ℓ : ℝ) ^ 2 * ((2 + 8 * (K_ℓ : ℝ) ^ 2) * (K_R : ℝ) +
            (2 : ℝ) ^ 77 * 3 ^ 14 * 8 * (17 * (K_S : ℝ)) ^ 8 * (2 * (K_S : ℝ) ^ 2)) ≤
              (K_tot : ℝ) := by
          exact_mod_cast hKtot
        exact hK

/-- Prefix-step BBBV bound comparing `npAvoidLang` against `npCandLang` summed over all rows
`x_star ∈ {0, 1}^{n^2}`. -/
private theorem sum_norm_sq_eval_avoid_sub_le
    (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O_prev : Set (List Bool)) (n W : ℕ)
    (cs pref : List DualOracleGateCode) (hpref : pref <+: cs)
    (hwf_cs : ∀ g ∈ cs, g.WellFormed W) (ψ₀ : Qubits W) (hψ₀_norm : ‖ψ₀‖ = 1)
    (X : OrForrTable n) :
    ∑ x_star : Fin (n ^ 2) → Bool,
      ‖Circuit.eval (DualOracleGateCode.toCircuit W
          (npAvoidLang p_NP M O_prev n X x_star) [] pref) ψ₀ -
        Circuit.eval (DualOracleGateCode.toCircuit W
          (npCandLang p_NP M (oracleWithTable O_prev n X)) [] pref) ψ₀‖ ^ 2 ≤
      4 * (DualOracleGateCode.extQueryCount cs : ℝ) ^ 2 *
        (M.clock (2 * maxExtAddrLen cs + 1 + p_NP.eval (maxExtAddrLen cs)) : ℝ) := by
  classical
  let T := DualOracleGateCode.extQueryCount cs
  let ℓ := maxExtAddrLen cs
  let R_w := M.clock (2 * ℓ + 1 + p_NP.eval ℓ)
  have hwf_p : ∀ g ∈ pref, g.WellFormed W := fun g hg =>
    hwf_cs g (by obtain ⟨suf, hsuf⟩ := hpref; rw [← hsuf]; exact List.mem_append_left _ hg)
  have hT_p : DualOracleGateCode.extQueryCount pref ≤ T := extQueryCount_of_prefix hpref
  let L_X := npCandLang p_NP M (oracleWithTable O_prev n X)
  let steps := extQuerySteps W L_X [] pref ψ₀
  have hterm (x_star : Fin (n ^ 2) → Bool) :
      ‖Circuit.eval (DualOracleGateCode.toCircuit W
          (npAvoidLang p_NP M O_prev n X x_star) [] pref) ψ₀ -
        Circuit.eval (DualOracleGateCode.toCircuit W L_X [] pref) ψ₀‖ ^ 2 ≤
      4 * (DualOracleGateCode.extQueryCount pref : ℝ) *
        (steps.map fun p =>
          ‖queryProj W p.1 (L_X \ npAvoidLang p_NP M O_prev n X x_star) p.2‖ ^ 2).sum := by
    have hsd : symmDiff L_X (npAvoidLang p_NP M O_prev n X x_star) =
        L_X \ npAvoidLang p_NP M O_prev n X x_star :=
      symmDiff_of_subset_right (npAvoidLang_subset p_NP M O_prev n X x_star)
    simpa only [hsd] using norm_sq_eval_toCircuit_sub_le W L_X
      (npAvoidLang p_NP M O_prev n X x_star) [] pref hwf_p ψ₀
  calc ∑ x_star : Fin (n ^ 2) → Bool,
        ‖Circuit.eval (DualOracleGateCode.toCircuit W
            (npAvoidLang p_NP M O_prev n X x_star) [] pref) ψ₀ -
          Circuit.eval (DualOracleGateCode.toCircuit W L_X [] pref) ψ₀‖ ^ 2
      ≤ ∑ x_star : Fin (n ^ 2) → Bool,
          4 * (DualOracleGateCode.extQueryCount pref : ℝ) *
            (steps.map fun p =>
              ‖queryProj W p.1 (L_X \ npAvoidLang p_NP M O_prev n X x_star) p.2‖ ^ 2).sum :=
        Finset.sum_le_sum fun x_star _ => hterm x_star
    _ = 4 * (DualOracleGateCode.extQueryCount pref : ℝ) *
          (steps.map fun p => ∑ x_star : Fin (n ^ 2) → Bool,
            ‖queryProj W p.1 (L_X \ npAvoidLang p_NP M O_prev n X x_star) p.2‖ ^ 2).sum := by
        rw [← Finset.mul_sum]; congr 1
        have hswap : ∀ l : List (List ℕ × Qubits W),
            (∑ x_star : Fin (n ^ 2) → Bool, (l.map fun p =>
              ‖queryProj W p.1 (L_X \ npAvoidLang p_NP M O_prev n X x_star) p.2‖ ^ 2).sum) =
            (l.map fun p => ∑ x_star : Fin (n ^ 2) → Bool,
              ‖queryProj W p.1 (L_X \ npAvoidLang p_NP M O_prev n X x_star) p.2‖ ^ 2).sum := by
          intro l; induction l with
          | nil => simp
          | cons p l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        exact hswap steps
    _ ≤ 4 * (DualOracleGateCode.extQueryCount pref : ℝ) *
          ((steps.length : ℝ) * (R_w : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hstep_b : ∀ v ∈ steps.map (fun p => ∑ x_star : Fin (n ^ 2) → Bool,
            ‖queryProj W p.1 (L_X \ npAvoidLang p_NP M O_prev n X x_star) p.2‖ ^ 2),
            v ≤ (R_w : ℝ) := by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          have hspec := nthExtQueryPrefix_spec W L_X [] pref ψ₀ i hi
          have has_le : (steps[i]'hi).1.length ≤ ℓ := by
            rw [hspec.2.2]
            exact hspec.2.1.trans (maxExtAddrLen_of_prefix hpref)
          have hnorm_p : ‖(steps[i]'hi).2‖ = 1 :=
            (norm_of_mem_extQuerySteps (List.getElem_mem hi)).trans hψ₀_norm
          exact sum_norm_sq_queryProj_avoid_diff_le p_NP M O_prev n W ℓ X _ has_le _ hnorm_p
        simpa [List.length_map, nsmul_eq_mul] using List.sum_le_length_nsmul _ (R_w : ℝ) hstep_b
    _ ≤ 4 * (T : ℝ) ^ 2 * (R_w : ℝ) := by
        rw [show steps.length = DualOracleGateCode.extQueryCount pref from
          length_extQuerySteps W L_X [] pref ψ₀]
        have hTR : (DualOracleGateCode.extQueryCount pref : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_p
        have hsq : (DualOracleGateCode.extQueryCount pref : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hTR 2
        calc 4 * (DualOracleGateCode.extQueryCount pref : ℝ) *
              ((DualOracleGateCode.extQueryCount pref : ℝ) * (R_w : ℝ))
            = 4 * (DualOracleGateCode.extQueryCount pref : ℝ) ^ 2 * (R_w : ℝ) := by ring
          _ ≤ 4 * (T : ℝ) ^ 2 * (R_w : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
              (Nat.cast_nonneg _)

/-- Average query-projection weight on `L_{X[x* ← z]} \ L_avoid` at the `i`-th external query step
under `(X, x*) ~ uniform` and `z ~ forrDist`. -/
private theorem expect_queryProj_forr_le
    (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O_prev : Set (List Bool)) {n : ℕ} (hn15 : 15 ≤ n)
    (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2)
    (W : ℕ) (cs : List DualOracleGateCode) (hwf_cs : ∀ g ∈ cs, g.WellFormed W)
    (ψ₀ : Qubits W) (hψ₀_norm : ‖ψ₀‖ = 1)
    (B_forr : ℝ) (hB_forr_nn : 0 ≤ B_forr)
    (hcircuit_forr : ∀ (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) {w : List Bool},
      w.length ≤ maxExtAddrLen cs →
      |∑ z : BitString (2 ^ (n ^ 2)), (forrDist (orForr_hN hn15) z).toReal *
          Set.indicator
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)))
            (fun _ => (1 : ℝ)) w -
        Finset.univ.expect (fun z : BitString (2 ^ (n ^ 2)) =>
          Set.indicator
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)))
            (fun _ => (1 : ℝ)) w)| ≤ B_forr)
    (i : ℕ) (hiT : i < DualOracleGateCode.extQueryCount cs) :
    let pref := (nthExtQueryPrefix cs i).1
    let as := (nthExtQueryPrefix cs i).2
    let T := DualOracleGateCode.extQueryCount cs
    let ℓ := maxExtAddrLen cs
    let R_w := M.clock (2 * ℓ + 1 + p_NP.eval ℓ)
    Finset.univ.expect (fun X : OrForrTable n =>
      Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
        ∑ z : BitString (2 ^ (n ^ 2)), (forrDist (orForr_hN hn15) z).toReal *
          ‖queryProj W as
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
              npAvoidLang p_NP M O_prev n X x_star)
            (Circuit.eval (DualOracleGateCode.toCircuit W
              (npAvoidLang p_NP M O_prev n X x_star) [] pref) ψ₀)‖ ^ 2)) ≤
      (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / ((2 ^ (n ^ 2) : ℕ) : ℝ) + B_forr := by
  classical
  intro pref as T ℓ R_w
  let N := 2 ^ (n ^ 2)
  have hN_ge : 2 ^ forrMinLogN ≤ N := orForr_hN hn15
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hhi_any (O : Set (List Bool)) : i < (extQuerySteps W O [] cs ψ₀).length := by
    rw [length_extQuerySteps]; exact hiT
  have hspec0 := nthExtQueryPrefix_spec W ∅ [] cs ψ₀ i (hhi_any ∅)
  have hpref_cs : pref <+: cs := hspec0.1
  have has_le : as.length ≤ ℓ := hspec0.2.1
  let ψ_av (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) : Qubits W :=
    Circuit.eval (DualOracleGateCode.toCircuit W
      (npAvoidLang p_NP M O_prev n X x_star) [] pref) ψ₀
  let ψ_X (X : OrForrTable n) : Qubits W :=
    Circuit.eval (DualOracleGateCode.toCircuit W
      (npCandLang p_NP M (oracleWithTable O_prev n X)) [] pref) ψ₀
  have hnorm_av (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) : ‖ψ_av X x_star‖ = 1 :=
    (Circuit.norm_eval _ _).trans hψ₀_norm
  have hnorm_X (X : OrForrTable n) : ‖ψ_X X‖ = 1 :=
    (Circuit.norm_eval _ _).trans hψ₀_norm
  -- 4a: Replace `z ~ forrDist` by `z ~ U_N` using `hcircuit_forr` (error `≤ B_forr`).
  have hpt_forr (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) :
      ∑ z : BitString N, (forrDist hN_ge z).toReal *
          ‖queryProj W as
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
              npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2 ≤
        Finset.univ.expect (fun z : BitString N =>
          ‖queryProj W as
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
              npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2) + B_forr := by
    simp_rw [norm_sq_queryProj_eq_sum]
    have hre (z : BitString N) :
        (∑ u : Fin W → Bool,
          if as.map (readBit u) ∈
              npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star
          then ‖(ψ_av X x_star).ofLp u‖ ^ 2 else 0) =
        ∑ u : Fin W → Bool, ‖(ψ_av X x_star).ofLp u‖ ^ 2 *
          (if as.map (readBit u) ∈
              npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star
            then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp_rw [hre, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.expect_sum_comm]
    have hsum_norm : ∑ u : Fin W → Bool, ‖(ψ_av X x_star).ofLp u‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm_av X x_star, one_pow]
    have hu_bound (u : Fin W → Bool) :
        (∑ z : BitString N, (forrDist hN_ge z).toReal *
            (‖(ψ_av X x_star).ofLp u‖ ^ 2 *
              if as.map (readBit u) ∈
                  npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                    npAvoidLang p_NP M O_prev n X x_star
              then (1 : ℝ) else 0)) ≤
          Finset.univ.expect (fun z : BitString N =>
            ‖(ψ_av X x_star).ofLp u‖ ^ 2 *
              if as.map (readBit u) ∈
                  npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                    npAvoidLang p_NP M O_prev n X x_star
              then (1 : ℝ) else 0) +
            ‖(ψ_av X x_star).ofLp u‖ ^ 2 * B_forr := by
      have hpullL :
          (∑ z : BitString N, (forrDist hN_ge z).toReal *
            (‖(ψ_av X x_star).ofLp u‖ ^ 2 *
              if as.map (readBit u) ∈
                  npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                    npAvoidLang p_NP M O_prev n X x_star
              then (1 : ℝ) else 0)) =
          ‖(ψ_av X x_star).ofLp u‖ ^ 2 *
            ∑ z : BitString N, (forrDist hN_ge z).toReal *
              (if as.map (readBit u) ∈
                  npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                    npAvoidLang p_NP M O_prev n X x_star
              then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpullL, ← Finset.mul_expect, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      let w := as.map (readBit u)
      by_cases hav : w ∈ npAvoidLang p_NP M O_prev n X x_star
      · have h0 : ∀ z : BitString N,
            (if w ∈ npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star then (1 : ℝ) else 0) = 0 :=
          fun z => ite_eq_right fun h => h.2 hav
        simp only [show as.map (readBit u) = w from rfl, h0, mul_zero,
          Finset.sum_const_zero, Finset.expect_const_zero, zero_add]
        exact hB_forr_nn
      · have hiff (z : BitString N) :
            w ∈ npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
              npAvoidLang p_NP M O_prev n X x_star ↔
            w ∈ npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) :=
          ⟨fun h => h.1, fun h => ⟨h, hav⟩⟩
        simp_rw [show as.map (readBit u) = w from rfl, hiff]
        have hcf := hcircuit_forr X x_star (w := w) (by simpa [w] using has_le)
        simp only [Set.indicator_apply] at hcf
        linarith [(le_abs_self _).trans hcf]
    calc ∑ u : Fin W → Bool, ∑ z : BitString N, (forrDist hN_ge z).toReal *
            (‖(ψ_av X x_star).ofLp u‖ ^ 2 *
              if as.map (readBit u) ∈
                  npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                    npAvoidLang p_NP M O_prev n X x_star
              then (1 : ℝ) else 0)
        ≤ ∑ u : Fin W → Bool,
            (Finset.univ.expect (fun z : BitString N =>
              ‖(ψ_av X x_star).ofLp u‖ ^ 2 *
                if as.map (readBit u) ∈
                    npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                      npAvoidLang p_NP M O_prev n X x_star
                then (1 : ℝ) else 0) +
              ‖(ψ_av X x_star).ofLp u‖ ^ 2 * B_forr) :=
          Finset.sum_le_sum fun u _ => hu_bound u
      _ = (∑ u : Fin W → Bool, Finset.univ.expect fun z : BitString N =>
            ‖(ψ_av X x_star).ofLp u‖ ^ 2 *
              if as.map (readBit u) ∈
                  npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                    npAvoidLang p_NP M O_prev n X x_star
              then (1 : ℝ) else 0) + B_forr := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_norm, one_mul]
  -- 4b: Reindex `(X, x*, z) ↦ (Function.update X x* z, x*, X x*)` on uniform `(X, x*, z)`.
  have hunif_reidx :
      Finset.univ.expect (fun X : OrForrTable n =>
        Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
          Finset.univ.expect (fun z : BitString N =>
            ‖queryProj W as
              (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2))) =
      Finset.univ.expect (fun X : OrForrTable n =>
        Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
          ‖queryProj W as
            (npCandLang p_NP M (oracleWithTable O_prev n X) \
              npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2)) := by
    rw [Finset.expect_comm]
    have hfix (x_star : Fin (n ^ 2) → Bool) :
        Finset.univ.expect (fun X : OrForrTable n =>
          Finset.univ.expect (fun z : BitString N =>
            ‖queryProj W as
              (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2)) =
        Finset.univ.expect (fun X : OrForrTable n =>
          ‖queryProj W as
            (npCandLang p_NP M (oracleWithTable O_prev n X) \
              npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2) :=
      expect_update_invariant x_star
        (fun X Y => ‖queryProj W as
          (npCandLang p_NP M (oracleWithTable O_prev n Y) \
            npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2)
        (fun X z Y => by
          dsimp only [ψ_av]
          rw [npAvoidLang_update p_NP M hprev X x_star z])
    rw [Finset.expect_congr rfl fun x_star _ => hfix x_star, Finset.expect_comm]
  -- 4c: For each fixed `X`, bound `𝔼_{x*}[‖Π_{L_X \ L_avoid} ψ_av‖^2]` via triangle inequality.
  have hX_avg (X : OrForrTable n) :
      Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
        ‖queryProj W as
          (npCandLang p_NP M (oracleWithTable O_prev n X) \
            npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2) ≤
        (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) := by
    have hcard : ((Finset.univ : Finset (Fin (n ^ 2) → Bool)).card : ℝ) = (N : ℝ) := by
      simp [N]
    rw [Finset.expect_eq_sum_div_card, hcard]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hpt_sq (x_star : Fin (n ^ 2) → Bool) :
        ‖queryProj W as
          (npCandLang p_NP M (oracleWithTable O_prev n X) \
            npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2 ≤
        2 * ‖queryProj W as
            (npCandLang p_NP M (oracleWithTable O_prev n X) \
              npAvoidLang p_NP M O_prev n X x_star) (ψ_X X)‖ ^ 2 +
          2 * ‖ψ_av X x_star - ψ_X X‖ ^ 2 := by
      have htri := queryProj_sub_le W as
        (npCandLang p_NP M (oracleWithTable O_prev n X) \
          npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star) (ψ_X X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖queryProj W as
        (npCandLang p_NP M (oracleWithTable O_prev n X) \
          npAvoidLang p_NP M O_prev n X x_star) (ψ_X X)‖ - ‖ψ_av X x_star - ψ_X X‖)]
    have h1 := sum_norm_sq_queryProj_avoid_diff_le p_NP M O_prev n W ℓ X as has_le
      (ψ_X X) (hnorm_X X)
    have h2 := sum_norm_sq_eval_avoid_sub_le p_NP M O_prev n W cs pref hpref_cs hwf_cs ψ₀
      hψ₀_norm X
    calc ∑ x_star : Fin (n ^ 2) → Bool,
          ‖queryProj W as
            (npCandLang p_NP M (oracleWithTable O_prev n X) \
              npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2
        ≤ ∑ x_star : Fin (n ^ 2) → Bool,
            (2 * ‖queryProj W as
                (npCandLang p_NP M (oracleWithTable O_prev n X) \
                  npAvoidLang p_NP M O_prev n X x_star) (ψ_X X)‖ ^ 2 +
              2 * ‖ψ_av X x_star - ψ_X X‖ ^ 2) :=
          Finset.sum_le_sum fun x_star _ => hpt_sq x_star
      _ = 2 * (∑ x_star : Fin (n ^ 2) → Bool,
            ‖queryProj W as
              (npCandLang p_NP M (oracleWithTable O_prev n X) \
                npAvoidLang p_NP M O_prev n X x_star) (ψ_X X)‖ ^ 2) +
          2 * (∑ x_star : Fin (n ^ 2) → Bool, ‖ψ_av X x_star - ψ_X X‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (R_w : ℝ) + 2 * (4 * (T : ℝ) ^ 2 * (R_w : ℝ)) := by linarith
      _ = (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) := by ring
  calc Finset.univ.expect (fun X : OrForrTable n =>
          Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
            ∑ z : BitString N, (forrDist hN_ge z).toReal *
              ‖queryProj W as
                (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                  npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2))
      ≤ Finset.univ.expect (fun X : OrForrTable n =>
          Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
            Finset.univ.expect (fun z : BitString N =>
              ‖queryProj W as
                (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                  npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2) + B_forr)) :=
        Finset.expect_le_expect fun X _ =>
          Finset.expect_le_expect fun x_star _ => hpt_forr X x_star
    _ = Finset.univ.expect (fun X : OrForrTable n =>
          Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
            Finset.univ.expect (fun z : BitString N =>
              ‖queryProj W as
                (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                  npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2))) + B_forr := by
        simp_rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    _ = Finset.univ.expect (fun X : OrForrTable n =>
          Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
            ‖queryProj W as
              (npCandLang p_NP M (oracleWithTable O_prev n X) \
                npAvoidLang p_NP M O_prev n X x_star) (ψ_av X x_star)‖ ^ 2)) + B_forr := by
        rw [hunif_reidx]
    _ ≤ (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr := by
        have hle := Finset.expect_le_expect (s := (Finset.univ : Finset (OrForrTable n)))
          (fun X _ => hX_avg X)
        rw [Finset.expect_const Finset.univ_nonempty] at hle
        linarith

/-- Averaged distinguishing advantage `𝔼_{YES}[acc_F] - 𝔼_{NO}[acc_F] < 1 / 12` whenever the
combined BBBV + `AC⁰`-Forrelation error parameter is below `(1 / 12)^2`. -/
private theorem expect_yes_sub_expect_no_lt
    (F : UniformDualOracleCircuit) (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O_prev : Set (List Bool)) {n : ℕ} (hn15 : 15 ≤ n)
    (hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2)
    (B_forr : ℝ) (hB_forr_nn : 0 ≤ B_forr)
    (hcircuit_forr : ∀ (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) {w : List Bool},
      w.length ≤ maxExtAddrLen (F.gates (List.replicate n false).length) →
      |∑ z : BitString (2 ^ (n ^ 2)), (forrDist (orForr_hN hn15) z).toReal *
          Set.indicator
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)))
            (fun _ => (1 : ℝ)) w -
        Finset.univ.expect (fun z : BitString (2 ^ (n ^ 2)) =>
          Set.indicator
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)))
            (fun _ => (1 : ℝ)) w)| ≤ B_forr)
    (h16M_lt :
      let cs := F.gates (List.replicate n false).length
      let T := DualOracleGateCode.extQueryCount cs
      let ℓ := maxExtAddrLen cs
      let R_w := M.clock (2 * ℓ + 1 + p_NP.eval ℓ)
      16 * (4 * (T : ℝ) ^ 2 *
        ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / ((2 ^ (n ^ 2) : ℕ) : ℝ) + B_forr)) <
        (1 / 12 : ℝ) ^ 2) :
    (∑ Y : OrForrTable n, (orForrTableDistYes hn15 Y).toReal *
        F.acceptProb (npCandLang p_NP M (oracleWithTable O_prev n Y)) []
          (List.replicate n false)) -
      (Finset.univ.expect fun X : OrForrTable n =>
        F.acceptProb (npCandLang p_NP M (oracleWithTable O_prev n X)) []
          (List.replicate n false)) < 1 / 12 := by
  classical
  let x0 : List Bool := List.replicate n false
  let W := F.width x0.length
  let cs := F.gates x0.length
  let ψ₀ : Qubits W := ket (inputState W x0)
  have hψ₀_norm : ‖ψ₀‖ = 1 := norm_ket _
  let T := DualOracleGateCode.extQueryCount cs
  let ℓ := maxExtAddrLen cs
  let R_w := M.clock (2 * ℓ + 1 + p_NP.eval ℓ)
  let N := 2 ^ (n ^ 2)
  have hN_ge : 2 ^ forrMinLogN ≤ N := orForr_hN hn15
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let accF (X : OrForrTable n) : ℝ :=
    F.acceptProb (npCandLang p_NP M (oracleWithTable O_prev n X)) [] x0
  have hYES_eq :
      ∑ Y : OrForrTable n, (orForrTableDistYes hn15 Y).toReal * accF Y =
        Finset.univ.expect fun X : OrForrTable n =>
          Finset.univ.expect fun x_star : Fin (n ^ 2) → Bool =>
            ∑ z : BitString N, (forrDist hN_ge z).toReal * accF (Function.update X x_star z) :=
    sum_orForrTableDistYes_mul hn15 accF
  have hsum_forr1 : ∑ z : BitString N, (forrDist hN_ge z).toReal = 1 := by
    have h1 := (forrDist hN_ge).tsum_coe; rw [tsum_fintype] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
  have hNO_eq :
      Finset.univ.expect accF =
        Finset.univ.expect fun X : OrForrTable n =>
          Finset.univ.expect fun _x_star : Fin (n ^ 2) → Bool =>
            ∑ z : BitString N, (forrDist hN_ge z).toReal * accF X := by
    simp_rw [← Finset.sum_mul, hsum_forr1, one_mul, Finset.expect_const Finset.univ_nonempty]
  let Ω := OrForrTable n × (Fin (n ^ 2) → Bool) × BitString N
  let wΩ (ω : Ω) : ℝ :=
    (Fintype.card (OrForrTable n) : ℝ)⁻¹ *
      ((Fintype.card (Fin (n ^ 2) → Bool) : ℝ)⁻¹ * (forrDist hN_ge ω.2.2).toReal)
  have hwΩ_nn (ω : Ω) : 0 ≤ wΩ ω := by dsimp only [wΩ]; positivity
  have hwΩ_sum : ∑ ω : Ω, wΩ ω = 1 := by
    dsimp only [Ω, wΩ]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hsum_forr1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h1 : (Fintype.card (OrForrTable n) : ℝ) ≠ 0 := by positivity
    have h2 : (Fintype.card (Fin (n ^ 2) → Bool) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  have hExpΩ (g : Ω → ℝ) :
      Finset.univ.expect (fun X : OrForrTable n =>
        Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
          ∑ z : BitString N, (forrDist hN_ge z).toReal * g (X, x_star, z))) =
      ∑ ω : Ω, wΩ ω * g ω := by
    dsimp only [Ω, wΩ]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
      Finset.card_univ, Finset.mul_sum, mul_assoc]
  let dist1 (ω : Ω) : ℝ :=
    ‖F.runState (npCandLang p_NP M (oracleWithTable O_prev n (Function.update ω.1 ω.2.1 ω.2.2)))
        [] x0 -
      F.runState (npAvoidLang p_NP M O_prev n ω.1 ω.2.1) [] x0‖
  let dist2 (ω : Ω) : ℝ :=
    ‖F.runState (npAvoidLang p_NP M O_prev n ω.1 ω.2.1) [] x0 -
      F.runState (npCandLang p_NP M (oracleWithTable O_prev n ω.1)) [] x0‖
  have hdiff_le :
      (∑ Y : OrForrTable n, (orForrTableDistYes hn15 Y).toReal * accF Y) -
        (Finset.univ.expect accF) ≤
      2 * (∑ ω : Ω, wΩ ω * dist1 ω) + 2 * (∑ ω : Ω, wΩ ω * dist2 ω) := by
    rw [hYES_eq, hNO_eq, hExpΩ (fun ω => accF (Function.update ω.1 ω.2.1 ω.2.2)),
      hExpΩ (fun ω => accF ω.1), ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := abs_acceptProb_sub_le F (npAvoidLang p_NP M O_prev n ω.1 ω.2.1)
      (npCandLang p_NP M (oracleWithTable O_prev n (Function.update ω.1 ω.2.1 ω.2.2))) [] x0
    have h2 := abs_acceptProb_sub_le F (npCandLang p_NP M (oracleWithTable O_prev n ω.1))
      (npAvoidLang p_NP M O_prev n ω.1 ω.2.1) [] x0
    have htri : accF (Function.update ω.1 ω.2.1 ω.2.2) - accF ω.1 ≤
        2 * dist1 ω + 2 * dist2 ω := by
      dsimp only [accF, dist1, dist2]
      have ha1 := (le_abs_self _).trans h1
      have ha2 := (le_abs_self _).trans h2
      linarith
    have hnn := hwΩ_nn ω
    nlinarith
  have hdist1_sq :
      ∑ ω : Ω, wΩ ω * dist1 ω ^ 2 ≤
        4 * (T : ℝ) ^ 2 * ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr) := by
    rw [← hExpΩ (fun ω => dist1 ω ^ 2)]
    have hpt (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) (z : BitString N) :
        dist1 (X, x_star, z) ^ 2 ≤
          4 * (T : ℝ) * ∑ i : Fin T,
            ‖queryProj W (nthExtQueryPrefix cs i.1).2
              (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star)
              (Circuit.eval (DualOracleGateCode.toCircuit W
                (npAvoidLang p_NP M O_prev n X x_star) [] (nthExtQueryPrefix cs i.1).1)
                ψ₀)‖ ^ 2 := by
      dsimp only [dist1]
      have hrun_eq :
          ‖F.runState (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)))
              [] x0 -
            F.runState (npAvoidLang p_NP M O_prev n X x_star) [] x0‖ ^ 2 =
          ‖Circuit.eval (DualOracleGateCode.toCircuit W
              (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z))) [] cs)
              ψ₀ -
            Circuit.eval (DualOracleGateCode.toCircuit W
              (npAvoidLang p_NP M O_prev n X x_star) [] cs) ψ₀‖ ^ 2 := rfl
      rw [hrun_eq]
      have hsub : npAvoidLang p_NP M O_prev n X x_star ⊆
          npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) := by
        rw [← npAvoidLang_update p_NP M hprev X x_star z]
        exact npAvoidLang_subset p_NP M O_prev n (Function.update X x_star z) x_star
      have hsd : symmDiff (npAvoidLang p_NP M O_prev n X x_star)
          (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z))) =
          npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
            npAvoidLang p_NP M O_prev n X x_star := by
        rw [symmDiff_comm, symmDiff_of_subset_right hsub]
      have hbb := norm_sq_eval_toCircuit_sub_le W (npAvoidLang p_NP M O_prev n X x_star)
        (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z))) [] cs
        (F.wellFormed x0.length) ψ₀
      rw [hsd] at hbb
      refine hbb.trans_eq ?_
      congr 1
      set Lst := extQuerySteps W (npAvoidLang p_NP M O_prev n X x_star) [] cs ψ₀
      have hlenL : Lst.length = T := length_extQuerySteps W _ [] cs ψ₀
      have hsum_fin : (Lst.map fun p =>
            ‖queryProj W p.1 (npCandLang p_NP M (oracleWithTable O_prev n
              (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star) p.2‖ ^ 2).sum =
          ∑ i : Fin T,
            ‖queryProj W (Lst[i.1]'(by omega)).1
              (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
                npAvoidLang p_NP M O_prev n X x_star)
              (Lst[i.1]'(by omega)).2‖ ^ 2 := by
        rw [← List.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp [hlenL]) fun j hj _ => by simp
      rw [hsum_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiL : i.1 < Lst.length := by omega
      have hsp := nthExtQueryPrefix_spec W (npAvoidLang p_NP M O_prev n X x_star) [] cs ψ₀
        i.1 hiL
      rw [hsp.2.2]
    let qVal (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool) (z : BitString N) (i : Fin T) : ℝ :=
      ‖queryProj W (nthExtQueryPrefix cs i.1).2
        (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)) \
          npAvoidLang p_NP M O_prev n X x_star)
        (Circuit.eval (DualOracleGateCode.toCircuit W
          (npAvoidLang p_NP M O_prev n X x_star) [] (nthExtQueryPrefix cs i.1).1) ψ₀)‖ ^ 2
    calc Finset.univ.expect (fun X : OrForrTable n =>
            Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
              ∑ z : BitString N, (forrDist hN_ge z).toReal * dist1 (X, x_star, z) ^ 2))
        ≤ Finset.univ.expect (fun X : OrForrTable n =>
            Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
              ∑ z : BitString N, (forrDist hN_ge z).toReal *
                (4 * (T : ℝ) * ∑ i : Fin T, qVal X x_star z i))) :=
          Finset.expect_le_expect fun X _ => Finset.expect_le_expect fun x_star _ =>
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt X x_star z)
              ENNReal.toReal_nonneg
      _ = 4 * (T : ℝ) * ∑ i : Fin T,
            Finset.univ.expect (fun X : OrForrTable n =>
              Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
                ∑ z : BitString N, (forrDist hN_ge z).toReal * qVal X x_star z i)) :=
          expect_expect_sum_mul_sum _ _ _ _ (4 * (T : ℝ)) (fun z => (forrDist hN_ge z).toReal) qVal
      _ ≤ 4 * (T : ℝ) * ∑ _i : Fin T,
            ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            expect_queryProj_forr_le p_NP M O_prev hn15 hprev W cs (F.wellFormed x0.length) ψ₀
              hψ₀_norm B_forr hB_forr_nn hcircuit_forr i.1 i.2) (by positivity)
      _ = 4 * (T : ℝ) ^ 2 * ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdist2_sq :
      ∑ ω : Ω, wΩ ω * dist2 ω ^ 2 ≤ 4 * (T : ℝ) ^ 2 * (R_w : ℝ) / (N : ℝ) := by
    rw [← hExpΩ (fun ω => dist2 ω ^ 2)]
    dsimp only [dist2]
    simp_rw [← Finset.sum_mul, hsum_forr1, one_mul]
    have hX_le (X : OrForrTable n) :
        Finset.univ.expect (fun x_star : Fin (n ^ 2) → Bool =>
          ‖F.runState (npAvoidLang p_NP M O_prev n X x_star) [] x0 -
            F.runState (npCandLang p_NP M (oracleWithTable O_prev n X)) [] x0‖ ^ 2) ≤
          4 * (T : ℝ) ^ 2 * (R_w : ℝ) / (N : ℝ) := by
      have hcard : ((Finset.univ : Finset (Fin (n ^ 2) → Bool)).card : ℝ) = (N : ℝ) := by
        simp [N]
      rw [Finset.expect_eq_sum_div_card, hcard]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      exact sum_norm_sq_eval_avoid_sub_le p_NP M O_prev n W cs cs List.prefix_rfl
        (F.wellFormed x0.length) ψ₀ hψ₀_norm X
    have hle := Finset.expect_le_expect (s := (Finset.univ : Finset (OrForrTable n)))
      (fun X _ => hX_le X)
    rwa [Finset.expect_const Finset.univ_nonempty] at hle
  set M_err : ℝ := 4 * (T : ℝ) ^ 2 * ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr)
  have hM2_le : 4 * (T : ℝ) ^ 2 * (R_w : ℝ) / (N : ℝ) ≤ M_err := by
    dsimp only [M_err]
    rw [mul_div_assoc]
    have h1 : (R_w : ℝ) / (N : ℝ) ≤ (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr := by
      have h2 : (1 : ℝ) ≤ 2 + 8 * (T : ℝ) ^ 2 := by linarith [sq_nonneg (T : ℝ)]
      have h3 : (R_w : ℝ) / (N : ℝ) ≤ (2 + 8 * (T : ℝ) ^ 2) * ((R_w : ℝ) / (N : ℝ)) :=
        le_mul_of_one_le_left (by positivity) h2
      linarith [show (2 + 8 * (T : ℝ) ^ 2) * ((R_w : ℝ) / (N : ℝ)) =
        (2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcs1 := (sum_mul_le_sqrt_sum_mul_sq wΩ dist1 hwΩ_nn hwΩ_sum).trans
    (Real.sqrt_le_sqrt hdist1_sq)
  have hcs2 := (sum_mul_le_sqrt_sum_mul_sq wΩ dist2 hwΩ_nn hwΩ_sum).trans
    (Real.sqrt_le_sqrt (hdist2_sq.trans hM2_le))
  have hbound4 :
      2 * (∑ ω : Ω, wΩ ω * dist1 ω) + 2 * (∑ ω : Ω, wΩ ω * dist2 ω) ≤
        Real.sqrt (16 * M_err) := by
    have h1 : 2 * (∑ ω : Ω, wΩ ω * dist1 ω) + 2 * (∑ ω : Ω, wΩ ω * dist2 ω) ≤
        4 * Real.sqrt M_err := by linarith
    have h16 : 4 * Real.sqrt M_err = Real.sqrt (16 * M_err) := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2),
        Real.sqrt_sq (by norm_num)]
    exact h1.trans_eq h16
  have hsqrt_lt : Real.sqrt (16 * M_err) < 1 / 12 := by
    calc Real.sqrt (16 * M_err) < Real.sqrt ((1 / 12 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) h16M_lt
      _ = 1 / 12 := Real.sqrt_sq (by norm_num)
  linarith

private theorem mem_orForrLanguage_replicate_iff (O : Set (List Bool)) {n : ℕ} (hn : 15 ≤ n) :
    List.replicate n false ∈ orForrLanguage O ↔
      ∃ row : Fin (n ^ 2) → Bool,
        2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow O n row) := by
  have haux : ∀ (x : List Bool) (_ : ∀ b ∈ x, b = false) {m : ℕ} (_ : x.length = m)
      (hm : 15 ≤ m),
      x ∈ orForrLanguage O ↔
        ∃ row : Fin (m ^ 2) → Bool,
          2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hm) (oracleForrRow O m row) := by
    intro x h0 m hx hm
    subst hx
    exact ⟨fun ⟨_, _, row, hrow⟩ => ⟨row, hrow⟩, fun ⟨row, hrow⟩ => ⟨h0, hm, row, hrow⟩⟩
  exact haux (List.replicate n false) (fun _ hb => List.eq_of_mem_replicate hb)
    List.length_replicate hn

/-- One diagonalization stage defeating a single `BQP^{NP^O}` candidate `(F, p_NP, M)`:
given `O_prev` with all words of length `≤ prevBound`, produces a new stage length `n ≥ 15`
with `prevBound < 2 * n^2`, a table `X* : OrForrTable n` satisfying the OR ∘ Forrelation promise
gap, and a cutoff `nextBound ≥ 2 * n^2` such that EVERY oracle `O` extending `oracleWithTable
O_prev n X*` identically on lengths `≤ nextBound` breaks `(F, npCandLang p_NP M O)` on `0^n`. -/
private theorem exists_defeat_BQPWithNPOracle
    (F : UniformDualOracleCircuit) (p_NP : Polynomial ℕ) (M : BakerGillSolovay.Candidate)
    (O_prev : Set (List Bool)) (prevBound : ℕ) (hprevB : ∀ v ∈ O_prev, v.length ≤ prevBound) :
    ∃ (n : ℕ) (hn : 15 ≤ n) (X_star : OrForrTable n) (nextBound : ℕ),
      prevBound < 2 * n ^ 2 ∧
      2 * n ^ 2 ≤ nextBound ∧
      ((∃ row : Fin (n ^ 2) → Bool,
          2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn) (X_star row)) ∨
        (∀ row : Fin (n ^ 2) → Bool,
          forrMultiBlockAcceptProb (orForr_hN hn) (X_star row) ≤ 1 / 3)) ∧
      (∀ O : Set (List Bool),
        (∀ w : List Bool, w.length ≤ nextBound →
          (w ∈ O ↔ w ∈ oracleWithTable O_prev n X_star)) →
        ¬ ((List.replicate n false ∈ orForrLanguage O →
              2 / 3 ≤ F.acceptProb (npCandLang p_NP M O) [] (List.replicate n false)) ∧
           (List.replicate n false ∉ orForrLanguage O →
              F.acceptProb (npCandLang p_NP M O) [] (List.replicate n false) ≤ 1 / 3))) := by
  -- Step 1: Extract polynomial upper bounds on `T_F`, `ℓ_F`, `P_w`, `R_w`, and `B_forr`.
  obtain ⟨C_F, D_F, hCD_F⟩ := F.exists_poly_query_and_len_bound
  obtain ⟨A_p, D_p, hAD_p⟩ := poly_eval_le_const_pow p_NP
  let cM := M.2.2.2.1
  let dM := M.2.2.2.2
  let K_ℓ := C_F + 1
  let K_P := A_p * K_ℓ ^ D_p + 1
  let D_P := D_F * D_p
  let K_in := 2 * K_ℓ + K_P + 2
  let D_in := max D_F D_P
  let K_R := cM * K_in ^ dM + 1
  let D_R := D_in * dM
  let K_S := K_P + K_R + 14
  let D_S := max (max D_P D_R) 2
  let K_tot : ℕ :=
    64 * K_ℓ ^ 2 * ((2 + 8 * K_ℓ ^ 2) * K_R +
      2 ^ 77 * 3 ^ 14 * 8 * (17 * K_S) ^ 8 * (2 * K_S ^ 2)) + 1
  let D_tot : ℕ :=
    2 * D_F + max (2 * D_F + D_R) (28 + 10 * D_S)
  obtain ⟨n, hn15, hgt_prev, hsmall⟩ :=
    exists_large_n_poly_over_sqrt_two_pow_sq prevBound K_tot D_tot
  have hprev : ∀ v ∈ O_prev, v.length < 2 * n ^ 2 := fun v hv =>
    (hprevB v hv).trans_lt hgt_prev
  let x0 : List Bool := List.replicate n false
  have hx0_len : x0.length = n := List.length_replicate
  let cs := F.gates x0.length
  let T := DualOracleGateCode.extQueryCount cs
  let ℓ := maxExtAddrLen cs
  let P_w := p_NP.eval ℓ
  let R_w := M.clock (2 * ℓ + 1 + P_w)
  let N := 2 ^ (n ^ 2)
  have hN_ge : 2 ^ forrMinLogN ≤ N := orForr_hN hn15
  have hT_le : T ≤ K_ℓ * (n + 1) ^ D_F := by
    have h1 : T ≤ C_F * (n + 1) ^ D_F := by
      dsimp only [T, cs]; rw [hx0_len]; exact (hCD_F n).1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hℓ_le : ℓ ≤ K_ℓ * (n + 1) ^ D_F := by
    have h1 : ℓ ≤ C_F * (n + 1) ^ D_F := by
      dsimp only [ℓ, cs]; rw [hx0_len]; exact (hCD_F n).2
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hPw_le : P_w ≤ K_P * (n + 1) ^ D_P := by
    have h1 : P_w ≤ A_p * (ℓ + 1) ^ D_p := hAD_p ℓ
    have hℓ1 : ℓ + 1 ≤ K_ℓ * (n + 1) ^ D_F := by
      have h2 : ℓ ≤ C_F * (n + 1) ^ D_F := by
        dsimp only [ℓ, cs]; rw [hx0_len]; exact (hCD_F n).2
      have hpos : 1 ≤ (n + 1) ^ D_F := Nat.one_le_pow _ _ (Nat.succ_pos n)
      calc ℓ + 1 ≤ C_F * (n + 1) ^ D_F + 1 := Nat.add_le_add_right h2 1
        _ ≤ C_F * (n + 1) ^ D_F + 1 * (n + 1) ^ D_F := by omega
        _ = (C_F + 1) * (n + 1) ^ D_F := by ring
    calc P_w ≤ A_p * (K_ℓ * (n + 1) ^ D_F) ^ D_p :=
          h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ1 D_p))
      _ = (A_p * K_ℓ ^ D_p) * (n + 1) ^ (D_F * D_p) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ K_P * (n + 1) ^ D_P := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hRw_le : R_w ≤ K_R * (n + 1) ^ D_R := by
    have hin : 2 * ℓ + 1 + P_w + 1 ≤ K_in * (n + 1) ^ D_in := by
      have hpos1 : 1 ≤ (n + 1) ^ D_in := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hp1 : (n + 1) ^ D_F ≤ (n + 1) ^ D_in :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have hp2 : (n + 1) ^ D_P ≤ (n + 1) ^ D_in :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      have h1 : ℓ ≤ K_ℓ * (n + 1) ^ D_in := hℓ_le.trans (Nat.mul_le_mul_left _ hp1)
      have h2 : P_w ≤ K_P * (n + 1) ^ D_in := hPw_le.trans (Nat.mul_le_mul_left _ hp2)
      have h3 : 2 ≤ 2 * (n + 1) ^ D_in := by omega
      calc 2 * ℓ + 1 + P_w + 1 = 2 * ℓ + P_w + 2 := by omega
        _ ≤ 2 * (K_ℓ * (n + 1) ^ D_in) + K_P * (n + 1) ^ D_in + 2 * (n + 1) ^ D_in := by omega
        _ = K_in * (n + 1) ^ D_in := by dsimp only [K_in]; ring
    change cM * (2 * ℓ + 1 + P_w + 1) ^ dM ≤ K_R * (n + 1) ^ D_R
    calc cM * (2 * ℓ + 1 + P_w + 1) ^ dM
        ≤ cM * (K_in * (n + 1) ^ D_in) ^ dM :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin dM)
      _ = (cM * K_in ^ dM) * (n + 1) ^ D_R := by
          dsimp only [D_R]; rw [mul_pow, ← pow_mul]; ring
      _ ≤ K_R * (n + 1) ^ D_R := Nat.mul_le_mul_right _ (Nat.le_succ _)
  -- Step 2: Uniform `forrDist` vs uniform `AC⁰` error bound `B_forr` for every `|w| ≤ ℓ`.
  let S_max : ℕ := K_S * (n + 1) ^ D_S
  let B_forr : ℝ :=
    ((2 : ℝ) ^ 77 * (((n ^ 2 : ℕ) : ℝ) + 2) ^ 14 *
      (8 * ((16 * (S_max : ℝ) + 1) ^ 8) * ((S_max : ℝ) ^ 2 + 1))) / Real.sqrt (N : ℝ)
  have hB_forr_nn : 0 ≤ B_forr := by dsimp only [B_forr]; positivity
  have hcircuit_forr (X : OrForrTable n) (x_star : Fin (n ^ 2) → Bool)
      {w : List Bool} (hw : w.length ≤ ℓ) :
      |∑ z : BitString N, (forrDist hN_ge z).toReal *
          Set.indicator
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)))
            (fun _ => (1 : ℝ)) w -
        Finset.univ.expect (fun z : BitString N =>
          Set.indicator
            (npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z)))
            (fun _ => (1 : ℝ)) w)| ≤ B_forr := by
    classical
    simp only [Set.indicator_apply]
    obtain ⟨C, hCev, hCd, hCs⟩ := npRowLanguage_exists_circuit M p_NP hprev X x_star w
    have hlem := (lem_forr hN_ge).2.2.2 C
    have hlogN : Nat.log 2 N = n ^ 2 := Nat.log_pow (by omega) (n ^ 2)
    have hpw_w : p_NP.eval w.length ≤ P_w := poly_eval_mono_nat p_NP hw
    have hclk_w : M.clock (2 * w.length + 1 + p_NP.eval w.length) ≤ R_w :=
      clock_mono M (by omega)
    have hCs_le : C.size ≤ 1 + 2 ^ (P_w + R_w) + N :=
      hCs.trans (by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.add_le_add hpw_w hclk_w)
        omega)
    have hs_le : max 2 (Nat.log 2 ((C.size + 2) * N + 1) + 2) ≤ S_max := by
      have hlog_le : Nat.log 2 ((C.size + 2) * N + 1) ≤ P_w + R_w + 2 * n ^ 2 + 4 := by
        refine Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr ?_)
        have h1 : C.size + 2 ≤ 2 ^ (P_w + R_w + n ^ 2 + 2) := by
          have ha : 2 ^ (P_w + R_w) ≤ 2 ^ (P_w + R_w + n ^ 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hb : N ≤ 2 ^ (P_w + R_w + n ^ 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hc : 3 ≤ 2 ^ (P_w + R_w + n ^ 2 + 1) := by
            have : 2 ^ 2 ≤ 2 ^ (P_w + R_w + n ^ 2 + 1) :=
              Nat.pow_le_pow_right (by omega) (by nlinarith)
            omega
          have hpow : 2 ^ (P_w + R_w + n ^ 2 + 2) =
              2 * 2 ^ (P_w + R_w + n ^ 2 + 1) := by rw [pow_succ']
          have hpow2 : 2 ^ (P_w + R_w + n ^ 2 + 1) =
              2 * 2 ^ (P_w + R_w + n ^ 2) := by rw [pow_succ']
          omega
        have h2 : (C.size + 2) * N + 1 < 2 ^ (P_w + R_w + 2 * n ^ 2 + 5) := by
          have hm : (C.size + 2) * N ≤ 2 ^ (P_w + R_w + n ^ 2 + 2) * 2 ^ (n ^ 2) :=
            Nat.mul_le_mul_right _ h1
          have hadd : 2 ^ (P_w + R_w + n ^ 2 + 2) * 2 ^ (n ^ 2) =
              2 ^ (P_w + R_w + 2 * n ^ 2 + 2) := by rw [← pow_add]; congr 1; omega
          have hpos : 0 < 2 ^ (P_w + R_w + 2 * n ^ 2 + 2) := by positivity
          have hex : 2 ^ (P_w + R_w + 2 * n ^ 2 + 5) =
              8 * 2 ^ (P_w + R_w + 2 * n ^ 2 + 2) := by
            rw [show P_w + R_w + 2 * n ^ 2 + 5 = (P_w + R_w + 2 * n ^ 2 + 2) + 3 by omega,
              pow_add]; ring
          omega
        exact h2
      have hS_ge : P_w + R_w + 2 * n ^ 2 + 6 ≤ S_max := by
        have h1 : (n + 1) ^ D_P ≤ (n + 1) ^ D_S :=
          Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_left _ _).trans (le_max_left _ _))
        have h2 : (n + 1) ^ D_R ≤ (n + 1) ^ D_S :=
          Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_right _ _).trans (le_max_left _ _))
        have h3 : (n + 1) ^ 2 ≤ (n + 1) ^ D_S :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
        have h4 : 1 ≤ (n + 1) ^ D_S := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
        have hp := hPw_le.trans (Nat.mul_le_mul_left _ h1)
        have hr := hRw_le.trans (Nat.mul_le_mul_left _ h2)
        dsimp only [S_max, K_S]
        nlinarith
      omega
    have hmatch (z : BitString N) :
        (if (C.eval Unbounded.interpretation z) 0 = true then (1 : ℝ) else 0) =
        (if w ∈ npCandLang p_NP M (oracleWithTable O_prev n (Function.update X x_star z))
          then (1 : ℝ) else 0) := by
      simp only [mem_npCandLang_iff]
      exact ite_congr (propext (hCev z)) (fun _ => rfl) (fun _ => rfl)
    simp_rw [hmatch] at hlem
    refine hlem.trans ?_
    dsimp only [B_forr]
    rw [hlogN]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set s_nat : ℕ := max 2 (Nat.log 2 ((C.size + 2) * N + 1) + 2)
    have hsR : (s_nat : ℝ) ≤ (S_max : ℝ) := by exact_mod_cast hs_le
    have hpow_le : (16 * (s_nat : ℝ) + 1) ^ (2 * (C.depth + 1)) ≤ (16 * (S_max : ℝ) + 1) ^ 8 := by
      calc (16 * (s_nat : ℝ) + 1) ^ (2 * (C.depth + 1))
          ≤ (16 * (S_max : ℝ) + 1) ^ (2 * (C.depth + 1)) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (16 * (S_max : ℝ) + 1) ^ 8 :=
            pow_le_pow_right₀ (by have : (0 : ℝ) ≤ S_max := Nat.cast_nonneg _; linarith) (by omega)
    have hsq_le : (s_nat : ℝ) ^ 2 + 1 ≤ (S_max : ℝ) ^ 2 + 1 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg s_nat) hsR 2; linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hsq_le
      (by positivity) (by positivity)
  -- Step 3: Combine BBBV + `AC⁰`-Forrelation via `expect_yes_sub_expect_no_lt`.
  have h16M_lt :
      16 * (4 * (T : ℝ) ^ 2 * ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr)) <
        (1 / 12 : ℝ) ^ 2 := by
    have h16M_le : 16 * (4 * (T : ℝ) ^ 2 *
        ((2 + 8 * (T : ℝ) ^ 2) * (R_w : ℝ) / (N : ℝ) + B_forr)) ≤
        (K_tot : ℝ) * ((n + 1 : ℝ) ^ D_tot) / Real.sqrt (N : ℝ) :=
      qcma_err_poly_bound hT_le hRw_le (by dsimp only [K_S]; omega)
        (Nat.one_le_two_pow (n := n ^ 2)) (Nat.le_succ _) (rfl : D_tot = _)
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ (n ^ 2) := by dsimp only [N]; push_cast; rfl
    rw [hN_eq] at h16M_le ⊢
    linarith
  let accF (X : OrForrTable n) : ℝ :=
    F.acceptProb (npCandLang p_NP M (oracleWithTable O_prev n X)) [] x0
  have hacc_diff_lt :
      (∑ Y : OrForrTable n, (orForrTableDistYes hn15 Y).toReal * accF Y) -
        (Finset.univ.expect accF) < 1 / 12 :=
    expect_yes_sub_expect_no_lt F p_NP M O_prev hn15 hprev B_forr hB_forr_nn hcircuit_forr h16M_lt
  -- Step 4: Extract a promise-valid table `X_star` defeating `F` on `0^n` via Markov bounds.
  have hex_defeat := exists_defeat_table_of_expect_diff_lt hn15 accF
    (fun _ => F.acceptProb_nonneg _ [] x0) (fun _ => F.acceptProb_le_one _ [] x0) hacc_diff_lt
  -- Step 5: Package `(n, hn15, X_star, nextBound)` with locality.
  obtain ⟨X_star, hX_star⟩ := hex_defeat
  let nextBound := max (2 * n ^ 2) R_w
  refine ⟨n, hn15, X_star, nextBound, hgt_prev, le_max_left _ _, ?_, fun O hO_ag hdec => ?_⟩
  · rcases hX_star with ⟨hno, _⟩ | ⟨hyes, _⟩
    · exact Or.inr hno
    · exact Or.inl hyes
  · have hL_ag : ∀ w : List Bool, w.length ≤ ℓ →
        (w ∈ npCandLang p_NP M O ↔
          w ∈ npCandLang p_NP M (oracleWithTable O_prev n X_star)) := by
      intro w hw
      simp only [mem_npCandLang_iff]
      refine exists_congr fun cw => and_congr_right fun hcw => ?_
      have hclk : M.clock (encPair encBits encBits (w, cw)).length ≤ nextBound := by
        have hlen : (encPair encBits encBits (w, cw)).length ≤ 2 * ℓ + 1 + P_w := by
          rw [length_encPair, encBits_apply, encBits_apply, hcw]
          dsimp only
          have := poly_eval_mono_nat p_NP hw; omega
        exact (clock_mono M hlen).trans (le_max_right _ _)
      have hag : ∀ q ∈ OracleComp.queriesWith
          (languageOracle (oracleWithTable O_prev n X_star))
          (detRun M (encPair encBits encBits (w, cw))),
          q.2 ∈ O ↔ q.2 ∈ oracleWithTable O_prev n X_star := fun q hq =>
        hO_ag q.2 ((query_len_le_of_mem_queriesWith_detRun M _ _ q hq).trans hclk)
      rw [(interpret_languageOracle_congr _ hag).1]
    have hacc_eq : F.acceptProb (npCandLang p_NP M O) [] x0 = accF X_star := by
      dsimp only [accF]
      rw [UniformDualOracleCircuit.acceptProb_eq_measureProb,
        UniformDualOracleCircuit.acceptProb_eq_measureProb]
      rw [F.runState_congr_le_maxExtAddrLen (O₁ := npCandLang p_NP M O)
        (O₂ := npCandLang p_NP M (oracleWithTable O_prev n X_star)) hL_ag]
    have hrow_eq : ∀ row : Fin (n ^ 2) → Bool, oracleForrRow O n row = X_star row := fun row => by
      rw [oracleForrRow_congr (fun w hw => hO_ag w (by omega)) row,
        oracleForrRow_oracleWithTable hprev X_star row]
    rcases hX_star with ⟨hno, hgt⟩ | ⟨hyes, hlt⟩
    · have hnotMem : List.replicate n false ∉ orForrLanguage O := by
        rw [mem_orForrLanguage_replicate_iff O hn15]
        rintro ⟨row, hrow⟩
        rw [hrow_eq row] at hrow
        linarith [hno row]
      have hle := hdec.2 hnotMem
      rw [show List.replicate n false = x0 from rfl, hacc_eq] at hle
      linarith
    · have hMem : List.replicate n false ∈ orForrLanguage O := by
        rw [mem_orForrLanguage_replicate_iff O hn15]
        obtain ⟨row, hrow⟩ := hyes
        exact ⟨row, by rwa [hrow_eq row]⟩
      have hge := hdec.1 hMem
      rw [show List.replicate n false = x0 from rfl, hacc_eq] at hge
      linarith

/-! ### Stage-by-Stage Diagonalization: `prop:OracleSep`, `thm:2_ext`, `cor:QCIP_oracle` -/

/-- State of the `k`-th diagonalization stage for `prop:OracleSep`. -/
private structure StageState where
  oracle : Set (List Bool)
  bound : ℕ
  stageLens : List ℕ
  oracle_le : ∀ w ∈ oracle, w.length ≤ bound
  oracle_layers : ∀ w ∈ oracle, ∃ n ∈ stageLens, w.length = 2 * n ^ 2
  stageLens_ge : ∀ n ∈ stageLens, 15 ≤ n
  stageLens_bound : ∀ n ∈ stageLens, 2 * n ^ 2 ≤ bound
  stageLens_gap : ∀ n ∈ stageLens, ∀ (hn : 15 ≤ n),
    (∃ row : Fin (n ^ 2) → Bool,
      2 / 3 ≤ forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow oracle n row)) ∨
    (∀ row : Fin (n ^ 2) → Bool,
      forrMultiBlockAcceptProb (orForr_hN hn) (oracleForrRow oracle n row) ≤ 1 / 3)

private abbrev DiagCand :=
  UniformDualOracleCircuit × Polynomial ℕ × BakerGillSolovay.Candidate

private def StageState.init : StageState where
  oracle := ∅
  bound := 0
  stageLens := []
  oracle_le := fun _ h => h.elim
  oracle_layers := fun _ h => h.elim
  stageLens_ge := fun _ h => by simp at h
  stageLens_bound := fun _ h => by simp at h
  stageLens_gap := fun _ h => by simp at h

private noncomputable def StageState.step (enum : ℕ → Option DiagCand) (k : ℕ)
    (st : StageState) : StageState :=
  match enum k with
  | none => st
  | some ⟨F, p_NP, M⟩ =>
    let hex := exists_defeat_BQPWithNPOracle F p_NP M st.oracle st.bound st.oracle_le
    let n := hex.choose
    let hn : 15 ≤ n := hex.choose_spec.choose
    let X_star : OrForrTable n := hex.choose_spec.choose_spec.choose
    let nextB : ℕ := hex.choose_spec.choose_spec.choose_spec.choose
    let hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
    let hgt : st.bound < 2 * n ^ 2 := hspec.1
    let hle : 2 * n ^ 2 ≤ nextB := hspec.2.1
    let hgapX := hspec.2.2.1
    let O' := oracleWithTable st.oracle n X_star
    { oracle := O'
      bound := nextB
      stageLens := n :: st.stageLens
      oracle_le := fun w hw => by
        rcases hw with hw | ⟨row, y, rfl, _⟩
        · exact (st.oracle_le w hw).trans (by omega)
        · rw [List.length_append, List.length_ofFn, length_binaryWord y.2]; omega
      oracle_layers := fun w hw => by
        rcases hw with hw | ⟨row, y, rfl, _⟩
        · obtain ⟨m, hm, hml⟩ := st.oracle_layers w hw
          exact ⟨m, List.mem_cons_of_mem _ hm, hml⟩
        · exact ⟨n, List.mem_cons_self .., by
            rw [List.length_append, List.length_ofFn, length_binaryWord y.2]; omega⟩
      stageLens_ge := fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hn
        · exact st.stageLens_ge m hm'
      stageLens_bound := fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hle
        · exact (st.stageLens_bound m hm').trans (by omega)
      stageLens_gap := fun m hm hm15 => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hrow : ∀ row, oracleForrRow O' n row = X_star row := fun row =>
            oracleForrRow_oracleWithTable (fun v hv => (st.oracle_le v hv).trans_lt hgt)
              X_star row
          rcases hgapX with ⟨row, h⟩ | h
          · exact Or.inl ⟨row, by rw [hrow row]; exact h⟩
          · exact Or.inr fun row => by rw [hrow row]; exact h row
        · have hlt : 2 * m ^ 2 < 2 * n ^ 2 := (st.stageLens_bound m hm').trans_lt hgt
          have hrow : ∀ row, oracleForrRow O' m row = oracleForrRow st.oracle m row := fun row =>
            oracleForrRow_congr (fun w hw => mem_oracleWithTable_of_length_ne (by omega)) row
          rcases st.stageLens_gap m hm' hm15 with ⟨row, h⟩ | h
          · exact Or.inl ⟨row, by rw [hrow row]; exact h⟩
          · exact Or.inr fun row => by rw [hrow row]; exact h row }

private noncomputable def stageSeq (enum : ℕ → Option DiagCand) : ℕ → StageState
  | 0 => StageState.init
  | k + 1 => StageState.step enum k (stageSeq enum k)

/-- **`prop:OracleSep`** (`main.tex:258`): there exists a classical oracle `O` relative to which
`QCMA^O ⊄ BQP^{NP^O}`. -/
theorem prop_OracleSep : ∃ O : Set (List Bool), ¬ (QCMA_O O ⊆ BQPWithNPOracle O) := by
  classical
  have : Countable (Polynomial ℕ) := countable_polynomial_nat
  have : Countable DiagCand := inferInstance
  let _ : Encodable DiagCand := Encodable.ofCountable DiagCand
  let enum : ℕ → Option DiagCand := Encodable.decode (α := DiagCand)
  let seq : ℕ → StageState := stageSeq enum
  have hstep_sub (k : ℕ) : (seq k).oracle ⊆ (seq (k + 1)).oracle := by
    change (seq k).oracle ⊆ (StageState.step enum k (seq k)).oracle
    unfold StageState.step
    cases enum k with
    | none => exact Set.Subset.rfl
    | some c => rcases c with ⟨F, p_NP, M⟩; exact Set.subset_union_left
  have hstep_bound (k : ℕ) : (seq k).bound ≤ (seq (k + 1)).bound := by
    change (seq k).bound ≤ (StageState.step enum k (seq k)).bound
    unfold StageState.step
    cases enum k with
    | none => exact le_rfl
    | some c =>
      rcases c with ⟨F, p_NP, M⟩
      dsimp only
      have hspec := (exists_defeat_BQPWithNPOracle F p_NP M (seq k).oracle
        (seq k).bound (seq k).oracle_le).choose_spec.choose_spec.choose_spec.choose_spec
      omega
  have hstep_agree (k : ℕ) : ∀ w : List Bool, w.length ≤ (seq k).bound →
      (w ∈ (seq (k + 1)).oracle ↔ w ∈ (seq k).oracle) := by
    intro w hw
    change w ∈ (StageState.step enum k (seq k)).oracle ↔ w ∈ (seq k).oracle
    unfold StageState.step
    cases enum k with
    | none => exact Iff.rfl
    | some c =>
      rcases c with ⟨F, p_NP, M⟩
      dsimp only
      have hspec := (exists_defeat_BQPWithNPOracle F p_NP M (seq k).oracle
        (seq k).bound (seq k).oracle_le).choose_spec.choose_spec.choose_spec.choose_spec
      exact mem_oracleWithTable_of_length_ne (by have := hspec.1; omega)
  have hmono_sub : ∀ {j k : ℕ}, j ≤ k → (seq j).oracle ⊆ (seq k).oracle := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ r _ ih => exact ih.trans (hstep_sub r)
  have hmono_bound : ∀ {j k : ℕ}, j ≤ k → (seq j).bound ≤ (seq k).bound := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih => exact ih.trans (hstep_bound r)
  have hmono_agree : ∀ {j k : ℕ}, j ≤ k → ∀ w : List Bool, w.length ≤ (seq j).bound →
      (w ∈ (seq k).oracle ↔ w ∈ (seq j).oracle) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _ _; exact Iff.rfl
    | succ r hjr ih =>
      intro w hw
      exact (hstep_agree r w (hw.trans (hmono_bound hjr))).trans (ih w hw)
  let O_star : Set (List Bool) := ⋃ k : ℕ, (seq k).oracle
  have hO_agree (k : ℕ) (w : List Bool) (hw : w.length ≤ (seq k).bound) :
      w ∈ O_star ↔ w ∈ (seq k).oracle := by
    simp only [O_star, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rcases le_total j k with hjk | hkj
      · exact hmono_sub hjk hj
      · exact (hmono_agree hkj w hw).mp hj
    · intro hk; exact ⟨k, hk⟩
  -- 1. Prove `orForrProblem O_star ∈ QCMA_O O_star`.
  have hmem_QCMA : orForrProblem O_star ∈ QCMA_O O_star := by
    refine orForrProblem_mem_QCMA_O fun n hn => ?_
    by_cases hex : ∃ k : ℕ, n ∈ (seq k).stageLens
    · obtain ⟨k, hk⟩ := hex
      have hle := (seq k).stageLens_bound n hk
      have hrow : ∀ row, oracleForrRow O_star n row = oracleForrRow (seq k).oracle n row :=
        fun row => oracleForrRow_congr (fun w hw => hO_agree k w (by omega)) row
      rcases (seq k).stageLens_gap n hk hn with ⟨row, h⟩ | h
      · exact Or.inl ⟨row, by rw [hrow row]; exact h⟩
      · exact Or.inr fun row => by rw [hrow row]; exact h row
    · right
      intro row
      have hno : ∀ v ∈ O_star, v.length ≠ 2 * n ^ 2 := by
        intro v hv hlen
        obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, hm, hml⟩ := (seq k).oracle_layers v hvk
        have hmn : m = n := by nlinarith
        exact hex ⟨k, hmn ▸ hm⟩
      rw [oracleForrRow_of_empty_layer hno row]
      refine (forrMultiBlockAcceptProb_zero_le (orForr_hN hn)).trans ?_
      have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := one_le_pow₀ (by norm_num)
      have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by
        have : 2 ^ 1 ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hcast : (((2 ^ (n ^ 2) : ℕ) : ℝ)) = (2 : ℝ) ^ (n ^ 2) := by push_cast; rfl
      rw [hcast]; nlinarith
  -- 2. Prove `orForrProblem O_star ∉ BQPWithNPOracle O_star`.
  refine ⟨O_star, fun hsub => ?_⟩
  obtain ⟨L, hL_NP, F, _, _, hyes, hno⟩ := hsub hmem_QCMA
  obtain ⟨p_NP, M, rfl⟩ := exists_npCandLang_of_mem_NPWithOracle hL_NP
  let c : DiagCand := (F, p_NP, M)
  let k : ℕ := Encodable.encode c
  have hdec : enum k = some c := by
    dsimp only [enum, k]; exact Encodable.encodek c
  let hex := exists_defeat_BQPWithNPOracle F p_NP M (seq k).oracle (seq k).bound (seq k).oracle_le
  have hseq_succ : seq (k + 1) = StageState.step enum k (seq k) := rfl
  have hO_succ : (seq (k + 1)).oracle =
      oracleWithTable (seq k).oracle hex.choose hex.choose_spec.choose_spec.choose := by
    rw [hseq_succ]; unfold StageState.step; rw [hdec]
  have hB_succ : (seq (k + 1)).bound = hex.choose_spec.choose_spec.choose_spec.choose := by
    rw [hseq_succ]; unfold StageState.step; rw [hdec]
  have hdef := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 O_star (fun w hw => by
    rw [← hO_succ]; exact hO_agree (k + 1) w (by rw [hB_succ]; exact hw))
  exact hdef ⟨fun h => hyes _ h, fun h => hno _ h⟩

/-- **`thm:2_ext`** (`main.tex:126,868`): for every constant `q : ℕ`, there exists an oracle `O`
relative to which `QCPCP[q]^O ⊆ QCPCP_Q[q]^O ⊂ QCMA^O`. -/
theorem thm_2_ext (q : ℕ) :
    ∃ O : Set (List Bool),
      QCPCP_O (fun _ => q) O ⊆ QCPCP_Q_O (fun _ => q) O ∧
      QCPCP_Q_O (fun _ => q) O ⊂ QCMA_O O := by
  obtain ⟨O, hnot⟩ := prop_OracleSep
  have hlem := lem_contwithA q O
  have hsub_QCMA : QCPCP_Q_O (fun _ => q) O ⊆ QCMA_O O := by
    intro A hA
    obtain ⟨_, ⟨p, rfl⟩, hpA⟩ := hA
    exact QCPCPQWithOracle_subset_QCMAWithOracle p (fun _ => q) (fun _ => 2 / 3)
      (fun _ => 1 / 3) O hpA
  refine ⟨O, hlem.1, Set.ssubset_iff_subset_ne.mpr ⟨hsub_QCMA, fun heq => hnot ?_⟩⟩
  rw [← heq]
  exact hlem.2.1.trans (hlem.2.2.1.trans hlem.2.2.2)

/-- **`cor:QCIP_oracle`** (`main.tex:181`): for every `k ≥ 1`, there exists an oracle `O` relative
to which `QCIP[k]^O ⊄ (BQ · NP^O)^O` (and hence also `QCIP[k]^O ⊄ (BQ · NP)^O`). -/
theorem cor_QCIP_oracle {k : ℕ} (hk : 1 ≤ k) :
    ∃ O : Set (List Bool),
      ¬ (QCIPWithOracle (fun _ => 2 / 3) (fun _ => 1 / 3) k O ⊆
          BQOpWithOracle O (promiseClass (NPWithOracle O encBits))) ∧
      ¬ (QCIPWithOracle (fun _ => 2 / 3) (fun _ => 1 / 3) k O ⊆
          BQOpWithOracle O (promiseClass (NP encBits))) := by
  obtain ⟨O, hnot⟩ := prop_OracleSep
  have hQCMA_sub : QCMA_O O ⊆ QCIPWithOracle (fun _ => 2 / 3) (fun _ => 1 / 3) k O :=
    QCMAWithOracle_subset_QCIPWithOracle (fun _ => 2 / 3) (fun _ => 1 / 3) hk O
  have hBQ_sub := BQOpWithOracle_NP_subset_BQPWithNPOracle O
  have hNP_sub : BQOpWithOracle O (promiseClass (NP encBits)) ⊆
      BQOpWithOracle O (promiseClass (NPWithOracle O encBits)) := (lem_contwithA 0 O).2.2.1
  exact ⟨O, fun h => hnot (hQCMA_sub.trans (h.trans hBQ_sub)),
    fun h => hnot (hQCMA_sub.trans (h.trans (hNP_sub.trans hBQ_sub)))⟩

end Papers.arxiv_2411_00946
