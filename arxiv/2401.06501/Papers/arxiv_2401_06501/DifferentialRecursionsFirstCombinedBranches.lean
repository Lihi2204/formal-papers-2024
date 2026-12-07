module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.Operators

import Papers.arxiv_2401_06501.BranchHelpers
import Papers.arxiv_2401_06501.DifferentialRecursionsFirstBranches

/-!
# Terminating Combined Differential-Recursion Branches for `ℱ₂⁽¹⁾`

Extension of `DifferentialRecursionsFirstBranches.lean` proving all 45 combined second-order
Euler `(θ, φ)` differential recursion relations on the valid terminating `-ℕ` branches
(`a ∈ -ℕ` and `b₁, b₂ ∈ -ℕ`) with arbitrary complex parameters `t₁, t₂ : ℂ` and arbitrary steps
`k₁, k₂ : ℕ` for `discreteAppellF2₁` (`arXiv:2401.06501v1`), proved under standard Lean axioms.

## Source correspondence

- Section 5, `main.tex` lines 489–535: terminating `-ℕ` branches of the 45 combined differential
  recursion relations for `ℱ₂⁽¹⁾`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Internal Operator-Commutation and Pairing Helpers -/

private def linOp (α β γ : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α * G x y + β * eulerThetaX G x y + γ * eulerPhiY G x y

private lemma rw_tp (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftThetaPhi c G = linOp c 1 1 G :=
  funext fun _ ↦ funext fun _ ↦ by simp only [eulerShiftThetaPhi_apply, linOp, one_mul]

private lemma rw_t (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftTheta c G = linOp c 1 0 G :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [eulerShiftTheta_apply, linOp, one_mul, zero_mul, add_zero]

private lemma rw_p (c : ℂ) (G : ℂ → ℂ → ℂ) : eulerShiftPhi c G = linOp c 0 1 G :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [eulerShiftPhi_apply, linOp, one_mul, zero_mul, add_zero]

private lemma linOp_const_mul (α β γ c : ℂ) (G : ℂ → ℂ → ℂ) (x y : ℂ) :
    linOp α β γ (fun u v ↦ c * G u v) x y = c * linOp α β γ G x y := by
  simp only [linOp, eulerThetaX_const_mul, eulerPhiY_const_mul]; ring

private lemma linOp_sum_pow (α β γ : ℂ) (s₁ s₂ : Finset ℕ) (C : ℕ → ℕ → ℂ) (x y : ℂ) :
    linOp α β γ (fun u v ↦ ∑ m ∈ s₁, ∑ n ∈ s₂, C m n * u ^ m * v ^ n) x y =
      ∑ m ∈ s₁, ∑ n ∈ s₂, ((α + β * m + γ * n) * C m n) * x ^ m * y ^ n := by
  rw [linOp, eulerThetaX_sum_pow, eulerPhiY_sum_pow, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; ring

private lemma f21_linOp_comm_of_sum_pow (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) (M N : ℕ) (C : ℕ → ℕ → ℂ)
    (F : ℂ → ℂ → ℂ)
    (hF : F = fun u v ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
      C m n * u ^ m * v ^ n) (x y : ℂ) :
    linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ F u v) x y =
      linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ F u v) x y := by
  rw [hF]
  have h1 : ∀ c₁' c₂' c₃', (fun u v ↦ linOp c₁' c₂' c₃' (fun p q ↦ ∑ m ∈ Finset.range (M + 1),
      ∑ n ∈ Finset.range (N + 1), C m n * p ^ m * q ^ n) u v) =
      fun u v ↦ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        ((c₁' + c₂' * m + c₃' * n) * C m n) * u ^ m * v ^ n :=
    fun _ _ _ ↦ funext fun u ↦ funext fun v ↦ linOp_sum_pow _ _ _ _ _ _ u v
  rw [h1 α₂ β₂ γ₂, h1 α₁ β₁ γ₁, linOp_sum_pow, linOp_sum_pow]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma f21_linOp_comm_na (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂
        (fun p q ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y =
      linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁
        (fun p q ↦ discreteAppellF2₁ (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y := by
  refine f21_linOp_comm_of_sum_pow α₁ β₁ γ₁ α₂ β₂ γ₂ L L
    (fun m n ↦ discreteAppellF2₁Term (-(L : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n)) _ ?_ x y
  ext u v
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]

private lemma f21_linOp_comm_nb (α₁ β₁ γ₁ α₂ β₂ γ₂ a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂
        (fun p q ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y =
      linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁
        (fun p q ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y := by
  refine f21_linOp_comm_of_sum_pow α₁ β₁ γ₁ α₂ β₂ γ₂ M N
    (fun m n ↦ discreteAppellF2₁Term a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ 1 1 (m, n))
    _ ?_ x y
  ext u v
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u v]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₁Term_def, one_pow, mul_one]

private lemma diff_rec_rr_of {p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ} {F G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ}
    (hcomm : linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ F u v) x y =
      linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ F u v) x y)
    (h1 : ∀ u v, p₁ * G₁ u v = linOp α₁ β₁ γ₁ F u v)
    (h2 : ∀ u v, p₂ * G₂ u v = linOp α₂ β₂ γ₂ F u v) :
    p₁ * linOp α₂ β₂ γ₂ G₁ x y - p₂ * linOp α₁ β₁ γ₁ G₂ x y = 0 := by
  rw [← linOp_const_mul, show (fun u v ↦ p₁ * G₁ u v) = _ from funext fun u ↦ funext fun v ↦
    h1 u v, ← linOp_const_mul, show (fun u v ↦ p₂ * G₂ u v) = _ from funext fun u ↦ funext fun v ↦
    h2 u v, hcomm, sub_self]

private lemma diff_rec_rl_of {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ} {F G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ}
    (hp : p = p₁ * p₂) (h1 : ∀ u v, p₁ * G₁ u v = linOp α₁ β₁ γ₁ F u v)
    (h2 : ∀ u v, linOp α₂ β₂ γ₂ G₂ u v = p₂ * F u v) :
    p * G₁ x y - linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ G₂ u v) x y = 0 := by
  rw [show (fun u v ↦ linOp α₂ β₂ γ₂ G₂ u v) = _ from funext fun u ↦ funext fun v ↦ h2 u v,
    linOp_const_mul, ← h1 x y, hp]; ring

private lemma diff_rec_rl_swap_of {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ} {F G₁ G₂ : ℂ → ℂ → ℂ}
    {x y : ℂ} (hp : p = p₁ * p₂)
    (hcomm : linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ G₂ u v) x y =
      linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ G₂ u v) x y)
    (h1 : ∀ u v, p₁ * G₁ u v = linOp α₁ β₁ γ₁ F u v)
    (h2 : ∀ u v, linOp α₂ β₂ γ₂ G₂ u v = p₂ * F u v) :
    p * G₁ x y - linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ G₂ u v) x y = 0 := by
  rw [← hcomm]; exact diff_rec_rl_of hp h1 h2

private lemma diff_rec_lr_swap_of {p p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ} {F G₁ G₂ : ℂ → ℂ → ℂ}
    {x y : ℂ} (hp : p = p₂ * p₁)
    (hcomm : linOp α₂ β₂ γ₂ (fun u v ↦ linOp α₁ β₁ γ₁ G₁ u v) x y =
      linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ G₁ u v) x y)
    (h1 : ∀ u v, linOp α₁ β₁ γ₁ G₁ u v = p₁ * F u v)
    (h2 : ∀ u v, p₂ * G₂ u v = linOp α₂ β₂ γ₂ F u v) :
    linOp α₁ β₁ γ₁ (fun u v ↦ linOp α₂ β₂ γ₂ G₁ u v) x y - p * G₂ x y = 0 := by
  have h := diff_rec_rl_swap_of hp hcomm h2 h1
  linear_combination -h

private lemma diff_rec_ll_of {p₁ p₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ} {F G₁ G₂ : ℂ → ℂ → ℂ} {x y : ℂ}
    (h1 : linOp α₁ β₁ γ₁ G₁ x y = p₁ * F x y) (h2 : linOp α₂ β₂ γ₂ G₂ x y = p₂ * F x y) :
    p₂ * linOp α₁ β₁ γ₁ G₁ x y - p₁ * linOp α₂ β₂ γ₂ G₂ x y = 0 := by
  rw [h1, h2]; ring

/-! ### Section 2: Combined Differential Recursions on `a ∈ -ℕ` -/

private lemma rel_a_add_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂
        t₁ t₂ k₁ k₂ u v =
      linOp (-((L + 1 : ℕ) : ℂ)) 1 1
        (fun s w ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_tp]; exact discreteAppellF2₁_diff_rel_a_add_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_a_sub_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    linOp (-((L + 1 : ℕ) : ℂ) - 1) 1 1 (fun s w ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_tp]; exact discreteAppellF2₁_diff_rel_a_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₁_add_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    b₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v =
      linOp b₁ 1 0
        (fun s w ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_t]; exact discreteAppellF2₁_diff_rel_b₁_add_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₁_sub_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    linOp (b₁ - 1) 1 0 (fun s w ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_t]; exact discreteAppellF2₁_diff_rel_b₁_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₂_add_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    b₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v =
      linOp b₂ 0 1
        (fun s w ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_p]; exact discreteAppellF2₁_diff_rel_b₂_add_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₂_sub_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    linOp (b₂ - 1) 0 1 (fun s w ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_p]; exact discreteAppellF2₁_diff_rel_b₂_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_c₁_sub_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (u v : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v =
      linOp (c₁ - 1) 1 0
        (fun s w ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_c₁_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hc₁ u v

private lemma rel_c₁_add_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (u v : ℂ) :
    linOp c₁ 1 0 (fun s w ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ s w) u v =
      c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_c₁_add_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hc₁ u v

private lemma rel_c₂_sub_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (u v : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v =
      linOp (c₂ - 1) 0 1
        (fun s w ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_c₂_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hc₂ u v

private lemma rel_c₂_add_na {L : ℕ} {b₁ b₂ c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (u v : ℂ) :
    linOp c₂ 0 1 (fun s w ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ s w) u v =
      c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_c₂_add_of_neg_nat_a L b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ hc₂ u v

/-- Combined differential recursion (1) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_a_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftThetaPhi
        (-((L + 1 : ℕ) : ℂ) - 1) (fun p q ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1)
          b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp]; exact diff_rec_rl_of rfl rel_a_add_na rel_a_sub_na

/-- Combined differential recursion (2) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * (b₁ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rl_of rfl rel_a_add_na rel_b₁_sub_na

/-- Combined differential recursion (3) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * (b₂ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rl_of rfl rel_a_add_na rel_b₂_sub_na

/-- Combined differential recursion (4) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * c₁ *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rl_of rfl rel_a_add_na (rel_c₁_add_na hc₁)

/-- Combined differential recursion (5) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * c₂ *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rl_of rfl rel_a_add_na (rel_c₂_add_na hc₂)

/-- Combined differential recursion (6) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      b₁ * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_a_add_na rel_b₁_add_na

/-- Combined differential recursion (7) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      b₂ * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_a_add_na rel_b₂_add_na

/-- Combined differential recursion (8) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_a_add_na (rel_c₁_sub_na hc₁)

/-- Combined differential recursion (9) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (-((L + 1 : ℕ) : ℂ)) * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ)) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_a_add_na (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (10) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      b₁ * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_t]
  have hc : -((L + 1 : ℕ) : ℂ) - 1 = -((L + 2 : ℕ) : ℂ) := by push_cast; ring
  have hcomm := f21_linOp_comm_na b₁ 1 0 (-((L + 1 : ℕ) : ℂ) - 1) 1 1 (L + 2)
    b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
  rw [← hc] at hcomm
  exact diff_rec_lr_swap_of rfl hcomm rel_a_sub_na rel_b₁_add_na

/-- Combined differential recursion (11) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      b₂ * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_p]
  have hc : -((L + 1 : ℕ) : ℂ) - 1 = -((L + 2 : ℕ) : ℂ) := by push_cast; ring
  have hcomm := f21_linOp_comm_na b₂ 0 1 (-((L + 1 : ℕ) : ℂ) - 1) 1 1 (L + 2)
    b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
  rw [← hc] at hcomm
  exact diff_rec_lr_swap_of rfl hcomm rel_a_sub_na rel_b₂_add_na

/-- Combined differential recursion (12) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_t]
  have hc : -((L + 1 : ℕ) : ℂ) - 1 = -((L + 2 : ℕ) : ℂ) := by push_cast; ring
  have hcomm := f21_linOp_comm_na (c₁ - 1) 1 0 (-((L + 1 : ℕ) : ℂ) - 1) 1 1 (L + 2)
    b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
  rw [← hc] at hcomm
  exact diff_rec_lr_swap_of rfl hcomm rel_a_sub_na (rel_c₁_sub_na hc₁)

/-- Combined differential recursion (13) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_p]
  have hc : -((L + 1 : ℕ) : ℂ) - 1 = -((L + 2 : ℕ) : ℂ) := by push_cast; ring
  have hcomm := f21_linOp_comm_na (c₂ - 1) 0 1 (-((L + 1 : ℕ) : ℂ) - 1) 1 1 (L + 2)
    b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y
  rw [← hc] at hcomm
  exact diff_rec_lr_swap_of rfl hcomm rel_a_sub_na (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (14) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (b₁ - 1) * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_ll_of (rel_a_sub_na x y) (rel_b₁_sub_na x y)

/-- Combined differential recursion (15) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (b₂ - 1) * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_ll_of (rel_a_sub_na x y) (rel_b₂_sub_na x y)

/-- Combined differential recursion (16) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_ll_of (rel_a_sub_na x y) (rel_c₁_add_na hc₁ x y)

/-- Combined differential recursion (17) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftThetaPhi (-((L + 1 : ℕ) : ℂ) - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_ll_of (rel_a_sub_na x y) (rel_c₂_add_na hc₂ x y)

/-- Combined differential recursion (18) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    b₁ * (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta b₁ (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_rl_of rfl rel_b₁_add_na rel_b₁_sub_na

/-- Combined differential recursion (19) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    b₁ * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      b₂ * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₁_add_na rel_b₂_add_na

/-- Combined differential recursion (20) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    b₁ * (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta b₁ (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl_of rfl rel_b₁_add_na rel_b₂_sub_na

/-- Combined differential recursion (21) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₁_add_na (rel_c₁_sub_na hc₁)

/-- Combined differential recursion (22) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftTheta b₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₁_add_na (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (23) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₁_add_na (rel_c₁_add_na hc₁)

/-- Combined differential recursion (24) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₁_add_na (rel_c₂_add_na hc₂)

/-- Combined differential recursion (25) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    b₂ * (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi b₂ (fun u v ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl_of rfl rel_b₂_add_na rel_b₁_sub_na

/-- Combined differential recursion (26) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    b₂ * (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi b₂ (fun u v ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_rl_of rfl rel_b₂_add_na rel_b₂_sub_na

/-- Combined differential recursion (27) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₂_add_na (rel_c₁_sub_na hc₁)

/-- Combined differential recursion (28) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftPhi b₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₂_add_na (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (29) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₂_add_na (rel_c₁_add_na hc₁)

/-- Combined differential recursion (30) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₂_add_na (rel_c₂_add_na hc₂)

/-- Combined differential recursion (31) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (b₂ - 1) * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₁ - 1) * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_b₁_sub_na x y) (rel_b₂_sub_na x y)

/-- Combined differential recursion (32) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (b₁ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t]
  exact diff_rec_lr_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₁_sub_na (rel_c₁_sub_na hc₁)

/-- Combined differential recursion (33) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (b₁ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₁_sub_na (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (34) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₁ - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_ll_of (rel_b₁_sub_na x y) (rel_c₁_add_na hc₁ x y)

/-- Combined differential recursion (35) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftTheta (b₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₁ - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_b₁_sub_na x y) (rel_c₂_add_na hc₂ x y)

/-- Combined differential recursion (36) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (b₂ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₂_sub_na (rel_c₁_sub_na hc₁)

/-- Combined differential recursion (37) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (b₂ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_p]
  exact diff_rec_lr_swap_of rfl (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    rel_b₂_sub_na (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (38) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₂ - 1) * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_b₂_sub_na x y) (rel_c₁_add_na hc₁ x y)

/-- Combined differential recursion (39) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftPhi (b₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (b₂ - 1) * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_ll_of (rel_b₂_sub_na x y) (rel_c₂_add_na hc₂ x y)

private lemma hc_sub_to_add {c : ℂ} (hc : ∀ m : ℕ, c - 1 + (m : ℂ) ≠ 0) :
    ∀ m : ℕ, c + (m : ℂ) ≠ 0 :=
  fun m h ↦ hc (m + 1) (by push_cast; linear_combination h)

/-- Combined differential recursion (40) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl_of (mul_comm _ _) (rel_c₁_sub_na hc₁) (rel_c₁_add_na (hc_sub_to_add hc₁))

/-- Combined differential recursion (41) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    (c₁ - 1) * eulerShiftPhi (c₂ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftTheta (c₁ - 1) (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    (rel_c₁_sub_na hc₁) (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (42) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    c₂ * (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_of (mul_comm _ _) (rel_c₁_sub_na hc₁) (rel_c₂_add_na hc₂)

/-- Combined differential recursion (43) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      c₁ * (c₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap_of (mul_comm _ _)
    (f21_linOp_comm_na _ _ _ _ _ _ (L + 1) _ _ _ _ _ _ _ _ x y)
    (rel_c₁_add_na hc₁) (rel_c₂_sub_na hc₂)

/-- Combined differential recursion (44) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftTheta c₁ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y -
      c₁ * eulerShiftPhi c₂ (fun u v ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_c₁_add_na hc₁ x y) (rel_c₂_add_na hc₂ x y)

/-- Combined differential recursion (45) on `a = -((L + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₂_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * (c₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi (c₂ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl_of (mul_comm _ _) (rel_c₂_sub_na hc₂) (rel_c₂_add_na (hc_sub_to_add hc₂))

/-! ### Section 3: Combined Differential Recursions on `b₁, b₂ ∈ -ℕ` -/

private lemma rel_a_add_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    a * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ u v =
      linOp a 1 1 (fun s w ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_tp]; exact discreteAppellF2₁_diff_rel_a_add_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_a_sub_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    linOp (a - 1) 1 1 (fun s w ↦ discreteAppellF2₁ (a - 1) (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (a - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ u v := by
  rw [← rw_tp]; exact discreteAppellF2₁_diff_rel_a_sub_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₁_add_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) + 1)
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v =
      linOp (-((M + 1 : ℕ) : ℂ)) 1 0 (fun s w ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_t]; exact discreteAppellF2₁_diff_rel_b₁_add_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₁_sub_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    linOp (-((M + 1 : ℕ) : ℂ) - 1) 1 0 (fun s w ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_t]; exact discreteAppellF2₁_diff_rel_b₁_sub_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₂_add_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v =
      linOp (-((N + 1 : ℕ) : ℂ)) 0 1 (fun s w ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_p]; exact discreteAppellF2₁_diff_rel_b₂_add_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_b₂_sub_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    linOp (-((N + 1 : ℕ) : ℂ) - 1) 0 1 (fun s w ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v =
      (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v := by
  rw [← rw_p]; exact discreteAppellF2₁_diff_rel_b₂_sub_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ u v

private lemma rel_c₁_sub_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (u v : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂
        t₁ t₂ k₁ k₂ u v =
      linOp (c₁ - 1) 1 0 (fun s w ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_c₁_sub_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ hc₁ u v

private lemma rel_c₁_add_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (u v : ℂ) :
    linOp c₁ 1 0 (fun s w ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        (c₁ + 1) c₂ t₁ t₂ k₁ k₂ s w) u v =
      c₁ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ u v := by
  rw [← rw_t]
  exact discreteAppellF2₁_diff_rel_c₁_add_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ hc₁ u v

private lemma rel_c₂_sub_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (u v : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1)
        t₁ t₂ k₁ k₂ u v =
      linOp (c₂ - 1) 0 1 (fun s w ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ s w) u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_c₂_sub_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ hc₂ u v

private lemma rel_c₂_add_nb {a : ℂ} {M N : ℕ} {c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (u v : ℂ) :
    linOp c₂ 0 1 (fun s w ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ (c₂ + 1) t₁ t₂ k₁ k₂ s w) u v =
      c₂ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
        t₁ t₂ k₁ k₂ u v := by
  rw [← rw_p]
  exact discreteAppellF2₁_diff_rel_c₂_add_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ hc₂ u v

/-- Combined differential recursion (1) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_a_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    a * (a - 1) * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftThetaPhi (a - 1) (fun p q ↦ discreteAppellF2₁
        (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ p q) u v)
        x y = 0 := by
  simp only [rw_tp]; exact diff_rec_rl_of rfl rel_a_add_nb rel_a_sub_nb

/-- Combined differential recursion (2) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    a * (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rl_of rfl rel_a_add_nb rel_b₁_sub_nb

/-- Combined differential recursion (3) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    a * (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rl_of rfl rel_a_add_nb rel_b₂_sub_nb

/-- Combined differential recursion (4) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * c₁ * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v)
        x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_rl_of rfl rel_a_add_nb (rel_c₁_add_nb hc₁)

/-- Combined differential recursion (5) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * c₂ * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftThetaPhi a (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v)
        x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_rl_of rfl rel_a_add_nb (rel_c₂_add_nb hc₂)

/-- Combined differential recursion (6) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    a * eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ (a + 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((M + 1 : ℕ) : ℂ)) * eulerShiftThetaPhi a (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_add_nb rel_b₁_add_nb

/-- Combined differential recursion (7) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    a * eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ (a + 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((N + 1 : ℕ) : ℂ)) * eulerShiftThetaPhi a (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_add_nb rel_b₂_add_nb

/-- Combined differential recursion (8) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftTheta (c₁ - 1) (fun u v ↦ discreteAppellF2₁ (a + 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftThetaPhi a (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_add_nb (rel_c₁_sub_nb hc₁)

/-- Combined differential recursion (9) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_add_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftPhi (c₂ - 1) (fun u v ↦ discreteAppellF2₁ (a + 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftThetaPhi a (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_add_nb (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (10) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₁ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (-((M + 1 : ℕ) : ℂ)) * (a - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) + 1)
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_lr_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_sub_nb rel_b₁_add_nb

/-- Combined differential recursion (11) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₁ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (-((N + 1 : ℕ) : ℂ)) * (a - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_lr_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_sub_nb rel_b₂_add_nb

/-- Combined differential recursion (12) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (a - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_t]
  exact diff_rec_lr_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_sub_nb (rel_c₁_sub_nb hc₁)

/-- Combined differential recursion (13) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftThetaPhi (a - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (a - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_tp, rw_p]
  exact diff_rec_lr_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_a_sub_nb (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (14) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ) - 1) * eulerShiftThetaPhi (a - 1) (fun u v ↦ discreteAppellF2₁ (a - 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_ll_of (rel_a_sub_nb x y) (rel_b₁_sub_nb x y)

/-- Combined differential recursion (15) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ) - 1) * eulerShiftThetaPhi (a - 1) (fun u v ↦ discreteAppellF2₁ (a - 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_ll_of (rel_a_sub_nb x y) (rel_b₂_sub_nb x y)

/-- Combined differential recursion (16) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftThetaPhi (a - 1) (fun u v ↦ discreteAppellF2₁ (a - 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftTheta c₁ (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_t]; exact diff_rec_ll_of (rel_a_sub_nb x y) (rel_c₁_add_nb hc₁ x y)

/-- Combined differential recursion (17) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_a_sub_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftThetaPhi (a - 1) (fun u v ↦ discreteAppellF2₁ (a - 1)
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (a - 1) * eulerShiftPhi c₂ (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_tp, rw_p]; exact diff_rec_ll_of (rel_a_sub_nb x y) (rel_c₂_add_nb hc₂ x y)

/-- Combined differential recursion (18) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1)
        (fun p q ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_rl_of rfl rel_b₁_add_nb rel_b₁_sub_nb

/-- Combined differential recursion (19) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((N + 1 : ℕ) : ℂ)) * eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₁_add_nb rel_b₂_add_nb

/-- Combined differential recursion (20) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1)
        (fun p q ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1)
          c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl_of rfl rel_b₁_add_nb rel_b₂_sub_nb

/-- Combined differential recursion (21) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * eulerShiftTheta (c₁ - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₁_add_nb (rel_c₁_sub_nb hc₁)

/-- Combined differential recursion (22) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * eulerShiftPhi (c₂ - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₁_add_nb (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (23) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * c₁ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) + 1)
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂
          t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₁_add_nb (rel_c₁_add_nb hc₁)

/-- Combined differential recursion (24) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_add_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ)) * c₂ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) + 1)
        (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1)
          t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₁_add_nb (rel_c₂_add_nb hc₂)

/-- Combined differential recursion (25) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1)
        (fun p q ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_rl_of rfl rel_b₂_add_nb rel_b₁_sub_nb

/-- Combined differential recursion (26) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun u v ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1)
        (fun p q ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1)
          c₁ c₂ t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_rl_of rfl rel_b₂_add_nb rel_b₂_sub_nb

/-- Combined differential recursion (27) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * eulerShiftTheta (c₁ - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₁ - 1) * eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₂_add_nb (rel_c₁_sub_nb hc₁)

/-- Combined differential recursion (28) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * eulerShiftPhi (c₂ - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₂_add_nb (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (29) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * c₁ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂
          t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₂_add_nb (rel_c₁_add_nb hc₁)

/-- Combined differential recursion (30) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_add_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ)) * c₂ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi c₂ (fun u v ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1)
          t₁ t₂ k₁ k₂ p q) u v) x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl_swap_of rfl
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    rel_b₂_add_nb (rel_c₂_add_nb hc₂)

/-- Combined differential recursion (31) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ) - 1) * eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun u v ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ u v) x y -
      (-((M + 1 : ℕ) : ℂ) - 1) * eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun u v ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂
          t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_b₁_sub_nb x y) (rel_b₂_sub_nb x y)

/-- Combined differential recursion (32) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t]
  have hm : -((M + 1 : ℕ) : ℂ) - 1 = -((M + 2 : ℕ) : ℂ) := by push_cast; ring
  exact diff_rec_lr_swap_of rfl
    (by rw [hm]; exact f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 2) (N + 1) _ _ _ _ _ _ x y)
    rel_b₁_sub_nb (rel_c₁_sub_nb hc₁)

/-- Combined differential recursion (33) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  have hm : -((M + 1 : ℕ) : ℂ) - 1 = -((M + 2 : ℕ) : ℂ) := by push_cast; ring
  exact diff_rec_lr_swap_of rfl
    (by rw [hm]; exact f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 2) (N + 1) _ _ _ _ _ _ x y)
    rel_b₁_sub_nb (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (34) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((M + 1 : ℕ) : ℂ) - 1) * eulerShiftTheta c₁ (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t]; exact diff_rec_ll_of (rel_b₁_sub_nb x y) (rel_c₁_add_nb hc₁ x y)

/-- Combined differential recursion (35) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₁_sub_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((M + 1 : ℕ) : ℂ) - 1) * eulerShiftPhi c₂ (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_b₁_sub_nb x y) (rel_c₂_add_nb hc₂ x y)

/-- Combined differential recursion (36) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₁ - 1) * (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  have hn : -((N + 1 : ℕ) : ℂ) - 1 = -((N + 2 : ℕ) : ℂ) := by push_cast; ring
  exact diff_rec_lr_swap_of rfl
    (by rw [hn]; exact f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 2) _ _ _ _ _ _ x y)
    rel_b₂_sub_nb (rel_c₁_sub_nb hc₁)

/-- Combined differential recursion (37) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂
          t₁ t₂ k₁ k₂ p q) u v) x y -
      (c₂ - 1) * (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_p]
  have hn : -((N + 1 : ℕ) : ℂ) - 1 = -((N + 2 : ℕ) : ℂ) := by push_cast; ring
  exact diff_rec_lr_swap_of rfl
    (by rw [hn]; exact f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 2) _ _ _ _ _ _ x y)
    rel_b₂_sub_nb (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (38) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((N + 1 : ℕ) : ℂ) - 1) * eulerShiftTheta c₁ (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_b₂_sub_nb x y) (rel_c₁_add_nb hc₁ x y)

/-- Combined differential recursion (39) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_b₂_sub_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ t₁ t₂ k₁ k₂ u v) x y -
      (-((N + 1 : ℕ) : ℂ) - 1) * eulerShiftPhi c₂ (fun u v ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_p]; exact diff_rec_ll_of (rel_b₂_sub_nb x y) (rel_c₂_add_nb hc₂ x y)

/-- Combined differential recursion (40) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * (c₁ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftTheta c₁ (fun p q ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v)
        x y = 0 := by
  simp only [rw_t]
  exact diff_rec_rl_of (mul_comm _ _) (rel_c₁_sub_nb hc₁) (rel_c₁_add_nb (hc_sub_to_add hc₁))

/-- Combined differential recursion (41) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    (c₁ - 1) * eulerShiftPhi (c₂ - 1) (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t₁ t₂ k₁ k₂ u v) x y -
      (c₂ - 1) * eulerShiftTheta (c₁ - 1) (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rr_of (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    (rel_c₁_sub_nb hc₁) (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (42) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_sub_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    c₂ * (c₁ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      eulerShiftTheta (c₁ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v)
        x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_rl_of (mul_comm _ _) (rel_c₁_sub_nb hc₁) (rel_c₂_add_nb hc₂)

/-- Combined differential recursion (43) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_add_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    eulerShiftTheta c₁ (fun u v ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ p q) u v) x y -
      c₁ * (c₂ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [rw_t, rw_p]
  exact diff_rec_lr_swap_of (mul_comm _ _)
    (f21_linOp_comm_nb _ _ _ _ _ _ _ (M + 1) (N + 1) _ _ _ _ _ _ x y)
    (rel_c₁_add_nb hc₁) (rel_c₂_sub_nb hc₂)

/-- Combined differential recursion (44) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₁_add_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * eulerShiftTheta c₁ (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t₁ t₂ k₁ k₂ u v) x y -
      c₁ * eulerShiftPhi c₂ (fun u v ↦ discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ))
        (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ u v) x y = 0 := by
  simp only [rw_t, rw_p]; exact diff_rec_ll_of (rel_c₁_add_nb hc₁ x y) (rel_c₂_add_nb hc₂ x y)

/-- Combined differential recursion (45) on `b₁ = -((M + 1 : ℕ) : ℂ)`,
`b₂ = -((N + 1 : ℕ) : ℂ)` for `ℱ₂⁽¹⁾`. -/
theorem discreteAppellF2₁_diff_rec_c₂_sub_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * (c₂ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y -
      eulerShiftPhi (c₂ - 1) (fun u v ↦ eulerShiftPhi c₂ (fun p q ↦ discreteAppellF2₁ a
        (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t₁ t₂ k₁ k₂ p q) u v)
        x y = 0 := by
  simp only [rw_p]
  exact diff_rec_rl_of (mul_comm _ _) (rel_c₂_sub_nb hc₂) (rel_c₂_add_nb (hc_sub_to_add hc₂))

end Papers.arxiv_2401_06501

end
