module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.LinearMonotonicity
public import Papers.arxiv_2401_08137.MeanValueLinearization

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Set.Finite.Basic

/-!
# Global Sign-Variation Stability (Theorem 3.1 & Corollary 3.2)

This module proves Theorem 3.1 and Corollary 3.2 from Section 3 of Gao–Zhou (`arXiv:2401.08137`,
`main.tex` L403–426, L458–472):

1. **Linear global monotonicity (`thm3_1_with`, `thm3_1_linear_system`)**:
   For any continuous matrix family `A : ℝ → Matrix (Fin n) (Fin n) ℝ` that is strongly
   `2`-positive on an open dense subset `G ⊆ ℝ` (or everywhere on `ℝ`), every nontrivial
   global solution `x` (without requiring boundedness) satisfies all five properties `(i)–(v)`,
   eventually stabilizing in `lambdaSet` to odd constants `1 ≤ C₁ ≤ C₂ ≤ tildeN n` for
   `feedbackSign` (`Δ = -1`) and even constants `C₁ ≤ C₂ ≤ n` for `simpleSign 1` (`Δ = 1`).
2. **Nonlinear difference monotonicity (`cor3_2_with`, `cor3_2_nonlinear_system`)**:
   Via `MeanValueLinearization.avgJacobian`, the difference `z(t) = x(t) - y(t)` of any two
   distinct solutions staying in `Ω` (without requiring boundedness) satisfies `(i)–(v)` for both
   negative (`Δ = -1`) and positive (`Δ = 1`) cyclic feedback.
3. **Joint non-vacuity witness (`exists_joint_witness_thm3_1_cor3_2`)**:
   Exhibits a concrete `Fin 4` cyclic negative feedback linear flow starting at
   `![1, 0, 0, 0] ∉ lambdaSet` together with the zero trajectory, jointly verifying both
   Theorem 3.1 and Corollary 3.2 with an explicit drop at `t = 0`.

## Main declarations

- `Papers.arxiv_2401_08137.even_sigmaWith_of_simpleSign_one`: evenness of `sigmaWith` for
  positive cyclic feedback `simpleSign 1`.
- `Papers.arxiv_2401_08137.thm3_1_with`,
  `Papers.arxiv_2401_08137.thm3_1_linear_system`: Theorem 3.1 `(i)–(v)`.
- `Papers.arxiv_2401_08137.cor3_2_with`,
  `Papers.arxiv_2401_08137.cor3_2_nonlinear_system`: Corollary 3.2 `(i)–(v)`.
- `Papers.arxiv_2401_08137.exists_joint_witness_thm3_1_cor3_2`: concrete `Fin 4` joint witness.

## Source correspondence

Corresponds to `main.tex` (Section 3, L403–426, L458–472):
Theorem 3.1 (`thm3_1_with`, `thm3_1_linear_system`) and
Corollary 3.2 (`cor3_2_with`, `cor3_2_nonlinear_system`). See `README.md#formalization-notes`
for the sharp `1 ≤ C₁ ≤ C₂ ≤ tildeN n` bound in Corollary 3.2(v) and omission of unnecessary
boundedness hypotheses.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology
open scoped Matrix Matrix.Norms.Operator

section Theorem31AndCor32

variable {n : ℕ} [NeZero n]

private lemma even_card_filter_lt_zero_of_prod_pos {α : Type*} [Fintype α]
    {f : α → ℝ} (hf_ne : ∀ a, f a ≠ 0) (hf_prod : 0 < ∏ a : α, f a) :
    Even (Finset.univ.filter fun a : α ↦ f a < 0).card := by
  classical
  let k : ℕ := (Finset.univ.filter fun a : α ↦ f a < 0).card
  let sgn : α → ℝ := fun a ↦ if f a < 0 then -1 else 1
  have hfac : ∀ a : α, f a = sgn a * |f a| := fun a ↦ by
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hprod_eq : (∏ a : α, f a) = (∏ a : α, sgn a) * ∏ a : α, |f a| := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ hfac a
  have hsgn_prod : (∏ a : α, sgn a) = (-1 : ℝ) ^ k := by
    let F := Finset.univ.filter (fun a : α ↦ f a < 0)
    have h1 : ∏ a : α, sgn a = (∏ a ∈ F, sgn a) * (∏ a ∈ Finset.univ \ F, sgn a) := by
      rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ F)]
    have hF : ∏ a ∈ F, sgn a = (-1 : ℝ) ^ k := by
      calc ∏ a ∈ F, sgn a = ∏ _a ∈ F, (-1 : ℝ) :=
            Finset.prod_congr rfl fun a ha ↦ by simp [sgn, (Finset.mem_filter.mp ha).2]
        _ = (-1 : ℝ) ^ F.card := Finset.prod_const (-1)
        _ = (-1 : ℝ) ^ k := rfl
    have hFc : ∏ a ∈ Finset.univ \ F, sgn a = 1 :=
      Finset.prod_eq_one fun a ha ↦ by
        have hnot : ¬ f a < 0 := fun hlt ↦
          (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
        simp [sgn, hnot]
    rw [h1, hF, hFc, mul_one]
  have habs_pos : 0 < ∏ a : α, |f a| :=
    Finset.prod_pos fun a _ ↦ abs_pos.mpr (hf_ne a)
  rw [hprod_eq, hsgn_prod] at hf_prod
  have hpos1 : (0 : ℝ) < (-1 : ℝ) ^ k :=
    (mul_pos_iff.mp hf_prod).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 habs_pos.not_gt)
  by_contra heven
  rw [Nat.not_even_iff_odd] at heven
  rw [heven.neg_one_pow] at hpos1
  linarith

/-- For every `x ∈ lambdaSetWith (simpleSign 1)`, the positive-feedback sign variation
`sigmaWith (simpleSign 1) x` is even. -/
theorem even_sigmaWith_of_simpleSign_one {x : Fin n → ℝ}
    (hx : x ∈ lambdaSetWith (simpleSign 1)) :
    Even (sigmaWith (simpleSign 1) x) := by
  have h1 : sigmaWith (simpleSign 1) (perturbToO x 1) = sigmaWith (simpleSign 1) x :=
    sigmaWith_perturbToO_eq hx one_ne_zero
  rw [← h1]
  have hy_O : perturbToO x 1 ∈ nonZeroSet := mem_nonZeroSet_perturbToO x one_ne_zero
  have hy_nz : ∀ i : Fin n, perturbToO x 1 i ≠ 0 := mem_nonZeroSet_iff.mp hy_O
  have hδ : ∀ i : Fin n, simpleSign 1 i = 1 := fun i ↦ by
    rw [simpleSign_def]; split_ifs <;> rfl
  have hδne : ∀ i : Fin n, simpleSign 1 i ≠ 0 := fun i ↦ by rw [hδ i]; exact one_ne_zero
  let f : Fin n → ℝ := fun i ↦ simpleSign 1 i * perturbToO x 1 i * perturbToO x 1 (ODE.cyclicPrev i)
  have hf_ne : ∀ i : Fin n, f i ≠ 0 := fun i ↦
    mul_ne_zero (mul_ne_zero (hδne i) (hy_nz i)) (hy_nz (ODE.cyclicPrev i))
  have hprod_pos : 0 < ∏ i : Fin n, f i := by
    have hprod_eq : (∏ i : Fin n, f i) = (∏ i : Fin n, perturbToO x 1 i) ^ 2 := by
      have h1' : (∏ i : Fin n, f i) =
          (∏ i : Fin n, simpleSign 1 i) * (∏ i : Fin n, perturbToO x 1 i) *
            (∏ i : Fin n, perturbToO x 1 (ODE.cyclicPrev i)) := by
        simp only [f, Finset.prod_mul_distrib]
      have hδp : (∏ i : Fin n, simpleSign 1 i) = 1 := Finset.prod_eq_one fun i _ ↦ hδ i
      have hprev : (∏ i : Fin n, perturbToO x 1 (ODE.cyclicPrev i)) =
          ∏ i : Fin n, perturbToO x 1 i :=
        Equiv.prod_comp (ODE.cyclicNextEquiv n).symm (perturbToO x 1)
      rw [h1', hδp, hprev, one_mul, pow_two]
    rw [hprod_eq]
    exact sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hy_nz i)
  rw [sigmaWith_eq_card_le_zero_of_mem_nonZeroSet (simpleSign 1) hy_O hδne]
  have heq : (Finset.univ.filter fun i : Fin n ↦ f i ≤ 0) =
      Finset.univ.filter fun i : Fin n ↦ f i < 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ lt_of_le_of_ne h (hf_ne i), le_of_lt⟩
  rw [heq]
  exact even_card_filter_lt_zero_of_prod_pos hf_ne hprod_pos

/-- Global sign-variation properties `(i)–(v)` for any continuous matrix family `A` strongly
`2`-positive for `δ : Fin n → {1, -1}` on an open dense subset `G ⊆ ℝ` and any nontrivial global
solution `x` of `x'(t) = A(t) x(t)` (with no boundedness assumption required). -/
theorem thm3_1_with {δ : Fin n → ℝ} (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {G : Set ℝ}
    (hA_cont : Continuous A) (hG_open : IsOpen G) (hG_dense : Dense G)
    (hA_strong : ∀ t ∈ G, IsStronglyTwoPositiveWith δ (A t))
    {x : ℝ → Fin n → ℝ} (hx_deriv : ∀ t : ℝ, HasDerivAt x ((A t).mulVec (x t)) t)
    (hx_nz : ∃ s : ℝ, x s ≠ 0) :
    {t : ℝ | x t ∉ lambdaSetWith δ}.Finite ∧
    (∀ t : ℝ, x t ∈ lambdaSetWith δ → ∃ r > 0, ∀ s ∈ Ioo (t - r) (t + r),
      x s ∈ lambdaSetWith δ ∧ sigmaWith δ (x s) = sigmaWith δ (x t)) ∧
    (∀ t₀ : ℝ, x t₀ ∉ lambdaSetWith δ → ∃ ε > 0,
      (∀ t₁ ∈ Ioo (t₀ - ε) t₀, ∀ t₂ ∈ Ioo t₀ (t₀ + ε),
        x t₁ ∈ lambdaSetWith δ ∧ x t₂ ∈ lambdaSetWith δ ∧
        sigmaWith δ (x t₂) = sigmaMinWith δ (x t₀) ∧
        sigmaWith δ (x t₁) = sigmaMaxWith δ (x t₀) ∧
        sigmaWith δ (x t₂) < sigmaWith δ (x t₁)) ∧
      Filter.Tendsto (fun t ↦ sigmaWith δ (x t)) (𝓝[>] t₀) (𝓝 (sigmaMinWith δ (x t₀))) ∧
      Filter.Tendsto (fun t ↦ sigmaWith δ (x t)) (𝓝[<] t₀) (𝓝 (sigmaMaxWith δ (x t₀)))) ∧
    (∀ t : ℝ, x t ∈ lambdaSetWith δ → ∀ i : Fin n, (x t i, x t (ODE.cyclicNext i)) ≠ (0, 0)) ∧
    ∃ t₀ > 0, ∃ C₁ C₂ : ℕ, C₁ ≤ C₂ ∧ C₂ ≤ n ∧
      (∀ t ≥ t₀, x t ∈ lambdaSetWith δ ∧ sigmaWith δ (x t) = C₁) ∧
      (∀ t ≤ -t₀, x t ∈ lambdaSetWith δ ∧ sigmaWith δ (x t) = C₂) := by
  obtain ⟨s₀, hxs₀⟩ := hx_nz
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hIoo : ∀ (R : ℝ), |s₀| < R →
      {t ∈ Ioo (-R) R | x t ∉ lambdaSetWith δ}.Finite ∧
      (∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo (-R) R → t₂ ∈ Ioo (-R) R → t₁ ≤ t₂ →
        sigmaMinWith δ (x t₂) ≤ sigmaMinWith δ (x t₁) ∧
        sigmaMaxWith δ (x t₂) ≤ sigmaMaxWith δ (x t₁)) ∧
      ∀ t₀ ∈ Ioo (-R) R, ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo (-R) R ∧
        (∀ t ∈ Ioo t₀ (t₀ + r),
          x t ∈ lambdaSetWith δ ∧ sigmaWith δ (x t) = sigmaMinWith δ (x t₀)) ∧
        (∀ t ∈ Ioo (t₀ - r) t₀,
          x t ∈ lambdaSetWith δ ∧ sigmaWith δ (x t) = sigmaMaxWith δ (x t₀)) ∧
        (x t₀ ∉ lambdaSetWith δ → sigmaMinWith δ (x t₀) < sigmaMaxWith δ (x t₀)) := fun R hR ↦
    prop3_3_forward_Ioo hδ hA_cont.continuousOn hG_open (fun t _ ↦ hG_dense t)
      hA_strong hx_cont.continuousOn (fun t _ ↦ hx_deriv t) ⟨s₀, abs_lt.mp hR, hxs₀⟩
  have hanti_all : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ →
      sigmaMinWith δ (x t₂) ≤ sigmaMinWith δ (x t₁) ∧
      sigmaMaxWith δ (x t₂) ≤ sigmaMaxWith δ (x t₁) := fun t₁ t₂ hle ↦ by
    let R := max (max |t₁| |t₂|) |s₀| + 1
    have hR : |s₀| < R := by dsimp [R]; linarith [le_max_right (max |t₁| |t₂|) |s₀|]
    have ht₁ : t₁ ∈ Ioo (-R) R :=
      abs_lt.mp (by dsimp [R]; linarith [le_max_left |t₁| |t₂|, le_max_left (max |t₁| |t₂|) |s₀|])
    have ht₂ : t₂ ∈ Ioo (-R) R :=
      abs_lt.mp (by dsimp [R]; linarith [le_max_right |t₁| |t₂|, le_max_left (max |t₁| |t₂|) |s₀|])
    exact (hIoo R hR).2.1 ht₁ ht₂ hle
  have hbad_fin : {t : ℝ | x t ∉ lambdaSetWith δ}.Finite := by
    let B : Set ℝ := {t : ℝ | x t ∉ lambdaSetWith δ}
    have hstrict : ∀ ⦃u₁ u₂ : ℝ⦄, u₁ ∈ B → u₂ ∈ B → u₁ < u₂ →
        sigmaMaxWith δ (x u₂) < sigmaMaxWith δ (x u₁) := fun u₁ u₂ hu₁ hu₂ hlt ↦ by
      let R := max (max |u₁| |u₂|) |s₀| + 1
      have hR : |s₀| < R := by dsimp [R]; linarith [le_max_right (max |u₁| |u₂|) |s₀|]
      have hu₁_R : u₁ ∈ Ioo (-R) R := abs_lt.mp <| by
        dsimp [R]; linarith [le_max_left |u₁| |u₂|, le_max_left (max |u₁| |u₂|) |s₀|]
      obtain ⟨r₁, hr₁, _, hright₁, _, hlt₁⟩ := (hIoo R hR).2.2 u₁ hu₁_R
      let u_mid := min ((u₁ + u₂) / 2) (u₁ + r₁ / 2)
      have hu_mid_r₁ : u_mid ∈ Ioo u₁ (u₁ + r₁) :=
        ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      have hu_mid_lt : u_mid < u₂ := (min_le_left _ _).trans_lt (by linarith)
      have hu_mid_lam : x u_mid ∈ lambdaSetWith δ := (hright₁ u_mid hu_mid_r₁).1
      have h1 : sigmaMaxWith δ (x u₂) ≤ sigmaMaxWith δ (x u_mid) :=
        (hanti_all hu_mid_lt.le).2
      have h2 : sigmaMaxWith δ (x u_mid) = sigmaMinWith δ (x u_mid) := by
        rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hu_mid_lam,
          sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hu_mid_lam]
      have h3 : sigmaMinWith δ (x u_mid) ≤ sigmaMinWith δ (x u₁) :=
        (hanti_all (lt_min (by linarith) (by linarith)).le).1
      have h4 : sigmaMinWith δ (x u₁) < sigmaMaxWith δ (x u₁) := hlt₁ hu₁
      omega
    have hinj : InjOn (fun t ↦ sigmaMaxWith δ (x t)) B := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rcases lt_trichotomy u₁ u₂ with h | rfl | h
      · exact absurd heq (hstrict hu₁ hu₂ h).ne'
      · rfl
      · exact absurd heq.symm (hstrict hu₂ hu₁ h).ne'
    have himg : ((fun t ↦ sigmaMaxWith δ (x t)) '' B).Finite :=
      (Set.finite_le_nat n).subset (by rintro _ ⟨t, _, rfl⟩; exact sigmaMaxWith_le_n δ (x t))
    exact himg.of_finite_image hinj
  have hloc : ∀ t : ℝ, x t ∈ lambdaSetWith δ → ∃ r > 0, ∀ s ∈ Ioo (t - r) (t + r),
      x s ∈ lambdaSetWith δ ∧ sigmaWith δ (x s) = sigmaWith δ (x t) := fun t ht ↦ by
    obtain ⟨U, hU_open, htU, hU_sub, hU_const⟩ :=
      locally_constant_sigmaWith_on_lambdaSetWith ht
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (hx_cont.continuousAt (hU_open.mem_nhds htU))
    refine ⟨r, hr, fun s hs ↦ ?_⟩
    have hs_ball : s ∈ Metric.ball t r := Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsb : x s ∈ U := hball hs_ball
    exact ⟨hU_sub hsb, hU_const (x s) hsb⟩
  have hdrop : ∀ t₀ : ℝ, x t₀ ∉ lambdaSetWith δ → ∃ ε > 0,
      (∀ t₁ ∈ Ioo (t₀ - ε) t₀, ∀ t₂ ∈ Ioo t₀ (t₀ + ε),
        x t₁ ∈ lambdaSetWith δ ∧ x t₂ ∈ lambdaSetWith δ ∧
        sigmaWith δ (x t₂) = sigmaMinWith δ (x t₀) ∧
        sigmaWith δ (x t₁) = sigmaMaxWith δ (x t₀) ∧
        sigmaWith δ (x t₂) < sigmaWith δ (x t₁)) ∧
      Filter.Tendsto (fun t ↦ sigmaWith δ (x t)) (𝓝[>] t₀) (𝓝 (sigmaMinWith δ (x t₀))) ∧
      Filter.Tendsto (fun t ↦ sigmaWith δ (x t)) (𝓝[<] t₀) (𝓝 (sigmaMaxWith δ (x t₀))) := by
    intro t₀ ht₀
    let R := max |t₀| |s₀| + 1
    have hR : |s₀| < R := by dsimp [R]; linarith [le_max_right |t₀| |s₀|]
    have ht₀_R : t₀ ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith [le_max_left |t₀| |s₀|])
    obtain ⟨ε, hε, _, hright, hleft, hlt⟩ := (hIoo R hR).2.2 t₀ ht₀_R
    have hlt' := hlt ht₀
    refine ⟨ε, hε, fun t₁ ht₁ t₂ ht₂ ↦ ?_, ?_, ?_⟩
    · obtain ⟨hlam₁, hsig₁⟩ := hleft t₁ ht₁
      obtain ⟨hlam₂, hsig₂⟩ := hright t₂ ht₂
      exact ⟨hlam₁, hlam₂, hsig₂, hsig₁, by omega⟩
    · refine tendsto_const_nhds.congr' ?_
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Ioo_mem_nhds (by linarith : t₀ - ε < t₀) (by linarith : t₀ < t₀ + ε)]
        with t ht ht_gt
      exact (hright t ⟨ht_gt, ht.2⟩).2.symm
    · refine tendsto_const_nhds.congr' ?_
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Ioo_mem_nhds (by linarith : t₀ - ε < t₀) (by linarith : t₀ < t₀ + ε)]
        with t ht ht_lt
      exact (hleft t ⟨ht.1, ht_lt⟩).2.symm
  have hadj : ∀ t : ℝ, x t ∈ lambdaSetWith δ →
      ∀ i : Fin n, (x t i, x t (ODE.cyclicNext i)) ≠ (0, 0) := fun t ht i ↦
    adjacent_pair_ne_zero_of_mem_lambdaSetWith ht i
  have hasymp : ∃ t₀ > 0, ∃ C₁ C₂ : ℕ, C₁ ≤ C₂ ∧ C₂ ≤ n ∧
      (∀ t ≥ t₀, x t ∈ lambdaSetWith δ ∧ sigmaWith δ (x t) = C₁) ∧
      (∀ t ≤ -t₀, x t ∈ lambdaSetWith δ ∧ sigmaWith δ (x t) = C₂) := by
    have h_abs_bdd : BddAbove ((fun t : ℝ ↦ |t|) '' {t : ℝ | x t ∉ lambdaSetWith δ}) :=
      (hbad_fin.image _).bddAbove
    let M : ℝ := max 0 (sSup ((fun t : ℝ ↦ |t|) '' {t : ℝ | x t ∉ lambdaSetWith δ}))
    have hM_bound : ∀ t : ℝ, x t ∉ lambdaSetWith δ → |t| ≤ M := fun t ht ↦
      (le_csSup h_abs_bdd ⟨t, ht, rfl⟩).trans (le_max_right _ _)
    let t₀ := M + 1
    have ht₀_eq : t₀ = M + 1 := rfl
    have ht₀_pos : 0 < t₀ := by
      rw [ht₀_eq]
      linarith [le_max_left 0 (sSup ((fun t : ℝ ↦ |t|) '' {t : ℝ | x t ∉ lambdaSetWith δ}))]
    have hpos_lam : ∀ t ≥ t₀, x t ∈ lambdaSetWith δ := fun t ht ↦ by
      by_contra hnot
      have hab := hM_bound t hnot
      linarith [ht₀_eq, le_abs_self t]
    have hneg_lam : ∀ t ≤ -t₀, x t ∈ lambdaSetWith δ := fun t ht ↦ by
      by_contra hnot
      have hab := hM_bound t hnot
      linarith [ht₀_eq, neg_le_abs t]
    have hpos_const : ∀ t ≥ t₀, sigmaWith δ (x t) = sigmaWith δ (x t₀) := fun t ht ↦ by
      have hlam_Ioo : ∀ s ∈ Ioo M (t + 1), x s ∈ lambdaSetWith δ := fun s hs ↦ by
        by_contra hnot
        have hab := hM_bound s hnot
        linarith [hs.1, le_abs_self s]
      exact locally_constant_sigmaWith_Ioo (a := M) (b := t + 1) hx_cont.continuousOn
        Subset.rfl hlam_Ioo ⟨by linarith [ht₀_eq], by linarith⟩
        ⟨by linarith [ht₀_eq], by linarith⟩
    have hneg_const : ∀ t ≤ -t₀, sigmaWith δ (x t) = sigmaWith δ (x (-t₀)) := fun t ht ↦ by
      have hlam_Ioo : ∀ s ∈ Ioo (t - 1) (-M), x s ∈ lambdaSetWith δ := fun s hs ↦ by
        by_contra hnot
        have hab := hM_bound s hnot
        linarith [hs.2, neg_le_abs s]
      exact locally_constant_sigmaWith_Ioo (a := t - 1) (b := -M) hx_cont.continuousOn
        Subset.rfl hlam_Ioo ⟨by linarith [ht₀_eq], by linarith [ht₀_eq]⟩
        ⟨by linarith, by linarith [ht₀_eq]⟩
    let C₁ := sigmaWith δ (x t₀)
    let C₂ := sigmaWith δ (x (-t₀))
    have hC₁₂ : C₁ ≤ C₂ := by
      dsimp only [C₁, C₂]
      rw [← sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith (hpos_lam t₀ le_rfl),
        ← sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith (hneg_lam (-t₀) le_rfl)]
      exact (hanti_all (by linarith : -t₀ ≤ t₀)).1
    exact ⟨t₀, ht₀_pos, C₁, C₂, hC₁₂, sigmaWith_le_n δ (x (-t₀)),
      fun t ht ↦ ⟨hpos_lam t ht, hpos_const t ht⟩,
      fun t ht ↦ ⟨hneg_lam t ht, hneg_const t ht⟩⟩
  exact ⟨hbad_fin, hloc, hdrop, hadj, hasymp⟩

/-- For any continuous strongly `2`-positive matrix family `A : ℝ → Matrix (Fin n) (Fin n) ℝ` and
any nontrivial solution `x` of `x'(t) = A(t) x(t)` on `ℝ` (boundedness is not required), `x`
stays in `lambdaSet` outside finitely many points, `sigma (x t)` is locally constant on `lambdaSet`,
drops strictly across each point outside `lambdaSet`, avoids adjacent zeros on `lambdaSet`, and
stabilizes asymptotically to odd constants `1 ≤ C₁ ≤ C₂ ≤ tildeN n`. -/
theorem thm3_1_linear_system {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : Continuous A) (hA_strong : ∀ t : ℝ, IsStronglyTwoPositiveMatrix (A t))
    {x : ℝ → Fin n → ℝ} (hx_deriv : ∀ t : ℝ, HasDerivAt x ((A t).mulVec (x t)) t)
    (hx_nz : ∃ s : ℝ, x s ≠ 0) :
    {t : ℝ | x t ∉ lambdaSet}.Finite ∧
    (∀ t : ℝ, x t ∈ lambdaSet → ∃ r > 0, ∀ s ∈ Ioo (t - r) (t + r),
      x s ∈ lambdaSet ∧ sigma (x s) = sigma (x t)) ∧
    (∀ t₀ : ℝ, x t₀ ∉ lambdaSet → ∃ ε > 0,
      (∀ t₁ ∈ Ioo (t₀ - ε) t₀, ∀ t₂ ∈ Ioo t₀ (t₀ + ε),
        x t₁ ∈ lambdaSet ∧ x t₂ ∈ lambdaSet ∧
        sigma (x t₂) = sigmaMin (x t₀) ∧ sigma (x t₁) = sigmaMax (x t₀) ∧
        sigma (x t₂) < sigma (x t₁)) ∧
      Filter.Tendsto (fun t ↦ sigma (x t)) (𝓝[>] t₀) (𝓝 (sigmaMin (x t₀))) ∧
      Filter.Tendsto (fun t ↦ sigma (x t)) (𝓝[<] t₀) (𝓝 (sigmaMax (x t₀)))) ∧
    (∀ t : ℝ, x t ∈ lambdaSet → ∀ i : Fin n, (x t i, x t (ODE.cyclicNext i)) ≠ (0, 0)) ∧
    ∃ t₀ > 0, ∃ C₁ C₂ : ℕ, 1 ≤ C₁ ∧ C₁ ≤ C₂ ∧ C₂ ≤ tildeN n ∧ Odd C₁ ∧ Odd C₂ ∧
      (∀ t ≥ t₀, x t ∈ lambdaSet ∧ sigma (x t) = C₁) ∧
      (∀ t ≤ -t₀, x t ∈ lambdaSet ∧ sigma (x t) = C₂) := by
  have hA' : ∀ t ∈ (Set.univ : Set ℝ), IsStronglyTwoPositiveWith feedbackSign (A t) :=
    fun t _ ↦ (isStronglyTwoPositiveWith_feedbackSign (A t)).mpr (hA_strong t)
  have hfb : ∀ i : Fin n, feedbackSign i = 1 ∨ feedbackSign i = -1 := fun i ↦ by
    by_cases hi : i.val = 0 <;> simp [feedbackSign_def, hi]
  obtain ⟨hfin, hloc, hdrop, hadj, t₀, ht₀, C₁, C₂, hC₁₂, _, hpos, hneg⟩ :=
    thm3_1_with hfb hA_cont isOpen_univ dense_univ hA' hx_deriv hx_nz
  have ht₀_lam : x t₀ ∈ lambdaSet := by
    simpa [lambdaSetWith_feedbackSign] using (hpos t₀ le_rfl).1
  have hnt₀_lam : x (-t₀) ∈ lambdaSet := by
    simpa [lambdaSetWith_feedbackSign] using (hneg (-t₀) le_rfl).1
  have hC₁_eq : C₁ = sigma (x t₀) := by
    simpa [sigmaWith_feedbackSign] using (hpos t₀ le_rfl).2.symm
  have hC₂_eq : C₂ = sigma (x (-t₀)) := by
    simpa [sigmaWith_feedbackSign] using (hneg (-t₀) le_rfl).2.symm
  refine ⟨by simpa [lambdaSetWith_feedbackSign] using hfin, ?_, ?_, ?_, ?_⟩
  · simpa [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hloc
  · simpa [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign, sigmaMinWith_feedbackSign,
      sigmaMaxWith_feedbackSign] using hdrop
  · simpa [lambdaSetWith_feedbackSign] using hadj
  · refine ⟨t₀, ht₀, C₁, C₂, hC₁_eq ▸ one_le_sigma_of_mem_lambdaSet ht₀_lam, hC₁₂,
      hC₂_eq ▸ sigma_le_tildeN_of_mem_lambdaSet hnt₀_lam,
      hC₁_eq ▸ odd_sigma_of_mem_lambdaSet ht₀_lam,
      hC₂_eq ▸ odd_sigma_of_mem_lambdaSet hnt₀_lam, ?_, ?_⟩
    · simpa [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hpos
    · simpa [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hneg

/-- For any reduced cyclic feedback field `IsSimpleCyclicFeedbackField Ω T Δ f` (`Δ ∈ {1, -1}`) and
any two distinct solutions `x, y : ℝ → Fin n → ℝ` staying in `Ω` (without requiring boundedness),
the difference `z t = x t - y t` satisfies all five global sign-variation properties `(i)–(v)`
with respect to `simpleSign Δ`, with odd `C₁, C₂ ∈ [1, tildeN n]` when `Δ = -1` and even
`C₁, C₂ ∈ [0, n]` when `Δ = 1`. -/
theorem cor3_2_with {Ω : Set (Fin n → ℝ)} {T Δ : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    {x y : ℝ → Fin n → ℝ} (hx_mem : ∀ t : ℝ, x t ∈ Ω) (hy_mem : ∀ t : ℝ, y t ∈ Ω)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (f t (x t)) t)
    (hy_deriv : ∀ t : ℝ, HasDerivAt y (f t (y t)) t)
    (hxy_ne : x ≠ y) :
    let δ := simpleSign Δ
    let z := fun t : ℝ ↦ x t - y t
    {t : ℝ | z t ∉ lambdaSetWith δ}.Finite ∧
    (∀ t : ℝ, z t ∈ lambdaSetWith δ → ∃ r > 0, ∀ s ∈ Ioo (t - r) (t + r),
      z s ∈ lambdaSetWith δ ∧ sigmaWith δ (z s) = sigmaWith δ (z t)) ∧
    (∀ t₀ : ℝ, z t₀ ∉ lambdaSetWith δ → ∃ ε > 0,
      (∀ t₁ ∈ Ioo (t₀ - ε) t₀, ∀ t₂ ∈ Ioo t₀ (t₀ + ε),
        z t₁ ∈ lambdaSetWith δ ∧ z t₂ ∈ lambdaSetWith δ ∧
        sigmaWith δ (z t₂) = sigmaMinWith δ (z t₀) ∧
        sigmaWith δ (z t₁) = sigmaMaxWith δ (z t₀) ∧
        sigmaWith δ (z t₂) < sigmaWith δ (z t₁)) ∧
      Filter.Tendsto (fun t ↦ sigmaWith δ (z t)) (𝓝[>] t₀) (𝓝 (sigmaMinWith δ (z t₀))) ∧
      Filter.Tendsto (fun t ↦ sigmaWith δ (z t)) (𝓝[<] t₀) (𝓝 (sigmaMaxWith δ (z t₀)))) ∧
    (∀ t : ℝ, z t ∈ lambdaSetWith δ → ∀ i : Fin n, (z t i, z t (ODE.cyclicNext i)) ≠ (0, 0)) ∧
    ∃ t₀ > 0, ∃ C₁ C₂ : ℕ, C₁ ≤ C₂ ∧ C₂ ≤ n ∧
      (Δ = -1 → 1 ≤ C₁ ∧ C₂ ≤ tildeN n ∧ Odd C₁ ∧ Odd C₂) ∧
      (Δ = 1 → Even C₁ ∧ Even C₂) ∧
      (∀ t ≥ t₀, z t ∈ lambdaSetWith δ ∧ sigmaWith δ (z t) = C₁) ∧
      (∀ t ≤ -t₀, z t ∈ lambdaSetWith δ ∧ sigmaWith δ (z t) = C₂) := by
  intro δ z
  obtain ⟨_, hf_cyc⟩ := isSimpleCyclicFeedbackField_iff.mp hf
  rcases isCyclicFeedbackField_iff.mp hf_cyc with ⟨_, hΩ_open, hΩ_conv, _, hδ, hf_c1, _, _, _, _⟩
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := avgJacobian f x y
  have hA_cont : Continuous A :=
    continuous_avgJacobian hΩ_open hΩ_conv hf_c1 hx_cont hy_cont hx_mem hy_mem
  have hA_strong : ∀ t ∈ (Set.univ : Set ℝ), IsStronglyTwoPositiveWith δ (A t) :=
    fun t _ ↦ by
      refine (isStronglyTwoPositiveWith_def δ (A t)).mpr (Or.inl ?_)
      refine isStrictPrevTwoPositiveWith_iff.mpr ⟨isTwoPositiveWith_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact fun i j hij hp hnx ↦ avgJacobian_zero_of_nonadj hf t (hx_mem t) (hy_mem t) hij hp hnx
      · exact fun i ↦ (avgJacobian_prev_sign_pos hf t (hx_mem t) (hy_mem t) i).le
      · exact fun i ↦ avgJacobian_next_sign_nonneg hf t (hx_mem t) (hy_mem t) i
      · exact fun i ↦ avgJacobian_prev_sign_pos hf t (hx_mem t) (hy_mem t) i
  have hz_deriv : ∀ t : ℝ, HasDerivAt z ((A t).mulVec (z t)) t := fun t ↦
    hasDerivAt_sub_eq_avgJacobian_mulVec hΩ_open hΩ_conv hf_c1 t (hx_mem t) (hy_mem t)
      (hx_deriv t) (hy_deriv t)
  have hz_nz : ∃ s : ℝ, z s ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hxy_ne
    exact ⟨s, sub_ne_zero.mpr hs⟩
  obtain ⟨hfin, hloc, hdrop, hadj, t₀, ht₀, C₁, C₂, hC₁₂, hC₂n, hpos, hneg⟩ :=
    thm3_1_with hδ hA_cont isOpen_univ dense_univ hA_strong hz_deriv hz_nz
  refine ⟨hfin, hloc, hdrop, hadj, t₀, ht₀, C₁, C₂, hC₁₂, hC₂n, ?_, ?_, hpos, hneg⟩
  · intro hΔneg
    have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
      funext simpleSign_neg_one_eq_feedbackSign
    have ht₀_lam : z t₀ ∈ lambdaSet := by
      simpa only [δ, hΔneg, hsim, lambdaSetWith_feedbackSign] using (hpos t₀ le_rfl).1
    have hnt₀_lam : z (-t₀) ∈ lambdaSet := by
      simpa only [δ, hΔneg, hsim, lambdaSetWith_feedbackSign] using (hneg (-t₀) le_rfl).1
    have hC₁_eq : C₁ = sigma (z t₀) := by
      simpa only [δ, hΔneg, hsim, sigmaWith_feedbackSign] using (hpos t₀ le_rfl).2.symm
    have hC₂_eq : C₂ = sigma (z (-t₀)) := by
      simpa only [δ, hΔneg, hsim, sigmaWith_feedbackSign] using (hneg (-t₀) le_rfl).2.symm
    exact ⟨hC₁_eq ▸ one_le_sigma_of_mem_lambdaSet ht₀_lam,
      hC₂_eq ▸ sigma_le_tildeN_of_mem_lambdaSet hnt₀_lam,
      hC₁_eq ▸ odd_sigma_of_mem_lambdaSet ht₀_lam,
      hC₂_eq ▸ odd_sigma_of_mem_lambdaSet hnt₀_lam⟩
  · intro hΔpos
    have ht₀_lam : z t₀ ∈ lambdaSetWith (simpleSign 1) := by
      simpa [δ, hΔpos] using (hpos t₀ le_rfl).1
    have hnt₀_lam : z (-t₀) ∈ lambdaSetWith (simpleSign 1) := by
      simpa [δ, hΔpos] using (hneg (-t₀) le_rfl).1
    have hC₁_eq : C₁ = sigmaWith (simpleSign 1) (z t₀) := by
      simpa [δ, hΔpos] using (hpos t₀ le_rfl).2.symm
    have hC₂_eq : C₂ = sigmaWith (simpleSign 1) (z (-t₀)) := by
      simpa [δ, hΔpos] using (hneg (-t₀) le_rfl).2.symm
    exact ⟨hC₁_eq ▸ even_sigmaWith_of_simpleSign_one ht₀_lam,
      hC₂_eq ▸ even_sigmaWith_of_simpleSign_one hnt₀_lam⟩

/-- Nonlinear difference sign-variation properties for reduced negative cyclic feedback fields
`IsSimpleCyclicFeedbackField Ω T (-1) f` and any two distinct solutions `x, y : ℝ → Fin n → ℝ`
staying in `Ω` (without requiring boundedness), yielding sharp odd asymptotic constants
`1 ≤ C₁ ≤ C₂ ≤ tildeN n`. -/
theorem cor3_2_nonlinear_system {Ω : Set (Fin n → ℝ)} {T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    {x y : ℝ → Fin n → ℝ} (hx_mem : ∀ t : ℝ, x t ∈ Ω) (hy_mem : ∀ t : ℝ, y t ∈ Ω)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (f t (x t)) t)
    (hy_deriv : ∀ t : ℝ, HasDerivAt y (f t (y t)) t)
    (hxy_ne : x ≠ y) :
    let z := fun t : ℝ ↦ x t - y t
    {t : ℝ | z t ∉ lambdaSet}.Finite ∧
    (∀ t : ℝ, z t ∈ lambdaSet → ∃ r > 0, ∀ s ∈ Ioo (t - r) (t + r),
      z s ∈ lambdaSet ∧ sigma (z s) = sigma (z t)) ∧
    (∀ t₀ : ℝ, z t₀ ∉ lambdaSet → ∃ ε > 0,
      (∀ t₁ ∈ Ioo (t₀ - ε) t₀, ∀ t₂ ∈ Ioo t₀ (t₀ + ε),
        z t₁ ∈ lambdaSet ∧ z t₂ ∈ lambdaSet ∧
        sigma (z t₂) = sigmaMin (z t₀) ∧ sigma (z t₁) = sigmaMax (z t₀) ∧
        sigma (z t₂) < sigma (z t₁)) ∧
      Filter.Tendsto (fun t ↦ sigma (z t)) (𝓝[>] t₀) (𝓝 (sigmaMin (z t₀))) ∧
      Filter.Tendsto (fun t ↦ sigma (z t)) (𝓝[<] t₀) (𝓝 (sigmaMax (z t₀)))) ∧
    (∀ t : ℝ, z t ∈ lambdaSet → ∀ i : Fin n, (x t i, x t (ODE.cyclicNext i)) ≠
      (y t i, y t (ODE.cyclicNext i))) ∧
    ∃ t₀ > 0, ∃ C₁ C₂ : ℕ, 1 ≤ C₁ ∧ C₁ ≤ C₂ ∧ C₂ ≤ tildeN n ∧ Odd C₁ ∧ Odd C₂ ∧
      (∀ t ≥ t₀, z t ∈ lambdaSet ∧ sigma (z t) = C₁) ∧
      (∀ t ≤ -t₀, z t ∈ lambdaSet ∧ sigma (z t) = C₂) := by
  intro z
  have hsim : simpleSign (-1 : ℝ) = (feedbackSign : Fin n → ℝ) :=
    funext simpleSign_neg_one_eq_feedbackSign
  obtain ⟨hfin, hloc, hdrop, hadj, t₀, ht₀, C₁, C₂, hC₁₂, _, hneg_bd, _, hpos, hneg⟩ :=
    cor3_2_with hf hx_mem hy_mem hx_deriv hy_deriv hxy_ne
  obtain ⟨h1C₁, hC₂t, hC₁_odd, hC₂_odd⟩ := hneg_bd rfl
  refine ⟨by simpa only [hsim, lambdaSetWith_feedbackSign] using hfin, ?_, ?_, ?_, ?_⟩
  · simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hloc
  · simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign,
      sigmaMinWith_feedbackSign, sigmaMaxWith_feedbackSign] using hdrop
  · intro t ht i hpair
    apply hadj t (by simpa only [hsim, lambdaSetWith_feedbackSign] using ht) i
    rcases Prod.ext_iff.mp hpair with ⟨h1, h2⟩
    exact Prod.ext (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2)
  · refine ⟨t₀, ht₀, C₁, C₂, h1C₁, hC₁₂, hC₂t, hC₁_odd, hC₂_odd, ?_, ?_⟩
    · simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hpos
    · simpa only [hsim, lambdaSetWith_feedbackSign, sigmaWith_feedbackSign] using hneg

end Theorem31AndCor32

section Witnesses

private noncomputable def evalMat4 (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma hasDerivAt_constMatrix_propagator (A : Matrix (Fin 4) (Fin 4) ℝ)
    (x₀ : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ (TauCeti.linearPropagator (fun _ ↦ A) τ 0).mulVec x₀)
      (A.mulVec ((TauCeti.linearPropagator (fun _ ↦ A) t 0).mulVec x₀)) t := by
  have hΦ :=
    TauCeti.hasDerivAt_linearPropagator_left (continuous_const : Continuous fun _ : ℝ ↦ A) t 0
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j τ ↦ evalMat4 i j (TauCeti.linearPropagator (fun _ ↦ A) τ 0) * x₀ j)
    (A' := fun j ↦ evalMat4 i j (A * TauCeti.linearPropagator (fun _ ↦ A) t 0) * x₀ j)
    fun j _ ↦ ((evalMat4 i j).hasFDerivAt.comp_hasDerivAt t hΦ).mul_const (x₀ j)
  refine hsum.congr_deriv ?_
  change (∑ j : Fin 4, (A * TauCeti.linearPropagator (fun _ ↦ A) t 0) i j * x₀ j) =
    ∑ j : Fin 4, A i j * ∑ k : Fin 4, TauCeti.linearPropagator (fun _ ↦ A) t 0 j k * x₀ k
  have hmv : (A * TauCeti.linearPropagator (fun _ ↦ A) t 0).mulVec x₀ i =
      A.mulVec ((TauCeti.linearPropagator (fun _ ↦ A) t 0).mulVec x₀) i :=
    congrFun (Matrix.mulVec_mulVec x₀ A (TauCeti.linearPropagator (fun _ ↦ A) t 0)).symm i
  simpa [Matrix.mulVec, dotProduct] using hmv

/-- Joint intended-domain non-vacuity witness for global linear and nonlinear monotonicity: the
`4`-dimensional cyclic negative feedback matrix field `f _ x = A *ᵥ x` and its two distinct
solutions `x(t)` (starting from `![1, 0, 0, 0] ∉ lambdaSet`) and `y(t) = 0` satisfy both
`IsSimpleCyclicFeedbackField Set.univ 1 (-1) f` and the punctured drop of `sigma` at `t = 0`. -/
theorem exists_joint_witness_thm3_1_cor3_2 :
    ∃ (f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x y : ℝ → Fin 4 → ℝ),
      IsSimpleCyclicFeedbackField Set.univ 1 (-1) f ∧
      (∀ t : ℝ, HasDerivAt x (f t (x t)) t) ∧
      (∀ t : ℝ, HasDerivAt y (f t (y t)) t) ∧
      x ≠ y ∧
      (x 0 - y 0) ∉ lambdaSet ∧
      ∃ ε > 0, ∀ t₁ ∈ Ioo (-ε) 0, ∀ t₂ ∈ Ioo 0 ε,
        (x t₁ - y t₁) ∈ lambdaSet ∧ (x t₂ - y t₂) ∈ lambdaSet ∧
        sigma (x t₂ - y t₂) < sigma (x t₁ - y t₁) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if j = ODE.cyclicPrev i then feedbackSign i else 0
  let f : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun _ x ↦ A.mulVec x
  let x₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  let x : ℝ → Fin 4 → ℝ := fun t ↦ (TauCeti.linearPropagator (fun _ ↦ A) t 0).mulVec x₀
  let y : ℝ → Fin 4 → ℝ := fun _ ↦ 0
  have hx0 : x 0 = x₀ := by
    dsimp [x]
    rw [TauCeti.linearPropagator_self continuous_const, Matrix.one_mulVec]
  have hx0_nz : x 0 ≠ 0 := by
    rw [hx0]; intro h; have h0 := congrFun h 0; norm_num [x₀] at h0
  have hx0_nlam : x 0 ∉ lambdaSet := by
    rw [hx0]; intro h
    have h1 := mem_lambdaSet_iff.mp h 1 rfl
    rw [show ODE.cyclicNext (1 : Fin 4) = 2 by decide,
      show ODE.cyclicPrev (1 : Fin 4) = 0 by decide] at h1
    norm_num [x₀] at h1
  have hderiv_x : ∀ t : ℝ, HasDerivAt x (f t (x t)) t := hasDerivAt_constMatrix_propagator A x₀
  have hderiv_y : ∀ t : ℝ, HasDerivAt y (f t (y t)) t := fun t ↦ by
    have hmv : f t (y t) = 0 := by simp [f, y]
    rw [hmv]
    exact hasDerivAt_const t (0 : Fin 4 → ℝ)
  have hf_pd : ∀ t (v : Fin 4 → ℝ) (i j : Fin 4), partialDeriv f t v i j = A i j :=
    fun t v i j ↦ by
      let p : (Fin 4 → ℝ) →L[ℝ] ℝ :=
        ∑ k : Fin 4, A i k •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k
      have hfun : (fun w : Fin 4 → ℝ ↦ f t w i) = p := by
        ext w
        simp [f, Matrix.mulVec, dotProduct, p]
      have hfd : HasFDerivAt (fun w : Fin 4 → ℝ ↦ f t w i) p v := by
        rw [hfun]; exact p.hasFDerivAt
      rw [partialDeriv_eq_of_hasFDerivAt_coord hfd j]
      simp [p, Pi.single_apply]
  have hf_cyc : IsSimpleCyclicFeedbackField Set.univ 1 (-1) f := by
    refine isSimpleCyclicFeedbackField_iff.mpr
      ⟨Or.inr rfl, isCyclicFeedbackField_iff.mpr
        ⟨one_pos, isOpen_univ, convex_univ, Set.univ_nonempty, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i <;> simp [simpleSign_def]
    · refine ContDiff.contDiffOn ?_
      rw [contDiff_pi]; intro i
      simp only [Function.uncurry_def, f, Matrix.mulVec, dotProduct]
      refine ContDiff.sum fun k _ ↦ contDiff_const.mul ?_
      exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).comp contDiff_snd
    · intro _ _ _; rfl
    · intro t v _ i j _ hprev _
      rw [hf_pd t v i j]
      simp [A, hprev]
    · intro t v _ i
      rw [hf_pd t v i (ODE.cyclicPrev i), simpleSign_neg_one_eq_feedbackSign]
      simp [A]
    · intro t v _ i
      rw [hf_pd t v i (ODE.cyclicNext i)]
      have hne : ODE.cyclicNext i ≠ ODE.cyclicPrev i := cyclicNext_ne_cyclicPrev (by decide) i
      simp [A, hne]
  have hxy_ne : x ≠ y := fun h ↦ hx0_nz (congrFun h 0)
  obtain ⟨_, _, hdrop, _, _⟩ :=
    cor3_2_nonlinear_system hf_cyc (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
      hderiv_x hderiv_y hxy_ne
  obtain ⟨ε, hε, hdrop0, _, _⟩ := hdrop 0 (by simpa [y] using hx0_nlam)
  refine ⟨f, x, y, hf_cyc, hderiv_x, hderiv_y, hxy_ne, by simpa [y] using hx0_nlam, ε, hε,
    fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  obtain ⟨h1, h2, _, _, hlt⟩ := hdrop0 t₁ (by simpa using ht₁) t₂ (by simpa using ht₂)
  exact ⟨h1, h2, hlt⟩

end Witnesses

end Papers.arxiv_2401_08137
