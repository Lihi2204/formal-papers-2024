module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.SupportAndSymmetry
public import Papers.arxiv_2411_11425.ProductForm

import Mathlib.Analysis.Real.Sqrt

/-!
# Uniqueness and Local Symmetric Separability of Two-Sided Markov Families

This module formalizes the uniqueness theorem and local separability lemmas from Section 4 of
Frank Redig and Berend van Tol, *"Non-equilibrium steady states with a spatial Markov structure"*
(`arXiv:2411.11425v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_11425.IsTwoSidedMarkov.eq_of_eq_one`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.eq_all_of_eq_one`: a two-sided Markov family
  $\{\Lambda^n\}_{n \ge 0}$ is uniquely determined by its single-site density $\Lambda^1$.
* `Papers.arxiv_2411_11425.IsTwoSidedMarkov.siteMarginal_first_factorization_of_symm`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.exists_factorization_of_symm`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov.exists_factorization_one_of_symm`: explicit
  three-factor separability of first-site marginals $\Lambda^{n,1}_{a,b}(x)$ and $\Lambda^1_{a,b}$
  for symmetric two-sided Markov families relative to an auxiliary reference point $y > 0$.
* `Papers.arxiv_2411_11425.IsTwoSidedMarkov.exists_local_symmetric_factorization`: local
  factorization $\Lambda^1_{a,b}(x) = f(a, b) g(b, x) h(x, a) \mathbf{1}_{I_{a,b}}(x)$ on any
  positive open interval $(z_1, z_2)$ with globally positive factors and globally symmetric $f, g$.

## Source correspondence & notes

* Section 4, Theorem 4.1 (`\label{thm:uniqueness}`, `main.tex`, lines 646–697):
  `IsTwoSidedMarkov.eq_of_eq_one`, `IsTwoSidedMarkov.eq_all_of_eq_one`.
* Section 4, Lemma 4.3 (`\label{lemma:separability}`, `main.tex`, lines 711–764):
  `IsTwoSidedMarkov.siteMarginal_first_factorization_of_symm`,
  `IsTwoSidedMarkov.exists_factorization_of_symm`,
  `IsTwoSidedMarkov.exists_factorization_one_of_symm`.
* Section 4, Lemma 4.4 (`\label{lemma:symmetric_f_g}`, `main.tex`, lines 766–895):
  `IsTwoSidedMarkov.exists_local_symmetric_factorization`.
* Source notes: None.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

/-! ### Private interval and algebraic helpers -/

private lemma pos_of_mem_uIoo_aux {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIoo a b) :
    0 < x :=
  lt_trans (lt_min ha hb) hx.1

private lemma ne_left_of_mem_uIoo_aux {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : a ≠ x :=
  fun h ↦ Set.left_notMem_uIoo (h ▸ hx)

private lemma ne_right_of_mem_uIoo_aux {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : x ≠ b :=
  fun h ↦ Set.right_notMem_uIoo (h ▸ hx)

private lemma uIoo_left_subset_aux {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    Set.uIoo a x ⊆ Set.uIoo a b :=
  Set.Ioo_subset_Ioo (le_inf inf_le_left hx.1.le) (sup_le le_sup_left hx.2.le)

private lemma mem_uIoo_right_of_mem_uIoo_left_aux {a b x y : ℝ}
    (hy : y ∈ Set.uIoo a b) (hx : x ∈ Set.uIoo a y) : y ∈ Set.uIoo x b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab] at hy
    rw [Set.uIoo_of_lt hy.1] at hx
    rw [Set.uIoo_of_lt (lt_trans hx.2 hy.2)]
    exact ⟨hx.2, hy.2⟩
  · simp at hy
  · rw [Set.uIoo_of_gt hba] at hy
    rw [Set.uIoo_of_gt hy.2] at hx
    rw [Set.uIoo_of_gt (lt_trans hy.1 hx.1)]
    exact ⟨hy.1, hx.1⟩

private lemma exists_uIoo_closer_to_right {a b x x' : ℝ}
    (hx : x ∈ Set.uIoo a b) (hx' : x' ∈ Set.uIoo a b) :
    ∃ y ∈ Set.uIoo a b, x ∈ Set.uIoo a y ∧ x' ∈ Set.uIoo a y := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab] at hx hx' ⊢
    have hle1 : x ≤ max x x' := le_max_left x x'
    have hle2 : x' ≤ max x x' := le_max_right x x'
    have hltb : max x x' < b := max_lt hx.2 hx'.2
    refine ⟨(max x x' + b) / 2, ?_, ?_, ?_⟩
    · constructor <;> linarith [hx.1]
    · rw [Set.uIoo_of_lt (by linarith [hx.1])]
      exact ⟨hx.1, by linarith⟩
    · rw [Set.uIoo_of_lt (by linarith [hx'.1])]
      exact ⟨hx'.1, by linarith⟩
  · simp at hx
  · rw [Set.uIoo_of_gt hba] at hx hx' ⊢
    have hle1 : min x x' ≤ x := min_le_left x x'
    have hle2 : min x x' ≤ x' := min_le_right x x'
    have hltb : b < min x x' := lt_min hx.1 hx'.1
    refine ⟨(min x x' + b) / 2, ?_, ?_, ?_⟩
    · constructor <;> linarith [hx.2]
    · rw [Set.uIoo_of_gt (by linarith [hx.2])]
      exact ⟨by linarith, hx.2⟩
    · rw [Set.uIoo_of_gt (by linarith [hx'.2])]
      exact ⟨by linarith, hx'.2⟩

private lemma uIoo_subset_Ioo_of_mem_Ioo {z₁ z₂ a b : ℝ}
    (ha : a ∈ Set.Ioo z₁ z₂) (hb : b ∈ Set.Ioo z₁ z₂) :
    Set.uIoo a b ⊆ Set.Ioo z₁ z₂ :=
  Set.Ioo_subset_Ioo (le_inf ha.1.le hb.1.le) (sup_le ha.2.le hb.2.le)

private lemma lt_left_iff_lt_right_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    a < x ↔ x < b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab] at hx
    exact ⟨fun _ ↦ hx.2, fun _ ↦ hx.1⟩
  · simp at hx
  · rw [Set.uIoo_of_gt hba] at hx
    exact ⟨fun h ↦ absurd (lt_trans h hx.2) (lt_irrefl a),
      fun h ↦ absurd (lt_trans hx.1 h) (lt_irrefl b)⟩

private lemma cross_eq_of_div_eq {a₁ a₂ b₁ b₂ d₁ d₂ : ℝ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (h1 : a₁ / d₁ = a₂ / d₂) (h2 : b₁ / d₁ = b₂ / d₂) :
    a₁ * b₂ = a₂ * b₁ := by
  rw [div_eq_div_iff hd₁ hd₂] at h1 h2
  exact mul_right_cancel₀ hd₂ (by linear_combination b₂ * h1 - a₂ * h2)

/-! ### Uniqueness from the single-site density -/

/-- A two-sided Markov family is uniquely determined at all orders `1 ≤ n` by its single-site
density on `Set.uIoo a b`. -/
theorem IsTwoSidedMarkov.eq_of_eq_one
    {Λ₁ Λ₂ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM₁ : IsTwoSidedMarkov Λ₁) (hM₂ : IsTwoSidedMarkov Λ₂)
    (h1 : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x ∈ Set.uIoo a b,
      Λ₁ 1 a b (fun _ ↦ x) = Λ₂ 1 a b (fun _ ↦ x)) :
    ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      Λ₁ n a b θ = Λ₂ n a b θ := by
  have hΛ₁ := hM₁.isSiteDensityFamily
  have hΛ₂ := hM₂.isSiteDensityFamily
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · intro a b ha hb hab θ
      by_cases h0 : θ 0 ∈ Set.uIoo a b
      · have hθ : θ = fun _ ↦ θ 0 := funext fun i ↦ congrArg θ (Fin.ext (by omega))
        rw [hθ]
        exact h1 ha hb hab (θ 0) h0
      · rw [hΛ₁.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨0, h0⟩,
          hΛ₂.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨0, h0⟩]
    · have hk : 1 ≤ k + 1 := Nat.succ_pos k
      have ih_marg : ∀ (j : Fin (k + 1)) {a' b' : ℝ}, 0 < a' → 0 < b' → a' ≠ b' → ∀ x : ℝ,
          siteMarginal Λ₁ (k + 1) j a' b' x = siteMarginal Λ₂ (k + 1) j a' b' x :=
        fun j {a' b'} ha' hb' hab' x ↦ by
          simp_rw [siteMarginal_def, ih hk ha' hb' hab']
      intro a b ha hb hab
      have hprod : ∀ x x' : ℝ,
          siteMarginal Λ₁ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x *
              siteMarginal Λ₂ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x' =
            siteMarginal Λ₂ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x *
              siteMarginal Λ₁ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x' := by
        intro x x'
        by_cases hx : x ∈ Set.uIoo a b
        · by_cases hx' : x' ∈ Set.uIoo a b
          · obtain ⟨y, hy, hxy, hx'y⟩ := exists_uIoo_closer_to_right hx hx'
            have hy_pos : 0 < y := pos_of_mem_uIoo_aux ha hb hy
            have hay : a ≠ y := ne_left_of_mem_uIoo_aux hy
            have hx_pos : 0 < x := pos_of_mem_uIoo_aux ha hb hx
            have hxb : x ≠ b := ne_right_of_mem_uIoo_aux hx
            have hx'_pos : 0 < x' := pos_of_mem_uIoo_aux ha hb hx'
            have hx'b : x' ≠ b := ne_right_of_mem_uIoo_aux hx'
            have hdiv1 :
                siteMarginal Λ₁ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x /
                    siteMarginal Λ₁ (k + 2) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ a b y =
                  siteMarginal Λ₂ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x /
                    siteMarginal Λ₂ (k + 2) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ a b y := by
              rw [hM₁.siteMarginal_first_div_last_eq hk ha hb hab hy hxy,
                hM₂.siteMarginal_first_div_last_eq hk ha hb hab hy hxy,
                ih_marg ⟨0, hk⟩ ha hy_pos hay x,
                ih_marg ⟨k + 1 - 1, by omega⟩ hx_pos hb hxb y]
            have hdiv2 :
                siteMarginal Λ₁ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x' /
                    siteMarginal Λ₁ (k + 2) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ a b y =
                  siteMarginal Λ₂ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x' /
                    siteMarginal Λ₂ (k + 2) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ a b y := by
              rw [hM₁.siteMarginal_first_div_last_eq hk ha hb hab hy hx'y,
                hM₂.siteMarginal_first_div_last_eq hk ha hb hab hy hx'y,
                ih_marg ⟨0, hk⟩ ha hy_pos hay x',
                ih_marg ⟨k + 1 - 1, by omega⟩ hx'_pos hb hx'b y]
            exact cross_eq_of_div_eq
              (hM₁.siteMarginal_pos_of_mem_uIoo ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ha hb hab hy).ne'
              (hM₂.siteMarginal_pos_of_mem_uIoo ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ha hb hab hy).ne'
              hdiv1 hdiv2
          · rw [hΛ₂.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab hx',
              hΛ₁.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab hx',
              mul_zero, mul_zero]
        · rw [hΛ₁.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab hx,
            hΛ₂.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab hx,
            zero_mul, zero_mul]
      have hmarg : ∀ x : ℝ,
          siteMarginal Λ₁ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x =
            siteMarginal Λ₂ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b x := fun x ↦ by
        have hint := congrArg (∫ x' : ℝ, · x') (funext (hprod x))
        dsimp only at hint
        rwa [integral_const_mul, integral_const_mul,
          hΛ₂.integral_siteMarginal_eq_one ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab,
          hΛ₁.integral_siteMarginal_eq_one ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab,
          mul_one, mul_one] at hint
      intro θ
      by_cases hθ0 : θ ⟨0, Nat.succ_pos (k + 1)⟩ ∈ Set.uIoo a b
      · have hm1 := hΛ₁.markov_eq_all hM₁.hasTwoSidedMarkovEq
          ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab θ
        have hm2 := hΛ₂.markov_eq_all hM₂.hasTwoSidedMarkovEq
          ⟨0, Nat.succ_pos (k + 1)⟩ ha hb hab θ
        rw [hΛ₁.zero_apply, mul_one] at hm1
        rw [hΛ₂.zero_apply, mul_one] at hm2
        rw [hm1, hm2, hmarg (θ ⟨0, Nat.succ_pos (k + 1)⟩)]
        exact congrArg (siteMarginal Λ₂ (k + 2) ⟨0, Nat.succ_pos (k + 1)⟩ a b
            (θ ⟨0, Nat.succ_pos (k + 1)⟩) * ·)
          (ih hk (pos_of_mem_uIoo_aux ha hb hθ0) hb (ne_right_of_mem_uIoo_aux hθ0)
            (suffixTuple ⟨0, Nat.succ_pos (k + 1)⟩ θ))
      · rw [hΛ₁.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨⟨0, Nat.succ_pos (k + 1)⟩, hθ0⟩,
          hΛ₂.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨⟨0, Nat.succ_pos (k + 1)⟩, hθ0⟩]

/-- A two-sided Markov family is uniquely determined at every order `n : ℕ` (including `n = 0`) by
its single-site density on `Set.uIoo a b`. -/
theorem IsTwoSidedMarkov.eq_all_of_eq_one
    {Λ₁ Λ₂ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM₁ : IsTwoSidedMarkov Λ₁) (hM₂ : IsTwoSidedMarkov Λ₂)
    (h1 : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x ∈ Set.uIoo a b,
      Λ₁ 1 a b (fun _ ↦ x) = Λ₂ 1 a b (fun _ ↦ x)) :
    ∀ n, ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
      Λ₁ n a b θ = Λ₂ n a b θ := by
  intro n a b ha hb hab θ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hM₁.isSiteDensityFamily.zero_apply, hM₂.isSiteDensityFamily.zero_apply]
  · exact hM₁.eq_of_eq_one hM₂ h1 n hn ha hb hab θ

/-! ### Explicit three-factor separability of first-site marginals -/

/-- Explicit three-factor representation of the first-site marginal
`siteMarginal Λ n ⟨0, hn⟩ a b x` for a symmetric two-sided Markov family `Λ` relative to a
positive reference point `y`. -/
theorem IsTwoSidedMarkov.siteMarginal_first_factorization_of_symm
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM : IsTwoSidedMarkov Λ) (hSym : IsSymmetricFamily Λ)
    {n : ℕ} (hn : 1 ≤ n) {y a b x : ℝ} (hy : 0 < y) (ha : 0 < a)
    (hb : b ∈ Set.uIoo a y) (hx : x ∈ Set.uIoo a b) :
    0 < (siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b)⁻¹ ∧
      0 < siteMarginal Λ n ⟨0, hn⟩ y x b ∧
      0 < siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ a y x ∧
      siteMarginal Λ n ⟨0, hn⟩ a b x =
        (siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b)⁻¹ *
          siteMarginal Λ n ⟨0, hn⟩ y x b *
          siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ a y x := by
  have hΛ := hM.isSiteDensityFamily
  have hay : a ≠ y := fun h ↦ by simp [h] at hb
  have hx_ay : x ∈ Set.uIoo a y := uIoo_left_subset_aux hb hx
  have hx_pos : 0 < x := pos_of_mem_uIoo_aux ha hy hx_ay
  have hxy : x ≠ y := ne_right_of_mem_uIoo_aux hx_ay
  have hb_ya : b ∈ Set.uIoo y a := Set.uIoo_comm a y ▸ hb
  have hb_xy : b ∈ Set.uIoo x y := mem_uIoo_right_of_mem_uIoo_left_aux hb hx
  have hb_yx : b ∈ Set.uIoo y x := Set.uIoo_comm x y ▸ hb_xy
  have hf_denom_pos : 0 < siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b :=
    hM.siteMarginal_pos_of_mem_uIoo ⟨0, Nat.succ_pos n⟩ hy ha hay.symm hb_ya
  have hg_pos : 0 < siteMarginal Λ n ⟨0, hn⟩ y x b :=
    hM.siteMarginal_pos_of_mem_uIoo ⟨0, hn⟩ hy hx_pos hxy.symm hb_yx
  have hh_pos : 0 < siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ a y x :=
    hM.siteMarginal_pos_of_mem_uIoo ⟨0, Nat.succ_pos n⟩ ha hy hay hx_ay
  refine ⟨inv_pos.mpr hf_denom_pos, hg_pos, hh_pos, ?_⟩
  have hdiv := hM.siteMarginal_first_div_last_eq hn ha hy hay hb hx
  have hsym1 :
      siteMarginal Λ (n + 1) ⟨n, Nat.lt_succ_self n⟩ a y b =
        siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b := by
    rw [hΛ.siteMarginal_symm hSym ⟨n, Nat.lt_succ_self n⟩ ha hy hay b]
    congr 1; ext; simp [Fin.rev]
  have hsym2 :
      siteMarginal Λ n ⟨n - 1, by omega⟩ x y b =
        siteMarginal Λ n ⟨0, hn⟩ y x b := by
    rw [hΛ.siteMarginal_symm hSym ⟨n - 1, by omega⟩ hx_pos hy hxy b]
    congr 1; ext; simp [Fin.rev]; omega
  rw [hsym1, hsym2] at hdiv
  rw [div_eq_div_iff hf_denom_pos.ne' hg_pos.ne'] at hdiv
  have hmul :
      siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b * siteMarginal Λ n ⟨0, hn⟩ a b x =
        siteMarginal Λ n ⟨0, hn⟩ y x b *
          siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ a y x := by
    linarith
  calc
    siteMarginal Λ n ⟨0, hn⟩ a b x
        = (siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b)⁻¹ *
            (siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b *
              siteMarginal Λ n ⟨0, hn⟩ a b x) := by
          rw [inv_mul_cancel_left₀ hf_denom_pos.ne']
    _ = (siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b)⁻¹ *
          siteMarginal Λ n ⟨0, hn⟩ y x b *
          siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ a y x := by
          rw [hmul, mul_assoc]

/-- For a symmetric two-sided Markov family `Λ`, `1 ≤ n`, and any `y > 0`, there exist
`y`-dependent jointly measurable factors `f, g, h` separating the first-site marginal
`siteMarginal Λ n ⟨0, hn⟩ a b x` on `b ∈ Set.uIoo a y` and `x ∈ Set.uIoo a b`. -/
theorem IsTwoSidedMarkov.exists_factorization_of_symm
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM : IsTwoSidedMarkov Λ) (hSym : IsSymmetricFamily Λ)
    (n : ℕ) (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    ∃ f g h : ℝ → ℝ → ℝ,
      Measurable (Function.uncurry f) ∧
      Measurable (Function.uncurry g) ∧
      Measurable (Function.uncurry h) ∧
      (∀ {a b x : ℝ}, 0 < a → b ∈ Set.uIoo a y → x ∈ Set.uIoo a b →
        0 < f a b ∧ 0 < g b x ∧ 0 < h x a ∧
        siteMarginal Λ n ⟨0, hn⟩ a b x = f a b * g b x * h x a) ∧
      (∀ {a b x : ℝ}, 0 < a → b ∈ Set.uIoo a y → x ∉ Set.uIoo a b →
        siteMarginal Λ n ⟨0, hn⟩ a b x = 0) := by
  have hΛ := hM.isSiteDensityFamily
  refine ⟨fun a b ↦ (siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ y a b)⁻¹,
    fun b x ↦ siteMarginal Λ n ⟨0, hn⟩ y x b,
    fun x a ↦ siteMarginal Λ (n + 1) ⟨0, Nat.succ_pos n⟩ a y x,
    ((hΛ.measurable_siteMarginal ⟨0, Nat.succ_pos n⟩).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).inv,
    (hΛ.measurable_siteMarginal ⟨0, hn⟩).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)),
    (hΛ.measurable_siteMarginal ⟨0, Nat.succ_pos n⟩).comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)),
    fun ha hb hx ↦ hM.siteMarginal_first_factorization_of_symm hSym hn hy ha hb hx, ?_⟩
  intro a b x ha hb hx
  exact hΛ.siteMarginal_eq_zero_of_notMem_uIoo ⟨0, hn⟩ ha
    (pos_of_mem_uIoo_aux ha hy hb) (ne_left_of_mem_uIoo_aux hb) hx

/-- Specialization of `IsTwoSidedMarkov.exists_factorization_of_symm` to `n = 1`, giving a
`y`-dependent jointly measurable three-factor representation of `Λ 1 a b`. -/
theorem IsTwoSidedMarkov.exists_factorization_one_of_symm
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM : IsTwoSidedMarkov Λ) (hSym : IsSymmetricFamily Λ)
    {y : ℝ} (hy : 0 < y) :
    ∃ f g h : ℝ → ℝ → ℝ,
      Measurable (Function.uncurry f) ∧
      Measurable (Function.uncurry g) ∧
      Measurable (Function.uncurry h) ∧
      (∀ {a b x : ℝ}, 0 < a → b ∈ Set.uIoo a y → x ∈ Set.uIoo a b →
        0 < f a b ∧ 0 < g b x ∧ 0 < h x a ∧
        Λ 1 a b (fun _ ↦ x) = f a b * g b x * h x a) ∧
      (∀ {a b x : ℝ}, 0 < a → b ∈ Set.uIoo a y → x ∉ Set.uIoo a b →
        Λ 1 a b (fun _ ↦ x) = 0) := by
  obtain ⟨f, g, h, hfm, hgm, hhm, hpos, hzero⟩ :=
    hM.exists_factorization_of_symm hSym 1 le_rfl hy
  have hfin0 : (⟨0, (le_rfl : 1 ≤ 1)⟩ : Fin 1) = 0 := rfl
  refine ⟨f, g, h, hfm, hgm, hhm, fun ha hb hx ↦ ?_, fun ha hb hx ↦ ?_⟩
  · simpa only [hfin0, siteMarginal_one] using hpos ha hb hx
  · simpa only [hfin0, siteMarginal_one] using hzero ha hb hx

/-! ### Local symmetric three-factor representation of `Λ 1` -/

/-- On any positive interval `(z₁, z₂)`, the single-site density `Λ 1` of a symmetric two-sided
Markov family admits a jointly measurable three-factor representation
`Λ 1 a b (fun _ ↦ x) = (Set.uIoo a b).indicator (fun y ↦ f a b * g b y * h y a) x`
with globally positive functions `f, g, h` such that `f` and `g` are symmetric. -/
theorem IsTwoSidedMarkov.exists_local_symmetric_factorization
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM : IsTwoSidedMarkov Λ) (hSym : IsSymmetricFamily Λ)
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hz : z₁ ≤ z₂) :
    ∃ f g h : ℝ → ℝ → ℝ,
      Measurable (Function.uncurry f) ∧
      Measurable (Function.uncurry g) ∧
      Measurable (Function.uncurry h) ∧
      (∀ u v, f u v = f v u) ∧ (∀ u v, g u v = g v u) ∧
      (∀ u v, 0 < f u v) ∧ (∀ u v, 0 < g u v) ∧ (∀ u v, 0 < h u v) ∧
      ∀ {a b : ℝ}, a ∈ Set.Ioo z₁ z₂ → b ∈ Set.Ioo z₁ z₂ → a ≠ b →
        ∀ x, Λ 1 a b (fun _ ↦ x) = (Set.uIoo a b).indicator (fun y ↦ f a b * g b y * h y a) x := by
  classical
  rcases eq_or_lt_of_le hz with rfl | hzlt
  · refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
      measurable_const, measurable_const, measurable_const,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, ?_⟩
    intro a _ ha
    simp at ha
  have hΛ := hM.isSiteDensityFamily
  let Z₁ : ℝ := z₁ / 2
  let Z₂ : ℝ := z₂ + 1
  have hZ₁_pos : 0 < Z₁ := by dsimp [Z₁]; linarith
  have hZ₁_lt : Z₁ < z₁ := by dsimp [Z₁]; linarith
  have hZ₂_gt : z₂ < Z₂ := by dsimp [Z₂]; linarith
  have hZ₂_pos : 0 < Z₂ := by linarith
  have hIoo_sub : Set.Ioo z₁ z₂ ⊆ Set.Ioo Z₁ Z₂ :=
    Set.Ioo_subset_Ioo hZ₁_lt.le hZ₂_gt.le
  have hz₁_Z : z₁ ∈ Set.Ioo Z₁ Z₂ := ⟨hZ₁_lt, lt_trans hzlt hZ₂_gt⟩
  have hz₂_Z : z₂ ∈ Set.Ioo Z₁ Z₂ := ⟨lt_trans hZ₁_lt hzlt, hZ₂_gt⟩
  obtain ⟨fHat, gHat, hHat, hfHat_m, hgHat_m, hhHat_m, hHat_pos, _⟩ :=
    hM.exists_factorization_one_of_symm hSym hZ₂_pos
  obtain ⟨fTilde, gTilde, hTilde, hfTilde_m, hgTilde_m, hhTilde_m, hTilde_pos, _⟩ :=
    hM.exists_factorization_one_of_symm hSym hZ₁_pos
  let f₀ : ℝ → ℝ → ℝ := fun a b ↦ if a < b then fHat a b else fTilde a b
  let g₀ : ℝ → ℝ → ℝ := fun b x ↦ if x < b then gHat b x else gTilde b x
  let h₀ : ℝ → ℝ → ℝ := fun x a ↦ if a < x then hHat x a else hTilde x a
  have hf₀_pos : ∀ {u v : ℝ}, u ∈ Set.Ioo Z₁ Z₂ → v ∈ Set.Ioo Z₁ Z₂ → u ≠ v → 0 < f₀ u v := by
    intro u v hu hv huv
    have hu_pos : 0 < u := lt_trans hZ₁_pos hu.1
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hv_uZ : v ∈ Set.uIoo u Z₂ := by rw [Set.uIoo_of_lt hu.2]; exact ⟨hlt, hv.2⟩
      have hm_uv : (u + v) / 2 ∈ Set.uIoo u v := by
        rw [Set.uIoo_of_lt hlt]; constructor <;> linarith
      simpa only [f₀, hlt, ↓reduceIte] using (hHat_pos hu_pos hv_uZ hm_uv).1
    · have hnot : ¬ u < v := not_lt_of_gt hgt
      have hv_uZ : v ∈ Set.uIoo u Z₁ := by rw [Set.uIoo_of_gt hu.1]; exact ⟨hv.1, hgt⟩
      have hm_uv : (u + v) / 2 ∈ Set.uIoo u v := by
        rw [Set.uIoo_of_gt hgt]; constructor <;> linarith
      simpa only [f₀, hnot, ↓reduceIte] using (hTilde_pos hu_pos hv_uZ hm_uv).1
  have hg₀_pos : ∀ {u v : ℝ}, u ∈ Set.Ioo Z₁ Z₂ → v ∈ Set.Ioo Z₁ Z₂ → u ≠ v → 0 < g₀ u v := by
    intro u v hu hv huv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hnot : ¬ v < u := not_lt_of_gt hlt
      have hu_Z : u ∈ Set.uIoo Z₂ Z₁ := by
        rw [Set.uIoo_of_gt (lt_trans hu.1 hu.2)]; exact hu
      have hv_Z : v ∈ Set.uIoo Z₂ u := by rw [Set.uIoo_of_gt hu.2]; exact ⟨hlt, hv.2⟩
      simpa only [g₀, hnot, ↓reduceIte] using (hTilde_pos hZ₂_pos hu_Z hv_Z).2.1
    · have hu_Z : u ∈ Set.uIoo Z₁ Z₂ := by
        rw [Set.uIoo_of_lt (lt_trans hu.1 hu.2)]; exact hu
      have hv_Z : v ∈ Set.uIoo Z₁ u := by rw [Set.uIoo_of_lt hu.1]; exact ⟨hv.1, hgt⟩
      simpa only [g₀, hgt, ↓reduceIte] using (hHat_pos hZ₁_pos hu_Z hv_Z).2.1
  have hh₀_pos : ∀ {u v : ℝ}, u ∈ Set.Ioo Z₁ Z₂ → v ∈ Set.Ioo Z₁ Z₂ → u ≠ v → 0 < h₀ u v := by
    intro u v hu hv huv
    have hv_pos : 0 < v := lt_trans hZ₁_pos hv.1
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hnot : ¬ v < u := not_lt_of_gt hlt
      have hb_vZ : (Z₁ + u) / 2 ∈ Set.uIoo v Z₁ := by
        rw [Set.uIoo_of_gt hv.1]; constructor <;> linarith [hu.1]
      have hu_vb : u ∈ Set.uIoo v ((Z₁ + u) / 2) := by
        rw [Set.uIoo_of_gt (by linarith [hu.1])]; constructor <;> linarith [hu.1]
      simpa only [h₀, hnot, ↓reduceIte] using (hTilde_pos hv_pos hb_vZ hu_vb).2.2.1
    · have hb_vZ : (u + Z₂) / 2 ∈ Set.uIoo v Z₂ := by
        rw [Set.uIoo_of_lt hv.2]; constructor <;> linarith [hu.2]
      have hu_vb : u ∈ Set.uIoo v ((u + Z₂) / 2) := by
        rw [Set.uIoo_of_lt (by linarith [hu.2])]; constructor <;> linarith [hu.2]
      simpa only [h₀, hgt, ↓reduceIte] using (hHat_pos hv_pos hb_vZ hu_vb).2.2.1
  have hfac₀ : ∀ {a b x : ℝ}, a ∈ Set.Ioo Z₁ Z₂ → b ∈ Set.Ioo Z₁ Z₂ → a ≠ b →
      x ∈ Set.uIoo a b → Λ 1 a b (fun _ ↦ x) = f₀ a b * g₀ b x * h₀ x a := by
    intro a b x ha hb hab hx
    have ha_pos : 0 < a := lt_trans hZ₁_pos ha.1
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [Set.uIoo_of_lt hlt] at hx
      have hb_aZ : b ∈ Set.uIoo a Z₂ := by rw [Set.uIoo_of_lt ha.2]; exact ⟨hlt, hb.2⟩
      have hx_ab : x ∈ Set.uIoo a b := by rw [Set.uIoo_of_lt hlt]; exact hx
      simpa only [f₀, g₀, h₀, hlt, hx.2, hx.1, ↓reduceIte] using
        (hHat_pos ha_pos hb_aZ hx_ab).2.2.2
    · rw [Set.uIoo_of_gt hgt] at hx
      have hb_aZ : b ∈ Set.uIoo a Z₁ := by rw [Set.uIoo_of_gt ha.1]; exact ⟨hb.1, hgt⟩
      have hx_ab : x ∈ Set.uIoo a b := by rw [Set.uIoo_of_gt hgt]; exact hx
      have hnot1 : ¬ a < b := not_lt_of_gt hgt
      have hnot2 : ¬ x < b := not_lt_of_gt hx.1
      have hnot3 : ¬ a < x := not_lt_of_gt hx.2
      simpa only [f₀, g₀, h₀, hnot1, hnot2, hnot3, ↓reduceIte] using
        (hTilde_pos ha_pos hb_aZ hx_ab).2.2.2
  let φ₀ : ℝ → ℝ → ℝ := fun u v ↦ Real.sqrt (f₀ u v * f₀ v u)
  let ψ : ℝ → ℝ → ℝ := fun u v ↦ Real.sqrt (g₀ u v * h₀ v u)
  have hφ₀_symm : ∀ u v, φ₀ u v = φ₀ v u := fun u v ↦ by
    dsimp [φ₀]; rw [mul_comm]
  have hφ₀_pos : ∀ {u v : ℝ}, u ∈ Set.Ioo Z₁ Z₂ → v ∈ Set.Ioo Z₁ Z₂ → u ≠ v → 0 < φ₀ u v :=
    fun hu hv huv ↦ Real.sqrt_pos.mpr (mul_pos (hf₀_pos hu hv huv) (hf₀_pos hv hu huv.symm))
  have hψ_pos : ∀ {u v : ℝ}, u ∈ Set.Ioo Z₁ Z₂ → v ∈ Set.Ioo Z₁ Z₂ → u ≠ v → 0 < ψ u v :=
    fun hu hv huv ↦ Real.sqrt_pos.mpr (mul_pos (hg₀_pos hu hv huv) (hh₀_pos hv hu huv.symm))
  have hfac_φψ : ∀ {a b x : ℝ}, a ∈ Set.Ioo Z₁ Z₂ → b ∈ Set.Ioo Z₁ Z₂ → a ≠ b →
      x ∈ Set.uIoo a b → Λ 1 a b (fun _ ↦ x) = φ₀ a b * ψ a x * ψ b x := by
    intro a b x ha hb hab hx
    have ha_pos : 0 < a := lt_trans hZ₁_pos ha.1
    have hb_pos : 0 < b := lt_trans hZ₁_pos hb.1
    have hx_Z : x ∈ Set.Ioo Z₁ Z₂ := uIoo_subset_Ioo_of_mem_Ioo ha hb hx
    have hax : a ≠ x := ne_left_of_mem_uIoo_aux hx
    have hbx : b ≠ x := (ne_right_of_mem_uIoo_aux hx).symm
    have hsym_eq : Λ 1 a b (fun _ ↦ x) = Λ 1 b a (fun _ ↦ x) := by
      simpa [Function.comp_def] using
        hSym.apply (n := 1) le_rfl ha_pos hb_pos hab (θ := fun _ ↦ x) (fun _ ↦ hx)
    have hnonneg : 0 ≤ Λ 1 a b (fun _ ↦ x) := hΛ.apply_nonneg ha_pos hb_pos hab (fun _ ↦ x)
    have h1 := hfac₀ ha hb hab hx
    have h2 := hfac₀ hb ha hab.symm (Set.uIoo_comm a b ▸ hx)
    have hff : 0 ≤ f₀ a b * f₀ b a :=
      mul_nonneg (hf₀_pos ha hb hab).le (hf₀_pos hb ha hab.symm).le
    have hgha : 0 ≤ g₀ a x * h₀ x a :=
      mul_nonneg (hg₀_pos ha hx_Z hax).le (hh₀_pos hx_Z ha hax.symm).le
    have hghb : 0 ≤ g₀ b x * h₀ x b :=
      mul_nonneg (hg₀_pos hb hx_Z hbx).le (hh₀_pos hx_Z hb hbx.symm).le
    calc
      Λ 1 a b (fun _ ↦ x)
          = Real.sqrt (Λ 1 a b (fun _ ↦ x) * Λ 1 b a (fun _ ↦ x)) := by
            rw [← hsym_eq, Real.sqrt_mul_self hnonneg]
      _ = Real.sqrt ((f₀ a b * f₀ b a) * (g₀ a x * h₀ x a) * (g₀ b x * h₀ x b)) := by
            rw [h1, h2]; congr 1; ring
      _ = φ₀ a b * ψ a x * ψ b x := by
            rw [Real.sqrt_mul (mul_nonneg hff hgha), Real.sqrt_mul hff]
  let c₁ : ℝ → ℝ := fun x ↦ ψ z₁ x / (siteMarginal Λ 2 ⟨0, by omega⟩ z₁ z₂ x * φ₀ z₂ x)
  let c₂ : ℝ → ℝ := fun y ↦ ψ z₂ y / (siteMarginal Λ 2 ⟨0, by omega⟩ z₂ z₁ y * φ₀ z₁ y)
  have hc₁_pos : ∀ {x : ℝ}, x ∈ Set.Ioo z₁ z₂ → 0 < c₁ x := fun {x} hx ↦ by
    have hx_Z := hIoo_sub hx
    have hx_u : x ∈ Set.uIoo z₁ z₂ := by rw [Set.uIoo_of_lt hzlt]; exact hx
    exact div_pos (hψ_pos hz₁_Z hx_Z hx.1.ne)
      (mul_pos (hM.siteMarginal_pos_of_mem_uIoo ⟨0, by omega⟩ hz₁ hz₂ hzlt.ne hx_u)
        (hφ₀_pos hz₂_Z hx_Z hx.2.ne'))
  have hc₂_pos : ∀ {x : ℝ}, x ∈ Set.Ioo z₁ z₂ → 0 < c₂ x := fun {x} hx ↦ by
    have hx_Z := hIoo_sub hx
    have hx_u : x ∈ Set.uIoo z₂ z₁ := by rw [Set.uIoo_of_gt hzlt]; exact hx
    exact div_pos (hψ_pos hz₂_Z hx_Z hx.2.ne')
      (mul_pos (hM.siteMarginal_pos_of_mem_uIoo ⟨0, by omega⟩ hz₂ hz₁ hzlt.ne' hx_u)
        (hφ₀_pos hz₁_Z hx_Z hx.1.ne))
  have hclaim_lt : ∀ {x y : ℝ}, x ∈ Set.Ioo z₁ z₂ → y ∈ Set.Ioo z₁ z₂ → x < y →
      c₁ x * ψ y x = c₂ y * ψ x y := by
    intro x y hx hy hxy
    have hx_Z := hIoo_sub hx
    have hy_Z := hIoo_sub hy
    have hy_u : y ∈ Set.uIoo z₁ z₂ := by rw [Set.uIoo_of_lt hzlt]; exact hy
    have hx_u : x ∈ Set.uIoo z₁ y := by rw [Set.uIoo_of_lt hy.1]; exact ⟨hx.1, hxy⟩
    have hy_xz₂ : y ∈ Set.uIoo x z₂ := by rw [Set.uIoo_of_lt hx.2]; exact ⟨hxy, hy.2⟩
    have hdiv := hM.siteMarginal_first_div_last_eq (k := 1) le_rfl hz₁ hz₂ hzlt.ne hy_u hx_u
    have hsym_last :
        siteMarginal Λ 2 ⟨1, by omega⟩ z₁ z₂ y = siteMarginal Λ 2 ⟨0, by omega⟩ z₂ z₁ y := by
      rw [hΛ.siteMarginal_symm hSym ⟨1, by omega⟩ hz₁ hz₂ hzlt.ne y]
      rfl
    have hfin0 : (⟨0, (le_rfl : 1 ≤ 1)⟩ : Fin 1) = 0 := rfl
    rw [hsym_last, hfin0, siteMarginal_one, siteMarginal_one,
      hfac_φψ hz₁_Z hy_Z hy.1.ne hx_u,
      hfac_φψ hx_Z hz₂_Z hx.2.ne hy_xz₂, hφ₀_symm x z₂] at hdiv
    have hM₁_pos : 0 < siteMarginal Λ 2 ⟨0, by omega⟩ z₁ z₂ x :=
      hM.siteMarginal_pos_of_mem_uIoo ⟨0, by omega⟩ hz₁ hz₂ hzlt.ne
        (by rw [Set.uIoo_of_lt hzlt]; exact hx)
    have hM₂_pos : 0 < siteMarginal Λ 2 ⟨0, by omega⟩ z₂ z₁ y :=
      hM.siteMarginal_pos_of_mem_uIoo ⟨0, by omega⟩ hz₂ hz₁ hzlt.ne'
        (by rw [Set.uIoo_of_gt hzlt]; exact hy)
    have hφ₁_pos : 0 < φ₀ z₁ y := hφ₀_pos hz₁_Z hy_Z hy.1.ne
    have hφ₂_pos : 0 < φ₀ z₂ x := hφ₀_pos hz₂_Z hx_Z hx.2.ne'
    have hψxy_pos : 0 < ψ x y := hψ_pos hx_Z hy_Z hxy.ne
    have hψz₂y_pos : 0 < ψ z₂ y := hψ_pos hz₂_Z hy_Z hy.2.ne'
    have hdenom_ne : φ₀ z₂ x * ψ x y * ψ z₂ y ≠ 0 :=
      mul_ne_zero (mul_ne_zero hφ₂_pos.ne' hψxy_pos.ne') hψz₂y_pos.ne'
    rw [div_eq_div_iff hM₂_pos.ne' hdenom_ne] at hdiv
    dsimp only [c₁, c₂]
    field_simp [hM₁_pos.ne', hM₂_pos.ne', hφ₁_pos.ne', hφ₂_pos.ne']
    linarith
  let Ψ₀ : ℝ → ℝ → ℝ := fun u v ↦ (if u < v then c₁ u else c₂ u) * ψ v u
  let γ₀ : ℝ → ℝ → ℝ := fun x a ↦ (if a < x then c₁ x else c₂ x)⁻¹ * ψ a x
  have hΨ₀_symm : ∀ {u v : ℝ}, u ∈ Set.Ioo z₁ z₂ → v ∈ Set.Ioo z₁ z₂ → u ≠ v →
      Ψ₀ u v = Ψ₀ v u := by
    intro u v hu hv huv
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hnot : ¬ v < u := not_lt_of_gt hlt
      simpa only [Ψ₀, hlt, hnot, ↓reduceIte] using hclaim_lt hu hv hlt
    · have hnot : ¬ u < v := not_lt_of_gt hgt
      simpa only [Ψ₀, hnot, hgt, ↓reduceIte] using (hclaim_lt hv hu hgt).symm
  let P : ℝ → ℝ → Prop := fun u v ↦ u ∈ Set.Ioo z₁ z₂ ∧ v ∈ Set.Ioo z₁ z₂ ∧ u ≠ v
  have hP_symm : ∀ {u v : ℝ}, P u v ↔ P v u := fun {u v} ↦
    ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨hv, hu, huv.symm⟩, fun ⟨hv, hu, hvu⟩ ↦ ⟨hu, hv, hvu.symm⟩⟩
  let f : ℝ → ℝ → ℝ := fun u v ↦ if P u v then φ₀ u v else 1
  let g : ℝ → ℝ → ℝ := fun u v ↦ if P u v then Ψ₀ u v else 1
  let h : ℝ → ℝ → ℝ := fun u v ↦ if P u v then γ₀ u v else 1
  have hf₀_m : Measurable (Function.uncurry f₀) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hfHat_m hfTilde_m
  have hg₀_m : Measurable (Function.uncurry g₀) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hgHat_m hgTilde_m
  have hh₀_m : Measurable (Function.uncurry h₀) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hhHat_m hhTilde_m
  have hφ₀_m : Measurable (Function.uncurry φ₀) :=
    Real.continuous_sqrt.measurable.comp (hf₀_m.mul (hf₀_m.comp measurable_swap))
  have hψ_m : Measurable (Function.uncurry ψ) :=
    Real.continuous_sqrt.measurable.comp (hg₀_m.mul (hh₀_m.comp measurable_swap))
  have hc₁_m : Measurable c₁ :=
    (hψ_m.comp (measurable_const.prodMk measurable_id)).div
      ((hΛ.measurable_siteMarginal_apply ⟨0, by omega⟩ z₁ z₂).mul
        (hφ₀_m.comp (measurable_const.prodMk measurable_id)))
  have hc₂_m : Measurable c₂ :=
    (hψ_m.comp (measurable_const.prodMk measurable_id)).div
      ((hΛ.measurable_siteMarginal_apply ⟨0, by omega⟩ z₂ z₁).mul
        (hφ₀_m.comp (measurable_const.prodMk measurable_id)))
  have hΨ₀_m : Measurable (Function.uncurry Ψ₀) :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hc₁_m.comp measurable_fst) (hc₂_m.comp measurable_fst)).mul (hψ_m.comp measurable_swap)
  have hγ₀_m : Measurable (Function.uncurry γ₀) :=
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (hc₁_m.comp measurable_fst) (hc₂_m.comp measurable_fst)).inv.mul
      (hψ_m.comp measurable_swap)
  have hP_m : MeasurableSet {p : ℝ × ℝ | P p.1 p.2} :=
    ((isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage continuous_snd).inter
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl)).measurableSet
  refine ⟨f, g, h,
    Measurable.ite hP_m hφ₀_m measurable_const,
    Measurable.ite hP_m hΨ₀_m measurable_const,
    Measurable.ite hP_m hγ₀_m measurable_const,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [f]
    split_ifs with h1 h2 h2
    · exact hφ₀_symm u v
    · exact absurd (hP_symm.mp h1) h2
    · exact absurd (hP_symm.mpr h2) h1
    · rfl
  · intro u v
    dsimp only [g]
    split_ifs with h1 h2 h2
    · exact hΨ₀_symm h1.1 h1.2.1 h1.2.2
    · exact absurd (hP_symm.mp h1) h2
    · exact absurd (hP_symm.mpr h2) h1
    · rfl
  · intro u v
    dsimp only [f]
    split_ifs with hP
    · exact hφ₀_pos (hIoo_sub hP.1) (hIoo_sub hP.2.1) hP.2.2
    · exact zero_lt_one
  · intro u v
    dsimp only [g]
    split_ifs with hP
    · dsimp only [Ψ₀]
      refine mul_pos ?_ (hψ_pos (hIoo_sub hP.2.1) (hIoo_sub hP.1) hP.2.2.symm)
      split_ifs
      · exact hc₁_pos hP.1
      · exact hc₂_pos hP.1
    · exact zero_lt_one
  · intro u v
    dsimp only [h]
    split_ifs with hP
    · dsimp only [γ₀]
      refine mul_pos (inv_pos.mpr ?_) (hψ_pos (hIoo_sub hP.2.1) (hIoo_sub hP.1) hP.2.2.symm)
      split_ifs
      · exact hc₁_pos hP.1
      · exact hc₂_pos hP.1
    · exact zero_lt_one
  · intro a b ha hb hab x
    by_cases hx : x ∈ Set.uIoo a b
    · have hx_I : x ∈ Set.Ioo z₁ z₂ := uIoo_subset_Ioo_of_mem_Ioo ha hb hx
      have hax : a ≠ x := ne_left_of_mem_uIoo_aux hx
      have hbx : b ≠ x := (ne_right_of_mem_uIoo_aux hx).symm
      have hPab : P a b := ⟨ha, hb, hab⟩
      have hPbx : P b x := ⟨hb, hx_I, hbx⟩
      have hPxa : P x a := ⟨hx_I, ha, hax.symm⟩
      rw [Set.indicator_of_mem hx]
      simp only [f, g, h, hPab, hPbx, hPxa, ↓reduceIte]
      rw [hΨ₀_symm hb hx_I hbx]
      dsimp only [Ψ₀, γ₀]
      have hiff : (x < b) ↔ (a < x) := (lt_left_iff_lt_right_of_mem_uIoo hx).symm
      have hc_pos : 0 < if a < x then c₁ x else c₂ x := by
        split_ifs
        · exact hc₁_pos hx_I
        · exact hc₂_pos hx_I
      rw [if_congr hiff rfl rfl, hfac_φψ (hIoo_sub ha) (hIoo_sub hb) hab hx]
      field_simp [hc_pos.ne']
    · rw [Set.indicator_of_notMem hx]
      exact hΛ.apply_eq_zero_of_notMem_uIoo (lt_trans hz₁ ha.1) (lt_trans hz₁ hb.1) hab ⟨0, hx⟩

end Papers.arxiv_2411_11425

end
