module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaStormPotential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit $T^{-1/3} / T^{-2/3}$ Step-Size Scaling Constructor for `FSPDA-STORM`

This module constructs explicit problem-dependent positive scaling constants and a finite horizon
threshold $T_0 \ge 1$ such that the $\mathcal{O}(T^{-1/3}) / \mathcal{O}(T^{-2/3})$ step-size and
Lyapunov-weight parameterization for `FSPDA-STORM` in `arXiv:2410.18774`
($a = n^{-1}$, $\alpha = \Theta(\bar{\sigma}^{-2/3} T^{-1/3})$,
$a_x = \Theta(\bar{\sigma}^{-4/3} T^{-2/3})$, $\eta = \Theta(n)$,
$\gamma, a_\lambda = \Theta(T^{-1/3})$, $\beta = \Theta(n^{-1} T^{-2/3})$,
$d_p = \Theta(T^{1/3})$, $e = \Theta(\bar{\sigma}^{2/3} T^{1/3})$,
$f_p, g_p = \Theta(n^{-1} T^{1/3})$) satisfies `IsFspdaStormStepRegime` for all $T \ge T_0$,
proved under standard Lean axioms.

## Main declarations
- `exists_isFspdaStormStepRegime_scaling`: explicit $(n, \bar{\sigma}, T)$ scaling constructor.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2410.18774`), Section 3
(lines 620–626) and Appendix D (`\label{eq:ss_choice_storm_start}`–`\label{eq:ss_choice_storm_end}`,
lines 1909–1917).
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace Papers.arxiv_2410_18774

private theorem exists_pos_le_list : ∀ l : List ℝ, (∀ u ∈ l, 0 < u) →
    ∃ x : ℝ, 0 < x ∧ ∀ u ∈ l, x ≤ u
  | [], _ => ⟨1, zero_lt_one, fun _ h ↦ nomatch h⟩
  | a :: t, h => by
    obtain ⟨x, hx, hle⟩ := exists_pos_le_list t (fun u hu ↦ h u (List.mem_cons_of_mem a hu))
    exact ⟨min a x, lt_min (h a List.mem_cons_self) hx, fun u hu ↦ by
      rcases List.mem_cons.mp hu with rfl | ht; · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle u ht)⟩

private theorem exists_ge_list : ∀ l : List ℝ, ∃ x : ℝ, ∀ u ∈ l, u ≤ x
  | [] => ⟨0, fun _ h ↦ nomatch h⟩
  | a :: t => by
    obtain ⟨x, hge⟩ := exists_ge_list t; exact ⟨max a x, fun u hu ↦ by
      rcases List.mem_cons.mp hu with rfl | ht; · exact le_max_left _ _
      · exact (hge u ht).trans (le_max_right _ _)⟩

private theorem mul_le_of_le_div {x p q : ℝ} (hp : 0 < p) (h : x ≤ q / p) : p * x ≤ q :=
  (mul_comm p x) ▸ (le_div_iff₀ hp).mp h
private theorem le_mul_of_div_le {x p q : ℝ} (hp : 0 < p) (h : q / p ≤ x) : q ≤ p * x :=
  (mul_comm p x) ▸ (div_le_iff₀ hp).mp h
private theorem mul_le_mul_pos {a b c d : ℝ} (h1 : a ≤ c) (h2 : b ≤ d)
    (ha : 0 ≤ a) (hd : 0 ≤ d) : a * b ≤ c * d :=
  (mul_le_mul_of_nonneg_left h2 ha).trans (mul_le_mul_of_nonneg_right h1 hd)
private theorem scale_prod_le {k x m y r : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) (hx : x ≤ m)
    (hm : 0 ≤ m) (hr : 2 * k * m * y ≤ r) : k * x * y ≤ r := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hk) hy
  have hnn : 0 ≤ k * m * y := mul_nonneg (mul_nonneg hk hm) hy; linarith only [h1, hr, hnn]

private theorem exists_calam_to_cd {n : ℕ} {M_ρ M_s ρ_min : ℝ}
    (hn : 0 < n) (hMρ : 1 ≤ M_ρ) (hMs : 1 ≤ M_s) (hρ : 0 < ρ_min) :
    ∃ c_alam c_γ c_η c_d : ℝ, 0 < c_alam ∧ c_alam ≤ 1 ∧ 0 < c_γ ∧ 0 < c_η ∧ 0 < c_d ∧
      c_γ = 5120 * M_s * c_alam ^ 2 / ρ_min ∧ c_η = 64 * c_γ ∧
      c_d = (28 * (8 + 32 * M_ρ) + 112) * c_η ∧ 8192 * M_ρ ^ 2 * c_γ ≤ ρ_min ∧
      48 * (n : ℝ) * c_η ≤ c_alam * ρ_min ∧ 24 * (n : ℝ) * c_d * c_γ ≤ c_alam := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hMρ_pos : 0 < M_ρ := by linarith only [hMρ]
  have hMs_pos : 0 < M_s := by linarith only [hMs]
  let K_d : ℝ := 28 * (8 + 32 * M_ρ) + 112
  have hKd1 : 1 ≤ K_d := by dsimp only [K_d]; linarith only [hMρ]
  have hKd : 0 < K_d := by linarith only [hKd1]
  obtain ⟨c_alam, hcalam, hle⟩ := exists_pos_le_list
    [1, ρ_min ^ 2 / (83886080 * M_s * M_ρ ^ 2), ρ_min ^ 2 / (32000000 * (n : ℝ) * M_s),
      ρ_min / (32000000 * (n : ℝ) * M_s * K_d)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl) <;> positivity)
  simp only [List.forall_mem_cons] at hle; rcases hle with ⟨h0, h1, h2, h3, _⟩
  have h1' := mul_le_of_le_div (by positivity) h1; have h2' := mul_le_of_le_div (by positivity) h2
  have h3' := mul_le_of_le_div (by positivity) h3
  let c_γ := 5120 * M_s * c_alam ^ 2 / ρ_min; let c_η := 64 * c_γ; let c_d := K_d * c_η
  have hcγ : 0 < c_γ := by positivity
  refine ⟨c_alam, c_γ, c_η, c_d, hcalam, h0, hcγ, by positivity, by positivity, rfl, rfl, rfl,
    ?_, ?_, ?_⟩
  · have hsq : c_alam ^ 2 ≤ c_alam := by nlinarith only [hcalam, h0]
    rw [show 8192 * M_ρ ^ 2 * c_γ = (41943040 * M_s * M_ρ ^ 2 * c_alam ^ 2) / ρ_min by
      dsimp only [c_γ]; ring, div_le_iff₀ hρ]
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 41943040 * M_s * M_ρ ^ 2)
    have hnn : 0 ≤ 41943040 * M_s * M_ρ ^ 2 * c_alam := by positivity
    linarith only [hm, h1', hnn, show ρ_min * ρ_min = ρ_min ^ 2 by ring]
  · rw [show 48 * (n : ℝ) * c_η = (15728640 * (n : ℝ) * M_s * c_alam ^ 2) / ρ_min by
      dsimp only [c_η, c_γ]; field_simp [hρ.ne']; ring, div_le_iff₀ hρ]
    have hm := mul_le_mul_of_nonneg_right h2' hcalam.le
    have hnn : 0 ≤ (n : ℝ) * M_s * c_alam ^ 2 := by positivity
    linarith only [hm, hnn,
      show 32000000 * (n : ℝ) * M_s * c_alam * c_alam =
        32000000 * ((n : ℝ) * M_s * c_alam ^ 2) by ring,
      show c_alam * ρ_min * ρ_min = ρ_min ^ 2 * c_alam by ring]
  · have hstep : 5120 * M_s * c_alam / ρ_min ≤ 1 / (6250 * (n : ℝ) * K_d) := by
      rw [div_le_div_iff₀ hρ (by positivity)]
      linarith only [h3', show 1 * ρ_min = ρ_min by ring,
        show 5120 * M_s * c_alam * (6250 * (n : ℝ) * K_d) =
          32000000 * (n : ℝ) * M_s * K_d * c_alam by ring]
    have h4 : c_γ ≤ c_alam / (6250 * (n : ℝ) * K_d) := by
      rw [show c_γ = (5120 * M_s * c_alam / ρ_min) * c_alam by dsimp only [c_γ]; ring]
      exact (mul_le_mul_of_nonneg_right hstep hcalam.le).trans_eq (by ring)
    have h5 : c_γ ≤ c_alam := h4.trans (div_le_self hcalam.le (by nlinarith only [hKd1, hn1]))
    have h6 : 24 * (n : ℝ) * 64 * K_d * c_γ ≤ c_alam := by
      have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 24 * (n : ℝ) * 64 * K_d)
      have hsimp : 24 * (n : ℝ) * 64 * K_d * (c_alam / (6250 * (n : ℝ) * K_d)) =
          (1536 / 6250) * c_alam := by field_simp [hn_pos.ne', hKd.ne']; ring
      linarith only [hmul, hsimp, hcalam]
    rw [show 24 * (n : ℝ) * c_d * c_γ = (24 * (n : ℝ) * 64 * K_d * c_γ) * c_γ by
      dsimp only [c_d, c_η]; ring]
    exact (mul_le_mul_pos h6 h5 (by positivity) hcalam.le).trans (by nlinarith only [hcalam, h0])

private theorem exists_ce_cbeta {M_L M_ρ ρ_min σ_p c_γ c_η c_d : ℝ}
    (hML : 0 < M_L) (hMρ : 0 < M_ρ) (hρ : 0 < ρ_min) (hσp : 0 < σ_p)
    (hcγ : 0 < c_γ) (hcη : 0 < c_η) (hcd : 0 < c_d) :
    ∃ c_e c_β : ℝ, 0 < c_e ∧ 0 < c_β ∧ 1792 * M_L * σ_p * c_e * c_η ≤ c_d ∧
      16384 * M_ρ * M_L * σ_p * c_e * c_γ ≤ ρ_min ∧ 2 * c_d * c_β ≤ c_γ ∧
      6144 * M_ρ * c_η * c_β ≤ c_γ * ρ_min ^ 2 ∧
      3072 * M_ρ * c_d * c_γ * c_β ≤ c_γ * ρ_min ∧
      1024 * M_ρ * c_d * c_β ≤ c_γ * ρ_min ∧ 1280 * c_d * c_β ≤ c_γ * ρ_min := by
  obtain ⟨c_e, hce, he⟩ := exists_pos_le_list
    [c_d / (1792 * M_L * σ_p * c_η), ρ_min / (16384 * M_ρ * M_L * σ_p * c_γ)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> positivity)
  obtain ⟨c_β, hcβ, hβ⟩ := exists_pos_le_list
    [c_γ / (2 * c_d), c_γ * ρ_min ^ 2 / (6144 * M_ρ * c_η),
      c_γ * ρ_min / (3072 * M_ρ * c_d * c_γ), c_γ * ρ_min / (1024 * M_ρ * c_d),
      c_γ * ρ_min / (1280 * c_d)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl | rfl) <;> positivity)
  simp only [List.forall_mem_cons] at he hβ
  rcases he with ⟨he1, he2, _⟩; rcases hβ with ⟨hβ1, hβ2, hβ3, hβ4, hβ5, _⟩
  exact ⟨c_e, c_β, hce, hcβ, (mul_le_of_le_div (by positivity) he1).trans_eq' (by ring),
    (mul_le_of_le_div (by positivity) he2).trans_eq' (by ring),
    mul_le_of_le_div (by positivity) hβ1, mul_le_of_le_div (by positivity) hβ2,
    mul_le_of_le_div (by positivity) hβ3, mul_le_of_le_div (by positivity) hβ4,
    mul_le_of_le_div (by positivity) hβ5⟩

private theorem exists_calpha {n : ℕ} {L M_L M_ρ ρ_min σ_p c_γ c_η c_d c_e c_β : ℝ}
    (hn : 0 < n) (hL : 0 ≤ L) (hML : 0 < M_L) (hMρ : 0 < M_ρ) (hρ : 0 < ρ_min)
    (hσp : 0 < σ_p) (hcγ : 0 < c_γ) (hcη : 0 < c_η) (hcd : 0 < c_d) (hce : 0 < c_e)
    (hcβ : 0 < c_β) :
    ∃ c_α : ℝ, 0 < c_α ∧ c_α ≤ σ_p ∧ 12 * L * c_α ≤ σ_p * c_γ * ρ_min ∧
      1024 * M_L * c_e * c_α ≤ 1 ∧ 1024 * M_ρ * c_α ≤ σ_p ∧
      512 * M_L * c_α ≤ σ_p * c_γ * ρ_min ∧
      1536 * M_L * c_d * c_α ≤ σ_p * c_η * c_γ * ρ_min ∧
      16384 * M_L ^ 2 * c_e * c_α ≤ c_γ * ρ_min ∧
      16384 * M_L * M_ρ * c_α ≤ σ_p * c_γ * ρ_min ∧
      224 * c_α ≤ σ_p * c_d * c_η * c_β * ρ_min ∧ 112 * c_γ * c_α ≤ σ_p * c_β * c_η ^ 2 ∧
      384 * (n : ℝ) * M_L * c_α ≤ σ_p * c_β * ρ_min ∧
      192 * (n : ℝ) * M_L * c_d * c_γ * c_α ≤ σ_p * c_η * c_β ∧
      24 * M_L * c_d * c_α ≤ σ_p * c_η := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨c_α, hcα, h⟩ := exists_pos_le_list
    [σ_p, σ_p * c_γ * ρ_min / (12 * (L + 1)), 1 / (1024 * M_L * c_e), σ_p / (1024 * M_ρ),
      σ_p * c_γ * ρ_min / (512 * M_L), σ_p * c_η * c_γ * ρ_min / (1536 * M_L * c_d),
      c_γ * ρ_min / (16384 * M_L ^ 2 * c_e), σ_p * c_γ * ρ_min / (16384 * M_L * M_ρ),
      σ_p * c_d * c_η * c_β * ρ_min / 224, σ_p * c_β * c_η ^ 2 / (112 * c_γ),
      σ_p * c_β * ρ_min / (384 * (n : ℝ) * M_L),
      σ_p * c_η * c_β / (192 * (n : ℝ) * M_L * c_d * c_γ), σ_p * c_η / (24 * M_L * c_d)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals positivity)
  simp only [List.forall_mem_cons] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
  have h1' := mul_le_of_le_div (by positivity) h1
  exact ⟨c_α, hcα, h0, by nlinarith only [h1', hcα],
    mul_le_of_le_div (by positivity) h2, mul_le_of_le_div (by positivity) h3,
    mul_le_of_le_div (by positivity) h4, mul_le_of_le_div (by positivity) h5,
    mul_le_of_le_div (by positivity) h6, mul_le_of_le_div (by positivity) h7,
    mul_le_of_le_div (by positivity) h8, mul_le_of_le_div (by positivity) h9,
    mul_le_of_le_div (by positivity) h10, mul_le_of_le_div (by positivity) h11,
    mul_le_of_le_div (by positivity) h12⟩

private theorem exists_cf_cax {n : ℕ} {M_L M_ρ ρ_min σ_p c_γ c_η c_d c_e c_α : ℝ}
    (hn : 0 < n) (hML : 0 < M_L) (hMρ : 0 < M_ρ) (hρ : 0 < ρ_min) (hσp : 0 < σ_p)
    (hcγ : 0 < c_γ) (hcη : 0 < c_η) (hcd : 0 < c_d) (hce : 0 < c_e) (hcα : 0 < c_α) :
    ∃ c_f c_ax : ℝ, 0 < c_f ∧ 1 ≤ c_ax ∧
      2048 * M_L * c_f * c_α ≤ σ_p ∧ 2048 * M_ρ * σ_p * c_f * c_γ ^ 2 ≤ c_α ∧
      65536 * M_L ^ 2 * c_f * c_α ^ 2 ≤ σ_p ^ 2 * c_γ * ρ_min ∧
      65536 * M_L * M_ρ * c_f * c_γ ≤ ρ_min ∧
      65536 * M_ρ ^ 2 * σ_p ^ 2 * c_f * c_γ ^ 3 ≤ c_α ^ 2 * ρ_min ∧
      7168 * M_L * c_f * c_η ≤ c_d ∧
      7168 * M_ρ * σ_p ^ 2 * c_f * c_η * c_γ ^ 2 ≤ c_d * c_α ^ 2 ∧
      128 * M_L * c_α ^ 2 ≤ c_ax ∧ 128 * M_ρ * σ_p ^ 2 * c_γ ^ 2 ≤ c_ax ∧
      4 * c_α ≤ c_e * c_ax ∧ 128 * c_α ^ 2 ≤ c_f * c_ax * c_γ * ρ_min ∧
      768 * c_d * c_α ^ 2 ≤ c_f * c_ax * c_η ∧ 128 * (n : ℝ) * c_d * c_α ^ 2 ≤ c_f * c_ax ∧
      512 * M_L * σ_p * c_e * c_α ^ 2 ≤ c_f * c_ax ∧
      512 * (1 + M_ρ) * c_α ^ 2 ≤ c_f * c_ax := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨c_f, hcf, hf⟩ := exists_pos_le_list
    [σ_p / (2048 * M_L * c_α), c_α / (2048 * M_ρ * σ_p * c_γ ^ 2),
      σ_p ^ 2 * c_γ * ρ_min / (65536 * M_L ^ 2 * c_α ^ 2),
      ρ_min / (65536 * M_L * M_ρ * c_γ),
      c_α ^ 2 * ρ_min / (65536 * M_ρ ^ 2 * σ_p ^ 2 * c_γ ^ 3), c_d / (7168 * M_L * c_η),
      c_d * c_α ^ 2 / (7168 * M_ρ * σ_p ^ 2 * c_η * c_γ ^ 2)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity)
  obtain ⟨c_ax, hax⟩ := exists_ge_list
    [1, 128 * M_L * c_α ^ 2, 128 * M_ρ * σ_p ^ 2 * c_γ ^ 2, 4 * c_α / c_e,
      128 * c_α ^ 2 / (c_f * c_γ * ρ_min), 768 * c_d * c_α ^ 2 / (c_f * c_η),
      128 * (n : ℝ) * c_d * c_α ^ 2 / c_f, 512 * M_L * σ_p * c_e * c_α ^ 2 / c_f,
      512 * (1 + M_ρ) * c_α ^ 2 / c_f]
  simp only [List.forall_mem_cons] at hf hax
  rcases hf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, _⟩
  rcases hax with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, _⟩
  exact ⟨c_f, c_ax, hcf, ha0, (mul_le_of_le_div (by positivity) hf1).trans_eq' (by ring),
    (mul_le_of_le_div (by positivity) hf2).trans_eq' (by ring),
    (mul_le_of_le_div (by positivity) hf3).trans_eq' (by ring),
    (mul_le_of_le_div (by positivity) hf4).trans_eq' (by ring),
    (mul_le_of_le_div (by positivity) hf5).trans_eq' (by ring),
    (mul_le_of_le_div (by positivity) hf6).trans_eq' (by ring),
    (mul_le_of_le_div (by positivity) hf7).trans_eq' (by ring), ha1, ha2, le_mul_of_div_le hce ha3,
    (le_mul_of_div_le (by positivity) ha4).trans_eq (by ring),
    (le_mul_of_div_le (by positivity) ha5).trans_eq (by ring), le_mul_of_div_le hcf ha6,
    le_mul_of_div_le hcf ha7, le_mul_of_div_le hcf ha8⟩

private theorem regime_part1_basic {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max σ_A M_L M_ρ M_s σ_p c_alam c_γ c_η c_d c_e c_β c_α c_f c_ax s :
      ℝ}
    (hn : 0 < n) (hL : 0 ≤ L) (hρ : 0 < ρ_min) (hρ_max : 0 < ρ_max) (hσ : 0 ≤ σ_A)
    (hLsL2 : L_s ^ 2 + L ^ 2 ≤ M_L) (hρ2 : ρ_max ^ 2 ≤ M_ρ)
    (hρsum : ρ_max ^ 2 + bar_ρ_max ^ 2 ≤ M_ρ) (hσ2 : σ_A ^ 2 ≤ M_s) (hσp : 0 < σ_p)
    (hcalam : 0 < c_alam) (hcγ : 0 < c_γ) (hcη : 0 < c_η) (hcd : 0 < c_d) (hce : 0 < c_e)
    (hcβ : 0 < c_β) (hcα : 0 < c_α) (hcf : 0 < c_f) (hcax1 : 1 ≤ c_ax) (hs2 : 2 ≤ s)
    (h_step : 12 * L * c_α ≤ σ_p * c_γ * ρ_min) (h_dom : 2 * c_d * c_β ≤ c_γ)
    (h_axL : 128 * M_L * c_α ^ 2 ≤ c_ax) (h_axρ : 128 * M_ρ * σ_p ^ 2 * c_γ ^ 2 ≤ c_ax)
    (h_F1 : 1024 * M_L * c_e * c_α ≤ 1) (h_F2 : 1024 * M_ρ * c_α ≤ σ_p)
    (h_F3 : 2048 * M_L * c_f * c_α ≤ σ_p) (h_F4 : 2048 * M_ρ * σ_p * c_f * c_γ ^ 2 ≤ c_α)
    (hs_γρ : 4 * c_γ * ρ_min ≤ s) (hs_γmax : 2 * c_γ * M_ρ ≤ s * ρ_min)
    (hs_β : c_β / (n : ℝ) ≤ s) (hs_αη : c_α / (σ_p * c_η * (n : ℝ)) ≤ s)
    (hs_ηβ : 12 * c_η * c_β ≤ s) (hs_Lα : 2 * L * c_α / σ_p ≤ s) (hs_4α : 4 * c_α / σ_p ≤ s)
    (hs_ax : c_ax / σ_p ^ 2 ≤ s) (hs_alam : c_alam * (1 + σ_A) ≤ s)
    (hs_8ax : 8 * c_ax * M_s * c_γ / σ_p ≤ s)
    (hc_lo : (c_d * s) * (c_γ / s) / (4 * (c_β / ((n : ℝ) * s ^ 2))) ≤
      ((c_d * s) * ((c_γ / s) + (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) -
        2 * (n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (c_γ / s) * (1 - (c_γ / s) * ρ_min / 4) /
          (1 - (c_γ / s) * ρ_min)) /
      (2 * (c_β / ((n : ℝ) * s ^ 2)))) :
    let a := (n : ℝ)⁻¹; let γ := c_γ / s; let α := c_α / (σ_p * s); let a_lam := c_alam / s
    let η := c_η * (n : ℝ); let β := c_β / ((n : ℝ) * s ^ 2); let a_x := c_ax / (σ_p ^ 2 * s ^ 2)
    let d_p := c_d * s; let e := c_e * σ_p * s; let f_p := c_f * s / (n : ℝ)
    let g_p := s / (n : ℝ); let b := a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min))
    let c := (d_p * (γ + η * β) - 2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) / (2 * β)
    β ≤ 1 ∧ α ≤ η ∧ η * β ≤ 1 / 12 ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧ γ * ρ_min < 1 ∧ a_x ≤ 1 ∧
    a_lam ≤ 1 ∧ a_lam * σ_A ≤ 1 ∧ d_p ^ 2 ≤ 4 * a * (b * ρ_max⁻¹ + c) ∧ 2 * L * α ≤ 1 ∧
    α ≤ 1 / Real.sqrt 12 ∧ Real.sqrt 32 * L * α ≤ γ * ρ_min * Real.sqrt (1 - γ * ρ_min) ∧
    64 * (L ^ 2 + L_s ^ 2) * α ^ 2 ≤ a_x ∧
    γ ≤ Real.sqrt (a_x / (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2))) ∧
    8 * Real.sqrt a_x * σ_A ^ 2 * γ ≤ 1 ∧ 512 * (L_s ^ 2 + L ^ 2) * e * α ≤ 1 ∧
    512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ≤ 1 ∧
    1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * f_p * α ≤ 1 ∧
    1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * f_p * γ ^ 2 ≤ α := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := by linarith only [hs2]
  have hs_sq : s ≤ s ^ 2 := by nlinarith only [hs2]
  have hcax : 0 < c_ax := by linarith only [hcax1]
  have hML_nn : 0 ≤ M_L := (add_nonneg (sq_nonneg L_s) (sq_nonneg L)).trans hLsL2
  have hMρ_nn : 0 ≤ M_ρ := (sq_nonneg ρ_max).trans hρ2
  have hMs_nn : 0 ≤ M_s := (sq_nonneg σ_A).trans hσ2
  have hγρ : (c_γ / s) * ρ_min ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith only [hs_γρ]
  have h1r : 0 < 1 - (c_γ / s) * ρ_min := by linarith only [hγρ]
  have h1r4 : 0 < 1 - (c_γ / s) * ρ_min / 4 := by linarith only [hγρ]
  have hβ_le : c_β ≤ (n : ℝ) * s ^ 2 :=
    ((div_le_iff₀ hn_pos).mp hs_β).trans
      ((mul_le_mul_of_nonneg_right hs_sq hn_pos.le).trans_eq (mul_comm _ _))
  have hα_η : c_α ≤ (σ_p * s) * (c_η * (n : ℝ)) :=
    ((div_le_iff₀ (by positivity)).mp hs_αη).trans_eq (by ring)
  have hηβ_le : 12 * (c_η * c_β) ≤ s ^ 2 := by linarith only [hs_ηβ, hs_sq]
  have hax_le_sq : c_ax ≤ σ_p ^ 2 * s ^ 2 :=
    ((div_le_iff₀ (sq_pos_of_pos hσp)).mp hs_ax).trans
      ((mul_le_mul_of_nonneg_right hs_sq (sq_nonneg σ_p)).trans_eq (mul_comm _ _))
  have hLα_le : 2 * L * c_α ≤ σ_p * s :=
    ((div_le_iff₀ hσp).mp hs_Lα).trans_eq (mul_comm _ _)
  have h4α_le : 4 * c_α ≤ σ_p * s :=
    ((div_le_iff₀ hσp).mp hs_4α).trans_eq (mul_comm _ _)
  refine ⟨by rw [div_le_one (by positivity)]; exact hβ_le,
    by rw [div_le_iff₀ (mul_pos hσp hs)]; exact hα_η.trans_eq (by ring),
    by rw [show (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2)) = (c_η * c_β) / s ^ 2 by
           field_simp [hn_pos.ne'], div_le_iff₀ (sq_pos_of_pos hs)]; linarith only [hηβ_le],
    by rw [div_le_div_iff₀ hs (sq_pos_of_pos hρ_max)]
       have hnn : 0 ≤ c_γ * M_ρ := by positivity
       linarith only [mul_le_mul_of_nonneg_left hρ2 hcγ.le, hs_γmax, hnn],
    by linarith only [hγρ],
    by rw [div_le_one (by positivity)]; exact hax_le_sq,
    by rw [div_le_one hs]; nlinarith only [hs_alam, hcalam, hσ],
    by rw [div_mul_eq_mul_div, div_le_one hs]; nlinarith only [hs_alam, hcalam], ?_,
    by rw [mul_div_assoc', div_le_one (mul_pos hσp hs)]; exact hLα_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have h5 : c_d ^ 2 ≤ c_d * c_γ / c_β := by
      rw [le_div_iff₀ hcβ]; have hnn : 0 ≤ c_d * c_d * c_β := by positivity
      linarith only [mul_le_mul_of_nonneg_left h_dom hcd.le, hnn]
    have h3 : (c_d * s) ^ 2 ≤
        4 * (n : ℝ)⁻¹ * ((c_d * s) * (c_γ / s) / (4 * (c_β / ((n : ℝ) * s ^ 2)))) := by
      rw [show 4 * (n : ℝ)⁻¹ * ((c_d * s) * (c_γ / s) / (4 * (c_β / ((n : ℝ) * s ^ 2)))) =
        (c_d * c_γ / c_β) * s ^ 2 by field_simp [hs.ne', hcβ.ne', hn_pos.ne'], mul_pow]
      exact mul_le_mul_of_nonneg_right h5 (sq_nonneg s)
    have hnn : 0 ≤ 4 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (1 - (c_γ / s) * ρ_min / 4) /
        ((c_β / ((n : ℝ) * s ^ 2)) * (1 - (c_γ / s) * ρ_min)) * ρ_max⁻¹) := by positivity
    linarith only [h3.trans (mul_le_mul_of_nonneg_left hc_lo (by positivity)), hnn]
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ :
      Real.sqrt 12 ≤ 4) (div_pos hcα (mul_pos hσp hs)).le).trans
      (by rw [div_mul_eq_mul_div, div_le_one (mul_pos hσp hs)]; linarith only [h4α_le])
  · have h32 : Real.sqrt 32 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1r2 : 1 / 2 ≤ Real.sqrt (1 - (c_γ / s) * ρ_min) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)) ▸ Real.sqrt_le_sqrt (by linarith only [hγρ])
    have hmain : 6 * L * (c_α / (σ_p * s)) ≤ (c_γ / s) * ρ_min * (1 / 2) := by
      field_simp [hs.ne', hσp.ne']; linarith only [h_step]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hL)
      (div_pos hcα (mul_pos hσp hs)).le).trans
      (hmain.trans (mul_le_mul_of_nonneg_left h1r2 (by positivity)))
  · rw [div_pow, mul_pow, mul_div_assoc',
      div_le_div_iff_of_pos_right (mul_pos (sq_pos_of_pos hσp) (sq_pos_of_pos hs)),
      add_comm (L ^ 2)]
    exact scale_prod_le (by norm_num) (sq_nonneg c_α) hLsL2 hML_nn (by linarith only [h_axL])
  · rw [← Real.sqrt_sq (div_pos hcγ hs).le]; refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by positivity : 0 < 64 * (ρ_max ^ 2 + bar_ρ_max ^ 2)), div_pow,
      div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hs),
      show (c_ax / (σ_p ^ 2 * s ^ 2)) * s ^ 2 = c_ax / σ_p ^ 2 by field_simp [hs.ne'],
      le_div_iff₀ (sq_pos_of_pos hσp),
      show c_γ ^ 2 * (64 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * σ_p ^ 2 =
        64 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (σ_p ^ 2 * c_γ ^ 2) by ring]
    exact scale_prod_le (by norm_num) (by positivity) hρsum hMρ_nn
      (by convert h_axρ using 1; ring)
  · have hax_le : Real.sqrt (c_ax / (σ_p ^ 2 * s ^ 2)) ≤ c_ax / (σ_p * s) := by
      rw [Real.sqrt_div hcax.le, show σ_p ^ 2 * s ^ 2 = (σ_p * s) ^ 2 by ring,
        Real.sqrt_sq (mul_pos hσp hs).le]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hcax.le, by nlinarith only [hcax1]⟩)
        (mul_pos hσp hs).le
    have h8_le : 8 * c_ax * M_s * c_γ ≤ σ_p * s ^ 2 :=
      (((div_le_iff₀ hσp).mp hs_8ax).trans_eq (mul_comm _ _)).trans
        (mul_le_mul_of_nonneg_left hs_sq hσp.le)
    have hstep : 8 * (c_ax / (σ_p * s)) * M_s * (c_γ / s) ≤ 1 := by
      rw [show 8 * (c_ax / (σ_p * s)) * M_s * (c_γ / s) =
        (8 * c_ax * M_s * c_γ) / (σ_p * s ^ 2) by ring, div_le_one (by positivity)]
      exact h8_le
    have h1 := mul_le_mul_pos (mul_le_mul_of_nonneg_left hax_le (by norm_num : (0 : ℝ) ≤ 8))
      hσ2 (by positivity) hMs_nn
    exact (mul_le_mul_of_nonneg_right h1 (div_pos hcγ hs).le).trans hstep
  · rw [show 512 * (L_s ^ 2 + L ^ 2) * (c_e * σ_p * s) * (c_α / (σ_p * s)) =
      512 * (L_s ^ 2 + L ^ 2) * (c_e * c_α) by field_simp [hs.ne', hσp.ne']]
    exact scale_prod_le (by norm_num) (by positivity) hLsL2 hML_nn (by convert h_F1 using 1; ring)
  · rw [show 512 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (s / (n : ℝ)) * (c_α / (σ_p * s)) =
      (512 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * c_α) / σ_p by field_simp [hs.ne', hn_pos.ne'],
      div_le_one hσp]
    exact scale_prod_le (by norm_num) hcα.le hρsum hMρ_nn (by convert h_F2 using 1; ring)
  · rw [show 1024 * (n : ℝ) * (L_s ^ 2 + L ^ 2) * (c_f * s / (n : ℝ)) * (c_α / (σ_p * s)) =
      (1024 * (L_s ^ 2 + L ^ 2) * (c_f * c_α)) / σ_p by field_simp [hs.ne', hn_pos.ne'],
      div_le_one hσp]
    exact scale_prod_le (by norm_num) (by positivity) hLsL2 hML_nn (by convert h_F3 using 1; ring)
  · rw [show 1024 * (n : ℝ) * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (c_f * s / (n : ℝ)) * (c_γ / s) ^ 2 =
      (1024 * (ρ_max ^ 2 + bar_ρ_max ^ 2) * (c_f * c_γ ^ 2)) / s by field_simp [hs.ne', hn_pos.ne'],
      div_le_div_iff₀ hs (mul_pos hσp hs)]
    have hmul := scale_prod_le (by norm_num : (0 : ℝ) ≤ 1024) (by positivity) hρsum hMρ_nn
      (by convert h_F4 using 1; ring : 2 * 1024 * M_ρ * (σ_p * (c_f * c_γ ^ 2)) ≤ c_α)
    exact (mul_le_mul_of_nonneg_right hmul hs.le).trans_eq' (by ring)

private theorem regime_part2_x {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max σ_A M_L M_ρ M_s σ_p c_alam c_γ c_η c_d c_e c_β c_α c_f c_ax s b
      c : ℝ}
    (hn : 0 < n) (hρ : 0 < ρ_min) (hML1 : 1 ≤ M_L) (hL2 : L ^ 2 ≤ M_L)
    (hLsL2 : L_s ^ 2 + L ^ 2 ≤ M_L) (hρ2 : ρ_max ^ 2 ≤ M_ρ)
    (hρsum : ρ_max ^ 2 + bar_ρ_max ^ 2 ≤ M_ρ) (hσ2 : σ_A ^ 2 ≤ M_s) (hσp : 0 < σ_p)
    (hcalam : 0 < c_alam) (hcγ : 0 < c_γ) (hcη : 0 < c_η) (hcd : 0 < c_d) (hce : 0 < c_e)
    (hcβ : 0 < c_β) (hcα : 0 < c_α) (hcα_le : c_α ≤ σ_p) (hcf : 0 < c_f) (hs2 : 2 ≤ s)
    (hcγ_eq : c_γ = 5120 * M_s * c_alam ^ 2 / ρ_min)
    (hb_up : b * (c_β / ((n : ℝ) * s ^ 2)) ≤ 2 * c_η)
    (hc_up : c * (c_β / ((n : ℝ) * s ^ 2)) ≤ (c_d * s) * (c_γ / s))
    (h_hx1 : 512 * M_L * c_α ≤ σ_p * c_γ * ρ_min)
    (h_hx2 : 6144 * M_ρ * c_η * c_β ≤ c_γ * ρ_min ^ 2)
    (h_hx3 : 3072 * M_ρ * c_d * c_γ * c_β ≤ c_γ * ρ_min)
    (h_hx4 : 1536 * M_L * c_d * c_α ≤ σ_p * c_η * c_γ * ρ_min)
    (h_hx6 : 1024 * M_ρ * c_d * c_β ≤ c_γ * ρ_min) (h_hx7 : 1280 * c_d * c_β ≤ c_γ * ρ_min)
    (h_hx8 : 16384 * M_L ^ 2 * c_e * c_α ≤ c_γ * ρ_min)
    (h_hx9 : 16384 * M_L * M_ρ * c_α ≤ σ_p * c_γ * ρ_min)
    (h_hx10 : 16384 * M_ρ * M_L * σ_p * c_e * c_γ ≤ ρ_min) (h_hx11 : 8192 * M_ρ ^ 2 * c_γ ≤ ρ_min)
    (hs_hx12 : 5120 * M_s * c_f * c_γ * c_ax ^ 2 ≤ s * σ_p ^ 2 * c_α ^ 2 * ρ_min)
    (h_hx13 : 65536 * M_L ^ 2 * c_f * c_α ^ 2 ≤ σ_p ^ 2 * c_γ * ρ_min)
    (h_hx14 : 65536 * M_L * M_ρ * c_f * c_γ ≤ ρ_min)
    (h_hx16 : 65536 * M_ρ ^ 2 * σ_p ^ 2 * c_f * c_γ ^ 3 ≤ c_α ^ 2 * ρ_min) :
    let a := (n : ℝ)⁻¹; let γ := c_γ / s; let α := c_α / (σ_p * s); let a_lam := c_alam / s
    let η := c_η * (n : ℝ); let β := c_β / ((n : ℝ) * s ^ 2); let a_x := c_ax / (σ_p ^ 2 * s ^ 2)
    let d_p := c_d * s; let e := c_e * σ_p * s; let f_p := c_f * s / (n : ℝ)
    let g_p := s / (n : ℝ)
    256 * L ^ 2 * α ≤ a * γ * ρ_min * (n : ℝ) ∧ 1536 * ρ_max ^ 2 * b * β ^ 2 ≤ a * γ * ρ_min ^ 2 ∧
    1536 * ρ_max ^ 2 * c * β ^ 2 ≤ a * γ * ρ_min ∧ 768 * L ^ 2 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧
    640 * d_p * α ^ 2 ≤ a * η * γ * ρ_min ∧ 512 * ρ_max ^ 2 * d_p * β ≤ a * γ * ρ_min ∧
    640 * d_p * β ≤ a * γ * ρ_min ∧
    8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ a * γ * ρ_min * (n : ℝ) ∧
    8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * α ^ 2 ≤ a * γ * ρ_min ∧
    8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * e * γ ≤ a * ρ_min * (n : ℝ) ∧
    8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * g_p * γ ≤ a * ρ_min ∧
    5120 * σ_A ^ 2 * f_p * γ * a_x ^ 2 ≤ a * α ^ 2 * ρ_min ∧
    32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * α ^ 2 ≤ a * γ * ρ_min ∧
    32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ≤ a * ρ_min ∧
    32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * f_p * γ ≤ a * ρ_min ∧
    32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * γ ^ 3 ≤ a * α ^ 2 * ρ_min ∧
    2560 * σ_A ^ 2 * g_p * a_lam ^ 2 ≤ a * γ * ρ_min := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := by linarith only [hs2]
  have hs1 : 1 ≤ s := by linarith only [hs2]
  have hs_sq : s ≤ s ^ 2 := by nlinarith only [hs2]
  have hcα_sq : c_α ^ 2 ≤ σ_p * c_α := by nlinarith only [hcα, hcα_le]
  have hML : 0 ≤ M_L := by linarith only [hML1]
  have hMρ : 0 ≤ M_ρ := (sq_nonneg ρ_max).trans hρ2
  have hL2_prod : L ^ 2 * (L_s ^ 2 + L ^ 2) ≤ M_L ^ 2 :=
    (mul_le_mul_pos hL2 hLsL2 (sq_nonneg L) hML).trans_eq (sq M_L).symm
  have hLρ_prod : L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) ≤ M_L * M_ρ :=
    mul_le_mul_pos hL2 (by linarith only [hρsum]) (sq_nonneg L) hMρ
  have hρL_prod : ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) ≤ M_ρ * M_L :=
    mul_le_mul_pos hρ2 hLsL2 (sq_nonneg ρ_max) hML
  have hρρ_prod : ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) ≤ M_ρ ^ 2 :=
    (mul_le_mul_pos hρ2 (by linarith only [hρsum]) (sq_nonneg ρ_max) hMρ).trans_eq (sq M_ρ).symm
  refine ⟨by rw [show 256 * L ^ 2 * (c_α / (σ_p * s)) = (256 * L ^ 2 * c_α) / (σ_p * s) by ring,
               show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min * (n : ℝ) = (σ_p * c_γ * ρ_min) / (σ_p * s) by
                 field_simp [hn_pos.ne', hσp.ne', hs.ne'],
               div_le_div_iff_of_pos_right (mul_pos hσp hs)]
             exact scale_prod_le (by norm_num) hcα.le hL2 hML (by convert h_hx1 using 1; ring),
    ?_, ?_,
    by rw [show 768 * L ^ 2 * (c_d * s) * (c_α / (σ_p * s)) ^ 2 =
             (768 * (L ^ 2 * c_α ^ 2) * c_d) / (σ_p ^ 2 * s) by field_simp [hs.ne', hσp.ne'],
           show (n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (c_γ / s) * ρ_min =
             (σ_p ^ 2 * c_η * c_γ * ρ_min) / (σ_p ^ 2 * s) by
               field_simp [hn_pos.ne', hσp.ne', hs.ne'],
           div_le_div_iff_of_pos_right (mul_pos (sq_pos_of_pos hσp) hs)]
       exact scale_prod_le (by norm_num) hcd.le (mul_le_mul_pos hL2 hcα_sq (sq_nonneg L)
         (mul_pos hσp hcα).le) (by positivity)
         (by convert mul_le_mul_of_nonneg_right h_hx4 hσp.le using 1 <;> ring),
    by field_simp [hs.ne', hσp.ne', hn_pos.ne']
       have h640 := mul_le_mul_of_nonneg_left hcα_sq (by positivity : 0 ≤ 640 * c_d)
       have h1536 := mul_le_mul_of_nonneg_right h_hx4 hσp.le
       nlinarith only [h640, h1536, hML1, mul_pos (mul_pos hcd hcα) hσp],
    by rw [show 512 * ρ_max ^ 2 * (c_d * s) * (c_β / ((n : ℝ) * s ^ 2)) =
             (512 * ρ_max ^ 2 * (c_d * c_β)) / ((n : ℝ) * s) by field_simp [hs.ne', hn_pos.ne'],
           show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min = (c_γ * ρ_min) / ((n : ℝ) * s) by ring,
           div_le_div_iff_of_pos_right (mul_pos hn_pos hs)]
       exact scale_prod_le (by norm_num) (by positivity) hρ2 hMρ (by convert h_hx6 using 1; ring),
    by field_simp [hs.ne', hn_pos.ne']
       have hnn : 0 ≤ c_d * c_β := by positivity
       linarith only [h_hx7, hnn],
    ?_, ?_, ?_,
    by rw [show 8192 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * (s / (n : ℝ)) * (c_γ / s) =
         (8192 * (ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2)) * c_γ) / (n : ℝ) by
           field_simp [hs.ne', hn_pos.ne'],
         show (n : ℝ)⁻¹ * ρ_min = ρ_min / (n : ℝ) by ring, div_le_div_iff_of_pos_right hn_pos]
       linarith only [mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_left hρρ_prod (by norm_num : (0 : ℝ) ≤ 8192)) hcγ.le, h_hx11],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : 1536 * ρ_max ^ 2 * b * (c_β / ((n : ℝ) * s ^ 2)) ^ 2 ≤
        (3072 * M_ρ * c_η * c_β) / ((n : ℝ) * s ^ 2) := by
      rw [show 1536 * ρ_max ^ 2 * b * (c_β / ((n : ℝ) * s ^ 2)) ^ 2 =
        (1536 * ρ_max ^ 2) * (b * (c_β / ((n : ℝ) * s ^ 2))) * (c_β / ((n : ℝ) * s ^ 2)) by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_pos (mul_le_mul_of_nonneg_left hρ2
        (by norm_num)) hb_up (by positivity) (by positivity)) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hs.ne']; ring)
    refine h2.trans ?_
    rw [show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min ^ 2 = (c_γ * ρ_min ^ 2 * s) / ((n : ℝ) * s ^ 2) by
        field_simp [hn_pos.ne', hs.ne'],
      div_le_div_iff_of_pos_right (mul_pos hn_pos (sq_pos_of_pos hs))]
    linarith only [h_hx2, le_mul_of_one_le_right (by positivity : 0 ≤ c_γ * ρ_min ^ 2) hs1,
      show (0 : ℝ) ≤ M_ρ * c_η * c_β by positivity]
  · have h2 : 1536 * ρ_max ^ 2 * c * (c_β / ((n : ℝ) * s ^ 2)) ^ 2 ≤
        (1536 * M_ρ * c_d * c_γ * c_β) / ((n : ℝ) * s ^ 2) := by
      rw [show 1536 * ρ_max ^ 2 * c * (c_β / ((n : ℝ) * s ^ 2)) ^ 2 =
        (1536 * ρ_max ^ 2) * (c * (c_β / ((n : ℝ) * s ^ 2))) * (c_β / ((n : ℝ) * s ^ 2)) by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_pos (mul_le_mul_of_nonneg_left hρ2
        (by norm_num)) hc_up (by positivity) (by positivity)) (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hs.ne'])
    refine h2.trans ?_
    rw [show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min = (c_γ * ρ_min * s) / ((n : ℝ) * s ^ 2) by
        field_simp [hn_pos.ne', hs.ne'],
      div_le_div_iff_of_pos_right (mul_pos hn_pos (sq_pos_of_pos hs))]
    linarith only [h_hx3, le_mul_of_one_le_right (by positivity : 0 ≤ c_γ * ρ_min) hs1,
      show (0 : ℝ) ≤ M_ρ * c_d * c_γ * c_β by positivity]
  · rw [show 8192 * L ^ 2 * (L_s ^ 2 + L ^ 2) * (c_e * σ_p * s) * (c_α / (σ_p * s)) ^ 2 =
        (8192 * ((L ^ 2 * (L_s ^ 2 + L ^ 2)) * c_α ^ 2) * c_e) / (σ_p * s) by
          field_simp [hs.ne', hσp.ne'],
      show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min * (n : ℝ) = (σ_p * c_γ * ρ_min) / (σ_p * s) by
        field_simp [hn_pos.ne', hσp.ne', hs.ne'],
      div_le_div_iff_of_pos_right (mul_pos hσp hs)]
    exact scale_prod_le (by norm_num) hce.le
      (mul_le_mul_pos hL2_prod hcα_sq (mul_nonneg (sq_nonneg L) (by positivity))
        (mul_pos hσp hcα).le) (by positivity)
      (by convert mul_le_mul_of_nonneg_right h_hx8 hσp.le using 1 <;> ring)
  · rw [show 8192 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * (s / (n : ℝ)) *
          (c_α / (σ_p * s)) ^ 2 =
        (8192 * ((L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2)) * c_α ^ 2) * 1) /
          ((n : ℝ) * σ_p ^ 2 * s) by field_simp [hs.ne', hσp.ne', hn_pos.ne'],
      show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min = (σ_p ^ 2 * c_γ * ρ_min) / ((n : ℝ) * σ_p ^ 2 * s) by
        field_simp [hn_pos.ne', hσp.ne', hs.ne'],
      div_le_div_iff_of_pos_right (by positivity)]
    exact scale_prod_le (by norm_num) zero_le_one
      (mul_le_mul_pos hLρ_prod hcα_sq (mul_nonneg (sq_nonneg L) (by positivity))
        (mul_pos hσp hcα).le) (by positivity)
      (by convert mul_le_mul_of_nonneg_right h_hx9 hσp.le using 1 <;> ring)
  · rw [show 8192 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * (c_e * σ_p * s) * (c_γ / s) =
        8192 * (ρ_max ^ 2 * (L_s ^ 2 + L ^ 2)) * (σ_p * c_e * c_γ) by field_simp [hs.ne'],
      show (n : ℝ)⁻¹ * ρ_min * (n : ℝ) = ρ_min by field_simp [hn_pos.ne']]
    exact scale_prod_le (by norm_num) (by positivity) hρL_prod (mul_nonneg hMρ hML)
      (by convert h_hx10 using 1; ring)
  · rw [show 5120 * σ_A ^ 2 * (c_f * s / (n : ℝ)) * (c_γ / s) *
          (c_ax / (σ_p ^ 2 * s ^ 2)) ^ 2 =
        (5120 * σ_A ^ 2 * c_f * c_γ * c_ax ^ 2) / ((n : ℝ) * σ_p ^ 4 * s ^ 4) by
          field_simp [hs.ne', hσp.ne', hn_pos.ne'],
      show (n : ℝ)⁻¹ * (c_α / (σ_p * s)) ^ 2 * ρ_min =
        (s ^ 2 * σ_p ^ 2 * c_α ^ 2 * ρ_min) / ((n : ℝ) * σ_p ^ 4 * s ^ 4) by
          field_simp [hn_pos.ne', hσp.ne', hs.ne'],
      div_le_div_iff_of_pos_right (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσ2 (by norm_num : (0 : ℝ) ≤ 5120)) hcf.le) hcγ.le)
      (sq_nonneg c_ax)
    linarith only [h1, hs_hx12,
      mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ σ_p ^ 2 * c_α ^ 2 * ρ_min)]
  · rw [show 32768 * L ^ 2 * (L_s ^ 2 + L ^ 2) * (c_f * s / (n : ℝ)) * (c_α / (σ_p * s)) ^ 2 =
        (32768 * (L ^ 2 * (L_s ^ 2 + L ^ 2)) * (c_f * c_α ^ 2)) / ((n : ℝ) * σ_p ^ 2 * s) by
          field_simp [hs.ne', hσp.ne', hn_pos.ne'],
      show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min = (σ_p ^ 2 * c_γ * ρ_min) / ((n : ℝ) * σ_p ^ 2 * s) by
        field_simp [hn_pos.ne', hσp.ne', hs.ne'],
      div_le_div_iff_of_pos_right (by positivity)]
    exact scale_prod_le (by norm_num) (by positivity) hL2_prod (sq_nonneg M_L)
      (by convert h_hx13 using 1; ring)
  · rw [show 32768 * L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * (c_f * s / (n : ℝ)) * (c_γ / s) =
        (32768 * (L ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2)) * (c_f * c_γ)) / (n : ℝ) by
          field_simp [hs.ne', hn_pos.ne'],
      show (n : ℝ)⁻¹ * ρ_min = ρ_min / (n : ℝ) by ring, div_le_div_iff_of_pos_right hn_pos]
    exact scale_prod_le (by norm_num) (by positivity) hLρ_prod (mul_nonneg hML hMρ)
      (by convert h_hx14 using 1; ring)
  · rw [show 32768 * ρ_max ^ 2 * (L_s ^ 2 + L ^ 2) * (c_f * s / (n : ℝ)) * (c_γ / s) =
        (32768 * (ρ_max ^ 2 * (L_s ^ 2 + L ^ 2)) * (c_f * c_γ)) / (n : ℝ) by
          field_simp [hs.ne', hn_pos.ne'],
      show (n : ℝ)⁻¹ * ρ_min = ρ_min / (n : ℝ) by ring, div_le_div_iff_of_pos_right hn_pos]
    exact scale_prod_le (by norm_num) (by positivity) hρL_prod (mul_nonneg hMρ hML)
      (by convert h_hx14 using 1; ring)
  · rw [show 32768 * ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * (c_f * s / (n : ℝ)) *
          (c_γ / s) ^ 3 =
        (32768 * (ρ_max ^ 2 * (bar_ρ_max ^ 2 + ρ_max ^ 2)) * (σ_p ^ 2 * c_f * c_γ ^ 3)) /
          ((n : ℝ) * σ_p ^ 2 * s ^ 2) by field_simp [hs.ne', hσp.ne', hn_pos.ne'],
      show (n : ℝ)⁻¹ * (c_α / (σ_p * s)) ^ 2 * ρ_min =
        (c_α ^ 2 * ρ_min) / ((n : ℝ) * σ_p ^ 2 * s ^ 2) by
          field_simp [hn_pos.ne', hσp.ne', hs.ne'],
      div_le_div_iff_of_pos_right (by positivity)]
    exact scale_prod_le (by norm_num) (by positivity) hρρ_prod (sq_nonneg M_ρ)
      (by convert h_hx16 using 1; ring)
  · rw [show 2560 * σ_A ^ 2 * (s / (n : ℝ)) * (c_alam / s) ^ 2 =
        (2560 * σ_A ^ 2 * c_alam ^ 2) / ((n : ℝ) * s) by field_simp [hs.ne', hn_pos.ne'],
      show (n : ℝ)⁻¹ * (c_γ / s) * ρ_min = (c_γ * ρ_min) / ((n : ℝ) * s) by ring,
      div_le_div_iff_of_pos_right (mul_pos hn_pos hs)]
    have hdef : c_γ * ρ_min = 5120 * M_s * c_alam ^ 2 := by rw [hcγ_eq]; field_simp [hρ.ne']
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2
      (by norm_num : (0 : ℝ) ≤ 2560)) (sq_nonneg c_alam), hdef,
      mul_nonneg ((sq_nonneg σ_A).trans hσ2) (sq_nonneg c_alam)]

private theorem regime_part3_vm {n : ℕ}
    {L L_s ρ_min ρ_max bar_ρ_max σ_A M_L M_ρ M_s σ_p c_alam c_γ c_η c_d c_e c_β c_α c_f c_ax s b
      c : ℝ}
    (hn : 0 < n) (hρ : 0 < ρ_min) (hML : 0 < M_L) (hL2 : L ^ 2 ≤ M_L)
    (hLsL2 : L_s ^ 2 + L ^ 2 ≤ M_L) (hρsum : ρ_max ^ 2 + bar_ρ_max ^ 2 ≤ M_ρ) (hσ2 : σ_A ^ 2 ≤ M_s)
    (hσp : 0 < σ_p) (hcγ : 0 < c_γ) (hcη : 0 < c_η) (hcd : 0 < c_d) (hce : 0 < c_e)
    (hcβ : 0 < c_β) (hcα : 0 < c_α) (hcα_le : c_α ≤ σ_p) (hcf : 0 < c_f) (hcax : 0 < c_ax)
    (hs2 : 2 ≤ s) (hcη_eq : c_η = 64 * c_γ) (hcd_eq : c_d = (28 * (8 + 32 * M_ρ) + 112) * c_η)
    (hs_γρ : 4 * c_γ * ρ_min ≤ s) (hb_up : b * (c_β / ((n : ℝ) * s ^ 2)) ≤ 2 * c_η)
    (hc_up : c * (c_β / ((n : ℝ) * s ^ 2)) ≤ (c_d * s) * (c_γ / s))
    (hs_hv2β : 112 ≤ s * c_d * (n : ℝ) * ρ_min)
    (h_hv2 : 224 * c_α ≤ σ_p * c_d * c_η * c_β * ρ_min)
    (h_hv3 : 112 * c_γ * c_α ≤ σ_p * c_β * c_η ^ 2) (h_hv4 : 1792 * M_L * σ_p * c_e * c_η ≤ c_d)
    (hs_hv6 : 448 * M_s * c_f * c_ax ^ 2 * c_η * c_γ ^ 2 ≤ s * σ_p ^ 2 * c_d * c_α ^ 2)
    (h_hv7 : 7168 * M_L * c_f * c_η ≤ c_d)
    (h_hv8 : 7168 * M_ρ * σ_p ^ 2 * c_f * c_η * c_γ ^ 2 ≤ c_d * c_α ^ 2)
    (h_dmbar : 4 * c_α ≤ c_e * c_ax) (h_dmx1 : 128 * c_α ^ 2 ≤ c_f * c_ax * c_γ * ρ_min)
    (h_dmx2 : 768 * c_d * c_α ^ 2 ≤ c_f * c_ax * c_η)
    (h_dmx3 : 128 * (n : ℝ) * c_d * c_α ^ 2 ≤ c_f * c_ax)
    (hs_dmx4 : 256 * c_d * c_α ^ 2 * c_β ≤ s * c_f * c_ax)
    (hs_dmx5 : 256 * c_d * c_α ^ 4 ≤ s * σ_p ^ 2 * c_f * c_ax * c_η)
    (h_dmx6 : 512 * M_L * σ_p * c_e * c_α ^ 2 ≤ c_f * c_ax)
    (h_dmx7 : 512 * (1 + M_ρ) * c_α ^ 2 ≤ c_f * c_ax)
    (h_hdml1 : 48 * (n : ℝ) * c_η ≤ c_alam * ρ_min) (h_hdml2 : 24 * (n : ℝ) * c_d * c_γ ≤ c_alam)
    (hs_dml3 : 3 * c_d * c_β ≤ s * c_alam)
    (h_hm1 : 384 * (n : ℝ) * M_L * c_α ≤ σ_p * c_β * ρ_min)
    (h_hm2 : 192 * (n : ℝ) * M_L * c_d * c_γ * c_α ≤ σ_p * c_η * c_β)
    (h_hm3 : 24 * M_L * c_d * c_α ≤ σ_p * c_η) :
    let a := (n : ℝ)⁻¹; let γ := c_γ / s; let α := c_α / (σ_p * s); let a_lam := c_alam / s
    let η := c_η * (n : ℝ); let β := c_β / ((n : ℝ) * s ^ 2); let a_x := c_ax / (σ_p ^ 2 * s ^ 2)
    let d_p := c_d * s; let e := c_e * σ_p * s; let f_p := c_f * s / (n : ℝ)
    let g_p := s / (n : ℝ)
    28 * a * η ≤ d_p * (1 - γ * ρ_min) * (1 - γ * ρ_min / 2) ∧
    28 * b * (β + α / η) ≤ d_p * η * ρ_min ∧ 28 * c * (β + α / η) ≤ d_p * η ∧
    896 * (L_s ^ 2 + L ^ 2) * e * η ≤ d_p * (n : ℝ) ∧
    28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * g_p * η ≤ d_p ∧
    448 * σ_A ^ 2 * f_p * a_x ^ 2 * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
    3584 * (L_s ^ 2 + L ^ 2) * f_p * η ≤ d_p ∧
    3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * f_p * η * γ ^ 2 ≤ d_p * α ^ 2 ∧
    2 * α ≤ e * a_x ∧ 64 * a * α ^ 2 ≤ f_p * a_x * γ * ρ_min ∧
    384 * d_p * α ^ 2 ≤ f_p * a_x * η ∧ 64 * d_p * α ^ 2 ≤ f_p * a_x ∧
    256 * d_p * α ^ 2 * β ≤ f_p * a_x ∧ 256 * d_p * α ^ 4 ≤ f_p * a_x * η ∧
    256 * (L_s ^ 2 + L ^ 2) * e * α ^ 2 ≤ f_p * a_x * (n : ℝ) ∧
    256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * g_p * α ^ 2 ≤ f_p * a_x ∧
    24 * b * β ≤ g_p * a_lam * ρ_min ∧ 24 * c * β ≤ g_p * a_lam ∧ 3 * d_p * β ≤ g_p * a_lam ∧
    96 * (n : ℝ) * L ^ 2 * b * α ^ 2 ≤ η * ρ_min ∧ 96 * (n : ℝ) * L ^ 2 * c * α ^ 2 ≤ η ∧
    12 * (n : ℝ) * L ^ 2 * d_p * α ≤ η := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs : 0 < s := by linarith only [hs2]
  have hs_sq : s ≤ s ^ 2 := by nlinarith only [hs2]
  have hs_4 : s ≤ s ^ 4 := by nlinarith only [hs2, hs_sq]
  have hcα_sq : c_α ^ 2 ≤ σ_p * c_α := by nlinarith only [hcα, hcα_le]
  have hβ_pos : 0 < c_β / ((n : ℝ) * s ^ 2) := by positivity
  have hγρ : (c_γ / s) * ρ_min ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith only [hs_γρ]
  have hMρ_nn : 0 ≤ M_ρ := (add_nonneg (sq_nonneg ρ_max) (sq_nonneg bar_ρ_max)).trans hρsum
  have haη_le_d : 112 * c_η ≤ c_d * s := by
    have hnn : 0 ≤ 28 * (8 + 32 * M_ρ) * c_η := by positivity
    have h1 : 112 * c_η ≤ c_d := by
      rw [hcd_eq]; linarith only [hnn, show (28 * (8 + 32 * M_ρ) + 112) * c_η =
        28 * (8 + 32 * M_ρ) * c_η + 112 * c_η by ring]
    exact h1.trans (by nlinarith only [hs2, hcd])
  refine ⟨by have h1 : 1 / 2 ≤ (1 - (c_γ / s) * ρ_min) * (1 - (c_γ / s) * ρ_min / 2) := by
               nlinarith only [hγρ, mul_pos (div_pos hcγ hs) hρ]
             rw [show 28 * (n : ℝ)⁻¹ * (c_η * (n : ℝ)) = 28 * c_η by field_simp [hn_pos.ne']]
             linarith only [haη_le_d, mul_le_mul_of_nonneg_left h1 (mul_pos hcd hs).le, hcη],
    ?_, ?_,
    by rw [show 896 * (L_s ^ 2 + L ^ 2) * (c_e * σ_p * s) * (c_η * (n : ℝ)) =
         896 * (L_s ^ 2 + L ^ 2) * (σ_p * c_e * c_η * s * (n : ℝ)) by ring]
       exact scale_prod_le (by norm_num) (by positivity) hLsL2 hML.le
         (by convert mul_le_mul_of_nonneg_right h_hv4 (mul_pos hs hn_pos).le using 1 <;> ring),
    ?_, ?_,
    by rw [show 3584 * (L_s ^ 2 + L ^ 2) * (c_f * s / (n : ℝ)) * (c_η * (n : ℝ)) =
         3584 * (L_s ^ 2 + L ^ 2) * (c_f * c_η * s) by field_simp [hn_pos.ne']]
       exact scale_prod_le (by norm_num) (by positivity) hLsL2 hML.le
         (by convert mul_le_mul_of_nonneg_right h_hv7 hs.le using 1; ring),
    ?_,
    by field_simp [hs.ne', hσp.ne']; linarith only [h_dmbar, hcα],
    by field_simp [hs.ne', hσp.ne', hn_pos.ne']
       linarith only [h_dmx1, show (0 : ℝ) ≤ c_α ^ 2 by positivity],
    by field_simp [hs.ne', hσp.ne', hn_pos.ne']
       linarith only [h_dmx2, show (0 : ℝ) ≤ c_d * c_α ^ 2 by positivity],
    by field_simp [hs.ne', hσp.ne', hn_pos.ne']
       linarith only [h_dmx3, show (0 : ℝ) ≤ (n : ℝ) * c_d * c_α ^ 2 by positivity],
    by field_simp [hs.ne', hσp.ne', hn_pos.ne']
       linarith only [hs_dmx4, mul_le_mul_of_nonneg_left hs_sq (mul_pos hcf hcax).le],
    by field_simp [hs.ne', hσp.ne', hn_pos.ne']
       linarith only [hs_dmx5,
         mul_le_mul_of_nonneg_left hs_sq (mul_pos (mul_pos (sq_pos_of_pos hσp) hcf)
           (mul_pos hcax hcη)).le],
    by rw [show 256 * (L_s ^ 2 + L ^ 2) * (c_e * σ_p * s) * (c_α / (σ_p * s)) ^ 2 =
         (256 * (L_s ^ 2 + L ^ 2) * (σ_p * c_e * c_α ^ 2)) / (σ_p ^ 2 * s) by
           field_simp [hs.ne', hσp.ne'],
         show (c_f * s / (n : ℝ)) * (c_ax / (σ_p ^ 2 * s ^ 2)) * (n : ℝ) =
           (c_f * c_ax) / (σ_p ^ 2 * s) by field_simp [hs.ne', hn_pos.ne'],
         div_le_div_iff_of_pos_right (mul_pos (sq_pos_of_pos hσp) hs)]
       exact scale_prod_le (by norm_num) (by positivity) hLsL2 hML.le
         (by convert h_dmx6 using 1; ring),
    by rw [show 256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * (s / (n : ℝ)) *
           (c_α / (σ_p * s)) ^ 2 =
         (256 * (1 + ρ_max ^ 2 + bar_ρ_max ^ 2) * c_α ^ 2) / ((n : ℝ) * σ_p ^ 2 * s) by
           field_simp [hs.ne', hσp.ne', hn_pos.ne'],
         show (c_f * s / (n : ℝ)) * (c_ax / (σ_p ^ 2 * s ^ 2)) =
           (c_f * c_ax) / ((n : ℝ) * σ_p ^ 2 * s) by field_simp [hs.ne', hn_pos.ne'],
         div_le_div_iff_of_pos_right (by positivity)]
       exact scale_prod_le (by norm_num) (sq_nonneg c_α)
         (by linarith only [hρsum] : 1 + ρ_max ^ 2 + bar_ρ_max ^ 2 ≤ 1 + M_ρ)
         (by linarith only [hMρ_nn]) (by convert h_dmx7 using 1; ring),
    by rw [show (s / (n : ℝ)) * (c_alam / s) * ρ_min = c_alam * ρ_min / (n : ℝ) by
         field_simp [hs.ne']]
       have hdiv : 48 * c_η ≤ c_alam * ρ_min / (n : ℝ) := by
         rw [le_div_iff₀ hn_pos]; linarith only [h_hdml1]
       linarith only [mul_le_mul_of_nonneg_left hb_up (by norm_num : (0 : ℝ) ≤ 24), hdiv],
    by rw [show (s / (n : ℝ)) * (c_alam / s) = c_alam / (n : ℝ) by field_simp [hs.ne']]
       rw [show (c_d * s) * (c_γ / s) = c_d * c_γ by field_simp [hs.ne']] at hc_up
       have hdiv : 24 * c_d * c_γ ≤ c_alam / (n : ℝ) := by
         rw [le_div_iff₀ hn_pos]; linarith only [h_hdml2]
       linarith only [mul_le_mul_of_nonneg_left hc_up (by norm_num : (0 : ℝ) ≤ 24), hdiv],
    by field_simp [hs.ne', hn_pos.ne']; exact hs_dml3, ?_, ?_,
    by rw [show 12 * (n : ℝ) * L ^ 2 * (c_d * s) * (c_α / (σ_p * s)) =
         (12 * L ^ 2 * (c_d * c_α * (n : ℝ))) / σ_p by field_simp [hs.ne'],
         show (c_η * (n : ℝ)) = (σ_p * c_η * (n : ℝ)) / σ_p by field_simp [hσp.ne'],
         div_le_div_iff_of_pos_right hσp]
       exact scale_prod_le (by positivity) (by positivity) hL2 hML.le
         (by convert mul_le_mul_of_nonneg_right h_hm3 hn_pos.le using 1; ring)⟩
  · have h1 : 28 * b * (c_β / ((n : ℝ) * s ^ 2)) ≤
        (c_d * s) * (c_η * (n : ℝ)) * ρ_min / 2 := by
      have hm := mul_le_mul_of_nonneg_right hs_hv2β hcη.le
      linarith only [mul_le_mul_of_nonneg_left hb_up (by norm_num : (0 : ℝ) ≤ 28), hm,
        show s * c_d * (n : ℝ) * ρ_min * c_η = (c_d * s) * (c_η * (n : ℝ)) * ρ_min by ring]
    have h2 : 28 * b * ((c_α / (σ_p * s)) / (c_η * (n : ℝ))) ≤
        (c_d * s) * (c_η * (n : ℝ)) * ρ_min / 2 := by
      have h5 : 28 * b * ((c_α / (σ_p * s)) / (c_η * (n : ℝ))) ≤
          (56 * c_α / (σ_p * c_β)) * s := by
        rw [show 28 * b * ((c_α / (σ_p * s)) / (c_η * (n : ℝ))) =
          28 * (b * (c_β / ((n : ℝ) * s ^ 2))) *
            ((c_α / (σ_p * s)) / ((c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2)))) by
              field_simp [hβ_pos.ne', hcη.ne', hn_pos.ne']]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_up (by norm_num))
          (by positivity)).trans_eq (by
            field_simp [hs.ne', hσp.ne', hcη.ne', hcβ.ne', hn_pos.ne']
            ring)
      have h7 : 56 * c_α / (σ_p * c_β) ≤ c_d * c_η * (n : ℝ) * ρ_min / 2 := by
        rw [div_le_iff₀ (mul_pos hσp hcβ)]
        have h_base : 112 * c_α ≤ σ_p * c_d * c_η * c_β * ρ_min := by linarith only [h_hv2, hcα]
        have h_prod := mul_le_mul_of_nonneg_left hn1
          (by positivity : 0 ≤ σ_p * c_d * c_η * c_β * ρ_min)
        linarith only [h_base, h_prod,
          show c_d * c_η * (n : ℝ) * ρ_min / 2 * (σ_p * c_β) =
            (σ_p * c_d * c_η * c_β * ρ_min * (n : ℝ)) / 2 by ring]
      exact h5.trans (by nlinarith only [h7, hs])
    linarith only [h1, h2, show 28 * b * (c_β / ((n : ℝ) * s ^ 2) +
      c_α / (σ_p * s) / (c_η * (n : ℝ))) = 28 * b * (c_β / ((n : ℝ) * s ^ 2)) +
      28 * b * (c_α / (σ_p * s) / (c_η * (n : ℝ))) by ring]
  · have h1 : 28 * c * (c_β / ((n : ℝ) * s ^ 2)) ≤ (c_d * s) * (c_η * (n : ℝ)) / 2 := by
      have h2 : 28 * ((c_d * s) * (c_γ / s)) ≤ (c_d * s) * (c_η * (n : ℝ)) / 2 := by
        rw [hcη_eq]; field_simp [hs.ne']
        nlinarith only [hs2, hn1, hcd, hcγ]
      linarith only [mul_le_mul_of_nonneg_left hc_up (by norm_num : (0 : ℝ) ≤ 28), h2]
    have h2 : 28 * c * ((c_α / (σ_p * s)) / (c_η * (n : ℝ))) ≤
        (c_d * s) * (c_η * (n : ℝ)) / 2 := by
      have h5 : 28 * c * ((c_α / (σ_p * s)) / (c_η * (n : ℝ))) ≤
          (28 * c_d * c_γ * c_α / (σ_p * c_η * c_β)) * s := by
        rw [show 28 * c * ((c_α / (σ_p * s)) / (c_η * (n : ℝ))) =
          28 * (c * (c_β / ((n : ℝ) * s ^ 2))) *
            ((c_α / (σ_p * s)) / ((c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2)))) by
              field_simp [hβ_pos.ne', hcη.ne', hn_pos.ne']]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_up (by norm_num))
          (by positivity)).trans_eq (by
            field_simp [hs.ne', hσp.ne', hcη.ne', hcβ.ne', hn_pos.ne'])
      have h7 : 28 * c_d * c_γ * c_α / (σ_p * c_η * c_β) ≤ c_d * c_η * (n : ℝ) / 2 := by
        rw [div_le_iff₀ (mul_pos (mul_pos hσp hcη) hcβ)]
        have hmul := mul_le_mul_of_nonneg_left h_hv3 hcd.le
        have hnn : 0 ≤ σ_p * c_d * c_η ^ 2 * c_β := by positivity
        nlinarith only [hmul, hn1, hnn, show c_d * c_η * (n : ℝ) / 2 * (σ_p * c_η * c_β) =
          (σ_p * c_d * c_η ^ 2 * c_β / 2) * (n : ℝ) by ring]
      exact h5.trans (by nlinarith only [h7, hs])
    linarith only [h1, h2, show 28 * c * (c_β / ((n : ℝ) * s ^ 2) +
      c_α / (σ_p * s) / (c_η * (n : ℝ))) = 28 * c * (c_β / ((n : ℝ) * s ^ 2)) +
      28 * c * (c_α / (σ_p * s) / (c_η * (n : ℝ))) by ring]
  · have h1 : 28 * (8 + 32 * M_ρ) * c_η ≤ c_d := by
      rw [hcd_eq]; linarith only [show (0 : ℝ) ≤ 112 * c_η by positivity,
        show (28 * (8 + 32 * M_ρ) + 112) * c_η = 28 * (8 + 32 * M_ρ) * c_η + 112 * c_η by ring]
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hρsum] :
      28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) ≤ 28 * (8 + 32 * M_ρ)) (mul_pos hs hcη).le
    rw [show 28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * (s / (n : ℝ)) * (c_η * (n : ℝ)) =
      28 * (8 + 32 * (ρ_max ^ 2 + bar_ρ_max ^ 2)) * (s * c_η) by field_simp [hn_pos.ne']]
    linarith only [h2, mul_le_mul_of_nonneg_right h1 hs.le]
  · rw [show 448 * σ_A ^ 2 * (c_f * s / (n : ℝ)) * (c_ax / (σ_p ^ 2 * s ^ 2)) ^ 2 *
          (c_η * (n : ℝ)) * (c_γ / s) ^ 2 =
        (448 * σ_A ^ 2 * c_f * c_ax ^ 2 * c_η * c_γ ^ 2) / (σ_p ^ 4 * s ^ 5) by
          field_simp [hs.ne', hσp.ne', hn_pos.ne'],
      show (c_d * s) * (c_α / (σ_p * s)) ^ 2 =
        (s ^ 4 * (σ_p ^ 2 * c_d * c_α ^ 2)) / (σ_p ^ 4 * s ^ 5) by
          field_simp [hs.ne', hσp.ne'],
      div_le_div_iff_of_pos_right (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ2 (by norm_num : (0 : ℝ) ≤ 448))
        hcf.le) (sq_nonneg c_ax)) hcη.le) (sq_nonneg c_γ)
    linarith only [h1, hs_hv6,
      mul_le_mul_of_nonneg_left hs_4 (by positivity : 0 ≤ σ_p ^ 2 * c_d * c_α ^ 2)]
  · rw [show 3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * (c_f * s / (n : ℝ)) * (c_η * (n : ℝ)) *
          (c_γ / s) ^ 2 =
        (3584 * (bar_ρ_max ^ 2 + ρ_max ^ 2) * (σ_p ^ 2 * c_f * c_η * c_γ ^ 2)) / (σ_p ^ 2 * s) by
          field_simp [hs.ne', hσp.ne', hn_pos.ne'],
      show (c_d * s) * (c_α / (σ_p * s)) ^ 2 = (c_d * c_α ^ 2) / (σ_p ^ 2 * s) by
        field_simp [hs.ne', hσp.ne'],
      div_le_div_iff_of_pos_right (mul_pos (sq_pos_of_pos hσp) hs)]
    exact scale_prod_le (by norm_num) (by positivity)
      (by linarith only [hρsum] : bar_ρ_max ^ 2 + ρ_max ^ 2 ≤ M_ρ) hMρ_nn
      (by convert h_hv8 using 1; ring)
  · have h3 : 96 * (n : ℝ) * L ^ 2 * b * (c_α / (σ_p * s)) ^ 2 ≤
        (192 * (n : ℝ) ^ 2 * M_L * c_η) * (c_α ^ 2 / (σ_p ^ 2 * c_β)) := by
      rw [show 96 * (n : ℝ) * L ^ 2 * b * (c_α / (σ_p * s)) ^ 2 =
        (96 * (n : ℝ) ^ 2 * L ^ 2) * (b * (c_β / ((n : ℝ) * s ^ 2))) *
          (c_α ^ 2 / (σ_p ^ 2 * c_β)) by
            field_simp [hβ_pos.ne', hs.ne', hσp.ne', hcβ.ne', hn_pos.ne']]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_pos
        (mul_le_mul_of_nonneg_left hL2 (by positivity)) hb_up (by positivity) (by positivity))
        (by positivity)).trans_eq (by ring)
    refine h3.trans ?_; rw [mul_div_assoc', div_le_iff₀ (mul_pos (sq_pos_of_pos hσp) hcβ)]
    have h1 := mul_le_mul_of_nonneg_left hcα_sq (by positivity : 0 ≤ 192 * (n : ℝ) ^ 2 * M_L * c_η)
    have h2 := mul_le_mul_of_nonneg_right h_hm1 (by positivity : 0 ≤ (n : ℝ) * c_η * σ_p)
    linarith only [h1, h2, show 192 * (n : ℝ) ^ 2 * M_L * c_η * (σ_p * c_α) =
      (192 * (n : ℝ) * M_L * c_α) * ((n : ℝ) * c_η * σ_p) by ring,
      show 384 * (n : ℝ) * M_L * c_α * ((n : ℝ) * c_η * σ_p) =
        2 * (192 * (n : ℝ) ^ 2 * M_L * c_η * (σ_p * c_α)) by ring,
      show σ_p * c_β * ρ_min * ((n : ℝ) * c_η * σ_p) =
        (c_η * (n : ℝ)) * ρ_min * (σ_p ^ 2 * c_β) by ring,
      show (0 : ℝ) ≤ (n : ℝ) ^ 2 * M_L * c_η * σ_p * c_α by positivity]
  · have h3 : 96 * (n : ℝ) * L ^ 2 * c * (c_α / (σ_p * s)) ^ 2 ≤
        (96 * (n : ℝ) ^ 2 * M_L * c_d * c_γ) * (c_α ^ 2 / (σ_p ^ 2 * c_β)) := by
      rw [show 96 * (n : ℝ) * L ^ 2 * c * (c_α / (σ_p * s)) ^ 2 =
        (96 * (n : ℝ) ^ 2 * L ^ 2) * (c * (c_β / ((n : ℝ) * s ^ 2))) *
          (c_α ^ 2 / (σ_p ^ 2 * c_β)) by
            field_simp [hβ_pos.ne', hs.ne', hσp.ne', hcβ.ne', hn_pos.ne']]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_pos
        (mul_le_mul_of_nonneg_left hL2 (by positivity)) hc_up (by positivity) (by positivity))
        (by positivity)).trans_eq (by field_simp [hs.ne'])
    refine h3.trans ?_; rw [mul_div_assoc', div_le_iff₀ (mul_pos (sq_pos_of_pos hσp) hcβ)]
    have h1 := mul_le_mul_of_nonneg_left hcα_sq
      (by positivity : 0 ≤ 96 * (n : ℝ) ^ 2 * M_L * c_d * c_γ)
    have h2 := mul_le_mul_of_nonneg_right h_hm2 (by positivity : 0 ≤ (n : ℝ) * σ_p)
    linarith only [h1, h2, show 96 * (n : ℝ) ^ 2 * M_L * c_d * c_γ * (σ_p * c_α) =
      (96 * (n : ℝ) * M_L * c_d * c_γ * c_α) * ((n : ℝ) * σ_p) by ring,
      show 192 * (n : ℝ) * M_L * c_d * c_γ * c_α * ((n : ℝ) * σ_p) =
        2 * (96 * (n : ℝ) ^ 2 * M_L * c_d * c_γ * (σ_p * c_α)) by ring,
      show σ_p * c_η * c_β * ((n : ℝ) * σ_p) = (c_η * (n : ℝ)) * (σ_p ^ 2 * c_β) by ring,
      show (0 : ℝ) ≤ (n : ℝ) ^ 2 * M_L * c_d * c_γ * σ_p * c_α by positivity]

/-- Explicit $\mathcal{O}(T^{-1/3}) / \mathcal{O}(T^{-2/3})$ scaling constructor for `FSPDA-STORM`:
given `0 < n`, `0 ≤ L`, `0 < ρ_min ≤ ρ_max`, `0 ≤ σ_A`, `0 < sbar`, and `L_s bar_ρ_max : ℝ`, there
exist positive scaling constants and a horizon threshold `T₀ ≥ 1` such that for all `T ≥ T₀`,
setting $s = T^{1/3}$ and scaling $a = n^{-1}$,
$\alpha = c_\alpha / (\bar{\sigma}^{2/3} s)$, $a_x = c_{ax} / (\bar{\sigma}^{4/3} s^2)$,
$\eta = c_\eta n$, $\gamma = c_\gamma / s$, $\beta = c_\beta / (n s^2)$,
$a_\lambda = c_{a_\lambda} / s$, $d_p = c_d s$, $e = c_e \bar{\sigma}^{2/3} s$,
$f_p = c_f s / n$, $g_p = c_g s / n$, and $b, c$ by cross-term cancellation satisfies
`IsFspdaStormStepRegime`. -/
theorem exists_isFspdaStormStepRegime_scaling
    {n : ℕ} {L L_s ρ_min ρ_max bar_ρ_max σ_A sbar : ℝ}
    (hn : 0 < n) (hL : 0 ≤ L) (hρ_min : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max) (hσ_A : 0 ≤ σ_A)
    (hsbar : 0 < sbar) :
    ∃ (c_γ c_α c_alam c_η c_β c_ax c_d c_e c_f c_g : ℝ) (T₀ : ℕ),
      0 < c_γ ∧ 0 < c_α ∧ 0 < c_alam ∧ 0 < c_η ∧ 0 < c_β ∧ 0 < c_ax ∧
      0 < c_d ∧ 0 < c_e ∧ 0 < c_f ∧ 0 < c_g ∧ 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T →
        let s : ℝ := (T : ℝ) ^ (1 / 3 : ℝ)
        let a : ℝ := (n : ℝ)⁻¹
        let γ := c_γ / s
        let α := c_α / (sbar ^ (2 / 3 : ℝ) * s)
        let a_lam := c_alam / s
        let η := c_η * (n : ℝ)
        let β := c_β / ((n : ℝ) * s ^ 2)
        let a_x := c_ax / (sbar ^ (4 / 3 : ℝ) * s ^ 2)
        let d_p := c_d * s
        let e := c_e * sbar ^ (2 / 3 : ℝ) * s
        let f_p := c_f * s / (n : ℝ)
        let g_p := c_g * s / (n : ℝ)
        let b := a * η * (1 - γ * ρ_min / 4) / (β * (1 - γ * ρ_min))
        let c := (d_p * (γ + η * β) - 2 * a * η * γ * (1 - γ * ρ_min / 4) / (1 - γ * ρ_min)) /
          (2 * β)
        IsFspdaStormStepRegime n L L_s ρ_min ρ_max bar_ρ_max σ_A
          a b c d_p e f_p g_p α β η γ a_x a_lam := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hρ_max := hρ_min.trans_le hρ_le
  let σ_p : ℝ := sbar ^ (2 / 3 : ℝ)
  have hσp : 0 < σ_p := Real.rpow_pos_of_pos hsbar _
  have hσp_sq : sbar ^ (4 / 3 : ℝ) = σ_p ^ 2 := by
    dsimp only [σ_p]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsbar.le]; norm_num
  let M_L : ℝ := 1 + L ^ 2 + L_s ^ 2
  let M_ρ : ℝ := 1 + ρ_max ^ 2 + bar_ρ_max ^ 2
  let M_s : ℝ := 1 + σ_A ^ 2
  have hML1 : 1 ≤ M_L := by dsimp only [M_L]; nlinarith only [sq_nonneg L, sq_nonneg L_s]
  have hMρ1 : 1 ≤ M_ρ := by dsimp only [M_ρ]; nlinarith only [sq_nonneg ρ_max, sq_nonneg bar_ρ_max]
  have hMs1 : 1 ≤ M_s := by dsimp only [M_s]; nlinarith only [sq_nonneg σ_A]
  have hML : 0 < M_L := by linarith only [hML1]
  have hMρ : 0 < M_ρ := by linarith only [hMρ1]
  have hL2 : L ^ 2 ≤ M_L := by dsimp only [M_L]; nlinarith only [sq_nonneg L_s]
  have hLsL2 : L_s ^ 2 + L ^ 2 ≤ M_L := by dsimp only [M_L]; linarith only
  have hρ2 : ρ_max ^ 2 ≤ M_ρ := by dsimp only [M_ρ]; nlinarith only [sq_nonneg bar_ρ_max]
  have hρsum : ρ_max ^ 2 + bar_ρ_max ^ 2 ≤ M_ρ := by dsimp only [M_ρ]; linarith only
  have hσ2 : σ_A ^ 2 ≤ M_s := by dsimp only [M_s]; linarith only
  obtain ⟨c_alam, c_γ, c_η, c_d, hcalam, _, hcγ, hcη, hcd, hcγ_eq, hcη_eq, hcd_eq,
    h_hx11, h_hdml1, h_hdml2⟩ := exists_calam_to_cd hn hMρ1 hMs1 hρ_min
  obtain ⟨c_e, c_β, hce, hcβ, h_hv4, h_hx10, h_dom, h_hx2, h_hx3, h_hx6, h_hx7⟩ :=
    exists_ce_cbeta hML hMρ hρ_min hσp hcγ hcη hcd
  obtain ⟨c_α, hcα, hcα_le, h_step, h_F1, h_F2, h_hx1, h_hx4, h_hx8, h_hx9,
    h_hv2, h_hv3, h_hm1, h_hm2, h_hm3⟩ :=
    exists_calpha hn hL hML hMρ hρ_min hσp hcγ hcη hcd hce hcβ
  obtain ⟨c_f, c_ax, hcf, hcax1, h_F3, h_F4, h_hx13, h_hx14, h_hx16, h_hv7, h_hv8,
    h_axL, h_axρ, h_dmbar, h_dmx1, h_dmx2, h_dmx3, h_dmx6, h_dmx7⟩ :=
    exists_cf_cax hn hML hMρ hρ_min hσp hcγ hcη hcd hce hcα
  have hcax : 0 < c_ax := by linarith only [hcax1]
  obtain ⟨S_min, hS⟩ := exists_ge_list
    [2, 4 * c_γ * ρ_min, 2 * c_γ * M_ρ / ρ_min, c_β / (n : ℝ), c_α / (σ_p * c_η * (n : ℝ)),
      12 * c_η * c_β, 2 * L * c_α / σ_p, 4 * c_α / σ_p, c_ax / σ_p ^ 2, c_alam * (1 + σ_A),
      8 * c_ax * M_s * c_γ / σ_p,
      5120 * M_s * c_f * c_γ * c_ax ^ 2 / (σ_p ^ 2 * c_α ^ 2 * ρ_min),
      448 * M_s * c_f * c_ax ^ 2 * c_η * c_γ ^ 2 / (σ_p ^ 2 * c_d * c_α ^ 2),
      256 * c_d * c_α ^ 2 * c_β / (c_f * c_ax),
      256 * c_d * c_α ^ 4 / (σ_p ^ 2 * c_f * c_ax * c_η),
      3 * c_d * c_β / c_alam, c_η * c_β / c_γ, 112 / (c_d * (n : ℝ) * ρ_min)]
  simp only [List.forall_mem_cons] at hS
  rcases hS with ⟨hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12, hS13,
    hS14, hS15, hS16, hS17, _⟩
  have hS_pos : 0 < S_min := lt_of_lt_of_le (by norm_num) hS0
  refine ⟨c_γ, c_α, c_alam, c_η, c_β, c_ax, c_d, c_e, c_f, 1, max 1 (Nat.ceil (S_min ^ 3)),
    hcγ, hcα, hcalam, hcη, hcβ, hcax, hcd, hce, hcf, zero_lt_one, le_max_left _ _, fun T hT ↦ ?_⟩
  dsimp only; rw [one_mul, hσp_sq]
  let s : ℝ := (T : ℝ) ^ (1 / 3 : ℝ)
  have hs_ge : S_min ≤ s := by
    have hT_ge : S_min ^ 3 ≤ (T : ℝ) :=
      (Nat.le_ceil (S_min ^ 3)).trans (by exact_mod_cast (le_max_right 1 _).trans hT)
    have hpow := Real.rpow_le_rpow (pow_nonneg hS_pos.le 3) hT_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast S_min 3, ← Real.rpow_mul hS_pos.le] at hpow; simpa [s] using hpow
  have hs2 : 2 ≤ s := hS0.trans hs_ge
  have hs : 0 < s := by linarith only [hs2]
  have hs_γρ : 4 * c_γ * ρ_min ≤ s := hS1.trans hs_ge
  have hs_ηβγ : c_η * c_β ≤ s * c_γ := (le_mul_of_div_le hcγ (hS16.trans hs_ge)).trans_eq (by ring)
  let b := (n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (1 - (c_γ / s) * ρ_min / 4) /
    ((c_β / ((n : ℝ) * s ^ 2)) * (1 - (c_γ / s) * ρ_min))
  let c := ((c_d * s) * ((c_γ / s) + (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) -
    2 * (n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (c_γ / s) * (1 - (c_γ / s) * ρ_min / 4) /
      (1 - (c_γ / s) * ρ_min)) /
    (2 * (c_β / ((n : ℝ) * s ^ 2)))
  have hγρ_le : (c_γ / s) * ρ_min ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith only [hs_γρ]
  have h1r : 0 < 1 - (c_γ / s) * ρ_min := by linarith only [hγρ_le]
  have h1r4 : 0 < 1 - (c_γ / s) * ρ_min / 4 := by linarith only [hγρ_le]
  have hb_up : b * (c_β / ((n : ℝ) * s ^ 2)) ≤ 2 * c_η := by
    rw [show b * (c_β / ((n : ℝ) * s ^ 2)) =
      c_η * ((1 - (c_γ / s) * ρ_min / 4) / (1 - (c_γ / s) * ρ_min)) by
        dsimp only [b]
        field_simp [(div_pos hcβ (mul_pos hn_pos (sq_pos_of_pos hs))).ne', h1r.ne', hn_pos.ne']]
    have hrat : (1 - (c_γ / s) * ρ_min / 4) / (1 - (c_γ / s) * ρ_min) ≤ 2 :=
      (div_le_iff₀ h1r).mpr (by linarith only [hγρ_le])
    exact (mul_le_mul_of_nonneg_left hrat hcη.le).trans_eq (by ring)
  have hηβ_le_γ : (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2)) ≤ c_γ / s := by
    rw [show (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2)) = (c_η * c_β) / s ^ 2 by
        field_simp [hn_pos.ne'], div_le_div_iff₀ (sq_pos_of_pos hs) hs]
    exact (mul_le_mul_of_nonneg_right hs_ηβγ hs.le).trans_eq (by ring)
  have haη_c : 112 * c_η ≤ c_d := by
    rw [hcd_eq]; linarith only [show (0 : ℝ) ≤ 28 * (8 + 32 * M_ρ) * c_η by positivity,
      show (28 * (8 + 32 * M_ρ) + 112) * c_η = 28 * (8 + 32 * M_ρ) * c_η + 112 * c_η by ring]
  have haη_d : 112 * c_η ≤ c_d * s := haη_c.trans (by nlinarith only [hs2, hcd])
  have hc_lo : (c_d * s) * (c_γ / s) / (4 * (c_β / ((n : ℝ) * s ^ 2))) ≤ c := by
    dsimp only [c]; rw [show (c_d * s) * (c_γ / s) / (4 * (c_β / ((n : ℝ) * s ^ 2))) =
      ((c_d * s) * (c_γ / s) / 2) / (2 * (c_β / ((n : ℝ) * s ^ 2))) by ring,
      div_le_div_iff_of_pos_right (by positivity)]
    have h2a : 2 * (n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (c_γ / s) * (1 - (c_γ / s) * ρ_min / 4) /
        (1 - (c_γ / s) * ρ_min) ≤ 4 * c_η * (c_γ / s) := by
      rw [show 2 * (n : ℝ)⁻¹ * (c_η * (n : ℝ)) = 2 * c_η by field_simp [hn_pos.ne']]
      exact (div_le_iff₀ h1r).mpr ((mul_le_mul_of_nonneg_left
        (by linarith only [hγρ_le] : 1 - (c_γ / s) * ρ_min / 4 ≤ 2 * (1 - (c_γ / s) * ρ_min))
        (by positivity)).trans_eq (by ring))
    linarith only [h2a, mul_le_mul_of_nonneg_right haη_d (div_pos hcγ hs).le,
      show (0 : ℝ) ≤ c_η * (c_γ / s) by positivity,
      show (0 : ℝ) ≤ (c_d * s) * ((c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) by positivity,
      show (c_d * s) * ((c_γ / s) + (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) =
        (c_d * s) * (c_γ / s) +
          (c_d * s) * ((c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) by ring]
  have hc_up : c * (c_β / ((n : ℝ) * s ^ 2)) ≤ (c_d * s) * (c_γ / s) := by
    rw [show c * (c_β / ((n : ℝ) * s ^ 2)) =
        ((c_d * s) * ((c_γ / s) + (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) -
          2 * (n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (c_γ / s) * (1 - (c_γ / s) * ρ_min / 4) /
            (1 - (c_γ / s) * ρ_min)) / 2 by
      dsimp only [c]; field_simp [(div_pos hcβ (mul_pos hn_pos (sq_pos_of_pos hs))).ne']]
    linarith only [mul_le_mul_of_nonneg_left hηβ_le_γ (mul_pos hcd hs).le,
      show (0 : ℝ) ≤ 2 * (n : ℝ)⁻¹ * (c_η * (n : ℝ)) * (c_γ / s) *
        (1 - (c_γ / s) * ρ_min / 4) / (1 - (c_γ / s) * ρ_min) by positivity,
      show (c_d * s) * ((c_γ / s) + (c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) =
        (c_d * s) * (c_γ / s) +
          (c_d * s) * ((c_η * (n : ℝ)) * (c_β / ((n : ℝ) * s ^ 2))) by ring]
  rcases regime_part1_basic hn hL hρ_min hρ_max hσ_A hLsL2 hρ2 hρsum hσ2 hσp
    hcalam hcγ hcη hcd hce hcβ hcα hcf hcax1 hs2 h_step h_dom h_axL h_axρ h_F1 h_F2 h_F3 h_F4
    hs_γρ ((le_mul_of_div_le hρ_min (hS2.trans hs_ge)).trans_eq (by ring))
    (hS3.trans hs_ge) (hS4.trans hs_ge) (hS5.trans hs_ge) (hS6.trans hs_ge)
    (hS7.trans hs_ge) (hS8.trans hs_ge) (hS9.trans hs_ge) (hS10.trans hs_ge) hc_lo with
    ⟨hβ1, hαη, hηβ, hγm, hγlt, hax1, halam1, halams, hdom, h2L, hα12, hst, hαax, hγax, h8ax,
      hF1, hF2, hF3, hF4⟩
  rcases regime_part2_x hn hρ_min hML1 hL2 hLsL2 hρ2 hρsum hσ2 hσp
    hcalam hcγ hcη hcd hce hcβ hcα hcα_le hcf hs2 hcγ_eq hb_up hc_up h_hx1 h_hx2 h_hx3 h_hx4
    h_hx6 h_hx7 h_hx8 h_hx9 h_hx10 h_hx11
    ((le_mul_of_div_le (by positivity) (hS11.trans hs_ge)).trans_eq (by ring)) h_hx13 h_hx14 h_hx16
    with ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16,
      hx17⟩
  rcases regime_part3_vm hn hρ_min hML hL2 hLsL2 hρsum hσ2 hσp hcγ hcη hcd hce hcβ hcα hcα_le hcf
    hcax hs2 hcη_eq hcd_eq hs_γρ hb_up hc_up
    ((le_mul_of_div_le (by positivity) (hS17.trans hs_ge)).trans_eq (by ring))
    h_hv2 h_hv3 h_hv4
    ((le_mul_of_div_le (by positivity) (hS12.trans hs_ge)).trans_eq (by ring))
    h_hv7 h_hv8 h_dmbar h_dmx1 h_dmx2 h_dmx3
    ((le_mul_of_div_le (mul_pos hcf hcax) (hS13.trans hs_ge)).trans_eq (by ring))
    ((le_mul_of_div_le (by positivity) (hS14.trans hs_ge)).trans_eq (by ring))
    h_dmx6 h_dmx7 h_hdml1 h_hdml2
    ((le_mul_of_div_le hcalam (hS15.trans hs_ge)).trans_eq (by ring)) h_hm1 h_hm2 h_hm3 with
    ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hdm, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hl1, hl2, hl3,
      hm1, hm2, hm3⟩
  rw [isFspdaStormStepRegime_iff]
  exact ⟨inv_pos.mpr hn_pos, by positivity, lt_of_lt_of_le (by positivity) hc_lo, mul_pos hcd hs,
    by positivity, by positivity, by positivity, by positivity,
    by positivity, hβ1, by positivity, hαη, hηβ, div_pos hcγ hs, hγm, hγlt, by positivity, hax1,
    div_pos hcalam hs, halam1, halams, hdom, rfl, rfl, h2L, hα12, hst, hαax, hγax, h8ax, hF1, hF2,
    hF3, hF4, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx17, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hdm, hd1, hd2, hd3, hd4, hd5, hd6, hd7,
    hl1, hl2, hl3, hm1, hm2, hm3⟩

end Papers.arxiv_2410_18774
end
