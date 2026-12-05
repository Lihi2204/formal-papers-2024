module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2411_19255.Auxiliary

/-!
# Section 4.3: Coupling Lemma and Tail-Shift Corollary

This module formalizes Lemma 4.4 and Corollary 4.5 of Logachov,
Logachova, and Yambartsev (*Moderate, large and super large deviations principles for Poisson
process with uniform catastrophes*, `arXiv:2411.19255`, `cimart.tex:813-948`).

## Main definitions and results

- `coupledStates`, `tildePreState`, `tildePostState`, `hatPreState`, `hatPostState`, `tildeXi`,
  `hatXi`: coupled processes `\tilde{\xi}(t)` and `\hat{\xi}(t)` driven by shared Poisson processes
  `(ν₁, ν₂)` and coupled uniform catastrophes `(\tilde{\zeta}, \hat{\zeta})`.
- `abs_tildePostState_sub_hatPostState_le`, `abs_tildeXi_sub_hatXi_le`,
  `measure_forall_abs_tildeXi_sub_hatXi_le_eq_one`: pathwise contraction bound
  `|\tilde{\xi}(t) - \hat{\xi}(t)| ≤ |x - y|` for all `t ≥ 0`.
- `identDistrib_tildeXi_fin`, `identDistrib_hatXi_fin`, `identDistrib_tildeXi`,
  `identDistrib_hatXi`: equality of all finite-dimensional distributions of `\tilde{\xi}` with
  `\xi_x` and of `\hat{\xi}` with `\xi_y`.
- `lemma_5_1_coupling`: Lemma 4.4.
- `corollary_1_tail_shift_gt`, `corollary_1_tail_shift_ge`: Corollary 4.5, strict
  and non-strict upper-tail comparison between `\xi_y(t)` and `\xi_x(t)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal

variable {Ω : Type*}

/-! ### Coupled Process Construction -/

/-- Recursive paired pre- and post-catastrophe states
`((tildePre, tildePost), (hatPre, hatPost))` of the coupled processes `\tilde{\xi}` and
`\hat{\xi}` started from `(x, y)` at catastrophe index `k`. -/
def coupledStates (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x y : ℕ) : ℕ → Ω → (ℕ × ℕ) × (ℕ × ℕ)
  | 0, _ => ((x, x), (y, y))
  | k + 1, ω =>
      let prev := coupledStates ν₁ τ ζ x y k ω
      let d := ν₁ (τ (k + 1) ω) ω - ν₁ (τ k ω) ω
      let u := prev.1.2 + d
      let v := prev.2.2 + d
      ((u, Int.toNat ((u : ℤ) - tildeZeta ζ (k + 1) u v ω)),
       (v, Int.toNat ((v : ℤ) - hatZeta ζ (k + 1) u v ω)))

/-- Swapping initial states `(x, y)` swaps the two components of `coupledStates`. -/
private theorem coupledStates_swap (ν₁ : ℝ → Ω → ℕ) (τ : ℕ → Ω → ℝ) (ζ : ℕ → ℕ → Ω → ℤ)
    (x y : ℕ) :
    ∀ k ω,
      coupledStates ν₁ τ ζ x y k ω =
        ((coupledStates ν₁ τ ζ y x k ω).2, (coupledStates ν₁ τ ζ y x k ω).1)
  | 0, _ => rfl
  | k + 1, ω => by
      have ih := coupledStates_swap ν₁ τ ζ x y k ω
      simp only [coupledStates, ih, hatZeta_eq_tildeZeta_swap]

section Model

variable [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
variable (M : UniformCatastropheModel Ω P alpha lam mu)

/-- Pre-catastrophe state `\tilde{\xi}(τ_k-)` of the first coupled process. -/
def tildePreState (x y k : ℕ) (ω : Ω) : ℕ :=
  (coupledStates M.ν₁ M.τ M.ζ x y k ω).1.1

/-- Post-catastrophe state `\tilde{\xi}(τ_k)` of the first coupled process. -/
def tildePostState (x y k : ℕ) (ω : Ω) : ℕ :=
  (coupledStates M.ν₁ M.τ M.ζ x y k ω).1.2

/-- Pre-catastrophe state `\hat{\xi}(τ_k-)` of the second coupled process. -/
def hatPreState (x y k : ℕ) (ω : Ω) : ℕ :=
  (coupledStates M.ν₁ M.τ M.ζ x y k ω).2.1

/-- Post-catastrophe state `\hat{\xi}(τ_k)` of the second coupled process. -/
def hatPostState (x y k : ℕ) (ω : Ω) : ℕ :=
  (coupledStates M.ν₁ M.τ M.ζ x y k ω).2.2

/-- First coupled process `\tilde{\xi}(t)` started from `x` and coupled with `y`. -/
def tildeXi (x y : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  tildePostState M x y (M.ν₂ t ω) ω + (M.ν₁ t ω - M.ν₁ (M.τ (M.ν₂ t ω) ω) ω)

/-- Second coupled process `\hat{\xi}(t)` started from `y` and coupled with `x`. -/
def hatXi (x y : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  hatPostState M x y (M.ν₂ t ω) ω + (M.ν₁ t ω - M.ν₁ (M.τ (M.ν₂ t ω) ω) ω)

@[simp]
theorem tildePreState_zero (x y : ℕ) (ω : Ω) : tildePreState M x y 0 ω = x := by
  rfl

@[simp]
theorem tildePostState_zero (x y : ℕ) (ω : Ω) : tildePostState M x y 0 ω = x := by
  rfl

@[simp]
theorem hatPreState_zero (x y : ℕ) (ω : Ω) : hatPreState M x y 0 ω = y := by
  rfl

@[simp]
theorem hatPostState_zero (x y : ℕ) (ω : Ω) : hatPostState M x y 0 ω = y := by
  rfl

theorem tildePreState_succ (x y k : ℕ) (ω : Ω) :
    tildePreState M x y (k + 1) ω =
      tildePostState M x y k ω + (M.ν₁ (M.τ (k + 1) ω) ω - M.ν₁ (M.τ k ω) ω) := by
  rfl

theorem tildePostState_succ (x y k : ℕ) (ω : Ω) :
    tildePostState M x y (k + 1) ω =
      Int.toNat ((tildePreState M x y (k + 1) ω : ℤ) -
        tildeZeta M.ζ (k + 1) (tildePreState M x y (k + 1) ω)
          (hatPreState M x y (k + 1) ω) ω) := by
  rfl

theorem hatPreState_succ (x y k : ℕ) (ω : Ω) :
    hatPreState M x y (k + 1) ω =
      hatPostState M x y k ω + (M.ν₁ (M.τ (k + 1) ω) ω - M.ν₁ (M.τ k ω) ω) := by
  rfl

theorem hatPostState_succ (x y k : ℕ) (ω : Ω) :
    hatPostState M x y (k + 1) ω =
      Int.toNat ((hatPreState M x y (k + 1) ω : ℤ) -
        hatZeta M.ζ (k + 1) (tildePreState M x y (k + 1) ω)
          (hatPreState M x y (k + 1) ω) ω) := by
  rfl

theorem tildeXi_apply (x y : ℕ) (t : ℝ) (ω : Ω) :
    tildeXi M x y t ω =
      tildePostState M x y (M.ν₂ t ω) ω + (M.ν₁ t ω - M.ν₁ (M.τ (M.ν₂ t ω) ω) ω) := by
  rfl

theorem hatXi_apply (x y : ℕ) (t : ℝ) (ω : Ω) :
    hatXi M x y t ω =
      hatPostState M x y (M.ν₂ t ω) ω + (M.ν₁ t ω - M.ν₁ (M.τ (M.ν₂ t ω) ω) ω) := by
  rfl

/-- Symmetry between `hatPostState` and `tildePostState` under swapping `(x, y)`. -/
theorem hatPostState_eq_tildePostState_swap (x y k : ℕ) (ω : Ω) :
    hatPostState M x y k ω = tildePostState M y x k ω := by
  simp only [hatPostState, tildePostState, coupledStates_swap M.ν₁ M.τ M.ζ x y k ω]

/-- Symmetry between `hatXi` and `tildeXi` under swapping `(x, y)`. -/
theorem hatXi_eq_tildeXi_swap (x y : ℕ) (t : ℝ) (ω : Ω) :
    hatXi M x y t ω = tildeXi M y x t ω := by
  simp only [hatXi, tildeXi, hatPostState_eq_tildePostState_swap]

/-! ### Pathwise Contraction -/

/-- Nonnegativity of `u - tildeZeta M.ζ k u v ω` for every `k > 0`. -/
theorem sub_tildeZeta_nonneg {k : ℕ} (hk : 0 < k) (u v : ℕ) (ω : Ω) :
    0 ≤ (u : ℤ) - tildeZeta M.ζ k u v ω := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [tildeZeta_at_zero M hk v ω]
    omega
  · have hle := (tildeZeta_mem_Icc M hk (Nat.pos_of_ne_zero hu) v ω).2
    omega

/-- Nonnegativity of `v - hatZeta M.ζ k u v ω` for every `k > 0`. -/
theorem sub_hatZeta_nonneg {k : ℕ} (hk : 0 < k) (u v : ℕ) (ω : Ω) :
    0 ≤ (v : ℤ) - hatZeta M.ζ k u v ω := by
  rw [hatZeta_eq_tildeZeta_swap]
  exact sub_tildeZeta_nonneg M hk v u ω

/-- Integer-cast recursion for `tildePostState`. -/
private theorem tildePostState_succ_intCast (x y k : ℕ) (ω : Ω) :
    (tildePostState M x y (k + 1) ω : ℤ) =
      (tildePreState M x y (k + 1) ω : ℤ) -
        tildeZeta M.ζ (k + 1) (tildePreState M x y (k + 1) ω)
          (hatPreState M x y (k + 1) ω) ω := by
  rw [tildePostState_succ,
    Int.toNat_of_nonneg (sub_tildeZeta_nonneg M (Nat.succ_pos k) _ _ ω)]

/-- Integer-cast recursion for `hatPostState`. -/
private theorem hatPostState_succ_intCast (x y k : ℕ) (ω : Ω) :
    (hatPostState M x y (k + 1) ω : ℤ) =
      (hatPreState M x y (k + 1) ω : ℤ) -
        hatZeta M.ζ (k + 1) (tildePreState M x y (k + 1) ω)
          (hatPreState M x y (k + 1) ω) ω := by
  rw [hatPostState_succ,
    Int.toNat_of_nonneg (sub_hatZeta_nonneg M (Nat.succ_pos k) _ _ ω)]

/-- Pathwise contraction at catastrophe jump times:
`|tildePostState M x y k ω - hatPostState M x y k ω| ≤ |x - y|` for all `k`. -/
theorem abs_tildePostState_sub_hatPostState_le (x y : ℕ) :
    ∀ k ω,
      |(tildePostState M x y k ω : ℤ) - (hatPostState M x y k ω : ℤ)| ≤
        |(x : ℤ) - (y : ℤ)|
  | 0, _ => le_rfl
  | k + 1, ω => by
      have ih := abs_tildePostState_sub_hatPostState_le x y k ω
      set u := tildePreState M x y (k + 1) ω
      set v := hatPreState M x y (k + 1) ω
      have huv : (u : ℤ) - (v : ℤ) =
          (tildePostState M x y k ω : ℤ) - (hatPostState M x y k ω : ℤ) := by
        dsimp only [u, v]
        rw [tildePreState_succ, hatPreState_succ]
        push_cast
        ring
      have hdiff :
          (tildePostState M x y (k + 1) ω : ℤ) - (hatPostState M x y (k + 1) ω : ℤ) =
            ((u : ℤ) - (v : ℤ)) -
              (tildeZeta M.ζ (k + 1) u v ω - hatZeta M.ζ (k + 1) u v ω) := by
        rw [tildePostState_succ_intCast, hatPostState_succ_intCast]
        ring
      rw [hdiff]
      calc
        |((u : ℤ) - (v : ℤ)) - (tildeZeta M.ζ (k + 1) u v ω - hatZeta M.ζ (k + 1) u v ω)|
            ≤ |(u : ℤ) - (v : ℤ)| := abs_sub_tildeZeta_sub_hatZeta_le M (Nat.succ_pos k) u v ω
        _ = |(tildePostState M x y k ω : ℤ) - (hatPostState M x y k ω : ℤ)| := by rw [huv]
        _ ≤ |(x : ℤ) - (y : ℤ)| := ih

/-- Pathwise contraction at all times `t : ℝ`:
`|\tilde{\xi}(t) - \hat{\xi}(t)| ≤ |x - y|`. -/
theorem abs_tildeXi_sub_hatXi_le (x y : ℕ) (t : ℝ) (ω : Ω) :
    |(tildeXi M x y t ω : ℤ) - (hatXi M x y t ω : ℤ)| ≤ |(x : ℤ) - (y : ℤ)| := by
  have hsub :
      (tildeXi M x y t ω : ℤ) - (hatXi M x y t ω : ℤ) =
        (tildePostState M x y (M.ν₂ t ω) ω : ℤ) -
          (hatPostState M x y (M.ν₂ t ω) ω : ℤ) := by
    rw [tildeXi_apply, hatXi_apply]
    push_cast
    ring
  rw [hsub]
  exact abs_tildePostState_sub_hatPostState_le M x y (M.ν₂ t ω) ω

/-- Almost-sure uniform contraction bound across all `t ≥ 0`. -/
theorem measure_forall_abs_tildeXi_sub_hatXi_le_eq_one (x y : ℕ) :
    P {ω | ∀ t : ℝ, 0 ≤ t →
      |(tildeXi M x y t ω : ℤ) - (hatXi M x y t ω : ℤ)| ≤ |(x : ℤ) - (y : ℤ)|} = 1 := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  have huniv :
      {ω | ∀ t : ℝ, 0 ≤ t →
        |(tildeXi M x y t ω : ℤ) - (hatXi M x y t ω : ℤ)| ≤ |(x : ℤ) - (y : ℤ)|} = univ := by
    ext ω
    simp [abs_tildeXi_sub_hatXi_le M x y]
  rw [huniv, measure_univ]

/-! ### Measurable Path-History Factorization -/

/-- Measurability of evaluating a countably indexed family of measurable maps at a measurable
index function. -/
private theorem measurable_eval_countable {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [Countable β] [MeasurableSingletonClass β]
    {f : α → β} {g : β → α → γ} (hf : Measurable f) (hg : ∀ b, Measurable (g b)) :
    Measurable (fun a ↦ g (f a) a) := by
  intro s hs
  have heq : (fun a ↦ g (f a) a) ⁻¹' s = ⋃ b : β, ({a | f a = b} ∩ g b ⁻¹' s) := by
    ext a
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨f a, rfl, h⟩, fun ⟨b, hb, hs'⟩ ↦ hb ▸ hs'⟩
  rw [heq]
  exact MeasurableSet.iUnion fun b ↦ (hf (measurableSet_singleton b)).inter (hg b hs)

/-- Measurability of a countable pointwise equality set `{a | ∀ i, f i a = s i}`. -/
private theorem measurableSet_forall_eq {α ι β : Type*} [MeasurableSpace α] [Countable ι]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : ι → α → β} {s : ι → β}
    (hf : ∀ i, Measurable (f i)) :
    MeasurableSet {a | ∀ i : ι, f i a = s i} := by
  have heq : {a | ∀ i : ι, f i a = s i} = ⋂ i : ι, {a | f i a = s i} := by
    ext a
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ hf i (measurableSet_singleton (s i))

/-- Rational right-limit predicate used to measurably evaluate `ν₁` at random times `τ_k`
from the product-σ-algebra path `(f, τ)`. -/
private def evalNu1Ge (f : ℝ → ℕ × ℕ) (t : ℝ) (n : ℕ) : Prop :=
  ∀ q : ℚ, t < (q : ℝ) → n ≤ (f (q : ℝ)).1

/-- Exact-level predicate `evalNu1Ge f t n ∧ ¬ evalNu1Ge f t (n + 1)`. -/
private def evalNu1Diff (f : ℝ → ℕ × ℕ) (t : ℝ) (n : ℕ) : Prop :=
  evalNu1Ge f t n ∧ ¬ evalNu1Ge f t (n + 1)

/-- Measurable evaluation of the right-continuous first coordinate of `f : ℝ → ℕ × ℕ` at `t : ℝ`,
reconstructed from rational times `q > t`. -/
private def evalNu1 (f : ℝ → ℕ × ℕ) (t : ℝ) : ℕ :=
  sInf {n : ℕ | evalNu1Diff f t n}

private theorem evalNu1Diff_unique {f : ℝ → ℕ × ℕ} {t : ℝ} {m n : ℕ}
    (hm : evalNu1Diff f t m) (hn : evalNu1Diff f t n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd (fun q hq ↦ le_trans (Nat.succ_le_of_lt hlt) (hn.1 q hq)) hm.2
  · rfl
  · exact absurd (fun q hq ↦ le_trans (Nat.succ_le_of_lt hgt) (hm.1 q hq)) hn.2

private theorem evalNu1_eq_of_diff {f : ℝ → ℕ × ℕ} {t : ℝ} {k : ℕ}
    (hk : evalNu1Diff f t k) : evalNu1 f t = k := by
  have hset : {n : ℕ | evalNu1Diff f t n} = {k} := by
    ext n
    exact ⟨fun hn ↦ evalNu1Diff_unique hn hk, fun hn ↦ hn ▸ hk⟩
  rw [evalNu1, hset, csInf_singleton]

private theorem measurableSet_evalNu1Ge (n : ℕ) :
    MeasurableSet {p : (ℝ → ℕ × ℕ) × ℝ | evalNu1Ge p.1 p.2 n} := by
  have heq : {p : (ℝ → ℕ × ℕ) × ℝ | evalNu1Ge p.1 p.2 n} =
      ⋂ q : ℚ, ({p : (ℝ → ℕ × ℕ) × ℝ | (q : ℝ) ≤ p.2} ∪
        {p : (ℝ → ℕ × ℕ) × ℝ | n ≤ (p.1 (q : ℝ)).1}) := by
    ext p
    simp only [mem_ofPred_eq, evalNu1Ge, mem_iInter, mem_union]
    exact ⟨fun h q ↦ (le_or_gt (q : ℝ) p.2).imp id (h q),
      fun h q hq ↦ (h q).resolve_left (not_le_of_gt hq)⟩
  rw [heq]
  refine MeasurableSet.iInter fun q ↦ (measurable_snd measurableSet_Ici).union ?_
  have hq : Measurable (fun p : (ℝ → ℕ × ℕ) × ℝ ↦ (p.1 (q : ℝ)).1) :=
    measurable_fst.comp ((measurable_pi_apply (q : ℝ)).comp measurable_fst)
  exact hq (MeasurableSet.of_discrete (s := Ici n))

private theorem measurableSet_evalNu1Diff (n : ℕ) :
    MeasurableSet {p : (ℝ → ℕ × ℕ) × ℝ | evalNu1Diff p.1 p.2 n} :=
  (measurableSet_evalNu1Ge n).diff (measurableSet_evalNu1Ge (n + 1))

private theorem measurable_evalNu1 :
    Measurable (fun p : (ℝ → ℕ × ℕ) × ℝ ↦ evalNu1 p.1 p.2) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hnone : ∀ p : (ℝ → ℕ × ℕ) × ℝ,
      (¬ ∃ n : ℕ, evalNu1Diff p.1 p.2 n) → evalNu1 p.1 p.2 = 0 := by
    intro p hex
    have hempty : {n : ℕ | evalNu1Diff p.1 p.2 n} = ∅ := by
      ext n
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hn ↦ hex ⟨n, hn⟩
    rw [evalNu1, hempty, Nat.sInf_empty]
  cases k with
  | zero =>
      have heq : (fun p : (ℝ → ℕ × ℕ) × ℝ ↦ evalNu1 p.1 p.2) ⁻¹' {0} =
          (⋃ m : ℕ, {p : (ℝ → ℕ × ℕ) × ℝ | evalNu1Diff p.1 p.2 (m + 1)})ᶜ := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
        constructor
        · intro h0 ⟨m, hm⟩
          have := evalNu1_eq_of_diff hm
          omega
        · intro h
          by_cases hex : ∃ n : ℕ, evalNu1Diff p.1 p.2 n
          · rcases hex with ⟨_ | m, hn⟩
            · exact evalNu1_eq_of_diff hn
            · exact absurd ⟨m, hn⟩ h
          · exact hnone p hex
      rw [heq]
      exact (MeasurableSet.iUnion fun m ↦ measurableSet_evalNu1Diff (m + 1)).compl
  | succ m =>
      have heq : (fun p : (ℝ → ℕ × ℕ) × ℝ ↦ evalNu1 p.1 p.2) ⁻¹' {m + 1} =
          {p : (ℝ → ℕ × ℕ) × ℝ | evalNu1Diff p.1 p.2 (m + 1)} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
        constructor
        · intro hm
          by_cases hex : ∃ n : ℕ, evalNu1Diff p.1 p.2 n
          · rcases hex with ⟨n, hn⟩
            have hval := evalNu1_eq_of_diff hn
            have hnm : n = m + 1 := by omega
            exact hnm ▸ hn
          · have := hnone p hex
            omega
        · exact evalNu1_eq_of_diff
      rw [heq]
      exact measurableSet_evalNu1Diff (m + 1)

private theorem evalNu1_model (t : ℝ) (ω : Ω) :
    evalNu1 (fun s ↦ (M.ν₁ s ω, M.ν₂ s ω)) t = M.ν₁ t ω := by
  refine evalNu1_eq_of_diff ⟨(M.le_ν₁_iff_forall_rat_gt ω t (M.ν₁ t ω)).mp le_rfl, ?_⟩
  dsimp only [evalNu1Ge]
  rw [← M.le_ν₁_iff_forall_rat_gt ω t (M.ν₁ t ω + 1)]
  exact Nat.not_succ_le_self _

/-- Underlying path space `((ν₁, ν₂), τ)` independent of the catastrophe array. -/
private abbrev PathSpace := (ℝ → ℕ × ℕ) × (ℕ → ℝ)

/-- History space `((ν₁, ν₂), (τ, ζ_{≤ k}))` matching `M.indepFun_ζ_history k`. -/
private abbrev HistSpace (k : ℕ) := (ℝ → ℕ × ℕ) × ((ℕ → ℝ) × (Fin (k + 1) → ℕ → ℤ))

private def pathOf (ω : Ω) : PathSpace :=
  ((fun t : ℝ ↦ (M.ν₁ t ω, M.ν₂ t ω)), fun j : ℕ ↦ M.τ j ω)

private def histOf (k : ℕ) (ω : Ω) : HistSpace k :=
  ((fun t : ℝ ↦ (M.ν₁ t ω, M.ν₂ t ω)),
    (fun j : ℕ ↦ M.τ j ω, fun (j : Fin (k + 1)) (m' : ℕ) ↦ M.ζ j.1 m' ω))

private def pathOfHist {k : ℕ} (h : HistSpace k) : PathSpace :=
  (h.1, h.2.1)

private theorem measurable_pathOf : Measurable (pathOf M) :=
  (Measurable.of_eval fun t ↦ (M.measurable_ν₁ t).prodMk (M.measurable_ν₂ t)).prodMk
    (Measurable.of_eval fun j ↦ M.measurable_τ j)

private theorem measurable_histOf (k : ℕ) : Measurable (histOf M k) :=
  (Measurable.of_eval fun t ↦ (M.measurable_ν₁ t).prodMk (M.measurable_ν₂ t)).prodMk
    ((Measurable.of_eval fun j ↦ M.measurable_τ j).prodMk
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun m' ↦ M.measurable_ζ j.1 m'))

private theorem measurable_pathOfHist (k : ℕ) : Measurable (pathOfHist (k := k)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

private def extendZeta (k : ℕ) (z : Fin (k + 1) → ℕ → ℤ) (j m : ℕ) : ℤ :=
  if h : j ≤ k then z ⟨j, Nat.lt_succ_of_le h⟩ m else 0

private def coupledStatesHist (x y k : ℕ) : ℕ → HistSpace k → (ℕ × ℕ) × (ℕ × ℕ)
  | 0, _ => ((x, x), (y, y))
  | j + 1, h =>
      let prev := coupledStatesHist x y k j h
      let d := evalNu1 h.1 (h.2.1 (j + 1)) - evalNu1 h.1 (h.2.1 j)
      let u := prev.1.2 + d
      let v := prev.2.2 + d
      let ζ' := fun a b (_ : Unit) ↦ extendZeta k h.2.2 a b
      ((u, Int.toNat ((u : ℤ) - tildeZeta ζ' (j + 1) u v ())),
       (v, Int.toNat ((v : ℤ) - hatZeta ζ' (j + 1) u v ())))

private def catastropheStatesHist (x k : ℕ) : ℕ → HistSpace k → ℕ × ℕ
  | 0, _ => (x, x)
  | j + 1, h =>
      let prev := (catastropheStatesHist x k j h).2
      let u := prev + (evalNu1 h.1 (h.2.1 (j + 1)) - evalNu1 h.1 (h.2.1 j))
      (u, Int.toNat ((u : ℤ) - extendZeta k h.2.2 (j + 1) u))

private theorem measurable_extendZeta (k j m : ℕ) :
    Measurable (fun h : HistSpace k ↦ extendZeta k h.2.2 j m) := by
  by_cases hj : j ≤ k
  · simp only [extendZeta, hj, ↓reduceDIte]
    exact (measurable_pi_apply m).comp
      ((measurable_pi_apply (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 1))).comp
        (measurable_snd.comp measurable_snd))
  · simp only [extendZeta, hj, ↓reduceDIte]
    exact measurable_const

private theorem measurable_evalNu1_hist (k j : ℕ) :
    Measurable (fun h : HistSpace k ↦ evalNu1 h.1 (h.2.1 j)) :=
  measurable_evalNu1.comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))

private theorem measurable_coupledStatesHist (x y k : ℕ) :
    ∀ j : ℕ, Measurable (coupledStatesHist x y k j)
  | 0 => measurable_const
  | j + 1 => by
      have ih := measurable_coupledStatesHist x y k j
      have hd : Measurable (fun h : HistSpace k ↦
          evalNu1 h.1 (h.2.1 (j + 1)) - evalNu1 h.1 (h.2.1 j)) :=
        (measurable_evalNu1_hist k (j + 1)).sub (measurable_evalNu1_hist k j)
      have hu : Measurable (fun h : HistSpace k ↦ (coupledStatesHist x y k (j + 1) h).1.1) :=
        (measurable_snd.comp (measurable_fst.comp ih)).add hd
      have hv : Measurable (fun h : HistSpace k ↦ (coupledStatesHist x y k (j + 1) h).2.1) :=
        (measurable_snd.comp (measurable_snd.comp ih)).add hd
      have htz_fixed : ∀ p : ℕ × ℕ,
          Measurable (fun h : HistSpace k ↦
            tildeZeta (fun a b (_ : Unit) ↦ extendZeta k h.2.2 a b) (j + 1) p.1 p.2 ()) := by
        rintro ⟨u₀, v₀⟩
        simp only [tildeZeta_def, Nat.succ_ne_zero, ↓reduceIte]
        split_ifs
        · exact (Measurable.of_discrete (f := fun z : ℤ ↦ (z - 1) / (v₀ : ℤ) + 1)).comp
            (measurable_extendZeta k (j + 1) (u₀ * v₀))
        · exact measurable_extendZeta k (j + 1) u₀
      have hhz_fixed : ∀ p : ℕ × ℕ,
          Measurable (fun h : HistSpace k ↦
            hatZeta (fun a b (_ : Unit) ↦ extendZeta k h.2.2 a b) (j + 1) p.1 p.2 ()) := by
        intro p
        simp_rw [hatZeta_eq_tildeZeta_swap]
        exact htz_fixed (p.2, p.1)
      have htz := measurable_eval_countable (hu.prodMk hv) htz_fixed
      have hhz := measurable_eval_countable (hu.prodMk hv) hhz_fixed
      have htp : Measurable (fun h : HistSpace k ↦ (coupledStatesHist x y k (j + 1) h).1.2) :=
        (Measurable.of_discrete (f := Int.toNat)).comp
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp hu).sub htz)
      have hhp : Measurable (fun h : HistSpace k ↦ (coupledStatesHist x y k (j + 1) h).2.2) :=
        (Measurable.of_discrete (f := Int.toNat)).comp
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp hv).sub hhz)
      exact (hu.prodMk htp).prodMk (hv.prodMk hhp)

private theorem measurable_catastropheStatesHist (x k : ℕ) :
    ∀ j : ℕ, Measurable (catastropheStatesHist x k j)
  | 0 => measurable_const
  | j + 1 => by
      have ih := measurable_catastropheStatesHist x k j
      have hd : Measurable (fun h : HistSpace k ↦
          evalNu1 h.1 (h.2.1 (j + 1)) - evalNu1 h.1 (h.2.1 j)) :=
        (measurable_evalNu1_hist k (j + 1)).sub (measurable_evalNu1_hist k j)
      have hu : Measurable (fun h : HistSpace k ↦ (catastropheStatesHist x k (j + 1) h).1) :=
        (measurable_snd.comp ih).add hd
      have hz := measurable_eval_countable hu (fun m ↦ measurable_extendZeta k (j + 1) m)
      have hp : Measurable (fun h : HistSpace k ↦ (catastropheStatesHist x k (j + 1) h).2) :=
        (Measurable.of_discrete (f := Int.toNat)).comp
          (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℤ))).comp hu).sub hz)
      exact hu.prodMk hp

private theorem coupledStatesHist_histOf (x y k : ℕ) :
    ∀ j : ℕ, j ≤ k → ∀ ω : Ω,
      coupledStatesHist x y k j (histOf M k ω) = coupledStates M.ν₁ M.τ M.ζ x y j ω
  | 0, _, _ => rfl
  | j + 1, hj, ω => by
      have ih := coupledStatesHist_histOf x y k j (Nat.le_of_succ_le hj) ω
      have hd1 := evalNu1_model M (M.τ (j + 1) ω) ω
      have hd0 := evalNu1_model M (M.τ j ω) ω
      have htz : ∀ u v : ℕ,
          tildeZeta (fun a b (_ : Unit) ↦ extendZeta k (histOf M k ω).2.2 a b) (j + 1) u v () =
            tildeZeta M.ζ (j + 1) u v ω := fun u v ↦ by
        simp only [tildeZeta_def, Nat.succ_ne_zero, ↓reduceIte, extendZeta, hj, ↓reduceDIte,
          histOf]
      have hhz : ∀ u v : ℕ,
          hatZeta (fun a b (_ : Unit) ↦ extendZeta k (histOf M k ω).2.2 a b) (j + 1) u v () =
            hatZeta M.ζ (j + 1) u v ω := fun u v ↦ by
        simp only [hatZeta_def, Nat.succ_ne_zero, ↓reduceIte, extendZeta, hj, ↓reduceDIte,
          histOf]
      simp only [coupledStatesHist, coupledStates]
      rw [ih, htz, hhz]
      simp only [histOf, hd1, hd0]

private theorem catastropheStatesHist_histOf (x k : ℕ) :
    ∀ j : ℕ, j ≤ k → ∀ ω : Ω,
      (catastropheStatesHist x k j (histOf M k ω)).1 = M.preState x j ω ∧
        (catastropheStatesHist x k j (histOf M k ω)).2 = M.postState x j ω
  | 0, _, ω => ⟨(M.preState_zero x ω).symm, (M.postState_zero x ω).symm⟩
  | j + 1, hj, ω => by
      have ih := (catastropheStatesHist_histOf x k j (Nat.le_of_succ_le hj) ω).2
      have hd1 := evalNu1_model M (M.τ (j + 1) ω) ω
      have hd0 := evalNu1_model M (M.τ j ω) ω
      have hpre : (catastropheStatesHist x k (j + 1) (histOf M k ω)).1 =
          M.preState x (j + 1) ω := by
        rw [M.preState_succ]
        simp only [catastropheStatesHist]
        rw [ih]
        simp only [histOf, hd1, hd0]
      refine ⟨hpre, ?_⟩
      rw [M.postState_succ, ← hpre]
      simp only [catastropheStatesHist, extendZeta, hj, ↓reduceDIte, histOf]

/-! ### Measurability of Coupled Processes -/

private theorem measurable_coupledStates (x y k : ℕ) :
    Measurable (coupledStates M.ν₁ M.τ M.ζ x y k) := by
  have heq : coupledStates M.ν₁ M.τ M.ζ x y k =
      fun ω ↦ coupledStatesHist x y k k (histOf M k ω) :=
    funext fun ω ↦ (coupledStatesHist_histOf M x y k k le_rfl ω).symm
  rw [heq]
  exact (measurable_coupledStatesHist x y k k).comp (measurable_histOf M k)

/-- Measurability of `tildePostState M x y k`. -/
theorem measurable_tildePostState (x y k : ℕ) : Measurable (tildePostState M x y k) :=
  measurable_snd.comp (measurable_fst.comp (measurable_coupledStates M x y k))

/-- Measurability of `hatPostState M x y k`. -/
theorem measurable_hatPostState (x y k : ℕ) : Measurable (hatPostState M x y k) :=
  measurable_snd.comp (measurable_snd.comp (measurable_coupledStates M x y k))

/-- Measurability of `tildeXi M x y t`. -/
theorem measurable_tildeXi (x y : ℕ) (t : ℝ) : Measurable (tildeXi M x y t) := by
  have hpost := measurable_eval_countable (M.measurable_ν₂ t) (measurable_tildePostState M x y)
  have hτ := measurable_eval_countable (M.measurable_ν₂ t) M.measurable_τ
  exact hpost.add ((M.measurable_ν₁ t).sub (M.measurable_ν₁_comp hτ))

/-- Measurability of `hatXi M x y t`. -/
theorem measurable_hatXi (x y : ℕ) (t : ℝ) : Measurable (hatXi M x y t) := by
  have heq : hatXi M x y t = tildeXi M y x t := funext fun ω ↦ hatXi_eq_tildeXi_swap M x y t ω
  rw [heq]
  exact measurable_tildeXi M y x t

/-! ### Distributional Equality -/

/-- One-step post-catastrophe marginal equality: for any `k u v r : ℕ`,
`P {ω | Int.toNat (u - tildeZeta M.ζ (k + 1) u v ω) = r} =
 P {ω | Int.toNat (u - M.ζ (k + 1) u ω) = r}`. -/
private theorem measure_toNat_sub_tildeZeta_eq (k u v r : ℕ) :
    P {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r} =
      P {ω | Int.toNat ((u : ℤ) - M.ζ (k + 1) u ω) = r} := by
  by_cases hmin : 0 < min u v
  · have hu : 0 < u := lt_of_lt_of_le hmin (min_le_left u v)
    have hv : 0 < v := lt_of_lt_of_le hmin (min_le_right u v)
    have hk : 0 < k + 1 := Nat.succ_pos k
    by_cases hru : r < u
    · have hset1 : {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r} =
          {ω | tildeZeta M.ζ (k + 1) u v ω = ((u - r : ℕ) : ℤ)} := by
        ext ω
        have hIcc := tildeZeta_mem_Icc M hk hu v ω
        simp only [mem_ofPred_eq]
        omega
      have hset2 : {ω | Int.toNat ((u : ℤ) - M.ζ (k + 1) u ω) = r} =
          {ω | M.ζ (k + 1) u ω = ((u - r : ℕ) : ℤ)} := by
        ext ω
        have hIcc := M.ζ_mem_Icc hk hu ω
        simp only [mem_ofPred_eq]
        omega
      rw [hset1, hset2]
      exact (tildeZeta_uniform M hk hu hv (by omega) (Nat.sub_le u r)).2
    · have hset1 : {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r} = ∅ := by
        ext ω
        have hIcc := tildeZeta_mem_Icc M hk hu v ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        omega
      have hset2 : {ω | Int.toNat ((u : ℤ) - M.ζ (k + 1) u ω) = r} = ∅ := by
        ext ω
        have hIcc := M.ζ_mem_Icc hk hu ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        omega
      rw [hset1, hset2]
  · have hpt : ∀ ω, tildeZeta M.ζ (k + 1) u v ω = M.ζ (k + 1) u ω := fun ω ↦ by
      simp [tildeZeta_def, hmin]
    simp_rw [hpt]

/-- Partition a path-and-state event by the value of an auxiliary `ℕ`-valued path functional. -/
private theorem measure_path_split_by_nat (k : ℕ) (f : ℕ → Ω → ℕ)
    (hf : ∀ j, Measurable (f j)) (s : Fin (k + 2) → ℕ) (A : Set PathSpace) (hA : MeasurableSet A)
    (dPath : PathSpace → ℕ) (hdPath : Measurable dPath) :
    P (pathOf M ⁻¹' A ∩ {ω | ∀ j : Fin (k + 2), f j.1 ω = s j}) =
      ∑' d : ℕ, P (pathOf M ⁻¹' (A ∩ {p | dPath p = d}) ∩
        {ω | ∀ j : Fin (k + 1), f j.1 ω = s j.castSucc} ∩
        {ω | f (k + 1) ω = s (Fin.last (k + 1))}) := by
  have hsplit :
      pathOf M ⁻¹' A ∩ {ω | ∀ j : Fin (k + 2), f j.1 ω = s j} =
        ⋃ d : ℕ, (pathOf M ⁻¹' (A ∩ {p | dPath p = d}) ∩
          {ω | ∀ j : Fin (k + 1), f j.1 ω = s j.castSucc} ∩
          {ω | f (k + 1) ω = s (Fin.last (k + 1))}) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hωA, hall⟩
      exact ⟨dPath (pathOf M ω), ⟨⟨hωA, rfl⟩, fun j ↦ hall j.castSucc⟩, hall (Fin.last (k + 1))⟩
    · rintro ⟨_, ⟨⟨hωA, _⟩, hprev⟩, hlast⟩
      exact ⟨hωA, fun j ↦ Fin.lastCases hlast (fun i ↦ hprev i) j⟩
  have hdisj : Pairwise (Disjoint on fun d : ℕ ↦
      pathOf M ⁻¹' (A ∩ {p | dPath p = d}) ∩
        {ω | ∀ j : Fin (k + 1), f j.1 ω = s j.castSucc} ∩
        {ω | f (k + 1) ω = s (Fin.last (k + 1))}) := by
    intro d₁ d₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.1.2.symm.trans h₂.1.1.2)
  have hmeas : ∀ d : ℕ, MeasurableSet (pathOf M ⁻¹' (A ∩ {p | dPath p = d}) ∩
      {ω | ∀ j : Fin (k + 1), f j.1 ω = s j.castSucc} ∩
      {ω | f (k + 1) ω = s (Fin.last (k + 1))}) := fun d ↦
    ((measurable_pathOf M (hA.inter (hdPath (measurableSet_singleton d)))).inter
      (measurableSet_forall_eq fun j : Fin (k + 1) ↦ hf j.1)).inter
      (hf (k + 1) (measurableSet_singleton _))
  rw [hsplit, measure_iUnion hdisj hmeas]

/-- Joint distributional equality of the path `(ν₁, ν₂, τ)` together with the first `k + 1`
post-catastrophe states of `\tilde{\xi}` and `\xi_x`. -/
private theorem measure_path_inter_tildePostState_eq (x y : ℕ) :
    ∀ (k : ℕ) (s : Fin (k + 1) → ℕ) (A : Set PathSpace), MeasurableSet A →
      P (pathOf M ⁻¹' A ∩ {ω | ∀ j : Fin (k + 1), tildePostState M x y j.1 ω = s j}) =
        P (pathOf M ⁻¹' A ∩ {ω | ∀ j : Fin (k + 1), M.postState x j.1 ω = s j})
  | 0, s, A, _ => by
      have hset :
          {ω | ∀ j : Fin 1, tildePostState M x y j.1 ω = s j} =
            {ω | ∀ j : Fin 1, M.postState x j.1 ω = s j} := by
        ext ω
        simp only [mem_ofPred_eq, Fin.forall_fin_one, Fin.val_zero, tildePostState_zero,
          M.postState_zero]
      rw [hset]
  | k + 1, s, A, hA => by
      let s' : Fin (k + 1) → ℕ := fun j ↦ s j.castSucc
      let r : ℕ := s (Fin.last (k + 1))
      let dPath : PathSpace → ℕ := fun p ↦ evalNu1 p.1 (p.2 (k + 1)) - evalNu1 p.1 (p.2 k)
      have hdPath_meas : Measurable dPath :=
        (measurable_evalNu1.comp
          (measurable_fst.prodMk ((measurable_pi_apply (k + 1)).comp measurable_snd))).sub
        (measurable_evalNu1.comp
          (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))
      have hdPath_eq : ∀ ω, dPath (pathOf M ω) =
          M.ν₁ (M.τ (k + 1) ω) ω - M.ν₁ (M.τ k ω) ω := fun ω ↦ by
        simp only [dPath, pathOf, evalNu1_model]
      rw [measure_path_split_by_nat M k (tildePostState M x y) (measurable_tildePostState M x y)
            s A hA dPath hdPath_meas,
          measure_path_split_by_nat M k (M.postState x) (M.measurable_postState x)
            s A hA dPath hdPath_meas]
      refine tsum_congr fun d ↦ ?_
      let Ad : Set PathSpace := A ∩ {p | dPath p = d}
      have hAd_meas : MeasurableSet Ad := hA.inter (hdPath_meas (measurableSet_singleton d))
      let u : ℕ := s' (Fin.last k) + d
      let B_orig : Set (HistSpace k) :=
        pathOfHist ⁻¹' Ad ∩
          {h : HistSpace k | ∀ j : Fin (k + 1), (catastropheStatesHist x k j.1 h).2 = s' j}
      have hB_orig_meas : MeasurableSet B_orig :=
        (measurable_pathOfHist k hAd_meas).inter
          (measurableSet_forall_eq fun j : Fin (k + 1) ↦
            measurable_snd.comp (measurable_catastropheStatesHist x k j.1))
      have hB_orig_pre :
          histOf M k ⁻¹' B_orig =
            pathOf M ⁻¹' Ad ∩ {ω | ∀ j : Fin (k + 1), M.postState x j.1 ω = s' j} := by
        ext ω
        simp only [mem_preimage, B_orig, mem_inter_iff, mem_ofPred_eq, pathOfHist, histOf, pathOf]
        refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
        have hcat := (catastropheStatesHist_histOf M x k j.1 (Nat.le_of_lt_succ j.2) ω).2
        change (catastropheStatesHist x k j.1 (histOf M k ω)).2 = s' j ↔ _
        rw [hcat]
      have hrhs_set :
          pathOf M ⁻¹' Ad ∩ {ω | ∀ j : Fin (k + 1), M.postState x j.1 ω = s' j} ∩
            {ω | M.postState x (k + 1) ω = r} =
          histOf M k ⁻¹' B_orig ∩
            ((fun ω ↦ M.ζ (k + 1) u ω) ⁻¹' {z : ℤ | Int.toNat ((u : ℤ) - z) = r}) := by
        rw [hB_orig_pre]
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
        refine and_congr_right fun hω ↦ ?_
        have hlastk : M.postState x k ω = s' (Fin.last k) := by
          simpa [Fin.val_last] using hω.2 (Fin.last k)
        have hpre : M.preState x (k + 1) ω = u := by
          rw [M.preState_succ, ← hdPath_eq ω, hω.1.2, hlastk]
        rw [M.postState_succ, hpre]
      have hrhs_mul :
          P (pathOf M ⁻¹' Ad ∩ {ω | ∀ j : Fin (k + 1), M.postState x j.1 ω = s' j} ∩
              {ω | M.postState x (k + 1) ω = r}) =
            P (pathOf M ⁻¹' Ad ∩ {ω | ∀ j : Fin (k + 1), M.postState x j.1 ω = s' j}) *
              P {ω | Int.toNat ((u : ℤ) - M.ζ (k + 1) u ω) = r} := by
        rw [hrhs_set, ← hB_orig_pre]
        exact (M.indepFun_ζ_history k u).symm.measure_inter_preimage_eq_mul
          B_orig {z : ℤ | Int.toNat ((u : ℤ) - z) = r} hB_orig_meas MeasurableSet.of_discrete
      let Ev : ℕ → Set Ω := fun v ↦
        pathOf M ⁻¹' Ad ∩
          {ω | ∀ j : Fin (k + 1), tildePostState M x y j.1 ω = s' j} ∩
          {ω | hatPreState M x y (k + 1) ω = v}
      let B_tilde : ℕ → Set (HistSpace k) := fun v ↦
        pathOfHist ⁻¹' Ad ∩
          {h : HistSpace k | ∀ j : Fin (k + 1), (coupledStatesHist x y k j.1 h).1.2 = s' j} ∩
          {h : HistSpace k | (coupledStatesHist x y k k h).2.2 + d = v}
      have hB_tilde_meas : ∀ v, MeasurableSet (B_tilde v) := by
        intro v
        refine ((measurable_pathOfHist k hAd_meas).inter
          (measurableSet_forall_eq fun j : Fin (k + 1) ↦
            measurable_snd.comp
              (measurable_fst.comp (measurable_coupledStatesHist x y k j.1)))).inter ?_
        have hm : Measurable (fun h : HistSpace k ↦ (coupledStatesHist x y k k h).2.2 + d) :=
          (measurable_snd.comp (measurable_snd.comp (measurable_coupledStatesHist x y k k))).add
            measurable_const
        exact hm (measurableSet_singleton v)
      have hEv_hat_eq : ∀ v ω, pathOf M ω ∈ Ad →
          (hatPostState M x y k ω + d = v ↔ hatPreState M x y (k + 1) ω = v) := by
        intro v ω hAω
        rw [hatPreState_succ, ← hdPath_eq ω, hAω.2]
      have hB_tilde_pre' : ∀ v, histOf M k ⁻¹' (B_tilde v) = Ev v := by
        intro v
        ext ω
        simp only [mem_preimage, B_tilde, Ev, mem_inter_iff, mem_ofPred_eq,
          pathOfHist, histOf, pathOf]
        constructor
        · rintro ⟨⟨hAω, hall⟩, hhat⟩
          refine ⟨⟨hAω, fun j ↦ ?_⟩, ?_⟩
          · have hc := coupledStatesHist_histOf M x y k j.1 (Nat.le_of_lt_succ j.2) ω
            have hj := hall j
            change (coupledStatesHist x y k j.1 (histOf M k ω)).1.2 = s' j at hj
            rw [hc] at hj
            exact hj
          · have hc := coupledStatesHist_histOf M x y k k le_rfl ω
            change (coupledStatesHist x y k k (histOf M k ω)).2.2 + d = v at hhat
            rw [hc] at hhat
            exact (hEv_hat_eq v ω hAω).mp hhat
        · rintro ⟨⟨hAω, hall⟩, hhat⟩
          refine ⟨⟨hAω, fun j ↦ ?_⟩, ?_⟩
          · have hc := coupledStatesHist_histOf M x y k j.1 (Nat.le_of_lt_succ j.2) ω
            change (coupledStatesHist x y k j.1 (histOf M k ω)).1.2 = s' j
            rw [hc]
            exact hall j
          · have hc := coupledStatesHist_histOf M x y k k le_rfl ω
            change (coupledStatesHist x y k k (histOf M k ω)).2.2 + d = v
            rw [hc]
            exact (hEv_hat_eq v ω hAω).mpr hhat
      have hlhs_split :
          pathOf M ⁻¹' Ad ∩ {ω | ∀ j : Fin (k + 1), tildePostState M x y j.1 ω = s' j} ∩
            {ω | tildePostState M x y (k + 1) ω = r} =
          ⋃ v : ℕ, (Ev v ∩ {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r}) := by
        ext ω
        simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, Ev]
        constructor
        · rintro ⟨⟨hAω, hall⟩, hlast⟩
          refine ⟨hatPreState M x y (k + 1) ω, ⟨⟨hAω, hall⟩, rfl⟩, ?_⟩
          have hlastk : tildePostState M x y k ω = s' (Fin.last k) := by
            simpa [Fin.val_last] using hall (Fin.last k)
          have hpre : tildePreState M x y (k + 1) ω = u := by
            rw [tildePreState_succ, ← hdPath_eq ω, hAω.2, hlastk]
          rw [tildePostState_succ, hpre] at hlast
          exact hlast
        · rintro ⟨v, ⟨⟨hAω, hall⟩, hv⟩, hlast⟩
          refine ⟨⟨hAω, hall⟩, ?_⟩
          have hlastk : tildePostState M x y k ω = s' (Fin.last k) := by
            simpa [Fin.val_last] using hall (Fin.last k)
          have hpre : tildePreState M x y (k + 1) ω = u := by
            rw [tildePreState_succ, ← hdPath_eq ω, hAω.2, hlastk]
          rw [tildePostState_succ, hpre, hv]
          exact hlast
      have hEv_disj : Pairwise (Disjoint on Ev) := by
        intro v₁ v₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
      have hEv_meas : ∀ v : ℕ, MeasurableSet (Ev v) := fun v ↦
        ((measurable_pathOf M hAd_meas).inter
          (measurableSet_forall_eq fun j : Fin (k + 1) ↦ measurable_tildePostState M x y j.1)).inter
          ((measurable_fst.comp (measurable_snd.comp (measurable_coupledStates M x y (k + 1))))
            (measurableSet_singleton v))
      have hEv_union :
          ⋃ v : ℕ, Ev v =
            pathOf M ⁻¹' Ad ∩ {ω | ∀ j : Fin (k + 1), tildePostState M x y j.1 ω = s' j} := by
        ext ω
        simp only [mem_iUnion, Ev, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨hatPreState M x y (k + 1) ω, h, rfl⟩⟩
      have htz_preimage : ∀ v : ℕ,
          let m : ℕ := if 0 < min u v then u * v else u
          let g : ℤ → ℤ := if 0 < min u v then fun z ↦ (z - 1) / (v : ℤ) + 1 else id
          {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r} =
            (fun ω ↦ M.ζ (k + 1) m ω) ⁻¹' {z : ℤ | Int.toNat ((u : ℤ) - g z) = r} := by
        intro v
        ext ω
        by_cases hmin : 0 < min u v <;> simp [tildeZeta_def, hmin]
      have hlhs_term : ∀ v : ℕ,
          P (Ev v ∩ {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r}) =
            P (Ev v) * P {ω | Int.toNat ((u : ℤ) - M.ζ (k + 1) u ω) = r} := by
        intro v
        let m : ℕ := if 0 < min u v then u * v else u
        let g : ℤ → ℤ := if 0 < min u v then fun z ↦ (z - 1) / (v : ℤ) + 1 else id
        have hmul :
            P (Ev v ∩ {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r}) =
              P (Ev v) * P {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r} := by
          rw [← hB_tilde_pre' v, htz_preimage v]
          exact (M.indepFun_ζ_history k m).symm.measure_inter_preimage_eq_mul
            (B_tilde v) {z : ℤ | Int.toNat ((u : ℤ) - g z) = r}
            (hB_tilde_meas v) MeasurableSet.of_discrete
        rw [hmul, measure_toNat_sub_tildeZeta_eq M k u v r]
      have hlhs_disj : Pairwise (Disjoint on fun v : ℕ ↦
          Ev v ∩ {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r}) := fun _ _ hne ↦
        (hEv_disj hne).mono Set.inter_subset_left Set.inter_subset_left
      have hlhs_meas : ∀ v : ℕ, MeasurableSet
          (Ev v ∩ {ω | Int.toNat ((u : ℤ) - tildeZeta M.ζ (k + 1) u v ω) = r}) := fun v ↦ by
        rw [htz_preimage v]
        exact (hEv_meas v).inter (M.measurable_ζ (k + 1) _ MeasurableSet.of_discrete)
      rw [hrhs_mul, hlhs_split, measure_iUnion hlhs_disj hlhs_meas]
      simp_rw [hlhs_term]
      rw [ENNReal.tsum_mul_right, ← measure_iUnion hEv_disj hEv_meas, hEv_union,
        measure_path_inter_tildePostState_eq x y k s' Ad hAd_meas]

/-- Finite-dimensional equality of cylinder probabilities for `tildeXi` and `M.xiFrom x`. -/
private theorem measure_tildeXi_fin_eq (x y n : ℕ) (ts : Fin n → ℝ) (a : Fin n → ℕ) :
    P ((fun ω i ↦ tildeXi M x y (ts i) ω) ⁻¹' {a}) =
      P ((fun ω i ↦ M.xiFrom x (ts i) ω) ⁻¹' {a}) := by
  let Aset : (kv : Fin n → ℕ) → (Fin (Finset.univ.sup kv + 1) → ℕ) → Set PathSpace :=
    fun kv s ↦
      {p : PathSpace | ∀ i : Fin n, (p.1 (ts i)).2 = kv i} ∩
      {p : PathSpace | ∀ i : Fin n,
        s ⟨kv i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩ +
          ((p.1 (ts i)).1 - evalNu1 p.1 (p.2 (kv i))) = a i}
  have hAset_meas : ∀ kv s, MeasurableSet (Aset kv s) := fun kv s ↦
    (measurableSet_forall_eq fun i : Fin n ↦
      measurable_snd.comp ((measurable_pi_apply (ts i)).comp measurable_fst)).inter
    (measurableSet_forall_eq fun i : Fin n ↦
      measurable_const.add
        ((measurable_fst.comp ((measurable_pi_apply (ts i)).comp measurable_fst)).sub
          (measurable_evalNu1.comp
            (measurable_fst.prodMk ((measurable_pi_apply (kv i)).comp measurable_snd)))))
  have hsplit_gen : ∀ (f : ℕ → Ω → ℕ) (g : ℝ → Ω → ℕ),
      (∀ t ω, g t ω = f (M.ν₂ t ω) ω + (M.ν₁ t ω - M.ν₁ (M.τ (M.ν₂ t ω) ω) ω)) →
      (∀ j, Measurable (f j)) →
      P ((fun ω i ↦ g (ts i) ω) ⁻¹' {a}) =
        ∑' kv : Fin n → ℕ, ∑' s : Fin (Finset.univ.sup kv + 1) → ℕ,
          P (pathOf M ⁻¹' (Aset kv s) ∩
            {ω | ∀ j : Fin (Finset.univ.sup kv + 1), f j.1 ω = s j}) := by
    intro f g hfg hf
    let E : (kv : Fin n → ℕ) → Set Ω := fun kv ↦
      ⋃ s : Fin (Finset.univ.sup kv + 1) → ℕ,
        (pathOf M ⁻¹' (Aset kv s) ∩
          {ω | ∀ j : Fin (Finset.univ.sup kv + 1), f j.1 ω = s j})
    have hsplit : (fun ω i ↦ g (ts i) ω) ⁻¹' {a} = ⋃ kv : Fin n → ℕ, E kv := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, E, mem_inter_iff, Aset,
        mem_ofPred_eq, pathOf, evalNu1_model]
      constructor
      · intro h
        refine ⟨fun i ↦ M.ν₂ (ts i) ω, fun j ↦ f j.1 ω, ⟨⟨fun _ ↦ rfl, fun i ↦ ?_⟩, fun _ ↦ rfl⟩⟩
        simpa [hfg] using congr_fun h i
      · rintro ⟨kv, s, ⟨⟨hkv, ha⟩, hs⟩⟩
        ext i
        rw [hfg, hkv i]
        have hsi := hs ⟨kv i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
        dsimp only at hsi
        rw [hsi]
        exact ha i
    have hdisj_kv : Pairwise (Disjoint on E) := by
      intro kv₁ kv₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      rcases mem_iUnion.mp h₁ with ⟨_, ⟨⟨hkv₁, _⟩, _⟩⟩
      rcases mem_iUnion.mp h₂ with ⟨_, ⟨⟨hkv₂, _⟩, _⟩⟩
      exact hne (funext fun i ↦ (hkv₁ i).symm.trans (hkv₂ i))
    have hmeas_inner : ∀ kv s, MeasurableSet (pathOf M ⁻¹' (Aset kv s) ∩
        {ω | ∀ j : Fin (Finset.univ.sup kv + 1), f j.1 ω = s j}) := fun kv s ↦
      (measurable_pathOf M (hAset_meas kv s)).inter
        (measurableSet_forall_eq fun j : Fin (Finset.univ.sup kv + 1) ↦ hf j.1)
    rw [hsplit, measure_iUnion hdisj_kv (fun kv ↦ MeasurableSet.iUnion (hmeas_inner kv))]
    refine tsum_congr fun kv ↦ ?_
    have hdisj_s : Pairwise (Disjoint on fun s : Fin (Finset.univ.sup kv + 1) → ℕ ↦
        pathOf M ⁻¹' (Aset kv s) ∩
          {ω | ∀ j : Fin (Finset.univ.sup kv + 1), f j.1 ω = s j}) := by
      intro s₁ s₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      exact hne (funext fun j ↦ (h₁.2 j).symm.trans (h₂.2 j))
    exact measure_iUnion hdisj_s (hmeas_inner kv)
  rw [hsplit_gen (tildePostState M x y) (tildeXi M x y) (tildeXi_apply M x y)
        (measurable_tildePostState M x y),
      hsplit_gen (M.postState x) (M.xiFrom x) (M.xiFrom_apply x) (M.measurable_postState x)]
  refine tsum_congr fun kv ↦ tsum_congr fun s ↦ ?_
  exact measure_path_inter_tildePostState_eq M x y (Finset.univ.sup kv) s (Aset kv s)
    (hAset_meas kv s)

/-- Finite-dimensional distributional equality between `\tilde{\xi}` and `\xi_x`. -/
theorem identDistrib_tildeXi_fin (x y n : ℕ) (ts : Fin n → ℝ) :
    (∀ i, 0 ≤ ts i) →
      IdentDistrib (fun ω i ↦ tildeXi M x y (ts i) ω) (fun ω i ↦ M.xiFrom x (ts i) ω) P P := by
  intro _
  have hf : Measurable (fun ω i ↦ tildeXi M x y (ts i) ω) :=
    Measurable.of_eval fun i ↦ measurable_tildeXi M x y (ts i)
  have hg : Measurable (fun ω i ↦ M.xiFrom x (ts i) ω) :=
    Measurable.of_eval fun i ↦ M.measurable_xiFrom x (ts i)
  refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
  ext S _hS
  have hS_eq : S = ⋃ a : {v : Fin n → ℕ // v ∈ S}, ({a.1} : Set (Fin n → ℕ)) := by
    ext v
    simp
  have hdisj : Pairwise (Disjoint on fun a : {v : Fin n → ℕ // v ∈ S} ↦
      ({a.1} : Set (Fin n → ℕ))) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_singleton]
    exact fun h ↦ hab (Subtype.ext h)
  rw [hS_eq, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _),
    measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _)]
  refine tsum_congr fun a ↦ ?_
  rw [Measure.map_apply hf (measurableSet_singleton _),
    Measure.map_apply hg (measurableSet_singleton _)]
  exact measure_tildeXi_fin_eq M x y n ts a.1

/-- Finite-dimensional distributional equality between `\hat{\xi}` and `\xi_y`. -/
theorem identDistrib_hatXi_fin (x y n : ℕ) (ts : Fin n → ℝ) (hts : ∀ i, 0 ≤ ts i) :
    IdentDistrib (fun ω i ↦ hatXi M x y (ts i) ω) (fun ω i ↦ M.xiFrom y (ts i) ω) P P := by
  have heq : (fun ω i ↦ hatXi M x y (ts i) ω) = (fun ω i ↦ tildeXi M y x (ts i) ω) := by
    ext ω i
    exact hatXi_eq_tildeXi_swap M x y (ts i) ω
  rw [heq]
  exact identDistrib_tildeXi_fin M y x n ts hts

/-- One-dimensional distributional equality between `\tilde{\xi}(t)` and `\xi_x(t)`. -/
theorem identDistrib_tildeXi (x y : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (tildeXi M x y t) (M.xiFrom x t) P P :=
  (identDistrib_tildeXi_fin M x y 1 (fun _ ↦ t) (fun _ ↦ ht)).comp (measurable_pi_apply (0 : Fin 1))

/-- One-dimensional distributional equality between `\hat{\xi}(t)` and `\xi_y(t)`. -/
theorem identDistrib_hatXi (x y : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (hatXi M x y t) (M.xiFrom y t) P P :=
  (identDistrib_hatXi_fin M x y 1 (fun _ ↦ t) (fun _ ↦ ht)).comp (measurable_pi_apply (0 : Fin 1))

/-! ### Lemma 4.4 and Corollary 4.5 -/

/-- **Lemma 4.4**: for any initial states `x y : ℕ`, there exist coupled processes
`\tilde{\xi}` and `\hat{\xi}` having the same finite-dimensional distributions as `\xi_x` and
`\xi_y`, respectively, such that `|\tilde{\xi}(t) - \hat{\xi}(t)| ≤ |x - y|` simultaneously for
all `t ≥ 0` with probability `1`. -/
theorem lemma_5_1_coupling (x y : ℕ) :
    ∃ (ξ_tilde ξ_hat : ℝ → Ω → ℕ),
      (∀ (n : ℕ) (ts : Fin n → ℝ), (∀ i, 0 ≤ ts i) →
        IdentDistrib (fun ω i ↦ ξ_tilde (ts i) ω) (fun ω i ↦ M.xiFrom x (ts i) ω) P P) ∧
      (∀ (n : ℕ) (ts : Fin n → ℝ), (∀ i, 0 ≤ ts i) →
        IdentDistrib (fun ω i ↦ ξ_hat (ts i) ω) (fun ω i ↦ M.xiFrom y (ts i) ω) P P) ∧
      P {ω | ∀ t : ℝ, 0 ≤ t →
        |(ξ_tilde t ω : ℤ) - (ξ_hat t ω : ℤ)| ≤ |(x : ℤ) - (y : ℤ)|} = 1 :=
  ⟨tildeXi M x y, hatXi M x y,
    fun n ts hts ↦ identDistrib_tildeXi_fin M x y n ts hts,
    fun n ts hts ↦ identDistrib_hatXi_fin M x y n ts hts,
    measure_forall_abs_tildeXi_sub_hatXi_le_eq_one M x y⟩

/-- **Corollary 4.5**: for any `x < y`, `z : ℝ`, and `t ≥ 0`,
`P {ω | z < ξ_y(t)} ≤ P {ω | z - |x - y| < ξ_x(t)}`. -/
theorem corollary_1_tail_shift_gt (x y : ℕ) (hxy : x < y) (z t : ℝ) (ht : 0 ≤ t) :
    P {ω | z < (M.xiFrom y t ω : ℝ)} ≤
      P {ω | z - |(x : ℝ) - (y : ℝ)| < (M.xiFrom x t ω : ℝ)} := by
  have habs_xy : |(x : ℝ) - (y : ℝ)| = (y : ℝ) - (x : ℝ) := by
    rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hxy))]
    ring
  have hhat : P {ω | z < (M.xiFrom y t ω : ℝ)} = P {ω | z < (hatXi M x y t ω : ℝ)} :=
    ((identDistrib_hatXi M x y ht).measure_mem_eq
      (MeasurableSet.of_discrete (s := {n : ℕ | z < (n : ℝ)}))).symm
  have htilde :
      P {ω | z - |(x : ℝ) - (y : ℝ)| < (M.xiFrom x t ω : ℝ)} =
        P {ω | z - |(x : ℝ) - (y : ℝ)| < (tildeXi M x y t ω : ℝ)} :=
    ((identDistrib_tildeXi M x y ht).measure_mem_eq
      (MeasurableSet.of_discrete (s := {n : ℕ | z - |(x : ℝ) - (y : ℝ)| < (n : ℝ)}))).symm
  rw [hhat, htilde]
  refine measure_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have habsZ := abs_tildeXi_sub_hatXi_le M x y t ω
  have habsR : |(tildeXi M x y t ω : ℝ) - (hatXi M x y t ω : ℝ)| ≤ (y : ℝ) - (x : ℝ) := by
    rw [← habs_xy]
    exact_mod_cast habsZ
  have hlow := (abs_le.mp habsR).1
  linarith

/-- Non-strict tail-shift comparison form of Corollary 4.5: for any `x ≤ y`,
`z : ℝ`, and `t ≥ 0`,
`P {ω | z ≤ ξ_y(t)} ≤ P {ω | z - (y - x) ≤ ξ_x(t)}`. -/
theorem corollary_1_tail_shift_ge (x y : ℕ) (hxy : x ≤ y) (z t : ℝ) (ht : 0 ≤ t) :
    P {ω | z ≤ (M.xiFrom y t ω : ℝ)} ≤
      P {ω | z - ((y : ℝ) - (x : ℝ)) ≤ (M.xiFrom x t ω : ℝ)} := by
  have hhat : P {ω | z ≤ (M.xiFrom y t ω : ℝ)} = P {ω | z ≤ (hatXi M x y t ω : ℝ)} :=
    ((identDistrib_hatXi M x y ht).measure_mem_eq
      (MeasurableSet.of_discrete (s := {n : ℕ | z ≤ (n : ℝ)}))).symm
  have htilde :
      P {ω | z - ((y : ℝ) - (x : ℝ)) ≤ (M.xiFrom x t ω : ℝ)} =
        P {ω | z - ((y : ℝ) - (x : ℝ)) ≤ (tildeXi M x y t ω : ℝ)} :=
    ((identDistrib_tildeXi M x y ht).measure_mem_eq
      (MeasurableSet.of_discrete (s := {n : ℕ | z - ((y : ℝ) - (x : ℝ)) ≤ (n : ℝ)}))).symm
  rw [hhat, htilde]
  refine measure_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq] at hω ⊢
  have habsZ := abs_tildeXi_sub_hatXi_le M x y t ω
  have habsR : |(tildeXi M x y t ω : ℝ) - (hatXi M x y t ω : ℝ)| ≤ |(x : ℝ) - (y : ℝ)| := by
    exact_mod_cast habsZ
  have hxyR : (x : ℝ) - (y : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hxy)
  have habs_xy : |(x : ℝ) - (y : ℝ)| = (y : ℝ) - (x : ℝ) := by
    rw [abs_of_nonpos hxyR]
    ring
  rw [habs_xy] at habsR
  have hlow := (abs_le.mp habsR).1
  linarith

end Model

end Papers.arxiv_2411_19255
