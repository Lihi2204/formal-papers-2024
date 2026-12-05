module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12199.CylinderPCA
public import Papers.arxiv_2405_12199.GenPolyBounds
public import Papers.arxiv_2405_12199.BondPolyB1B3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bond Percolation Game Weight Function in Regime `(B1)`

Compiled Section 9.2 (`\label{sec:bond_1_wt_fn_steps}`) weight function, pushforward
inequality, stationary zero-draw theorem, and literal Eq. `(9.1)` counterexamples for the
bond percolation envelope PCA $\widehat{E}_{r',s'}$ in the small-parameter regime `(B1)`
(`arXiv:2405.12199`, `Revised_version_25th_August_2025.tex`):

1. **Weight function and pushforward inequality**: `genQ0B1Weight`, `bondB1Weight`,
   `genQ0B1Weight_step_le`, `bondB1Weight_step_le`, and
   `bondEnvPCA_stationary_cylProb_D_eq_zero_B1` (including the $r' = 0$ boundary).
2. **Literal Eq. `(9.1)` (`L1387`) counterexamples**: `bondB1LiteralWeight`,
   `not_bondB1_literal_eq_8_1` (explicit `(1/10000, 1/50)` witness), and
   `not_bondB1_literal_eq_9_1` (arbitrary open thresholds $\varepsilon_1, \varepsilon_2 \in (0,1)$).

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{final_wt_fn_q=0}` (`L1387`, Eq. `(9.1)`), `\label{final_wt_fn_ineq_q=0}`
  (`L1392`, Eq. `(9.2)`), `\label{sec:bond_1_wt_fn_steps}`, `\label{w_{1}_q=0}` (`L1516`).
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 0. Shared Cylinder-Probability and Pushforward Subset Helpers -/

lemma cylProb_rev2 {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) (a b : EnvelopeState) :
    cylProb μ [b, a] = cylProb μ [a, b] := cylProb_reverse hTR [a, b]

lemma cylProb_rev3 {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) (a b c : EnvelopeState) :
    cylProb μ [c, b, a] = cylProb μ [a, b, c] := cylProb_reverse hTR [a, b, c]

lemma cylProb_eq_add_append2 (μ : ProbabilityMeasure (ℤ → EnvelopeState))
    (a b : EnvelopeState) :
    cylProb μ [a, b] = cylProb μ [a, b, .W] + cylProb μ [a, b, .D] + cylProb μ [a, b, .L] :=
  cylProb_eq_add_append μ [a, b]

lemma cylProb_D_eq_sum_middle_D {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hT : IsTransInvariant μ) :
    cylProb μ [.D] =
      cylProb μ [.W, .D, .W] + cylProb μ [.W, .D, .D] + cylProb μ [.W, .D, .L] +
        cylProb μ [.D, .D, .W] + cylProb μ [.D, .D, .D] + cylProb μ [.D, .D, .L] +
        cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] + cylProb μ [.L, .D, .L] := by
  rw [cylProb_eq_add_cons hT [.D], cylProb_eq_add_append2 μ .W .D,
    cylProb_eq_add_append2 μ .D .D, cylProb_eq_add_append2 μ .L .D]
  ring

private def iteEq (a b : EnvelopeState) (v : ℝ) : ℝ := if a = b then v else 0

private lemma iteEq_nonneg {a b : EnvelopeState} {v : ℝ} (hv : 0 ≤ v) : 0 ≤ iteEq a b v := by
  dsimp [iteEq]; split_ifs <;> [exact hv; exact le_rfl]

private lemma iteEq_self (a : EnvelopeState) (v : ℝ) : iteEq a a v = v := by simp [iteEq]

private lemma iteEq_mul (a b : EnvelopeState) (v w : ℝ) : iteEq a b v * w = iteEq a b (v * w) := by
  dsimp [iteEq]; split_ifs <;> simp

private lemma sum_iteEq (x : EnvelopeState) (f : EnvelopeState → ℝ) :
    (∑ a : EnvelopeState, iteEq a x (f a)) = f x := by
  rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [iteEq, h])
    (fun h ↦ absurd (Finset.mem_univ x) h), iteEq_self]

private lemma sum_iteEq_const {α : Type*} [Fintype α] (a b : EnvelopeState) (f : α → ℝ) :
    (∑ i : α, iteEq a b (f i)) = iteEq a b (∑ i, f i) := by
  dsimp [iteEq]; split_ifs <;> simp

private lemma sum4_ite_23 {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ)
    (c : ℝ) (x y : EnvelopeState) :
    ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
        iteEq b₂ x (iteEq b₃ y c) * cylProb μ [b₀, b₁, b₂, b₃] = c * cylProb μ [x, y] := by
  simp only [iteEq_mul, sum_iteEq_const, sum_iteEq, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [← cylProb_eq_sum_cons hT]

private lemma sum4_ite_12 {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ)
    (c : ℝ) (x y : EnvelopeState) :
    ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
        iteEq b₁ x (iteEq b₂ y c) * cylProb μ [b₀, b₁, b₂, b₃] = c * cylProb μ [x, y] := by
  simp only [iteEq_mul, sum_iteEq_const, sum_iteEq, ← Finset.mul_sum]
  have h2 : ∀ a : EnvelopeState, ∑ i : EnvelopeState, cylProb μ [a, x, y, i] =
      cylProb μ [a, x, y] := fun a ↦ by
    rw [show (fun i ↦ cylProb μ [a, x, y, i]) = fun i ↦ cylProb μ ([a, x, y] ++ [i]) from rfl,
      ← cylProb_eq_sum_append μ [a, x, y]]
  simp_rw [h2, ← cylProb_eq_sum_cons hT [x, y]]

private lemma sum4_ite_123 {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ)
    (c : ℝ) (x y z : EnvelopeState) :
    ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
        iteEq b₁ x (iteEq b₂ y (iteEq b₃ z c)) * cylProb μ [b₀, b₁, b₂, b₃] =
      c * cylProb μ [x, y, z] := by
  simp only [iteEq_mul, sum_iteEq_const, sum_iteEq, ← Finset.mul_sum,
    ← cylProb_eq_sum_cons hT [x, y, z]]

private lemma sum4_ite_012 (μ : ProbabilityMeasure (ℤ → EnvelopeState))
    (c : ℝ) (x y z : EnvelopeState) :
    ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
        iteEq b₀ x (iteEq b₁ y (iteEq b₂ z c)) * cylProb μ [b₀, b₁, b₂, b₃] =
      c * cylProb μ [x, y, z] := by
  simp only [iteEq_mul, sum_iteEq_const, sum_iteEq, ← Finset.mul_sum]
  rw [show (fun i ↦ cylProb μ [x, y, z, i]) = fun i ↦ cylProb μ ([x, y, z] ++ [i]) from rfl,
    ← cylProb_eq_sum_append μ [x, y, z]]

private lemma sum4_ite_0123 (μ : ProbabilityMeasure (ℤ → EnvelopeState))
    (c : ℝ) (w x y z : EnvelopeState) :
    ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
        iteEq b₀ w (iteEq b₁ x (iteEq b₂ y (iteEq b₃ z c))) * cylProb μ [b₀, b₁, b₂, b₃] =
      c * cylProb μ [w, x, y, z] := by
  simp only [iteEq_mul, sum_iteEq_const, sum_iteEq]

lemma cylProb_step_sum_subset (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) {n : ℕ} (a : Fin n → EnvelopeState)
    (S : Finset (Fin (n + 1) → EnvelopeState)) :
    ∑ b ∈ S, (∏ j : Fin n, F.φ (b j.castSucc) (b j.succ) (a j)) *
      cylProb μ (List.ofFn b) ≤ cylProb (F.step μ) (List.ofFn a) := by
  rw [cylProb_step_ofFn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun b _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ F.φ_nonneg _ _ _) (cylProb_nonneg μ _)

/-- Single length-4 cylinder transition contribution in the PCA step pushforward of a
length-3 word. -/
noncomputable def tuple4Term (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ a₂ b₀ b₁ b₂ b₃ : EnvelopeState) : ℝ :=
  (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂) * cylProb μ [b₀, b₁, b₂, b₃]

lemma tuple4Term_def (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ a₂ b₀ b₁ b₂ b₃ : EnvelopeState) :
    tuple4Term F μ a₀ a₁ a₂ b₀ b₁ b₂ b₃ =
      (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂) * cylProb μ [b₀, b₁, b₂, b₃] := rfl

/-- Single length-5 cylinder transition contribution in the PCA step pushforward of a
length-4 word. -/
noncomputable def tuple5Term (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState))
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ b₄ : EnvelopeState) : ℝ :=
  (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂ * F.φ b₃ b₄ a₃) * cylProb μ [b₀, b₁, b₂, b₃, b₄]

lemma tuple5Term_def (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ b₄ : EnvelopeState) :
    tuple5Term F μ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ b₄ =
      (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂ * F.φ b₃ b₄ a₃) *
        cylProb μ [b₀, b₁, b₂, b₃, b₄] := rfl

lemma tuple3_le_cylProb_step_pair (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ b₀ b₁ b₂ : EnvelopeState) :
    (F.φ b₀ b₁ a₀ * F.φ b₁ b₂ a₁) * cylProb μ [b₀, b₁, b₂] ≤ cylProb (F.step μ) [a₀, a₁] := by
  simpa [Fin.prod_univ_two] using cylProb_step_sum_subset F μ ![a₀, a₁] {![b₀, b₁, b₂]}

lemma tuple4_le_cylProb_step_triple (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ a₂ b₀ b₁ b₂ b₃ : EnvelopeState) :
    tuple4Term F μ a₀ a₁ a₂ b₀ b₁ b₂ b₃ ≤ cylProb (F.step μ) [a₀, a₁, a₂] := by
  simpa [tuple4Term, Fin.prod_univ_three, mul_assoc] using
    cylProb_step_sum_subset F μ ![a₀, a₁, a₂] {![b₀, b₁, b₂, b₃]}

private lemma tuple4_vec_ne {t₁ t₂ : EnvelopeState × EnvelopeState × EnvelopeState × EnvelopeState}
    (hne : t₁ ≠ t₂) :
    (![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2] : Fin 4 → EnvelopeState) ≠
      ![t₂.1, t₂.2.1, t₂.2.2.1, t₂.2.2.2] := fun h ↦ hne <| by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  ext <;> assumption

private lemma tuple4_pair_le_cylProb_step_triple (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ a₂ : EnvelopeState)
    (t₁ t₂ : EnvelopeState × EnvelopeState × EnvelopeState × EnvelopeState) (hne : t₁ ≠ t₂) :
    tuple4Term F μ a₀ a₁ a₂ t₁.1 t₁.2.1 t₁.2.2.1 t₁.2.2.2 +
        tuple4Term F μ a₀ a₁ a₂ t₂.1 t₂.2.1 t₂.2.2.1 t₂.2.2.2 ≤
      cylProb (F.step μ) [a₀, a₁, a₂] := by
  simpa [tuple4Term, Fin.prod_univ_three, Finset.sum_pair (tuple4_vec_ne hne), mul_assoc] using
    cylProb_step_sum_subset F μ ![a₀, a₁, a₂]
      {![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2], ![t₂.1, t₂.2.1, t₂.2.2.1, t₂.2.2.2]}

private lemma tuple4_triple_le_cylProb_step_triple (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ a₂ : EnvelopeState)
    (t₁ t₂ t₃ : EnvelopeState × EnvelopeState × EnvelopeState × EnvelopeState)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    tuple4Term F μ a₀ a₁ a₂ t₁.1 t₁.2.1 t₁.2.2.1 t₁.2.2.2 +
        (tuple4Term F μ a₀ a₁ a₂ t₂.1 t₂.2.1 t₂.2.2.1 t₂.2.2.2 +
          tuple4Term F μ a₀ a₁ a₂ t₃.1 t₃.2.1 t₃.2.2.1 t₃.2.2.2) ≤
      cylProb (F.step μ) [a₀, a₁, a₂] := by
  have h1 : (![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2] : Fin 4 → EnvelopeState) ∉
      ({![t₂.1, t₂.2.1, t₂.2.2.1, t₂.2.2.2], ![t₃.1, t₃.2.1, t₃.2.2.1, t₃.2.2.2]} :
        Finset (Fin 4 → EnvelopeState)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨tuple4_vec_ne h12, tuple4_vec_ne h13⟩
  simpa [tuple4Term, Fin.prod_univ_three, Finset.sum_insert h1,
    Finset.sum_pair (tuple4_vec_ne h23), mul_assoc] using
    cylProb_step_sum_subset F μ ![a₀, a₁, a₂]
      {![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2], ![t₂.1, t₂.2.1, t₂.2.2.1, t₂.2.2.2],
        ![t₃.1, t₃.2.1, t₃.2.2.1, t₃.2.2.2]}

lemma tuple5_le_cylProb_step_quad (F : OneDimPCA EnvelopeState)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ b₄ : EnvelopeState) :
    tuple5Term F μ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ b₄ ≤ cylProb (F.step μ) [a₀, a₁, a₂, a₃] := by
  simpa [tuple5Term, Fin.prod_univ_four, mul_assoc] using
    cylProb_step_sum_subset F μ ![a₀, a₁, a₂, a₃] {![b₀, b₁, b₂, b₃, b₄]}

lemma min_coeff_cons_triple_le_cylProb_step (F : OneDimPCA EnvelopeState)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ)
    (a₀ a₁ a₂ b₁ b₂ b₃ : EnvelopeState) (m : ℝ)
    (hm : ∀ x : EnvelopeState, m ≤ F.φ x b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂) :
    m * cylProb μ [b₁, b₂, b₃] ≤ cylProb (F.step μ) [a₀, a₁, a₂] := by
  let f : EnvelopeState → Fin 4 → EnvelopeState := fun x ↦ ![x, b₁, b₂, b₃]
  have hf : Function.Injective f := fun x y hxy ↦ by simpa [f] using congrFun hxy 0
  have h := cylProb_step_sum_subset F μ ![a₀, a₁, a₂] (Finset.univ.image f)
  rw [Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)] at h
  simp only [f, List.ofFn_succ, List.ofFn_zero, Fin.prod_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hsum : m * cylProb μ [b₁, b₂, b₃] ≤
      ∑ x : EnvelopeState, (F.φ x b₁ a₀ * F.φ b₁ b₂ a₁ * F.φ b₂ b₃ a₂) *
        cylProb μ [x, b₁, b₂, b₃] := by
    rw [cylProb_eq_sum_cons hT [b₁, b₂, b₃], Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hm x) (cylProb_nonneg μ _)
  exact hsum.trans h

/-! ### 1. Section 9.2: Small-Parameter Bond Regime `(B1)` -/

/-- Final weight function Eq. `(9.1)` on $\mathcal{M}$ for the small-parameter bond regime `(B1)`
(written with the `+2(2s' - s'^2)(1 - s')` leading coefficient matching Eq. `(9.21)`). -/
noncomputable def bondB1Weight (r' s' : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  cylProb μ [.D] + cylProb μ [.W, .D] +
    (1 - (1 - r' - s') * (2 * (2 * s' - s' ^ 2) * (1 - s') + r' +
      (2 * s' - s' ^ 2) ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') -
      (2 * s' - s' ^ 2) ^ 2 * r' - 5 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s'))) *
      cylProb μ [.L, .W, .D] -
    (1 - r' - s') * (2 * (2 * s' - s' ^ 2) * (1 - s') - 4 * r' +
      (2 * s' - s' ^ 2) ^ 2 * (1 - s') + 3 * r' ^ 2 / (1 - s') +
      2 * (2 * s' - s' ^ 2) * r' - 2 * (2 * s' - s' ^ 2) ^ 2 * r' -
      6 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s')) * cylProb μ [.L, .D] -
    (1 - r' - s') * (3 * r' + 2 * (2 * s' - s' ^ 2) ^ 2 * (1 - s') +
      2 * r' ^ 2 / (1 - s') - (2 * s' - s' ^ 2) * r' -
      2 * (2 * s' - s' ^ 2) ^ 2 * r' - 4 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s') -
      r' ^ 3 / (1 - s') ^ 2) * cylProb μ [.L, .D, .W] -
    (1 - s') * (1 - r' - s') * ((1 - s') ^ 2 - r' ^ 2 + (2 * s' - s' ^ 2) * r' ^ 2) *
      cylProb μ [.L, .D, .L]

/-- Generalized $q = 0$ weight function $w_1(\mu)$ of Eq. `(9.21)` on $\mathcal{M}$. -/
noncomputable def genQ0B1Weight (p r : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  cylProb μ [.D] + cylProb μ [.W, .D] + (1 - bondB1CoeffLWD p r) * cylProb μ [.L, .W, .D] -
    bondB1CoeffLD p r * cylProb μ [.L, .D] - bondB1CoeffLDW p r * cylProb μ [.L, .D, .W] -
    bondB1CoeffLDL p r * cylProb μ [.L, .D, .L]

/-- Algebraic identification between `bondB1Weight r' s' μ` and
`genQ0B1Weight (2 * s' - s' ^ 2) (r' / (1 - s')) μ` whenever $s' \ne 1$. -/
theorem bondB1Weight_eq_genQ0B1Weight {r' s' : ℝ} (hs' : s' ≠ 1)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    bondB1Weight r' s' μ = genQ0B1Weight (2 * s' - s' ^ 2) (r' / (1 - s')) μ := by
  have h1s : 1 - s' ≠ 0 := sub_ne_zero.mpr hs'.symm
  dsimp [bondB1Weight, genQ0B1Weight]
  rw [bondB1CoeffLWD_def, bondB1CoeffLD_def, bondB1CoeffLDW_def, bondB1CoeffLDL_def]
  field_simp [h1s]; ring

private lemma genEnvPCA_q0_step_D {p r : ℝ} (hpqr : GenProbBounds p 0 r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((genEnvPCA p 0 r hpqr).step μ) [.D] =
      2 * (1 - p) * (1 - r) * cylProb μ [.W, .D] +
        2 * (1 - p) * r * (1 - r) * cylProb μ [.L, .D] +
        (1 - p) * (1 - r ^ 2) * cylProb μ [.D, .D] := by
  rw [cylProb_step_singleton]
  simp only [EnvelopeState.sum_univ, genEnvPCA_φ, genEnvTrans_W_W_D, genEnvTrans_W_D_D,
    genEnvTrans_W_L_D, genEnvTrans_D_W_D, genEnvTrans_D_D_D, genEnvTrans_D_L_D,
    genEnvTrans_L_W_D, genEnvTrans_L_D_D, genEnvTrans_L_L_D, sub_zero, zero_mul, add_zero,
    zero_add]
  rw [cylProb_rev2 hTR .W .D, cylProb_rev2 hTR .L .D]; ring

private lemma genEnvPCA_q0_step_WD {p r : ℝ} (hpqr : GenProbBounds p 0 r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((genEnvPCA p 0 r hpqr).step μ) [.W, .D] =
      2 * p * (1 - p) * (1 - r) * cylProb μ [.W, .D] +
        p * (1 - p) * (1 - r) * (1 + r) * cylProb μ [.D, .D] +
        (1 - p + r + p * r - r ^ 2 + p * r ^ 2 - r ^ 3 + p * r ^ 3) * (1 - p) * (1 - r) *
          cylProb μ [.L, .D] -
        r * (1 - p) ^ 2 * (1 - r) ^ 2 * cylProb μ [.L, .D, .W] -
        (1 - r) ^ 2 * (1 - p) ^ 2 * cylProb μ [.L, .D, .L] +
        (1 - p) ^ 2 * (1 - r) ^ 2 * cylProb μ [.L, .W, .D] -
        r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * cylProb μ [.W, .L, .D] -
        r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * cylProb μ [.D, .L, .D] := by
  have hLLD : cylProb μ [.L, .L, .D] = cylProb μ [.L, .D, .W] + cylProb μ [.L, .D, .D] +
      cylProb μ [.L, .D, .L] - cylProb μ [.W, .L, .D] - cylProb μ [.D, .L, .D] := by
    linarith [cylProb_eq_add_cons hTR.1 [.L, .D], cylProb_eq_add_append2 μ .L .D]
  have hWDW : cylProb μ [.W, .D, .W] =
      cylProb μ [.W, .D] - cylProb μ [.W, .D, .D] - cylProb μ [.W, .D, .L] := by
    linarith [cylProb_eq_add_append2 μ .W .D]
  have hWWD : cylProb μ [.W, .W, .D] =
      cylProb μ [.W, .D] - cylProb μ [.D, .W, .D] - cylProb μ [.L, .W, .D] := by
    linarith [cylProb_eq_add_cons hTR.1 [.W, .D]]
  have hDDD : cylProb μ [.D, .D, .D] =
      cylProb μ [.D, .D] - cylProb μ [.W, .D, .D] - cylProb μ [.L, .D, .D] := by
    linarith [cylProb_eq_add_cons hTR.1 [.D, .D]]
  rw [cylProb_step_pair]
  simp only [EnvelopeState.sum_univ, genEnvPCA_φ, genEnvTrans_W_W_W, genEnvTrans_W_W_D,
    genEnvTrans_W_D_W, genEnvTrans_W_D_D, genEnvTrans_W_L_W, genEnvTrans_W_L_D,
    genEnvTrans_D_W_W, genEnvTrans_D_W_D, genEnvTrans_D_D_W, genEnvTrans_D_D_D,
    genEnvTrans_D_L_W, genEnvTrans_D_L_D, genEnvTrans_L_W_W, genEnvTrans_L_W_D,
    genEnvTrans_L_D_W, genEnvTrans_L_D_D, genEnvTrans_L_L_W, genEnvTrans_L_L_D,
    sub_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [hLLD, hWDW, hWWD, hDDD, cylProb_rev3 hTR .L .D .W, cylProb_rev3 hTR .L .D .D,
    cylProb_rev3 hTR .D .D .W, cylProb_eq_add_append2 μ .L .D]
  ring

private noncomputable def b1LwdUpperCoeff (p r : ℝ) (b₀ b₁ b₂ b₃ : EnvelopeState) : ℝ :=
  iteEq b₂ .L (iteEq b₃ .D ((1 - p) * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r))) +
    iteEq b₁ .D (iteEq b₂ .D ((1 - p) * r * p * (1 - p) * (1 - r) * (1 + r))) +
    iteEq b₁ .L (iteEq b₂ .W (iteEq b₃ .D
      ((1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r)))) +
    iteEq b₀ .L (iteEq b₁ .W (iteEq b₂ .D ((1 - p) * r * p * (1 - p) * (1 - r ^ 2)))) +
    iteEq b₁ .L (iteEq b₂ .D (iteEq b₃ .L
      ((1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r)))) +
    iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .L ((1 - p) * p * (1 - p) * r * (1 - r)))) +
    iteEq b₂ .D (iteEq b₃ .W ((1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r))) +
    iteEq b₀ .W (iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .W
      ((p * (1 - p) - (1 - p) * r * (1 - r * (1 - p))) * (1 - p) * (1 - r))))) +
    iteEq b₀ .W (iteEq b₁ .W (iteEq b₂ .W (iteEq b₃ .D (p * (1 - p) ^ 2 * (1 - r) ^ 2)))) +
    iteEq b₂ .W (iteEq b₃ .D ((1 - p) * r * p * (1 - p) * (1 - r))) +
    iteEq b₁ .L (iteEq b₂ .D (iteEq b₃ .D
      (r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)))) +
    iteEq b₀ .W (iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .D (p * (1 - p) ^ 2 * (1 - r) * (1 + r))))) +
    iteEq b₀ .D (iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .D
      (p * r * (1 - p) ^ 2 * (1 - r) * (1 + r)))))

private lemma b1_phi_L_le {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20)
    (a b : EnvelopeState) :
    genEnvTrans p 0 r a b .L ≤ 1 - p ∧
      ((a ≠ .W ∨ b ≠ .W) → genEnvTrans p 0 r a b .L ≤ (1 - p) * r) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  have hr2 : r ^ 2 ≤ r := by nlinarith
  cases a <;> cases b <;> simp only [genEnvTrans_W_W_L, genEnvTrans_W_D_L, genEnvTrans_W_L_L,
    genEnvTrans_D_W_L, genEnvTrans_D_D_L, genEnvTrans_D_L_L, genEnvTrans_L_W_L,
    genEnvTrans_L_D_L, genEnvTrans_L_L_L, sub_zero, zero_add, ne_eq, not_true_eq_false,
    or_self, IsEmpty.forall_iff, reduceCtorEq, not_false_eq_true, or_true, true_or,
    forall_true_left] <;> constructor <;> first | trivial | nlinarith

private lemma b1_phi_W_le {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20)
    (a b : EnvelopeState) :
    genEnvTrans p 0 r a b .W ≤ 1 ∧
      ((a ≠ .L ∨ b ≠ .L) → genEnvTrans p 0 r a b .W ≤ p + (1 - p) * (1 - r)) := by
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  have h1p : 0 ≤ 1 - p := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  cases a <;> cases b <;> simp only [genEnvTrans_W_W_W, genEnvTrans_W_D_W, genEnvTrans_W_L_W,
    genEnvTrans_D_W_W, genEnvTrans_D_D_W, genEnvTrans_D_L_W, genEnvTrans_L_W_W,
    genEnvTrans_L_D_W, genEnvTrans_L_L_W, sub_zero, ne_eq, reduceCtorEq, not_false_eq_true,
    or_true, true_or, forall_true_left, not_true_eq_false, or_self, IsEmpty.forall_iff] <;>
    constructor <;> first | trivial | nlinarith

private lemma b1LwdUpperCoeff_ge {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 20)
    (hr : 0 ≤ r ∧ r ≤ 1 / 20) (b₀ b₁ b₂ b₃ : EnvelopeState) :
    genEnvTrans p 0 r b₀ b₁ .L * genEnvTrans p 0 r b₁ b₂ .W * genEnvTrans p 0 r b₂ b₃ .D ≤
      b1LwdUpperCoeff p r b₀ b₁ b₂ b₃ := by
  by_cases hwwdw : b₀ = .W ∧ b₁ = .W ∧ b₂ = .D ∧ b₃ = .W
  · rcases hwwdw with ⟨rfl, rfl, rfl, rfl⟩
    simp [b1LwdUpperCoeff, iteEq]; ring_nf; exact le_rfl
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  have h1p : 0 ≤ 1 - p := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h1rpr : 0 ≤ 1 - r + p * r := by nlinarith
  have hwpos : 0 ≤ p + (1 - p) * (1 - r) := by positivity
  have hrle : r ≤ p + (1 - p) * (1 - r) := by nlinarith
  have hbL := b1_phi_L_le ⟨hp0, hp1⟩ ⟨hr0, hr1⟩
  have hbW := b1_phi_W_le ⟨hp0, hp1⟩ ⟨hr0, hr1⟩
  have hgb : ∀ x y z, 0 ≤ genEnvTrans p 0 r x y z :=
    fun x y z ↦ genEnvTrans_nonneg ⟨hp0, le_rfl, by linarith, hr0, by linarith⟩ x y z
  dsimp [b1LwdUpperCoeff]
  set t1 := iteEq b₂ .L (iteEq b₃ .D ((1 - p) * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r)))
  set t2 := iteEq b₁ .D (iteEq b₂ .D ((1 - p) * r * p * (1 - p) * (1 - r) * (1 + r)))
  set t3 := iteEq b₁ .L (iteEq b₂ .W (iteEq b₃ .D
    ((1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r))))
  set t4 := iteEq b₀ .L (iteEq b₁ .W (iteEq b₂ .D ((1 - p) * r * p * (1 - p) * (1 - r ^ 2))))
  set t5 := iteEq b₁ .L (iteEq b₂ .D (iteEq b₃ .L
    ((1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r))))
  set t6 := iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .L ((1 - p) * p * (1 - p) * r * (1 - r))))
  set t7 := iteEq b₂ .D (iteEq b₃ .W ((1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r)))
  set t8 := iteEq b₀ .W (iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .W
    ((p * (1 - p) - (1 - p) * r * (1 - r * (1 - p))) * (1 - p) * (1 - r)))))
  set t9 := iteEq b₀ .W (iteEq b₁ .W (iteEq b₂ .W (iteEq b₃ .D (p * (1 - p) ^ 2 * (1 - r) ^ 2))))
  set t10 := iteEq b₂ .W (iteEq b₃ .D ((1 - p) * r * p * (1 - p) * (1 - r)))
  set t11 := iteEq b₁ .L (iteEq b₂ .D (iteEq b₃ .D
    (r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r))))
  set t12 := iteEq b₀ .W (iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .D
    (p * (1 - p) ^ 2 * (1 - r) * (1 + r)))))
  set t13 := iteEq b₀ .D (iteEq b₁ .W (iteEq b₂ .D (iteEq b₃ .D
    (p * r * (1 - p) ^ 2 * (1 - r) * (1 + r)))))
  change _ ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 + t11 + t12 + t13
  have h8 : t8 = 0 := by
    dsimp [t8, iteEq]; split_ifs with c0 c1 c2 c3
    · exact absurd ⟨c0, c1, c2, c3⟩ hwwdw
    all_goals rfl
  have hnn : 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧ 0 ≤ t5 ∧ 0 ≤ t6 ∧ 0 ≤ t7 ∧
      0 ≤ t9 ∧ 0 ≤ t10 ∧ 0 ≤ t11 ∧ 0 ≤ t12 ∧ 0 ≤ t13 := by
    dsimp [t1, t2, t3, t4, t5, t6, t7, t9, t10, t11, t12, t13]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat' first | exact iteEq_nonneg (by positivity) | apply iteEq_nonneg
  have hstep : ∀ {a b c d x y : ℝ}, a ≤ c → b ≤ d → 0 ≤ b → 0 ≤ c → 0 ≤ x →
      c * d * x = y → a * b * x ≤ y := fun {a b c d x y} hac hbd hb0 hc0 hx0 hid ↦ by
    calc a * b * x ≤ (c * d) * x := mul_le_mul_of_nonneg_right (mul_le_mul hac hbd hb0 hc0) hx0
      _ = y := hid
  cases b₂ <;> cases b₃
  case W.W | W.L | L.W | L.L =>
    simp only [genEnvTrans_W_W_D, genEnvTrans_W_L_D, genEnvTrans_L_W_D, genEnvTrans_L_L_D, mul_zero]
    linarith
  case L.D =>
    have ht1 : t1 = (1 - p) * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) := by
      simp [t1, iteEq_self]
    have hLW : genEnvTrans p 0 r b₀ b₁ .L * genEnvTrans p 0 r b₁ .L .W ≤
        (1 - p) * (p + (1 - p) * (1 - r)) := by
      rcases eq_or_ne b₁ .L with rfl | hb1
      · have hm := mul_le_mul ((hbL b₀ .L).2 (Or.inr (by decide))) (hbW .L .L).1
          (hgb _ _ _) (by positivity)
        rw [mul_one] at hm; exact hm.trans (mul_le_mul_of_nonneg_left hrle h1p)
      · exact mul_le_mul (hbL b₀ b₁).1 ((hbW b₁ .L).2 (Or.inl hb1)) (hgb _ _ _) h1p
    have hm := mul_le_mul_of_nonneg_right hLW (show 0 ≤ (1 - p) * r * (1 - r) by positivity)
    rw [genEnvTrans_L_D_D, sub_zero]; linarith [show ((1 - p) * (p + (1 - p) * (1 - r))) *
      ((1 - p) * r * (1 - r)) = t1 by rw [ht1]; ring]
  case D.W =>
    have ht7 : t7 = (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r) := by
      simp [t7, iteEq_self]
    have h01 : b₀ ≠ .W ∨ b₁ ≠ .W := not_and_or.mp fun ⟨ha, hb⟩ ↦ hwwdw ⟨ha, hb, rfl, rfl⟩
    have hm := hstep ((hbL b₀ b₁).2 h01) ((hbW b₁ .D).2 (Or.inr (by decide))) (hgb _ _ _)
      (by positivity) (show 0 ≤ (1 - p) * (1 - r) by positivity)
      (show ((1 - p) * r * (p + (1 - p) * (1 - r))) * ((1 - p) * (1 - r)) = t7 by rw [ht7]; ring)
    rw [genEnvTrans_D_W_D, sub_zero]; linarith
  case W.D =>
    rw [genEnvTrans_W_D_D, sub_zero]
    cases b₁
    case L =>
      have ht3 : t3 = (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r) := by
        simp [t3, iteEq_self]
      have hm := hstep ((hbL b₀ .L).2 (Or.inr (by decide))) le_rfl hwpos (by positivity)
        (show 0 ≤ (1 - p) * (1 - r) by positivity)
        (show (1 - p) * r * (p + (1 - p) * (1 - r)) * ((1 - p) * (1 - r)) = t3 by rw [ht3]; ring)
      rw [genEnvTrans_L_W_W, sub_zero]; linarith
    case D =>
      have ht10 : t10 = (1 - p) * r * p * (1 - p) * (1 - r) := by simp [t10, iteEq_self]
      have hm := hstep ((hbL b₀ .D).2 (Or.inr (by decide))) le_rfl hp0 (by positivity)
        (show 0 ≤ (1 - p) * (1 - r) by positivity)
        (show (1 - p) * r * p * ((1 - p) * (1 - r)) = t10 by rw [ht10]; ring)
      rw [genEnvTrans_D_W_W]; linarith
    case W =>
      have ht10 : t10 = (1 - p) * r * p * (1 - p) * (1 - r) := by simp [t10, iteEq_self]
      cases b₀
      case L =>
        have hid : genEnvTrans p 0 r .L .W .L * genEnvTrans p 0 r .W .W .W *
            ((1 - p) * (1 - r)) = t10 := by
          simp only [genEnvTrans_L_W_L, genEnvTrans_W_W_W, sub_zero, zero_add, ht10]; ring
        linarith
      case D =>
        have hid : genEnvTrans p 0 r .D .W .L * genEnvTrans p 0 r .W .W .W *
            ((1 - p) * (1 - r)) = t10 := by
          simp only [genEnvTrans_D_W_L, genEnvTrans_W_W_W, sub_zero, ht10]; ring
        linarith
      case W =>
        have ht9 : t9 = p * (1 - p) ^ 2 * (1 - r) ^ 2 := by simp [t9, iteEq_self]
        have hid : genEnvTrans p 0 r .W .W .L * genEnvTrans p 0 r .W .W .W *
            ((1 - p) * (1 - r)) = t9 + t10 := by
          simp only [genEnvTrans_W_W_L, genEnvTrans_W_W_W, ht9, ht10]; ring
        linarith
  case D.L =>
    rw [genEnvTrans_D_L_D, sub_zero]
    cases b₁
    case L =>
      have ht5 : t5 = (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) := by
        simp [t5, iteEq_self]
      have hm := hstep ((hbL b₀ .L).2 (Or.inr (by decide))) le_rfl hwpos (by positivity)
        (show 0 ≤ (1 - p) * r * (1 - r) by positivity) (show (1 - p) * r *
          (p + (1 - p) * (1 - r)) * ((1 - p) * r * (1 - r)) = t5 by rw [ht5]; ring)
      rw [genEnvTrans_L_D_W, sub_zero]; linarith
    case D =>
      have ht2 : t2 = (1 - p) * r * p * (1 - p) * (1 - r) * (1 + r) := by simp [t2, iteEq_self]
      have hm := hstep ((hbL b₀ .D).2 (Or.inr (by decide))) le_rfl hp0 (by positivity)
        (show 0 ≤ (1 - p) * r * (1 - r) by positivity) rfl
      have hm2 : (1 - p) * r * p * ((1 - p) * r * (1 - r)) ≤ t2 := by
        have : r ≤ 1 + r := by linarith
        rw [ht2]; nlinarith [show 0 ≤ (1 - p) ^ 2 * r * p * (1 - r) by positivity]
      rw [genEnvTrans_D_D_W]; linarith
    case W =>
      have ht6 : t6 = (1 - p) * p * (1 - p) * r * (1 - r) := by simp [t6, iteEq_self]
      have hm := hstep (hbL b₀ .W).1 le_rfl hp0 (by positivity)
        (show 0 ≤ (1 - p) * r * (1 - r) by positivity)
        (show (1 - p) * p * ((1 - p) * r * (1 - r)) = t6 by rw [ht6]; ring)
      rw [genEnvTrans_W_D_W]; linarith
  case D.D =>
    rw [genEnvTrans_D_D_D, sub_zero]
    cases b₁
    case L =>
      have ht11 : t11 = r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r) := by
        simp [t11, iteEq_self]
      have hm := hstep ((hbL b₀ .L).2 (Or.inr (by decide))) le_rfl h1rpr (by positivity)
        (show 0 ≤ (1 - p) * (1 - r ^ 2) by positivity)
        (show (1 - p) * r * (1 - r + p * r) * ((1 - p) * (1 - r ^ 2)) = t11 by rw [ht11]; ring)
      have hW : genEnvTrans p 0 r .L .D .W = 1 - r + p * r := by simp; ring
      rw [hW]; linarith
    case D =>
      have ht2 : t2 = (1 - p) * r * p * (1 - p) * (1 - r) * (1 + r) := by simp [t2, iteEq_self]
      have hm := hstep ((hbL b₀ .D).2 (Or.inr (by decide))) le_rfl hp0 (by positivity)
        (show 0 ≤ (1 - p) * (1 - r ^ 2) by positivity)
        (show (1 - p) * r * p * ((1 - p) * (1 - r ^ 2)) = t2 by rw [ht2]; ring)
      rw [genEnvTrans_D_D_W]; linarith
    case W =>
      cases b₀
      case L =>
        have ht4 : t4 = (1 - p) * r * p * (1 - p) * (1 - r ^ 2) := by simp [t4, iteEq_self]
        have hid : genEnvTrans p 0 r .L .W .L * genEnvTrans p 0 r .W .D .W *
            ((1 - p) * (1 - r ^ 2)) = t4 := by
          simp only [genEnvTrans_L_W_L, genEnvTrans_W_D_W, sub_zero, zero_add, ht4]; ring
        linarith
      case D =>
        have ht13 : t13 = p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) := by simp [t13, iteEq_self]
        have hid : genEnvTrans p 0 r .D .W .L * genEnvTrans p 0 r .W .D .W *
            ((1 - p) * (1 - r ^ 2)) = t13 := by
          simp only [genEnvTrans_D_W_L, genEnvTrans_W_D_W, sub_zero, ht13]; ring
        linarith
      case W =>
        have ht12 : t12 = p * (1 - p) ^ 2 * (1 - r) * (1 + r) := by simp [t12, iteEq_self]
        have hid : genEnvTrans p 0 r .W .W .L * genEnvTrans p 0 r .W .D .W *
            ((1 - p) * (1 - r ^ 2)) = t12 := by
          simp only [genEnvTrans_W_W_L, genEnvTrans_W_D_W, ht12]; ring
        linarith

private lemma b1LwdUpper_sum_eq (p r : ℝ)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    ∑ b₀ : EnvelopeState, ∑ b₁ : EnvelopeState, ∑ b₂ : EnvelopeState, ∑ b₃ : EnvelopeState,
        b1LwdUpperCoeff p r b₀ b₁ b₂ b₃ * cylProb μ [b₀, b₁, b₂, b₃] =
      (1 - p) * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) * cylProb μ [.L, .D] +
        (1 - p) * r * p * (1 - p) * (1 - r) * (1 + r) * cylProb μ [.D, .D] +
        (1 - p) * r * (1 - p) * (1 - r) * (1 + p - r + 2 * p * r) * cylProb μ [.L, .W, .D] +
        (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) * cylProb μ [.L, .D, .L] +
        (1 - p) * p * (1 - p) * r * (1 - r) * cylProb μ [.L, .D, .W] +
        (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r) * cylProb μ [.W, .D] +
        (p * (1 - p) - (1 - p) * r * (1 - r * (1 - p))) * (1 - p) * (1 - r) *
          cylProb μ [.W, .W, .D, .W] +
        p * (1 - p) ^ 2 * (1 - r) ^ 2 * cylProb μ [.W, .W, .W, .D] +
        (1 - p) * r * p * (1 - p) * (1 - r) * cylProb μ [.W, .D] +
        r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.L, .D, .D] +
        p * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] +
        p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.D, .W, .D, .D] := by
  simp only [b1LwdUpperCoeff, add_mul, Finset.sum_add_distrib, sum4_ite_23 hTR.1,
    sum4_ite_12 hTR.1, sum4_ite_123 hTR.1, sum4_ite_012, sum4_ite_0123]
  rw [cylProb_rev3 hTR .L .D .W, cylProb_rev2 hTR .W .D]; ring

private lemma genEnvPCA_q0_step_LWD_le {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 20)
    (hr : 0 ≤ r ∧ r ≤ 1 / 20) (hpqr : GenProbBounds p 0 r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((genEnvPCA p 0 r hpqr).step μ) [.L, .W, .D] ≤
      (1 - p) * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) * cylProb μ [.L, .D] +
        (1 - p) * r * p * (1 - p) * (1 - r) * (1 + r) * cylProb μ [.D, .D] +
        (1 - p) * r * (1 - p) * (1 - r) * (1 + p - r + 2 * p * r) * cylProb μ [.L, .W, .D] +
        (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) * cylProb μ [.L, .D, .L] +
        (1 - p) * p * (1 - p) * r * (1 - r) * cylProb μ [.L, .D, .W] +
        (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r) * cylProb μ [.W, .D] +
        (p * (1 - p) - (1 - p) * r * (1 - r * (1 - p))) * (1 - p) * (1 - r) *
          cylProb μ [.W, .W, .D, .W] +
        p * (1 - p) ^ 2 * (1 - r) ^ 2 * cylProb μ [.W, .W, .W, .D] +
        (1 - p) * r * p * (1 - p) * (1 - r) * cylProb μ [.W, .D] +
        r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.L, .D, .D] +
        p * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] +
        p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.D, .W, .D, .D] := by
  rw [cylProb_step_triple, ← b1LwdUpper_sum_eq p r hTR]
  refine Finset.sum_le_sum fun b₀ _ ↦ Finset.sum_le_sum fun b₁ _ ↦
    Finset.sum_le_sum fun b₂ _ ↦ Finset.sum_le_sum fun b₃ _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (b1LwdUpperCoeff_ge hp hr b₀ b₁ b₂ b₃) (cylProb_nonneg μ _)

private lemma genEnvPCA_q0_w0_step_le {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 20)
    (hr : 0 ≤ r ∧ r ≤ 1 / 20) (hpqr : GenProbBounds p 0 r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    cylProb ((genEnvPCA p 0 r hpqr).step μ) [.D] +
        cylProb ((genEnvPCA p 0 r hpqr).step μ) [.W, .D] +
        cylProb ((genEnvPCA p 0 r hpqr).step μ) [.L, .W, .D] ≤
      cylProb μ [.D] + cylProb μ [.W, .D] + cylProb μ [.L, .W, .D] +
        (1 - p) * (1 - r) * (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r +
          6 * p * r ^ 2 - 3 * p ^ 2 * r ^ 2) *
          (cylProb μ [.W, .D] - cylProb μ [.W, .W, .D, .D] - cylProb μ [.D, .W, .D, .D] -
            cylProb μ [.W, .D, .L]) -
        (1 - (1 + p + p * r - p ^ 2 * r) * (1 - p) * (1 - r) * (1 + r)) * cylProb μ [.D, .D] -
        bondB1CoeffLD p r * cylProb μ [.L, .D] - bondB1CoeffLDW p r * cylProb μ [.L, .D, .W] -
        bondB1CoeffLDL p r * cylProb μ [.L, .D, .L] - bondB1CoeffLWD p r * cylProb μ [.L, .W, .D] -
        r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * cylProb μ [.W, .L, .D] -
        r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * cylProb μ [.D, .L, .D] +
        (p - r + r ^ 2 * (1 - p)) * (1 - p) ^ 2 * (1 - r) * cylProb μ [.W, .W, .D, .W] +
        p * (1 - p) ^ 2 * (1 - r) ^ 2 * cylProb μ [.W, .W, .W, .D] +
        (1 - p) * (1 - r) * (p - r - 3 * p ^ 2 - 3 * r ^ 2 - p * r + 2 * p ^ 2 * r +
          6 * p * r ^ 2) * cylProb μ [.W, .W, .D, .D] := by
  have hib := bondB1_intermediate_bounds hp hr
  have hLWD := genEnvPCA_q0_step_LWD_le hp hr hpqr hTR
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  have h1p : 0 ≤ 1 - p := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have ha : 0 ≤ 1 - 7 * p * r := by nlinarith
  have hb : 0 ≤ 1 - 2 * p := by linarith
  let cWD := (1 - p) * (1 - r) * (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r +
    6 * p * r ^ 2 - 3 * p ^ 2 * r ^ 2)
  let aWD := -(2 - (1 - p) * (1 - r) *
    (2 + 2 * p + r - r ^ 2 + 2 * p * r ^ 2 - p ^ 2 * r - p ^ 2 * r ^ 2))
  let aLD := -(1 - (1 - p + 4 * r - r ^ 2 * (2 - 3 * p) - r ^ 3 * (1 - p) - p ^ 2 * r ^ 2) *
    (1 - p) * (1 - r)) + r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)
  let aLDW := -r * (1 - p) ^ 2 * (1 - r) * (1 - p - r) -
    r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r) + cWD
  let aLDL := -(1 - p) ^ 2 * (1 - r) * ((1 - r) * (1 - r ^ 2 * (1 - p)) - p * r ^ 2) -
    r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r)
  let aLWD := -(1 - (1 - p - r ^ 2 + p * r + 3 * p * r ^ 2 - p ^ 2 * r - 2 * p ^ 2 * r ^ 2) *
    (1 - p) * (1 - r))
  have t1 := mul_nonneg (sub_nonneg.mpr hib.1) (cylProb_nonneg μ [.W, .D])
  have t2 : 0 ≤ (1 - p) * (1 - r) * (r * (1 - 7 * p * r) + p * r * (1 - 2 * p) + 2 * p ^ 2 +
      3 * r ^ 2 + 4 * p ^ 2 * r ^ 2) * cylProb μ [.D, .W, .D, .D] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  have t3 : 0 ≤ 3 * p ^ 2 * r ^ 2 * (1 - p) * (1 - r) * cylProb μ [.W, .W, .D, .D] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  have t4 := mul_nonneg (sub_nonneg.mpr hib.2.2.1) (cylProb_nonneg μ [.L, .D])
  have t5 := mul_nonneg (sub_nonneg.mpr hib.2.2.2.1) (cylProb_nonneg μ [.L, .D, .W])
  have t6 := mul_nonneg (sub_nonneg.mpr hib.2.2.2.2.1.le) (cylProb_nonneg μ [.L, .D, .L])
  have t7 := mul_nonneg (sub_nonneg.mpr hib.2.2.2.2.2) (cylProb_nonneg μ [.L, .W, .D])
  have hLDD : cylProb μ [.L, .D, .D] =
      cylProb μ [.L, .D] - cylProb μ [.L, .D, .W] - cylProb μ [.L, .D, .L] := by
    linarith [cylProb_eq_add_append2 μ .L .D]
  rw [genEnvPCA_q0_step_D hpqr hTR, genEnvPCA_q0_step_WD hpqr hTR]
  set xD := cylProb μ [.D]; set xWD := cylProb μ [.W, .D]; set xDD := cylProb μ [.D, .D]
  set xLD := cylProb μ [.L, .D]; set xLWD := cylProb μ [.L, .W, .D]
  set xLDW := cylProb μ [.L, .D, .W]; set xLDL := cylProb μ [.L, .D, .L]
  set xWLD := cylProb μ [.W, .L, .D]; set xDLD := cylProb μ [.D, .L, .D]
  set xWWDW := cylProb μ [.W, .W, .D, .W]; set xWWWD := cylProb μ [.W, .W, .W, .D]
  set xWWDD := cylProb μ [.W, .W, .D, .D]; set xDWDD := cylProb μ [.D, .W, .D, .D]
  set xWDL := cylProb μ [.W, .D, .L]
  have hid :
      (xD + xWD + xLWD + cWD * (xWD - xWWDD - xDWDD - xWDL) -
        (1 - (1 + p + p * r - p ^ 2 * r) * (1 - p) * (1 - r) * (1 + r)) * xDD -
        bondB1CoeffLD p r * xLD - bondB1CoeffLDW p r * xLDW - bondB1CoeffLDL p r * xLDL -
        bondB1CoeffLWD p r * xLWD - r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xWLD -
        r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xDLD +
        (p - r + r ^ 2 * (1 - p)) * (1 - p) ^ 2 * (1 - r) * xWWDW +
        p * (1 - p) ^ 2 * (1 - r) ^ 2 * xWWWD +
        (1 - p) * (1 - r) *
          (p - r - 3 * p ^ 2 - 3 * r ^ 2 - p * r + 2 * p ^ 2 * r + 6 * p * r ^ 2) * xWWDD) -
      (2 * (1 - p) * (1 - r) * xWD + 2 * (1 - p) * r * (1 - r) * xLD +
        (1 - p) * (1 - r ^ 2) * xDD +
        (2 * p * (1 - p) * (1 - r) * xWD + p * (1 - p) * (1 - r) * (1 + r) * xDD +
          (1 - p + r + p * r - r ^ 2 + p * r ^ 2 - r ^ 3 + p * r ^ 3) * (1 - p) * (1 - r) * xLD -
          r * (1 - p) ^ 2 * (1 - r) ^ 2 * xLDW - (1 - r) ^ 2 * (1 - p) ^ 2 * xLDL +
          (1 - p) ^ 2 * (1 - r) ^ 2 * xLWD - r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xWLD -
          r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xDLD) +
        ((1 - p) * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) * xLD +
          (1 - p) * r * p * (1 - p) * (1 - r) * (1 + r) * xDD +
          (1 - p) * r * (1 - p) * (1 - r) * (1 + p - r + 2 * p * r) * xLWD +
          (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * r * (1 - r) * xLDL +
          (1 - p) * p * (1 - p) * r * (1 - r) * xLDW +
          (1 - p) * r * (p + (1 - p) * (1 - r)) * (1 - p) * (1 - r) * xWD +
          (p * (1 - p) - (1 - p) * r * (1 - r * (1 - p))) * (1 - p) * (1 - r) * xWWDW +
          p * (1 - p) ^ 2 * (1 - r) ^ 2 * xWWWD +
          (1 - p) * r * p * (1 - p) * (1 - r) * xWD +
          r * (1 - r + p * r) * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.L, .D, .D] +
          p * (1 - p) ^ 2 * (1 - r) * (1 + r) * xWWDD +
          p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) * xDWDD)) =
      (cWD - aWD) * xWD + (1 - p) * (1 - r) *
        (r * (1 - 7 * p * r) + p * r * (1 - 2 * p) + 2 * p ^ 2 + 3 * r ^ 2 + 4 * p ^ 2 * r ^ 2) *
        xDWDD + 3 * p ^ 2 * r ^ 2 * (1 - p) * (1 - r) * xWWDD +
        (-bondB1CoeffLD p r - aLD) * xLD + (-bondB1CoeffLDW p r - aLDW) * xLDW +
        (-bondB1CoeffLDL p r - aLDL) * xLDL + (-bondB1CoeffLWD p r - aLWD) * xLWD := by
    have hD : xD = xWD + xDD + xLD := cylProb_eq_add_cons hTR.1 [.D]
    have hrev : xWDL = xLDW := cylProb_rev3 hTR .L .D .W
    rw [hD, hLDD, hrev]; dsimp [cWD, aWD, aLD, aLDW, aLDL, aLWD]; ring
  linarith [hLWD, t1, t2, t3, t4, t5, t6, t7, hid]

private lemma genEnvPCA_q0_step_LD_ge {p r : ℝ} (hpqr : GenProbBounds p 0 r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    (1 - p) ^ 2 * (1 - r) * cylProb μ [.W, .W, .D] ≤
      cylProb ((genEnvPCA p 0 r hpqr).step μ) [.L, .D] := by
  simpa [genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_D_D, sub_zero, sq, mul_assoc] using
    tuple3_le_cylProb_step_pair (genEnvPCA p 0 r hpqr) μ .L .D .W .W .D

private lemma genEnvPCA_q0_step_LDW_ge {p r : ℝ} (hpqr : GenProbBounds p 0 r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    p * (1 - p) ^ 2 * (1 - r) * (cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D]) ≤
      cylProb ((genEnvPCA p 0 r hpqr).step μ) [.L, .D, .W] := by
  have h := tuple4_pair_le_cylProb_step_triple (genEnvPCA p 0 r hpqr) μ .L .D .W
    (.W, .W, .D, .W) (.W, .W, .D, .D) (by decide)
  simp only [tuple4Term, genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_D_D,
    genEnvTrans_D_W_W, genEnvTrans_D_D_W, sub_zero] at h
  linarith [show p * (1 - p) ^ 2 * (1 - r) * (cylProb μ [.W, .W, .D, .W] +
      cylProb μ [.W, .W, .D, .D]) =
    (1 - p) * ((1 - p) * (1 - r)) * p * cylProb μ [.W, .W, .D, .W] +
    (1 - p) * ((1 - p) * (1 - r)) * p * cylProb μ [.W, .W, .D, .D] by ring]

private lemma genEnvPCA_q0_step_LDL_ge {p r : ℝ} (hpqr : GenProbBounds p 0 r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    r * (1 - p) ^ 3 * (1 - r) * cylProb μ [.W, .W, .D, .W] +
        r ^ 2 * (1 - p) ^ 3 * (1 - r) * cylProb μ [.W, .W, .D, .D] ≤
      cylProb ((genEnvPCA p 0 r hpqr).step μ) [.L, .D, .L] := by
  have h := tuple4_pair_le_cylProb_step_triple (genEnvPCA p 0 r hpqr) μ .L .D .L
    (.W, .W, .D, .W) (.W, .W, .D, .D) (by decide)
  simp only [tuple4Term, genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_D_D,
    genEnvTrans_D_W_L, genEnvTrans_D_D_L, sub_zero, zero_add] at h
  linarith [show r * (1 - p) ^ 3 * (1 - r) * cylProb μ [.W, .W, .D, .W] +
      r ^ 2 * (1 - p) ^ 3 * (1 - r) * cylProb μ [.W, .W, .D, .D] =
    (1 - p) * ((1 - p) * (1 - r)) * ((1 - p) * r) * cylProb μ [.W, .W, .D, .W] +
    (1 - p) * ((1 - p) * (1 - r)) * ((1 - p) * r ^ 2) * cylProb μ [.W, .W, .D, .D] by ring]

private lemma genEnvPCA_q0_step_LWD_ge {p r : ℝ} (hpqr : GenProbBounds p 0 r)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) :
    p * (1 - p) ^ 2 * (1 - r) * (cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .W, .D]) +
        p * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] ≤
      cylProb ((genEnvPCA p 0 r hpqr).step μ) [.L, .W, .D] := by
  have h := tuple4_triple_le_cylProb_step_triple (genEnvPCA p 0 r hpqr) μ .L .W .D
    (.W, .W, .D, .W) (.W, .W, .W, .D) (.W, .W, .D, .D) (by decide) (by decide) (by decide)
  simp only [tuple4Term, genEnvPCA_φ, genEnvTrans_W_W_L, genEnvTrans_W_D_W,
    genEnvTrans_D_W_D, genEnvTrans_W_W_W, genEnvTrans_W_D_D, genEnvTrans_D_D_D, sub_zero] at h
  linarith [show p * (1 - p) ^ 2 * (1 - r) * (cylProb μ [.W, .W, .D, .W] +
      cylProb μ [.W, .W, .W, .D]) +
      p * (1 - p) ^ 2 * (1 - r) * (1 + r) * cylProb μ [.W, .W, .D, .D] =
    (1 - p) * p * ((1 - p) * (1 - r)) * cylProb μ [.W, .W, .D, .W] +
      ((1 - p) * p * ((1 - p) * (1 - r)) * cylProb μ [.W, .W, .W, .D] +
        (1 - p) * p * ((1 - p) * (1 - r ^ 2)) * cylProb μ [.W, .W, .D, .D]) by ring]

/-- Generalized $q = 0$ weight inequality Eqs. `(9.26)`–`(9.30)` on $\widehat{G}_{p,0,r}$ for
$(p, r) \in [0, 1/20]^2$ satisfying `BondTransformedIneq p r`. -/
theorem genQ0B1Weight_step_le {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1 / 20) (hr : 0 ≤ r ∧ r ≤ 1 / 20)
    (hpqr : GenProbBounds p 0 r) (htrans : BondTransformedIneq p r)
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    genQ0B1Weight p r ((genEnvPCA p 0 r hpqr).step μ) ≤
      genQ0B1Weight p r μ - (1 - p) * (1 - r) * (p - r) ^ 2 * cylProb μ [.D, .D] := by
  have hw0 := genEnvPCA_q0_w0_step_le hp hr hpqr hTR
  have hcLD := bondB1CoeffLD_nonneg hp hr htrans
  have hcLDW := bondB1CoeffLDW_nonneg hp hr
  have hcLDL := bondB1CoeffLDL_nonneg hp hr
  have hcLWD := bondB1CoeffLWD_nonneg hp hr
  have hsplit_WWD :
      cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D] + cylProb μ [.W, .W, .W, .D] ≤
        2 * cylProb μ [.W, .W, .D] := by
    have h1 : cylProb μ [.W, .W, .D] =
        cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D] + cylProb μ [.W, .W, .D, .L] := by
      simpa using cylProb_eq_add_append μ [.W, .W, .D]
    linarith [h1, cylProb_eq_add_cons hTR.1 [.W, .W, .D], cylProb_nonneg μ [.W, .W, .D, .L],
      cylProb_nonneg μ [.D, .W, .W, .D], cylProb_nonneg μ [.L, .W, .W, .D]]
  rcases hp with ⟨hp0, hp1⟩; rcases hr with ⟨hr0, hr1⟩
  have h1p : 0 ≤ 1 - p := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have htrans' :
      9 * p ^ 3 / 2 + 16 * p ^ 2 * r - 3 * p ^ 2 / 2 + 43 * p * r ^ 2 / 2 - 8 * p * r +
        5 * r ^ 3 - 11 * r ^ 2 / 2 + 2 * r ≤ 0 := by
    rw [BondTransformedIneq_def] at htrans; linarith
  have h_wd_coeff : (1 - p) * (1 - r) * (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r +
      6 * p * r ^ 2 - 3 * p ^ 2 * r ^ 2) ≤ 0 := by
    have hpr_nn : 0 ≤ p * r * (1 - p) ^ 2 * (1 - r) * (1 + r) := by positivity
    linarith [(bondB1_intermediate_bounds ⟨hp0, hp1⟩ ⟨hr0, hr1⟩).2.1]
  have hWD_sub : 0 ≤ cylProb μ [.W, .D] - cylProb μ [.W, .W, .D, .D] -
      cylProb μ [.D, .W, .D, .D] - cylProb μ [.W, .D, .L] := by
    linarith [cylProb_eq_add_append2 μ .W .D, cylProb_eq_add_cons hTR.1 [.W, .D, .D],
      cylProb_nonneg μ [.W, .D, .W], cylProb_nonneg μ [.L, .W, .D, .D]]
  have h_sub_ld : (1 / 2) * bondB1CoeffLD p r * ((1 - p) ^ 2 * (1 - r)) *
        (cylProb μ [.W, .W, .D, .W] + cylProb μ [.W, .W, .D, .D] +
          cylProb μ [.W, .W, .W, .D]) ≤
      bondB1CoeffLD p r * cylProb ((genEnvPCA p 0 r hpqr).step μ) [.L, .D] := by
    have h1 := mul_le_mul_of_nonneg_left (genEnvPCA_q0_step_LD_ge hpqr μ) hcLD
    have h2 := mul_le_mul_of_nonneg_left hsplit_WWD
      (mul_nonneg hcLD (by positivity : 0 ≤ (1 - p) ^ 2 * (1 - r)))
    linarith
  have h_sub_ldw := mul_le_mul_of_nonneg_left (genEnvPCA_q0_step_LDW_ge hpqr μ) hcLDW
  have h_sub_ldl := mul_le_mul_of_nonneg_left (genEnvPCA_q0_step_LDL_ge hpqr μ) hcLDL
  have h_sub_lwd := mul_le_mul_of_nonneg_left (genEnvPCA_q0_step_LWD_ge hpqr μ) hcLWD
  have h_wwdd := le_trans (bondB1_final_WWDD_bound ⟨hp0, hp1⟩ ⟨hr0, hr1⟩)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1 / 2) * (1 - p) * (1 - r)) htrans')
  have h_wwdw := bondB1_final_WWDW_nonpos ⟨hp0, hp1⟩ ⟨hr0, hr1⟩
  have h_wwwd := le_trans (bondB1_final_WWWD_bound ⟨hp0, hp1⟩ ⟨hr0, hr1⟩) htrans'
  have h_dd := bondB1_updated_DD_bound ⟨hp0, hp1⟩ ⟨hr0, hr1⟩
  have t1 := mul_nonpos_of_nonpos_of_nonneg h_wd_coeff hWD_sub
  have t2 := mul_nonneg (neg_nonneg.mpr h_wwdd) (cylProb_nonneg μ [.W, .W, .D, .D])
  have t3 := mul_nonneg (neg_nonneg.mpr h_wwdw) (cylProb_nonneg μ [.W, .W, .D, .W])
  have t4 := mul_nonneg (neg_nonneg.mpr h_wwwd) (cylProb_nonneg μ [.W, .W, .W, .D])
  have t5 := mul_nonneg (sub_nonneg.mpr h_dd) (cylProb_nonneg μ [.D, .D])
  have t6 : 0 ≤ r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * cylProb μ [.W, .L, .D] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  have t7 : 0 ≤ r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * cylProb μ [.D, .L, .D] :=
    mul_nonneg (by positivity) (cylProb_nonneg μ _)
  dsimp [genQ0B1Weight]
  set xD := cylProb μ [.D]; set xWD := cylProb μ [.W, .D]; set xDD := cylProb μ [.D, .D]
  set xLD := cylProb μ [.L, .D]; set xLWD := cylProb μ [.L, .W, .D]
  set xLDW := cylProb μ [.L, .D, .W]; set xLDL := cylProb μ [.L, .D, .L]
  set xWLD := cylProb μ [.W, .L, .D]; set xDLD := cylProb μ [.D, .L, .D]
  set xWWDW := cylProb μ [.W, .W, .D, .W]; set xWWWD := cylProb μ [.W, .W, .W, .D]
  set xWWDD := cylProb μ [.W, .W, .D, .D]; set xDWDD := cylProb μ [.D, .W, .D, .D]
  set xWDL := cylProb μ [.W, .D, .L]
  have hid1 :
      (-(1 - (1 + p + p * r - p ^ 2 * r) * (1 - p) * (1 - r) * (1 + r)) * xDD -
        bondB1CoeffLD p r * xLD - bondB1CoeffLDW p r * xLDW - bondB1CoeffLDL p r * xLDL) -
      (-bondB1CoeffLD p r * xLD - bondB1CoeffLDW p r * xLDW - bondB1CoeffLDL p r * xLDL -
        (1 - p) * (1 - r) * (p - r) ^ 2 * xDD) =
      -((-(1 - p) * (1 - r) * (p - r) ^ 2 -
        -(1 - (1 + p + p * r - p ^ 2 * r) * (1 - p) * (1 - r) * (1 + r))) * xDD) := by ring
  have hid2a :
      (xD + xWD + xLWD - bondB1CoeffLWD p r * xLWD +
        (1 - p) * (1 - r) * (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r +
          6 * p * r ^ 2 - 3 * p ^ 2 * r ^ 2) * (xWD - xWWDD - xDWDD - xWDL) -
        r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xWLD - r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xDLD) -
      (xD + xWD + (1 - bondB1CoeffLWD p r) * xLWD) =
      (1 - p) * (1 - r) * (-r - 2 * p ^ 2 - 3 * r ^ 2 - 2 * p * r + 3 * p ^ 2 * r +
          6 * p * r ^ 2 - 3 * p ^ 2 * r ^ 2) * (xWD - xWWDD - xDWDD - xWDL) -
      r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xWLD - r ^ 2 * (1 - r) ^ 2 * (1 - p) ^ 2 * xDLD := by
    ring
  have hid2b (cLD cLDW cLDL cLWD : ℝ) :
      (p - r + r ^ 2 * (1 - p)) * (1 - p) ^ 2 * (1 - r) * xWWDW +
        p * (1 - p) ^ 2 * (1 - r) ^ 2 * xWWWD +
        (1 - p) * (1 - r) * (p - r - 3 * p ^ 2 - 3 * r ^ 2 - p * r + 2 * p ^ 2 * r +
          6 * p * r ^ 2) * xWWDD -
        cLWD * (p * (1 - p) ^ 2 * (1 - r) * (xWWDW + xWWWD) +
          p * (1 - p) ^ 2 * (1 - r) * (1 + r) * xWWDD) -
        (1 / 2) * cLD * ((1 - p) ^ 2 * (1 - r)) * (xWWDW + xWWDD + xWWWD) -
        cLDW * (p * (1 - p) ^ 2 * (1 - r) * (xWWDW + xWWDD)) -
        cLDL * (r * (1 - p) ^ 3 * (1 - r) * xWWDW + r ^ 2 * (1 - p) ^ 3 * (1 - r) * xWWDD) =
      ((1 - p) * (1 - r) * (p - r - 3 * p ^ 2 - 3 * r ^ 2 - p * r + 2 * p ^ 2 * r +
          6 * p * r ^ 2) - (1 / 2) * cLD * ((1 - p) ^ 2 * (1 - r)) -
        cLDW * (p * (1 - p) ^ 2 * (1 - r)) - cLDL * (r ^ 2 * (1 - p) ^ 3 * (1 - r)) -
        cLWD * (p * (1 - p) ^ 2 * (1 - r) * (1 + r))) * xWWDD +
      ((1 - p) ^ 2 * (1 - r) * (p - r + r ^ 2 * (1 - p)) -
        (1 / 2) * cLD * ((1 - p) ^ 2 * (1 - r)) - cLDW * (p * (1 - p) ^ 2 * (1 - r)) -
        cLDL * (r * (1 - p) ^ 3 * (1 - r)) - cLWD * (p * (1 - p) ^ 2 * (1 - r))) * xWWDW +
      (p * (1 - p) ^ 2 * (1 - r) ^ 2 - (1 / 2) * cLD * ((1 - p) ^ 2 * (1 - r)) -
        cLWD * (p * (1 - p) ^ 2 * (1 - r))) * xWWWD := by
    ring
  have h2 := hid2b (bondB1CoeffLD p r) (bondB1CoeffLDW p r) (bondB1CoeffLDL p r)
    (bondB1CoeffLWD p r)
  linarith [hw0, h_sub_lwd, h_sub_ld, h_sub_ldw, h_sub_ldl, t1, t2, t3, t4, t5, t6, t7, hid1, hid2a,
    h2]

/-- Final bond weight inequality Eq. `(9.2)` on $\widehat{E}_{r',s'}$ in the small-parameter
regime `(B1)` ($r', s' \in [0, 1/50]$). -/
theorem bondB1Weight_step_le {r' s' : ℝ} (hr' : 0 ≤ r' ∧ r' ≤ 1 / 50)
    (hs' : 0 ≤ s' ∧ s' ≤ 1 / 50) (hrs : BondProbBounds r' s') (hB1 : BondRegime1Ineq r' s')
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    bondB1Weight r' s' ((bondEnvPCA r' s' hrs).step μ) ≤
      bondB1Weight r' s' μ -
        (1 - r' - s') * ((1 - s') * (2 * s' - s' ^ 2) - r') ^ 2 / (1 - s') *
          cylProb μ [.D, .D] := by
  have hs_lt : s' < 1 := by linarith [hs'.2]
  have h1s : 1 - s' ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
  have hb := bondB1_param_bounds hr' hs'
  have h_step := genQ0B1Weight_step_le hb.1 hb.2 (bondProbBounds_to_genProbBounds hrs hs_lt)
    ((bondRegime1Ineq_iff_transformed r' s').mp hB1) hTR
  rw [bondB1Weight_eq_genQ0B1Weight hs_lt.ne, bondB1Weight_eq_genQ0B1Weight hs_lt.ne,
    bondEnvPCA_eq_genEnvPCA hrs hs_lt]
  have hcoeff :
      (1 - (2 * s' - s' ^ 2)) * (1 - r' / (1 - s')) * ((2 * s' - s' ^ 2) - r' / (1 - s')) ^ 2 =
        (1 - r' - s') * ((1 - s') * (2 * s' - s' ^ 2) - r') ^ 2 / (1 - s') := by
    field_simp [h1s]; ring
  rwa [hcoeff] at h_step

private lemma cylProb_zero_of_pair_DD {r' s' : ℝ} (hrs : BondProbBounds r' s')
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hDD : cylProb ((bondEnvPCA r' s' hrs).step μ) [.D, .D] = 0)
    (a b : EnvelopeState) (hpos : 0 < bondEnvTrans r' s' a .D .D * bondEnvTrans r' s' .D b .D) :
    cylProb μ [a, .D, b] = 0 := by
  have hsub := tuple3_le_cylProb_step_pair (bondEnvPCA r' s' hrs) μ .D .D a .D b
  simp only [bondEnvPCA_φ] at hsub
  nlinarith [cylProb_nonneg μ [a, .D, b]]

/-- Stationary zero-draw theorem in the small-parameter bond regime `(B1)` (`L1394–1400`),
covering both $r' > 0$ (via `DD` pushforward to `WDW`, `WDL`, `LDL`) and $r' = 0$ (where
$(\widehat{E}_{0,s'}\mu)(LDL) = 0$ and $(\widehat{E}_{0,s'}\mu)(D) = 2(1-s')^2\mu(WDL)$). -/
theorem bondEnvPCA_stationary_cylProb_D_eq_zero_B1 {r' s' : ℝ}
    (hΘ' : InBondParamSpace r' s') (hr' : r' ≤ 1 / 50) (hs' : s' ≤ 1 / 50)
    (hB1 : BondRegime1Ineq r' s') {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ)
    (hstat : (bondEnvPCA r' s' hΘ'.bondProbBounds).IsStationary μ) :
    cylProb μ [.D] = 0 := by
  have hr_bnd : 0 ≤ r' ∧ r' ≤ 1 / 50 := ⟨hΘ'.1, hr'⟩
  have hs_bnd : 0 ≤ s' ∧ s' ≤ 1 / 50 := ⟨hΘ'.2.2.1, hs'⟩
  have hdiff_pos : 0 < (1 - s') * (2 * s' - s' ^ 2) - r' :=
    bondB1_diff_pos_of_transformed hr_bnd hs_bnd hΘ'.2.2.2.2.1
      ((bondRegime1Ineq_iff_transformed r' s').mp hB1)
  have hineq := bondB1Weight_step_le hr_bnd hs_bnd hΘ'.bondProbBounds hB1 hTR
  rw [OneDimPCA.isStationary_iff] at hstat
  rw [hstat] at hineq
  have h1s_pos : 0 < 1 - s' := by linarith
  have h1rs_pos : 0 < 1 - r' - s' := by linarith
  have hcoeff_pos : 0 < (1 - r' - s') * ((1 - s') * (2 * s' - s' ^ 2) - r') ^ 2 / (1 - s') := by
    positivity
  have hDD_zero : cylProb μ [.D, .D] = 0 := by nlinarith [cylProb_nonneg μ [.D, .D]]
  have hDD_step : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step μ) [.D, .D] = 0 := by
    rw [hstat, hDD_zero]
  have h0 : ∀ {w}, cylProb μ w ≤ 0 → cylProb μ w = 0 := fun h ↦ le_antisymm h (cylProb_nonneg μ _)
  have hWDD : cylProb μ [.W, .D, .D] = 0 :=
    h0 (by simpa [hDD_zero] using cylProb_cons_le hTR.1 .W [.D, .D])
  have hDDW : cylProb μ [.D, .D, .W] = 0 :=
    h0 (by simpa [hDD_zero] using cylProb_append_le μ [.D, .D] .W)
  have hLDD : cylProb μ [.L, .D, .D] = 0 :=
    h0 (by simpa [hDD_zero] using cylProb_cons_le hTR.1 .L [.D, .D])
  have hDDL : cylProb μ [.D, .D, .L] = 0 :=
    h0 (by simpa [hDD_zero] using cylProb_append_le μ [.D, .D] .L)
  have hDDD : cylProb μ [.D, .D, .D] = 0 :=
    h0 (by simpa [hDD_zero] using cylProb_append_le μ [.D, .D] .D)
  have hWDW : cylProb μ [.W, .D, .W] = 0 :=
    cylProb_zero_of_pair_DD hΘ'.bondProbBounds hDD_step .W .W
      (by simp only [bondEnvTrans_W_D_D, bondEnvTrans_D_W_D]; positivity)
  by_cases hr_pos : 0 < r'
  · have hWDL : cylProb μ [.W, .D, .L] = 0 :=
      cylProb_zero_of_pair_DD hΘ'.bondProbBounds hDD_step .W .L
        (by simp only [bondEnvTrans_W_D_D, bondEnvTrans_D_L_D]; positivity)
    have hLDL : cylProb μ [.L, .D, .L] = 0 :=
      cylProb_zero_of_pair_DD hΘ'.bondProbBounds hDD_step .L .L
        (by simp only [bondEnvTrans_L_D_D, bondEnvTrans_D_L_D]; positivity)
    have hLDW : cylProb μ [.L, .D, .W] = 0 := by rw [cylProb_rev3 hTR .W .D .L, hWDL]
    rw [cylProb_D_eq_sum_middle_D hTR.1, hWDW, hWDD, hWDL, hDDW, hDDD, hDDL, hLDW, hLDD, hLDL]
    ring
  · have hr_zero : r' = 0 := le_antisymm (not_lt.mp hr_pos) hΘ'.1
    have hLDL : cylProb μ [.L, .D, .L] = 0 := by
      rw [← hstat, cylProb_step_triple]
      refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦
        Finset.sum_eq_zero fun b₂ _ ↦ Finset.sum_eq_zero fun b₃ _ ↦ ?_
      have hcoeff :
          (bondEnvPCA r' s' hΘ'.bondProbBounds).φ b₀ b₁ .L *
            (bondEnvPCA r' s' hΘ'.bondProbBounds).φ b₁ b₂ .D *
            (bondEnvPCA r' s' hΘ'.bondProbBounds).φ b₂ b₃ .L = 0 := by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [bondEnvPCA_φ, hr_zero]
      rw [hcoeff, zero_mul]
    have hLDW_eq : cylProb μ [.L, .D, .W] = cylProb μ [.W, .D, .L] :=
      cylProb_rev3 hTR .W .D .L
    have hD_step : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step μ) [.D] =
        2 * (1 - s') ^ 2 * cylProb μ [.W, .D] := by
      rw [cylProb_step_singleton]
      simp only [EnvelopeState.sum_univ, bondEnvPCA_φ, bondEnvTrans_W_W_D, bondEnvTrans_W_D_D,
        bondEnvTrans_W_L_D, bondEnvTrans_D_W_D, bondEnvTrans_D_D_D, bondEnvTrans_D_L_D,
        bondEnvTrans_L_W_D, bondEnvTrans_L_D_D, bondEnvTrans_L_L_D, hr_zero, sub_zero,
        zero_mul, add_zero, zero_add]
      rw [cylProb_rev2 hTR .W .D, hDD_zero]; ring
    have hWD_eq : cylProb μ [.W, .D] = cylProb μ [.W, .D, .L] := by
      rw [cylProb_eq_add_append2 μ .W .D, hWDW, hWDD, zero_add, zero_add]
    have hD_eq : cylProb μ [.D] = 2 * cylProb μ [.W, .D, .L] := by
      rw [cylProb_D_eq_sum_middle_D hTR.1, hWDW, hWDD, hDDW, hDDD, hDDL, hLDD, hLDL, hLDW_eq]; ring
    have hD_eq2 : cylProb μ [.D] = 2 * (1 - s') ^ 2 * cylProb μ [.W, .D, .L] := by
      conv_lhs => rw [← hstat]
      rw [hD_step, hWD_eq]
    have hs_pos : 0 < s' := by linarith [hΘ'.2.2.2.2.1]
    have h1s_sq_lt : (1 - s') ^ 2 < 1 := by nlinarith
    have h_prod : 2 * (1 - (1 - s') ^ 2) * cylProb μ [.W, .D, .L] = 0 := by linarith
    have hWDL : cylProb μ [.W, .D, .L] = 0 :=
      (mul_eq_zero.mp h_prod).resolve_left (by linarith)
    rw [hD_eq, hWDL, mul_zero]



/-- Literal weight function of compiled Section 9 Eq. `(9.1)` (`L1387`, `\label{final_wt_fn_q=0}`)
with the `-2(2s' - s'^2)(1 - s')` sign inside the `μ(LD)` coefficient. -/
noncomputable def bondB1LiteralWeight (r' s' : ℝ)
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  cylProb μ [.D] + cylProb μ [.W, .D] +
    (1 - (1 - r' - s') * (2 * (2 * s' - s' ^ 2) * (1 - s') + r' +
      (2 * s' - s' ^ 2) ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') -
      (2 * s' - s' ^ 2) ^ 2 * r' - 5 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s'))) *
      cylProb μ [.L, .W, .D] -
    (1 - r' - s') * (-2 * (2 * s' - s' ^ 2) * (1 - s') - 4 * r' +
      (2 * s' - s' ^ 2) ^ 2 * (1 - s') + 3 * r' ^ 2 / (1 - s') +
      2 * (2 * s' - s' ^ 2) * r' - 2 * (2 * s' - s' ^ 2) ^ 2 * r' -
      6 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s')) * cylProb μ [.L, .D] -
    (1 - r' - s') * (3 * r' + 2 * (2 * s' - s' ^ 2) ^ 2 * (1 - s') +
      2 * r' ^ 2 / (1 - s') - (2 * s' - s' ^ 2) * r' -
      2 * (2 * s' - s' ^ 2) ^ 2 * r' - 4 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s') -
      r' ^ 3 / (1 - s') ^ 2) * cylProb μ [.L, .D, .W] -
    (1 - s') * (1 - r' - s') * ((1 - s') ^ 2 - r' ^ 2 + (2 * s' - s' ^ 2) * r' ^ 2) *
      cylProb μ [.L, .D, .L]

private def b1CexWord : Fin 3 → EnvelopeState | 0 => .W | 1 => .W | 2 => .D

private def b1CexSeq (k : Fin 3) (x : ℤ) : EnvelopeState :=
  b1CexWord ⟨((x + (k : ℤ)) % 3).toNat, by omega⟩

private def b1CexShift (y : ℤ) (k : Fin 3) : Fin 3 := ⟨(((k : ℤ) + y) % 3).toNat, by omega⟩

private def b1CexRefl : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 2

private lemma b1CexWord_rev (j : Fin 3) : b1CexWord (b1CexRefl j) = b1CexWord j := by
  fin_cases j <;> rfl

private lemma shift1D_b1CexSeq (y : ℤ) (k : Fin 3) :
    shift1D y (b1CexSeq k) = b1CexSeq (b1CexShift y k) := by
  ext x; simp only [shift1D_apply, b1CexSeq, b1CexShift]; congr 2; omega

private lemma reflect1D_b1CexSeq (k : Fin 3) :
    reflect1D (b1CexSeq k) = b1CexSeq (b1CexRefl k) := by
  have hmod : ∀ z : ℤ, b1CexWord ⟨(z % 3).toNat, by omega⟩ = if z % 3 = 2 then .D else .W :=
    fun z ↦ by
      have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hz with h | h | h <;> simp [h, b1CexWord]
  have hrev : ∀ x : ℤ, (-x + (k : ℤ)) % 3 = 2 ↔ (x + (b1CexRefl k : ℤ)) % 3 = 2 := by
    intro x; fin_cases k
    · change (-x + 0) % 3 = 2 ↔ (x + 1) % 3 = 2; omega
    · change (-x + 1) % 3 = 2 ↔ (x + 0) % 3 = 2; omega
    · change (-x + 2) % 3 = 2 ↔ (x + 2) % 3 = 2; omega
  ext x; simp only [reflect1D_apply, b1CexSeq, hmod, hrev]

private noncomputable def b1CexMeasureRaw : Measure (ℤ → EnvelopeState) :=
  (1 / 3 : ℝ≥0∞) • Measure.sum (fun k : Fin 3 ↦ Measure.dirac (b1CexSeq k))

private lemma b1CexMeasureRaw_univ : b1CexMeasureRaw Set.univ = 1 := by
  rw [b1CexMeasureRaw, smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (ENNReal.natCast_ne_top 3)

private noncomputable def b1CexMeasure : ProbabilityMeasure (ℤ → EnvelopeState) :=
  ⟨b1CexMeasureRaw, ⟨b1CexMeasureRaw_univ⟩⟩

private lemma b1CexMeasure_map_equiv {f : (ℤ → EnvelopeState) → (ℤ → EnvelopeState)}
    (hf : Measurable f) (e : Fin 3 ≃ Fin 3) (he : ∀ k, f (b1CexSeq k) = b1CexSeq (e k)) :
    b1CexMeasure.map f = b1CexMeasure := by
  classical
  apply Subtype.ext
  change (b1CexMeasure.map f : Measure (ℤ → EnvelopeState)) = b1CexMeasureRaw
  rw [ProbabilityMeasure.toMeasure_map]; ext s hs; rw [Measure.map_apply hf hs]
  change b1CexMeasureRaw (f ⁻¹' s) = b1CexMeasureRaw s
  simp only [b1CexMeasureRaw, smul_apply, Measure.sum_apply _ (hf hs), Measure.sum_apply _ hs,
    smul_eq_mul, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs, tsum_fintype]
  congr 1; refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, he, Pi.one_apply, Pi.one_apply]

private lemma b1CexMeasure_isTransReflInvariant : IsTransReflInvariant b1CexMeasure := by
  rw [isTransReflInvariant_iff, isTransInvariant_iff, isReflInvariant_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · exact b1CexMeasure_map_equiv (measurable_shift1D y)
      ⟨b1CexShift y, b1CexShift (-y),
        fun k ↦ by ext; simp only [b1CexShift]; omega,
        fun k ↦ by ext; simp only [b1CexShift]; omega⟩ (shift1D_b1CexSeq y)
  · exact b1CexMeasure_map_equiv measurable_reflect1D
      ⟨b1CexRefl, b1CexRefl, fun k ↦ by fin_cases k <;> rfl,
        fun k ↦ by fin_cases k <;> rfl⟩ reflect1D_b1CexSeq

private def b1CexCount (w : List EnvelopeState) : ℕ :=
  ∑ k : Fin 3, if ∀ i : Fin w.length, b1CexSeq k (i : ℤ) = w[i] then 1 else 0

private lemma b1CexMeasure_cylProb (w : List EnvelopeState) :
    cylProb b1CexMeasure w = (1 / 3 : ℝ) * (b1CexCount w : ℝ) := by
  rw [cylProb_def, measureReal_def]; change (b1CexMeasureRaw (wordCyl 0 w)).toReal = _
  simp only [b1CexMeasureRaw, smul_apply, Measure.sum_apply _ (measurableSet_wordCyl 0 w),
    tsum_fintype, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have h13 : ((1 / 3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ) := by norm_num
  rw [h13, b1CexCount, Nat.cast_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_wordCyl 0 w)]
  by_cases hk : b1CexSeq k ∈ wordCyl 0 w
  · have hk' : ∀ i : Fin w.length, b1CexSeq k (i : ℤ) = w[i] := by
      simpa [mem_wordCyl_iff] using hk
    rw [Set.indicator_of_mem hk, Pi.one_apply, ENNReal.toReal_one]
    split_ifs with h
    · norm_num
    · exact absurd hk' h
  · have hk' : ¬ ∀ i : Fin w.length, b1CexSeq k (i : ℤ) = w[i] := by
      simpa [mem_wordCyl_iff] using hk
    rw [Set.indicator_of_notMem hk, ENNReal.toReal_zero]
    split_ifs with h
    · exact absurd h hk'
    · norm_num

private lemma b1CexMeasure_cylProb_step (F : OneDimPCA EnvelopeState) {n : ℕ}
    (a : Fin n → EnvelopeState) :
    cylProb (F.step b1CexMeasure) (List.ofFn a) =
      (1 / 3 : ℝ) * ∑ k : Fin 3, ∏ j : Fin n,
        F.φ (b1CexWord ⟨(j.1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩)
          (b1CexWord ⟨(j.1 + 1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩) (a j) := by
  have hif : ∀ w : List EnvelopeState, cylProb b1CexMeasure w =
      (1 / 3 : ℝ) * ∑ k : Fin 3,
        if ∀ i : Fin w.length, b1CexSeq k (i : ℤ) = w[i] then (1 : ℝ) else 0 := fun w ↦ by
    rw [b1CexMeasure_cylProb, b1CexCount, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
  rw [cylProb_step_ofFn]; simp_rw [hif, mul_left_comm _ (1 / 3 : ℝ)]; rw [← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (k : Fin 3) _ ↦ ?_
  let b₀ : Fin (n + 1) → EnvelopeState := fun j ↦ b1CexSeq k (j : ℤ)
  rw [Finset.sum_eq_single b₀]
  · have hb0 : ∀ i : Fin (List.ofFn b₀).length, b1CexSeq k (i : ℤ) = (List.ofFn b₀)[i] :=
      fun ⟨i, hi⟩ ↦ by
        change b1CexSeq k (i : ℤ) = (List.ofFn b₀)[i]'hi
        rw [List.getElem_ofFn (f := b₀) hi]
    split_ifs with h
    · rw [mul_one]
      refine Finset.prod_congr rfl fun (j : Fin n) _ ↦ ?_
      have h0 : b₀ j.castSucc = b1CexWord ⟨(j.1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩ := by
        simp only [b₀, b1CexSeq, Fin.val_castSucc]; congr 2
      have h1 : b₀ j.succ = b1CexWord ⟨(j.1 + 1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩ := by
        simp only [b₀, b1CexSeq, Fin.val_succ]; congr 2
      rw [h0, h1]
    · exact absurd hb0 h
  · intro b _ hne
    have hnot : ¬ ∀ i : Fin (List.ofFn b).length, b1CexSeq k (i : ℤ) = (List.ofFn b)[i] := by
      intro hall; apply hne; ext j
      have hj := hall ⟨j.1, by simp [j.2]⟩
      change b1CexSeq k (j.1 : ℤ) = (List.ofFn b)[j.1] at hj
      rw [List.getElem_ofFn] at hj; exact hj.symm
    split_ifs with h
    · exact absurd h hnot
    · rw [mul_zero]
  · intro habs; exact absurd (Finset.mem_univ b₀) habs

/-- Counterexample on the 3-periodic `WWD` invariant measure at `(r', s') = (1 / 10000, 1 / 50)`
inside regime `(B1)` refuting the paper's literal Section 9 Eq. `(9.1)` (`L1387`,
`\label{final_wt_fn_q=0}`) with the `-2(2s' - s'^2)(1 - s')` sign under Eq. `(9.2)`. -/
theorem not_bondB1_literal_eq_8_1 :
    ∃ (r' s' : ℝ) (hΘ' : InBondParamSpace r' s'),
      (0 < r' ∧ r' ≤ 1 / 50) ∧ (0 < s' ∧ s' ≤ 1 / 50) ∧ BondRegime1Ineq r' s' ∧
      ∃ (μ : ProbabilityMeasure (ℤ → EnvelopeState)),
        IsTransReflInvariant μ ∧
          bondB1LiteralWeight r' s' ((bondEnvPCA r' s' hΘ'.bondProbBounds).step μ) >
            bondB1LiteralWeight r' s' μ -
              (1 - r' - s') * ((1 - s') * (2 * s' - s' ^ 2) - r') ^ 2 / (1 - s') *
                cylProb μ [.D, .D] := by
  have hΘ' : InBondParamSpace (1 / 10000) (1 / 50) := by
    rw [inBondParamSpace_iff]; norm_num
  have hB1 : BondRegime1Ineq (1 / 10000) (1 / 50) := by
    rw [bondRegime1Ineq_iff]; norm_num
  refine ⟨1 / 10000, 1 / 50, hΘ', ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hB1,
    b1CexMeasure, b1CexMeasure_isTransReflInvariant, ?_⟩
  have hstep : ∀ {n : ℕ} (a : Fin n → EnvelopeState) (v : ℝ),
      (1 / 3 : ℝ) * ∑ k : Fin 3, ∏ j : Fin n,
        bondEnvTrans (1 / 10000) (1 / 50)
          (b1CexWord ⟨(j.1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩)
          (b1CexWord ⟨(j.1 + 1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩) (a j) = v →
      cylProb ((bondEnvPCA (1 / 10000) (1 / 50) hΘ'.bondProbBounds).step b1CexMeasure)
        (List.ofFn a) = v := fun a v hv ↦ by
    rw [b1CexMeasure_cylProb_step]; simpa [bondEnvPCA_φ] using hv
  have hD :
      cylProb ((bondEnvPCA (1 / 10000) (1 / 50) hΘ'.bondProbBounds).step b1CexMeasure) [.D] =
        480151 / 750000 :=
    hstep ![.D] _ (by simp [Fin.sum_univ_three, b1CexWord]; norm_num)
  have hWD :
      cylProb ((bondEnvPCA (1 / 10000) (1 / 50) hΘ'.bondProbBounds).step b1CexMeasure) [.W, .D] =
        15844983 / 625000000 :=
    hstep ![.W, .D] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_two, b1CexWord]; norm_num)
  have hLWD :
      cylProb ((bondEnvPCA (1 / 10000) (1 / 50) hΘ'.bondProbBounds).step b1CexMeasure)
          [.L, .W, .D] =
        7609537240767 / 625000000000000 :=
    hstep ![.L, .W, .D] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_three, b1CexWord]; norm_num)
  have hLD :
      cylProb ((bondEnvPCA (1 / 10000) (1 / 50) hΘ'.bondProbBounds).step b1CexMeasure) [.L, .D] =
        76864012533 / 250000000000 :=
    hstep ![.L, .D] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_two, b1CexWord]; norm_num)
  have hLDW :
      cylProb ((bondEnvPCA (1 / 10000) (1 / 50) hΘ'.bondProbBounds).step b1CexMeasure)
          [.L, .D, .W] =
        7609537240767 / 625000000000000 :=
    hstep ![.L, .D, .W] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_three, b1CexWord]; norm_num)
  have hLDL :
      cylProb ((bondEnvPCA (1 / 10000) (1 / 50) hΘ'.bondProbBounds).step b1CexMeasure)
          [.L, .D, .L] =
        56489284999 / 937500000000000 :=
    hstep ![.L, .D, .L] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_three, b1CexWord]; norm_num)
  have hcD : b1CexCount [.D] = 1 := by decide
  have hcWD : b1CexCount [.W, .D] = 1 := by decide
  have hc0 : ∀ w ∈ ([[.L, .W, .D], [.L, .D], [.L, .D, .W], [.L, .D, .L], [.D, .D]] :
      List (List EnvelopeState)), b1CexCount w = 0 := by decide
  dsimp [bondB1LiteralWeight]
  rw [hD, hWD, hLWD, hLD, hLDW, hLDL]
  simp only [b1CexMeasure_cylProb, hcD, hcWD,
    hc0 [.L, .W, .D] (by decide), hc0 [.L, .D] (by decide),
    hc0 [.L, .D, .W] (by decide), hc0 [.L, .D, .L] (by decide), hc0 [.D, .D] (by decide)]
  norm_num

private lemma bondB1Literal_b1Cex_ineq {s' r' : ℝ} (hs0 : 0 < s') (hs1 : s' ≤ 1 / 50)
    (hr0 : 0 < r') (hr3 : r' ≤ s' ^ 3) :
    let p : ℝ := 2 * s' - s' ^ 2
    let r : ℝ := r' / (1 - s')
    (2 / 3 : ℝ) * (1 - p) * (1 - r) + (2 / 3 : ℝ) * p * (1 - p) * (1 - r) +
      (1 - (1 - r' - s') * (2 * p * (1 - s') + r' + p ^ 2 * (1 - s') +
        2 * r' ^ 2 / (1 - s') - p ^ 2 * r' - 5 * p * r' ^ 2 / (1 - s'))) *
        ((1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2)) -
      (1 - r' - s') * (-2 * p * (1 - s') - 4 * r' + p ^ 2 * (1 - s') +
        3 * r' ^ 2 / (1 - s') + 2 * p * r' - 2 * p ^ 2 * r' - 6 * p * r' ^ 2 / (1 - s')) *
        ((1 / 3 : ℝ) * (1 - p) ^ 2 * (1 - r ^ 2)) -
      (1 - r' - s') * (3 * r' + 2 * p ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') - p * r' -
        2 * p ^ 2 * r' - 4 * p * r' ^ 2 / (1 - s') - r' ^ 3 / (1 - s') ^ 2) *
        ((1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2)) -
      (1 - s') * (1 - r' - s') * ((1 - s') ^ 2 - r' ^ 2 + p * r' ^ 2) *
        ((2 / 3 : ℝ) * r * (1 - p) ^ 3 * (1 - r)) > (2 / 3 : ℝ) := by
  intro p r
  have hs2 : s' ^ 2 ≤ s' / 50 := by nlinarith only [hs0, hs1]
  have hs3 : s' ^ 3 ≤ s' ^ 2 / 50 := by nlinarith only [hs0, hs1]
  have hr_lin : r' ≤ s' / 2500 := by linarith only [hr3, hs2, hs3]
  have hr_50 : r' ≤ 1 / 50 := by linarith only [hs1, hr_lin]
  have hr2_ub : r' ^ 2 ≤ (1 / 2500 : ℝ) := by nlinarith only [hr0, hr_50]
  have hr2_lin : r' ^ 2 ≤ s' / 125000 := by nlinarith only [hr0, hr_50, hr_lin]
  have h1s_pos : 0 < 1 - s' := by linarith only [hs1]
  have h1s_lo : (49 / 50 : ℝ) ≤ 1 - s' := by linarith only [hs1]
  have hp_ge : (99 / 50 : ℝ) * s' ≤ p := by dsimp [p]; nlinarith only [hs0, hs1]
  have hp_le : p ≤ 2 * s' := by dsimp [p]; nlinarith only [hs0]
  have hp_nn : 0 ≤ p := by linarith only [hs0, hp_ge]
  have hp_ub : p ≤ 1 / 25 := by linarith only [hs1, hp_le]
  have hp_sq : p ^ 2 ≤ (2 / 25 : ℝ) * s' := by nlinarith only [hp_nn, hp_le, hs1]
  have hp_sq_c : p ^ 2 ≤ 1 / 625 := by nlinarith only [hp_nn, hp_ub]
  have hr_nn : 0 ≤ r := div_nonneg hr0.le h1s_pos.le
  have hr_ub : r ≤ s' / 2450 :=
    (div_le_iff₀ h1s_pos).mpr (by nlinarith only [hr_lin, h1s_lo, hs0])
  have hr_1000 : r ≤ 1 / 1000 := by linarith only [hr_ub, hs1]
  have hdiv1_nn : 0 ≤ r' ^ 2 / (1 - s') := by positivity
  have hdiv1_le : r' ^ 2 / (1 - s') ≤ 2 * r' ^ 2 :=
    (div_le_iff₀ h1s_pos).mpr (by nlinarith only [hs1, sq_nonneg r'])
  have hdiv1_s : r' ^ 2 / (1 - s') ≤ s' / 62500 := by linarith only [hdiv1_le, hr2_lin]
  have hdiv2_nn : 0 ≤ p * r' ^ 2 / (1 - s') := by positivity
  have hdiv2_le : p * r' ^ 2 / (1 - s') ≤ 2 * p * r' ^ 2 := by
    rw [mul_div_assoc]
    have hmul := mul_le_mul_of_nonneg_left hdiv1_le hp_nn
    linarith only [hmul]
  have hdiv3_nn : 0 ≤ r' ^ 3 / (1 - s') ^ 2 := by positivity
  have hp1s_ub : p * (1 - s') ≤ p := by nlinarith only [hp_nn, hs0]
  have hp1s_lo : (4851 / 2500 : ℝ) * s' ≤ p * (1 - s') := by nlinarith only [hp_ge, h1s_lo, hs0]
  have hp2s_ub : p ^ 2 * (1 - s') ≤ p ^ 2 := by nlinarith only [sq_nonneg p, hs0]
  have hpr_nn : 0 ≤ p * r' := by positivity
  have hpr_s : p * r' ≤ s' / 62500 := by nlinarith only [hp_nn, hp_ub, hr0, hr_lin]
  have hp2r_nn : 0 ≤ p ^ 2 * r' := by positivity
  have hp2r_ub : p ^ 2 * r' ≤ p ^ 2 * (1 - s') :=
    mul_le_mul_of_nonneg_left (by linarith only [hr_50, hs1]) (sq_nonneg p)
  have h2div1 : 2 * r' ^ 2 / (1 - s') = 2 * (r' ^ 2 / (1 - s')) := by ring
  have h3div1 : 3 * r' ^ 2 / (1 - s') = 3 * (r' ^ 2 / (1 - s')) := by ring
  have h4div2 : 4 * p * r' ^ 2 / (1 - s') = 4 * (p * r' ^ 2 / (1 - s')) := by ring
  have h5div2 : 5 * p * r' ^ 2 / (1 - s') = 5 * (p * r' ^ 2 / (1 - s')) := by ring
  have h6div2 : 6 * p * r' ^ 2 / (1 - s') = 6 * (p * r' ^ 2 / (1 - s')) := by ring
  set t1 : ℝ := (2 / 3 : ℝ) * (1 - p) * (1 - r) + (2 / 3 : ℝ) * p * (1 - p) * (1 - r)
  set t2 : ℝ :=
    (1 - (1 - r' - s') * (2 * p * (1 - s') + r' + p ^ 2 * (1 - s') +
      2 * r' ^ 2 / (1 - s') - p ^ 2 * r' - 5 * p * r' ^ 2 / (1 - s'))) *
      ((1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2))
  set t3 : ℝ :=
    (1 - r' - s') * (-2 * p * (1 - s') - 4 * r' + p ^ 2 * (1 - s') +
      3 * r' ^ 2 / (1 - s') + 2 * p * r' - 2 * p ^ 2 * r' - 6 * p * r' ^ 2 / (1 - s')) *
      ((1 / 3 : ℝ) * (1 - p) ^ 2 * (1 - r ^ 2))
  set t4 : ℝ :=
    (1 - r' - s') * (3 * r' + 2 * p ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') - p * r' -
      2 * p ^ 2 * r' - 4 * p * r' ^ 2 / (1 - s') - r' ^ 3 / (1 - s') ^ 2) *
      ((1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2))
  set t5 : ℝ :=
    (1 - s') * (1 - r' - s') * ((1 - s') ^ 2 - r' ^ 2 + p * r' ^ 2) *
      ((2 / 3 : ℝ) * r * (1 - p) ^ 3 * (1 - r))
  have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr_nn, hr_1000]
  have h1p_nn : 0 ≤ 1 - p := by linarith only [hp_ub]
  have h1rs_nn : 0 ≤ 1 - r' - s' := by linarith only [hr_50, hs1]
  have h1rs_ub : 1 - r' - s' ≤ 1 := by linarith only [hr0, hs0]
  have h1rs_lo : (48 / 50 : ℝ) ≤ 1 - r' - s' := by linarith only [hr_50, hs1]
  have h1_term : (2 / 3 : ℝ) - (1 / 10 : ℝ) * s' ≤ t1 := by
    have hsum : t1 = (2 / 3 : ℝ) * (1 - p ^ 2) * (1 - r) := by dsimp [t1]; ring
    have hsplit : (2 / 3 : ℝ) * (1 - p ^ 2) * (1 - r) =
        2 / 3 - 2 / 3 * p ^ 2 - 2 / 3 * r + 2 / 3 * (p ^ 2 * r) := by ring
    have hmul : 0 ≤ (2 / 3 : ℝ) * (p ^ 2 * r) := by positivity
    linarith only [hsum, hsplit, hmul, hp_sq, hr_ub, hs0]
  have h2_term : 0 ≤ t2 := by
    have h25 : 5 * p * r' ^ 2 / (1 - s') ≤ p * (1 - s') := by
      have : 10 * r' ^ 2 ≤ 1 - s' := by linarith only [hr2_ub, h1s_lo]
      have hnum : 5 * (2 * p * r' ^ 2) ≤ p * (1 - s') := by nlinarith only [hp_nn, this]
      linarith only [h5div2, hdiv2_le, hnum]
    have hp1s_nn : 0 ≤ p * (1 - s') := mul_nonneg hp_nn h1s_pos.le
    have hc_lo : 0 ≤ 2 * p * (1 - s') + r' + p ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') -
        p ^ 2 * r' - 5 * p * r' ^ 2 / (1 - s') := by
      linarith only [hp1s_nn, hp2r_ub, h25, hr0, h2div1, hdiv1_nn]
    have hc_ub : 2 * p * (1 - s') + r' + p ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') -
        p ^ 2 * r' - 5 * p * r' ^ 2 / (1 - s') ≤ 1 / 2 := by
      linarith only [hp1s_ub, hp_ub, hr_50, hp2s_ub, hp_sq_c, h2div1, hdiv1_le, hr2_ub,
        hp2r_nn, h5div2, hdiv2_nn]
    have hprod_le : (1 - r' - s') * (2 * p * (1 - s') + r' + p ^ 2 * (1 - s') +
        2 * r' ^ 2 / (1 - s') - p ^ 2 * r' - 5 * p * r' ^ 2 / (1 - s')) ≤ 1 := by
      have hm := mul_le_mul h1rs_ub (by linarith only [hc_ub] : _ ≤ (1 : ℝ)) hc_lo (by norm_num)
      linarith only [hm]
    have hcyl_nn : 0 ≤ (1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2) := by positivity
    exact mul_nonneg (sub_nonneg.mpr hprod_le) hcyl_nn
  have h3_term : (4 / 10 : ℝ) * s' ≤ -t3 := by
    have hbrace : (3 : ℝ) * s' ≤ 2 * p * (1 - s') + 4 * r' - p ^ 2 * (1 - s') -
        3 * r' ^ 2 / (1 - s') - 2 * p * r' + 2 * p ^ 2 * r' + 6 * p * r' ^ 2 / (1 - s') := by
      have hp2s_s : p ^ 2 * (1 - s') ≤ (2 / 25 : ℝ) * s' := by linarith only [hp2s_ub, hp_sq]
      have hdiv2_s : p * r' ^ 2 / (1 - s') ≤ s' / 1000 := by
        have : 2 * p * r' ^ 2 ≤ (4 / 25 : ℝ) * (s' / 125000) := by
          nlinarith only [hp_nn, hp_ub, hr2_lin, hr0]
        linarith only [hdiv2_le, this, hs0]
      linarith only [hp1s_lo, hr0, hp2s_s, h3div1, hdiv1_s, hpr_s, hp2r_nn, h6div2, hdiv2_nn,
        hdiv2_s]
    have hcyl_lo : (1 / 4 : ℝ) ≤ (1 / 3 : ℝ) * (1 - p) ^ 2 * (1 - r ^ 2) := by
      have h1p2 : (24 / 25 : ℝ) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith only [hp_ub]
      have h1r2 : (999 / 1000 : ℝ) ≤ 1 - r ^ 2 := by nlinarith only [hr_nn, hr_1000]
      nlinarith only [h1p2, h1r2]
    have hleft : (48 / 50 : ℝ) * ((3 : ℝ) * s') ≤
        (1 - r' - s') * (2 * p * (1 - s') + 4 * r' - p ^ 2 * (1 - s') -
          3 * r' ^ 2 / (1 - s') - 2 * p * r' + 2 * p ^ 2 * r' + 6 * p * r' ^ 2 / (1 - s')) :=
      mul_le_mul h1rs_lo hbrace (by linarith only [hs0]) h1rs_nn
    have hmul := mul_le_mul hleft hcyl_lo (by norm_num) (le_trans (by linarith only [hs0]) hleft)
    have ht3_eq : -t3 =
        (1 - r' - s') * (2 * p * (1 - s') + 4 * r' - p ^ 2 * (1 - s') -
          3 * r' ^ 2 / (1 - s') - 2 * p * r' + 2 * p ^ 2 * r' + 6 * p * r' ^ 2 / (1 - s')) *
        ((1 / 3 : ℝ) * (1 - p) ^ 2 * (1 - r ^ 2)) := by dsimp [t3]; ring
    linarith only [ht3_eq, hmul, hs0]
  have h4_term : t4 ≤ (1 / 10 : ℝ) * s' := by
    have hpr_le : p * r' ≤ r' := by nlinarith only [hp_ub, hr0]
    have h4d : 4 * p * r' ^ 2 / (1 - s') ≤ 2 * r' ^ 2 / (1 - s') := by
      have hnum : 4 * p * r' ^ 2 ≤ 2 * r' ^ 2 := by nlinarith only [hp_ub, sq_nonneg r']
      exact div_le_div_of_nonneg_right hnum h1s_pos.le
    have hr3d : r' ^ 3 / (1 - s') ^ 2 ≤ r' := by
      rw [div_le_iff₀ (sq_pos_of_pos h1s_pos)]
      have : r' ^ 2 ≤ (1 - s') ^ 2 := by nlinarith only [hr0, hr_50, h1s_lo]
      nlinarith only [hr0, this]
    have hbrace_nn : 0 ≤ 3 * r' + 2 * p ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') - p * r' -
        2 * p ^ 2 * r' - 4 * p * r' ^ 2 / (1 - s') - r' ^ 3 / (1 - s') ^ 2 := by
      linarith only [hr0, hpr_le, hp2r_ub, h4d, hr3d]
    have hbrace : 3 * r' + 2 * p ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') - p * r' -
        2 * p ^ 2 * r' - 4 * p * r' ^ 2 / (1 - s') - r' ^ 3 / (1 - s') ^ 2 ≤ 1 / 10 := by
      linarith only [hr_50, hp2s_ub, hp_sq_c, h2div1, hdiv1_le, hr2_ub, hpr_nn, hp2r_nn, h4div2,
        hdiv2_nn, hdiv3_nn]
    have hcyl_nn : 0 ≤ (1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2) := by positivity
    have hcyl_ub : (1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2) ≤ s' := by
      have h1 : (1 - p) ^ 2 ≤ 1 := by nlinarith only [h1p_nn, hp_nn]
      have h2 : 1 - r ^ 2 ≤ 1 := by nlinarith only [sq_nonneg r]
      have h3 : (1 / 3 : ℝ) * p * (1 - p) ^ 2 ≤ (1 / 3 : ℝ) * p :=
        mul_le_of_le_one_right (by positivity) h1
      have h4 : (1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2) ≤ (1 / 3 : ℝ) * p * (1 - p) ^ 2 :=
        mul_le_of_le_one_right (by positivity) h2
      linarith only [h3, h4, hp_le, hs0]
    have hleft : (1 - r' - s') * (3 * r' + 2 * p ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') -
        p * r' - 2 * p ^ 2 * r' - 4 * p * r' ^ 2 / (1 - s') - r' ^ 3 / (1 - s') ^ 2) ≤ 1 / 10 := by
      have hm := mul_le_mul h1rs_ub hbrace hbrace_nn (by norm_num)
      linarith only [hm]
    have hmul := mul_le_mul hleft hcyl_ub hcyl_nn (by norm_num)
    dsimp [t4]
    linarith only [hmul]
  have h5_term : t5 ≤ (1 / 100 : ℝ) * s' := by
    have h1 : (1 - s') * (1 - r' - s') ≤ 1 := by
      have hm := mul_le_mul (by linarith only [hs0] : 1 - s' ≤ 1) h1rs_ub h1rs_nn (by norm_num)
      linarith only [hm]
    have hpoly_ub : (1 - s') ^ 2 - r' ^ 2 + p * r' ^ 2 ≤ 1 := by
      have hsq : (1 - s') ^ 2 ≤ 1 := by nlinarith only [h1s_pos, hs0]
      have hpr2 : p * r' ^ 2 ≤ r' ^ 2 := by nlinarith only [hp_ub, sq_nonneg r']
      linarith only [hsq, hpr2]
    have hpoly_nn : 0 ≤ (1 - s') ^ 2 - r' ^ 2 + p * r' ^ 2 := by
      have : r' ^ 2 ≤ (1 - s') ^ 2 := by nlinarith only [hr0, hr_50, h1s_lo]
      have : 0 ≤ p * r' ^ 2 := by positivity
      linarith only [‹r' ^ 2 ≤ (1 - s') ^ 2›, ‹0 ≤ p * r' ^ 2›]
    have hfac_ub : (1 - s') * (1 - r' - s') * ((1 - s') ^ 2 - r' ^ 2 + p * r' ^ 2) ≤ 1 := by
      have hm := mul_le_mul h1 hpoly_ub hpoly_nn (by norm_num)
      linarith only [hm]
    have hcyl_nn : 0 ≤ (2 / 3 : ℝ) * r * (1 - p) ^ 3 * (1 - r) := by
      have : 0 ≤ 1 - r := by linarith only [hr_1000]
      positivity
    have hcyl_ub : (2 / 3 : ℝ) * r * (1 - p) ^ 3 * (1 - r) ≤ s' / 100 := by
      have h1p3 : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ h1p_nn (by linarith only [hp_nn])
      have h1r1 : 1 - r ≤ 1 := by linarith only [hr_nn]
      have h2 : (2 / 3 : ℝ) * r * (1 - p) ^ 3 ≤ (2 / 3 : ℝ) * r :=
        mul_le_of_le_one_right (by positivity) h1p3
      have h3 : (2 / 3 : ℝ) * r * (1 - p) ^ 3 * (1 - r) ≤ (2 / 3 : ℝ) * r * (1 - p) ^ 3 :=
        mul_le_of_le_one_right (by positivity) h1r1
      linarith only [h2, h3, hr_ub, hs0]
    have hmul := mul_le_mul hfac_ub hcyl_ub hcyl_nn (by norm_num)
    dsimp [t5]
    linarith only [hmul]
  change t1 + t2 - t3 - t4 - t5 > 2 / 3
  linarith only [h1_term, h2_term, h3_term, h4_term, h5_term, hs0]

/-- Strengthened counterexample for compiled Section 9 Eq. `(9.1)` (`L1387`,
`\label{final_wt_fn_q=0}`): for every $\varepsilon_1, \varepsilon_2 \in (0, 1)$, there exist
$r' \in (0, \varepsilon_1]$ and $s' \in (0, \varepsilon_2]$ inside $\Theta'$ satisfying
`BondRegime1Ineq r' s'` and an invariant measure (`b1CexMeasure`) strictly violating the literal
Eq. `(9.1)` weight inequality `(9.2)`. -/
theorem not_bondB1_literal_eq_9_1 :
    ∀ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (r' s' : ℝ) (hΘ' : InBondParamSpace r' s'),
        (0 < r' ∧ r' ≤ ε₁) ∧ (0 < s' ∧ s' ≤ ε₂) ∧ BondRegime1Ineq r' s' ∧
        ∃ (μ : ProbabilityMeasure (ℤ → EnvelopeState)),
          IsTransReflInvariant μ ∧
            bondB1LiteralWeight r' s' ((bondEnvPCA r' s' hΘ'.bondProbBounds).step μ) >
              bondB1LiteralWeight r' s' μ -
                (1 - r' - s') * ((1 - s') * (2 * s' - s' ^ 2) - r') ^ 2 / (1 - s') *
                  cylProb μ [.D, .D] := by
  intro ε₁ hε₁ ε₂ hε₂
  let s' : ℝ := min ε₂ (1 / 50)
  let r' : ℝ := min ε₁ (s' ^ 3)
  have hs_pos : 0 < s' := lt_min hε₂.1 (by norm_num)
  have hs_le1 : s' ≤ ε₂ := min_le_left _ _
  have hs_50 : s' ≤ 1 / 50 := min_le_right _ _
  have hr_pos : 0 < r' := lt_min hε₁.1 (pow_pos hs_pos 3)
  have hr_le1 : r' ≤ ε₁ := min_le_left _ _
  have hr_s3 : r' ≤ s' ^ 3 := min_le_right _ _
  have hr_50 : r' ≤ 1 / 50 := hr_s3.trans ((pow_le_pow_left₀ hs_pos.le hs_50 3).trans (by norm_num))
  have hΘ' : InBondParamSpace r' s' := by
    rw [inBondParamSpace_iff]
    exact ⟨hr_pos.le, by linarith only [hr_50], hs_pos.le, by linarith only [hs_50],
      by linarith only [hr_pos, hs_pos], by linarith only [hr_50, hs_50]⟩
  have hB1 : BondRegime1Ineq r' s' := by
    refine (bondRegime1Ineq_iff_transformed r' s').mpr ?_
    refine bondSimplifiedRegime_implies_transformed ⟨hr_pos.le, hr_50⟩ ⟨hs_pos.le, hs_50⟩ ?_
    have hs2 : s' ^ 2 ≤ s' / 50 := by nlinarith only [hs_pos, hs_50]
    have hs3 : s' ^ 3 ≤ s' ^ 2 / 50 := by nlinarith only [hs_pos, hs_50]
    have hr_s : r' ≤ s' ^ 2 / 50 := by linarith only [hr_s3, hs3]
    have h1s : (49 : ℝ) / 50 ≤ 1 - s' := by linarith only [hs_50]
    have hp_lo : s' ≤ 2 * s' - s' ^ 2 := by nlinarith only [hs_pos, hs_50]
    have hp_sq : s' ^ 2 ≤ (2 * s' - s' ^ 2) ^ 2 := pow_le_pow_left₀ hs_pos.le hp_lo 2
    have h6s : (22 : ℝ) / 25 ≤ 1 - 6 * s' + 3 * s' ^ 2 := by
      nlinarith only [hs_pos, hs_50, sq_nonneg s']
    have h1 : (49 : ℝ) / 50 * s' ^ 2 ≤ (1 - s') * (2 * s' - s' ^ 2) ^ 2 :=
      mul_le_mul h1s hp_sq (sq_nonneg s') (by linarith only [h1s])
    have h2 := mul_le_mul h1 h6s (by norm_num) (by positivity)
    linarith only [h2, hr_s, sq_nonneg s']
  refine ⟨r', s', hΘ', ⟨hr_pos, hr_le1⟩, ⟨hs_pos, hs_le1⟩, hB1,
    b1CexMeasure, b1CexMeasure_isTransReflInvariant, ?_⟩
  have hs_lt : s' < 1 := by linarith only [hs_50]
  set p : ℝ := 2 * s' - s' ^ 2
  set r : ℝ := r' / (1 - s')
  have hstep : ∀ {n : ℕ} (a : Fin n → EnvelopeState) (v : ℝ),
      (1 / 3 : ℝ) * ∑ k : Fin 3, ∏ j : Fin n,
        genEnvTrans p 0 r
          (b1CexWord ⟨(j.1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩)
          (b1CexWord ⟨(j.1 + 1 + k.1) % 3, Nat.mod_lt _ (by decide)⟩) (a j) = v →
      cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step b1CexMeasure) (List.ofFn a) = v := by
    intro n a v hv
    rw [bondEnvPCA_eq_genEnvPCA hΘ'.bondProbBounds hs_lt, b1CexMeasure_cylProb_step]
    simpa [genEnvPCA_φ] using hv
  have hD : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step b1CexMeasure) [.D] =
      (2 / 3 : ℝ) * (1 - p) * (1 - r) :=
    hstep ![.D] _ (by simp [Fin.sum_univ_three, b1CexWord]; ring)
  have hWD : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step b1CexMeasure) [.W, .D] =
      (2 / 3 : ℝ) * p * (1 - p) * (1 - r) :=
    hstep ![.W, .D] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_two, b1CexWord]; ring)
  have hLWD : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step b1CexMeasure) [.L, .W, .D] =
      (1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2) :=
    hstep ![.L, .W, .D] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_three, b1CexWord]; ring)
  have hLD : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step b1CexMeasure) [.L, .D] =
      (1 / 3 : ℝ) * (1 - p) ^ 2 * (1 - r ^ 2) :=
    hstep ![.L, .D] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_two, b1CexWord]; ring)
  have hLDW : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step b1CexMeasure) [.L, .D, .W] =
      (1 / 3 : ℝ) * p * (1 - p) ^ 2 * (1 - r ^ 2) :=
    hstep ![.L, .D, .W] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_three, b1CexWord]; ring)
  have hLDL : cylProb ((bondEnvPCA r' s' hΘ'.bondProbBounds).step b1CexMeasure) [.L, .D, .L] =
      (2 / 3 : ℝ) * r * (1 - p) ^ 3 * (1 - r) :=
    hstep ![.L, .D, .L] _ (by simp [Fin.sum_univ_three, Fin.prod_univ_three, b1CexWord]; ring)
  have hcD : b1CexCount [.D] = 1 := by decide
  have hcWD : b1CexCount [.W, .D] = 1 := by decide
  have hc0 : ∀ w ∈ ([[.L, .W, .D], [.L, .D], [.L, .D, .W], [.L, .D, .L], [.D, .D]] :
      List (List EnvelopeState)), b1CexCount w = 0 := by decide
  dsimp [bondB1LiteralWeight]
  rw [hD, hWD, hLWD, hLD, hLDW, hLDL]
  simp only [b1CexMeasure_cylProb, hcD, hcWD,
    hc0 [.L, .W, .D] (by decide), hc0 [.L, .D] (by decide),
    hc0 [.L, .D, .W] (by decide), hc0 [.L, .D, .L] (by decide), hc0 [.D, .D] (by decide)]
  have hrhs :
      (1 / 3 : ℝ) * ((1 : ℕ) : ℝ) + (1 / 3 : ℝ) * ((1 : ℕ) : ℝ) +
        (1 - (1 - r' - s') * (2 * (2 * s' - s' ^ 2) * (1 - s') + r' +
          (2 * s' - s' ^ 2) ^ 2 * (1 - s') + 2 * r' ^ 2 / (1 - s') -
          (2 * s' - s' ^ 2) ^ 2 * r' - 5 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s'))) *
          ((1 / 3 : ℝ) * ((0 : ℕ) : ℝ)) -
        (1 - r' - s') * (-2 * (2 * s' - s' ^ 2) * (1 - s') - 4 * r' +
          (2 * s' - s' ^ 2) ^ 2 * (1 - s') + 3 * r' ^ 2 / (1 - s') +
          2 * (2 * s' - s' ^ 2) * r' - 2 * (2 * s' - s' ^ 2) ^ 2 * r' -
          6 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s')) * ((1 / 3 : ℝ) * ((0 : ℕ) : ℝ)) -
        (1 - r' - s') * (3 * r' + 2 * (2 * s' - s' ^ 2) ^ 2 * (1 - s') +
          2 * r' ^ 2 / (1 - s') - (2 * s' - s' ^ 2) * r' -
          2 * (2 * s' - s' ^ 2) ^ 2 * r' - 4 * (2 * s' - s' ^ 2) * r' ^ 2 / (1 - s') -
          r' ^ 3 / (1 - s') ^ 2) * ((1 / 3 : ℝ) * ((0 : ℕ) : ℝ)) -
        (1 - s') * (1 - r' - s') * ((1 - s') ^ 2 - r' ^ 2 + (2 * s' - s' ^ 2) * r' ^ 2) *
          ((1 / 3 : ℝ) * ((0 : ℕ) : ℝ)) -
        (1 - r' - s') * ((1 - s') * (2 * s' - s' ^ 2) - r') ^ 2 / (1 - s') *
          ((1 / 3 : ℝ) * ((0 : ℕ) : ℝ)) = (2 / 3 : ℝ) := by norm_num
  change _ > _
  rw [hrhs]
  exact bondB1Literal_b1Cex_ineq hs_pos hs_50 hr_pos hr_s3

end Papers.arxiv_2405_12199
