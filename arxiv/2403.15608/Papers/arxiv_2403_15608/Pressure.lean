module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elizabeth Sattler,
"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts",
arXiv:2403.15608 (v1), https://arxiv.org/abs/2403.15608v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2403_15608.SGapShift

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Topological Pressure and Core Pressure for Subshifts and $S$-Gap Shifts

This module formalizes the topological pressure and core pressure foundations from Section 3 of
Elizabeth Sattler, *"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts"*,
`arXiv:2403.15608v1`:

1. **Level-$n$ pressure sums and subshift topological pressure**:
   `Papers.arxiv_2403_15608.pressureSum`, `Papers.arxiv_2403_15608.subshiftPressure`, and
   `Papers.arxiv_2403_15608.pressureZero` establish Fekete convergence,
   $e^{n P(t)} \le \sum_{\omega \in \mathcal{L}_n(Y)} c_\omega^t$, strict antitonicity,
   Lipschitz continuity, convexity, weight monotonicity, unique zero $h \in [0, \infty)$, and
   summability for $t > h$.
2. **$S$-gap specialization, singleton formula, and nontriviality criterion**:
   `Papers.arxiv_2403_15608.sGapPressure` and `Papers.arxiv_2403_15608.sGapPressureZero`
   evaluate $P(t)$ and $h = 0$ on $S = \{s_0\}$ and prove $0 < h \iff S.\mathrm{Nontrivial}$.
3. **Guarded core pressure $Q(t)$**:
   `Papers.arxiv_2403_15608.coreSum`, `Papers.arxiv_2403_15608.corePressureEReal` (guarding
   empty core levels $\mathcal{G}_n = \emptyset$ by $-\infty$), and
   `Papers.arxiv_2403_15608.corePressure`
   prove the upper core bound $\sum_{\omega \in \mathcal{G}_n} c_\omega^t \le e^{n P(t)}$,
   $Q(t) \le P(t)$, the root-test representation, strict antitonicity, Lipschitz continuity, and
   singleton equality $Q = P$.

## Main declarations

* `Papers.arxiv_2403_15608.pressureSum`, `Papers.arxiv_2403_15608.subshiftPressure`,
  `Papers.arxiv_2403_15608.pressureZero`, `Papers.arxiv_2403_15608.tendsto_log_pressureSum_div`,
  `Papers.arxiv_2403_15608.exp_mul_subshiftPressure_le_pressureSum`,
  `Papers.arxiv_2403_15608.strictAnti_subshiftPressure`,
  `Papers.arxiv_2403_15608.continuous_subshiftPressure`,
  `Papers.arxiv_2403_15608.convexOn_subshiftPressure`,
  `Papers.arxiv_2403_15608.existsUnique_subshiftPressure_eq_zero`,
  `Papers.arxiv_2403_15608.pressureZero_nonneg`, `Papers.arxiv_2403_15608.pressureZero_mono`,
  `Papers.arxiv_2403_15608.summable_pressureSum_of_pressureZero_lt`.
* `Papers.arxiv_2403_15608.sGapPressure`, `Papers.arxiv_2403_15608.sGapPressureZero`,
  `Papers.arxiv_2403_15608.sGapPressure_singleton`,
  `Papers.arxiv_2403_15608.sGapPressureZero_singleton`,
  `Papers.arxiv_2403_15608.sGapPressureZero_pos_iff_nontrivial`.
* `Papers.arxiv_2403_15608.coreSum`, `Papers.arxiv_2403_15608.corePressureEReal`,
  `Papers.arxiv_2403_15608.corePressure`,
  `Papers.arxiv_2403_15608.coreSum_le_exp_mul_sGapPressure`,
  `Papers.arxiv_2403_15608.exp_corePressure_eq_limsup_rpow`,
  `Papers.arxiv_2403_15608.strictAnti_corePressure`,
  `Papers.arxiv_2403_15608.continuous_corePressure`,
  `Papers.arxiv_2403_15608.corePressure_singleton`.

## Source correspondence

* Section 3 (`arXiv:2403.15608v1`, lines 139--183, topological pressure definition and
  `\label{coreupperlemma}`).

## Formalization Notes

None (empty core levels $\mathcal{G}_n = \emptyset$ are guarded by $\bot \in \overline{\mathbb{R}}$
in `corePressureEReal`).
-/

@[expose] public section
noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_15608

/-! ### 1. Word-product power and shared increment/Lipschitz helpers -/

section WordProdHelpers
/-- For nonnegative letter weights `c`, raising `Dynamics.wordProd c ω` to a real exponent `t`
coincides with `Dynamics.wordProd (fun i ↦ c i ^ t) ω`. -/
theorem wordProd_rpow {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i) (ω : List Bool) (t : ℝ) :
    Dynamics.wordProd c ω ^ t = Dynamics.wordProd (fun i ↦ c i ^ t) ω := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    rw [Dynamics.wordProd_cons, Dynamics.wordProd_cons,
      Real.mul_rpow (hc b) (Dynamics.wordProd_nonneg hc ω), ih]

/-- Lower bound on `Dynamics.wordProd` in terms of `min (r false) (r true) ^ ω.length`. -/
theorem min_pow_le_wordProd {r : Bool → ℝ} (hr : ∀ i, 0 ≤ r i) (ω : List Bool) :
    min (r false) (r true) ^ ω.length ≤ Dynamics.wordProd r ω := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    rw [List.length_cons, pow_succ', Dynamics.wordProd_cons]
    exact mul_le_mul (by cases b <;> simp) ih (pow_nonneg (le_min (hr false) (hr true)) _) (hr b)

/-- Upper bound on `Dynamics.wordProd` in terms of `max (r false) (r true) ^ ω.length`. -/
theorem wordProd_le_max_pow {r : Bool → ℝ} (hr : ∀ i, 0 ≤ r i) (ω : List Bool) :
    Dynamics.wordProd r ω ≤ max (r false) (r true) ^ ω.length := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    rw [List.length_cons, pow_succ', Dynamics.wordProd_cons]
    exact mul_le_mul (by cases b <;> simp) ih (Dynamics.wordProd_nonneg hr ω)
      (le_trans (hr false) (le_max_left _ _))

private theorem wordProd_mono {c cBar : Bool → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hle : ∀ i, c i ≤ cBar i) (ω : List Bool) :
    Dynamics.wordProd c ω ≤ Dynamics.wordProd cBar ω := by
  induction ω with
  | nil => simp
  | cons b ω ih =>
    rw [Dynamics.wordProd_cons, Dynamics.wordProd_cons]
    exact mul_le_mul (hle b) ih (Dynamics.wordProd_nonneg hc ω) (le_trans (hc b) (hle b))

/-- Increment bounds for sums of `wordProd c ω ^ t` over equal-length words `ω ∈ W`. -/
theorem finsetSum_wordProd_increment_bounds (W : Finset (List Bool)) (n : ℕ)
    (hlen : ∀ ω ∈ W, ω.length = n) {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    min (c false) (c true) ^ ((n : ℝ) * (t₂ - t₁)) * (∑ ω ∈ W, Dynamics.wordProd c ω ^ t₁) ≤
        ∑ ω ∈ W, Dynamics.wordProd c ω ^ t₂ ∧
      ∑ ω ∈ W, Dynamics.wordProd c ω ^ t₂ ≤
        max (c false) (c true) ^ ((n : ℝ) * (t₂ - t₁)) *
          (∑ ω ∈ W, Dynamics.wordProd c ω ^ t₁) := by
  have hd : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht
  have hc₀ : ∀ i, 0 ≤ c i := fun i ↦ (hc i).le
  have hmin_nn : 0 ≤ min (c false) (c true) := le_min (hc₀ false) (hc₀ true)
  refine ⟨?_, ?_⟩ <;> rw [Finset.mul_sum] <;> refine Finset.sum_le_sum fun ω hω ↦ ?_
  · have hw := Dynamics.wordProd_pos hc ω
    rw [show Dynamics.wordProd c ω ^ t₂ =
        Dynamics.wordProd c ω ^ (t₂ - t₁) * Dynamics.wordProd c ω ^ t₁ by
      rw [← Real.rpow_add hw, sub_add_cancel]]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hw.le t₁)
    rw [Real.rpow_mul hmin_nn, Real.rpow_natCast, ← hlen ω hω]
    exact Real.rpow_le_rpow (pow_nonneg hmin_nn _) (min_pow_le_wordProd hc₀ ω) hd
  · have hw := Dynamics.wordProd_pos hc ω
    rw [show Dynamics.wordProd c ω ^ t₂ =
        Dynamics.wordProd c ω ^ (t₂ - t₁) * Dynamics.wordProd c ω ^ t₁ by
      rw [← Real.rpow_add hw, sub_add_cancel]]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hw.le t₁)
    rw [Real.rpow_mul (le_trans (hc₀ false) (le_max_left _ _)), Real.rpow_natCast, ← hlen ω hω]
    exact Real.rpow_le_rpow hw.le (wordProd_le_max_pow hc₀ ω) hd

/-- Lipschitz continuity from upper and lower `log max` / `log min` increment bounds. -/
theorem lipschitzWith_of_increment_bounds {f : ℝ → ℝ} {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1)
    (hup : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → f t₂ ≤ f t₁ + (t₂ - t₁) * Real.log (max (c false) (c true)))
    (hlo : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → (t₂ - t₁) * Real.log (min (c false) (c true)) ≤ f t₂ - f t₁) :
    LipschitzWith (Real.toNNReal (-Real.log (min (c false) (c true)))) f := by
  have hcmin : 0 < min (c false) (c true) := lt_min (hc₀ false) (hc₀ true)
  have hL_nn : 0 ≤ -Real.log (min (c false) (c true)) :=
    neg_nonneg.mpr (Real.log_nonpos hcmin.le ((min_le_left _ _).trans_lt (hc₁ false)).le)
  have hmax_neg : Real.log (max (c false) (c true)) < 0 :=
    Real.log_neg (lt_max_of_lt_left (hc₀ false)) (max_lt (hc₁ false) (hc₁ true))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hL_nn, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have hnonpos : f y - f x ≤ 0 := by
      linarith [hup hxy, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hmax_neg.le]
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (f x) (f y),
      abs_of_nonpos hnonpos]; linarith [hlo hxy]
  · have hnonpos : f x - f y ≤ 0 := by
      linarith [hup hyx, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyx) hmax_neg.le]
    rw [abs_of_nonpos hnonpos, abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith [hlo hyx]
end WordProdHelpers

/-! ### 2. Level-$n$ pressure sums and subshift topological pressure -/

section SubshiftPressure
/-- The level-`n` topological pressure sum $\sum_{\omega \in \mathcal{L}_n(Y)} c_\omega^t$ of a
binary one-sided subshift `Y` with letter weights `c : Bool → ℝ`. -/
def pressureSum (Y : Subshift Bool ℕ) (c : Bool → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ ω ∈ subshiftLangFinset Y n, Dynamics.wordProd c ω ^ t
/-- Definitional expansion of `pressureSum`. -/
theorem pressureSum_def (Y : Subshift Bool ℕ) (c : Bool → ℝ) (n : ℕ) (t : ℝ) :
    pressureSum Y c n t = ∑ ω ∈ subshiftLangFinset Y n, Dynamics.wordProd c ω ^ t := rfl
/-- At length `0`, the pressure sum of a nonempty subshift `Y` equals `1`. -/
@[simp] theorem pressureSum_zero {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    (c : Bool → ℝ) (t : ℝ) : pressureSum Y c 0 t = 1 := by
  rw [pressureSum_def, subshiftLangFinset_zero hY, Finset.sum_singleton, Dynamics.wordProd_nil,
    Real.one_rpow]
/-- At exponent `t = 0`, `pressureSum Y c n 0` equals `#(subshiftLangFinset Y n)`. -/
@[simp] theorem pressureSum_apply_zero (Y : Subshift Bool ℕ) (c : Bool → ℝ) (n : ℕ) :
    pressureSum Y c n 0 = (subshiftLangFinset Y n).card := by simp [pressureSum_def]
/-- At exponent `t = 0`, `pressureSum Y c n 0` equals `Y.wordComplexity n`. -/
theorem pressureSum_apply_zero_eq_wordComplexity (Y : Subshift Bool ℕ) (c : Bool → ℝ) (n : ℕ) :
    pressureSum Y c n 0 = Y.wordComplexity n := by
  rw [pressureSum_apply_zero, card_subshiftLangFinset_eq_wordComplexity]
/-- Nonnegativity of `pressureSum` for nonnegative letter weights. -/
theorem pressureSum_nonneg (Y : Subshift Bool ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i)
    (n : ℕ) (t : ℝ) : 0 ≤ pressureSum Y c n t :=
  Finset.sum_nonneg fun ω _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg hc ω) t
/-- Strict positivity of `pressureSum` on a nonempty subshift with positive letter weights. -/
theorem pressureSum_pos {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (n : ℕ) (t : ℝ) : 0 < pressureSum Y c n t :=
  Finset.sum_pos (fun ω _ ↦ Real.rpow_pos_of_pos (Dynamics.wordProd_pos hc ω) t)
    (subshiftLangFinset_nonempty hY n)

/-- **Submultiplicativity of level-$n$ pressure sums**: for nonnegative weights `c`,
`pressureSum Y c (m + k) t ≤ pressureSum Y c m t * pressureSum Y c k t`. -/
theorem pressureSum_add_le_mul (Y : Subshift Bool ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i)
    (m k : ℕ) (t : ℝ) :
    pressureSum Y c (m + k) t ≤ pressureSum Y c m t * pressureSum Y c k t := by
  classical
  let split : List Bool → List Bool × List Bool := fun w ↦ (w.take m, w.drop m)
  have hinj : Set.InjOn split (subshiftLangFinset Y (m + k)) := fun w₁ _ w₂ _ heq ↦ by
    have h1 : w₁.take m = w₂.take m := congrArg Prod.fst heq
    have h2 : w₁.drop m = w₂.drop m := congrArg Prod.snd heq
    rw [← List.take_append_drop m w₁, ← List.take_append_drop m w₂, h1, h2]
  have hsub : (subshiftLangFinset Y (m + k)).image split ⊆
      subshiftLangFinset Y m ×ˢ subshiftLangFinset Y k := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    exact Finset.mem_product.mpr ⟨take_mem_subshiftLangFinset hw, drop_mem_subshiftLangFinset hw⟩
  calc
    pressureSum Y c (m + k) t
        = ∑ w ∈ subshiftLangFinset Y (m + k),
            Dynamics.wordProd c (w.take m) ^ t * Dynamics.wordProd c (w.drop m) ^ t := by
          rw [pressureSum_def]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          conv_lhs => rw [← List.take_append_drop m w, Dynamics.wordProd_append]
          exact Real.mul_rpow (Dynamics.wordProd_nonneg hc _) (Dynamics.wordProd_nonneg hc _)
    _ = ∑ p ∈ (subshiftLangFinset Y (m + k)).image split,
          Dynamics.wordProd c p.1 ^ t * Dynamics.wordProd c p.2 ^ t :=
        (Finset.sum_image (f := fun p : List Bool × List Bool ↦
          Dynamics.wordProd c p.1 ^ t * Dynamics.wordProd c p.2 ^ t) hinj).symm
    _ ≤ ∑ p ∈ subshiftLangFinset Y m ×ˢ subshiftLangFinset Y k,
          Dynamics.wordProd c p.1 ^ t * Dynamics.wordProd c p.2 ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (Real.rpow_nonneg (Dynamics.wordProd_nonneg hc _) t)
            (Real.rpow_nonneg (Dynamics.wordProd_nonneg hc _) t)
    _ = pressureSum Y c m t * pressureSum Y c k t := by
        rw [pressureSum_def, pressureSum_def, Finset.sum_mul_sum, ← Finset.sum_product']

/-- The **topological pressure function**
$P(t) = \lim_{n \to \infty} \frac{1}{n} \log \sum_{\omega \in \mathcal{L}_n(Y)} c_\omega^t$
of a binary one-sided subshift `Y` with letter weights `c : Bool → ℝ`. -/
def subshiftPressure (Y : Subshift Bool ℕ) (c : Bool → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ Real.log (pressureSum Y c n t) / (n : ℝ))
/-- Definitional expansion of `subshiftPressure`. -/
theorem subshiftPressure_def (Y : Subshift Bool ℕ) (c : Bool → ℝ) (t : ℝ) :
    subshiftPressure Y c t =
      limUnder atTop (fun n : ℕ ↦ Real.log (pressureSum Y c n t) / (n : ℝ)) := rfl
/-- Subadditivity of `n ↦ Real.log (pressureSum Y c n t)` when `Y` is nonempty and `0 < c i`. -/
theorem log_pressureSum_subadditive {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    Subadditive (fun n : ℕ ↦ Real.log (pressureSum Y c n t)) := fun m k ↦
  (Real.log_le_log (pressureSum_pos hY hc (m + k) t)
    (pressureSum_add_le_mul Y (fun i ↦ (hc i).le) m k t)).trans_eq
    (Real.log_mul (pressureSum_pos hY hc m t).ne' (pressureSum_pos hY hc k t).ne')

private theorem bddBelow_range_log_pressureSum_div {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    BddBelow (range fun n : ℕ ↦ Real.log (pressureSum Y c n t) / (n : ℝ)) := by
  let μ : ℝ := min (c false ^ t) (c true ^ t)
  have hμ : 0 < μ := lt_min (Real.rpow_pos_of_pos (hc false) t) (Real.rpow_pos_of_pos (hc true) t)
  refine ⟨min 0 (Real.log μ), ?_⟩
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨w, hw⟩ := subshiftLangFinset_nonempty hY (m + 1)
    have hterm : μ ^ (m + 1) ≤ Dynamics.wordProd c w ^ t := by
      rw [wordProd_rpow (fun i ↦ (hc i).le), ← (mem_subshiftLangFinset_iff.mp hw).1]
      exact min_pow_le_wordProd (fun i ↦ Real.rpow_nonneg (hc i).le t) w
    have hsum : μ ^ (m + 1) ≤ pressureSum Y c (m + 1) t :=
      hterm.trans <| Finset.single_le_sum
        (fun u _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hc i).le) u) t) hw
    have hlog : ((m + 1 : ℕ) : ℝ) * Real.log μ ≤ Real.log (pressureSum Y c (m + 1) t) := by
      simpa [Real.log_pow] using Real.log_le_log (pow_pos hμ (m + 1)) hsum
    exact (min_le_right 0 (Real.log μ)).trans
      ((le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr (by linarith))

/-- Fekete infimum formula for `subshiftPressure` over `n ≥ 1`. -/
theorem subshiftPressure_eq_sInf {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    subshiftPressure Y c t =
      sInf ((fun n : ℕ ↦ Real.log (pressureSum Y c n t) / (n : ℝ)) '' Ici 1) := by
  have hsub := log_pressureSum_subadditive hY hc t
  rw [subshiftPressure_def,
    (hsub.tendsto_lim (bddBelow_range_log_pressureSum_div hY hc t)).limUnder_eq, Subadditive.lim]

/-- **Convergence of topological pressure**: when `Y` is nonempty and `0 < c i` for each `i`,
`Real.log (pressureSum Y c n t) / n` converges to `subshiftPressure Y c t` as `n → ∞`. -/
theorem tendsto_log_pressureSum_div {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (pressureSum Y c n t) / (n : ℝ)) atTop
      (𝓝 (subshiftPressure Y c t)) := by
  have hsub := log_pressureSum_subadditive hY hc t
  have htend := hsub.tendsto_lim (bddBelow_range_log_pressureSum_div hY hc t)
  rwa [subshiftPressure_eq_sInf hY hc t, ← Subadditive.lim]

/-- At `t = 0`, `subshiftPressure Y c 0` equals the Fekete topological entropy limit
`sInf ((fun n ↦ Real.log (Y.wordComplexity n) / n) '' Set.Ici 1)` of
`tendsto_log_wordComplexity_div`. -/
theorem subshiftPressure_zero_eq_sInf_wordComplexity {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) (c : Bool → ℝ) :
    subshiftPressure Y c 0 =
      sInf ((fun n : ℕ ↦ Real.log (Y.wordComplexity n) / (n : ℝ)) '' Ici 1) := by
  have htend := tendsto_log_wordComplexity_div hY (Y.mapsTo 1)
  have heq : (fun n : ℕ ↦ Real.log (pressureSum Y c n 0) / (n : ℝ)) =
      fun n : ℕ ↦ Real.log (wordComplexity (Y : Set (ℕ → Bool)) n) / (n : ℝ) := by
    ext n; rw [pressureSum_apply_zero_eq_wordComplexity, Subshift.wordComplexity_eq]
  rw [subshiftPressure_def, heq, htend.limUnder_eq]; simp [Subshift.wordComplexity_eq]

/-- **Level-$n$ exponential lower bound**: for every `n : ℕ` on a nonempty subshift with `0 < c i`,
`Real.exp (n * subshiftPressure Y c t) ≤ pressureSum Y c n t`. -/
theorem exp_mul_subshiftPressure_le_pressureSum {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (n : ℕ) (t : ℝ) :
    Real.exp ((n : ℝ) * subshiftPressure Y c t) ≤ pressureSum Y c n t := by
  cases n with
  | zero => simp [hY]
  | succ m =>
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle :
        subshiftPressure Y c t ≤ Real.log (pressureSum Y c (m + 1) t) / ((m + 1 : ℕ) : ℝ) := by
      rw [subshiftPressure_eq_sInf hY hc t]
      exact csInf_le ((bddBelow_range_log_pressureSum_div hY hc t).mono (image_subset_range _ _))
        ⟨m + 1, mem_Ici.mpr (Nat.succ_pos m), rfl⟩
    exact (Real.exp_le_exp.mpr (by linarith [(le_div_iff₀ hn_pos).mp hle])).trans_eq
      (Real.exp_log (pressureSum_pos hY hc (m + 1) t))

/-- Upper increment bound on `subshiftPressure` for `t₁ ≤ t₂`. -/
theorem subshiftPressure_le_add_mul_log_max {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ} (hc : ∀ i, 0 < c i)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    subshiftPressure Y c t₂ ≤
      subshiftPressure Y c t₁ + (t₂ - t₁) * Real.log (max (c false) (c true)) := by
  have hcmax : 0 < max (c false) (c true) := lt_max_of_lt_left (hc false)
  refine le_of_tendsto_of_tendsto (tendsto_log_pressureSum_div hY hc t₂)
    ((tendsto_log_pressureSum_div hY hc t₁).add_const _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hup := (finsetSum_wordProd_increment_bounds (subshiftLangFinset Y n) n
    (fun ω hω ↦ (mem_subshiftLangFinset_iff.mp hω).1) hc ht).2
  have hrpow_pos := Real.rpow_pos_of_pos hcmax ((n : ℝ) * (t₂ - t₁))
  have hlog := (Real.log_le_log (pressureSum_pos hY hc n t₂) hup).trans_eq <|
    (Real.log_mul hrpow_pos.ne' (pressureSum_pos hY hc n t₁).ne').trans
      (by rw [Real.log_rpow hcmax])
  calc
    Real.log (pressureSum Y c n t₂) / (n : ℝ)
        ≤ ((n : ℝ) * (t₂ - t₁) * Real.log (max (c false) (c true)) +
            Real.log (pressureSum Y c n t₁)) / (n : ℝ) := div_le_div_of_nonneg_right hlog hn_pos.le
    _ = Real.log (pressureSum Y c n t₁) / (n : ℝ) +
          (t₂ - t₁) * Real.log (max (c false) (c true)) := by
      rw [add_div, mul_assoc, mul_div_cancel_left₀ _ hn_pos.ne', add_comm]

/-- Lower increment bound on `subshiftPressure` for `t₁ ≤ t₂`. -/
theorem mul_log_min_le_subshiftPressure_sub {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ} (hc : ∀ i, 0 < c i)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (t₂ - t₁) * Real.log (min (c false) (c true)) ≤
      subshiftPressure Y c t₂ - subshiftPressure Y c t₁ := by
  have hcmin : 0 < min (c false) (c true) := lt_min (hc false) (hc true)
  suffices h : subshiftPressure Y c t₁ + (t₂ - t₁) * Real.log (min (c false) (c true)) ≤
      subshiftPressure Y c t₂ by linarith
  refine le_of_tendsto_of_tendsto ((tendsto_log_pressureSum_div hY hc t₁).add_const _)
    (tendsto_log_pressureSum_div hY hc t₂) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlo := (finsetSum_wordProd_increment_bounds (subshiftLangFinset Y n) n
    (fun ω hω ↦ (mem_subshiftLangFinset_iff.mp hω).1) hc ht).1
  have hrpow_pos := Real.rpow_pos_of_pos hcmin ((n : ℝ) * (t₂ - t₁))
  have hlog : (n : ℝ) * (t₂ - t₁) * Real.log (min (c false) (c true)) +
      Real.log (pressureSum Y c n t₁) ≤ Real.log (pressureSum Y c n t₂) := by
    have := Real.log_le_log (mul_pos hrpow_pos (pressureSum_pos hY hc n t₁)) hlo
    rwa [Real.log_mul hrpow_pos.ne' (pressureSum_pos hY hc n t₁).ne', Real.log_rpow hcmin] at this
  calc
    Real.log (pressureSum Y c n t₁) / (n : ℝ) +
        (t₂ - t₁) * Real.log (min (c false) (c true))
        = ((n : ℝ) * (t₂ - t₁) * Real.log (min (c false) (c true)) +
            Real.log (pressureSum Y c n t₁)) / (n : ℝ) := by
      rw [add_div, mul_assoc, mul_div_cancel_left₀ _ hn_pos.ne', add_comm]
    _ ≤ Real.log (pressureSum Y c n t₂) / (n : ℝ) := div_le_div_of_nonneg_right hlog hn_pos.le

/-- **Strict antitonicity of `subshiftPressure`** under contraction weights `0 < c i < 1`. -/
theorem strictAnti_subshiftPressure {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    StrictAnti (subshiftPressure Y c) := fun t₁ t₂ hlt ↦ by
  have hlog := Real.log_neg (lt_max_of_lt_left (hc₀ false)) (max_lt (hc₁ false) (hc₁ true))
  linarith [subshiftPressure_le_add_mul_log_max hY hc₀ hlt.le,
    mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hlog]

/-- **Lipschitz continuity of `subshiftPressure`** under contraction weights `0 < c i < 1`. -/
theorem lipschitzWith_subshiftPressure {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    LipschitzWith (Real.toNNReal (-Real.log (min (c false) (c true)))) (subshiftPressure Y c) :=
  lipschitzWith_of_increment_bounds hc₀ hc₁
    (fun _ _ ht ↦ subshiftPressure_le_add_mul_log_max hY hc₀ ht)
    (fun _ _ ht ↦ mul_log_min_le_subshiftPressure_sub hY hc₀ ht)

/-- **Continuity of `subshiftPressure`** under contraction weights `0 < c i < 1`. -/
theorem continuous_subshiftPressure {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    Continuous (subshiftPressure Y c) :=
  (lipschitzWith_subshiftPressure hY hc₀ hc₁).continuous

/-- Log-convexity (Hölder) bound on `pressureSum`: for `0 < a`, `0 < b`, `a + b = 1`, and positive
weights `c`,
`pressureSum Y c n (a * t₁ + b * t₂) ≤ pressureSum Y c n t₁ ^ a * pressureSum Y c n t₂ ^ b`. -/
theorem pressureSum_rpow_convex_le (Y : Subshift Bool ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 < c i)
    (n : ℕ) (t₁ t₂ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    pressureSum Y c n (a * t₁ + b * t₂) ≤
      pressureSum Y c n t₁ ^ a * pressureSum Y c n t₂ ^ b := by
  have hpq : (1 / a).HolderConjugate (1 / b) :=
    Real.holderConjugate_iff.mpr ⟨one_lt_one_div ha (by linarith), by simp [hab]⟩
  have h1 : pressureSum Y c n (a * t₁ + b * t₂) =
      ∑ ω ∈ subshiftLangFinset Y n,
        Dynamics.wordProd c ω ^ (a * t₁) * Dynamics.wordProd c ω ^ (b * t₂) := by
    rw [pressureSum_def]
    exact Finset.sum_congr rfl fun ω _ ↦ Real.rpow_add (Dynamics.wordProd_pos hc ω) _ _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (subshiftLangFinset Y n) hpq
    (f := fun ω ↦ Dynamics.wordProd c ω ^ (a * t₁))
    (g := fun ω ↦ Dynamics.wordProd c ω ^ (b * t₂))
    (fun ω _ ↦ Real.rpow_nonneg (Dynamics.wordProd_pos hc ω).le _)
    (fun ω _ ↦ Real.rpow_nonneg (Dynamics.wordProd_pos hc ω).le _)
  rw [h1]; refine hholder.trans_eq ?_
  have hf : ∑ ω ∈ subshiftLangFinset Y n, (Dynamics.wordProd c ω ^ (a * t₁)) ^ (1 / a) =
      pressureSum Y c n t₁ := by
    rw [pressureSum_def]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Real.rpow_mul (Dynamics.wordProd_pos hc ω).le, show a * t₁ * (1 / a) = t₁ by field_simp]
  have hg : ∑ ω ∈ subshiftLangFinset Y n, (Dynamics.wordProd c ω ^ (b * t₂)) ^ (1 / b) =
      pressureSum Y c n t₂ := by
    rw [pressureSum_def]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Real.rpow_mul (Dynamics.wordProd_pos hc ω).le, show b * t₂ * (1 / b) = t₂ by field_simp]
  rw [hf, hg, one_div_one_div, one_div_one_div]

/-- **Convexity of `subshiftPressure`** on `ℝ` when `Y` is nonempty and `0 < c i`. -/
theorem convexOn_subshiftPressure {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) :
    ConvexOn ℝ Set.univ (subshiftPressure Y c) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  refine le_of_tendsto_of_tendsto (tendsto_log_pressureSum_div hY hc (a * t₁ + b * t₂))
    (((tendsto_log_pressureSum_div hY hc t₁).const_mul a).add
      ((tendsto_log_pressureSum_div hY hc t₂).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp₁ := pressureSum_pos hY hc n t₁; have hp₂ := pressureSum_pos hY hc n t₂
  have hlog : Real.log (pressureSum Y c n (a * t₁ + b * t₂)) ≤
      a * Real.log (pressureSum Y c n t₁) + b * Real.log (pressureSum Y c n t₂) := by
    have := Real.log_le_log (pressureSum_pos hY hc n (a * t₁ + b * t₂))
      (pressureSum_rpow_convex_le Y hc n t₁ t₂ ha_pos hb_pos hab)
    rwa [Real.log_mul (Real.rpow_pos_of_pos hp₁ a).ne' (Real.rpow_pos_of_pos hp₂ b).ne',
      Real.log_rpow hp₁, Real.log_rpow hp₂] at this
  calc
    Real.log (pressureSum Y c n (a * t₁ + b * t₂)) / (n : ℝ)
        ≤ (a * Real.log (pressureSum Y c n t₁) +
            b * Real.log (pressureSum Y c n t₂)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hlog hn_pos.le
    _ = a * (Real.log (pressureSum Y c n t₁) / (n : ℝ)) +
          b * (Real.log (pressureSum Y c n t₂) / (n : ℝ)) := by ring

/-- Monotonicity of `pressureSum` in the letter weights for `0 ≤ t`. -/
theorem pressureSum_mono_weights (Y : Subshift Bool ℕ) {c cBar : Bool → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hle : ∀ i, c i ≤ cBar i) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    pressureSum Y c n t ≤ pressureSum Y cBar n t :=
  Finset.sum_le_sum fun ω _ ↦
    Real.rpow_le_rpow (Dynamics.wordProd_nonneg hc ω) (wordProd_mono hc hle ω) ht

/-- Monotonicity of `subshiftPressure` in the letter weights for `0 ≤ t`. -/
theorem subshiftPressure_mono_weights {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c cBar : Bool → ℝ} (hc : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i) {t : ℝ} (ht : 0 ≤ t) :
    subshiftPressure Y c t ≤ subshiftPressure Y cBar t := by
  refine le_of_tendsto_of_tendsto (tendsto_log_pressureSum_div hY hc t)
    (tendsto_log_pressureSum_div hY (fun i ↦ (hc i).trans_le (hle i)) t) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact div_le_div_of_nonneg_right (Real.log_le_log (pressureSum_pos hY hc n t)
    (pressureSum_mono_weights Y (fun i ↦ (hc i).le) hle n ht))
    (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)).le

/-- Nonnegativity `0 ≤ subshiftPressure Y c 0` on any nonempty subshift `Y`. -/
theorem subshiftPressure_zero_nonneg {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    (c : Bool → ℝ) : 0 ≤ subshiftPressure Y c 0 := by
  rw [subshiftPressure_zero_eq_sInf_wordComplexity hY c]
  simpa [Subshift.wordComplexity_eq] using sInf_log_wordComplexity_div_nonneg hY

/-- The unique pressure zero $h \in [0, \infty)$ of `subshiftPressure Y c`, defined as
`sInf {t : ℝ | subshiftPressure Y c t ≤ 0}`. -/
def pressureZero (Y : Subshift Bool ℕ) (c : Bool → ℝ) : ℝ :=
  sInf {t : ℝ | subshiftPressure Y c t ≤ 0}
/-- Definitional expansion of `pressureZero`. -/
theorem pressureZero_def (Y : Subshift Bool ℕ) (c : Bool → ℝ) :
    pressureZero Y c = sInf {t : ℝ | subshiftPressure Y c t ≤ 0} := rfl

private theorem exists_subshiftPressure_eq_zero {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    ∃ h : ℝ, 0 ≤ h ∧ subshiftPressure Y c h = 0 := by
  let γ : ℝ := -Real.log (max (c false) (c true))
  have hγ : 0 < γ := neg_pos.mpr <|
    Real.log_neg (lt_max_of_lt_left (hc₀ false)) (max_lt (hc₁ false) (hc₁ true))
  have hp0 : 0 ≤ subshiftPressure Y c 0 := subshiftPressure_zero_nonneg hY c
  let T : ℝ := (subshiftPressure Y c 0 + 1) / γ
  have hT_nn : 0 ≤ T := div_nonneg (by linarith) hγ.le
  have hpT : subshiftPressure Y c T ≤ 0 := by
    have hup := subshiftPressure_le_add_mul_log_max hY hc₀ hT_nn
    have hmul : (T - 0) * Real.log (max (c false) (c true)) = -(subshiftPressure Y c 0 + 1) := by
      rw [sub_zero, show Real.log (max (c false) (c true)) = -γ by simp [γ],
        mul_neg, div_mul_cancel₀ _ hγ.ne']
    linarith
  obtain ⟨h, hm, he⟩ := intermediate_value_Icc' hT_nn
    (continuous_subshiftPressure hY hc₀ hc₁).continuousOn ⟨hpT, hp0⟩
  exact ⟨h, hm.1, he⟩

/-- Evaluation at `pressureZero`: `subshiftPressure Y c (pressureZero Y c) = 0`. -/
@[simp] theorem subshiftPressure_pressureZero {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    subshiftPressure Y c (pressureZero Y c) = 0 := by
  obtain ⟨h, _, hh⟩ := exists_subshiftPressure_eq_zero hY hc₀ hc₁
  have hleast : IsLeast {t : ℝ | subshiftPressure Y c t ≤ 0} h := by
    refine ⟨hh.le, fun t (ht : subshiftPressure Y c t ≤ 0) ↦ ?_⟩
    by_contra! hlt; linarith [strictAnti_subshiftPressure hY hc₀ hc₁ hlt]
  rw [pressureZero_def, hleast.csInf_eq]; exact hh

/-- `t = pressureZero Y c` holds if and only if `subshiftPressure Y c t = 0`. -/
theorem eq_pressureZero_iff {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} :
    t = pressureZero Y c ↔ subshiftPressure Y c t = 0 :=
  ⟨fun h ↦ h ▸ subshiftPressure_pressureZero hY hc₀ hc₁, fun ht ↦
    (strictAnti_subshiftPressure hY hc₀ hc₁).injective
      (ht.trans (subshiftPressure_pressureZero hY hc₀ hc₁).symm)⟩

/-- `subshiftPressure Y c t = 0` holds if and only if `t = pressureZero Y c`. -/
theorem subshiftPressure_eq_zero_iff {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} :
    subshiftPressure Y c t = 0 ↔ t = pressureZero Y c :=
  (eq_pressureZero_iff hY hc₀ hc₁).symm

/-- **Existence and uniqueness of the topological pressure zero**: for a nonempty subshift `Y` and
contraction weights `0 < c i < 1`, there exists a unique `h : ℝ` with `subshiftPressure Y c h = 0`.
-/
theorem existsUnique_subshiftPressure_eq_zero {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    ∃! h : ℝ, subshiftPressure Y c h = 0 :=
  ⟨pressureZero Y c, subshiftPressure_pressureZero hY hc₀ hc₁,
    fun _ ht ↦ (eq_pressureZero_iff hY hc₀ hc₁).mpr ht⟩

/-- Sign characterization `0 < subshiftPressure Y c t ↔ t < pressureZero Y c`. -/
theorem subshiftPressure_pos_iff {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} :
    0 < subshiftPressure Y c t ↔ t < pressureZero Y c := by
  rw [← subshiftPressure_pressureZero hY hc₀ hc₁]
  exact (strictAnti_subshiftPressure hY hc₀ hc₁).lt_iff_gt

/-- Sign characterization `subshiftPressure Y c t < 0 ↔ pressureZero Y c < t`. -/
theorem subshiftPressure_neg_iff {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} :
    subshiftPressure Y c t < 0 ↔ pressureZero Y c < t := by
  rw [← subshiftPressure_pressureZero hY hc₀ hc₁]
  exact (strictAnti_subshiftPressure hY hc₀ hc₁).lt_iff_gt

/-- Nonnegativity `0 ≤ pressureZero Y c` under contraction weights `0 < c i < 1`. -/
theorem pressureZero_nonneg {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    0 ≤ pressureZero Y c := by
  by_contra! hlt
  linarith [(subshiftPressure_neg_iff hY hc₀ hc₁).mpr hlt, subshiftPressure_zero_nonneg hY c]

/-- Monotonicity of `pressureZero` in the letter weights: if `0 < c i ≤ cBar i < 1`, then
`pressureZero Y c ≤ pressureZero Y cBar`. -/
theorem pressureZero_mono {Y : Subshift Bool ℕ} (hY : (Y : Set (ℕ → Bool)).Nonempty)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) :
    pressureZero Y c ≤ pressureZero Y cBar := by
  have hc₁ : ∀ i, c i < 1 := fun i ↦ (hle i).trans_lt (hcBar₁ i)
  have h0 : 0 ≤ subshiftPressure Y cBar (pressureZero Y c) := by
    rw [← subshiftPressure_pressureZero hY hc₀ hc₁]
    exact subshiftPressure_mono_weights hY hc₀ hle (pressureZero_nonneg hY hc₀ hc₁)
  by_contra! hlt
  linarith [(subshiftPressure_neg_iff hY (fun i ↦ (hc₀ i).trans_le (hle i)) hcBar₁).mpr hlt]

/-- Whenever `pressureZero Y c < t`, `subshiftPressure Y c t < 0`. -/
theorem subshiftPressure_neg_of_pressureZero_lt {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} (ht : pressureZero Y c < t) :
    subshiftPressure Y c t < 0 :=
  (subshiftPressure_neg_iff hY hc₀ hc₁).mpr ht

/-- Whenever `pressureZero Y c < t`, the sequence `n ↦ pressureSum Y c n t` is summable. -/
theorem summable_pressureSum_of_pressureZero_lt {Y : Subshift Bool ℕ}
    (hY : (Y : Set (ℕ → Bool)).Nonempty) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} (ht : pressureZero Y c < t) :
    Summable (fun n : ℕ ↦ pressureSum Y c n t) := by
  have hp : subshiftPressure Y c t < 0 := subshiftPressure_neg_of_pressureZero_lt hY hc₀ hc₁ ht
  let r : ℝ := subshiftPressure Y c t / 2
  have hr_neg : r < 0 := by dsimp [r]; linarith
  have hr_lt : subshiftPressure Y c t < r := by dsimp [r]; linarith
  have hev := (tendsto_log_pressureSum_div hY hc₀ t).eventually (gt_mem_nhds hr_lt)
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (Real.exp_pos r).le (Real.exp_lt_one_iff.mpr hr_neg)) ?_
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpos := pressureSum_pos hY hc₀ n t
  have hlog : Real.log (pressureSum Y c n t) ≤ (n : ℝ) * r := by
    have := (div_lt_iff₀ hn_pos).mp hn; linarith
  rw [Real.norm_of_nonneg hpos.le]
  exact ((Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hlog)).trans_eq
    (Real.exp_nat_mul r n)
end SubshiftPressure

/-! ### 3. $S$-gap shift pressure, singleton formula, and nontriviality criterion -/

section SGapPressure
/-- The topological pressure function $P(t)$ of the one-sided $S$-gap shift `sGapSubshift S`. -/
def sGapPressure (S : Set ℕ) (c : Bool → ℝ) (t : ℝ) : ℝ :=
  subshiftPressure (sGapSubshift S) c t
/-- Definitional expansion of `sGapPressure`. -/
theorem sGapPressure_def (S : Set ℕ) (c : Bool → ℝ) (t : ℝ) :
    sGapPressure S c t = subshiftPressure (sGapSubshift S) c t := rfl
/-- The unique pressure zero $h \in [0, \infty)$ of `sGapPressure S c`. -/
def sGapPressureZero (S : Set ℕ) (c : Bool → ℝ) : ℝ :=
  pressureZero (sGapSubshift S) c
/-- Definitional expansion of `sGapPressureZero`. -/
theorem sGapPressureZero_def (S : Set ℕ) (c : Bool → ℝ) :
    sGapPressureZero S c = pressureZero (sGapSubshift S) c := rfl
/-- Evaluation `sGapPressure S c (sGapPressureZero S c) = 0`. -/
@[simp] theorem sGapPressure_sGapPressureZero {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    sGapPressure S c (sGapPressureZero S c) = 0 :=
  subshiftPressure_pressureZero (sGapSubshift_nonempty hS) hc₀ hc₁
/-- Nonnegativity `0 ≤ sGapPressureZero S c`. -/
theorem sGapPressureZero_nonneg {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    0 ≤ sGapPressureZero S c :=
  pressureZero_nonneg (sGapSubshift_nonempty hS) hc₀ hc₁
/-- Monotonicity `sGapPressureZero S c ≤ sGapPressureZero S cBar` for `0 < c i ≤ cBar i < 1`. -/
theorem sGapPressureZero_mono {S : Set ℕ} (hS : S.Nonempty)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) :
    sGapPressureZero S c ≤ sGapPressureZero S cBar :=
  pressureZero_mono (sGapSubshift_nonempty hS) hc₀ hle hcBar₁

private theorem sGapSeq_singleton_period {m s₀ : ℕ} (hm : m ≤ s₀) :
    sGapSeq m (fun _ ↦ s₀) =
      PiNat.prependWord ((List.replicate m false ++ [true]) ++ List.replicate (s₀ - m) false)
        (sGapSeq m (fun _ ↦ s₀)) := by
  have hs₀ : s₀ = (s₀ - m) + m := (Nat.sub_add_cancel hm).symm
  have hrep : sGapSeq s₀ (fun _ ↦ s₀) =
      PiNat.prependWord (List.replicate (s₀ - m) false) (sGapSeq m (fun _ ↦ s₀)) := by
    rw [sGapSeq_eq_prependWord_replicate s₀]; nth_rw 1 [hs₀]
    rw [List.replicate_add, PiNat.prependWord_append, ← sGapSeq_eq_prependWord_replicate]
  rw [PiNat.prependWord_append, ← hrep]; exact sGapSeq_eq_prependWord_block m (fun _ ↦ s₀)

private theorem wordProd_prefixWord_sGapSeq_singleton_mul {m s₀ : ℕ} (hm : m ≤ s₀)
    (c : Bool → ℝ) (k : ℕ) :
    Dynamics.wordProd c (prefixWord (sGapSeq m (fun _ ↦ s₀)) (k * (s₀ + 1))) =
      (c false ^ s₀ * c true) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let u : List Bool := (List.replicate m false ++ [true]) ++ List.replicate (s₀ - m) false
    have hlen : u.length = s₀ + 1 := by simp [u]; omega
    have hp : prefixWord (sGapSeq m (fun _ ↦ s₀)) ((k + 1) * (s₀ + 1)) =
        u ++ prefixWord (sGapSeq m (fun _ ↦ s₀)) (k * (s₀ + 1)) := by
      rw [Nat.succ_mul, Nat.add_comm _ (s₀ + 1)]
      conv_lhs => rw [sGapSeq_singleton_period hm]
      rw [prefixWord_add, ← hlen, prefixWord_prependWord, shift_length_prependWord]
    have hu_prod : Dynamics.wordProd c u = c false ^ s₀ * c true := by
      simp only [u, Dynamics.wordProd_append, wordProd_replicate, Dynamics.wordProd_singleton]
      have : c false ^ m * c true * c false ^ (s₀ - m) = c false ^ (m + (s₀ - m)) * c true := by
        rw [pow_add]; ring
      rw [this, Nat.add_sub_of_le hm]
    rw [hp, Dynamics.wordProd_append, hu_prod, ih, pow_succ']

/-- On the singleton gap set `{s₀}`, every allowable word of length `k * (s₀ + 1)` has
product weight `(c false ^ s₀ * c true) ^ k`. -/
theorem wordProd_eq_of_mem_sGapLangFinset_singleton {s₀ k : ℕ} {w : List Bool}
    (hw : w ∈ sGapLangFinset {s₀} (k * (s₀ + 1))) (c : Bool → ℝ) :
    Dynamics.wordProd c w = (c false ^ s₀ * c true) ^ k := by
  rcases mem_sGapLangFinset_iff.mp hw with ⟨hlen, hwL⟩
  obtain ⟨_, ⟨m, gaps, hgaps, hm, rfl⟩, hpre⟩ := mem_prefixLanguage_sGapSubshift_iff.mp hwL
  have hgaps_eq : gaps = fun _ ↦ s₀ := funext fun j ↦ mem_singleton_iff.mp (hgaps j)
  rw [hgaps_eq, hlen] at hpre
  rw [← hpre, wordProd_prefixWord_sGapSeq_singleton_mul
    (by simpa using hm (Set.finite_singleton s₀))]

/-- **Singleton $S$-gap pressure formula**: for $S = \{s_0\}$ and positive weights `c`,
`sGapPressure {s₀} c t = t * Real.log (c false ^ s₀ * c true) / (s₀ + 1)`. -/
theorem sGapPressure_singleton (s₀ : ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    sGapPressure {s₀} c t =
      t * Real.log (c false ^ s₀ * c true) / ((s₀ + 1 : ℕ) : ℝ) := by
  have hS : ({s₀} : Set ℕ).Nonempty := singleton_nonempty s₀
  let L : ℕ := s₀ + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let B : ℝ := (c false ^ s₀ * c true) ^ t
  have hbase_pos : 0 < c false ^ s₀ * c true := mul_pos (pow_pos (hc false) s₀) (hc true)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hbase_pos t
  have hsub_tend : Tendsto (fun k : ℕ ↦
      Real.log (pressureSum (sGapSubshift {s₀}) c (k * L) t) / ((k * L : ℕ) : ℝ))
      atTop (𝓝 (sGapPressure {s₀} c t)) :=
    (tendsto_log_pressureSum_div (sGapSubshift_nonempty hS) hc t).comp
      (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k (Nat.succ_pos s₀)) tendsto_id)
  have heq_card : ∀ k : ℕ, pressureSum (sGapSubshift {s₀}) c (k * L) t =
      ((sGapLangFinset {s₀} (k * L)).card : ℝ) * B ^ k := fun k ↦ by
    rw [pressureSum_def, ← sGapLangFinset_def]
    have hconst : ∀ w ∈ sGapLangFinset {s₀} (k * L), Dynamics.wordProd c w ^ t = B ^ k := by
      intro w hw
      rw [wordProd_eq_of_mem_sGapLangFinset_singleton hw c, ← Real.rpow_natCast B k,
        ← Real.rpow_mul hbase_pos.le, ← Real.rpow_natCast _ k, ← Real.rpow_mul hbase_pos.le,
        mul_comm t (k : ℝ)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hupper : Tendsto (fun k : ℕ ↦ Real.log B / (L : ℝ) +
      Real.log (L : ℝ) / ((k : ℝ) * (L : ℝ))) atTop (𝓝 (Real.log B / (L : ℝ))) := by
    simpa using tendsto_const_nhds.add <| (tendsto_const_nhds (x := Real.log (L : ℝ))).div_atTop
      (Tendsto.atTop_mul_const hL_pos tendsto_natCast_atTop_atTop)
  have htend_rhs : Tendsto (fun k : ℕ ↦
      Real.log (pressureSum (sGapSubshift {s₀}) c (k * L) t) / ((k * L : ℕ) : ℝ))
      atTop (𝓝 (Real.log B / (L : ℝ))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hcard : (1 : ℝ) ≤ (sGapLangFinset {s₀} (k * L)).card := by
          exact_mod_cast (sGapLangFinset_nonempty hS (k * L)).card_pos
        have hlo : B ^ k ≤ pressureSum (sGapSubshift {s₀}) c (k * L) t := by
          rw [heq_card k]; exact le_mul_of_one_le_left (pow_pos hB_pos k).le hcard
        have hlog := Real.log_le_log (pow_pos hB_pos k) hlo; rw [Real.log_pow] at hlog
        calc
          Real.log B / (L : ℝ) = ((k : ℝ) * Real.log B) / ((k : ℝ) * (L : ℝ)) := by
            rw [mul_div_mul_left _ _ hk_pos.ne']
          _ ≤ Real.log (pressureSum (sGapSubshift {s₀}) c (k * L) t) / ((k * L : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; exact div_le_div_of_nonneg_right hlog (by positivity))
      (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hcard_pos : (0 : ℝ) < (sGapLangFinset {s₀} (k * L)).card := by
          exact_mod_cast (sGapLangFinset_nonempty hS (k * L)).card_pos
        have hcard_le : ((sGapLangFinset {s₀} (k * L)).card : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast card_sGapLangFinset_singleton_le s₀ (k * L)
        have hup : pressureSum (sGapSubshift {s₀}) c (k * L) t ≤ (L : ℝ) * B ^ k := by
          rw [heq_card k]; exact mul_le_mul_of_nonneg_right hcard_le (pow_pos hB_pos k).le
        have hpos_sum : 0 < pressureSum (sGapSubshift {s₀}) c (k * L) t := by
          rw [heq_card k]; exact mul_pos hcard_pos (pow_pos hB_pos k)
        have hlog := (Real.log_le_log hpos_sum hup).trans_eq
          ((Real.log_mul hL_pos.ne' (pow_pos hB_pos k).ne').trans (by rw [Real.log_pow]))
        rw [Nat.cast_mul]
        calc
          Real.log (pressureSum (sGapSubshift {s₀}) c (k * L) t) / ((k : ℝ) * (L : ℝ))
              ≤ (Real.log (L : ℝ) + (k : ℝ) * Real.log B) / ((k : ℝ) * (L : ℝ)) :=
            div_le_div_of_nonneg_right hlog (by positivity)
          _ = Real.log B / (L : ℝ) + Real.log (L : ℝ) / ((k : ℝ) * (L : ℝ)) := by
            rw [add_div, add_comm, mul_div_mul_left _ _ hk_pos.ne'])
  have heq := tendsto_nhds_unique hsub_tend htend_rhs
  rwa [Real.log_rpow hbase_pos] at heq

/-- For a singleton gap set $S = \{s_0\}$ and contraction weights `0 < c i < 1`, the unique
pressure zero equals `0`. -/
@[simp] theorem sGapPressureZero_singleton (s₀ : ℕ) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    sGapPressureZero {s₀} c = 0 := by
  symm; rw [sGapPressureZero_def, eq_pressureZero_iff
    (sGapSubshift_nonempty (singleton_nonempty s₀)) hc₀ hc₁, ← sGapPressure_def,
    sGapPressure_singleton s₀ hc₀ 0]; simp

/-- **Positivity of `sGapPressureZero` iff `S` is nontrivial**: for a nonempty gap set `S` and
contraction weights `0 < c i < 1`, `0 < sGapPressureZero S c ↔ S.Nontrivial`. -/
theorem sGapPressureZero_pos_iff_nontrivial {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    0 < sGapPressureZero S c ↔ S.Nontrivial := by
  refine ⟨fun hpos ↦ ?_, fun hnt ↦ ?_⟩
  · by_contra hnot; rcases hS with ⟨s₀, hs₀⟩
    have hsing : S = {s₀} := Subset.antisymm
      (fun s hs ↦ mem_singleton_iff.mpr ((not_nontrivial_iff.mp hnot) hs hs₀))
      (singleton_subset_iff.mpr hs₀)
    subst hsing; rw [sGapPressureZero_singleton s₀ hc₀ hc₁] at hpos; exact lt_irrefl 0 hpos
  · obtain ⟨L, hL1, hcard2⟩ := two_le_card_sGapCoreFinset_of_nontrivial hnt
    have htend := (tendsto_log_pressureSum_div (sGapSubshift_nonempty hS) hc₀ 0).comp
      (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hL1) tendsto_id)
    have hbound : Real.log 2 / (L : ℝ) ≤ subshiftPressure (sGapSubshift S) c 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      let emb : (Fin k → {w : List Bool // w ∈ sGapCoreFinset S L}) → List Bool :=
        fun ws ↦ (List.ofFn fun i ↦ (ws i).1).flatten
      have hinj : Injective emb := fun f₁ f₂ heq ↦ funext fun i ↦ Subtype.ext <| congrFun
        (eq_of_flatten_ofFn_eq (fun j ↦ (mem_sGapCoreFinset_iff.mp (f₁ j).2).1)
          (fun j ↦ (mem_sGapCoreFinset_iff.mp (f₂ j).2).1) heq) i
      have hcard_pow : 2 ^ k ≤ (sGapLangFinset S (k * L)).card := by
        calc
          2 ^ k ≤ (sGapCoreFinset S L).card ^ k := Nat.pow_le_pow_left hcard2 k
          _ = (Finset.univ : Finset (Fin k → {w // w ∈ sGapCoreFinset S L})).card := by simp
          _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (sGapLangFinset S (k * L)).card := Finset.card_le_card fun w hw ↦ by
              rcases Finset.mem_image.mp hw with ⟨ws, _, rfl⟩
              exact flatten_ofFn_mem_sGapLangFinset hS fun i ↦ (ws i).2
      have hlog := Real.log_le_log (by positivity)
        (by rw [pressureSum_apply_zero, ← sGapLangFinset_def]; exact_mod_cast hcard_pow :
          (2 : ℝ) ^ k ≤ pressureSum (sGapSubshift S) c (k * L) 0)
      rw [Real.log_pow] at hlog
      calc
        Real.log 2 / (L : ℝ) = ((k : ℝ) * Real.log 2) / ((k : ℝ) * (L : ℝ)) := by
          rw [mul_div_mul_left _ _ hk_pos.ne']
        _ ≤ ((fun n ↦ Real.log (pressureSum (sGapSubshift S) c n 0) / (n : ℝ)) ∘
              fun k ↦ k * L) k := by
          dsimp only [Function.comp_apply]; rw [Nat.cast_mul]
          exact div_le_div_of_nonneg_right hlog (by positivity)
    rw [sGapPressureZero_def, ← subshiftPressure_pos_iff (sGapSubshift_nonempty hS) hc₀ hc₁]
    exact lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) (by exact_mod_cast hL1)) hbound
end SGapPressure

/-! ### 4. Guarded core pressure $Q(t)$ and upper core bound -/

section CorePressure
/-- The level-`n` core pressure sum $\sum_{\omega \in \mathcal{G}_n(S)} c_\omega^t$ over the
Climenhaga--Thompson core set `sGapCoreFinset S n`. -/
def coreSum (S : Set ℕ) (c : Bool → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ ω ∈ sGapCoreFinset S n, Dynamics.wordProd c ω ^ t
/-- Definitional expansion of `coreSum`. -/
theorem coreSum_def (S : Set ℕ) (c : Bool → ℝ) (n : ℕ) (t : ℝ) :
    coreSum S c n t = ∑ ω ∈ sGapCoreFinset S n, Dynamics.wordProd c ω ^ t := rfl
/-- At length `0`, `coreSum S c 0 t` equals `1`. -/
@[simp] theorem coreSum_zero (S : Set ℕ) (c : Bool → ℝ) (t : ℝ) : coreSum S c 0 t = 1 := by
  rw [coreSum_def, sGapCoreFinset_zero, Finset.sum_singleton, Dynamics.wordProd_nil, Real.one_rpow]
/-- Nonnegativity of `coreSum` for nonnegative letter weights. -/
theorem coreSum_nonneg (S : Set ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) (t : ℝ) :
    0 ≤ coreSum S c n t :=
  Finset.sum_nonneg fun ω _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg hc ω) t
/-- When `S` is nonempty and `0 ≤ c i`, `coreSum S c n t ≤ pressureSum (sGapSubshift S) c n t`. -/
theorem coreSum_le_pressureSum {S : Set ℕ} (hS : S.Nonempty) {c : Bool → ℝ}
    (hc : ∀ i, 0 ≤ c i) (n : ℕ) (t : ℝ) :
    coreSum S c n t ≤ pressureSum (sGapSubshift S) c n t := by
  rw [coreSum_def, pressureSum_def, ← sGapLangFinset_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (sGapCoreFinset_subset_sGapLangFinset hS n)
    fun ω _ _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg hc ω) t

/-- Supermultiplicative power bound `coreSum S c n t ^ k ≤ coreSum S c (k * n) t` induced by
$(\mathcal{G}_n)^k \subseteq \mathcal{G}_{k n}$. -/
theorem coreSum_pow_le_mul (S : Set ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 ≤ c i) (n k : ℕ) (t : ℝ) :
    coreSum S c n t ^ k ≤ coreSum S c (k * n) t := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let cat : List Bool × List Bool → List Bool := fun p ↦ p.1 ++ p.2
    have hinj : Set.InjOn cat ↑(sGapCoreFinset S n ×ˢ sGapCoreFinset S (k * n)) := by
      rintro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨h₁, _⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h₂, _⟩
      obtain ⟨hl, hr⟩ := List.append_inj heq
        ((mem_sGapCoreFinset_iff.mp h₁).1.trans (mem_sGapCoreFinset_iff.mp h₂).1.symm)
      exact Prod.ext hl hr
    have hsub : (sGapCoreFinset S n ×ˢ sGapCoreFinset S (k * n)).image cat ⊆
        sGapCoreFinset S ((k + 1) * n) := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      refine mem_sGapCoreFinset_iff.mpr ⟨?_, append_mem_sGapCoreLang
        (mem_sGapCoreFinset_iff.mp hu).2 (mem_sGapCoreFinset_iff.mp hv).2⟩
      rw [List.length_append, (mem_sGapCoreFinset_iff.mp hu).1,
        (mem_sGapCoreFinset_iff.mp hv).1, Nat.succ_mul, Nat.add_comm]
    calc
      coreSum S c n t ^ (k + 1)
          = coreSum S c n t * coreSum S c n t ^ k := pow_succ' _ _
      _ ≤ coreSum S c n t * coreSum S c (k * n) t :=
          mul_le_mul_of_nonneg_left ih (coreSum_nonneg S hc n t)
      _ = ∑ p ∈ sGapCoreFinset S n ×ˢ sGapCoreFinset S (k * n),
            Dynamics.wordProd c (cat p) ^ t := by
          rw [coreSum_def, coreSum_def, Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Dynamics.wordProd_append,
            Real.mul_rpow (Dynamics.wordProd_nonneg hc _) (Dynamics.wordProd_nonneg hc _)]
      _ = ∑ w ∈ (sGapCoreFinset S n ×ˢ sGapCoreFinset S (k * n)).image cat,
            Dynamics.wordProd c w ^ t :=
          (Finset.sum_image (f := fun w : List Bool ↦ Dynamics.wordProd c w ^ t) hinj).symm
      _ ≤ coreSum S c ((k + 1) * n) t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦
            Real.rpow_nonneg (Dynamics.wordProd_nonneg hc w) t

/-- **Upper bound on level-$n$ core sums**: for any nonempty gap set `S`, positive weights `c`,
`n : ℕ`, and `t : ℝ`, `coreSum S c n t ≤ Real.exp (n * sGapPressure S c t)`. -/
theorem coreSum_le_exp_mul_sGapPressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (n : ℕ) (t : ℝ) :
    coreSum S c n t ≤ Real.exp ((n : ℝ) * sGapPressure S c t) := by
  cases n with
  | zero => simp
  | succ m =>
    rcases le_or_gt (coreSum S c (m + 1) t) 0 with hle | hpos
    · exact hle.trans (Real.exp_pos _).le
    · let n' : ℕ := m + 1
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by positivity
      have htend := (tendsto_log_pressureSum_div (sGapSubshift_nonempty hS) hc t).comp
        (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k (Nat.succ_pos m)) tendsto_id)
      have hdiv_le : Real.log (coreSum S c n' t) / (n' : ℝ) ≤ sGapPressure S c t := by
        refine ge_of_tendsto htend ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hlog := Real.log_le_log (pow_pos hpos k)
          ((coreSum_pow_le_mul S (fun i ↦ (hc i).le) n' k t).trans
            (coreSum_le_pressureSum hS (fun i ↦ (hc i).le) (k * n') t))
        rw [Real.log_pow] at hlog
        calc
          Real.log (coreSum S c n' t) / (n' : ℝ)
              = ((k : ℝ) * Real.log (coreSum S c n' t)) / ((k : ℝ) * (n' : ℝ)) := by
            rw [mul_div_mul_left _ _ hk_pos.ne']
          _ ≤ ((fun m ↦ Real.log (pressureSum (sGapSubshift S) c m t) / (m : ℝ)) ∘
                fun k ↦ k * n') k := by
            dsimp only [Function.comp_apply]; rw [Nat.cast_mul]
            exact div_le_div_of_nonneg_right hlog (by positivity)
      exact (Real.exp_log hpos).symm.trans_le
        (Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hn'_pos).mp hdiv_le]))

/-- Extended-real core pressure
$\limsup_{n \to \infty} \frac{1}{n} \log \sum_{\omega \in \mathcal{G}_n(S)} c_\omega^t$, guarding
nonpositive (empty) core levels `coreSum S c n t ≤ 0` by `⊥ : EReal`. -/
def corePressureEReal (S : Set ℕ) (c : Bool → ℝ) (t : ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦
    if coreSum S c n t ≤ 0 then (⊥ : EReal)
    else ((Real.log (coreSum S c n t) / (n : ℝ) : ℝ) : EReal)) Filter.atTop
/-- Definitional expansion of `corePressureEReal`. -/
theorem corePressureEReal_def (S : Set ℕ) (c : Bool → ℝ) (t : ℝ) :
    corePressureEReal S c t =
      Filter.limsup (fun n : ℕ ↦
        if coreSum S c n t ≤ 0 then (⊥ : EReal)
        else ((Real.log (coreSum S c n t) / (n : ℝ) : ℝ) : EReal)) Filter.atTop := rfl
/-- Real-valued **core pressure function** $Q(t)$, defined as `(corePressureEReal S c t).toReal`. -/
def corePressure (S : Set ℕ) (c : Bool → ℝ) (t : ℝ) : ℝ :=
  (corePressureEReal S c t).toReal
/-- Definitional expansion of `corePressure`. -/
theorem corePressure_def (S : Set ℕ) (c : Bool → ℝ) (t : ℝ) :
    corePressure S c t = (corePressureEReal S c t).toReal := rfl

/-- Membership of $k$-fold singleton core block word `sGapCoreWord (List.replicate k s₀)` in
`sGapCoreFinset S (k * (s₀ + 1))`. -/
theorem sGapCoreWord_replicate_mem_sGapCoreFinset {S : Set ℕ} {s₀ : ℕ} (hs₀ : s₀ ∈ S)
    (k : ℕ) :
    sGapCoreWord (List.replicate k s₀) ∈ sGapCoreFinset S (k * (s₀ + 1)) := by
  refine mem_sGapCoreFinset_iff.mpr ⟨?_, List.replicate k s₀, ?_, rfl⟩
  · rw [length_sGapCoreWord, List.map_replicate, List.sum_replicate, smul_eq_mul]
  · intro s hs; rw [List.eq_of_mem_replicate hs]; exact hs₀

/-- Product weight of a $k$-fold singleton core word `sGapCoreWord (List.replicate k s₀)`. -/
theorem wordProd_sGapCoreWord_replicate (c : Bool → ℝ) (s₀ k : ℕ) :
    Dynamics.wordProd c (sGapCoreWord (List.replicate k s₀)) = (c false ^ s₀ * c true) ^ k := by
  rw [wordProd_sGapCoreWord, List.map_replicate, List.prod_replicate]

private theorem corePressureEReal_ge_of_freq_replicate {S : Set ℕ} {s₀ : ℕ} (hs₀ : s₀ ∈ S)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    ((t * Real.log (c false ^ s₀ * c true) / ((s₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤
      corePressureEReal S c t := by
  let L : ℕ := s₀ + 1
  have hbase_pos : 0 < c false ^ s₀ * c true := mul_pos (pow_pos (hc false) s₀) (hc true)
  have hfreq : ∃ᶠ n : ℕ in atTop,
      ((t * Real.log (c false ^ s₀ * c true) / (L : ℝ) : ℝ) : EReal) ≤
        (if coreSum S c n t ≤ 0 then (⊥ : EReal)
          else ((Real.log (coreSum S c n t) / (n : ℝ) : ℝ) : EReal)) := by
    rw [frequently_atTop]; intro M; let k : ℕ := M + 1
    refine ⟨k * L, (Nat.le_succ M).trans (Nat.le_mul_of_pos_right k (Nat.succ_pos s₀)), ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hterm : ((c false ^ s₀ * c true) ^ t) ^ k ≤ coreSum S c (k * L) t := by
      have hw : ((c false ^ s₀ * c true) ^ t) ^ k =
          Dynamics.wordProd c (sGapCoreWord (List.replicate k s₀)) ^ t := by
        rw [wordProd_sGapCoreWord_replicate, ← Real.rpow_natCast ((c false ^ s₀ * c true) ^ t) k,
          ← Real.rpow_mul hbase_pos.le, ← Real.rpow_natCast _ k,
          ← Real.rpow_mul hbase_pos.le, mul_comm t (k : ℝ)]
      rw [hw, coreSum_def]
      exact Finset.single_le_sum
        (fun ω _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hc i).le) ω) t)
        (sGapCoreWord_replicate_mem_sGapCoreFinset hs₀ k)
    have hcs_pos : 0 < coreSum S c (k * L) t :=
      (pow_pos (Real.rpow_pos_of_pos hbase_pos t) k).trans_le hterm
    rw [ite_eq_right (not_le_of_gt hcs_pos)]; refine EReal.coe_le_coe_iff.mpr ?_
    have hlog := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hbase_pos t) k) hterm
    rw [Real.log_pow, Real.log_rpow hbase_pos] at hlog
    calc
      t * Real.log (c false ^ s₀ * c true) / (L : ℝ)
          = ((k : ℝ) * (t * Real.log (c false ^ s₀ * c true))) / ((k : ℝ) * (L : ℝ)) := by
        rw [mul_div_mul_left _ _ hk_pos.ne']
      _ ≤ Real.log (coreSum S c (k * L) t) / ((k * L : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact div_le_div_of_nonneg_right hlog (by positivity)
  rw [corePressureEReal_def]
  refine le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
  obtain ⟨n, hn₁, hn₂⟩ := (hfreq.and_eventually hb).exists; exact hn₁.trans hn₂

/-- For a nonempty gap set `S` and positive weights `c`, `corePressureEReal S c t ≠ ⊥`. -/
theorem corePressureEReal_ne_bot {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    corePressureEReal S c t ≠ ⊥ := by
  rcases hS with ⟨s₀, hs₀⟩
  exact fun hbot ↦ EReal.coe_ne_bot _
    (le_bot_iff.mp (hbot ▸ corePressureEReal_ge_of_freq_replicate hs₀ hc t))

/-- Upper bound `corePressureEReal S c t ≤ sGapPressure S c t` in `EReal`. -/
theorem corePressureEReal_le_sGapPressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    corePressureEReal S c t ≤ ((sGapPressure S c t : ℝ) : EReal) := by
  rw [corePressureEReal_def]; refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  split_ifs with hcs
  · exact bot_le
  · push Not at hcs; refine EReal.coe_le_coe_iff.mpr ?_
    have hlog := Real.log_le_log hcs (coreSum_le_exp_mul_sGapPressure hS hc n t)
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))).mpr (by linarith)

/-- For a nonempty gap set `S` and positive weights `c`, `corePressureEReal S c t ≠ ⊤`. -/
theorem corePressureEReal_ne_top {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    corePressureEReal S c t ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (corePressureEReal_le_sGapPressure hS hc t)

/-- Coercion of `corePressure S c t` back into `EReal` recovers `corePressureEReal S c t`. -/
@[simp] theorem coe_corePressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    ((corePressure S c t : ℝ) : EReal) = corePressureEReal S c t :=
  EReal.coe_toReal (corePressureEReal_ne_top hS hc t) (corePressureEReal_ne_bot hS hc t)

/-- Pointwise inequality `corePressure S c t ≤ sGapPressure S c t` for all `t : ℝ`. -/
theorem corePressure_le_sGapPressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    corePressure S c t ≤ sGapPressure S c t := by
  rw [← EReal.coe_le_coe_iff, coe_corePressure hS hc t]
  exact corePressureEReal_le_sGapPressure hS hc t

/-- Upper boundedness of `n ↦ coreSum S c n t ^ (1 / n)` for `limsup` root-test arguments. -/
theorem coreSum_rpow_isBoundedUnder {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ coreSum S c n t ^ (1 / (n : ℝ))) := by
  refine ⟨Real.exp (sGapPressure S c t), eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    coreSum S c n t ^ (1 / (n : ℝ))
        ≤ (Real.exp ((n : ℝ) * sGapPressure S c t)) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (coreSum_nonneg S (fun i ↦ (hc i).le) n t)
        (coreSum_le_exp_mul_sGapPressure hS hc n t) (by positivity)
    _ = Real.exp (sGapPressure S c t) := by
      rw [← Real.exp_mul, show (n : ℝ) * sGapPressure S c t * (1 / (n : ℝ)) =
        sGapPressure S c t by field_simp]

/-- **Root-test representation of core pressure**: for a nonempty gap set `S` and positive weights
`c`, `Real.exp (corePressure S c t) = Filter.limsup (fun n : ℕ ↦ coreSum S c n t ^ (1 / n)) atTop`.
-/
theorem exp_corePressure_eq_limsup_rpow {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    Real.exp (corePressure S c t) =
      Filter.limsup (fun n : ℕ ↦ coreSum S c n t ^ (1 / (n : ℝ))) atTop := by
  let v : ℕ → ℝ := fun n ↦ coreSum S c n t ^ (1 / (n : ℝ))
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ Real.rpow_nonneg (coreSum_nonneg S (fun i ↦ (hc i).le) n t) _
  have hv_bdd := coreSum_rpow_isBoundedUnder hS hc t
  have hv_cobdd : IsCoboundedUnder (· ≤ ·) atTop v :=
    ⟨0, fun _ ha ↦ by obtain ⟨n, hn⟩ := (eventually_map.mp ha).exists; exact (hv_nn n).trans hn⟩
  apply le_antisymm
  · by_contra! hlt; obtain ⟨y, hly, hyexp⟩ := exists_between hlt
    have hy_pos : 0 < y := (le_limsup_of_le hv_bdd fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists; exact (hv_nn n).trans hn).trans_lt hly
    have hle_er : corePressureEReal S c t ≤ ((Real.log y : ℝ) : EReal) := by
      rw [corePressureEReal_def]; refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_limsup_lt hly hv_bdd, eventually_ge_atTop (1 : ℕ)]
        with n hvn hn1
      split_ifs with hcs
      · exact bot_le
      · push Not at hcs; refine EReal.coe_le_coe_iff.mpr ?_
        have hvn' : Real.exp (Real.log (coreSum S c n t) / (n : ℝ)) < y := by
          have hveq : Real.exp (Real.log (coreSum S c n t) / (n : ℝ)) = v n := by
            dsimp [v]; rw [Real.rpow_def_of_pos hcs, div_eq_mul_one_div]
          exact hveq ▸ hvn
        have := Real.log_lt_log (Real.exp_pos _) hvn'; rw [Real.log_exp] at this; exact this.le
    rw [← coe_corePressure hS hc t, EReal.coe_le_coe_iff] at hle_er
    linarith [(Real.exp_le_exp.mpr hle_er).trans_eq (Real.exp_log hy_pos)]
  · refine (limsup_le_iff hv_cobdd hv_bdd).mpr fun y hy ↦ ?_
    have hy_pos : 0 < y := (Real.exp_pos _).trans hy
    have hlt_er : corePressureEReal S c t < ((Real.log y : ℝ) : EReal) := by
      rw [← coe_corePressure hS hc t, EReal.coe_lt_coe_iff]
      have := Real.log_lt_log (Real.exp_pos _) hy; rwa [Real.log_exp] at this
    filter_upwards [eventually_lt_of_limsup_lt hlt_er (by isBoundedDefault),
      eventually_ge_atTop (1 : ℕ)] with n hun hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    by_cases hcs : coreSum S c n t ≤ 0
    · dsimp [v]; rw [le_antisymm hcs (coreSum_nonneg S (fun i ↦ (hc i).le) n t),
        Real.zero_rpow (one_div_ne_zero hn_pos.ne')]; exact hy_pos
    · rw [ite_eq_right hcs] at hun; push Not at hcs
      dsimp [v]; rw [Real.rpow_def_of_pos hcs, ← div_eq_mul_one_div]
      exact (Real.exp_lt_exp.mpr (EReal.coe_lt_coe_iff.mp hun)).trans_eq (Real.exp_log hy_pos)

private theorem corePressure_le_add_of_mul_pow {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t₁ t₂ κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ n : ℕ, coreSum S c n t₂ ≤ κ ^ n * coreSum S c n t₁) :
    corePressure S c t₂ ≤ corePressure S c t₁ + Real.log κ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := corePressure S c t₁ + ε / 2
  have hlt_r : corePressureEReal S c t₁ < ((r : ℝ) : EReal) := by
    rw [← coe_corePressure hS hc t₁, EReal.coe_lt_coe_iff]; dsimp [r]; linarith
  have hle_er : corePressureEReal S c t₂ ≤ (((r + Real.log κ : ℝ)) : EReal) := by
    rw [corePressureEReal_def]; refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_lt_of_limsup_lt hlt_r (by isBoundedDefault),
      eventually_ge_atTop (1 : ℕ)] with n hun hn1
    split_ifs with hcs₂
    · exact bot_le
    · push Not at hcs₂
      have hcs₁ : 0 < coreSum S c n t₁ := by
        by_contra hle₁; push Not at hle₁
        linarith [mul_nonpos_of_nonneg_of_nonpos (pow_pos hκ n).le hle₁, hbound n]
      rw [ite_eq_right (not_le_of_gt hcs₁)] at hun
      refine EReal.coe_le_coe_iff.mpr ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlog := (Real.log_le_log hcs₂ (hbound n)).trans_eq <|
        (Real.log_mul (pow_pos hκ n).ne' hcs₁.ne').trans (by rw [Real.log_pow])
      calc
        Real.log (coreSum S c n t₂) / (n : ℝ)
            ≤ ((n : ℝ) * Real.log κ + Real.log (coreSum S c n t₁)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
        _ = Real.log (coreSum S c n t₁) / (n : ℝ) + Real.log κ := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne', add_comm]
        _ ≤ r + Real.log κ := by linarith [EReal.coe_lt_coe_iff.mp hun]
  rw [← coe_corePressure hS hc t₂, EReal.coe_le_coe_iff] at hle_er
  dsimp [r] at hle_er; linarith

/-- Upper increment bound on `corePressure` for `t₁ ≤ t₂`. -/
theorem corePressure_le_add_mul_log_max {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    corePressure S c t₂ ≤
      corePressure S c t₁ + (t₂ - t₁) * Real.log (max (c false) (c true)) := by
  have hcmax : 0 < max (c false) (c true) := lt_max_of_lt_left (hc false)
  let κ : ℝ := max (c false) (c true) ^ (t₂ - t₁)
  have hle := corePressure_le_add_of_mul_pow hS hc (Real.rpow_pos_of_pos hcmax (t₂ - t₁))
    fun n ↦ by
      have hup := (finsetSum_wordProd_increment_bounds (sGapCoreFinset S n) n
        (fun ω hω ↦ (mem_sGapCoreFinset_iff.mp hω).1) hc ht).2
      rwa [← Real.rpow_natCast κ n, ← Real.rpow_mul hcmax.le, mul_comm (t₂ - t₁) (n : ℝ)]
  rwa [Real.log_rpow hcmax] at hle

/-- Lower increment bound on `corePressure` for `t₁ ≤ t₂`. -/
theorem mul_log_min_le_corePressure_sub {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (t₂ - t₁) * Real.log (min (c false) (c true)) ≤
      corePressure S c t₂ - corePressure S c t₁ := by
  have hcmin : 0 < min (c false) (c true) := lt_min (hc false) (hc true)
  let κ : ℝ := min (c false) (c true) ^ (-(t₂ - t₁))
  have hκ : 0 < κ := Real.rpow_pos_of_pos hcmin _
  have hle := corePressure_le_add_of_mul_pow hS hc hκ (t₁ := t₂) (t₂ := t₁) fun n ↦ by
    have hlo := (finsetSum_wordProd_increment_bounds (sGapCoreFinset S n) n
      (fun ω hω ↦ (mem_sGapCoreFinset_iff.mp hω).1) hc ht).1
    have hpow : κ ^ n * min (c false) (c true) ^ ((n : ℝ) * (t₂ - t₁)) = 1 := by
      rw [← Real.rpow_natCast κ n, ← Real.rpow_mul hcmin.le, ← Real.rpow_add hcmin]
      have : -(t₂ - t₁) * (n : ℝ) + (n : ℝ) * (t₂ - t₁) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hlo (pow_pos hκ n).le
    rw [← mul_assoc, hpow, one_mul] at hmul; exact hmul
  rw [Real.log_rpow hcmin, neg_mul] at hle; linarith

/-- **Strict antitonicity of `corePressure`** under contraction weights `0 < c i < 1`. -/
theorem strictAnti_corePressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    StrictAnti (corePressure S c) := fun t₁ t₂ hlt ↦ by
  have hlog := Real.log_neg (lt_max_of_lt_left (hc₀ false)) (max_lt (hc₁ false) (hc₁ true))
  linarith [corePressure_le_add_mul_log_max hS hc₀ hlt.le,
    mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hlog]

/-- **Lipschitz continuity of `corePressure`** under contraction weights `0 < c i < 1`. -/
theorem lipschitzWith_corePressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    LipschitzWith (Real.toNNReal (-Real.log (min (c false) (c true)))) (corePressure S c) :=
  lipschitzWith_of_increment_bounds hc₀ hc₁
    (fun _ _ ht ↦ corePressure_le_add_mul_log_max hS hc₀ ht)
    (fun _ _ ht ↦ mul_log_min_le_corePressure_sub hS hc₀ ht)

/-- **Continuity of `corePressure`** under contraction weights `0 < c i < 1`. -/
theorem continuous_corePressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    Continuous (corePressure S c) :=
  (lipschitzWith_corePressure hS hc₀ hc₁).continuous

/-- For a singleton gap set $S = \{s_0\}$ and positive weights `c`, `corePressure {s₀} c t` equals
`sGapPressure {s₀} c t` for every `t : ℝ`. -/
theorem corePressure_singleton (s₀ : ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    corePressure {s₀} c t = sGapPressure {s₀} c t := by
  have hS : ({s₀} : Set ℕ).Nonempty := singleton_nonempty s₀
  apply le_antisymm (corePressure_le_sGapPressure hS hc t)
  rw [← EReal.coe_le_coe_iff, coe_corePressure hS hc t, sGapPressure_singleton s₀ hc t]
  exact corePressureEReal_ge_of_freq_replicate (mem_singleton s₀) hc t
end CorePressure

end Papers.arxiv_2403_15608
