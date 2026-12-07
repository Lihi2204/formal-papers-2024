module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.ConvexGluing

/-!
# Theorem 4.8 Algebraic Cross-Ratio System and Corollary 4.9 Rational Density

This module formalizes in Lean with standard axioms Theorem 4.8 (together with its equation
redundancy remark) and Corollary 4.9 (`6v_perm4.tex:857-915`) of Gorin–Kenyon (`arXiv:2408.14446`):

1. **Theorem 4.8 & Remark (`theorem_convex_solution`, `remark_poly_product_eq`,
   `6v_perm4.tex:857-897`)**: uniform marginal equations (`eq_vertical_integral`,
   `eq_horizontal_integral`), cell cross-ratio integral identity (`eq_x48`), algebraic cross-ratio
   equations (`eq_poly_1`, `eq_poly_2`, `eq_poly_3`), and product redundancy.
2. **Corollary 4.9 (`corollary_g_form`, `grationalform`, `6v_perm4.tex:900-910`)**:
   telescoping of `eq_poly_3` on convex arrays, showing `φ` and `ψ` are cell-wise Möbius transforms
   of `e^{r x}` and `e^{r y}` and deriving the closed-form rational exponential formula for `gCell`.

## Main declarations

* `Papers.arxiv_2408_14446.integral_ansatz_eq_log_projCrossRatio`: rectangle cross-ratio
  integral formula (`eq_x48`).
* `Papers.arxiv_2408_14446.IsCellContinuousDensity.strip_and_marginal_eq`: uniform strip-mass
  and marginal identities (`eq_vertical_integral`, `eq_horizontal_integral`).
* `Papers.arxiv_2408_14446.theorem_convex_solution`,
  `Papers.arxiv_2408_14446.remark_poly_product_eq`: Theorem 4.8 and abundance remark.
* `Papers.arxiv_2408_14446.corollary_g_form`: Corollary 4.9 (`grationalform`).

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `\label{eq_vertical_integral}`, `\label{eq_horizontal_integral}`:
  `IsCellContinuousDensity.strip_and_marginal_eq`.
* `\label{Theorem_convex_solution}`,
  `\label{eq_x48}`: `integral_ansatz_eq_log_projCrossRatio`, `theorem_convex_solution`,
  `remark_poly_product_eq`.
* `\label{Corollary_g_form}`, `\label{grationalform}`: `corollary_g_form`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

theorem exp_ne_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.exp x ≠ 1 :=
  fun h1 ↦ hx (Real.exp_injective (h1.trans Real.exp_zero.symm))

theorem continuousOn_finset_sum {ι : Type*} {X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {A : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hadd : ContinuousOn (fun x ↦ f a x + ∑ i ∈ s, f i x) A :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using hadd

theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_ii : ∀ (t : Finset ι), (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction with
    | empty => intro _; simp
    | insert k t hk iht =>
      intro ht_ii
      have h1 := ht_ii k (Finset.mem_insert_self k t)
      have h2 := iht fun i hi ↦ ht_ii i (Finset.mem_insert_of_mem hi)
      have hadd := h1.add h2
      simpa only [Finset.sum_insert hk] using hadd
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hcongr : (∫ x in a..b, ∑ i ∈ insert j s, f i x) =
        ∫ x in a..b, (f j x + ∑ i ∈ s, f i x) :=
      intervalIntegral.integral_congr fun x _ ↦ Finset.sum_insert hj
    rw [hcongr, intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s))
      (hsum_ii s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hj]

/-! ### 1. Theorem 4.8 & Remark: Algebraic Cross-Ratio Equations and Redundancy -/

/-- **Cross-ratio rectangle integral formula (`eq_x48`, `6v_perm4.tex:888`)**: for any `r ≠ 0`,
`C¹` functions `φ₀, ψ₀ : ℝ → ℝ` with `φ₀ s ≠ ψ₀ t` on `[a₀, a₁] × [b₀, b₁]` (`a₀ ≤ a₁`, `b₀ ≤ b₁`),
and any Möbius gauge `M : MoebiusCoeff` setting `φ = M.act ∘ φ₀` and `ψ = M.act ∘ ψ₀`,
`0 < projCrossRatio (φ a₀) (φ a₁) (ψ b₀) (ψ b₁)` and
`r * ∫_{b₀}^{b₁} ∫_{a₀}^{a₁} (-(1/r) φ₀'(s) ψ₀'(t) / (φ₀(s) - ψ₀(t))²) ds dt =`
`Real.log (projCrossRatio (φ a₀) (φ a₁) (ψ b₀) (ψ b₁))`. -/
theorem integral_ansatz_eq_log_projCrossRatio {a₀ a₁ b₀ b₁ r : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hr : r ≠ 0) {φ₀ ψ₀ : ℝ → ℝ}
    (hφ₀ : Differentiable ℝ φ₀) (hφ₀' : Continuous (deriv φ₀))
    (hψ₀ : Differentiable ℝ ψ₀) (hψ₀' : Continuous (deriv ψ₀))
    (hne : ∀ s ∈ Set.Icc a₀ a₁, ∀ t ∈ Set.Icc b₀ b₁, φ₀ s ≠ ψ₀ t)
    (M : MoebiusCoeff) :
    let g₀ : ℝ → ℝ → ℝ := fun s t ↦
      -(1 / r) * (deriv φ₀ s * deriv ψ₀ t) / (φ₀ s - ψ₀ t) ^ 2
    0 < projCrossRatio (M.act (φ₀ a₀)) (M.act (φ₀ a₁)) (M.act (ψ₀ b₀)) (M.act (ψ₀ b₁)) ∧
      r * (∫ t in b₀..b₁, ∫ s in a₀..a₁, g₀ s t) =
        Real.log (projCrossRatio (M.act (φ₀ a₀)) (M.act (φ₀ a₁))
          (M.act (ψ₀ b₀)) (M.act (ψ₀ b₁))) := by
  intro g₀
  rw [M.projCrossRatio_act]
  have hsame_sign : ∀ {s₁ s₂ t₁ t₂ : ℝ},
      s₁ ∈ Set.Icc a₀ a₁ → s₂ ∈ Set.Icc a₀ a₁ → t₁ ∈ Set.Icc b₀ b₁ → t₂ ∈ Set.Icc b₀ b₁ →
      0 < (φ₀ s₁ - ψ₀ t₁) * (φ₀ s₂ - ψ₀ t₂) := by
    intro s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂
    have hconn_rect : IsPreconnected (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) :=
      isPreconnected_Icc.prod isPreconnected_Icc
    have hcont_sub : ContinuousOn (fun p : ℝ × ℝ ↦ φ₀ p.1 - ψ₀ p.2)
        (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) :=
      (hφ₀.continuous.comp continuous_fst).continuousOn.sub
        (hψ₀.continuous.comp continuous_snd).continuousOn
    by_contra hle
    have hle' : (φ₀ s₁ - ψ₀ t₁) * (φ₀ s₂ - ψ₀ t₂) ≤ 0 := le_of_not_gt hle
    have hne1 : φ₀ s₁ - ψ₀ t₁ ≠ 0 := sub_ne_zero.mpr (hne s₁ hs₁ t₁ ht₁)
    have hne2 : φ₀ s₂ - ψ₀ t₂ ≠ 0 := sub_ne_zero.mpr (hne s₂ hs₂ t₂ ht₂)
    have hlt0 : (φ₀ s₁ - ψ₀ t₁) * (φ₀ s₂ - ψ₀ t₂) < 0 :=
      lt_of_le_of_ne hle' (mul_ne_zero hne1 hne2)
    let sub_fn : ℝ × ℝ → ℝ := fun p ↦ φ₀ p.1 - ψ₀ p.2
    have hmem0 :
        (0 : ℝ) ∈ sub_fn '' (Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁) := by
      rcases lt_or_gt_of_ne hne1 with h1_neg | h1_pos
      · have h2_pos : 0 < φ₀ s₂ - ψ₀ t₂ := by nlinarith
        exact hconn_rect.intermediate_value ⟨hs₁, ht₁⟩ ⟨hs₂, ht₂⟩ hcont_sub
          (show (0 : ℝ) ∈ Set.Icc (sub_fn (s₁, t₁)) (sub_fn (s₂, t₂)) from ⟨h1_neg.le, h2_pos.le⟩)
      · have h2_neg : φ₀ s₂ - ψ₀ t₂ < 0 := by nlinarith
        exact hconn_rect.intermediate_value ⟨hs₂, ht₂⟩ ⟨hs₁, ht₁⟩ hcont_sub
          (show (0 : ℝ) ∈ Set.Icc (sub_fn (s₂, t₂)) (sub_fn (s₁, t₁)) from ⟨h2_neg.le, h1_pos.le⟩)
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, h0⟩ := hmem0
    exact hne s hs t ht (sub_eq_zero.mp h0)
  have hcr_pos : 0 < projCrossRatio (φ₀ a₀) (φ₀ a₁) (ψ₀ b₀) (ψ₀ b₁) := by
    rw [projCrossRatio_coe]
    have hnum : (ψ₀ b₁ - φ₀ a₀) * (ψ₀ b₀ - φ₀ a₁) = (φ₀ a₀ - ψ₀ b₁) * (φ₀ a₁ - ψ₀ b₀) := by ring
    have hden : (ψ₀ b₀ - φ₀ a₀) * (ψ₀ b₁ - φ₀ a₁) = (φ₀ a₀ - ψ₀ b₀) * (φ₀ a₁ - ψ₀ b₁) := by ring
    rw [hnum, hden]
    exact div_pos (hsame_sign ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ⟨hb, le_rfl⟩ ⟨le_rfl, hb⟩)
      (hsame_sign ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩)
  refine ⟨hcr_pos, ?_⟩
  have hinner : ∀ t ∈ Set.Icc b₀ b₁,
      (∫ s in a₀..a₁, g₀ s t) =
        (1 / r) * (deriv ψ₀ t / (φ₀ a₁ - ψ₀ t) - deriv ψ₀ t / (φ₀ a₀ - ψ₀ t)) := by
    intro t ht
    let P_in : ℝ → ℝ := fun s ↦ (1 / r) * (deriv ψ₀ t / (φ₀ s - ψ₀ t))
    have hP_cont : ContinuousOn P_in (Set.Icc a₀ a₁) :=
      continuousOn_const.mul (continuousOn_const.div
        (hφ₀.continuous.continuousOn.sub continuousOn_const)
        fun s hs ↦ sub_ne_zero.mpr (hne s hs t ht))
    have hP_deriv : ∀ s ∈ Set.Ioo a₀ a₁, HasDerivAt P_in (g₀ s t) s := by
      intro s hs
      have hs_cc : s ∈ Set.Icc a₀ a₁ := ⟨hs.1.le, hs.2.le⟩
      have hsub_ne : φ₀ s - ψ₀ t ≠ 0 := sub_ne_zero.mpr (hne s hs_cc t ht)
      have hd1 := ((hasDerivAt_const s (deriv ψ₀ t)).div
        (hφ₀.differentiableAt.hasDerivAt.sub_const (ψ₀ t)) hsub_ne).const_mul (1 / r)
      convert hd1 using 1
      dsimp only [g₀]; ring
    have hg₀_ii : IntervalIntegrable (fun s ↦ g₀ s t) volume a₀ a₁ := by
      refine ContinuousOn.intervalIntegrable_of_Icc ha ?_
      exact (continuousOn_const.mul (hφ₀'.continuousOn.mul continuousOn_const)).div
        ((hφ₀.continuous.continuousOn.sub continuousOn_const).pow 2)
        fun s hs ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hne s hs t ht))
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha hP_cont
      (fun s hs ↦ (hP_deriv s hs).hasDerivWithinAt) hg₀_ii]
    dsimp only [P_in]; ring
  have hcongr : (∫ t in b₀..b₁, ∫ s in a₀..a₁, g₀ s t) =
      ∫ t in b₀..b₁, (1 / r) * (deriv ψ₀ t / (φ₀ a₁ - ψ₀ t) - deriv ψ₀ t / (φ₀ a₀ - ψ₀ t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hb] at ht; exact hinner t ht
  rw [hcongr]
  let Q_out : ℝ → ℝ := fun t ↦
    (1 / r) * (Real.log |φ₀ a₀ - ψ₀ t| - Real.log |φ₀ a₁ - ψ₀ t|)
  have hQ_cont : ContinuousOn Q_out (Set.Icc b₀ b₁) :=
    continuousOn_const.mul
      (((continuous_abs.comp (continuous_const.sub hψ₀.continuous)).continuousOn.log
        fun t ht ↦ abs_ne_zero.mpr (sub_ne_zero.mpr (hne a₀ ⟨le_rfl, ha⟩ t ht))).sub
      ((continuous_abs.comp (continuous_const.sub hψ₀.continuous)).continuousOn.log
        fun t ht ↦ abs_ne_zero.mpr (sub_ne_zero.mpr (hne a₁ ⟨ha, le_rfl⟩ t ht))))
  have hQ_deriv : ∀ t ∈ Set.Ioo b₀ b₁,
      HasDerivAt Q_out
        ((1 / r) * (deriv ψ₀ t / (φ₀ a₁ - ψ₀ t) - deriv ψ₀ t / (φ₀ a₀ - ψ₀ t))) t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc b₀ b₁ := ⟨ht.1.le, ht.2.le⟩
    have hd0 := (liouville_log_deriv_identity (hφ₀.differentiableAt.hasDerivAt (x := a₀))
      hψ₀.differentiableAt.hasDerivAt (hne a₀ ⟨le_rfl, ha⟩ t ht_cc)).1
    have hd1 := (liouville_log_deriv_identity (hφ₀.differentiableAt.hasDerivAt (x := a₁))
      hψ₀.differentiableAt.hasDerivAt (hne a₁ ⟨ha, le_rfl⟩ t ht_cc)).1
    convert (hd0.sub hd1).const_mul (1 / r) using 1
    ring
  have hout_ii : IntervalIntegrable
      (fun t ↦ (1 / r) * (deriv ψ₀ t / (φ₀ a₁ - ψ₀ t) - deriv ψ₀ t / (φ₀ a₀ - ψ₀ t)))
      volume b₀ b₁ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hb (continuousOn_const.mul ?_)
    exact (hψ₀'.continuousOn.div (continuousOn_const.sub hψ₀.continuous.continuousOn)
      fun t ht ↦ sub_ne_zero.mpr (hne a₁ ⟨ha, le_rfl⟩ t ht)).sub
      (hψ₀'.continuousOn.div (continuousOn_const.sub hψ₀.continuous.continuousOn)
        fun t ht ↦ sub_ne_zero.mpr (hne a₀ ⟨le_rfl, ha⟩ t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb hQ_cont
    (fun t ht ↦ (hQ_deriv t ht).hasDerivWithinAt) hout_ii]
  dsimp only [Q_out]
  have hn00 : |φ₀ a₀ - ψ₀ b₀| ≠ 0 := abs_ne_zero.mpr
    (sub_ne_zero.mpr (hne a₀ ⟨le_rfl, ha⟩ b₀ ⟨le_rfl, hb⟩))
  have hn01 : |φ₀ a₀ - ψ₀ b₁| ≠ 0 := abs_ne_zero.mpr
    (sub_ne_zero.mpr (hne a₀ ⟨le_rfl, ha⟩ b₁ ⟨hb, le_rfl⟩))
  have hn10 : |φ₀ a₁ - ψ₀ b₀| ≠ 0 := abs_ne_zero.mpr
    (sub_ne_zero.mpr (hne a₁ ⟨ha, le_rfl⟩ b₀ ⟨le_rfl, hb⟩))
  have hn11 : |φ₀ a₁ - ψ₀ b₁| ≠ 0 := abs_ne_zero.mpr
    (sub_ne_zero.mpr (hne a₁ ⟨ha, le_rfl⟩ b₁ ⟨hb, le_rfl⟩))
  have hcr_abs : projCrossRatio (φ₀ a₀) (φ₀ a₁) (ψ₀ b₀) (ψ₀ b₁) =
      (|φ₀ a₀ - ψ₀ b₁| * |φ₀ a₁ - ψ₀ b₀|) / (|φ₀ a₀ - ψ₀ b₀| * |φ₀ a₁ - ψ₀ b₁|) := by
    rw [← abs_of_pos hcr_pos, projCrossRatio_coe, abs_div, abs_mul, abs_mul,
      abs_sub_comm (ψ₀ b₁), abs_sub_comm (ψ₀ b₀), abs_sub_comm (ψ₀ b₀), abs_sub_comm (ψ₀ b₁)]
  rw [hcr_abs, Real.log_div (mul_ne_zero hn01 hn10) (mul_ne_zero hn00 hn11),
    Real.log_mul hn01 hn10, Real.log_mul hn00 hn11]
  field_simp [hr]; ring

/-- Helper splitting `∫_0^1 f` along any `UnitGrid l` into
`∑ v : Fin l, ∫_{y v.castSucc}^{y v.succ} f`. -/
private lemma integral_zero_one_eq_sum_unitGrid {l : ℕ} (y : UnitGrid l) {f : ℝ → ℝ}
    (hf : ∀ v : Fin l, IntervalIntegrable f volume (y v.castSucc) (y v.succ)) :
    (∫ t in (0 : ℝ)..1, f t) = ∑ v : Fin l, ∫ t in y v.castSucc..y v.succ, f t := by
  have hrec : ∀ (m : ℕ) (hm : m ≤ l),
      (∫ t in y 0..y ⟨m, Nat.lt_succ_of_le hm⟩, f t) =
        ∑ j : Fin m, ∫ t in y ⟨j.val, by omega⟩..y ⟨j.val + 1, by omega⟩, f t := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < l := hm
      let v_m : Fin l := ⟨m, hm_lt⟩
      have hi1 : IntervalIntegrable f volume (y 0) (y ⟨m, by omega⟩) := by
        clear ih
        induction m with
        | zero => exact IntervalIntegrable.refl
        | succ m' ihm =>
          exact (ihm (by omega) (by omega)).trans (hf ⟨m', by omega⟩)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 (hf v_m)
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega)]
      exact hadj.symm
  have h := hrec l le_rfl
  rw [y.apply_zero, show (⟨l, Nat.lt_succ_self l⟩ : Fin (l + 1)) = Fin.last l from rfl,
    y.apply_last] at h
  exact h

/-- **Strip mass and pointwise uniform-marginal identities (`eq_vertical_integral`,
`eq_horizontal_integral`, `6v_perm4.tex:858-864`)**: for any `IsCellContinuousDensity`, integrating
`gCell` across active cells in column `u` (resp. row `v`) gives `s - x u.castSucc` (resp.
`t - y v.castSucc`), and pointwise `1`. -/
theorem IsCellContinuousDensity.strip_and_marginal_eq {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {c C : ℝ} {h : HeightFun} {g : ℝ × ℝ → ℝ}
    {gCell : Fin k → Fin l → ℝ → ℝ → ℝ} (hg : IsCellContinuousDensity x y I c C h g gCell) :
    (∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) →
      (∑ v : Fin l, if I u v = true then
          ∫ t in y v.castSucc..y v.succ, ∫ a in x u.castSucc..s, gCell u v a t else 0) =
        s - x u.castSucc) ∧
    (∀ (v : Fin l) (t : ℝ), t ∈ Set.Icc (y v.castSucc) (y v.succ) →
      (∑ u : Fin k, if I u v = true then
          ∫ b in y v.castSucc..t, ∫ a in x u.castSucc..x u.succ, gCell u v a b else 0) =
        t - y v.castSucc) ∧
    (∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) →
      (∑ v : Fin l, if I u v = true then ∫ t in y v.castSucc..y v.succ, gCell u v s t else 0) =
        1) ∧
    (∀ (v : Fin l) (t : ℝ), t ∈ Set.Icc (y v.castSucc) (y v.succ) →
      (∑ u : Fin k, if I u v = true then ∫ s in x u.castSucc..x u.succ, gCell u v s t else 0) =
        1) := by
  have hparam_cont : ∀ {d₀ d₁ c₀ c₁ : ℝ} (hc01 : c₀ ≤ c₁) (H : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry H) (Set.Icc d₀ d₁ ×ˢ Set.Icc c₀ c₁) →
      ContinuousOn (fun p ↦ ∫ q in c₀..c₁, H p q) (Set.Icc d₀ d₁) := by
    intro d₀ d₁ c₀ c₁ hc01 H hH
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH
    rw [Metric.continuousOn_iff]
    intro p hp η hη
    by_cases hceq : c₀ = c₁
    · refine ⟨1, zero_lt_one, fun p' _ _ ↦ ?_⟩; simp [hceq, hη]
    · have hlen : 0 < |c₁ - c₀| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hceq))
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ_pos, hδ⟩ := huc (η / (2 * |c₁ - c₀|)) (div_pos hη (by positivity))
      refine ⟨δ, hδ_pos, fun p' hp' hpp' ↦ ?_⟩
      rw [Real.dist_eq]
      have hi1 : IntervalIntegrable (fun q ↦ H p' q) volume c₀ c₁ :=
        ContinuousOn.intervalIntegrable_of_Icc hc01
          (hH.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨hp', hq⟩)
      have hi2 : IntervalIntegrable (fun q ↦ H p q) volume c₀ c₁ :=
        ContinuousOn.intervalIntegrable_of_Icc hc01
          (hH.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨hp, hq⟩)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := c₁)
        (C := η / (2 * |c₁ - c₀|)) fun q hq ↦ by
          rw [Real.norm_eq_abs]
          rw [Set.uIoc_of_le hc01] at hq
          have hd := (hδ (p', q) ⟨hp', ⟨hq.1.le, hq.2⟩⟩ (p, q) ⟨hp, ⟨hq.1.le, hq.2⟩⟩
            (by simpa [Prod.dist_eq] using hpp')).le
          rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hd
      rw [Real.norm_eq_abs] at hn
      have hm : η / (2 * |c₁ - c₀|) * |c₁ - c₀| = η / 2 := by field_simp [hlen.ne']
      linarith
  have hstrip_col : ∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) →
      (∑ v : Fin l, if I u v = true then
          ∫ t in y v.castSucc..y v.succ, ∫ a in x u.castSucc..s, gCell u v a t else 0) =
        s - x u.castSucc := by
    intro u s hs
    have hx0 : 0 ≤ x u.castSucc := (x.mem_Icc_zero_one u.castSucc).1
    have hs1 : s ≤ 1 := hs.2.trans (x.mem_Icc_zero_one u.succ).2
    have hfst := h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_fst hx0 hs.1 hs1
    rw [hg.toMeasure_eq_withDensity, measureReal_def,
      withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
      ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
      ENNReal.toReal_ofReal
        (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hg.1 p),
      setIntegral_rect_indep hg.integrable hx0 hs.1 hs1 le_rfl zero_le_one le_rfl] at hfst
    have hv_ii : ∀ v : Fin l,
        IntervalIntegrable (fun t ↦ ∫ a in x u.castSucc..s, g (a, t)) volume
          (y v.castSucc) (y v.succ) := by
      intro v
      have hg_vol : IntegrableOn g (Set.Icc (x u.castSucc) s ×ˢ Set.Icc (y v.castSucc) (y v.succ))
          volume := by
        have hsub : Set.Icc (x u.castSucc) s ×ˢ Set.Icc (y v.castSucc) (y v.succ) ⊆
            Set.Icc 0 1 ×ˢ Set.Icc 0 1 :=
          Set.prod_mono (Set.Icc_subset_Icc hx0 hs1)
            (Set.Icc_subset_Icc (y.mem_Icc_zero_one v.castSucc).1
              (y.mem_Icc_zero_one v.succ).2)
        have hm : Permuton.indep.toMeasure = volume.restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
          rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict,
            Measure.volume_eq_prod]
        have hi := hg.integrable
        rw [hm] at hi
        exact hi.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_vol
      have hfub : IntegrableOn (fun y ↦ ∫ x in Set.Icc (x u.castSucc) s, g (x, y))
          (Set.Icc (y v.castSucc) (y v.succ)) volume := hg_vol.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (y.strictMono v.castSucc_lt_succ).le]
      refine hfub.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
      rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
    rw [integral_zero_one_eq_sum_unitGrid y hv_ii] at hfst
    rw [← hfst]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hg.integral_rect_eq_gCell u v le_rfl hs.1 hs.2 le_rfl
      (y.strictMono v.castSucc_lt_succ).le le_rfl]
    by_cases hIuv : I u v = true
    · simp [hIuv]
    · have hIf : I u v = false := Bool.eq_false_iff.mpr hIuv
      simp only [hIf, Bool.false_eq_true, ↓reduceIte]
      symm
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (y.strictMono v.castSucc_lt_succ).le] at ht
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun a ha ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hs.1] at ha
      exact hg.2.2.2.2.2.1 u v hIf (a, t) ⟨⟨ha.1, ha.2.trans hs.2⟩, ht⟩
  have hstrip_row : ∀ (v : Fin l) (t : ℝ), t ∈ Set.Icc (y v.castSucc) (y v.succ) →
      (∑ u : Fin k, if I u v = true then
          ∫ b in y v.castSucc..t, ∫ a in x u.castSucc..x u.succ, gCell u v a b else 0) =
        t - y v.castSucc := by
    intro v t ht
    have hy0 : 0 ≤ y v.castSucc := (y.mem_Icc_zero_one v.castSucc).1
    have ht1 : t ≤ 1 := ht.2.trans (y.mem_Icc_zero_one v.succ).2
    have hsnd := h.toPermuton.isPermuton.measureReal_Icc_prod_Icc_snd hy0 ht.1 ht1
    rw [hg.toMeasure_eq_withDensity, measureReal_def,
      withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
      ← ofReal_integral_eq_lintegral_ofReal hg.integrable.integrableOn (ae_of_all _ hg.1),
      ENNReal.toReal_ofReal
        (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hg.1 p),
      setIntegral_rect_indep hg.integrable le_rfl zero_le_one le_rfl hy0 ht.1 ht1] at hsnd
    have hae_int : ∀ᵐ b ∂(volume.restrict (Set.Icc (y v.castSucc) t)),
        Integrable (fun a ↦ g (a, b)) (volume.restrict (Set.Icc 0 1)) := by
      have hg_vol : IntegrableOn g (Set.Icc 0 1 ×ˢ Set.Icc (y v.castSucc) t) volume := by
        have hsub : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (y v.castSucc) t ⊆
            Set.Icc 0 1 ×ˢ Set.Icc 0 1 :=
          Set.prod_mono Set.Subset.rfl (Set.Icc_subset_Icc hy0 ht1)
        have hm : Permuton.indep.toMeasure = volume.restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
          rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict,
            Measure.volume_eq_prod]
        have hi := hg.integrable; rw [hm] at hi
        exact hi.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_vol
      exact ((integrable_prod_iff' hg_vol.aestronglyMeasurable).mp hg_vol).1
    rw [ae_restrict_iff' measurableSet_Icc] at hae_int
    have hcongr_b : (∫ b in y v.castSucc..t, ∫ a in (0 : ℝ)..1, g (a, b)) =
        ∫ b in y v.castSucc..t, ∑ u : Fin k, ∫ a in x u.castSucc..x u.succ, g (a, b) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hae_int] with b hb_imp hb_mem
      have hb_int := hb_imp ⟨hb_mem.1.le, hb_mem.2⟩
      refine integral_zero_one_eq_sum_unitGrid x fun u ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (x.strictMono u.castSucc_lt_succ).le]
      exact hb_int.mono_measure (Measure.restrict_mono
        (Set.Icc_subset_Icc (x.mem_Icc_zero_one u.castSucc).1 (x.mem_Icc_zero_one u.succ).2)
        le_rfl)
    have hu_ii : ∀ u : Fin k,
        IntervalIntegrable (fun b ↦ ∫ a in x u.castSucc..x u.succ, g (a, b)) volume
          (y v.castSucc) t := by
      intro u
      have hg_vol : IntegrableOn g (Set.Icc (x u.castSucc) (x u.succ) ×ˢ Set.Icc (y v.castSucc) t)
          volume := by
        have hsub : Set.Icc (x u.castSucc) (x u.succ) ×ˢ Set.Icc (y v.castSucc) t ⊆
            Set.Icc 0 1 ×ˢ Set.Icc 0 1 :=
          Set.prod_mono (Set.Icc_subset_Icc (x.mem_Icc_zero_one _).1 (x.mem_Icc_zero_one _).2)
            (Set.Icc_subset_Icc hy0 ht1)
        have hm : Permuton.indep.toMeasure = volume.restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
          rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict,
            Measure.volume_eq_prod]
        have hi := hg.integrable; rw [hm] at hi
        exact hi.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_vol
      have hfub : IntegrableOn (fun b ↦ ∫ a in Set.Icc (x u.castSucc) (x u.succ), g (a, b))
          (Set.Icc (y v.castSucc) t) volume := hg_vol.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      refine hfub.congr_fun (fun b _ ↦ ?_) measurableSet_Icc
      rw [intervalIntegral.integral_of_le (x.strictMono u.castSucc_lt_succ).le,
        ← integral_Icc_eq_integral_Ioc]
    rw [hcongr_b, intervalIntegral_finset_sum _ fun u _ ↦ hu_ii u] at hsnd
    rw [← hsnd]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hg.integral_rect_eq_gCell u v le_rfl (x.strictMono u.castSucc_lt_succ).le le_rfl
      le_rfl ht.1 ht.2]
    by_cases hIuv : I u v = true
    · simp [hIuv]
    · have hIf : I u v = false := Bool.eq_false_iff.mpr hIuv
      simp only [hIf, Bool.false_eq_true, ↓reduceIte]
      symm
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun b hb_m ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le ht.1] at hb_m
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun a ha_m ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (x.strictMono u.castSucc_lt_succ).le] at ha_m
      exact hg.2.2.2.2.2.1 u v hIf (a, b) ⟨ha_m, ⟨hb_m.1, hb_m.2.trans ht.2⟩⟩
  refine ⟨hstrip_col, hstrip_row, fun u s hs ↦ ?_, fun v t ht ↦ ?_⟩
  · let m_col : ℝ → ℝ := fun s' ↦
      ∑ v : Fin l, if I u v = true then ∫ t in y v.castSucc..y v.succ, gCell u v s' t else 0
    have hm_cont : ContinuousOn m_col (Set.Icc (x u.castSucc) (x u.succ)) := by
      refine continuousOn_finset_sum _ fun v _ ↦ ?_
      split_ifs
      · exact hparam_cont (y.strictMono v.castSucc_lt_succ).le (gCell u v) (hg.2.2.2.1 u v)
      · exact continuousOn_const
    have hint_eq : ∀ s' ∈ Set.Icc (x u.castSucc) (x u.succ),
        (∫ a in x u.castSucc..s', m_col a) = s' - x u.castSucc := by
      intro s' hs'
      dsimp only [m_col]
      rw [intervalIntegral_finset_sum _ fun v _ ↦ by
        split_ifs
        · exact ContinuousOn.intervalIntegrable_of_Icc hs'.1
            ((hparam_cont (y.strictMono v.castSucc_lt_succ).le (gCell u v) (hg.2.2.2.1 u v)).mono
              (Set.Icc_subset_Icc le_rfl hs'.2))
        · exact intervalIntegrable_const]
      rw [← hstrip_col u s' hs']
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hIuv
      · have hc_sub : ContinuousOn (Function.uncurry (gCell u v))
            (Set.Icc (x u.castSucc) s' ×ˢ Set.Icc (y v.castSucc) (y v.succ)) :=
          (hg.2.2.2.1 u v).mono (Set.prod_mono (Set.Icc_subset_Icc le_rfl hs'.2) Set.Subset.rfl)
        have hvol_int : IntegrableOn (Function.uncurry (gCell u v))
            (Set.Icc (x u.castSucc) s' ×ˢ Set.Icc (y v.castSucc) (y v.succ))
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact hc_sub.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        rw [IntegrableOn, ← Measure.prod_restrict] at hvol_int
        have hswap := integral_prod_symm _ hvol_int
        have hlhs : (∫ a in x u.castSucc..s', ∫ t in y v.castSucc..y v.succ, gCell u v a t) =
            ∫ a in Set.Icc (x u.castSucc) s',
              ∫ t in Set.Icc (y v.castSucc) (y v.succ), gCell u v a t := by
          rw [intervalIntegral.integral_of_le hs'.1, ← integral_Icc_eq_integral_Ioc]
          refine setIntegral_congr_fun measurableSet_Icc fun a _ ↦ ?_
          rw [intervalIntegral.integral_of_le (y.strictMono v.castSucc_lt_succ).le,
            ← integral_Icc_eq_integral_Ioc]
        have hrhs : (∫ t in y v.castSucc..y v.succ, ∫ a in x u.castSucc..s', gCell u v a t) =
            ∫ t in Set.Icc (y v.castSucc) (y v.succ),
              ∫ a in Set.Icc (x u.castSucc) s', gCell u v a t := by
          rw [intervalIntegral.integral_of_le (y.strictMono v.castSucc_lt_succ).le,
            ← integral_Icc_eq_integral_Ioc]
          refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          rw [intervalIntegral.integral_of_le hs'.1, ← integral_Icc_eq_integral_Ioc]
        rw [hlhs, hrhs]
        exact (integral_prod _ hvol_int).symm.trans (integral_prod_symm _ hvol_int)
      · simp
    let clamp_u : ℝ → ℝ := fun z ↦ max (x u.castSucc) (min (x u.succ) z)
    have hcu_mem : ∀ z, clamp_u z ∈ Set.Icc (x u.castSucc) (x u.succ) := fun z ↦
      ⟨le_max_left _ _, max_le (x.strictMono u.castSucc_lt_succ).le (min_le_left _ _)⟩
    have hcu_id : ∀ {z}, z ∈ Set.Icc (x u.castSucc) (x u.succ) → clamp_u z = z := fun hz ↦
      (max_eq_right (le_min (x.strictMono u.castSucc_lt_succ).le hz.1)).trans (min_eq_right hz.2)
    let m_ext : ℝ → ℝ := fun z ↦ m_col (clamp_u z)
    have hm_ext_c : Continuous m_ext :=
      hm_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcu_mem
    have hd_ext : HasDerivWithinAt (fun s' ↦ ∫ a in x u.castSucc..s', m_ext a) (m_ext s)
        (Set.Icc (x u.castSucc) (x u.succ)) s :=
      (intervalIntegral.integral_hasDerivAt_right (hm_ext_c.intervalIntegrable _ _)
        (hm_ext_c.stronglyMeasurableAtFilter volume (𝓝 s)) hm_ext_c.continuousAt).hasDerivWithinAt
    have hint_ext : ∀ s' ∈ Set.Icc (x u.castSucc) (x u.succ),
        (∫ a in x u.castSucc..s', m_ext a) = s' - x u.castSucc := fun s' hs' ↦ by
      rw [← hint_eq s' hs']
      refine intervalIntegral.integral_congr fun a ha ↦ ?_
      rw [Set.uIcc_of_le hs'.1] at ha
      dsimp [m_ext]; rw [hcu_id ⟨ha.1, ha.2.trans hs'.2⟩]
    have hd_lin : HasDerivWithinAt (fun s' ↦ s' - x u.castSucc) 1
        (Set.Icc (x u.castSucc) (x u.succ)) s :=
      ((hasDerivAt_id s).sub_const (x u.castSucc)).hasDerivWithinAt
    have huniq := uniqueDiffOn_Icc (x.strictMono u.castSucc_lt_succ) s hs
    have heq1 := huniq.eq_deriv _ hd_ext (hd_lin.congr hint_ext (hint_ext s hs))
    dsimp only [m_ext] at heq1
    rwa [hcu_id hs] at heq1
  · let m_row : ℝ → ℝ := fun t' ↦
      ∑ u : Fin k, if I u v = true then ∫ s in x u.castSucc..x u.succ, gCell u v s t' else 0
    have hm_cont : ContinuousOn m_row (Set.Icc (y v.castSucc) (y v.succ)) := by
      refine continuousOn_finset_sum _ fun u _ ↦ ?_
      split_ifs
      · exact hparam_cont (x.strictMono u.castSucc_lt_succ).le (fun t' s ↦ gCell u v s t')
          ((hg.2.2.2.1 u v).comp (continuousOn_snd.prodMk continuousOn_fst)
            fun p hp ↦ ⟨hp.2, hp.1⟩)
      · exact continuousOn_const
    have hint_eq : ∀ t' ∈ Set.Icc (y v.castSucc) (y v.succ),
        (∫ b in y v.castSucc..t', m_row b) = t' - y v.castSucc := by
      intro t' ht'
      dsimp only [m_row]
      rw [intervalIntegral_finset_sum _ fun u _ ↦ by
        split_ifs
        · exact ContinuousOn.intervalIntegrable_of_Icc ht'.1
            ((hparam_cont (x.strictMono u.castSucc_lt_succ).le (fun b s ↦ gCell u v s b)
              ((hg.2.2.2.1 u v).comp (continuousOn_snd.prodMk continuousOn_fst)
                fun p hp ↦ ⟨hp.2, hp.1⟩)).mono (Set.Icc_subset_Icc le_rfl ht'.2))
        · exact intervalIntegrable_const]
      rw [← hstrip_row v t' ht']
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hIuv <;> simp
    let clamp_v : ℝ → ℝ := fun z ↦ max (y v.castSucc) (min (y v.succ) z)
    have hcv_mem : ∀ z, clamp_v z ∈ Set.Icc (y v.castSucc) (y v.succ) := fun z ↦
      ⟨le_max_left _ _, max_le (y.strictMono v.castSucc_lt_succ).le (min_le_left _ _)⟩
    have hcv_id : ∀ {z}, z ∈ Set.Icc (y v.castSucc) (y v.succ) → clamp_v z = z := fun hz ↦
      (max_eq_right (le_min (y.strictMono v.castSucc_lt_succ).le hz.1)).trans (min_eq_right hz.2)
    let m_ext : ℝ → ℝ := fun z ↦ m_row (clamp_v z)
    have hm_ext_c : Continuous m_ext :=
      hm_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcv_mem
    have hd_ext : HasDerivWithinAt (fun t' ↦ ∫ b in y v.castSucc..t', m_ext b) (m_ext t)
        (Set.Icc (y v.castSucc) (y v.succ)) t :=
      (intervalIntegral.integral_hasDerivAt_right (hm_ext_c.intervalIntegrable _ _)
        (hm_ext_c.stronglyMeasurableAtFilter volume (𝓝 t)) hm_ext_c.continuousAt).hasDerivWithinAt
    have hint_ext : ∀ t' ∈ Set.Icc (y v.castSucc) (y v.succ),
        (∫ b in y v.castSucc..t', m_ext b) = t' - y v.castSucc := fun t' ht' ↦ by
      rw [← hint_eq t' ht']
      refine intervalIntegral.integral_congr fun b hb ↦ ?_
      rw [Set.uIcc_of_le ht'.1] at hb
      dsimp [m_ext]; rw [hcv_id ⟨hb.1, hb.2.trans ht'.2⟩]
    have hd_lin : HasDerivWithinAt (fun t' ↦ t' - y v.castSucc) 1
        (Set.Icc (y v.castSucc) (y v.succ)) t :=
      ((hasDerivAt_id t).sub_const (y v.castSucc)).hasDerivWithinAt
    have huniq := uniqueDiffOn_Icc (y.strictMono v.castSucc_lt_succ) t ht
    have heq1 := huniq.eq_deriv _ hd_ext (hd_lin.congr hint_ext (hint_ext t ht))
    dsimp only [m_ext] at heq1
    rwa [hcv_id ht] at heq1

/-- **Theorem 4.8 (`Theorem_convex_solution`, `eq_poly_1`, `eq_poly_2`, `eq_poly_3`,
`6v_perm4.tex:868-880`)**: for any `(h, g, gCell)` represented on active cells by global functions
`φ, ψ : ℝ → OnePoint ℝ` glued via `G u v : MoebiusCoeff` from `(φCell u v, ψCell u v)`, the grid
values `φ(x_u)` (`0 ≤ u ≤ k`) and `ψ(y_v)` (`0 ≤ v ≤ l`) satisfy `eq_poly_1` and `eq_poly_2`, and
all intermediate values `φ(s)` (`s ∈ [x_{u-1}, x_u]`) and `ψ(t)` (`t ∈ [y_{v-1}, y_v]`) satisfy
`eq_poly_3`. -/
theorem theorem_convex_solution {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {r c C : ℝ} (hr : r ≠ 0)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {φ ψ : ℝ → OnePoint ℝ} {φCell ψCell : Fin k → Fin l → ℝ → ℝ}
    {G : Fin k → Fin l → MoebiusCoeff}
    (hdiff : ∀ u v, Differentiable ℝ (φCell u v) ∧ Continuous (deriv (φCell u v)) ∧
      Differentiable ℝ (ψCell u v) ∧ Continuous (deriv (ψCell u v)))
    (hans : ∀ u v, ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
      φCell u v s ≠ ψCell u v t ∧
        gCell u v s t = -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) t) /
          (φCell u v s - ψCell u v t) ^ 2)
    (hG : ∀ u v, I u v = true →
      (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), φ s = (G u v).act (φCell u v s)) ∧
      (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ), ψ t = (G u v).act (ψCell u v t))) :
    (∀ u : Fin k,
      Real.exp (r * (x u.succ - x u.castSucc)) =
        ∏ v : Fin l, if I u v = true then
          projCrossRatio (φ (x u.castSucc)) (φ (x u.succ)) (ψ (y v.castSucc)) (ψ (y v.succ))
        else 1) ∧
    (∀ v : Fin l,
      Real.exp (r * (y v.succ - y v.castSucc)) =
        ∏ u : Fin k, if I u v = true then
          projCrossRatio (φ (x u.castSucc)) (φ (x u.succ)) (ψ (y v.castSucc)) (ψ (y v.succ))
        else 1) ∧
    (∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) →
      Real.exp (r * (s - x u.castSucc)) =
        ∏ v : Fin l, if I u v = true then
          projCrossRatio (φ (x u.castSucc)) (φ s) (ψ (y v.castSucc)) (ψ (y v.succ))
        else 1) ∧
    (∀ (v : Fin l) (t : ℝ), t ∈ Set.Icc (y v.castSucc) (y v.succ) →
      Real.exp (r * (t - y v.castSucc)) =
        ∏ u : Fin k, if I u v = true then
          projCrossRatio (φ (x u.castSucc)) (φ (x u.succ)) (ψ (y v.castSucc)) (ψ t)
        else 1) := by
  obtain ⟨hstrip_col, hstrip_row, _, _⟩ := hg.strip_and_marginal_eq
  have hcell_cr : ∀ (u : Fin k) (v : Fin l), I u v = true →
      ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        Real.exp (r * ∫ b in y v.castSucc..t, ∫ a in x u.castSucc..s, gCell u v a b) =
          projCrossRatio (φ (x u.castSucc)) (φ s) (ψ (y v.castSucc)) (ψ t) := by
    intro u v hIuv s hs t ht
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hdiff u v
    obtain ⟨hGu_x, hGu_y⟩ := hG u v hIuv
    have hcr := integral_ansatz_eq_log_projCrossRatio hs.1 ht.1 hr hd1 hd2 hd3 hd4
      (fun a ha b hb ↦ (hans u v a ⟨ha.1, ha.2.trans hs.2⟩ b ⟨hb.1, hb.2.trans ht.2⟩).1)
      (G u v)
    have hcongr_g : (∫ b in y v.castSucc..t, ∫ a in x u.castSucc..s, gCell u v a b) =
        ∫ b in y v.castSucc..t, ∫ a in x u.castSucc..s,
          -(1 / r) * (deriv (φCell u v) a * deriv (ψCell u v) b) /
            (φCell u v a - ψCell u v b) ^ 2 := by
      refine intervalIntegral.integral_congr fun b hb_m ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hb_m
      refine intervalIntegral.integral_congr fun a ha_m ↦ ?_
      rw [Set.uIcc_of_le hs.1] at ha_m
      exact (hans u v a ⟨ha_m.1, ha_m.2.trans hs.2⟩ b ⟨hb_m.1, hb_m.2.trans ht.2⟩).2
    rw [hcongr_g, hcr.2, Real.exp_log hcr.1,
      ← hGu_x (x u.castSucc) ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩, ← hGu_x s hs,
      ← hGu_y (y v.castSucc) ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩, ← hGu_y t ht]
  have hpoly3_x : ∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) →
      Real.exp (r * (s - x u.castSucc)) =
        ∏ v : Fin l, if I u v = true then
          projCrossRatio (φ (x u.castSucc)) (φ s) (ψ (y v.castSucc)) (ψ (y v.succ))
        else 1 := by
    intro u s hs
    rw [← hstrip_col u s hs, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hIuv : I u v = true
    · simp only [hIuv, ↓reduceIte]
      exact hcell_cr u v hIuv s hs (y v.succ) ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩
    · simp [hIuv]
  have hpoly3_y : ∀ (v : Fin l) (t : ℝ), t ∈ Set.Icc (y v.castSucc) (y v.succ) →
      Real.exp (r * (t - y v.castSucc)) =
        ∏ u : Fin k, if I u v = true then
          projCrossRatio (φ (x u.castSucc)) (φ (x u.succ)) (ψ (y v.castSucc)) (ψ t)
        else 1 := by
    intro v t ht
    rw [← hstrip_row v t ht, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hIuv : I u v = true
    · simp only [hIuv, ↓reduceIte]
      exact hcell_cr u v hIuv (x u.succ) ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩ t ht
    · simp [hIuv]
  exact ⟨fun u ↦ hpoly3_x u (x u.succ) ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩,
    fun v ↦ hpoly3_y v (y v.succ) ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩,
    hpoly3_x, hpoly3_y⟩

/-- **Remark after Theorem 4.8 (`6v_perm4.tex:881-883`)**: one equation in the `(k + l)`-equation
system `eq_poly_1`, `eq_poly_2` is redundant — for any grids `x, y` with equal total spans
`x_k - x_0 = y_l - y_0` and any `φ, ψ`, the product of all `k` equations `eq_poly_1` identically
equals the product of all `l` equations `eq_poly_2` on both left-hand and right-hand sides. -/
theorem remark_poly_product_eq {k l : ℕ} (x : RealGrid k) (y : RealGrid l)
    (hspan : x (Fin.last k) - x 0 = y (Fin.last l) - y 0)
    (I : Matrix (Fin k) (Fin l) Bool) (r : ℝ)
    (φ : Fin (k + 1) → OnePoint ℝ) (ψ : Fin (l + 1) → OnePoint ℝ) :
    (∏ u : Fin k, Real.exp (r * x.step u)) = (∏ v : Fin l, Real.exp (r * y.step v)) ∧
      (∏ u : Fin k, ∏ v : Fin l, if I u v = true then
          projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ) else 1) =
        ∏ v : Fin l, ∏ u : Fin k, if I u v = true then
          projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ) else 1 := by
  refine ⟨?_, Finset.prod_comm⟩
  rw [← Real.exp_sum, ← Real.exp_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    x.sum_step, y.sum_step, hspan]

/-! ### 2. Corollary 4.9: Exponential-Möbius Form and Rational Cell Density -/

/-- Helper telescoping product over an interval `[a, b]` in `Fin n`. -/
private lemma fin_interval_prod_div {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    (f : Fin (n + 1) → ℝ)
    (hne : ∀ j : Fin n, a ≤ j → j ≤ b → f j.castSucc ≠ 0 ∧ f j.succ ≠ 0) :
    (∏ j : Fin n, if a ≤ j ∧ j ≤ b then f j.succ / f j.castSucc else 1) =
      f b.succ / f a.castSucc := by
  have hrec : ∀ (d : ℕ) (b' : Fin n) (hd : a.val + d = b'.val),
      (∀ j : Fin n, a ≤ j → j ≤ b' → f j.castSucc ≠ 0 ∧ f j.succ ≠ 0) →
      (∏ j : Fin n, if a ≤ j ∧ j ≤ b' then f j.succ / f j.castSucc else 1) =
        f b'.succ / f a.castSucc := by
    intro d
    induction d with
    | zero =>
      intro b' hd _
      have hb' : b' = a := Fin.ext (by omega)
      rw [hb', Finset.prod_eq_single a]
      · simp
      · intro j _ hj
        have hnot : ¬ (a ≤ j ∧ j ≤ a) := fun ⟨h1, h2⟩ ↦ hj (le_antisymm h2 h1)
        simp [hnot]
      · intro hno; exact absurd (Finset.mem_univ a) hno
    | succ d ih =>
      intro b' hd hne'
      let bm : Fin n := ⟨a.val + d, by omega⟩
      have hbm_lt : bm < b' := Fin.lt_def.mpr (by dsimp [bm]; omega)
      have hab_m : a ≤ bm := Fin.le_def.mpr (by dsimp [bm]; omega)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b')]
      have hb'_cond : a ≤ b' ∧ b' ≤ b' := ⟨hab_m.trans hbm_lt.le, le_rfl⟩
      simp only [hb'_cond, and_self, ↓reduceIte]
      have herase : (∏ j ∈ Finset.univ.erase b',
          if a ≤ j ∧ j ≤ b' then f j.succ / f j.castSucc else 1) =
          ∏ j : Fin n, if a ≤ j ∧ j ≤ bm then f j.succ / f j.castSucc else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin n ↦ if a ≤ j ∧ j ≤ bm then f j.succ / f j.castSucc else 1)
          (Finset.mem_univ b')]
        have hb'_not : ¬ (a ≤ b' ∧ b' ≤ bm) := fun h ↦ not_lt_of_ge h.2 hbm_lt
        simp only [hb'_not, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne : j ≠ b' := Finset.ne_of_mem_erase hj
        have hiff : (a ≤ j ∧ j ≤ b') ↔ (a ≤ j ∧ j ≤ bm) := by
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hbm_lt.le⟩⟩
          have hj_lt : j < b' := lt_of_le_of_ne h2 hj_ne
          exact Fin.le_def.mpr (by have := Fin.lt_def.mp hj_lt; dsimp [bm]; omega)
        simp [hiff]
      rw [herase, ih bm rfl (fun j h1 h2 ↦ hne' j h1 (h2.trans hbm_lt.le))]
      have hsucc_eq : bm.succ = b'.castSucc := Fin.ext (by dsimp [bm]; omega)
      rw [hsucc_eq]
      have hfb' := (hne' b' (hab_m.trans hbm_lt.le) le_rfl).1
      have hfa := (hne' a le_rfl (hab_m.trans hbm_lt.le)).1
      field_simp [hfb', hfa]
  exact hrec (b.val - a.val) b (by have := Fin.le_def.mp hab; omega) hne

/-- **Corollary 4.9 (`Corollary_g_form`, `grationalform`, `6v_perm4.tex:900-910`)**: when `I` is a
convex array (`IsConvexArray I`), `φ` and `ψ` in Theorem 4.8 are Möbius transformations of `e^{r x}`
and `e^{r y}` on each grid interval (`φ s = (A_u).act (e^{r s})` on `[x_{u-1}, x_u]`,
`ψ t = (B_v).act (e^{r t})` on `[y_{v-1}, y_v]`), and on each active cell `I u v = true` there exist
constants `a, b, c, d : ℝ` with `a * d - b * c ≠ 0` such that
`gCell u v s t = -((a * d - b * c) * r * e^{r (s + t)}) /`
`(a + b * e^{r t} + c * e^{r s} + d * e^{r (s + t)}) ^ 2`
with nonvanishing denominator everywhere on `cellIcc x y u v`. -/
theorem corollary_g_form {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) {r c C : ℝ} (hr : r ≠ 0)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    {φ ψ : ℝ → OnePoint ℝ} {φCell ψCell : Fin k → Fin l → ℝ → ℝ}
    {G : Fin k → Fin l → MoebiusCoeff}
    (hdiff : ∀ u v, Differentiable ℝ (φCell u v) ∧ Continuous (deriv (φCell u v)) ∧
      Differentiable ℝ (ψCell u v) ∧ Continuous (deriv (ψCell u v)))
    (hans : ∀ u v, ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
      φCell u v s ≠ ψCell u v t ∧
        gCell u v s t = -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) t) /
          (φCell u v s - ψCell u v t) ^ 2)
    (hG : ∀ u v, I u v = true →
      (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), φ s = (G u v).act (φCell u v s)) ∧
      (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ), ψ t = (G u v).act (ψCell u v t))) :
    (∃ (A : Fin k → MoebiusCoeff) (B : Fin l → MoebiusCoeff),
      (∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) →
        φ s = (A u).act (Real.exp (r * s))) ∧
      (∀ (v : Fin l) (t : ℝ), t ∈ Set.Icc (y v.castSucc) (y v.succ) →
        ψ t = (B v).act (Real.exp (r * t)))) ∧
    (∀ (u : Fin k) (v : Fin l), I u v = true →
      ∃ a b c' d : ℝ, a * d - b * c' ≠ 0 ∧
        ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
          a + b * Real.exp (r * t) + c' * Real.exp (r * s) + d * Real.exp (r * (s + t)) ≠ 0 ∧
          gCell u v s t =
            -((a * d - b * c') * r * Real.exp (r * (s + t))) /
              (a + b * Real.exp (r * t) + c' * Real.exp (r * s) +
                d * Real.exp (r * (s + t))) ^ 2) := by
  classical
  obtain ⟨_, _, hpoly3_x, hpoly3_y⟩ := theorem_convex_solution hr hg hdiff hans hG
  have hφψ_ne : ∀ (u : Fin k) (v : Fin l), I u v = true →
      ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        φ s ≠ ψ t := by
    intro u v hIuv s hs t ht heq
    obtain ⟨hGx, hGy⟩ := hG u v hIuv
    rw [hGx s hs, hGy t ht] at heq
    exact (hans u v s hs t ht).1 (OnePoint.coe_eq_coe.mp ((G u v).act_injective heq))
  have hex_A : ∀ u : Fin k, ∃ Au : MoebiusCoeff,
      ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), φ s = Au.act (Real.exp (r * s)) := by
    intro u
    let v_min := colMin I hI u
    let v_max := colMax I hI u
    have hv_le : v_min ≤ v_max := colMin_le_colMax I hI u
    have htel : ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
        Real.exp (r * (s - x u.castSucc)) =
          projCrossRatio (φ (x u.castSucc)) (φ s) (ψ (y v_min.castSucc)) (ψ (y v_max.succ)) := by
      intro s hs
      rw [hpoly3_x u s hs]
      let f_det : Fin (l + 1) → ℝ := fun i ↦
        projDet (ψ (y i)) (φ (x u.castSucc)) / projDet (ψ (y i)) (φ s)
      have hne_f : ∀ v : Fin l, v_min ≤ v → v ≤ v_max →
          f_det v.castSucc ≠ 0 ∧ f_det v.succ ≠ 0 := by
        intro v hv1 hv2
        have hIuv : I u v = true :=
          (apply_eq_true_iff_colMin_le_and_le_colMax I hI u v).mpr ⟨hv1, hv2⟩
        have hx0_m : x u.castSucc ∈ Set.Icc (x u.castSucc) (x u.succ) :=
          ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩
        have hy0_m : y v.castSucc ∈ Set.Icc (y v.castSucc) (y v.succ) :=
          ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩
        have hy1_m : y v.succ ∈ Set.Icc (y v.castSucc) (y v.succ) :=
          ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩
        exact ⟨div_ne_zero
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv _ hx0_m _ hy0_m).symm)
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv s hs _ hy0_m).symm),
          div_ne_zero
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv _ hx0_m _ hy1_m).symm)
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv s hs _ hy1_m).symm)⟩
      have hterm_eq : ∀ v : Fin l,
          (if I u v = true then
            projCrossRatio (φ (x u.castSucc)) (φ s) (ψ (y v.castSucc)) (ψ (y v.succ)) else 1) =
          if v_min ≤ v ∧ v ≤ v_max then f_det v.succ / f_det v.castSucc else 1 := by
        intro v
        by_cases hIuv : I u v = true
        · have hcond : v_min ≤ v ∧ v ≤ v_max :=
            (apply_eq_true_iff_colMin_le_and_le_colMax I hI u v).mp hIuv
          simp only [hIuv, hcond, and_self, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hne_f v hcond.1 hcond.2
          have hd0s : projDet (ψ (y v.castSucc)) (φ s) ≠ 0 := fun h0 ↦ h1 (by simp [f_det, h0])
          have hd1s : projDet (ψ (y v.succ)) (φ s) ≠ 0 := fun h0 ↦ h2 (by simp [f_det, h0])
          have hd00 : projDet (ψ (y v.castSucc)) (φ (x u.castSucc)) ≠ 0 := fun h0 ↦
            h1 (by simp [f_det, h0])
          rw [projCrossRatio_def]
          dsimp only [f_det]
          field_simp [hd0s, hd1s, hd00]
        · have hnot : ¬ (v_min ≤ v ∧ v ≤ v_max) :=
            mt (apply_eq_true_iff_colMin_le_and_le_colMax I hI u v).mpr hIuv
          simp only [hIuv, Bool.false_eq_true, hnot, ↓reduceIte]
      simp_rw [hterm_eq]
      rw [fin_interval_prod_div v_min v_max hv_le f_det hne_f]
      obtain ⟨hmin_ne, _⟩ := hne_f v_min le_rfl hv_le
      obtain ⟨_, hmax_ne⟩ := hne_f v_max hv_le le_rfl
      have hd_min_s : projDet (ψ (y v_min.castSucc)) (φ s) ≠ 0 :=
        fun h0 ↦ hmin_ne (by simp [f_det, h0])
      have hd_max_s : projDet (ψ (y v_max.succ)) (φ s) ≠ 0 :=
        fun h0 ↦ hmax_ne (by simp [f_det, h0])
      have hd_min_0 : projDet (ψ (y v_min.castSucc)) (φ (x u.castSucc)) ≠ 0 :=
        fun h0 ↦ hmin_ne (by simp [f_det, h0])
      rw [projCrossRatio_def]
      dsimp only [f_det]
      field_simp [hd_min_s, hd_max_s, hd_min_0]
    let p₀ := φ (x u.castSucc)
    let q₀ := ψ (y v_min.castSucc)
    let q₁ := ψ (y v_max.succ)
    have hpq₀ : p₀ ≠ q₀ := hφψ_ne u v_min (apply_colMin I hI u)
      (x u.castSucc) ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩
      (y v_min.castSucc) ⟨le_rfl, (y.strictMono v_min.castSucc_lt_succ).le⟩
    have hpq₁ : p₀ ≠ q₁ := hφψ_ne u v_max (apply_colMax I hI u)
      (x u.castSucc) ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩
      (y v_max.succ) ⟨(y.strictMono v_max.castSucc_lt_succ).le, le_rfl⟩
    have hq₀q₁ : q₀ ≠ q₁ := by
      intro heq_q
      have ht1 := htel (x u.succ) ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩
      have hcr1 : projCrossRatio p₀ (φ (x u.succ)) q₀ q₁ = 1 := by
        dsimp only [p₀, q₀, q₁] at heq_q ⊢
        rw [heq_q, projCrossRatio_def]
        have hd1 : projDet q₁ p₀ ≠ 0 := projDet_ne_zero_iff.mpr hpq₁.symm
        have hd2 : projDet q₁ (φ (x u.succ)) ≠ 0 := projDet_ne_zero_iff.mpr
          (hφψ_ne u v_max (apply_colMax I hI u) (x u.succ)
            ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩
            (y v_max.succ) ⟨(y.strictMono v_max.castSucc_lt_succ).le, le_rfl⟩).symm
        exact div_self (mul_ne_zero hd1 hd2)
      have hexp_ne1 : Real.exp (r * (x u.succ - x u.castSucc)) ≠ 1 :=
        exp_ne_one_of_ne_zero (mul_ne_zero hr (sub_pos.mpr
          (x.strictMono u.castSucc_lt_succ)).ne')
      exact hexp_ne1 (ht1.trans hcr1)
    obtain ⟨N, hN1, hN2, hN3⟩ := MoebiusCoeff.exists_moebius_triple hpq₀ hq₀q₁ hpq₁
    let E₀ := Real.exp (r * x u.castSucc)
    have hE₀_pos : 0 < E₀ := Real.exp_pos _
    let E_map : MoebiusCoeff := ⟨1, -E₀, 1, 0, by simp [hE₀_pos.ne']⟩
    refine ⟨N.inv.mul E_map, fun s hs ↦ ?_⟩
    have hcr_s := htel s hs
    rw [← N.projCrossRatio_act, hN1, hN2, hN3] at hcr_s
    have hNφ_ne_inf : N.act (φ s) ≠ ∞ := by
      intro hinf
      rw [hinf, projCrossRatio_infty_mid] at hcr_s
      exact (Real.exp_pos _).ne' hcr_s
    induction hNφ : N.act (φ s) using OnePoint.rec with
    | infty => exact absurd hNφ hNφ_ne_inf
    | coe z =>
      rw [hNφ, projCrossRatio_zero_coe_infty_one] at hcr_s
      have h1mz_ne : 1 - z ≠ 0 := fun h0 ↦ (Real.exp_pos _).ne' (by rw [hcr_s, h0, div_zero])
      have hz_eq : z = (Real.exp (r * s) - E₀) / Real.exp (r * s) := by
        have h1 : 1 - z = 1 / Real.exp (r * (s - x u.castSucc)) := by
          field_simp [(Real.exp_pos _).ne', h1mz_ne] at hcr_s ⊢; linarith
        have h2 : 1 / Real.exp (r * (s - x u.castSucc)) = E₀ / Real.exp (r * s) := by
          dsimp only [E₀]; rw [div_eq_div_iff (Real.exp_pos _).ne' (Real.exp_pos _).ne',
            one_mul, ← Real.exp_add]
          congr 1; ring
        rw [h2] at h1
        have h3 : z = 1 - E₀ / Real.exp (r * s) := by linarith
        rw [h3]; field_simp [(Real.exp_pos _).ne']
      have hE_act : E_map.act (Real.exp (r * s)) = (z : OnePoint ℝ) := by
        rw [E_map.act_coe_of_ne_zero (by dsimp [E_map]; simp), hz_eq]
        dsimp [E_map]; ring_nf
      rw [MoebiusCoeff.act_mul, hE_act, ← hNφ, MoebiusCoeff.act_inv_left]
  have hex_B : ∀ v : Fin l, ∃ Bv : MoebiusCoeff,
      ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ), ψ t = Bv.act (Real.exp (r * t)) := by
    intro v
    let u_min := rowMin I hI v
    let u_max := rowMax I hI v
    have hu_le : u_min ≤ u_max := rowMin_le_rowMax I hI v
    have htel : ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        Real.exp (r * (t - y v.castSucc)) =
          projCrossRatio (φ (x u_min.castSucc)) (φ (x u_max.succ)) (ψ (y v.castSucc)) (ψ t) := by
      intro t ht
      rw [hpoly3_y v t ht]
      let f_det : Fin (k + 1) → ℝ := fun i ↦
        projDet (ψ (y v.castSucc)) (φ (x i)) / projDet (ψ t) (φ (x i))
      have hne_f : ∀ u : Fin k, u_min ≤ u → u ≤ u_max →
          f_det u.castSucc ≠ 0 ∧ f_det u.succ ≠ 0 := by
        intro u hu1 hu2
        have hIuv : I u v = true :=
          (apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v).mpr ⟨hu1, hu2⟩
        have hy0_m : y v.castSucc ∈ Set.Icc (y v.castSucc) (y v.succ) :=
          ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩
        have hx0_m : x u.castSucc ∈ Set.Icc (x u.castSucc) (x u.succ) :=
          ⟨le_rfl, (x.strictMono u.castSucc_lt_succ).le⟩
        have hx1_m : x u.succ ∈ Set.Icc (x u.castSucc) (x u.succ) :=
          ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩
        exact ⟨div_ne_zero
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv _ hx0_m _ hy0_m).symm)
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv _ hx0_m t ht).symm),
          div_ne_zero
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv _ hx1_m _ hy0_m).symm)
            (projDet_ne_zero_iff.mpr (hφψ_ne u v hIuv _ hx1_m t ht).symm)⟩
      have hterm_eq : ∀ u : Fin k,
          (if I u v = true then
            projCrossRatio (φ (x u.castSucc)) (φ (x u.succ)) (ψ (y v.castSucc)) (ψ t) else 1) =
          if u_min ≤ u ∧ u ≤ u_max then f_det u.succ / f_det u.castSucc else 1 := by
        intro u
        by_cases hIuv : I u v = true
        · have hcond : u_min ≤ u ∧ u ≤ u_max :=
            (apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v).mp hIuv
          simp only [hIuv, hcond, and_self, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hne_f u hcond.1 hcond.2
          have hd0t : projDet (ψ t) (φ (x u.castSucc)) ≠ 0 := fun h0 ↦ h1 (by simp [f_det, h0])
          have hd1t : projDet (ψ t) (φ (x u.succ)) ≠ 0 := fun h0 ↦ h2 (by simp [f_det, h0])
          have hd00 : projDet (ψ (y v.castSucc)) (φ (x u.castSucc)) ≠ 0 := fun h0 ↦
            h1 (by simp [f_det, h0])
          rw [projCrossRatio_def]
          dsimp only [f_det]
          field_simp [hd0t, hd1t, hd00]
        · have hnot : ¬ (u_min ≤ u ∧ u ≤ u_max) :=
            mt (apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v).mpr hIuv
          simp only [hIuv, Bool.false_eq_true, hnot, ↓reduceIte]
      simp_rw [hterm_eq]
      rw [fin_interval_prod_div u_min u_max hu_le f_det hne_f]
      obtain ⟨hmin_ne, _⟩ := hne_f u_min le_rfl hu_le
      obtain ⟨_, hmax_ne⟩ := hne_f u_max hu_le le_rfl
      have hd_min_t : projDet (ψ t) (φ (x u_min.castSucc)) ≠ 0 :=
        fun h0 ↦ hmin_ne (by simp [f_det, h0])
      have hd_max_t : projDet (ψ t) (φ (x u_max.succ)) ≠ 0 :=
        fun h0 ↦ hmax_ne (by simp [f_det, h0])
      have hd_min_0 : projDet (ψ (y v.castSucc)) (φ (x u_min.castSucc)) ≠ 0 :=
        fun h0 ↦ hmin_ne (by simp [f_det, h0])
      rw [projCrossRatio_def]
      dsimp only [f_det]
      field_simp [hd_min_t, hd_max_t, hd_min_0]
    let q₀ := ψ (y v.castSucc)
    let p₀ := φ (x u_min.castSucc)
    let p₁ := φ (x u_max.succ)
    have hqp₀ : q₀ ≠ p₀ := (hφψ_ne u_min v (apply_rowMin I hI v)
      (x u_min.castSucc) ⟨le_rfl, (x.strictMono u_min.castSucc_lt_succ).le⟩
      (y v.castSucc) ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩).symm
    have hqp₁ : q₀ ≠ p₁ := (hφψ_ne u_max v (apply_rowMax I hI v)
      (x u_max.succ) ⟨(x.strictMono u_max.castSucc_lt_succ).le, le_rfl⟩
      (y v.castSucc) ⟨le_rfl, (y.strictMono v.castSucc_lt_succ).le⟩).symm
    have hp₀p₁ : p₀ ≠ p₁ := by
      intro heq_p
      have ht1 := htel (y v.succ) ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩
      have hcr1 : projCrossRatio p₀ p₁ q₀ (ψ (y v.succ)) = 1 := by
        dsimp only [p₀, p₁, q₀] at heq_p ⊢
        rw [heq_p, projCrossRatio_def]
        have hd1 : projDet (ψ (y v.succ)) p₁ ≠ 0 := projDet_ne_zero_iff.mpr
          (hφψ_ne u_max v (apply_rowMax I hI v)
            (x u_max.succ) ⟨(x.strictMono u_max.castSucc_lt_succ).le, le_rfl⟩
            (y v.succ) ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩).symm
        have hd2 : projDet q₀ p₁ ≠ 0 := projDet_ne_zero_iff.mpr hqp₁
        rw [mul_comm (projDet (ψ (y v.succ)) p₁)]
        exact div_self (mul_ne_zero hd2 hd1)
      exact exp_ne_one_of_ne_zero (mul_ne_zero hr
        (sub_pos.mpr (y.strictMono v.castSucc_lt_succ)).ne') (ht1.trans hcr1)
    obtain ⟨N, hN1, hN2, hN3⟩ := MoebiusCoeff.exists_moebius_triple hqp₀ hp₀p₁ hqp₁
    let F₀ := Real.exp (r * y v.castSucc)
    have hF₀_pos : 0 < F₀ := Real.exp_pos _
    let F_map : MoebiusCoeff := ⟨1, -F₀, 1, 0, by simp [hF₀_pos.ne']⟩
    refine ⟨N.inv.mul F_map, fun t ht ↦ ?_⟩
    have hcr_t := htel t ht
    rw [projCrossRatio_swap_pairs, ← N.projCrossRatio_act, hN1, hN2, hN3] at hcr_t
    have hNψ_ne_inf : N.act (ψ t) ≠ ∞ := by
      intro hinf
      rw [hinf, projCrossRatio_infty_mid] at hcr_t
      exact (Real.exp_pos _).ne' hcr_t
    induction hNψ : N.act (ψ t) using OnePoint.rec with
    | infty => exact absurd hNψ hNψ_ne_inf
    | coe z =>
      rw [hNψ, projCrossRatio_zero_coe_infty_one] at hcr_t
      have h1mz_ne : 1 - z ≠ 0 := fun h0 ↦ (Real.exp_pos _).ne' (by rw [hcr_t, h0, div_zero])
      have hz_eq : z = (Real.exp (r * t) - F₀) / Real.exp (r * t) := by
        have h1 : 1 - z = 1 / Real.exp (r * (t - y v.castSucc)) := by
          field_simp [(Real.exp_pos _).ne', h1mz_ne] at hcr_t ⊢; linarith
        have h2 : 1 / Real.exp (r * (t - y v.castSucc)) = F₀ / Real.exp (r * t) := by
          dsimp only [F₀]; rw [div_eq_div_iff (Real.exp_pos _).ne' (Real.exp_pos _).ne',
            one_mul, ← Real.exp_add]
          congr 1; ring
        rw [h2] at h1
        have h3 : z = 1 - F₀ / Real.exp (r * t) := by linarith
        rw [h3]; field_simp [(Real.exp_pos _).ne']
      have hF_act : F_map.act (Real.exp (r * t)) = (z : OnePoint ℝ) := by
        rw [F_map.act_coe_of_ne_zero (by dsimp [F_map]; simp), hz_eq]
        dsimp [F_map]; ring_nf
      rw [MoebiusCoeff.act_mul, hF_act, ← hNψ, MoebiusCoeff.act_inv_left]
  choose A hA_spec using hex_A
  choose B hB_spec using hex_B
  refine ⟨⟨A, B, hA_spec, hB_spec⟩, fun u v hIuv ↦ ?_⟩
  let M₁ := (G u v).inv.mul (A u)
  let M₂ := (G u v).inv.mul (B v)
  obtain ⟨hGx, hGy⟩ := hG u v hIuv
  have hM₁_on : ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
      M₁.c * Real.exp (r * s) + M₁.d ≠ 0 ∧
        φCell u v s = (M₁.a * Real.exp (r * s) + M₁.b) / (M₁.c * Real.exp (r * s) + M₁.d) := by
    intro s hs
    have hact_eq : M₁.act (Real.exp (r * s)) = (φCell u v s : OnePoint ℝ) := by
      dsimp only [M₁]
      rw [MoebiusCoeff.act_mul, ← hA_spec u s hs, hGx s hs, MoebiusCoeff.act_inv_left]
    have hden_ne : M₁.c * Real.exp (r * s) + M₁.d ≠ 0 := by
      intro h0; rw [M₁.act_coe_of_eq_zero h0] at hact_eq
      exact OnePoint.coe_ne_infty _ hact_eq.symm
    rw [M₁.act_coe_of_ne_zero hden_ne] at hact_eq
    exact ⟨hden_ne, (OnePoint.coe_eq_coe.mp hact_eq).symm⟩
  have hM₂_on : ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
      M₂.c * Real.exp (r * t) + M₂.d ≠ 0 ∧
        ψCell u v t = (M₂.a * Real.exp (r * t) + M₂.b) / (M₂.c * Real.exp (r * t) + M₂.d) := by
    intro t ht
    have hact_eq : M₂.act (Real.exp (r * t)) = (ψCell u v t : OnePoint ℝ) := by
      dsimp only [M₂]
      rw [MoebiusCoeff.act_mul, ← hB_spec v t ht, hGy t ht, MoebiusCoeff.act_inv_left]
    have hden_ne : M₂.c * Real.exp (r * t) + M₂.d ≠ 0 := by
      intro h0; rw [M₂.act_coe_of_eq_zero h0] at hact_eq
      exact OnePoint.coe_ne_infty _ hact_eq.symm
    rw [M₂.act_coe_of_ne_zero hden_ne] at hact_eq
    exact ⟨hden_ne, (OnePoint.coe_eq_coe.mp hact_eq).symm⟩
  let a := M₁.b * M₂.d - M₁.d * M₂.b
  let b := M₁.b * M₂.c - M₁.d * M₂.a
  let c' := M₁.a * M₂.d - M₁.c * M₂.b
  let d := M₁.a * M₂.c - M₁.c * M₂.a
  have had_bc : a * d - b * c' = M₁.det * M₂.det := by
    dsimp only [a, b, c', d]
    rw [MoebiusCoeff.det_def, MoebiusCoeff.det_def]; ring
  refine ⟨a, b, c', d, had_bc ▸ mul_ne_zero M₁.det_ne_zero M₂.det_ne_zero, fun s hs t ht ↦ ?_⟩
  obtain ⟨hd1_ne, hφ_eq⟩ := hM₁_on s hs
  obtain ⟨hd2_ne, hψ_eq⟩ := hM₂_on t ht
  have hdφ_eq : deriv (φCell u v) s =
      M₁.det * r * Real.exp (r * s) / (M₁.c * Real.exp (r * s) + M₁.d) ^ 2 := by
    have huniq := uniqueDiffOn_Icc (x.strictMono u.castSucc_lt_succ) s hs
    have hexp_d : HasDerivAt (fun z ↦ Real.exp (r * z)) (Real.exp (r * s) * r) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul r).exp
    have hd_r : HasDerivAt
        (fun z ↦ (M₁.a * Real.exp (r * z) + M₁.b) / (M₁.c * Real.exp (r * z) + M₁.d))
        (M₁.det * r * Real.exp (r * s) / (M₁.c * Real.exp (r * s) + M₁.d) ^ 2) s := by
      convert ((hexp_d.const_mul M₁.a).add_const M₁.b).div
        ((hexp_d.const_mul M₁.c).add_const M₁.d) hd1_ne using 1
      rw [MoebiusCoeff.det_def]; ring
    exact huniq.eq_deriv _ (((hdiff u v).1.differentiableAt (x := s)).hasDerivAt.hasDerivWithinAt)
      (hd_r.hasDerivWithinAt.congr (fun z hz ↦ (hM₁_on z hz).2) hφ_eq)
  have hdψ_eq : deriv (ψCell u v) t =
      M₂.det * r * Real.exp (r * t) / (M₂.c * Real.exp (r * t) + M₂.d) ^ 2 := by
    have huniq := uniqueDiffOn_Icc (y.strictMono v.castSucc_lt_succ) t ht
    have hexp_d : HasDerivAt (fun z ↦ Real.exp (r * z)) (Real.exp (r * t) * r) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
    have hd_r : HasDerivAt
        (fun z ↦ (M₂.a * Real.exp (r * z) + M₂.b) / (M₂.c * Real.exp (r * z) + M₂.d))
        (M₂.det * r * Real.exp (r * t) / (M₂.c * Real.exp (r * t) + M₂.d) ^ 2) t := by
      convert ((hexp_d.const_mul M₂.a).add_const M₂.b).div
        ((hexp_d.const_mul M₂.c).add_const M₂.d) hd2_ne using 1
      rw [MoebiusCoeff.det_def]; ring
    exact huniq.eq_deriv _
      (((hdiff u v).2.2.1.differentiableAt (x := t)).hasDerivAt.hasDerivWithinAt)
      (hd_r.hasDerivWithinAt.congr (fun z hz ↦ (hM₂_on z hz).2) hψ_eq)
  have hexp_add : Real.exp (r * (s + t)) = Real.exp (r * s) * Real.exp (r * t) := by
    rw [mul_add, Real.exp_add]
  have hd1_ne' : Real.exp (r * s) * M₁.c + M₁.d ≠ 0 :=
    by rwa [mul_comm (Real.exp (r * s)) M₁.c]
  have hd2_ne' : Real.exp (r * t) * M₂.c + M₂.d ≠ 0 :=
    by rwa [mul_comm (Real.exp (r * t)) M₂.c]
  have hdiff_num : φCell u v s - ψCell u v t =
      (a + b * Real.exp (r * t) + c' * Real.exp (r * s) + d * Real.exp (r * (s + t))) /
        ((M₁.c * Real.exp (r * s) + M₁.d) * (M₂.c * Real.exp (r * t) + M₂.d)) := by
    rw [hφ_eq, hψ_eq, hexp_add]
    dsimp only [a, b, c', d]
    field_simp [hd1_ne, hd2_ne, hd1_ne', hd2_ne']; ring
  have hsub_ne : φCell u v s - ψCell u v t ≠ 0 := sub_ne_zero.mpr (hans u v s hs t ht).1
  have hbilin_ne :
      a + b * Real.exp (r * t) + c' * Real.exp (r * s) + d * Real.exp (r * (s + t)) ≠ 0 := by
    intro h0; apply hsub_ne; rw [hdiff_num, h0, zero_div]
  refine ⟨hbilin_ne, ?_⟩
  set B_den := a + b * Real.exp (r * t) + c' * Real.exp (r * s) + d * Real.exp (r * (s + t))
  rw [(hans u v s hs t ht).2, hdφ_eq, hdψ_eq, hdiff_num, had_bc, hexp_add]
  field_simp [hr, hd1_ne, hd2_ne, hd1_ne', hd2_ne', hbilin_ne]

end Papers.arxiv_2408_14446
end
