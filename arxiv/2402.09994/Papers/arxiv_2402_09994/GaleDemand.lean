module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Utility

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Properties of the Gale Demand Correspondence (`arxiv-2402.09994`, Sections 4--5 & Appendix A)

Single-agent properties of the Gale demand correspondence `galeDemandSet` and its effective price
domain `galePriceDomain`, sequential attainment of Gale demand bundles, the supergradient
Karush--Kuhn--Tucker characterization, positive budget-price scaling invariance, and the factor-2
utility approximation guarantee against Marshallian demand.

## Main declarations

- **Budget spending bound**: `exists_le_budget_gt_galeObj`, `dotProduct_le_of_mem_galeDemandSet`.
- **Properties of `galePriceDomain`**: `bddAbove_galeObj_of_mem_galePriceDomain`,
  `pos_prices_mem_galePriceDomain`, `mem_galePriceDomain_of_le_of_zero_eq`,
  `mem_galePriceDomain_of_bddAbove_demand`, `mem_galePriceDomain_of_tendsto`,
  `convex_galePriceDomain`.
- **Sequential attainment**: `nonempty_galeDemandSet`.
- **KKT characterization, scaling, and factor-2 approximation**:
  `mem_galeDemandSet_iff_exists_orthantSupergrad`, `galeDemandSet_smul_budget`,
  `utility_ge_half_of_mem_galeDemandSet_budget`,
  `utility_ge_half_of_mem_galeDemandSet_of_mem_demandSet`.

## Source correspondence

- `setting.tex`: Section 4
  (`\label{sec:nash_welfare_approximates_equilibrium}`, lines 277--297), Lemma
  `\label{lem::budget-spending-NSW}` (`exists_le_budget_gt_galeObj`,
  `dotProduct_le_of_mem_galeDemandSet`) and Lemma `\label{lem::gale-kkt}`
  (`mem_galeDemandSet_iff_exists_orthantSupergrad`); Section 5
  (`\label{sec:agentwise_utility_guarantee}`, lines 371--382), Lemma
  `\label{lem::gale-demand-approx-2}` (`utility_ge_half_of_mem_galeDemandSet_of_mem_demandSet`).
- `Gale-demand-properties.tex`, Appendix A: Lemma `\label{lem-galedbasic}`
  (`nonempty_galeDemandSet`) and Lemma `\label{lem::gale-domain-property}`
  (`bddAbove_galeObj_of_mem_galePriceDomain`, `pos_prices_mem_galePriceDomain`,
  `mem_galePriceDomain_of_le_of_zero_eq`, `mem_galePriceDomain_of_bddAbove_demand`,
  `mem_galePriceDomain_of_tendsto`).
- `result_gale_substitutes.tex`, Appendix B: line 26
  (`galeDemandSet_smul_budget`).

## Formalization notes

- None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

section BudgetSpending

variable {M : Type*} [Fintype M]

private lemma dotProduct_nonneg_of_mem_nonnegOrthant {q y : M → ℝ}
    (hq : q ∈ nonnegOrthant M) (hy : y ∈ nonnegOrthant M) : 0 ≤ q ⬝ᵥ y :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j) (hy j)

/-- Scaling down any bundle exceeding budget `b` to exact expenditure `b` strictly improves the
Gale objective while preserving positivity of utility. -/
theorem exists_le_budget_gt_galeObj {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u]
    {q : M → ℝ} {b : ℝ} {y : M → ℝ}
    (hb : 0 < b) (_hq : q ∈ nonnegOrthant M) (hy : y ∈ nonnegOrthant M)
    (huy : 0 < u y) (hby : b < q ⬝ᵥ y) :
    ∃ y' ∈ nonnegOrthant M, 0 < u y' ∧ q ⬝ᵥ y' ≤ b ∧ galeObj u q b y < galeObj u q b y' := by
  set s : ℝ := q ⬝ᵥ y
  have hs_pos : 0 < s := lt_trans hb hby
  set t : ℝ := b / s
  have ht_pos : 0 < t := div_pos hb hs_pos
  have ht_lt : t < 1 := (div_lt_one hs_pos).mpr hby
  set y' : M → ℝ := t • y
  have hy'_nn : y' ∈ nonnegOrthant M := smul_mem_nonnegOrthant ht_pos.le hy
  have hsmul : t * u y ≤ u y' := hu.smul_le_of_le_one hy ht_pos.le ht_lt.le
  have hy'_pos : 0 < u y' := lt_of_lt_of_le (mul_pos ht_pos huy) hsmul
  have hy'_dot : q ⬝ᵥ y' = b := by
    simp only [y', dotProduct_smul, smul_eq_mul, t]
    exact div_mul_cancel₀ b hs_pos.ne'
  refine ⟨y', hy'_nn, hy'_pos, hy'_dot.le, ?_⟩
  set α : ℝ := s / b
  have hα_gt : 1 < α := (one_lt_div hb).mpr hby
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt
  have hlog_α : Real.log α < α - 1 := Real.log_lt_sub_one_of_pos hα_pos hα_gt.ne'
  have hdiv_eq : u y / α = t * u y := by
    simp only [α, t]; rw [div_eq_mul_inv, inv_div, mul_comm]
  have hlog_u : Real.log (u y) - Real.log α ≤ Real.log (u y') := by
    rw [← Real.log_div huy.ne' hα_pos.ne', hdiv_eq]
    exact Real.log_le_log (mul_pos ht_pos huy) hsmul
  have hb_log_u : b * Real.log (u y) - b * Real.log α ≤ b * Real.log (u y') := by
    nlinarith
  have hb_α : b * Real.log α + b < s := by
    have hmul := (mul_lt_mul_iff_right₀ hb).mpr hlog_α
    have hcancel : b * (α - 1) = s - b := by
      simp only [α]; rw [mul_sub, mul_div_cancel₀ s hb.ne', mul_one]
    linarith
  rw [galeObj_def, galeObj_def, hy'_dot]
  linarith

private lemma exists_le_budget_ge_galeObj {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {q : M → ℝ} {b : ℝ} {y : M → ℝ}
    (hb : 0 < b) (hq : q ∈ nonnegOrthant M) (hy : y ∈ nonnegOrthant M) (huy : 0 < u y) :
    ∃ y' ∈ nonnegOrthant M, 0 < u y' ∧ q ⬝ᵥ y' ≤ b ∧ galeObj u q b y ≤ galeObj u q b y' := by
  rcases le_or_gt (q ⬝ᵥ y) b with hle | hgt
  · exact ⟨y, hy, huy, hle, le_rfl⟩
  · obtain ⟨y', hy'_nn, hy'_pos, hy'_b, hy'_gt⟩ :=
      exists_le_budget_gt_galeObj hb hq hy huy hgt
    exact ⟨y', hy'_nn, hy'_pos, hy'_b, hy'_gt.le⟩

/-- Every bundle in `galeDemandSet u q b` has expenditure at most `b` when `b > 0` and
`q ∈ nonnegOrthant M`. -/
theorem dotProduct_le_of_mem_galeDemandSet {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {q : M → ℝ} {b : ℝ} {y : M → ℝ}
    (hb : 0 < b) (hq : q ∈ nonnegOrthant M) (hy : y ∈ galeDemandSet u q b) :
    q ⬝ᵥ y ≤ b := by
  rcases mem_galeDemandSet_iff.mp hy with ⟨hy_nn, hy_pos, hy_max⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨y', hy'_nn, hy'_pos, _, hy'_gt⟩ := exists_le_budget_gt_galeObj hb hq hy_nn hy_pos hlt
  exact absurd (hy_max y' hy'_nn hy'_pos) (not_le_of_gt hy'_gt)

end BudgetSpending

section PriceDomain

variable {M : Type*} [Fintype M]

private lemma bddAbove_galeObj_of_bddAbove_budget {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {q : M → ℝ} {b C : ℝ} (hb : 0 < b) (hq : q ∈ nonnegOrthant M)
    (hC : ∀ y ∈ nonnegOrthant M, q ⬝ᵥ y ≤ b → 0 < u y → galeObj u q b y ≤ C) :
    BddAbove ((galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y}) := by
  refine ⟨C, ?_⟩
  rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  obtain ⟨y', hy'_nn, hy'_pos, hy'_b, hy'_ge⟩ :=
    exists_le_budget_ge_galeObj hb hq hy_nn hy_pos
  exact le_trans hy'_ge (hC y' hy'_nn hy'_b hy'_pos)

/-- If `q ∈ galePriceDomain u`, then the Gale objective `galeObj u q b` is bounded above over all
positive-utility nonnegative bundles for every `b > 0`. -/
theorem bddAbove_galeObj_of_mem_galePriceDomain {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {q : M → ℝ} {b : ℝ} (hq : q ∈ galePriceDomain u) (hb : 0 < b) :
    BddAbove ((galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y}) := by
  rcases mem_galePriceDomain_iff.mp hq with ⟨hq_nn, b', hb', C, hC⟩
  have hC' : ∀ y ∈ nonnegOrthant M, 0 < u y → galeObj u q b' y ≤ C :=
    fun y hy_nn hy_pos ↦ hC ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  refine bddAbove_galeObj_of_bddAbove_budget hb hq_nn
    (C := (b / b') * C + max 0 ((b - b') / b') * b) fun y hy_nn hy_b hy_pos ↦ ?_
  have hid : galeObj u q b y =
      (b / b') * galeObj u q b' y + ((b - b') / b') * (q ⬝ᵥ y) := by
    simp only [galeObj_def]
    field_simp [hb'.ne']
    ring
  have h1 : (b / b') * galeObj u q b' y ≤ (b / b') * C :=
    mul_le_mul_of_nonneg_left (hC' y hy_nn hy_pos) (div_pos hb hb').le
  have hdot_nn : 0 ≤ q ⬝ᵥ y := dotProduct_nonneg_of_mem_nonnegOrthant hq_nn hy_nn
  have h2 : ((b - b') / b') * (q ⬝ᵥ y) ≤ max 0 ((b - b') / b') * b :=
    calc ((b - b') / b') * (q ⬝ᵥ y)
        ≤ max 0 ((b - b') / b') * (q ⬝ᵥ y) :=
          mul_le_mul_of_nonneg_right (le_max_right 0 _) hdot_nn
      _ ≤ max 0 ((b - b') / b') * b :=
          mul_le_mul_of_nonneg_left hy_b (le_max_left 0 _)
  linarith

/-- Every strictly positive price vector belongs to `galePriceDomain u`. -/
theorem pos_prices_mem_galePriceDomain {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u]
    {q : M → ℝ} (hq_nn : q ∈ nonnegOrthant M) (hq_pos : ∀ j, 0 < q j) :
    q ∈ galePriceDomain u := by
  set z : M → ℝ := fun j ↦ 1 / q j
  have hz_nn : z ∈ nonnegOrthant M := fun j ↦ (one_div_pos.mpr (hq_pos j)).le
  refine mem_galePriceDomain_iff.mpr ⟨hq_nn, 1, zero_lt_one,
    bddAbove_galeObj_of_bddAbove_budget zero_lt_one hq_nn (C := Real.log (u z))
      fun y hy_nn hy_b hy_pos ↦ ?_⟩
  have hyz : y ≤ z := by
    intro j
    have hj : q j * y j ≤ q ⬝ᵥ y :=
      Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hq_nn j') (hy_nn j')) (Finset.mem_univ j)
    exact (le_div_iff₀' (hq_pos j)).mpr (le_trans hj hy_b)
  have huy_le : u y ≤ u z := hu.monotoneOn hy_nn hz_nn hyz
  have hlog : Real.log (u y) ≤ Real.log (u z) := Real.log_le_log hy_pos huy_le
  have hdot_nn : 0 ≤ q ⬝ᵥ y := dotProduct_nonneg_of_mem_nonnegOrthant hq_nn hy_nn
  rw [galeObj_def, one_mul]
  linarith

/-- Lowering prices in `galePriceDomain u` while preserving zero coordinates stays in
`galePriceDomain u`. -/
theorem mem_galePriceDomain_of_le_of_zero_eq {u : (M → ℝ) → ℝ}
    {q' q : M → ℝ} (hq' : q' ∈ nonnegOrthant M) (hq : q ∈ galePriceDomain u)
    (_hle : ∀ j, q' j ≤ q j) (hzero : ∀ j, q' j = 0 → q j = 0) :
    q' ∈ galePriceDomain u := by
  rcases mem_galePriceDomain_iff.mp hq with ⟨hq_nn, b, hb, C, hC⟩
  let S : Finset M := Finset.univ.filter fun j ↦ 0 < q j
  by_cases hS : S.Nonempty
  · set α : ℝ := S.inf' hS fun j ↦ q' j / q j
    have hα_pos : 0 < α := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hqj : 0 < q j := (Finset.mem_filter.mp hj).2
      have hq'j : 0 < q' j :=
        lt_of_le_of_ne (hq' j) fun heq ↦ hqj.ne' (hzero j heq.symm)
      exact div_pos hq'j hqj
    have hα_le : ∀ j, α * q j ≤ q' j := by
      intro j
      rcases eq_or_lt_of_le (hq_nn j) with hqj0 | hqj_pos
      · rw [← hqj0, mul_zero]; exact hq' j
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hqj_pos⟩
        exact (le_div_iff₀ hqj_pos).mp (Finset.inf'_le (fun k ↦ q' k / q k) hjS)
    refine mem_galePriceDomain_iff.mpr ⟨hq', α * b, mul_pos hα_pos hb, α * C, ?_⟩
    rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    have hdot : α * (q ⬝ᵥ y) ≤ q' ⬝ᵥ y := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hα_le j) (hy_nn j)
    have hCy : galeObj u q b y ≤ C := hC ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    have hobj : galeObj u q' (α * b) y ≤ α * galeObj u q b y := by
      simp only [galeObj_def]
      linarith
    exact le_trans hobj (mul_le_mul_of_nonneg_left hCy hα_pos.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hq_zero : ∀ j, q j = 0 := by
      intro j
      by_contra hne
      have hpos : 0 < q j := lt_of_le_of_ne (hq_nn j) (Ne.symm hne)
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
      rw [hS] at hjS
      exact Finset.notMem_empty j hjS
    refine mem_galePriceDomain_iff.mpr ⟨hq', b, hb, C, ?_⟩
    rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    have hdot_le : q ⬝ᵥ y ≤ q' ⬝ᵥ y :=
      Finset.sum_le_sum fun j _ ↦ by rw [hq_zero j, zero_mul]; exact mul_nonneg (hq' j) (hy_nn j)
    have hCy : galeObj u q b y ≤ C := hC ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    simp only [galeObj_def] at hCy ⊢
    linarith

/-- If `log ∘ u` is bounded above on the positive-utility budget set at `p` for some `b > 0`,
then `p ∈ galePriceDomain u`. -/
theorem mem_galePriceDomain_of_bddAbove_demand {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {p : M → ℝ} {b : ℝ} (hp : p ∈ nonnegOrthant M) (hb : 0 < b)
    (hbdd : BddAbove
      ((fun y ↦ Real.log (u y)) '' {y ∈ nonnegOrthant M | p ⬝ᵥ y ≤ b ∧ 0 < u y})) :
    p ∈ galePriceDomain u := by
  obtain ⟨C, hC⟩ := hbdd
  refine mem_galePriceDomain_iff.mpr ⟨hp, b, hb,
    bddAbove_galeObj_of_bddAbove_budget hb hp (C := b * C) fun y hy_nn hy_b hy_pos ↦ ?_⟩
  have hlog : Real.log (u y) ≤ C := hC ⟨y, ⟨hy_nn, hy_b, hy_pos⟩, rfl⟩
  have hdot_nn : 0 ≤ p ⬝ᵥ y := dotProduct_nonneg_of_mem_nonnegOrthant hp hy_nn
  rw [galeObj_def]
  nlinarith

/-- If a convergent sequence in `galePriceDomain u` has uniformly bounded Gale dual values at
some `b > 0`, its limit lies in `galePriceDomain u`. -/
theorem mem_galePriceDomain_of_tendsto {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {b M₀ : ℝ} {qSeq : ℕ → M → ℝ} {qBar : M → ℝ}
    (hb : 0 < b) (hq_dom : ∀ k, qSeq k ∈ galePriceDomain u)
    (hq_bdd : ∀ k, galeDualTerm u (qSeq k) b ≤ M₀)
    (hlim : Tendsto qSeq atTop (𝓝 qBar)) :
    qBar ∈ galePriceDomain u := by
  have hqBar_nn : qBar ∈ nonnegOrthant M := fun j ↦
    ge_of_tendsto' ((continuous_apply j).tendsto qBar |>.comp hlim) fun k ↦ (hq_dom k).1 j
  refine mem_galePriceDomain_iff.mpr ⟨hqBar_nn, b, hb, M₀, ?_⟩
  rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  have hcont_dot : Continuous fun q : M → ℝ ↦ q ⬝ᵥ y := by
    simp only [dotProduct]
    fun_prop
  have hlim_obj : Tendsto (fun k ↦ galeObj u (qSeq k) b y) atTop (𝓝 (galeObj u qBar b y)) := by
    simp only [galeObj_def]
    exact tendsto_const_nhds.sub ((hcont_dot.tendsto qBar).comp hlim)
  refine le_of_tendsto hlim_obj (Eventually.of_forall fun k ↦ ?_)
  have hbdd_k := bddAbove_galeObj_of_mem_galePriceDomain (hq_dom k) hb
  have hle_k : galeObj u (qSeq k) b y ≤ galeDualTerm u (qSeq k) b := by
    rw [galeDualTerm_def]
    exact le_csSup hbdd_k ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  exact le_trans hle_k (hq_bdd k)

/-- The effective Gale price domain `galePriceDomain u` is convex. -/
theorem convex_galePriceDomain {u : (M → ℝ) → ℝ} [IsUtilityFun u] :
    Convex ℝ (galePriceDomain u) := by
  intro q₁ hq₁ q₂ hq₂ a c ha hc hac
  have hnn : a • q₁ + c • q₂ ∈ nonnegOrthant M :=
    convex_nonnegOrthant M hq₁.1 hq₂.1 ha hc hac
  obtain ⟨C₁, hC₁⟩ := bddAbove_galeObj_of_mem_galePriceDomain hq₁ zero_lt_one
  obtain ⟨C₂, hC₂⟩ := bddAbove_galeObj_of_mem_galePriceDomain hq₂ zero_lt_one
  refine mem_galePriceDomain_iff.mpr ⟨hnn, 1, zero_lt_one, a * C₁ + c * C₂, ?_⟩
  rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  have h1 : galeObj u q₁ 1 y ≤ C₁ := hC₁ ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  have h2 : galeObj u q₂ 1 y ≤ C₂ := hC₂ ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  have hid : galeObj u (a • q₁ + c • q₂) 1 y =
      a * galeObj u q₁ 1 y + c * galeObj u q₂ 1 y := by
    simp only [galeObj_def, one_mul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    calc Real.log (u y) - (a * (q₁ ⬝ᵥ y) + c * (q₂ ⬝ᵥ y))
        = (a + c) * Real.log (u y) - (a * (q₁ ⬝ᵥ y) + c * (q₂ ⬝ᵥ y)) := by rw [hac, one_mul]
      _ = a * (Real.log (u y) - q₁ ⬝ᵥ y) + c * (Real.log (u y) - q₂ ⬝ᵥ y) := by ring
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hc)

end PriceDomain

section Attainment

/-- Under sequential demand attainment, the Gale demand set is nonempty for every `q` in
`galePriceDomain u` and every `b > 0`. -/
theorem nonempty_galeDemandSet {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u]
    (hatt : HasSequentialDemandAttainment u) {q : M → ℝ} {b : ℝ}
    (hq : q ∈ galePriceDomain u) (hb : 0 < b) :
    (galeDemandSet u q b).Nonempty := by
  set S : Set ℝ := (galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y}
  obtain ⟨x₀, hx₀_nn, hx₀_pos⟩ := hu.exists_pos
  have hS_ne : S.Nonempty := ⟨galeObj u q b x₀, x₀, ⟨hx₀_nn, hx₀_pos⟩, rfl⟩
  have hS_bdd : BddAbove S := bddAbove_galeObj_of_mem_galePriceDomain hq hb
  set M_sup : ℝ := sSup S
  obtain ⟨r, _, hr_lim, hr_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
  have hr_ex : ∀ k, ∃ y, (y ∈ nonnegOrthant M ∧ 0 < u y) ∧ galeObj u q b y = r k := hr_mem
  choose y hy_prop hy_eq using hr_ex
  have h_adj : ∀ k, ∃ y',
      y' ∈ nonnegOrthant M ∧ 0 < u y' ∧ q ⬝ᵥ y' ≤ b ∧ r k ≤ galeObj u q b y' := by
    intro k
    rw [← hy_eq k]
    exact exists_le_budget_ge_galeObj hb hq.1 (hy_prop k).1 (hy_prop k).2
  choose yBar hyBar_nn hyBar_pos hyBar_b hyBar_ge using h_adj
  have hyBar_le : ∀ k, galeObj u q b (yBar k) ≤ M_sup :=
    fun k ↦ le_csSup hS_bdd ⟨yBar k, ⟨hyBar_nn k, hyBar_pos k⟩, rfl⟩
  have hobj_lim : Tendsto (fun k ↦ galeObj u q b (yBar k)) atTop (𝓝 M_sup) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hr_lim tendsto_const_nhds hyBar_ge hyBar_le
  have hdot_mem : ∀ k, q ⬝ᵥ yBar k ∈ Set.Icc 0 b :=
    fun k ↦ ⟨dotProduct_nonneg_of_mem_nonnegOrthant hq.1 (hyBar_nn k), hyBar_b k⟩
  obtain ⟨b', hb'_mem, φ, hφ_mono, hb'_lim⟩ := isCompact_Icc.tendsto_subseq hdot_mem
  have hlog_lim : Tendsto (fun k ↦ Real.log (u (yBar (φ k)))) atTop (𝓝 ((M_sup + b') / b)) := by
    have hsum : Tendsto (fun k ↦ galeObj u q b (yBar (φ k)) + q ⬝ᵥ yBar (φ k))
        atTop (𝓝 (M_sup + b')) :=
      (hobj_lim.comp hφ_mono.tendsto_atTop).add hb'_lim
    have hmul : Tendsto (fun k ↦ b⁻¹ * (galeObj u q b (yBar (φ k)) + q ⬝ᵥ yBar (φ k)))
        atTop (𝓝 (b⁻¹ * (M_sup + b'))) := hsum.const_mul b⁻¹
    have hcongr : (fun k ↦ b⁻¹ * (galeObj u q b (yBar (φ k)) + q ⬝ᵥ yBar (φ k))) =
        fun k ↦ Real.log (u (yBar (φ k))) := by
      ext k
      simp only [galeObj_def, sub_add_cancel]
      exact inv_mul_cancel_left₀ hb.ne' _
    rw [hcongr, inv_mul_eq_div] at hmul
    exact hmul
  have hu_lim : Tendsto (fun k ↦ u (yBar (φ k))) atTop (𝓝 (Real.exp ((M_sup + b') / b))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hlog_lim
    refine hexp.congr fun k ↦ Real.exp_log (hyBar_pos (φ k))
  obtain ⟨yStar, hyStar_nn, hyStar_u, hyStar_b⟩ :=
    hatt q hq.1 b' hb'_mem.1 (fun k ↦ yBar (φ k)) (fun k ↦ hyBar_nn (φ k))
      (Real.exp ((M_sup + b') / b)) hb'_lim hu_lim
  have hyStar_pos : 0 < u yStar := hyStar_u ▸ Real.exp_pos _
  refine ⟨yStar, mem_galeDemandSet_iff.mpr ⟨hyStar_nn, hyStar_pos, fun z hz_nn hz_pos ↦ ?_⟩⟩
  have hz_le : galeObj u q b z ≤ M_sup := le_csSup hS_bdd ⟨z, ⟨hz_nn, hz_pos⟩, rfl⟩
  have hyStar_obj : M_sup ≤ galeObj u q b yStar := by
    rw [galeObj_def, hyStar_u, Real.log_exp, mul_div_cancel₀ _ hb.ne']
    linarith
  exact le_trans hz_le hyStar_obj

end Attainment

section KKTAndApprox

variable {M : Type*} [Fintype M]

private lemma dotProduct_sub_le_of_kkt {y z q g : M → ℝ} {c : ℝ}
    (hy : y ∈ nonnegOrthant M) (hz : z ∈ nonnegOrthant M)
    (hg_le : ∀ j, g j ≤ q j * c) (hg_eq : ∀ j, 0 < y j → g j = q j * c) :
    g ⬝ᵥ (z - y) ≤ c * (q ⬝ᵥ (z - y)) := by
  have hterm : ∀ j, g j * (z j - y j) ≤ c * (q j * (z j - y j)) := by
    intro j
    rcases eq_or_lt_of_le (hy j) with hy0 | hy_pos
    · rw [← hy0, sub_zero]
      calc g j * z j ≤ (q j * c) * z j := mul_le_mul_of_nonneg_right (hg_le j) (hz j)
        _ = c * (q j * z j) := by ring
    · rw [hg_eq j hy_pos]
      ring_nf
      exact le_rfl
  calc g ⬝ᵥ (z - y)
      = ∑ j, g j * (z j - y j) := rfl
    _ ≤ ∑ j, c * (q j * (z j - y j)) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = c * (q ⬝ᵥ (z - y)) := by rw [← Finset.mul_sum]; rfl

/-- KKT supergradient characterization of `galeDemandSet u q b`: for `b > 0`,
`q ∈ galePriceDomain u`, and `y ∈ nonnegOrthant M`, `y` belongs to `galeDemandSet u q b` if and
only if `0 < u y` and there exists `g ∈ orthantSupergrad u y` with `g j ≤ q j * (u y / b)` for
all `j` and equality whenever `0 < y j`. -/
theorem mem_galeDemandSet_iff_exists_orthantSupergrad {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u]
    {q : M → ℝ} {b : ℝ} {y : M → ℝ}
    (hb : 0 < b) (_hq : q ∈ galePriceDomain u) (hy : y ∈ nonnegOrthant M) :
    y ∈ galeDemandSet u q b ↔
      0 < u y ∧ ∃ g ∈ orthantSupergrad u y,
        (∀ j, g j ≤ q j * (u y / b)) ∧ (∀ j, 0 < y j → g j = q j * (u y / b)) := by
  constructor
  · intro hy_dem
    rcases mem_galeDemandSet_iff.mp hy_dem with ⟨_, huy, hy_max⟩
    refine ⟨huy, fun j ↦ q j * (u y / b), mem_orthantSupergrad_iff.mpr ⟨hy, fun z hz_nn ↦ ?_⟩,
      fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
    let φ : ℝ → ℝ := fun t ↦ Real.log (u y + t * (u z - u y))
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        b * ((φ t - φ 0) / t) ≤ q ⬝ᵥ z - q ⬝ᵥ y := by
      intro t ht
      let w : M → ℝ := (1 - t) • y + t • z
      have hw_nn : w ∈ nonnegOrthant M :=
        convex_nonnegOrthant M hy hz_nn (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hconc : (1 - t) * u y + t * u z ≤ u w := by
        simpa only [smul_eq_mul] using
          hu.concaveOn.2 hy hz_nn (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hlin_eq : u y + t * (u z - u y) = (1 - t) * u y + t * u z := by ring
      have hlin_pos : 0 < u y + t * (u z - u y) := by
        rw [hlin_eq]
        have h1 : 0 < (1 - t) * u y := mul_pos (sub_pos.mpr ht.2) huy
        have h2 : 0 ≤ t * u z := mul_nonneg ht.1.le (hu.nonneg hz_nn)
        linarith
      have hw_pos : 0 < u w := lt_of_lt_of_le hlin_pos (hlin_eq ▸ hconc)
      have hobj_le : galeObj u q b w ≤ galeObj u q b y := hy_max w hw_nn hw_pos
      have hlog_le : φ t ≤ Real.log (u w) := Real.log_le_log hlin_pos (hlin_eq ▸ hconc)
      have hqw : q ⬝ᵥ w = q ⬝ᵥ y + t * (q ⬝ᵥ z - q ⬝ᵥ y) := by
        simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      have hφ0 : φ 0 = Real.log (u y) := by simp [φ]
      have hmul_le : b * (φ t - φ 0) ≤ t * (q ⬝ᵥ z - q ⬝ᵥ y) := by
        rw [galeObj_def, galeObj_def, hqw] at hobj_le
        have hbφ : b * φ t ≤ b * Real.log (u w) := mul_le_mul_of_nonneg_left hlog_le hb.le
        rw [hφ0]
        linarith
      rw [mul_div_assoc', div_le_iff₀ ht.1]
      linarith
    have hlin_deriv : HasDerivAt (fun t : ℝ ↦ u y + t * (u z - u y)) (u z - u y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u z - u y)).const_add (u y)
    have hlog_deriv : HasDerivAt Real.log (u y)⁻¹ (u y + 0 * (u z - u y)) := by
      simpa using Real.hasDerivAt_log huy.ne'
    have hφ_deriv : HasDerivAt φ ((u y)⁻¹ * (u z - u y)) 0 := by
      change HasDerivAt (Real.log ∘ fun t : ℝ ↦ u y + t * (u z - u y)) ((u y)⁻¹ * (u z - u y)) 0
      exact hlog_deriv.comp 0 hlin_deriv
    have htend_slope : Tendsto (fun t ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ))
        (𝓝 ((u z - u y) / u y)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      have h2 : slope φ 0 = fun t ↦ (φ t - φ 0) / t := by
        ext t; simp [slope_def_field]
      rwa [h2, inv_mul_eq_div] at h1
    have htend : Tendsto (fun t ↦ b * ((φ t - φ 0) / t)) (𝓝[>] (0 : ℝ))
        (𝓝 (b * ((u z - u y) / u y))) :=
      htend_slope.const_mul b
    have hdir : b * ((u z - u y) / u y) ≤ q ⬝ᵥ z - q ⬝ᵥ y :=
      le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound)
    have hmul : u z - u y ≤ (u y / b) * (q ⬝ᵥ z - q ⬝ᵥ y) := by
      have hpos : 0 < u y / b := div_pos huy hb
      have h1 := mul_le_mul_of_nonneg_left hdir hpos.le
      have hcancel : (u y / b) * (b * ((u z - u y) / u y)) = u z - u y := by
        field_simp [hb.ne', huy.ne']
      linarith
    have hdot_eq : (fun j ↦ q j * (u y / b)) ⬝ᵥ (z - y) =
        (u y / b) * (q ⬝ᵥ z - q ⬝ᵥ y) := by
      simp only [dotProduct, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  · rintro ⟨huy, g, hg, hg_le, hg_eq⟩
    refine mem_galeDemandSet_iff.mpr ⟨hy, huy, fun z hz_nn hz_pos ↦ ?_⟩
    have hsuper : u z ≤ u y + g ⬝ᵥ (z - y) := hg.2 z hz_nn
    have hkkt : g ⬝ᵥ (z - y) ≤ (u y / b) * (q ⬝ᵥ (z - y)) :=
      dotProduct_sub_le_of_kkt hy hz_nn hg_le hg_eq
    have hdiv : u z / u y ≤ 1 + (q ⬝ᵥ z - q ⬝ᵥ y) / b := by
      rw [dotProduct_sub q z y] at hkkt
      rw [div_le_iff₀ huy]
      calc u z ≤ u y + g ⬝ᵥ (z - y) := hsuper
        _ ≤ u y + (u y / b) * (q ⬝ᵥ z - q ⬝ᵥ y) := by linarith
        _ = (1 + (q ⬝ᵥ z - q ⬝ᵥ y) / b) * u y := by ring
    have hlog : Real.log (u z) - Real.log (u y) ≤ (q ⬝ᵥ z - q ⬝ᵥ y) / b := by
      rw [← Real.log_div hz_pos.ne' huy.ne']
      exact le_trans (Real.log_le_sub_one_of_pos (div_pos hz_pos huy)) (by linarith)
    have hmul := (mul_le_mul_iff_right₀ hb).mpr hlog
    rw [mul_div_cancel₀ (q ⬝ᵥ z - q ⬝ᵥ y) hb.ne'] at hmul
    simp only [galeObj_def]
    linarith

/-- Positive scaling of prices and budget leaves `galeDemandSet` invariant. -/
theorem galeDemandSet_smul_budget (u : (M → ℝ) → ℝ) (q : M → ℝ) {α b : ℝ}
    (hα : 0 < α) (_hb : 0 < b) :
    galeDemandSet u (α • q) (α * b) = galeDemandSet u q b := by
  ext y
  simp only [mem_galeDemandSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun z _ ↦ forall_congr' fun _ ↦ ?_
  have hobj : ∀ w, galeObj u (α • q) (α * b) w = α * galeObj u q b w := fun w ↦ by
    simp only [galeObj_def, smul_dotProduct, smul_eq_mul]
    ring
  rw [hobj z, hobj y, mul_le_mul_iff_right₀ hα]

/-- Any bundle `y ∈ galeDemandSet u q b` achieves at least half the utility of any nonnegative
bundle `x` satisfying `p ⬝ᵥ x ≤ b` whenever `q ≤ p` and `q ∈ galePriceDomain u`. -/
theorem utility_ge_half_of_mem_galeDemandSet_budget {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {p q : M → ℝ} {b : ℝ} {y x : M → ℝ}
    (hb : 0 < b) (hq : q ∈ galePriceDomain u) (hqp : ∀ j, q j ≤ p j)
    (hy : y ∈ galeDemandSet u q b) (hx_nn : x ∈ nonnegOrthant M) (hx_b : p ⬝ᵥ x ≤ b) :
    u x ≤ 2 * u y := by
  obtain ⟨huy, g, hg, hg_le, hg_eq⟩ :=
    (mem_galeDemandSet_iff_exists_orthantSupergrad hb hq hy.1).mp hy
  have hsuper : u x ≤ u y + g ⬝ᵥ (x - y) := hg.2 x hx_nn
  have hkkt : g ⬝ᵥ (x - y) ≤ (u y / b) * (q ⬝ᵥ (x - y)) :=
    dotProduct_sub_le_of_kkt hy.1 hx_nn hg_le hg_eq
  have hqx_le : q ⬝ᵥ x ≤ b :=
    le_trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hqp j) (hx_nn j)) hx_b
  have hqy_nn : 0 ≤ q ⬝ᵥ y := dotProduct_nonneg_of_mem_nonnegOrthant hq.1 hy.1
  have hqxy : q ⬝ᵥ (x - y) ≤ b := by
    rw [dotProduct_sub]
    linarith
  have hmul : (u y / b) * (q ⬝ᵥ (x - y)) ≤ u y := by
    have h1 := mul_le_mul_of_nonneg_left hqxy (div_nonneg huy.le hb.le)
    rwa [div_mul_cancel₀ _ hb.ne'] at h1
  linarith

/-- Any bundle in `galeDemandSet u q b` achieves at least half the utility of any bundle in
`demandSet u p b` whenever `q ≤ p` and `q ∈ galePriceDomain u`. -/
theorem utility_ge_half_of_mem_galeDemandSet_of_mem_demandSet {u : (M → ℝ) → ℝ}
    [IsUtilityFun u] {p q : M → ℝ} {b : ℝ} {y x : M → ℝ}
    (hb : 0 < b) (_hp : p ∈ nonnegOrthant M) (hq : q ∈ galePriceDomain u)
    (hqp : ∀ j, q j ≤ p j) (hy : y ∈ galeDemandSet u q b) (hx : x ∈ demandSet u p b) :
    u x ≤ 2 * u y :=
  utility_ge_half_of_mem_galeDemandSet_budget hb hq hqp hy hx.1 hx.2.1

end KKTAndApprox

end Papers.arxiv_2402_09994
