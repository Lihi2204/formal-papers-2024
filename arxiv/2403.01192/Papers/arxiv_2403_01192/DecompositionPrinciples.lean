module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2403_01192.SeparabilityDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Decomposition Principles (`arXiv:2403.01192v2`, Section II.B)

Formalization of Section II.B (*Problem Decomposition Methods*) of Tian, Chen, Du, Tang, Jin, and
Yen, *"A Composite Decomposition Method for Large-Scale Global Optimization"*
(`arXiv:2403.01192v2`):
1. **Differential Grouping (DG) and Recursive Differential Grouping (RDG)**: global and box-domain
   pairwise DG interaction detection (`exists_group_mem_of_dgCrossResidual_ne_zero`,
   `exists_group_mem_of_dgCrossResidual_ne_zero_on_boxDomain`), unit-vector support predicate
   `IsUnitSupportedIn`, and global and box-domain RDG soundness
   (`exists_group_inter_of_rdg_ineq`, `exists_group_inter_of_rdg_ineq_on_boxDomain`).
2. **Dual Differential Grouping (DDG)**: logarithmic transformation of positive and nonzero
   multiplicative decompositions (`ln_prod_eq_sum_ln_of_pos`,
   `ln_abs_prod_eq_sum_ln_abs_of_ne_zero`),
   even-negative-factor witness (`neg_factors_pos_min_witness`), pairwise DDG interaction detection
   and disjoint-group vanishing (`exists_group_mem_of_ddgCrossResidual_ne_zero`,
   `ddgCrossResidual_eq_zero_of_disjoint_group`), and non-vanishing on `example1Fun`
   (`ddgCrossResidual_example1Fun_ne_zero`).
3. **Minimum Points Shift Principle**: context-and-subset update operator `spliceUpdate`, necessity
   under unique slice minimizers and under `HasCoordMinShiftInvarianceOn`, convex-slice sufficiency
   (`unique_min_spliceUpdate_of_convexOn_of_lt_min`), and a cubic multimodal counterexample
   (`multimodal_local_shift_counterexample`) showing local-minimum invariance does not imply global
   minimum-points-shift invariance without strong separability.

## Main declarations

- `Papers.arxiv_2403_01192.exists_group_mem_of_dgCrossResidual_ne_zero`,
  `exists_group_mem_of_dgCrossResidual_ne_zero_on_boxDomain`, `IsUnitSupportedIn`,
  `exists_group_inter_of_rdg_ineq`, `exists_group_inter_of_rdg_ineq_on_boxDomain`.
- `Papers.arxiv_2403_01192.ln_prod_eq_sum_ln_of_pos`, `ln_abs_prod_eq_sum_ln_abs_of_ne_zero`,
  `neg_factors_pos_min_witness`, `exists_group_mem_of_ddgCrossResidual_ne_zero`,
  `ddgCrossResidual_eq_zero_of_disjoint_group`, `ddgCrossResidual_example1Fun_ne_zero`.
- `Papers.arxiv_2403_01192.spliceUpdate`, `lt_min_spliceUpdate_of_unique_min`,
  `lt_min_spliceUpdate_of_hasCoordMinShiftInvarianceOn`,
  `unique_min_spliceUpdate_of_convexOn_of_lt_min`, `multimodal_local_shift_counterexample`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v2`, Section II.B, lines 358–476):
- Differential Grouping and RDG (lines 370–409): `exists_group_mem_of_dgCrossResidual_ne_zero`,
  `exists_group_mem_of_dgCrossResidual_ne_zero_on_boxDomain`, `IsUnitSupportedIn`,
  `exists_isUnitSupportedIn_of_nonempty`, `exists_group_inter_of_rdg_ineq`,
  `exists_group_inter_of_rdg_ineq_on_boxDomain`.
- Dual Differential Grouping, `\label{equ9}` (lines 410–440):
  `ln_prod_eq_sum_ln_of_pos`, `ln_abs_prod_eq_sum_ln_abs_of_ne_zero`,
  `neg_factors_pos_min_witness`, `exists_group_mem_of_ddgCrossResidual_ne_zero`,
  `ddgCrossResidual_eq_zero_of_disjoint_group`, `ddgCrossResidual_example1Fun_ne_zero`.
- Minimum Points Shift Principle (lines 442–476): `spliceUpdate`,
  `lt_min_spliceUpdate_of_unique_min`, `lt_min_spliceUpdate_of_hasCoordMinShiftInvarianceOn`,
  `unique_min_spliceUpdate_of_convexOn_of_lt_min`, `multimodal_local_shift_counterexample`.

## Formalization Notes

1. **Section II.B DDG sign assumption and `\label{equ8}` wording (lines 411–428)**: a positive
   product minimum does not force individual factors to be positive when an even number of factors
   are negative (`neg_factors_pos_min_witness`), and the `\label{equ8}` inequality certifies
   same-group interaction (`exists_group_mem_of_ddgCrossResidual_ne_zero`) whereas distinct
   multiplicative groups yield equality (`ddgCrossResidual_eq_zero_of_disjoint_group`).
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Differential Grouping, RDG, and Logarithmic DDG -/

section DifferentialGrouping

variable {n k : ℕ}

/-- Global pairwise DG interaction detection on `Fin n → ℝ`: if `f x = ∑ j : Fin k, f_sub j x`
with `DependsOnlyOn (G j) (f_sub j)` and `dgCrossResidual f p q δ a b₁ b₂ x ≠ 0` (`p ≠ q`), then
`p` and `q` belong to a common group `G j`. -/
theorem exists_group_mem_of_dgCrossResidual_ne_zero {G : Fin k → Set (Fin n)}
    {f_sub : Fin k → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hdep : ∀ j, DependsOnlyOn (G j) (f_sub j)) (hf : ∀ x, f x = ∑ j : Fin k, f_sub j x)
    {p q : Fin n} (hpq : p ≠ q) {δ a b₁ b₂ : ℝ} {x : Fin n → ℝ}
    (hNe : dgCrossResidual f p q δ a b₁ b₂ x ≠ 0) : ∃ j : Fin k, p ∈ G j ∧ q ∈ G j := by
  obtain ⟨j, _, hp, hq⟩ := exists_block_mem_of_dgCrossResidual_ne_zero (s := Finset.univ) hf
    (fun j _ _ _ hzw ↦ (dependsOnlyOn_iff.mp (hdep j)) hzw) hpq hNe
  exact ⟨j, hp, hq⟩

/-- Box-domain pairwise DG interaction detection for `IsLSGOAdditivelySeparableOn lb ub G f` when
`a, a + δ ∈ Set.Icc (lb p) (ub p)` and `b₁, b₂ ∈ Set.Icc (lb q) (ub q)`. -/
theorem exists_group_mem_of_dgCrossResidual_ne_zero_on_boxDomain {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} (hf : IsLSGOAdditivelySeparableOn lb ub G f)
    {p q : Fin n} (hpq : p ≠ q) {δ a b₁ b₂ : ℝ} {x : Fin n → ℝ} (hx : x ∈ boxDomain lb ub)
    (ha : a ∈ Set.Icc (lb p) (ub p)) (haδ : a + δ ∈ Set.Icc (lb p) (ub p))
    (hb₁ : b₁ ∈ Set.Icc (lb q) (ub q)) (hb₂ : b₂ ∈ Set.Icc (lb q) (ub q))
    (hNe : dgCrossResidual f p q δ a b₁ b₂ x ≠ 0) : ∃ j : Fin k, p ∈ G j ∧ q ∈ G j := by
  rw [isLSGOAdditivelySeparableOn_def] at hf
  rcases hf with ⟨_, _, f_sub, hdep, hsum⟩
  have hBase (b : ℝ) (hb : b ∈ Set.Icc (lb q) (ub q)) :
      coordReplace (coordReplace x p a) q b ∈ boxDomain lb ub :=
    coordReplace_mem_boxDomain (coordReplace_mem_boxDomain hx p ha) q hb
  have hShiftMem (b : ℝ) (hb : b ∈ Set.Icc (lb q) (ub q)) :
      coordShift (coordReplace (coordReplace x p a) q b) p δ ∈ boxDomain lb ub := by
    rw [coordShift_eq_coordReplace, coordReplace_ne _ _ hpq, coordReplace_same]
    exact coordReplace_mem_boxDomain (hBase b hb) p haδ
  have hEq : dgCrossResidual f p q δ a b₁ b₂ x =
      dgCrossResidual (fun z ↦ ∑ j : Fin k, f_sub j z) p q δ a b₁ b₂ x := by
    simp only [dgCrossResidual_def, coordForwardDiff_def]
    rw [hsum _ (hShiftMem b₁ hb₁), hsum _ (hBase b₁ hb₁),
      hsum _ (hShiftMem b₂ hb₂), hsum _ (hBase b₂ hb₂)]
  exact exists_group_mem_of_dgCrossResidual_ne_zero hdep (fun _ ↦ rfl) hpq (hEq ▸ hNe)

/-- Unit Euclidean vector `u : Fin n → ℝ` supported in coordinate subset `X`: `u` vanishes outside
`X` and satisfies `∑ i, (u i)^2 = 1`. -/
def IsUnitSupportedIn (X : Set (Fin n)) (u : Fin n → ℝ) : Prop :=
  (∀ i ∉ X, u i = 0) ∧ ∑ i : Fin n, (u i) ^ 2 = 1

theorem isUnitSupportedIn_def (X : Set (Fin n)) (u : Fin n → ℝ) :
    IsUnitSupportedIn X u = ((∀ i ∉ X, u i = 0) ∧ ∑ i : Fin n, (u i) ^ 2 = 1) := by rfl

@[simp, grind =] theorem isUnitSupportedIn_iff {X : Set (Fin n)} {u : Fin n → ℝ} :
    IsUnitSupportedIn X u ↔ (∀ i ∉ X, u i = 0) ∧ ∑ i : Fin n, (u i) ^ 2 = 1 := Iff.rfl

/-- Every nonempty subset `X : Set (Fin n)` admits a vector `u` with `IsUnitSupportedIn X u`. -/
theorem exists_isUnitSupportedIn_of_nonempty {X : Set (Fin n)} (hX : X.Nonempty) :
    ∃ u : Fin n → ℝ, IsUnitSupportedIn X u := by
  rcases hX with ⟨i₀, hi₀⟩
  refine ⟨coordReplace 0 i₀ 1, fun i hiX ↦ coordReplace_ne 0 1 fun h ↦ hiX (h ▸ hi₀), ?_⟩
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro j _ hji; simp [coordReplace_ne 0 1 hji]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

/-- Global RDG interaction soundness: if `f x = ∑ j, f_sub j x` with `DependsOnlyOn (G j) (f_sub j)`
has non-vanishing mixed difference along `l₁ • u₁` and `l₂ • u₂` for `IsUnitSupportedIn X₁ u₁`,
`IsUnitSupportedIn X₂ u₂`, and `0 < l₁, l₂`, then some group `G j` intersects both `X₁` and `X₂`. -/
theorem exists_group_inter_of_rdg_ineq {G : Fin k → Set (Fin n)}
    {f_sub : Fin k → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hdep : ∀ j, DependsOnlyOn (G j) (f_sub j)) (hf : ∀ x, f x = ∑ j : Fin k, f_sub j x)
    {X₁ X₂ : Set (Fin n)} {xstar u₁ u₂ : Fin n → ℝ} {l₁ l₂ : ℝ}
    (hu₁ : IsUnitSupportedIn X₁ u₁) (hu₂ : IsUnitSupportedIn X₂ u₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hIneq : f (xstar + l₁ • u₁ + l₂ • u₂) - f (xstar + l₂ • u₂) ≠
      f (xstar + l₁ • u₁) - f xstar) :
    l₁ • u₁ ≠ 0 ∧ l₂ • u₂ ≠ 0 ∧ ∃ j : Fin k, (X₁ ∩ G j).Nonempty ∧ (X₂ ∩ G j).Nonempty := by
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by have hsum := hu₁.2; simp [h0] at hsum
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by have hsum := hu₂.2; simp [h0] at hsum
  have hMixed : rdgMixedDiff f xstar (l₁ • u₁) (l₂ • u₂) ≠ 0 := by
    rw [rdgMixedDiff_def]; exact sub_ne_zero.mpr hIneq
  obtain ⟨j, _, hX₁G, hX₂G⟩ :=
    exists_block_inter_nonempty_of_rdgMixedDiff_ne_zero (s := Finset.univ) hf
      (fun j _ _ _ hzw ↦ (dependsOnlyOn_iff.mp (hdep j)) hzw) hu₁.1 hu₂.1 hMixed
  exact ⟨smul_ne_zero hl₁.ne' hu₁_ne, smul_ne_zero hl₂.ne' hu₂_ne, j, hX₁G, hX₂G⟩

/-- Box-domain RDG interaction soundness for `IsLSGOAdditivelySeparableOn lb ub G f` when all four
perturbed probe points remain in `boxDomain lb ub`. -/
theorem exists_group_inter_of_rdg_ineq_on_boxDomain {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} (hf : IsLSGOAdditivelySeparableOn lb ub G f)
    {X₁ X₂ : Set (Fin n)} {xstar u₁ u₂ : Fin n → ℝ} {l₁ l₂ : ℝ}
    (hx₀ : xstar ∈ boxDomain lb ub) (hx₁ : xstar + l₁ • u₁ ∈ boxDomain lb ub)
    (hx₂ : xstar + l₂ • u₂ ∈ boxDomain lb ub)
    (hx₁₂ : xstar + l₁ • u₁ + l₂ • u₂ ∈ boxDomain lb ub)
    (hu₁ : IsUnitSupportedIn X₁ u₁) (hu₂ : IsUnitSupportedIn X₂ u₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hIneq : f (xstar + l₁ • u₁ + l₂ • u₂) - f (xstar + l₂ • u₂) ≠
      f (xstar + l₁ • u₁) - f xstar) :
    ∃ j : Fin k, (X₁ ∩ G j).Nonempty ∧ (X₂ ∩ G j).Nonempty := by
  rw [isLSGOAdditivelySeparableOn_def] at hf
  rcases hf with ⟨_, _, f_sub, hdep, hsum⟩
  have hIneqSum :
      (∑ j : Fin k, f_sub j (xstar + l₁ • u₁ + l₂ • u₂)) -
        (∑ j : Fin k, f_sub j (xstar + l₂ • u₂)) ≠
      (∑ j : Fin k, f_sub j (xstar + l₁ • u₁)) - (∑ j : Fin k, f_sub j xstar) := by
    rwa [← hsum _ hx₁₂, ← hsum _ hx₂, ← hsum _ hx₁, ← hsum _ hx₀]
  exact (exists_group_inter_of_rdg_ineq hdep (fun _ ↦ rfl) hu₁ hu₂ hl₁ hl₂ hIneqSum).2.2

/-- Logarithmic transformation of a positive multiplicatively separable function into an additively
separable function on `boxDomain lb ub`. -/
theorem ln_prod_eq_sum_ln_of_pos {lb ub : Fin n → ℝ} {G : Fin k → Set (Fin n)}
    {f_sub : Fin k → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hk2 : 2 ≤ k) (hG : IsGroupPartition G) (hdep : ∀ j, DependsOnlyOn (G j) (f_sub j))
    (hpos : ∀ j, ∀ x ∈ boxDomain lb ub, 0 < f_sub j x)
    (hf : ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin k, f_sub j x) :
    (∀ x ∈ boxDomain lb ub, 0 < f x) ∧
      (∀ x ∈ boxDomain lb ub, Real.log (f x) = ∑ j : Fin k, Real.log (f_sub j x)) ∧
      IsLSGOAdditivelySeparableOn lb ub G (fun x ↦ Real.log (f x)) := by
  obtain ⟨hf_pos, hlog_sum⟩ :=
    pos_and_log_eq_sum_of_pos_prod (s := Finset.univ) (fun j _ ↦ hpos j) hf
  refine ⟨hf_pos, hlog_sum, ?_⟩
  rw [isLSGOAdditivelySeparableOn_def]
  exact ⟨hk2, hG, fun j x ↦ Real.log (f_sub j x), fun j ↦ (hdep j).comp Real.log, hlog_sum⟩

/-- Absolute-logarithmic transformation for any nonzero-factor product decomposition on
`boxDomain lb ub`. -/
theorem ln_abs_prod_eq_sum_ln_abs_of_ne_zero {lb ub : Fin n → ℝ} {G : Fin k → Set (Fin n)}
    {f_sub : Fin k → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hk2 : 2 ≤ k) (hG : IsGroupPartition G) (hdep : ∀ j, DependsOnlyOn (G j) (f_sub j))
    (hne : ∀ j, ∀ x ∈ boxDomain lb ub, f_sub j x ≠ 0)
    (hf : ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin k, f_sub j x) :
    (∀ x ∈ boxDomain lb ub, 0 < |f x|) ∧
      (∀ x ∈ boxDomain lb ub, Real.log |f x| = ∑ j : Fin k, Real.log |f_sub j x|) ∧
      IsLSGOAdditivelySeparableOn lb ub G (fun x ↦ Real.log |f x|) :=
  ln_prod_eq_sum_ln_of_pos hk2 hG (fun j ↦ (hdep j).comp abs)
    (fun j x hx ↦ abs_pos.mpr (hne j x hx)) (fun x hx ↦ by rw [hf x hx, Finset.abs_prod])

/-- Two-negative-factor witness: `f₁ x = -(x₀² + 1) < 0` and `f₂ x = -(x₁² + 1) < 0` satisfy
`IsStrictSignMultSeparableOn` and their product `f` has positive minimum `f ![0, 0] = 1`
(`1 ≤ f x`), while negativity of `f_sub j` requires `Real.log |f_sub j x|`. -/
theorem neg_factors_pos_min_witness :
    let lb : Fin 2 → ℝ := ![-1, -1]; let ub : Fin 2 → ℝ := ![1, 1]
    let f_sub : Fin 2 → (Fin 2 → ℝ) → ℝ :=
      ![fun x ↦ -((x 0) ^ 2 + 1), fun x ↦ -((x 1) ^ 2 + 1)]
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ f_sub 0 x * f_sub 1 x
    IsStrictSignMultSeparableOn lb ub (singletonPartition 2) f ∧
      ![0, 0] ∈ boxDomain lb ub ∧ f ![0, 0] = 1 ∧ (∀ x ∈ boxDomain lb ub, 1 ≤ f x) ∧
      (∀ j : Fin 2, ∀ x ∈ boxDomain lb ub, f_sub j x < 0) ∧
      (∀ x ∈ boxDomain lb ub, Real.log |f x| = Real.log |f_sub 0 x| + Real.log |f_sub 1 x|) := by
  intro lb ub f_sub f
  have hdep : ∀ j : Fin 2, DependsOnlyOn (singletonPartition 2 j) (f_sub j) := by
    intro j; rw [dependsOnlyOn_iff]; intro x y hxy; fin_cases j
    · dsimp [f_sub]; rw [hxy 0 (by simp)]
    · dsimp [f_sub]; rw [hxy 1 (by simp)]
  have hneg : ∀ j : Fin 2, ∀ x ∈ boxDomain lb ub, f_sub j x < 0 := by
    intro j x _; fin_cases j <;> dsimp [f_sub] <;> linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hprod : ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin 2, f_sub j x :=
    fun _ _ ↦ by simp [f, Fin.prod_univ_two]
  have h0Mem : ![0, 0] ∈ boxDomain lb ub := by
    rw [mem_boxDomain_iff]; intro i; fin_cases i <;> norm_num [lb, ub]
  have hAbs := (ln_abs_prod_eq_sum_ln_abs_of_ne_zero (by decide)
    (isGroupPartition_singletonPartition 2)
    hdep (fun j x hx ↦ (hneg j x hx).ne) hprod).2.1
  have hMult : IsStrictSignMultSeparableOn lb ub (singletonPartition 2) f := by
    rw [isStrictSignMultSeparableOn_def]
    exact ⟨isGroupPartition_singletonPartition 2, f_sub, hdep, fun j ↦ Or.inr (hneg j), hprod⟩
  refine ⟨hMult, h0Mem, by norm_num [f, f_sub], fun x _ ↦ ?_, hneg,
    fun x hx ↦ by simpa [Fin.sum_univ_two] using hAbs x hx⟩
  dsimp [f, f_sub]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))]

/-- Pairwise DDG interaction detection: if `ddgCrossResidual f p q δ a b₁ b₂ x ≠ 0` (`p ≠ q`) for a
positive product decomposition across `G`, then `p` and `q` belong to a common group `G j`. -/
theorem exists_group_mem_of_ddgCrossResidual_ne_zero {G : Fin k → Set (Fin n)}
    {f_sub : Fin k → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hdep : ∀ j, DependsOnlyOn (G j) (f_sub j)) (hpos : ∀ j, ∀ x, 0 < f_sub j x)
    (hf : ∀ x, f x = ∏ j : Fin k, f_sub j x) {p q : Fin n} (hpq : p ≠ q) {δ a b₁ b₂ : ℝ}
    {x : Fin n → ℝ} (hNe : ddgCrossResidual f p q δ a b₁ b₂ x ≠ 0) :
    ∃ j : Fin k, p ∈ G j ∧ q ∈ G j := by
  obtain ⟨j, _, hp, hq⟩ := exists_block_mem_of_ddgCrossResidual_ne_zero (s := Finset.univ) hf
    (fun j _ ↦ hpos j) (fun j _ _ _ hzw ↦ (dependsOnlyOn_iff.mp (hdep j)) hzw) hpq hNe
  exact ⟨j, hp, hq⟩

/-- Converse DDG vanishing when `p ∈ G j₀` and `q ∉ G j₀` lie in distinct multiplicative groups. -/
theorem ddgCrossResidual_eq_zero_of_disjoint_group {G : Fin k → Set (Fin n)}
    {f_sub : Fin k → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hG : IsGroupPartition G) (hdep : ∀ j, DependsOnlyOn (G j) (f_sub j))
    (hpos : ∀ j, ∀ x, 0 < f_sub j x) (hf : ∀ x, f x = ∏ j : Fin k, f_sub j x)
    {j₀ : Fin k} {p q : Fin n} (hp : p ∈ G j₀) (hq : q ∉ G j₀) (δ a b₁ b₂ : ℝ) (x : Fin n → ℝ) :
    ddgCrossResidual f p q δ a b₁ b₂ x = 0 :=
  ddgCrossResidual_eq_zero_of_pairwiseDisjoint (s := Finset.univ)
    (by simpa using hG.pairwiseDisjoint_univ) hf (fun j _ ↦ hpos j)
    (fun j _ _ _ hzw ↦ (dependsOnlyOn_iff.mp (hdep j)) hzw) (Finset.mem_univ j₀)
    hp hq δ a b₁ b₂ x

private lemma eval_example1_fin_three (a b : ℝ) :
    let z : Fin 3 → ℝ := coordReplace (coordReplace ![1, 0, 0] 1 a) 2 b
    z 0 + ((z 1) ^ 2 + 1) * ((z 2) ^ 2 + 1) = 1 + (a ^ 2 + 1) * (b ^ 2 + 1) := by
  intro z
  have h0 : z 0 = 1 := by
    dsimp [z]; rw [coordReplace_ne _ _ (by decide), coordReplace_ne _ _ (by decide)]; rfl
  have h1 : z 1 = a := by dsimp [z]; rw [coordReplace_ne _ _ (by decide), coordReplace_same]
  have h2 : z 2 = b := coordReplace_same _ _ _
  rw [h0, h1, h2]

/-- Limitation of DDG on mixed additive-multiplicative objectives: `example1Fun` is strictly
positive on `boxDomain ![1, -2, -2] ![2, 2, 2]` and `ddgCrossResidual` vanishes on `example1Sub2`,
yet `ddgCrossResidual example1Fun 1 2 1 0 1 0 ![1, 0, 0] = Real.log (10 / 9) ≠ 0`. -/
theorem ddgCrossResidual_example1Fun_ne_zero :
    (∀ x ∈ boxDomain (![1, -2, -2] : Fin 3 → ℝ) ![2, 2, 2], 0 < example1Fun x) ∧
      ddgCrossResidual example1Sub2 1 2 1 0 1 0 ![1, 0, 0] = 0 ∧
      ddgCrossResidual example1Fun 1 2 1 0 1 0 ![1, 0, 0] = Real.log (10 / 9) ∧
      ddgCrossResidual example1Fun 1 2 1 0 1 0 ![1, 0, 0] ≠ 0 := by
  have hBoxPos : ∀ x ∈ boxDomain (![1, -2, -2] : Fin 3 → ℝ) ![2, 2, 2], 0 < example1Fun x := by
    intro x hx; have hx0 : 1 ≤ x 0 := by simpa using (mem_boxDomain_iff.mp hx 0).1
    have hmul : 0 < ((x 1) ^ 2 + 1) * ((x 2) ^ 2 + 1) := by positivity
    simp only [example1Fun_apply]; linarith
  have hSub2 :
      ddgCrossResidual example1Sub2 1 2 1 0 1 0 ![1, 0, 0] = 0 := by
    let fk : Fin 2 → (Fin 3 → ℝ) → ℝ := ![fun z ↦ (z 1) ^ 2 + 1, fun z ↦ (z 2) ^ 2 + 1]
    let B : Fin 2 → Set (Fin 3) := ![({1} : Set (Fin 3)), ({2} : Set (Fin 3))]
    refine ddgCrossResidual_eq_zero_of_forall_not_mem_both
      (s := Finset.univ) (B := B) (fk := fk)
      (fun z ↦ by simp [Fin.prod_univ_two, fk])
      (fun k _ z ↦ by fin_cases k <;> dsimp [fk] <;> positivity)
      (fun k _ z w hzw ↦ by
        fin_cases k
        · dsimp [fk]; rw [hzw 1 (by simp [B])]
        · dsimp [fk]; rw [hzw 2 (by simp [B])])
      (by decide)
      (fun k _ hBoth ↦ by fin_cases k <;> simp [B] at hBoth)
      1 0 1 0 ![1, 0, 0]
  have hShift (b : ℝ) :
      coordShift (coordReplace (coordReplace (![1, 0, 0] : Fin 3 → ℝ) 1 0) 2 b) 1 1 =
        coordReplace (coordReplace ![1, 0, 0] 1 1) 2 b := by
    rw [coordShift_coordReplace_ne (coordReplace (![1, 0, 0] : Fin 3 → ℝ) 1 0)
      (by decide : (1 : Fin 3) ≠ 2) b 1, coordShift_coordReplace_same, zero_add]
  have hVal : ddgCrossResidual example1Fun 1 2 1 0 1 0 ![1, 0, 0] = Real.log (10 / 9) := by
    rw [ddgCrossResidual_def, logForwardDiff_def, logForwardDiff_def, hShift 1, hShift 0]
    simp only [example1Fun_apply]
    rw [eval_example1_fin_three 1 1, eval_example1_fin_three 0 1,
      eval_example1_fin_three 1 0, eval_example1_fin_three 0 0]
    norm_num [Real.log_div]
    rw [show (10 : ℝ) = 5 * 2 by norm_num, show (9 : ℝ) = 3 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hPos : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨hBoxPos, hSub2, hVal, hVal ▸ hPos.ne'⟩

end DifferentialGrouping

/-! ### 2. Minimum Points Shift Principle -/

section MinimumPointsShiftPrinciple

variable {n : ℕ}

/-- Context-vector coordinate-and-subset update `cv |← (v, X)`, splicing `y` onto `X` over `cv` and
setting coordinate `i` to `v`. -/
noncomputable def spliceUpdate (cv : Fin n → ℝ) (i : Fin n) (v : ℝ) (X : Set (Fin n))
    (y : Fin n → ℝ) : Fin n → ℝ := coordReplace (coordSplice X cv y) i v

theorem spliceUpdate_def (cv : Fin n → ℝ) (i : Fin n) (v : ℝ) (X : Set (Fin n)) (y : Fin n → ℝ) :
    spliceUpdate cv i v X y = coordReplace (coordSplice X cv y) i v := by rfl

@[simp, grind =] theorem spliceUpdate_same (cv : Fin n → ℝ) (i : Fin n) (v : ℝ)
    (X : Set (Fin n)) (y : Fin n → ℝ) : spliceUpdate cv i v X y i = v := by
  rw [spliceUpdate_def, coordReplace_same]

@[simp, grind =] theorem spliceUpdate_of_mem (cv : Fin n → ℝ) {i j : Fin n} (v : ℝ)
    {X : Set (Fin n)} (y : Fin n → ℝ) (hji : j ≠ i) (hjX : j ∈ X) :
    spliceUpdate cv i v X y j = y j := by
  rw [spliceUpdate_def, coordReplace_ne _ _ hji, coordSplice_of_mem _ _ hjX]

@[simp, grind =] theorem spliceUpdate_of_notMem (cv : Fin n → ℝ) {i j : Fin n} (v : ℝ)
    {X : Set (Fin n)} (y : Fin n → ℝ) (hji : j ≠ i) (hjX : j ∉ X) :
    spliceUpdate cv i v X y j = cv j := by
  rw [spliceUpdate_def, coordReplace_ne _ _ hji, coordSplice_of_notMem _ _ hjX]

/-- `spliceUpdate cv i v X y` remains inside `boxDomain lb ub` when `cv`, `y`, and `v` are
feasible. -/
theorem spliceUpdate_mem_boxDomain {lb ub cv y : Fin n → ℝ} {i : Fin n} {v : ℝ} (X : Set (Fin n))
    (hcv : cv ∈ boxDomain lb ub) (hy : y ∈ boxDomain lb ub) (hv : v ∈ Set.Icc (lb i) (ub i)) :
    spliceUpdate cv i v X y ∈ boxDomain lb ub :=
  coordReplace_mem_boxDomain (coordSplice_mem_boxDomain X hcv hy) i hv

/-- Necessity of strict two-sided perturbation increase under unique coordinate optimality
independent of `X` (`i ∉ X`). -/
theorem lt_min_spliceUpdate_of_unique_min {lb ub cv : Fin n → ℝ} {i : Fin n} {X : Set (Fin n)}
    (hiX : i ∉ X) {xstar : ℝ} {f : (Fin n → ℝ) → ℝ}
    (huniq : ∀ y ∈ boxDomain lb ub, ∀ v ∈ Set.Icc (lb i) (ub i), v ≠ xstar →
      f (spliceUpdate cv i xstar X y) < f (spliceUpdate cv i v X y))
    {y : Fin n → ℝ} (hy : y ∈ boxDomain lb ub) {δ : ℝ} (hδ : 0 < δ)
    (hsub : xstar - δ ∈ Set.Icc (lb i) (ub i)) (hadd : xstar + δ ∈ Set.Icc (lb i) (ub i)) :
    coordSplice X cv y i = cv i ∧ f (spliceUpdate cv i xstar X y) <
      min (f (spliceUpdate cv i (xstar - δ) X y)) (f (spliceUpdate cv i (xstar + δ) X y)) :=
  ⟨coordSplice_of_notMem cv y hiX,
    lt_min (huniq y hy (xstar - δ) hsub (by linarith))
      (huniq y hy (xstar + δ) hadd (by linarith))⟩

private lemma isMinOn_singleton_boxDomain_iff {lb ub c x : Fin n → ℝ} (hc : c ∈ boxDomain lb ub)
    {i : Fin n} {f : (Fin n → ℝ) → ℝ} :
    IsMinOn (fun w ↦ f (coordSplice {i} c w)) (boxDomain lb ub) x ↔
      ∀ a ∈ Set.Icc (lb i) (ub i), f (coordReplace c i (x i)) ≤ f (coordReplace c i a) := by
  have hc' : c ∈ Set.pi Set.univ (fun j ↦ Set.Icc (lb j) (ub j)) := by rwa [← boxDomain_def]
  rw [boxDomain_def, isMinOn_coordSplice_singleton_pi_iff hc', isMinOn_iff]
  simp only [coordReplace_def]

/-- Derivation of strict two-sided perturbation increase from `HasCoordMinShiftInvarianceOn` and a
unique minimizer `xstar` along coordinate `i` at the single context vector `cv`. -/
theorem lt_min_spliceUpdate_of_hasCoordMinShiftInvarianceOn {lb ub cv : Fin n → ℝ} {i : Fin n}
    (X : Set (Fin n)) {xstar : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hshift : HasCoordMinShiftInvarianceOn (boxDomain lb ub) i f)
    (hcv : cv ∈ boxDomain lb ub) (hxstar : xstar ∈ Set.Icc (lb i) (ub i))
    (huniq_cv : ∀ v ∈ Set.Icc (lb i) (ub i), v ≠ xstar →
      f (coordReplace cv i xstar) < f (coordReplace cv i v))
    {y : Fin n → ℝ} (hy : y ∈ boxDomain lb ub) {δ : ℝ} (hδ : 0 < δ)
    (hsub : xstar - δ ∈ Set.Icc (lb i) (ub i)) (hadd : xstar + δ ∈ Set.Icc (lb i) (ub i)) :
    f (spliceUpdate cv i xstar X y) <
      min (f (spliceUpdate cv i (xstar - δ) X y)) (f (spliceUpdate cv i (xstar + δ) X y)) := by
  have huniq_all : ∀ z ∈ boxDomain lb ub, ∀ v ∈ Set.Icc (lb i) (ub i), v ≠ xstar →
      f (spliceUpdate cv i xstar X z) < f (spliceUpdate cv i v X z) := by
    intro z hz v hv hvNe
    let c₂ := coordSplice X cv z
    have hc₂ : c₂ ∈ boxDomain lb ub := coordSplice_mem_boxDomain X hcv hz
    have hMin_cv : IsMinOn (fun w ↦ f (coordSplice {i} cv w)) (boxDomain lb ub)
        (coordReplace cv i xstar) := by
      rw [isMinOn_singleton_boxDomain_iff hcv, coordReplace_same]
      intro a ha; by_cases haEq : a = xstar
      · subst haEq; exact le_rfl
      · exact (huniq_cv a ha haEq).le
    have hMin_c₂ := ((hasCoordMinShiftInvarianceOn_iff.mp hshift) hcv hc₂
      (coordReplace_mem_boxDomain hcv i hxstar)).mp hMin_cv
    rw [isMinOn_singleton_boxDomain_iff hc₂, coordReplace_same] at hMin_c₂
    refine lt_of_le_of_ne (hMin_c₂ v hv) fun hEq ↦ hvNe ?_
    have hvMin_c₂ : IsMinOn (fun w ↦ f (coordSplice {i} c₂ w)) (boxDomain lb ub)
        (coordReplace c₂ i v) := by
      rw [isMinOn_singleton_boxDomain_iff hc₂, coordReplace_same]
      intro a ha; exact hEq.symm.trans_le (hMin_c₂ a ha)
    have hvMin_cv := ((hasCoordMinShiftInvarianceOn_iff.mp hshift) hc₂ hcv
      (coordReplace_mem_boxDomain hc₂ i hv)).mp hvMin_c₂
    rw [isMinOn_singleton_boxDomain_iff hcv, coordReplace_same] at hvMin_cv
    by_contra hne; exact (huniq_cv v hv hne).not_ge (hvMin_cv xstar hxstar)
  exact lt_min (huniq_all y hy (xstar - δ) hsub (by linarith))
    (huniq_all y hy (xstar + δ) hadd (by linarith))

private lemma lt_of_convexOn_secant {s : Set ℝ} {φ : ℝ → ℝ} (hconv : ConvexOn ℝ s φ)
    {xstar t w : ℝ} (hx : xstar ∈ s) (ht : t ∈ s) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcomb : (1 - θ) • xstar + θ • t = w) (hw : φ xstar < φ w) : φ xstar < φ t := by
  have hle : φ ((1 - θ) • xstar + θ • t) ≤ (1 - θ) • φ xstar + θ • φ t :=
    hconv.2 hx ht (sub_nonneg.mpr hθ1.le) hθ0.le (sub_add_cancel 1 θ)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
  exact sub_pos.mp (pos_of_mul_pos_right (by linarith : 0 < θ * (φ t - φ xstar)) hθ0.le)

/-- Convex-slice sufficiency of local two-sided perturbation increase: if every slice
`t ↦ f (spliceUpdate cv i t X y)` is convex on `Set.Icc (lb i) (ub i)`,
`xstar ∈ Set.Ioo (lb i) (ub i)`, and arbitrarily small two-sided perturbations strictly increase
`f`, then `xstar` uniquely minimizes every slice (giving `HasCoordMinShiftInvarianceOn` when
`X = Set.univ`). -/
theorem unique_min_spliceUpdate_of_convexOn_of_lt_min {lb ub cv : Fin n → ℝ} {i : Fin n}
    (X : Set (Fin n)) {xstar : ℝ} (hxstar : xstar ∈ Set.Ioo (lb i) (ub i)) {f : (Fin n → ℝ) → ℝ}
    (hconv : ∀ y ∈ boxDomain lb ub,
      ConvexOn ℝ (Set.Icc (lb i) (ub i)) (fun t ↦ f (spliceUpdate cv i t X y)))
    (heq9 : ∀ y ∈ boxDomain lb ub, ∀ ε > 0, ∃ δ ∈ Set.Ioo 0 ε,
      f (spliceUpdate cv i xstar X y) <
        min (f (spliceUpdate cv i (xstar - δ) X y)) (f (spliceUpdate cv i (xstar + δ) X y))) :
    (∀ y ∈ boxDomain lb ub, ∀ t ∈ Set.Icc (lb i) (ub i), t ≠ xstar →
      f (spliceUpdate cv i xstar X y) < f (spliceUpdate cv i t X y)) ∧
      (X = Set.univ → HasCoordMinShiftInvarianceOn (boxDomain lb ub) i f) := by
  have hxstarIcc : xstar ∈ Set.Icc (lb i) (ub i) := Set.Ioo_subset_Icc_self hxstar
  have hUniq : ∀ y ∈ boxDomain lb ub, ∀ t ∈ Set.Icc (lb i) (ub i), t ≠ xstar →
      f (spliceUpdate cv i xstar X y) < f (spliceUpdate cv i t X y) := by
    intro y hy t ht htNe; rcases lt_or_gt_of_ne htNe with hlt | hgt
    · obtain ⟨δ, ⟨hδ0, hδlt⟩, hltMin⟩ := heq9 y hy (xstar - t) (sub_pos.mpr hlt)
      have hxt : 0 < xstar - t := sub_pos.mpr hlt
      exact lt_of_convexOn_secant (hconv y hy) hxstarIcc ht (div_pos hδ0 hxt)
        ((div_lt_one hxt).mpr hδlt) (by simp only [smul_eq_mul]; field_simp; ring)
        (lt_min_iff.mp hltMin).1
    · obtain ⟨δ, ⟨hδ0, hδlt⟩, hltMin⟩ := heq9 y hy (t - xstar) (sub_pos.mpr hgt)
      have htx : 0 < t - xstar := sub_pos.mpr hgt
      exact lt_of_convexOn_secant (hconv y hy) hxstarIcc ht (div_pos hδ0 htx)
        ((div_lt_one htx).mpr hδlt) (by simp only [smul_eq_mul]; field_simp; ring)
        (lt_min_iff.mp hltMin).2
  refine ⟨hUniq, fun hXUniv ↦ ?_⟩; subst hXUniv
  have hChar : ∀ c ∈ boxDomain lb ub, ∀ x ∈ boxDomain lb ub,
      (IsMinOn (fun z ↦ f (coordSplice {i} c z)) (boxDomain lb ub) x ↔ x i = xstar) := by
    intro c hc x hx; rw [isMinOn_singleton_boxDomain_iff hc]
    refine ⟨fun hMin ↦ ?_, fun hEq a ha ↦ ?_⟩
    · by_contra hne; have hlt := hUniq c hc (x i) (mem_boxDomain_iff.mp hx i) hne
      simp only [spliceUpdate_def, coordSplice_univ] at hlt
      exact hlt.not_ge (hMin xstar hxstarIcc)
    · rw [hEq]; by_cases haEq : a = xstar
      · rw [haEq]
      · have hlt := hUniq c hc a ha haEq
        simp only [spliceUpdate_def, coordSplice_univ] at hlt; exact hlt.le
  rw [hasCoordMinShiftInvarianceOn_iff]; intro c₁ c₂ x hc₁ hc₂ hx
  rw [hChar c₁ hc₁ x hx, hChar c₂ hc₂ x hx]

/-- Multimodal counterexample for local-minimum substitution: for
`f x = (x 0)^2 * (4 - 2 * x 0 - x 1)` on `[-1, 2]²`, `xstar = 0` is a strict local minimizer along
coordinate `0` for every context in the box (`δ ∈ (0, 1/2)`) and globally minimizes coordinate `0`
at `cv = ![0, -1]`, yet the global coordinate-`0` minimizer shifts to `2` at `![0, 2]`. -/
theorem multimodal_local_shift_counterexample :
    let lb : Fin 2 → ℝ := ![-1, -1]; let ub : Fin 2 → ℝ := ![2, 2]; let cv : Fin 2 → ℝ := ![0, -1]
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 * (4 - 2 * x 0 - x 1)
    (0 : ℝ) ∈ Set.Ioo (lb 0) (ub 0) ∧ cv ∈ boxDomain lb ub ∧
      (∀ y ∈ boxDomain lb ub, ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        f (spliceUpdate cv 0 0 Set.univ y) <
          min (f (spliceUpdate cv 0 (-δ) Set.univ y)) (f (spliceUpdate cv 0 δ Set.univ y))) ∧
      IsMinOn (fun z ↦ f (coordSplice {0} cv z)) (boxDomain lb ub) cv ∧
      ¬ HasCoordMinShiftInvarianceOn (boxDomain lb ub) 0 f := by
  intro lb ub cv f
  have hcv : cv ∈ boxDomain lb ub :=
    mem_boxDomain_iff.mpr fun i ↦ by fin_cases i <;> norm_num [cv, lb, ub]
  have hc₂ : (![0, 2] : Fin 2 → ℝ) ∈ boxDomain lb ub :=
    mem_boxDomain_iff.mpr fun i ↦ by fin_cases i <;> norm_num [lb, ub]
  have hLocal : ∀ y ∈ boxDomain lb ub, ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      f (spliceUpdate cv 0 0 Set.univ y) <
        min (f (spliceUpdate cv 0 (-δ) Set.univ y)) (f (spliceUpdate cv 0 δ Set.univ y)) := by
    intro y hy δ ⟨hδ0, hδHalf⟩
    have hy1 : y 1 ≤ 2 := by simpa [ub] using (mem_boxDomain_iff.mp hy 1).2
    have hEval (t : ℝ) : f (spliceUpdate cv 0 t Set.univ y) = t ^ 2 * (4 - 2 * t - y 1) := by
      simp [f]
    rw [hEval 0, hEval (-δ), hEval δ]
    exact lt_min (by nlinarith [sq_pos_of_pos hδ0]) (by nlinarith [sq_pos_of_pos hδ0])
  have hMin_cv : IsMinOn (fun z ↦ f (coordSplice {0} cv z)) (boxDomain lb ub) cv := fun z hz ↦ by
    have hz0 : z 0 ≤ 2 := by simpa [ub] using (mem_boxDomain_iff.mp hz 0).2
    change f (coordSplice {0} cv cv) ≤ f (coordSplice {0} cv z)
    simp only [coordSplice_self, f, cv, Matrix.cons_val_zero, Matrix.cons_val_one,
      coordSplice_of_mem _ _ (Set.mem_singleton (0 : Fin 2)),
      coordSplice_of_notMem _ _ (by decide : (1 : Fin 2) ∉ ({0} : Set (Fin 2)))]
    nlinarith [sq_nonneg (z 0)]
  have hcv' : cv ∈ Set.pi Set.univ (fun i ↦ Set.Icc (lb i) (ub i)) := by
    rwa [← boxDomain_def]
  have hc₂' : (![0, 2] : Fin 2 → ℝ) ∈ Set.pi Set.univ (fun i ↦ Set.Icc (lb i) (ub i)) := by
    rwa [← boxDomain_def]
  have hMin_cv' : IsMinOn (fun z ↦ f (coordSplice {0} cv z))
      (Set.pi Set.univ fun i ↦ Set.Icc (lb i) (ub i)) cv := by
    rwa [← boxDomain_def]
  refine ⟨by norm_num [lb, ub], hcv, hLocal, hMin_cv, ?_⟩
  rw [boxDomain_def]
  exact not_hasCoordMinShiftInvarianceOn_of_lt_update hcv' hc₂' hcv' (a := (2 : ℝ))
    (by norm_num [lb, ub]) hMin_cv' (by norm_num [f, cv, Function.update])

end MinimumPointsShiftPrinciple

end Papers.arxiv_2403_01192
