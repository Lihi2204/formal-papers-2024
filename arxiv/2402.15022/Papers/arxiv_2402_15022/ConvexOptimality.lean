module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.ModelConvexity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2402_15022.ModelCalculus

/-!
# Convex Optimality Conditions and Subproblem Lagrangian Duality for MTA

Formalizes the convex rate constants, convexity of the primal and moving Taylor subproblem
feasible sets, Slater Karush–Kuhn–Tucker optimality and global Lagrangian minimization for the
convex regularized Taylor subproblem, and primal optimal attainment with first-order variational
inequality on the convex feasible set for Yassine Nabou and Ion Necoara, *Moving higher-order
Taylor approximations method for smooth constrained minimization problems* (`arXiv:2402.15022`,
`ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.mtaConvexD1`, `Papers.arxiv_2402_15022.mtaConvexD2`
- `Papers.arxiv_2402_15022.convex_feasibleSet_of_convexOn`,
  `Papers.arxiv_2402_15022.convex_mtaSubproblemFeasibleSet_of_convexOn`
- `Papers.arxiv_2402_15022.exists_subproblem_kkt_and_lagrangian_min_of_convex`
- `Papers.arxiv_2402_15022.exists_first_order_of_convex_minimizer`,
  `Papers.arxiv_2402_15022.exists_optimal_and_first_order_of_convex`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 5 (`\label{sec:cvx}`, lines 956–972): `mtaConvexD1`, `mtaConvexD2`,
  `convex_feasibleSet_of_convexOn`, `convex_mtaSubproblemFeasibleSet_of_convexOn`,
  `exists_subproblem_kkt_and_lagrangian_min_of_convex`, `exists_first_order_of_convex_minimizer`,
  `exists_optimal_and_first_order_of_convex`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Convex Rate Constants and Feasible-Set Convexity -/

section ConstantsAndConvexSets

/-- Convex objective residual constant `(M_p + L_p) / (p + 1)!`. -/
noncomputable def mtaConvexD1 (p : ℕ) (L_p M_p : ℝ) : ℝ :=
  (M_p + L_p) / ((p + 1).factorial : ℝ)

theorem mtaConvexD1_def (p : ℕ) (L_p M_p : ℝ) :
    mtaConvexD1 p L_p M_p = (M_p + L_p) / ((p + 1).factorial : ℝ) := by rfl

@[simp, grind =]
theorem mtaConvexD1_apply (p : ℕ) (L_p M_p : ℝ) :
    mtaConvexD1 p L_p M_p = (M_p + L_p) / ((p + 1).factorial : ℝ) := by rfl

/-- Nonnegativity of `mtaConvexD1` for nonnegative `L_p` and `M_p`. -/
theorem mtaConvexD1_nonneg {p : ℕ} {L_p M_p : ℝ} (hLp : 0 ≤ L_p) (hMp : 0 ≤ M_p) :
    0 ≤ mtaConvexD1 p L_p M_p :=
  div_nonneg (add_nonneg hMp hLp) (Nat.cast_nonneg _)

/-- Convex constraint residual constant `(M + ∑ i, C_u * (M_q i + L_q i)) / (q + 1)!`. -/
noncomputable def mtaConvexD2 {m : ℕ} (q : ℕ) (M C_u : ℝ) (L_q M_q : Fin m → ℝ) : ℝ :=
  (M + ∑ i : Fin m, C_u * (M_q i + L_q i)) / ((q + 1).factorial : ℝ)

theorem mtaConvexD2_def {m : ℕ} (q : ℕ) (M C_u : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaConvexD2 q M C_u L_q M_q =
      (M + ∑ i : Fin m, C_u * (M_q i + L_q i)) / ((q + 1).factorial : ℝ) := by rfl

@[simp, grind =]
theorem mtaConvexD2_apply {m : ℕ} (q : ℕ) (M C_u : ℝ) (L_q M_q : Fin m → ℝ) :
    mtaConvexD2 q M C_u L_q M_q =
      (M + ∑ i : Fin m, C_u * (M_q i + L_q i)) / ((q + 1).factorial : ℝ) := by rfl

/-- Nonnegativity of `mtaConvexD2` under nonnegative regularization and multiplier bounds. -/
theorem mtaConvexD2_nonneg {m : ℕ} {q : ℕ} {M C_u : ℝ} {L_q M_q : Fin m → ℝ}
    (hM : 0 ≤ M) (hCu : 0 ≤ C_u) (hLq : ∀ i, 0 ≤ L_q i) (hMq : ∀ i, 0 ≤ M_q i) :
    0 ≤ mtaConvexD2 q M C_u L_q M_q := by
  rw [mtaConvexD2_def]
  refine div_nonneg (add_nonneg hM (Finset.sum_nonneg fun i _ ↦ ?_)) (Nat.cast_nonneg _)
  exact mul_nonneg hCu (add_nonneg (hMq i) (hLq i))

/-- If every constraint `F i` is convex on `Set.univ`, then `feasibleSet F` is convex. -/
theorem convex_feasibleSet_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {F : Fin m → E → ℝ} (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i)) :
    Convex ℝ (feasibleSet F) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSet_iff] at hx hy ⊢
  intro i
  have hconv := (hF_conv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have haF : a * F i x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hx i)
  have hbF : b * F i y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hy i)
  simp only [smul_eq_mul] at hconv
  linarith

/-- If every `F i` is convex and `C^q` (`q ≥ 1`) with `L_q i`-Lipschitz `q`-th derivative and
`(q : ℝ) * L_q i ≤ M_q i`, then `mtaSubproblemFeasibleSet F q M_q x` is convex. -/
theorem convex_mtaSubproblemFeasibleSet_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {F : Fin m → E → ℝ} {q : ℕ} (hq : 1 ≤ q)
    {L_q M_q : Fin m → ℝ} (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hF_cd : ∀ i, ContDiff ℝ q (F i))
    (hF_lip : ∀ i, Optimization.HasLipschitzIteratedFDeriv (F i) q (L_q i))
    (hMq : ∀ i, (q : ℝ) * L_q i ≤ M_q i) (x : E) :
    Convex ℝ (mtaSubproblemFeasibleSet F q M_q x) := by
  have hmod : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ mtaConModel (F i) q (M_q i) y x) := fun i ↦
    convexOn_mtaConModel_of_convexOn hq (hF_conv i) (hF_cd i) (hF_lip i) (hMq i) x
  simpa [feasibleSet_def, mtaSubproblemFeasibleSet_def] using convex_feasibleSet_of_convexOn hmod

end ConstantsAndConvexSets

/-! ### 2. Convex Subproblem Slater KKT and Primal First-Order Optimality -/

section SubproblemSlaterAndPrimalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma convex_combo_strict_lt {a b u₁ v₁ u₂ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : u₁ < v₁) (h2 : u₂ < v₂) :
    a * u₁ + b * u₂ < a * v₁ + b * v₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp [h2]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha_pos)
      (mul_le_mul_of_nonneg_left h2.le hb)

private lemma dir_deriv_ge_sub_of_min_on_convex {φ h : E → ℝ} {S : Set E} {x₀ g : E}
    (hS : Convex ℝ S) (hx₀ : x₀ ∈ S) (hφ : HasGradientAt φ g x₀)
    (hh : ConvexOn ℝ Set.univ h)
    (hmin : ∀ y ∈ S, φ x₀ + h x₀ ≤ φ y + h y) :
    ∀ y ∈ S, h x₀ - h y ≤ ⟪g, y - x₀⟫ := by
  intro y hy
  have hd_pt : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) (y - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
  have hφ0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ E g) (x₀ + (0 : ℝ) • (y - x₀)) := by
    simpa using hφ.hasFDerivAt
  have hslope := (hφ0.comp_hasDerivAt 0 hd_pt).tendsto_slope_zero_right
  rw [InnerProductSpace.toDual_apply_apply] at hslope
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht_pos : 0 < t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hcomb_eq : (1 - t) • x₀ + t • y = x₀ + t • (y - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hmem : x₀ + t • (y - x₀) ∈ S := hcomb_eq ▸ hS hx₀ hy ht1 ht_pos.le (sub_add_cancel 1 t)
  have hopt := hmin (x₀ + t • (y - x₀)) hmem
  have hh_le : h (x₀ + t • (y - x₀)) ≤ (1 - t) * h x₀ + t * h y := by
    simpa [hcomb_eq, smul_eq_mul] using
      hh.2 (Set.mem_univ x₀) (Set.mem_univ y) ht1 ht_pos.le (sub_add_cancel 1 t)
  have hmul : t * (h x₀ - h y) ≤ φ (x₀ + t • (y - x₀)) - φ x₀ := by linarith
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht_pos]
  linarith

/-- Under convex data, `(p : ℝ) * L_p ≤ M_p`, `0 ≤ M`, `(q : ℝ) * L_q i ≤ M_q i`, `x_curr`
feasible, and `HasMFCQ F`, any global minimizer `x_next` of `y ↦ mtaObjModel F₀ p q M_p M y x_curr +
h y` over `mtaSubproblemFeasibleSet F q M_q x_curr` satisfies `IsMTADescent` and admits nonnegative
multipliers `u_next` and a convex subgradient `Λ_next ∈ convexSubdiff h x_next` satisfying exact
complementary slackness, global minimization of `subproblemLagrangian`, exact Lagrangian
stationarity, and `IsMTAApproxKKT` with zero tolerances `η₁ = η₂ = η₃ = 0`. -/
theorem exists_subproblem_kkt_and_lagrangian_min_of_convex {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M : ℝ} {L_q M_q : Fin m → ℝ}
    {x_curr x_next : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hMp : (p : ℝ) * L_p ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, (q : ℝ) * L_q i ≤ M_q i)
    (hmfcq : HasMFCQ F) (hx_curr : x_curr ∈ feasibleSet F)
    (hx_next_feas : x_next ∈ mtaSubproblemFeasibleSet F q M_q x_curr)
    (hx_next_min : ∀ y ∈ mtaSubproblemFeasibleSet F q M_q x_curr,
      mtaObjModel F₀ p q M_p M x_next x_curr + h x_next ≤
        mtaObjModel F₀ p q M_p M y x_curr + h y) :
    IsMTADescent F₀ h p q M_p M x_curr x_next ∧
    ∃ (u_next : Fin m → ℝ) (Λ_next : E),
      (∀ i, 0 ≤ u_next i) ∧
      (∀ i, u_next i * mtaConModel (F i) q (M_q i) x_next x_curr = 0) ∧
      (∀ y : E, subproblemLagrangian F₀ h F p q M_p M M_q x_next x_curr u_next ≤
        subproblemLagrangian F₀ h F p q M_p M M_q y x_curr u_next) ∧
      Λ_next ∈ convexSubdiff h x_next ∧
      ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ_next +
        ∑ i : Fin m, u_next i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next = 0 ∧
      IsMTAApproxKKT F₀ h F p q M_p M M_q 0 0 0 x_curr x_next u_next Λ_next := by
  rcases hasSmoothData_iff.mp hsmooth with
    ⟨hp, hq, _, _, hF₀_cd, hF₀_lip, hF_cd, hF_lip, hh_conv, _⟩
  have hx_curr_sub : x_curr ∈ mtaSubproblemFeasibleSet F q M_q x_curr :=
    mem_mtaSubproblemFeasibleSet_iff.mpr fun i ↦ by
      rw [mtaConModel_self]; exact mem_feasibleSet_iff.mp hx_curr i
  have hdesc : IsMTADescent F₀ h p q M_p M x_curr x_next := by
    rw [isMTADescent_iff, compositeObj_apply]
    simpa using hx_next_min x_curr hx_curr_sub
  refine ⟨hdesc, ?_⟩
  let φ₀ : E → ℝ := fun y ↦ mtaObjModel F₀ p q M_p M y x_curr + h y -
    (mtaObjModel F₀ p q M_p M x_next x_curr + h x_next)
  let g : Fin m → E → ℝ := fun i y ↦ mtaConModel (F i) q (M_q i) y x_curr
  have hφ₀_conv : ConvexOn ℝ Set.univ φ₀ := by
    have h1 := (convexOn_mtaObjModel_of_convexOn hp hq hF₀_conv hF₀_cd hF₀_lip hMp hM x_curr).add
      hh_conv
    exact (h1.add (convexOn_const (-(mtaObjModel F₀ p q M_p M x_next x_curr + h x_next))
      convex_univ)).congr fun y _ ↦ by simp [φ₀, sub_eq_add_neg]
  have hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i) := fun i ↦
    convexOn_mtaConModel_of_convexOn hq (hF_conv i) (hF_cd i) (hF_lip i) (hMq i) x_curr
  let S : Set (ℝ × (Fin m → ℝ)) :=
    {z | ∃ y : E, φ₀ y < z.1 ∧ ∀ i : Fin m, g i y < z.2 i}
  have hS_open : IsOpen S := by
    have heq : S = ⋃ y : E, Set.Ioi (φ₀ y) ×ˢ Set.pi Set.univ (fun i : Fin m ↦ Set.Ioi (g i y)) :=
      Set.ext fun z ↦ by simp [S, Set.mem_pi]
    rw [heq]
    exact isOpen_iUnion fun y ↦ isOpen_Ioi.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)
  have hS_conv : Convex ℝ S := by
    rintro ⟨r₁, w₁⟩ ⟨y₁, hr₁, hw₁⟩ ⟨r₂, w₂⟩ ⟨y₂, hr₂, hw₂⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, ?_, fun i ↦ ?_⟩
    · have hc := hφ₀_conv.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
      simp only [smul_eq_mul] at hc
      exact hc.trans_lt (convex_combo_strict_lt ha hb hab hr₁ hr₂)
    · have hc := (hg_conv i).2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
      simp only [smul_eq_mul] at hc
      exact hc.trans_lt (convex_combo_strict_lt ha hb hab (hw₁ i) (hw₂ i))
  have h0_not_mem : (0 : ℝ × (Fin m → ℝ)) ∉ S := by
    rintro ⟨y, hy0, hyg⟩
    have hy_feas : y ∈ mtaSubproblemFeasibleSet F q M_q x_curr :=
      mem_mtaSubproblemFeasibleSet_iff.mpr fun i ↦ (hyg i).le
    have hge := hx_next_min y hy_feas
    have hy0' : mtaObjModel F₀ p q M_p M y x_curr + h y -
        (mtaObjModel F₀ p q M_p M x_next x_curr + h x_next) < 0 := hy0
    linarith
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hS_conv hS_open h0_not_mem
  let lam0 : ℝ := ℓ (1, 0)
  let u : Fin m → ℝ := fun i ↦ ℓ (0, Pi.single i 1)
  have hℓ_eval : ∀ (r : ℝ) (w : Fin m → ℝ), ℓ (r, w) = lam0 * r + ∑ i : Fin m, u i * w i := by
    intro r w
    have hdecomp : ((r, w) : ℝ × (Fin m → ℝ)) =
        r • ((1 : ℝ), (0 : Fin m → ℝ)) + ∑ i : Fin m, w i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      ext
      · simp [Prod.fst_sum]
      · rename_i j
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_add, map_smul, map_sum]
    simp only [lam0, u, map_smul, smul_eq_mul, mul_comm]
  have hℓ_pos : ∀ z ∈ S, 0 < ℓ z := fun z hz ↦ by simpa using hℓ z hz
  obtain ⟨ζ, hζ⟩ := exists_strict_mtaConModel_of_hasMFCQ hq (fun i ↦ (hF_cd i).contDiffAt)
    hx_curr (hasMFCQ_iff.mp hmfcq x_curr hx_curr) M_q
  have hlam0_pos : 0 < lam0 := by
    let r : ℝ := max (φ₀ ζ + 1) 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hr_mem : (r, (0 : Fin m → ℝ)) ∈ S :=
      ⟨ζ, lt_of_lt_of_le (lt_add_one (φ₀ ζ)) (le_max_left _ _), fun i ↦ hζ i⟩
    have hpos := hℓ_pos _ hr_mem
    rw [hℓ_eval] at hpos
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hpos
    exact pos_of_mul_pos_left hpos hr_pos.le
  have hu_nn : ∀ i : Fin m, 0 ≤ u i := fun i₀ ↦ by
    by_contra hneg
    push Not at hneg
    let B : ℝ := |lam0| + ∑ j : Fin m, |u j| + 1
    have hB_pos : 0 < B := by positivity
    let t : ℝ := B / (-u i₀)
    have ht_pos : 0 < t := div_pos hB_pos (neg_pos.mpr hneg)
    let w : Fin m → ℝ := Function.update (fun _ ↦ (1 : ℝ)) i₀ t
    have hmem : ((1 : ℝ), w) ∈ S := by
      refine ⟨x_next, by simp [φ₀], fun j ↦ ?_⟩
      have hgj : g j x_next ≤ 0 := mem_mtaSubproblemFeasibleSet_iff.mp hx_next_feas j
      by_cases hj : j = i₀
      · subst hj; simp only [w, Function.update_self]; linarith
      · simp only [w, Function.update_of_ne hj]; linarith
    have hpos := hℓ_pos _ hmem
    rw [hℓ_eval, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hpos
    simp only [w, Function.update_self] at hpos
    have htu : u i₀ * t = -B := by
      have hu_ne : u i₀ ≠ 0 := hneg.ne
      dsimp only [t]
      field_simp [hu_ne]
    have herase : ∑ j ∈ Finset.univ.erase i₀, u j * w j ≤ ∑ j : Fin m, |u j| := by
      calc ∑ j ∈ Finset.univ.erase i₀, u j * w j
          ≤ ∑ j ∈ Finset.univ.erase i₀, |u j| := Finset.sum_le_sum fun j hj ↦ by
            have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
            simp only [w, Function.update_of_ne hj_ne, mul_one]
            exact le_abs_self (u j)
        _ ≤ ∑ j : Fin m, |u j| :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (u j)
    have hlam0_le : lam0 * 1 ≤ |lam0| := by simpa using le_abs_self lam0
    dsimp only [B] at htu
    dsimp only [w] at herase
    linarith
  let u_next : Fin m → ℝ := fun i ↦ u i / lam0
  have hu_next_nn : ∀ i, 0 ≤ u_next i := fun i ↦ div_nonneg (hu_nn i) hlam0_pos.le
  have hlag_ge : ∀ y : E, 0 ≤ φ₀ y + ∑ i : Fin m, u_next i * g i y := fun y ↦ by
    by_contra hlt
    push Not at hlt
    let S_u : ℝ := 1 + ∑ i : Fin m, u_next i
    have hSu_pos : 0 < S_u := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ ↦ hu_next_nn i)
    let ε : ℝ := (-(φ₀ y + ∑ i : Fin m, u_next i * g i y)) / (2 * S_u)
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
    have hmem : (φ₀ y + ε, fun i ↦ g i y + ε) ∈ S :=
      ⟨y, by linarith, fun i ↦ by linarith⟩
    have hpos := hℓ_pos _ hmem
    rw [hℓ_eval] at hpos
    have hdiv : 0 < (φ₀ y + ε) + ∑ i : Fin m, u_next i * (g i y + ε) := by
      have h1 := div_pos hpos hlam0_pos
      have heq : (lam0 * (φ₀ y + ε) + ∑ i : Fin m, u i * (g i y + ε)) / lam0 =
          (φ₀ y + ε) + ∑ i : Fin m, u_next i * (g i y + ε) := by
        rw [add_div, mul_div_cancel_left₀ _ hlam0_pos.ne', Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [u_next]; ring
      rwa [heq] at h1
    have hexpand : (φ₀ y + ε) + ∑ i : Fin m, u_next i * (g i y + ε) =
        (φ₀ y + ∑ i : Fin m, u_next i * g i y) + ε * S_u := by
      dsimp only [S_u]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hε_mul : ε * S_u = (-(φ₀ y + ∑ i : Fin m, u_next i * g i y)) / 2 := by
      dsimp only [ε]; field_simp [hSu_pos.ne']
    rw [hexpand, hε_mul] at hdiv
    linarith
  have hcomp_sum_zero : ∑ i : Fin m, u_next i * g i x_next = 0 := by
    have hge0 : 0 ≤ ∑ i : Fin m, u_next i * g i x_next := by
      have h0 := hlag_ge x_next
      dsimp only [φ₀] at h0; linarith
    have hle0 : ∑ i : Fin m, u_next i * g i x_next ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu_next_nn i)
        (mem_mtaSubproblemFeasibleSet_iff.mp hx_next_feas i)
    exact le_antisymm hle0 hge0
  have hcomp : ∀ i : Fin m, u_next i * mtaConModel (F i) q (M_q i) x_next x_curr = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hu_next_nn i)
        (mem_mtaSubproblemFeasibleSet_iff.mp hx_next_feas i)).mp hcomp_sum_zero
    exact fun i ↦ hall i (Finset.mem_univ i)
  have hlag_min : ∀ y : E, subproblemLagrangian F₀ h F p q M_p M M_q x_next x_curr u_next ≤
      subproblemLagrangian F₀ h F p q M_p M M_q y x_curr u_next := fun y ↦ by
    have hy := hlag_ge y
    simp only [subproblemLagrangian_apply]
    dsimp only [φ₀, g] at hy hcomp_sum_zero
    linarith
  let ψ : E → ℝ := fun y ↦ mtaObjModel F₀ p q M_p M y x_curr +
    ∑ i : Fin m, u_next i * mtaConModel (F i) q (M_q i) y x_curr
  let G : E := ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next +
    ∑ i : Fin m, u_next i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next
  have hψ_grad : HasGradientAt ψ G x_next := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hg0 : HasFDerivAt (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr)
        ((InnerProductSpace.toDual ℝ E)
          (∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next)) x_next :=
      hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_mtaObjModel hp hq hF₀_cd.contDiffAt M_p M
          x_next).differentiableAt.hasGradientAt
    have hgi : ∀ i : Fin m, HasFDerivAt (fun y ↦ u_next i * mtaConModel (F i) q (M_q i) y x_curr)
        ((InnerProductSpace.toDual ℝ E)
          (u_next i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next)) x_next := fun i ↦ by
      have h1 := hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_mtaConModel hq ((hF_cd i).contDiffAt (x := x_curr)) (M_q i)
          x_next).differentiableAt.hasGradientAt
      simpa [map_smul] using h1.const_mul (u_next i)
    have hsum_fderiv := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hgi i
    have hadd := hg0.add hsum_fderiv
    have hfun : ((fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) +
        fun y ↦ ∑ i : Fin m, u_next i * mtaConModel (F i) q (M_q i) y x_curr) = ψ := rfl
    rw [hfun] at hadd
    simpa [G, map_add, map_sum] using hadd
  have hψ_min : ∀ y ∈ (Set.univ : Set E), ψ x_next + h x_next ≤ ψ y + h y := fun y _ ↦ by
    have hy := hlag_min y
    simp only [subproblemLagrangian_apply] at hy
    dsimp only [ψ]; linarith
  have hdir := dir_deriv_ge_sub_of_min_on_convex convex_univ (Set.mem_univ x_next)
    hψ_grad hh_conv hψ_min
  let Λ_next : E := -G
  have hΛ_mem : Λ_next ∈ convexSubdiff h x_next := by
    rw [mem_convexSubdiff_iff]
    intro y
    have hy := hdir y (Set.mem_univ y)
    dsimp only [Λ_next]
    rw [inner_neg_left]
    linarith
  have hstat : ∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ_next +
      ∑ i : Fin m, u_next i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next = 0 := by
    dsimp only [Λ_next, G]; abel
  refine ⟨u_next, Λ_next, hu_next_nn, hcomp, hlag_min, hΛ_mem, hstat, ?_⟩
  rw [isMTAApproxKKT_iff]
  refine ⟨hu_next_nn, hΛ_mem, by rw [hstat, norm_zero, zero_mul], fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hcomp i, abs_zero, zero_div, zero_mul]
  · rw [max_eq_left (mem_mtaSubproblemFeasibleSet_iff.mp hx_next_feas i), zero_div, zero_mul]

/-- First-order variational inequality at any global minimizer `xStar` of `compositeObj F₀ h` over
`feasibleSet F` when each constraint `F i` is convex on `Set.univ`: there exists
`ΛStar ∈ convexSubdiff h xStar` such that `0 ≤ ⟪∇ F₀ xStar + ΛStar, x - xStar⟫` for all
`x ∈ feasibleSet F`. -/
theorem exists_first_order_of_convex_minimizer {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p : ℝ} {L_q : Fin m → ℝ} {xStar : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hxStar : xStar ∈ feasibleSet F)
    (hmin : ∀ x ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h x) :
    ∃ ΛStar ∈ convexSubdiff h xStar, ∀ x ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, x - xStar⟫ := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, _, _, _, hF₀_cd, _, _, _, hh_conv, hh_cont⟩
  have hfeas_conv : Convex ℝ (feasibleSet F) := convex_feasibleSet_of_convexOn hF_conv
  have hp0 : (p : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hF₀_grad : HasGradientAt F₀ (∇ F₀ xStar) xStar :=
    (hF₀_cd.differentiable hp0 xStar).hasGradientAt
  have hdir := dir_deriv_ge_sub_of_min_on_convex hfeas_conv hxStar hF₀_grad hh_conv
    (fun y hy ↦ by simpa only [compositeObj_apply] using hmin y hy)
  let A : Set (E × ℝ) := {z | h z.1 < z.2}
  let B : Set (E × ℝ) :=
    (fun x : E ↦ (x, h xStar - ⟪∇ F₀ xStar, x - xStar⟫)) '' feasibleSet F
  have hA_open : IsOpen A :=
    isOpen_lt (hh_cont.comp continuous_fst) continuous_snd
  have hA_conv : Convex ℝ A := by
    rintro ⟨y₁, r₁⟩ hr₁ ⟨y₂, r₂⟩ hr₂ a b ha hb hab
    change h (a • y₁ + b • y₂) < a * r₁ + b * r₂
    have hc := hh_conv.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at hc
    exact hc.trans_lt (convex_combo_strict_lt ha hb hab hr₁ hr₂)
  have hB_conv : Convex ℝ B := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hfeas_conv hx₁ hx₂ ha hb hab, ?_⟩
    ext
    · rfl
    · have hlin : (a • x₁ + b • x₂) - xStar = a • (x₁ - xStar) + b • (x₂ - xStar) := by
        calc (a • x₁ + b • x₂) - xStar
            = (a • x₁ + b • x₂) - (a + b) • xStar := by rw [hab, one_smul]
          _ = a • (x₁ - xStar) + b • (x₂ - xStar) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hlin, inner_add_right,
        real_inner_smul_right]
      have hh1 : h xStar = (a + b) * h xStar := by rw [hab, one_mul]
      linarith
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ hA_mem ⟨x, hx, rfl⟩
    change h x < h xStar - ⟪∇ F₀ xStar, x - xStar⟫ at hA_mem
    linarith [hdir x hx]
  obtain ⟨f, c, hfA, hfB⟩ := geometric_hahn_banach_open hA_conv hA_open hB_conv hdisj
  let μ : ℝ := f (0, 1)
  let φ : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let w : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hf_eval : ∀ (y : E) (r : ℝ), f (y, r) = ⟪w, y⟫ + μ * r := by
    intro y r
    have hsplit : ((y, r) : E × ℝ) = (y, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    have hφ : f (y, 0) = ⟪w, y⟫ := by
      have h1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L y)
        ((InnerProductSpace.toDual ℝ E).apply_symm_apply φ)
      rw [InnerProductSpace.toDual_apply_apply] at h1
      exact h1.symm
    rw [hsplit, map_add, map_smul, hφ, smul_eq_mul]
    dsimp only [μ]
    ring
  have hxStar_B : c ≤ ⟪w, xStar⟫ + μ * h xStar := by
    have hmem : (xStar, h xStar) ∈ B := ⟨xStar, hxStar, by simp⟩
    simpa [hf_eval] using hfB _ hmem
  have hμ_neg : μ < 0 := by
    have hmem : (xStar, h xStar + 1) ∈ A := by change h xStar < h xStar + 1; linarith
    have hlt : ⟪w, xStar⟫ + μ * (h xStar + 1) < c := by simpa [hf_eval] using hfA _ hmem
    linarith
  have hneg_μ_pos : 0 < -μ := neg_pos.mpr hμ_neg
  let ΛStar : E := (-μ)⁻¹ • w
  refine ⟨ΛStar, ?_, fun x hx ↦ ?_⟩
  · rw [mem_convexSubdiff_iff]
    intro y
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (h xStar + ⟪ΛStar, y - xStar⟫ - h y) / 2
    have hε_pos : 0 < ε := half_pos (sub_pos.mpr hlt)
    have hmem : (y, h y + ε) ∈ A := by change h y < h y + ε; linarith
    have h1 : ⟪w, y⟫ + μ * (h y + ε) < c := by simpa [hf_eval] using hfA _ hmem
    have h2 : ⟪w, y - xStar⟫ < (-μ) * (h y + ε - h xStar) := by
      rw [inner_sub_right]; linarith [hxStar_B]
    have h3 : ⟪ΛStar, y - xStar⟫ < h y + ε - h xStar := by
      dsimp only [ΛStar]
      rw [real_inner_smul_left, inv_mul_lt_iff₀ hneg_μ_pos]
      exact h2
    dsimp only [ε] at h3
    linarith
  · by_contra hlt
    push Not at hlt
    let ε : ℝ := -⟪∇ F₀ xStar + ΛStar, x - xStar⟫ / 2
    have hε_pos : 0 < ε := half_pos (neg_pos.mpr hlt)
    have hmemA : (xStar, h xStar + ε) ∈ A := by change h xStar < h xStar + ε; linarith
    have hmemB : (x, h xStar - ⟪∇ F₀ xStar, x - xStar⟫) ∈ B := ⟨x, hx, rfl⟩
    have h1 : ⟪w, xStar⟫ + μ * (h xStar + ε) < c := by simpa [hf_eval] using hfA _ hmemA
    have h2 : c ≤ ⟪w, x⟫ + μ * (h xStar - ⟪∇ F₀ xStar, x - xStar⟫) := by
      simpa [hf_eval] using hfB _ hmemB
    have h3 : (-μ) * (-ε) < ⟪w, x - xStar⟫ + (-μ) * ⟪∇ F₀ xStar, x - xStar⟫ := by
      rw [inner_sub_right]; linarith
    have h4 : -ε < ⟪∇ F₀ xStar + ΛStar, x - xStar⟫ := by
      rw [inner_add_left, add_comm]
      dsimp only [ΛStar]
      rw [real_inner_smul_left]
      have hdiv := (lt_div_iff₀ hneg_μ_pos).mpr (by linarith [h3] :
        (-ε) * (-μ) < ⟪w, x - xStar⟫ + (-μ) * ⟪∇ F₀ xStar, x - xStar⟫)
      rw [add_div, mul_div_cancel_left₀ _ hneg_μ_pos.ne'] at hdiv
      simpa [div_eq_inv_mul] using hdiv
    dsimp only [ε] at h4
    linarith

/-- On a finite-dimensional real inner product space, under `HasSmoothData`,
`HasFeasibleBoundedSublevels`, and convex constraints `F i`, `compositeObj F₀ h` attains its global
minimum on `feasibleSet F` at some `xStar ∈ feasibleSet F` admitting `ΛStar ∈ convexSubdiff h xStar`
with `0 ≤ ⟪∇ F₀ xStar + ΛStar, x - xStar⟫` for all `x ∈ feasibleSet F`. -/
theorem exists_optimal_and_first_order_of_convex [FiniteDimensional ℝ E] {m : ℕ}
    {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ} {L_p : ℝ} {L_q : Fin m → ℝ}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i)) :
    ∃ xStar ∈ feasibleSet F,
      (∀ x ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h x) ∧
      (∃ ΛStar ∈ convexSubdiff h xStar,
        ∀ x ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, x - xStar⟫) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨_, _, _, _, hF₀_cd, _, hF_cd, _, _, hh_cont⟩
  obtain ⟨⟨x_feas, hx_feas⟩, hbdd_sub⟩ := hasFeasibleBoundedSublevels_iff.mp hsub
  let S₀ : Set E := sublevelSet F₀ h F x_feas
  have hfeas_closed : IsClosed (feasibleSet F) := by
    have heq : feasibleSet F = ⋂ i : Fin m, {x : E | F i x ≤ 0} :=
      Set.ext fun x ↦ by simp [feasibleSet_def]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (hF_cd i).continuous continuous_const
  have hobj_cont : Continuous (compositeObj F₀ h) := by
    have heq : compositeObj F₀ h = fun x ↦ F₀ x + h x := funext (compositeObj_apply F₀ h)
    rw [heq]
    exact hF₀_cd.continuous.add hh_cont
  have hS₀_closed : IsClosed S₀ := by
    have heq : S₀ = feasibleSet F ∩ {x : E | compositeObj F₀ h x ≤ compositeObj F₀ h x_feas} :=
      Set.ext fun x ↦ by simp [S₀, sublevelSet_def]
    rw [heq]
    exact hfeas_closed.inter (isClosed_le hobj_cont continuous_const)
  have hS₀_comp : IsCompact S₀ :=
    Metric.isCompact_of_isClosed_isBounded hS₀_closed (hbdd_sub x_feas hx_feas)
  have hS₀_ne : S₀.Nonempty := ⟨x_feas, mem_sublevelSet_iff.mpr ⟨hx_feas, le_rfl⟩⟩
  obtain ⟨xStar, hxStar_S₀, hxStar_min_S₀⟩ :=
    hS₀_comp.exists_isMinOn hS₀_ne hobj_cont.continuousOn
  have hxStar_feas : xStar ∈ feasibleSet F := (mem_sublevelSet_iff.mp hxStar_S₀).1
  have hxStar_le_feas : compositeObj F₀ h xStar ≤ compositeObj F₀ h x_feas :=
    (mem_sublevelSet_iff.mp hxStar_S₀).2
  have hmin : ∀ x ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h x := by
    intro x hx
    by_cases hle : compositeObj F₀ h x ≤ compositeObj F₀ h x_feas
    · exact hxStar_min_S₀ (mem_sublevelSet_iff.mpr ⟨hx, hle⟩)
    · exact hxStar_le_feas.trans (le_of_not_ge hle)
  exact ⟨xStar, hxStar_feas, hmin,
    exists_first_order_of_convex_minimizer hsmooth hF_conv hxStar_feas hmin⟩

end SubproblemSlaterAndPrimalOptimality

end Papers.arxiv_2402_15022
