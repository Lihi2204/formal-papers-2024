module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.SoundLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sound PPALA Descent and Primal Subgradient Bounds (`arXiv:2406.17107`)

Formalization of the sound supporting lemmas for PPALA (`alg:ppala`) from
Moon–Kim–Chandra–Brinton–Hashemi (*Beyond Convexity: Proximal-Perturbed Lagrangian Methods for
Efficient Functional Constrained Optimization*, `arXiv:2406.17107`, 2025-10-28):

- `ppala_mem_effDom`, `ppala_traj_mem_effDom`, `ppala_traj_u_mem`, `ppala_traj_lam_eq`,
  `ppala_traj_z_eq`: domain and trajectory invariants.
- `lem_iterates_relations`, `lem_iterates_relations_ge_one`: iterate relations
  (`eq:lem_iter_rel_1-1`–`eq:lem_iter_rel_3`).
- `lem_descent_lemma`: `L_ℓ`-smoothness descent of `ppalSmooth` in `x` on `dom(r)`.
- `lem_one_iter_ppal`: one-iteration approximate decrease of `ℒ_ρ` (`lem_ppal_decrease_converge`
  Part (a); Part (b) `lem_lagrangian_convergence` is refuted separately).
- `lem_upper_bound_primal_gradient_norm`, `lem_upper_bound_primal_gradient`: primal subgradient
  inclusion and residual norm bound (explicitly adding `‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, and `k = 0`
  initialization consistency).

Ergodic primal stationarity and iterate convergence rates continue in
`Papers.arxiv_2406_17107.SoundLemmasPPALARates`.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

section PPALALemmas

/-! ### 0. Private Calculus, Jacobian, and Rate Helpers -/

private lemma norm_add_three_sq_le_ppala {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

private lemma two_mul_inner_eq_norm_sq_ppala {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    2 * ⟪a, b⟫_ℝ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  have h := norm_sub_sq_real a b
  linarith

private lemma div_sq_add_one_le_quarter_ppala {t : ℝ} (ht : 0 ≤ t) :
    t / (t + 1) ^ 2 ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (t - 1)]

private lemma real_sqrt_add_sq_le_ppala {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [← Real.sqrt_sq (add_nonneg ha hb)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma convex_effDom_ppala {n : ℕ} {r : EuclideanSpace ℝ (Fin n) → EReal}
    (hr : IsProperClosedConvex r) : Convex ℝ (effDom r) := by
  have hr' := isProperClosedConvex_iff.mp hr
  intro x hx y hy a b ha hb hab
  rw [mem_effDom_iff] at hx hy ⊢
  have hpx : (x, (r x).toReal) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | r p.1 ≤ (p.2 : EReal)} :=
    le_of_eq (EReal.coe_toReal hx (hr'.1.ne_bot x)).symm
  have hpy : (y, (r y).toReal) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | r p.1 ≤ (p.2 : EReal)} :=
    le_of_eq (EReal.coe_toReal hy (hr'.1.ne_bot y)).symm
  have hcomb := hr'.2.2 hpx hpy ha hb hab
  change r (a • x + b • y) ≤ ((a * (r x).toReal + b * (r y).toReal : ℝ) : EReal) at hcomb
  exact ne_of_lt (lt_of_le_of_lt hcomb (EReal.coe_lt_top _))

private lemma convex_descent_of_hasGradientAt_ppala {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS : Convex ℝ S) {φ : H → ℝ}
    {gradφ : H → H} {L : ℝ} {x y : H} (hx : x ∈ S) (hy : y ∈ S)
    (hgrad : ∀ z ∈ S, HasGradientAt φ (gradφ z) z)
    (hlip : ∀ z ∈ S, ∀ z' ∈ S, ‖gradφ z - gradφ z'‖ ≤ L * ‖z - z'‖) :
    φ y - φ x - ⟪gradφ x, y - x⟫_ℝ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t • (y - x)) - t * ⟪gradφ x, y - x⟫_ℝ -
    (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradφ (x + t • (y - x)) - gradφ x, y - x⟫_ℝ -
    L * t * ‖y - x‖ ^ 2
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ S := fun t ht ↦ by
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hS hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x + s • (y - x)))
        ⟪gradφ (x + t • (y - x)), y - x⟫_ℝ t := by
      have hg := (hgrad _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hline
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hg
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradφ x, y - x⟫_ℝ) ⟪gradφ x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradφ x, y - x⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
        · ext s; simp [sq]
        · simp; ring
      have hp := (hsq.const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)
      convert hp using 1; ring
    convert (hcomp.sub hlin).sub hquad using 1
    simp only [ψ', inner_sub_left]
  have hcont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hcont
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht)) with ⟨c, hc, hslope⟩
  have hle0 : ψ' c ≤ 0 := by
    have hcs : ⟪gradφ (x + c • (y - x)) - gradφ x, y - x⟫_ℝ ≤
        ‖gradφ (x + c • (y - x)) - gradφ x‖ * ‖y - x‖ := real_inner_le_norm _ _
    have hlipc := hlip (x + c • (y - x)) (hmem c (Set.Ioo_subset_Icc_self hc)) x hx
    have hsub : x + c • (y - x) - x = c • (y - x) := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hc.1.le] at hlipc
    have hbd : ‖gradφ (x + c • (y - x)) - gradφ x‖ * ‖y - x‖ ≤ L * c * ‖y - x‖ ^ 2 := by
      nlinarith [norm_nonneg (y - x)]
    dsimp only [ψ']; linarith
  have hψ : ψ 1 - ψ 0 ≤ 0 := by rw [sub_zero, div_one] at hslope; linarith
  have h0 : ψ 0 = φ x := by simp [ψ]
  have h1 : ψ 1 = φ y - ⟪gradφ x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 := by simp [ψ]
  linarith

private lemma convexSubdiff_of_isMinOn_add_hasGradientAt_ppala {n : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EReal} (hr : IsProperClosedConvex r)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {gφ x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ effDom r) (hmin : IsMinOn (fun y ↦ (φ y : EReal) + r y) Set.univ x)
    (hgrad : HasGradientAt φ gφ x) :
    -gφ ∈ convexSubdiff r x := by
  have hr' := isProperClosedConvex_iff.mp hr
  have hmin' : IsMinOn (fun y ↦ r y + (φ y : EReal)) Set.univ x := by
    intro y hy
    simpa [add_comm] using hmin hy
  have hbot : r x + (φ x : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hr'.1.ne_bot x, EReal.coe_ne_bot (φ x)⟩
  have htop : r x + (φ x : EReal) ≠ ⊤ :=
    EReal.add_ne_top (mem_effDom_iff.mp hx) (EReal.coe_ne_top (φ x))
  have hloc : IsLocalMin (fun y ↦ r y + (φ y : EReal)) x := hmin'.isLocalMin Filter.univ_mem
  have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
      VariationalAnalysis.frechetSubdiff (fun y ↦ r y + (φ y : EReal)) x :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hbot htop hloc
  have hfd : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gφ) x :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfd, zero_sub,
    ← map_neg, VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hr'.2.2]
    at h0
  rw [mem_convexSubdiff_iff]
  have h0' := (TauCeti.mem_subdifferential_iff
    (VariationalAnalysis.evalPairing (EuclideanSpace ℝ (Fin n)))).mp h0
  refine ⟨h0'.1, h0'.2.1, fun y ↦ ?_⟩
  have hy := h0'.2.2 y
  simp only [VariationalAnalysis.evalPairing_apply, InnerProductSpace.toDual_apply_apply] at hy
  rwa [real_inner_comm]

private lemma metricProj_nonnegOrthant_sub_bound_ppala {m : ℕ}
    {u0 u1 g0 g1 : EuclideanSpace ℝ (Fin m)} {tau : ℝ} (htau : 0 < tau)
    (hu1 : u1 = Optimization.metricProj (nonnegOrthant m) (u0 - tau • g0)) :
    ‖u1 - Optimization.metricProj (nonnegOrthant m) (u1 - g1)‖ ≤
      ‖g0 - g1‖ + (1 / tau) * ‖u1 - u0‖ := by
  set ut := Optimization.metricProj (nonnegOrthant m) (u1 - g1)
  have hu1_mem : u1 ∈ nonnegOrthant m := by
    rw [hu1]
    exact Optimization.metricProj_mem (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) _
  have hut_mem : ut ∈ nonnegOrthant m :=
    Optimization.metricProj_mem (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) _
  have h1 : ⟪u1 - g1 - ut, u1 - ut⟫_ℝ ≤ 0 := by
    simpa [ut] using Optimization.inner_sub_metricProj_le_zero (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) (u1 - g1) hu1_mem
  have h2 : ⟪u0 - tau • g0 - u1, ut - u1⟫_ℝ ≤ 0 := by
    have hpj := Optimization.inner_sub_metricProj_le_zero (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) (u0 - tau • g0) hut_mem
    rwa [← hu1] at hpj
  have h2s : ⟪g0 + (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ ≤ 0 := by
    have hmul : (1 / tau) * ⟪u0 - tau • g0 - u1, ut - u1⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr htau.le) h2
    have hid : (1 / tau) * ⟪u0 - tau • g0 - u1, ut - u1⟫_ℝ =
        ⟪g0 + (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ := by
      rw [← real_inner_smul_left]
      have hvec : (1 / tau) • (u0 - tau • g0 - u1) = -(g0 + (1 / tau) • (u1 - u0)) := by
        ext j; simp; field_simp [htau.ne']; ring
      rw [hvec, inner_neg_left, show ut - u1 = -(u1 - ut) by abel, inner_neg_right, neg_neg]
    linarith
  have hsq : ‖u1 - ut‖ ^ 2 ≤ ⟪g1 - g0 - (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ := by
    have hsum : ⟪(u1 - g1 - ut) + (g0 + (1 / tau) • (u1 - u0)), u1 - ut⟫_ℝ ≤ 0 := by
      rw [inner_add_left]; linarith
    have hsplit : (u1 - g1 - ut) + (g0 + (1 / tau) • (u1 - u0)) =
        (u1 - ut) - (g1 - g0 - (1 / tau) • (u1 - u0)) := by abel
    rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq] at hsum
    linarith
  by_cases hzero : ‖u1 - ut‖ = 0
  · rw [hzero]; positivity
  · have hpos : 0 < ‖u1 - ut‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hcs : ⟪g1 - g0 - (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ ≤
        ‖g1 - g0 - (1 / tau) • (u1 - u0)‖ * ‖u1 - ut‖ := real_inner_le_norm _ _
    have hle : ‖u1 - ut‖ ≤ ‖g1 - g0 - (1 / tau) • (u1 - u0)‖ := by nlinarith
    calc ‖u1 - ut‖ ≤ ‖g1 - g0‖ + ‖(1 / tau) • (u1 - u0)‖ :=
          hle.trans (norm_sub_le _ _)
      _ = ‖g0 - g1‖ + (1 / tau) * ‖u1 - u0‖ := by
          rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr htau.le)]

private lemma smoothJacobianTransposeMul_add_right {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v w : EuclideanSpace ℝ (Fin m)) :
    smoothJacobianTransposeMul g x (v + w) =
      smoothJacobianTransposeMul g x v + smoothJacobianTransposeMul g x w := by
  simp only [smoothJacobianTransposeMul_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

private lemma smoothJacobianTransposeMul_smul_right {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    smoothJacobianTransposeMul g x (c • v) = c • smoothJacobianTransposeMul g x v := by
  simp only [smoothJacobianTransposeMul_def, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum,
    smul_smul]

private lemma inner_smoothJacobianTransposeMul {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x)
    (v : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    ⟪smoothJacobianTransposeMul g x v, h⟫_ℝ = ⟪v, fderiv ℝ g x h⟫_ℝ := by
  have hg_j : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ g z j) x := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hg
  have h1 : HasFDerivAt (fun z ↦ ⟪v, g z⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (smoothJacobianTransposeMul g x v)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_g hg_j v)
  have h2 : HasFDerivAt (fun z ↦ ⟪v, g z⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v).comp (fderiv ℝ g x)) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v).hasFDerivAt.comp x
      hg.hasFDerivAt
  have heq := h1.unique h2
  have happ := DFunLike.congr_fun heq h
  simpa [InnerProductSpace.toDual_apply_apply] using happ

private lemma smoothJacobianTransposeMul_norm_le_of_fderiv {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {Mg : ℝ}
    (hg : DifferentiableAt ℝ g x) (hbd : ‖fderiv ℝ g x‖ ≤ Mg)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖smoothJacobianTransposeMul g x v‖ ≤ Mg * ‖v‖ := by
  set w := smoothJacobianTransposeMul g x v
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact mul_nonneg (le_trans (norm_nonneg _) hbd) (norm_nonneg _)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hsq : ‖w‖ ^ 2 ≤ (Mg * ‖v‖) * ‖w‖ := by
      calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
        _ = ⟪v, fderiv ℝ g x w⟫_ℝ := inner_smoothJacobianTransposeMul hg v w
        _ ≤ ‖v‖ * ‖fderiv ℝ g x w‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖fderiv ℝ g x‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm w) (norm_nonneg _)
        _ ≤ ‖v‖ * (Mg * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
              (norm_nonneg _)
        _ = (Mg * ‖v‖) * ‖w‖ := by ring
    nlinarith

private lemma smoothJacobianTransposeMul_sub_norm_le_of_fderiv {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x y : EuclideanSpace ℝ (Fin n)} {Lg : ℝ}
    (hgx : DifferentiableAt ℝ g x) (hgy : DifferentiableAt ℝ g y)
    (hlip : ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ Lg * ‖x - y‖)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖smoothJacobianTransposeMul g x v - smoothJacobianTransposeMul g y v‖ ≤
      Lg * ‖v‖ * ‖x - y‖ := by
  set w := smoothJacobianTransposeMul g x v - smoothJacobianTransposeMul g y v
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    by_cases hxy : ‖x - y‖ = 0
    · rw [hxy, mul_zero]
    · have hxy_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      have hlg : 0 ≤ Lg * ‖x - y‖ := le_trans (norm_nonneg _) hlip
      have hlg_nn : 0 ≤ Lg := by nlinarith
      positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hsq : ‖w‖ ^ 2 ≤ (Lg * ‖v‖ * ‖x - y‖) * ‖w‖ := by
      calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
        _ = ⟪smoothJacobianTransposeMul g x v, w⟫_ℝ -
              ⟪smoothJacobianTransposeMul g y v, w⟫_ℝ := inner_sub_left _ _ _
        _ = ⟪v, fderiv ℝ g x w⟫_ℝ - ⟪v, fderiv ℝ g y w⟫_ℝ := by
            rw [inner_smoothJacobianTransposeMul hgx v w, inner_smoothJacobianTransposeMul hgy v w]
        _ = ⟪v, (fderiv ℝ g x - fderiv ℝ g y) w⟫_ℝ := by
            rw [sub_apply, inner_sub_right]
        _ ≤ ‖v‖ * ‖(fderiv ℝ g x - fderiv ℝ g y) w‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖fderiv ℝ g x - fderiv ℝ g y‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ g x - fderiv ℝ g y).le_opNorm w)
              (norm_nonneg _)
        _ ≤ ‖v‖ * (Lg * ‖x - y‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
              (norm_nonneg _)
        _ = (Lg * ‖v‖ * ‖x - y‖) * ‖w‖ := by ring
    nlinarith

private lemma hasGradientAt_ppalSmooth_x {n m : ℕ} {P : FuncConstrainedProb n m}
    (alpha beta : ℝ) {x : EuclideanSpace ℝ (Fin n)} (u z lam mu : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hg : DifferentiableAt ℝ P.g x) :
    HasGradientAt (fun y ↦ ppalSmooth P alpha beta y u z lam mu)
      (gradXppalSmooth P (rhoParam alpha beta) x u lam) x := by
  have hg_j : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ P.g y j) x := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hg
  have h1 : HasFDerivAt P.f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ P.f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have h2 : HasFDerivAt (fun y ↦ ⟪lam, P.g y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (smoothJacobianTransposeMul P.g x lam)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_g hg_j lam)
  have hgu : HasFDerivAt (fun y ↦ P.g y + u) (fderiv ℝ P.g x) x := hg.hasFDerivAt.add_const u
  have hnorm : HasFDerivAt (fun y ↦ ‖P.g y + u‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (smoothJacobianTransposeMul P.g x ((2 : ℝ) • (P.g x + u)))) x := by
    convert HasFDerivAt.inner ℝ hgu hgu using 1
    · ext y; rw [real_inner_self_eq_norm_sq]
    · ext h
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
      rw [inner_smoothJacobianTransposeMul hg ((2 : ℝ) • (P.g x + u)) h,
        real_inner_smul_left, real_inner_comm (fderiv ℝ P.g x h) (P.g x + u)]
      ring
  have h3 : HasFDerivAt (fun y ↦ (rhoParam alpha beta / 2) * ‖P.g y + u‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (smoothJacobianTransposeMul P.g x (rhoParam alpha beta • (P.g x + u)))) x := by
    convert hnorm.const_mul (rhoParam alpha beta / 2) using 1
    ext h
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    rw [inner_smoothJacobianTransposeMul hg, inner_smoothJacobianTransposeMul hg,
      real_inner_smul_left, real_inner_smul_left]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((h1.add h2).add h3).add_const
      (⟪lam, u - z⟫_ℝ + ⟪mu, z⟫_ℝ + (alpha / 2) * ‖z‖ ^ 2 - (beta / 2) * ‖lam - mu‖ ^ 2)
    using 1
  · ext y
    rw [ppalSmooth_def, pplSmooth_def]
    have hsplit : P.g y + u - z = P.g y + (u - z) := by abel
    rw [hsplit, inner_add_right]
    dsimp only [Pi.add_apply]
    ring
  · ext h
    rw [gradXppalSmooth_def, smoothJacobianTransposeMul_add_right]
    simp only [add_apply, InnerProductSpace.toDual_apply_apply, inner_add_left]
    ring

/-! ### 1. Domain and Trajectory Invariants for PPALA -/

/-- Every minimizer of the PPALA `x`-subproblem (`alg:ppala`, L419) lies in `dom(r)`. -/
theorem ppala_mem_effDom {n m : ℕ} {P : FuncConstrainedProb n m} {rho eta : ℝ}
    {wk : AlgoState n m} {x1 : EuclideanSpace ℝ (Fin n)}
    (hne : (effDom P.r).Nonempty)
    (hmin : IsMinOn (ppalaXSubprobObj P rho eta wk) Set.univ x1) :
    x1 ∈ effDom P.r := by
  rw [mem_effDom_iff]
  obtain ⟨y, hy⟩ := hne
  rw [mem_effDom_iff] at hy
  rw [isMinOn_iff] at hmin
  have hle := hmin y (Set.mem_univ y)
  rw [ppalaXSubprobObj_def, ppalaXSubprobObj_def] at hle
  intro htop
  rw [htop, EReal.coe_add_top, top_le_iff] at hle
  exact EReal.add_ne_top (EReal.coe_ne_top _) hy hle

/-- Every iterate `x_k` along an `IsPPALATrajectory` lies in `dom(r)` when `x_0 ∈ dom(r)`. -/
theorem ppala_traj_mem_effDom {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (hx0 : (wSeq 0).x ∈ effDom P.r) (k : ℕ) :
    (wSeq k).x ∈ effDom P.r := by
  cases k with
  | zero => exact hx0
  | succ k =>
      exact ppala_mem_effDom ⟨(wSeq 0).x, hx0⟩
        ((isPPALATrajectory_iff P hp wSeq).mp htraj k).1

/-- Every slack iterate `u_k` along an `IsPPALATrajectory` stays in `ℝᵐ_+` when
`u_0 ∈ ℝᵐ_+`. -/
theorem ppala_traj_u_mem {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (hu0 : (wSeq 0).u ∈ nonnegOrthant m) (k : ℕ) :
    (wSeq k).u ∈ nonnegOrthant m := by
  cases k with
  | zero => exact hu0
  | succ k =>
      rw [((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.1]
      exact Optimization.metricProj_mem (nonempty_nonnegOrthant m)
        (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) _

/-- Every dual iterate `λ_k` along an `IsPPALATrajectory` satisfies `λ_k = optLambda` when
`λ_0 = optLambda`. -/
theorem ppala_traj_lam_eq {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu) (k : ℕ) :
    (wSeq k).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq k).x (wSeq k).u (wSeq k).mu := by
  cases k with
  | zero => exact hlam0
  | succ k =>
      rw [optLambda_def]
      exact ((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.2.2.1

/-- Every perturbation iterate `z_k` along an `IsPPALATrajectory` satisfies `z_k = optZ` when
`z_0 = optZ`. -/
theorem ppala_traj_z_eq {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu) (k : ℕ) :
    (wSeq k).z = optZ hp.alpha (wSeq k).lam (wSeq k).mu := by
  cases k with
  | zero => exact hz0
  | succ k => exact ((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.2.2.2

/-! ### 2. Iterate Relations (`lem_iterates_relations`) -/

private lemma ppala_sigma_bounds {m : ℕ} {p q : ℝ} (hp : 0 < p) (k : ℕ)
    (lam mu : EuclideanSpace ℝ (Fin m)) :
    let delta := ppalaDelta p q k
    let sig := ppalaSigma delta lam mu
    0 ≤ delta ∧ 0 ≤ sig ∧ sig ≤ 1 ∧
      sig * ‖lam - mu‖ ^ 2 ≤ delta ∧
      sig ^ 2 * ‖lam - mu‖ ^ 2 ≤ delta ^ 2 / 4 := by
  dsimp only
  set delta := ppalaDelta p q k
  set t := ‖lam - mu‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have ht1 : 0 < t + 1 := by linarith
  have hk_nn : 0 ≤ ((k : ℝ) ^ q) := Real.rpow_nonneg (Nat.cast_nonneg k) q
  have hden : 0 < p * (k : ℝ) ^ q + 1 := by nlinarith
  have hdelta_nn : 0 ≤ delta := by
    dsimp only [delta]; rw [ppalaDelta_def]; exact div_nonneg zero_le_one hden.le
  have hdelta_le : delta ≤ 1 := by
    dsimp only [delta]; rw [ppalaDelta_def, div_le_one hden]; nlinarith
  have hsig_nn : 0 ≤ ppalaSigma delta lam mu := by
    rw [ppalaSigma_def]; exact div_nonneg hdelta_nn ht1.le
  have hsig_le : ppalaSigma delta lam mu ≤ 1 := by
    rw [ppalaSigma_def, div_le_one ht1]; linarith
  refine ⟨hdelta_nn, hsig_nn, hsig_le, ?_, ?_⟩
  · rw [ppalaSigma_def]
    calc (delta / (t + 1)) * t = delta * (t / (t + 1)) := by ring
      _ ≤ delta * 1 := mul_le_mul_of_nonneg_left ((div_le_one ht1).mpr (by linarith)) hdelta_nn
      _ = delta := mul_one _
  · rw [ppalaSigma_def]
    calc (delta / (t + 1)) ^ 2 * t = delta ^ 2 * (t / (t + 1) ^ 2) := by rw [div_pow]; ring
      _ ≤ delta ^ 2 * (1 / 4) :=
          mul_le_mul_of_nonneg_left (div_sq_add_one_le_quarter_ppala ht) (sq_nonneg _)
      _ = delta ^ 2 / 4 := by ring

private lemma ppala_mu_relations {n m : ℕ} {P : FuncConstrainedProb n m}
    {Ll Mg : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (k : ℕ) :
    ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 =
        (ppalaSigma (ppalaDelta hp.p hp.q k) (wSeq k).lam (wSeq k).mu) ^ 2 *
          ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ (ppalaDelta hp.p hp.q k) ^ 2 / 4 ∧
      ppalaSigma (ppalaDelta hp.p hp.q k) (wSeq k).lam (wSeq k).mu *
          ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ≤
        ppalaDelta hp.p hp.q k ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 =
        (1 - ppalaSigma (ppalaDelta hp.p hp.q k) (wSeq k).lam (wSeq k).mu) ^ 2 *
          ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 := by
  set delta := ppalaDelta hp.p hp.q k
  set sig := ppalaSigma delta (wSeq k).lam (wSeq k).mu
  have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj k
  have hsb := ppala_sigma_bounds (q := hp.q) hp.p_pos k (wSeq k).lam (wSeq k).mu
  have hmu : (wSeq (k + 1)).mu - (wSeq k).mu = sig • ((wSeq k).lam - (wSeq k).mu) := by
    rw [hstep.2.2.1, add_sub_cancel_left]
  have h1 : ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 =
      sig ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 := by
    rw [hmu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ delta ^ 2 / 4 := by
    rw [h1]; exact hsb.2.2.2.2
  have h4 : ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 =
      (1 - sig) ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 := by
    have hdiff : (wSeq (k + 1)).mu - (wSeq k).lam =
        -(1 - sig) • ((wSeq k).lam - (wSeq k).mu) := by
      rw [hstep.2.2.1]; dsimp only [sig]; module
    rw [hdiff, norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs]
  exact ⟨h1, h2, hsb.2.2.2.1, h4⟩

private lemma ppala_lam_diff_sq_le_mu {n m : ℕ} {P : FuncConstrainedProb n m}
    {Ll Bg Mg : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hBg : HasBoundedConstraintValAndJac P Bg Mg) (htraj : IsPPALATrajectory P hp wSeq)
    {k : ℕ} (hxk : (wSeq k).x ∈ effDom P.r) (hxk1 : (wSeq (k + 1)).x ∈ effDom P.r)
    (hlamk : (wSeq k).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq k).x (wSeq k).u (wSeq k).mu) :
    ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
      3 * (rhoParam hp.alpha hp.beta) ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
        3 * (rhoParam hp.alpha hp.beta) ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
        3 * ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 := by
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj k
  have hlamk1 : (wSeq (k + 1)).lam =
      (wSeq (k + 1)).mu + rho • (P.g (wSeq (k + 1)).x + (wSeq (k + 1)).u) := hstep.2.2.2.1
  rw [optLambda_def] at hlamk
  have hsplit : (wSeq (k + 1)).lam - (wSeq k).lam =
      rho • (P.g (wSeq (k + 1)).x - P.g (wSeq k).x) +
        rho • ((wSeq (k + 1)).u - (wSeq k).u) +
        ((wSeq (k + 1)).mu - (wSeq k).mu) := by
    rw [hlamk1, hlamk]; dsimp only [rho]; module
  have htri := norm_add_three_sq_le_ppala (rho • (P.g (wSeq (k + 1)).x - P.g (wSeq k).x))
    (rho • ((wSeq (k + 1)).u - (wSeq k).u)) ((wSeq (k + 1)).mu - (wSeq k).mu)
  have hglip : ‖P.g (wSeq (k + 1)).x - P.g (wSeq k).x‖ ≤
      Mg * ‖(wSeq (k + 1)).x - (wSeq k).x‖ :=
    (hasBoundedConstraintValAndJac_iff.mp hBg).2.2.2.2 _ hxk1 _ hxk
  have hgn : ‖rho • (P.g (wSeq (k + 1)).x - P.g (wSeq k).x)‖ ^ 2 ≤
      rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hrho.le, mul_pow]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hglip 2
    calc rho ^ 2 * ‖P.g (wSeq (k + 1)).x - P.g (wSeq k).x‖ ^ 2
        ≤ rho ^ 2 * (Mg * ‖(wSeq (k + 1)).x - (wSeq k).x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 := by ring
  have hun : ‖rho • ((wSeq (k + 1)).u - (wSeq k).u)‖ ^ 2 =
      rho ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hrho.le, mul_pow]
  rw [← hsplit] at htri
  nlinarith

/-- Iterate relations for PPALA (`lem_iterates_relations`, `eq:lem_iter_rel_1-1`–
`eq:lem_iter_rel_3`, `arxiv.tex:1187-1199`) for all `k ≥ 0`. -/
theorem lem_iterates_relations {n m : ℕ} {P : FuncConstrainedProb n m}
    {Ll Bg Mg : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hBg : HasBoundedConstraintValAndJac P Bg Mg) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (k : ℕ) :
    let rho := rhoParam hp.alpha hp.beta
    let delta := ppalaDelta hp.p hp.q k
    let sig := ppalaSigma delta (wSeq k).lam (wSeq k).mu
    ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 = sig ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ delta ^ 2 / 4 ∧
      sig * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ≤ delta ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 = (1 - sig) ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
        3 * rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
          3 * rho ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          3 * delta ^ 2 / 4 := by
  have hm := ppala_mu_relations htraj k
  have hl := ppala_lam_diff_sq_le_mu hBg htraj (ppala_traj_mem_effDom htraj hx0 k)
    (ppala_traj_mem_effDom htraj hx0 (k + 1)) (ppala_traj_lam_eq htraj hlam0 k)
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, by linarith [hm.2.1, hl]⟩

/-- Iterate relations for PPALA (`lem_iterates_relations`, `arxiv.tex:1188`) for `k ≥ 1`, without
requiring `λ_0 = optLambda`. -/
theorem lem_iterates_relations_ge_one {n m : ℕ} {P : FuncConstrainedProb n m}
    {Ll Bg Mg : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hne : (effDom P.r).Nonempty) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (htraj : IsPPALATrajectory P hp wSeq) {k : ℕ} (hk : 1 ≤ k) :
    let rho := rhoParam hp.alpha hp.beta
    let delta := ppalaDelta hp.p hp.q k
    let sig := ppalaSigma delta (wSeq k).lam (wSeq k).mu
    ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 = sig ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ delta ^ 2 / 4 ∧
      sig * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ≤ delta ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 = (1 - sig) ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
        3 * rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
          3 * rho ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          3 * delta ^ 2 / 4 := by
  cases k with
  | zero => omega
  | succ k0 =>
      have hxk : (wSeq k0.succ).x ∈ effDom P.r :=
        ppala_mem_effDom hne ((isPPALATrajectory_iff P hp wSeq).mp htraj k0).1
      have hxk1 : (wSeq (k0.succ + 1)).x ∈ effDom P.r :=
        ppala_mem_effDom hne ((isPPALATrajectory_iff P hp wSeq).mp htraj (k0 + 1)).1
      have hlamk : (wSeq k0.succ).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq k0.succ).x (wSeq k0.succ).u (wSeq k0.succ).mu := by
        rw [optLambda_def]
        exact ((isPPALATrajectory_iff P hp wSeq).mp htraj k0).2.2.2.1
      have hm := ppala_mu_relations htraj k0.succ
      have hl := ppala_lam_diff_sq_le_mu hBg htraj hxk hxk1 hlamk
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, by linarith [hm.2.1, hl]⟩

/-! ### 3. Descent Lemma for `ℓ_ρ` (`lem_descent_lemma`) -/

private lemma gradXppalSmooth_lipschitz {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Bla Bu rho : ℝ} (hrho : 0 ≤ rho)
    (hLf : HasLipschitzGradF P Lf) (hLg : HasLipschitzGradG P Lg)
    (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    {u lam : EuclideanSpace ℝ (Fin m)} (hlam : ‖lam‖ ≤ Bla) (hu : ‖u‖ ≤ Bu)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ effDom P.r) (hy : y ∈ effDom P.r) :
    ‖gradXppalSmooth P rho x u lam - gradXppalSmooth P rho y u lam‖ ≤
      (Lf + Lg * Bla + rho * (Lg * Bu + Lg * Bg + Mg ^ 2)) * ‖x - y‖ := by
  have hLf' := hasLipschitzGradF_iff.mp hLf
  have hLg' := hasLipschitzGradG_iff.mp hLg
  have hBg' := hasBoundedConstraintValAndJac_iff.mp hBg
  have hgx := hLg'.2.1 x hx
  have hgy := hLg'.2.1 y hy
  have hglip := hLg'.2.2 x hx y hy
  rw [gradXppalSmooth_def, gradXppalSmooth_def]
  have hsplit : (∇ P.f x + smoothJacobianTransposeMul P.g x (lam + rho • (P.g x + u))) -
      (∇ P.f y + smoothJacobianTransposeMul P.g y (lam + rho • (P.g y + u))) =
      (∇ P.f x - ∇ P.f y) +
        (smoothJacobianTransposeMul P.g x lam - smoothJacobianTransposeMul P.g y lam) +
        rho • (smoothJacobianTransposeMul P.g x u - smoothJacobianTransposeMul P.g y u) +
        rho • (smoothJacobianTransposeMul P.g x (P.g x) -
          smoothJacobianTransposeMul P.g y (P.g x)) +
        rho • smoothJacobianTransposeMul P.g y (P.g x - P.g y) := by
    rw [smoothJacobianTransposeMul_add_right, smoothJacobianTransposeMul_add_right,
      smoothJacobianTransposeMul_smul_right, smoothJacobianTransposeMul_smul_right,
      smoothJacobianTransposeMul_add_right, smoothJacobianTransposeMul_add_right,
      smoothJacobianTransposeMul_sub_right]
    module
  have t1 : ‖∇ P.f x - ∇ P.f y‖ ≤ Lf * ‖x - y‖ := hLf'.2.2 x hx y hy
  have t2 : ‖smoothJacobianTransposeMul P.g x lam - smoothJacobianTransposeMul P.g y lam‖ ≤
      Lg * Bla * ‖x - y‖ := by
    have h := smoothJacobianTransposeMul_sub_norm_le_of_fderiv hgx hgy hglip lam
    have hmul : Lg * ‖lam‖ * ‖x - y‖ ≤ Lg * Bla * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam hLg'.1.le) (norm_nonneg _)
    exact h.trans hmul
  have t3 : ‖rho • (smoothJacobianTransposeMul P.g x u -
      smoothJacobianTransposeMul P.g y u)‖ ≤ rho * (Lg * Bu) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hrho]
    have h := smoothJacobianTransposeMul_sub_norm_le_of_fderiv hgx hgy hglip u
    have hmul : rho * (Lg * ‖u‖ * ‖x - y‖) ≤ rho * (Lg * Bu) * ‖x - y‖ := by
      calc rho * (Lg * ‖u‖ * ‖x - y‖)
          ≤ rho * (Lg * Bu * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hLg'.1.le)
                  (norm_nonneg _)) hrho
        _ = rho * (Lg * Bu) * ‖x - y‖ := by ring
    exact (mul_le_mul_of_nonneg_left h hrho).trans hmul
  have t4 : ‖rho • (smoothJacobianTransposeMul P.g x (P.g x) -
      smoothJacobianTransposeMul P.g y (P.g x))‖ ≤ rho * (Lg * Bg) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hrho]
    have h := smoothJacobianTransposeMul_sub_norm_le_of_fderiv hgx hgy hglip (P.g x)
    have hmul : rho * (Lg * ‖P.g x‖ * ‖x - y‖) ≤ rho * (Lg * Bg) * ‖x - y‖ := by
      calc rho * (Lg * ‖P.g x‖ * ‖x - y‖)
          ≤ rho * (Lg * Bg * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hBg'.2.2.1 x hx) hLg'.1.le) (norm_nonneg _)) hrho
        _ = rho * (Lg * Bg) * ‖x - y‖ := by ring
    exact (mul_le_mul_of_nonneg_left h hrho).trans hmul
  have t5 : ‖rho • smoothJacobianTransposeMul P.g y (P.g x - P.g y)‖ ≤
      rho * Mg ^ 2 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hrho]
    have h := smoothJacobianTransposeMul_norm_le_of_fderiv hgy (hBg'.2.2.2.1 y hy) (P.g x - P.g y)
    have hg_lip : ‖P.g x - P.g y‖ ≤ Mg * ‖x - y‖ := hBg'.2.2.2.2 x hx y hy
    calc rho * ‖smoothJacobianTransposeMul P.g y (P.g x - P.g y)‖
        ≤ rho * (Mg * ‖P.g x - P.g y‖) := mul_le_mul_of_nonneg_left h hrho
      _ ≤ rho * (Mg * (Mg * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_lip hBg'.2.1.le) hrho
      _ = rho * Mg ^ 2 * ‖x - y‖ := by ring
  rw [hsplit]
  have hsum_eq : (Lf + Lg * Bla + rho * (Lg * Bu + Lg * Bg + Mg ^ 2)) * ‖x - y‖ =
      Lf * ‖x - y‖ + Lg * Bla * ‖x - y‖ + rho * (Lg * Bu) * ‖x - y‖ +
        rho * (Lg * Bg) * ‖x - y‖ + rho * Mg ^ 2 * ‖x - y‖ := by ring
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
      t3)) t4)) t5)).trans hsum_eq.ge

/-- Smooth descent lemma for `ppalSmooth` in `x` on `dom(r)` (`lem_descent_lemma`,
`arxiv.tex:1218-1225`), explicitly including the omitted boundedness hypotheses `‖λ_k‖ ≤ B_λ`
and `‖u_k‖ ≤ B_u`. -/
theorem lem_descent_lemma {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Bla Bu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (htraj : IsPPALATrajectory P hp wSeq) (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2))
    (k : ℕ) :
    ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq k).u (wSeq k).z
        (wSeq k).lam (wSeq k).mu ≤
      ppalSmooth P hp.alpha hp.beta (wSeq k).x (wSeq k).u (wSeq k).z
        (wSeq k).lam (wSeq k).mu +
        ⟪gradXppalSmooth P (rhoParam hp.alpha hp.beta) (wSeq k).x (wSeq k).u (wSeq k).lam,
          (wSeq (k + 1)).x - (wSeq k).x⟫_ℝ +
        (Ll / 2) * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 := by
  have hrho : 0 < rhoParam hp.alpha hp.beta :=
    rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hLf' := hasLipschitzGradF_iff.mp hLf
  have hLg' := hasLipschitzGradG_iff.mp hLg
  have hxk := ppala_traj_mem_effDom htraj hx0 k
  have hxk1 := ppala_traj_mem_effDom htraj hx0 (k + 1)
  have hdesc := convex_descent_of_hasGradientAt_ppala (convex_effDom_ppala hr) hxk hxk1
    (fun z hz ↦ hasGradientAt_ppalSmooth_x hp.alpha hp.beta (wSeq k).u (wSeq k).z
      (wSeq k).lam (wSeq k).mu (hLf'.2.1 z hz) (hLg'.2.1 z hz))
    (fun z hz z' hz' ↦ by
      have hlip := gradXppalSmooth_lipschitz hrho.le hLf hLg hBg (hBla k) (hBu k) hz hz'
      rwa [← hLl] at hlip)
  linarith

/-! ### 4. One-Iteration Approximate Decrease (`lem_one_iter_ppal`) -/

private lemma lem_one_iter_ppal_part1 {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Bla Bu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (htraj : IsPPALATrajectory P hp wSeq) (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2))
    (k : ℕ) :
    ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq k).u (wSeq k).z
        (wSeq k).lam (wSeq k).mu + (P.r (wSeq (k + 1)).x).toReal -
      (ppalSmooth P hp.alpha hp.beta (wSeq k).x (wSeq k).u (wSeq k).z
        (wSeq k).lam (wSeq k).mu + (P.r (wSeq k).x).toReal) ≤
      -((1 / 2) * (1 / hp.eta - Ll)) * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 := by
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  have hr' := isProperClosedConvex_iff.mp hr
  have hxk := ppala_traj_mem_effDom htraj hx0 k
  have hxk1 := ppala_traj_mem_effDom htraj hx0 (k + 1)
  have hmin := ((isPPALATrajectory_iff P hp wSeq).mp htraj k).1
  rw [isMinOn_iff] at hmin
  have hxmin := hmin wk.x (Set.mem_univ wk.x)
  change ppalaXSubprobObj P (rhoParam hp.alpha hp.beta) hp.eta wk wk1.x ≤
    ppalaXSubprobObj P (rhoParam hp.alpha hp.beta) hp.eta wk wk.x at hxmin
  rw [ppalaXSubprobObj_def, ppalaXSubprobObj_def] at hxmin
  have hxk_coe : ((P.r wk.x).toReal : EReal) = P.r wk.x :=
    EReal.coe_toReal (mem_effDom_iff.mp hxk) (hr'.1.ne_bot wk.x)
  have hxk1_coe : ((P.r wk1.x).toReal : EReal) = P.r wk1.x :=
    EReal.coe_toReal (mem_effDom_iff.mp hxk1) (hr'.1.ne_bot wk1.x)
  rw [← hxk_coe, ← hxk1_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    at hxmin
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, inner_zero_right, add_zero] at hxmin
  have hdesc := lem_descent_lemma hr hLf hLg hBg htraj hx0 hBla hBu hLl k
  have hexp : -(1 / (2 * hp.eta)) * ‖wk1.x - wk.x‖ ^ 2 + (Ll / 2) * ‖wk1.x - wk.x‖ ^ 2 =
      -((1 / 2) * (1 / hp.eta - Ll)) * ‖wk1.x - wk.x‖ ^ 2 := by ring
  dsimp only [wk, wk1] at hxmin hdesc ⊢
  linarith

private lemma lem_one_iter_ppal_part2 {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) {k : ℕ} (huk : (wSeq k).u ∈ nonnegOrthant m) :
    ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u (wSeq k).z
        (wSeq k).lam (wSeq k).mu -
      ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq k).u (wSeq k).z
        (wSeq k).lam (wSeq k).mu ≤
      -(1 / hp.tau - rhoParam hp.alpha hp.beta / 2) *
        ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 := by
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  set rho := rhoParam hp.alpha hp.beta
  have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj k
  have hu_proj : ⟪wk.u - hp.tau • (wk.lam + rho • (P.g wk1.x + wk.u)) - wk1.u,
      wk.u - wk1.u⟫_ℝ ≤ 0 := by
    have hpj := Optimization.inner_sub_metricProj_le_zero (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m)
      (wk.u - hp.tau • (wk.lam + rho • (P.g wk1.x + wk.u))) huk
    have hu1 := hstep.2.1
    rw [← hu1] at hpj
    exact hpj
  have hgrad_ineq : ⟪wk.lam + rho • (P.g wk1.x + wk.u), wk1.u - wk.u⟫_ℝ ≤
      -(1 / hp.tau) * ‖wk1.u - wk.u‖ ^ 2 := by
    have h1 : ‖wk1.u - wk.u‖ ^ 2 +
        hp.tau * ⟪wk.lam + rho • (P.g wk1.x + wk.u), wk1.u - wk.u⟫_ℝ ≤ 0 := by
      have hid : ⟪wk.u - hp.tau • (wk.lam + rho • (P.g wk1.x + wk.u)) - wk1.u,
          wk.u - wk1.u⟫_ℝ =
          ‖wk1.u - wk.u‖ ^ 2 +
            hp.tau * ⟪wk.lam + rho • (P.g wk1.x + wk.u), wk1.u - wk.u⟫_ℝ := by
        rw [show wk.u - hp.tau • (wk.lam + rho • (P.g wk1.x + wk.u)) - wk1.u =
              (wk.u - wk1.u) - hp.tau • (wk.lam + rho • (P.g wk1.x + wk.u)) by abel,
          inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev, real_inner_smul_left,
          show wk.u - wk1.u = -(wk1.u - wk.u) by abel, inner_neg_right, real_inner_comm]
        ring
      linarith
    rw [neg_mul, le_neg, one_div_mul_eq_div, div_le_iff₀ hp.tau_pos]
    linarith
  have hquad : ppalSmooth P hp.alpha hp.beta wk1.x wk1.u wk.z wk.lam wk.mu -
      ppalSmooth P hp.alpha hp.beta wk1.x wk.u wk.z wk.lam wk.mu =
      ⟪wk.lam + rho • (P.g wk1.x + wk.u), wk1.u - wk.u⟫_ℝ +
        (rho / 2) * ‖wk1.u - wk.u‖ ^ 2 := by
    rw [ppalSmooth_def, ppalSmooth_def, pplSmooth_def, pplSmooth_def]
    have hlin : ⟪wk.lam, P.g wk1.x + wk1.u - wk.z⟫_ℝ -
        ⟪wk.lam, P.g wk1.x + wk.u - wk.z⟫_ℝ = ⟪wk.lam, wk1.u - wk.u⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1; abel
    have hsq : ‖P.g wk1.x + wk1.u‖ ^ 2 - ‖P.g wk1.x + wk.u‖ ^ 2 =
        2 * ⟪P.g wk1.x + wk.u, wk1.u - wk.u⟫_ℝ + ‖wk1.u - wk.u‖ ^ 2 := by
      rw [show P.g wk1.x + wk1.u = (P.g wk1.x + wk.u) + (wk1.u - wk.u) by abel,
        norm_add_sq_real]
      ring
    have hsq_scaled : (rho / 2) * (‖P.g wk1.x + wk1.u‖ ^ 2 - ‖P.g wk1.x + wk.u‖ ^ 2) =
        rho * ⟪P.g wk1.x + wk.u, wk1.u - wk.u⟫_ℝ + (rho / 2) * ‖wk1.u - wk.u‖ ^ 2 := by
      rw [hsq]; ring
    rw [inner_add_left, real_inner_smul_left]
    dsimp only [rho] at hsq_scaled ⊢
    linarith
  rw [hquad]
  linarith

private lemma lem_one_iter_ppal_part3 {n m : ℕ} {P : FuncConstrainedProb n m}
    {Ll Bg Mg : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hBg : HasBoundedConstraintValAndJac P Bg Mg) (htraj : IsPPALATrajectory P hp wSeq)
    {k : ℕ} (hxk : (wSeq k).x ∈ effDom P.r) (hxk1 : (wSeq (k + 1)).x ∈ effDom P.r)
    (hlamk : (wSeq k).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq k).x (wSeq k).u (wSeq k).mu)
    (hzk : (wSeq k).z = optZ hp.alpha (wSeq k).lam (wSeq k).mu) :
    let rho := rhoParam hp.alpha hp.beta
    let delta := ppalaDelta hp.p hp.q k
    ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u (wSeq k).z
        (wSeq (k + 1)).lam (wSeq (k + 1)).mu -
      ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u (wSeq k).z
        (wSeq k).lam (wSeq k).mu ≤
      (1 / 2) * (3 * rho * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
        3 * rho * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
        (delta ^ 2 / (4 * rho) + delta / rho) +
        (hp.alpha / 2) * ‖(wSeq (k + 1)).z - (wSeq k).z‖ ^ 2 := by
  dsimp only
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  set rho := rhoParam hp.alpha hp.beta
  set delta := ppalaDelta hp.p hp.q k
  set sig := ppalaSigma delta wk.lam wk.mu
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have halpha : 0 < hp.alpha := lt_trans zero_lt_one hp.alpha_gt_one
  have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj k
  have hm := ppala_mu_relations htraj k
  have h5_exact := ppala_lam_diff_sq_le_mu hBg htraj hxk hxk1 hlamk
  have hgu : P.g wk1.x + wk1.u = (1 / rho) • (wk1.lam - wk1.mu) := by
    rw [hstep.2.2.2.1, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hrho.ne',
      one_smul]
  have hI : ⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ =
      (1 / (2 * rho)) *
        (‖wk1.lam - wk.lam‖ ^ 2 + ‖wk1.lam - wk1.mu‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2) := by
    rw [hgu, inner_smul_right]
    have hid := two_mul_inner_eq_norm_sq_ppala (wk1.lam - wk.lam) (wk1.lam - wk1.mu)
    have hsub : (wk1.lam - wk.lam) - (wk1.lam - wk1.mu) = wk1.mu - wk.lam := by abel
    rw [hsub] at hid
    have heq : ⟪wk1.lam - wk.lam, wk1.lam - wk1.mu⟫_ℝ =
        (1 / 2) * (‖wk1.lam - wk.lam‖ ^ 2 + ‖wk1.lam - wk1.mu‖ ^ 2 -
          ‖wk1.mu - wk.lam‖ ^ 2) := by linarith
    rw [heq]; ring
  have hII : ⟪(wk.lam - wk.mu) - (wk1.lam - wk1.mu), wk.z⟫_ℝ =
      (hp.alpha / 2) * ‖wk1.z - wk.z‖ ^ 2 +
        (1 / (2 * hp.alpha)) * ‖wk.lam - wk.mu‖ ^ 2 -
        (1 / (2 * hp.alpha)) * ‖wk1.lam - wk1.mu‖ ^ 2 := by
    rw [hzk, optZ_def, inner_smul_right]
    have hid := two_mul_inner_eq_norm_sq_ppala (wk.lam - wk.mu) (wk1.lam - wk1.mu)
    have hz1 : wk1.z = (1 / hp.alpha) • (wk1.lam - wk1.mu) := by
      rw [hstep.2.2.2.2, optZ_def]
    have hnorm_z : ‖wk1.z - (1 / hp.alpha) • (wk.lam - wk.mu)‖ ^ 2 =
        (1 / hp.alpha) ^ 2 * ‖(wk1.lam - wk1.mu) - (wk.lam - wk.mu)‖ ^ 2 := by
      rw [hz1, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hnorm_rev : ‖(wk.lam - wk.mu) - (wk1.lam - wk1.mu)‖ ^ 2 =
        ‖(wk1.lam - wk1.mu) - (wk.lam - wk.mu)‖ ^ 2 := by
      have h : (wk.lam - wk.mu) - (wk1.lam - wk1.mu) =
          -((wk1.lam - wk1.mu) - (wk.lam - wk.mu)) := by abel
      rw [h, norm_neg]
    have heq : ⟪(wk.lam - wk.mu) - (wk1.lam - wk1.mu), wk.lam - wk.mu⟫_ℝ =
        ‖wk.lam - wk.mu‖ ^ 2 - ⟪wk.lam - wk.mu, wk1.lam - wk1.mu⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
    rw [heq, hnorm_z]
    rw [hnorm_rev] at hid
    have hprod : ⟪wk.lam - wk.mu, wk1.lam - wk1.mu⟫_ℝ =
        (1 / 2) * (‖wk.lam - wk.mu‖ ^ 2 + ‖wk1.lam - wk1.mu‖ ^ 2 -
          ‖(wk1.lam - wk1.mu) - (wk.lam - wk.mu)‖ ^ 2) := by linarith
    rw [hprod]
    field_simp [halpha.ne']
    ring
  have hdiff : ppalSmooth P hp.alpha hp.beta wk1.x wk1.u wk.z wk1.lam wk1.mu -
      ppalSmooth P hp.alpha hp.beta wk1.x wk1.u wk.z wk.lam wk.mu =
      ⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ +
        ⟪(wk.lam - wk.mu) - (wk1.lam - wk1.mu), wk.z⟫_ℝ -
        (hp.beta / 2) * ‖wk1.lam - wk1.mu‖ ^ 2 + (hp.beta / 2) * ‖wk.lam - wk.mu‖ ^ 2 := by
    have halg (a x1 y1 b c1 d x0 y0 c0 : ℝ) :
        (a + x1 + y1 + b - c1 + d) - (a + x0 + y0 + b - c0 + d) =
          (x1 + y1 - (x0 + y0)) - c1 + c0 := by ring
    have hlin : ⟪wk1.lam, P.g wk1.x + wk1.u - wk.z⟫_ℝ + ⟪wk1.mu, wk.z⟫_ℝ -
        (⟪wk.lam, P.g wk1.x + wk1.u - wk.z⟫_ℝ + ⟪wk.mu, wk.z⟫_ℝ) =
        ⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ +
          ⟪(wk.lam - wk.mu) - (wk1.lam - wk1.mu), wk.z⟫_ℝ := by
      calc ⟪wk1.lam, P.g wk1.x + wk1.u - wk.z⟫_ℝ + ⟪wk1.mu, wk.z⟫_ℝ -
            (⟪wk.lam, P.g wk1.x + wk1.u - wk.z⟫_ℝ + ⟪wk.mu, wk.z⟫_ℝ)
          = (⟪wk1.lam, P.g wk1.x + wk1.u - wk.z⟫_ℝ -
              ⟪wk.lam, P.g wk1.x + wk1.u - wk.z⟫_ℝ) +
              (⟪wk1.mu, wk.z⟫_ℝ - ⟪wk.mu, wk.z⟫_ℝ) := by ring
        _ = (⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ - ⟪wk1.lam - wk.lam, wk.z⟫_ℝ) +
              ⟪wk1.mu - wk.mu, wk.z⟫_ℝ := by
            rw [← inner_sub_left, inner_sub_right, ← inner_sub_left]
        _ = ⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ +
              (⟪wk1.mu - wk.mu, wk.z⟫_ℝ - ⟪wk1.lam - wk.lam, wk.z⟫_ℝ) := by ring
        _ = ⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ +
              ⟪(wk.lam - wk.mu) - (wk1.lam - wk1.mu), wk.z⟫_ℝ := by
            rw [← inner_sub_left]
            have hvec : (wk1.mu - wk.mu) - (wk1.lam - wk.lam) =
                (wk.lam - wk.mu) - (wk1.lam - wk1.mu) := by abel
            rw [hvec]
    rw [ppalSmooth_def, ppalSmooth_def, pplSmooth_def, pplSmooth_def, halg, hlin]
  have hinv := inv_rhoParam halpha.ne' (add_pos one_pos (mul_pos halpha hp.beta_pos)).ne'
  have hcomb_rho : (1 / (2 * hp.alpha) + hp.beta / 2) = 1 / (2 * rho) := by
    have h : 1 / (2 * hp.alpha) + hp.beta / 2 = (1 / 2) * (1 / hp.alpha + hp.beta) := by ring
    rw [h, ← hinv]
    dsimp only [rho]; ring
  have hmid : ppalSmooth P hp.alpha hp.beta wk1.x wk1.u wk.z wk1.lam wk1.mu -
      ppalSmooth P hp.alpha hp.beta wk1.x wk1.u wk.z wk.lam wk.mu =
      (1 / (2 * rho)) *
        (‖wk1.lam - wk.lam‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2 + ‖wk.lam - wk.mu‖ ^ 2) +
        (hp.alpha / 2) * ‖wk1.z - wk.z‖ ^ 2 := by
    rw [hdiff, hI, hII]
    have hcoef1 : (1 / (2 * rho)) * ‖wk1.lam - wk1.mu‖ ^ 2 -
        (1 / (2 * hp.alpha)) * ‖wk1.lam - wk1.mu‖ ^ 2 -
        (hp.beta / 2) * ‖wk1.lam - wk1.mu‖ ^ 2 = 0 := by
      have h : (1 / (2 * rho) - (1 / (2 * hp.alpha) + hp.beta / 2)) *
          ‖wk1.lam - wk1.mu‖ ^ 2 = 0 := by
        rw [hcomb_rho, sub_self, zero_mul]
      linarith
    have hcoef2 : (1 / (2 * hp.alpha)) * ‖wk.lam - wk.mu‖ ^ 2 +
        (hp.beta / 2) * ‖wk.lam - wk.mu‖ ^ 2 =
        (1 / (2 * rho)) * ‖wk.lam - wk.mu‖ ^ 2 := by
      have h : (1 / (2 * hp.alpha) + hp.beta / 2) * ‖wk.lam - wk.mu‖ ^ 2 =
          (1 / (2 * rho)) * ‖wk.lam - wk.mu‖ ^ 2 := by rw [hcomb_rho]
      linarith
    linarith
  have hsig_comb : 3 * ‖wk1.mu - wk.mu‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2 + ‖wk.lam - wk.mu‖ ^ 2 =
      2 * (sig * ‖wk.lam - wk.mu‖ ^ 2) + 2 * ‖wk1.mu - wk.mu‖ ^ 2 := by
    have h1 := hm.1
    have h4 := hm.2.2.2
    dsimp only [sig, delta] at h1 h4 ⊢
    rw [h1, h4]
    ring
  have hcomb : ‖wk1.lam - wk.lam‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2 + ‖wk.lam - wk.mu‖ ^ 2 ≤
      3 * rho ^ 2 * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 + 3 * rho ^ 2 * ‖wk1.u - wk.u‖ ^ 2 +
        (delta ^ 2 / 2 + 2 * delta) := by
    have hmu_le := hm.2.1
    have h3 := hm.2.2.1
    dsimp only [rho, delta, sig] at h5_exact h3 hmu_le hsig_comb ⊢
    linarith
  have hscale : (1 / (2 * rho)) *
      (3 * rho ^ 2 * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 + 3 * rho ^ 2 * ‖wk1.u - wk.u‖ ^ 2 +
        (delta ^ 2 / 2 + 2 * delta)) =
      (1 / 2) * (3 * rho * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 + 3 * rho * ‖wk1.u - wk.u‖ ^ 2) +
        (delta ^ 2 / (4 * rho) + delta / rho) := by
    field_simp [hrho.ne']
    ring
  have hmul : (1 / (2 * rho)) *
      (‖wk1.lam - wk.lam‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2 + ‖wk.lam - wk.mu‖ ^ 2) ≤
      (1 / (2 * rho)) *
        (3 * rho ^ 2 * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 + 3 * rho ^ 2 * ‖wk1.u - wk.u‖ ^ 2 +
          (delta ^ 2 / 2 + 2 * delta)) :=
    mul_le_mul_of_nonneg_left hcomb (by positivity)
  rw [hmid]
  linarith

private lemma lem_one_iter_ppal_part4 {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (k : ℕ) :
    ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u (wSeq (k + 1)).z
        (wSeq (k + 1)).lam (wSeq (k + 1)).mu -
      ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u (wSeq k).z
        (wSeq (k + 1)).lam (wSeq (k + 1)).mu =
      -(hp.alpha / 2) * ‖(wSeq (k + 1)).z - (wSeq k).z‖ ^ 2 := by
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  have halpha : 0 < hp.alpha := lt_trans zero_lt_one hp.alpha_gt_one
  have hab : 1 + hp.alpha * hp.beta ≠ 0 := (add_pos one_pos (mul_pos halpha hp.beta_pos)).ne'
  have hz1 : wk1.z = optZ hp.alpha wk1.lam wk1.mu :=
    ((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.2.2.2
  have hz_dec : ∀ z : EuclideanSpace ℝ (Fin m),
      ppalSmooth P hp.alpha hp.beta wk1.x wk1.u z wk1.lam wk1.mu =
        reducedPpalSmooth P hp.alpha hp.beta wk1.x wk1.u wk1.lam wk1.mu +
          (hp.alpha / 2) * ‖z - wk1.z‖ ^ 2 := fun z ↦ by
    rw [ppalSmooth_def, reducedPpalSmooth_def,
      pplSmooth_eq_reduced_add_sq P halpha.ne' hab wk1.x wk1.u z wk1.lam wk1.mu, hz1]
    ring
  rw [hz_dec wk1.z, hz_dec wk.z, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    norm_sub_rev]
  ring

/-- One-iteration approximate decrease of the PPAL `ℒ_ρ` under PPALA
(`lem_ppal_decrease_converge` Part (a), `arxiv.tex:1251-1255`), explicitly including the omitted
boundedness hypotheses `‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, and `k = 0` initialization consistency. -/
theorem lem_one_iter_ppal {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Bla Bu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2))
    (k : ℕ) :
    let rho := rhoParam hp.alpha hp.beta
    let c1 := (1 / 2) * (1 / hp.eta - Ll - 3 * rho * Mg ^ 2)
    let c2 := 1 / hp.tau - 2 * rho
    let delta := ppalaDelta hp.p hp.q k
    0 < c1 ∧ 0 < c2 ∧
      (ppalLagrangian P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u
          (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu).toReal -
        (ppalLagrangian P hp.alpha hp.beta (wSeq k).x (wSeq k).u
          (wSeq k).z (wSeq k).lam (wSeq k).mu).toReal ≤
        -c1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 -
          c2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          (delta ^ 2 / (4 * rho) + delta / rho) := by
  dsimp only
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hrho' : 0 < rhoParam hp.alpha hp.beta := hrho
  have hLf_pos : 0 < Lf := (hasLipschitzGradF_iff.mp hLf).1
  have hLg_pos : 0 < Lg := (hasLipschitzGradG_iff.mp hLg).1
  have hBg' := hasBoundedConstraintValAndJac_iff.mp hBg
  have hBg_pos : 0 < Bg := hBg'.1
  have hMg_pos : 0 < Mg := hBg'.2.1
  have hBla_nn : 0 ≤ Bla := le_trans (norm_nonneg _) (hBla 0)
  have hBu_nn : 0 ≤ Bu := le_trans (norm_nonneg _) (hBu 0)
  have hLl_pos : 0 < Ll := by rw [hLl]; positivity
  have hc1 : 0 < (1 / 2) * (1 / hp.eta - Ll - 3 * rho * Mg ^ 2) := by
    have hden : 0 < Ll + 3 * rho * Mg ^ 2 := by positivity
    have hlt : Ll + 3 * rho * Mg ^ 2 < 1 / hp.eta := by
      rw [lt_div_iff₀ hp.eta_pos]
      exact (lt_div_iff₀' hden).mp hp.eta_lt
    linarith
  have hc2 : 0 < 1 / hp.tau - 2 * rho := by
    have hden : 0 < 2 * rho := by positivity
    have hlt : 2 * rho < 1 / hp.tau := by
      rw [lt_div_iff₀ hp.tau_pos]
      exact (lt_div_iff₀' hden).mp hp.tau_lt
    linarith
  refine ⟨hc1, hc2, ?_⟩
  have hr' := isProperClosedConvex_iff.mp hr
  have hxk := ppala_traj_mem_effDom htraj hx0 k
  have hxk1 := ppala_traj_mem_effDom htraj hx0 (k + 1)
  have huk := ppala_traj_u_mem htraj hu0 k
  have hzk := ppala_traj_z_eq htraj hz0 k
  have hlamk := ppala_traj_lam_eq htraj hlam0 k
  have hL0 : (ppalLagrangian P hp.alpha hp.beta (wSeq k).x (wSeq k).u
      (wSeq k).z (wSeq k).lam (wSeq k).mu).toReal =
      ppalSmooth P hp.alpha hp.beta (wSeq k).x (wSeq k).u
        (wSeq k).z (wSeq k).lam (wSeq k).mu + (P.r (wSeq k).x).toReal := by
    rw [ppalLagrangian_def,
      EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        (mem_effDom_iff.mp hxk) (hr'.1.ne_bot _),
      EReal.toReal_coe]
  have hL1 : (ppalLagrangian P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u
      (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu).toReal =
      ppalSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u
        (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu + (P.r (wSeq (k + 1)).x).toReal := by
    rw [ppalLagrangian_def,
      EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        (mem_effDom_iff.mp hxk1) (hr'.1.ne_bot _),
      EReal.toReal_coe]
  have hp1 := lem_one_iter_ppal_part1 hr hLf hLg hBg htraj hx0 hBla hBu hLl k
  have hp2 := lem_one_iter_ppal_part2 htraj huk
  have hp3 := lem_one_iter_ppal_part3 hBg htraj hxk hxk1 hlamk hzk
  dsimp only at hp3
  have hp4 := lem_one_iter_ppal_part4 htraj k
  dsimp only [rho]
  rw [hL1, hL0]
  linarith

/-! ### 5. Primal Subgradient Inclusion and Residual Bound (`lem_upper_bound_primal_gradient`) -/

/-- Norm error bound for the PPALA primal stationarity residual (`lem_upper_bound_primal_gradient`,
`arxiv.tex:1391, 1466-1470`), explicitly including `‖λ_k‖ ≤ B_λ` and `‖u_k‖ ≤ B_u`. -/
theorem lem_upper_bound_primal_gradient_norm {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Bla Bu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hLf : HasLipschitzGradF P Lf) (hLg : HasLipschitzGradG P Lg)
    (hBg : HasBoundedConstraintValAndJac P Bg Mg) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu) (k : ℕ) :
    let res := ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k
    let rho := rhoParam hp.alpha hp.beta
    let d1 := max (Lf + Bla * Lg + rho * (Mg + Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta)
      (2 * rho * (Mg + 1) + 1 / hp.tau)
    0 < d1 ∧
      Real.sqrt (‖res.1‖ ^ 2 + ‖res.2.1‖ ^ 2) ≤
        d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
          (Mg + 1) * ppalaDelta hp.p hp.q k := by
  dsimp only
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  set rho := rhoParam hp.alpha hp.beta
  set delta := ppalaDelta hp.p hp.q k
  set res := ppalaPrimalResidual P rho hp.eta wSeq k
  set d1 := max (Lf + Bla * Lg + rho * (Mg + Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta)
    (2 * rho * (Mg + 1) + 1 / hp.tau)
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hLf' := hasLipschitzGradF_iff.mp hLf
  have hLg' := hasLipschitzGradG_iff.mp hLg
  have hBg' := hasBoundedConstraintValAndJac_iff.mp hBg
  have hLf_pos : 0 < Lf := hLf'.1
  have hLg_pos : 0 < Lg := hLg'.1
  have hBg_pos : 0 < Bg := hBg'.1
  have hMg_pos : 0 < Mg := hBg'.2.1
  have heta : 0 < hp.eta := hp.eta_pos
  have htau : 0 < hp.tau := hp.tau_pos
  have hBla_nn : 0 ≤ Bla := le_trans (norm_nonneg _) (hBla 0)
  have hBu_nn : 0 ≤ Bu := le_trans (norm_nonneg _) (hBu 0)
  have hd1 : 0 < d1 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hxk := ppala_traj_mem_effDom htraj hx0 k
  have hxk1 := ppala_traj_mem_effDom htraj hx0 (k + 1)
  have hlamk := ppala_traj_lam_eq htraj hlam0 k
  have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj k
  have hgx := hLg'.2.1 wk.x hxk
  have hgx1 := hLg'.2.1 wk1.x hxk1
  have hglip := hLg'.2.2 wk1.x hxk1 wk.x hxk
  have hm := ppala_mu_relations htraj k
  have hdelta_nn : 0 ≤ delta :=
    (ppala_sigma_bounds (q := hp.q) hp.p_pos k wk.lam wk.mu).1
  have hmu_norm : ‖wk1.mu - wk.mu‖ ≤ delta := by
    have hsq : ‖wk1.mu - wk.mu‖ ^ 2 ≤ (delta / 2) ^ 2 := by
      dsimp only [delta] at *; linarith [hm.2.1]
    have hhalf : ‖wk1.mu - wk.mu‖ ≤ delta / 2 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    linarith
  have hlam_norm : ‖wk1.lam - wk.lam‖ ≤
      rho * Mg * ‖wk1.x - wk.x‖ + rho * ‖wk1.u - wk.u‖ + delta := by
    have hlamk1 : wk1.lam = wk1.mu + rho • (P.g wk1.x + wk1.u) := hstep.2.2.2.1
    rw [optLambda_def] at hlamk
    have hsplit : wk1.lam - wk.lam =
        (wk1.mu - wk.mu) + rho • (P.g wk1.x - P.g wk.x) + rho • (wk1.u - wk.u) := by
      rw [hlamk1, hlamk]; dsimp only [rho]; module
    have hgf_lip : ‖P.g wk1.x - P.g wk.x‖ ≤ Mg * ‖wk1.x - wk.x‖ :=
      hBg'.2.2.2.2 _ hxk1 _ hxk
    have htri : ‖wk1.lam - wk.lam‖ ≤ ‖wk1.mu - wk.mu‖ +
        ‖rho • (P.g wk1.x - P.g wk.x)‖ + ‖rho • (wk1.u - wk.u)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hrho.le] at htri
    nlinarith
  have hres1 : ‖res.1‖ ≤
      (Lf + Bla * Lg + rho * (Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta) * ‖wk1.x - wk.x‖ +
        2 * rho * Mg * ‖wk1.u - wk.u‖ + Mg * delta := by
    dsimp only [res]
    rw [ppalaPrimalResidual_def]
    dsimp only
    rw [gradXppalSmooth_def, gradXppalSmooth_def]
    have hsplit : (∇ P.f wk1.x + smoothJacobianTransposeMul P.g wk1.x
          (wk1.lam + rho • (P.g wk1.x + wk1.u))) -
        (∇ P.f wk.x + smoothJacobianTransposeMul P.g wk.x
          (wk.lam + rho • (P.g wk.x + wk.u))) - (1 / hp.eta) • (wk1.x - wk.x) =
        (∇ P.f wk1.x - ∇ P.f wk.x) - (1 / hp.eta) • (wk1.x - wk.x) +
          (smoothJacobianTransposeMul P.g wk1.x wk1.lam -
            smoothJacobianTransposeMul P.g wk.x wk1.lam) +
          smoothJacobianTransposeMul P.g wk.x (wk1.lam - wk.lam) +
          rho • (smoothJacobianTransposeMul P.g wk1.x (P.g wk1.x) -
            smoothJacobianTransposeMul P.g wk.x (P.g wk1.x)) +
          rho • smoothJacobianTransposeMul P.g wk.x (P.g wk1.x - P.g wk.x) +
          rho • (smoothJacobianTransposeMul P.g wk1.x wk1.u -
            smoothJacobianTransposeMul P.g wk.x wk1.u) +
          rho • smoothJacobianTransposeMul P.g wk.x (wk1.u - wk.u) := by
      rw [smoothJacobianTransposeMul_add_right, smoothJacobianTransposeMul_add_right,
        smoothJacobianTransposeMul_smul_right, smoothJacobianTransposeMul_smul_right,
        smoothJacobianTransposeMul_add_right, smoothJacobianTransposeMul_add_right,
        smoothJacobianTransposeMul_sub_right, smoothJacobianTransposeMul_sub_right,
        smoothJacobianTransposeMul_sub_right]
      module
    have b1 : ‖∇ P.f wk1.x - ∇ P.f wk.x‖ ≤ Lf * ‖wk1.x - wk.x‖ := hLf'.2.2 _ hxk1 _ hxk
    have b2 : ‖(1 / hp.eta) • (wk1.x - wk.x)‖ = (1 / hp.eta) * ‖wk1.x - wk.x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hp.eta_pos.le)]
    have b3 : ‖smoothJacobianTransposeMul P.g wk1.x wk1.lam -
        smoothJacobianTransposeMul P.g wk.x wk1.lam‖ ≤ Lg * Bla * ‖wk1.x - wk.x‖ :=
      (smoothJacobianTransposeMul_sub_norm_le_of_fderiv hgx1 hgx hglip wk1.lam).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hBla (k + 1)) hLg'.1.le) (norm_nonneg _))
    have b4 : ‖smoothJacobianTransposeMul P.g wk.x (wk1.lam - wk.lam)‖ ≤
        Mg * (rho * Mg * ‖wk1.x - wk.x‖ + rho * ‖wk1.u - wk.u‖ + delta) :=
      (smoothJacobianTransposeMul_norm_le_of_fderiv hgx (hBg'.2.2.2.1 _ hxk) _).trans
        (mul_le_mul_of_nonneg_left hlam_norm hBg'.2.1.le)
    have b5 : ‖rho • (smoothJacobianTransposeMul P.g wk1.x (P.g wk1.x) -
        smoothJacobianTransposeMul P.g wk.x (P.g wk1.x))‖ ≤
        rho * Lg * Bg * ‖wk1.x - wk.x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrho.le]
      have h := smoothJacobianTransposeMul_sub_norm_le_of_fderiv hgx1 hgx hglip (P.g wk1.x)
      have hgb := hBg'.2.2.1 _ hxk1
      calc rho * ‖smoothJacobianTransposeMul P.g wk1.x (P.g wk1.x) -
              smoothJacobianTransposeMul P.g wk.x (P.g wk1.x)‖
          ≤ rho * (Lg * ‖P.g wk1.x‖ * ‖wk1.x - wk.x‖) := mul_le_mul_of_nonneg_left h hrho.le
        _ ≤ rho * (Lg * Bg * ‖wk1.x - wk.x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgb hLg'.1.le) (norm_nonneg _)) hrho.le
        _ = rho * Lg * Bg * ‖wk1.x - wk.x‖ := by ring
    have b6 : ‖rho • smoothJacobianTransposeMul P.g wk.x (P.g wk1.x - P.g wk.x)‖ ≤
        rho * Mg ^ 2 * ‖wk1.x - wk.x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrho.le]
      have h := smoothJacobianTransposeMul_norm_le_of_fderiv hgx (hBg'.2.2.2.1 _ hxk)
        (P.g wk1.x - P.g wk.x)
      have hl := hBg'.2.2.2.2 _ hxk1 _ hxk
      calc rho * ‖smoothJacobianTransposeMul P.g wk.x (P.g wk1.x - P.g wk.x)‖
          ≤ rho * (Mg * ‖P.g wk1.x - P.g wk.x‖) := mul_le_mul_of_nonneg_left h hrho.le
        _ ≤ rho * (Mg * (Mg * ‖wk1.x - wk.x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hBg'.2.1.le) hrho.le
        _ = rho * Mg ^ 2 * ‖wk1.x - wk.x‖ := by ring
    have b7 : ‖rho • (smoothJacobianTransposeMul P.g wk1.x wk1.u -
        smoothJacobianTransposeMul P.g wk.x wk1.u)‖ ≤
        rho * Lg * Bu * ‖wk1.x - wk.x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrho.le]
      have h := smoothJacobianTransposeMul_sub_norm_le_of_fderiv hgx1 hgx hglip wk1.u
      have hub := hBu (k + 1)
      calc rho * ‖smoothJacobianTransposeMul P.g wk1.x wk1.u -
              smoothJacobianTransposeMul P.g wk.x wk1.u‖
          ≤ rho * (Lg * ‖wk1.u‖ * ‖wk1.x - wk.x‖) := mul_le_mul_of_nonneg_left h hrho.le
        _ ≤ rho * (Lg * Bu * ‖wk1.x - wk.x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hub hLg'.1.le) (norm_nonneg _)) hrho.le
        _ = rho * Lg * Bu * ‖wk1.x - wk.x‖ := by ring
    have b8 : ‖rho • smoothJacobianTransposeMul P.g wk.x (wk1.u - wk.u)‖ ≤
        rho * Mg * ‖wk1.u - wk.u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrho.le]
      have h := smoothJacobianTransposeMul_norm_le_of_fderiv hgx (hBg'.2.2.2.1 _ hxk)
        (wk1.u - wk.u)
      calc rho * ‖smoothJacobianTransposeMul P.g wk.x (wk1.u - wk.u)‖
          ≤ rho * (Mg * ‖wk1.u - wk.u‖) := mul_le_mul_of_nonneg_left h hrho.le
        _ = rho * Mg * ‖wk1.u - wk.u‖ := by ring
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add b1 b2.le)) b3)) b4)) b5)) b6)) b7)) b8)
    have halg : Lf * ‖wk1.x - wk.x‖ + (1 / hp.eta) * ‖wk1.x - wk.x‖ +
        Lg * Bla * ‖wk1.x - wk.x‖ +
        Mg * (rho * Mg * ‖wk1.x - wk.x‖ + rho * ‖wk1.u - wk.u‖ + delta) +
        rho * Lg * Bg * ‖wk1.x - wk.x‖ + rho * Mg ^ 2 * ‖wk1.x - wk.x‖ +
        rho * Lg * Bu * ‖wk1.x - wk.x‖ + rho * Mg * ‖wk1.u - wk.u‖ =
        (Lf + Bla * Lg + rho * (Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta) * ‖wk1.x - wk.x‖ +
          2 * rho * Mg * ‖wk1.u - wk.u‖ + Mg * delta := by ring
    rw [hsplit]
    exact htri.trans halg.le
  have hres2 : ‖res.2.1‖ ≤
      rho * Mg * ‖wk1.x - wk.x‖ + (2 * rho + 1 / hp.tau) * ‖wk1.u - wk.u‖ + delta := by
    dsimp only [res]
    rw [ppalaPrimalResidual_def]
    dsimp only
    have hproj := metricProj_nonnegOrthant_sub_bound_ppala
      (g0 := wk.lam + rho • (P.g wk1.x + wk.u))
      (g1 := wk1.lam + rho • (P.g wk1.x + wk1.u)) hp.tau_pos hstep.2.1
    have hdiff : (wk.lam + rho • (P.g wk1.x + wk.u)) - (wk1.lam + rho • (P.g wk1.x + wk1.u)) =
        (wk.lam - wk1.lam) + rho • (wk.u - wk1.u) := by module
    rw [hdiff] at hproj
    have htri : ‖(wk.lam - wk1.lam) + rho • (wk.u - wk1.u)‖ ≤
        ‖wk1.lam - wk.lam‖ + rho * ‖wk1.u - wk.u‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hrho.le, norm_sub_rev wk.lam wk1.lam,
        norm_sub_rev wk.u wk1.u]
    have halg : (rho * Mg * ‖wk1.x - wk.x‖ + rho * ‖wk1.u - wk.u‖ + delta) +
        rho * ‖wk1.u - wk.u‖ + (1 / hp.tau) * ‖wk1.u - wk.u‖ =
        rho * Mg * ‖wk1.x - wk.x‖ + (2 * rho + 1 / hp.tau) * ‖wk1.u - wk.u‖ + delta := by ring
    dsimp only [wk, wk1] at hlam_norm hproj htri halg ⊢
    linarith only [hproj, htri, hlam_norm, halg]
  have hsqrt : Real.sqrt (‖res.1‖ ^ 2 + ‖res.2.1‖ ^ 2) ≤
      d1 * (‖wk1.x - wk.x‖ + ‖wk1.u - wk.u‖) + (Mg + 1) * delta := by
    have h1 := real_sqrt_add_sq_le_ppala (norm_nonneg res.1) (norm_nonneg res.2.1)
    have hdx_max : Lf + Bla * Lg + rho * (Mg + Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta ≤ d1 :=
      le_max_left _ _
    have hdu_max : 2 * rho * (Mg + 1) + 1 / hp.tau ≤ d1 := le_max_right _ _
    have hmul_x : (Lf + Bla * Lg + rho * (Mg + Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta) *
        ‖wk1.x - wk.x‖ ≤ d1 * ‖wk1.x - wk.x‖ :=
      mul_le_mul_of_nonneg_right hdx_max (norm_nonneg _)
    have hmul_u : (2 * rho * (Mg + 1) + 1 / hp.tau) * ‖wk1.u - wk.u‖ ≤
        d1 * ‖wk1.u - wk.u‖ :=
      mul_le_mul_of_nonneg_right hdu_max (norm_nonneg _)
    have halg : ((Lf + Bla * Lg + rho * (Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta) *
          ‖wk1.x - wk.x‖ + 2 * rho * Mg * ‖wk1.u - wk.u‖ + Mg * delta) +
        (rho * Mg * ‖wk1.x - wk.x‖ + (2 * rho + 1 / hp.tau) * ‖wk1.u - wk.u‖ + delta) =
        (Lf + Bla * Lg + rho * (Mg + Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta) *
          ‖wk1.x - wk.x‖ +
          (2 * rho * (Mg + 1) + 1 / hp.tau) * ‖wk1.u - wk.u‖ + (Mg + 1) * delta := by ring
    have halg2 : d1 * ‖wk1.x - wk.x‖ + d1 * ‖wk1.u - wk.u‖ + (Mg + 1) * delta =
        d1 * (‖wk1.x - wk.x‖ + ‖wk1.u - wk.u‖) + (Mg + 1) * delta := by ring
    linarith only [h1, hres1, hres2, hmul_x, hmul_u, halg, halg2]
  exact ⟨hd1, hsqrt⟩

/-- Primal subgradient inclusion and norm error bound for PPALA
(`lem_upper_bound_primal_gradient`, `arxiv.tex:1383-1472`), explicitly including `‖λ_k‖ ≤ B_λ`
and `‖u_k‖ ≤ B_u`. -/
theorem lem_upper_bound_primal_gradient {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Bla Bu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (htraj : IsPPALATrajectory P hp wSeq) (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (k : ℕ) :
    let res := ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k
    let rho := rhoParam hp.alpha hp.beta
    let mul1 := (wSeq (k + 1)).lam + rho • (P.g (wSeq (k + 1)).x + (wSeq (k + 1)).u)
    let d1 := max (Lf + Bla * Lg + rho * (Mg + Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta)
      (2 * rho * (Mg + 1) + 1 / hp.tau)
    0 < d1 ∧
      (∃ v ∈ convexSubdiff P.r (wSeq (k + 1)).x,
        ∃ w ∈ subgradMulSet P.g (wSeq (k + 1)).x mul1,
          ∇ P.f (wSeq (k + 1)).x + v + w = res.1) ∧
      (∃ v ∈ convexSubdiff P.r (wSeq (k + 1)).x,
        gradXppalSmooth P rho (wSeq (k + 1)).x (wSeq (k + 1)).u (wSeq (k + 1)).lam + v =
          res.1) ∧
      Real.sqrt (‖res.1‖ ^ 2 + ‖res.2.1‖ ^ 2) ≤
        d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
          (Mg + 1) * ppalaDelta hp.p hp.q k := by
  dsimp only
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  set rho := rhoParam hp.alpha hp.beta
  set res := ppalaPrimalResidual P rho hp.eta wSeq k
  have hxk1 := ppala_traj_mem_effDom htraj hx0 (k + 1)
  have hLg_diff := (hasLipschitzGradG_iff.mp hLg).2.1 wk1.x hxk1
  have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj k
  have hgrad_x : HasGradientAt
      (fun y ↦ ⟪gradXppalSmooth P rho wk.x wk.u wk.lam, y - wk.x⟫_ℝ +
        (1 / (2 * hp.eta)) * ‖y - wk.x‖ ^ 2)
      (gradXppalSmooth P rho wk.x wk.u wk.lam + (1 / hp.eta) • (wk1.x - wk.x)) wk1.x := by
    have hlin : HasGradientAt (fun y ↦ ⟪gradXppalSmooth P rho wk.x wk.u wk.lam, y - wk.x⟫_ℝ)
        (gradXppalSmooth P rho wk.x wk.u wk.lam) wk1.x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradXppalSmooth P rho wk.x wk.u wk.lam)).hasFDerivAt.comp wk1.x
        ((hasFDerivAt_id (𝕜 := ℝ) wk1.x).sub_const wk.x)
    have hquad : HasGradientAt (fun y ↦ (1 / (2 * hp.eta)) * ‖y - wk.x‖ ^ 2)
        ((1 / hp.eta) • (wk1.x - wk.x)) wk1.x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - wk.x)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) wk1.x :=
        (hasFDerivAt_id (𝕜 := ℝ) wk1.x).sub_const wk.x
      have hsq : HasFDerivAt (fun y ↦ ‖y - wk.x‖ ^ 2)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            ((2 : ℝ) • (wk1.x - wk.x))) wk1.x := by
        convert HasFDerivAt.inner ℝ hsub hsub using 1
        · ext y; rw [real_inner_self_eq_norm_sq]
        · ext h
          simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
            real_inner_smul_right, real_inner_comm]
          ring
      convert hsq.const_mul (1 / (2 * hp.eta)) using 1
      rw [← map_smul, smul_smul]
      congr 2
      field_simp [hp.eta_pos.ne']
    rw [hasGradientAt_iff_hasFDerivAt] at hlin hquad ⊢
    convert hlin.add hquad using 1
    simp only [map_add]
  have hmin_rew : IsMinOn (fun y ↦
      ((⟪gradXppalSmooth P rho wk.x wk.u wk.lam, y - wk.x⟫_ℝ +
        (1 / (2 * hp.eta)) * ‖y - wk.x‖ ^ 2 : ℝ) : EReal) + P.r y) Set.univ wk1.x := by
    have hmin := hstep.1
    rw [isMinOn_iff] at hmin ⊢
    intro y hy
    simpa only [ppalaXSubprobObj_def] using hmin y hy
  have hv_mem : -(gradXppalSmooth P rho wk.x wk.u wk.lam + (1 / hp.eta) • (wk1.x - wk.x)) ∈
      convexSubdiff P.r wk1.x :=
    convexSubdiff_of_isMinOn_add_hasGradientAt_ppala hr hxk1 hmin_rew hgrad_x
  have hv_eq : gradXppalSmooth P rho wk1.x wk1.u wk1.lam +
      (-(gradXppalSmooth P rho wk.x wk.u wk.lam + (1 / hp.eta) • (wk1.x - wk.x))) = res.1 := by
    dsimp only [res]
    rw [ppalaPrimalResidual_def]
    dsimp only [wk, wk1]
    abel
  have hsmooth_ex : ∃ v ∈ convexSubdiff P.r wk1.x,
      gradXppalSmooth P rho wk1.x wk1.u wk1.lam + v = res.1 :=
    ⟨_, hv_mem, hv_eq⟩
  have hsub_ex : ∃ v ∈ convexSubdiff P.r wk1.x,
      ∃ w ∈ subgradMulSet P.g wk1.x (wk1.lam + rho • (P.g wk1.x + wk1.u)),
        ∇ P.f wk1.x + v + w = res.1 := by
    refine ⟨_, hv_mem,
      smoothJacobianTransposeMul P.g wk1.x (wk1.lam + rho • (P.g wk1.x + wk1.u)), ?_, ?_⟩
    · exact smoothJacobianTransposeMul_mem_subgradMulSet_of_differentiableAt _ fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp wk1.x hLg_diff
    · simp only [← hv_eq, gradXppalSmooth_def]
      abel
  have hnorm := lem_upper_bound_primal_gradient_norm hLf hLg hBg htraj hx0 hlam0 hBla hBu k
  dsimp only at hnorm
  exact ⟨hnorm.1, hsub_ex, hsmooth_ex, hnorm.2⟩
end PPALALemmas

end Papers.arxiv_2406_17107
