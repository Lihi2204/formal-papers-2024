module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09894.ConvexDuality
public import Papers.arxiv_2412_09894.OptimalRecovery
public import Papers.arxiv_2412_09894.OptimalRecoveryCore

import Mathlib.Data.EReal.Operations

/-!
# Convex Optimization Programs for Dependent Multiobject Optimal Recovery

This module formalizes the abstract convex optimization characterization of $\ell_\infty$-optimal
affine recovery maps for linearly dependent multiobject model sets and its two main structural
specializations—operator-weighted approximability sets and intersections of convex sets with
convex cones—from Simon Foucart, *Optimal Prediction of Multivalued Functions from Point Samples*
(`arXiv:2412.09894`, v1), under standard Lean axioms.

## Main declarations

- `absProgramFeasible`, `absProgramStrongFeasible`: algebraic and continuous dual feasibility
  predicates for the abstract convex program (`MainOptAbs`).
- `gwce_compAffineRecoveryMap_le_of_absProgramFeasible`,
  `gwce_compAffineRecoveryMap_le_of_absProgramStrongFeasible`,
  `gwce_affineRecoveryMap_le_of_absProgramFeasible`,
  `gwce_affineRecoveryMap_le_of_absProgramStrongFeasible`: unconditional upper bounds on global
  worst-case error from feasible dual certificates.
- `absProgramFeasible_of_gwce_lt`, `absProgramStrongFeasible_of_gwce_lt`: strict-bound dual
  certificate existence under Slater qualification.
- `thmAbs_algebraic`, `thmAbs_topological`: minimax value identity and optimality of program
  minimizers (`ThmAbs`).
- `appSetProgramFeasible`, `appSetProgramFeasible_iff_absProgramStrongFeasible`, `thmAbs4AppSet`:
  tractable dual norm and subspace annihilation program for approximability sets (`ThmAbs4AppSet`).
- `intersectionProgramFeasible`, `intersectionProgramFeasible_to_absProgramStrongFeasible`,
  `absProgramStrongFeasible_to_intersectionProgramFeasible`, `thmIntersection`: dual-cone
  splitting program for convex sets intersected with convex cones (`ThmIntersection`).

## Source correspondence

Corresponds to `main.tex`:
- Subsection `SubSecAbs`, Equation `MainOptAbs`, Theorem `ThmAbs`: `absProgramFeasible`,
  `absProgramStrongFeasible`, `thmAbs_algebraic`, `thmAbs_topological`.
- Subsection `SubSecTwoPart`, Theorem `ThmAbs4AppSet`: `appSetProgramFeasible`, `thmAbs4AppSet`.
- Subsection `SubSecTwoPart`, Theorem `ThmIntersection`: `intersectionProgramFeasible`,
  `thmIntersection`.
-/

public section

open Module Set Filter
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2412_09894

/-! ### Internal helpers -/

private theorem ereal_coe_add_sum_ite_le_coe_iff {N : ℕ} (r₀ rhs : ℝ)
    (P : Fin N → Prop) [DecidablePred P] (a : Fin N → ℝ) :
    ((r₀ : EReal) + ∑ n, if P n then (a n : EReal) else ⊤) ≤ (rhs : EReal) ↔
      (∀ n, P n) ∧ r₀ + ∑ n, a n ≤ rhs := by
  have hconv : (∀ n, P n) → ((r₀ : EReal) + ∑ n, if P n then (a n : EReal) else ⊤) =
      ((r₀ + ∑ n, a n : ℝ) : EReal) := fun hP ↦ by
    have hite : ∀ n, (if P n then (a n : EReal) else ⊤) = (a n : EReal) :=
      fun n ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hP n) h
    rw [Finset.sum_congr rfl fun n _ ↦ hite n, ← EReal.coe_finsetSum, ← EReal.coe_add]
  refine ⟨fun hle ↦ ?_, fun ⟨hP, hsum⟩ ↦ (hconv hP).symm ▸ EReal.coe_le_coe_iff.2 hsum⟩
  have hP : ∀ n, P n := fun n₀ ↦ by
    by_contra hnot
    have hsum_ne_bot : ∀ s : Finset (Fin N), (∑ y ∈ s, if P y then (a y : EReal) else ⊤) ≠ ⊥ := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        have hx_nb : (if P x then (a x : EReal) else ⊤) ≠ ⊥ := by split_ifs <;> simp
        generalize (if P x then (a x : EReal) else ⊤) = e₁ at hx_nb ⊢
        generalize (∑ y ∈ s, if P y then (a y : EReal) else ⊤) = e₂ at ih ⊢
        induction e₁ using EReal.rec <;> induction e₂ using EReal.rec <;> simp_all [← EReal.coe_add]
    have hsum_top : (∑ n, if P n then (a n : EReal) else ⊤) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀),
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact EReal.top_add_of_ne_bot (hsum_ne_bot _)
    rw [hsum_top, add_comm, EReal.top_add_of_ne_bot (EReal.coe_ne_bot r₀)] at hle; simp at hle
  exact ⟨hP, EReal.coe_le_coe_iff.1 ((hconv hP) ▸ hle)⟩

private theorem sum_ite_dual_apply {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (j : Fin N) (φ : Module.Dual ℝ F) (f : Fin N → F) :
    (∑ n : Fin N, (if j = n then φ else 0) (f n)) = φ (f j) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; split_ifs <;> simp_all
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

private theorem ereal_sum_apply_le_sum_supportFun {F : Type*} [AddCommGroup F] [Module ℝ F]
    {N : ℕ} {K : Fin N → Set F} {f : Fin N → F} (hf : ∀ n, f n ∈ K n)
    (η : Fin N → Module.Dual ℝ F) :
    ((∑ n, η n (f n) : ℝ) : EReal) ≤ ∑ n, supportFun (K n) (η n) := by
  rw [EReal.coe_finsetSum]; exact Finset.sum_le_sum fun n _ ↦ le_supportFun_of_mem (hf n)

private theorem absorbent_indepModelSet_shift {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    {K : Fin N → Set F} {f₀ : Fin N → F}
    (habs : ∀ n, Absorbent ℝ {h : F | h + f₀ n ∈ K n}) :
    Absorbent ℝ {h : Fin N → F | h + f₀ ∈ indepModelSet K} := fun u ↦ by
  refine (Filter.eventually_all.2 fun n ↦ habs n (u n)).mono fun t ht ↦ ?_
  choose g hgK htg using fun n ↦ Set.mem_smul_set.1 (Set.singleton_subset_iff.1 (ht n))
  exact Set.singleton_subset_iff.2 ⟨g, fun n ↦ hgK n, funext fun n ↦ htg n⟩

private def matrixFlattenEquiv (M N : ℕ) :
    Matrix (Fin M) (Fin N) ℝ ≃ₗ[ℝ] (Fin (M * N) → ℝ) :=
  let e_pair : Matrix (Fin M) (Fin N) ℝ ≃ₗ[ℝ] (Fin M × Fin N → ℝ) :=
    { toFun := fun y p ↦ y p.1 p.2, invFun := fun g i j ↦ g (i, j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  e_pair.trans (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finProdFinEquiv)

private theorem exists_compAffineRecoveryMap_optimal_of_convex
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N : ℕ} {S : Set (Fin N → F)}
    (hS : Convex ℝ S) (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N) :
    ∃ (c_j : Matrix (Fin M) (Fin N) ℝ) (d_j : ℝ),
      IsOptimalRecovery S (multiObsMap lam) (compQoI γ j) (compAffineRecoveryMap c_j d_j) := by
  let e_MN := matrixFlattenEquiv M N
  obtain ⟨Δ_flat, hΔ_opt, -⟩ :=
    propApp_scalar_affine hS (e_MN.toLinearMap.comp (multiObsMap lam)) (compQoI γ j)
  let Δ_mat : Matrix (Fin M) (Fin N) ℝ →ᵃ[ℝ] ℝ := Δ_flat.comp e_MN.toAffineEquiv.toAffineMap
  obtain ⟨c_j, d_j, hcd⟩ := exists_eq_compAffineRecoveryMap Δ_mat
  refine ⟨c_j, d_j, fun Δ' ↦ ?_⟩
  rw [← hcd]
  have hlhs : gwce S (multiObsMap lam) (compQoI γ j) Δ_mat =
      gwce S (e_MN.toLinearMap.comp (multiObsMap lam)) (compQoI γ j) Δ_flat := rfl
  have hrhs : gwce S (multiObsMap lam) (compQoI γ j) Δ' =
      gwce S (e_MN.toLinearMap.comp (multiObsMap lam)) (compQoI γ j) (Δ' ∘ e_MN.symm) := by
    simp [gwce_def]
  rw [hlhs, hrhs]; exact hΔ_opt (Δ' ∘ e_MN.symm)

private theorem supportFun_indepModelSet_pos_eq
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} (hK_ne : ∀ n, (K n).Nonempty) (A : Matrix (Fin L) (Fin N) ℝ)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N)
    (μ : Fin L → Module.Dual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) :
    let η_c : Module.Dual ℝ (Fin N → F) :=
      (γ j).comp (LinearMap.proj j) - ∑ m, ∑ n, c m n • (lam m).comp (LinearMap.proj n)
    supportFun (indepModelSet K) (η_c - ∑ ℓ, ∑ n, A ℓ n • (μ ℓ).comp (LinearMap.proj n)) =
      ∑ n, supportFun (K n)
        ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ ℓ) := by
  intro η_c
  let ξ : Fin N → Module.Dual ℝ F :=
    fun n ↦ (if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ ℓ
  have hlin : η_c - ∑ ℓ, ∑ n, A ℓ n • (μ ℓ).comp (LinearMap.proj n) =
      ∑ n, (ξ n).comp (LinearMap.proj n) := by
    ext x
    simp only [η_c, ξ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      sum_ite_dual_apply]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    conv_rhs => arg 1; arg 2; rw [Finset.sum_comm]
  rw [hlin, indepModelSet_def, supportFun_iInter_pi K hK_ne ξ]

private theorem supportFun_indepModelSet_neg_eq
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} (hK_ne : ∀ n, (K n).Nonempty) (A : Matrix (Fin L) (Fin N) ℝ)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N)
    (μ : Fin L → Module.Dual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) :
    let η_c : Module.Dual ℝ (Fin N → F) :=
      (γ j).comp (LinearMap.proj j) - ∑ m, ∑ n, c m n • (lam m).comp (LinearMap.proj n)
    supportFun (indepModelSet K) (-η_c - ∑ ℓ, ∑ n, A ℓ n • (μ ℓ).comp (LinearMap.proj n)) =
      ∑ n, supportFun (K n)
        (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ ℓ) := by
  intro η_c
  have hpos := supportFun_indepModelSet_pos_eq hK_ne A lam (-γ) j μ (-c)
  have hη_neg : -η_c = ((-γ) j).comp (LinearMap.proj j) -
      ∑ m, ∑ n, (-c) m n • (lam m).comp (LinearMap.proj n) := by
    ext x; simp [η_c, sub_eq_add_neg]; ring
  have hξ_neg : ∀ n, (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ ℓ) =
      (if j = n then (-γ) j else 0) - ∑ m, (-c) m n • lam m - ∑ ℓ, A ℓ n • μ ℓ :=
    fun n ↦ by ext x; simp [apply_ite, sub_eq_add_neg]
  rw [hη_neg, hpos]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hξ_neg n]

private theorem supportFun_depModelSet_bounds_of_gwce_lt
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) (lam : Fin M → (F →ₗ[ℝ] ℝ))
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N) {c_j : Matrix (Fin M) (Fin N) ℝ} {d_j r : ℝ}
    (hr : 0 ≤ r) (hlt : gwce (depModelSet K A b) (multiObsMap lam) (compQoI γ j)
      (compAffineRecoveryMap c_j d_j) < ENNReal.ofReal r) :
    let η_c : Module.Dual ℝ (Fin N → F) :=
      (γ j).comp (LinearMap.proj j) - ∑ m, ∑ n, c_j m n • (lam m).comp (LinearMap.proj n)
    supportFun {f ∈ indepModelSet K | ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ} η_c ≤
        ((r + d_j : ℝ) : EReal) ∧
      supportFun {f ∈ indepModelSet K | ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ} (-η_c) ≤
        ((r - d_j : ℝ) : EReal) := by
  intro η_c
  have hpt : ∀ f ∈ depModelSet K A b, |η_c f - d_j| ≤ r := fun f hf ↦ by
    have h1 : ‖compQoI γ j f - compAffineRecoveryMap c_j d_j (multiObsMap lam f)‖ₑ ≤
        ENNReal.ofReal r := (le_gwce_of_mem hf).trans hlt.le
    have hdiff :
        compQoI γ j f - compAffineRecoveryMap c_j d_j (multiObsMap lam f) = η_c f - d_j := by
      simp only [compQoI_apply, compAffineRecoveryMap_apply, multiObsMap_apply, η_c,
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, mul_comm (lam _ _) (c_j _ _)]; ring
    rw [hdiff, ← ofReal_norm, Real.norm_eq_abs] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hr).1 h1
  refine ⟨supportFun_le_iff.2 fun f hf ↦ EReal.coe_le_coe_iff.2 ?_,
    supportFun_le_iff.2 fun f hf ↦ EReal.coe_le_coe_iff.2 ?_⟩
  · linarith [(abs_le.1 (hpt f hf)).2]
  · simp only [LinearMap.neg_apply]; linarith [(abs_le.1 (hpt f hf)).1]

private theorem isOptimalRecovery_of_absProgram_bounds
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    (hK : ∀ n, Convex ℝ (K n)) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ))
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hub : ∀ j, gwce (depModelSet K A b) (multiObsMap lam) (compQoI γ j)
      (compAffineRecoveryMap (c j) (d j)) ≤ ENNReal.ofReal (e j))
    (hlb : ∀ (j : Fin N) (c' : Matrix (Fin M) (Fin N) ℝ) (d' r : ℝ), 0 ≤ r →
      gwce (depModelSet K A b) (multiObsMap lam) (compQoI γ j)
        (compAffineRecoveryMap c' d') < ENNReal.ofReal r → e j ≤ r) :
    IsOptimalRecovery (depModelSet K A b) (multiObsMap lam) (multiQoI ⊤ γ)
        (affineRecoveryMap ⊤ c d) ∧
      gwce (depModelSet K A b) (multiObsMap lam) (multiQoI ⊤ γ) (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) := by
  have hcomp : ∀ j : Fin N,
      IsOptimalRecovery (depModelSet K A b) (multiObsMap lam) (compQoI γ j)
          (compAffineRecoveryMap (c j) (d j)) ∧
        gwce (depModelSet K A b) (multiObsMap lam) (compQoI γ j)
          (compAffineRecoveryMap (c j) (d j)) = ENNReal.ofReal (e j) := fun j ↦ by
    obtain ⟨c_opt, d_opt, hopt⟩ :=
      exists_compAffineRecoveryMap_optimal_of_convex (convex_depModelSet hK A b) lam γ j
    set err_j : ℝ≥0∞ :=
      gwce (depModelSet K A b) (multiObsMap lam) (compQoI γ j) (compAffineRecoveryMap c_opt d_opt)
    have he_le_err : ENNReal.ofReal (e j) ≤ err_j := by
      by_cases htop : err_j = ⊤
      · simp [htop]
      · have hreal_le : e j ≤ err_j.toReal := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have hlt : err_j < ENNReal.ofReal (err_j.toReal + ε) := by
            have hlt_r : ENNReal.ofReal err_j.toReal < ENNReal.ofReal (err_j.toReal + ε) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
            rwa [ENNReal.ofReal_toReal htop] at hlt_r
          exact hlb j c_opt d_opt (err_j.toReal + ε) (by positivity) hlt
        calc ENNReal.ofReal (e j) ≤ ENNReal.ofReal err_j.toReal := ENNReal.ofReal_le_ofReal hreal_le
          _ = err_j := ENNReal.ofReal_toReal htop
    refine ⟨fun Δ' ↦ (hub j).trans (he_le_err.trans (hopt Δ')), ?_⟩
    exact le_antisymm (hub j) (he_le_err.trans (hopt (compAffineRecoveryMap (c j) (d j))))
  refine ⟨fun Δ ↦ ?_, ?_⟩
  · rw [gwce_infty_eq_iSup_comp, gwce_infty_eq_iSup_comp]
    exact iSup_mono fun j ↦ (hcomp j).1 (fun y ↦ Δ y j)
  · rw [gwce_infty_eq_iSup_comp]; exact iSup_congr fun j ↦ (hcomp j).2

/-! ### 1. Abstract Convex Optimization Program (`ThmAbs`, `MainOptAbs`) -/

/-- Algebraic dual feasibility for the $j$-th coordinate convex optimization program (`MainOptAbs`)
over $\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$. -/
@[expose] def absProgramFeasible {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    (K : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N)
    (μ_pos μ_neg : Fin L → Module.Dual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  (((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
      ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ≤
    ((e + d : ℝ) : EReal)) ∧
  (((∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
      (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ≤
    ((e - d : ℝ) : EReal))

/-- Defining formula for `absProgramFeasible`. -/
theorem absProgramFeasible_def {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    (K : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N)
    (μ_pos μ_neg : Fin L → Module.Dual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    absProgramFeasible K A b lam γ j μ_pos μ_neg c d e =
      ((((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ≤
        ((e + d : ℝ) : EReal)) ∧
      (((∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ≤
        ((e - d : ℝ) : EReal))) := rfl

/-- Unfolding characterization of `absProgramFeasible`. -/
@[simp, grind =]
theorem absProgramFeasible_iff {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F}
    {lam : Fin M → (F →ₗ[ℝ] ℝ)} {γ : Fin N → (F →ₗ[ℝ] ℝ)} {j : Fin N}
    {μ_pos μ_neg : Fin L → Module.Dual ℝ F} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    absProgramFeasible K A b lam γ j μ_pos μ_neg c d e ↔
      (((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ≤
        ((e + d : ℝ) : EReal)) ∧
      (((∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ≤
        ((e - d : ℝ) : EReal)) := Iff.rfl

/-- Continuous dual feasibility for the $j$-th coordinate convex optimization program (`MainOptAbs`)
over $\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$. -/
@[expose] def absProgramStrongFeasible {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {M N L : ℕ} (K : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F) (j : Fin N)
    (μ_pos μ_neg : Fin L → StrongDual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  (((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
      ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ).toLinearMap ≤
    ((e + d : ℝ) : EReal)) ∧
  (((∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
      (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ).toLinearMap ≤
    ((e - d : ℝ) : EReal))

/-- Defining formula for `absProgramStrongFeasible`. -/
theorem absProgramStrongFeasible_def {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {M N L : ℕ} (K : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F) (j : Fin N)
    (μ_pos μ_neg : Fin L → StrongDual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    absProgramStrongFeasible K A b lam γ j μ_pos μ_neg c d e =
      ((((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ).toLinearMap ≤
        ((e + d : ℝ) : EReal)) ∧
      (((∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ).toLinearMap ≤
        ((e - d : ℝ) : EReal))) := rfl

/-- Unfolding characterization of `absProgramStrongFeasible`. -/
@[simp, grind =]
theorem absProgramStrongFeasible_iff {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F}
    {lam : Fin M → StrongDual ℝ F} {γ : Fin N → StrongDual ℝ F} {j : Fin N}
    {μ_pos μ_neg : Fin L → StrongDual ℝ F} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    absProgramStrongFeasible K A b lam γ j μ_pos μ_neg c d e ↔
      (((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ).toLinearMap ≤
        ((e + d : ℝ) : EReal)) ∧
      (((∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n)
          (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ).toLinearMap ≤
        ((e - d : ℝ) : EReal)) := Iff.rfl

/-- Compatibility between `absProgramStrongFeasible` and `absProgramFeasible` under coercion from
`StrongDual` to `Module.Dual`. -/
theorem absProgramStrongFeasible_iff_absProgramFeasible {F : Type*} [TopologicalSpace F]
    [AddCommGroup F] [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F} {lam : Fin M → StrongDual ℝ F}
    {γ : Fin N → StrongDual ℝ F} {j : Fin N} {μ_pos μ_neg : Fin L → StrongDual ℝ F}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    absProgramStrongFeasible K A b lam γ j μ_pos μ_neg c d e ↔
      absProgramFeasible K A b (fun m ↦ (lam m).toLinearMap) (fun n ↦ (γ n).toLinearMap) j
        (fun ℓ ↦ (μ_pos ℓ).toLinearMap) (fun ℓ ↦ (μ_neg ℓ).toLinearMap) c d e := by
  have hpos : ∀ n,
      ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ).toLinearMap =
      (if j = n then (γ j).toLinearMap else 0) -
        ∑ m, c m n • (lam m).toLinearMap - ∑ ℓ, A ℓ n • (μ_pos ℓ).toLinearMap :=
    fun n ↦ by ext x; simp [apply_ite]
  have hneg : ∀ n,
      (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ).toLinearMap =
      -(if j = n then (γ j).toLinearMap else 0) +
        ∑ m, c m n • (lam m).toLinearMap - ∑ ℓ, A ℓ n • (μ_neg ℓ).toLinearMap :=
    fun n ↦ by ext x; simp [apply_ite]
  simp_rw [absProgramStrongFeasible_iff, absProgramFeasible_iff, hpos, hneg]; rfl

/-- Unconditional weak duality (soundness) for algebraic dual feasibility: any feasible tuple
bounds the $j$-th scalar worst-case error of `compAffineRecoveryMap c d` by `ENNReal.ofReal e`. -/
theorem gwce_compAffineRecoveryMap_le_of_absProgramFeasible
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F} {lam : Fin M → (F →ₗ[ℝ] ℝ)}
    {γ : Fin N → (F →ₗ[ℝ] ℝ)} {j : Fin N} {μ_pos μ_neg : Fin L → Module.Dual ℝ F}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ}
    (hfeas : absProgramFeasible K A b lam γ j μ_pos μ_neg c d e) :
    gwce (depModelSet K A b) (multiObsMap lam) (compQoI γ j) (compAffineRecoveryMap c d) ≤
      ENNReal.ofReal e := by
  rw [gwce_le_iff]; intro f hf; rcases hfeas with ⟨hplus, hminus⟩
  have hb_eq : ∀ μ : Fin L → Module.Dual ℝ F,
      (∑ ℓ, μ ℓ (b ℓ)) = ∑ n, ∑ ℓ, A ℓ n * μ ℓ (f n) := fun μ ↦ by
    have h1 : ∀ ℓ, μ ℓ (b ℓ) = ∑ n, A ℓ n * μ ℓ (f n) :=
      fun ℓ ↦ by rw [← hf.2 ℓ, map_sum]; simp [map_smul, smul_eq_mul]
    simp_rw [h1]; exact Finset.sum_comm
  have hid_pos : (∑ ℓ, μ_pos ℓ (b ℓ)) +
      ∑ n, ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) (f n) =
      γ j (f j) - ∑ m, ∑ n, lam m (f n) * c m n := by
    rw [hb_eq μ_pos]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, sum_ite_dual_apply]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    simp only [mul_comm (c _ _) (lam _ _)]; ring
  have hid_neg : (∑ ℓ, μ_neg ℓ (b ℓ)) +
      ∑ n, (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) (f n) =
      -(γ j (f j) - ∑ m, ∑ n, lam m (f n) * c m n) := by
    rw [hb_eq μ_neg]
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, sum_ite_dual_apply]
    conv_rhs => arg 1; arg 2; rw [Finset.sum_comm]
    simp only [mul_comm (c _ _) (lam _ _)]; ring
  have hle_pos : γ j (f j) - ∑ m, ∑ n, lam m (f n) * c m n ≤ e + d := by
    have h1 := (add_le_add le_rfl (ereal_sum_apply_le_sum_supportFun hf.1 _)).trans hplus
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hid_pos] at h1; exact h1
  have hle_neg : -(γ j (f j) - ∑ m, ∑ n, lam m (f n) * c m n) ≤ e - d := by
    have h1 := (add_le_add le_rfl (ereal_sum_apply_le_sum_supportFun hf.1 _)).trans hminus
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hid_neg] at h1; exact h1
  have habs : |compQoI γ j f - compAffineRecoveryMap c d (multiObsMap lam f)| ≤ e := by
    simp only [compQoI_apply, compAffineRecoveryMap_apply, multiObsMap_apply]
    rw [abs_le]; constructor <;> linarith
  rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal habs

/-- Unconditional weak duality (soundness) for continuous dual feasibility: any feasible tuple
bounds the $j$-th scalar worst-case error of `compAffineRecoveryMap c d` by `ENNReal.ofReal e`. -/
theorem gwce_compAffineRecoveryMap_le_of_absProgramStrongFeasible
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F}
    {lam : Fin M → StrongDual ℝ F} {γ : Fin N → StrongDual ℝ F} {j : Fin N}
    {μ_pos μ_neg : Fin L → StrongDual ℝ F} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ}
    (hfeas : absProgramStrongFeasible K A b lam γ j μ_pos μ_neg c d e) :
    gwce (depModelSet K A b) (multiObsMap (fun m ↦ (lam m).toLinearMap))
        (compQoI (fun n ↦ (γ n).toLinearMap) j) (compAffineRecoveryMap c d) ≤
      ENNReal.ofReal e :=
  gwce_compAffineRecoveryMap_le_of_absProgramFeasible
    (absProgramStrongFeasible_iff_absProgramFeasible.1 hfeas)

/-- Unconditional multiobject $\ell_\infty$ worst-case error bound from coordinatewise algebraic
dual feasibility. -/
theorem gwce_affineRecoveryMap_le_of_absProgramFeasible
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F} {lam : Fin M → (F →ₗ[ℝ] ℝ)}
    {γ : Fin N → (F →ₗ[ℝ] ℝ)} {μ_pos μ_neg : Fin N → Fin L → Module.Dual ℝ F}
    {c : Fin N → Matrix (Fin M) (Fin N) ℝ} {d e : Fin N → ℝ} {e_max : ℝ}
    (hfeas : ∀ j, absProgramFeasible K A b lam γ j (μ_pos j) (μ_neg j) (c j) (d j) (e j))
    (he : ∀ j, e j ≤ e_max) :
    gwce (depModelSet K A b) (multiObsMap lam) (multiQoI ⊤ γ) (affineRecoveryMap ⊤ c d) ≤
      ENNReal.ofReal e_max := by
  rw [gwce_infty_eq_iSup_comp]
  exact iSup_le fun j ↦ (gwce_compAffineRecoveryMap_le_of_absProgramFeasible (hfeas j)).trans
    (ENNReal.ofReal_le_ofReal (he j))

/-- Unconditional multiobject $\ell_\infty$ worst-case error bound from coordinatewise continuous
dual feasibility. -/
theorem gwce_affineRecoveryMap_le_of_absProgramStrongFeasible
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F}
    {lam : Fin M → StrongDual ℝ F} {γ : Fin N → StrongDual ℝ F}
    {μ_pos μ_neg : Fin N → Fin L → StrongDual ℝ F} {c : Fin N → Matrix (Fin M) (Fin N) ℝ}
    {d e : Fin N → ℝ} {e_max : ℝ}
    (hfeas : ∀ j, absProgramStrongFeasible K A b lam γ j (μ_pos j) (μ_neg j) (c j) (d j) (e j))
    (he : ∀ j, e j ≤ e_max) :
    gwce (depModelSet K A b) (multiObsMap (fun m ↦ (lam m).toLinearMap))
        (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) ≤
      ENNReal.ofReal e_max :=
  gwce_affineRecoveryMap_le_of_absProgramFeasible
    (fun j ↦ absProgramStrongFeasible_iff_absProgramFeasible.1 (hfeas j)) he

/-- Under algebraic Slater qualification, any scalar affine map achieving worst-case error
strictly less than `ENNReal.ofReal r` (`0 ≤ r`) admits algebraic dual certificates `μ_pos, μ_neg`
making `(μ_pos, μ_neg, c_j, d_j, r)` `absProgramFeasible`. -/
theorem absProgramFeasible_of_gwce_lt
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    (hK : ∀ n, Convex ℝ (K n)) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N)
    (hSlater : ∃ f₀ : Fin N → F,
      (∀ n, f₀ n ∈ K n ∧ Absorbent ℝ {h : F | h + f₀ n ∈ K n}) ∧
      ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    {c_j : Matrix (Fin M) (Fin N) ℝ} {d_j r : ℝ} (hr : 0 ≤ r)
    (hlt : gwce (depModelSet K A b) (multiObsMap lam) (compQoI γ j)
      (compAffineRecoveryMap c_j d_j) < ENNReal.ofReal r) :
    ∃ μ_pos μ_neg : Fin L → Module.Dual ℝ F,
      absProgramFeasible K A b lam γ j μ_pos μ_neg c_j d_j r := by
  rcases hSlater with ⟨f₀, hf₀K_abs, hf₀A⟩
  have hf₀K : ∀ n, f₀ n ∈ K n := fun n ↦ (hf₀K_abs n).1
  obtain ⟨hsup_pos, hsup_neg⟩ := supportFun_depModelSet_bounds_of_gwce_lt A b lam γ j hr hlt
  let η_c : Module.Dual ℝ (Fin N → F) :=
    (γ j).comp (LinearMap.proj j) - ∑ m, ∑ n, c_j m n • (lam m).comp (LinearMap.proj n)
  have habs := absorbent_indepModelSet_shift fun n ↦ (hf₀K_abs n).2
  obtain ⟨μ_pos, hμ_pos⟩ := lem1_matrix_algebraic A b (convex_indepModelSet hK) η_c hf₀K hf₀A habs
  obtain ⟨μ_neg, hμ_neg⟩ :=
    lem1_matrix_algebraic A b (convex_indepModelSet hK) (-η_c) hf₀K hf₀A habs
  refine ⟨μ_pos, μ_neg, ?_, ?_⟩
  · rw [← supportFun_indepModelSet_pos_eq (fun n ↦ ⟨f₀ n, hf₀K n⟩) A lam γ j μ_pos c_j]
    exact hμ_pos.le.trans hsup_pos
  · rw [← supportFun_indepModelSet_neg_eq (fun n ↦ ⟨f₀ n, hf₀K n⟩) A lam γ j μ_neg c_j]
    exact hμ_neg.le.trans hsup_neg

/-- Under interior Slater qualification, any scalar affine map achieving worst-case error
strictly less than `ENNReal.ofReal r` (`0 ≤ r`) admits continuous dual certificates
`μ_pos, μ_neg` making `(μ_pos, μ_neg, c_j, d_j, r)` `absProgramStrongFeasible`. -/
theorem absProgramStrongFeasible_of_gwce_lt
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    (hK : ∀ n, Convex ℝ (K n)) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F) (j : Fin N)
    (hSlater : ∃ f₀ : Fin N → F,
      (∀ n, f₀ n ∈ interior (K n)) ∧ ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    {c_j : Matrix (Fin M) (Fin N) ℝ} {d_j r : ℝ} (hr : 0 ≤ r)
    (hlt : gwce (depModelSet K A b) (multiObsMap (fun m ↦ (lam m).toLinearMap))
      (compQoI (fun n ↦ (γ n).toLinearMap) j) (compAffineRecoveryMap c_j d_j) < ENNReal.ofReal r) :
    ∃ μ_pos μ_neg : Fin L → StrongDual ℝ F,
      absProgramStrongFeasible K A b lam γ j μ_pos μ_neg c_j d_j r := by
  rcases hSlater with ⟨f₀, hf₀_int, hf₀A⟩
  have hf₀K : ∀ n, f₀ n ∈ K n := fun n ↦ interior_subset (hf₀_int n)
  have hf₀_ind_int : f₀ ∈ interior (indepModelSet K) := by
    have hpi : indepModelSet K = Set.univ.pi K := by ext f; simp
    rw [hpi, interior_pi_set Set.finite_univ]; exact fun n _ ↦ hf₀_int n
  obtain ⟨hsup_pos, hsup_neg⟩ := supportFun_depModelSet_bounds_of_gwce_lt A b
    (fun m ↦ (lam m).toLinearMap) (fun n ↦ (γ n).toLinearMap) j hr hlt
  let η_c : StrongDual ℝ (Fin N → F) :=
    (γ j).comp (ContinuousLinearMap.proj j) -
      ∑ m, ∑ n, c_j m n • (lam m).comp (ContinuousLinearMap.proj n)
  obtain ⟨μ_pos, hμ_pos⟩ :=
    lem1_matrix_topological A b (convex_indepModelSet hK) η_c hf₀_ind_int hf₀A
  obtain ⟨μ_neg, hμ_neg⟩ :=
    lem1_matrix_topological A b (convex_indepModelSet hK) (-η_c) hf₀_ind_int hf₀A
  have hη_lin : η_c.toLinearMap =
      (γ j).toLinearMap.comp (LinearMap.proj j) -
        ∑ m, ∑ n, c_j m n • (lam m).toLinearMap.comp (LinearMap.proj n) := by ext x; simp [η_c]
  rw [hη_lin] at hμ_pos; rw [show (-η_c).toLinearMap = -η_c.toLinearMap from rfl, hη_lin] at hμ_neg
  refine ⟨μ_pos, μ_neg, ?_⟩
  rw [absProgramStrongFeasible_iff_absProgramFeasible]
  refine ⟨?_, ?_⟩
  · rw [← supportFun_indepModelSet_pos_eq (fun n ↦ ⟨f₀ n, hf₀K n⟩) A
      (fun m ↦ (lam m).toLinearMap) (fun n ↦ (γ n).toLinearMap) j
      (fun ℓ ↦ (μ_pos ℓ).toLinearMap) c_j]
    exact hμ_pos.le.trans hsup_pos
  · rw [← supportFun_indepModelSet_neg_eq (fun n ↦ ⟨f₀ n, hf₀K n⟩) A
      (fun m ↦ (lam m).toLinearMap) (fun n ↦ (γ n).toLinearMap) j
      (fun ℓ ↦ (μ_neg ℓ).toLinearMap) c_j]
    exact hμ_neg.le.trans hsup_neg

/-- Algebraic main theorem (`ThmAbs`): under algebraic Slater qualification, coordinatewise
minimizers `(μ_pos j, μ_neg j, c j, d j, e j)` of `absProgramFeasible` assemble via
`affineRecoveryMap ⊤ c d` into an $\ell_\infty$-optimal recovery map over
$\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$ whose worst-case error equals
$\sup_j \mathrm{ofReal}(e_j)$. -/
theorem thmAbs_algebraic
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    (hK : ∀ n, Convex ℝ (K n)) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ))
    (hSlater : ∃ f₀ : Fin N → F,
      (∀ n, f₀ n ∈ K n ∧ Absorbent ℝ {h : F | h + f₀ n ∈ K n}) ∧
      ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    (μ_pos μ_neg : Fin N → Fin L → Module.Dual ℝ F)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j, absProgramFeasible K A b lam γ j (μ_pos j) (μ_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (μ_pos' μ_neg' : Fin L → Module.Dual ℝ F)
      (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      absProgramFeasible K A b lam γ j μ_pos' μ_neg' c' d' e' → e j ≤ e') :
    IsOptimalRecovery (depModelSet K A b) (multiObsMap lam) (multiQoI ⊤ γ)
        (affineRecoveryMap ⊤ c d) ∧
      gwce (depModelSet K A b) (multiObsMap lam) (multiQoI ⊤ γ) (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) :=
  isOptimalRecovery_of_absProgram_bounds hK A b lam γ c d e
    (fun j ↦ gwce_compAffineRecoveryMap_le_of_absProgramFeasible (hfeas j))
    fun j c' d' r hr hlt ↦ by
      obtain ⟨μ_pos', μ_neg', hfeas'⟩ := absProgramFeasible_of_gwce_lt hK A b lam γ j hSlater hr hlt
      exact hmin j μ_pos' μ_neg' c' d' r hfeas'

/-- Topological main theorem (`ThmAbs`): under interior Slater qualification, coordinatewise
minimizers `(μ_pos j, μ_neg j, c j, d j, e j)` of `absProgramStrongFeasible` assemble via
`affineRecoveryMap ⊤ c d` into an $\ell_\infty$-optimal recovery map over
$\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$ whose worst-case error equals
$\sup_j \mathrm{ofReal}(e_j)$. -/
theorem thmAbs_topological
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {M N L : ℕ} {K : Fin N → Set F}
    (hK : ∀ n, Convex ℝ (K n)) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F)
    (hSlater : ∃ f₀ : Fin N → F,
      (∀ n, f₀ n ∈ interior (K n)) ∧ ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    (μ_pos μ_neg : Fin N → Fin L → StrongDual ℝ F)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j, absProgramStrongFeasible K A b lam γ j (μ_pos j) (μ_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (μ_pos' μ_neg' : Fin L → StrongDual ℝ F)
      (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      absProgramStrongFeasible K A b lam γ j μ_pos' μ_neg' c' d' e' → e j ≤ e') :
    IsOptimalRecovery (depModelSet K A b) (multiObsMap (fun m ↦ (lam m).toLinearMap))
        (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) ∧
      gwce (depModelSet K A b) (multiObsMap (fun m ↦ (lam m).toLinearMap))
          (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) :=
  isOptimalRecovery_of_absProgram_bounds hK A b
    (fun m ↦ (lam m).toLinearMap) (fun n ↦ (γ n).toLinearMap) c d e
    (fun j ↦ gwce_compAffineRecoveryMap_le_of_absProgramStrongFeasible (hfeas j))
    fun j c' d' r hr hlt ↦ by
      obtain ⟨μ_pos', μ_neg', hfeas'⟩ :=
        absProgramStrongFeasible_of_gwce_lt hK A b lam γ j hSlater hr hlt
      exact hmin j μ_pos' μ_neg' c' d' r hfeas'

/-! ### 2. Approximability Model Sets (`ThmAbs4AppSet`) -/

/-- Dual norm and subspace annihilation feasibility for the $j$-th coordinate convex program
(`ThmAbs4AppSet`) over operator-weighted approximability sets
$\mathcal{K}_n = \mathcal{K}_{V_n, T_n}$. -/
@[expose] def appSetProgramFeasible {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {M N L : ℕ} (V : Fin N → Submodule ℝ F) (T : Fin N → (F ≃L[ℝ] F))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F) (j : Fin N)
    (μ_pos μ_neg : Fin L → StrongDual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  ((∑ ℓ, μ_pos ℓ (b ℓ)) + ∑ n, ‖((if j = n then γ j else 0) -
      ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ).comp ((T n).symm : F →L[ℝ] F)‖ ≤ e + d) ∧
  (∀ n, ∀ v ∈ V n, ((if j = n then γ j else 0) -
      ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ((T n).symm v) = 0) ∧
  (-(∑ ℓ, μ_neg ℓ (b ℓ)) + ∑ n, ‖((if j = n then γ j else 0) -
      ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ).comp ((T n).symm : F →L[ℝ] F)‖ ≤ e - d) ∧
  (∀ n, ∀ v ∈ V n, ((if j = n then γ j else 0) -
      ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ((T n).symm v) = 0)

/-- Defining formula for `appSetProgramFeasible`. -/
theorem appSetProgramFeasible_def {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {M N L : ℕ} (V : Fin N → Submodule ℝ F) (T : Fin N → (F ≃L[ℝ] F))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F) (j : Fin N)
    (μ_pos μ_neg : Fin L → StrongDual ℝ F) (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    appSetProgramFeasible V T A b lam γ j μ_pos μ_neg c d e =
      (((∑ ℓ, μ_pos ℓ (b ℓ)) + ∑ n, ‖((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ).comp ((T n).symm : F →L[ℝ] F)‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n, ((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ((T n).symm v) = 0) ∧
      (-(∑ ℓ, μ_neg ℓ (b ℓ)) + ∑ n, ‖((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ).comp ((T n).symm : F →L[ℝ] F)‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n, ((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ((T n).symm v) = 0)) := rfl

/-- Unfolding characterization of `appSetProgramFeasible`. -/
@[simp, grind =]
theorem appSetProgramFeasible_iff {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {M N L : ℕ} {V : Fin N → Submodule ℝ F} {T : Fin N → (F ≃L[ℝ] F)}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F} {lam : Fin M → StrongDual ℝ F}
    {γ : Fin N → StrongDual ℝ F} {j : Fin N} {μ_pos μ_neg : Fin L → StrongDual ℝ F}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    appSetProgramFeasible V T A b lam γ j μ_pos μ_neg c d e ↔
      ((∑ ℓ, μ_pos ℓ (b ℓ)) + ∑ n, ‖((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ).comp ((T n).symm : F →L[ℝ] F)‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n, ((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ((T n).symm v) = 0) ∧
      (-(∑ ℓ, μ_neg ℓ (b ℓ)) + ∑ n, ‖((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ).comp ((T n).symm : F →L[ℝ] F)‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n, ((if j = n then γ j else 0) -
          ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ((T n).symm v) = 0) := Iff.rfl

/-- Equivalence between `appSetProgramFeasible` for `(μ_pos, μ_neg, c, d, e)` and
`absProgramStrongFeasible` for `(μ_pos, -μ_neg, c, d, e)` on `K_n = approxSet (V n) (T n)`. -/
theorem appSetProgramFeasible_iff_absProgramStrongFeasible
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {M N L : ℕ}
    {V : Fin N → Submodule ℝ F} {T : Fin N → (F ≃L[ℝ] F)} {A : Matrix (Fin L) (Fin N) ℝ}
    {b : Fin L → F} {lam : Fin M → StrongDual ℝ F} {γ : Fin N → StrongDual ℝ F} {j : Fin N}
    {μ_pos μ_neg : Fin L → StrongDual ℝ F} {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    appSetProgramFeasible V T A b lam γ j μ_pos μ_neg c d e ↔
      absProgramStrongFeasible
        (fun n ↦ approxSet (V n) (T n)) A b lam γ j μ_pos (-μ_neg) c d e := by
  classical
  let ξ_pos : Fin N → StrongDual ℝ F :=
    fun n ↦ (if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ
  let ξ_neg : Fin N → StrongDual ℝ F :=
    fun n ↦ (if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ
  have hneg_eq : ∀ n,
      (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • (-μ_neg) ℓ) = -ξ_neg n :=
    fun n ↦ by dsimp only [ξ_neg]; simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib,
      sub_neg_eq_add]; abel
  have hsum_neg : (∑ ℓ, (-μ_neg) ℓ (b ℓ)) = -∑ ℓ, μ_neg ℓ (b ℓ) := by
    simp [Finset.sum_neg_distrib]
  have hsup_neg : ∀ n, supportFun (approxSet (V n) (T n)) (-ξ_neg n).toLinearMap =
      if ∀ v ∈ V n, ξ_neg n ((T n).symm v) = 0 then
        ((‖(ξ_neg n).comp ((T n).symm : F →L[ℝ] F)‖ : ℝ) : EReal)
      else ⊤ := fun n ↦ by
    rw [supportFun_approxSet (V n) (T n) (-ξ_neg n)]
    have hpred : (∀ v ∈ V n, ((-ξ_neg n).comp ((T n).symm : F →L[ℝ] F)) v = 0) ↔
        ∀ v ∈ V n, ξ_neg n ((T n).symm v) = 0 := by simp
    have hnorm : ‖(-ξ_neg n).comp ((T n).symm : F →L[ℝ] F)‖ =
        ‖(ξ_neg n).comp ((T n).symm : F →L[ℝ] F)‖ := by rw [ContinuousLinearMap.neg_comp, norm_neg]
    by_cases hP : ∀ v ∈ V n, ξ_neg n ((T n).symm v) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpred.2 hP) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hP h, hnorm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpred.1 h) hP,
        ite_eq_right_iff.mpr fun h ↦ absurd h hP]
  rw [appSetProgramFeasible_iff, absProgramStrongFeasible_iff]
  simp only [show ∀ n, (if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ =
    ξ_pos n from fun _ ↦ rfl, supportFun_approxSet, hneg_eq, hsum_neg, hsup_neg]
  rw [ereal_coe_add_sum_ite_le_coe_iff, ereal_coe_add_sum_ite_le_coe_iff]; tauto

/-- Optimal recovery for approximability model sets $\mathcal{K}_n = \mathcal{K}_{V_n, T_n}$
(`ThmAbs4AppSet`): under strict approximability feasibility, coordinatewise minimizers of
`appSetProgramFeasible` yield an $\ell_\infty$-optimal affine recovery map. -/
theorem thmAbs4AppSet
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {M N L : ℕ}
    (V : Fin N → Submodule ℝ F) (T : Fin N → (F ≃L[ℝ] F))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F)
    (hSlater : ∃ f₀ : Fin N → F,
      (∀ n, Metric.infDist (T n (f₀ n)) (V n : Set F) < 1) ∧
      ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    (μ_pos μ_neg : Fin N → Fin L → StrongDual ℝ F)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j, appSetProgramFeasible V T A b lam γ j (μ_pos j) (μ_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (μ_pos' μ_neg' : Fin L → StrongDual ℝ F)
      (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      appSetProgramFeasible V T A b lam γ j μ_pos' μ_neg' c' d' e' → e j ≤ e') :
    IsOptimalRecovery (depModelSet (fun n ↦ approxSet (V n) (T n)) A b)
        (multiObsMap (fun m ↦ (lam m).toLinearMap))
        (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) ∧
      gwce (depModelSet (fun n ↦ approxSet (V n) (T n)) A b)
          (multiObsMap (fun m ↦ (lam m).toLinearMap))
          (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) := by
  rcases hSlater with ⟨f₀, hf₀_dist, hf₀A⟩
  refine thmAbs_topological (fun n ↦ convex_approxSet (V n) (T n)) A b lam γ
    ⟨f₀, fun n ↦ mem_interior_approxSet_of_infDist_lt_one (hf₀_dist n), hf₀A⟩
    μ_pos (fun j ↦ -μ_neg j) c d e
    (fun j ↦ appSetProgramFeasible_iff_absProgramStrongFeasible.1 (hfeas j)) ?_
  intro j μ_pos' μ_neg' c' d' e' hfeas'
  exact hmin j μ_pos' (-μ_neg') c' d' e'
    (by rw [appSetProgramFeasible_iff_absProgramStrongFeasible, neg_neg]; exact hfeas')

/-! ### 3. Model Sets Intersected with Convex Cones (`ThmIntersection`) -/

/-- Dual-cone splitting feasibility for the $j$-th coordinate convex program (`ThmIntersection`)
over intersections $\mathcal{K}_n \cap \mathcal{C}_n$ of convex sets with convex cones. -/
@[expose] def intersectionProgramFeasible {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {M N L : ℕ} (K C : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F) (j : Fin N)
    (μ_pos μ_neg : Fin L → StrongDual ℝ F) (ν_pos ν_neg : Fin N → StrongDual ℝ F)
    (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  (((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n) (ν_pos n).toLinearMap ≤
    ((e + d : ℝ) : EReal)) ∧
  (∀ n, ν_pos n - ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ∈
    strongDualCone (C n)) ∧
  (((-∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n) (ν_neg n).toLinearMap ≤
    ((e - d : ℝ) : EReal)) ∧
  (∀ n, ν_neg n + ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ∈
    strongDualCone (C n))

/-- Defining formula for `intersectionProgramFeasible`. -/
theorem intersectionProgramFeasible_def {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {M N L : ℕ} (K C : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F) (j : Fin N)
    (μ_pos μ_neg : Fin L → StrongDual ℝ F) (ν_pos ν_neg : Fin N → StrongDual ℝ F)
    (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    intersectionProgramFeasible K C A b lam γ j μ_pos μ_neg ν_pos ν_neg c d e =
      ((((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n) (ν_pos n).toLinearMap ≤
          ((e + d : ℝ) : EReal)) ∧
        (∀ n, ν_pos n - ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ∈
          strongDualCone (C n)) ∧
        (((-∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n) (ν_neg n).toLinearMap ≤
          ((e - d : ℝ) : EReal)) ∧
        (∀ n, ν_neg n + ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ∈
          strongDualCone (C n))) := rfl

/-- Unfolding characterization of `intersectionProgramFeasible`. -/
@[simp, grind =]
theorem intersectionProgramFeasible_iff {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] {M N L : ℕ} {K C : Fin N → Set F} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F}
    {lam : Fin M → StrongDual ℝ F} {γ : Fin N → StrongDual ℝ F} {j : Fin N}
    {μ_pos μ_neg : Fin L → StrongDual ℝ F} {ν_pos ν_neg : Fin N → StrongDual ℝ F}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    intersectionProgramFeasible K C A b lam γ j μ_pos μ_neg ν_pos ν_neg c d e ↔
      (((∑ ℓ, μ_pos ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n) (ν_pos n).toLinearMap ≤
        ((e + d : ℝ) : EReal)) ∧
      (∀ n, ν_pos n - ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) ∈
        strongDualCone (C n)) ∧
      (((-∑ ℓ, μ_neg ℓ (b ℓ) : ℝ) : EReal) + ∑ n, supportFun (K n) (ν_neg n).toLinearMap ≤
        ((e - d : ℝ) : EReal)) ∧
      (∀ n, ν_neg n + ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) ∈
        strongDualCone (C n)) := Iff.rfl

/-- Weak duality projection from `intersectionProgramFeasible` to `absProgramStrongFeasible`
over $K_n \cap C_n$ with variable change $\mu^- \mapsto -\mu^-$. -/
theorem intersectionProgramFeasible_to_absProgramStrongFeasible
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K C : Fin N → Set F} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F}
    {lam : Fin M → StrongDual ℝ F} {γ : Fin N → StrongDual ℝ F} {j : Fin N}
    {μ_pos μ_neg : Fin L → StrongDual ℝ F} {ν_pos ν_neg : Fin N → StrongDual ℝ F}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ}
    (hfeas : intersectionProgramFeasible K C A b lam γ j μ_pos μ_neg ν_pos ν_neg c d e) :
    absProgramStrongFeasible (fun n ↦ K n ∩ C n) A b lam γ j μ_pos (-μ_neg) c d e := by
  rcases hfeas with ⟨hpos_ineq, hpos_cone, hneg_ineq, hneg_cone⟩
  refine ⟨?_, ?_⟩
  · refine (add_le_add le_rfl (Finset.sum_le_sum fun n _ ↦ ?_)).trans hpos_ineq
    let η_pos : StrongDual ℝ F :=
      (if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ
    exact (lem2_strongDual_weak (K n) (C n) η_pos).trans
      (iInf_le (fun ξ : {ξ : StrongDual ℝ F // ξ - η_pos ∈ strongDualCone (C n)} ↦
        supportFun (K n) ξ.1.toLinearMap) ⟨ν_pos n, hpos_cone n⟩)
  · have hsum_neg : (∑ ℓ, (-μ_neg) ℓ (b ℓ)) = -∑ ℓ, μ_neg ℓ (b ℓ) := by
      simp [Finset.sum_neg_distrib]
    rw [hsum_neg]
    refine (add_le_add le_rfl (Finset.sum_le_sum fun n _ ↦ ?_)).trans hneg_ineq
    let η_neg : StrongDual ℝ F :=
      -(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • (-μ_neg) ℓ
    have hcone_mem : ν_neg n - η_neg ∈ strongDualCone (C n) := by
      have hrew : ν_neg n - η_neg = ν_neg n +
          ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) := by
        dsimp only [η_neg]; simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib,
          sub_neg_eq_add]; abel
      rw [hrew]; exact hneg_cone n
    exact (lem2_strongDual_weak (K n) (C n) η_neg).trans
      (iInf_le (fun ξ : {ξ : StrongDual ℝ F // ξ - η_neg ∈ strongDualCone (C n)} ↦
        supportFun (K n) ξ.1.toLinearMap) ⟨ν_neg n, hcone_mem⟩)

/-- Strong duality lifting from `absProgramStrongFeasible` on $K_n \cap C_n$ to
`intersectionProgramFeasible` via `lem2_topological` when $f_0 \in K_n \cap C_n$ lies in
$\mathrm{int}(K_n) \cup \mathrm{int}(C_n)$ for each $n$. -/
theorem absProgramStrongFeasible_to_intersectionProgramFeasible
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {M N L : ℕ}
    {K C : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n)) (hC : ∀ n, Convex ℝ (C n))
    (hC_cone : ∀ n, ∀ (t : ℝ), 0 < t → ∀ f ∈ C n, t • f ∈ C n)
    {f₀ : Fin N → F} (hf₀ : ∀ n, f₀ n ∈ K n ∩ C n)
    (hint : ∀ n, f₀ n ∈ interior (K n) ∨ f₀ n ∈ interior (C n))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) (lam : Fin M → StrongDual ℝ F)
    (γ : Fin N → StrongDual ℝ F) (j : Fin N) {μ_pos μ_neg : Fin L → StrongDual ℝ F}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ}
    (hfeas : absProgramStrongFeasible (fun n ↦ K n ∩ C n) A b lam γ j μ_pos μ_neg c d e) :
    ∃ ν_pos ν_neg : Fin N → StrongDual ℝ F,
      intersectionProgramFeasible K C A b lam γ j μ_pos (-μ_neg) ν_pos ν_neg c d e := by
  rcases hfeas with ⟨hpos, hneg⟩
  choose ν_pos hν_pos_cone hν_pos_sup using fun n : Fin N ↦
    lem2_topological (hK n) (hC n) (hC_cone n)
      ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_pos ℓ) (hf₀ n) (hint n)
  choose ν_neg hν_neg_cone hν_neg_sup using fun n : Fin N ↦
    lem2_topological (hK n) (hC n) (hC_cone n)
      (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) (hf₀ n) (hint n)
  refine ⟨ν_pos, ν_neg, ?_, hν_pos_cone, ?_, ?_⟩
  · simp_rw [hν_pos_sup]; exact hpos
  · have hsum_neg : -∑ ℓ, (-μ_neg) ℓ (b ℓ) = ∑ ℓ, μ_neg ℓ (b ℓ) := by
      simp [Finset.sum_neg_distrib]
    rw [hsum_neg]; simp_rw [hν_neg_sup]; exact hneg
  · intro n
    have hrew : ν_neg n +
        ((if j = n then γ j else 0) - ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • (-μ_neg) ℓ) =
        ν_neg n - (-(if j = n then γ j else 0) + ∑ m, c m n • lam m - ∑ ℓ, A ℓ n • μ_neg ℓ) := by
      simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]; abel
    rw [hrew]; exact hν_neg_cone n

/-- Optimal recovery for convex model sets intersected with convex cones (`ThmIntersection`):
under joint interior Slater qualification, coordinatewise minimizers of
`intersectionProgramFeasible` yield an $\ell_\infty$-optimal affine recovery map over
$\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$ with model sets $\mathcal{K}_n \cap \mathcal{C}_n$. -/
theorem thmIntersection
    {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {M N L : ℕ}
    {K C : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n)) (hC : ∀ n, Convex ℝ (C n))
    (hC_cone : ∀ n, ∀ (t : ℝ), 0 < t → ∀ f ∈ C n, t • f ∈ C n)
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → StrongDual ℝ F) (γ : Fin N → StrongDual ℝ F)
    (hSlater : ∃ f₀ : Fin N → F,
      (∀ n, f₀ n ∈ interior (K n) ∧ f₀ n ∈ interior (C n)) ∧
      ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    (μ_pos μ_neg : Fin N → Fin L → StrongDual ℝ F)
    (ν_pos ν_neg : Fin N → Fin N → StrongDual ℝ F)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j, intersectionProgramFeasible K C A b lam γ j
      (μ_pos j) (μ_neg j) (ν_pos j) (ν_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (μ_pos' μ_neg' : Fin L → StrongDual ℝ F)
      (ν_pos' ν_neg' : Fin N → StrongDual ℝ F) (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      intersectionProgramFeasible K C A b lam γ j μ_pos' μ_neg' ν_pos' ν_neg' c' d' e' → e j ≤ e') :
    IsOptimalRecovery (depModelSet (fun n ↦ K n ∩ C n) A b)
        (multiObsMap (fun m ↦ (lam m).toLinearMap))
        (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) ∧
      gwce (depModelSet (fun n ↦ K n ∩ C n) A b)
          (multiObsMap (fun m ↦ (lam m).toLinearMap))
          (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) := by
  rcases hSlater with ⟨f₀, hf₀_int, hf₀A⟩
  have hf₀_inter_int : ∀ n, f₀ n ∈ interior (K n ∩ C n) := fun n ↦ by
    rw [interior_inter]; exact hf₀_int n
  refine thmAbs_topological (fun n ↦ (hK n).inter (hC n)) A b lam γ
    ⟨f₀, hf₀_inter_int, hf₀A⟩ μ_pos (fun j ↦ -μ_neg j) c d e
    (fun j ↦ intersectionProgramFeasible_to_absProgramStrongFeasible (hfeas j)) ?_
  intro j μ_pos' μ_neg' c' d' e' hfeas'
  obtain ⟨ν_pos', ν_neg', hfeas_int⟩ :=
    absProgramStrongFeasible_to_intersectionProgramFeasible hK hC hC_cone
      (fun n ↦ interior_subset (hf₀_inter_int n))
      (fun n ↦ Or.inl (hf₀_int n).1) A b lam γ j hfeas'
  exact hmin j μ_pos' (-μ_neg') ν_pos' ν_neg' c' d' e' hfeas_int

end Papers.arxiv_2412_09894
