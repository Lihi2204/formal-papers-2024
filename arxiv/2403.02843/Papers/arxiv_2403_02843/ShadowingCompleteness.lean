module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2403_02843.PeriodicShadowing

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Completeness Counterexample for Periodic Shadowing and Banach Shadowing Equivalence

This module formalizes the incomplete-normed-space counterexample on finitely supported bilateral
$\ell_p$ sequences showing that sequential completeness is essential for periodic shadowing and
Devaney chaos of generalized hyperbolic operators, together with the equivalence of finite,
positive, and two-sided shadowing on Banach spaces, under standard Lean axioms, following
Nilson C. Bernardes, Blas M. Caraballo, Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris
(`arXiv:2403.02843v2`).

## Main declarations

- **Counterexample without sequential completeness**: `finsuppLpSubmodule`, `counterexShift`,
  `isGenHyperbolic_counterexShift`, `not_isHyperbolic_counterexShift`,
  `periodicPts_counterexShift`, `not_hasPeriodicShadowingTVS_counterexShift`,
  `not_hasStrictPeriodicShadowingTVS_counterexShift`, `isTVSChainRecurrent_counterexShift`,
  `not_isDevaneyChaotic_counterexShift`, `not_isSeqComplete_finsuppLpSubmodule`.
- **Banach-space equivalence of finite, positive, and two-sided shadowing**:
  `hasPositiveShadowingTVS_iff_hasFiniteShadowingTVS_banach`,
  `hasShadowingTVS_iff_hasFiniteShadowingTVS_banach`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 2, lines 566–581 and
731–733, and Section 3, line 928):
- Remark 5 (`\label{CounterexCompleteness}`, lines 566–581): `finsuppLpSubmodule`, `counterexShift`,
  `isGenHyperbolic_counterexShift`, `not_isHyperbolic_counterexShift`,
  `periodicPts_counterexShift`, `not_hasPeriodicShadowingTVS_counterexShift`,
  `not_hasStrictPeriodicShadowingTVS_counterexShift`, `isTVSChainRecurrent_counterexShift`,
  `not_isDevaneyChaotic_counterexShift`, `not_isSeqComplete_finsuppLpSubmodule`.
- Banach shadowing equivalence (`\cite[Theorem~1]{NBerAPerTA}`, lines 731–733 and 928):
  `hasPositiveShadowingTVS_iff_hasFiniteShadowingTVS_banach`,
  `hasShadowingTVS_iff_hasFiniteShadowingTVS_banach`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped Topology Uniformity Pointwise NNReal ENNReal

namespace Papers.arxiv_2403_02843

private lemma clm_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X →L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X ≃L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

/-! ### 1. Counterexample Without Sequential Completeness -/

section CounterexampleWithoutCompleteness

private lemma finsuppLp_add_mem {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜]
    {x y : lp (fun _ : ℤ ↦ 𝕜) p} (hx : Set.Finite {n : ℤ | x n ≠ 0})
    (hy : Set.Finite {n : ℤ | y n ≠ 0}) : Set.Finite {n : ℤ | (x + y) n ≠ 0} :=
  (hx.union hy).subset fun n hn ↦ by
    by_contra h; rw [Set.mem_union, not_or] at h
    exact hn (by simp [not_not.mp h.1, not_not.mp h.2])

private lemma finsuppLp_smul_mem {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] (c : 𝕜)
    {x : lp (fun _ : ℤ ↦ 𝕜) p} (hx : Set.Finite {n : ℤ | x n ≠ 0}) :
    Set.Finite {n : ℤ | (c • x) n ≠ 0} :=
  hx.subset fun n hn hxn ↦ hn (by simp [hxn])

/-- The normed `𝕜`-submodule of `lp (fun _ : ℤ ↦ 𝕜) p` consisting of all finitely supported
bilateral scalar sequences (incomplete as a normed space when `1 ≤ p ≤ ∞`). -/
def finsuppLpSubmodule (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] :
    Submodule 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) where
  carrier := {x : lp (fun _ : ℤ ↦ 𝕜) p | Set.Finite {n : ℤ | x n ≠ 0}}
  zero_mem' := by simp
  add_mem' hx hy := finsuppLp_add_mem hx hy
  smul_mem' c _ hx := finsuppLp_smul_mem c hx

/-- Carrier equality unfolding `finsuppLpSubmodule`. -/
lemma finsuppLpSubmodule_def (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] :
    (finsuppLpSubmodule 𝕜 p : Set (lp (fun _ : ℤ ↦ 𝕜) p)) =
      {x : lp (fun _ : ℤ ↦ 𝕜) p | Set.Finite {n : ℤ | x n ≠ 0}} := by rfl

/-- Membership characterization for `finsuppLpSubmodule`. -/
@[simp, grind =] lemma mem_finsuppLpSubmodule_iff {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜]
    {x : lp (fun _ : ℤ ↦ 𝕜) p} :
    x ∈ finsuppLpSubmodule 𝕜 p ↔ Set.Finite {n : ℤ | x n ≠ 0} := by rfl

private lemma memℓp_of_finite_supp {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] {f : ℤ → 𝕜}
    (hf : Set.Finite {n : ℤ | f n ≠ 0}) : Memℓp (E := fun _ : ℤ ↦ 𝕜) f p :=
  (memℓp_zero hf).of_exponent_ge zero_le

private lemma lp_norm_le_of_comp_le {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    {x y : lp (fun _ : ℤ ↦ 𝕜) p} {C : ℝ} (hC : 0 ≤ C)
    (σ : ℤ ↪ ℤ) (h : ∀ n : ℤ, ‖x n‖ ≤ C * ‖y (σ n)‖) : ‖x‖ ≤ C * ‖y‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases p.trichotomy with rfl | rfl | hp
  · exact absurd rfl hp0
  · exact lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg y)) fun n ↦
      (h n).trans (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 y (σ n)) hC)
  · refine lp.norm_le_of_forall_sum_le hp (mul_nonneg hC (norm_nonneg y)) fun s ↦ ?_
    calc ∑ n ∈ s, ‖x n‖ ^ p.toReal
        ≤ ∑ n ∈ s, (C * ‖y (σ n)‖) ^ p.toReal :=
          Finset.sum_le_sum fun n _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h n) hp.le
      _ = ∑ n ∈ s, C ^ p.toReal * ‖y (σ n)‖ ^ p.toReal :=
          Finset.sum_congr rfl fun n _ ↦ Real.mul_rpow hC (norm_nonneg _)
      _ = C ^ p.toReal * ∑ m ∈ s.map σ, ‖y m‖ ^ p.toReal := by rw [← Finset.mul_sum, Finset.sum_map]
      _ ≤ C ^ p.toReal * ‖y‖ ^ p.toReal :=
          mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp y _) (Real.rpow_nonneg hC _)
      _ = (C * ‖y‖) ^ p.toReal := (Real.mul_rpow hC (norm_nonneg y)).symm

private lemma shift_fwd_supp {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜]
    (x : finsuppLpSubmodule 𝕜 p) :
    Set.Finite {n : ℤ | ((if n + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2) * x.1 (n + 1)) ≠ 0} :=
  (x.2.image (fun m : ℤ ↦ m - 1)).subset fun n hn ↦
    ⟨n + 1, fun h0 ↦ hn (by rw [h0, mul_zero]), by dsimp only; omega⟩

private lemma shift_bwd_supp {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜]
    (x : finsuppLpSubmodule 𝕜 p) :
    Set.Finite {n : ℤ | ((if n ≤ 0 then (2 : 𝕜) else 2⁻¹) * x.1 (n - 1)) ≠ 0} :=
  (x.2.image (fun m : ℤ ↦ m + 1)).subset fun n hn ↦
    ⟨n - 1, fun h0 ↦ hn (by rw [h0, mul_zero]), by dsimp only; omega⟩

private lemma continuous_weighted_shift {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    (w : ℤ → 𝕜) (hw : ∀ n, ‖w n‖ ≤ 2) (σ : ℤ ≃ ℤ)
    (hs : ∀ x : finsuppLpSubmodule 𝕜 p, Set.Finite {n : ℤ | w n * x.1 (σ n) ≠ 0}) :
    Continuous (fun x : finsuppLpSubmodule 𝕜 p ↦
      (⟨⟨fun n ↦ w n * x.1 (σ n), memℓp_of_finite_supp (hs x)⟩, hs x⟩ :
        finsuppLpSubmodule 𝕜 p)) := by
  let L : finsuppLpSubmodule 𝕜 p →ₗ[𝕜] finsuppLpSubmodule 𝕜 p :=
    { toFun := fun x ↦ ⟨⟨fun n ↦ w n * x.1 (σ n), memℓp_of_finite_supp (hs x)⟩, hs x⟩
      map_add' := fun x y ↦ Subtype.ext <| lp.ext <| funext fun n ↦ mul_add _ (x.1 (σ n)) _
      map_smul' := fun c x ↦ Subtype.ext <| lp.ext <| funext fun n ↦ mul_left_comm _ c _ }
  exact (L.mkContinuous 2 fun x ↦
    lp_norm_le_of_comp_le (by norm_num) σ.toEmbedding fun n ↦ by
      change ‖w n * x.1 (σ n)‖ ≤ 2 * ‖x.1 (σ n)‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)).continuous

/-- Invertible weighted backward shift `T((x_n))_n = w_{n+1} x_{n+1}` (with `w_k = 1/2` for `k ≤ 0`
and `w_k = 2` for `k ≥ 1`) on the finitely supported subspace `finsuppLpSubmodule 𝕜 p`. -/
def counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    finsuppLpSubmodule 𝕜 p ≃L[𝕜] finsuppLpSubmodule 𝕜 p where
  toFun x := ⟨⟨fun n ↦ (if n + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2) * x.1 (n + 1),
    memℓp_of_finite_supp (shift_fwd_supp x)⟩, shift_fwd_supp x⟩
  invFun x := ⟨⟨fun n ↦ (if n ≤ 0 then (2 : 𝕜) else 2⁻¹) * x.1 (n - 1),
    memℓp_of_finite_supp (shift_bwd_supp x)⟩, shift_bwd_supp x⟩
  left_inv x := by
    apply Subtype.ext; apply lp.ext; ext n
    change (if n ≤ 0 then (2 : 𝕜) else 2⁻¹) *
      ((if (n - 1) + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2) * x.1 ((n - 1) + 1)) = x.1 n
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    rw [show (n - 1) + 1 = n by omega]; split_ifs <;> field_simp [h2]
  right_inv x := by
    apply Subtype.ext; apply lp.ext; ext n
    change (if n + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2) *
      ((if n + 1 ≤ 0 then (2 : 𝕜) else 2⁻¹) * x.1 ((n + 1) - 1)) = x.1 n
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    rw [show (n + 1) - 1 = n by omega]; split_ifs <;> field_simp [h2]
  map_add' x y := Subtype.ext <| lp.ext <| funext fun n ↦ mul_add _ (x.1 (n + 1)) _
  map_smul' c x := Subtype.ext <| lp.ext <| funext fun n ↦ mul_left_comm _ c _
  continuous_toFun := by
    refine continuous_weighted_shift (fun n ↦ if n + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2)
      (fun n ↦ ?_) (Equiv.addRight 1) shift_fwd_supp
    split_ifs
    · simp; norm_num
    · simp
  continuous_invFun := by
    refine continuous_weighted_shift (fun n ↦ if n ≤ 0 then (2 : 𝕜) else 2⁻¹)
      (fun n ↦ ?_) (Equiv.subRight 1) shift_bwd_supp
    split_ifs
    · simp
    · simp; norm_num

/-- Coordinate formula unfolding `counterexShift`. -/
lemma counterexShift_def (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)]
    (x : finsuppLpSubmodule 𝕜 p) (n : ℤ) :
    ((counterexShift 𝕜 p x : finsuppLpSubmodule 𝕜 p) : lp (fun _ : ℤ ↦ 𝕜) p) n =
      (if n + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2) * (x : lp (fun _ : ℤ ↦ 𝕜) p) (n + 1) := by rfl

/-- Evaluation of `counterexShift 𝕜 p x` at index `n : ℤ`. -/
@[simp, grind =] lemma counterexShift_apply {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    (x : finsuppLpSubmodule 𝕜 p) (n : ℤ) :
    ((counterexShift 𝕜 p x : finsuppLpSubmodule 𝕜 p) : lp (fun _ : ℤ ↦ 𝕜) p) n =
      (if n + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2) * (x : lp (fun _ : ℤ ↦ 𝕜) p) (n + 1) := by rfl

/-- Evaluation of `(counterexShift 𝕜 p).symm x` at index `n : ℤ`. -/
@[simp, grind =] lemma counterexShift_symm_apply {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    (x : finsuppLpSubmodule 𝕜 p) (n : ℤ) :
    (((counterexShift 𝕜 p).symm x : finsuppLpSubmodule 𝕜 p) : lp (fun _ : ℤ ↦ 𝕜) p) n =
      (if n ≤ 0 then (2 : 𝕜) else 2⁻¹) * (x : lp (fun _ : ℤ ↦ 𝕜) p) (n - 1) := by rfl

private def basisVec {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] (m : ℤ) :
    finsuppLpSubmodule 𝕜 p :=
  ⟨lp.single (E := fun _ : ℤ ↦ 𝕜) p m (1 : 𝕜), (Set.finite_singleton m).subset fun n hn ↦ by
    by_contra hne; exact hn (lp.single_apply_ne (E := fun _ : ℤ ↦ 𝕜) p m (1 : 𝕜) hne)⟩

private lemma norm_basisVec {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)] (m : ℤ) :
    ‖(basisVec m : finsuppLpSubmodule 𝕜 p)‖ = 1 := by
  change ‖lp.single (E := fun _ : ℤ ↦ 𝕜) p m (1 : 𝕜)‖ = 1
  rw [lp.norm_single (E := fun _ : ℤ ↦ 𝕜) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) m (1 : 𝕜),
    norm_one]

private lemma counterexShift_basisVec {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)] (m : ℤ) :
    counterexShift 𝕜 p (basisVec m) = (if m ≤ 0 then (2⁻¹ : 𝕜) else 2) • basisVec (m - 1) := by
  apply Subtype.ext; apply lp.ext; ext n
  change (if n + 1 ≤ 0 then (2⁻¹ : 𝕜) else 2) * Pi.single (M := fun _ : ℤ ↦ 𝕜) m (1 : 𝕜) (n + 1) =
    (if m ≤ 0 then (2⁻¹ : 𝕜) else 2) * Pi.single (M := fun _ : ℤ ↦ 𝕜) (m - 1) (1 : 𝕜) n
  by_cases hnm : n + 1 = m
  · subst hnm; rw [Pi.single_eq_same, add_sub_cancel_right, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hnm, Pi.single_eq_of_ne (by omega), mul_zero, mul_zero]

private def truncSubmodule {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] (P : ℤ → Prop) :
    Submodule 𝕜 (finsuppLpSubmodule 𝕜 p) where
  carrier := {x | ∀ n : ℤ, ¬ P n → x.1 n = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  smul_mem' c _ hx n hn := by simp [hx n hn]

private noncomputable def projTruncCLM {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    (P : ℤ → Prop) [DecidablePred P] :
    finsuppLpSubmodule 𝕜 p →L[𝕜] truncSubmodule (𝕜 := 𝕜) (p := p) P :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        have hs : Set.Finite {n : ℤ | (if P n then x.1 n else 0) ≠ 0} :=
          x.2.subset fun n hn h0 ↦ hn (by simp [h0])
        ⟨⟨⟨fun n ↦ if P n then x.1 n else 0, memℓp_of_finite_supp hs⟩, hs⟩,
          fun n hn ↦ ite_eq_right hn⟩
      map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <| lp.ext <| funext fun n ↦ by
        change (if P n then x.1 n + y.1 n else 0) =
          (if P n then x.1 n else 0) + (if P n then y.1 n else 0)
        split_ifs <;> simp
      map_smul' := fun c x ↦ Subtype.ext <| Subtype.ext <| lp.ext <| funext fun n ↦ by
        change (if P n then c * x.1 n else 0) = c * (if P n then x.1 n else 0)
        split_ifs <;> simp }
    1 fun x ↦ lp_norm_le_of_comp_le zero_le_one (Function.Embedding.refl ℤ) fun n ↦ by
      change ‖if P n then x.1 n else 0‖ ≤ 1 * ‖x.1 n‖; rw [one_mul]; split_ifs <;> simp

private abbrev stableSubmodule {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] :=
  truncSubmodule (𝕜 := 𝕜) (p := p) (fun n ↦ n ≤ 0)

private abbrev unstableSubmodule {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] :=
  truncSubmodule (𝕜 := 𝕜) (p := p) (fun n ↦ 1 ≤ n)

private lemma stable_pow_norm_le {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)] (n : ℕ)
    {y : finsuppLpSubmodule 𝕜 p} (hy : y ∈ stableSubmodule) :
    ‖(counterexShift 𝕜 p ^ n) y‖ ≤ (2⁻¹ : ℝ) ^ n * ‖y‖ := by
  induction n generalizing y with
  | zero => simp [cle_one_apply]
  | succ n ih =>
    have hTy_mem : counterexShift 𝕜 p y ∈ stableSubmodule := fun m hm ↦ by
      rw [counterexShift_apply, hy (m + 1) (by omega), mul_zero]
    have hTy_norm : ‖counterexShift 𝕜 p y‖ ≤ (2⁻¹ : ℝ) * ‖y‖ :=
      lp_norm_le_of_comp_le (by norm_num) (Equiv.addRight (1 : ℤ)).toEmbedding fun m ↦ by
        change ‖(counterexShift 𝕜 p y).1 m‖ ≤ (2⁻¹ : ℝ) * ‖y.1 (m + 1)‖
        rw [counterexShift_apply]; by_cases hm0 : m + 1 ≤ 0
        · rw [ite_eq_left hm0, norm_mul, norm_inv, RCLike.norm_ofNat]
        · rw [hy (m + 1) hm0, mul_zero, norm_zero, mul_zero]
    rw [pow_succ, cle_mul_apply]
    exact (ih hTy_mem).trans ((mul_le_mul_of_nonneg_left hTy_norm (by positivity)).trans_eq
      (by rw [pow_succ]; ring))

private lemma unstable_symm_pow_norm_le {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)] (n : ℕ)
    {z : finsuppLpSubmodule 𝕜 p} (hz : z ∈ unstableSubmodule) :
    ‖((counterexShift 𝕜 p).symm ^ n) z‖ ≤ (2⁻¹ : ℝ) ^ n * ‖z‖ := by
  induction n generalizing z with
  | zero => simp [cle_one_apply]
  | succ n ih =>
    have hSz_mem : (counterexShift 𝕜 p).symm z ∈ unstableSubmodule := fun m hm ↦ by
      rw [counterexShift_symm_apply, hz (m - 1) (by omega), mul_zero]
    have hSz_norm : ‖(counterexShift 𝕜 p).symm z‖ ≤ (2⁻¹ : ℝ) * ‖z‖ :=
      lp_norm_le_of_comp_le (by norm_num) (Equiv.subRight (1 : ℤ)).toEmbedding fun m ↦ by
        change ‖((counterexShift 𝕜 p).symm z).1 m‖ ≤ (2⁻¹ : ℝ) * ‖z.1 (m - 1)‖
        rw [counterexShift_symm_apply]; by_cases hm0 : 1 ≤ m - 1
        · rw [ite_eq_right (by omega : ¬ m ≤ 0), norm_mul, norm_inv, RCLike.norm_ofNat]
        · rw [hz (m - 1) hm0, mul_zero, norm_zero, mul_zero]
    rw [pow_succ, cle_mul_apply]
    exact (ih hSz_mem).trans ((mul_le_mul_of_nonneg_left hSz_norm (by positivity)).trans_eq
      (by rw [pow_succ]; ring))

/-- The weighted backward shift `counterexShift 𝕜 p` on `finsuppLpSubmodule 𝕜 p` is generalized
hyperbolic. -/
theorem isGenHyperbolic_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    IsGenHyperbolic
      (counterexShift 𝕜 p : finsuppLpSubmodule 𝕜 p →L[𝕜] finsuppLpSubmodule 𝕜 p) := by
  have hsum : IsTopDirectSum2 (stableSubmodule (𝕜 := 𝕜) (p := p))
      (unstableSubmodule (𝕜 := 𝕜) (p := p)) :=
    IsTopDirectSum2.of_projections (projTruncCLM (fun n ↦ n ≤ 0)) (projTruncCLM (fun n ↦ 1 ≤ n))
      (fun x ↦ Subtype.ext <| lp.ext <| funext fun n ↦ by
        change (if n ≤ 0 then x.1 n else 0) + (if 1 ≤ n then x.1 n else 0) = x.1 n
        by_cases hn : n ≤ 0 <;> simp [hn, show (1 ≤ n) ↔ ¬ n ≤ 0 by omega])
      (fun y ↦ Subtype.ext <| Subtype.ext <| lp.ext <| funext fun n ↦ by
        change (if n ≤ 0 then y.1.1 n else 0) = y.1.1 n
        by_cases hn : n ≤ 0
        · simp [hn]
        · rw [ite_eq_right hn, y.2 n hn])
      (fun z ↦ Subtype.ext <| Subtype.ext <| lp.ext <| funext fun n ↦ by
        change (if 1 ≤ n then z.1.1 n else 0) = z.1.1 n
        by_cases hn : 1 ≤ n
        · simp [hn]
        · rw [ite_eq_right hn, z.2 n hn])
      (fun y ↦ Subtype.ext <| Subtype.ext <| lp.ext <| funext fun n ↦ by
        change (if 1 ≤ n then y.1.1 n else 0) = 0
        by_cases hn : 1 ≤ n
        · rw [ite_eq_left hn, y.2 n (by omega)]
        · simp [hn])
      (fun z ↦ Subtype.ext <| Subtype.ext <| lp.ext <| funext fun n ↦ by
        change (if n ≤ 0 then z.1.1 n else 0) = 0
        by_cases hn : n ≤ 0
        · rw [ite_eq_left hn, z.2 n (by omega)]
        · simp [hn])
  refine ⟨stableSubmodule, unstableSubmodule,
    (isGenHyperbolicSplitting_cle_normed_iff (counterexShift 𝕜 p) _ _).mpr
      ⟨hsum, fun y hy m hm ↦ by rw [counterexShift_apply, hy (m + 1) (by omega), mul_zero],
        fun z hz m hm ↦ by rw [counterexShift_symm_apply, hz (m - 1) (by omega), mul_zero],
        1, zero_lt_one, 2⁻¹, by constructor <;> norm_num,
        fun n ↦ ⟨fun y ↦ by rw [one_mul]; exact stable_pow_norm_le n y.2,
          fun z ↦ by rw [one_mul]; exact unstable_symm_pow_norm_le n z.2⟩⟩⟩

private lemma tendsto_of_shift_geom {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    {S : finsuppLpSubmodule 𝕜 p ≃L[𝕜] finsuppLpSubmodule 𝕜 p}
    {x : finsuppLpSubmodule 𝕜 p} {K : ℕ}
    (hb : ∀ r : ℕ, ‖(S ^ r) ((S ^ K) x)‖ ≤ (2⁻¹ : ℝ) ^ r * ‖(S ^ K) x‖) :
    Filter.Tendsto (fun n : ℕ ↦ (S ^ n) x) Filter.atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat K, Metric.tendsto_atTop]
  intro ε hε
  have hlim :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_const
      ‖(S ^ K) x‖
  rw [zero_mul] at hlim
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨R, fun r hr ↦ ?_⟩
  have hR' := hR r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR'
  rw [dist_zero_right, pow_add, cle_mul_apply]
  exact lt_of_le_of_lt (hb r) hR'

private lemma tendsto_counterexShift_pow_zero {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)]
    (x : finsuppLpSubmodule 𝕜 p) :
    Filter.Tendsto (fun n : ℕ ↦ (counterexShift 𝕜 p ^ n) x) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((counterexShift 𝕜 p).symm ^ n) x) Filter.atTop (𝓝 0) := by
  classical
  let K : ℕ := (x.2.toFinset.sup fun m ↦ m.natAbs) + 1
  have hzero_out : ∀ m : ℤ, K ≤ m.natAbs → x.1 m = 0 := fun m hm ↦ by
    by_contra hne
    have hle : m.natAbs ≤ x.2.toFinset.sup fun r ↦ r.natAbs :=
      Finset.le_sup (f := fun r : ℤ ↦ r.natAbs) (x.2.mem_toFinset.mpr hne)
    dsimp [K] at hm; omega
  have hfwd_supp : ∀ (k : ℕ) (n : ℤ), x.1 (n + k) = 0 → ((counterexShift 𝕜 p ^ k) x).1 n = 0 := by
    intro k; induction k with
    | zero => intro n hn; simpa [cle_one_apply] using hn
    | succ k ih =>
      intro n hn; rw [pow_succ', cle_mul_apply, counterexShift_apply,
        ih (n + 1) (by convert hn using 2; omega), mul_zero]
  have hbwd_supp : ∀ (k : ℕ) (n : ℤ),
      x.1 (n - k) = 0 → (((counterexShift 𝕜 p).symm ^ k) x).1 n = 0 := by
    intro k; induction k with
    | zero => intro n hn; simpa [cle_one_apply] using hn
    | succ k ih =>
      intro n hn; rw [pow_succ', cle_mul_apply, counterexShift_symm_apply,
        ih (n - 1) (by convert hn using 2; omega), mul_zero]
  exact ⟨tendsto_of_shift_geom fun r ↦
      stable_pow_norm_le r (fun n hn ↦ hfwd_supp K n (hzero_out (n + K) (by omega))),
    tendsto_of_shift_geom fun r ↦
      unstable_symm_pow_norm_le r (fun n hn ↦ hbwd_supp K n (hzero_out (n - K) (by omega)))⟩

/-- Although `counterexShift 𝕜 p` is generalized hyperbolic, it is not hyperbolic. -/
theorem not_isHyperbolic_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    ¬ IsHyperbolic
      (counterexShift 𝕜 p : finsuppLpSubmodule 𝕜 p →L[𝕜] finsuppLpSubmodule 𝕜 p) := by
  rintro ⟨M, N, hsplit⟩
  have hY : ∀ i : Fin 2, ∀ w ∈ twoSubmodules M N i,
      counterexShift 𝕜 p w ∈ twoSubmodules M N i := fun i ↦ by
    fin_cases i
    · exact hsplit.1.2.1
    · exact hsplit.2
  obtain ⟨hsum, hM, hN, c, _, t, ht, hb⟩ :=
    (isHyperbolicSplitting_cle_normed_iff (counterexShift 𝕜 p) M N).mp hsplit
  let e₀ : finsuppLpSubmodule 𝕜 p := basisVec 0
  let y : M := hsum.projM e₀; let z : N := hsum.projN e₀
  have he₀ : (y : finsuppLpSubmodule 𝕜 p) + (z : finsuppLpSubmodule 𝕜 p) = e₀ :=
    hsum.coe_projM_add_coe_projN e₀
  have hmem : ∀ n : ℕ, (counterexShift 𝕜 p ^ n) y.1 ∈ M ∧ (counterexShift 𝕜 p ^ n) z.1 ∈ N ∧
      ((counterexShift 𝕜 p).symm ^ n) y.1 ∈ M ∧ ((counterexShift 𝕜 p).symm ^ n) z.1 ∈ N := by
    intro n; induction n with
    | zero => simp [cle_one_apply, y.2, z.2]
    | succ n ih =>
      rw [pow_succ', pow_succ', cle_mul_apply, cle_mul_apply]
      exact ⟨hM _ ih.1, hN _ ih.2.1,
        hsum.symm_mem_of_mem (counterexShift 𝕜 p) hY 0 ih.2.2.1,
        hsum.symm_mem_of_mem (counterexShift 𝕜 p) hY 1 ih.2.2.2⟩
  obtain ⟨hfwd, hbwd⟩ := tendsto_counterexShift_pow_zero e₀
  have ht_lim : Filter.Tendsto (fun n : ℕ ↦ t ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2
  have hz_tend : Filter.Tendsto (fun n : ℕ ↦ (counterexShift 𝕜 p ^ n) z.1) Filter.atTop (𝓝 0) := by
    have hcomp := (hsum.pN.continuous.tendsto 0).comp hfwd; rw [map_zero] at hcomp
    refine hcomp.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
    rw [← he₀, map_add, map_add, hsum.pN_eq_zero_of_mem (hmem n).1,
      hsum.pN_eq_self_of_mem (hmem n).2.1, zero_add]
  have hy_tend : Filter.Tendsto (fun n : ℕ ↦ ((counterexShift 𝕜 p).symm ^ n) y.1)
      Filter.atTop (𝓝 0) := by
    have hcomp := (hsum.pM.continuous.tendsto 0).comp hbwd; rw [map_zero] at hcomp
    refine hcomp.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
    rw [← he₀, map_add, map_add, hsum.pM_eq_self_of_mem (hmem n).2.2.1,
      hsum.pM_eq_zero_of_mem (hmem n).2.2.2, add_zero]
  have hz_zero : z.1 = 0 := norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (ht_lim.const_mul c).mul hz_tend.norm) (Filter.Eventually.of_forall fun n ↦ by
      have hinv : ((counterexShift 𝕜 p).symm ^ n) ((counterexShift 𝕜 p ^ n) z.1) = z.1 := by
        change ((counterexShift 𝕜 p)⁻¹ ^ n * counterexShift 𝕜 p ^ n) z.1 = z.1
        rw [inv_pow, inv_mul_cancel, cle_one_apply]
      calc ‖z.1‖ = ‖((counterexShift 𝕜 p).symm ^ n) ((counterexShift 𝕜 p ^ n) z.1)‖ := by rw [hinv]
        _ ≤ c * t ^ n * ‖(counterexShift 𝕜 p ^ n) z.1‖ := (hb n).2 ⟨_, (hmem n).2.1⟩))
  have hy_zero : y.1 = 0 := norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (ht_lim.const_mul c).mul hy_tend.norm) (Filter.Eventually.of_forall fun n ↦ by
      have hinv : (counterexShift 𝕜 p ^ n) (((counterexShift 𝕜 p).symm ^ n) y.1) = y.1 := by
        change (counterexShift 𝕜 p ^ n * (counterexShift 𝕜 p)⁻¹ ^ n) y.1 = y.1
        rw [inv_pow, mul_inv_cancel, cle_one_apply]
      calc ‖y.1‖ = ‖(counterexShift 𝕜 p ^ n) (((counterexShift 𝕜 p).symm ^ n) y.1)‖ := by rw [hinv]
        _ ≤ c * t ^ n * ‖((counterexShift 𝕜 p).symm ^ n) y.1‖ := (hb n).1 ⟨_, (hmem n).2.2.1⟩))
  have h1 : ‖e₀‖ = 1 := norm_basisVec 0
  rw [← he₀, hy_zero, hz_zero, add_zero, norm_zero] at h1; exact one_ne_zero h1.symm

/-- Zero is the unique periodic point of `counterexShift 𝕜 p`. -/
theorem periodicPts_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    Function.periodicPts ⇑(counterexShift 𝕜 p) = {0} := by
  refine Set.Subset.antisymm (fun x ⟨k, hk, hkx⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨1, zero_lt_one, map_zero (counterexShift 𝕜 p)⟩)
  have hkx' : (counterexShift 𝕜 p ^ k) x = x := by
    rwa [Dynamics.cle_pow_apply_eq_clm_pow_apply, Dynamics.clm_pow_apply_eq_iterate]
  have hper : ∀ m : ℕ, (counterexShift 𝕜 p ^ (k * m)) x = x := by
    intro m; induction m with
    | zero => simp [cle_one_apply]
    | succ m ih => rw [Nat.mul_succ, add_comm, pow_add, cle_mul_apply, ih, hkx']
  have hmul : Filter.Tendsto (fun m : ℕ ↦ k * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by nlinarith⟩
  have hsub : Filter.Tendsto (fun m : ℕ ↦ (counterexShift 𝕜 p ^ (k * m)) x) Filter.atTop (𝓝 0) :=
    (tendsto_counterexShift_pow_zero x).1.comp hmul
  have hconst : Filter.Tendsto (fun m : ℕ ↦ (counterexShift 𝕜 p ^ (k * m)) x) Filter.atTop (𝓝 x) :=
    by simpa only [hper] using (tendsto_const_nhds (x := x))
  exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hconst hsub)

private lemma shift_pow_basisVec_pos {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)] (m : ℕ) :
    ∀ r ≤ m, (counterexShift 𝕜 p ^ r) (basisVec (m : ℤ)) =
      (2 : 𝕜) ^ r • basisVec ((m : ℤ) - r) := by
  intro r hr; induction r with
  | zero => simp [cle_one_apply]
  | succ r ih =>
    rw [pow_succ', cle_mul_apply, ih (le_of_lt (Nat.lt_of_succ_le hr)), map_smul,
      counterexShift_basisVec, ite_eq_right (by omega : ¬ (m : ℤ) - r ≤ 0), smul_smul, pow_succ,
      mul_comm]
    congr 2; omega

private lemma shift_pow_basisVec_nonpos {𝕜 : Type*} {p : ℝ≥0∞} [RCLike 𝕜] [Fact (1 ≤ p)] (s : ℕ) :
    (counterexShift 𝕜 p ^ s) (basisVec (0 : ℤ)) = (2⁻¹ : 𝕜) ^ s • basisVec (-(s : ℤ)) := by
  induction s with
  | zero => simp [cle_one_apply]
  | succ s ih =>
    rw [pow_succ', cle_mul_apply, ih, map_smul, counterexShift_basisVec,
      ite_eq_left (by omega : -(s : ℤ) ≤ 0), smul_smul, pow_succ, mul_comm]
    congr 2; omega

/-- `counterexShift 𝕜 p` fails to have the periodic shadowing property. -/
theorem not_hasPeriodicShadowingTVS_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜]
    [Fact (1 ≤ p)] :
    ¬ HasPeriodicShadowingTVS
      (counterexShift 𝕜 p : finsuppLpSubmodule 𝕜 p →L[𝕜] finsuppLpSubmodule 𝕜 p) := by
  let T : finsuppLpSubmodule 𝕜 p →L[𝕜] finsuppLpSubmodule 𝕜 p := counterexShift 𝕜 p
  intro hper
  obtain ⟨U, hU, hshad⟩ :=
    hper.exists_periodicPt_of_cycle (Metric.ball_mem_nhds (0 : finsuppLpSubmodule 𝕜 p) zero_lt_one)
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
  have h0U : (0 : finsuppLpSubmodule 𝕜 p) ∈ U := mem_of_mem_nhds hU
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop
      (1 / δ + 2)).exists
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq; have : (0 : ℝ) < 1 / δ := by positivity
    linarith [hm]
  have h2mδ : 1 < (2 : ℝ) ^ m * δ := (div_lt_iff₀ hδ_pos).mp (by linarith)
  let v₀ : finsuppLpSubmodule 𝕜 p := (δ : 𝕜) • basisVec (m : ℤ)
  let k : ℕ := 2 * m + 2
  let z : ℕ → finsuppLpSubmodule 𝕜 p := fun j ↦ if j = 0 ∨ k ≤ j then 0 else (T ^ (j - 1)) v₀
  have hz0 : z 0 = 0 := by simp [z]
  have hzk : z k = 0 := by simp [z]
  have hcyc : IsTVSCycle T U k z := by
    refine ⟨⟨by omega, fun j hj ↦ ?_⟩, hzk.trans hz0.symm⟩
    by_cases hj0 : j = 0
    · subst hj0
      have hk1 : ¬ (1 = 0 ∨ k ≤ 1) := by omega
      have hz1 : z 1 = v₀ := by dsimp only [z]; rw [ite_eq_right hk1]; simp
      rw [hz0, hz1, map_zero, zero_sub]; apply hballU; dsimp [v₀, δ]
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (half_pos hε), norm_basisVec, mul_one]; linarith
    · by_cases hj_last : j = 2 * m + 1
      · subst hj_last
        simp only [z, show ¬ (2 * m + 1 = 0 ∨ k ≤ 2 * m + 1) by omega,
          show k ≤ 2 * m + 1 + 1 by omega, or_true, ↓reduceIte, sub_zero, Nat.add_sub_cancel]
        have hpow_end : T ((T ^ (2 * m)) v₀) = ((2⁻¹ * δ : ℝ) : 𝕜) • basisVec (-(m + 1 : ℤ)) := by
          have h1 : T ((T ^ (2 * m)) v₀) = (counterexShift 𝕜 p ^ (2 * m + 1)) v₀ := by
            rw [← clm_mul_apply, ← pow_succ', ← Dynamics.cle_pow_apply_eq_clm_pow_apply]
          rw [h1, show 2 * m + 1 = (m + 1) + m by omega, pow_add, cle_mul_apply]; dsimp [v₀]
          rw [map_smul, shift_pow_basisVec_pos m m le_rfl, sub_self, map_smul, map_smul,
            shift_pow_basisVec_nonpos (m + 1), smul_smul, smul_smul]; congr 1
          have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
          have hpow2 : (2 : 𝕜) ^ m * (2⁻¹ : 𝕜) ^ m = 1 := by
            rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero m h2)]
          push_cast
          calc (δ : 𝕜) * (2 : 𝕜) ^ m * (2⁻¹ : 𝕜) ^ (m + 1)
              = (2⁻¹ : 𝕜) * (δ : 𝕜) * ((2 : 𝕜) ^ m * (2⁻¹ : 𝕜) ^ m) := by rw [pow_succ]; ring
            _ = (2⁻¹ : 𝕜) * (δ : 𝕜) := by rw [hpow2, mul_one]
        rw [hpow_end]; apply hballU
        rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (by positivity), norm_basisVec, mul_one]; dsimp [δ]; linarith
      · simp only [z, show ¬ (j = 0 ∨ k ≤ j) by omega, show ¬ (j + 1 = 0 ∨ k ≤ j + 1) by omega,
          ↓reduceIte, Nat.add_sub_cancel]
        have hstep : (T ^ j) v₀ = T ((T ^ (j - 1)) v₀) := by
          conv_lhs => rw [← show j - 1 + 1 = j by omega, pow_succ', clm_mul_apply]
        rw [hstep, sub_self]; exact h0U
  obtain ⟨a, ha_per, _, ha_lt⟩ := hshad k z hcyc
  have ha0 : a = 0 := Set.mem_singleton_iff.mp (periodicPts_counterexShift 𝕜 p ▸ ha_per)
  have hmid := ha_lt (m + 1) (by omega)
  simp only [z, show ¬ (m + 1 = 0 ∨ k ≤ m + 1) by omega, ↓reduceIte, Nat.add_sub_cancel, ha0,
    map_zero, sub_zero, Metric.mem_ball, dist_zero_right] at hmid
  have hzm1 : (T ^ m) v₀ = (((2 : ℝ) ^ m * δ : ℝ) : 𝕜) • basisVec 0 := by
    rw [← Dynamics.cle_pow_apply_eq_clm_pow_apply]; dsimp [v₀]
    rw [map_smul, shift_pow_basisVec_pos m m le_rfl, sub_self, smul_smul]; congr 1; push_cast; ring
  rw [hzm1, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), norm_basisVec,
    mul_one] at hmid
  linarith

/-- `counterexShift 𝕜 p` fails to have the strict periodic shadowing property. -/
theorem not_hasStrictPeriodicShadowingTVS_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜]
    [Fact (1 ≤ p)] :
    ¬ HasStrictPeriodicShadowingTVS
      (counterexShift 𝕜 p : finsuppLpSubmodule 𝕜 p →L[𝕜] finsuppLpSubmodule 𝕜 p) :=
  fun h ↦ not_hasPeriodicShadowingTVS_counterexShift 𝕜 p h.hasPeriodicShadowingTVS

/-- Every vector in `finsuppLpSubmodule 𝕜 p` is chain recurrent for `counterexShift 𝕜 p`. -/
theorem isTVSChainRecurrent_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    IsTVSChainRecurrent
      (counterexShift 𝕜 p : finsuppLpSubmodule 𝕜 p →L[𝕜] finsuppLpSubmodule 𝕜 p) := by
  let T : finsuppLpSubmodule 𝕜 p →L[𝕜] finsuppLpSubmodule 𝕜 p := counterexShift 𝕜 p
  rw [isTVSChainRecurrent_iff_forall]
  intro x U hU
  have h0U : (0 : finsuppLpSubmodule 𝕜 p) ∈ U := mem_of_mem_nhds hU
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨hfwd, hbwd⟩ := tendsto_counterexShift_pow_zero x
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hfwd ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hbwd ε hε
  let m : ℕ := max 2 (max N₁ (N₂ + 1))
  have hmN₁ : N₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmN₂ : N₂ ≤ m - 1 := by
    have : N₂ + 1 ≤ m := le_trans (le_max_right N₁ (N₂ + 1)) (le_max_right 2 _)
    omega
  let z : ℕ → finsuppLpSubmodule 𝕜 p := fun j ↦
    if j < m then (counterexShift 𝕜 p ^ j) x
    else if j = m then 0
    else ((counterexShift 𝕜 p).symm ^ (2 * m - j)) x
  have hz0 : z 0 = x := by simp [z, show 0 < m by omega, cle_one_apply]
  have hzk : z (2 * m) = x := by
    simp [z, show ¬ 2 * m < m by omega, show ¬ 2 * m = m by omega, cle_one_apply]
  refine ⟨2 * m, z, ⟨⟨by omega, fun j hj ↦ ?_⟩, hzk.trans hz0.symm⟩, hz0⟩
  by_cases h1 : j + 1 < m
  · have hj_m : j < m := by omega
    simp only [z, hj_m, h1, ↓reduceIte]
    change counterexShift 𝕜 p ((counterexShift 𝕜 p ^ j) x) -
      (counterexShift 𝕜 p ^ (j + 1)) x ∈ U
    rw [pow_succ', cle_mul_apply, sub_self]; exact h0U
  · by_cases h2 : j < m
    · have hj1_eq : j + 1 = m := by omega
      have hzl : z j = (counterexShift 𝕜 p ^ j) x := ite_eq_left h2
      have hzr : z (j + 1) = 0 := by rw [hj1_eq]; simp [z]
      rw [hzl, hzr, sub_zero]
      change counterexShift 𝕜 p ((counterexShift 𝕜 p ^ j) x) ∈ U
      have hpow_m : counterexShift 𝕜 p ((counterexShift 𝕜 p ^ j) x) =
          (counterexShift 𝕜 p ^ m) x := by
        conv_rhs => rw [← hj1_eq, pow_succ', cle_mul_apply]
      rw [hpow_m]; exact hballU (by simpa [dist_zero_right] using hN₁ m hmN₁)
    · by_cases h3 : j = m
      · have hzl : z j = 0 := by rw [h3]; simp [z]
        have hzr : z (j + 1) = ((counterexShift 𝕜 p).symm ^ (m - 1)) x := by
          rw [h3]
          simp [z, show ¬ m + 1 < m by omega, show 2 * m - (m + 1) = m - 1 by omega]
        rw [hzl, hzr, map_zero, zero_sub]
        exact hballU (by simpa [dist_zero_right, norm_neg] using hN₂ (m - 1) hmN₂)
      · simp only [z, h2, h3, show ¬ j + 1 < m by omega, show ¬ j + 1 = m by omega, ↓reduceIte,
          show 2 * m - j = (2 * m - (j + 1)) + 1 by omega]
        change counterexShift 𝕜 p (((counterexShift 𝕜 p).symm ^ ((2 * m - (j + 1)) + 1)) x) -
          ((counterexShift 𝕜 p).symm ^ (2 * m - (j + 1))) x ∈ U
        rw [pow_succ', cle_mul_apply, (counterexShift 𝕜 p).apply_symm_apply, sub_self]
        exact h0U

/-- `counterexShift 𝕜 p` is not Devaney chaotic. -/
theorem not_isDevaneyChaotic_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    ¬ IsDevaneyChaotic ⇑(counterexShift 𝕜 p) := by
  rintro ⟨_, hdense⟩
  have hmem := hdense (basisVec 0 : finsuppLpSubmodule 𝕜 p)
  rw [periodicPts_counterexShift, closure_singleton, Set.mem_singleton_iff] at hmem
  have hnorm : ‖(basisVec 0 : finsuppLpSubmodule 𝕜 p)‖ = 1 := norm_basisVec 0
  rw [hmem, norm_zero] at hnorm; exact one_ne_zero hnorm.symm

/-- The finitely supported subspace `finsuppLpSubmodule 𝕜 p` is not sequentially complete. -/
theorem not_isSeqComplete_finsuppLpSubmodule (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜] [Fact (1 ≤ p)] :
    ¬ IsSeqComplete (finsuppLpSubmodule 𝕜 p) :=
  fun hcomp ↦ not_hasStrictPeriodicShadowingTVS_counterexShift 𝕜 p
    (@IsGenHyperbolic.hasStrictPeriodicShadowingTVS 𝕜 (finsuppLpSubmodule 𝕜 p) _ _ _ _
      inferInstance inferInstance hcomp _ (isGenHyperbolic_counterexShift 𝕜 p))

end CounterexampleWithoutCompleteness

/-! ### 2. Banach-Space Equivalence of Finite, Positive, and Two-Sided Shadowing -/

section BanachShadowingEquivalence

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma convex_ramp_le {u v x : X} {θ A B : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hBA : B ≤ A)
    (hu : ‖x - u‖ ≤ A) (hv : ‖x - v‖ ≤ B) :
    ‖x - u - ((θ : ℝ) : 𝕜) • (v - u)‖ ≤ A := by
  have h1 : ((1 - θ : ℝ) : 𝕜) = 1 - ((θ : ℝ) : 𝕜) := by push_cast; ring
  have heq : x - u - ((θ : ℝ) : 𝕜) • (v - u) =
      ((1 - θ : ℝ) : 𝕜) • (x - u) + ((θ : ℝ) : 𝕜) • (x - v) := by
    simp only [h1, sub_smul, one_smul, smul_sub]; abel
  rw [heq]
  calc ‖((1 - θ : ℝ) : 𝕜) • (x - u) + ((θ : ℝ) : 𝕜) • (x - v)‖
      ≤ ‖((1 - θ : ℝ) : 𝕜) • (x - u)‖ + ‖((θ : ℝ) : 𝕜) • (x - v)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖x - u‖ + θ * ‖x - v‖ := by
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * A + θ * B := by gcongr
    _ ≤ (1 - θ) * A + θ * A := by gcongr
    _ = A := by ring

omit [CompleteSpace X] in
private lemma exists_cutoff_scales {T : X →L[𝕜] X} (hfin : HasFiniteShadowingTVS T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℕ → ℝ) (N : ℕ → ℕ), (∀ m, 0 < δ m) ∧ (∀ m, 1 ≤ N m) ∧ (∀ m, N m < N (m + 1)) ∧
      (∀ m, ε / (N m : ℝ) < δ m) ∧
      ∀ m k (y : ℕ → X), 1 ≤ k → (∀ j < k, ‖T (y j) - y (j + 1)‖ < δ m) →
        ∃ b : X, ∀ j ≤ k, ‖y j - (T ^ j) b‖ ≤ ε * (2⁻¹ : ℝ) ^ (m + 3) := by
  classical
  have hδ_ex : ∀ m : ℕ, ∃ δ_m : ℝ, 0 < δ_m ∧
      ∀ k (y : ℕ → X), 1 ≤ k → (∀ j < k, ‖T (y j) - y (j + 1)‖ < δ_m) →
        ∃ b : X, ∀ j ≤ k, ‖y j - (T ^ j) b‖ ≤ ε * (2⁻¹ : ℝ) ^ (m + 3) := fun m ↦ by
    obtain ⟨U_m, hU_m, hsh_m⟩ :=
      hfin (Metric.ball 0 (ε * (2⁻¹ : ℝ) ^ (m + 3))) (Metric.ball_mem_nhds 0 (by positivity))
    obtain ⟨δ_m, hδ_m, hbU_m⟩ := Metric.mem_nhds_iff.mp hU_m
    refine ⟨δ_m, hδ_m, fun k y hk hy ↦ ?_⟩
    obtain ⟨b, hb⟩ := hsh_m k y ⟨hk, fun j hj ↦ hbU_m (by simpa [dist_zero_right] using hy j hj)⟩
    exact ⟨b, fun j hj ↦ le_of_lt (by simpa [dist_zero_right] using hb j hj)⟩
  let δ : ℕ → ℝ := fun m ↦ Classical.choose (hδ_ex m)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ (Classical.choose_spec (hδ_ex m)).1
  have hδ_sh : ∀ m k (y : ℕ → X), 1 ≤ k → (∀ j < k, ‖T (y j) - y (j + 1)‖ < δ m) →
      ∃ b : X, ∀ j ≤ k, ‖y j - (T ^ j) b‖ ≤ ε * (2⁻¹ : ℝ) ^ (m + 3) :=
    fun m ↦ (Classical.choose_spec (hδ_ex m)).2
  let K : ℕ → ℕ := fun m ↦ Classical.choose (exists_nat_gt (ε / δ m))
  have hK_gt : ∀ m, ε / δ m < (K m : ℝ) := fun m ↦ Classical.choose_spec (exists_nat_gt (ε / δ m))
  have hK1 : ∀ m, 1 ≤ K m := fun m ↦ by
    have hpos : (0 : ℝ) < (K m : ℝ) := lt_trans (div_pos hε (hδ_pos m)) (hK_gt m)
    exact_mod_cast (Int.lt_iff_add_one_le.mp (by exact_mod_cast hpos : (0 : ℤ) < K m))
  let N : ℕ → ℕ := fun m ↦ Nat.rec (K 0) (fun r prev ↦ max (prev + 1) (K (r + 1))) m
  have hKN : ∀ m, K m ≤ N m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ r => exact le_max_right (N r + 1) (K (r + 1))
  have hN1 : ∀ m, 1 ≤ N m := fun m ↦ (hK1 m).trans (hKN m)
  refine ⟨δ, N, hδ_pos, hN1,
    fun m ↦ Nat.lt_of_succ_le (le_max_left (N m + 1) (K (m + 1))), fun m ↦ ?_, hδ_sh⟩
  have hK_div : ε / (K m : ℝ) < δ m := by
    have hK_pos : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
    rw [div_lt_iff₀ hK_pos, mul_comm, ← div_lt_iff₀ (hδ_pos m)]
    exact hK_gt m
  exact (div_le_div_of_nonneg_left hε.le (by exact_mod_cast hK1 m)
    (by exact_mod_cast hKN m)).trans_lt hK_div

private lemma exists_global_shadow_of_ramp {ι : Type*} (i₀ : ι) (sz : ι → ℕ) (hsz0 : sz i₀ = 0)
    (Φ : ι → (X →L[𝕜] X)) (hΦ0 : ∀ v, Φ i₀ v = v) (x : ι → X) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ → ℕ) (hN1 : ∀ m, 1 ≤ N m) (hN_lt : ∀ m, N m < N (m + 1))
    (hw_raw : ∀ M, 1 ≤ M → ∃ w : X, ∀ i, sz i ≤ M → ‖x i - Φ i w‖ ≤ ε / 4)
    (hramp : ∀ m (w₀ w₁ : X), (∀ i, sz i ≤ N m → ‖Φ i (w₁ - w₀)‖ ≤ ε) →
      ∃ b : X, ∀ i, sz i ≤ N (m + 1) →
        ‖((((min (sz i) (N m) : ℕ) : ℝ) / (N m : ℝ) : ℝ) : 𝕜) • Φ i (w₁ - w₀) - Φ i b‖ ≤
          ε * (2⁻¹ : ℝ) ^ (m + 3)) :
    ∃ a : X, ∀ i : ι, ‖x i - Φ i a‖ ≤ ε := by
  classical
  have hN_mono : ∀ m, m + 1 ≤ N m := fun m ↦ by
    induction m with
    | zero => exact hN1 0
    | succ m ih => have := hN_lt m; omega
  let α : ℕ → ℝ := fun m ↦ ε * (2⁻¹ - (2⁻¹ : ℝ) ^ (m + 2))
  have hα_ge : ∀ m, ε / 4 ≤ α m := fun m ↦ by
    have hp : (2⁻¹ : ℝ) ^ (m + 2) ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 2 ≤ m + 2 by omega)).trans_eq
        (by norm_num)
    dsimp [α]; nlinarith
  have hα_le : ∀ m, α m ≤ ε / 2 := fun m ↦ by
    have hp : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (m + 2) := by positivity
    dsimp [α]; nlinarith
  have hstep : ∀ (m : ℕ) (wt : X), (∀ i, sz i ≤ N m → ‖x i - Φ i wt‖ ≤ α m) →
      ∃ wt' : X, dist wt wt' ≤ (ε / 8) * (2⁻¹ : ℝ) ^ m ∧
        ∀ i, sz i ≤ N (m + 1) → ‖x i - Φ i wt'‖ ≤ α (m + 1) := by
    intro m wt hwt
    obtain ⟨w₁, hw₁⟩ := hw_raw (N (m + 1)) (hN1 (m + 1))
    have hdiff : ∀ i, sz i ≤ N m → ‖Φ i (w₁ - wt)‖ ≤ ε := fun i hi ↦ by
      have heq : Φ i (w₁ - wt) = (x i - Φ i wt) - (x i - Φ i w₁) := by rw [map_sub]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans
        (by linarith [hwt i hi, hw₁ i (hi.trans (hN_lt m).le), hα_le m])
    obtain ⟨b, hb⟩ := hramp m wt w₁ hdiff
    refine ⟨wt + b, ?_, fun i hi ↦ ?_⟩
    · have hb0 := hb i₀ (by rw [hsz0]; omega)
      rw [hsz0, Nat.zero_min, Nat.cast_zero, zero_div, RCLike.ofReal_zero, zero_smul, zero_sub,
        hΦ0, norm_neg] at hb0
      rw [dist_eq_norm, show wt - (wt + b) = -b by abel, norm_neg]
      exact hb0.trans_eq (by ring)
    · let θ : ℝ := ((min (sz i) (N m) : ℕ) : ℝ) / (N m : ℝ)
      have hNm_pos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hN1 m
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := (div_le_one hNm_pos).mpr (by exact_mod_cast min_le_right _ _)
      have hsplit : x i - Φ i (wt + b) =
          (x i - Φ i wt - ((θ : ℝ) : 𝕜) • Φ i (w₁ - wt)) +
            (((θ : ℝ) : 𝕜) • Φ i (w₁ - wt) - Φ i b) := by rw [map_add]; abel
      have hmain : ‖x i - Φ i wt - ((θ : ℝ) : 𝕜) • Φ i (w₁ - wt)‖ ≤ α m := by
        by_cases hle : sz i ≤ N m
        · rw [map_sub]
          exact convex_ramp_le hθ0 hθ1 (hα_ge m) (hwt i hle) (hw₁ i hi)
        · have hθ_eq : θ = 1 := by
            dsimp [θ]; rw [min_eq_right (by omega), div_self hNm_pos.ne']
          rw [hθ_eq, RCLike.ofReal_one, one_smul, map_sub,
            show x i - Φ i wt - (Φ i w₁ - Φ i wt) = x i - Φ i w₁ by abel]
          exact (hw₁ i hi).trans (hα_ge m)
      have hsum_α : α m + ε * (2⁻¹ : ℝ) ^ (m + 3) = α (m + 1) := by
        dsimp [α]; rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
      rw [hsplit]
      exact (norm_add_le _ _).trans ((add_le_add hmain (hb i hi)).trans_eq hsum_α)
  have h0 : ∃ w₀ : X, ∀ i, sz i ≤ N 0 → ‖x i - Φ i w₀‖ ≤ α 0 := by
    obtain ⟨w₀, hw₀⟩ := hw_raw (N 0) (hN1 0)
    exact ⟨w₀, fun i hi ↦ (hw₀ i hi).trans (hα_ge 0)⟩
  let seq : ∀ m : ℕ, { wt : X // ∀ i, sz i ≤ N m → ‖x i - Φ i wt‖ ≤ α m } :=
    Nat.rec ⟨Classical.choose h0, Classical.choose_spec h0⟩ fun m s ↦
      ⟨Classical.choose (hstep m s.1 s.2), (Classical.choose_spec (hstep m s.1 s.2)).2⟩
  have hdist : ∀ m : ℕ, dist (seq m).1 (seq (m + 1)).1 ≤ (ε / 8) * (2⁻¹ : ℝ) ^ m :=
    fun m ↦ (Classical.choose_spec (hstep m (seq m).1 (seq m).2)).1
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (2⁻¹ : ℝ) (ε / 8) (by norm_num) hdist)
  refine ⟨a, fun i ↦ ?_⟩
  have hcont : Filter.Tendsto (fun m : ℕ ↦ ‖x i - Φ i (seq m).1‖) Filter.atTop
      (𝓝 ‖x i - Φ i a‖) :=
    ((continuous_const.sub (Φ i).continuous).norm.tendsto a).comp ha
  refine le_of_tendsto hcont (Filter.eventually_atTop.mpr ⟨sz i, fun m hm ↦ ?_⟩)
  exact ((seq m).2 i (by have := hN_mono m; omega)).trans ((hα_le m).trans (by linarith))

/-- On a Banach space over `ℝ` or `ℂ`, positive shadowing and finite shadowing are equivalent for
every continuous linear operator `T : X →L[𝕜] X`. -/
theorem hasPositiveShadowingTVS_iff_hasFiniteShadowingTVS_banach (T : X →L[𝕜] X) :
    HasPositiveShadowingTVS T ↔ HasFiniteShadowingTVS T := by
  refine ⟨HasPositiveShadowingTVS.hasFiniteShadowingTVS, fun hfin V hV ↦ ?_⟩
  obtain ⟨r, hr, hballV⟩ := Metric.mem_nhds_iff.mp hV
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  obtain ⟨U, hU, hshad⟩ := hfin (Metric.ball 0 (ε / 4)) (Metric.ball_mem_nhds 0 (by positivity))
  obtain ⟨δ, N, hδ_pos, hN1, hN_lt, hN_div, hδ_sh⟩ := exists_cutoff_scales hfin hε
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_global_shadow_of_ramp (0 : ℕ) id rfl (fun j ↦ T ^ j)
    (fun _ ↦ by simp) x hε N hN1 hN_lt
    (fun M hM ↦ by
      obtain ⟨w, hw⟩ := hshad M x ⟨hM, fun j _ ↦ hx j⟩
      exact ⟨w, fun j hj ↦ le_of_lt (by simpa [dist_zero_right] using hw j hj)⟩)
    (fun m w₀ w₁ hdiff ↦ by
      let y : ℕ → X := fun j ↦
        ((((min j (N m) : ℕ) : ℝ) / (N m : ℝ) : ℝ) : 𝕜) • (T ^ j) (w₁ - w₀)
      refine hδ_sh m (N (m + 1)) y (hN1 (m + 1)) fun j hj ↦ ?_
      have hNm_pos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hN1 m
      have hstep_y : T (y j) - y (j + 1) =
          (((((min j (N m) : ℕ) : ℝ) - ((min (j + 1) (N m) : ℕ) : ℝ)) / (N m : ℝ) : ℝ) : 𝕜) •
            (T ^ (j + 1)) (w₁ - w₀) := by
        dsimp [y]
        rw [map_smul, ← clm_mul_apply, ← pow_succ']
        push_cast; rw [sub_div, sub_smul]
      rw [hstep_y, norm_smul, RCLike.norm_ofReal]
      by_cases hlt : j < N m
      · have hmin1 : min j (N m) = j := min_eq_left hlt.le
        have hmin2 : min (j + 1) (N m) = j + 1 := min_eq_left hlt
        rw [hmin1, hmin2, show ((j : ℝ) - ((j + 1 : ℕ) : ℝ)) = -1 by push_cast; ring,
          neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hNm_pos)]
        calc (1 / (N m : ℝ)) * ‖(T ^ (j + 1)) (w₁ - w₀)‖
            ≤ (1 / (N m : ℝ)) * ε :=
              mul_le_mul_of_nonneg_left (hdiff (j + 1) hlt) (by positivity)
          _ = ε / (N m : ℝ) := one_div_mul_eq_div _ _
          _ < δ m := hN_div m
      · rw [min_eq_right (by omega), min_eq_right (by omega), sub_self, zero_div, abs_zero,
          zero_mul]
        exact hδ_pos m)
  exact ⟨a, fun j ↦ hballV (by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [ε] at *; linarith [ha j])⟩

/-- On a Banach space over `ℝ` or `ℂ`, two-sided shadowing and finite shadowing are equivalent for
every invertible continuous linear operator `T : X ≃L[𝕜] X`. -/
theorem hasShadowingTVS_iff_hasFiniteShadowingTVS_banach (T : X ≃L[𝕜] X) :
    HasShadowingTVS T ↔ HasFiniteShadowingTVS (T : X →L[𝕜] X) := by
  let S : X →L[𝕜] X := T
  refine ⟨fun h ↦ h.hasPositiveShadowingTVS.hasFiniteShadowingTVS, fun hfin V hV ↦ ?_⟩
  obtain ⟨r, hr, hballV⟩ := Metric.mem_nhds_iff.mp hV
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  obtain ⟨U, hU, hshad⟩ := hfin (Metric.ball 0 (ε / 4)) (Metric.ball_mem_nhds 0 (by positivity))
  obtain ⟨δ, N, hδ_pos, hN1, hN_lt, hN_div, hδ_sh⟩ := exists_cutoff_scales hfin hε
  let Φ : ℤ → (X →L[𝕜] X) := fun n ↦ (T ^ n : X ≃L[𝕜] X)
  have hΦ_succ : ∀ (n : ℤ) (v : X), S (Φ n v) = Φ (n + 1) v := fun n v ↦ by
    change (T * T ^ n) v = (T ^ (n + 1)) v
    rw [← zpow_one_add, add_comm]
  have hΦ_shift : ∀ (M : ℕ) (n : ℤ) (v : X), n.natAbs ≤ M →
      (S ^ (n + M).toNat) v = Φ n ((T ^ (M : ℤ)) v) := fun M n v hn ↦ by
    rw [← Dynamics.cle_pow_apply_eq_clm_pow_apply]
    change (T ^ (((n + M).toNat : ℕ) : ℤ)) v = (T ^ n * T ^ (M : ℤ)) v
    rw [Int.toNat_of_nonneg (by omega), zpow_add]
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_global_shadow_of_ramp (0 : ℤ) Int.natAbs rfl Φ
    (fun _ ↦ by simp [Φ]) x hε N hN1 hN_lt
    (fun M hM ↦ by
      obtain ⟨w, hw⟩ := hshad (2 * M) (fun j ↦ x ((j : ℤ) - M))
        ⟨by omega, fun j _ ↦ by
          have heq : (j : ℤ) - M + 1 = ((j + 1 : ℕ) : ℤ) - M := by omega
          simpa [heq] using hx ((j : ℤ) - M)⟩
      refine ⟨(T ^ (M : ℤ)) w, fun n hn ↦ ?_⟩
      have h1 := hw (n + M).toNat (by omega)
      have hidx : (((n + M).toNat : ℕ) : ℤ) - M = n := by
        rw [Int.toNat_of_nonneg (by omega)]; omega
      rw [hidx, hΦ_shift M n w hn] at h1
      exact le_of_lt (by simpa [dist_zero_right] using h1))
    (fun m w₀ w₁ hdiff ↦ by
      let M₁ : ℕ := N (m + 1)
      let y : ℕ → X := fun j ↦
        ((((min ((j : ℤ) - M₁).natAbs (N m) : ℕ) : ℝ) / (N m : ℝ) : ℝ) : 𝕜) •
          Φ ((j : ℤ) - M₁) (w₁ - w₀)
      obtain ⟨b_hat, hb_hat⟩ := hδ_sh m (2 * M₁) y (by have := hN1 (m + 1); omega) fun j hj ↦ by
        let n : ℤ := (j : ℤ) - M₁
        have hn0 : (j : ℤ) - M₁ = n := rfl
        have hn1 : (j : ℤ) + 1 - M₁ = n + 1 := by omega
        have hNm_pos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast hN1 m
        have hstep_y : S (y j) - y (j + 1) =
            (((((min n.natAbs (N m) : ℕ) : ℝ) - ((min (n + 1).natAbs (N m) : ℕ) : ℝ)) /
              (N m : ℝ) : ℝ) : 𝕜) • Φ (n + 1) (w₁ - w₀) := by
          dsimp [y]; push_cast; rw [hn0, hn1, map_smul, hΦ_succ, sub_div, sub_smul]
        rw [hstep_y, norm_smul, RCLike.norm_ofReal]
        by_cases hmid : -(N m : ℤ) ≤ n ∧ n < (N m : ℤ)
        · have hm1 : min n.natAbs (N m) = n.natAbs := min_eq_left (by omega)
          have hm2 : min (n + 1).natAbs (N m) = (n + 1).natAbs := min_eq_left (by omega)
          have habs_int : -1 ≤ (n.natAbs : ℤ) - ((n + 1).natAbs : ℤ) ∧
              (n.natAbs : ℤ) - ((n + 1).natAbs : ℤ) ≤ 1 := by omega
          have habs1 : |(n.natAbs : ℝ) - ((n + 1).natAbs : ℝ)| ≤ 1 := by
            rw [abs_le]
            exact ⟨by exact_mod_cast habs_int.1, by exact_mod_cast habs_int.2⟩
          rw [hm1, hm2, abs_div, abs_of_pos hNm_pos]
          calc (|(n.natAbs : ℝ) - ((n + 1).natAbs : ℝ)| / (N m : ℝ)) * ‖Φ (n + 1) (w₁ - w₀)‖
              ≤ (1 / (N m : ℝ)) * ε :=
                mul_le_mul (div_le_div_of_nonneg_right habs1 hNm_pos.le)
                  (hdiff (n + 1) (by omega)) (norm_nonneg _) (by positivity)
            _ = ε / (N m : ℝ) := one_div_mul_eq_div _ _
            _ < δ m := hN_div m
        · rw [min_eq_right (by omega), min_eq_right (by omega), sub_self, zero_div, abs_zero,
            zero_mul]
          exact hδ_pos m
      refine ⟨(T ^ (M₁ : ℤ)) b_hat, fun n hn ↦ ?_⟩
      have hb1 := hb_hat (n + M₁).toNat (by omega)
      have hidx : (((n + M₁).toNat : ℕ) : ℤ) - M₁ = n := by
        rw [Int.toNat_of_nonneg (by omega)]; omega
      dsimp only [y] at hb1
      rwa [hidx, hΦ_shift M₁ n b_hat hn] at hb1)
  refine ⟨a, fun n ↦ hballV ?_⟩
  have han : ‖x n - (T ^ n) a‖ ≤ r / 2 := ha n
  rw [Metric.mem_ball, dist_zero_right]
  linarith

end BanachShadowingEquivalence

end Papers.arxiv_2403_02843
