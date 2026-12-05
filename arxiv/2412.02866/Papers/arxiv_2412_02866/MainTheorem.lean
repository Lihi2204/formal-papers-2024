module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2412_02866.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2412_02866.BipartiteVC
import Papers.arxiv_2412_02866.ChernoffAndQuadratic
import Papers.arxiv_2412_02866.HyperplaneLattice
import Papers.arxiv_2412_02866.SphereLattice
import Papers.arxiv_2412_02866.SphereVC

/-!
# Main Theorem: Subsets of $[n]^d$ with No $d + 2$ Points on a Sphere or Hyperplane

This module establishes the $n^{3 / (d + 1) - o(1)}$ lower bound and its quantitative, asymptotic,
and conditional corollaries from Andrew Suk and Ethan Patrick White, *"A note on the
no-$(d+2)$-on-a-sphere problem"* (`arXiv:2412.02866v1`), under standard Lean axioms:
first-moment probabilistic deletion (`exists_subset_avoiding_family`), Stage 1 random subset on
powers of $2$, Stage 2 deterministic subcube incidence + dyadic richness counting, the main theorem
(`exists_subset_latticeCube_noSphereOrHyperplane`), its $\varepsilon$-asymptotic form, and the
implication from `SukWhiteSphereConjectureAt d`.

## Main declarations

* `Papers.arxiv_2412_02866.exists_subset_avoiding_family`
* `Papers.arxiv_2412_02866.exists_noSphereOrHyperplane_rpow_logb_bound`
* `Papers.arxiv_2412_02866.exists_subset_latticeCube_noSphereOrHyperplane`
* `Papers.arxiv_2412_02866.eventually_exists_noSphereOrHyperplane_rpow`
* `Papers.arxiv_2412_02866.SukWhiteSphereConjectureAt.exists_subset_noSphereOrHyperplane`

## Source correspondence

* `main.tex`, Theorem 1.1 (`\label{higherD}`, lines 73--75),
  Conjecture 1.2 (`\label{mainconj}`, lines 79--81), and Section 3 (`\label{proofhigherD}`,
  lines 216--330).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2412_02866

/-! ### 1. First-Moment Probabilistic Deletion Engine -/

section DeletionEngine

/-- **First-moment probabilistic deletion**: for any finite ground set `A`, edge size `m ≥ 1`,
uniform hypergraph `ℬ ⊆ A.powersetCard m`, and sampling probability `p ∈ [0, 1]`, there exists a
subset `P ⊆ A` containing no member of `ℬ` such that `p * #A - p ^ m * #ℬ ≤ #P`. -/
theorem exists_subset_avoiding_family {α : Type*}
    (A : Finset α) {m : ℕ} (hm : 1 ≤ m) {ℬ : Finset (Finset α)}
    (hℬ : ℬ ⊆ A.powersetCard m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ P ⊆ A, (∀ T ∈ ℬ, ¬ (T ⊆ P)) ∧ p * (#A : ℝ) - p ^ m * (#ℬ : ℝ) ≤ (#P : ℝ) := by
  classical
  let μ := bernoulliSubsetMeasure A p hp0 hp1
  let bad (ω : A → Bool) := ℬ.filter fun T ↦ T ⊆ sampledFinset A ω
  have hT_ne : ∀ ω (T : Finset α), T ∈ bad ω → T.Nonempty := fun ω T hT ↦ Finset.card_pos.mp
    (by rw [(Finset.mem_powersetCard.mp (hℬ (Finset.mem_filter.mp hT).1)).2]; omega)
  let del (ω : A → Bool) := (bad ω).attach.image fun T ↦ (hT_ne ω T.1 T.2).choose
  let P_of (ω : A → Bool) := sampledFinset A ω \ del ω
  have hP_avoid : ∀ ω, ∀ T ∈ ℬ, ¬ (T ⊆ P_of ω) := fun ω T hT hTP ↦
    let hTb : T ∈ bad ω := Finset.mem_filter.mpr ⟨hT, hTP.trans Finset.sdiff_subset⟩
    (Finset.mem_sdiff.mp (hTP (hT_ne ω T hTb).choose_spec)).2
      (Finset.mem_image.mpr ⟨⟨T, hTb⟩, Finset.mem_attach _ _, rfl⟩)
  have hP_card : ∀ ω, (#(sampledFinset A ω) : ℝ) - (#(bad ω) : ℝ) ≤ (#(P_of ω) : ℝ) := fun ω ↦ by
    have hcov : sampledFinset A ω ⊆ P_of ω ∪ del ω := fun x hx ↦ by
      by_cases hxd : x ∈ del ω <;> simp [P_of, hx, hxd]
    have hle : (#(sampledFinset A ω) : ℝ) ≤ (#(P_of ω) : ℝ) + (#(bad ω) : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left (Finset.card_image_le.trans (by rw [Finset.card_attach])) _)
    linarith
  have hE_size : ∫ ω, (#(sampledFinset A ω) : ℝ) ∂μ = p * (#A : ℝ) := by
    rw [show (fun ω ↦ (#(sampledFinset A ω) : ℝ)) = fun ω ↦ (#(A ∩ sampledFinset A ω) : ℝ) from
      funext fun ω ↦ by rw [Finset.inter_eq_right.mpr (sampledFinset_subset A ω)]]
    exact integral_card_inter_sampledFinset Finset.Subset.rfl p hp0 hp1
  have hE_bad : ∫ ω, (#(bad ω) : ℝ) ∂μ = p ^ m * (#ℬ : ℝ) :=
    integral_card_filter_subset_sampledFinset
      (fun T hT ↦ Finset.mem_powersetCard.mp (hℬ hT)) p hp0 hp1
  let g (ω : A → Bool) : ℝ := (#(sampledFinset A ω) : ℝ) - (#(bad ω) : ℝ)
  have hE_g : ∫ ω, g ω ∂μ = p * (#A : ℝ) - p ^ m * (#ℬ : ℝ) := by
    dsimp only [g]; rw [MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite, hE_size, hE_bad]
  obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_mem_eq_sup' (⟨fun _ ↦ false, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (A → Bool)).Nonempty) g
  have hE_le : ∫ ω, g ω ∂μ ≤ g ω₀ := (MeasureTheory.integral_mono
    MeasureTheory.Integrable.of_finite (MeasureTheory.integrable_const _) fun ω ↦ hω₀ ▸
      Finset.le_sup' g (Finset.mem_univ ω)).trans_eq (by rw [MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, one_smul])
  exact ⟨P_of ω₀, Finset.sdiff_subset.trans (sampledFinset_subset A ω₀), hP_avoid ω₀,
    by linarith [hE_g, hE_le, hP_card ω₀]⟩

private lemma exists_noSphereOrHyperplane_of_deletion {d : ℕ}
    (A : Finset (EuclideanSpace ℝ (Fin d))) {B p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [DecidablePred (LiesOnSphere d)] [DecidablePred (LiesOnHyperplane d)]
    (hB : (#((A.powersetCard (d + 2)).filter
        fun T ↦ LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) : ℝ) +
      (#((A.powersetCard (d + 2)).filter (LiesOnHyperplane d)) : ℝ) ≤ B) :
    ∃ P ⊆ A, NoSphereOrHyperplane d (d + 2) P ∧
      p * (#A : ℝ) - p ^ (d + 2) * B ≤ (#P : ℝ) := by
  let ℬ := (A.powersetCard (d + 2)).filter fun T ↦ LiesOnSphere d T ∨ LiesOnHyperplane d T
  have hℬ_cov : ℬ ⊆ ((A.powersetCard (d + 2)).filter fun T ↦
      LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) ∪
      (A.powersetCard (d + 2)).filter (LiesOnHyperplane d) := fun T hT ↦ by
    obtain ⟨hTA, hLies⟩ := Finset.mem_filter.mp hT
    by_cases hH : LiesOnHyperplane d T
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTA, hH⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTA, hLies.resolve_right hH, hH⟩)
  have hℬ_card : (#ℬ : ℝ) ≤ B :=
    (by exact_mod_cast (Finset.card_le_card hℬ_cov).trans (Finset.card_union_le _ _) : (#ℬ : ℝ) ≤
      (#((A.powersetCard (d + 2)).filter fun T ↦ LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) : ℝ) +
      (#((A.powersetCard (d + 2)).filter (LiesOnHyperplane d)) : ℝ)).trans hB
  obtain ⟨P, hPA, hPavoid, hPcard⟩ := exists_subset_avoiding_family A (by omega : 1 ≤ d + 2)
    (Finset.filter_subset _ _ : ℬ ⊆ A.powersetCard (d + 2)) hp0 hp1
  refine ⟨P, hPA, ?_, by have := pow_nonneg hp0 (d + 2); nlinarith⟩
  rw [noSphereOrHyperplane_iff, noKOnSphere_iff, noKOnHyperplane_iff]
  exact ⟨fun T hTP hTc hS ↦ hPavoid T (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hTP.trans hPA, hTc⟩, Or.inl hS⟩) hTP,
    fun T hTP hTc hH ↦ hPavoid T (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hTP.trans hPA, hTc⟩, Or.inr hH⟩) hTP⟩

end DeletionEngine

/-! ### 2. Iterated-Logarithm, Concavity, and Tail Helpers -/

section IteratedLogHelpers

private lemma two_pow_ge_cube {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith [pow_succ k 2, sq k]
    exact h1.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 k).symm)

private lemma logb_two_pow_nat (j : ℕ) : Real.logb 2 ((2 : ℝ) ^ j) = (j : ℝ) := by
  rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

private lemma logb_two_logb_two_pos_and_ratio_ge_one {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
      1 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos := Real.log_pos one_lt_two
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set u : ℝ := Real.logb 2 (n : ℝ)
  have hu_gt_one : 1 < u := by
    rw [show u = Real.logb 2 (n : ℝ) from rfl, Real.logb, one_lt_div hlog2_pos]
    exact Real.log_lt_log zero_lt_two (by linarith)
  have hu_pos : 0 < u := by linarith
  have hlogu_pos := Real.log_pos hu_gt_one
  have hlogbu_pos : 0 < Real.logb 2 u := by rw [Real.logb]; exact div_pos hlogu_pos hlog2_pos
  refine ⟨hlogbu_pos, (one_le_div hlogbu_pos).mpr ?_⟩
  have hlog_le : Real.log u ≤ u / 2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
    rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith [div_le_div_of_nonneg_left hu_pos.le zero_lt_two
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)]
  rw [Real.logb]
  exact (div_le_div_of_nonneg_left hlogu_pos.le (by norm_num) hlog2_ge_half).trans (by linarith)

private lemma two_rpow_le_rpow_div_logb_logb {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (2 : ℝ) ^ c ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  obtain ⟨_, hratio⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc (2 : ℝ) ^ c = (2 : ℝ) ^ (c * 1) := by rw [mul_one]
    _ ≤ (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hratio hc)
    _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    _ = (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]

private lemma rpow_neg_div_logb_logb_le_two_rpow_neg {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (n : ℝ) ^ (-(c / Real.logb 2 (Real.logb 2 (n : ℝ)))) ≤ (2 : ℝ) ^ (-c) := by
  rw [Real.rpow_neg zero_le_two, Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (two_rpow_le_rpow_div_logb_logb hn hc)

private lemma exists_rpow_div_logb_logb_ge_const (C : ℝ) :
    ∃ c > (0 : ℝ), ∀ {n : ℕ}, 3 ≤ n → C ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  exact ⟨max 1 (m : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {n} hn ↦
    ((by rw [Real.rpow_natCast]; exact hm.le : C ≤ (2 : ℝ) ^ (m : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _))).trans
      (two_rpow_le_rpow_div_logb_logb hn (by positivity))⟩

private lemma sum_rpow_le_card_rpow_mul_sum_rpow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i ∈ s, f i ^ p ≤ (#s : ℝ) ^ (1 - p) * (∑ i ∈ s, f i) ^ p := by
  have hcard_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hjensen := (Real.concaveOn_rpow hp0 hp1).le_map_sum (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'] :
      ∑ _i ∈ s, (#s : ℝ)⁻¹ = 1) (fun i hi ↦ hf i hi)
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg hf)] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
  have hcard_exp : (#s : ℝ) * ((#s : ℝ)⁻¹) ^ p = (#s : ℝ) ^ (1 - p) := by
    rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (#s : ℝ)]
    rw [← Real.rpow_add hcard_pos, sub_eq_add_neg]
  exact hmul.trans_eq (by rw [← mul_assoc, hcard_exp])

private lemma sum_biUnion_le_sum_sum {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hau]
    exact (by linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := f),
      Finset.sum_nonneg fun x (_ : x ∈ t a ∩ u.biUnion t) ↦ hf x] :
      ∑ x ∈ t a ∪ u.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ u.biUnion t, f x).trans
      (add_le_add le_rfl ih)

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (s : Finset ι) (E : ι → Set Ω) {ε : ℝ}
    (hE : ∀ i ∈ s, μ.real (E i) ≤ ε) : μ.real (⋃ i ∈ s, E i) ≤ (#s : ℝ) * ε := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((#t : ℝ) * ε) ε]
    exact (MeasureTheory.measureReal_union_le _ _).trans (add_le_add
      (hE a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)))

private lemma exp_neg_mul_pow_le {A : ℝ} (hA : 0 ≤ A) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    A * Real.exp (-x) ≤ A * ((m.factorial : ℝ) / x ^ m) :=
  mul_le_mul_of_nonneg_left (by
    rw [Real.exp_neg, ← inv_div (x ^ m) (m.factorial : ℝ)]
    exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (x := x) hx.le m)) hA

end IteratedLogHelpers

/-! ### 3. Deterministic Incidence and Dyadic $(d + 2)$-Subset Bound -/

section DeterministicIncidence

private noncomputable def genPosSpheres (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact A.powerset.filter fun U ↦
    (∃ S : Set (EuclideanSpace ℝ (Fin d)), IsSphere d S ∧ ∀ x, x ∈ U ↔ x ∈ A ∧ x ∈ S) ∧
    (∃ T ⊆ U, #T = d + 1 ∧ AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)))

private lemma mem_genPosSpheres {d : ℕ} {A U : Finset (EuclideanSpace ℝ (Fin d))} :
    U ∈ genPosSpheres d A ↔ U ⊆ A ∧
      (∃ S : Set (EuclideanSpace ℝ (Fin d)), IsSphere d S ∧ ∀ x, x ∈ U ↔ x ∈ A ∧ x ∈ S) ∧
      (∃ T ⊆ U, #T = d + 1 ∧ AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))) := by
  rw [genPosSpheres, @Finset.mem_filter, Finset.mem_powerset]

private noncomputable def sphereOfGenPos (d : ℕ) (A U : Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : U ∈ genPosSpheres d A then Classical.choose (mem_genPosSpheres.mp h).2.1
  else Metric.sphere 0 1

private lemma isSphere_sphereOfGenPos {d : ℕ} {A U : Finset (EuclideanSpace ℝ (Fin d))}
    (hU : U ∈ genPosSpheres d A) :
    IsSphere d (sphereOfGenPos d A U) ∧ ∀ x, x ∈ U ↔ x ∈ A ∧ x ∈ sphereOfGenPos d A U := by
  classical
  rw [sphereOfGenPos]; split_ifs
  exact Classical.choose_spec (mem_genPosSpheres.mp hU).2.1

private lemma injOn_sphereOfGenPos (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    Set.InjOn (sphereOfGenPos d A)
      (genPosSpheres d A : Set (Finset (EuclideanSpace ℝ (Fin d)))) := fun U₁ h₁ U₂ h₂ heq ↦ by
  have hs₁ := (isSphere_sphereOfGenPos (Finset.mem_coe.mp h₁)).2
  have hs₂ := (isSphere_sphereOfGenPos (Finset.mem_coe.mp h₂)).2
  ext x; rw [hs₁ x, hs₂ x, heq]

private lemma card_genPosSpheres_le (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    #(genPosSpheres d A) ≤ (#A) ^ (d + 1) := by
  classical
  let T_of (U : {U // U ∈ genPosSpheres d A}) := Classical.choose (mem_genPosSpheres.mp U.2).2.2
  have hT_spec (U : {U // U ∈ genPosSpheres d A}) :=
    Classical.choose_spec (mem_genPosSpheres.mp U.2).2.2
  have hT_inj : Set.InjOn T_of ((genPosSpheres d A).attach : Set _) := fun U₁ _ U₂ _ heq ↦ by
    have hs₁ := isSphere_sphereOfGenPos U₁.2; have hs₂ := isSphere_sphereOfGenPos U₂.2
    exact Subtype.ext (injOn_sphereOfGenPos d A U₁.2 U₂.2
      (eq_of_isSphere_of_affineIndependent (hT_spec U₁).2.1 (hT_spec U₁).2.2 hs₁.1 hs₂.1
        (fun x hx ↦ ((hs₁.2 x).mp ((hT_spec U₁).1 hx)).2)
        (fun x hx ↦ ((hs₂.2 x).mp ((hT_spec U₂).1
          (by change x ∈ (T_of U₂ : Set _); rw [← heq]; exact hx))).2)))
  calc #(genPosSpheres d A) = #(genPosSpheres d A).attach := Finset.card_attach.symm
    _ ≤ #(A.powersetCard (d + 1)) := Finset.card_le_card_of_injOn T_of
        (fun U _ ↦ Finset.mem_powersetCard.mpr
          ⟨(hT_spec U).1.trans (mem_genPosSpheres.mp U.2).1, (hT_spec U).2.1⟩) hT_inj
    _ = (#A).choose (d + 1) := Finset.card_powersetCard (d + 1) A
    _ ≤ (#A) ^ (d + 1) := Nat.choose_le_pow (#A) (d + 1)

private lemma exists_genPosSphere_superset {d : ℕ} (hd : 1 ≤ d)
    {A T : Finset (EuclideanSpace ℝ (Fin d))} (hTA : T ∈ A.powersetCard (d + 2))
    (hSph : LiesOnSphere d T) (hNotHyp : ¬ LiesOnHyperplane d T) :
    ∃ U ∈ genPosSpheres d A, T ⊆ U := by
  classical
  obtain ⟨S, hS, hTS⟩ := liesOnSphere_iff.mp hSph
  let U := A.filter (· ∈ S); have hT_card : #T = d + 2 := (Finset.mem_powersetCard.mp hTA).2
  have hTU : T ⊆ U :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hTA).1 hx, hTS hx⟩
  have hfr_ge : d ≤ Module.finrank ℝ (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) := by
    by_contra hlt; exact hNotHyp ((liesOnHyperplane_iff_finrank_vectorSpan_le hd).mpr (by omega))
  have hfr_le : Module.finrank ℝ (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) ≤ d := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))))
  have hfr_T : Module.finrank ℝ (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) = d := by omega
  obtain ⟨t, hts, hspan_t, haff_t⟩ :=
    exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) (T : Set (EuclideanSpace ℝ (Fin d)))
  let B := T.filter (· ∈ t)
  have hBt : ∀ x, x ∈ B ↔ x ∈ t :=
    fun x ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hts h, h⟩⟩
  have hB_coe : (B : Set (EuclideanSpace ℝ (Fin d))) = t := Set.ext hBt
  let e : B ↪ t := ⟨fun x ↦ ⟨x.1, (hBt x.1).mp x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hB_aff : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) := haff_t.comp_embedding e
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < #T)
  have hB_ne : B.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact Set.notMem_empty q₀ ((affineSpan_le.mpr (by simp [hemp]) :
      affineSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) ≤ ⊥)
      ((hB_coe.symm ▸ hspan_t).symm ▸ subset_affineSpan ℝ _ hq₀))
  have hfr_B : Module.finrank ℝ (vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) = d := by
    rw [← direction_affineSpan, hB_coe, hspan_t, direction_affineSpan, hfr_T]
  have hB_card : #B = d + 1 := by
    have hpos_B : 1 ≤ #B := Finset.card_pos.mpr hB_ne
    have hset : Set.range ((↑) : B → EuclideanSpace ℝ (Fin d)) =
        (B : Set (EuclideanSpace ℝ (Fin d))) := by ext x; simp
    have hfr_aff := hB_aff.finrank_vectorSpan (n := #B - 1) (by simp; omega)
    rw [hset, hfr_B] at hfr_aff; omega
  exact ⟨U, mem_genPosSpheres.mpr ⟨Finset.filter_subset _ A, ⟨S, hS, fun _ ↦ Finset.mem_filter⟩,
    ⟨B, (Finset.filter_subset _ T).trans hTU, hB_card, hB_aff⟩⟩, hTU⟩

private lemma card_cospherical_genPos_le_sum_choose {d : ℕ} (hd : 1 ≤ d)
    (A : Finset (EuclideanSpace ℝ (Fin d)))
    [DecidablePred (LiesOnSphere d)] [DecidablePred (LiesOnHyperplane d)] :
    (#((A.powersetCard (d + 2)).filter
        fun T ↦ LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) : ℝ) ≤
      ∑ U ∈ genPosSpheres d A, ((#U).choose (d + 2) : ℝ) := by
  have hcov : ((A.powersetCard (d + 2)).filter
      fun T ↦ LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) ⊆
      (genPosSpheres d A).biUnion fun U ↦ U.powersetCard (d + 2) := fun T hT ↦ by
    obtain ⟨hTA, hSph, hNotHyp⟩ := Finset.mem_filter.mp hT
    obtain ⟨U, hU, hTU⟩ := exists_genPosSphere_superset hd hTA hSph hNotHyp
    exact Finset.mem_biUnion.mpr
      ⟨U, hU, Finset.mem_powersetCard.mpr ⟨hTU, (Finset.mem_powersetCard.mp hTA).2⟩⟩
  exact_mod_cast (Finset.card_le_card hcov).trans
    (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun U _ ↦ Finset.card_powersetCard _ U))

private lemma sum_card_subcube_incidence_bound {d k t m : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k)
    (ht : 2 ≤ t) (hm : m ≤ (5 * k) / (2 * d))
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : A ⊆ latticeCube d (2 ^ k))
    (hW2 : ∀ idx : Fin d → Fin (2 ^ m),
      (#(subcube d (2 ^ k) (2 ^ m) idx ∩ A) : ℝ) ≤
        2 * ((2 ^ k : ℕ) : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ)))
    (hW3 : ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsKSphere d (d - 2) S →
      #(A ∩ latticeCubeSlice d (2 ^ k) S) < t)
    {ℋ : Finset (Finset (EuclideanSpace ℝ (Fin d)))} (hℋ_sub : ℋ ⊆ genPosSpheres d A) :
    let n : ℕ := 2 ^ k; let D : ℕ := 2 ^ m
    let c₅ : ℝ := ((d + 2 ^ d * 4 ^ (d - 1) : ℕ) : ℝ)
    let K_vc : ℝ := 10 * (((d + 1 : ℕ) : ℝ) + 1) * (t : ℝ) ^ (2 * (d + 1) + 1) *
        (((d + 1 : ℕ) : ℝ) * Real.logb 2 ((d + 1 : ℕ) : ℝ)) ^ (d + 1)
    ∑ U ∈ ℋ, (#U : ℝ) ≤
      K_vc * (2 * c₅ ^ ((d : ℝ) / ((d : ℝ) + 1)) * (n : ℝ) ^ 3 *
        (D : ℝ) ^ (-((d : ℝ) / ((d : ℝ) + 1))) * (#ℋ : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) +
        c₅ * (D : ℝ) ^ (d - 1) * (#ℋ : ℝ)) := by
  classical
  intro n D c₅ K_vc
  have hDdvd : D ∣ n := Nat.pow_dvd_pow 2 (hm.trans (Nat.div_le_of_le_mul (by nlinarith)))
  have hD_pos : 1 ≤ D := Nat.one_le_two_pow
  let p_d : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  let P_sub : (Fin d → Fin D) → Finset (EuclideanSpace ℝ (Fin d)) := fun idx ↦ subcube d n D idx ∩ A
  have hP_disj : (Set.univ : Set (Fin d → Fin D)).PairwiseDisjoint P_sub := fun i _ j _ hne ↦
    ((pairwiseDisjoint_subcube d n D) (Set.mem_univ i) (Set.mem_univ j) hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hcov_A : Finset.univ.biUnion P_sub = A := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_sub, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦
      let ⟨i, _, hs⟩ := Finset.mem_biUnion.mp ((biUnion_subcube_eq_latticeCube hDdvd).symm ▸ hA hx)
      ⟨i, hs, hx⟩⟩
  let F (idx : Fin d → Fin D) (U : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
    #((P_sub idx).filter fun p ↦ p ∈ sphereOfGenPos d A U)
  have hU_part : ∀ U ∈ ℋ, (#U : ℝ) = ∑ idx : Fin d → Fin D, (F idx U : ℝ) := fun U hU ↦ by
    have hU_iff := (isSphere_sphereOfGenPos (hℋ_sub hU)).2
    have hU_eq : U = Finset.univ.biUnion
        fun idx ↦ (P_sub idx).filter fun p ↦ p ∈ sphereOfGenPos d A U := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, P_sub,
        Finset.mem_inter]
      refine ⟨fun hp ↦ ?_, fun ⟨_, ⟨_, hpA⟩, hpS⟩ ↦ (hU_iff p).mpr ⟨hpA, hpS⟩⟩
      obtain ⟨hpA, hpS⟩ := (hU_iff p).mp hp
      obtain ⟨i, _, hpP⟩ := Finset.mem_biUnion.mp (hcov_A ▸ hpA)
      exact ⟨i, Finset.mem_inter.mp hpP, hpS⟩
    rw [← Nat.cast_sum]; exact_mod_cast (by
      conv_lhs => rw [hU_eq]
      exact Finset.card_biUnion fun i _ j _ hij ↦
        (hP_disj (Set.mem_univ i) (Set.mem_univ j) hij).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  let ℋ_idx : (Fin d → Fin D) → Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    fun idx ↦ ℋ.filter fun U ↦ CrossesSubcube (sphereOfGenPos d A U) (P_sub idx)
  have hsum_idx : ∀ idx : Fin d → Fin D, ∑ U ∈ ℋ, (F idx U : ℝ) ≤
      K_vc * ((#(P_sub idx) : ℝ) * (#(ℋ_idx idx) : ℝ) ^ p_d + (#(ℋ_idx idx) : ℝ)) := fun idx ↦ by
    have hfilt_eq : ∑ U ∈ ℋ, (F idx U : ℝ) = ∑ U ∈ ℋ_idx idx, (F idx U : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not ℋ
        (fun U ↦ CrossesSubcube (sphereOfGenPos d A U) (P_sub idx))]
      have h0 : ∑ U ∈ ℋ.filter (fun U ↦ ¬ CrossesSubcube (sphereOfGenPos d A U) (P_sub idx)),
          (F idx U : ℝ) = 0 := Finset.sum_eq_zero fun U hU ↦ by
        have hnc := (Finset.mem_filter.mp hU).2; rw [crossesSubcube_iff, not_exists] at hnc
        simp [F, Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hnc p (Finset.mem_filter.mp hp)]
      rw [h0, add_zero]
    let R (p : EuclideanSpace ℝ (Fin d)) (U : Finset (EuclideanSpace ℝ (Fin d))) :=
      p ∈ sphereOfGenPos d A U
    have hvc : ((ℋ_idx idx).image fun U ↦ (P_sub idx).filter fun p ↦ R p U).vcDim ≤ d + 1 := by
      convert vcDim_image_filter_isSphere_le (by omega : 1 ≤ d) (P_sub idx) (ℋ_idx idx)
        (sphereOfGenPos d A) fun U hU ↦
          (isSphere_sphereOfGenPos (hℋ_sub (Finset.mem_filter.mp hU).1)).1
    have hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free
        (bipartiteIncidenceGraph (P_sub idx) (ℋ_idx idx) R) := by
      refine free_completeBipartiteGraph_bipartiteIncidenceGraph_of_filter_lt
        (P_sub idx) (ℋ_idx idx) R ht fun U₁ hU₁ U₂ hU₂ hne ↦ ?_
      have h1 := hℋ_sub (Finset.mem_filter.mp hU₁).1; have h2 := hℋ_sub (Finset.mem_filter.mp hU₂).1
      rcases isSphere_inter_isSphere_dichotomy (by omega : 2 ≤ d) (isSphere_sphereOfGenPos h1).1
          (isSphere_sphereOfGenPos h2).1 (fun heq ↦ hne (injOn_sphereOfGenPos d A h1 h2 heq)) with
        hemp | ⟨q, hsing⟩ | hksph
      · have hemp_f : (P_sub idx).filter (fun p ↦ R p U₁ ∧ R p U₂) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
            obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hp
            have hm : p ∈ sphereOfGenPos d A U₁ ∩ sphereOfGenPos d A U₂ := ⟨ha, hb⟩
            rw [hemp] at hm; exact hm
        rw [hemp_f, Finset.card_empty]; omega
      · exact (Finset.card_le_card fun p hp ↦ by
          obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hp
          have hm : p ∈ sphereOfGenPos d A U₁ ∩ sphereOfGenPos d A U₂ := ⟨ha, hb⟩
          rw [hsing, Set.mem_singleton_iff] at hm; exact Finset.mem_singleton.mpr hm).trans_lt
          (by simp; omega)
      · exact (Finset.card_le_card fun p hp ↦ by
          obtain ⟨hpP, ha, hb⟩ := Finset.mem_filter.mp hp; have hpA := (Finset.mem_inter.mp hpP).2
          exact Finset.mem_inter.mpr ⟨hpA, mem_latticeCubeSlice.mpr ⟨hA hpA, ⟨ha, hb⟩⟩⟩).trans_lt
          (hW3 _ hksph)
    have hvc_edge := card_edgeFinset_bipartiteIncidenceGraph_le_of_vcDim_le
      (P_sub idx) (ℋ_idx idx) R (by omega : 2 ≤ d + 1) hvc hfree
    rw [card_edgeFinset_bipartiteIncidenceGraph_eq_sum_filter] at hvc_edge
    have hexp : 1 - 1 / ((d + 1 : ℕ) : ℝ) = p_d := by
      have : ((d : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [p_d]; push_cast; field_simp [this]; ring
    rw [hfilt_eq]; dsimp only [F]; rw [← Nat.cast_sum]; convert hvc_edge using 2; simp only [hexp]
  have hK_nn : 0 ≤ K_vc := by
    have : 0 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ d + 1))
    dsimp only [K_vc]; positivity
  have hp0 : 0 ≤ p_d := by dsimp [p_d]; positivity
  have hp1 : p_d ≤ 1 := by dsimp [p_d]; rw [div_le_one (by positivity)]; linarith
  have hcross : ∑ idx : Fin d → Fin D, (#(ℋ_idx idx) : ℝ) ≤ c₅ * (D : ℝ) ^ (d - 1) * (#ℋ : ℝ) := by
    have hnat := sum_card_filter_crossesSubcube_le (by omega : 2 ≤ d) n D ℋ
      (sphereOfGenPos d A) P_sub (fun U hU ↦ (isSphere_sphereOfGenPos (hℋ_sub hU)).1)
      (fun _ ↦ Finset.inter_subset_left)
    simpa only [Nat.cast_mul, Nat.cast_pow, c₅] using (by exact_mod_cast hnat :
      (∑ idx : Fin d → Fin D, (#(ℋ_idx idx) : ℝ)) ≤
        (((d + 2 ^ d * 4 ^ (d - 1)) * D ^ (d - 1) * #ℋ : ℕ) : ℝ))
  have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsum_step : ∑ idx : Fin d → Fin D, (#(ℋ_idx idx) : ℝ) ^ p_d ≤
      c₅ ^ p_d * (D : ℝ) ^ ((d : ℝ) ^ 2 / ((d : ℝ) + 1)) * (#ℋ : ℝ) ^ p_d := by
    have hj := sum_rpow_le_card_rpow_mul_sum_rpow ⟨fun _ ↦ ⟨0, hD_pos⟩, Finset.mem_univ _⟩
      (fun idx ↦ (#(ℋ_idx idx) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hp0 hp1
    rw [show ((#(Finset.univ : Finset (Fin d → Fin D)) : ℕ) : ℝ) = (D : ℝ) ^ d by simp] at hj
    have hpc : (∑ idx : Fin d → Fin D, (#(ℋ_idx idx) : ℝ)) ^ p_d ≤
        c₅ ^ p_d * ((D : ℝ) ^ (d - 1)) ^ p_d * (#ℋ : ℝ) ^ p_d :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hcross hp0).trans_eq (by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
          Real.mul_rpow (by positivity) (by positivity)])
    have hDc : ((D : ℝ) ^ d) ^ (1 - p_d) * ((D : ℝ) ^ (d - 1)) ^ p_d =
        (D : ℝ) ^ ((d : ℝ) ^ 2 / ((d : ℝ) + 1)) := by
      have hds : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [← Real.rpow_natCast (D : ℝ) d, ← Real.rpow_natCast (D : ℝ) (d - 1),
        ← Real.rpow_mul hD_posR.le, ← Real.rpow_mul hD_posR.le, ← Real.rpow_add hD_posR, hds]
      dsimp only [p_d]; congr 1; field_simp [hd1_ne]; ring
    exact (hj.trans (mul_le_mul_of_nonneg_left hpc (by positivity))).trans_eq (by rw [← hDc]; ring)
  have hD_neg : (D : ℝ) ^ (-(d : ℝ)) * (D : ℝ) ^ ((d : ℝ) ^ 2 / ((d : ℝ) + 1)) =
      (D : ℝ) ^ (-p_d) := by
    rw [← Real.rpow_add hD_posR]; dsimp only [p_d]; congr 1; field_simp [hd1_ne]; ring
  calc ∑ U ∈ ℋ, (#U : ℝ) = ∑ idx : Fin d → Fin D, ∑ U ∈ ℋ, (F idx U : ℝ) := by
        rw [Finset.sum_congr rfl hU_part, Finset.sum_comm]
    _ ≤ ∑ idx : Fin d → Fin D, K_vc * ((#(P_sub idx) : ℝ) * (#(ℋ_idx idx) : ℝ) ^ p_d +
          (#(ℋ_idx idx) : ℝ)) := Finset.sum_le_sum fun idx _ ↦ hsum_idx idx
    _ ≤ ∑ idx : Fin d → Fin D, K_vc * ((2 * (n : ℝ) ^ 3 * (D : ℝ) ^ (-(d : ℝ))) *
          (#(ℋ_idx idx) : ℝ) ^ p_d + (#(ℋ_idx idx) : ℝ)) := Finset.sum_le_sum fun idx _ ↦
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (hW2 idx) (by positivity))
          le_rfl) hK_nn
    _ = K_vc * ((2 * (n : ℝ) ^ 3 * (D : ℝ) ^ (-(d : ℝ))) *
          (∑ idx : Fin d → Fin D, (#(ℋ_idx idx) : ℝ) ^ p_d) +
          ∑ idx : Fin d → Fin D, (#(ℋ_idx idx) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ K_vc * ((2 * (n : ℝ) ^ 3 * (D : ℝ) ^ (-(d : ℝ))) * (c₅ ^ p_d * (D : ℝ) ^ ((d : ℝ) ^ 2 /
          ((d : ℝ) + 1)) * (#ℋ : ℝ) ^ p_d) + c₅ * (D : ℝ) ^ (d - 1) * (#ℋ : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum_step
          (by positivity)) hcross) hK_nn
    _ = _ := by change _ = K_vc * (2 * c₅ ^ p_d * (n : ℝ) ^ 3 * (D : ℝ) ^ (-p_d) *
        (#ℋ : ℝ) ^ p_d + c₅ * (D : ℝ) ^ (d - 1) * (#ℋ : ℝ)); rw [← hD_neg]; ring

private lemma exists_dyadic_balance_of_le_D_max {d k : ℕ} (hd : 3 ≤ d)
    {n : ℕ} (hn_pos : 0 < (n : ℝ)) {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hW1_hi : (#A : ℝ) ≤ 2 * (n : ℝ) ^ 3)
    {ℋ : Finset (Finset (EuclideanSpace ℝ (Fin d)))} (hℋ_sub : ℋ ⊆ genPosSpheres d A)
    (hℋ_pos : 0 < (#ℋ : ℝ)) :
    let denom : ℝ := (d : ℝ) ^ 2 + (d : ℝ) - 1
    let D_star : ℝ := (n : ℝ) ^ (3 * ((d : ℝ) + 1) / denom) * (#ℋ : ℝ) ^ (-(1 / denom))
    D_star ≤ ((2 ^ ((5 * k) / (2 * d)) : ℕ) : ℝ) →
    ∃ m ≤ (5 * k) / (2 * d),
      ((2 ^ m : ℕ) : ℝ) ≤ 2 * D_star ∧ D_star ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
  intro denom D_star hcase
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdenom_pos : 0 < denom := by dsimp [denom]; nlinarith
  have hD_star_pos : 0 < D_star := by positivity
  by_cases hD1 : D_star < 1
  · refine ⟨0, Nat.zero_le _, ?_, by simp only [pow_zero, Nat.cast_one, mul_one]; linarith⟩
    simp only [pow_zero, Nat.cast_one]
    have hℋ_le : (#ℋ : ℝ) ≤ 2 ^ (d + 1) * (n : ℝ) ^ (3 * (d + 1)) :=
      ((by exact_mod_cast (Finset.card_le_card hℋ_sub).trans (card_genPosSpheres_le d A) :
        (#ℋ : ℝ) ≤ (#A : ℝ) ^ (d + 1)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
        hW1_hi _)).trans_eq (by ring)
    have h1 : (#ℋ : ℝ) ^ (1 / denom) ≤
        (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / denom) * (n : ℝ) ^ (3 * ((d : ℝ) + 1) / denom) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hℋ_le (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) (d + 1),
        ← Real.rpow_natCast (n : ℝ) (3 * (d + 1)), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul hn_pos.le]
      congr 2 <;> [ring; (push_cast; ring)]
    have h2d : (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / denom) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [div_le_one hdenom_pos]; dsimp [denom]; push_cast; nlinarith
    have hinv_D : (#ℋ : ℝ) ^ (1 / denom) / (n : ℝ) ^ (3 * ((d : ℝ) + 1) / denom) = 1 / D_star := by
      dsimp [D_star]; rw [Real.rpow_neg (Nat.cast_nonneg _)]; field_simp
    have hcomb : 1 / D_star ≤ 2 := by
      rw [← hinv_D, div_le_iff₀ (by positivity)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2d (by positivity))
    rw [div_le_iff₀ hD_star_pos] at hcomb; linarith
  · push Not at hD1
    let N_f := Nat.floor D_star; let m := Nat.log 2 N_f
    have hN_f_ge1 : 1 ≤ N_f := Nat.le_floor (by push_cast; linarith)
    refine ⟨m, (Nat.log_mono_right (Nat.floor_le_of_le hcase)).trans_eq
      (Nat.log_pow (by decide : 1 < 2) _),
      ((Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans
        (Nat.floor_le hD_star_pos.le)).trans (by linarith), ?_⟩
    have hlt : N_f < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N_f
    exact (Nat.lt_floor_add_one D_star).le.trans
      (by exact_mod_cast (by rw [pow_succ'] at hlt; omega : N_f + 1 ≤ 2 * 2 ^ m))

private lemma card_r_rich_genPosSpheres_le {d : ℕ} (hd : 3 ≤ d)
    {c_t c_sph : ℝ} (hc_t : 0 < c_t) (_hc_sph : 0 < c_sph) :
    ∃ c₈ > (0 : ℝ), ∀ {k t : ℕ}, 2 ≤ k → 2 ≤ t →
      (t : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (c_t / Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ))) →
      ∀ {A : Finset (EuclideanSpace ℝ (Fin d))}, A ⊆ latticeCube d (2 ^ k) →
        ((2 ^ k : ℕ) : ℝ) ^ 3 / 2 ≤ (#A : ℝ) → (#A : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) ^ 3 →
        (∀ m ≤ (5 * k) / (2 * d), ∀ idx : Fin d → Fin (2 ^ m),
          (#(subcube d (2 ^ k) (2 ^ m) idx ∩ A) : ℝ) ≤
            2 * ((2 ^ k : ℕ) : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ))) →
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsKSphere d (d - 2) S →
          #(A ∩ latticeCubeSlice d (2 ^ k) S) < t) →
        (∀ U ∈ genPosSpheres d A, (#U : ℝ) ≤
          2 * ((2 ^ k : ℕ) : ℝ) ^ (1 + c_sph / Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ)))) →
        ∀ r : ℕ, 1 ≤ r →
          (#((genPosSpheres d A).filter fun U ↦ r ≤ #U) : ℝ) ≤
            ((2 ^ k : ℕ) : ℝ) ^
              (3 * ((d : ℝ) + 1) + c₈ / Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ))) *
              (r : ℝ) ^ (-(((d : ℝ) ^ 2 + (d : ℝ) - 1) / ((d : ℝ) - 1))) := by
  classical
  let p_d : ℝ := (d : ℝ) / ((d : ℝ) + 1); let c₅ : ℝ := ((d + 2 ^ d * 4 ^ (d - 1) : ℕ) : ℝ)
  let C_vc_base : ℝ := 10 * (((d + 1 : ℕ) : ℝ) + 1) *
    (((d + 1 : ℕ) : ℝ) * Real.logb 2 ((d + 1 : ℕ) : ℝ)) ^ (d + 1)
  let C_geom : ℝ := 2 * c₅ ^ p_d * 2 ^ p_d + c₅ * 2 ^ (d - 1)
  obtain ⟨a₁, _, ha₁⟩ := exists_rpow_div_logb_logb_ge_const (C_vc_base * C_geom)
  let denom : ℝ := (d : ℝ) ^ 2 + (d : ℝ) - 1; let dm1 : ℝ := (d : ℝ) - 1
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdenom_pos : 0 < denom := by dsimp [denom]; nlinarith
  have hdm1_pos : 0 < dm1 := by dsimp [dm1]; linarith
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  let c₄ : ℝ := a₁ + ((2 * (d + 1) + 1 : ℕ) : ℝ) * c_t
  let E_r : ℝ := denom / dm1; let C_case2 : ℝ := denom + E_r
  let c₈ : ℝ := max (c₄ * E_r) (C_case2 + E_r * c_sph)
  refine ⟨c₈, lt_of_lt_of_le (by dsimp [c₄, E_r]; positivity) (le_max_left _ _),
    fun {k t} hk ht ht_bound {A} hA _ hW1_hi hW2 hW3 hW3' r hr ↦ ?_⟩
  let n : ℕ := 2 ^ k
  have hn3 : 3 ≤ n := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  obtain ⟨hL_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn3
  let ℋ := (genPosSpheres d A).filter fun U ↦ r ≤ #U
  rcases ℋ.eq_empty_or_nonempty with hemp | hℋ_ne
  · change (#ℋ : ℝ) ≤ _; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hℋ_pos : (0 : ℝ) < (#ℋ : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hℋ_ne)
  let R_max : ℝ := 2 * (n : ℝ) ^ (1 + c_sph / L)
  by_cases hr_gt : R_max < (r : ℝ)
  · exfalso; obtain ⟨U₀, hU₀⟩ := hℋ_ne; rw [Finset.mem_filter] at hU₀
    have := hW3' U₀ hU₀.1; have : (r : ℝ) ≤ (#U₀ : ℝ) := by exact_mod_cast hU₀.2
    dsimp only [R_max, L, n] at hr_gt; linarith
  have hr_le_R : (r : ℝ) ≤ R_max := not_lt.mp hr_gt
  have hℋ_sub : ℋ ⊆ genPosSpheres d A := Finset.filter_subset _ _
  let m_max : ℕ := (5 * k) / (2 * d)
  let D_star : ℝ := (n : ℝ) ^ (3 * ((d : ℝ) + 1) / denom) * (#ℋ : ℝ) ^ (-(1 / denom))
  have hD_star_pos : 0 < D_star := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  by_cases hcase : D_star ≤ ((2 ^ m_max : ℕ) : ℝ)
  · obtain ⟨m, hm_le, hD_le, _⟩ :=
      exists_dyadic_balance_of_le_D_max hd hn_pos hW1_hi hℋ_sub hℋ_pos hcase
    let D : ℕ := 2 ^ m; have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hinc := sum_card_subcube_incidence_bound hd hk ht hm_le hA (hW2 m hm_le) hW3 hℋ_sub
    change ∑ U ∈ ℋ, (#U : ℝ) ≤ _ at hinc
    let T_rhs : ℝ := (n : ℝ) ^ (3 * ((d : ℝ) ^ 2 - 1) / denom) * (#ℋ : ℝ) ^ ((d : ℝ) ^ 2 / denom)
    have hD_term1 : (D : ℝ) ^ (-p_d) ≤ 2 ^ p_d * D_star ^ (-p_d) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < D_star / 2) (by linarith : D_star / 2 ≤ _)
        (neg_nonpos.mpr (by dsimp [p_d]; positivity))).trans_eq (by
          rw [div_eq_mul_inv, Real.mul_rpow hD_star_pos.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm])
    have hD_term2 : (D : ℝ) ^ (d - 1) ≤ 2 ^ (d - 1) * D_star ^ (d - 1) :=
      (pow_le_pow_left₀ hD_pos.le hD_le (d - 1)).trans_eq (mul_pow _ _ _)
    have hexp_n1 : (n : ℝ) ^ 3 * D_star ^ (-p_d) * (#ℋ : ℝ) ^ p_d = T_rhs := by
      dsimp only [D_star, T_rhs]; rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hℋ_pos.le, ← Real.rpow_natCast (n : ℝ) 3]
      calc _ = ((n : ℝ) ^ ((3 : ℕ) : ℝ) * (n : ℝ) ^ (3 * ((d : ℝ) + 1) / denom * (-p_d))) *
            ((#ℋ : ℝ) ^ (-(1 / denom) * (-p_d)) * (#ℋ : ℝ) ^ p_d) := by ring
        _ = _ := by rw [← Real.rpow_add hn_pos, ← Real.rpow_add hℋ_pos]; dsimp only [p_d]
                    congr 2 <;> [push_cast; skip] <;> field_simp [hd1_ne, hdenom_pos.ne'] <;>
                      dsimp only [denom] <;> ring
    have hexp_n2 : D_star ^ (d - 1) * (#ℋ : ℝ) = T_rhs := by
      have hmul_H : (#ℋ : ℝ) ^ (-(1 / denom) * ((d - 1 : ℕ) : ℝ)) * (#ℋ : ℝ) =
          (#ℋ : ℝ) ^ (-(1 / denom) * ((d - 1 : ℕ) : ℝ) + 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one (#ℋ : ℝ)]
        rw [← Real.rpow_add hℋ_pos]
      dsimp only [D_star, T_rhs]; rw [← Real.rpow_natCast _ (d - 1),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul hℋ_pos.le, mul_assoc, hmul_H,
        show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]]
      congr 2 <;> [ring; (field_simp [hdenom_pos.ne']; dsimp only [denom]; ring)]
    let K_vc : ℝ := 10 * (((d + 1 : ℕ) : ℝ) + 1) * (t : ℝ) ^ (2 * (d + 1) + 1) *
      (((d + 1 : ℕ) : ℝ) * Real.logb 2 ((d + 1 : ℕ) : ℝ)) ^ (d + 1)
    have hK_bound : K_vc * C_geom ≤ (n : ℝ) ^ (c₄ / L) := by
      have ht_pow : (t : ℝ) ^ (2 * (d + 1) + 1) ≤ (n : ℝ) ^ ((((2 * (d + 1) + 1 : ℕ) : ℝ) *
          c_t) / L) := (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_bound _).trans_eq
        (by rw [← Real.rpow_natCast _ (2 * (d + 1) + 1), ← Real.rpow_mul hn_pos.le]; congr 1; ring)
      rw [show K_vc * C_geom = (C_vc_base * C_geom) * (t : ℝ) ^ (2 * (d + 1) + 1) by
        dsimp only [K_vc, C_vc_base]; ring]
      exact (mul_le_mul (ha₁ hn3) ht_pow (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hn_pos]; congr 1; dsimp [c₄]; ring)
    have hcomb : (r : ℝ) * (#ℋ : ℝ) ≤
        (n : ℝ) ^ (3 * ((d : ℝ) ^ 2 - 1) / denom + c₄ / L) * (#ℋ : ℝ) ^ ((d : ℝ) ^ 2 / denom) := by
      have hK_nn : 0 ≤ K_vc := by
        have : 0 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) :=
          Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ d + 1))
        dsimp only [K_vc]; positivity
      have h1 : 2 * c₅ ^ p_d * (n : ℝ) ^ 3 * (D : ℝ) ^ (-p_d) * (#ℋ : ℝ) ^ p_d ≤
          (2 * c₅ ^ p_d * 2 ^ p_d) * T_rhs := by
        rw [← hexp_n1]; exact (by gcongr : 2 * c₅ ^ p_d * (n : ℝ) ^ 3 * (D : ℝ) ^ (-p_d) *
          (#ℋ : ℝ) ^ p_d ≤ 2 * c₅ ^ p_d * (n : ℝ) ^ 3 * (2 ^ p_d * D_star ^ (-p_d)) *
          (#ℋ : ℝ) ^ p_d).trans_eq (by ring)
      have h2 : c₅ * (D : ℝ) ^ (d - 1) * (#ℋ : ℝ) ≤ (c₅ * 2 ^ (d - 1)) * T_rhs := by
        rw [← hexp_n2]; exact (by gcongr : c₅ * (D : ℝ) ^ (d - 1) * (#ℋ : ℝ) ≤
          c₅ * (2 ^ (d - 1) * D_star ^ (d - 1)) * (#ℋ : ℝ)).trans_eq (by ring)
      have hmid : 2 * c₅ ^ p_d * (n : ℝ) ^ 3 * (D : ℝ) ^ (-p_d) * (#ℋ : ℝ) ^ p_d +
          c₅ * (D : ℝ) ^ (d - 1) * (#ℋ : ℝ) ≤ C_geom * T_rhs :=
        (add_le_add h1 h2).trans_eq (by dsimp [C_geom]; ring)
      have hsum_lb : (r : ℝ) * (#ℋ : ℝ) ≤ ∑ U ∈ ℋ, (#U : ℝ) :=
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] : (r : ℝ) * (#ℋ : ℝ) = ∑ _U ∈ ℋ,
          (r : ℝ)).trans_le (Finset.sum_le_sum fun U hU ↦ by
            exact_mod_cast (Finset.mem_filter.mp hU).2)
      calc (r : ℝ) * (#ℋ : ℝ) ≤ (K_vc * C_geom) * T_rhs :=
            (hsum_lb.trans hinc).trans ((mul_le_mul_of_nonneg_left hmid hK_nn).trans_eq (by ring))
        _ ≤ (n : ℝ) ^ (c₄ / L) * T_rhs := by gcongr
        _ = _ := by dsimp only [T_rhs]; rw [← mul_assoc, mul_comm ((n : ℝ) ^ (c₄ / L)),
            ← Real.rpow_add hn_pos, add_comm]
    have hdiv_ℋ : (r : ℝ) * (#ℋ : ℝ) ^ (dm1 / denom) ≤
        (n : ℝ) ^ (3 * ((d : ℝ) ^ 2 - 1) / denom + c₄ / L) := by
      have hpos : 0 < (#ℋ : ℝ) ^ ((d : ℝ) ^ 2 / denom) := by positivity
      have hdiv := div_le_div_of_nonneg_right hcomb hpos.le
      rw [mul_div_cancel_right₀ _ hpos.ne', mul_div_assoc] at hdiv
      refine hdiv.trans_eq' ?_; congr 1; conv_lhs => congr; rw [← Real.rpow_one (#ℋ : ℝ)]
      rw [← Real.rpow_sub hℋ_pos]; congr 1; field_simp [hdenom_pos.ne']
      dsimp only [denom, dm1]; ring
    have hraised := Real.rpow_le_rpow (by positivity) hdiv_ℋ (by positivity : 0 ≤ E_r)
    rw [Real.mul_rpow hr_pos.le (by positivity), ← Real.rpow_mul hℋ_pos.le,
      ← Real.rpow_mul hn_pos.le, show dm1 / denom * E_r = 1 by
        dsimp only [E_r]; field_simp [hdenom_pos.ne', hdm1_pos.ne'], Real.rpow_one,
      show (3 * ((d : ℝ) ^ 2 - 1) / denom + c₄ / L) * E_r = 3 * ((d : ℝ) + 1) + (c₄ * E_r) / L by
        dsimp only [E_r]; field_simp [hdm1_pos.ne', hdenom_pos.ne']; dsimp only [denom, dm1]; ring]
      at hraised
    have hle_final : (#ℋ : ℝ) ≤ (n : ℝ) ^ (3 * ((d : ℝ) + 1) + (c₄ * E_r) / L) *
        (r : ℝ) ^ (-E_r) := by
      have hdiv := div_le_div_of_nonneg_right hraised (by positivity : 0 ≤ (r : ℝ) ^ E_r)
      rw [mul_comm ((r : ℝ) ^ E_r), mul_div_cancel_right₀ _ (by positivity)] at hdiv
      rwa [div_eq_mul_inv, ← Real.rpow_neg hr_pos.le] at hdiv
    exact hle_final.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn_ge1
      (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_left _ _) hL_pos.le))) (by positivity))
  · push Not at hcase
    have hD_max_lb :
        (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / (2 * (d : ℝ))) ≤ ((2 ^ m_max : ℕ) : ℝ) := by
      have hm_lt : (5 : ℝ) * (k : ℝ) / (2 * (d : ℝ)) - 1 < (m_max : ℝ) := by
        have := Nat.div_add_mod (5 * k) (2 * d); have := Nat.mod_lt (5 * k) (by omega : 0 < 2 * d)
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
        exact_mod_cast (by dsimp only [m_max] at *; linarith : 5 * k < (m_max + 1) * (2 * d))
      have h2m_eq : (2 : ℝ) ^ ((5 : ℝ) * (k : ℝ) / (2 * (d : ℝ)) - 1) =
          (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / (2 * (d : ℝ))) := by
        rw [show (n : ℝ) = (2 : ℝ) ^ (k : ℝ) from
            (by dsimp only [n]; rw [Real.rpow_natCast]; push_cast; rfl),
          ← Real.rpow_mul zero_le_two, sub_eq_add_neg, Real.rpow_add zero_lt_two,
          Real.rpow_neg zero_le_two, Real.rpow_one]; ring_nf
      exact h2m_eq.symm.le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two hm_lt.le).trans_eq
        (by rw [Real.rpow_natCast]; push_cast; rfl))
    have hℋ_pow_lt : (#ℋ : ℝ) ^ (1 / denom) <
        2 * (n : ℝ) ^ (3 * ((d : ℝ) + 1) / denom - 5 / (2 * (d : ℝ))) := by
      have hmul := mul_lt_mul_of_pos_right (hD_max_lb.trans_lt hcase)
        (by positivity : 0 < 2 * (#ℋ : ℝ) ^ (1 / denom))
      have hright : D_star * (2 * (#ℋ : ℝ) ^ (1 / denom)) =
          2 * (n : ℝ) ^ (3 * ((d : ℝ) + 1) / denom) := by
        dsimp only [D_star]; rw [Real.rpow_neg hℋ_pos.le]
        have hne : (#ℋ : ℝ) ^ (1 / denom) ≠ 0 := by positivity
        field_simp [hne]
      rw [show (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / (2 * (d : ℝ))) * (2 * (#ℋ : ℝ) ^ (1 / denom)) =
        (#ℋ : ℝ) ^ (1 / denom) * (n : ℝ) ^ ((5 : ℝ) / (2 * (d : ℝ))) by ring, hright] at hmul
      have hdiv := div_lt_div_of_pos_right hmul (by positivity :
        0 < (n : ℝ) ^ ((5 : ℝ) / (2 * (d : ℝ))))
      rw [mul_div_cancel_right₀ _ (by positivity)] at hdiv
      rwa [mul_div_assoc, ← Real.rpow_sub hn_pos] at hdiv
    have hℋ_upper : (#ℋ : ℝ) ≤
        (2 : ℝ) ^ denom * (n : ℝ) ^ (3 * ((d : ℝ) + 1) - 5 * denom / (2 * (d : ℝ))) := by
      have hrpow := Real.rpow_le_rpow (by positivity) hℋ_pow_lt.le hdenom_pos.le
      rw [← Real.rpow_mul hℋ_pos.le, one_div_mul_cancel hdenom_pos.ne', Real.rpow_one,
        Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hn_pos.le] at hrpow
      exact hrpow.trans_eq (by congr 2; field_simp [hdenom_pos.ne'])
    have hr_pow : (r : ℝ) ^ E_r ≤ (2 : ℝ) ^ E_r * (n : ℝ) ^ (E_r + E_r * c_sph / L) :=
      (Real.rpow_le_rpow hr_pos.le hr_le_R (by positivity)).trans_eq (by
        dsimp only [R_max]; rw [Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_mul hn_pos.le]; congr 2; ring)
    have hexp_deficit : 3 * ((d : ℝ) + 1) - 5 * denom / (2 * (d : ℝ)) + (E_r + E_r * c_sph / L) ≤
        3 * ((d : ℝ) + 1) + E_r * c_sph / L := by
      have : E_r - 5 * denom / (2 * (d : ℝ)) ≤ 0 := by
        dsimp only [E_r]; rw [sub_nonpos, div_le_div_iff₀ hdm1_pos (by positivity)]
        have := hdenom_pos.le; nlinarith
      linarith
    calc (#ℋ : ℝ) = (#ℋ : ℝ) * (r : ℝ) ^ E_r * (r : ℝ) ^ (-E_r) := by
          rw [mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ ((2 : ℝ) ^ denom * (n : ℝ) ^ (3 * ((d : ℝ) + 1) - 5 * denom / (2 * (d : ℝ))) *
            ((2 : ℝ) ^ E_r * (n : ℝ) ^ (E_r + E_r * c_sph / L))) * (r : ℝ) ^ (-E_r) := by gcongr
      _ = ((2 : ℝ) ^ denom * (2 : ℝ) ^ E_r) * ((n : ℝ) ^ (3 * ((d : ℝ) + 1) - 5 * denom /
            (2 * (d : ℝ))) * (n : ℝ) ^ (E_r + E_r * c_sph / L)) * (r : ℝ) ^ (-E_r) := by ring
      _ = (2 : ℝ) ^ C_case2 * (n : ℝ) ^ (3 * ((d : ℝ) + 1) - 5 * denom / (2 * (d : ℝ)) +
            (E_r + E_r * c_sph / L)) * (r : ℝ) ^ (-E_r) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ (C_case2 / L) * (n : ℝ) ^ (3 * ((d : ℝ) + 1) + E_r * c_sph / L) *
            (r : ℝ) ^ (-E_r) := by
          gcongr; exact two_rpow_le_rpow_div_logb_logb hn3 (by dsimp [C_case2, E_r]; positivity)
      _ = (n : ℝ) ^ (3 * ((d : ℝ) + 1) + (C_case2 + E_r * c_sph) / L) * (r : ℝ) ^ (-E_r) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c₈ / L) * (r : ℝ) ^ (-E_r) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn_ge1
            (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right _ _) hL_pos.le)))
            (by positivity)

private lemma card_cospherical_genPos_subsets_le {d : ℕ} (hd : 3 ≤ d)
    {c_t c_sph : ℝ} (hc_t : 0 < c_t) (hc_sph : 0 < c_sph) :
    ∃ c₈' > (0 : ℝ), ∀ {k t : ℕ}, 2 ≤ k → 2 ≤ t →
      (t : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (c_t / Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ))) →
      ∀ {A : Finset (EuclideanSpace ℝ (Fin d))}, A ⊆ latticeCube d (2 ^ k) →
        ((2 ^ k : ℕ) : ℝ) ^ 3 / 2 ≤ (#A : ℝ) → (#A : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) ^ 3 →
        (∀ m ≤ (5 * k) / (2 * d), ∀ idx : Fin d → Fin (2 ^ m),
          (#(subcube d (2 ^ k) (2 ^ m) idx ∩ A) : ℝ) ≤
            2 * ((2 ^ k : ℕ) : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ))) →
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsKSphere d (d - 2) S →
          #(A ∩ latticeCubeSlice d (2 ^ k) S) < t) →
        (∀ U ∈ genPosSpheres d A, (#U : ℝ) ≤
          2 * ((2 ^ k : ℕ) : ℝ) ^ (1 + c_sph / Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ)))) →
        ∀ [DecidablePred (LiesOnSphere d)] [DecidablePred (LiesOnHyperplane d)],
        (#((A.powersetCard (d + 2)).filter
            fun T ↦ LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) : ℝ) ≤
          ((2 ^ k : ℕ) : ℝ) ^
            (3 * ((d : ℝ) + 1) + c₈' / Real.logb 2 (Real.logb 2 ((2 ^ k : ℕ) : ℝ))) := by
  classical
  obtain ⟨c₈, hc₈_pos, hc₈⟩ := card_r_rich_genPosSpheres_le hd hc_t hc_sph
  let q : ℝ := (2 : ℝ) ^ (-((1 : ℝ) / ((d : ℝ) - 1)))
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hq_pos : 0 < q := by positivity
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by positivity)))
  obtain ⟨c_dyad, hc_dyad_pos, hc_dyad⟩ :=
    exists_rpow_div_logb_logb_ge_const ((2 : ℝ) ^ (d + 2) / (1 - q))
  refine ⟨c₈ + c_dyad, add_pos hc₈_pos hc_dyad_pos,
    fun {k t} hk ht ht_bound {A} hA hW1_lo hW1_hi hW2 hW3 hW3' _ _ ↦ ?_⟩
  let n : ℕ := 2 ^ k
  have hn3 : 3 ≤ n := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let 𝒜 := genPosSpheres d A; let 𝒜_big := 𝒜.filter fun U ↦ d + 2 ≤ #U
  let L := Nat.log 2 (#A); let Ln := Real.logb 2 (Real.logb 2 (n : ℝ))
  let bucket (i : ℕ) := 𝒜.filter fun U ↦ 2 ^ i ≤ #U
  have hsum_big : ∑ U ∈ 𝒜, ((#U).choose (d + 2) : ℝ) = ∑ U ∈ 𝒜_big, ((#U).choose (d + 2) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not 𝒜 (fun U ↦ d + 2 ≤ #U)]
    have h0 : ∑ U ∈ 𝒜.filter (fun U ↦ ¬ (d + 2 ≤ #U)), ((#U).choose (d + 2) : ℝ) = 0 :=
      Finset.sum_eq_zero fun U hU ↦ by
        simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hU).2)]
    rw [h0, add_zero]
  have hsum_bucket : ∑ U ∈ 𝒜_big, ((#U).choose (d + 2) : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 L, (#(bucket i) : ℝ) * (((2 ^ (i + 1)).choose (d + 2) : ℕ) : ℝ) := by
    have hcov : 𝒜_big ⊆ (Finset.Icc 1 L).biUnion fun i ↦
        𝒜.filter fun U ↦ 2 ^ i ≤ #U ∧ #U < 2 ^ (i + 1) := fun U hU ↦ by
      obtain ⟨hU_𝒜, hU_ge⟩ := Finset.mem_filter.mp hU
      have hi1 : 1 ≤ Nat.log 2 (#U) := (Nat.log_pow (by decide : 1 < 2) 1).symm.trans_le
        (Nat.log_mono_right (by omega : 2 ^ 1 ≤ #U))
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 (#U), Finset.mem_Icc.mpr ⟨hi1, Nat.log_mono_right
          (Finset.card_le_card (mem_genPosSpheres.mp hU_𝒜).1)⟩, Finset.mem_filter.mpr
        ⟨hU_𝒜, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩⟩
    calc ∑ U ∈ 𝒜_big, ((#U).choose (d + 2) : ℝ)
        ≤ ∑ U ∈ (Finset.Icc 1 L).biUnion (fun i ↦ 𝒜.filter fun U ↦ 2 ^ i ≤ #U ∧ #U < 2 ^ (i + 1)),
            ((#U).choose (d + 2) : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
              Nat.cast_nonneg _
      _ ≤ ∑ i ∈ Finset.Icc 1 L, ∑ U ∈ 𝒜.filter (fun U ↦ 2 ^ i ≤ #U ∧ #U < 2 ^ (i + 1)),
            ((#U).choose (d + 2) : ℝ) := sum_biUnion_le_sum_sum _ _ _ fun _ ↦ Nat.cast_nonneg _
      _ ≤ ∑ i ∈ Finset.Icc 1 L, ∑ _U ∈ bucket i, (((2 ^ (i + 1)).choose (d + 2) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ (Finset.sum_le_sum fun _ hU ↦ Nat.cast_le.mpr
            (Nat.choose_le_choose _ (Finset.mem_filter.mp hU).2.2.le)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hU ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hU).1, (Finset.mem_filter.mp hU).2.1⟩)
              fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
  have hterm_le : ∀ i ∈ Finset.Icc 1 L,
      (#(bucket i) : ℝ) * (((2 ^ (i + 1)).choose (d + 2) : ℕ) : ℝ) ≤
        (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c₈ / Ln) * ((2 : ℝ) ^ (d + 2) * q ^ i) := fun i _ ↦ by
    have hrich : (#(bucket i) : ℝ) ≤ _ :=
      hc₈ hk ht ht_bound hA hW1_lo hW1_hi hW2 hW3 hW3' (2 ^ i) Nat.one_le_two_pow
    have hchoose : (((2 ^ (i + 1)).choose (d + 2) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (d + 2) * ((2 ^ i : ℕ) : ℝ) ^ (d + 2) := by
      have hnat := (Nat.choose_le_pow (2 ^ (i + 1)) (d + 2)).trans_eq
        (by rw [pow_succ' 2 i, mul_pow] : (2 ^ (i + 1)) ^ (d + 2) = 2 ^ (d + 2) * (2 ^ i) ^ (d + 2))
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr hnat :
        (((2 ^ (i + 1)).choose (d + 2) : ℕ) : ℝ) ≤ ((2 ^ (d + 2) * (2 ^ i) ^ (d + 2) : ℕ) : ℝ))
    have h2i_pow : ((2 ^ i : ℕ) : ℝ) ^ (-(((d : ℝ) ^ 2 + (d : ℝ) - 1) / ((d : ℝ) - 1))) *
        ((2 ^ i : ℕ) : ℝ) ^ (d + 2) = q ^ i := by
      rw [← Real.rpow_natCast ((2 ^ i : ℕ) : ℝ) (d + 2), ← Real.rpow_add (by positivity),
        show ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ (i : ℝ) by rw [Real.rpow_natCast]; push_cast; rfl,
        ← Real.rpow_mul zero_le_two, show q ^ i = (2 : ℝ) ^ ((i : ℝ) * (-((1 : ℝ) / ((d : ℝ) -
          1)))) by dsimp only [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ _) i,
            ← Real.rpow_mul zero_le_two]; congr 1; ring]
      congr 2; push_cast; field_simp [hdm1_pos.ne']; ring
    exact (mul_le_mul hrich hchoose (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← h2i_pow]; ring)
  have hgeom : (2 : ℝ) ^ (d + 2) * ∑ i ∈ Finset.Icc 1 L, q ^ i ≤ (2 : ℝ) ^ (d + 2) / (1 - q) := by
    have hg : ∑ i ∈ Finset.Icc 1 L, q ^ i ≤ 1 / (1 - q) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)) fun _ _ _ ↦ pow_nonneg hq_pos.le _).trans
        ((le_div_iff₀ h1mq_pos).mpr
          (by rw [geom_sum_mul_neg q (L + 1)]; linarith [pow_nonneg hq_pos.le (L + 1)]))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hg) (by positivity)
  calc (#((A.powersetCard (d + 2)).filter
        fun T ↦ LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) : ℝ)
      ≤ ∑ U ∈ 𝒜, ((#U).choose (d + 2) : ℝ) := card_cospherical_genPos_le_sum_choose (by omega) A
    _ ≤ ∑ i ∈ Finset.Icc 1 L, (#(bucket i) : ℝ) * (((2 ^ (i + 1)).choose (d + 2) : ℕ) : ℝ) :=
        hsum_big ▸ hsum_bucket
    _ ≤ (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c₈ / Ln) *
          ((2 : ℝ) ^ (d + 2) * ∑ i ∈ Finset.Icc 1 L, q ^ i) :=
        (Finset.sum_le_sum hterm_le).trans_eq (by rw [← Finset.mul_sum, ← Finset.mul_sum])
    _ ≤ (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c₈ / Ln) * ((2 : ℝ) ^ (d + 2) / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c₈ / Ln) * (n : ℝ) ^ (c_dyad / Ln) :=
        mul_le_mul_of_nonneg_left (hc_dyad hn3) (by positivity)
    _ = _ := by dsimp only [Ln]; rw [← Real.rpow_add hn_pos]; congr 1; ring

end DeterministicIncidence

/-! ### 4. Stage 1 Random Subset Existence for Large Powers of $2$ -/

section StageOneRandomSubset

private lemma exp_tail_sub_two_cover {d k C₀ U₀ : ℕ} {c_sub : ℝ} (hd : 3 ≤ d)
    (hc_sub_pos : 0 < c_sub) (hU₀_ge10 : 10 ≤ U₀)
    (hU₀_c : (8 / c_sub) * (2 + (C₀ : ℝ)) ≤ (U₀ : ℝ))
    (hC₀ : max 1 (3 * (Real.log (d : ℝ) + (d : ℝ) ^ 2 * Real.log 2 + 4)) < (2 : ℝ) ^ C₀)
    (hk : 2 ^ U₀ ≤ k) :
    let n : ℕ := 2 ^ k
    let M_sub : ℝ := (n : ℝ) ^ (c_sub / Real.logb 2 (Real.logb 2 (n : ℝ)))
    ((d : ℝ) * (n : ℝ) ^ (d ^ 2)) * Real.exp (-(M_sub / 3)) ≤ 1 / 20 := by
  intro n M_sub
  have hk_ge1 : 1 ≤ k := Nat.one_le_two_pow.trans hk
  let u := Real.logb 2 (k : ℝ); let m := Nat.floor u
  have hu_ge_U₀ : (U₀ : ℝ) ≤ u := logb_two_pow_nat U₀ ▸
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hk)
  have hu_ge10 : (10 : ℝ) ≤ u := (by exact_mod_cast hU₀_ge10 : (10 : ℝ) ≤ U₀).trans hu_ge_U₀
  have hm_ge10 : 10 ≤ m := Nat.le_floor hu_ge10
  have hu_le_2m : u ≤ 2 * (m : ℝ) := by
    have := Nat.lt_floor_add_one u; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hu_div_ge : u ^ 2 / 8 ≤ (2 : ℝ) ^ u / u := by
    have hu_pos : 0 < u := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm3 : (m : ℝ) ^ 3 ≤ (2 : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast two_pow_ge_cube hm_ge10
    have h2u_ge : (m : ℝ) ^ 3 ≤ (2 : ℝ) ^ u :=
      hm3.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hu_pos.le))
    calc u ^ 2 / 8 ≤ (2 * (m : ℝ)) ^ 2 / 8 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_pos.le hu_le_2m 2) (by norm_num)
      _ = (m : ℝ) ^ 3 / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
      _ ≤ (2 : ℝ) ^ u / u := div_le_div₀ (by positivity) h2u_ge hu_pos hu_le_2m
  have hk_eq_2u : (k : ℝ) = (2 : ℝ) ^ u :=
    (Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast (by omega : 0 < k))).symm
  have hexp_ge : 2 * u + (C₀ : ℝ) ≤ c_sub * (k : ℝ) / u := by
    have hc_mul : 2 + (C₀ : ℝ) ≤ (c_sub / 8) * u :=
      (mul_le_mul_of_nonneg_left (hU₀_c.trans hu_ge_U₀) (by positivity : 0 ≤ c_sub / 8)).trans_eq'
        (by field_simp [hc_sub_pos.ne'])
    calc 2 * u + (C₀ : ℝ) ≤ (2 + (C₀ : ℝ)) * u := by nlinarith
      _ ≤ ((c_sub / 8) * u) * u := mul_le_mul_of_nonneg_right hc_mul (by linarith)
      _ ≤ c_sub * ((2 : ℝ) ^ u / u) := by
          rw [show ((c_sub / 8) * u) * u = c_sub * (u ^ 2 / 8) by ring]
          exact mul_le_mul_of_nonneg_left hu_div_ge hc_sub_pos.le
      _ = c_sub * (k : ℝ) / u := by rw [← hk_eq_2u]; ring
  have hM_sub_eq : M_sub = (2 : ℝ) ^ (c_sub * (k : ℝ) / u) := by
    dsimp only [M_sub, u]; rw [show (n : ℝ) = (2 : ℝ) ^ k by dsimp [n]; push_cast; rfl,
      logb_two_pow_nat k, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  let B₀ : ℝ := max 1 (3 * (Real.log (d : ℝ) + (d : ℝ) ^ 2 * Real.log 2 + 4))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hM_sub_ge_k : B₀ * (k : ℝ) ≤ M_sub := calc
    B₀ * (k : ℝ) ≤ (2 : ℝ) ^ (C₀ : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul (by rw [Real.rpow_natCast]; exact hC₀.le) (by nlinarith) (by positivity)
          (by positivity)
    _ = (2 : ℝ) ^ (2 * u + (C₀ : ℝ)) := by
        rw [hk_eq_2u, ← Real.rpow_natCast ((2 : ℝ) ^ u) 2, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add zero_lt_two]; congr 1; ring
    _ ≤ M_sub := hM_sub_eq ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
  have hM_sub_large : Real.log (d : ℝ) + (d : ℝ) ^ 2 * (k : ℝ) * Real.log 2 + 4 ≤ M_sub / 3 := by
    have hB₀ := le_max_right (1 : ℝ) (3 * (Real.log (d : ℝ) + (d : ℝ) ^ 2 * Real.log 2 + 4))
    have h1 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)
    have h2 := (Real.log_pos one_lt_two).le
    calc Real.log (d : ℝ) + (d : ℝ) ^ 2 * (k : ℝ) * Real.log 2 + 4
        ≤ (Real.log (d : ℝ) + (d : ℝ) ^ 2 * Real.log 2 + 4) * (k : ℝ) := by nlinarith
      _ ≤ (B₀ / 3) * (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ M_sub / 3 := by linarith
  have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 20 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at h
    norm_num [Nat.factorial] at h; rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num)
      (by linarith)
  have hn_d2_eq : (d : ℝ) * (n : ℝ) ^ (d ^ 2) =
      Real.exp (Real.log (d : ℝ) + (d : ℝ) ^ 2 * (k : ℝ) * Real.log 2) := by
    have h2k : (n : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
      dsimp only [n]; rw [← Real.log_rpow zero_lt_two (k : ℝ), Real.exp_log (by positivity),
        Real.rpow_natCast]; push_cast; rfl
    rw [Real.exp_add, Real.exp_log (by positivity), h2k, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  exact (by rw [hn_d2_eq, ← Real.exp_add, sub_eq_add_neg] : ((d : ℝ) * (n : ℝ) ^ (d ^ 2)) *
    Real.exp (-(M_sub / 3)) = Real.exp (Real.log (d : ℝ) + (d : ℝ) ^ 2 * (k : ℝ) * Real.log 2 -
    M_sub / 3)).trans_le ((Real.exp_le_exp.mpr (by linarith)).trans hexp4)

private lemma q_mul_card_le_of_rpow {n : ℕ} (hn_pos : 0 < (n : ℝ)) (d : ℕ) {a : ℕ} {c : ℝ}
    {Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hQ : (#Q : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) - (a : ℝ) + c / Real.logb 2 (Real.logb 2 (n : ℝ)))) :
    ((n : ℝ) ^ 3 / (n : ℝ) ^ d) * (#Q : ℝ) ≤
      (n : ℝ) ^ (3 - (a : ℝ) + c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  rw [show (n : ℝ) ^ 3 / (n : ℝ) ^ d = (n : ℝ) ^ ((3 : ℝ) - (d : ℝ)) by
    rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_sub hn_pos]
    norm_num]
  exact (mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq
    (by rw [← Real.rpow_add hn_pos]; congr 1; ring)

private lemma exists_good_subset_of_pow_two {d : ℕ} (hd : 3 ≤ d) :
    ∃ (c_t c_sph c₂ : ℝ) (k₀ : ℕ),
      0 < c_t ∧ 0 < c_sph ∧ 0 < c₂ ∧ 2 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        let n : ℕ := 2 ^ k
        ∃ (t : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))),
          2 ≤ t ∧ (t : ℝ) ≤ (n : ℝ) ^ (c_t / Real.logb 2 (Real.logb 2 (n : ℝ))) ∧
          A ⊆ latticeCube d n ∧ ((n : ℝ) ^ 3 / 2 ≤ (#A : ℝ) ∧ (#A : ℝ) ≤ 2 * (n : ℝ) ^ 3) ∧
          (∀ m ≤ (5 * k) / (2 * d), ∀ idx : Fin d → Fin (2 ^ m),
            (#(subcube d n (2 ^ m) idx ∩ A) : ℝ) ≤
              2 * (n : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ))) ∧
          (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsKSphere d (d - 2) S →
            #(A ∩ latticeCubeSlice d n S) < t) ∧
          (∀ U ∈ genPosSpheres d A, (#U : ℝ) ≤
            2 * (n : ℝ) ^ (1 + c_sph / Real.logb 2 (Real.logb 2 (n : ℝ)))) ∧
          ∀ [DecidablePred (LiesOnHyperplane d)],
            (#((A.powersetCard (d + 2)).filter (LiesOnHyperplane d)) : ℝ) ≤
              c₂ * (n : ℝ) ^ (2 * d + 5) := by
  classical
  obtain ⟨c_sub, hc_sub_pos, h𝒞_sub⟩ := exists_isKSphere_sub_two_cover hd
  obtain ⟨c_sph, hc_sph_pos, h𝒞_sph⟩ := exists_genPos_isSphere_cover (by omega : 2 ≤ d)
  obtain ⟨C_hyp, hC_hyp_pos, hC_hyp⟩ := exists_cohyperplanarSubsets_bound d
  let m_sph := d * (d + 1) + 1
  obtain ⟨C₀, hC₀⟩ := pow_unbounded_of_one_lt
    (max 1 (3 * (Real.log (d : ℝ) + (d : ℝ) ^ 2 * Real.log 2 + 4))) (by norm_num : (1 : ℝ) < 2)
  let U₀ := max 10 (Nat.ceil ((8 / c_sub) * (2 + (C₀ : ℝ))))
  let K_w2 := 20 * Nat.factorial 10 * 3 ^ 10; let K_w3' := 20 * Nat.factorial m_sph * 3 ^ m_sph
  let k₀ := max 4 (max (2 ^ U₀) (max K_w2 K_w3'))
  refine ⟨c_sub + 2, c_sph, 10 * C_hyp, k₀, by positivity, hc_sph_pos, by positivity, by omega,
    fun k hk ↦ ?_⟩
  let n := 2 ^ k; have hn_ge_k : k ≤ n := Nat.lt_two_pow_self.le
  have hk_ge4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hn_ge16 : 16 ≤ n := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk_ge4)
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let q := (n : ℝ) ^ 3 / (n : ℝ) ^ d; have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hn_ge1 hd)
  let U := latticeCube d n; let μ := bernoulliSubsetMeasure U q hq0 hq1
  have hqU : q * (#U : ℝ) = (n : ℝ) ^ 3 := by
    simp only [U, card_latticeCube, Nat.cast_pow, q]; field_simp [hn_pos.ne']
  obtain ⟨𝒞, h𝒞_card, h𝒞_prop, h𝒞_cov⟩ := h𝒞_sub n
  let L := Real.logb 2 (Real.logb 2 (n : ℝ)); let M_sub := (n : ℝ) ^ (c_sub / L)
  obtain ⟨hL_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn3
  have hM_sub_ge1 : 1 ≤ M_sub := Real.one_le_rpow hn_ge1 (by positivity)
  let t := Nat.floor (2 * M_sub) + 1
  have ht3 : 3 ≤ t := Nat.succ_le_succ (Nat.le_floor (by norm_cast; linarith))
  have ht_bound : (t : ℝ) ≤ (n : ℝ) ^ ((c_sub + 2) / L) := by
    have ht_le : (t : ℝ) ≤ 4 * M_sub := by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * M_sub); dsimp only [t]; push_cast; linarith
    have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / L) := by
      simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
        two_rpow_le_rpow_div_logb_logb hn3 (by norm_num : (0 : ℝ) ≤ 2)
    exact ht_le.trans ((mul_le_mul_of_nonneg_right h4_le (by positivity)).trans_eq
      (by dsimp only [M_sub]; rw [← Real.rpow_add hn_pos]; congr 1; ring))
  obtain ⟨𝒞', h𝒞'_card, h𝒞'_prop, h𝒞'_cov⟩ := h𝒞_sph n
  let R_half := (n : ℝ) ^ (1 + c_sph / L)
  have hR_half_ge_n : (n : ℝ) ≤ R_half := (Real.rpow_one (n : ℝ)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_add_of_nonneg_right (by positivity)))
  let m_max := (5 * k) / (2 * d); let ℱ := cohyperplanarSubsets d n (d + 2)
  let E1_lo := {ω : U → Bool | (#(U ∩ sampledFinset U ω) : ℝ) ≤ (1 - 1 / 2 : ℝ) * q * (#U : ℝ)}
  let E1_hi := {ω : U → Bool | (1 + 1 / 2 : ℝ) * q * (#U : ℝ) ≤ (#(U ∩ sampledFinset U ω) : ℝ)}
  let E2_of (p : Σ m : Fin (m_max + 1), Fin d → Fin (2 ^ m.1)) : Set (U → Bool) :=
    {ω | 2 * ((n : ℝ) ^ 3 * ((2 ^ p.1.1 : ℕ) : ℝ) ^ (-(d : ℝ))) ≤
      (#(subcube d n (2 ^ p.1.1) p.2 ∩ sampledFinset U ω) : ℝ)}
  let E2 := ⋃ p ∈ (Finset.univ : Finset _), E2_of p
  let E3 := ⋃ Q ∈ 𝒞, {ω : U → Bool | 2 * M_sub ≤ (#(Q ∩ sampledFinset U ω) : ℝ)}
  let E3' := ⋃ Q ∈ 𝒞', {ω : U → Bool | 2 * R_half ≤ (#(Q ∩ sampledFinset U ω) : ℝ)}
  let E4 := {ω : U → Bool | (10 * C_hyp) * (n : ℝ) ^ (2 * d + 5) ≤
    (#(ℱ.filter fun T ↦ T ⊆ sampledFinset U ω) : ℝ)}
  have hP1 : μ.real E1_lo + μ.real E1_hi ≤ 1 / 20 := by
    have hlo := bernoulliSubsetMeasure_card_inter_le_le (U := U) Finset.Subset.rfl hq0 hq1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hhi := bernoulliSubsetMeasure_card_inter_ge_le (U := U) Finset.Subset.rfl hq0 hq1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 / 2 : ℝ) ^ 2 * q * (#U : ℝ) / 3 = (n : ℝ) ^ 3 / 12 by rw [mul_assoc, hqU]; ring]
      at hlo hhi
    have hn3_480 : (480 : ℝ) ≤ (n : ℝ) ^ 3 := by
      exact_mod_cast (by have := Nat.pow_le_pow_left hn_ge16 3; omega : 480 ≤ n ^ 3)
    have h24 : 2 * ((Nat.factorial 1 : ℝ) / ((n : ℝ) ^ 3 / 12) ^ 1) ≤ 1 / 20 := by
      rw [Nat.factorial_one, Nat.cast_one, pow_one, show 2 * (1 / ((n : ℝ) ^ 3 / 12)) =
        24 / (n : ℝ) ^ 3 by ring, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact (add_le_add hlo hhi).trans ((by ring_nf : Real.exp (-((n : ℝ) ^ 3 / 12)) +
      Real.exp (-((n : ℝ) ^ 3 / 12)) = 2 * Real.exp (-((n : ℝ) ^ 3 / 12))).trans_le
      ((exp_neg_mul_pow_le (A := 2) zero_le_two 1 (by positivity)).trans h24))
  have hP2 : μ.real E2 ≤ 1 / 20 := by
    have hE2_each : ∀ p : Σ m : Fin (m_max + 1), Fin d → Fin (2 ^ m.1),
        μ.real (E2_of p) ≤ Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) / 3)) := by
      rintro ⟨⟨m, hm_lt⟩, idx⟩
      have hm_le : m ≤ m_max := Nat.lt_succ_iff.mp hm_lt
      have hDdvd : 2 ^ m ∣ n :=
        Nat.pow_dvd_pow 2 (hm_le.trans (Nat.div_le_of_le_mul (by nlinarith)))
      have hD_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      have hqS : q * (#(subcube d n (2 ^ m) idx) : ℝ) =
          (n : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ)) := by
        rw [card_subcube, Nat.cast_pow, Nat.cast_div hDdvd hD_pos.ne']; dsimp only [q]
        rw [div_pow, Real.rpow_neg hD_pos.le, Real.rpow_natCast]
        field_simp [hn_pos.ne', hD_pos.ne']
      have hdm : ((d * m : ℕ) : ℝ) ≤ ((5 * k : ℕ) : ℝ) / 2 := by
        have h12 := (Nat.mul_le_mul_left (2 * d) hm_le).trans (Nat.mul_div_le (5 * k) (2 * d))
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast (by rw [mul_right_comm, mul_comm d 2]; exact h12)
      have hDm : ((2 ^ m : ℕ) : ℝ) ^ (d : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
        rw [show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast],
          show (n : ℝ) = (2 : ℝ) ^ (k : ℝ) by
            dsimp only [n]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast],
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast at hdm; linarith)
      have hM_D : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ)) := by
        have hneg := inv_anti₀ (by positivity : 0 < ((2 ^ m : ℕ) : ℝ) ^ (d : ℝ)) hDm
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hD_pos.le] at hneg
        calc (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
          _ ≤ (n : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ)) := by
              rw [← Real.rpow_natCast (n : ℝ) 3]
              exact mul_le_mul_of_nonneg_left hneg (by positivity)
      exact (bernoulliSubsetMeasure_card_inter_ge_two_mul_le
        (subcube_subset_latticeCube d n (2 ^ m) idx) hq0 hq1 (by positivity) hqS.le).trans
        (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hM_D (by norm_num))))
    have hcard_univ :
        (#(Finset.univ : Finset (Σ m : Fin (m_max + 1), Fin d → Fin (2 ^ m.1))) : ℝ) ≤
          (n : ℝ) ^ 4 := by
      have hterm : ∀ m : Fin (m_max + 1), (2 ^ m.1) ^ d ≤ n ^ 3 := fun ⟨m, hm_lt⟩ ↦ by
        have h12 := (Nat.mul_le_mul_left (2 * d) (Nat.lt_succ_iff.mp hm_lt)).trans
          (Nat.mul_div_le (5 * k) (2 * d))
        have hmd3 : m * d ≤ 3 * k := by
          have : 2 * (m * d) ≤ 5 * k := by rw [mul_comm m d, ← mul_assoc]; exact h12
          omega
        rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) hmd3).trans_eq
          (by dsimp [n]; rw [← pow_mul, mul_comm])
      have hm_le : m_max + 1 ≤ n := by
        have := Nat.div_le_of_le_mul (by nlinarith : 5 * k ≤ 2 * d * k)
        have := Nat.lt_two_pow_self (n := k); omega
      exact_mod_cast (by
        rw [Finset.card_univ, Fintype.card_sigma]; simp only [Fintype.card_fun, Fintype.card_fin]
        exact (Finset.sum_le_sum fun m _ ↦ hterm m).trans ((by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact (Nat.mul_le_mul_right _ hm_le).trans_eq (by ring))))
    have hpow10 : (n : ℝ) ^ 4 * ((Nat.factorial 10 : ℝ) / ((n : ℝ) ^ (1 / 2 : ℝ) / 3) ^ 10) ≤
        1 / 20 := by
      have hn_h : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 10 = (n : ℝ) ^ 5 := by
        rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul hn_pos.le,
          show (1 / 2 : ℝ) * (10 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      have hK_le : (4285540224000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast
        ((show 4285540224000 ≤ K_w2 from by decide).trans (((le_max_left _ _).trans
          (le_max_right _ _)).trans (le_max_right _ _) |>.trans hk |>.trans hn_ge_k) :
          4285540224000 ≤ n)
      rw [div_pow, hn_h, show (n : ℝ) ^ 4 * ((Nat.factorial 10 : ℝ) / ((n : ℝ) ^ 5 /
        (3 : ℝ) ^ 10)) = (Nat.factorial 10 * (3 : ℝ) ^ 10) / (n : ℝ) by field_simp [hn_pos.ne'],
        div_le_iff₀ hn_pos]
      norm_num [Nat.factorial]; linarith
    exact (measureReal_biUnion_finset_le μ Finset.univ E2_of fun p _ ↦ hE2_each p).trans
      ((mul_le_mul_of_nonneg_right hcard_univ (Real.exp_pos _).le).trans
        ((exp_neg_mul_pow_le (by positivity) 10 (by positivity)).trans hpow10))
  have hP3 : μ.real E3 ≤ 1 / 20 := by
    refine (measureReal_biUnion_finset_le μ 𝒞 _ fun Q hQ ↦ ?_).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast h𝒞_card) (Real.exp_pos _).le).trans
        (exp_tail_sub_two_cover hd hc_sub_pos (le_max_left 10 _) ((Nat.le_ceil _).trans
          (by exact_mod_cast le_max_right 10 _)) hC₀ ((le_max_left _ _).trans
          ((le_max_right _ _).trans hk))))
    obtain ⟨hQU, hQ_size⟩ := h𝒞_prop Q hQ
    exact bernoulliSubsetMeasure_card_inter_ge_two_mul_le hQU hq0 hq1 (by positivity)
      (by simpa [M_sub, L, q] using q_mul_card_le_of_rpow hn_pos d (a := 3) (hQ_size hn3))
  have hP3' : μ.real E3' ≤ 1 / 20 := by
    have hK_le : (K_w3' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (((le_max_right _ _).trans
      (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans hk |>.trans hn_ge_k) : K_w3' ≤ n)
    have hexp_n := Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right hR_half_ge_n (by norm_num : (0 : ℝ) ≤ 3)))
    have hpow_m : (n : ℝ) ^ (d * (d + 1)) * ((Nat.factorial m_sph : ℝ) / ((n : ℝ) / 3) ^ m_sph) ≤
        1 / 20 := by
      have : (n : ℝ) ^ (d * (d + 1)) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      rw [div_pow, show m_sph = d * (d + 1) + 1 from rfl, pow_succ (n : ℝ) (d * (d + 1)),
        show (n : ℝ) ^ (d * (d + 1)) * ((Nat.factorial m_sph : ℝ) /
          ((n : ℝ) ^ (d * (d + 1)) * (n : ℝ) / (3 : ℝ) ^ m_sph)) =
          (Nat.factorial m_sph * (3 : ℝ) ^ m_sph) / (n : ℝ) by field_simp [hn_pos.ne', this],
        div_le_iff₀ hn_pos]
      have : (K_w3' : ℝ) = 20 * ((Nat.factorial m_sph : ℝ) * (3 : ℝ) ^ m_sph) := by
        dsimp only [K_w3']; push_cast; ring
      linarith
    refine (measureReal_biUnion_finset_le μ 𝒞' _ fun Q hQ ↦ ?_).trans
      ((mul_le_mul (by exact_mod_cast h𝒞'_card) hexp_n (Real.exp_pos _).le (by positivity)).trans
        ((exp_neg_mul_pow_le (by positivity) m_sph (by positivity)).trans hpow_m))
    obtain ⟨hQU, hQ_size⟩ := h𝒞'_prop Q hQ
    have hqm := q_mul_card_le_of_rpow hn_pos d (a := 2) (hQ_size hn3); norm_num at hqm
    exact bernoulliSubsetMeasure_card_inter_ge_two_mul_le hQU hq0 hq1 (by positivity)
      (by simpa [R_half, L, q] using hqm)
  have hP4 : μ.real E4 ≤ 1 / 10 := by
    have hq_exp : q ^ (d + 2) * (n : ℝ) ^ (d ^ 2 + d - 1) = (n : ℝ) ^ (2 * d + 5) := by
      dsimp only [q]; rw [div_pow, ← pow_mul, ← pow_mul, div_mul_eq_mul_div, ← pow_add,
        div_eq_iff (pow_ne_zero _ hn_pos.ne'), ← pow_add]
      congr 1; zify [show 1 ≤ d ^ 2 + d by nlinarith]; ring
    have hE_le : ∫ ω, (#(ℱ.filter fun T ↦ T ⊆ sampledFinset U ω) : ℝ) ∂μ ≤
        C_hyp * (n : ℝ) ^ (2 * d + 5) := by
      rw [integral_card_filter_subset_sampledFinset (fun T hT ↦
        ⟨(mem_cohyperplanarSubsets.mp hT).1, (mem_cohyperplanarSubsets.mp hT).2.1⟩) q hq0 hq1]
      exact (mul_le_mul_of_nonneg_left (hC_hyp n) (by positivity)).trans_eq
        (by rw [mul_left_comm, hq_exp])
    have ha_pos : 0 < (10 * C_hyp) * (n : ℝ) ^ (2 * d + 5) := by positivity
    have hmarkov : μ.real E4 ≤ _ := bernoulliSubsetMeasure_ge_le_div (U := U) hq0 hq1
      (f := fun ω ↦ (#(ℱ.filter fun T ↦ T ⊆ sampledFinset U ω) : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) ha_pos
    refine hmarkov.trans ((div_le_div_of_nonneg_right hE_le ha_pos.le).trans_eq ?_)
    have : (n : ℝ) ^ (2 * d + 5) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    field_simp [hC_hyp_pos.ne', this]
  have hP_all : μ.real (E1_lo ∪ E1_hi ∪ E2 ∪ E3 ∪ E3' ∪ E4) < 1 := by
    linarith [MeasureTheory.measureReal_union_le (μ := μ) (E1_lo ∪ E1_hi ∪ E2 ∪ E3 ∪ E3') E4,
      MeasureTheory.measureReal_union_le (μ := μ) (E1_lo ∪ E1_hi ∪ E2 ∪ E3) E3',
      MeasureTheory.measureReal_union_le (μ := μ) (E1_lo ∪ E1_hi ∪ E2) E3,
      MeasureTheory.measureReal_union_le (μ := μ) (E1_lo ∪ E1_hi) E2,
      MeasureTheory.measureReal_union_le (μ := μ) E1_lo E1_hi]
  obtain ⟨ω, hω⟩ : ∃ ω : U → Bool, ω ∉ E1_lo ∪ E1_hi ∪ E2 ∪ E3 ∪ E3' ∪ E4 := by
    by_contra! hall; rw [Set.eq_univ_iff_forall.mpr hall, MeasureTheory.probReal_univ] at hP_all
    linarith
  let A := sampledFinset U ω; have hA_sub : A ⊆ latticeCube d n := sampledFinset_subset U ω
  have hUA_eq : U ∩ A = A := Finset.inter_eq_right.mpr hA_sub
  refine ⟨t, A, by omega, ht_bound, hA_sub, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hlt : (1 - 1 / 2 : ℝ) * q * (#U : ℝ) < (#A : ℝ) := by
      rw [← hUA_eq]; exact lt_of_not_ge fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    rw [mul_assoc, hqU] at hlt; linarith
  · have hlt : (#A : ℝ) < (1 + 1 / 2 : ℝ) * q * (#U : ℝ) := by
      rw [← hUA_eq]; exact lt_of_not_ge fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    rw [mul_assoc, hqU] at hlt; linarith
  · intro m hm idx; refine (lt_of_not_ge fun h ↦ hω (Or.inl (Or.inl (Or.inl (Or.inr ?_))))).le
    refine Set.mem_biUnion (Finset.mem_univ (⟨⟨m, Nat.lt_succ_of_le hm⟩, idx⟩ :
      Σ m : Fin (m_max + 1), Fin d → Fin (2 ^ m.1))) ?_
    change 2 * ((n : ℝ) ^ 3 * ((2 ^ m : ℕ) : ℝ) ^ (-(d : ℝ))) ≤
      (#(subcube d n (2 ^ m) idx ∩ A) : ℝ); linarith [h]
  · intro S hS; rcases h𝒞_cov S hS with hle2 | ⟨Q, hQ_mem, hSQ⟩
    · exact (Finset.card_le_card Finset.inter_subset_right).trans_lt
        (hle2.trans_lt (by have := ht3; omega))
    · have hlt : (#(Q ∩ A) : ℝ) < 2 * M_sub :=
        lt_of_not_ge fun h ↦ hω (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hQ_mem h))))
      have hQ_lt : #(Q ∩ A) < t := by have := Nat.le_floor hlt.le; omega
      exact (Finset.card_le_card fun p hp ↦ let ⟨hpA, hpS⟩ := Finset.mem_inter.mp hp
        Finset.mem_inter.mpr ⟨hSQ hpS, hpA⟩).trans_lt hQ_lt
  · intro V hV; obtain ⟨hVA, ⟨S, hS, hV_iff⟩, ⟨T, hTV, hTcard, hTaff⟩⟩ := mem_genPosSpheres.mp hV
    have hS_in := h𝒞'_cov S hS T (fun p hp ↦
      mem_latticeCubeSlice.mpr ⟨hA_sub (hVA (hTV hp)), ((hV_iff p).mp (hTV hp)).2⟩) hTcard hTaff
    have hlt : (#(latticeCubeSlice d n S ∩ A) : ℝ) < 2 * R_half :=
      lt_of_not_ge fun h ↦ hω (Or.inl (Or.inr (Set.mem_biUnion hS_in h)))
    exact (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ let ⟨hpA, hpS⟩ := (hV_iff p).mp hp
      Finset.mem_inter.mpr ⟨mem_latticeCubeSlice.mpr ⟨hA_sub hpA, hpS⟩, hpA⟩)).trans_lt hlt |>.le
  · intro _; have hfilt_eq : ((A.powersetCard (d + 2)).filter (LiesOnHyperplane d)) =
        ℱ.filter fun T ↦ T ⊆ A := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      have := subset_and_mem_cohyperplanarSubsets_iff (m := d + 2) hA_sub (T := T); tauto
    rw [hfilt_eq]; exact (lt_of_not_ge fun h ↦ hω (Or.inr h)).le

end StageOneRandomSubset

/-! ### 5. Main Exported Theorems -/

section MainTheorems

private lemma exists_noSphereOrHyperplane_pow_two {d : ℕ} (hd : 3 ≤ d) :
    ∃ (c₁₀ : ℝ) (k₀ : ℕ), 0 < c₁₀ ∧ 2 ≤ k₀ ∧
      ∀ k : ℕ, k₀ ≤ k →
        let n : ℕ := 2 ^ k
        ∃ P ⊆ latticeCube d n,
          (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) -
              c₁₀ / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (#P : ℝ) ∧
            NoSphereOrHyperplane d (d + 2) P := by
  classical
  obtain ⟨c_t, c_sph, c₂, k₀, hc_t, hc_sph, _, hk₀, hstage1⟩ := exists_good_subset_of_pow_two hd
  obtain ⟨c₈', hc₈', hstage2⟩ := card_cospherical_genPos_subsets_le hd hc_t hc_sph
  obtain ⟨c_hyp, _, hc_hyp⟩ := exists_rpow_div_logb_logb_ge_const c₂
  let c₉ : ℝ := max c₈' c_hyp + 1; let c₁₀ : ℝ := c₉ / ((d : ℝ) + 1) + 3
  have hc₉ : 0 < c₉ := lt_of_le_of_lt (le_trans hc₈'.le (le_max_left _ _)) (by linarith)
  refine ⟨c₁₀, k₀, by dsimp [c₁₀]; positivity, hk₀, fun k hk ↦ ?_⟩
  let n : ℕ := 2 ^ k; have hk_ge2 : 2 ≤ k := hk₀.trans hk
  have hn3 : 3 ≤ n := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk_ge2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  obtain ⟨hL_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn3
  obtain ⟨t, A, ht2, ht_bound, hA_sub, ⟨hW1_lo, hW1_hi⟩, hW2, hW3, hW3', hW4⟩ := hstage1 k hk
  have hsph := hstage2 hk_ge2 ht2 ht_bound hA_sub hW1_lo hW1_hi hW2 hW3 hW3'
  have hhyp : (#((A.powersetCard (d + 2)).filter (LiesOnHyperplane d)) : ℝ) ≤
      (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c_hyp / L) := by
    have hle : (n : ℝ) ^ (2 * d + 5) ≤ (n : ℝ) ^ (3 * ((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (n : ℝ) (2 * d + 5)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by exact_mod_cast (by omega : 2 * d + 5 ≤ _))
    exact (hW4.trans (mul_le_mul (hc_hyp hn3) hle (by positivity) (by positivity))).trans_eq
      (by rw [← Real.rpow_add hn_pos]; congr 1; ring)
  let B := (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c₉ / L)
  have hB_total : (#((A.powersetCard (d + 2)).filter
      fun T ↦ LiesOnSphere d T ∧ ¬ LiesOnHyperplane d T) : ℝ) +
      (#((A.powersetCard (d + 2)).filter (LiesOnHyperplane d)) : ℝ) ≤ B := by
    let c_max := max c₈' c_hyp
    have h1 := Real.rpow_le_rpow_of_exponent_le hn_ge1 (add_le_add (le_refl (3 * ((d : ℝ) + 1)))
      (div_le_div_of_nonneg_right (le_max_left c₈' c_hyp) hL_pos.le))
    have h2 := Real.rpow_le_rpow_of_exponent_le hn_ge1 (add_le_add (le_refl (3 * ((d : ℝ) + 1)))
      (div_le_div_of_nonneg_right (le_max_right c₈' c_hyp) hL_pos.le))
    calc _ ≤ 2 * (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c_max / L) := by linarith [hsph, hhyp, h1, h2]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / L) * (n : ℝ) ^ (3 * ((d : ℝ) + 1) + c_max / L) :=
          mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_one] using
            two_rpow_le_rpow_div_logb_logb hn3 zero_le_one) (by positivity)
      _ = B := by dsimp only [B, c₉, c_max]; rw [← Real.rpow_add hn_pos]; congr 1; ring
  let p := (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 * (d : ℝ) / ((d : ℝ) + 1)) - c₉ / (((d : ℝ) + 1) * L))
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    have : -(3 * (d : ℝ) / ((d : ℝ) + 1)) - c₉ / (((d : ℝ) + 1) * L) ≤ 0 := sub_nonpos.mpr
      (le_trans (neg_nonpos.mpr (by positivity)) (by positivity : 0 ≤ c₉ / (((d : ℝ) + 1) * L)))
    have := (Real.rpow_le_rpow_of_exponent_le hn_ge1 this).trans_eq (Real.rpow_zero _)
    dsimp only [p]; linarith
  obtain ⟨P, hPA, hPno, hPcard⟩ := exists_noSphereOrHyperplane_of_deletion A hp0 hp1 hB_total
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hp_d1_B : p ^ (d + 1) * B ≤ (1 / 2 : ℝ) * (#A : ℝ) := by
    have hpow_p : p ^ (d + 1) = (1 / 2 : ℝ) ^ (d + 1) * (n : ℝ) ^ (-(3 * (d : ℝ)) - c₉ / L) := by
      dsimp only [p]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (d + 1),
        ← Real.rpow_mul hn_pos.le]; congr 2; push_cast; field_simp [hd1_ne]
    have hprod : p ^ (d + 1) * B = (1 / 2 : ℝ) ^ (d + 1) * (n : ℝ) ^ 3 := by
      rw [hpow_p]; dsimp only [B]; rw [mul_assoc, ← Real.rpow_add hn_pos, show -(3 * (d : ℝ)) -
        c₉ / L + (3 * ((d : ℝ) + 1) + c₉ / L) = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
    rw [hprod]; exact (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega : 2 ≤ d + 1)).trans_eq (by norm_num : (1 / 2 : ℝ) ^ 2 = 1 / 4))
      (by positivity)).trans (by linarith)
  have hP_lb : (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - c₁₀ / L) ≤ (#P : ℝ) := by
    have hhalf : (1 / 2 : ℝ) * p * (#A : ℝ) ≤ (#P : ℝ) := by
      have : p ^ (d + 2) * B ≤ (1 / 2 : ℝ) * p * (#A : ℝ) := by
        rw [pow_succ', mul_assoc]; exact (mul_le_mul_of_nonneg_left hp_d1_B hp0).trans_eq (by ring)
      linarith
    have h18_le : (n : ℝ) ^ (-(3 : ℝ) / L) ≤ (1 / 8 : ℝ) := by
      have h2m3 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by rw [Real.rpow_neg zero_le_two]; norm_num
      simpa only [h2m3, neg_div] using rpow_neg_div_logb_logb_le_two_rpow_neg hn3
        (by norm_num : (0 : ℝ) ≤ 3)
    have hmain : (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(3 * (d : ℝ) / ((d : ℝ) + 1)) - c₉ / (((d : ℝ) +
        1) * L)) = (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - (c₉ / ((d : ℝ) + 1)) / L) := by
      rw [← Real.rpow_add hn_pos]; congr 1; field_simp [hd1_ne]; ring
    calc (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - c₁₀ / L) = (n : ℝ) ^ (-(3 : ℝ) / L) * (n : ℝ) ^
          ((3 : ℝ) / ((d : ℝ) + 1) - (c₉ / ((d : ℝ) + 1)) / L) := by
          rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [c₁₀]; ring
      _ ≤ (1 / 8 : ℝ) * ((n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(3 * (d : ℝ) / ((d : ℝ) + 1)) -
            c₉ / (((d : ℝ) + 1) * L))) := by
          rw [hmain]; exact mul_le_mul_of_nonneg_right h18_le (by positivity)
      _ = (1 / 4 : ℝ) * p * (n : ℝ) ^ 3 := by
          dsimp only [p]; rw [← Real.rpow_natCast (n : ℝ) 3]; push_cast; ring
      _ ≤ (1 / 2 : ℝ) * p * (#A : ℝ) := by have : (n : ℝ) ^ 3 / 2 ≤ (#A : ℝ) := hW1_lo; nlinarith
      _ ≤ (#P : ℝ) := hhalf
  exact ⟨P, hPA.trans hA_sub, hP_lb, hPno⟩

/-- **Quantitative iterated-logarithm bound**: for every dimension $d \ge 3$, there exists a
constant $c > 0$ such that for all integers $n \ge 3$, the lattice cube $[n]^d$ contains a subset
$P$ with $\#P \ge n^{3 / (d + 1) - c / \log_2 \log_2 n}$ and no $d + 2$ points on a sphere or a
hyperplane. -/
theorem exists_noSphereOrHyperplane_rpow_logb_bound {d : ℕ} (hd : 3 ≤ d) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 3 ≤ n →
      ∃ P ⊆ latticeCube d n,
        (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - c / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
          (#P : ℝ) ∧ NoSphereOrHyperplane d (d + 2) P := by
  obtain ⟨c₁₀, k₀, hc₁₀_pos, hk₀, hpow2⟩ := exists_noSphereOrHyperplane_pow_two hd
  let m₀ := Nat.ceil (c₁₀ * ((d : ℝ) + 1) / 3)
  let N₀ := max (2 ^ (k₀ + 1)) (2 ^ (2 ^ (m₀ + 1)))
  let c := max (2 * c₁₀ + 1) ((3 / ((d : ℝ) + 1)) * Real.logb 2 (Real.logb 2 (N₀ : ℝ)))
  refine ⟨c, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n hn ↦ ?_⟩
  let Ln := Real.logb 2 (Real.logb 2 (n : ℝ))
  obtain ⟨hLn_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn
  by_cases hn_small : n < N₀
  · have hlogb_le : Ln ≤ Real.logb 2 (Real.logb 2 (N₀ : ℝ)) :=
      Real.logb_le_logb_of_le one_lt_two (Real.logb_pos one_lt_two
        (by exact_mod_cast (by omega : 1 < n)))
        (Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hn_small.le))
    have hexp_np : (3 : ℝ) / ((d : ℝ) + 1) - c / Ln ≤ 0 := by
      have : (3 / ((d : ℝ) + 1)) * Ln ≤ c :=
        (mul_le_mul_of_nonneg_left hlogb_le (by positivity)).trans (le_max_right _ _)
      have := (le_div_iff₀ hLn_pos).mpr this; linarith
    refine ⟨{intToEuclidean d (fun _ ↦ 1)}, Finset.singleton_subset_iff.mpr
      (intToEuclidean_ones_mem (by omega)), ?_, noSphereOrHyperplane_of_card_lt (by simp)⟩
    rw [Finset.card_singleton, Nat.cast_one]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      hexp_np).trans_eq (Real.rpow_zero _)
  · push Not at hn_small
    let k := Nat.log 2 n; let N := 2 ^ k
    have hk_ge_k₀ : k₀ ≤ k := by
      have : k₀ + 1 ≤ k := (Nat.log_pow (by decide : 1 < 2) (k₀ + 1)) ▸
        Nat.log_mono_right ((le_max_left _ _).trans hn_small)
      omega
    have hN_le_n : N ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt_2N : n < 2 * N := by
      simpa only [N, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hN_ge_2m₀ : 2 ^ (2 ^ m₀) ≤ N := by
      have h1 : 2 ^ (2 ^ (m₀ + 1)) ≤ n := (le_max_right _ _).trans hn_small
      have h2 : 2 ^ (2 ^ (m₀ + 1)) = 2 * 2 ^ (2 ^ (m₀ + 1) - 1) := by
        rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := m₀ + 1); omega
      have h3 : 2 ^ m₀ ≤ 2 ^ (m₀ + 1) - 1 := by
        rw [pow_succ']; have := Nat.one_le_two_pow (n := m₀); omega
      have := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) h3)).trans (h2 ▸ h1)
      omega
    have hN_ge4 : 4 ≤ N :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (hk₀.trans hk_ge_k₀))
    obtain ⟨P, hPN, hP_lb, hP_no⟩ := hpow2 k hk_ge_k₀
    let LN := Real.logb 2 (Real.logb 2 (N : ℝ)); let E_N := (3 : ℝ) / ((d : ℝ) + 1) - c₁₀ / LN
    obtain ⟨hLN_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one (by omega : 3 ≤ N)
    have hEN_nn : 0 ≤ E_N := by
      have h1 : ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) := logb_two_pow_nat (2 ^ m₀) ▸
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by simpa [Real.rpow_natCast] using
          (by exact_mod_cast hN_ge_2m₀ : ((2 ^ (2 ^ m₀) : ℕ) : ℝ) ≤ (N : ℝ)))
      have h2 : (m₀ : ℝ) ≤ LN := logb_two_pow_nat m₀ ▸ Real.logb_le_logb_of_le one_lt_two
        (by positivity) (by simpa [Real.rpow_natCast] using h1)
      have hceil := (Nat.le_ceil _).trans h2
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)] at hceil
      dsimp only [E_N]; rw [sub_nonneg, div_le_div_iff₀ hLN_pos (by positivity)]; linarith
    have hEN_le1 : E_N ≤ 1 := by
      have : (3 : ℝ) / ((d : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 3 ≤ d + 1))
      dsimp only [E_N]; linarith [show 0 ≤ c₁₀ / LN by positivity]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogb_double : Ln ≤ 2 * LN := by
      have hlogn_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) :=
        (Real.logb_le_logb_of_le one_lt_two hn_pos (by exact_mod_cast (hn_lt_2N.le.trans
          (by nlinarith : 2 * N ≤ N ^ 2) : n ≤ N ^ 2) : (n : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ))).trans_eq
          (by rw [Nat.cast_pow, Real.logb, Real.log_pow, Nat.cast_ofNat, mul_div_assoc, Real.logb])
      have hlogN_ge2 : (2 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
        le_trans (by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, logb_two_pow_nat 2]
                     norm_num)
          (Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hN_ge4 :
            (4 : ℝ) ≤ (N : ℝ)))
      have hLN_ge1 : 1 ≤ LN := le_trans (by rw [Real.logb, div_self (Real.log_pos one_lt_two).ne'])
        (Real.logb_le_logb_of_le one_lt_two (by norm_num) hlogN_ge2)
      have h1 := Real.logb_le_logb_of_le one_lt_two
        (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))) hlogn_le
      have h2 : Real.logb 2 (2 * Real.logb 2 (N : ℝ)) = 1 + LN := by
        conv_lhs => rw [Real.logb, Real.log_mul (by norm_num) (by linarith), add_div,
          div_self (Real.log_pos one_lt_two).ne']
        rfl
      linarith
    have hE_comp : (3 : ℝ) / ((d : ℝ) + 1) - (2 * c₁₀) / Ln ≤ E_N := by
      have : c₁₀ / LN ≤ (2 * c₁₀) / Ln := by rw [div_le_div_iff₀ hLN_pos hLn_pos]; nlinarith
      dsimp only [E_N]; linarith
    have hhalf_le : (n : ℝ) ^ (-1 / Ln) ≤ (2 : ℝ) ^ (-E_N) := by
      rw [neg_div]; exact (rpow_neg_div_logb_logb_le_two_rpow_neg hn zero_le_one).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hEN_le1))
    have hc_mono := Real.rpow_le_rpow_of_exponent_le hn_ge1 (sub_le_sub_left
      (div_le_div_of_nonneg_right (le_max_left (2 * c₁₀ + 1)
        ((3 / ((d : ℝ) + 1)) * Real.logb 2 (Real.logb 2 (N₀ : ℝ)))) hLn_pos.le)
      ((3 : ℝ) / ((d : ℝ) + 1)))
    have hstep : (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - (2 * c₁₀ + 1) / Ln) ≤ (N : ℝ) ^ E_N := calc
      _ = (n : ℝ) ^ (-1 / Ln) * (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - (2 * c₁₀) / Ln) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-E_N) * (n : ℝ) ^ E_N := mul_le_mul hhalf_le
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 hE_comp) (by positivity) (by positivity)
      _ = ((n : ℝ) / 2) ^ E_N := by rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
      _ ≤ (N : ℝ) ^ E_N := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by norm_num :
          (0 : ℝ) < 2)).mpr (by exact_mod_cast (hn_lt_2N.le.trans_eq (mul_comm 2 N)))) hEN_nn
    exact ⟨P, hPN.trans (latticeCube_mono hN_le_n), hc_mono.trans (hstep.trans hP_lb), hP_no⟩

/-- **No-$(d + 2)$-on-a-sphere-or-hyperplane existence**: for every fixed integer $d \ge 3$, there
exists $f : \mathbb{N} \to \mathbb{R}$ with $f(n) \to 0$ as $n \to \infty$ such that for every
$n \in \mathbb{N}$, $[n]^d$ contains a subset $P$ of size at least $n^{3 / (d + 1) - f(n)}$ with no
$d + 2$ points on a sphere or a hyperplane. -/
theorem exists_subset_latticeCube_noSphereOrHyperplane {d : ℕ} (hd : 3 ≤ d) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, ∃ P ⊆ latticeCube d n,
        (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - f n) ≤ (#P : ℝ) ∧
          NoSphereOrHyperplane d (d + 2) P := by
  obtain ⟨c, _, hc⟩ := exists_noSphereOrHyperplane_rpow_logb_bound hd
  let f : ℕ → ℝ := fun n ↦ if n ≤ 1 then 0 else if n = 2 then (3 : ℝ) / ((d : ℝ) + 1)
    else c / Real.logb 2 (Real.logb 2 (n : ℝ))
  refine ⟨f, ((tendsto_const_nhds (x := c)).div_atTop ((Real.tendsto_logb_atTop one_lt_two).comp
    ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop))).congr' ?_, fun n ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    simp [f, show ¬ n ≤ 1 by omega, show n ≠ 2 by omega]
  · match n with
    | 0 => refine ⟨∅, Finset.empty_subset _, ?_, noSphereOrHyperplane_of_card_lt (by simp)⟩
           simp [f, Real.zero_rpow (by positivity : (3 : ℝ) / ((d : ℝ) + 1) ≠ 0)]
    | 1 => exact ⟨{intToEuclidean d (fun _ ↦ 1)}, Finset.singleton_subset_iff.mpr
        (intToEuclidean_ones_mem le_rfl), by simp, noSphereOrHyperplane_of_card_lt (by simp)⟩
    | 2 => refine ⟨{intToEuclidean d (fun _ ↦ 1)}, Finset.singleton_subset_iff.mpr
        (intToEuclidean_ones_mem (by decide)), ?_, noSphereOrHyperplane_of_card_lt (by simp)⟩
           simp [f]
    | n + 3 => simp only [f, show ¬ n + 3 ≤ 1 by omega, ↓reduceIte, show n + 3 ≠ 2 by omega]
               exact hc (n + 3) (by omega)

/-- **Asymptotic $\varepsilon$-lower bound**: for every $d \ge 3$ and $\varepsilon > 0$, for all
sufficiently large $n \in \mathbb{N}$ the lattice cube $[n]^d$ contains $P$ of size at least
$n^{3 / (d + 1) - \varepsilon}$ with no $d + 2$ points on a sphere or a hyperplane. -/
theorem eventually_exists_noSphereOrHyperplane_rpow {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ P ⊆ latticeCube d n,
      (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1) - ε) ≤ (#P : ℝ) ∧ NoSphereOrHyperplane d (d + 2) P := by
  obtain ⟨f, hf_tend, hf_bound⟩ := exists_subset_latticeCube_noSphereOrHyperplane hd
  filter_upwards [hf_tend.eventually (eventually_le_nhds hε), Filter.eventually_ge_atTop 1] with
    n hnε hn1
  obtain ⟨P, hP_sub, hP_card, hP_no⟩ := hf_bound n
  exact ⟨P, hP_sub, (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
    (by linarith)).trans hP_card, hP_no⟩

/-- **Conditional $\Omega(n^{3 / (d + 1)})$ implication**: for every $d \ge 3$,
`SukWhiteSphereConjectureAt d` implies the weaker $\Omega(n^{3 / (d + 1)})$ lower bound for
subsets of $[n]^d$ with no $d + 2$ points on a sphere or a hyperplane. -/
theorem SukWhiteSphereConjectureAt.exists_subset_noSphereOrHyperplane {d : ℕ} (hd : 3 ≤ d)
    (hconj : SukWhiteSphereConjectureAt d) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∃ P ⊆ latticeCube d n,
      c * (n : ℝ) ^ ((3 : ℝ) / ((d : ℝ) + 1)) ≤ (#P : ℝ) ∧
        NoSphereOrHyperplane d (d + 2) P := by
  obtain ⟨c, hc_pos, hbound⟩ := sukWhiteSphereConjectureAt_iff.mp hconj
  exact ⟨c, hc_pos, fun n hn ↦ let ⟨P, hP_sub, hP_card, hP_no⟩ := hbound n hn
    ⟨P, hP_sub, (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity))) hc_pos.le).trans
      hP_card, hP_no⟩⟩
end MainTheorems
end Papers.arxiv_2412_02866
