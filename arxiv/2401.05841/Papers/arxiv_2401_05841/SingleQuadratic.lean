module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2401_05841.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.Connected
import Papers.arxiv_2401_05841.WeakBezout
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.ConnectedComponents

/-!
# Connected Component Bound for a Single Quadratic Polynomial (`arXiv:2401.05841`)

This module proves directly via orthogonal diagonalization (`Matrix.IsHermitian.eigenvectorBasis`)
that any single real quadratic polynomial `Q : MvPolynomial (Fin s) ℝ` has at most `6`
semi-algebraically connected sign-condition components on `ℝ^s`.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators ContDiff Topology
open Set Filter MeasureTheory

/-! ### Part 4: Direct `≤ 6` Component Bound for a Single Quadratic (`N = 1`) -/

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- A set `S` covered by two preconnected subsets has at most `2` connected components. -/
private theorem ncard_components_le_two_of_union {α : Type*} [TopologicalSpace α] {S A B : Set α}
    (hS : S ⊆ A ∪ B) (hAS : A ⊆ S) (hBS : B ⊆ S) (hA : IsPreconnected A) (hB : IsPreconnected B) :
    (connectedComponentIn S '' S).ncard ≤ 2 := by
  by_cases hAne : A.Nonempty
  · obtain ⟨a, ha⟩ := hAne
    by_cases hBne : B.Nonempty
    · obtain ⟨b, hb⟩ := hBne
      have hsub : connectedComponentIn S '' S ⊆
          {connectedComponentIn S a, connectedComponentIn S b} := by
        rintro C ⟨x, hx, rfl⟩
        rcases hS hx with hxA | hxB
        · left
          exact (connectedComponentIn_eq
            (hA.subset_connectedComponentIn ha hAS hxA)).symm
        · right
          exact (connectedComponentIn_eq
            (hB.subset_connectedComponentIn hb hBS hxB)).symm
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      have hsub : connectedComponentIn S '' S ⊆ {connectedComponentIn S a} := by
        rintro C ⟨x, hx, rfl⟩
        rcases hS hx with hxA | hxB
        · exact (connectedComponentIn_eq (hA.subset_connectedComponentIn ha hAS hxA)).symm
        · exact absurd hxB (hBne ▸ Set.notMem_empty x)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    by_cases hBne : B.Nonempty
    · obtain ⟨b, hb⟩ := hBne
      have hsub : connectedComponentIn S '' S ⊆ {connectedComponentIn S b} := by
        rintro C ⟨x, hx, rfl⟩
        rcases hS hx with hxA | hxB
        · exact absurd hxA (hAne ▸ Set.notMem_empty x)
        · exact (connectedComponentIn_eq (hB.subset_connectedComponentIn hb hBS hxB)).symm
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      have hSe : S = ∅ := Set.subset_empty_iff.mp (hS.trans (by simp [hAne, hBne]))
      simp [hSe]

/-- Connected-component count is preserved by precomposition with a homeomorphism. -/
private theorem ncard_components_homeomorph_eq {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) {f : β → ℝ} {g : α → ℝ} (hfg : ∀ x, f (e x) = g x)
    (P : ℝ → Prop) :
    (connectedComponentIn {y | P (f y)} '' {y | P (f y)}).ncard =
      (connectedComponentIn {x | P (g x)} '' {x | P (g x)}).ncard := by
  have heq : {y | P (f y)} = e '' {x | P (g x)} := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change P (g (e.symm y))
      rw [← hfg, e.apply_symm_apply]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      change P (f (e x))
      rwa [hfg]
  rw [heq]
  have hcc : ∀ x ∈ {x | P (g x)},
      e '' connectedComponentIn {x | P (g x)} x =
        connectedComponentIn (e '' {x | P (g x)}) (e x) := by
    intro x hx
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (isPreconnected_connectedComponentIn.image e
        e.continuous.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩
        (Set.image_mono (connectedComponentIn_subset _ _)) ⟨u, hu, rfl⟩
    · intro hy
      have hsub : e.symm '' connectedComponentIn (e '' {x | P (g x)}) (e x) ⊆
          connectedComponentIn {x | P (g x)} x := by
        refine (isPreconnected_connectedComponentIn.image e.symm
          e.symm.continuous.continuousOn).subset_connectedComponentIn
          ⟨e x, mem_connectedComponentIn ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩ ?_
        rintro u ⟨y', hy', rfl⟩
        obtain ⟨x', hx', hxy⟩ := connectedComponentIn_subset _ _ hy'
        rwa [← hxy, e.symm_apply_apply]
      exact ⟨e.symm y, hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  have hcomp_img : connectedComponentIn (e '' {x | P (g x)}) '' (e '' {x | P (g x)}) =
      (fun C ↦ e '' C) '' (connectedComponentIn {x | P (g x)} '' {x | P (g x)}) := by
    ext D
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨connectedComponentIn {x | P (g x)} x, ⟨x, hx, rfl⟩, hcc x hx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, (hcc x hx).symm⟩
  rw [hcomp_img, Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]

/-- Diagonalized quadratic `f(z) = ∑ i, λ i * (z i)^2 + ∑ i, β i * z i + γ` has at most `2`
connected components in each of `{f > 0}`, `{f < 0}`, and `{f = 0}`. -/
private theorem diagonal_quadratic_components_le_two {s : ℕ}
    (lam beta : Fin s → ℝ) (gamma : ℝ) :
    let f : (Fin s → ℝ) → ℝ := fun z ↦
      (∑ i : Fin s, lam i * (z i) ^ 2) + (∑ i : Fin s, beta i * z i) + gamma
    (connectedComponentIn {z | 0 < f z} '' {z | 0 < f z}).ncard ≤ 2 ∧
    (connectedComponentIn {z | f z = 0} '' {z | f z = 0}).ncard ≤ 2 := by
  intro f
  -- First complete the square on every coordinate with `lam i ≠ 0` via translation homeomorphism!
  let shift : Fin s → ℝ := fun i ↦ if lam i = 0 then 0 else -beta i / (2 * lam i)
  let eShift : (Fin s → ℝ) ≃ₜ (Fin s → ℝ) := Homeomorph.addRight shift
  let beta' : Fin s → ℝ := fun i ↦ if lam i = 0 then beta i else 0
  let gamma' : ℝ := gamma + ∑ i : Fin s,
    if lam i = 0 then 0 else -beta i ^ 2 / (4 * lam i)
  let g : (Fin s → ℝ) → ℝ := fun w ↦
    (∑ i : Fin s, lam i * (w i) ^ 2) + (∑ i : Fin s, beta' i * w i) + gamma'
  have hfg : ∀ w : Fin s → ℝ, f (eShift w) = g w := by
    intro w
    have hew : ∀ i, eShift w i = w i + shift i := fun _ ↦ rfl
    simp only [f, g, hew, shift, beta', gamma']
    have hterm : ∀ i : Fin s,
        lam i * (w i + if lam i = 0 then 0 else -beta i / (2 * lam i)) ^ 2 +
          beta i * (w i + if lam i = 0 then 0 else -beta i / (2 * lam i)) =
        lam i * (w i) ^ 2 + (if lam i = 0 then beta i else 0) * w i +
          (if lam i = 0 then 0 else -beta i ^ 2 / (4 * lam i)) := by
      intro i
      by_cases h : lam i = 0
      · simp [h]
      · simp only [h, ↓reduceIte]; field_simp [h]; ring
    calc (∑ i, lam i * (w i + if lam i = 0 then 0 else -beta i / (2 * lam i)) ^ 2) +
          (∑ i, beta i * (w i + if lam i = 0 then 0 else -beta i / (2 * lam i))) + gamma
        = (∑ i, (lam i * (w i + if lam i = 0 then 0 else -beta i / (2 * lam i)) ^ 2 +
            beta i * (w i + if lam i = 0 then 0 else -beta i / (2 * lam i)))) + gamma := by
          rw [Finset.sum_add_distrib]
      _ = (∑ i, (lam i * (w i) ^ 2 + (if lam i = 0 then beta i else 0) * w i +
            (if lam i = 0 then 0 else -beta i ^ 2 / (4 * lam i)))) + gamma := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = _ := by simp only [Finset.sum_add_distrib]; ring
  have hhomeo_ncard : ∀ (P : ℝ → Prop),
      (connectedComponentIn {z | P (f z)} '' {z | P (f z)}).ncard =
      (connectedComponentIn {w | P (g w)} '' {w | P (g w)}).ncard :=
    ncard_components_homeomorph_eq eShift hfg
  rw [hhomeo_ncard (fun t ↦ 0 < t), hhomeo_ncard (fun t ↦ t = 0)]
  -- Case 1: some linear term `beta' k₀ ≠ 0` (then `lam k₀ = 0`, so `g` is linear in `w k₀`!).
  by_cases hlin : ∃ k₀ : Fin s, beta' k₀ ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hlin
    have hlam0 : lam k₀ = 0 := by
      by_contra hne; simp [beta', hne] at hk₀
    let rest (w : Fin s → ℝ) : ℝ :=
      (∑ i ∈ Finset.univ.erase k₀, lam i * (w i) ^ 2) +
      (∑ i ∈ Finset.univ.erase k₀, beta' i * w i) + gamma'
    have hg_eq : ∀ w : Fin s → ℝ, g w = beta' k₀ * w k₀ + rest w := by
      intro w
      dsimp only [g, rest]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hlam0, zero_mul, zero_add]
      ring
    have hrest_indep : ∀ (w : Fin s → ℝ) (t : ℝ), rest (Function.update w k₀ t) = rest w := by
      intro w t
      dsimp only [rest]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hrest_cont : Continuous rest :=
      ((continuous_finset_sum' _ fun i _ ↦ continuous_const.mul ((continuous_apply i).pow 2)).add
        (continuous_finset_sum' _ fun i _ ↦ continuous_const.mul (continuous_apply i))).add
        continuous_const
    constructor
    · -- `{g > 0}` is a continuous image of `(Fin s → ℝ) × Ioi (0 : ℝ)` ⇒ connected (`≤ 1 ≤ 2`)!
      let φ : (Fin s → ℝ) × ℝ → Fin s → ℝ := fun p ↦
        Function.update p.1 k₀ ((p.2 - rest p.1) / beta' k₀)
      have hφ_cont : Continuous φ :=
        continuous_pi fun i ↦ by
          by_cases h : i = k₀
          · subst i; simp only [φ, Function.update_self]
            exact (continuous_snd.sub (hrest_cont.comp continuous_fst)).div_const _
          · simp only [φ, Function.update_of_ne h]
            exact (continuous_apply i).comp continuous_fst
      have heq_pos : {w | 0 < g w} = φ '' (Set.univ ×ˢ Ioi (0 : ℝ)) := by
        ext w
        constructor
        · intro hw
          refine ⟨(w, g w), ⟨mem_univ w, hw⟩, ?_⟩
          funext i; by_cases h : i = k₀
          · subst i; simp only [φ, Function.update_self, hg_eq w]; field_simp [hk₀]; ring
          · simp [φ, Function.update_of_ne h]
        · rintro ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩
          have ht' : 0 < t := ht
          change 0 < g (φ (w, t))
          dsimp only [φ]
          rw [hg_eq, Function.update_self, hrest_indep, mul_div_cancel₀ _ hk₀]
          linarith
      have hconn : IsPreconnected {w | 0 < g w} := by
        rw [heq_pos]
        exact (isPreconnected_univ.prod (convex_Ioi (0 : ℝ)).isPreconnected).image φ
          hφ_cont.continuousOn
      exact ncard_components_le_two_of_union (fun _ h ↦ Or.inl h) le_rfl (Set.empty_subset _)
        hconn isPreconnected_empty
    · -- `{g = 0}` is a continuous image of `Fin s → ℝ` ⇒ connected (`≤ 1 ≤ 2`)!
      let φ : (Fin s → ℝ) → Fin s → ℝ := fun w ↦
        Function.update w k₀ (-rest w / beta' k₀)
      have hφ_cont : Continuous φ :=
        continuous_pi fun i ↦ by
          by_cases h : i = k₀
          · subst i; simp only [φ, Function.update_self]; exact hrest_cont.neg.div_const _
          · simp only [φ, Function.update_of_ne h]; exact continuous_apply i
      have heq_zero : {w | g w = 0} = φ '' Set.univ := by
        ext w
        constructor
        · intro hw
          refine ⟨w, mem_univ w, ?_⟩
          funext i; by_cases h : i = k₀
          · subst i
            have h0 : beta' k₀ * w k₀ + rest w = 0 := by rw [← hg_eq w]; exact hw
            simp only [φ, Function.update_self]
            have : beta' k₀ * w k₀ = -rest w := by linarith
            rw [← this, mul_div_cancel_left₀ _ hk₀]
          · simp [φ, Function.update_of_ne h]
        · rintro ⟨w, -, rfl⟩
          change g (φ w) = 0
          dsimp only [φ]
          rw [hg_eq, Function.update_self, hrest_indep, mul_div_cancel₀ _ hk₀]; ring
      have hconn : IsPreconnected {w | g w = 0} := by
        rw [heq_zero]; exact isPreconnected_univ.image φ hφ_cont.continuousOn
      exact ncard_components_le_two_of_union (fun _ h ↦ Or.inl h) le_rfl (Set.empty_subset _)
        hconn isPreconnected_empty
  -- Case 2: `beta' = 0`, so `g w = ∑ i, lam i * (w i)^2 + gamma'`!
  push Not at hlin
  have hg_pure : ∀ w : Fin s → ℝ, g w = (∑ i : Fin s, lam i * (w i) ^ 2) + gamma' := by
    intro w; simp [g, hlin]
  -- Rescale nonzero `lam i` to `± 1` via diagonal scaling homeomorphism!
  let posIdx : Finset (Fin s) := Finset.univ.filter fun i ↦ 0 < lam i
  let negIdx : Finset (Fin s) := Finset.univ.filter fun i ↦ lam i < 0
  have hsum_split : ∀ w : Fin s → ℝ,
      (∑ i : Fin s, lam i * (w i) ^ 2) =
        (∑ i ∈ posIdx, lam i * (w i) ^ 2) - (∑ i ∈ negIdx, (-lam i) * (w i) ^ 2) := by
    intro w
    have hdisj : Disjoint posIdx negIdx := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    have hzero : ∀ i ∈ Finset.univ \ (posIdx ∪ negIdx), lam i * (w i) ^ 2 = 0 := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, posIdx, negIdx, not_or, not_lt] at hi
      have h0 : lam i = 0 := le_antisymm hi.1 hi.2
      simp [h0]
    rw [← Finset.sum_subset (Finset.subset_univ (posIdx ∪ negIdx))
      (fun i _ hni ↦ hzero i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)),
      Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  let posNormSq (w : Fin s → ℝ) : ℝ := ∑ i ∈ posIdx, lam i * (w i) ^ 2
  let negNormSq (w : Fin s → ℝ) : ℝ := ∑ i ∈ negIdx, (-lam i) * (w i) ^ 2
  have hpos_nn : ∀ w, 0 ≤ posNormSq w := fun w ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (Finset.mem_filter.mp hi).2.le (sq_nonneg _)
  have hneg_nn : ∀ w, 0 ≤ negNormSq w := fun w ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (by linarith [(Finset.mem_filter.mp hi).2])
      (sq_nonneg _)
  have hg_pn : ∀ w, g w = posNormSq w - negNormSq w + gamma' := fun w ↦ by
    rw [hg_pure, hsum_split]
  -- Helper: EuclideanSpace norm-squared sphere on `posIdx` (`card ≥ 2`) is path-connected!
  have hpos_sphere_conn : ∀ (R : ℝ), 0 < R → 2 ≤ posIdx.card →
      IsPreconnected {w : Fin s → ℝ | posNormSq w = R ∧ ∀ i ∉ posIdx, w i = 0} := by
    intro R hR hcard2
    let E := EuclideanSpace ℝ posIdx
    have hrank : 1 < Module.rank ℝ E := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_coe]
      exact_mod_cast (show 1 < posIdx.card by omega)
    have hsph :=
      (isPathConnected_sphere hrank (0 : E) (Real.sqrt_nonneg R)).isConnected.isPreconnected
    let φ : E → Fin s → ℝ := fun u i ↦
      if hi : i ∈ posIdx then u ⟨i, hi⟩ / √(lam i) else 0
    have hφ_cont : Continuous φ :=
      continuous_pi fun i ↦ by
        by_cases hi : i ∈ posIdx
        · simp only [φ, hi, ↓reduceDIte]
          exact ((EuclideanSpace.proj (⟨i, hi⟩ : posIdx)).continuous).div_const _
        · simp only [φ, hi, ↓reduceDIte]; exact continuous_const
    have himg : {w : Fin s → ℝ | posNormSq w = R ∧ ∀ i ∉ posIdx, w i = 0} =
        φ '' Metric.sphere (0 : E) (√R) := by
      ext w
      constructor
      · rintro ⟨hwR, hw0⟩
        let u : E := (EuclideanSpace.equiv posIdx ℝ).symm fun i ↦ √(lam i.1) * w i.1
        refine ⟨u, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
          congr 1
          calc ∑ i : posIdx, ‖u i‖ ^ 2
              = ∑ i : posIdx, lam i.1 * (w i.1) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hlpos : 0 < lam i.1 := (Finset.mem_filter.mp i.2).2
                have hui : u i = √(lam i.1) * w i.1 := rfl
                rw [hui, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlpos.le]
            _ = posNormSq w := by
                dsimp only [posNormSq]; exact Finset.sum_coe_sort posIdx (fun i ↦ lam i * w i ^ 2)
            _ = R := hwR
        · funext i
          by_cases hi : i ∈ posIdx
          · have hlpos : 0 < lam i := (Finset.mem_filter.mp hi).2
            have hsq0 : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr hlpos).ne'
            simp [φ, hi, u, mul_div_cancel_left₀ _ hsq0]
          · simp [φ, hi, hw0 i hi]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨?_, fun i hi ↦ by simp [φ, hi]⟩
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hu
        have hsq : ∑ i : posIdx, ‖u i‖ ^ 2 = R := by
          have := congrArg (fun t ↦ t ^ 2) hu
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hR.le] at this
          exact this
        dsimp only [posNormSq]
        rw [← Finset.sum_coe_sort, ← hsq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlpos : 0 < lam i.1 := (Finset.mem_filter.mp i.2).2
        simp only [φ, i.2, ↓reduceDIte, div_pow, Real.sq_sqrt hlpos.le,
          mul_div_cancel₀ _ hlpos.ne', Real.norm_eq_abs, sq_abs]
    rw [himg]
    exact hsph.image φ hφ_cont.continuousOn
  -- Helper: if every `w ∈ S` joins continuously inside `S` to a preconnected core `C ⊆ S`, `S` is
  -- preconnected!
  have hpreconn_of_retract : ∀ {S C : Set (Fin s → ℝ)}, C ⊆ S → IsPreconnected C →
      (∀ w ∈ S, ∃ γ : ℝ → Fin s → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = w ∧ γ 1 ∈ C ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) → IsPreconnected S := by
    intro S C hCS hCc hret
    by_cases hSne : S.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hSne
      obtain ⟨γ₀, hγ₀c, hγ₀0, hγ₀1, hγ₀S⟩ := hret w₀ hw₀
      have hC_sub : C ⊆ connectedComponentIn S w₀ := by
        have hpath0 : IsPreconnected (γ₀ '' Icc 0 1) :=
          (convex_Icc (0 : ℝ) 1).isPreconnected.image γ₀ hγ₀c
        have hw₀_in : w₀ ∈ γ₀ '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ₀0⟩
        have hγ₀1_in : γ₀ 1 ∈ connectedComponentIn S w₀ :=
          hpath0.subset_connectedComponentIn hw₀_in (by rintro _ ⟨t, ht, rfl⟩; exact hγ₀S t ht)
            ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        rw [connectedComponentIn_eq hγ₀1_in]
        exact hCc.subset_connectedComponentIn hγ₀1 hCS
      have hS_sub : S ⊆ connectedComponentIn S w₀ := by
        intro w hw
        obtain ⟨γ, hγc, hγ0, hγ1, hγS⟩ := hret w hw
        have hpath : IsPreconnected (γ '' Icc 0 1) :=
          (convex_Icc (0 : ℝ) 1).isPreconnected.image γ hγc
        have h1_in : γ 1 ∈ connectedComponentIn S w₀ := hC_sub hγ1
        rw [connectedComponentIn_eq h1_in]
        exact hpath.subset_connectedComponentIn ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
          (by rintro _ ⟨t, ht, rfl⟩; exact hγS t ht) ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
      have heq : S = connectedComponentIn S w₀ :=
        Set.Subset.antisymm hS_sub (connectedComponentIn_subset S w₀)
      rw [heq]; exact isPreconnected_connectedComponentIn
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne]; exact isPreconnected_empty
  constructor
  · -- Part (a): `{g > 0}` has at most 2 connected components!
    by_cases hp0 : posIdx.card = 0
    · -- `posIdx = ∅`: `posNormSq = 0`, so `{g > 0} = {negNormSq w < gamma'}` is CONVEX!
      have hpos0 : ∀ w, posNormSq w = 0 := fun w ↦ by
        dsimp only [posNormSq]; rw [Finset.card_eq_zero.mp hp0]; simp
      have hconv : Convex ℝ {w : Fin s → ℝ | 0 < g w} := by
        intro w₁ hw₁ w₂ hw₂ a b ha hb hab
        change 0 < g (a • w₁ + b • w₂)
        rw [hg_pn, hpos0, zero_sub]
        have h1 : negNormSq w₁ < gamma' := by
          have := hw₁; simp only [mem_ofPred_eq, hg_pn, hpos0, zero_sub] at this; linarith
        have h2 : negNormSq w₂ < gamma' := by
          have := hw₂; simp only [mem_ofPred_eq, hg_pn, hpos0, zero_sub] at this; linarith
        have hneg_conv : negNormSq (a • w₁ + b • w₂) ≤ a * negNormSq w₁ + b * negNormSq w₂ := by
          dsimp only [negNormSq]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hc : 0 < -lam i := by linarith [(Finset.mem_filter.mp hi).2]
          have hsq : (a * w₁ i + b * w₂ i) ^ 2 ≤ a * (w₁ i) ^ 2 + b * (w₂ i) ^ 2 := by
            have : a * (w₁ i) ^ 2 + b * (w₂ i) ^ 2 - (a * w₁ i + b * w₂ i) ^ 2 =
                a * b * (w₁ i - w₂ i) ^ 2 := by
              have hb1 : b = 1 - a := by linarith
              rw [hb1]; ring
            nlinarith [mul_nonneg ha hb, sq_nonneg (w₁ i - w₂ i)]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith
        have hlt : a * negNormSq w₁ + b * negNormSq w₂ < gamma' := by
          by_cases ha0 : a = 0
          · subst ha0
            have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1' : a * negNormSq w₁ < a * gamma' := mul_lt_mul_of_pos_left h1 ha_pos
            have h2' : b * negNormSq w₂ ≤ b * gamma' := mul_le_mul_of_nonneg_left h2.le hb
            calc a * negNormSq w₁ + b * negNormSq w₂
                < a * gamma' + b * gamma' := by linarith
              _ = (a + b) * gamma' := by ring
              _ = gamma' := by rw [hab, one_mul]
        linarith
      exact ncard_components_le_two_of_union (fun _ h ↦ Or.inl h) le_rfl (Set.empty_subset _)
        hconv.isPreconnected isPreconnected_empty
    · by_cases hp1 : posIdx.card = 1
      · -- `posIdx = {k₀}`: split into `{w k₀ > 0}` and `{w k₀ < 0}` (or connect via `0`).
        obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hp1
        have hk₀_mem : k₀ ∈ posIdx := by rw [hk₀]; exact Finset.mem_singleton_self k₀
        have hlam_pos : 0 < lam k₀ := (Finset.mem_filter.mp hk₀_mem).2
        have hpos_eq : ∀ w, posNormSq w = lam k₀ * (w k₀) ^ 2 := fun w ↦ by
          simp [posNormSq, hk₀]
        by_cases hγ : 0 < gamma'
        · -- Every `w ∈ {g > 0}` retracts to `0` (`retractPos` then scale `w k₀` to `0`)!
          have hconn : IsPreconnected {w | 0 < g w} := by
            refine hpreconn_of_retract (C := {0}) (fun z hz ↦ by
              rw [Set.mem_singleton_iff.mp hz]; change 0 < g 0
              simp [hg_pn, posNormSq, negNormSq, hγ]) isPreconnected_singleton fun w hw ↦ ?_
            -- Two-piece linear path: `0 ≤ t ≤ 1/2` retracts non-`k₀` to `0`, `1/2 ≤ t ≤ 1` scales
            -- `k₀` to `0`!
            let γ : ℝ → Fin s → ℝ := fun t i ↦
              if i = k₀ then (if t ≤ 1 / 2 then w k₀ else (2 - 2 * t) * w k₀)
              else (if t ≤ 1 / 2 then (1 - 2 * t) * w i else 0)
            refine ⟨γ, ?_, ?_, ?_, ?_⟩
            · refine (continuous_pi fun i ↦ ?_).continuousOn
              by_cases hi : i = k₀
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn
                  ((continuous_const.sub (continuous_const.mul continuous_id)).mul
                    continuous_const).continuousOn
                  fun t ht ↦ by rw [ht]; ring
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le continuous_id continuous_const
                  ((continuous_const.sub (continuous_const.mul continuous_id)).mul
                    continuous_const).continuousOn
                  continuous_const.continuousOn fun t ht ↦ by rw [ht]; ring
            · funext i; by_cases hi : i = k₀ <;> simp [γ, hi]
            · funext i; by_cases hi : i = k₀ <;> simp [γ, hi] <;> norm_num
            · intro t ⟨ht0, ht1⟩
              change 0 < g (γ t)
              rw [hg_pn, hpos_eq]
              by_cases ht : t ≤ 1 / 2
              · have hneg_le : negNormSq (γ t) ≤ negNormSq w := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hne : i ≠ k₀ := fun h ↦ by
                    have h1 := (Finset.mem_filter.mp hi).2; subst h; linarith
                  have hc : 0 < -lam i := by linarith [(Finset.mem_filter.mp hi).2]
                  simp only [γ, hne, ht, ↓reduceIte, mul_pow]
                  have hsq : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
                  have hmul : (1 - 2 * t) ^ 2 * w i ^ 2 ≤ w i ^ 2 := by nlinarith [sq_nonneg (w i)]
                  nlinarith
                have hpk : γ t k₀ = w k₀ := by simp only [γ, ht, ↓reduceIte]
                rw [hpk]
                have := hw; simp only [mem_ofPred_eq, hg_pn, hpos_eq] at this; linarith
              · have hneg0 : negNormSq (γ t) = 0 :=
                  Finset.sum_eq_zero fun i hi ↦ by
                    have hne : i ≠ k₀ := fun h ↦ by
                      have h1 := (Finset.mem_filter.mp hi).2; subst h; linarith
                    simp only [γ, hne, ht, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero]
                rw [hneg0, sub_zero]
                nlinarith [sq_nonneg (γ t k₀)]
          exact ncard_components_le_two_of_union (fun _ h ↦ Or.inl h) le_rfl (Set.empty_subset _)
            hconn isPreconnected_empty
        · -- `gamma' ≤ 0`: `w k₀ ≠ 0` on `{g > 0}`, split into `A` and `B`.
          let A := {w : Fin s → ℝ | 0 < g w ∧ 0 < w k₀}
          let B := {w : Fin s → ℝ | 0 < g w ∧ w k₀ < 0}
          have hcov : {w : Fin s → ℝ | 0 < g w} ⊆ A ∪ B := by
            intro w hw
            have hne : w k₀ ≠ 0 := by
              intro h0
              have := hw; simp only [mem_ofPred_eq, hg_pn, hpos_eq, h0] at this
              nlinarith [hneg_nn w]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inr ⟨hw, hlt⟩
            · exact Or.inl ⟨hw, hgt⟩
          -- Both `A` and `B` retract to `{c • e_{k₀} | c > √(-gamma'/lam k₀)}` (convex ray)!
          let r0 : ℝ := √((-gamma' + 1) / lam k₀)
          have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (div_pos (by linarith) hlam_pos)
          have hA_conn : IsPreconnected A := by
            let pA : Fin s → ℝ := Pi.single k₀ r0
            have hpA : pA ∈ A := by
              refine ⟨?_, by simp [pA, hr0_pos]⟩
              rw [hg_pn, hpos_eq]
              have hneg0 : negNormSq pA = 0 := Finset.sum_eq_zero fun i hi ↦ by
                have hne : i ≠ k₀ := fun h ↦ by linarith [(Finset.mem_filter.mp hi).2, h ▸ hlam_pos]
                simp [pA, Pi.single_eq_of_ne hne]
              rw [hneg0, sub_zero]
              dsimp only [pA]
              rw [Pi.single_eq_same, Real.sq_sqrt (div_nonneg (by linarith) hlam_pos.le),
                mul_div_cancel₀ _ hlam_pos.ne']
              linarith
            refine hpreconn_of_retract (C := {pA}) (Set.singleton_subset_iff.mpr hpA)
              isPreconnected_singleton fun w hw ↦ ?_
            let γ : ℝ → Fin s → ℝ := fun t i ↦
              if i = k₀ then (if t ≤ 1 / 2 then w k₀ else (2 - 2 * t) * w k₀ + (2 * t - 1) * r0)
              else (if t ≤ 1 / 2 then (1 - 2 * t) * w i else 0)
            refine ⟨γ, ?_, ?_, ?_, ?_⟩
            · refine (continuous_pi fun i ↦ ?_).continuousOn
              by_cases hi : i = k₀
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn
                  (((continuous_const.sub (continuous_const.mul continuous_id)).mul
                    continuous_const).add
                    (((continuous_const.mul continuous_id).sub continuous_const).mul
                      continuous_const)).continuousOn
                  fun t ht ↦ by rw [ht]; ring
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le continuous_id continuous_const
                  ((continuous_const.sub (continuous_const.mul continuous_id)).mul
                    continuous_const).continuousOn
                  continuous_const.continuousOn fun t ht ↦ by rw [ht]; ring
            · funext i; by_cases hi : i = k₀ <;> simp [γ, hi]
            · funext i; by_cases hi : i = k₀
              · subst hi
                simp only [γ, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, pA, Pi.single_eq_same]
                ring
              · simp only [γ, hi, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, pA,
                  Pi.single_eq_of_ne hi]
            · intro t ⟨ht0, ht1⟩
              by_cases ht : t ≤ 1 / 2
              · have hneg_le : negNormSq (γ t) ≤ negNormSq w := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hne : i ≠ k₀ :=
                    fun h ↦ by linarith [(Finset.mem_filter.mp hi).2, h ▸ hlam_pos]
                  have hc : 0 < -lam i := by linarith [(Finset.mem_filter.mp hi).2]
                  simp only [γ, hne, ht, ↓reduceIte, mul_pow]
                  have hsq : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
                  have hmul : (1 - 2 * t) ^ 2 * w i ^ 2 ≤ w i ^ 2 := by nlinarith [sq_nonneg (w i)]
                  nlinarith
                have hpk : γ t k₀ = w k₀ := by simp only [γ, ht, ↓reduceIte]
                refine ⟨?_, by rw [hpk]; exact hw.2⟩
                rw [hg_pn, hpos_eq, hpk]
                have := hw.1; simp only [hg_pn, hpos_eq] at this; linarith
              · have hneg0 : negNormSq (γ t) = 0 := Finset.sum_eq_zero fun i hi ↦ by
                  have hne : i ≠ k₀ :=
                    fun h ↦ by linarith [(Finset.mem_filter.mp hi).2, h ▸ hlam_pos]
                  simp only [γ, hne, ht, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero]
                have hgt_w : -gamma' < lam k₀ * (w k₀) ^ 2 := by
                  have := hw.1; simp only [hg_pn, hpos_eq] at this; linarith [hneg_nn w]
                have hgt_r : -gamma' < lam k₀ * r0 ^ 2 := by
                  rw [Real.sq_sqrt (div_nonneg (by linarith) hlam_pos.le),
                    mul_div_cancel₀ _ hlam_pos.ne']; linarith
                have hmin_gt : -gamma' < lam k₀ * (min (w k₀) r0) ^ 2 := by
                  rcases le_total (w k₀) r0 with hle | hle
                  · rwa [min_eq_left hle]
                  · rwa [min_eq_right hle]
                have hγk_ge : min (w k₀) r0 ≤ γ t k₀ := by
                  simp only [γ, ht, ↓reduceIte]
                  have ha : 0 ≤ 2 - 2 * t := by linarith
                  have hb : 0 ≤ 2 * t - 1 := by linarith
                  nlinarith [min_le_left (w k₀) r0, min_le_right (w k₀) r0]
                have hmin_pos : 0 < min (w k₀) r0 := lt_min hw.2 hr0_pos
                refine ⟨?_, lt_of_lt_of_le hmin_pos hγk_ge⟩
                rw [hg_pn, hpos_eq, hneg0, sub_zero]
                have hsq := pow_le_pow_left₀ hmin_pos.le hγk_ge 2
                nlinarith
          have hB_conn : IsPreconnected B := by
            let pB : Fin s → ℝ := Pi.single k₀ (-r0)
            have hpB : pB ∈ B := by
              refine ⟨?_, by simp [pB, hr0_pos]⟩
              rw [hg_pn, hpos_eq]
              have hneg0 : negNormSq pB = 0 := Finset.sum_eq_zero fun i hi ↦ by
                have hne : i ≠ k₀ := fun h ↦ by linarith [(Finset.mem_filter.mp hi).2, h ▸ hlam_pos]
                simp [pB, Pi.single_eq_of_ne hne]
              rw [hneg0, sub_zero]
              dsimp only [pB]
              rw [Pi.single_eq_same, neg_sq,
                Real.sq_sqrt (div_nonneg (by linarith) hlam_pos.le),
                mul_div_cancel₀ _ hlam_pos.ne']
              linarith
            refine hpreconn_of_retract (C := {pB}) (Set.singleton_subset_iff.mpr hpB)
              isPreconnected_singleton fun w hw ↦ ?_
            let γ : ℝ → Fin s → ℝ := fun t i ↦
              if i = k₀ then (if t ≤ 1 / 2 then w k₀ else (2 - 2 * t) * w k₀ + (2 * t - 1) * (-r0))
              else (if t ≤ 1 / 2 then (1 - 2 * t) * w i else 0)
            refine ⟨γ, ?_, ?_, ?_, ?_⟩
            · refine (continuous_pi fun i ↦ ?_).continuousOn
              by_cases hi : i = k₀
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn
                  (((continuous_const.sub (continuous_const.mul continuous_id)).mul
                    continuous_const).add
                    (((continuous_const.mul continuous_id).sub continuous_const).mul
                      continuous_const)).continuousOn
                  fun t ht ↦ by rw [ht]; ring
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le continuous_id continuous_const
                  ((continuous_const.sub (continuous_const.mul continuous_id)).mul
                    continuous_const).continuousOn
                  continuous_const.continuousOn fun t ht ↦ by rw [ht]; ring
            · funext i; by_cases hi : i = k₀ <;> simp [γ, hi]
            · funext i; by_cases hi : i = k₀
              · subst hi
                simp only [γ, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, pB, Pi.single_eq_same]
                ring
              · simp only [γ, hi, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, pB,
                  Pi.single_eq_of_ne hi]
            · intro t ⟨ht0, ht1⟩
              by_cases ht : t ≤ 1 / 2
              · have hneg_le : negNormSq (γ t) ≤ negNormSq w := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hne : i ≠ k₀ :=
                    fun h ↦ by linarith [(Finset.mem_filter.mp hi).2, h ▸ hlam_pos]
                  have hc : 0 < -lam i := by linarith [(Finset.mem_filter.mp hi).2]
                  simp only [γ, hne, ht, ↓reduceIte, mul_pow]
                  have hsq : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
                  have hmul : (1 - 2 * t) ^ 2 * w i ^ 2 ≤ w i ^ 2 := by nlinarith [sq_nonneg (w i)]
                  nlinarith
                have hpk : γ t k₀ = w k₀ := by simp only [γ, ht, ↓reduceIte]
                refine ⟨?_, by rw [hpk]; exact hw.2⟩
                rw [hg_pn, hpos_eq, hpk]
                have := hw.1; simp only [hg_pn, hpos_eq] at this; linarith
              · have hneg0 : negNormSq (γ t) = 0 := Finset.sum_eq_zero fun i hi ↦ by
                  have hne : i ≠ k₀ :=
                    fun h ↦ by linarith [(Finset.mem_filter.mp hi).2, h ▸ hlam_pos]
                  simp only [γ, hne, ht, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero]
                have hgt_w : -gamma' < lam k₀ * (-w k₀) ^ 2 := by
                  have := hw.1; simp only [hg_pn, hpos_eq] at this
                  rw [neg_sq]; linarith [hneg_nn w]
                have hgt_r : -gamma' < lam k₀ * r0 ^ 2 := by
                  rw [Real.sq_sqrt (div_nonneg (by linarith) hlam_pos.le),
                    mul_div_cancel₀ _ hlam_pos.ne']; linarith
                have hmin_gt : -gamma' < lam k₀ * (min (-w k₀) r0) ^ 2 := by
                  rcases le_total (-w k₀) r0 with hle | hle
                  · rwa [min_eq_left hle]
                  · rwa [min_eq_right hle]
                have hγk_le : min (-w k₀) r0 ≤ -(γ t k₀) := by
                  simp only [γ, ht, ↓reduceIte]
                  have ha : 0 ≤ 2 - 2 * t := by linarith
                  have hb : 0 ≤ 2 * t - 1 := by linarith
                  nlinarith [min_le_left (-w k₀) r0, min_le_right (-w k₀) r0]
                have hmin_pos : 0 < min (-w k₀) r0 := lt_min (by linarith [hw.2]) hr0_pos
                refine ⟨?_, by linarith⟩
                rw [hg_pn, hpos_eq, hneg0, sub_zero]
                have hsq := pow_le_pow_left₀ hmin_pos.le hγk_le 2
                rw [neg_sq] at hsq
                nlinarith
          exact ncard_components_le_two_of_union hcov (fun _ h ↦ h.1) (fun _ h ↦ h.1)
            hA_conn hB_conn
      · -- `posIdx.card ≥ 2`: retract to `{posNormSq = R, rest = 0}` (a sphere `S^{p-1}`!)!
        have hp2 : 2 ≤ posIdx.card := by omega
        let R : ℝ := max 1 (-gamma' + 1)
        have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hR_gt : -gamma' < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        let Sph := {w : Fin s → ℝ | posNormSq w = R ∧ ∀ i ∉ posIdx, w i = 0}
        have hSph_sub : Sph ⊆ {w | 0 < g w} := by
          intro w ⟨hwR, hw0⟩
          change 0 < g w; rw [hg_pn, hwR]
          have hneg0 : negNormSq w = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hnot : i ∉ posIdx := by
              simp only [posIdx, negIdx, Finset.mem_filter, Finset.mem_univ,
                true_and] at hi ⊢; linarith
            simp [hw0 i hnot]
          rw [hneg0, sub_zero]; linarith
        have hconn : IsPreconnected {w | 0 < g w} := by
          refine hpreconn_of_retract hSph_sub (hpos_sphere_conn R hR_pos hp2) fun w hw ↦ ?_
          by_cases hwpos : posNormSq w = 0
          · -- Only possible if `gamma' > 0`; then pick any `u ∈ Sph` and go `w → 0 → u`!
            have hγ : 0 < gamma' := by
              have := hw; simp only [mem_ofPred_eq, hg_pn, hwpos] at this; linarith [hneg_nn w]
            obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < posIdx.card)
            have hli : 0 < lam i₀ := (Finset.mem_filter.mp hi₀).2
            let u : Fin s → ℝ := Pi.single i₀ (√(R / lam i₀))
            have hu_Sph : u ∈ Sph := by
              refine ⟨?_, fun i hi ↦ ?_⟩
              · dsimp only [posNormSq]
                rw [Finset.sum_eq_single i₀]
                · dsimp only [u]
                  rw [Pi.single_eq_same, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hli.ne']
                · intro i _ hne; simp [u, Pi.single_eq_of_ne hne]
                · intro h; exact absurd hi₀ h
              · have hne : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀)
                simp [u, Pi.single_eq_of_ne hne]
            let γ : ℝ → Fin s → ℝ := fun t ↦
              if t ≤ 1 / 2 then (1 - 2 * t) • w else (2 * t - 1) • u
            refine ⟨γ, ?_, by simp [γ], ?_, ?_⟩
            · refine (continuous_if_le (f := id) (g := fun _ : ℝ ↦ (1 : ℝ) / 2)
                continuous_id continuous_const
                ((continuous_const.sub (continuous_const.mul continuous_id)).smul
                  continuous_const).continuousOn
                (((continuous_const.mul continuous_id).sub continuous_const).smul
                  continuous_const).continuousOn
                fun t ht ↦ by
                  change t = 1 / 2 at ht
                  rw [ht]; norm_num).continuousOn
            · have hγ1 : γ 1 = u := by
                simp only [γ, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
                norm_num
              rw [hγ1]; exact hu_Sph
            · intro t ⟨ht0, ht1⟩
              change 0 < g (γ t); rw [hg_pn]
              by_cases ht : t ≤ 1 / 2
              · simp only [γ, ht, ↓reduceIte]
                have hp_t : posNormSq ((1 - 2 * t) • w) = 0 := by
                  have : posNormSq ((1 - 2 * t) • w) = (1 - 2 * t) ^ 2 * posNormSq w := by
                    dsimp only [posNormSq]; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
                  rw [this, hwpos, mul_zero]
                have hn_t : negNormSq ((1 - 2 * t) • w) ≤ negNormSq w := by
                  have : negNormSq ((1 - 2 * t) • w) = (1 - 2 * t) ^ 2 * negNormSq w := by
                    dsimp only [negNormSq]; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
                  rw [this]
                  have hsq : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
                  nlinarith [hneg_nn w]
                rw [hp_t]
                have := hw; simp only [mem_ofPred_eq, hg_pn, hwpos] at this; linarith
              · simp only [γ, ht, ↓reduceIte]
                have hn_t : negNormSq ((2 * t - 1) • u) = 0 := Finset.sum_eq_zero fun i hi ↦ by
                  have hnot : i ∉ posIdx := by
                    simp only [posIdx, negIdx, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hi ⊢; linarith
                  simp [hu_Sph.2 i hnot]
                rw [hn_t, sub_zero]; linarith [hpos_nn ((2 * t - 1) • u)]
          · -- `posNormSq w > 0`: retract non-`posIdx` to `0`, then radially scale `posIdx` to `√R`!
            have hw_pos : 0 < posNormSq w := lt_of_le_of_ne (hpos_nn w) (Ne.symm hwpos)
            let sc : ℝ := √(R / posNormSq w)
            have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
            let γ : ℝ → Fin s → ℝ := fun t i ↦
              if i ∈ posIdx then
                (if t ≤ 1 / 2 then w i else ((2 - 2 * t) + (2 * t - 1) * sc) * w i)
              else (if t ≤ 1 / 2 then (1 - 2 * t) * w i else 0)
            refine ⟨γ, ?_, ?_, ?_, ?_⟩
            · refine (continuous_pi fun i ↦ ?_).continuousOn
              by_cases hi : i ∈ posIdx
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le (f := id) (g := fun _ : ℝ ↦ (1 : ℝ) / 2)
                  continuous_id continuous_const continuous_const.continuousOn
                  ((((continuous_const.sub (continuous_const.mul continuous_id)).add
                    (((continuous_const.mul continuous_id).sub continuous_const).mul
                      continuous_const)).mul continuous_const)).continuousOn
                  fun t ht ↦ by change t = 1 / 2 at ht; rw [ht]; ring
              · simp only [γ, hi, ↓reduceIte]
                refine continuous_if_le (f := id) (g := fun _ : ℝ ↦ (1 : ℝ) / 2)
                  continuous_id continuous_const
                  ((continuous_const.sub (continuous_const.mul continuous_id)).mul
                    continuous_const).continuousOn
                  continuous_const.continuousOn fun t ht ↦ by change t = 1 / 2 at ht; rw [ht]; ring
            · funext i; by_cases hi : i ∈ posIdx <;> simp [γ, hi]
            · refine ⟨?_, fun i hi ↦ by
                simp only [γ, hi, ↓reduceIte, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num]⟩
              dsimp only [posNormSq]
              calc ∑ i ∈ posIdx, lam i * (γ 1 i) ^ 2
                  = sc ^ 2 * ∑ i ∈ posIdx, lam i * (w i) ^ 2 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
                    simp only [γ, hi, ↓reduceIte, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num]; ring
                _ = R := by
                    change sc ^ 2 * posNormSq w = R
                    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hw_pos.ne']
            · intro t ⟨ht0, ht1⟩
              change 0 < g (γ t); rw [hg_pn]
              by_cases ht : t ≤ 1 / 2
              · have hp_eq : posNormSq (γ t) = posNormSq w :=
                  Finset.sum_congr rfl fun i hi ↦ by simp only [γ, hi, ht, ↓reduceIte]
                have hn_le : negNormSq (γ t) ≤ negNormSq w := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hnot : i ∉ posIdx := by
                    simp only [posIdx, negIdx, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hi ⊢; linarith
                  have hc : 0 < -lam i := by linarith [(Finset.mem_filter.mp hi).2]
                  simp only [γ, hnot, ht, ↓reduceIte, mul_pow]
                  have hsq : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
                  have hmul : (1 - 2 * t) ^ 2 * (w i) ^ 2 ≤ (w i) ^ 2 := by
                    nlinarith [sq_nonneg (w i)]
                  nlinarith
                rw [hp_eq]
                have := hw; simp only [mem_ofPred_eq, hg_pn] at this; linarith
              · have hn0 : negNormSq (γ t) = 0 := Finset.sum_eq_zero fun i hi ↦ by
                  have hnot : i ∉ posIdx := by
                    simp only [posIdx, negIdx, Finset.mem_filter, Finset.mem_univ,
                      true_and] at hi ⊢; linarith
                  simp only [γ, hnot, ht, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero]
                let α : ℝ := (2 - 2 * t) + (2 * t - 1) * sc
                have hp_eq : posNormSq (γ t) = α ^ 2 * posNormSq w := by
                  dsimp only [posNormSq]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i hi ↦ by
                    simp only [γ, hi, ht, ↓reduceIte, α]; ring
                rw [hn0, sub_zero, hp_eq]
                have hgt_w : -gamma' < posNormSq w := by
                  have := hw; simp only [mem_ofPred_eq, hg_pn] at this; linarith [hneg_nn w]
                have hmin_ge : min 1 sc ≤ α := by
                  have ha : 0 ≤ 2 - 2 * t := by linarith
                  have hb : 0 ≤ 2 * t - 1 := by linarith
                  dsimp only [α]; nlinarith [min_le_left (1 : ℝ) sc, min_le_right (1 : ℝ) sc]
                have hmin_pos : 0 < min 1 sc := lt_min zero_lt_one hsc_pos
                have hsq_ge : (min 1 sc) ^ 2 * posNormSq w ≤ α ^ 2 * posNormSq w :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmin_pos.le hmin_ge 2) hw_pos.le
                have hmin_gt : -gamma' < (min 1 sc) ^ 2 * posNormSq w := by
                  rcases le_total 1 sc with hle | hle
                  · rw [min_eq_left hle]; simpa using hgt_w
                  · rw [min_eq_right hle, Real.sq_sqrt (by positivity),
                      div_mul_cancel₀ _ hw_pos.ne']
                    exact hR_gt
                linarith
        exact ncard_components_le_two_of_union (fun _ h ↦ Or.inl h) le_rfl (Set.empty_subset _)
          hconn isPreconnected_empty
  · -- Part (b): `{g = 0}` has at most 2 connected components!
    -- Reduce WLOG to `gamma' ≤ 0` by swapping `g` and `-g`!
    suffices hzero_le : ∀ (lam' : Fin s → ℝ) (c' : ℝ), c' ≤ 0 →
        (connectedComponentIn {w : Fin s → ℝ | (∑ i, lam' i * (w i) ^ 2) + c' = 0} ''
          {w : Fin s → ℝ | (∑ i, lam' i * (w i) ^ 2) + c' = 0}).ncard ≤ 2 by
      have heq_g : {w : Fin s → ℝ | g w = 0} =
          {w : Fin s → ℝ | (∑ i, lam i * (w i) ^ 2) + gamma' = 0} := by
        ext w; simp [hg_pure]
      rw [heq_g]
      by_cases hγ : gamma' ≤ 0
      · exact hzero_le lam gamma' hγ
      · have heq_neg : {w : Fin s → ℝ | (∑ i, lam i * (w i) ^ 2) + gamma' = 0} =
            {w : Fin s → ℝ | (∑ i, (-lam i) * (w i) ^ 2) + (-gamma') = 0} := by
          ext w; simp only [mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib]
          constructor <;> intro h <;> linarith
        rw [heq_neg]
        exact hzero_le (fun i ↦ -lam i) (-gamma') (by linarith)
    intro lam' c' hc'
    -- Case `c' = 0`: cone `{∑ lam' i * (w i)^2 = 0}` is star-shaped at `0` ⇒ connected (`≤ 1 ≤ 2`)!
    by_cases hc0 : c' = 0
    · subst hc0
      have hconn : IsPreconnected {w : Fin s → ℝ | (∑ i, lam' i * (w i) ^ 2) + 0 = 0} := by
        refine hpreconn_of_retract (C := {0}) (by simp) isPreconnected_singleton fun w hw ↦ ?_
        refine ⟨fun t ↦ (1 - t) • w,
          ((continuous_const.sub continuous_id).smul continuous_const).continuousOn,
          by simp, by simp, fun t _ ↦ ?_⟩
        simp only [mem_ofPred_eq, add_zero, Pi.smul_apply, smul_eq_mul, mul_pow] at hw ⊢
        calc ∑ i, lam' i * ((1 - t) ^ 2 * (w i) ^ 2)
            = (1 - t) ^ 2 * ∑ i, lam' i * (w i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hw, mul_zero]
      exact ncard_components_le_two_of_union (fun _ h ↦ Or.inl h) le_rfl (Set.empty_subset _)
        hconn isPreconnected_empty
    -- Case `c' < 0` (`a := -c' > 0`): `posNorm' w = negNorm' w + a`!
    have ha_pos : 0 < -c' := lt_of_le_of_ne (by linarith) (fun h ↦ hc0 (by linarith))
    let a : ℝ := -c'
    let P' : Finset (Fin s) := Finset.univ.filter fun i ↦ 0 < lam' i
    let N' : Finset (Fin s) := Finset.univ.filter fun i ↦ lam' i < 0
    let pN (w : Fin s → ℝ) : ℝ := ∑ i ∈ P', lam' i * (w i) ^ 2
    let nN (w : Fin s → ℝ) : ℝ := ∑ i ∈ N', (-lam' i) * (w i) ^ 2
    have hZ_eq : {w : Fin s → ℝ | (∑ i, lam' i * (w i) ^ 2) + c' = 0} =
        {w : Fin s → ℝ | pN w = nN w + a} := by
      ext w; simp only [mem_ofPred_eq]
      have hdisj : Disjoint P' N' := by
        rw [Finset.disjoint_left]; intro i h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hsum : (∑ i : Fin s, lam' i * (w i) ^ 2) = pN w - nN w := by
        have hzero : ∀ i ∈ Finset.univ \ (P' ∪ N'), lam' i * (w i) ^ 2 = 0 := by
          intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_filter, P', N', not_or, not_lt] at hi
          simp [le_antisymm hi.1 hi.2]
        rw [← Finset.sum_subset (Finset.subset_univ (P' ∪ N'))
          (fun i _ hni ↦ hzero i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)),
          Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; dsimp only [a]; constructor <;> intro h <;> linarith
    rw [hZ_eq]
    have hnN_nn : ∀ w, 0 ≤ nN w := fun w ↦
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (by linarith [(Finset.mem_filter.mp hi).2])
        (sq_nonneg _)
    by_cases hP0 : P'.card = 0
    · -- Empty (`0 = nN w + a > 0`):
      have hemp : {w : Fin s → ℝ | pN w = nN w + a} = ∅ := by
        ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        have hp0 : pN w = 0 := by dsimp only [pN]; rw [Finset.card_eq_zero.mp hP0]; simp
        rw [hp0]; linarith [hnN_nn w]
      simp [hemp]
    · by_cases hP1 : P'.card = 1
      · -- `P' = {k₀}`: union of TWO graphs `w k₀ = ± √((nN w + a) / lam' k₀)`!
        obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hP1
        have hk₀_mem : k₀ ∈ P' := by rw [hk₀]; exact Finset.mem_singleton_self k₀
        have hlk : 0 < lam' k₀ := (Finset.mem_filter.mp hk₀_mem).2
        have hp_eq : ∀ w, pN w = lam' k₀ * (w k₀) ^ 2 := fun w ↦ by simp [pN, hk₀]
        have hnN_indep : ∀ w t, nN (Function.update w k₀ t) = nN w := fun w t ↦
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ k₀ := fun h ↦ by linarith [(Finset.mem_filter.mp hi).2, h ▸ hlk]
            rw [Function.update_of_ne hne]
        have hnN_cont : Continuous nN :=
          continuous_finset_sum' _ fun i _ ↦ continuous_const.mul ((continuous_apply i).pow 2)
        let φp : (Fin s → ℝ) → Fin s → ℝ :=
          fun w ↦ Function.update w k₀ (√((nN w + a) / lam' k₀))
        let φn : (Fin s → ℝ) → Fin s → ℝ :=
          fun w ↦ Function.update w k₀ (-√((nN w + a) / lam' k₀))
        have hφp_cont : Continuous φp := continuous_pi fun i ↦ by
          by_cases h : i = k₀
          · subst i; simp only [φp, Function.update_self]
            exact Real.continuous_sqrt.comp ((hnN_cont.add continuous_const).div_const _)
          · simp only [φp, Function.update_of_ne h]; exact continuous_apply i
        have hφn_cont : Continuous φn := continuous_pi fun i ↦ by
          by_cases h : i = k₀
          · subst i; simp only [φn, Function.update_self]
            exact (Real.continuous_sqrt.comp ((hnN_cont.add continuous_const).div_const _)).neg
          · simp only [φn, Function.update_of_ne h]; exact continuous_apply i
        refine ncard_components_le_two_of_union (A := φp '' Set.univ) (B := φn '' Set.univ)
          ?_ ?_ ?_ (isPreconnected_univ.image φp hφp_cont.continuousOn)
          (isPreconnected_univ.image φn hφn_cont.continuousOn)
        · intro w hw
          have hsq : (w k₀) ^ 2 = (nN w + a) / lam' k₀ := by
            change pN w = nN w + a at hw
            rw [hp_eq] at hw; exact eq_div_of_mul_eq hlk.ne' (by linarith)
          have habs : |w k₀| = √((nN w + a) / lam' k₀) := by rw [← Real.sqrt_sq_eq_abs, hsq]
          rcases le_or_gt 0 (w k₀) with hge | hlt
          · left; refine ⟨w, mem_univ w, ?_⟩
            funext i; by_cases h : i = k₀
            · subst i; simp [φp, ← habs, abs_of_nonneg hge]
            · simp [φp, Function.update_of_ne h]
          · right; refine ⟨w, mem_univ w, ?_⟩
            funext i; by_cases h : i = k₀
            · subst i; simp [φn, ← habs, abs_of_neg hlt]
            · simp [φn, Function.update_of_ne h]
        · rintro _ ⟨w, -, rfl⟩
          change pN (φp w) = nN (φp w) + a
          rw [hp_eq, hnN_indep, show φp w k₀ = √((nN w + a) / lam' k₀) by simp [φp],
            Real.sq_sqrt (by have := hnN_nn w; positivity), mul_div_cancel₀ _ hlk.ne']
        · rintro _ ⟨w, -, rfl⟩
          change pN (φn w) = nN (φn w) + a
          rw [hp_eq, hnN_indep, show φn w k₀ = -√((nN w + a) / lam' k₀) by simp [φn],
            neg_sq, Real.sq_sqrt (by have := hnN_nn w; positivity), mul_div_cancel₀ _ hlk.ne']
      · -- `P'.card ≥ 2`: radially retract onto the sphere `{pN w = a, rest = 0}` (`S^{p-1}`)!
        have hP2 : 2 ≤ P'.card := by omega
        let E := EuclideanSpace ℝ P'
        have hrank : 1 < Module.rank ℝ E := by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_coe]
          exact_mod_cast (show 1 < P'.card by omega)
        let φs : E → Fin s → ℝ := fun u i ↦
          if hi : i ∈ P' then u ⟨i, hi⟩ / √(lam' i) else 0
        have hφs_cont : Continuous φs := continuous_pi fun i ↦ by
          by_cases hi : i ∈ P'
          · simp only [φs, hi, ↓reduceDIte]
            exact ((EuclideanSpace.proj (⟨i, hi⟩ : P')).continuous).div_const _
          · simp only [φs, hi, ↓reduceDIte]; exact continuous_const
        let Sph := {w : Fin s → ℝ | pN w = a ∧ ∀ i ∉ P', w i = 0}
        have hSph_conn : IsPreconnected Sph := by
          have himg : Sph = φs '' Metric.sphere (0 : E) (√a) := by
            ext w
            constructor
            · rintro ⟨hwR, hw0⟩
              let u : E := (EuclideanSpace.equiv P' ℝ).symm fun i ↦ √(lam' i.1) * w i.1
              refine ⟨u, ?_, ?_⟩
              · rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
                congr 1
                calc ∑ i : P', ‖u i‖ ^ 2 = ∑ i : P', lam' i.1 * (w i.1) ^ 2 := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      have hli : 0 < lam' i.1 := (Finset.mem_filter.mp i.2).2
                      have hui : u i = √(lam' i.1) * w i.1 := rfl
                      rw [hui, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hli.le]
                  _ = pN w := by
                      dsimp only [pN]; exact Finset.sum_coe_sort P' (fun i ↦ lam' i * w i ^ 2)
                  _ = a := hwR
              · funext i
                by_cases hi : i ∈ P'
                · have hli : 0 < lam' i := (Finset.mem_filter.mp hi).2
                  simp [φs, hi, u, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hli).ne']
                · simp [φs, hi, hw0 i hi]
            · rintro ⟨u, hu, rfl⟩
              refine ⟨?_, fun i hi ↦ by simp [φs, hi]⟩
              rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hu
              have hsq : ∑ i : P', ‖u i‖ ^ 2 = a := by
                have := congrArg (fun t ↦ t ^ 2) hu
                rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
                  Real.sq_sqrt ha_pos.le] at this
                exact this
              dsimp only [pN]; rw [← Finset.sum_coe_sort, ← hsq]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hli : 0 < lam' i.1 := (Finset.mem_filter.mp i.2).2
              simp only [φs, i.2, ↓reduceDIte, div_pow, Real.sq_sqrt hli.le,
                mul_div_cancel₀ _ hli.ne', Real.norm_eq_abs, sq_abs]
          rw [himg]
          exact (isPathConnected_sphere hrank (0 : E)
            (Real.sqrt_nonneg a)).isConnected.isPreconnected.image
            φs hφs_cont.continuousOn
        have hSph_sub : Sph ⊆ {w | pN w = nN w + a} := by
          intro w ⟨hwR, hw0⟩
          have hn0 : nN w = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hnot : i ∉ P' := by
              simp only [P', N', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
            simp [hw0 i hnot]
          change pN w = nN w + a; rw [hwR, hn0, zero_add]
        have hconn : IsPreconnected {w : Fin s → ℝ | pN w = nN w + a} := by
          refine hpreconn_of_retract hSph_sub hSph_conn fun w hw ↦ ?_
          have hp_pos : 0 < pN w := by rw [hw]; linarith [hnN_nn w]
          let γ : ℝ → Fin s → ℝ := fun t i ↦
            if i ∈ P' then √(((1 - t) ^ 2 * nN w + a) / pN w) * w i
            else (1 - t) * w i
          refine ⟨γ, ?_, ?_, ?_, ?_⟩
          · refine (continuous_pi fun i ↦ ?_).continuousOn
            by_cases hi : i ∈ P'
            · simp only [γ, hi, ↓reduceIte]
              exact (Real.continuous_sqrt.comp
                ((((continuous_const.sub continuous_id).pow 2).mul continuous_const).add
                  continuous_const |>.div_const _)).mul continuous_const
            · simp only [γ, hi, ↓reduceIte]
              exact (continuous_const.sub continuous_id).mul continuous_const
          · funext i
            by_cases hi : i ∈ P'
            · simp only [γ, hi, ↓reduceIte, sub_zero, one_pow, one_mul]
              rw [← hw, div_self hp_pos.ne', Real.sqrt_one, one_mul]
            · simp [γ, hi]
          · refine ⟨?_, fun i hi ↦ by simp [γ, hi]⟩
            dsimp only [pN]
            calc ∑ i ∈ P', lam' i * (γ 1 i) ^ 2
                = (√(a / pN w)) ^ 2 * pN w := by
                  dsimp only [pN]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i hi ↦ by simp [γ, hi]; ring
              _ = a := by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp_pos.ne']
          · intro t _
            change pN (γ t) = nN (γ t) + a
            have hnt : nN (γ t) = (1 - t) ^ 2 * nN w := by
              dsimp only [nN]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hnot : i ∉ P' := by
                simp only [P', N', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith
              simp only [γ, hnot, ↓reduceIte]; ring
            have hpt : pN (γ t) = (1 - t) ^ 2 * nN w + a := by
              dsimp only [pN]
              calc ∑ i ∈ P', lam' i * (γ t i) ^ 2
                  = (√(((1 - t) ^ 2 * nN w + a) / pN w)) ^ 2 * pN w := by
                    dsimp only [pN]; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i hi ↦ by simp [γ, hi]; ring
                _ = (1 - t) ^ 2 * nN w + a := by
                    have hnn : 0 ≤ (1 - t) ^ 2 * nN w + a := by
                      nlinarith [hnN_nn w, sq_nonneg (1 - t)]
                    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp_pos.ne']
            rw [hpt, hnt]
        exact ncard_components_le_two_of_union (fun _ h ↦ Or.inl h) le_rfl (Set.empty_subset _)
          hconn isPreconnected_empty

/-- A single quadratic polynomial `Q : MvPolynomial (Fin s) ℝ` (`Q.totalDegree ≤ 2`) has at most
`6` connected components across all its realizable sign conditions (`< 0`, `= 0`, `> 0`). -/
theorem card_signConditionComponents_single_quadratic {s : ℕ}
    (Q : MvPolynomial (Fin s) ℝ) (hdeg : Q.totalDegree ≤ 2) :
    (signConditionComponents (fun _ : Fin 1 ↦ Q)).ncard ≤ 6 := by
  -- Extract the symmetric quadratic form `A`, linear term `b`, and constant `c` of `Q`!
  let c : ℝ := MvPolynomial.eval 0 Q
  let b : Fin s → ℝ := fun i ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv i Q)
  let A : Matrix (Fin s) (Fin s) ℝ := fun i j ↦
    (1 / 2 : ℝ) * (MvPolynomial.eval (Pi.single i 1 + Pi.single j 1) Q -
      MvPolynomial.eval (Pi.single i 1) Q - MvPolynomial.eval (Pi.single j 1) Q + c)
  have hQ_decomp : ∀ x : Fin s → ℝ,
      MvPolynomial.eval x Q =
        (∑ i : Fin s, ∑ j : Fin s, A i j * x i * x j) + (∑ i : Fin s, b i * x i) + c := by
    -- Expand `Q` via `Q.as_sum` and verify monomial-by-monomial for total degree `≤ 2`!
    have hmon : ∀ (m : Fin s →₀ ℕ) (r : ℝ), m.sum (fun _ n ↦ n) ≤ 2 →
        ∀ x : Fin s → ℝ,
        let P := MvPolynomial.monomial m r
        let cP := MvPolynomial.eval 0 P
        let bP : Fin s → ℝ := fun i ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv i P)
        let AP : Matrix (Fin s) (Fin s) ℝ := fun i j ↦
          (1 / 2 : ℝ) * (MvPolynomial.eval (Pi.single i 1 + Pi.single j 1) P -
            MvPolynomial.eval (Pi.single i 1) P - MvPolynomial.eval (Pi.single j 1) P + cP)
        MvPolynomial.eval x P =
          (∑ i : Fin s, ∑ j : Fin s, AP i j * x i * x j) + (∑ i : Fin s, bP i * x i) + cP := by
      intro m r hm x
      dsimp only
      -- Every `m` with `m.sum ≤ 2` is either `0`, `single k 1`, `single k 2`, or `single k 1 +
      -- single l 1`!
      have hcases : m = 0 ∨ (∃ k, m = Finsupp.single k 1) ∨
          (∃ k, m = Finsupp.single k 2) ∨
          (∃ k l, k ≠ l ∧ m = Finsupp.single k 1 + Finsupp.single l 1) := by
        by_cases h0 : m = 0
        · exact Or.inl h0
        · obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr h0
          have hmk1 : 1 ≤ m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
          have hmk_le : m k ≤ 2 :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk).trans hm
          by_cases hmk2 : m k = 2
          · right; right; left; refine ⟨k, Finsupp.ext fun j ↦ ?_⟩
            by_cases hjk : j = k
            · subst hjk; simp [hmk2]
            · simp only [Finsupp.single_eq_of_ne hjk]
              by_contra hne
              have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hne
              have hle : m k + m j ≤ m.sum (fun _ n ↦ n) := by
                have := Finset.add_sum_erase m.support (fun i ↦ m i) hk
                have h2 := Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hjk, hj⟩)
                change m k + m j ≤ ∑ i ∈ m.support, m i
                omega
              omega
          · have hmk_eq1 : m k = 1 := by omega
            by_cases hother : (m.support.erase k).Nonempty
            · obtain ⟨l, hl⟩ := hother
              have hlk : l ≠ k := Finset.ne_of_mem_erase hl
              have hml1 : 1 ≤ m l :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hl))
              have hsum2 : m k + m l ≤ 2 := by
                have h1 := Finset.add_sum_erase m.support (fun i ↦ m i) hk
                have h2 := Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hl
                have hm' : ∑ i ∈ m.support, m i ≤ 2 := hm
                omega
              have hml_eq1 : m l = 1 := by omega
              right; right; right; refine ⟨k, l, hlk.symm, Finsupp.ext fun j ↦ ?_⟩
              by_cases hjk : j = k
              · subst hjk; simp [Finsupp.single_eq_of_ne hlk.symm, hmk_eq1]
              · by_cases hjl : j = l
                · subst hjl; simp [Finsupp.single_eq_of_ne hlk, hml_eq1]
                · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hjk,
                    Finsupp.single_eq_of_ne hjl, add_zero]
                  by_contra hne
                  have hj : j ∈ (m.support.erase k).erase l :=
                    Finset.mem_erase.mpr ⟨hjl, Finset.mem_erase.mpr ⟨hjk,
                      Finsupp.mem_support_iff.mpr hne⟩⟩
                  have h1 := Finset.add_sum_erase m.support (fun i ↦ m i) hk
                  have h2 := Finset.add_sum_erase (m.support.erase k) (fun i ↦ m i) hl
                  have h3 := Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hj
                  have hmj1 : 1 ≤ m j := Nat.pos_of_ne_zero hne
                  have hm' : ∑ i ∈ m.support, m i ≤ 2 := hm
                  omega
            · right; left; refine ⟨k, Finsupp.ext fun j ↦ ?_⟩
              by_cases hjk : j = k
              · subst hjk; simp [hmk_eq1]
              · simp only [Finsupp.single_eq_of_ne hjk]
                by_contra hne
                exact hother ⟨j, Finset.mem_erase.mpr ⟨hjk, Finsupp.mem_support_iff.mpr hne⟩⟩
      rcases hcases with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, l, hkl, rfl⟩
      · simp [MvPolynomial.monomial_zero']
      · have heval1 : ∀ y : Fin s → ℝ,
            MvPolynomial.eval y (MvPolynomial.monomial (Finsupp.single k 1) r) = r * y k :=
              fun y ↦ by
          rw [MvPolynomial.eval_monomial]
          simp [Finsupp.prod_single_index]
        have hpd1 : ∀ i : Fin s, MvPolynomial.eval 0 (MvPolynomial.pderiv i
            (MvPolynomial.monomial (Finsupp.single k 1) r)) = if i = k then r else 0 := by
          intro i
          rw [MvPolynomial.pderiv_monomial]
          by_cases hik : i = k
          · subst hik; simp
          · simp [Finsupp.single_eq_of_ne hik, hik]
        simp only [heval1, hpd1, Pi.zero_apply, mul_zero, add_zero, Pi.add_apply, Pi.single_apply]
        have hA0 : ∀ i j : Fin s,
            (1 / 2 : ℝ) * (r * ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) -
              r * (if k = i then 1 else 0) - r * (if k = j then 1 else 0)) * x i * x j = 0 := by
          intro i j; ring
        simp only [hA0, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro h; exact absurd (Finset.mem_univ k) h
      · have heval2 : ∀ y : Fin s → ℝ,
            MvPolynomial.eval y (MvPolynomial.monomial (Finsupp.single k 2) r) =
              r * y k ^ 2 := fun y ↦ by
          rw [MvPolynomial.eval_monomial]
          simp [Finsupp.prod_single_index]
        have hpd0 : ∀ i : Fin s, MvPolynomial.eval 0 (MvPolynomial.pderiv i
            (MvPolynomial.monomial (Finsupp.single k 2) r)) = 0 := by
          intro i
          rw [MvPolynomial.pderiv_monomial]
          by_cases hik : i = k
          · subst hik
            have hsub : Finsupp.single i 2 - Finsupp.single i 1 = Finsupp.single i 1 := by
              ext j; by_cases hj : j = i <;> simp [hj]
            rw [hsub, MvPolynomial.eval_monomial]
            simp [Finsupp.prod_single_index]
          · simp [Finsupp.single_eq_of_ne hik]
        simp only [heval2, hpd0, zero_mul, Finset.sum_const_zero, add_zero,
          Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Pi.add_apply, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single k]
          · simp; ring
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro h; exact absurd (Finset.mem_univ k) h
        · intro i _ hik
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [Ne.symm hik]
        · intro h; exact absurd (Finset.mem_univ k) h
      · have hprod : ∀ y : Fin s → ℝ,
            MvPolynomial.eval y
              (MvPolynomial.monomial (Finsupp.single k 1 + Finsupp.single l 1) r) =
              r * (y k * y l) := by
          intro y
          rw [MvPolynomial.eval_monomial,
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        have hpd0 : ∀ i : Fin s, MvPolynomial.eval 0 (MvPolynomial.pderiv i
            (MvPolynomial.monomial (Finsupp.single k 1 + Finsupp.single l 1) r)) = 0 := by
          intro i
          rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
          by_cases hik : i = k
          · subst hik
            have hsub : (Finsupp.single i 1 + Finsupp.single l 1) - Finsupp.single i 1 =
                Finsupp.single l 1 := by
              ext j; by_cases hji : j = i <;> by_cases hjl : j = l <;>
                simp [hji, hjl, hkl]
            rw [hsub]; simp [Finsupp.prod_single_index]
          · by_cases hil : i = l
            · subst hil
              have hsub : (Finsupp.single k 1 + Finsupp.single i 1) - Finsupp.single i 1 =
                  Finsupp.single k 1 := by
                ext j; by_cases hjk : j = k <;> by_cases hji : j = i <;>
                  simp [hjk, hji, hkl]
              rw [hsub]; simp [Finsupp.prod_single_index]
            · simp [Finsupp.single_eq_of_ne hik, Finsupp.single_eq_of_ne hil]
        simp only [hpd0, zero_mul, Finset.sum_const_zero, add_zero, hprod, Pi.zero_apply,
          mul_zero, Pi.add_apply, Pi.single_apply]
        have hterm : ∀ i j : Fin s,
            (1 / 2 : ℝ) * (r * (((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) *
              ((if l = i then 1 else 0) + (if l = j then 1 else 0))) -
              r * ((if k = i then 1 else 0) * (if l = i then 1 else 0)) -
              r * ((if k = j then 1 else 0) * (if l = j then 1 else 0))) * x i * x j =
            if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 / 2 : ℝ) * r * x k * x l else 0 := by
          intro i j
          simp only [eq_comm (a := k), eq_comm (a := l)]
          by_cases hik : i = k <;> by_cases hjl : j = l <;>
            by_cases hil : i = l <;> by_cases hjk : j = k
          all_goals first | (simp_all; done) | (simp_all; ring)
        simp only [hterm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase k).erase l, ∑ j : Fin s,
            (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 / 2 : ℝ) * r * x k * x l else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
            have h1 := Finset.ne_of_mem_erase hi
            have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [h1, h2]
        rw [hrest, add_zero, Finset.sum_eq_single l, Finset.sum_eq_single k]
        · simp [hkl, Ne.symm hkl]; ring
        · intro j _ hjk; simp [hjk, Ne.symm hkl]
        · intro h; exact absurd (Finset.mem_univ k) h
        · intro j _ hjl; simp [hjl, hkl]
        · intro h; exact absurd (Finset.mem_univ l) h
    -- Sum `hmon` over `m ∈ Q.support`!
    intro x
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    have hsum_m : ∀ m ∈ Q.support, m.sum (fun _ n ↦ n) ≤ 2 := fun m hm ↦
      (Finset.le_sup (f := fun s ↦ s.sum fun _ n ↦ n) hm).trans hdeg
    have h1 := Finset.sum_congr rfl fun m hm ↦ hmon m (Q.coeff m) (hsum_m m hm) x
    rw [h1]
    simp only [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · have hA_sum : ∀ i j : Fin s,
          A i j = ∑ m ∈ Q.support, (1 / 2 : ℝ) *
            (MvPolynomial.eval (Pi.single i 1 + Pi.single j 1)
                (MvPolynomial.monomial m (Q.coeff m)) -
             MvPolynomial.eval (Pi.single i 1) (MvPolynomial.monomial m (Q.coeff m)) -
             MvPolynomial.eval (Pi.single j 1) (MvPolynomial.monomial m (Q.coeff m)) +
             MvPolynomial.eval 0 (MvPolynomial.monomial m (Q.coeff m))) := by
        intro i j
        dsimp only [A, c]
        conv_lhs => rw [Q.as_sum]
        simp only [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      simp only [hA_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    · simp only [b]
      conv_rhs => rw [Q.as_sum]
      simp only [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    · simp only [c]
      conv_rhs => rw [Q.as_sum]
      rw [map_sum]
  -- Diagonalize the symmetric linear operator `T` associated with `A` on `EuclideanSpace ℝ (Fin
  -- s)`!
  let T : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin s) ℝ).symm fun i ↦ ∑ j : Fin s, A i j * v j
      map_add' := fun u v ↦ by
        ext i
        change ∑ j : Fin s, A i j * (u j + v j) =
          (∑ j : Fin s, A i j * u j) + ∑ j : Fin s, A i j * v j
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext i
        change ∑ j : Fin s, A i j * (r * v j) = r * ∑ j : Fin s, A i j * v j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hT_apply : ∀ (v : EuclideanSpace ℝ (Fin s)) (i : Fin s),
      T v i = ∑ j : Fin s, A i j * v j := fun _ _ ↦ rfl
  have hA_symm : ∀ i j : Fin s, A i j = A j i := fun i j ↦ by
    dsimp only [A]
    have hcomm : (Pi.single i 1 + Pi.single j 1 : Fin s → ℝ) = Pi.single j 1 + Pi.single i 1 :=
      add_comm _ _
    rw [hcomm]; ring
  have hT_symm : T.IsSymmetric := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change ∑ i : Fin s, v i * T u i = ∑ i : Fin s, T v i * u i
    simp only [hT_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA_symm i j]; ring
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) = s := finrank_euclideanSpace_fin
  let ob := hT_symm.eigenvectorBasis hfinrank
  let lam : Fin s → ℝ := hT_symm.eigenvalues hfinrank
  -- Orthogonal coordinate change `eOrth : (Fin s → ℝ) ≃ₜ (Fin s → ℝ)` sending `z ↦ ob.repr.symm z`!
  let toE : (Fin s → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin s) :=
    (EuclideanSpace.equiv (Fin s) ℝ).symm.toContinuousLinearEquiv
  let eOrth : (Fin s → ℝ) ≃ₜ (Fin s → ℝ) :=
    (toE.trans (ob.repr.toContinuousLinearEquiv.symm.trans toE.symm)).toHomeomorph
  let bE : EuclideanSpace ℝ (Fin s) := toE b
  let beta : Fin s → ℝ := fun k ↦ (ob.repr bE) k
  let f : (Fin s → ℝ) → ℝ := fun z ↦
    (∑ k : Fin s, lam k * (z k) ^ 2) + (∑ k : Fin s, beta k * z k) + c
  have hQ_orth : ∀ z : Fin s → ℝ, MvPolynomial.eval (eOrth z) Q = f z := by
    intro z
    let v : EuclideanSpace ℝ (Fin s) := ob.repr.symm (toE z)
    have hev : eOrth z = fun i ↦ v i := rfl
    rw [hQ_decomp, hev]
    have hquad : (∑ i : Fin s, ∑ j : Fin s, A i j * v i * v j) =
        @inner ℝ _ _ (T v) v := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      change ∑ i : Fin s, ∑ j : Fin s, A i j * v i * v j = ∑ i : Fin s, v i * T v i
      simp only [hT_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hquad2 : @inner ℝ _ _ (T v) v = ∑ k : Fin s, lam k * (z k) ^ 2 := by
      rw [← ob.repr.inner_map_map (T v) v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hT_symm.eigenvectorBasis_apply_self_apply hfinrank v k]
      have hvk : (ob.repr v) k = z k := by simp [v, toE]
      rw [hvk]
      dsimp only [lam]
      simp [RCLike.ofReal_real_eq_id]
      ring
    have hlin_eq : (∑ i : Fin s, b i * v i) = ∑ k : Fin s, beta k * z k := by
      have h1 : (∑ i : Fin s, b i * v i) = @inner ℝ _ _ v bE := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        have hbE : ∀ i, bE i = b i := fun _ ↦ rfl
        change ∑ i : Fin s, b i * v i = ∑ i : Fin s, bE i * v i
        simp only [hbE]
      rw [h1, ← ob.repr.inner_map_map v bE, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hvk : (ob.repr v) k = z k := by simp [v, toE]
      rw [hvk]
    rw [hquad, hquad2, hlin_eq]
  -- Count components of `{Q > 0}`, `{Q = 0}`, `{Q < 0}` via `eOrth`.
  have hhomeo : ∀ (P : ℝ → Prop),
      (connectedComponentIn {x | P (MvPolynomial.eval x Q)} ''
        {x | P (MvPolynomial.eval x Q)}).ncard =
      (connectedComponentIn {z | P (f z)} '' {z | P (f z)}).ncard :=
    ncard_components_homeomorph_eq eOrth hQ_orth
  obtain ⟨hpos_le, hzero_le⟩ := diagonal_quadratic_components_le_two lam beta c
  have hneg_le : (connectedComponentIn {z | f z < 0} '' {z | f z < 0}).ncard ≤ 2 := by
    have h := (diagonal_quadratic_components_le_two (fun k ↦ -lam k) (fun k ↦ -beta k) (-c)).1
    have heq : {z : Fin s → ℝ |
        0 < (∑ k, (-lam k) * (z k) ^ 2) + (∑ k, (-beta k) * z k) + (-c)} = {z | f z < 0} := by
      ext z; simp only [mem_ofPred_eq, f, neg_mul, Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith
    rwa [heq] at h
  have hsub : signConditionComponents (fun _ : Fin 1 ↦ Q) ⊆
      (connectedComponentIn {x | 0 < MvPolynomial.eval x Q} '' {x | 0 < MvPolynomial.eval x Q}) ∪
      ((connectedComponentIn {x | MvPolynomial.eval x Q = 0} '' {x | MvPolynomial.eval x Q = 0}) ∪
      (connectedComponentIn {x | MvPolynomial.eval x Q < 0} '' {x | MvPolynomial.eval x Q < 0}))
        := by
    intro D hD
    rw [mem_signConditionComponents_iff] at hD
    obtain ⟨x, rfl⟩ := hD
    have hS_pos : signConditionSet (fun _ : Fin 1 ↦ Q) (fun _ ↦ 1) =
        {y | 0 < MvPolynomial.eval y Q} := by
      ext y
      simp only [mem_signConditionSet_iff, polySignVector_apply, funext_iff,
        Fin.forall_fin_one, Set.mem_ofPred_eq]
      rcases lt_trichotomy (MvPolynomial.eval y Q) 0 with h | h | h
      · simp [sign_neg h, not_lt.mpr h.le]
      · simp [h]
      · simp [sign_pos h, h]
    have hS_zero : signConditionSet (fun _ : Fin 1 ↦ Q) (fun _ ↦ 0) =
        {y | MvPolynomial.eval y Q = 0} := by
      ext y
      simp [mem_signConditionSet_iff, polySignVector_apply, funext_iff, sign_eq_zero_iff]
    have hS_neg : signConditionSet (fun _ : Fin 1 ↦ Q) (fun _ ↦ -1) =
        {y | MvPolynomial.eval y Q < 0} := by
      ext y
      simp only [mem_signConditionSet_iff, polySignVector_apply, funext_iff,
        Fin.forall_fin_one, Set.mem_ofPred_eq]
      rcases lt_trichotomy (MvPolynomial.eval y Q) 0 with h | h | h
      · simp [sign_neg h, h]
      · simp [h]
      · simp [sign_pos h, not_lt.mpr h.le]
    rcases lt_trichotomy (MvPolynomial.eval x Q) 0 with hlt | heq | hgt
    · right; right
      have hps : polySignVector (fun _ : Fin 1 ↦ Q) x = fun _ ↦ -1 :=
        funext fun _ ↦ by rw [polySignVector_apply]; exact sign_neg hlt
      rw [hps, hS_neg]; exact ⟨x, hlt, rfl⟩
    · right; left
      have hps : polySignVector (fun _ : Fin 1 ↦ Q) x = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [polySignVector_apply, heq]
      rw [hps, hS_zero]; exact ⟨x, heq, rfl⟩
    · left
      have hps : polySignVector (fun _ : Fin 1 ↦ Q) x = fun _ ↦ 1 :=
        funext fun _ ↦ by rw [polySignVector_apply]; exact sign_pos hgt
      rw [hps, hS_pos]; exact ⟨x, hgt, rfl⟩
  have hfin_pos : (connectedComponentIn {x | 0 < MvPolynomial.eval x Q} ''
      {x | 0 < MvPolynomial.eval x Q}).Finite :=
    (by simpa using TauCeti.isSemialgebraic_eval_lt 0 Q :
      TauCeti.IsSemialgebraic {x | 0 < MvPolynomial.eval x Q}).finite_image_connectedComponentIn
  have hfin_zero : (connectedComponentIn {x | MvPolynomial.eval x Q = 0} ''
      {x | MvPolynomial.eval x Q = 0}).Finite :=
    (by simpa using TauCeti.isSemialgebraic_eval_eq Q 0 :
      TauCeti.IsSemialgebraic {x | MvPolynomial.eval x Q = 0}).finite_image_connectedComponentIn
  have hfin_neg : (connectedComponentIn {x | MvPolynomial.eval x Q < 0} ''
      {x | MvPolynomial.eval x Q < 0}).Finite :=
    (TauCeti.isSemialgebraic_eval_neg Q).finite_image_connectedComponentIn
  calc (signConditionComponents (fun _ : Fin 1 ↦ Q)).ncard
      ≤ ((connectedComponentIn {x | 0 < MvPolynomial.eval x Q} ''
            {x | 0 < MvPolynomial.eval x Q}) ∪
          ((connectedComponentIn {x | MvPolynomial.eval x Q = 0} ''
            {x | MvPolynomial.eval x Q = 0}) ∪
          (connectedComponentIn {x | MvPolynomial.eval x Q < 0} ''
            {x | MvPolynomial.eval x Q < 0}))).ncard :=
        Set.ncard_le_ncard hsub (hfin_pos.union (hfin_zero.union hfin_neg))
    _ ≤ (connectedComponentIn {x | 0 < MvPolynomial.eval x Q} ''
          {x | 0 < MvPolynomial.eval x Q}).ncard +
        ((connectedComponentIn {x | MvPolynomial.eval x Q = 0} ''
          {x | MvPolynomial.eval x Q = 0}).ncard +
        (connectedComponentIn {x | MvPolynomial.eval x Q < 0} ''
          {x | MvPolynomial.eval x Q < 0}).ncard) :=
        (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ 2 + (2 + 2) := by
        rw [hhomeo (fun t ↦ 0 < t), hhomeo (fun t ↦ t = 0), hhomeo (fun t ↦ t < 0)]
        change (connectedComponentIn {z | 0 < f z} '' {z | 0 < f z}).ncard ≤ 2 at hpos_le
        change (connectedComponentIn {z | f z = 0} '' {z | f z = 0}).ncard ≤ 2 at hzero_le
        omega
    _ = 6 := rfl


end Papers.arxiv_2401_05841
