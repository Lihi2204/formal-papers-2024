module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.BarycenterVariations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Bump-Test Localization and Critical-Point Sufficiency for MFC Barycenters

Formalizes `C¹` compactly supported bump functions, fundamental-lemma vanishing criteria for
spacetime and slice box integrals, normal-trace vanishing from divergence tests on faces, and the
sufficiency direction of Proposition 2.1 (`arXiv:2404.01586v1`, Section 2.4): any `C¹` positive
solution of `IsMFCBarycenterSolutionBox` is a first-order critical point of `mfcLagrangianBox`.
All declarations depend only on standard Lean axioms.

## Main declarations

* `bump1D`, `contDiff_bump1D`, `bump1D_nonneg`, `bump1D_pos`, `bump1D_eq_zero_of_not_mem`: `C¹`
  compactly supported 1D quartic bump function on `[α, β]`.
* `eq_zero_of_spacetimeBoxIntegral_bump_eq_zero`, `eq_zero_of_sliceBoxPairing_bump_eq_zero`,
  `face_eq_zero_of_div_bump`: fundamental-lemma localization in spacetime, spatial slices, and
  box boundary faces.
* `deriv_mfcLagrangianBox_eq_zero_of_solution`,
  `isLagrangianCriticalPointBox_of_isMFCBarycenterSolutionBox`: vanishing of the first variation
  and `C¹` critical-point sufficiency of `IsMFCBarycenterSolutionBox`.

## Source correspondence

* `arXiv:2404.01586v1`, Section 2.4, Proposition 2.1 (`\label{prop21}`, sufficiency direction):
  `deriv_mfcLagrangianBox_eq_zero_of_solution`,
  `isLagrangianCriticalPointBox_of_isMFCBarycenterSolutionBox`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

private theorem cont_uncurry_dt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ g s x) t) =
      fun p : ℝ × F ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := by
    ext ⟨t, x⟩
    exact (((hg.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
  exact heq ▸ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuousOn_deriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (deriv f) U :=
  (hf.derivWithin hU.uniqueDiffOn (m := 0) (by norm_num)).continuousOn.congr
    fun _ hx ↦ (derivWithin_of_isOpen hU hx).symm

/-- Quartic `C¹` compactly supported 1D bump function supported on `[α, β]`. -/
def bump1D (α β s : ℝ) : ℝ :=
  if s ∈ Set.Icc α β then ((s - α) * (β - s)) ^ 2 else 0

/-- The quartic 1D bump function `bump1D α β` is globally `C¹` on `ℝ`. -/
lemma contDiff_bump1D (α β : ℝ) : ContDiff ℝ 1 (bump1D α β) := by
  let p (s : ℝ) : ℝ := ((s - α) * (β - s)) ^ 2
  let p' (s : ℝ) : ℝ := 2 * ((s - α) * (β - s)) * (α + β - 2 * s)
  have hp_d (s : ℝ) : HasDerivAt p (p' s) s := by
    have hq : HasDerivAt (fun r ↦ (r - α) * (β - r)) (α + β - 2 * s) s := by
      refine (((hasDerivAt_id s).sub_const α).mul
        ((hasDerivAt_const s β).sub (hasDerivAt_id s))).congr_deriv ?_
      simp only [id_eq, Pi.sub_apply]; ring
    refine (hq.pow 2).congr_deriv ?_; simp only [p']; ring
  by_cases hαβ : α ≤ β
  · have hb_d (s : ℝ) : HasDerivAt (bump1D α β)
        (if s ∈ Set.Icc α β then p' s else 0) s := by
      rcases lt_trichotomy s α with hs_lt | hs_eq | hs_gt
      · have hne : s ∉ Set.Icc α β := fun h ↦ absurd h.1 (not_le_of_gt hs_lt)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact (hasDerivAt_const s 0).congr_of_eventuallyEq (Filter.eventually_of_mem
          (Iio_mem_nhds hs_lt) fun r hr ↦ by simp [bump1D, show r ∉ Set.Icc α β from
            fun h ↦ absurd h.1 (not_le_of_gt hr)])
      · have hp'0 : p' s = 0 := by simp [p', hs_eq]
        have hs_mem : s ∈ Set.Icc α β := by rw [hs_eq]; exact Set.left_mem_Icc.mpr hαβ
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h, hp'0]
        have hL : HasDerivWithinAt (bump1D α β) 0 (Set.Iic s) s :=
          (hasDerivWithinAt_const s _ 0).congr (fun r hr ↦ by
            by_cases h : r = s
            · simp [bump1D, h, hs_eq, hαβ]
            · have hr' : r ∉ Set.Icc α β := fun hmem ↦ h (le_antisymm hr (hs_eq ▸ hmem.1))
              simp [bump1D, hr'])
            (by simp [bump1D, hs_eq, hαβ])
        have hR : HasDerivWithinAt (bump1D α β) 0 (Set.Ici s) s := by
          have h1 : HasDerivWithinAt p 0 (Set.Icc s β) s := by
            simpa [hp'0] using (hp_d s).hasDerivWithinAt
          rcases hαβ.eq_or_lt with h_ab | hlt
          · exact (hasDerivWithinAt_const s _ 0).congr (fun r hr ↦ by
              by_cases h : r = s
              · simp [bump1D, h, hs_eq, h_ab]
              · have hr' : r ∉ Set.Icc α β := fun hmem ↦
                  h (le_antisymm (hs_eq ▸ h_ab ▸ hmem.2) hr)
                simp [bump1D, hr'])
              (by simp [bump1D, hs_eq, h_ab])
          · have hlt' : s < β := hs_eq ▸ hlt
            have hmem : Set.Icc s β ∈ 𝓝[Set.Ici s] s :=
              Filter.mem_of_superset (Ico_mem_nhdsGE hlt') Set.Ico_subset_Icc_self
            exact (h1.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
              (Filter.eventually_of_mem hmem fun r hr ↦ by
                have hmem' : r ∈ Set.Icc α β := ⟨hs_eq ▸ hr.1, hr.2⟩
                simp [bump1D, hmem', p])
              (by simp [bump1D, hs_eq, hlt.le, p])
        exact (hL.union hR).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
      · rcases lt_trichotomy s β with hs_lt2 | hs_eq2 | hs_gt2
        · have hmem : Set.Icc α β ∈ 𝓝 s := Icc_mem_nhds hs_gt hs_lt2
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs_gt.le, hs_lt2.le⟩ h]
          exact (hp_d s).congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun r hr ↦ by
            simp [bump1D, hr, p])
        · have hp'0 : p' s = 0 := by simp [p', hs_eq2]
          have hs_mem : s ∈ Set.Icc α β := by rw [hs_eq2]; exact Set.right_mem_Icc.mpr hαβ
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h, hp'0]
          have hR : HasDerivWithinAt (bump1D α β) 0 (Set.Ici s) s :=
            (hasDerivWithinAt_const s _ 0).congr (fun r hr ↦ by
              by_cases h : r = s
              · simp [bump1D, h, hs_eq2, hαβ]
              · have hr' : r ∉ Set.Icc α β := fun hmem ↦ h (le_antisymm (hs_eq2 ▸ hmem.2) hr)
                simp [bump1D, hr'])
              (by simp [bump1D, hs_eq2, hαβ])
          have hL : HasDerivWithinAt (bump1D α β) 0 (Set.Iic s) s := by
            have h1 : HasDerivWithinAt p 0 (Set.Icc α s) s := by
              simpa [hp'0] using (hp_d s).hasDerivWithinAt
            have hgt' : α < s := hs_gt
            have hmem : Set.Icc α s ∈ 𝓝[Set.Iic s] s :=
              Filter.mem_of_superset (Ioc_mem_nhdsLE hgt') Set.Ioc_subset_Icc_self
            exact (h1.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
              (Filter.eventually_of_mem hmem fun r hr ↦ by
                have hmem' : r ∈ Set.Icc α β := ⟨hr.1, hs_eq2 ▸ hr.2⟩
                simp [bump1D, hmem', p])
              (by simp [bump1D, hs_eq2, hαβ, p])
          exact (hL.union hR).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
        · have hne : s ∉ Set.Icc α β := fun h ↦ absurd h.2 (not_le_of_gt hs_gt2)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          exact (hasDerivAt_const s 0).congr_of_eventuallyEq (Filter.eventually_of_mem
            (Ioi_mem_nhds hs_gt2) fun r hr ↦ by simp [bump1D, show r ∉ Set.Icc α β from
              fun h ↦ absurd h.2 (not_le_of_gt hr)])
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hb_d s).differentiableAt, ?_⟩
    rw [deriv_eq hb_d]
    have hp'_cont : Continuous p' := by fun_prop
    have h1 : ContinuousOn p' (Set.univ ∩ closure {r : ℝ | r ∈ Set.Icc α β}) :=
      hp'_cont.continuousOn
    have h2 : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ))
        (Set.univ ∩ closure {r : ℝ | r ∉ Set.Icc α β}) := continuousOn_const
    refine continuousOn_univ.mp (ContinuousOn.if (p := (· ∈ Set.Icc α β)) ?_ h1 h2)
    intro r hr
    have hfr : r ∈ frontier (Set.Icc α β) := hr.2
    rw [frontier_Icc hαβ] at hfr
    rcases hfr with rfl | rfl <;> simp [p']
  · have hbot : bump1D α β = 0 := by ext s; simp [bump1D, Set.Icc_eq_empty hαβ]
    rw [hbot]; exact contDiff_const

/-- Nonnegativity of `bump1D α β` everywhere on `ℝ`. -/
lemma bump1D_nonneg (α β s : ℝ) : 0 ≤ bump1D α β s := by
  dsimp [bump1D]; split_ifs <;> positivity

/-- Strict positivity of `bump1D α β` on the open interval `(α, β)`. -/
lemma bump1D_pos {α β s : ℝ} (h1 : α < s) (h2 : s < β) : 0 < bump1D α β s := by
  simp only [bump1D, Set.mem_Icc, h1.le, h2.le, and_self, ↓reduceIte]
  exact sq_pos_of_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))

/-- Vanishing of `bump1D α β` outside `[α, β]`. -/
lemma bump1D_eq_zero_of_not_mem {α β s : ℝ} (h : s ∉ Set.Icc α β) : bump1D α β s = 0 := by
  simp [bump1D, h]

/-- Fundamental lemma on spacetime boxes: if a continuous function `g` on `[0, T] × boxDomain a b`
(`0 < T`, `a < b`) integrates to zero against every `C¹` bump function supported inside
`(0, T) × openBoxDomain a b`, then `g` vanishes identically on `[0, T] × boxDomain a b`. -/
lemma eq_zero_of_spacetimeBoxIntegral_bump_eq_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 T ×ˢ boxDomain a b))
    (hint : ∀ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
      (∀ t ∉ Set.Ioo 0 T, ∀ x, ψ t x = 0) → (∀ t, ∀ x ∉ openBoxDomain a b, ψ t x = 0) →
      spacetimeBoxIntegral T a b (fun t x ↦ g t x * ψ t x) = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, g t x = 0 := by
  intro t₀ ht₀ x₀ hx₀; by_contra hne
  let sgn := if 0 < g t₀ x₀ then (1 : ℝ) else -1
  have hsgn_pos : 0 < sgn * g t₀ x₀ := by
    by_cases hp : 0 < g t₀ x₀
    · simp only [sgn, hp, ↓reduceIte, one_mul]
    · have hlt : g t₀ x₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      simp only [sgn, hp, ↓reduceIte]; linarith
  let K := Set.Icc 0 T ×ˢ boxDomain a b; let U := Set.Ioo 0 T ×ˢ openBoxDomain a b
  have hUK : U ⊆ K := Set.prod_mono Set.Ioo_subset_Icc_self (openBoxDomain_subset_boxDomain a b)
  have hsg : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ sgn * g q.1 q.2) K :=
    continuousOn_const.mul hg
  rcases Metric.continuousOn_iff.mp hsg (t₀, x₀) ⟨ht₀, hx₀⟩ (sgn * g t₀ x₀ / 2)
      (half_pos hsgn_pos) with ⟨δ, hδ, hball⟩
  have hcl : (t₀, x₀) ∈ closure U := by rw [closure_openSpacetimeBox hT hab]; exact ⟨ht₀, hx₀⟩
  rcases Metric.mem_closure_iff.mp hcl δ hδ with ⟨⟨t₁, x₁⟩, ⟨ht₁, hx₁⟩, hdist⟩
  have hq_pos : 0 < sgn * g t₁ x₁ := by
    have hb := hball (t₁, x₁) (hUK ⟨ht₁, hx₁⟩) (dist_comm (t₀, x₀) (t₁, x₁) ▸ hdist)
    dsimp only at hb; rw [Real.dist_eq] at hb; linarith [abs_lt.mp hb]
  let W := U ∩ {q | 0 < sgn * g q.1 q.2}
  have hWo : IsOpen W :=
    (hsg.mono hUK).isOpen_inter_preimage (isOpen_Ioo.prod (isOpen_openBoxDomain a b)) isOpen_Ioi
  rcases Metric.isOpen_iff.mp hWo (t₁, x₁) ⟨⟨ht₁, hx₁⟩, hq_pos⟩ with ⟨r, hr, hball_r⟩
  let ηt := min (r / 4) (min (t₁ / 2) ((T - t₁) / 2))
  let ηx (j : Fin d) :=
    min (r / (4 * (Real.sqrt d + 1))) (min ((x₁ j - a j) / 2) ((b j - x₁ j) / 2))
  have hx₁' : ∀ j, x₁ j ∈ Set.Ioo (a j) (b j) := mem_openBoxDomain_iff.mp hx₁
  have hηt : 0 < ηt :=
    lt_min (by positivity) (lt_min (half_pos ht₁.1) (half_pos (sub_pos.mpr ht₁.2)))
  have hηx (j : Fin d) : 0 < ηx j := lt_min (by positivity) (lt_min
    (half_pos (sub_pos.mpr (hx₁' j).1)) (half_pos (sub_pos.mpr (hx₁' j).2)))
  let ψ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    bump1D (t₁ - ηt) (t₁ + ηt) t * ∏ j : Fin d, bump1D (x₁ j - ηx j) (x₁ j + ηx j) (x j)
  have hψ_cd : ContDiff ℝ 1 (Function.uncurry ψ) :=
    ((contDiff_bump1D _ _).comp contDiff_fst).mul (contDiff_prod fun j _ ↦
      (contDiff_bump1D _ _).comp ((EuclideanSpace.proj j :
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  have hψ_t0 : ∀ t ∉ Set.Ioo 0 T, ∀ x, ψ t x = 0 := fun t ht x ↦ by
    have hη_l : ηt ≤ t₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_r : ηt ≤ (T - t₁) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hnot : t ∉ Set.Icc (t₁ - ηt) (t₁ + ηt) := fun h ↦ ht
      ⟨by linarith [h.1, hη_l, ht₁.1], by linarith [h.2, hη_r, ht₁.2]⟩
    simp [ψ, bump1D_eq_zero_of_not_mem hnot]
  have hψ_x0 : ∀ t, ∀ x ∉ openBoxDomain a b, ψ t x = 0 := fun t x hx ↦ by
    rw [mem_openBoxDomain_iff, not_forall] at hx; rcases hx with ⟨j, hj⟩
    have hη_l : ηx j ≤ (x₁ j - a j) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_r : ηx j ≤ (b j - x₁ j) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hnot : x j ∉ Set.Icc (x₁ j - ηx j) (x₁ j + ηx j) := fun h ↦ hj
      ⟨by linarith [h.1, hη_l, (hx₁' j).1], by linarith [h.2, hη_r, (hx₁' j).2]⟩
    have hprod0 : (∏ k : Fin d, bump1D (x₁ k - ηx k) (x₁ k + ηx k) (x k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (bump1D_eq_zero_of_not_mem hnot)
    simp [ψ, hprod0]
  have hψ_nn (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ψ t x :=
    mul_nonneg (bump1D_nonneg _ _ t) (Finset.prod_nonneg fun j _ ↦ bump1D_nonneg _ _ (x j))
  have hψ_pos : 0 < ψ t₁ x₁ := mul_pos (bump1D_pos (by linarith) (by linarith))
    (Finset.prod_pos fun j _ ↦ bump1D_pos (by linarith [hηx j]) (by linarith [hηx j]))
  have hsupp_pos : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 ≤ sgn * (g t x * ψ t x) := by
    intro t _ x _
    by_cases hmem : t ∈ Set.Icc (t₁ - ηt) (t₁ + ηt) ∧ ∀ j, x j ∈ Set.Icc (x₁ j - ηx j) (x₁ j + ηx j)
    · have hdist_t : dist t t₁ < r := by
        have hη_le : ηt ≤ r / 4 := min_le_left _ _
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (b := ηt)
          (abs_le.mpr ⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩) (by linarith [hη_le, hr])
      have hdist_x : dist x x₁ < r := by
        rw [EuclideanSpace.dist_eq]
        have hsq : ∑ j : Fin d, dist (x j) (x₁ j) ^ 2 ≤
            (d : ℝ) * (r / (4 * (Real.sqrt d + 1))) ^ 2 := by
          calc ∑ j : Fin d, dist (x j) (x₁ j) ^ 2 ≤
                ∑ _ : Fin d, (r / (4 * (Real.sqrt d + 1))) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                have hη_le : ηx j ≤ r / (4 * (Real.sqrt d + 1)) := min_le_left _ _
                rw [Real.dist_eq, sq_abs]
                refine sq_le_sq' ?_ ?_ <;> linarith [(hmem.2 j).1, (hmem.2 j).2, hη_le]
            _ = _ := by simp
        calc √(∑ j, dist (x j) (x₁ j) ^ 2) ≤ √((d : ℝ) * (r / (4 * (Real.sqrt d + 1))) ^ 2) :=
              Real.sqrt_le_sqrt hsq
          _ = √d * (r / (4 * (Real.sqrt d + 1))) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
          _ < r := by
              have hr4 : r / (4 * (√d + 1)) * (√d + 1) = r / 4 := by
                have hne : √d + 1 ≠ 0 := by positivity
                field_simp
              nlinarith [Real.sqrt_nonneg d, hr]
      have hg_pos : 0 < sgn * g t x := (hball_r (show (t, x) ∈ Metric.ball (t₁, x₁) r from
        by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hdist_t, hdist_x⟩)).2
      rw [← mul_assoc]; exact mul_nonneg hg_pos.le (hψ_nn t x)
    · have h0 : ψ t x = 0 := by
        rw [not_and_or, not_forall] at hmem
        rcases hmem with ht | ⟨j, hj⟩
        · simp [ψ, bump1D_eq_zero_of_not_mem ht]
        · have hprod0 : (∏ k : Fin d, bump1D (x₁ k - ηx k) (x₁ k + ηx k) (x k)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (bump1D_eq_zero_of_not_mem hj)
          simp [ψ, hprod0]
      simp [h0]
  have hcg : ContinuousOn (Function.uncurry fun t x ↦ sgn * (g t x * ψ t x)) K :=
    (continuousOn_const.mul (hg.mul hψ_cd.continuous.continuousOn)).congr fun _ _ ↦ rfl
  have hpos_int := spacetimeBoxIntegral_pos_of_pos_at hT hab hcg hsupp_pos
    (Set.Ioo_subset_Icc_self ht₁) (openBoxDomain_subset_boxDomain a b hx₁)
    (by rw [← mul_assoc]; exact mul_pos hq_pos hψ_pos)
  have h0 : spacetimeBoxIntegral T a b (fun t x ↦ sgn * (g t x * ψ t x)) = 0 := by
    rw [spacetimeBoxIntegral_const_mul, hint ψ hψ_cd hψ_t0 hψ_x0, mul_zero]
  exact hpos_int.ne' h0

/-- Fundamental lemma on spatial slices: if a continuous function `g` on `boxDomain a b` (`a < b`)
has zero `sliceBoxPairing` against every `C¹` bump function supported in `openBoxDomain a b`, then
`g` vanishes identically on `boxDomain a b`. -/
lemma eq_zero_of_sliceBoxPairing_bump_eq_zero {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (boxDomain a b))
    (hint : ∀ χ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 χ →
      (∀ x ∉ openBoxDomain a b, χ x = 0) → sliceBoxPairing a b g χ = 0) :
    ∀ x ∈ boxDomain a b, g x = 0 := by
  intro x₀ hx₀
  have h0 := eq_zero_of_spacetimeBoxIntegral_bump_eq_zero (T := 1) zero_lt_one hab
    (g := fun _ x ↦ g x) (hg.comp continuousOn_snd fun _ h ↦ h.2) (fun ψ hψ ht0 hx0 ↦ by
      rw [spacetimeBoxIntegral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
      simpa only [sliceBoxPairing_def] using hint (ψ t) (hψ.comp
        ((contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).prodMk
          contDiff_id)) (hx0 t))
  exact h0 0 ⟨le_rfl, zero_le_one⟩ x₀ hx₀

/-- Boundary-face vanishing lemma: if the spacetime divergence integral
`∫_0^T ∫_{boxDomain a b} div(ψ t · m t)` vanishes for every `C¹` test function `ψ` vanishing for
`t ∉ (0, T)`, then `m t x j₀ = 0` along the face `x j₀ = c` (`c = a j₀` or `c = b j₀`). -/
lemma face_eq_zero_of_div_bump {d : ℕ} {T : ℝ} (hT : 0 < T) {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) (j₀ : Fin d) (c : ℝ) (hc : c = a j₀ ∨ c = b j₀)
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hint : ∀ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
      (∀ t ∉ Set.Ioo 0 T, ∀ x, ψ t x = 0) →
      (∫ t in Set.Icc 0 T, ∫ x in boxDomain a b, euclidDiv (fun y ↦ ψ t y • m t y) x) = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, x j₀ = c → m t x j₀ = 0 := by
  cases d with
  | zero => exact j₀.elim0
  | succ n =>
    intro t₀ ht₀ x₀ hx₀ hx₀_eq
    by_contra hne
    let g_face (p : ℝ × (Fin n → ℝ)) : ℝ := m p.1 (WithLp.toLp 2 (j₀.insertNth c p.2)) j₀
    let K_face : Set (ℝ × (Fin n → ℝ)) :=
      Set.Icc 0 T ×ˢ Set.Icc (a ∘ j₀.succAbove) (b ∘ j₀.succAbove)
    let U_face : Set (ℝ × (Fin n → ℝ)) :=
      Set.Ioo 0 T ×ˢ Set.univ.pi fun k ↦ Set.Ioo (a (j₀.succAbove k)) (b (j₀.succAbove k))
    have hK_face : IsCompact K_face := isCompact_Icc.prod isCompact_Icc
    have hU_open : IsOpen U_face :=
      isOpen_Ioo.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    have hcl_face : closure U_face = K_face := by
      rw [closure_prod_eq, closure_Ioo hT.ne, closure_pi_set]
      congr 1; ext y
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, closure_Ioo (hab _).ne, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun h k ↦ ⟨h.1 k, h.2 k⟩⟩
    let y₀ : Fin n → ℝ := fun k ↦ x₀ (j₀.succAbove k)
    have hy₀_mem : y₀ ∈ Set.Icc (a ∘ j₀.succAbove) (b ∘ j₀.succAbove) :=
      ⟨fun k ↦ (mem_boxDomain_iff.mp hx₀ (j₀.succAbove k)).1,
        fun k ↦ (mem_boxDomain_iff.mp hx₀ (j₀.succAbove k)).2⟩
    have hx₀_ins : WithLp.toLp 2 (j₀.insertNth c y₀) = x₀ := by
      ext j; refine j₀.succAboveCases ?_ (fun k ↦ ?_) j
      · simpa using hx₀_eq.symm
      · simp [y₀]
    have h_ins_cont : Continuous (fun y : Fin n → ℝ ↦ j₀.insertNth (α := fun _ ↦ ℝ) c y) := by
      refine continuous_pi fun j ↦ j₀.succAboveCases ?_ (fun k ↦ ?_) j
      · simp only [Fin.insertNth_apply_same]; exact continuous_const
      · simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply k
    have hg_cont : Continuous g_face :=
      (EuclideanSpace.proj j₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.comp
        (hm.continuous.comp (continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp
          (h_ins_cont.comp continuous_snd))))
    let sgn : ℝ := if 0 < g_face (t₀, y₀) then 1 else -1
    have hsgn_pos : 0 < sgn * g_face (t₀, y₀) := by
      have hne_face : g_face (t₀, y₀) ≠ 0 := by dsimp [g_face]; rw [hx₀_ins]; exact hne
      by_cases hp : 0 < g_face (t₀, y₀)
      · simp only [sgn, hp, ↓reduceIte, one_mul]
      · have hlt := lt_of_le_of_ne (not_lt.mp hp) hne_face
        simp only [sgn, hp, ↓reduceIte]; linarith
    have hsg_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ sgn * g_face p) :=
      continuous_const.mul hg_cont
    rcases Metric.continuousOn_iff.mp hsg_cont.continuousOn (t₀, y₀)
      (Set.mem_univ _) (sgn * g_face (t₀, y₀) / 2) (half_pos hsgn_pos) with ⟨δ, hδ, hball⟩
    have hcl_mem : (t₀, y₀) ∈ closure U_face := by rw [hcl_face]; exact ⟨ht₀, hy₀_mem⟩
    rcases Metric.mem_closure_iff.mp hcl_mem δ hδ with ⟨⟨t₁, y₁⟩, ⟨ht₁, hy₁⟩, hdist⟩
    have hq_pos : 0 < sgn * g_face (t₁, y₁) := by
      have hb := hball (t₁, y₁) (Set.mem_univ _) (dist_comm (t₀, y₀) (t₁, y₁) ▸ hdist)
      rw [Real.dist_eq] at hb; linarith [abs_lt.mp hb]
    let W := U_face ∩ {p | 0 < sgn * g_face p}
    have hWo : IsOpen W := hU_open.inter (isOpen_lt continuous_const hsg_cont)
    rcases Metric.isOpen_iff.mp hWo (t₁, y₁) ⟨⟨ht₁, hy₁⟩, hq_pos⟩ with ⟨r, hr, hball_r⟩
    let ηt := min (r / 4) (min (t₁ / 2) ((T - t₁) / 2))
    let ηy (k : Fin n) := min (r / 4) (min ((y₁ k - a (j₀.succAbove k)) / 2)
      ((b (j₀.succAbove k) - y₁ k) / 2))
    have hηt : 0 < ηt :=
      lt_min (by positivity) (lt_min (half_pos ht₁.1) (half_pos (sub_pos.mpr ht₁.2)))
    have hηy (k : Fin n) : 0 < ηy k := lt_min (by positivity) (lt_min
      (half_pos (sub_pos.mpr (hy₁ k trivial).1)) (half_pos (sub_pos.mpr (hy₁ k trivial).2)))
    let φt (t : ℝ) : ℝ := bump1D (t₁ - ηt) (t₁ + ηt) t
    let φy (k : Fin n) (s : ℝ) : ℝ := bump1D (y₁ k - ηy k) (y₁ k + ηy k) s
    let φj (s : ℝ) : ℝ :=
      if c = a j₀ then bump1D (a j₀ - (b j₀ - a j₀)) (b j₀) s
      else bump1D (a j₀) (b j₀ + (b j₀ - a j₀)) s
    let ψ (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
      φt t * φj (x j₀) * ∏ k : Fin n, φy k (x (j₀.succAbove k))
    have hφj_cd : ContDiff ℝ 1 φj := by
      dsimp [φj]; split_ifs <;> exact contDiff_bump1D _ _
    have hψ_cd : ContDiff ℝ 1 (Function.uncurry ψ) :=
      (((contDiff_bump1D _ _).comp contDiff_fst).mul
        (hφj_cd.comp ((EuclideanSpace.proj j₀ :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.comp contDiff_snd))).mul
        (contDiff_prod fun k _ ↦ (contDiff_bump1D _ _).comp
          ((EuclideanSpace.proj (j₀.succAbove k) :
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.comp contDiff_snd))
    have hψ_t0 : ∀ t ∉ Set.Ioo 0 T, ∀ x, ψ t x = 0 := fun t ht x ↦ by
      have hη_l : ηt ≤ t₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_r : ηt ≤ (T - t₁) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hnot : t ∉ Set.Icc (t₁ - ηt) (t₁ + ηt) := fun h ↦ ht
        ⟨by linarith [h.1, hη_l, ht₁.1], by linarith [h.2, hη_r, ht₁.2]⟩
      simp [ψ, φt, bump1D_eq_zero_of_not_mem hnot]
    have hφj_c : 0 < φj c := by
      dsimp [φj]; split_ifs with hca
      · rw [hca]; exact bump1D_pos (by linarith [hab j₀]) (hab j₀)
      · have hcb : c = b j₀ := hc.resolve_left hca
        rw [hcb]; exact bump1D_pos (hab j₀) (by linarith [hab j₀])
    have hφj_other : (c = a j₀ → φj (b j₀) = 0) ∧ (c = b j₀ → φj (a j₀) = 0) := by
      refine ⟨fun hca ↦ ?_, fun hcb ↦ ?_⟩
      · simp [φj, hca, bump1D]
      · have hne_a : c ≠ a j₀ := hcb ▸ (hab j₀).ne'
        simp [φj, hne_a, bump1D]
    have hdiv_t (t : ℝ) : ∫ x in boxDomain a b, euclidDiv (fun y ↦ ψ t y • m t y) x =
        (if c = b j₀ then (1 : ℝ) else -1) *
          ∫ y in Set.Icc (a ∘ j₀.succAbove) (b ∘ j₀.succAbove),
            φt t * φj c * (∏ k : Fin n, φy k (y k)) * g_face (t, y) := by
      let eL := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      have hemb := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
      have hvol := PiLp.volume_preserving_toLp (Fin (n + 1))
      have hpre : (@WithLp.toLp 2 (Fin (n + 1) → ℝ)) ⁻¹' boxDomain a b = Set.Icc a b := by
        ext y; simp [Set.mem_Icc, Pi.le_def, forall_and]
      rw [← hvol.setIntegral_preimage_emb hemb, hpre]
      let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j y ↦ ψ t (eL y) * m t (eL y) j
      let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
        fun j y ↦ (fderiv ℝ (fun z ↦ ψ t z * m t z j) (eL y)).comp eL.toContinuousLinearMap
      have hsum (y : Fin (n + 1) → ℝ) :
          euclidDiv (fun z ↦ ψ t z • m t z) (WithLp.toLp 2 y) =
            ∑ j : Fin (n + 1), f' j y (Pi.single j 1) := by
        rw [euclidDiv_def]; rfl
      simp_rw [hsum]
      have hcd_ψ : ContDiff ℝ 1 (ψ t) :=
        hψ_cd.comp ((contDiff_const :
          ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ t)).prodMk contDiff_id)
      have hcd_m : ContDiff ℝ 1 (m t) :=
        hm.comp ((contDiff_const :
          ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ t)).prodMk contDiff_id)
      have hcd_pm : ContDiff ℝ 1 (fun z ↦ ψ t z • m t z) := hcd_ψ.smul hcd_m
      have hmi : IntegrableOn (euclidDiv (fun z ↦ ψ t z • m t z)) (boxDomain a b) :=
        (continuous_euclidDiv hcd_pm).continuousOn.integrableOn_compact (isCompact_boxDomain a b)
      have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b
        (fun j ↦ (hab j).le) f f' ∅ Set.countable_empty
        (fun j ↦ ((hcd_ψ.continuous.mul ((EuclideanSpace.proj j :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.comp
          hcd_m.continuous)).comp eL.continuous).continuousOn)
        (fun y _ j ↦ ((hcd_ψ.differentiable one_ne_zero (eL y)).mul
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).differentiableAt.comp
            (eL y) (hcd_m.differentiable one_ne_zero (eL y)))).hasFDerivAt.comp y
          eL.hasFDerivAt)
        (by simp_rw [← hsum]; rw [← hpre]
            exact (hvol.integrableOn_comp_preimage hemb).mpr hmi)
      rw [hdiv]
      have hother_face (j : Fin (n + 1)) (hj : j ≠ j₀) (s : ℝ) (hs_bd : s = a j ∨ s = b j) :
          ∫ y in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove), f j (j.insertNth s y) = 0 := by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
        refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
        let x_face : EuclideanSpace ℝ (Fin (n + 1)) :=
          WithLp.toLp 2 (j.insertNth (α := fun _ ↦ ℝ) s y)
        have hval : x_face (j₀.succAbove k) = s := by
          change (j.insertNth (α := fun _ ↦ ℝ) s y) (j₀.succAbove k) = s
          rw [hk, Fin.insertNth_apply_same]
        have hη_l : ηy k ≤ (y₁ k - a (j₀.succAbove k)) / 2 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hη_r : ηy k ≤ (b (j₀.succAbove k) - y₁ k) / 2 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hs_not : s ∉ Set.Icc (y₁ k - ηy k) (y₁ k + ηy k) := by
          rcases hs_bd with rfl | rfl <;> intro hmem
          · have := hk ▸ hmem.1; linarith [(hy₁ k trivial).1, hη_l]
          · have := hk ▸ hmem.2; linarith [(hy₁ k trivial).2, hη_r]
        have hφy0 : φy k (x_face (j₀.succAbove k)) = 0 := by
          rw [hval]; exact bump1D_eq_zero_of_not_mem hs_not
        have hprod0 : (∏ k' : Fin n, φy k' (x_face (j₀.succAbove k'))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hφy0
        change ψ t x_face * m t x_face j = 0
        simp [ψ, hprod0]
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by
          rw [hother_face j hj (b j) (Or.inr rfl), hother_face j hj (a j) (Or.inl rfl), sub_zero])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀)))]
      have hface_eval (s : ℝ) :
          (fun y : Fin n → ℝ ↦ f j₀ (j₀.insertNth s y)) =
            fun y ↦ φt t * φj s * (∏ k : Fin n, φy k (y k)) *
              m t (WithLp.toLp 2 (j₀.insertNth s y)) j₀ := by
        ext y; simp [f, eL, ψ]
      rw [hface_eval (b j₀), hface_eval (a j₀)]
      by_cases hcb : c = b j₀
      · have hfa : φj (a j₀) = 0 := hφj_other.2 hcb
        simp [hcb, hfa, g_face]
      · have hca : c = a j₀ := hc.resolve_right hcb
        have hfb : φj (b j₀) = 0 := hφj_other.1 hca
        simp [hca, hfb, (hab j₀).ne, g_face]
    let σ : ℝ := if c = b j₀ then 1 else -1
    have hσ_sq : σ * (if c = b j₀ then (1 : ℝ) else -1) = 1 := by
      dsimp [σ]; split_ifs <;> norm_num
    let H (t : ℝ) (y : Fin n → ℝ) : ℝ :=
      φt t * φj c * (∏ k : Fin n, φy k (y k)) * (sgn * g_face (t, y))
    have hint_H : ∫ t in Set.Icc 0 T,
        ∫ y in Set.Icc (a ∘ j₀.succAbove) (b ∘ j₀.succAbove), H t y = 0 := by
      have h0 := hint ψ hψ_cd hψ_t0
      have hmul := congrArg (fun z : ℝ ↦ (sgn * σ) * z) h0
      rw [mul_zero, ← integral_const_mul] at hmul
      have heq : (∫ t in Set.Icc 0 T,
          ∫ y in Set.Icc (a ∘ j₀.succAbove) (b ∘ j₀.succAbove), H t y) =
          ∫ t in Set.Icc 0 T,
            (sgn * σ) * ∫ x in boxDomain a b, euclidDiv (fun y ↦ ψ t y • m t y) x := by
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        rw [hdiv_t t, ← mul_assoc, mul_assoc sgn σ, hσ_sq, mul_one, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
        dsimp only [H]; ring
      exact heq.trans hmul
    have hH_cont : Continuous (Function.uncurry H) :=
      (((((contDiff_bump1D _ _).continuous.comp continuous_fst).mul continuous_const).mul
        (continuous_finsetProd Finset.univ fun k _ ↦
          (contDiff_bump1D _ _).continuous.comp
            ((continuous_apply k).comp continuous_snd))).mul hsg_cont)
    have hK_H : ∫ p in K_face, Function.uncurry H p = 0 := by
      have hp : Integrable (Function.uncurry H)
          ((volume.restrict (Set.Icc 0 T)).prod
            (volume.restrict (Set.Icc (a ∘ j₀.succAbove) (b ∘ j₀.succAbove)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hH_cont.continuousOn.integrableOn_compact hK_face
      have hpr := integral_prod (Function.uncurry H) hp
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hpr
      exact hpr.trans hint_H
    have hH_nn : ∀ p ∈ K_face, 0 ≤ Function.uncurry H p := by
      rintro ⟨t, y⟩ _
      by_cases hmem : t ∈ Set.Icc (t₁ - ηt) (t₁ + ηt) ∧
          ∀ k, y k ∈ Set.Icc (y₁ k - ηy k) (y₁ k + ηy k)
      · have hdt : dist t t₁ < r := by
          have hη_le : ηt ≤ r / 4 := min_le_left _ _
          rw [Real.dist_eq]
          exact lt_of_le_of_lt (b := ηt)
            (abs_le.mpr ⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩)
            (by linarith [hη_le, hr])
        have hdy : dist y y₁ < r := by
          rw [dist_pi_lt_iff hr]; intro k
          have hη_le : ηy k ≤ r / 4 := min_le_left _ _
          rw [Real.dist_eq]
          exact lt_of_le_of_lt (b := ηy k)
            (abs_le.mpr ⟨by linarith [(hmem.2 k).1], by linarith [(hmem.2 k).2]⟩)
            (by linarith [hη_le, hr])
        have hg_pos : 0 < sgn * g_face (t, y) := (hball_r (show (t, y) ∈ Metric.ball (t₁, y₁) r
          from by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hdt, hdy⟩)).2
        exact mul_nonneg (mul_nonneg (mul_nonneg (bump1D_nonneg _ _ t) hφj_c.le)
          (Finset.prod_nonneg fun k _ ↦ bump1D_nonneg _ _ (y k))) hg_pos.le
      · have h0 : H t y = 0 := by
          rw [not_and_or, not_forall] at hmem
          rcases hmem with ht | ⟨k, hk⟩
          · simp [H, φt, bump1D_eq_zero_of_not_mem ht]
          · have hprod0 : (∏ k' : Fin n, φy k' (y k')) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) (bump1D_eq_zero_of_not_mem hk)
            simp [H, hprod0]
        simp [Function.uncurry, h0]
    have hH_pos1 : 0 < Function.uncurry H (t₁, y₁) :=
      mul_pos (mul_pos (mul_pos (bump1D_pos (by linarith) (by linarith)) hφj_c)
        (Finset.prod_pos fun k _ ↦ bump1D_pos (by linarith [hηy k]) (by linarith [hηy k]))) hq_pos
    have hUK : U_face ⊆ K_face := Set.prod_mono Set.Ioo_subset_Icc_self fun y hy ↦
      ⟨fun k ↦ (hy k trivial).1.le, fun k ↦ (hy k trivial).2.le⟩
    have hopen_pos : IsOpen (U_face ∩ Function.uncurry H ⁻¹' Set.Ioi 0) :=
      hU_open.inter (isOpen_Ioi.preimage hH_cont)
    have hpos_int : 0 < ∫ p in K_face, Function.uncurry H p := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono hH_nn)
        (hH_cont.continuousOn.integrableOn_compact hK_face)).mpr ?_
      exact (hopen_pos.measure_pos volume ⟨(t₁, y₁), ⟨ht₁, hy₁⟩, hH_pos1⟩).trans_le
        (measure_mono fun p ⟨hpU, hpH⟩ ↦ ⟨hpH.ne', hUK hpU⟩)
    exact hpos_int.ne' hK_H

/-- Vanishing of the first variation of `mfcLagrangianBox` at any positive `C¹` solution
`(ρ, m, s, ϱ, φ)` of `IsMFCBarycenterSolutionBox` along continuous primal perturbations
`(δρ, δm, δs, δϱ)` and `C¹` multiplier perturbations `δφ`. -/
theorem deriv_mfcLagrangianBox_eq_zero_of_solution {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ}
    (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j)
    {V₁ : Fin N → ℝ → ℝ} {V₂ : Fin N → ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ}
    (hV₁ : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Set.Ioi 0))
    (hV₂ : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (V₂ i)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.Ioi 0))
    {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀ : ∀ i, ContinuousOn (ρ₀ i) (boxDomain a b))
    {ρ m s ϱ φ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, Continuous (Function.uncurry (s i)))
    (hϱ : ContinuousOn ϱ (boxDomain a b)) (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hρ_pos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < ρ i t x)
    (hV₁p : ∀ i, ∀ r > 0, 0 < V₁ i r) (hV₂p : ∀ i, ∀ r₁ > 0, ∀ r₂ > 0, 0 < V₂ i r₁ r₂)
    (hsol : IsMFCBarycenterSolutionBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ)
    {δρ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {δm : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δs : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {δϱ : EuclideanSpace ℝ (Fin d) → ℝ}
    {δφ : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hδρ : ∀ i, Continuous (Function.uncurry (δρ i)))
    (hδm : ∀ i, Continuous (Function.uncurry (δm i)))
    (hδs : ∀ i, Continuous (Function.uncurry (δs i)))
    (hδϱ : ContinuousOn δϱ (boxDomain a b))
    (hδφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (δφ i))) :
    HasDerivAt (fun ε : ℝ ↦ mfcLagrangianBox T a b V₁ V₂ F ρ₀
        (ρ + ε • δρ) (m + ε • δm) (s + ε • δs) (ϱ + ε • δϱ) (φ + ε • δφ)) 0 0 := by
  have hvar := hasDerivAt_mfcLagrangianBox_variation hV₁ hV₂ hF hρ₀ hρ hm hs hϱ hφ hρ_pos
    (fun i t ht x hx ↦ hV₁p i _ (hρ_pos i t ht x hx))
    (fun i t ht x hx ↦ hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx))
    hδρ hδm hδs hδϱ hδφ
  refine hvar.congr_deriv ?_
  rcases isMFCBarycenterSolutionBox_iff.mp hsol with ⟨hconst, hpde_hjb, hterm, hbc⟩
  let K := Set.Icc 0 T ×ˢ boxDomain a b
  have hm_eq (i : Fin N) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ boxDomain a b) : m i t x = V₁ i (ρ i t x) • euclidGrad (φ i t) x := by
    have hv : V₁ i (ρ i t x) ≠ 0 := (hV₁p i _ (hρ_pos i t ht x hx)).ne'
    have h1 := congrArg (fun v ↦ V₁ i (ρ i t x) • v) (hconst i t ht x hx).1
    simpa [smul_smul, mul_inv_cancel₀ hv] using h1
  have hs_eq (i : Fin N) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ boxDomain a b) :
      s i t x = V₂ i (ρ i t x) (ρ (cycNext i) t x) * cycDiff (fun j ↦ φ j t x) i := by
    have hv : V₂ i (ρ i t x) (ρ (cycNext i) t x) ≠ 0 :=
      (hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx)).ne'
    exact ((div_eq_iff hv).mp (hconst i t ht x hx).2).trans (mul_comm _ _)
  have hterm1 (i : Fin N) :
      (spacetimeBoxIntegral T a b fun t x ↦
        ⟪(V₁ i (ρ i t x))⁻¹ • m i t x - euclidGrad (φ i t) x, δm i t x⟫_ℝ +
          (s i t x / V₂ i (ρ i t x) (ρ (cycNext i) t x) - cycDiff (fun j ↦ φ j t x) i) *
            δs i t x +
          (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
            (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
              (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) *
                  δρ (cycNext i) t x) -
            deriv (fun τ ↦ φ i τ x) t * δρ i t x)) =
      spacetimeBoxIntegral T a b fun t x ↦
        -(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
          deriv (fun τ ↦ φ i τ x) t * δρ i t x := by
    simp only [spacetimeBoxIntegral_def]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦
      setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ ?_
    rw [(hconst i t ht x hx).1, (hconst i t ht x hx).2, sub_self, sub_self, inner_zero_left,
      zero_mul, add_zero, zero_add]
  have hrho_sum :
      (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
        -(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
          deriv (fun τ ↦ φ i τ x) t * δρ i t x) -
        (∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          deriv (F i) (ρ i t x) * δρ i t x) = 0 := by
    have hcont1 (i : Fin N) : ContinuousOn (Function.uncurry fun t x ↦
        -(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
          deriv (fun τ ↦ φ i τ x) t * δρ i t x) K := by
      have hv₁c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ i (ρ i p.1 p.2)) K :=
        (hV₁ i).continuousOn.comp (hρ i).continuous.continuousOn
          fun p (hp : p ∈ K) ↦ hρ_pos i p.1 hp.1 p.2 hp.2
      have hv₂c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          V₂ i (ρ i p.1 p.2) (ρ (cycNext i) p.1 p.2)) K :=
        (hV₂ i).continuousOn.comp
          ((hρ i).continuous.prodMk (hρ (cycNext i)).continuous).continuousOn
          fun p (hp : p ∈ K) ↦ ⟨hρ_pos i p.1 hp.1 p.2 hp.2, hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2⟩
      have hd₁ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun r ↦ V₂ i r (ρ (cycNext i) p.1 p.2)) (ρ i p.1 p.2)) K :=
        continuousOn_V2_partial_fst (hV₂ i) (hρ i).continuous.continuousOn
          (hρ (cycNext i)).continuous.continuousOn (fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2)
          (fun p hp ↦ hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)
      have hd₂ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun r ↦ V₂ i (ρ i p.1 p.2) r) (ρ (cycNext i) p.1 p.2)) K :=
        continuousOn_V2_partial_snd (hV₂ i) (hρ i).continuous.continuousOn
          (hρ (cycNext i)).continuous.continuousOn (fun p hp ↦ hρ_pos i p.1 hp.1 p.2 hp.2)
          (fun p hp ↦ hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)
      have hdV₁ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (V₁ i) (ρ i p.1 p.2)) K :=
        (continuousOn_deriv_of_contDiffOn isOpen_Ioi (hV₁ i)).comp
          (hρ i).continuous.continuousOn fun p (hp : p ∈ K) ↦ hρ_pos i p.1 hp.1 p.2 hp.2
      have hc_m : ContinuousOn (Function.uncurry fun t x ↦
          -(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x) K :=
        (((((hm i).continuous.norm.pow 2).continuousOn.div
          (continuousOn_const.mul (hv₁c.pow 2)) fun p (hp : p ∈ K) ↦
            (mul_pos zero_lt_two
              (sq_pos_of_pos (hV₁p i _ (hρ_pos i p.1 hp.1 p.2 hp.2)))).ne').neg).mul
          hdV₁).mul (hδρ i).continuousOn
      have hc_s : ContinuousOn (Function.uncurry fun t x ↦
          (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
              deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) *
                δρ (cycNext i) t x)) K :=
        (((hs i).pow 2).continuousOn.div (continuousOn_const.mul (hv₂c.pow 2))
          fun p (hp : p ∈ K) ↦ (mul_pos zero_lt_two (sq_pos_of_pos
            (hV₂p i _ (hρ_pos i p.1 hp.1 p.2 hp.2) _
              (hρ_pos (cycNext i) p.1 hp.1 p.2 hp.2)))).ne').mul
          ((hd₁.mul (hδρ i).continuousOn).add (hd₂.mul (hδρ (cycNext i)).continuousOn))
      have hc_dt : ContinuousOn (Function.uncurry fun t x ↦
          deriv (fun τ ↦ φ i τ x) t * δρ i t x) K :=
        ((cont_uncurry_dt (hφ i)).mul (hδρ i)).continuousOn
      exact (hc_m.sub hc_s).sub hc_dt
    have hcont2 (i : Fin N) : ContinuousOn
        (Function.uncurry fun t x ↦ deriv (F i) (ρ i t x) * δρ i t x) K :=
      ((continuousOn_deriv_of_contDiffOn isOpen_Ioi (hF i)).comp
        (hρ i).continuous.continuousOn fun p (hp : p ∈ K) ↦ hρ_pos i p.1 hp.1 p.2 hp.2).mul
        (hδρ i).continuousOn
    simp only [spacetimeBoxIntegral_def]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hcont1 i),
      ← integral_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hcont2 i),
      ← integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hcont1 i))
        (integrable_finsetSum Finset.univ fun i _ ↦ intOn_time_stBox (hcont2 i))]
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      (by simp)
    dsimp only
    rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcont1 i) ht,
      ← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcont2 i) ht,
      ← integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcont1 i) ht)
        (integrable_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcont2 i) ht)]
    refine (setIntegral_congr_fun (measurableSet_boxDomain a b) (g := fun _ ↦ (0 : ℝ))
      fun x hx ↦ ?_).trans (by simp)
    have hsplit_sum :
        (∑ i : Fin N,
          (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
            (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
              (deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x +
                deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) -
            deriv (fun τ ↦ φ i τ x) t * δρ i t x)) =
        (∑ i : Fin N,
          (-(‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2)) * deriv (V₁ i) (ρ i t x) * δρ i t x -
            (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
              deriv (fun r ↦ V₂ i r (ρ (cycNext i) t x)) (ρ i t x) * δρ i t x -
            deriv (fun τ ↦ φ i τ x) t * δρ i t x)) +
          ∑ i : Fin N, -(s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
            deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hshift :
        (∑ i : Fin N, -(s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) *
          deriv (fun r ↦ V₂ i (ρ i t x) r) (ρ (cycNext i) t x) * δρ (cycNext i) t x) =
        ∑ i : Fin N, -(s (cycPrev i) t x) ^ 2 /
          (2 * (V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x)) ^ 2) *
            deriv (fun r ↦ V₂ (cycPrev i) (ρ (cycPrev i) t x) r) (ρ i t x) * δρ i t x := by
      refine (Equiv.sum_comp (cycNextEquiv N).symm _).symm.trans ?_
      simp only [cycNextEquiv_symm_apply, cycNext_cycPrev]
    rw [hsplit_sum, hshift, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv1_pos : 0 < V₁ i (ρ i t x) := hV₁p i _ (hρ_pos i t ht x hx)
    have hnorm_m : ‖m i t x‖ ^ 2 / (2 * (V₁ i (ρ i t x)) ^ 2) =
        (1 / 2) * ‖euclidGrad (φ i t) x‖ ^ 2 := by
      rw [hm_eq i t ht x hx, norm_smul, Real.norm_of_nonneg hv1_pos.le, mul_pow]
      have hv1_ne : V₁ i (ρ i t x) ≠ 0 := hv1_pos.ne'
      field_simp
    have hs1_sq : (s i t x) ^ 2 / (2 * (V₂ i (ρ i t x) (ρ (cycNext i) t x)) ^ 2) =
        (1 / 2) * (cycDiff (fun j ↦ φ j t x) i) ^ 2 := by
      rw [hs_eq i t ht x hx]
      have hv2_ne : V₂ i (ρ i t x) (ρ (cycNext i) t x) ≠ 0 :=
        (hV₂p i _ (hρ_pos i t ht x hx) _ (hρ_pos (cycNext i) t ht x hx)).ne'
      field_simp
    have hs2_sq : (s (cycPrev i) t x) ^ 2 /
          (2 * (V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x)) ^ 2) =
        (1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i)) ^ 2 := by
      have hs_p := hs_eq (cycPrev i) t ht x hx
      rw [cycNext_cycPrev] at hs_p
      rw [hs_p]
      have hv2_ne : V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) ≠ 0 :=
        (hV₂p (cycPrev i) _ (hρ_pos (cycPrev i) t ht x hx) _ (hρ_pos i t ht x hx)).ne'
      field_simp
    have hjb := (hpde_hjb i t ht x hx).2
    rw [hnorm_m, hs1_sq]
    have hneg_s : -(s (cycPrev i) t x) ^ 2 /
          (2 * (V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x)) ^ 2) =
        -((1 / 2) * (cycDiff (fun j ↦ φ j t x) (cycPrev i)) ^ 2) := by
      rw [neg_div, hs2_sq]
    rw [hneg_s]
    have hmul0 := congrArg (fun r ↦ -(r * δρ i t x)) hjb
    linarith
  have hslice_δϱ : sliceBoxPairing a b δϱ (fun x ↦ ∑ i : Fin N, φ i T x) = 0 := by
    rw [sliceBoxPairing_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [(hterm x hx).2, mul_zero]
  have hdual_zero :
      -(∑ i : Fin N, spacetimeBoxIntegral T a b fun t x ↦
          ρ i t x * (mfcDualOp δφ i t x).1 + ⟪m i t x, (mfcDualOp δφ i t x).2.1⟫_ℝ +
            s i t x * (mfcDualOp δφ i t x).2.2) +
        sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, δφ i T x) -
        ∑ i : Fin N, sliceBoxPairing a b (ρ₀ i) (δφ i 0) = 0 := by
    have hcj (i : Fin N) : Continuous (Function.uncurry fun t x ↦
        s i t x * cycDiff (fun j ↦ δφ j t x) i) := by
      have heq : (Function.uncurry fun t x ↦ s i t x * cycDiff (fun j ↦ δφ j t x) i) =
          fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            s i p.1 p.2 * (δφ i p.1 p.2 - δφ (cycNext i) p.1 p.2) := by ext ⟨t, x⟩; simp
      exact heq ▸ (hs i).mul ((hδφ i).continuous.sub (hδφ (cycNext i)).continuous)
    have hcomb (i : Fin N) :
        spacetimeBoxIntegral T a b (fun t x ↦
          ρ i t x * (mfcDualOp δφ i t x).1 + ⟪m i t x, (mfcDualOp δφ i t x).2.1⟫_ℝ +
            s i t x * (mfcDualOp δφ i t x).2.2) =
        spacetimeBoxIntegral T a b (fun t x ↦
          ρ i t x * deriv (fun τ ↦ δφ i τ x) t + ⟪m i t x, euclidGrad (δφ i t) x⟫_ℝ) +
          spacetimeBoxIntegral T a b (fun t x ↦ s i t x * cycDiff (fun j ↦ δφ j t x) i) := by
      simp_rw [mfcDualOp_apply]
      exact spacetimeBoxIntegral_add (intOn_stBox (((hρ i).continuous.mul
        (cont_uncurry_dt (hδφ i))).add (Continuous.inner (𝕜 := ℝ) (hm i).continuous
          (cont_uncurry_grad (hδφ i)))).continuousOn) (intOn_stBox (hcj i).continuousOn)
    have hreac :
        (∑ i : Fin N, spacetimeBoxIntegral T a b
          (fun t x ↦ s i t x * cycDiff (fun j ↦ δφ j t x) i)) =
        -∑ i : Fin N, spacetimeBoxIntegral T a b
          (fun t x ↦ (s (cycPrev i) t x - s i t x) * δφ i t x) := by
      have hci (i : Fin N) : Continuous (Function.uncurry fun t x ↦
          (s (cycPrev i) t x - s i t x) * δφ i t x) :=
        ((hs (cycPrev i)).sub (hs i)).mul (hδφ i).continuous
      simp only [spacetimeBoxIntegral_def]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
          intOn_time_stBox (T := T) (a := a) (b := b) (hcj i).continuousOn,
        ← integral_finsetSum Finset.univ fun i _ ↦
          intOn_time_stBox (T := T) (a := a) (b := b) (hci i).continuousOn, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hcj i).continuousOn ht,
        ← integral_finsetSum Finset.univ fun i _ ↦ intOn_slice (hci i).continuousOn ht,
        ← integral_neg]
      exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x _ ↦ by
        have h := sum_sub_cycPrev_mul_eq_neg_sum_mul_cycDiff (fun j ↦ s j t x) (fun j ↦ δφ j t x)
        linarith
    have hT_sum : sliceBoxPairing a b ϱ (fun x ↦ ∑ i : Fin N, δφ i T x) =
        ∑ i : Fin N, sliceBoxPairing a b ϱ (δφ i T) := by
      simp only [sliceBoxPairing_def, Finset.mul_sum]
      exact integral_finsetSum Finset.univ fun i _ ↦ (hϱ.mul ((hδφ i).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
        (isCompact_boxDomain a b)
    have hbulk_zero (i : Fin N) :
        spacetimeBoxIntegral T a b (fun t x ↦
          (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x) * δφ i t x) +
          spacetimeBoxIntegral T a b (fun t x ↦ (s (cycPrev i) t x - s i t x) * δφ i t x) = 0 := by
      have hi1 := intOn_stBox (T := T) (a := a) (b := b)
        (((cont_uncurry_dt (hρ i)).add (cont_uncurry_div (hm i))).mul
          (hδφ i).continuous).continuousOn
      have hi2 := intOn_stBox (T := T) (a := a) (b := b)
        (((hs (cycPrev i)).sub (hs i)).mul (hδφ i).continuous).continuousOn
      rw [← spacetimeBoxIntegral_add hi1 hi2, spacetimeBoxIntegral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [← restrict_openBoxDomain_eq_restrict_boxDomain]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_box := openBoxDomain_subset_boxDomain a b hx
      have hdiv_eq : euclidDiv (m i t) x =
          euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x := by
        have hev : (m i t) =ᶠ[𝓝 x] fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y :=
          Filter.eventually_of_mem ((isOpen_openBoxDomain a b).mem_nhds hx) fun y hy ↦
            hm_eq i t ht y (openBoxDomain_subset_boxDomain a b hy)
        rw [euclidDiv_def, euclidDiv_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
            L (EuclideanSpace.single j 1))
          (Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy ↦ by simp [hy]))
      have hs1 := hs_eq i t ht x hx_box
      have hs2 := hs_eq (cycPrev i) t ht x hx_box
      rw [cycNext_cycPrev] at hs2
      have hpde := (hpde_hjb i t ht x hx_box).1
      rw [hdiv_eq, hs1, hs2]
      have hfac : deriv (fun τ ↦ ρ i τ x) t +
          euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x +
          V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) *
            cycDiff (fun j ↦ φ j t x) (cycPrev i) -
          V₂ i (ρ i t x) (ρ (cycNext i) t x) * cycDiff (fun j ↦ φ j t x) i = 0 := by linarith
      have hlin : (deriv (fun τ ↦ ρ i τ x) t +
          euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x) * δφ i t x +
          (V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) *
            cycDiff (fun j ↦ φ j t x) (cycPrev i) -
            V₂ i (ρ i t x) (ρ (cycNext i) t x) * cycDiff (fun j ↦ φ j t x) i) * δφ i t x =
          (deriv (fun τ ↦ ρ i τ x) t +
            euclidDiv (fun y ↦ V₁ i (ρ i t y) • euclidGrad (φ i t) y) x +
            V₂ (cycPrev i) (ρ (cycPrev i) t x) (ρ i t x) *
              cycDiff (fun j ↦ φ j t x) (cycPrev i) -
            V₂ i (ρ i t x) (ρ (cycNext i) t x) * cycDiff (fun j ↦ φ j t x) i) * δφ i t x := by
        ring
      rw [hlin, hfac, zero_mul]
    have hibp (i : Fin N) :
        spacetimeBoxIntegral T a b (fun t x ↦
          ρ i t x * deriv (fun τ ↦ δφ i τ x) t + ⟪m i t x, euclidGrad (δφ i t) x⟫_ℝ) =
        sliceBoxPairing a b ϱ (δφ i T) - sliceBoxPairing a b (ρ₀ i) (δφ i 0) -
          spacetimeBoxIntegral T a b (fun t x ↦
            (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x) * δφ i t x) := by
      have h := spacetimeBoxIntegral_ibp hT hab (hρ i) (hm i) (hδφ i) (hbc i)
      have hT_eq : sliceBoxPairing a b (ρ i T) (δφ i T) = sliceBoxPairing a b ϱ (δφ i T) := by
        simp only [sliceBoxPairing_def]
        exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦
          by rw [((hterm x hx).1 i).2]
      have h0_eq : sliceBoxPairing a b (ρ i 0) (δφ i 0) = sliceBoxPairing a b (ρ₀ i) (δφ i 0) := by
        simp only [sliceBoxPairing_def]
        exact setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦
          by rw [((hterm x hx).1 i).1]
      have hadd := spacetimeBoxIntegral_add
        (intOn_stBox (T := T) (a := a) (b := b)
          (f := Function.uncurry fun t x ↦ ρ i t x * deriv (fun τ ↦ δφ i τ x) t)
          ((hρ i).continuous.mul (cont_uncurry_dt (hδφ i))).continuousOn)
        (intOn_stBox (T := T) (a := a) (b := b)
          (f := Function.uncurry fun t x ↦ ⟪m i t x, euclidGrad (δφ i t) x⟫_ℝ)
          (Continuous.inner (𝕜 := ℝ) (hm i).continuous
            (cont_uncurry_grad (hδφ i))).continuousOn)
      rw [hT_eq, h0_eq] at h; rw [hadd]; linarith
    simp_rw [hcomb, Finset.sum_add_distrib, hreac, hibp]
    have hsum_zero :
        (∑ i : Fin N, (spacetimeBoxIntegral T a b (fun t x ↦
          (deriv (fun τ ↦ ρ i τ x) t + euclidDiv (m i t) x) * δφ i t x) +
          spacetimeBoxIntegral T a b (fun t x ↦ (s (cycPrev i) t x - s i t x) * δφ i t x))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hbulk_zero i
    rw [hT_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_zero ⊢
    linarith
  rw [Finset.sum_congr rfl fun i _ ↦ hterm1 i]
  linarith [hrho_sum, hslice_δϱ, hdual_zero]

/-- **MFC Critical-Point Sufficiency**: any `C¹` positive solution `(ρ, m, s, ϱ, φ)` of
`IsMFCBarycenterSolutionBox` is a first-order critical point (`IsLagrangianCriticalPointBox`) of
`mfcLagrangianBox` under `ContDiff ℝ 1` regularity alone. -/
theorem isLagrangianCriticalPointBox_of_isMFCBarycenterSolutionBox {d N : ℕ} {T : ℝ}
    {a b : Fin d → ℝ} (hT : 0 ≤ T) (hab : ∀ j, a j ≤ b j)
    {V₁ : Fin N → ℝ → ℝ} {V₂ : Fin N → ℝ → ℝ → ℝ} {F : Fin N → ℝ → ℝ}
    (hV₁ : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Set.Ioi 0))
    (hV₂ : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (V₂ i)) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Set.Ioi 0))
    {ρ₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hρ₀ : ∀ i, ContinuousOn (ρ₀ i) (boxDomain a b))
    {ρ m s ϱ φ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ i, Continuous (Function.uncurry (s i)))
    (hϱ : ContinuousOn ϱ (boxDomain a b)) (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hρ_pos : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ boxDomain a b, 0 < ρ i t x)
    (hV₁p : ∀ i, ∀ r > 0, 0 < V₁ i r) (hV₂p : ∀ i, ∀ r₁ > 0, ∀ r₂ > 0, 0 < V₂ i r₁ r₂)
    (hsol : IsMFCBarycenterSolutionBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ) :
    IsLagrangianCriticalPointBox T a b V₁ V₂ F ρ₀ ρ m s ϱ φ :=
  isLagrangianCriticalPointBox_iff.mpr fun _ _ _ _ _ hδρ hδm hδs hδϱ hδφ ↦
    deriv_mfcLagrangianBox_eq_zero_of_solution hT hab hV₁ hV₂ hF hρ₀ hρ hm hs hϱ hφ hρ_pos
      hV₁p hV₂p hsol (fun i ↦ (hδρ i).continuous) (fun i ↦ (hδm i).continuous)
      (fun i ↦ (hδs i).continuous) hδϱ.continuous.continuousOn hδφ

end Papers.arxiv_2404_01586
end
end
