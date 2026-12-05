module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.PolygonSplit

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Geometry.Polygon.Simple

/-!
# Unit Square Boundary Parameterization, Radial Extension, and Maehara Crossing

This module provides the topological primitives for the piecewise-linear square homeomorphism and
four-point crossing theorem in simple polygons:

1. **Maehara's rectangle crossing theorem (`exists_eq_of_mem_Icc_prod_Icc`)**: continuous paths
   joining opposite sides of `Icc a b ×ˢ Icc c d` intersect, proved via Brouwer's fixed-point
   theorem (`TauCeti.brouwerFixedPoint_compactConvex`).
2. **Unit square `sqSet = [-1, 1]²` and radial extension (`extendSqHomeo`)**: any homeomorphism of
   `sqBdy = ∂([-1, 1]²)` extends radially to a homeomorphism of `sqSet`.
3. **Periodic boundary homeomorphism (`sqBdyHomeoOfPeriodic`)** and oriented polygon boundary arcs
   (`orientedPolyArc_properties`).

## Main results
* `exists_eq_of_mem_Icc_prod_Icc`: Maehara's rectangle crossing theorem.
* `extendSqHomeo`: radial extension of boundary homeomorphisms of `[-1, 1]²`.
* `sqBdyHomeoOfPeriodic`: homeomorphism `↥sqBdy ≃ₜ ↥B` from a periodic simple closed curve.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped unitInterval

public section

/-! ### Part 1: Maehara's Rectangle Crossing Theorem -/

/-- Maehara's rectangle crossing theorem on `Icc a b ×ˢ Icc c d` via Brouwer's fixed-point theorem.
-/
theorem exists_eq_of_mem_Icc_prod_Icc {a b c d : ℝ} {γ δ : I → ℝ × ℝ}
    (hγ : Continuous γ) (hδ : Continuous δ)
    (hγs : ∀ s, γ s ∈ Icc a b ×ˢ Icc c d) (hδt : ∀ t, δ t ∈ Icc a b ×ˢ Icc c d)
    (hγ₀ : (γ 0).1 = a) (hγ₁ : (γ 1).1 = b) (hδ₀ : (δ 0).2 = c) (hδ₁ : (δ 1).2 = d) :
    ∃ s t : I, γ s = δ t := by
  by_contra! hne
  let τ : ℝ → I := fun u ↦ projIcc 0 1 zero_le_one ((u + 1) / 2)
  have hτ_cont : Continuous τ := by dsimp only [τ]; fun_prop
  have hτ_neg_one : τ (-1) = 0 := by ext; simp [τ]
  have hτ_one : τ 1 = 1 := by ext; norm_num [τ]
  let V₁ : ℝ × ℝ → ℝ := fun p ↦ (δ (τ p.2)).1 - (γ (τ p.1)).1
  let V₂ : ℝ × ℝ → ℝ := fun p ↦ (γ (τ p.1)).2 - (δ (τ p.2)).2
  let M : ℝ × ℝ → ℝ := fun p ↦ max |V₁ p| |V₂ p|
  have hV₁_cont : Continuous V₁ := by dsimp only [V₁]; fun_prop
  have hV₂_cont : Continuous V₂ := by dsimp only [V₂]; fun_prop
  have hM_cont : Continuous M := (continuous_abs.comp hV₁_cont).max (continuous_abs.comp hV₂_cont)
  have hM_pos : ∀ p : ℝ × ℝ, 0 < M p := fun p ↦ by
    by_contra! hle
    have hv₁ := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have hv₂ := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    exact hne (τ p.1) (τ p.2) (Prod.ext (by dsimp only [V₁] at hv₁; linarith)
      (by dsimp only [V₂] at hv₂; linarith))
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (V₁ p / M p, V₂ p / M p)
  have hF_cont : Continuous F :=
    (hV₁_cont.div hM_cont fun p ↦ (hM_pos p).ne').prodMk
      (hV₂_cont.div hM_cont fun p ↦ (hM_pos p).ne')
  let Q : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hF_maps : MapsTo F Q Q := fun p _ ↦ by
    have hp := hM_pos p
    exact ⟨abs_le.mp (by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact le_max_left _ _),
      abs_le.mp (by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact le_max_right _ _)⟩
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_conv : Convex ℝ Q := (convex_Icc (-1) 1).prod (convex_Icc (-1) 1)
  have hQ_ne : Q.Nonempty := ⟨(0, 0), by norm_num, by norm_num⟩
  obtain ⟨⟨p, _⟩, hfix⟩ := brouwerFixedPoint_compactConvex hQ_comp hQ_conv hQ_ne
    ⟨hF_maps.restrict F Q Q, hF_cont.continuousOn.mapsToRestrict hF_maps⟩
  have hFp : F p = p := congrArg Subtype.val hfix
  have hp₁ : V₁ p / M p = p.1 := congrArg Prod.fst hFp
  have hp₂ : V₂ p / M p = p.2 := congrArg Prod.snd hFp
  have hp_pos : 0 < M p := hM_pos p
  have hmax : max |p.1| |p.2| = 1 := by
    rw [← hp₁, ← hp₂, abs_div, abs_div, abs_of_pos hp_pos]
    rcases le_total |V₁ p| |V₂ p| with hle | hle
    · rw [max_eq_right (div_le_div_of_nonneg_right hle hp_pos.le), ← max_eq_right hle,
        div_self hp_pos.ne']
    · rw [max_eq_left (div_le_div_of_nonneg_right hle hp_pos.le), ← max_eq_left hle,
        div_self hp_pos.ne']
  rcases max_choice |p.1| |p.2| with hm | hm <;> rw [hm] at hmax
  · rcases abs_eq zero_le_one |>.mp hmax with hp1 | hp1
    · have hle : V₁ p ≤ 0 := by
        dsimp only [V₁]; rw [hp1, hτ_one, hγ₁]; linarith [(hδt (τ p.2)).1.2]
      linarith [div_nonpos_of_nonpos_of_nonneg hle hp_pos.le]
    · have hge : 0 ≤ V₁ p := by
        dsimp only [V₁]; rw [hp1, hτ_neg_one, hγ₀]; linarith [(hδt (τ p.2)).1.1]
      linarith [div_nonneg hge hp_pos.le]
  · rcases abs_eq zero_le_one |>.mp hmax with hp2 | hp2
    · have hle : V₂ p ≤ 0 := by
        dsimp only [V₂]; rw [hp2, hτ_one, hδ₁]; linarith [(hγs (τ p.1)).2.2]
      linarith [div_nonpos_of_nonpos_of_nonneg hle hp_pos.le]
    · have hge : 0 ≤ V₂ p := by
        dsimp only [V₂]; rw [hp2, hτ_neg_one, hδ₀]; linarith [(hγs (τ p.1)).2.1]
      linarith [div_nonneg hge hp_pos.le]

/-! ### Part 2: Unit Square `[-1, 1]²`, Perimeter Parameterization, and Radial Extension -/

/-- The closed square `[-1, 1] × [-1, 1]`. -/
def sqSet : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- The `ℓ∞` norm on `ℝ × ℝ`. -/
def sqNorm (p : ℝ × ℝ) : ℝ := max |p.1| |p.2|

/-- The boundary `∂([-1, 1]²)`. -/
def sqBdy : Set (ℝ × ℝ) := { p ∈ sqSet | sqNorm p = 1 }

/-- Membership characterization for `sqSet`. -/
theorem mem_sqSet_iff {p : ℝ × ℝ} : p ∈ sqSet ↔ p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
  rfl

/-- Membership characterization for `sqBdy`. -/
theorem mem_sqBdy_iff {p : ℝ × ℝ} : p ∈ sqBdy ↔ p ∈ sqSet ∧ sqNorm p = 1 := by
  rfl

/-- Explicit max-abs formula for `sqNorm`. -/
theorem sqNorm_eq_max (p : ℝ × ℝ) : sqNorm p = max |p.1| |p.2| := by
  rfl

/-- `sqNorm` is nonnegative. -/
theorem sqNorm_nonneg (p : ℝ × ℝ) : 0 ≤ sqNorm p := le_max_of_le_left (abs_nonneg p.1)

/-- Membership in `sqSet` equals `sqNorm p ≤ 1`. -/
theorem sqNorm_le_one_iff (p : ℝ × ℝ) : sqNorm p ≤ 1 ↔ p ∈ sqSet := by
  simp only [sqNorm, sqSet, max_le_iff, abs_le, mem_prod, mem_Icc]

/-- `sqNorm p = 0` iff `p = (0, 0)`. -/
theorem sqNorm_eq_zero_iff (p : ℝ × ℝ) : sqNorm p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    have h1 : |p.1| = 0 := le_antisymm ((le_max_left _ _).trans h.le) (abs_nonneg _)
    have h2 : |p.2| = 0 := le_antisymm ((le_max_right _ _).trans h.le) (abs_nonneg _)
    exact Prod.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2)
  · rintro rfl; simp [sqNorm]

/-- Positive homogeneity of `sqNorm`. -/
theorem sqNorm_smul {r : ℝ} (hr : 0 ≤ r) (p : ℝ × ℝ) :
    sqNorm (r * p.1, r * p.2) = r * sqNorm p := by
  simp only [sqNorm, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]

/-- Radial normalization onto `sqBdy` has unit `sqNorm`. -/
theorem sqNorm_div_self {p : ℝ × ℝ} (h0 : sqNorm p ≠ 0) :
    sqNorm (p.1 / sqNorm p, p.2 / sqNorm p) = 1 := by
  have hr : 0 < sqNorm p := lt_of_le_of_ne (sqNorm_nonneg p) (Ne.symm h0)
  have h1 := sqNorm_smul (inv_nonneg.mpr hr.le) p
  rw [inv_mul_cancel₀ hr.ne'] at h1
  simpa only [div_eq_inv_mul] using h1

/-- Continuity of `sqNorm`. -/
@[fun_prop]
theorem continuous_sqNorm : Continuous sqNorm :=
  (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)

/-- Compactness of `sqSet`. -/
theorem isCompact_sqSet : IsCompact sqSet := isCompact_Icc.prod isCompact_Icc

/-- Closedness of `sqBdy`. -/
theorem isClosed_sqBdy : IsClosed sqBdy :=
  (isClosed_Icc.prod isClosed_Icc).inter (isClosed_eq continuous_sqNorm continuous_const)

/-- Compactness of `sqBdy`. -/
theorem isCompact_sqBdy : IsCompact sqBdy :=
  isCompact_sqSet.of_isClosed_subset isClosed_sqBdy fun _ hp ↦ hp.1

/-- Piecewise-linear parameterization of `∂([-1, 1]²)` on `[0, 4]`:
`[0, 1]` traverses the right edge `(1, -1) → (1, 1)`, `[1, 2]` the top edge `(1, 1) → (-1, 1)`,
`[2, 3]` the left edge `(-1, 1) → (-1, -1)`, and `[3, 4]` the bottom edge `(-1, -1) → (1, -1)`. -/
noncomputable def sqArc4 (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 then (1, -1 + 2 * t)
  else if t ≤ 2 then (3 - 2 * t, 1)
  else if t ≤ 3 then (-1, 5 - 2 * t)
  else (2 * t - 7, -1)

/-- Continuity of `sqArc4`. -/
@[fun_prop]
theorem continuous_sqArc4 : Continuous sqArc4 := by
  have h1 : Continuous (fun t : ℝ ↦ if t ≤ 3 then (-1, 5 - 2 * t) else (2 * t - 7, -1)) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (fun t ht ↦ by subst ht; norm_num)
  have h2 : Continuous (fun t : ℝ ↦ if t ≤ 2 then (3 - 2 * t, 1)
      else if t ≤ 3 then (-1, 5 - 2 * t) else (2 * t - 7, -1)) :=
    Continuous.if_le (by fun_prop) h1 continuous_id continuous_const
      (fun t ht ↦ by subst ht; norm_num)
  exact Continuous.if_le (by fun_prop) h2 continuous_id continuous_const
    (fun t ht ↦ by subst ht; norm_num)

/-- Every point of `sqArc4` on `[0, 4]` lies in `sqBdy`. -/
theorem sqArc4_mem_sqBdy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4) : sqArc4 t ∈ sqBdy := by
  unfold sqArc4 sqBdy sqSet sqNorm
  split_ifs with h1 h2 h3
  · refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [ht.1], by linarith⟩⟩, ?_⟩
    rw [abs_of_pos zero_lt_one, max_eq_left (abs_le.mpr ⟨by linarith [ht.1], by linarith⟩)]
  · push Not at h1
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rw [abs_of_pos zero_lt_one, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · push Not at h1 h2
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [abs_neg, abs_of_pos zero_lt_one, max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · push Not at h1 h2 h3
    refine ⟨⟨⟨by linarith, by linarith [ht.2]⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rw [abs_neg, abs_of_pos zero_lt_one, max_eq_right (abs_le.mpr ⟨by linarith,
      by linarith [ht.2]⟩)]

/-- `sqArc4` is injective on `[0, 4)`. -/
theorem sqArc4_injOn : InjOn sqArc4 (Ico (0 : ℝ) 4) := by
  intro t₁ ht₁ t₂ ht₂ h
  unfold sqArc4 at h
  split_ifs at h with a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 <;>
    simp only [Prod.mk.injEq] at h <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

/-- `sqArc4` maps `[0, 4)` onto `sqBdy`. -/
theorem sqArc4_surjOn : sqArc4 '' Ico (0 : ℝ) 4 = sqBdy := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩; exact sqArc4_mem_sqBdy ⟨ht.1, ht.2.le⟩
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnorm⟩
    have hmax : |p.1| = 1 ∨ |p.2| = 1 := by
      rcases max_choice |p.1| |p.2| with h | h <;> [left; right] <;> simpa [sqNorm, h] using hnorm
    by_cases hx_pos : p.1 = 1
    · refine ⟨(p.2 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      unfold sqArc4; rw [ite_eq_left_iff.mpr fun h ↦ absurd (show (p.2 + 1) / 2 ≤ 1 by linarith) h]
      exact Prod.ext hx_pos.symm (by ring)
    · have hx_lt : p.1 < 1 := lt_of_le_of_ne hx2 hx_pos
      by_cases hy_pos : p.2 = 1
      · refine ⟨(3 - p.1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        unfold sqArc4
        have h1 : ¬ (3 - p.1) / 2 ≤ 1 := by linarith
        have h2 : (3 - p.1) / 2 ≤ 2 := by linarith
        simp only [h1, h2, ↓reduceIte]; exact Prod.ext (by ring) hy_pos.symm
      · have hy_lt : p.2 < 1 := lt_of_le_of_ne hy2 hy_pos
        by_cases hx_neg : p.1 = -1
        · refine ⟨(5 - p.2) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          unfold sqArc4
          have h1 : ¬ (5 - p.2) / 2 ≤ 1 := by linarith
          have h2 : ¬ (5 - p.2) / 2 ≤ 2 := by linarith
          have h3 : (5 - p.2) / 2 ≤ 3 := by linarith
          simp only [h1, h2, h3, ↓reduceIte]; exact Prod.ext hx_neg.symm (by ring)
        · have hx_gt : -1 < p.1 := lt_of_le_of_ne hx1 (Ne.symm hx_neg)
          have hy_neg : p.2 = -1 := by
            rcases hmax with hx | hy
            · rcases abs_eq zero_le_one |>.mp hx with h | h <;> contradiction
            · rcases abs_eq zero_le_one |>.mp hy with h | h
              · exact absurd h hy_pos
              · exact h
          refine ⟨(p.1 + 7) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          unfold sqArc4
          have h1 : ¬ (p.1 + 7) / 2 ≤ 1 := by linarith
          have h2 : ¬ (p.1 + 7) / 2 ≤ 2 := by linarith
          have h3 : ¬ (p.1 + 7) / 2 ≤ 3 := by linarith
          simp only [h1, h2, h3, ↓reduceIte]; exact Prod.ext (by ring) hy_neg.symm

/-- Radial extension map `↥sqSet → ↥sqSet` associated to a boundary map `ψ : ↥sqBdy → ↥sqBdy`. -/
private noncomputable def extendSqFun (ψ : ↥sqBdy → ↥sqBdy) (p : ↥sqSet) : ↥sqSet :=
  if h0 : sqNorm p.1 = 0 then ⟨(0, 0), by norm_num [sqSet]⟩
  else
    let r := sqNorm p.1
    have hr : 0 < r := lt_of_le_of_ne (sqNorm_nonneg p.1) (Ne.symm h0)
    let u : ↥sqBdy := ⟨(p.1.1 / r, p.1.2 / r),
      ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩
    ⟨(r * (ψ u).1.1, r * (ψ u).1.2), (sqNorm_le_one_iff _).mp (by
      rw [sqNorm_smul hr.le, (ψ u).2.2, mul_one]; exact (sqNorm_le_one_iff p.1).mpr p.2)⟩

private lemma extendSqFun_val_of_eq_zero (ψ : ↥sqBdy → ↥sqBdy) {p : ↥sqSet} (h0 : sqNorm p.1 = 0) :
    (extendSqFun ψ p).1 = (0, 0) := by
  unfold extendSqFun
  split_ifs
  rfl

private lemma extendSqFun_val_of_ne_zero (ψ : ↥sqBdy → ↥sqBdy) {p : ↥sqSet} (h0 : sqNorm p.1 ≠ 0) :
    (extendSqFun ψ p).1 = (sqNorm p.1 * (ψ ⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
        ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩).1.1,
      sqNorm p.1 * (ψ ⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
        ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩).1.2) := by
  unfold extendSqFun
  split_ifs with h
  · exact absurd h h0
  · rfl

private lemma sqNorm_extendSqFun (ψ : ↥sqBdy → ↥sqBdy) (p : ↥sqSet) :
    sqNorm (extendSqFun ψ p).1 = sqNorm p.1 := by
  by_cases h0 : sqNorm p.1 = 0
  · rw [extendSqFun_val_of_eq_zero ψ h0, h0]; simp [sqNorm]
  · rw [extendSqFun_val_of_ne_zero ψ h0]
    have hr : 0 < sqNorm p.1 := lt_of_le_of_ne (sqNorm_nonneg p.1) (Ne.symm h0)
    rw [sqNorm_smul hr.le, (ψ _).2.2, mul_one]

private lemma continuous_extendSqFun {ψ : ↥sqBdy → ↥sqBdy} (hψ : Continuous ψ) :
    Continuous (extendSqFun ψ) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h0 : sqNorm p.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    have hp0 : p.1 = (0, 0) := (sqNorm_eq_zero_iff p.1).mp h0
    have hfp0 : (extendSqFun ψ p).1 = (0, 0) := extendSqFun_val_of_eq_zero ψ h0
    have hq_norm : sqNorm q.1 < ε := by
      have hd : dist q.1 (0, 0) < ε := by simpa [Subtype.dist_eq, hp0] using hq
      rw [Prod.dist_eq] at hd; simpa [sqNorm, Real.dist_eq] using hd
    have hfq_norm : sqNorm (extendSqFun ψ q).1 < ε := by rwa [sqNorm_extendSqFun]
    change dist (extendSqFun ψ q).1 (extendSqFun ψ p).1 < ε
    rw [hfp0, Prod.dist_eq]; simpa [sqNorm, Real.dist_eq] using hfq_norm
  · let U : Set ↥sqSet := { q | sqNorm q.1 ≠ 0 }
    have hU_open : IsOpen U := isOpen_ne.preimage (continuous_sqNorm.comp continuous_subtype_val)
    have hproj_cont : ContinuousOn (fun q : ↥sqSet ↦ (q.1.1 / sqNorm q.1, q.1.2 / sqNorm q.1)) U :=
      ((continuous_fst.comp continuous_subtype_val).continuousOn.div
        (continuous_sqNorm.comp continuous_subtype_val).continuousOn (fun q hq ↦ hq)).prodMk
        ((continuous_snd.comp continuous_subtype_val).continuousOn.div
          (continuous_sqNorm.comp continuous_subtype_val).continuousOn (fun q hq ↦ hq))
    have hmaps : MapsTo (fun q : ↥sqSet ↦ (q.1.1 / sqNorm q.1, q.1.2 / sqNorm q.1)) U sqBdy :=
      fun q hq ↦ ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self hq).le, sqNorm_div_self hq⟩
    have hU_cont : Continuous (fun q : ↥U ↦ (extendSqFun ψ q.1).1) := by
      let u_fn : ↥U → ↥sqBdy := fun q ↦
        ⟨(q.1.1.1 / sqNorm q.1.1, q.1.1.2 / sqNorm q.1.1), hmaps q.2⟩
      have hu_cont : Continuous u_fn :=
        Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hproj_cont) _
      have hr_cont : Continuous (fun q : ↥U ↦ sqNorm q.1.1) :=
        continuous_sqNorm.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hψu : Continuous (fun q : ↥U ↦ (ψ (u_fn q)).1) :=
        continuous_subtype_val.comp (hψ.comp hu_cont)
      have hprod : Continuous (fun q : ↥U ↦ (sqNorm q.1.1 * (ψ (u_fn q)).1.1,
          sqNorm q.1.1 * (ψ (u_fn q)).1.2)) :=
        (hr_cont.mul (continuous_fst.comp hψu)).prodMk (hr_cont.mul (continuous_snd.comp hψu))
      exact hprod.congr fun q ↦ (extendSqFun_val_of_ne_zero ψ q.2).symm
    have hcont_on : ContinuousOn (fun q : ↥sqSet ↦ (extendSqFun ψ q).1) U :=
      continuousOn_iff_continuous_domRestrict.mpr hU_cont
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (hcont_on.continuousAt (hU_open.mem_nhds h0))

/-- Radial extension of a homeomorphism `φ : ↥sqBdy ≃ₜ ↥sqBdy` to `↥sqSet ≃ₜ ↥sqSet`. -/
noncomputable def extendSqHomeo (φ : ↥sqBdy ≃ₜ ↥sqBdy) : ↥sqSet ≃ₜ ↥sqSet where
  toFun := extendSqFun φ
  invFun := extendSqFun φ.symm
  left_inv p := by
    apply Subtype.ext
    by_cases h0 : sqNorm p.1 = 0
    · have hp0 : p.1 = (0, 0) := (sqNorm_eq_zero_iff p.1).mp h0
      have h2 : sqNorm (extendSqFun φ p).1 = 0 := by rw [sqNorm_extendSqFun, h0]
      rw [extendSqFun_val_of_eq_zero φ.symm h2, hp0]
    · have hne : sqNorm (extendSqFun φ p).1 ≠ 0 := by rwa [sqNorm_extendSqFun]
      have hr : 0 < sqNorm p.1 := lt_of_le_of_ne (sqNorm_nonneg p.1) (Ne.symm h0)
      have hreq : sqNorm (extendSqFun φ p).1 = sqNorm p.1 := sqNorm_extendSqFun φ p
      let u : ↥sqBdy := ⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
        ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩
      have hfp_eq : (extendSqFun φ p).1 = (sqNorm p.1 * (φ u).1.1, sqNorm p.1 * (φ u).1.2) :=
        extendSqFun_val_of_ne_zero φ h0
      have hu2 : (⟨((extendSqFun φ p).1.1 / sqNorm (extendSqFun φ p).1,
          (extendSqFun φ p).1.2 / sqNorm (extendSqFun φ p).1),
          ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self hne).le, sqNorm_div_self hne⟩⟩ : ↥sqBdy) =
            φ u := by
        apply Subtype.ext
        change ((extendSqFun φ p).1.1 / sqNorm (extendSqFun φ p).1,
          (extendSqFun φ p).1.2 / sqNorm (extendSqFun φ p).1) = (φ u).1
        rw [hreq, hfp_eq]
        exact Prod.ext (mul_div_cancel_left₀ _ hr.ne') (mul_div_cancel_left₀ _ hr.ne')
      rw [extendSqFun_val_of_ne_zero φ.symm hne, hu2, φ.symm_apply_apply, hreq]
      exact Prod.ext (mul_div_cancel₀ _ hr.ne') (mul_div_cancel₀ _ hr.ne')
  right_inv p := by
    apply Subtype.ext
    by_cases h0 : sqNorm p.1 = 0
    · have hp0 : p.1 = (0, 0) := (sqNorm_eq_zero_iff p.1).mp h0
      have h2 : sqNorm (extendSqFun φ.symm p).1 = 0 := by rw [sqNorm_extendSqFun, h0]
      rw [extendSqFun_val_of_eq_zero φ h2, hp0]
    · have hne : sqNorm (extendSqFun φ.symm p).1 ≠ 0 := by rwa [sqNorm_extendSqFun]
      have hr : 0 < sqNorm p.1 := lt_of_le_of_ne (sqNorm_nonneg p.1) (Ne.symm h0)
      have hreq : sqNorm (extendSqFun φ.symm p).1 = sqNorm p.1 := sqNorm_extendSqFun φ.symm p
      let u : ↥sqBdy := ⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
        ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self h0).le, sqNorm_div_self h0⟩⟩
      have hfp_eq : (extendSqFun φ.symm p).1 =
          (sqNorm p.1 * (φ.symm u).1.1, sqNorm p.1 * (φ.symm u).1.2) :=
        extendSqFun_val_of_ne_zero φ.symm h0
      have hu2 : (⟨((extendSqFun φ.symm p).1.1 / sqNorm (extendSqFun φ.symm p).1,
          (extendSqFun φ.symm p).1.2 / sqNorm (extendSqFun φ.symm p).1),
          ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self hne).le, sqNorm_div_self hne⟩⟩ : ↥sqBdy) =
            φ.symm u := by
        apply Subtype.ext
        change ((extendSqFun φ.symm p).1.1 / sqNorm (extendSqFun φ.symm p).1,
          (extendSqFun φ.symm p).1.2 / sqNorm (extendSqFun φ.symm p).1) = (φ.symm u).1
        rw [hreq, hfp_eq]
        exact Prod.ext (mul_div_cancel_left₀ _ hr.ne') (mul_div_cancel_left₀ _ hr.ne')
      rw [extendSqFun_val_of_ne_zero φ hne, hu2, φ.apply_symm_apply, hreq]
      exact Prod.ext (mul_div_cancel₀ _ hr.ne') (mul_div_cancel₀ _ hr.ne')
  continuous_toFun := continuous_extendSqFun φ.continuous
  continuous_invFun := continuous_extendSqFun φ.symm.continuous

/-- On `sqBdy`, `extendSqHomeo φ` agrees with `φ`. -/
theorem extendSqHomeo_apply_bdy (φ : ↥sqBdy ≃ₜ ↥sqBdy) (p : ↥sqBdy) :
    (extendSqHomeo φ ⟨p.1, (mem_sqBdy_iff.mp p.2).1⟩).1 = (φ p).1 := by
  have h1 : sqNorm p.1 = 1 := (mem_sqBdy_iff.mp p.2).2
  have hne : sqNorm p.1 ≠ 0 := by rw [h1]; exact one_ne_zero
  change (extendSqFun φ ⟨p.1, (mem_sqBdy_iff.mp p.2).1⟩).1 = (φ p).1
  rw [extendSqFun_val_of_ne_zero φ hne]
  have hu : (⟨(p.1.1 / sqNorm p.1, p.1.2 / sqNorm p.1),
      ⟨(sqNorm_le_one_iff _).mp (sqNorm_div_self hne).le, sqNorm_div_self hne⟩⟩ : ↥sqBdy) = p := by
    apply Subtype.ext; simp only [h1, div_one]
  rw [hu, h1, one_mul, one_mul]

/-- `extendSqHomeo φ` preserves membership in `sqBdy`. -/
theorem extendSqHomeo_mem_bdy_iff (φ : ↥sqBdy ≃ₜ ↥sqBdy) (p : ↥sqSet) :
    (extendSqHomeo φ p).1 ∈ sqBdy ↔ p.1 ∈ sqBdy := by
  have hnorm : sqNorm (extendSqHomeo φ p).1 = sqNorm p.1 := sqNorm_extendSqFun φ p
  exact ⟨fun h ↦ ⟨p.2, hnorm ▸ h.2⟩, fun h ↦ ⟨(extendSqHomeo φ p).2, hnorm.symm ▸ h.2⟩⟩

/-- Build a boundary homeomorphism `↥sqBdy ≃ₜ ↥B` from a periodic simple closed curve `φ : ℝ → ℂ`
of period `L > 0` and a continuous strictly increasing reparameterization `g : ℝ → ℝ` with
`g 4 = g 0 + L`. -/
noncomputable def sqBdyHomeoOfPeriodic {B : Set ℂ} {L : ℝ} (hL : 0 < L)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (hφ_inj : InjOn φ (Ico 0 L)) (hφ_img : φ '' Ico 0 L = B)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : StrictMono g)
    (hg_end : g 4 = g 0 + L) :
    { θ : ↥sqBdy ≃ₜ ↥B // ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 4),
      (θ ⟨sqArc4 u, sqArc4_mem_sqBdy hu⟩ : ℂ) = φ (g u) } := by
  classical
  have hφ_mem : ∀ t : ℝ, φ t ∈ B := fun t ↦ by
    have hk : t - (⌊t / L⌋ : ℝ) * L ∈ Ico 0 L := ⟨by
      have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t / L)) hL.le
      rw [div_mul_cancel₀ _ hL.ne'] at h2; linarith, by
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / L)) hL
      rw [div_mul_cancel₀ _ hL.ne'] at h2; linarith⟩
    have heq : φ (t - (⌊t / L⌋ : ℝ) * L) = φ t := by
      simpa [sub_eq_add_neg, neg_mul] using hφ_per.int_mul (-⌊t / L⌋) t
    rw [← heq, ← hφ_img]
    exact mem_image_of_mem φ hk
  have hφ_inj_shift : InjOn φ (Ico (g 0) (g 0 + L)) := by
    intro a ha b hb hab
    have hreduce : ∀ x : ℝ, ∃ k : ℤ, x - (k : ℝ) * L ∈ Ico 0 L ∧ φ (x - (k : ℝ) * L) = φ x :=
      fun x ↦ ⟨⌊x / L⌋, ⟨by
        have := mul_le_mul_of_nonneg_right (Int.floor_le (x / L)) hL.le
        rw [div_mul_cancel₀ _ hL.ne'] at this; linarith, by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / L)) hL
        rw [div_mul_cancel₀ _ hL.ne'] at this; linarith⟩, by
        simpa [sub_eq_add_neg, neg_mul] using hφ_per.int_mul (-⌊x / L⌋) x⟩
    obtain ⟨ka, hka_mem, hka_eq⟩ := hreduce a
    obtain ⟨kb, hkb_mem, hkb_eq⟩ := hreduce b
    have hmod : a - (ka : ℝ) * L = b - (kb : ℝ) * L :=
      hφ_inj hka_mem hkb_mem (hka_eq.trans (hab.trans hkb_eq.symm))
    have hdiff : a - b = ((ka - kb : ℤ) : ℝ) * L := by push_cast; linarith
    have habs : ((|ka - kb| : ℤ) : ℝ) * L < L := by
      have hlt : |a - b| < L := abs_lt.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      rw [hdiff, abs_mul, abs_of_pos hL, ← Int.cast_abs] at hlt
      exact hlt
    have hk0 : ka - kb = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ ((|ka - kb| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hne
      nlinarith
    have hkeq : ka = kb := sub_eq_zero.mp hk0
    rw [hkeq] at hmod; linarith
  have hparam : ∀ p : ↥sqBdy, ∃ u ∈ Ico (0 : ℝ) 4, sqArc4 u = p.1 := fun p ↦
    (Set.ext_iff.mp sqArc4_surjOn p.1).mpr p.2
  let F : ↥sqBdy → ↥B := fun p ↦ ⟨φ (g (Classical.choose (hparam p))), hφ_mem _⟩
  have hF_arc : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 4),
      (F ⟨sqArc4 u, sqArc4_mem_sqBdy hu⟩ : ℂ) = φ (g u) := by
    intro u hu
    have hspec := Classical.choose_spec (hparam ⟨sqArc4 u, sqArc4_mem_sqBdy hu⟩)
    rcases eq_or_lt_of_le hu.2 with rfl | hult
    · have h0 : sqArc4 4 = sqArc4 0 := by unfold sqArc4; norm_num
      have hch : Classical.choose (hparam ⟨sqArc4 4, sqArc4_mem_sqBdy hu⟩) = 0 :=
        sqArc4_injOn hspec.1 ⟨le_rfl, by norm_num⟩ (hspec.2.trans h0)
      change φ (g (Classical.choose (hparam ⟨sqArc4 4, sqArc4_mem_sqBdy hu⟩))) = φ (g 4)
      rw [hch, hg_end, hφ_per]
    · have hch : Classical.choose (hparam ⟨sqArc4 u, sqArc4_mem_sqBdy hu⟩) = u :=
        sqArc4_injOn hspec.1 ⟨hu.1, hult⟩ hspec.2
      change φ (g (Classical.choose (hparam ⟨sqArc4 u, sqArc4_mem_sqBdy hu⟩))) = φ (g u)
      rw [hch]
  have hF_bij : Function.Bijective F := by
    constructor
    · intro p₁ p₂ h
      have hs₁ := Classical.choose_spec (hparam p₁)
      have hs₂ := Classical.choose_spec (hparam p₂)
      have hg₁ : g (Classical.choose (hparam p₁)) ∈ Ico (g 0) (g 0 + L) :=
        ⟨hg_mono.monotone hs₁.1.1, hg_end ▸ hg_mono hs₁.1.2⟩
      have hg₂ : g (Classical.choose (hparam p₂)) ∈ Ico (g 0) (g 0 + L) :=
        ⟨hg_mono.monotone hs₂.1.1, hg_end ▸ hg_mono hs₂.1.2⟩
      have hval : φ (g (Classical.choose (hparam p₁))) = φ (g (Classical.choose (hparam p₂))) :=
        congrArg Subtype.val h
      have hu_eq : Classical.choose (hparam p₁) = Classical.choose (hparam p₂) :=
        hg_mono.injective (hφ_inj_shift hg₁ hg₂ hval)
      exact Subtype.ext (hs₁.2.symm.trans ((congrArg sqArc4 hu_eq).trans hs₂.2))
    · intro ⟨y, hy⟩
      rw [← hφ_img] at hy
      obtain ⟨t, _, rfl⟩ := hy
      let k : ℤ := ⌊(t - g 0) / L⌋
      let t' : ℝ := t - (k : ℝ) * L
      have ht'_mem : t' ∈ Ico (g 0) (g 0 + L) := ⟨by
        have := mul_le_mul_of_nonneg_right (Int.floor_le ((t - g 0) / L)) hL.le
        rw [div_mul_cancel₀ _ hL.ne'] at this; dsimp only [t', k]; linarith, by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t - g 0) / L)) hL
        rw [div_mul_cancel₀ _ hL.ne'] at this; dsimp only [t', k]; linarith⟩
      have ht'_Icc : t' ∈ Icc (g 0) (g 4) := ⟨ht'_mem.1, hg_end.symm ▸ ht'_mem.2.le⟩
      obtain ⟨u, hu, hgu⟩ :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4) hg_cont.continuousOn ht'_Icc
      refine ⟨⟨sqArc4 u, sqArc4_mem_sqBdy hu⟩, Subtype.ext ?_⟩
      rw [hF_arc u hu, hgu]
      simpa [t', sub_eq_add_neg, neg_mul] using hφ_per.int_mul (-k) t
  have hF_cont : Continuous F := by
    rw [continuous_iff_isClosed]
    intro K hK
    let π : ↥(Icc (0 : ℝ) 4) → ↥sqBdy := fun u ↦ ⟨sqArc4 u.1, sqArc4_mem_sqBdy u.2⟩
    let F_arc : ↥(Icc (0 : ℝ) 4) → ↥B := fun u ↦ ⟨φ (g u.1), hφ_mem _⟩
    have hπ_cont : Continuous π := (continuous_sqArc4.comp continuous_subtype_val).subtype_mk _
    have hF_arc_cont : Continuous F_arc :=
      (hφ_cont.comp (hg_cont.comp continuous_subtype_val)).subtype_mk _
    have hcomp : ∀ u : ↥(Icc (0 : ℝ) 4), F (π u) = F_arc u := fun u ↦
      Subtype.ext (hF_arc u.1 u.2)
    have hpre : F ⁻¹' K = π '' (F_arc ⁻¹' K) := by
      ext p
      constructor
      · intro hp
        obtain ⟨u, hu, hup⟩ := hparam p
        refine ⟨⟨u, ⟨hu.1, hu.2.le⟩⟩, ?_, Subtype.ext hup⟩
        have hπu : π ⟨u, ⟨hu.1, hu.2.le⟩⟩ = p := Subtype.ext hup
        change F_arc ⟨u, ⟨hu.1, hu.2.le⟩⟩ ∈ K
        rw [← hcomp, hπu]; exact hp
      · rintro ⟨u, hu, rfl⟩
        change F (π u) ∈ K; rw [hcomp]; exact hu
    rw [hpre]
    have : CompactSpace ↥(Icc (0 : ℝ) 4) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact ((hK.preimage hF_arc_cont).isCompact.image hπ_cont).isClosed
  have : CompactSpace ↥sqBdy := isCompact_iff_compactSpace.mp isCompact_sqBdy
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF_bij) hF_cont, hF_arc⟩

/-! ### Part 3: Segment Endpoint Equality and Oriented Polygon Boundary Arcs -/

/-- Two equal closed segments in `ℂ` share the same unordered pair of endpoints. -/
theorem segment_eq_segment_endpoints {a b c d : ℂ} (h : segment ℝ a b = segment ℝ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ segment ℝ c d := h ▸ left_mem_segment ℝ a b
  have hb : b ∈ segment ℝ c d := h ▸ right_mem_segment ℝ a b
  have hc : c ∈ segment ℝ a b := h.symm ▸ left_mem_segment ℝ c d
  have hd : d ∈ segment ℝ a b := h.symm ▸ right_mem_segment ℝ c d
  by_cases hcd : c = d
  · subst hcd
    rw [segment_same, mem_singleton_iff] at ha hb
    exact Or.inl ⟨ha, hb⟩
  · obtain ⟨ta, ⟨hta0, hta1⟩, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, a = (1 - t) • c + t • d := by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := ha
      exact ⟨v, ⟨hv, by linarith⟩, by rw [show u = 1 - v by linarith]⟩
    obtain ⟨tb, ⟨htb0, htb1⟩, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, b = (1 - t) • c + t • d := by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hb
      exact ⟨v, ⟨hv, by linarith⟩, by rw [show u = 1 - v by linarith]⟩
    have huniq : ∀ s t : ℝ, c + s • (d - c) = c + t • (d - c) → s = t := fun s t heq ↦ by
      have h0 : (s - t) • (d - c) = 0 := by rw [sub_smul]; linear_combination heq
      rcases smul_eq_zero.mp h0 with hs | hdc
      · linarith
      · exact absurd (sub_eq_zero.mp hdc).symm hcd
    obtain ⟨uc, vc, huc, hvc, huvc, hceq⟩ := hc
    have htc0 : uc * ta + vc * tb = 0 := by
      apply huniq _ 0
      have h1 : c + (uc * ta + vc * tb) • (d - c) =
          uc • ((1 - ta) • c + ta • d) + vc • ((1 - tb) • c + tb • d) := by
        simp only [Complex.real_smul]; push_cast
        linear_combination -c * (by exact_mod_cast huvc : (uc : ℂ) + (vc : ℂ) = 1)
      rw [h1, hceq, zero_smul, add_zero]
    obtain ⟨ud, vd, hud, hvd, huvd, hdeq⟩ := hd
    have htd1 : ud * ta + vd * tb = 1 := by
      apply huniq _ 1
      have h1 : c + (ud * ta + vd * tb) • (d - c) =
          ud • ((1 - ta) • c + ta • d) + vd • ((1 - tb) • c + tb • d) := by
        simp only [Complex.real_smul]; push_cast
        linear_combination -c * (by exact_mod_cast huvd : (ud : ℂ) + (vd : ℂ) = 1)
      rw [h1, hdeq, one_smul, add_sub_cancel]
    have h0_case : ta = 0 ∨ tb = 0 := by
      by_contra hne; push Not at hne
      have hta_pos : 0 < ta := lt_of_le_of_ne hta0 (Ne.symm hne.1)
      have htb_pos : 0 < tb := lt_of_le_of_ne htb0 (Ne.symm hne.2)
      rcases eq_or_lt_of_le huc with rfl | huc' <;> nlinarith
    have h1_case : ta = 1 ∨ tb = 1 := by
      by_contra hne; push Not at hne
      have hta_lt : ta < 1 := lt_of_le_of_ne hta1 hne.1
      have htb_lt : tb < 1 := lt_of_le_of_ne htb1 hne.2
      rcases eq_or_lt_of_le hud with rfl | hud' <;> nlinarith
    rcases h0_case with rfl | rfl <;> rcases h1_case with h1 | h1
    · norm_num at h1
    · left; rw [h1]; simp
    · right; rw [h1]; simp
    · norm_num at h1

/-- Oriented shifted `boundaryParam` starting along edge `k` in forward (`fwd = true`) or backward
(`fwd = false`) direction. -/
theorem orientedPolyArc_properties (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (k : Fin P.numVertices) (fwd : Bool) :
    let φ : ℝ → ℂ := fun t ↦ if fwd then P.toPolygon.boundaryParam ((k : ℕ) + t)
      else P.toPolygon.boundaryParam ((k : ℕ) + 1 - t)
    Continuous φ ∧
    Function.Periodic φ (P.numVertices : ℝ) ∧
    InjOn φ (Ico 0 (P.numVertices : ℝ)) ∧
    φ '' Ico 0 (P.numVertices : ℝ) = polygonBoundary P ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      φ t = if fwd then (1 - t) • P.toPolygon k + t • P.toPolygon (finRotate P.numVertices k)
        else (1 - t) • P.toPolygon (finRotate P.numVertices k) + t • P.toPolygon k := by
  have hn : (0 : ℝ) < P.numVertices := by exact_mod_cast NeZero.pos P.numVertices
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1,
      P.toPolygon.boundaryParam ((k : ℕ) + s) =
        (1 - s) • P.toPolygon k + s • P.toPolygon (finRotate P.numVertices k) := fun s hs ↦ by
    rw [P.toPolygon.boundaryParam_natCast_add k hs]
    change AffineMap.lineMap (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) s = _
    rw [AffineMap.lineMap_apply_module]
  have himg_shift : ∀ (c : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (fun t ↦ P.toPolygon.boundaryParam (c + sgn * t)) '' Ico 0 (P.numVertices : ℝ) =
        polygonBoundary P := by
    intro c sgn hsgn
    ext z
    constructor
    · rintro ⟨t, _, rfl⟩
      rw [polygonBoundary_eq_boundary]; exact P.toPolygon.boundaryParam_mem_boundary _
    · intro hz
      have hrange : z ∈ range P.toPolygon.boundaryParam := by
        rw [P.toPolygon.range_boundaryParam, ← polygonBoundary_eq_boundary]; exact hz
      obtain ⟨u, hu⟩ := hrange
      have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      let w := sgn * (u - c)
      let t := w - (⌊w / (P.numVertices : ℝ)⌋ : ℝ) * (P.numVertices : ℝ)
      have ht : t ∈ Ico 0 (P.numVertices : ℝ) := ⟨by
        have := mul_le_mul_of_nonneg_right (Int.floor_le (w / (P.numVertices : ℝ))) hn.le
        rw [div_mul_cancel₀ _ hn.ne'] at this; dsimp only [t]; linarith, by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (w / (P.numVertices : ℝ))) hn
        rw [div_mul_cancel₀ _ hn.ne'] at this; dsimp only [t]; linarith⟩
      refine ⟨t, ht, ?_⟩
      dsimp only
      have harg : c + sgn * t =
        u + ((-sgn * (⌊w / (P.numVertices : ℝ)⌋ : ℝ))) * (P.numVertices : ℝ) := by
        dsimp only [t, w]
        have h1 : sgn * (sgn * (u - c)) = u - c := by rw [← mul_assoc, hsq, one_mul]
        linear_combination h1
      rw [harg, ← hu]
      rcases hsgn with rfl | rfl
      · simpa [neg_mul] using P.toPolygon.periodic_boundaryParam.int_mul (-⌊w /
        (P.numVertices : ℝ)⌋) u
      · simpa using P.toPolygon.periodic_boundaryParam.int_mul (⌊w / (P.numVertices : ℝ)⌋) u
  have hinj_shift : ∀ (c : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      InjOn (fun t ↦ P.toPolygon.boundaryParam (c + sgn * t)) (Ico 0 (P.numVertices : ℝ)) := by
    intro c sgn hsgn t₁ ht₁ t₂ ht₂ h
    rw [P.isSimple.boundaryParam_eq_boundaryParam_iff] at h
    have hq : ((sgn * t₁ : ℝ) : AddCircle (P.numVertices : ℝ)) = (sgn * t₂ : ℝ) := by
      have : ((c : ℝ) : AddCircle (P.numVertices : ℝ)) + (sgn * t₁ : ℝ) =
          (c : ℝ) + (sgn * t₂ : ℝ) := by simpa [QuotientAddGroup.mk_add] using h
      exact add_left_cancel this
    have hdiff : ((t₁ - t₂ : ℝ) : AddCircle (P.numVertices : ℝ)) = 0 := by
      rcases hsgn with rfl | rfl
      · rw [one_mul, one_mul] at hq
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact hq
      · rw [neg_one_mul, neg_one_mul, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg,
          neg_inj] at hq
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact hq
    have h1 := P.isSimple.injOn_boundaryParam ht₁ ht₂
    apply h1
    rw [P.isSimple.boundaryParam_eq_boundaryParam_iff]
    exact sub_eq_zero.mp (by simpa [QuotientAddGroup.mk_sub] using hdiff)
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨P.toPolygon.continuous_boundaryParam.comp (by fun_prop), fun t ↦ ?_, ?_, ?_,
      fun t ht ↦ ?_⟩
    · dsimp only
      have := P.toPolygon.periodic_boundaryParam ((k : ℕ) + 1 - (t + (P.numVertices : ℝ)))
      have harg : (k : ℕ) + 1 - (t + (P.numVertices : ℝ)) + (P.numVertices : ℝ) =
        (k : ℕ) + 1 - t := by ring
      rw [harg] at this; exact this.symm
    · have hfn : (fun t ↦ P.toPolygon.boundaryParam ((k : ℕ) + 1 - t)) =
          (fun t ↦ P.toPolygon.boundaryParam (((k : ℕ) + 1) + (-1) * t)) := by
        funext t; congr 1; ring
      rw [hfn]; exact hinj_shift _ (-1) (Or.inr rfl)
    · have hfn : (fun t ↦ P.toPolygon.boundaryParam ((k : ℕ) + 1 - t)) =
          (fun t ↦ P.toPolygon.boundaryParam (((k : ℕ) + 1) + (-1) * t)) := by
        funext t; congr 1; ring
      rw [hfn]; exact himg_shift _ (-1) (Or.inr rfl)
    · have harg : ((k : ℕ) : ℝ) + 1 - t = (k : ℕ) + (1 - t) := by ring
      rw [harg, hedge (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel, add_comm]
  · simp only [↓reduceIte]
    refine ⟨P.toPolygon.continuous_boundaryParam.comp (by fun_prop), fun t ↦ ?_, ?_, ?_, hedge⟩
    · dsimp only; rw [← add_assoc]; exact P.toPolygon.periodic_boundaryParam _
    · have hfn : (fun t ↦ P.toPolygon.boundaryParam ((k : ℕ) + t)) =
          (fun t ↦ P.toPolygon.boundaryParam ((k : ℕ) + 1 * t)) := by funext t; simp
      rw [hfn]; exact hinj_shift _ 1 (Or.inl rfl)
    · have hfn : (fun t ↦ P.toPolygon.boundaryParam ((k : ℕ) + t)) =
          (fun t ↦ P.toPolygon.boundaryParam ((k : ℕ) + 1 * t)) := by funext t; simp
      rw [hfn]; exact himg_shift _ 1 (Or.inl rfl)

/-- Value of `sqArc4` at `0`. -/
theorem sqArc4_zero : sqArc4 0 = (1, -1) := by unfold sqArc4; norm_num

/-- Value of `sqArc4` at `1`. -/
theorem sqArc4_one : sqArc4 1 = (1, 1) := by unfold sqArc4; norm_num

/-- Value of `sqArc4` at `2`. -/
theorem sqArc4_two : sqArc4 2 = (-1, 1) := by unfold sqArc4; norm_num

/-- Value of `sqArc4` at `3`. -/
theorem sqArc4_three : sqArc4 3 = (-1, -1) := by unfold sqArc4; norm_num

/-- Value of `sqArc4` along the right edge `{1} × [-1, 1]`. -/
theorem sqArc4_right {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : sqArc4 ((y + 1) / 2) = (1, y) := by
  unfold sqArc4
  have hle : (y + 1) / 2 ≤ 1 := by linarith [hy.2]
  simp only [hle, ↓reduceIte]; exact Prod.ext rfl (by ring)

/-- Value of `sqArc4` along the left edge `{-1} × [-1, 1]`. -/
theorem sqArc4_left {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : sqArc4 ((5 - y) / 2) = (-1, y) := by
  unfold sqArc4
  by_cases hy1 : y = 1
  · subst hy1; norm_num
  · have h1 : ¬ (5 - y) / 2 ≤ 1 := by linarith [hy.2]
    have h2 : ¬ (5 - y) / 2 ≤ 2 := by linarith [lt_of_le_of_ne hy.2 hy1]
    have h3 : (5 - y) / 2 ≤ 3 := by linarith [hy.1]
    simp only [h1, h2, h3, ↓reduceIte]; exact Prod.ext rfl (by ring)

end

end Papers.arxiv_2405_21034
