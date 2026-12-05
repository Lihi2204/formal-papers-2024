module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Robert Burlacu, Alexander
   Martin, "Parabolic Approximation & Relaxation for MINLP", arXiv:2407.06143 (v1),
   https://arxiv.org/abs/2407.06143. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06143.Defs
public import Papers.arxiv_2407_06143.ParaboloidBounds
public import Papers.arxiv_2407_06143.BoxIntegralBound

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MIP Existence and Global Approximation Correctness

Formalization of the three main MIP approximation theorems of Göß, Burlacu, and Martin
(`arXiv:2407.06143v1`) under standard Lean axioms, together with an explicit joint
intended-domain non-vacuity witness on `[0, 1]²`.

## Main declarations

- `Papers.arxiv_2407_06143.existenceParaboloid`, `existenceParaboloid_apply`,
  `existenceParaboloid_partialDeriv`: explicit grid-centered concave paraboloid used in
  Theorem `thm:upper-bound-K`.
- `Papers.arxiv_2407_06143.exists_zeroObj_isApproxMipOptimal_of_bigM` and
  `Papers.arxiv_2407_06143.exists_zeroObj_isApproxMipOptimal`: Theorem `thm:upper-bound-K`
  (zero-objective MIP optimality for `K = |𝒢_ε| = ∏ i, (m i + 1)` grid points), certifying
  both the repaired and literal MIP feasibility predicates.
- `Papers.arxiv_2407_06143.isEpsBelowApprox_of_mip_c1`,
  `Papers.arxiv_2407_06143.isEpsBelowApprox_of_isApproxMipFeasible`,
  `Papers.arxiv_2407_06143.epsBelowApprox_subBox_of_raw_interior`: Theorem `thm:correctness-1`
  (`(C1)` global `ε`-below approximation from `(5b)`–`(5d)` and `(5i)`), plus local sufficiency
  of the un-repaired `(5d)` on strictly interior sub-boxes.
- `Papers.arxiv_2407_06143.isOneSidedUnderestimator_of_mip_c2`,
  `Papers.arxiv_2407_06143.isOneSidedUnderestimator_of_isApproxMipFeasible`,
  `Papers.arxiv_2407_06143.isParabolicApprox_of_isApproxMipFeasible_zeroObj`: Theorem
  `thm:correctness-2` (`(C2)` one-sided underestimator from `(5e)`–`(5k)` with objective zero)
  and combined global parabolic approximation `(C1) ∧ (C2)`.
- `Papers.arxiv_2407_06143.nonvacuity_2d_mip`: joint non-vacuity on `[0, 1]²` with
  `f x = x 0 - x 1`, `L = 1`, `ε = 12`, `δ = 6`, `ν = 1 / 4`, `Δ = 1`, `m = ![1, 1]`, `K = 4`,
  `C = 2`.

## Source correspondence

Corresponds to `arXiv:2407.06143v1`:

- `approximation.tex` (Theorem `thm:upper-bound-K`, lines 124–133) and
  `appendix.tex` (§A.1 `subsec:proof-thm-existence`, lines 3–94).
- `approximation.tex` (Theorem `thm:correctness-1`, lines 208–254; Theorem `thm:correctness-2`,
  lines 259–288).
-/

@[expose] public section

namespace Papers.arxiv_2407_06143

open MeasureTheory Set
open scoped NNReal

/-! ### Existence of a Zero-Objective Optimal MIP Solution (`thm:upper-bound-K`) -/

/-- Explicit concave paraboloid centered at a grid point `t` with quadratic curvature
`-(L / Δ)`, slope `2 * (L / Δ) * (t i - x i)`, and value `f t - δ` at `t`. -/
noncomputable def existenceParaboloid {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L Δ δ : ℝ)
    (t : Fin n → ℝ) : Paraboloid n where
  quad := fun _ ↦ -(L / Δ)
  lin := fun i ↦ 2 * (L / Δ) * t i
  const := f t - δ - ∑ i : Fin n, (L / Δ) * (t i) ^ 2

@[simp]
theorem existenceParaboloid_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L Δ δ : ℝ)
    (t x : Fin n → ℝ) :
    existenceParaboloid f L Δ δ t x =
      f t - δ - ∑ i : Fin n, (L / Δ) * (x i - t i) ^ 2 := by
  rw [Paraboloid.apply_eq]
  dsimp only [existenceParaboloid]
  have hsum :
      ∑ i : Fin n, -(L / Δ) * (x i) ^ 2 + ∑ i : Fin n, 2 * (L / Δ) * t i * x i -
          ∑ i : Fin n, (L / Δ) * (t i) ^ 2 =
        -(∑ i : Fin n, (L / Δ) * (x i - t i) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

@[simp]
theorem existenceParaboloid_partialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L Δ δ : ℝ)
    (t : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    (existenceParaboloid f L Δ δ t).partialDeriv i x = 2 * (L / Δ) * (t i - x i) := by
  rw [Paraboloid.partialDeriv_def]
  dsimp only [existenceParaboloid]
  ring

private theorem complete_square_quad_sub_lin {L Δ u : ℝ} (hL : 0 ≤ L) (hΔ : 0 < Δ) :
    -(L * Δ / 4) ≤ (L / Δ) * u ^ 2 - L * u := by
  have hsq : 0 ≤ (L / Δ) * (u - Δ / 2) ^ 2 := mul_nonneg (div_nonneg hL hΔ.le) (sq_nonneg _)
  have heq : (L / Δ) * u ^ 2 - L * u = (L / Δ) * (u - Δ / 2) ^ 2 - L * Δ / 4 := by
    field_simp [hΔ.ne']
    ring
  linarith

private theorem existenceParaboloid_le_sub_nu_eps {n : ℕ} [NeZero n]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {ε δ ν Δ : ℝ} (hδ_pos : 0 < δ) (hδε : δ < ε) (hν : ν = δ / (2 * ε))
    (hΔ_pos : 0 < Δ) (hΔ3 : Δ ≤ 2 * δ / ((n : ℝ) * (L : ℝ)))
    {t x : Fin n → ℝ} (ht : t ∈ BoxIntegral.Box.Icc D) (hx : x ∈ BoxIntegral.Box.Icc D) :
    existenceParaboloid f (L : ℝ) Δ δ t x ≤ f x - ν * ε := by
  have hε_pos : 0 < ε := hδ_pos.trans hδε
  have hlip : f t - f x ≤ ∑ i : Fin n, (L : ℝ) * |x i - t i| := by
    have h1 := hf.abs_sub_le ht hx
    have h2 : f t - f x ≤ |f t - f x| := le_abs_self _
    have hl1 : l1Norm (t - x) = ∑ i : Fin n, |x i - t i| := by
      rw [l1Norm_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, abs_sub_comm]
    rw [hl1, Finset.mul_sum] at h1
    exact h2.trans h1
  have hcoord :
      ∑ i : Fin n, (-(((L : ℝ) * Δ) / 4)) ≤
        ∑ i : Fin n, (((L : ℝ) / Δ) * (x i - t i) ^ 2 - (L : ℝ) * |x i - t i|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs (x i - t i)]
    exact complete_square_quad_sub_lin hL.le hΔ_pos
  have hsum_const : ∑ _i : Fin n, (-(((L : ℝ) * Δ) / 4)) = -((n : ℝ) * ((L : ℝ) * Δ / 4)) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const, Finset.sum_sub_distrib] at hcoord
  have hnu_eps : ν * ε = δ / 2 := by
    rw [hν]
    field_simp [hε_pos.ne']
  have hnL_pos : (0 : ℝ) < (n : ℝ) * (L : ℝ) := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    exact mul_pos hn hL
  have hquarter : (n : ℝ) * ((L : ℝ) * Δ / 4) ≤ δ / 2 := by
    have hmul : Δ * ((n : ℝ) * (L : ℝ)) ≤ 2 * δ := (le_div_iff₀ hnL_pos).mp hΔ3
    linarith
  rw [existenceParaboloid_apply]
  linarith

private theorem abs_coord_sub_le_box_norm {n : ℕ} {D : BoxIntegral.Box (Fin n)}
    {x y : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc D) (hy : y ∈ BoxIntegral.Box.Icc D)
    (i : Fin n) : |x i - y i| ≤ ‖D.upper - D.lower‖ := by
  rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hx hy
  have hdiff : |x i - y i| ≤ D.upper i - D.lower i :=
    abs_sub_le_iff.mpr ⟨by linarith [hx.2 i, hy.1 i], by linarith [hy.2 i, hx.1 i]⟩
  have hnorm : D.upper i - D.lower i ≤ ‖D.upper - D.lower‖ := by
    have hle : |(D.upper - D.lower) i| ≤ ‖D.upper - D.lower‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (D.upper - D.lower) i
    rwa [Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (D.lower_lt_upper i).le)] at hle
  exact hdiff.trans hnorm

/-! ### Validity of Condition `(C1)` (`thm:correctness-1`) -/

private theorem l1LipschitzOn_finset_sup' {n : ℕ} {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    {L_g : ℝ≥0} {g : ι → (Fin n → ℝ) → ℝ} {D' : Set (Fin n → ℝ)}
    (hg : ∀ l ∈ s, l1LipschitzOn L_g (g l) D') :
    l1LipschitzOn L_g (fun x ↦ s.sup' hne fun l ↦ g l x) D' := by
  rw [l1LipschitzOn_iff]
  have hle : ∀ x ∈ D', ∀ y ∈ D',
      (s.sup' hne fun l ↦ g l x) - (s.sup' hne fun l ↦ g l y) ≤ (L_g : ℝ) * l1Norm (x - y) := by
    intro x hx y hy
    obtain ⟨lx, hlx, hlx_eq⟩ := Finset.exists_mem_eq_sup' hne fun l ↦ g l x
    have hly : g lx y ≤ s.sup' hne fun l ↦ g l y := Finset.le_sup' (fun l ↦ g l y) hlx
    have hlip : |g lx x - g lx y| ≤ (L_g : ℝ) * l1Norm (x - y) := (hg lx hlx).abs_sub_le hx hy
    linarith [le_abs_self (g lx x - g lx y)]
  intro x hx y hy
  have hnorm_symm : l1Norm (y - x) = l1Norm (x - y) := by
    rw [l1Norm_def, l1Norm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, abs_sub_comm]
  exact abs_sub_le_iff.mpr ⟨hle x hx y hy, (hle y hy x hx).trans_eq (by rw [hnorm_symm])⟩

private theorem epsBelowApprox_subBox_of_vertex_slope {n K : ℕ} [NeZero n] [NeZero K]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {ε δ : ℝ} {Δt : Fin n → ℝ} {mt : Fin n → ℕ}
    (hΔt : ∀ i, 0 < Δt i) (hmt : ∀ i, D.upper i - D.lower i = (mt i : ℝ) * Δt i)
    (hΔt_sum : ∑ i, Δt i ≤ ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))))
    {M₁ : ℝ} {p : Fin K → Paraboloid n} {s : Fin K → (Fin n → ℝ) → ℝ}
    (h5b : ∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, f t - δ - M₁ * (1 - s l t) ≤ p l t)
    (h5c : ∀ t ∈ gridSet D.lower Δt mt, 1 ≤ ∑ l : Fin K, s l t)
    (h5i : ∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, Optimization.IsBinary (s l t))
    {t : Fin n → ℝ} (ht : t ∈ gridHalfOpenSet D Δt mt)
    (hslope : ∀ v₀ ∈ boxVertices t (t + Δt), ∀ l : Fin K, s l v₀ = 1 →
      ∀ i : Fin n, |(p l).partialDeriv i t| ≤ 2 * (L : ℝ) ∧
        |(p l).partialDeriv i (t + Δt)| ≤ 2 * (L : ℝ)) :
    ∀ x ∈ subBox t Δt, f x - ε ≤ maxParaboloid p x := by
  classical
  have hvert_exists : ∀ v₀ ∈ boxVertices t (t + Δt), ∃ l : Fin K, s l v₀ = 1 := by
    intro v₀ hv₀
    have hv₀_grid : v₀ ∈ gridSet D.lower Δt mt :=
      boxVertices_subBox_subset_gridSet hΔt hmt ht hv₀
    by_contra hnone
    push Not at hnone
    have hzero : ∑ l : Fin K, s l v₀ = 0 := Finset.sum_eq_zero fun l _ ↦
      (h5i l v₀ hv₀_grid).eq_zero_of_ne_one (hnone l)
    linarith [h5c v₀ hv₀_grid]
  let I_t : Finset (Fin K) :=
    Finset.univ.filter fun l ↦ ∃ v₀ ∈ boxVertices t (t + Δt), s l v₀ = 1
  have ht_vert : t ∈ boxVertices t (t + Δt) := by
    rw [mem_boxVertices_iff]
    exact fun _ ↦ Or.inl rfl
  have hne : I_t.Nonempty := by
    obtain ⟨l₀, hl₀⟩ := hvert_exists t ht_vert
    exact ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, t, ht_vert, hl₀⟩⟩
  let q : (Fin n → ℝ) → ℝ := fun x ↦ I_t.sup' hne fun l ↦ p l x
  have hq_lip : l1LipschitzOn (2 * L) q (subBox t Δt) := by
    refine l1LipschitzOn_finset_sup' I_t hne fun l hl ↦ ?_
    obtain ⟨v₀, hv₀, hsl⟩ := (Finset.mem_filter.mp hl).2
    have h2L : (NNReal.mk (2 * (L : ℝ)) (by positivity)) = 2 * L :=
      NNReal.eq (by simp)
    have hsub_eq : subBox t Δt = Set.Icc t (t + Δt) := by
      ext x
      simp only [mem_subBox_iff, Set.mem_Icc, Pi.le_def, Pi.add_apply]
      exact forall_and
    rw [hsub_eq, ← h2L]
    exact (p l).l1LipschitzOn_of_endpoints (by positivity) (hslope v₀ hv₀ l hsl)
  let g : (Fin n → ℝ) → ℝ := fun x ↦ q x - (f x - δ)
  have hf_sub : l1LipschitzOn L f (subBox t Δt) :=
    hf.mono le_rfl (subBox_subset_Icc hΔt hmt ht)
  have hg_lip : l1LipschitzOn (3 * L) g (subBox t Δt) := by
    have h3L : 2 * L + L = 3 * L := by ring
    simpa only [h3L] using hq_lip.sub (hf_sub.sub_const δ)
  have hg_vert : ∀ v₀ ∈ boxVertices t (t + Δt), 0 ≤ g v₀ := by
    intro v₀ hv₀
    obtain ⟨l, hl⟩ := hvert_exists v₀ hv₀
    have hl_mem : l ∈ I_t := Finset.mem_filter.mpr ⟨Finset.mem_univ l, v₀, hv₀, hl⟩
    have hv₀_grid : v₀ ∈ gridSet D.lower Δt mt :=
      boxVertices_subBox_subset_gridSet hΔt hmt ht hv₀
    have hpb := h5b l v₀ hv₀_grid
    rw [hl, sub_self, mul_zero, sub_zero] at hpb
    have hle : p l v₀ ≤ q v₀ := Finset.le_sup' (fun j ↦ p j v₀) hl_mem
    dsimp only [g]
    linarith
  have ht_le : t ≤ t + Δt := fun i ↦ le_add_of_nonneg_right (hΔt i).le
  have hlow := (min_ge_neg_l1Lipschitz_box ht_le hg_lip hg_vert).1
  have hl1_dt : l1Norm ((t + Δt) - t) = ∑ i : Fin n, Δt i := by
    rw [l1Norm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left, abs_of_pos (hΔt i)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hbound :
      ((3 * L : ℝ≥0) : ℝ) * (n : ℝ) / ((n : ℝ) + 1) * l1Norm ((t + Δt) - t) ≤ ε - δ := by
    rw [hl1_dt]
    have hcoeff : 0 ≤ (3 * (L : ℝ)) * (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hΔt_sum hcoeff
    have heq : (3 * (L : ℝ)) * (n : ℝ) / ((n : ℝ) + 1) *
        (((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ)))) = ε - δ := by
      field_simp [hL.ne', hn_pos.ne']
    push_cast
    linarith
  intro x hx
  have hgx := hlow x hx
  have hq_le_max : q x ≤ maxParaboloid p x :=
    Finset.sup'_le hne _ fun l _ ↦ le_maxParaboloid p l x
  dsimp only [g] at hgx
  linarith

/-- Theorem `thm:correctness-1` (`approximation.tex:208-254`):
any solution satisfying the repaired constraints `(5b)`–`(5d)` and `(5i)` with `Δt` fulfilling
`(2)` satisfies condition `(C1)`. -/
theorem isEpsBelowApprox_of_mip_c1 {n K : ℕ} [NeZero n] [NeZero K]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {ε δ : ℝ} {Δt : Fin n → ℝ} {mt : Fin n → ℕ}
    (hΔt : ∀ i, 0 < Δt i) (hmt : ∀ i, D.upper i - D.lower i = (mt i : ℝ) * Δt i)
    (hΔt_sum : ∑ i, Δt i ≤ ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))))
    {M₁ M₂ : ℝ} {p : Fin K → Paraboloid n} {s : Fin K → (Fin n → ℝ) → ℝ}
    (h5b : ∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, f t - δ - M₁ * (1 - s l t) ≤ p l t)
    (h5c : ∀ t ∈ gridSet D.lower Δt mt, 1 ≤ ∑ l : Fin K, s l t)
    (h5d : ∀ l : Fin K, ∀ i : Fin n, ∀ t ∈ gridSet D.lower Δt mt,
      ∀ t' ∈ insert t (neighborSet D.lower Δt mt t),
        |(p l).partialDeriv i t'| ≤ 2 * (L : ℝ) + M₂ * (1 - s l t))
    (h5i : ∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, Optimization.IsBinary (s l t)) :
    IsEpsBelowApprox p f (BoxIntegral.Box.Icc D) ε := by
  classical
  rw [isEpsBelowApprox_iff]
  intro x hx
  obtain ⟨t, ht, hx_sub⟩ := exists_gridHalfOpen_subBox hΔt hmt hx
  refine epsBelowApprox_subBox_of_vertex_slope hL hf hΔt hmt hΔt_sum h5b h5c h5i ht ?_ x hx_sub
  intro v₀ hv₀ l hsl i
  have hv₀_grid : v₀ ∈ gridSet D.lower Δt mt :=
    boxVertices_subBox_subset_gridSet hΔt hmt ht hv₀
  let u : Fin n → ℝ := fun j ↦ if v₀ j = t j then 1 else -1
  let w : Fin n → ℝ := fun j ↦ v₀ j + u j * Δt j
  have hv₀_coord := mem_boxVertices_iff.mp hv₀
  have hw_vert : w ∈ boxVertices t (t + Δt) := by
    rw [mem_boxVertices_iff]
    intro j
    dsimp only [w, u]
    rcases hv₀_coord j with hj | hj
    · right
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, hj, one_mul, Pi.add_apply]
    · left
      have hne : v₀ j ≠ t j := by rw [hj, Pi.add_apply]; linarith [hΔt j]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hj, Pi.add_apply]
      ring
  have hw_nei : w ∈ neighborSet D.lower Δt mt v₀ := by
    rw [mem_neighborSet_iff]
    refine ⟨boxVertices_subBox_subset_gridSet hΔt hmt ht hw_vert, u, fun j ↦ ?_, rfl⟩
    dsimp only [u]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hv₀_bd : |(p l).partialDeriv i v₀| ≤ 2 * (L : ℝ) := by
    have h := h5d l i v₀ hv₀_grid v₀ (Set.mem_insert _ _)
    rwa [hsl, sub_self, mul_zero, add_zero] at h
  have hw_bd : |(p l).partialDeriv i w| ≤ 2 * (L : ℝ) := by
    have h := h5d l i v₀ hv₀_grid w (Set.mem_insert_of_mem _ hw_nei)
    rwa [hsl, sub_self, mul_zero, add_zero] at h
  rcases hv₀_coord i with hi | hi
  · have hwi : w i = (t + Δt) i := by
      dsimp only [w, u]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hi, one_mul, Pi.add_apply]
    have h1 : (p l).partialDeriv i t = (p l).partialDeriv i v₀ := by
      rw [Paraboloid.partialDeriv_def, Paraboloid.partialDeriv_def, hi]
    have h2 : (p l).partialDeriv i (t + Δt) = (p l).partialDeriv i w := by
      rw [Paraboloid.partialDeriv_def, Paraboloid.partialDeriv_def, hwi]
    exact ⟨h1 ▸ hv₀_bd, h2 ▸ hw_bd⟩
  · have hne : v₀ i ≠ t i := by rw [hi, Pi.add_apply]; linarith [hΔt i]
    have hwi : w i = t i := by
      dsimp only [w, u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hi, Pi.add_apply]
      ring
    have h1 : (p l).partialDeriv i t = (p l).partialDeriv i w := by
      rw [Paraboloid.partialDeriv_def, Paraboloid.partialDeriv_def, hwi]
    have h2 : (p l).partialDeriv i (t + Δt) = (p l).partialDeriv i v₀ := by
      rw [Paraboloid.partialDeriv_def, Paraboloid.partialDeriv_def, hi]
    exact ⟨h1 ▸ hw_bd, h2 ▸ hv₀_bd⟩

/-- Wrapper for Theorem `thm:correctness-1` from `IsApproxMipFeasible`. -/
theorem isEpsBelowApprox_of_isApproxMipFeasible {n K : ℕ} [NeZero n] [NeZero K]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {ε δ ν C : ℝ} {Δt Δd : Fin n → ℝ} {mt md : Fin n → ℕ}
    (hΔt : ∀ i, 0 < Δt i) (hmt : ∀ i, D.upper i - D.lower i = (mt i : ℝ) * Δt i)
    (hΔt_sum : ∑ i, Δt i ≤ ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))))
    {M₁ M₂ : ℝ} {p : Fin K → Paraboloid n} {s v : Fin K → (Fin n → ℝ) → ℝ}
    (hfeas : IsApproxMipFeasible (n := n) (K := K)
      D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ p s v) :
    IsEpsBelowApprox p f (BoxIntegral.Box.Icc D) ε :=
  isEpsBelowApprox_of_mip_c1 hL hf hΔt hmt hΔt_sum
    hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.2.2.2.2.1

/-- On any strictly interior sub-box `subBox (gridPoint D.lower Δt k) Δt` with
`1 ≤ k i` and `k i + 1 < mt i` for all `i`, even the literal un-repaired constraint `(5d)`
(`t' ∈ neighborSet ...`) already suffices for the `(C1)` bound on that sub-box. -/
theorem epsBelowApprox_subBox_of_raw_interior {n K : ℕ} [NeZero n] [NeZero K]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {ε δ : ℝ} {Δt : Fin n → ℝ} {mt : Fin n → ℕ}
    (hΔt : ∀ i, 0 < Δt i) (hmt : ∀ i, D.upper i - D.lower i = (mt i : ℝ) * Δt i)
    (hΔt_sum : ∑ i, Δt i ≤ ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))))
    {M₁ M₂ : ℝ} {p : Fin K → Paraboloid n} {s : Fin K → (Fin n → ℝ) → ℝ}
    (h5b : ∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, f t - δ - M₁ * (1 - s l t) ≤ p l t)
    (h5c : ∀ t ∈ gridSet D.lower Δt mt, 1 ≤ ∑ l : Fin K, s l t)
    (h5d_raw : ∀ l : Fin K, ∀ i : Fin n, ∀ t ∈ gridSet D.lower Δt mt,
      ∀ t' ∈ neighborSet D.lower Δt mt t,
        |(p l).partialDeriv i t'| ≤ 2 * (L : ℝ) + M₂ * (1 - s l t))
    (h5i : ∀ l : Fin K, ∀ t ∈ gridSet D.lower Δt mt, Optimization.IsBinary (s l t))
    {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i ∧ k i + 1 < mt i) :
    ∀ x ∈ subBox (gridPoint D.lower Δt k) Δt, f x - ε ≤ maxParaboloid p x := by
  classical
  let t : Fin n → ℝ := gridPoint D.lower Δt k
  have ht : t ∈ gridHalfOpenSet D Δt mt := by
    rw [mem_gridHalfOpenSet_iff_exists_lt hΔt hmt]
    exact fun i ↦ ⟨k i, Nat.lt_of_succ_lt (hk i).2, rfl⟩
  refine epsBelowApprox_subBox_of_vertex_slope hL hf hΔt hmt hΔt_sum h5b h5c h5i ht ?_
  intro v₀ hv₀ l hsl i
  have hv₀_grid : v₀ ∈ gridSet D.lower Δt mt :=
    boxVertices_subBox_subset_gridSet hΔt hmt ht hv₀
  have hv₀_coord := mem_boxVertices_iff.mp hv₀
  let kv : Fin n → ℕ := fun j ↦ if v₀ j = t j then k j else k j + 1
  have hv₀_eq : ∀ j, v₀ j = D.lower j + (kv j : ℝ) * Δt j := by
    intro j
    dsimp only [kv]
    rcases hv₀_coord j with hj | hj
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, hj, gridPoint_apply]
    · have hne : v₀ j ≠ t j := by rw [hj, Pi.add_apply]; linarith [hΔt j]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hj, Pi.add_apply, gridPoint_apply,
        Nat.cast_add, Nat.cast_one]
      ring
  have hkv_bd : ∀ j, 1 ≤ kv j ∧ kv j + 1 ≤ mt j := by
    intro j
    dsimp only [kv]
    split_ifs
    · exact ⟨(hk j).1, (hk j).2.le⟩
    · exact ⟨by omega, (hk j).2⟩
  let wMinus : Fin n → ℝ := fun j ↦ v₀ j - Δt j
  let wPlus : Fin n → ℝ := fun j ↦ v₀ j + Δt j
  have hwMinus_nei : wMinus ∈ neighborSet D.lower Δt mt v₀ := by
    rw [mem_neighborSet_iff]
    refine ⟨?_, fun _ ↦ -1, fun _ ↦ Or.inl rfl, ?_⟩
    · rw [mem_gridSet_iff]
      intro j
      have hbd := hkv_bd j
      refine ⟨kv j - 1, by omega, ?_⟩
      dsimp only [wMinus]
      have hsub : ((kv j - 1 : ℕ) : ℝ) = (kv j : ℝ) - 1 := by
        rw [Nat.cast_sub hbd.1, Nat.cast_one]
      rw [hsub, hv₀_eq j]
      ring
    · ext j; dsimp only [wMinus]; ring
  have hwPlus_nei : wPlus ∈ neighborSet D.lower Δt mt v₀ := by
    rw [mem_neighborSet_iff]
    refine ⟨?_, fun _ ↦ 1, fun _ ↦ Or.inr rfl, ?_⟩
    · rw [mem_gridSet_iff]
      intro j
      refine ⟨kv j + 1, (hkv_bd j).2, ?_⟩
      dsimp only [wPlus]
      rw [Nat.cast_add, Nat.cast_one, hv₀_eq j]
      ring
    · ext j; dsimp only [wPlus]; ring
  have hbound : ∀ j : Fin n,
      |(p l).partialDeriv j wMinus| ≤ 2 * (L : ℝ) ∧
        |(p l).partialDeriv j wPlus| ≤ 2 * (L : ℝ) := by
    intro j
    have h1 : |(p l).partialDeriv j wMinus| ≤ 2 * (L : ℝ) := by
      have h := h5d_raw l j v₀ hv₀_grid wMinus hwMinus_nei
      rwa [hsl, sub_self, mul_zero, add_zero] at h
    have h2 : |(p l).partialDeriv j wPlus| ≤ 2 * (L : ℝ) := by
      have h := h5d_raw l j v₀ hv₀_grid wPlus hwPlus_nei
      rwa [hsl, sub_self, mul_zero, add_zero] at h
    exact ⟨h1, h2⟩
  have ht_mem : t ∈ Set.Icc wMinus wPlus := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only [wMinus, wPlus]
    · rcases hv₀_coord j with hj | hj
      · rw [hj]; linarith [hΔt j]
      · rw [hj, Pi.add_apply]; linarith [hΔt j]
    · rcases hv₀_coord j with hj | hj
      · rw [hj]; linarith [hΔt j]
      · rw [hj, Pi.add_apply]; linarith [hΔt j]
  have ht_hi_mem : t + Δt ∈ Set.Icc wMinus wPlus := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only [wMinus, wPlus] <;> rw [Pi.add_apply]
    · rcases hv₀_coord j with hj | hj
      · rw [hj]; linarith [hΔt j]
      · rw [hj, Pi.add_apply]; linarith [hΔt j]
    · rcases hv₀_coord j with hj | hj
      · rw [hj]
      · rw [hj, Pi.add_apply]; linarith [hΔt j]
  exact ⟨(p l).partialDeriv_abs_le_of_endpoints hbound ht_mem i,
    (p l).partialDeriv_abs_le_of_endpoints hbound ht_hi_mem i⟩

/-! ### Validity of Condition `(C2)` (`thm:correctness-2`) -/

/-- Theorem `thm:correctness-2` (`approximation.tex:259-288`):
any solution satisfying `(5e)`–`(5h)` and `(5k)` with objective value zero and `Δd` fulfilling
`(3)` satisfies condition `(C2)` (`IsOneSidedUnderestimator`). -/
theorem isOneSidedUnderestimator_of_mip_c2 {n K : ℕ} [NeZero n] [NeZero K]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {C ε ν : ℝ} (hC : 0 ≤ C) (hCL : 0 < C + (L : ℝ))
    {Δd : Fin n → ℝ} {md : Fin n → ℕ}
    (hΔd : ∀ i, 0 < Δd i) (hmd : ∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i)
    (hΔd_bound : ∀ i, Δd i ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))))
    {p : Fin K → Paraboloid n} {v : Fin K → (Fin n → ℝ) → ℝ}
    (h5e : ∀ l : Fin K, ∀ d ∈ gridSet D.lower Δd md, p l d ≤ f d - ν * ε)
    (h5f : ∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D Δd md,
      (∫ x in subBox d Δd, p l x - (f x - ν * ε)) ≤ v l d)
    (h5g : ∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.lower| ≤ C)
    (h5h : ∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.upper| ≤ C)
    (h5k : ∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D Δd md, 0 ≤ v l d)
    (hobj : approxMipObjective D Δd md v = 0) :
    IsOneSidedUnderestimator p f (BoxIntegral.Box.Icc D) := by
  rw [isOneSidedUnderestimator_iff_forall]
  intro l x hx
  obtain ⟨d, hd, hx_sub⟩ := exists_gridHalfOpen_subBox hΔd hmd hx
  let D' : BoxIntegral.Box (Fin n) :=
    ⟨d, d + Δd, fun i ↦ by rw [Pi.add_apply]; linarith [hΔd i]⟩
  have hD'_eq : BoxIntegral.Box.Icc D' = subBox d Δd := by
    ext y
    simp only [BoxIntegral.Box.Icc_def, Set.mem_Icc, mem_subBox_iff, D']
    exact forall_and.symm
  let g : (Fin n → ℝ) → ℝ := fun y ↦ p l y - (f y - ν * ε)
  have hp_lip : l1LipschitzOn (NNReal.mk C hC) (p l) (BoxIntegral.Box.Icc D') := by
    have hp_D : l1LipschitzOn (NNReal.mk C hC) (p l) (BoxIntegral.Box.Icc D) := by
      rw [BoxIntegral.Box.Icc_def]
      exact (p l).l1LipschitzOn_of_endpoints hC fun i ↦ ⟨h5g l i, h5h l i⟩
    refine hp_D.mono le_rfl ?_
    rw [hD'_eq]
    exact subBox_subset_Icc hΔd hmd hd
  have hf_lip : l1LipschitzOn L (fun y ↦ f y - ν * ε) (BoxIntegral.Box.Icc D') := by
    have hf_sub : l1LipschitzOn L f (BoxIntegral.Box.Icc D') := by
      refine hf.mono le_rfl ?_
      rw [hD'_eq]
      exact subBox_subset_Icc hΔd hmd hd
    exact hf_sub.sub_const (ν * ε)
  have hg_lip : l1LipschitzOn (NNReal.mk C hC + L) g (BoxIntegral.Box.Icc D') :=
    hp_lip.sub hf_lip
  have hg_vert : ∀ w ∈ boxVertices D'.lower D'.upper, g w ≤ 0 := by
    intro w hw
    have hw_grid : w ∈ gridSet D.lower Δd md :=
      boxVertices_subBox_subset_gridSet hΔd hmd hd hw
    dsimp only [g]
    linarith [h5e l w hw_grid]
  have hv_zero : v l d = 0 := eq_zero_of_approxMipObjective_eq_zero hΔd hmd h5k hobj l hd
  have hg_int : (∫ y in BoxIntegral.Box.Icc D', g y) ≤ 0 := by
    rw [hD'_eq]
    exact (h5f l d hd).trans_eq hv_zero
  have hmax := (max_le_sqrt_three_sub_one_box hg_lip hg_vert hg_int).1
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hden_pos : 0 < (Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ)) := by
    have h1 : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hsqrt_gt
    positivity
  have hwidth : boxMaxWidth D' ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))) := by
    rw [boxMaxWidth_le_iff]
    intro i
    have heq : D'.upper i - D'.lower i = Δd i := by
      dsimp only [D']
      rw [Pi.add_apply, add_sub_cancel_left]
    rw [heq]
    exact hΔd_bound i
  have hgx := hmax x (hD'_eq.symm ▸ hx_sub)
  have hcoeff : 0 ≤ ((Real.sqrt 3 - 1) / 2) * (n : ℝ) * ((NNReal.mk C hC + L : ℝ≥0) : ℝ) := by
    have h1 : 0 ≤ (Real.sqrt 3 - 1) / 2 := by linarith
    positivity
  have hbound :
      ((Real.sqrt 3 - 1) / 2) * boxMaxWidth D' * (n : ℝ) * ((NNReal.mk C hC + L : ℝ≥0) : ℝ) ≤
        ν * ε := by
    have hmul := mul_le_mul_of_nonneg_left hwidth hcoeff
    have hcoe : ((NNReal.mk C hC + L : ℝ≥0) : ℝ) = C + (L : ℝ) := by simp
    have heq1 :
        ((Real.sqrt 3 - 1) / 2) * (n : ℝ) * ((NNReal.mk C hC + L : ℝ≥0) : ℝ) * boxMaxWidth D' =
          ((Real.sqrt 3 - 1) / 2) * boxMaxWidth D' * (n : ℝ) *
            ((NNReal.mk C hC + L : ℝ≥0) : ℝ) := by ring
    have heq2 :
        ((Real.sqrt 3 - 1) / 2) * (n : ℝ) * ((NNReal.mk C hC + L : ℝ≥0) : ℝ) *
            (2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ)))) =
          ν * ε := by
      rw [hcoe]
      have hne1 : Real.sqrt 3 - 1 ≠ 0 := (sub_pos.mpr hsqrt_gt).ne'
      field_simp [hne1, hn_pos.ne', hCL.ne']
    linarith
  dsimp only [g] at hgx
  linarith

/-- Wrapper for Theorem `thm:correctness-2` from `IsApproxMipFeasible` and objective zero. -/
theorem isOneSidedUnderestimator_of_isApproxMipFeasible {n K : ℕ} [NeZero n] [NeZero K]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {C ε δ ν : ℝ} (hCL : 0 < C + (L : ℝ))
    {Δt Δd : Fin n → ℝ} {mt md : Fin n → ℕ}
    (hΔd : ∀ i, 0 < Δd i) (hmd : ∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i)
    (hΔd_bound : ∀ i, Δd i ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))))
    {M₁ M₂ : ℝ} {p : Fin K → Paraboloid n} {s v : Fin K → (Fin n → ℝ) → ℝ}
    (hfeas : IsApproxMipFeasible (n := n) (K := K)
      D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ p s v)
    (hobj : approxMipObjective D Δd md v = 0) :
    IsOneSidedUnderestimator p f (BoxIntegral.Box.Icc D) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hfeas.2.2.2.2.2.1 0 0)
  exact isOneSidedUnderestimator_of_mip_c2 hf hC hCL hΔd hmd hΔd_bound
    hfeas.2.2.2.1 hfeas.2.2.2.2.1 hfeas.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.1
    hfeas.2.2.2.2.2.2.2.2 hobj

/-- Combined `(C1) ∧ (C2)` global parabolic approximation from zero-objective MIP feasibility. -/
theorem isParabolicApprox_of_isApproxMipFeasible_zeroObj {n K : ℕ} [NeZero n] [NeZero K]
    {D : BoxIntegral.Box (Fin n)} {f : (Fin n → ℝ) → ℝ} {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    {C ε δ ν : ℝ} {Δt Δd : Fin n → ℝ} {mt md : Fin n → ℕ}
    (hΔt : ∀ i, 0 < Δt i) (hmt : ∀ i, D.upper i - D.lower i = (mt i : ℝ) * Δt i)
    (hΔt_sum : ∑ i, Δt i ≤ ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))))
    (hΔd : ∀ i, 0 < Δd i) (hmd : ∀ i, D.upper i - D.lower i = (md i : ℝ) * Δd i)
    (hΔd_bound : ∀ i, Δd i ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))))
    {M₁ M₂ : ℝ} {p : Fin K → Paraboloid n} {s v : Fin K → (Fin n → ℝ) → ℝ}
    (hfeas : IsApproxMipFeasible (n := n) (K := K)
      D f (L : ℝ) ε δ ν C Δt Δd mt md M₁ M₂ p s v)
    (hobj : approxMipObjective D Δd md v = 0) :
    IsParabolicApprox p f (BoxIntegral.Box.Icc D) ε := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hfeas.2.2.2.2.2.1 0 0)
  have hCL : 0 < C + (L : ℝ) := by linarith
  exact ⟨isEpsBelowApprox_of_isApproxMipFeasible hL hf hΔt hmt hΔt_sum hfeas,
    isOneSidedUnderestimator_of_isApproxMipFeasible hf hCL hΔd hmd hΔd_bound hfeas hobj⟩

/-! ### Existence of a Zero-Objective Optimal MIP Solution (`thm:upper-bound-K`) -/

private theorem exists_zeroObj_isApproxMipOptimal_and_raw_of_bigM {n K : ℕ} [NeZero n]
    (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    (ε δ ν C Δ : ℝ) (hδ_pos : 0 < δ) (hδε : δ < ε) (hν : ν = δ / (2 * ε))
    (hC : C = 2 * (L : ℝ) * ‖D.upper - D.lower‖ / Δ)
    (hΔ_pos : 0 < Δ)
    (hΔ1 : Δ ≤ ((n : ℝ) + 1) / (n : ℝ) ^ 2 * ((ε - δ) / (3 * (L : ℝ))))
    (hΔ2 : Δ ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))))
    (hΔ3 : Δ ≤ 2 * δ / ((n : ℝ) * (L : ℝ)))
    (m : Fin n → ℕ) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ)
    (hK : K = (gridFinset D.lower (fun _ ↦ Δ) m).card)
    (M₁ M₂ : ℝ)
    (hM₁ : (L : ℝ) * (n : ℝ) * ‖D.upper - D.lower‖ +
      ((L : ℝ) / Δ) * (n : ℝ) * ‖D.upper - D.lower‖ ^ 2 ≤ M₁)
    (hM₂ : C ≤ M₂) :
    ∃ (p : Fin K → Paraboloid n) (s v : Fin K → (Fin n → ℝ) → ℝ),
      IsZeroObjApproxMipOptimal D f (L : ℝ) ε δ ν C (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v ∧
        IsApproxMipFeasibleRaw D f (L : ℝ) ε δ ν C (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v ∧
        ∀ [NeZero K], IsParabolicApprox p f (BoxIntegral.Box.Icc D) ε := by
  classical
  have hΔ_vec : ∀ _i : Fin n, 0 < Δ := fun _ ↦ hΔ_pos
  have hcard : Fintype.card (gridFinset D.lower (fun _ ↦ Δ) m) = K := by
    rw [Fintype.card_coe, hK]
  let e : Fin K ≃ ↑(gridFinset D.lower (fun _ ↦ Δ) m) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let gPt : Fin K → Fin n → ℝ := fun l ↦ (e l).1
  have hgPt_grid : ∀ l : Fin K, gPt l ∈ gridSet D.lower (fun _ ↦ Δ) m := fun l ↦
    mem_gridFinset_iff.mp (e l).2
  have hgPt_Icc : ∀ l : Fin K, gPt l ∈ BoxIntegral.Box.Icc D := fun l ↦
    gridSet_subset_Icc hΔ_vec hm (hgPt_grid l)
  let p : Fin K → Paraboloid n := fun l ↦ existenceParaboloid f (L : ℝ) Δ δ (gPt l)
  let s : Fin K → (Fin n → ℝ) → ℝ := fun l t ↦ if gPt l = t then 1 else 0
  let v : Fin K → (Fin n → ℝ) → ℝ := fun l d ↦
    if d ∈ gridHalfOpenSet D (fun _ ↦ Δ) m then 0
    else max 0 (∫ x in subBox d (fun _ ↦ Δ), p l x - (f x - ν * ε))
  have h5b : ∀ l : Fin K, ∀ t ∈ gridSet D.lower (fun _ ↦ Δ) m,
      f t - δ - M₁ * (1 - s l t) ≤ p l t := by
    intro l t ht
    dsimp only [p, s]
    split_ifs with hlt
    · rw [hlt, sub_self, mul_zero, sub_zero, existenceParaboloid_apply]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero, sub_zero, le_refl]
    · rw [sub_zero, mul_one, existenceParaboloid_apply]
      have ht_Icc : t ∈ BoxIntegral.Box.Icc D := gridSet_subset_Icc hΔ_vec hm ht
      have hft_sub : f t - f (gPt l) ≤ (L : ℝ) * (n : ℝ) * ‖D.upper - D.lower‖ := by
        have h1 := hf.abs_sub_le ht_Icc (hgPt_Icc l)
        have h2 : f t - f (gPt l) ≤ |f t - f (gPt l)| := le_abs_self _
        have hl1 : l1Norm (t - gPt l) ≤ (n : ℝ) * ‖D.upper - D.lower‖ := by
          rw [l1Norm_def]
          calc ∑ i : Fin n, |(t - gPt l) i|
              ≤ ∑ _i : Fin n, ‖D.upper - D.lower‖ :=
                Finset.sum_le_sum fun i _ ↦ abs_coord_sub_le_box_norm ht_Icc (hgPt_Icc l) i
            _ = (n : ℝ) * ‖D.upper - D.lower‖ := by simp [Finset.sum_const, nsmul_eq_mul]
        calc f t - f (gPt l)
            ≤ |f t - f (gPt l)| := h2
          _ ≤ (L : ℝ) * l1Norm (t - gPt l) := h1
          _ ≤ (L : ℝ) * ((n : ℝ) * ‖D.upper - D.lower‖) :=
              mul_le_mul_of_nonneg_left hl1 hL.le
          _ = (L : ℝ) * (n : ℝ) * ‖D.upper - D.lower‖ := by ring
      have hquad_le :
          ∑ i : Fin n, ((L : ℝ) / Δ) * (t i - gPt l i) ^ 2 ≤
            ((L : ℝ) / Δ) * (n : ℝ) * ‖D.upper - D.lower‖ ^ 2 := by
        have hterm : ∀ i : Fin n,
            ((L : ℝ) / Δ) * (t i - gPt l i) ^ 2 ≤ ((L : ℝ) / Δ) * ‖D.upper - D.lower‖ ^ 2 := by
          intro i
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hL.le hΔ_pos.le)
          rw [← sq_abs (t i - gPt l i)]
          exact sq_le_sq'
            (by linarith [abs_nonneg (t i - gPt l i), norm_nonneg (D.upper - D.lower)])
            (abs_coord_sub_le_box_norm ht_Icc (hgPt_Icc l) i)
        calc ∑ i : Fin n, ((L : ℝ) / Δ) * (t i - gPt l i) ^ 2
            ≤ ∑ _i : Fin n, ((L : ℝ) / Δ) * ‖D.upper - D.lower‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ((L : ℝ) / Δ) * (n : ℝ) * ‖D.upper - D.lower‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
  have h5c : ∀ t ∈ gridSet D.lower (fun _ ↦ Δ) m, 1 ≤ ∑ l : Fin K, s l t := by
    intro t ht
    let l₀ : Fin K := e.symm ⟨t, mem_gridFinset_iff.mpr ht⟩
    have hl₀ : gPt l₀ = t := by
      dsimp only [gPt, l₀]
      rw [Equiv.apply_symm_apply]
    have hs_nonneg : ∀ l : Fin K, 0 ≤ s l t := fun l ↦ by
      dsimp only [s]
      split_ifs <;> norm_num
    have hsl₀ : s l₀ t = 1 := by
      dsimp only [s]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hl₀ h
    calc (1 : ℝ) = s l₀ t := hsl₀.symm
      _ ≤ ∑ l : Fin K, s l t :=
          Finset.single_le_sum (fun l _ ↦ hs_nonneg l) (Finset.mem_univ l₀)
  have h5d : ∀ l : Fin K, ∀ i : Fin n, ∀ t ∈ gridSet D.lower (fun _ ↦ Δ) m,
      ∀ t' ∈ insert t (neighborSet D.lower (fun _ ↦ Δ) m t),
        |(p l).partialDeriv i t'| ≤ 2 * (L : ℝ) + M₂ * (1 - s l t) := by
    intro l i t ht t' ht'
    dsimp only [p, s]
    rw [existenceParaboloid_partialDeriv]
    split_ifs with hlt
    · rw [sub_self, mul_zero, add_zero]
      rcases Set.mem_insert_iff.mp ht' with rfl | hmem
      · rw [hlt, sub_self, mul_zero, abs_zero]
        linarith
      · obtain ⟨_, u, hu, rfl⟩ := (mem_neighborSet_iff).mp hmem
        have hui : |u i| = 1 := by
          rcases hu i with h1 | h1 <;> rw [h1] <;> norm_num
        have hdiff : |gPt l i - (t i + u i * Δ)| = Δ := by
          rw [hlt]
          have heq : t i - (t i + u i * Δ) = -(u i * Δ) := by ring
          rw [heq, abs_neg, abs_mul, hui, one_mul, abs_of_pos hΔ_pos]
        rw [abs_mul, hdiff, abs_of_nonneg (by positivity)]
        have heq2 : 2 * ((L : ℝ) / Δ) * Δ = 2 * (L : ℝ) := by
          field_simp [hΔ_pos.ne']
        exact heq2.le
    · rw [sub_zero, mul_one]
      have ht'_grid : t' ∈ gridSet D.lower (fun _ ↦ Δ) m := by
        rcases Set.mem_insert_iff.mp ht' with rfl | hmem
        · exact ht
        · exact ((mem_neighborSet_iff).mp hmem).1
      have ht'_Icc : t' ∈ BoxIntegral.Box.Icc D := gridSet_subset_Icc hΔ_vec hm ht'_grid
      have hstep : |2 * ((L : ℝ) / Δ) * (gPt l i - t' i)| ≤ C := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc 2 * ((L : ℝ) / Δ) * |gPt l i - t' i|
            ≤ 2 * ((L : ℝ) / Δ) * ‖D.upper - D.lower‖ :=
              mul_le_mul_of_nonneg_left (abs_coord_sub_le_box_norm (hgPt_Icc l) ht'_Icc i)
                (by positivity)
          _ = C := by rw [hC]; ring
      linarith [hstep, hL.le, hM₂]
  have hp_le_Icc : ∀ l : Fin K, ∀ x ∈ BoxIntegral.Box.Icc D, p l x ≤ f x - ν * ε :=
    fun l x hx ↦ existenceParaboloid_le_sub_nu_eps hL hf hδ_pos hδε hν hΔ_pos hΔ3
      (hgPt_Icc l) hx
  have h5e : ∀ l : Fin K, ∀ d ∈ gridSet D.lower (fun _ ↦ Δ) m, p l d ≤ f d - ν * ε :=
    fun l d hd ↦ hp_le_Icc l d (gridSet_subset_Icc hΔ_vec hm hd)
  have h5f_raw : ∀ l : Fin K, ∀ d ∈ gridSet D.lower (fun _ ↦ Δ) m,
      (∫ x in subBox d (fun _ ↦ Δ), p l x - (f x - ν * ε)) ≤ v l d := by
    intro l d _hd
    dsimp only [v]
    split_ifs with hhalf
    · refine MeasureTheory.setIntegral_nonpos measurableSet_Icc fun x hx ↦ ?_
      have hx_Icc : x ∈ BoxIntegral.Box.Icc D := subBox_subset_Icc hΔ_vec hm hhalf hx
      linarith [hp_le_Icc l x hx_Icc]
    · exact le_max_right _ _
  have h5f : ∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D (fun _ ↦ Δ) m,
      (∫ x in subBox d (fun _ ↦ Δ), p l x - (f x - ν * ε)) ≤ v l d := by
    intro l d hd
    have hvd : v l d = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hd h
    rw [hvd]
    refine MeasureTheory.setIntegral_nonpos measurableSet_Icc fun x hx ↦ ?_
    exact sub_nonpos.mpr (hp_le_Icc l x (subBox_subset_Icc hΔ_vec hm hd hx))
  have h5g : ∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.lower| ≤ C := by
    intro l i
    dsimp only [p]
    rw [existenceParaboloid_partialDeriv, abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * ((L : ℝ) / Δ) * |gPt l i - D.lower i|
        ≤ 2 * ((L : ℝ) / Δ) * ‖D.upper - D.lower‖ :=
          mul_le_mul_of_nonneg_left
            (abs_coord_sub_le_box_norm (hgPt_Icc l) (BoxIntegral.Box.lower_mem_Icc D) i)
            (by positivity)
      _ = C := by rw [hC]; ring
  have h5h : ∀ l : Fin K, ∀ i : Fin n, |(p l).partialDeriv i D.upper| ≤ C := by
    intro l i
    dsimp only [p]
    rw [existenceParaboloid_partialDeriv, abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * ((L : ℝ) / Δ) * |gPt l i - D.upper i|
        ≤ 2 * ((L : ℝ) / Δ) * ‖D.upper - D.lower‖ :=
          mul_le_mul_of_nonneg_left
            (abs_coord_sub_le_box_norm (hgPt_Icc l) (BoxIntegral.Box.upper_mem_Icc D) i)
            (by positivity)
      _ = C := by rw [hC]; ring
  have h5i : ∀ l : Fin K, ∀ t ∈ gridSet D.lower (fun _ ↦ Δ) m, Optimization.IsBinary (s l t) :=
    fun l t _ ↦ Optimization.isBinary_ite (gPt l = t)
  have h5k_raw : ∀ l : Fin K, ∀ d ∈ gridSet D.lower (fun _ ↦ Δ) m, 0 ≤ v l d := by
    intro l d _
    dsimp only [v]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have h5k : ∀ l : Fin K, ∀ d ∈ gridHalfOpenSet D (fun _ ↦ Δ) m, 0 ≤ v l d := by
    intro l d hd
    have hvd : v l d = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hd h
    rw [hvd]
  have hfeas : IsApproxMipFeasible (n := n) (K := K) D f (L : ℝ) ε δ ν C
      (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v :=
    ⟨h5b, h5c, h5d, h5e, h5f, h5g, h5h, h5i, h5k⟩
  have hraw : IsApproxMipFeasibleRaw (n := n) (K := K) D f (L : ℝ) ε δ ν C
      (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v :=
    ⟨h5b, h5c, fun l i t ht t' ht' ↦ h5d l i t ht t' (Set.mem_insert_of_mem t ht'),
      h5e, h5f_raw, h5g, h5h, h5i, h5k_raw⟩
  have hobj : approxMipObjective D (fun _ ↦ Δ) m v = 0 := by
    change ∑ l : Fin K, ∑ d ∈ gridHalfOpenFinset D (fun _ ↦ Δ) m, v l d = 0
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_half : d ∈ gridHalfOpenSet D (fun _ ↦ Δ) m :=
      (mem_gridHalfOpenFinset_iff hΔ_vec hm).mp hd
    exact ite_eq_left_iff.mpr fun h ↦ absurd hd_half h
  have hopt : IsZeroObjApproxMipOptimal D f (L : ℝ) ε δ ν C
      (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v := by
    refine ⟨hfeas, hobj, fun p' s' v' hfeas' ↦ ?_⟩
    rw [hobj]
    exact approxMipObjective_nonneg hΔ_vec hm hfeas'.2.2.2.2.2.2.2.2
  have happrox : ∀ [NeZero K], IsParabolicApprox p f (BoxIntegral.Box.Icc D) ε := by
    intro instK
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hΔt_sum : ∑ _i : Fin n, Δ ≤ ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hΔ1 hn_pos.le
      have hsum : ∑ _i : Fin n, Δ = (n : ℝ) * Δ := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have heq : (n : ℝ) * (((n : ℝ) + 1) / (n : ℝ) ^ 2 * ((ε - δ) / (3 * (L : ℝ)))) =
          ((n : ℝ) + 1) / (n : ℝ) * ((ε - δ) / (3 * (L : ℝ))) := by
        field_simp [hn_pos.ne']
      linarith
    exact isParabolicApprox_of_isApproxMipFeasible_zeroObj hL hf hΔ_vec hm hΔt_sum
      hΔ_vec hm (fun _ ↦ hΔ2) hfeas hobj
  exact ⟨p, s, v, hopt, hraw, happrox⟩

/-- Existence of a zero-objective optimal MIP solution for explicit valid big-`M` bounds. -/
theorem exists_zeroObj_isApproxMipOptimal_of_bigM {n K : ℕ} [NeZero n]
    (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    (ε δ ν C Δ : ℝ) (hδ_pos : 0 < δ) (hδε : δ < ε) (hν : ν = δ / (2 * ε))
    (hC : C = 2 * (L : ℝ) * ‖D.upper - D.lower‖ / Δ)
    (hΔ_pos : 0 < Δ)
    (hΔ1 : Δ ≤ ((n : ℝ) + 1) / (n : ℝ) ^ 2 * ((ε - δ) / (3 * (L : ℝ))))
    (hΔ2 : Δ ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))))
    (hΔ3 : Δ ≤ 2 * δ / ((n : ℝ) * (L : ℝ)))
    (m : Fin n → ℕ) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ)
    (hK : K = (gridFinset D.lower (fun _ ↦ Δ) m).card)
    (M₁ M₂ : ℝ)
    (hM₁ : (L : ℝ) * (n : ℝ) * ‖D.upper - D.lower‖ +
      ((L : ℝ) / Δ) * (n : ℝ) * ‖D.upper - D.lower‖ ^ 2 ≤ M₁)
    (hM₂ : C ≤ M₂) :
    ∃ (p : Fin K → Paraboloid n) (s v : Fin K → (Fin n → ℝ) → ℝ),
      IsZeroObjApproxMipOptimal D f (L : ℝ) ε δ ν C (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v := by
  obtain ⟨p, s, v, hopt, _, _⟩ := exists_zeroObj_isApproxMipOptimal_and_raw_of_bigM D f L hL hf
    ε δ ν C Δ hδ_pos hδε hν hC hΔ_pos hΔ1 hΔ2 hΔ3 m hm hK M₁ M₂ hM₁ hM₂
  exact ⟨p, s, v, hopt⟩

/-- Theorem `thm:upper-bound-K` (`approximation.tex:124-133`, `appendix.tex:3-94`):
for uniform grid width `Δ` satisfying the three discretization bounds and
`K = |𝒢_ε| = ∏ i, (m i + 1)`, there exist big-`M` constants `M₁, M₂` and a zero-objective
optimal MIP solution `(p, s, v)` satisfying both the repaired and literal feasibility
predicates. -/
theorem exists_zeroObj_isApproxMipOptimal {n K : ℕ} [NeZero n]
    (D : BoxIntegral.Box (Fin n)) (f : (Fin n → ℝ) → ℝ) (L : ℝ≥0) (hL : 0 < (L : ℝ))
    (hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D))
    (ε δ ν C Δ : ℝ) (hδ_pos : 0 < δ) (hδε : δ < ε) (hν : ν = δ / (2 * ε))
    (hC : C = 2 * (L : ℝ) * ‖D.upper - D.lower‖ / Δ)
    (hΔ_pos : 0 < Δ)
    (hΔ1 : Δ ≤ ((n : ℝ) + 1) / (n : ℝ) ^ 2 * ((ε - δ) / (3 * (L : ℝ))))
    (hΔ2 : Δ ≤ 2 * ν * ε / ((Real.sqrt 3 - 1) * (n : ℝ) * (C + (L : ℝ))))
    (hΔ3 : Δ ≤ 2 * δ / ((n : ℝ) * (L : ℝ)))
    (m : Fin n → ℕ) (hm : ∀ i, D.upper i - D.lower i = (m i : ℝ) * Δ)
    (hK : K = (gridFinset D.lower (fun _ ↦ Δ) m).card) :
    ∃ (M₁ M₂ : ℝ) (p : Fin K → Paraboloid n) (s v : Fin K → (Fin n → ℝ) → ℝ),
      IsZeroObjApproxMipOptimal D f (L : ℝ) ε δ ν C (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v ∧
        IsApproxMipFeasibleRaw D f (L : ℝ) ε δ ν C (fun _ ↦ Δ) (fun _ ↦ Δ) m m M₁ M₂ p s v := by
  let M₁ : ℝ :=
    (L : ℝ) * (n : ℝ) * ‖D.upper - D.lower‖ + ((L : ℝ) / Δ) * (n : ℝ) * ‖D.upper - D.lower‖ ^ 2
  let M₂ : ℝ := C
  obtain ⟨p, s, v, hopt, hraw, _⟩ := exists_zeroObj_isApproxMipOptimal_and_raw_of_bigM D f L hL hf
    ε δ ν C Δ hδ_pos hδε hν hC hΔ_pos hΔ1 hΔ2 hΔ3 m hm hK M₁ M₂ le_rfl le_rfl
  exact ⟨M₁, M₂, p, s, v, hopt, hraw⟩

/-! ### Joint Intended-Domain Non-Vacuity (`[0, 1]²`) -/

/-- Joint intended-domain non-vacuity on `D = [0, 1]²` with non-constant `f x = x 0 - x 1`,
`L = 1`, `ε = 12`, `δ = 6`, `ν = 1 / 4`, `Δ = 1`, `m = ![1, 1]`, `K = 4`, `C = 2`: all
hypotheses of `exists_zeroObj_isApproxMipOptimal`, `isEpsBelowApprox_of_isApproxMipFeasible`, and
`isOneSidedUnderestimator_of_isApproxMipFeasible` hold simultaneously. -/
theorem nonvacuity_2d_mip :
    ((fun x : Fin 2 → ℝ ↦ x 0 - x 1) ![1, 0] ≠ (fun x : Fin 2 → ℝ ↦ x 0 - x 1) ![0, 1]) ∧
      ∃ (M₁ M₂ : ℝ) (p : Fin 4 → Paraboloid 2) (s v : Fin 4 → (Fin 2 → ℝ) → ℝ),
        IsZeroObjApproxMipOptimal ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
          (fun x ↦ x 0 - x 1) (1 : ℝ≥0) 12 6 (1 / 4) 2 (fun _ ↦ 1) (fun _ ↦ 1)
          ![1, 1] ![1, 1] M₁ M₂ p s v ∧
        IsApproxMipFeasibleRaw ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
          (fun x ↦ x 0 - x 1) (1 : ℝ≥0) 12 6 (1 / 4) 2 (fun _ ↦ 1) (fun _ ↦ 1)
          ![1, 1] ![1, 1] M₁ M₂ p s v ∧
        IsParabolicApprox p (fun x ↦ x 0 - x 1)
          (BoxIntegral.Box.Icc ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩) 12 := by
  refine ⟨by norm_num, ?_⟩
  let D : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 - x 1
  let L : ℝ≥0 := 1
  have hL : (0 : ℝ) < (L : ℝ) := by norm_num [L]
  have hf : l1LipschitzOn L f (BoxIntegral.Box.Icc D) := by
    rw [l1LipschitzOn_iff]
    intro x _ y _
    have hl1 : l1Norm (x - y) = |x 0 - y 0| + |x 1 - y 1| := by
      rw [l1Norm_def, Fin.sum_univ_two]
      simp [Pi.sub_apply]
    have htri : |(x 0 - x 1) - (y 0 - y 1)| ≤ |x 0 - y 0| + |x 1 - y 1| := by
      have heq : (x 0 - x 1) - (y 0 - y 1) = (x 0 - y 0) - (x 1 - y 1) := by ring
      rw [heq]
      exact abs_sub _ _
    simpa only [f, L, NNReal.coe_one, one_mul, hl1] using htri
  have hnorm : ‖D.upper - D.lower‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · simp [D]
    · have h0 := norm_le_pi_norm (D.upper - D.lower) 0
      simpa [D] using h0
  have hC : (2 : ℝ) = 2 * (L : ℝ) * ‖D.upper - D.lower‖ / 1 := by
    rw [hnorm]
    norm_num [L]
  have hsqrt_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hΔ2 : (1 : ℝ) ≤ 2 * (1 / 4 : ℝ) * 12 / ((Real.sqrt 3 - 1) * (2 : ℝ) * (2 + (L : ℝ))) := by
    have hden_pos : 0 < (Real.sqrt 3 - 1) * (2 : ℝ) * (2 + (L : ℝ)) := by
      have h1 : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hsqrt_gt
      positivity
    rw [le_div_iff₀ hden_pos]
    norm_num [L]
    linarith
  have hm : ∀ i : Fin 2, D.upper i - D.lower i = ((![1, 1] : Fin 2 → ℕ) i : ℝ) * 1 := by
    intro i
    fin_cases i <;> simp [D]
  have hK : 4 = (gridFinset D.lower (fun _ ↦ (1 : ℝ)) ![1, 1]).card := by
    rw [card_gridFinset (fun _ ↦ one_ne_zero), Fin.prod_univ_two]
    norm_num
  obtain ⟨M₁, M₂, p, s, v, hopt, hraw⟩ := exists_zeroObj_isApproxMipOptimal D f L hL hf
    12 6 (1 / 4) 2 1 (by norm_num) (by norm_num) (by norm_num) hC (by norm_num)
    (by norm_num [L]) hΔ2 (by norm_num [L]) ![1, 1] hm hK
  have hΔ_pos : ∀ _i : Fin 2, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hΔt_sum :
      ∑ _i : Fin 2, (1 : ℝ) ≤ ((2 : ℝ) + 1) / (2 : ℝ) * ((12 - 6) / (3 * (L : ℝ))) := by
    norm_num [L]
  have hΔd_bd : ∀ _i : Fin 2,
      (1 : ℝ) ≤ 2 * (1 / 4 : ℝ) * 12 / ((Real.sqrt 3 - 1) * (2 : ℝ) * (2 + (L : ℝ))) :=
    fun _ ↦ hΔ2
  have hCL : (0 : ℝ) < 2 + (L : ℝ) := by norm_num [L]
  have hc1 : IsEpsBelowApprox p f (BoxIntegral.Box.Icc D) 12 :=
    isEpsBelowApprox_of_isApproxMipFeasible hL hf hΔ_pos hm hΔt_sum hopt.1
  have hc2 : IsOneSidedUnderestimator p f (BoxIntegral.Box.Icc D) :=
    isOneSidedUnderestimator_of_isApproxMipFeasible hf hCL hΔ_pos hm hΔd_bd hopt.1 hopt.2.1
  exact ⟨M₁, M₂, p, s, v, hopt, hraw, ⟨hc1, hc2⟩⟩

end Papers.arxiv_2407_06143
