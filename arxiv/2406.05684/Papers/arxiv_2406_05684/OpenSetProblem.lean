module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Ziemowit Wójcicki,
   "Takagi-van der Waerden functions in metric spaces and its Lipschitz derivatives",
   arXiv:2406.05684v2, https://arxiv.org/abs/2406.05684v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Perfect
public import Papers.arxiv_2406_05684.BorelClassification
public import Papers.arxiv_2406_05684.HermeticSpaces
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The $\ell$-$L$-$\mathbb{L}$-Problem for Open Sets

Formalization of Section 7 of Maslyuchenko and Wójcicki (`arXiv:2406.05684v2`) under standard Lean
axioms, constructing an $\alpha$-Lipschitz distance cutoff function whose zero set is a prescribed
closed set `Gᶜ` and solving the $\ell$-$L$-$\mathbb{L}$-problem for open sets:
* for an open subset `G ⊆ X^d` of a hermetic metric space `X`, there exists a continuous function
  `f : X → ℝ` with `ℓ^∞(f) = L^∞(f) = G` and `𝕃^∞(f) = closure G`;
* for any open subset `G` of a metric space `X` without isolated points (`PerfectSpace X`), there
  exists a continuous function `f : X → ℝ` with `L^∞(f) = G` and `𝕃^∞(f) = closure G`.

## Main declarations

* `cutoffDistFunc`, `cutoffDistFunc_def`, `lipschitzWith_cutoffDistFunc`,
  `cutoffDistFunc_mem_Icc`, `preimage_singleton_zero_cutoffDistFunc`,
  `exists_lipschitzWith_preimage_singleton_zero_eq_compl`: Lemma 7.1 constructing an
  `α`-Lipschitz function `g : X → [0, α]` with `g⁻¹({0}) = Gᶜ`.
* `exists_continuous_littleLipInfiniteSet_eq_bigLipInfiniteSet_eq`: Theorem 7.2 solving the
  $\ell$-$L$-$\mathbb{L}$-problem for open subsets `G ⊆ X^d` of hermetic metric spaces.
* `exists_continuous_bigLipInfiniteSet_eq`: Theorem 7.3 solving the $L$-$\mathbb{L}$-problem for
  open subsets `G` of metric spaces without isolated points.

## Source correspondence

* Section 7, Lemma 7.1 (`main.tex`, lines 879–908).
* Section 7, Theorem 7.2 (`main.tex`, lines 912–960).
* Section 7, Theorem 7.3 (`main.tex`, lines 962–965).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_05684

/-! ### Lipschitz distance cutoff function (Lemma 7.1) -/

/-- The `α`-Lipschitz distance cutoff function `g(x) = α · min(1, d(x, Gᶜ))` (or constant `α`
when `Gᶜ = ∅`) associated with a subset `G ⊆ X` and scale `α : ℝ`. -/
@[nolint defsWithUnderscore]
def cutoffDistFunc {X : Type*} [MetricSpace X] (G : Set X) (α : ℝ) (x : X) : ℝ :=
  by classical exact if Gᶜ = ∅ then α else α * min 1 (Metric.infDist x Gᶜ)

/-- Definitional unfolding of `cutoffDistFunc`. -/
theorem cutoffDistFunc_def {X : Type*} [MetricSpace X] (G : Set X) (α : ℝ) (x : X) :
    cutoffDistFunc G α x =
      by classical exact if Gᶜ = ∅ then α else α * min 1 (Metric.infDist x Gᶜ) := by
  unfold cutoffDistFunc; rfl

/-- When `Gᶜ = ∅`, `cutoffDistFunc G α` equals the constant `α`. -/
@[simp]
theorem cutoffDistFunc_of_compl_eq_empty {X : Type*} [MetricSpace X] {G : Set X} (hG : Gᶜ = ∅)
    (α : ℝ) (x : X) :
    cutoffDistFunc G α x = α := by
  rw [cutoffDistFunc_def]
  classical
  split_ifs
  rfl

/-- When `Gᶜ ≠ ∅`, `cutoffDistFunc G α x = α * min 1 (Metric.infDist x Gᶜ)`. -/
@[simp]
theorem cutoffDistFunc_of_compl_ne_empty {X : Type*} [MetricSpace X] {G : Set X} (hG : Gᶜ ≠ ∅)
    (α : ℝ) (x : X) :
    cutoffDistFunc G α x = α * min 1 (Metric.infDist x Gᶜ) := by
  rw [cutoffDistFunc_def]
  classical
  split_ifs with h
  · exact absurd h hG
  · rfl

/-- Lemma 7.1 (Lipschitz bound): for `0 ≤ α`, `cutoffDistFunc G α` is `α`-Lipschitz. -/
theorem lipschitzWith_cutoffDistFunc {X : Type*} [MetricSpace X] (G : Set X) {α : ℝ}
    (hα : 0 ≤ α) :
    LipschitzWith ⟨α, hα⟩ (cutoffDistFunc G α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  change |cutoffDistFunc G α x - cutoffDistFunc G α y| ≤ α * dist x y
  by_cases hG : Gᶜ = ∅
  · simp [hG, mul_nonneg hα dist_nonneg]
  · simp only [cutoffDistFunc_of_compl_ne_empty hG]
    rw [← mul_sub, abs_mul, abs_of_nonneg hα]
    refine mul_le_mul_of_nonneg_left ?_ hα
    have hstep : ∀ u v : X,
        min 1 (Metric.infDist u Gᶜ) - min 1 (Metric.infDist v Gᶜ) ≤ dist u v := by
      intro u v
      have hlip := (lipschitzWith_one_infDist Gᶜ).dist_le_mul u v
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      have hsub := abs_sub_le_iff.1 hlip
      have htri : Metric.infDist u Gᶜ ≤ dist u v + Metric.infDist v Gᶜ := by linarith [hsub.1]
      have hmin : min 1 (Metric.infDist u Gᶜ) ≤ dist u v + min 1 (Metric.infDist v Gᶜ) := by
        rcases min_cases (1 : ℝ) (Metric.infDist v Gᶜ) with ⟨hmin_v, _⟩ | ⟨hmin_v, _⟩
        · rw [hmin_v]
          exact (min_le_left (1 : ℝ) _).trans (le_add_of_nonneg_left dist_nonneg)
        · rw [hmin_v]
          exact (min_le_right (1 : ℝ) _).trans htri
      exact sub_le_iff_le_add.2 hmin
    rw [abs_le]
    refine ⟨?_, hstep x y⟩
    have hyx := hstep y x
    rw [dist_comm] at hyx
    linarith

/-- Lemma 7.1 (range bound): for `0 ≤ α`, `cutoffDistFunc G α x ∈ Set.Icc 0 α`. -/
theorem cutoffDistFunc_mem_Icc {X : Type*} [MetricSpace X] (G : Set X) {α : ℝ} (hα : 0 ≤ α)
    (x : X) :
    cutoffDistFunc G α x ∈ Set.Icc 0 α := by
  by_cases hG : Gᶜ = ∅
  · simp [hG, hα]
  · simp only [cutoffDistFunc_of_compl_ne_empty hG, Set.mem_Icc]
    have h0 : 0 ≤ min 1 (Metric.infDist x Gᶜ) :=
      le_min zero_le_one Metric.infDist_nonneg
    have h1 : min 1 (Metric.infDist x Gᶜ) ≤ 1 := min_le_left _ _
    exact ⟨mul_nonneg hα h0, mul_le_of_le_one_right hα h1⟩

/-- Lemma 7.1 (zero set): for an open set `G` and `0 < α`,
`(cutoffDistFunc G α)⁻¹({0}) = Gᶜ`. -/
theorem preimage_singleton_zero_cutoffDistFunc {X : Type*} [MetricSpace X] {G : Set X}
    (hG : IsOpen G) {α : ℝ} (hα : 0 < α) :
    cutoffDistFunc G α ⁻¹' {0} = Gᶜ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hGc : Gᶜ = ∅
  · simp [hGc, hα.ne']
  · rw [cutoffDistFunc_of_compl_ne_empty hGc, mul_eq_zero, or_iff_right hα.ne']
    have hmin_iff : min 1 (Metric.infDist x Gᶜ) = 0 ↔ Metric.infDist x Gᶜ = 0 := by
      constructor
      · intro hmin
        rcases min_cases (1 : ℝ) (Metric.infDist x Gᶜ) with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith
        · linarith
      · intro h0
        simp [h0]
    rw [hmin_iff]
    have hne : Gᶜ.Nonempty := Set.nonempty_iff_ne_empty.2 hGc
    rw [← Metric.mem_closure_iff_infDist_zero hne, hG.isClosed_compl.closure_eq]

/-- Lemma 7.1: for any open subset `G` of a metric space `X` and `α > 0`, there exists an
`α`-Lipschitz function `g : X → [0, α]` such that `Gᶜ = g⁻¹({0})`. -/
theorem exists_lipschitzWith_preimage_singleton_zero_eq_compl
    {X : Type*} [MetricSpace X] {G : Set X} (hG : IsOpen G) {α : ℝ} (hα : 0 < α) :
    ∃ g : X → ℝ, LipschitzWith ⟨α, hα.le⟩ g ∧ (∀ x : X, g x ∈ Set.Icc 0 α) ∧
      Gᶜ = g ⁻¹' {0} :=
  ⟨cutoffDistFunc G α, lipschitzWith_cutoffDistFunc G hα.le,
    cutoffDistFunc_mem_Icc G hα.le, (preimage_singleton_zero_cutoffDistFunc hG hα).symm⟩

/-! ### Shared product estimates for `f = g · h` -/

private lemma bigLipInfiniteSet_mul_subset {X : Type*} [MetricSpace X] {G : Set X} {α : ℝ}
    (hα : 0 < α) {g h : X → ℝ} (hg_lip : LipschitzWith ⟨α, hα.le⟩ g)
    (hg_mem : ∀ x : X, g x ∈ Set.Icc 0 α) (hg_zero : Gᶜ = g ⁻¹' {0})
    (hh_nonneg : ∀ x : X, 0 ≤ h x) (hh_le : ∀ x : X, h x ≤ 1 / α) :
    bigLipInfiniteSet (fun x : X ↦ g x * h x) ⊆ G := by
  intro x hx
  by_contra hxG
  have hxGc : x ∈ Gᶜ := hxG
  have hgx0 : g x = 0 := by
    have : x ∈ g ⁻¹' {0} := hg_zero ▸ hxGc
    simpa using this
  have hbound : ∀ u : X, edist (g u * h u) (g x * h x) ≤ edist u x := by
    intro u
    rw [edist_dist, edist_dist, hgx0, zero_mul, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (hg_mem u).1 (hh_nonneg u))]
    have hgu_le : g u ≤ α * dist u x := by
      have hlip := hg_lip.dist_le_mul u x
      rw [Real.dist_eq, hgx0, sub_zero, abs_of_nonneg (hg_mem u).1] at hlip
      exact hlip
    have hprod : g u * h u ≤ dist u x := by
      calc g u * h u ≤ g u * (1 / α) := mul_le_mul_of_nonneg_left (hh_le u) (hg_mem u).1
        _ ≤ (α * dist u x) * (1 / α) := mul_le_mul_of_nonneg_right hgu_le (by positivity)
        _ = dist u x := by field_simp
    exact ENNReal.ofReal_le_ofReal hprod
  have hderiv_le : bigLipDeriv (fun u : X ↦ g u * h u) x ≤ 1 := by
    rw [bigLipDeriv_def, TauCeti.localLipschitzConstant_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ x)
    exact (ENNReal.div_le_iff_le_mul (Or.inl (by simp [edist_eq_zero, hu]))
      (Or.inl (edist_ne_top u x))).2 (by simpa using hbound u)
  rw [mem_bigLipInfiniteSet] at hx
  rw [hx] at hderiv_le
  exact not_top_lt (hderiv_le.trans_lt ENNReal.one_lt_top)

private lemma localLipInfiniteSet_mul_subset_closure {X : Type*} [MetricSpace X] {G : Set X}
    {g h : X → ℝ} (hg_zero : Gᶜ = g ⁻¹' {0}) :
    localLipInfiniteSet (fun x : X ↦ g x * h x) ⊆ closure G := by
  intro x hx
  by_contra hx_cl
  have hx_int : x ∈ interior Gᶜ := by
    rwa [interior_compl]
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior x hx_int
  have hball_zero : ∀ u ∈ Metric.ball x r, g u * h u = 0 := by
    intro u hu
    have huGc : u ∈ Gᶜ := interior_subset (hr_sub hu)
    have hgu0 : g u = 0 := by
      have : u ∈ g ⁻¹' {0} := hg_zero ▸ huGc
      simpa using this
    simp [hgu0]
  have hlocal_ball : localLipBall (fun u : X ↦ g u * h u) x r = 0 := by
    rw [localLipBall_def]
    simp only [ENNReal.iSup_eq_zero]
    intro u hu v hv _
    rw [hball_zero u hu, hball_zero v hv, edist_self, ENNReal.zero_div]
  have hderiv0 : localLipDeriv (fun u : X ↦ g u * h u) x = 0 := by
    rw [localLipDeriv_eq_iInf]
    exact le_antisymm ((iInf₂_le_of_le r hr0 le_rfl).trans_eq hlocal_ball) zero_le
  rw [mem_localLipInfiniteSet] at hx
  rw [hx] at hderiv0
  exact ENNReal.zero_ne_top hderiv0.symm

private lemma ennreal_mul_bigLipBall_le_add_one {X : Type*} [MetricSpace X] {α : ℝ}
    (hα : 0 < α) {g h : X → ℝ} (hg_lip : LipschitzWith ⟨α, hα.le⟩ g)
    (hg_mem : ∀ x : X, g x ∈ Set.Icc 0 α) (hh_nonneg : ∀ x : X, 0 ≤ h x)
    (hh_le : ∀ x : X, h x ≤ 1 / α) (x : X) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (g x) * bigLipBall h x r ≤
      bigLipBall (fun u : X ↦ g u * h u) x r + 1 := by
  rw [bigLipBall_def, ENNReal.mul_iSup]
  refine iSup_le fun u ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hu ↦ ?_
  have hur : dist u x < r := Metric.mem_ball.1 hu
  have hgx0 : 0 ≤ g x := (hg_mem x).1
  have hgu_diff : |g u - g x| ≤ α * r := by
    have hlip := hg_lip.dist_le_mul u x
    rw [Real.dist_eq] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hur.le hα.le)
  have hprod_le : h u * |g u - g x| ≤ r := by
    calc h u * |g u - g x| ≤ (1 / α) * (α * r) :=
          mul_le_mul (hh_le u) hgu_diff (abs_nonneg _) (by positivity)
      _ = r := by field_simp
  have hident : g x * (h u - h x) = (g u * h u - g x * h x) - h u * (g u - g x) := by ring
  have hreal_bound : g x * |h u - h x| ≤ |g u * h u - g x * h x| + r := by
    have habs : |g x * (h u - h x)| ≤ |g u * h u - g x * h x| + |h u * (g u - g x)| := by
      rw [hident]
      exact abs_sub _ _
    rw [abs_mul, abs_of_nonneg hgx0, abs_mul, abs_of_nonneg (hh_nonneg u)] at habs
    linarith
  have hdiv_bound : g x * (|h u - h x| / r) ≤ |g u * h u - g x * h x| / r + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
    exact hreal_bound
  have henn_bound : ENNReal.ofReal (g x) * (edist (h u) (h x) / ENNReal.ofReal r) ≤
      edist (g u * h u) (g x * h x) / ENNReal.ofReal r + 1 := by
    have h1 := ENNReal.ofReal_le_ofReal hdiv_bound
    rw [ENNReal.ofReal_mul hgx0, ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_add
      (div_nonneg (abs_nonneg _) hr.le) zero_le_one, ENNReal.ofReal_div_of_pos hr,
      ENNReal.ofReal_one, ← Real.dist_eq, ← edist_dist, ← Real.dist_eq, ← edist_dist] at h1
    exact h1
  refine henn_bound.trans ?_
  have hle : edist (g u * h u) (g x * h x) / ENNReal.ofReal r ≤
      bigLipBall (fun u : X ↦ g u * h u) x r := by
    rw [bigLipBall_def]
    exact le_iSup₂_of_le u hu le_rfl
  gcongr

private lemma littleLipDeriv_mul_eq_top {X : Type*} [MetricSpace X] {G : Set X} {α : ℝ}
    (hα : 0 < α) {g h : X → ℝ} (hg_lip : LipschitzWith ⟨α, hα.le⟩ g)
    (hg_mem : ∀ x : X, g x ∈ Set.Icc 0 α) (hg_zero : Gᶜ = g ⁻¹' {0})
    (hh_nonneg : ∀ x : X, 0 ≤ h x) (hh_le : ∀ x : X, h x ≤ 1 / α)
    {x : X} (hxG : x ∈ G) (hh_lip : littleLipDeriv h x = ⊤) :
    littleLipDeriv (fun u : X ↦ g u * h u) x = ⊤ := by
  have hgx_ne : g x ≠ 0 := by
    intro h0
    have : x ∈ Gᶜ := by
      rw [hg_zero]
      exact h0
    exact this hxG
  have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_mem x).1 (Ne.symm hgx_ne)
  rw [littleLipDeriv_eq_liminf] at hh_lip ⊢
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  let K : ℝ≥0 := ⟨((M : ℝ) + 1) / g x + 1, by positivity⟩
  have hK_val : (K : ℝ) = ((M : ℝ) + 1) / g x + 1 := rfl
  have hK_lt : (K : ℝ≥0∞) < liminf (fun r : ℝ ↦ bigLipBall h x r) (𝓝[>] 0) := by
    rw [hh_lip]
    exact ENNReal.coe_lt_top
  have hev_K : ∀ᶠ r : ℝ in 𝓝[>] 0, (K : ℝ≥0∞) < bigLipBall h x r :=
    eventually_lt_of_lt_liminf hK_lt
  have hMK : (M : ℝ≥0∞) + 1 ≤ ENNReal.ofReal (g x) * (K : ℝ≥0∞) := by
    have hreal : (M : ℝ) + 1 ≤ g x * (K : ℝ) := by
      rw [hK_val, mul_add, mul_div_cancel₀ _ hgx_pos.ne']
      linarith [hgx_pos]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add M.coe_nonneg zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul hgx_pos.le,
      ENNReal.ofReal_coe_nnreal] at hof
    exact hof
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin, hev_K] with r (hr : 0 < r) hrK
  have hstep : (M : ℝ≥0∞) + 1 ≤ bigLipBall (fun u : X ↦ g u * h u) x r + 1 :=
    hMK.trans ((mul_le_mul_of_nonneg_left hrK.le zero_le).trans
      (ennreal_mul_bigLipBall_le_add_one hα hg_lip hg_mem hh_nonneg hh_le x hr))
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hstep

private lemma bigLipDeriv_mul_eq_top {X : Type*} [MetricSpace X] {G : Set X} {α : ℝ}
    (hα : 0 < α) {g h : X → ℝ} (hg_lip : LipschitzWith ⟨α, hα.le⟩ g)
    (hg_mem : ∀ x : X, g x ∈ Set.Icc 0 α) (hg_zero : Gᶜ = g ⁻¹' {0})
    (hh_nonneg : ∀ x : X, 0 ≤ h x) (hh_le : ∀ x : X, h x ≤ 1 / α)
    {x : X} (hx_der : x ∈ derivedSet (univ : Set X)) (hxG : x ∈ G)
    (hh_lip : bigLipDeriv h x = ⊤) :
    bigLipDeriv (fun u : X ↦ g u * h u) x = ⊤ := by
  have hgx_ne : g x ≠ 0 := by
    intro h0
    have : x ∈ Gᶜ := by
      rw [hg_zero]
      exact h0
    exact this hxG
  have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_mem x).1 (Ne.symm hgx_ne)
  rw [bigLipDeriv_eq_limsup_ball h hx_der] at hh_lip
  rw [bigLipDeriv_eq_limsup_ball _ hx_der]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  let K : ℝ≥0 := ⟨((M : ℝ) + 1) / g x + 1, by positivity⟩
  have hK_val : (K : ℝ) = ((M : ℝ) + 1) / g x + 1 := rfl
  have hK_lt : (K : ℝ≥0∞) < limsup (fun r : ℝ ↦ bigLipBall h x r) (𝓝[>] 0) := by
    rw [hh_lip]
    exact ENNReal.coe_lt_top
  have hfreq_K : ∃ᶠ r : ℝ in 𝓝[>] 0, (K : ℝ≥0∞) < bigLipBall h x r :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hK_lt
  have hMK : (M : ℝ≥0∞) + 1 ≤ ENNReal.ofReal (g x) * (K : ℝ≥0∞) := by
    have hreal : (M : ℝ) + 1 ≤ g x * (K : ℝ) := by
      rw [hK_val, mul_add, mul_div_cancel₀ _ hgx_pos.ne']
      linarith [hgx_pos]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add M.coe_nonneg zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul hgx_pos.le,
      ENNReal.ofReal_coe_nnreal] at hof
    exact hof
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine (hfreq_K.and_eventually self_mem_nhdsWithin).mono fun r ⟨hrK, hr⟩ ↦ ?_
  have hstep : (M : ℝ≥0∞) + 1 ≤ bigLipBall (fun u : X ↦ g u * h u) x r + 1 :=
    hMK.trans ((mul_le_mul_of_nonneg_left hrK.le zero_le).trans
      (ennreal_mul_bigLipBall_le_add_one hα hg_lip hg_mem hh_nonneg hh_le x hr))
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hstep

/-! ### Solution of the $\ell$-$L$-$\mathbb{L}$-problem for open sets (Theorems 7.2 & 7.3) -/

/-- Theorem 7.2: let `X` be a hermetic metric space and `G ⊆ X^d` be an open subset of `X`.
Then there exists a continuous function `f : X → ℝ` such that
`L^∞(f) = ℓ^∞(f) = G` and `𝕃^∞(f) = closure G`. -/
theorem exists_continuous_littleLipInfiniteSet_eq_bigLipInfiniteSet_eq
    {X : Type*} [MetricSpace X] (hX : IsHermetic X)
    {G : Set X} (hGd : G ⊆ derivedSet (univ : Set X)) (hG : IsOpen G) :
    ∃ f : X → ℝ, Continuous f ∧ bigLipInfiniteSet f = G ∧ littleLipInfiniteSet f = G ∧
      localLipInfiniteSet f = closure G := by
  have hH : 0 < hermeticity X := isHermetic_iff.1 hX
  let b : ℝ := 1 + 32 / hermeticity X
  let a : ℝ := b + 64 * b / hermeticity X
  have hb : 1 < b := lt_add_of_pos_right 1 (by positivity)
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hba : b < a := lt_add_of_pos_right b (by positivity)
  have ha1 : 1 < a := hb.trans hba
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hab : 0 < a - b := sub_pos.2 hba
  have hineq : 2 * b / (a - b) + 1 / (b - 1) < hermeticity X / 8 := by
    have h1 : a - b = 64 * b / hermeticity X := add_sub_cancel_left b _
    have h2 : b - 1 = 32 / hermeticity X := add_sub_cancel_left 1 _
    rw [h1, h2]
    have hcalc : 2 * b / (64 * b / hermeticity X) + 1 / (32 / hermeticity X) =
        hermeticity X / 16 := by
      field_simp
      ring
    linarith
  obtain ⟨S, _, hS⟩ := exists_monotone_isMaximalEpsilonSeparated (X := X) ha1
  let h : X → ℝ := fun x ↦ ∑' n : ℕ, twTerm b S n x
  have hh_tw : IsTWFunction a b h := by
    rw [isTWFunction_iff]
    exact ⟨S, hS, fun _ ↦ rfl⟩
  let α : ℝ := (a - b) / a
  have hα : 0 < α := div_pos hab ha0
  have hh_nonneg : ∀ x : X, 0 ≤ h x := twFunction_nonneg hb0 hba hh_tw
  have hh_le : ∀ x : X, h x ≤ 1 / α := by
    intro x
    refine (twFunction_le hb0 hba hh_tw x).trans_eq ?_
    dsimp [α]
    field_simp
  obtain ⟨g, hg_lip, hg_mem, hg_zero⟩ :=
    exists_lipschitzWith_preimage_singleton_zero_eq_compl hG hα
  let f : X → ℝ := fun x ↦ g x * h x
  have hf_cont : Continuous f :=
    hg_lip.continuous.mul (continuous_twFunction hb0 hba hh_tw)
  have hbig_sub : bigLipInfiniteSet f ⊆ G :=
    bigLipInfiniteSet_mul_subset hα hg_lip hg_mem hg_zero hh_nonneg hh_le
  have hlittle_sub : littleLipInfiniteSet f ⊆ G :=
    (littleLipInfiniteSet_subset_bigLipInfiniteSet f).trans hbig_sub
  have hG_sub_little : G ⊆ littleLipInfiniteSet f := by
    intro x hxG
    rw [mem_littleLipInfiniteSet]
    exact littleLipDeriv_mul_eq_top hα hg_lip hg_mem hg_zero hh_nonneg hh_le hxG
      (littleLipDeriv_eq_top_of_isTWFunction hX hb hba hineq hh_tw (hGd hxG))
  have hlittle_eq : littleLipInfiniteSet f = G :=
    Subset.antisymm hlittle_sub hG_sub_little
  have hbig_eq : bigLipInfiniteSet f = G :=
    Subset.antisymm hbig_sub (hlittle_eq ▸ littleLipInfiniteSet_subset_bigLipInfiniteSet f)
  have hlocal_sub : localLipInfiniteSet f ⊆ closure G :=
    localLipInfiniteSet_mul_subset_closure hg_zero
  have hclosure_sub : closure G ⊆ localLipInfiniteSet f :=
    (isClosed_localLipInfiniteSet f).closure_subset_iff.2
      (hbig_eq ▸ bigLipInfiniteSet_subset_localLipInfiniteSet f)
  exact ⟨f, hf_cont, hbig_eq, hlittle_eq, Subset.antisymm hlocal_sub hclosure_sub⟩

/-- Theorem 7.3: let `X` be a metric space without isolated points (`PerfectSpace X`) and `G` be
an open subset of `X`. Then there exists a continuous function `f : X → ℝ` such that
`L^∞(f) = G` and `𝕃^∞(f) = closure G`. -/
theorem exists_continuous_bigLipInfiniteSet_eq
    {X : Type*} [MetricSpace X] [PerfectSpace X]
    {G : Set X} (hG : IsOpen G) :
    ∃ f : X → ℝ, Continuous f ∧ bigLipInfiniteSet f = G ∧
      localLipInfiniteSet f = closure G := by
  have hx_der : ∀ x : X, x ∈ derivedSet (univ : Set X) := fun x ↦
    mem_derivedSet.2 ((PerfectSpace.univ_perfect X).2 x trivial)
  obtain ⟨S, hS_mono, hS⟩ := exists_monotone_isMaximalEpsilonSeparated (X := X)
    (by norm_num : (1 : ℝ) < 4)
  let h : X → ℝ := fun x ↦ ∑' n : ℕ, twTerm 3 S n x
  have hh_mono : IsMonotoneTWFunction 4 3 h := by
    rw [isMonotoneTWFunction_iff]
    exact ⟨S, hS_mono, hS, fun _ ↦ rfl⟩
  have hh_tw : IsTWFunction 4 3 h := hh_mono.isTWFunction
  let α : ℝ := (4 - 3) / 4
  have hα : 0 < α := by norm_num
  have hh_nonneg : ∀ x : X, 0 ≤ h x := twFunction_nonneg (by norm_num) (by norm_num) hh_tw
  have hh_le : ∀ x : X, h x ≤ 1 / α := by
    intro x
    refine (twFunction_le (by norm_num) (by norm_num) hh_tw x).trans_eq ?_
    dsimp [α]
    norm_num
  obtain ⟨g, hg_lip, hg_mem, hg_zero⟩ :=
    exists_lipschitzWith_preimage_singleton_zero_eq_compl hG hα
  let f : X → ℝ := fun x ↦ g x * h x
  have hf_cont : Continuous f :=
    hg_lip.continuous.mul (continuous_twFunction (by norm_num) (by norm_num) hh_tw)
  have hbig_sub : bigLipInfiniteSet f ⊆ G :=
    bigLipInfiniteSet_mul_subset hα hg_lip hg_mem hg_zero hh_nonneg hh_le
  have hG_sub_big : G ⊆ bigLipInfiniteSet f := by
    intro x hxG
    rw [mem_bigLipInfiniteSet]
    exact bigLipDeriv_mul_eq_top hα hg_lip hg_mem hg_zero hh_nonneg hh_le (hx_der x) hxG
      (bigLipDeriv_eq_top_of_isMonotoneTWFunction (by norm_num) (by norm_num) hh_mono (hx_der x))
  have hbig_eq : bigLipInfiniteSet f = G :=
    Subset.antisymm hbig_sub hG_sub_big
  have hlocal_sub : localLipInfiniteSet f ⊆ closure G :=
    localLipInfiniteSet_mul_subset_closure hg_zero
  have hclosure_sub : closure G ⊆ localLipInfiniteSet f :=
    (isClosed_localLipInfiniteSet f).closure_subset_iff.2
      (hbig_eq ▸ bigLipInfiniteSet_subset_localLipInfiniteSet f)
  exact ⟨f, hf_cont, hbig_eq, Subset.antisymm hlocal_sub hclosure_sub⟩

end Papers.arxiv_2406_05684
