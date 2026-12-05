module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Angeliki Giannou,
   Panayotis Mertikopoulos, Nicholas Bambos, "Accelerated regularized learning in finite
   N-person games", arXiv:2412.20365 (v1), https://arxiv.org/abs/2412.20365. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20365.Defs

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Decomposable Regularizers, Mirror Map KKT Conditions, and Score-Difference Bounds

This module develops the convex-analytic, first-order optimality, and topological properties of
the steep decomposable mirror maps `mirrorSimplex` and `mirrorProfile` introduced in
`Papers.«arxiv-2412.20365».Defs`, establishing:

1. **Strict convexity and derivative monotonicity** (`strictMonoOn_dθ`, `strictConvexOn_θ`).
2. **Interiority, uniqueness, and KKT conditions** (`weights_mirrorSimplex_pos`,
   `eq_mirrorSimplex_of_isMaxOn`, `exists_dθ_eq_sub_mirrorSimplex`, `dθ_sub_dθ_mirrorSimplex`).
3. **Logit correspondence** (`mirrorSimplex_negEntropyKernel_eq_logitSimplex`,
   `mirrorProfile_negEntropyKernel_eq_logitProfile`).
4. **Derivative inverse and finite-horizon convergence bounds** (`dθInv`,
   `one_sub_weights_mirrorSimplex_le`, `one_sub_weights_logitSimplex_le`,
   `one_sub_weights_logitSimplex_eq_div`, `tendsto_mirrorSimplex_pure`,
   `tendsto_mirrorProfile_pure`).
5. **Continuity and strict-NE score-dominance neighborhoods** (`continuous_mirrorSimplex`,
   `continuous_mirrorProfile`, `score_dom_of_strictNE`, `exists_delta_score_diff_lt`).
-/

namespace Papers.arxiv_2412_20365

open Filter Topology
open scoped BigOperators

public section

/-! ## 1. Monotonicity and Strict Convexity of Decomposable Kernels -/

section KernelProperties

/-- Continuity of the kernel derivative $\theta'$ on $(0, 1]$. -/
theorem continuousOn_dθ (K : DecomposableKernel) :
    ContinuousOn K.dθ (Set.Ioc 0 1) :=
  fun x hx ↦ (K.hasDerivWithinAt_dθ x hx).continuousWithinAt

/-- Strict monotonicity of the kernel derivative $\theta'$ on $(0, 1]$. -/
theorem strictMonoOn_dθ (K : DecomposableKernel) :
    StrictMonoOn K.dθ (Set.Ioc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := K.ddθ) (convex_Ioc 0 1)
    (continuousOn_dθ K) ?_ ?_
  · intro x hx
    rw [interior_Ioc] at hx
    exact (K.hasDerivWithinAt_dθ x (Set.Ioo_subset_Ioc_self hx)).mono
      (interior_subset (s := Set.Ioc 0 1))
  · intro x hx
    rw [interior_Ioc] at hx
    exact K.ddθ_pos x (Set.Ioo_subset_Ioc_self hx)

/-- Strict convexity of the kernel potential $\theta$ on $[0, 1]$. -/
theorem strictConvexOn_θ (K : DecomposableKernel) :
    StrictConvexOn ℝ (Set.Icc 0 1) K.θ := by
  refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) K.continuousOn_θ ?_)
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  have hdx : HasDerivAt K.θ (K.dθ x) x :=
    (K.hasDerivWithinAt_θ x (Set.Ioo_subset_Ioc_self hx)).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun _ h ↦ Set.Ioo_subset_Ioc_self h)
  have hdy : HasDerivAt K.θ (K.dθ y) y :=
    (K.hasDerivWithinAt_θ y (Set.Ioo_subset_Ioc_self hy)).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) fun _ h ↦ Set.Ioo_subset_Ioc_self h)
  rw [hdx.deriv, hdy.deriv]
  exact strictMonoOn_dθ K (Set.Ioo_subset_Ioc_self hx) (Set.Ioo_subset_Ioc_self hy) hxy

end KernelProperties

/-! ## 2. Interiority, Uniqueness, and KKT Conditions for `mirrorSimplex` -/

section Optimality

private noncomputable def twoCoordPerturb {B : Type*} [Fintype B] [DecidableEq B]
    (x : Convexity.StdSimplex ℝ B) (α γ : B) (hαγ : α ≠ γ)
    {t : ℝ} (ht_lo : -x.weights α ≤ t) (ht_hi : t ≤ x.weights γ) :
    Convexity.StdSimplex ℝ B where
  weights :=
    Finsupp.equivFunOnFinite.symm fun β ↦
      x.weights β + (if β = α then t else 0) - (if β = γ then t else 0)
  nonneg := fun β ↦ by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with hβα hβγ hβγ'
    · exact False.elim (hαγ (hβα.symm.trans hβγ))
    · subst hβα; linarith
    · subst hβγ'; linarith
    · simpa only [add_zero, sub_zero] using x.weights_nonneg β
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      x.total_of_fintype]
    ring

private lemma weights_twoCoordPerturb {B : Type*} [Fintype B] [DecidableEq B]
    (x : Convexity.StdSimplex ℝ B) (α γ : B) (hαγ : α ≠ γ)
    {t : ℝ} (ht_lo : -x.weights α ≤ t) (ht_hi : t ≤ x.weights γ) (β : B) :
    (twoCoordPerturb x α γ hαγ ht_lo ht_hi).weights β =
      x.weights β + (if β = α then t else 0) - (if β = γ then t else 0) := by
  simp [twoCoordPerturb]

private lemma mirrorObjective_twoCoordPerturb_le {B : Type*} [Fintype B]
    (K : DecomposableKernel) (y : B → ℝ) {x : Convexity.StdSimplex ℝ B}
    (hx : IsMaxOn (mirrorObjective K y) Set.univ x)
    (α γ : B) (hαγ : α ≠ γ) {t : ℝ} (ht_lo : -x.weights α ≤ t) (ht_hi : t ≤ x.weights γ) :
    (y α * (x.weights α + t) - K.θ (x.weights α + t)) +
        (y γ * (x.weights γ - t) - K.θ (x.weights γ - t)) ≤
      (y α * x.weights α - K.θ (x.weights α)) +
        (y γ * x.weights γ - K.θ (x.weights γ)) := by
  classical
  let x' := twoCoordPerturb x α γ hαγ ht_lo ht_hi
  have hmax : mirrorObjective K y x' ≤ mirrorObjective K y x := hx (Set.mem_univ x')
  rw [mirrorObjective_def, mirrorObjective_def] at hmax
  have hdiff :
      ∑ β : B, (y β * x'.weights β - K.θ (x'.weights β)) -
          ∑ β : B, (y β * x.weights β - K.θ (x.weights β)) =
        ((y α * (x.weights α + t) - K.θ (x.weights α + t)) +
            (y γ * (x.weights γ - t) - K.θ (x.weights γ - t))) -
          ((y α * x.weights α - K.θ (x.weights α)) +
            (y γ * x.weights γ - K.θ (x.weights γ))) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ β : B, ((y β * x'.weights β - K.θ (x'.weights β)) -
        (y β * x.weights β - K.θ (x.weights β))) =
      ((y α * x'.weights α - K.θ (x'.weights α)) -
        (y α * x.weights α - K.θ (x.weights α))) +
      ((y γ * x'.weights γ - K.θ (x'.weights γ)) -
        (y γ * x.weights γ - K.θ (x.weights γ))) := by
      have hsub := Finset.add_sum_erase Finset.univ
        (fun β ↦ (y β * x'.weights β - K.θ (x'.weights β)) -
          (y β * x.weights β - K.θ (x.weights β)))
        (Finset.mem_univ α)
      have hγmem : γ ∈ Finset.univ.erase α := Finset.mem_erase.mpr ⟨hαγ.symm, Finset.mem_univ γ⟩
      have hsub2 := Finset.add_sum_erase (Finset.univ.erase α)
        (fun β ↦ (y β * x'.weights β - K.θ (x'.weights β)) -
          (y β * x.weights β - K.θ (x.weights β)))
        hγmem
      have hzero : ∀ β ∈ (Finset.univ.erase α).erase γ,
          (y β * x'.weights β - K.θ (x'.weights β)) -
            (y β * x.weights β - K.θ (x.weights β)) = 0 := by
        intro β hβ
        have hβγ : β ≠ γ := (Finset.mem_erase.mp hβ).1
        have hβα : β ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).1
        have hw : x'.weights β = x.weights β := by
          simpa [x', hβα, hβγ] using weights_twoCoordPerturb x α γ hαγ ht_lo ht_hi β
        rw [hw, sub_self]
      rw [← hsub, ← hsub2, Finset.sum_eq_zero hzero, add_zero]
    rw [hsplit]
    have hwα : x'.weights α = x.weights α + t := by
      simpa [x', hαγ] using weights_twoCoordPerturb x α γ hαγ ht_lo ht_hi α
    have hwγ : x'.weights γ = x.weights γ - t := by
      simpa [x', hαγ.symm] using weights_twoCoordPerturb x α γ hαγ ht_lo ht_hi γ
    rw [hwα, hwγ]
    ring
  linarith

private lemma weights_pos_of_isMaxOn {B : Type*} [Fintype B]
    (K : DecomposableKernel) (y : B → ℝ) {x : Convexity.StdSimplex ℝ B}
    (hx : IsMaxOn (mirrorObjective K y) Set.univ x) (α : B) :
    0 < x.weights α := by
  by_contra hle
  have hwα : x.weights α = 0 := le_antisymm (not_lt.mp hle) (x.weights_nonneg α)
  have hex_pos : ∃ γ : B, 0 < x.weights γ := by
    by_contra hnone
    push Not at hnone
    have hsum : ∑ γ : B, x.weights γ ≤ 0 := Finset.sum_nonpos fun γ _ ↦ hnone γ
    linarith [x.total_of_fintype]
  obtain ⟨γ, hγpos⟩ := hex_pos
  have hαγ : α ≠ γ := by
    rintro rfl
    linarith
  set b : ℝ := x.weights γ
  have hb_le : b ≤ 1 := x.weights_apply_le_one γ
  have hb2_pos : 0 < b / 2 := half_pos hγpos
  have hb2_mem : b / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hb2_pos, by linarith⟩
  let C : ℝ := y α - y γ + K.dθ (b / 2)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), K.dθ s < C := K.tendsto_dθ_atBot (Iio_mem_atBot C)
  obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev
  let t : ℝ := min (b / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min hb2_pos (half_pos hδ_pos)
  have ht_le_b2 : t ≤ b / 2 := min_le_left _ _
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  let g : ℝ → ℝ := fun s ↦ (y α * s - K.θ s) + (y γ * (b - s) - K.θ (b - s))
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    have hsub1 : Set.MapsTo id (Set.Icc 0 t) (Set.Icc 0 1) := fun s hs ↦
      ⟨hs.1, hs.2.trans (by linarith)⟩
    have hsub2 : Set.MapsTo (fun s ↦ b - s) (Set.Icc 0 t) (Set.Icc 0 1) := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ((continuousOn_const.mul continuousOn_id).sub (K.continuousOn_θ.mono hsub1)).add
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
        (K.continuousOn_θ.comp (continuousOn_const.sub continuousOn_id) hsub2))
  let g' : ℝ → ℝ := fun s ↦ y α - K.dθ s - y γ + K.dθ (b - s)
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (g' s) s := by
    intro s hs
    have hs1 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have hs2 : b - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hθ1 : HasDerivAt K.θ (K.dθ s) s :=
      (K.hasDerivWithinAt_θ s (Set.Ioo_subset_Ioc_self hs1)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs1) fun _ h ↦ Set.Ioo_subset_Ioc_self h)
    have hθ2 : HasDerivAt (fun u ↦ K.θ (b - u)) (-K.dθ (b - s)) s := by
      have hinner : HasDerivAt (fun u : ℝ ↦ b - u) (-1) s := (hasDerivAt_id s).const_sub b
      have houter : HasDerivAt K.θ (K.dθ (b - s)) (b - s) :=
        (K.hasDerivWithinAt_θ (b - s) (Set.Ioo_subset_Ioc_self hs2)).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs2) fun _ h ↦ Set.Ioo_subset_Ioc_self h)
      simpa only [Function.comp_def, mul_neg, mul_one] using houter.comp s hinner
    have hd1 : HasDerivAt (fun u ↦ y α * u - K.θ u) (y α - K.dθ s) s :=
      ((((hasDerivAt_id s).const_mul (y α)).sub hθ1).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u ↦ y γ * (b - u) - K.θ (b - u))
        (-y γ - -K.dθ (b - s)) s := by
      have hlin : HasDerivAt (fun u ↦ y γ * (b - u)) (-y γ) s :=
        (((hasDerivAt_id s).const_sub b).const_mul (y γ)).congr_deriv (by ring)
      exact (hlin.sub hθ2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    exact ((hd1.add hd2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [g']; ring)
  obtain ⟨c, hc_mem, hcmvt⟩ := exists_hasDerivAt_eq_slope g g' ht_pos hg_cont hg_deriv
  have hpos : 0 < g' c := by
    have hcs : c ∈ Set.Ioo 0 δ := ⟨hc_mem.1, hc_mem.2.trans ht_lt_δ⟩
    have hc_dθ : K.dθ c < C := hδ hcs
    have hbc_mem : b - c ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hc_mem.2], by linarith [hc_mem.1]⟩
    have hmono : K.dθ (b / 2) ≤ K.dθ (b - c) :=
      (strictMonoOn_dθ K).monotoneOn hb2_mem hbc_mem (by linarith [hc_mem.2])
    simp only [g', C] at hc_dθ ⊢
    linarith
  have hgt_le : g t ≤ g 0 := by
    have hpert := mirrorObjective_twoCoordPerturb_le K y hx α γ hαγ (t := t)
      (by linarith [hwα, ht_pos]) (by linarith [ht_le_b2])
    simpa [g, b, hwα] using hpert
  have hslope : g' c ≤ 0 := by
    rw [hcmvt]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt_le) (sub_nonneg.mpr ht_pos.le)
  exact absurd hpos (not_lt_of_ge hslope)

/-- Every coordinate weight of `mirrorSimplex K y` is strictly positive. -/
theorem weights_mirrorSimplex_pos {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) (α : B) :
    0 < (mirrorSimplex K y).weights α :=
  weights_pos_of_isMaxOn K y (isMaxOn_mirrorSimplex K y) α

/-- Any global maximizer of `mirrorObjective K y` on the standard simplex equals
`mirrorSimplex K y`. -/
theorem eq_mirrorSimplex_of_isMaxOn {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) {x : Convexity.StdSimplex ℝ B}
    (hx : IsMaxOn (mirrorObjective K y) Set.univ x) :
    x = mirrorSimplex K y := by
  by_contra hne
  let xStar := mirrorSimplex K y
  have hxStar : IsMaxOn (mirrorObjective K y) Set.univ xStar := isMaxOn_mirrorSimplex K y
  have hdiff_coord : ∃ α : B, x.weights α ≠ xStar.weights α := by
    by_contra hall
    push Not at hall
    apply hne
    ext α
    exact hall α
  obtain ⟨α₀, hα₀⟩ := hdiff_coord
  let m : Convexity.StdSimplex ℝ B := {
    weights := Finsupp.equivFunOnFinite.symm fun β ↦ (1 / 2 : ℝ) * x.weights β +
      (1 / 2 : ℝ) * xStar.weights β
    nonneg := fun β ↦ by
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      exact add_nonneg (mul_nonneg (by norm_num) (x.weights_nonneg β))
        (mul_nonneg (by norm_num) (xStar.weights_nonneg β))
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib,
        ← Finset.mul_sum, x.total_of_fintype, xStar.total_of_fintype]
      norm_num
  }
  have hm_w : ∀ β, m.weights β = (1 / 2 : ℝ) * x.weights β + (1 / 2 : ℝ) * xStar.weights β :=
    fun β ↦ by simp [m]
  have hsc := strictConvexOn_θ K
  have hθ_le : ∀ β ∈ Finset.univ,
      K.θ (m.weights β) ≤ (1 / 2 : ℝ) * K.θ (x.weights β) + (1 / 2 : ℝ) * K.θ (xStar.weights β) :=
    fun β _ ↦ by
      rw [hm_w β]
      exact hsc.convexOn.2 ⟨x.weights_nonneg β, x.weights_apply_le_one β⟩
        ⟨xStar.weights_nonneg β, xStar.weights_apply_le_one β⟩ (by norm_num) (by norm_num)
        (by norm_num)
  have hθ_lt : K.θ (m.weights α₀) <
      (1 / 2 : ℝ) * K.θ (x.weights α₀) + (1 / 2 : ℝ) * K.θ (xStar.weights α₀) := by
    rw [hm_w α₀]
    exact hsc.2 ⟨x.weights_nonneg α₀, x.weights_apply_le_one α₀⟩
      ⟨xStar.weights_nonneg α₀, xStar.weights_apply_le_one α₀⟩ hα₀ (by norm_num) (by norm_num)
      (by norm_num)
  have hsum_θ : ∑ β : B, K.θ (m.weights β) <
      (1 / 2 : ℝ) * ∑ β : B, K.θ (x.weights β) +
        (1 / 2 : ℝ) * ∑ β : B, K.θ (xStar.weights β) := by
    have hlt := Finset.sum_lt_sum hθ_le ⟨α₀, Finset.mem_univ α₀, hθ_lt⟩
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hlt
  have hlin : ∑ β : B, y β * m.weights β =
      (1 / 2 : ℝ) * ∑ β : B, y β * x.weights β +
        (1 / 2 : ℝ) * ∑ β : B, y β * xStar.weights β := by
    have hpt : ∀ β : B, y β * m.weights β =
        (1 / 2 : ℝ) * (y β * x.weights β) + (1 / 2 : ℝ) * (y β * xStar.weights β) := fun β ↦ by
      rw [hm_w β]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hm_gt : (1 / 2 : ℝ) * mirrorObjective K y x + (1 / 2 : ℝ) * mirrorObjective K y xStar <
      mirrorObjective K y m := by
    simp only [mirrorObjective_def, Finset.sum_sub_distrib]
    linarith
  have hm_le : mirrorObjective K y m ≤
      (1 / 2 : ℝ) * mirrorObjective K y x + (1 / 2 : ℝ) * mirrorObjective K y xStar := by
    have h1 : mirrorObjective K y m ≤ mirrorObjective K y x := hx (Set.mem_univ m)
    have h2 : mirrorObjective K y m ≤ mirrorObjective K y xStar := hxStar (Set.mem_univ m)
    linarith
  linarith

/-- First-order KKT difference identity at `mirrorSimplex K y`:
$\theta'(Q_K(y)_\alpha) - \theta'(Q_K(y)_\beta) = y_\alpha - y_\beta$. -/
theorem dθ_sub_dθ_mirrorSimplex {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) (α β : B) :
    K.dθ ((mirrorSimplex K y).weights α) - K.dθ ((mirrorSimplex K y).weights β) = y α - y β := by
  by_cases hαβ : α = β
  · subst hαβ; simp
  let x := mirrorSimplex K y
  have hx : IsMaxOn (mirrorObjective K y) Set.univ x := isMaxOn_mirrorSimplex K y
  have hα_pos : 0 < x.weights α := weights_mirrorSimplex_pos K y α
  have hβ_pos : 0 < x.weights β := weights_mirrorSimplex_pos K y β
  have hsum_le : x.weights α + x.weights β ≤ 1 := by
    rw [← x.total_of_fintype]
    exact Finset.add_le_sum (fun _ _ ↦ x.weights_nonneg _)
      (Finset.mem_univ α) (Finset.mem_univ β) hαβ
  have hα_lt : x.weights α < 1 := by linarith
  have hβ_lt : x.weights β < 1 := by linarith
  let r : ℝ := min (x.weights α) (x.weights β) / 2
  have hr_pos : 0 < r := half_pos (lt_min hα_pos hβ_pos)
  let g : ℝ → ℝ := fun t ↦
    (y α * (x.weights α + t) - K.θ (x.weights α + t)) +
      (y β * (x.weights β - t) - K.θ (x.weights β - t))
  have hg_local : IsLocalMax g 0 := by
    refine Filter.Eventually.mono (Icc_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos) fun t ht ↦ ?_
    have ht_lo : -x.weights α ≤ t := by
      have : r ≤ x.weights α := (half_le_self (lt_min hα_pos hβ_pos).le).trans (min_le_left _ _)
      linarith [ht.1]
    have ht_hi : t ≤ x.weights β := by
      have : r ≤ x.weights β := (half_le_self (lt_min hα_pos hβ_pos).le).trans (min_le_right _ _)
      linarith [ht.2]
    simpa only [g, add_zero, sub_zero] using
      mirrorObjective_twoCoordPerturb_le K y hx α β hαβ ht_lo ht_hi
  have hα_mem : x.weights α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  have hβ_mem : x.weights β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ_lt⟩
  have hθα : HasDerivAt (fun t ↦ K.θ (x.weights α + t)) (K.dθ (x.weights α)) 0 := by
    have houter : HasDerivAt K.θ (K.dθ (x.weights α)) (x.weights α) :=
      (K.hasDerivWithinAt_θ (x.weights α) (Set.Ioo_subset_Ioc_self hα_mem)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hα_mem)
          fun _ h ↦ Set.Ioo_subset_Ioc_self h)
    have houter' : HasDerivAt K.θ (K.dθ (x.weights α)) (x.weights α + 0) := by
      simpa only [add_zero] using houter
    have hinner : HasDerivAt (fun t : ℝ ↦ x.weights α + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x.weights α)
    simpa only [Function.comp_def, mul_one] using houter'.comp (0 : ℝ) hinner
  have hθβ : HasDerivAt (fun t ↦ K.θ (x.weights β - t)) (-K.dθ (x.weights β)) 0 := by
    have houter : HasDerivAt K.θ (K.dθ (x.weights β)) (x.weights β) :=
      (K.hasDerivWithinAt_θ (x.weights β) (Set.Ioo_subset_Ioc_self hβ_mem)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hβ_mem)
          fun _ h ↦ Set.Ioo_subset_Ioc_self h)
    have houter' : HasDerivAt K.θ (K.dθ (x.weights β)) (x.weights β - 0) := by
      simpa only [sub_zero] using houter
    have hinner : HasDerivAt (fun t : ℝ ↦ x.weights β - t) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub (x.weights β)
    simpa only [Function.comp_def, mul_neg, mul_one] using houter'.comp (0 : ℝ) hinner
  have hg_deriv : HasDerivAt g
      ((y α - K.dθ (x.weights α)) - (y β - K.dθ (x.weights β))) 0 := by
    have hdα : HasDerivAt (fun t ↦ y α * (x.weights α + t) - K.θ (x.weights α + t))
        (y α - K.dθ (x.weights α)) 0 := by
      have hlin : HasDerivAt (fun t ↦ y α * (x.weights α + t)) (y α) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (x.weights α)).const_mul (y α)).congr_deriv
          (by ring)
      exact (hlin.sub hθα).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have hdβ : HasDerivAt (fun t ↦ y β * (x.weights β - t) - K.θ (x.weights β - t))
        (-y β - -K.dθ (x.weights β)) 0 := by
      have hlin : HasDerivAt (fun t ↦ y β * (x.weights β - t)) (-y β) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_sub (x.weights β)).const_mul (y β)).congr_deriv
          (by ring)
      exact (hlin.sub hθβ).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    exact ((hdα.add hdβ).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hzero := hg_local.hasDerivAt_eq_zero hg_deriv
  linarith

/-- Lagrange-multiplier KKT characterization of `mirrorSimplex K y`: there exists
$\lambda \in \mathbb{R}$ such that $y_\alpha = \theta'(Q_K(y)_\alpha) + \lambda$ for all
$\alpha \in B$. -/
theorem exists_dθ_eq_sub_mirrorSimplex {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) :
    ∃ lam : ℝ, ∀ α : B, y α = K.dθ ((mirrorSimplex K y).weights α) + lam := by
  let a₀ : B := Classical.arbitrary B
  refine ⟨y a₀ - K.dθ ((mirrorSimplex K y).weights a₀), fun α ↦ ?_⟩
  linarith [dθ_sub_dθ_mirrorSimplex K y α a₀]

end Optimality

/-! ## 3. Negentropy and Logit Correspondence -/

section LogitCorrespondence

/-- Under the negentropy kernel $\theta(x) = x \log x$, `mirrorSimplex negEntropyKernel y`
coincides with `logitSimplex y`. -/
theorem mirrorSimplex_negEntropyKernel_eq_logitSimplex {B : Type*} [Fintype B] [Nonempty B]
    (y : B → ℝ) :
    mirrorSimplex negEntropyKernel y = logitSimplex y := by
  symm
  refine eq_mirrorSimplex_of_isMaxOn negEntropyKernel y ?_
  intro x _
  have hx_simplex : (Finset.univ : Finset B).IsSimplexWeightOn x.weights :=
    ⟨fun α _ ↦ x.weights_nonneg α, x.total_of_fintype⟩
  have hle : mirrorObjective negEntropyKernel y x ≤ (Finset.univ : Finset B).logSumExp y := by
    have h := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hx_simplex y
    have hobj : mirrorObjective negEntropyKernel y x =
        ∑ α ∈ (Finset.univ : Finset B), x.weights α * y α -
          ∑ α ∈ (Finset.univ : Finset B), x.weights α * Real.log (x.weights α) := by
      simp only [mirrorObjective_def, negEntropyKernel_θ_apply, Finset.sum_sub_distrib,
        mul_comm (y _)]
    linarith
  have heq : mirrorObjective negEntropyKernel y (logitSimplex y) =
      (Finset.univ : Finset B).logSumExp y := by
    have hlog_simplex : (Finset.univ : Finset B).IsSimplexWeightOn (logitSimplex y).weights :=
      ⟨fun α _ ↦ (logitSimplex y).weights_nonneg α, (logitSimplex y).total_of_fintype⟩
    have hmatch : ∀ α ∈ (Finset.univ : Finset B),
        (logitSimplex y).weights α = (Finset.univ : Finset B).softmax y α := fun α _ ↦ by
      rw [weights_logitSimplex, PaperLib.InformationTheory.softmax_def, Finset.softmax_apply]
    have h := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hlog_simplex y).mpr hmatch
    have hobj : mirrorObjective negEntropyKernel y (logitSimplex y) =
        ∑ α ∈ (Finset.univ : Finset B), (logitSimplex y).weights α * y α -
          ∑ α ∈ (Finset.univ : Finset B),
            (logitSimplex y).weights α * Real.log ((logitSimplex y).weights α) := by
      simp only [mirrorObjective_def, negEntropyKernel_θ_apply, Finset.sum_sub_distrib,
        mul_comm (y _)]
    linarith
  change mirrorObjective negEntropyKernel y x ≤ mirrorObjective negEntropyKernel y (logitSimplex y)
  linarith

/-- Under the negentropy kernel, `mirrorProfile (fun _ ↦ negEntropyKernel) y` equals
`logitProfile y`. -/
theorem mirrorProfile_negEntropyKernel_eq_logitProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (y : ∀ i, A i → ℝ) :
    mirrorProfile (fun _ ↦ negEntropyKernel) y = logitProfile y := by
  ext i α
  rw [mirrorProfile_apply, mirrorSimplex_negEntropyKernel_eq_logitSimplex, logitProfile_apply]

end LogitCorrespondence

/-! ## 4. Clamped Derivative Inverse and Pure-Action Convergence -/

section ClampedInverse

private lemma exists_dθ_eq_of_le (K : DecomposableKernel) {s : ℝ} (hs : s ≤ K.dθ 1) :
    ∃ w ∈ Set.Ioc (0 : ℝ) 1, K.dθ w = s := by
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), K.dθ w ≤ s :=
    K.tendsto_dθ_atBot.eventually (eventually_le_atBot s)
  obtain ⟨a, ha_le, ha_mem⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hsub : Set.Icc a 1 ⊆ Set.Ioc 0 1 := fun z hz ↦
    ⟨lt_of_lt_of_le ha_mem.1 hz.1, hz.2⟩
  have hcont : ContinuousOn K.dθ (Set.Icc a 1) := (continuousOn_dθ K).mono hsub
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc ha_mem.2.le hcont ⟨ha_le, hs⟩
  exact ⟨w, hsub hw_mem, hw_eq⟩

/-- Clamped inverse $(\theta')^{-1}$ of $\theta' : (0, 1] \to (-\infty, \theta'(1)]$, returning the
unique $w \in (0, 1]$ with $\theta'(w) = s$ when $s \le \theta'(1)$, and $1$ when $s > \theta'(1)$.
-/
noncomputable def dθInv (K : DecomposableKernel) (s : ℝ) : ℝ :=
  if hs : s ≤ K.dθ 1 then Classical.choose (exists_dθ_eq_of_le K hs) else 1

/-- `dθInv K s` always lies in $(0, 1]$. -/
theorem dθInv_mem_Ioc (K : DecomposableKernel) (s : ℝ) :
    dθInv K s ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [dθInv]
  split_ifs with hs
  · exact (Classical.choose_spec (exists_dθ_eq_of_le K hs)).1
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Left-right inversion $\theta'((\theta')^{-1}(s)) = s$ for $s \le \theta'(1)$. -/
theorem dθ_dθInv_of_le (K : DecomposableKernel) {s : ℝ} (hs : s ≤ K.dθ 1) :
    K.dθ (dθInv K s) = s := by
  rw [dθInv]
  split_ifs
  exact (Classical.choose_spec (exists_dθ_eq_of_le K hs)).2

/-- Clamping property $(\theta')^{-1}(s) = 1$ for $s > \theta'(1)$. -/
theorem dθInv_of_gt (K : DecomposableKernel) {s : ℝ} (hs : K.dθ 1 < s) :
    dθInv K s = 1 := by
  rw [dθInv]
  split_ifs with h
  · exact absurd h (not_le_of_gt hs)
  · rfl

/-- Exact inverse identity $(\theta')^{-1}(\theta'(w)) = w$ for $w \in (0, 1]$. -/
theorem dθInv_dθ (K : DecomposableKernel) {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    dθInv K (K.dθ w) = w := by
  have hle : K.dθ w ≤ K.dθ 1 :=
    (strictMonoOn_dθ K).monotoneOn hw ⟨zero_lt_one, le_rfl⟩ hw.2
  exact (strictMonoOn_dθ K).injOn (dθInv_mem_Ioc K (K.dθ w)) hw (dθ_dθInv_of_le K hle)

/-- Order preservation: if $w \in (0, 1]$ and $\theta'(w) \le s$, then $w \le (\theta')^{-1}(s)$. -/
theorem le_dθInv_of_dθ_le (K : DecomposableKernel) {w s : ℝ}
    (hw : w ∈ Set.Ioc (0 : ℝ) 1) (h : K.dθ w ≤ s) :
    w ≤ dθInv K s := by
  by_cases hs : s ≤ K.dθ 1
  · have hd : K.dθ w ≤ K.dθ (dθInv K s) := by rwa [dθ_dθInv_of_le K hs]
    exact ((strictMonoOn_dθ K).le_iff_le hw (dθInv_mem_Ioc K s)).mp hd
  · rw [dθInv_of_gt K (not_le.mp hs)]
    exact hw.2

/-- As $s \to -\infty$, the clamped inverse $(\theta')^{-1}(s)$ converges to $0$. -/
theorem tendsto_dθInv_atBot (K : DecomposableKernel) :
    Tendsto (dθInv K) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let w : ℝ := min (ε / 2) 1
  have hw_pos : 0 < w := lt_min (half_pos hε) zero_lt_one
  have hw_mem : w ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw_pos, min_le_right _ _⟩
  have hw_lt : w < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hw_dθ : K.dθ w ≤ K.dθ 1 :=
    (strictMonoOn_dθ K).monotoneOn hw_mem ⟨zero_lt_one, le_rfl⟩ hw_mem.2
  refine (eventually_le_atBot (K.dθ w)).mono fun s hs ↦ ?_
  have hs1 : s ≤ K.dθ 1 := hs.trans hw_dθ
  have hinv_le : dθInv K s ≤ w := by
    refine ((strictMonoOn_dθ K).le_iff_le (dθInv_mem_Ioc K s) hw_mem).mp ?_
    rwa [dθ_dθInv_of_le K hs1]
  have hinv_pos : 0 < dθInv K s := (dθInv_mem_Ioc K s).1
  rw [Real.dist_eq, sub_zero, abs_of_pos hinv_pos]
  exact lt_of_le_of_lt hinv_le hw_lt

/-- Coordinate upper bound via clamped derivative inverse:
$Q_K(y)_\beta \le (\theta')^{-1}(\theta'(1) + y_\beta - y_{\alpha^*})$. -/
theorem weights_mirrorSimplex_le_dθInv {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) (y : B → ℝ) (aStar β : B) :
    (mirrorSimplex K y).weights β ≤ dθInv K (K.dθ 1 + y β - y aStar) := by
  have hβ_mem : (mirrorSimplex K y).weights β ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨weights_mirrorSimplex_pos K y β, (mirrorSimplex K y).weights_apply_le_one β⟩
  have ha_mem : (mirrorSimplex K y).weights aStar ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨weights_mirrorSimplex_pos K y aStar, (mirrorSimplex K y).weights_apply_le_one aStar⟩
  have ha_le : K.dθ ((mirrorSimplex K y).weights aStar) ≤ K.dθ 1 :=
    (strictMonoOn_dθ K).monotoneOn ha_mem ⟨zero_lt_one, le_rfl⟩ ha_mem.2
  have hkkt := dθ_sub_dθ_mirrorSimplex K y β aStar
  refine le_dθInv_of_dθ_le K hβ_mem ?_
  linarith

/-- Finite-horizon regularizer convergence bound:
$1 - Q_K(y)_{\alpha^*} \le
\sum_{\beta \ne \alpha^*} (\theta')^{-1}(\theta'(1) + y_\beta - y_{\alpha^*})$. -/
theorem one_sub_weights_mirrorSimplex_le {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (K : DecomposableKernel) (y : B → ℝ) (aStar : B) :
    1 - (mirrorSimplex K y).weights aStar ≤
      ∑ β ∈ Finset.univ.filter (· ≠ aStar), dθInv K (K.dθ 1 + y β - y aStar) := by
  rw [one_sub_weights_eq_sum_ne (mirrorSimplex K y) aStar]
  exact Finset.sum_le_sum fun β _ ↦ weights_mirrorSimplex_le_dθInv K y aStar β

/-- Exact logit mass complement formula:
$1 - \Lambda(y)_{\alpha^*} = \frac{\sum_{\beta \ne \alpha^*} \exp(y_\beta - y_{\alpha^*})}
{1 + \sum_{\beta \ne \alpha^*} \exp(y_\beta - y_{\alpha^*})}$. -/
theorem one_sub_weights_logitSimplex_eq_div {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (y : B → ℝ) (aStar : B) :
    1 - (logitSimplex y).weights aStar =
      (∑ β ∈ Finset.univ.filter (· ≠ aStar), Real.exp (y β - y aStar)) /
        (1 + ∑ β ∈ Finset.univ.filter (· ≠ aStar), Real.exp (y β - y aStar)) := by
  rw [one_sub_weights_eq_sum_ne (logitSimplex y) aStar]
  have hshift : ∀ β : B, (logitSimplex y).weights β =
      Real.exp (y β - y aStar) / ∑ γ : B, Real.exp (y γ - y aStar) := by
    intro β
    have hsm : PaperLib.InformationTheory.softmax y =
        PaperLib.InformationTheory.softmax (fun γ ↦ y γ - y aStar) := by
      simpa only [sub_eq_add_neg] using
        (PaperLib.InformationTheory.softmax_add_const y (-y aStar)).symm
    rw [weights_logitSimplex, hsm, PaperLib.InformationTheory.softmax_def]
  have hden : ∑ γ : B, Real.exp (y γ - y aStar) =
      1 + ∑ γ ∈ Finset.univ.filter (· ≠ aStar), Real.exp (y γ - y aStar) := by
    have h := Finset.add_sum_erase Finset.univ (fun γ ↦ Real.exp (y γ - y aStar))
      (Finset.mem_univ aStar)
    have herase : Finset.univ.erase aStar = Finset.univ.filter (· ≠ aStar) := by
      ext γ; simp [eq_comm]
    rw [← h, sub_self, Real.exp_zero, herase]
  simp_rw [hshift, hden, ← Finset.sum_div]

/-- Finite-horizon logit convergence bound:
$1 - \Lambda(y)_{\alpha^*} \le \sum_{\beta \ne \alpha^*} \exp(y_\beta - y_{\alpha^*})$. -/
theorem one_sub_weights_logitSimplex_le {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (y : B → ℝ) (aStar : B) :
    1 - (logitSimplex y).weights aStar ≤
      ∑ β ∈ Finset.univ.filter (· ≠ aStar), Real.exp (y β - y aStar) := by
  rw [one_sub_weights_logitSimplex_eq_div]
  have hS : 0 ≤ ∑ β ∈ Finset.univ.filter (· ≠ aStar), Real.exp (y β - y aStar) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  exact div_le_self hS (by linarith)

/-- Filter convergence of `mirrorSimplex` to the pure strategy `single aStar` when every
non-equilibrium score difference $y_\beta(t) - y_{\alpha^*}(t) \to -\infty$. -/
theorem tendsto_mirrorSimplex_pure {α B : Type*} [Fintype B] [Nonempty B]
    {F : Filter α} (K : DecomposableKernel) (y : α → B → ℝ) (aStar : B)
    (hy : ∀ β ≠ aStar, Tendsto (fun t ↦ y t β - y t aStar) F atBot) :
    Tendsto (fun t ↦ mirrorSimplex K (y t)) F (𝓝 (Convexity.StdSimplex.single aStar)) := by
  classical
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ B).tendsto_nhds_iff, tendsto_pi_nhds]
  intro γ
  have hterm : ∀ β ≠ aStar,
      Tendsto (fun t ↦ dθInv K (K.dθ 1 + y t β - y t aStar)) F (𝓝 0) := fun β hβ ↦ by
    have harg : Tendsto (fun t ↦ K.dθ 1 + (y t β - y t aStar)) F atBot :=
      Filter.tendsto_atBot_add_const_left F (K.dθ 1) (hy β hβ)
    exact (tendsto_dθInv_atBot K).comp (harg.congr fun t ↦ by ring)
  by_cases hγ : γ = aStar
  · subst hγ
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_same]
    have hsum0 : Tendsto (fun t ↦ ∑ β ∈ Finset.univ.filter (· ≠ γ),
        dθInv K (K.dθ 1 + y t β - y t γ)) F (𝓝 0) := by
      have hs := tendsto_finsetSum (Finset.univ.filter (· ≠ γ)) fun β hβ ↦
        hterm β (Finset.mem_filter.mp hβ).2
      simpa using hs
    have hcomp0 : Tendsto (fun t ↦ 1 - (mirrorSimplex K (y t)).weights γ) F (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
        (fun t ↦ sub_nonneg.mpr ((mirrorSimplex K (y t)).weights_apply_le_one γ))
        (fun t ↦ one_sub_weights_mirrorSimplex_le K (y t) γ)
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hcomp0
    simpa only [Function.comp_def, sub_zero, sub_sub_cancel] using hsub
  · rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne hγ]
    simp only [Function.comp_def]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hterm γ hγ)
      (fun t ↦ (mirrorSimplex K (y t)).weights_nonneg γ)
      (fun t ↦ weights_mirrorSimplex_le_dθInv K (y t) aStar γ)

/-- Multi-player filter convergence of `mirrorProfile K (y t)` to `fun i ↦ .single (aStar i)`
when all non-equilibrium score differences diverge to $-\infty$. -/
theorem tendsto_mirrorProfile_pure {α ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {F : Filter α}
    (K : ι → DecomposableKernel) (y : α → ∀ i, A i → ℝ) (aStar : ∀ i, A i)
    (hy : ∀ i, ∀ β ≠ aStar i, Tendsto (fun t ↦ y t i β - y t i (aStar i)) F atBot) :
    Tendsto (fun t ↦ mirrorProfile K (y t)) F
      (𝓝 (fun i ↦ Convexity.StdSimplex.single (aStar i))) :=
  tendsto_pi_nhds.mpr fun i ↦
    (tendsto_mirrorSimplex_pure (K i) (fun t ↦ y t i) (aStar i) (hy i)).congr
      fun _ ↦ (mirrorProfile_apply _ _ _).symm

end ClampedInverse

/-! ## 5. Continuity of Mirror Maps and Score-Dominance Neighborhoods -/

section ContinuityAndScoreDom

private lemma continuous_uncurry_mirrorObjective {B : Type*} [Fintype B]
    (K : DecomposableKernel) :
    Continuous (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦ mirrorObjective K p.1 p.2) := by
  classical
  have hdef : (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦ mirrorObjective K p.1 p.2) =
      fun p ↦ ∑ α : B, (p.1 α * p.2.weights α - K.θ (p.2.weights α)) := by
    ext p; exact mirrorObjective_def K p.1 p.2
  have hterm (α : B) : Continuous (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦
      p.1 α * p.2.weights α - K.θ (p.2.weights α)) := by
    have hy : Continuous (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦ p.1 α) :=
      (continuous_apply α).comp continuous_fst
    have hw : Continuous (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦ p.2.weights α) :=
      (Convexity.StdSimplex.continuous_weights_apply ℝ α).comp continuous_snd
    have hθ : Continuous (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦ K.θ (p.2.weights α)) :=
      K.continuousOn_θ.comp_continuous hw fun p ↦
        ⟨p.2.weights_nonneg α, p.2.weights_apply_le_one α⟩
    exact (hy.mul hw).sub hθ
  have hsum : ∀ s : Finset B, Continuous (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦
      ∑ α ∈ s, (p.1 α * p.2.weights α - K.θ (p.2.weights α))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  rw [hdef]
  exact hsum Finset.univ

/-- Continuity of the single-player mirror map `mirrorSimplex K`. -/
@[fun_prop]
theorem continuous_mirrorSimplex {B : Type*} [Fintype B] [Nonempty B]
    (K : DecomposableKernel) :
    Continuous (mirrorSimplex (B := B) K) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  refine tendsto_nhds_of_unique_mapClusterPt fun x hx ↦ ?_
  refine eq_mirrorSimplex_of_isMaxOn K y₀ fun z _ ↦ ?_
  by_contra hlt
  change ¬ mirrorObjective K y₀ z ≤ mirrorObjective K y₀ x at hlt
  rw [not_le] at hlt
  let ε : ℝ := (mirrorObjective K y₀ z - mirrorObjective K y₀ x) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  have hcont_prod :
      ContinuousAt (fun p : (B → ℝ) × Convexity.StdSimplex ℝ B ↦ mirrorObjective K p.1 p.2)
        (y₀, x) :=
    (continuous_uncurry_mirrorObjective K).continuousAt
  have hnhds_prod :
      {p : (B → ℝ) × Convexity.StdSimplex ℝ B |
        mirrorObjective K p.1 p.2 < mirrorObjective K y₀ x + ε} ∈ 𝓝 (y₀, x) :=
    hcont_prod.preimage_mem_nhds (Iio_mem_nhds (by linarith))
  rw [mem_nhds_prod_iff] at hnhds_prod
  obtain ⟨V₁, hV₁, U, hU, hVU⟩ := hnhds_prod
  have hcont_z : ContinuousAt (fun y : B → ℝ ↦ mirrorObjective K y z) y₀ :=
    ((continuous_uncurry_mirrorObjective K).comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have hV₂ : {y : B → ℝ | mirrorObjective K y₀ z - ε < mirrorObjective K y z} ∈ 𝓝 y₀ :=
    hcont_z.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  have hfreq : ∃ᶠ y in 𝓝 y₀, mirrorSimplex K y ∈ U := hx.frequently (eventually_mem_set.mpr hU)
  obtain ⟨y, hyU, hyV₁, hyV₂⟩ :=
    (hfreq.and_eventually ((eventually_mem_set.mpr hV₁).and hV₂)).exists
  have h1 : mirrorObjective K y (mirrorSimplex K y) < mirrorObjective K y₀ x + ε :=
    hVU (Set.mk_mem_prod hyV₁ hyU)
  have h2 : mirrorObjective K y₀ z - ε < mirrorObjective K y z := hyV₂
  have h3 : mirrorObjective K y z ≤ mirrorObjective K y (mirrorSimplex K y) :=
    isMaxOn_mirrorSimplex K y (Set.mem_univ z)
  dsimp only [ε] at h1 h2
  linarith

/-- Continuity of the ensemble mirror map `mirrorProfile K`. -/
@[fun_prop]
theorem continuous_mirrorProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (K : ι → DecomposableKernel) :
    Continuous (mirrorProfile K : (∀ i, A i → ℝ) → ∀ i, Convexity.StdSimplex ℝ (A i)) := by
  have hfun : (mirrorProfile K : (∀ i, A i → ℝ) → ∀ i, Convexity.StdSimplex ℝ (A i)) =
      fun y i ↦ mirrorSimplex (K i) (y i) :=
    funext₂ fun y i ↦ mirrorProfile_apply K y i
  rw [hfun]
  exact continuous_pi fun i ↦ (continuous_mirrorSimplex (K i)).comp (continuous_apply i)

/-- Every neighborhood `U ∈ 𝓝 x₀` in the product of simplices contains an $\ell_\infty$-ball
`{x | profileDist x x₀ < δ}` for some `δ > 0`. -/
theorem exists_profileDist_lt_of_mem_nhds {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    {x₀ : ∀ i, Convexity.StdSimplex ℝ (A i)} {U : Set (∀ i, Convexity.StdSimplex ℝ (A i))}
    (hU : U ∈ 𝓝 x₀) :
    ∃ δ > 0, ∀ x : ∀ i, Convexity.StdSimplex ℝ (A i), profileDist x x₀ < δ → x ∈ U := by
  classical
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, htU⟩ := hU
  have hcoord : ∀ i, ∃ r > 0, ∀ x : Convexity.StdSimplex ℝ (A i),
      dist (⇑x.weights) (⇑(x₀ i).weights) < r → x ∈ t i := by
    intro i
    have hemb := Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (A i)
    have hti : t i ∈ 𝓝 (x₀ i) := ht i
    rw [hemb.isInducing.nhds_eq_comap, Filter.mem_comap] at hti
    obtain ⟨s, hs, hst⟩ := hti
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, fun x hx ↦ hst (hrs hx)⟩
  choose r hr_pos hr_sub using hcoord
  by_cases hι : Nonempty ι
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty r,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_pos i, fun x hx ↦ ?_⟩
    refine htU fun i _ ↦ hr_sub i (x i) ?_
    rw [dist_pi_lt_iff (hr_pos i)]
    intro α
    have hle := abs_weights_sub_le_profileDist x x₀ i α
    have hδ : Finset.univ.inf' Finset.univ_nonempty r ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
    simpa only [Real.dist_eq] using lt_of_le_of_lt hle (lt_of_lt_of_le hx hδ)
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨1, zero_lt_one, fun x _ ↦ htU fun i ↦ hEmpty.elim i⟩

/-- Payoff score dominance around a strict Nash equilibrium: for any `c < eqGap u aStar`,
sufficiently large equilibrium score margins `y i (aStar i) - y i β > M` guarantee
`payoffVector u i (mirrorProfile K y) (aStar i) - payoffVector u i (mirrorProfile K y) β > c`
uniformly across all players and alternative actions. -/
theorem score_dom_of_strictNE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (K : ι → DecomposableKernel) {aStar : ∀ i, A i}
    (hnt : ∃ i, Nontrivial (A i)) {c : ℝ} (hc : c < eqGap u aStar) :
    ∃ M > 0, ∀ y : ∀ i, A i → ℝ,
      (∀ i, ∀ β ≠ aStar i, M < y i (aStar i) - y i β) →
      ∀ i, ∀ β ≠ aStar i,
        c < payoffVector u i (mirrorProfile K y) (aStar i) -
          payoffVector u i (mirrorProfile K y) β := by
  let xStar : ∀ i, Convexity.StdSimplex ℝ (A i) := fun i ↦ Convexity.StdSimplex.single (aStar i)
  let U : Set (∀ i, Convexity.StdSimplex ℝ (A i)) :=
    {x | ∀ i, ∀ β ≠ aStar i, c < payoffVector u i x (aStar i) - payoffVector u i x β}
  have hU_open : IsOpen U := by
    have hset : U = ⋂ p : nonEqPairs aStar,
        {x | c < payoffVector u p.1.1 x (aStar p.1.1) - payoffVector u p.1.1 x p.1.2} := by
      ext x
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, mem_nonEqPairs_iff,
        Sigma.forall]
    rw [hset]
    refine isOpen_iInter_of_finite fun p ↦ ?_
    have hcont : Continuous (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦
        payoffVector u p.1.1 x (aStar p.1.1) - payoffVector u p.1.1 x p.1.2) := by
      have h1 : Continuous (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦
          payoffField u x p.1.1 (aStar p.1.1)) :=
        (continuous_apply (aStar p.1.1)).comp
          ((continuous_apply p.1.1).comp (continuous_payoffField u))
      have h2 : Continuous (fun x : ∀ j, Convexity.StdSimplex ℝ (A j) ↦
          payoffField u x p.1.1 p.1.2) :=
        (continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp (continuous_payoffField u))
      simpa only [payoffField_apply] using h1.fun_sub h2
    exact isOpen_lt continuous_const hcont
  have hxStar_mem : xStar ∈ U := by
    intro i β hβ
    have hgap := two_mul_eqDrift_le u aStar i hβ
    rw [eqDrift_def, mul_div_cancel₀ _ two_ne_zero] at hgap
    have hval1 : payoffVector u i xStar (aStar i) = u i aStar := by
      rw [payoffVector_single, purePayoffVector_apply, Function.update_eq_self]
    have hval2 : payoffVector u i xStar β = u i (Function.update aStar i β) := by
      rw [payoffVector_single, purePayoffVector_apply]
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_profileDist_lt_of_mem_nhds (hU_open.mem_nhds hxStar_mem)
  have hbound : ∀ i : ι, ∃ B_i : ℝ, ∀ s ≤ B_i,
      dθInv (K i) s ≤ (δ / 2) / (Fintype.card (A i) : ℝ) := by
    intro i
    have hpos : 0 < (δ / 2) / (Fintype.card (A i) : ℝ) :=
      div_pos (half_pos hδ_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have hev : ∀ᶠ s in atBot, dθInv (K i) s < (δ / 2) / (Fintype.card (A i) : ℝ) :=
      (tendsto_dθInv_atBot (K i)) (Iio_mem_nhds hpos)
    rw [eventually_atBot] at hev
    obtain ⟨B_i, hB_i⟩ := hev
    exact ⟨B_i, fun s hs ↦ (hB_i s hs).le⟩
  choose B_f hB_f using hbound
  let M : ℝ := max 1 (Finset.univ.sup'
    (by
      obtain ⟨i, _⟩ := hnt
      exact ⟨i, Finset.mem_univ i⟩)
    fun i ↦ (K i).dθ 1 - B_f i)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y hy ↦ ?_⟩
  refine hδ (mirrorProfile K y) ?_
  refine lt_of_le_of_lt
    ((profileDist_pure_le_iff (mirrorProfile K y) aStar (half_pos hδ_pos).le).mpr fun i ↦ ?_)
    (half_lt_self hδ_pos)
  rw [mirrorProfile_apply]
  refine (one_sub_weights_mirrorSimplex_le (K i) (y i) (aStar i)).trans ?_
  have hterm : ∀ β ∈ Finset.univ.filter (· ≠ aStar i),
      dθInv (K i) ((K i).dθ 1 + y i β - y i (aStar i)) ≤ (δ / 2) / (Fintype.card (A i) : ℝ) := by
    intro β hβ
    have hβne : β ≠ aStar i := (Finset.mem_filter.mp hβ).2
    have hM_i : (K i).dθ 1 - B_f i ≤ M :=
      (Finset.le_sup' (fun j ↦ (K j).dθ 1 - B_f j) (Finset.mem_univ i)).trans (le_max_right _ _)
    have hyi := hy i β hβne
    exact hB_f i _ (by linarith)
  calc ∑ β ∈ Finset.univ.filter (· ≠ aStar i),
        dθInv (K i) ((K i).dθ 1 + y i β - y i (aStar i))
      ≤ ∑ _ ∈ Finset.univ.filter (· ≠ aStar i), (δ / 2) / (Fintype.card (A i) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (· ≠ aStar i)).card : ℝ) * ((δ / 2) / (Fintype.card (A i) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card (A i) : ℝ) * ((δ / 2) / (Fintype.card (A i) : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (half_pos hδ_pos).le (Nat.cast_nonneg _))
        exact Nat.cast_le.mpr (Finset.card_le_univ _)
    _ = δ / 2 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Neighborhood-to-score-margin bridge: for any `M : ℝ`, there exists `δ > 0` such that
`profileDist (mirrorProfile K y) (fun i ↦ .single (aStar i)) < δ` implies
`y i β - y i (aStar i) < -M` for all players `i` and alternative actions `β ≠ aStar i`. -/
theorem exists_delta_score_diff_lt {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ι → DecomposableKernel) (aStar : ∀ i, A i) (M : ℝ) :
    ∃ δ > 0, ∀ y : ∀ i, A i → ℝ,
      profileDist (mirrorProfile K y) (fun i ↦ Convexity.StdSimplex.single (aStar i)) < δ →
      ∀ i, ∀ β ≠ aStar i, y i β - y i (aStar i) < -M := by
  classical
  have hloc : ∀ i : ι, ∃ δ_i > 0, ∀ w ∈ Set.Ioo (0 : ℝ) δ_i,
      (K i).dθ w < (K i).dθ (1 / 2) - M := by
    intro i
    have hev := ((K i).tendsto_dθ_atBot) (Iio_mem_atBot ((K i).dθ (1 / 2) - M))
    exact (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev
  choose δ_f hδ_pos hδ_lt using hloc
  let δ : ℝ := min (1 / 2)
    (if hι : Nonempty ι then Finset.univ.inf' Finset.univ_nonempty δ_f else 1)
  have hδ_gt : 0 < δ := by
    refine lt_min (by norm_num) ?_
    split_ifs with hι
    · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
    · exact zero_lt_one
  refine ⟨δ, hδ_gt, fun y hy i β hβ ↦ ?_⟩
  let x := mirrorProfile K y
  have hxβ_pos : 0 < (x i).weights β := by
    simpa only [x, mirrorProfile_apply] using weights_mirrorSimplex_pos (K i) (y i) β
  have hxβ_lt : (x i).weights β < δ := by
    have hle := abs_weights_sub_le_profileDist x (fun j ↦ Convexity.StdSimplex.single (aStar j)) i β
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_of_ne hβ, sub_zero,
      abs_of_pos hxβ_pos] at hle
    exact lt_of_le_of_lt hle hy
  have hxa_ge : 1 / 2 ≤ (x i).weights (aStar i) := by
    have hle := abs_weights_sub_le_profileDist x
      (fun j ↦ Convexity.StdSimplex.single (aStar j)) i (aStar i)
    rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_same, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ((x i).weights_apply_le_one (aStar i)))] at hle
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hδ_i : δ ≤ δ_f i := by
    have hinf : δ ≤ if hι : Nonempty ι then Finset.univ.inf' Finset.univ_nonempty δ_f else 1 :=
      min_le_right _ _
    rw [dite_eq_left ⟨i⟩] at hinf
    exact hinf.trans (Finset.inf'_le δ_f (Finset.mem_univ i))
  have hdβ : (K i).dθ ((x i).weights β) < (K i).dθ (1 / 2) - M :=
    hδ_lt i ((x i).weights β) ⟨hxβ_pos, lt_of_lt_of_le hxβ_lt hδ_i⟩
  have hda : (K i).dθ (1 / 2) ≤ (K i).dθ ((x i).weights (aStar i)) :=
    (strictMonoOn_dθ (K i)).monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith, (x i).weights_apply_le_one (aStar i)⟩ hxa_ge
  have hkkt := dθ_sub_dθ_mirrorSimplex (K i) (y i) β (aStar i)
  have hxi : x i = mirrorSimplex (K i) (y i) := mirrorProfile_apply K y i
  rw [← hxi] at hkkt
  linarith

end ContinuityAndScoreDom

end

end Papers.arxiv_2412_20365
