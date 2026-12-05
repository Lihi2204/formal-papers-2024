module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.SetAndGraphProps

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Truncated Signed Distance Data for Initial Sets and Obstacles

Truncated signed-distance functions `\eqref{good_ini}` and `\eqref{good_obs}` (and top-obstacle
data in `prop:squareBoxes`) for open sets `S ⊆ ℝ^d` with exterior plateau level `a < 0`, for
Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior of solutions to an obstacle
problem for the mean curvature flow equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `signedDistPlateau`: truncated signed distance `dist(x, ∂S)` on `S` and
  `max(a, -dist(x, ∂S))` on `Sᶜ`, extended to `S = ∅` (constant `a`) and `S = univ`
  (constant `max 1 (-a)`).
* `signedDistPlateau_eq_piecewise_frontier`: piecewise agreement with `\eqref{good_ini}` and
  `\eqref{good_obs}` in terms of `frontier S`.
* `lipschitzWith_signedDistPlateau`, `continuous_signedDistPlateau`,
  `initialPlateau_signedDistPlateau`, `signedDistPlateau_mono`: regularity, exterior plateau, and
  set-inclusion monotonicity.
* `setOf_pos_signedDistPlateau`, `setOf_nonneg_signedDistPlateau`,
  `setOf_gt_neg_signedDistPlateau`, `gt_signedDistPlateau_iff_of_pos`: level-set and
  thickening/erosion (`O_{δ₁}`, `O^{δ₁}`) characterizations.
* `signedDistPlateau_ball_zero`: explicit radial formula `max a (r - ‖x‖)` on `Metric.ball 0 r`.

## Source correspondence

* `0_main.tex`:
  - `553–565` (`\eqref{good_ini}`, `\eqref{good_obs}`), `1060`, `1125`, `1253–1256`, `1293`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-- Truncated signed-distance function with exterior plateau `a` (`\eqref{good_ini}`,
`\eqref{good_obs}`): equals `a` if `S = ∅`, `max 1 (-a)` if `S = Set.univ`, and
`Metric.infDist x Sᶜ - min (-a) (Metric.infDist x S)` otherwise. -/
def signedDistPlateau {X : Type*} [PseudoMetricSpace X] (a : ℝ) (S : Set X) (x : X) : ℝ :=
  if S = ∅ then a
  else if S = Set.univ then max 1 (-a)
  else Metric.infDist x Sᶜ - min (-a) (Metric.infDist x S)

@[simp]
theorem signedDistPlateau_empty {X : Type*} [PseudoMetricSpace X] (a : ℝ) (x : X) :
    signedDistPlateau a (∅ : Set X) x = a := by
  classical
  simp [signedDistPlateau]

@[simp]
theorem signedDistPlateau_univ {X : Type*} [PseudoMetricSpace X] [Nonempty X] (a : ℝ) (x : X) :
    signedDistPlateau a (Set.univ : Set X) x = max 1 (-a) := by
  classical
  simp [signedDistPlateau, Set.univ_nonempty.ne_empty]

theorem signedDistPlateau_of_nonempty_of_ne_univ {X : Type*} [PseudoMetricSpace X] (a : ℝ)
    {S : Set X} (hS : S.Nonempty) (hSu : S ≠ Set.univ) (x : X) :
    signedDistPlateau a S x = Metric.infDist x Sᶜ - min (-a) (Metric.infDist x S) := by
  classical
  simp [signedDistPlateau, hS.ne_empty, hSu]

theorem signedDistPlateau_of_mem {X : Type*} [PseudoMetricSpace X] {a : ℝ} (ha : a < 0)
    {S : Set X} (hSu : S ≠ Set.univ) {x : X} (hx : x ∈ S) :
    signedDistPlateau a S x = Metric.infDist x Sᶜ := by
  have hS : S.Nonempty := ⟨x, hx⟩
  rw [signedDistPlateau_of_nonempty_of_ne_univ a hS hSu, Metric.infDist_zero_of_mem hx,
    min_eq_right (by linarith), sub_zero]

theorem signedDistPlateau_of_notMem {X : Type*} [PseudoMetricSpace X] (a : ℝ)
    {S : Set X} (hS : S.Nonempty) {x : X} (hx : x ∉ S) :
    signedDistPlateau a S x = max a (-Metric.infDist x S) := by
  have hSu : S ≠ Set.univ := fun hu ↦ hx (hu ▸ mem_univ x)
  rw [signedDistPlateau_of_nonempty_of_ne_univ a hS hSu,
    Metric.infDist_zero_of_mem (mem_compl hx), zero_sub]
  rcases le_total (-a) (Metric.infDist x S) with hle | hge
  · rw [min_eq_left hle, neg_neg, max_eq_left (by linarith)]
  · rw [min_eq_right hge, max_eq_right (by linarith)]

private lemma exists_frontier_between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {u v : E} (hu : u ∈ S) (hv : v ∈ Sᶜ) :
    ∃ z ∈ frontier S, dist u z ≤ dist u v ∧ dist v z ≤ dist u v := by
  let γ : ℝ → E := fun t ↦ (1 - t) • u + t • v
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ S}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hu⟩
  have hT_bdd : BddAbove T := ⟨1, fun t ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup T
  have ht₀_nn : 0 ≤ t₀ := le_csSup hT_bdd h0T
  have ht₀_le : t₀ ≤ 1 := csSup_le ⟨0, h0T⟩ fun t ht ↦ ht.1.2
  have hcl : γ t₀ ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hγδ⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
    obtain ⟨t, htT, htt₀⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (sub_lt_self t₀ hδ)
    refine ⟨γ t, htT.2, ?_⟩
    rw [dist_comm]
    exact hγδ (by rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hT_bdd htT])]; linarith)
  have hnotS : γ t₀ ∉ S := by
    intro hmem
    have ht₀_lt : t₀ < 1 := ht₀_le.lt_of_ne fun h1 ↦ hv (by simpa [γ, h1] using hmem)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hS.preimage hγ_cont) t₀ hmem
    let t₁ : ℝ := min 1 (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_T : t₁ ∈ T := by
      refine ⟨⟨ht₀_nn.trans ht₁_gt.le, min_le_left _ _⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_right 1 (t₀ + δ / 2)]
    exact (le_csSup hT_bdd ht₁_T).not_gt ht₁_gt
  refine ⟨γ t₀, ?_, ?_, ?_⟩
  · rw [hS.frontier_eq]; exact ⟨hcl, hnotS⟩
  · have hsub : u - γ t₀ = t₀ • (u - v) := by dsimp only [γ]; module
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀_nn]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le
  · have hsub : v - γ t₀ = (1 - t₀) • (v - u) := by dsimp only [γ]; module
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₀_le),
      norm_sub_rev v u]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- Piecewise formula matching `\eqref{good_ini}` and `\eqref{good_obs}` in terms of
`Metric.infDist · (frontier S)` for any nonempty proper open set `S ⊆ ℝ^d`. -/
theorem signedDistPlateau_eq_piecewise_frontier {d : ℕ} {a : ℝ} (ha : a < 0)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S)
    (hS_ne : S.Nonempty) (hS_univ : S ≠ Set.univ) (x : EuclideanSpace ℝ (Fin d)) :
    (x ∈ S → signedDistPlateau a S x = Metric.infDist x (frontier S)) ∧
      (x ∉ S → signedDistPlateau a S x = max a (-Metric.infDist x (frontier S))) := by
  obtain ⟨u₀, hu₀⟩ := hS_ne
  obtain ⟨v₀, hv₀⟩ := Set.nonempty_compl.mpr hS_univ
  obtain ⟨z₀, hz₀, _, _⟩ := exists_frontier_between hS_open hu₀ hv₀
  have hfr_ne : (frontier S).Nonempty := ⟨z₀, hz₀⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [signedDistPlateau_of_mem ha hS_univ hx]
    have hsub : frontier S ⊆ Sᶜ := by
      rw [hS_open.frontier_eq]; exact fun y hy ↦ hy.2
    refine le_antisymm (Metric.infDist_le_infDist_of_subset hsub hfr_ne) ?_
    rw [Metric.le_infDist ⟨v₀, hv₀⟩]
    intro v hv
    obtain ⟨z, hz, hxz, _⟩ := exists_frontier_between hS_open hx hv
    exact (Metric.infDist_le_dist_of_mem hz).trans hxz
  · rw [signedDistPlateau_of_notMem a ⟨u₀, hu₀⟩ hx]
    have heq : Metric.infDist x S = Metric.infDist x (frontier S) := by
      refine le_antisymm ?_ ?_
      · rw [← Metric.infDist_closure]
        exact Metric.infDist_le_infDist_of_subset frontier_subset_closure hfr_ne
      · rw [Metric.le_infDist ⟨u₀, hu₀⟩]
        intro u hu
        obtain ⟨z, hz, _, hxz⟩ := exists_frontier_between hS_open hu (mem_compl hx)
        exact (Metric.infDist_le_dist_of_mem hz).trans (by rwa [dist_comm u x] at hxz)
    rw [heq]

/-- `signedDistPlateau a S` is `2`-Lipschitz on any pseudo-metric space. -/
theorem lipschitzWith_signedDistPlateau {X : Type*} [PseudoMetricSpace X] (a : ℝ) (S : Set X) :
    LipschitzWith 2 (signedDistPlateau a S) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · intro x; exact (IsEmpty.false x).elim
  · by_cases h0 : S = ∅
    · subst h0
      have hfn : signedDistPlateau a (∅ : Set X) = fun _ ↦ a := funext (signedDistPlateau_empty a)
      rw [hfn]
      exact (LipschitzWith.const a).weaken zero_le_two
    · by_cases hu : S = Set.univ
      · subst hu
        have hfn : signedDistPlateau a (Set.univ : Set X) = fun _ ↦ max 1 (-a) :=
          funext (signedDistPlateau_univ a)
        rw [hfn]
        exact (LipschitzWith.const (max 1 (-a))).weaken zero_le_two
      · have hfn : signedDistPlateau a S =
            fun x ↦ Metric.infDist x Sᶜ - min (-a) (Metric.infDist x S) :=
          funext (signedDistPlateau_of_nonempty_of_ne_univ a
            (Set.nonempty_iff_ne_empty.mpr h0) hu)
        rw [hfn]
        have h1 : LipschitzWith 1 (fun x : X ↦ Metric.infDist x Sᶜ) :=
          Metric.lipschitz_infDist_pt (s := Sᶜ)
        have h2 : LipschitzWith 1 (fun x : X ↦ min (-a) (Metric.infDist x S)) := by
          simpa using (LipschitzWith.const (-a)).min (Metric.lipschitz_infDist_pt (s := S))
        simpa [show (1 : NNReal) + 1 = 2 by norm_num] using h1.sub h2

/-- `signedDistPlateau a S` is continuous on any pseudo-metric space. -/
theorem continuous_signedDistPlateau {X : Type*} [PseudoMetricSpace X] (a : ℝ) (S : Set X) :
    Continuous (signedDistPlateau a S) :=
  (lipschitzWith_signedDistPlateau a S).continuous

/-- For `a < 0`, `signedDistPlateau a S` is everywhere bounded below by `a`. -/
theorem le_signedDistPlateau {X : Type*} [PseudoMetricSpace X] {a : ℝ} (ha : a < 0) (S : Set X)
    (x : X) : a ≤ signedDistPlateau a S x := by
  classical
  rw [signedDistPlateau]
  split_ifs with h0 hu
  · exact le_rfl
  · linarith [le_max_right 1 (-a)]
  · linarith [Metric.infDist_nonneg (x := x) (s := Sᶜ), min_le_left (-a) (Metric.infDist x S)]

/-- Upper bound `signedDistPlateau a S x ≤ 2 * R` when `S ⊆ Metric.ball 0 R` (`1 ≤ d`). -/
theorem signedDistPlateau_le_of_subset_ball {d : ℕ} (hd : 1 ≤ d) {a R : ℝ} (ha : a < 0)
    (hR : 0 < R) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ Metric.ball 0 R)
    (x : EuclideanSpace ℝ (Fin d)) : signedDistPlateau a S x ≤ 2 * R := by
  let i₀ : Fin d := ⟨0, hd⟩
  let y₀ : EuclideanSpace ℝ (Fin d) := R • EuclideanSpace.single i₀ (1 : ℝ)
  have hy₀_norm : ‖y₀‖ = R := by
    simp [y₀, norm_smul, Real.norm_of_nonneg hR.le]
  have hy₀_not : y₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    simp [Metric.mem_ball, dist_eq_norm, hy₀_norm]
  have hy₀_compl : y₀ ∈ Sᶜ := fun h ↦ hy₀_not (hS h)
  have hSu : S ≠ Set.univ := fun hu ↦ hy₀_compl (hu ▸ mem_univ y₀)
  by_cases h0 : S = ∅
  · subst h0; rw [signedDistPlateau_empty]; linarith
  · obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr h0
    by_cases hx : x ∈ S
    · rw [signedDistPlateau_of_mem ha hSu hx]
      have hx_norm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hS hx
      calc Metric.infDist x Sᶜ ≤ dist x y₀ := Metric.infDist_le_dist_of_mem hy₀_compl
        _ = ‖x - y₀‖ := dist_eq_norm x y₀
        _ ≤ ‖x‖ + ‖y₀‖ := norm_sub_le x y₀
        _ ≤ 2 * R := by linarith
    · rw [signedDistPlateau_of_notMem a ⟨s₀, hs₀⟩ hx]
      have hle : max a (-Metric.infDist x S) ≤ 0 :=
        max_le ha.le (neg_nonpos.mpr Metric.infDist_nonneg)
      linarith

/-- Monotonicity of `signedDistPlateau a` with respect to set inclusion when `S₂ ≠ Set.univ`. -/
theorem signedDistPlateau_mono {X : Type*} [PseudoMetricSpace X] {a : ℝ} (ha : a < 0)
    {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂) (hS₂ : S₂ ≠ Set.univ) (x : X) :
    signedDistPlateau a S₁ x ≤ signedDistPlateau a S₂ x := by
  by_cases h1 : S₁ = ∅
  · subst h1; rw [signedDistPlateau_empty]; exact le_signedDistPlateau ha S₂ x
  · have h1_ne : S₁.Nonempty := Set.nonempty_iff_ne_empty.mpr h1
    have h2_ne : S₂.Nonempty := h1_ne.mono hsub
    have h1_u : S₁ ≠ Set.univ := fun hu ↦ hS₂ (Set.eq_univ_of_univ_subset (hu ▸ hsub))
    rw [signedDistPlateau_of_nonempty_of_ne_univ a h1_ne h1_u,
      signedDistPlateau_of_nonempty_of_ne_univ a h2_ne hS₂]
    have h_compl : Metric.infDist x S₁ᶜ ≤ Metric.infDist x S₂ᶜ :=
      Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hsub)
        (Set.nonempty_compl.mpr hS₂)
    have h_set : Metric.infDist x S₂ ≤ Metric.infDist x S₁ :=
      Metric.infDist_le_infDist_of_subset hsub h1_ne
    exact sub_le_sub h_compl (min_le_min_left (-a) h_set)

/-- `signedDistPlateau a S` satisfies `InitialPlateau a` whenever `S` is bounded and `a < 0`. -/
theorem initialPlateau_signedDistPlateau {d : ℕ} {a : ℝ} (ha : a < 0)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    InitialPlateau a (signedDistPlateau a S) := by
  rw [initialPlateau_iff]
  refine ⟨ha, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    exfalso; apply hx
    simp [Metric.mem_ball, Subsingleton.elim x 0]
  · by_cases h0 : S = ∅
    · subst h0; exact ⟨1, zero_lt_one, fun x _ ↦ signedDistPlateau_empty a x⟩
    · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
      obtain ⟨R₀, hR₀_sub⟩ := hS.subset_ball (0 : EuclideanSpace ℝ (Fin d))
      let R : ℝ := max R₀ 1 + (-a)
      have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 1]
      refine ⟨R, hR_pos, fun x hx ↦ ?_⟩
      have hx_norm : R ≤ ‖x‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx
      have hx_notS : x ∉ S := fun hxS ↦ by
        have hy : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hR₀_sub hxS
        dsimp only [R] at hx_norm
        linarith [le_max_left R₀ 1]
      rw [signedDistPlateau_of_notMem a hS_ne hx_notS]
      have hdist : -a ≤ Metric.infDist x S := by
        rw [Metric.le_infDist hS_ne]
        intro y hy
        have hy_norm : ‖y‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hR₀_sub hy
        have htri : ‖x‖ - ‖y‖ ≤ dist x y := by
          rw [dist_eq_norm]; exact norm_sub_norm_le x y
        dsimp only [R] at hx_norm
        linarith [le_max_left R₀ 1]
      exact max_eq_left (by linarith)

/-- For `a < 0` and open `S`, `{x | 0 < signedDistPlateau a S x} = S`. -/
@[simp]
theorem setOf_pos_signedDistPlateau {X : Type*} [PseudoMetricSpace X] {a : ℝ} (ha : a < 0)
    {S : Set X} (hS : IsOpen S) : {x | 0 < signedDistPlateau a S x} = S := by
  by_cases h0 : S = ∅
  · subst h0; ext x; simp [ha.not_gt]
  · by_cases hu : S = Set.univ
    · subst hu
      ext x
      have : Nonempty X := ⟨x⟩
      simp [signedDistPlateau_univ, lt_of_lt_of_le zero_lt_one (le_max_left 1 (-a))]
    · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
      have hSc_ne : Sᶜ.Nonempty := Set.nonempty_compl.mpr hu
      ext x
      change 0 < signedDistPlateau a S x ↔ x ∈ S
      by_cases hx : x ∈ S
      · rw [signedDistPlateau_of_mem ha hu hx]
        exact iff_of_true ((hS.isClosed_compl.notMem_iff_infDist_pos hSc_ne).mp
          (notMem_compl_iff.mpr hx)) hx
      · rw [signedDistPlateau_of_notMem a hS_ne hx]
        exact iff_of_false (not_lt.mpr (max_le ha.le (neg_nonpos.mpr Metric.infDist_nonneg))) hx

/-- For `a < 0` and open `S`, `{x | 0 ≤ signedDistPlateau a S x} = closure S`. -/
@[simp]
theorem setOf_nonneg_signedDistPlateau {X : Type*} [PseudoMetricSpace X] {a : ℝ} (ha : a < 0)
    {S : Set X} (hS : IsOpen S) : {x | 0 ≤ signedDistPlateau a S x} = closure S := by
  by_cases h0 : S = ∅
  · subst h0; ext x; simp [ha.not_ge]
  · by_cases hu : S = Set.univ
    · subst hu
      ext x
      have : Nonempty X := ⟨x⟩
      simp [signedDistPlateau_univ, le_trans zero_le_one (le_max_left 1 (-a))]
    · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
      ext x
      change 0 ≤ signedDistPlateau a S x ↔ x ∈ closure S
      by_cases hx : x ∈ S
      · rw [signedDistPlateau_of_mem ha hu hx]
        exact iff_of_true Metric.infDist_nonneg (subset_closure hx)
      · rw [signedDistPlateau_of_notMem a hS_ne hx]
        constructor
        · intro hge
          have h0_dist : Metric.infDist x S ≤ 0 := by
            rcases le_max_iff.mp hge with ha_ge | hd_ge <;> linarith
          exact (Metric.mem_closure_iff_infDist_zero hS_ne).mpr
            (le_antisymm h0_dist Metric.infDist_nonneg)
        · intro hcl
          rw [Metric.infDist_zero_of_mem_closure hcl, neg_zero]
          exact le_max_right a 0

/-- Superlevel characterization `{x | -δ < signedDistPlateau a S x} = Metric.thickening δ S`
(`O_{δ₁}` in `0_main.tex:1060`) when `0 < δ`, `a < -δ`, and `S ≠ Set.univ`. -/
theorem setOf_gt_neg_signedDistPlateau {X : Type*} [PseudoMetricSpace X] {a δ : ℝ}
    (hδ : 0 < δ) (ha : a < -δ) {S : Set X} (hSc : S ≠ Set.univ) :
    {x | -δ < signedDistPlateau a S x} = Metric.thickening δ S := by
  by_cases h0 : S = ∅
  · subst h0; ext x; simp [ha.not_gt]
  · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
    have ha_neg : a < 0 := by linarith
    ext x
    change -δ < signedDistPlateau a S x ↔ x ∈ Metric.thickening δ S
    rw [Metric.mem_thickening_iff]
    by_cases hx : x ∈ S
    · rw [signedDistPlateau_of_mem ha_neg hSc hx]
      exact iff_of_true (by linarith [Metric.infDist_nonneg (x := x) (s := Sᶜ)])
        ⟨x, hx, by simpa using hδ⟩
    · rw [signedDistPlateau_of_notMem a hS_ne hx]
      rw [lt_max_iff, iff_false_intro ha.not_gt, false_or, neg_lt_neg_iff,
        Metric.infDist_lt_iff hS_ne]

/-- Outside `Metric.thickening δ S`, `signedDistPlateau a S x ≤ -δ` when `a ≤ -δ < 0`. -/
theorem signedDistPlateau_le_neg_of_notMem_thickening {X : Type*} [PseudoMetricSpace X]
    {a δ : ℝ} (hδ : 0 < δ) (ha : a ≤ -δ) {S : Set X} (hSc : S ≠ Set.univ) {x : X}
    (hx : x ∉ Metric.thickening δ S) : signedDistPlateau a S x ≤ -δ := by
  by_cases h0 : S = ∅
  · subst h0; rw [signedDistPlateau_empty]; exact ha
  · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
    have hx_notS : x ∉ S := fun hm ↦
      hx (Metric.mem_thickening_iff.mpr ⟨x, hm, by simpa using hδ⟩)
    rw [signedDistPlateau_of_notMem a hS_ne hx_notS]
    have hge : δ ≤ Metric.infDist x S := by
      rw [Metric.le_infDist hS_ne]
      intro y hy
      by_contra! hlt
      exact hx (Metric.mem_thickening_iff.mpr ⟨y, hy, hlt⟩)
    exact max_le ha (by linarith)

/-- Strict positive superlevel characterization (`O^{δ₁}` in `0_main.tex:1125, 1293`). -/
theorem gt_signedDistPlateau_iff_of_pos {X : Type*} [PseudoMetricSpace X] {a δ : ℝ}
    (ha : a < 0) (hδ : 0 < δ) {S : Set X} (hSc : S ≠ Set.univ) {x : X} :
    δ < signedDistPlateau a S x ↔ x ∈ S ∧ δ < Metric.infDist x Sᶜ := by
  by_cases h0 : S = ∅
  · subst h0; simp [(ha.trans hδ).not_gt]
  · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr h0
    by_cases hx : x ∈ S
    · rw [signedDistPlateau_of_mem ha hSc hx]; simp [hx]
    · rw [signedDistPlateau_of_notMem a hS_ne hx]
      have hle : max a (-Metric.infDist x S) ≤ 0 :=
        max_le ha.le (neg_nonpos.mpr Metric.infDist_nonneg)
      exact iff_of_false (by linarith) (fun h ↦ hx h.1)

/-- If `δ < signedDistPlateau a S x` (`a < 0 < δ`, `S ≠ Set.univ`), then
`Metric.closedBall x δ ⊆ S`. -/
theorem closedBall_subset_of_lt_signedDistPlateau {X : Type*} [PseudoMetricSpace X] {a δ : ℝ}
    (ha : a < 0) (hδ : 0 < δ) {S : Set X} (hSc : S ≠ Set.univ) {x : X}
    (hx : δ < signedDistPlateau a S x) : Metric.closedBall x δ ⊆ S := by
  obtain ⟨_, hdist⟩ := (gt_signedDistPlateau_iff_of_pos ha hδ hSc).mp hx
  intro y hy
  by_contra hyS
  have hle : Metric.infDist x Sᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem (mem_compl hyS)
  have hyd : dist x y ≤ δ := by rwa [Metric.mem_closedBall, dist_comm] at hy
  linarith

/-- If `Metric.ball x r ⊆ S` with `0 < δ < r` and `S ≠ Set.univ`, then
`δ < signedDistPlateau a S x`. -/
theorem lt_signedDistPlateau_of_ball_subset {X : Type*} [PseudoMetricSpace X] {a δ r : ℝ}
    (ha : a < 0) (hδ : 0 < δ) (hδr : δ < r) {S : Set X} (hSc : S ≠ Set.univ) {x : X}
    (hsub : Metric.ball x r ⊆ S) : δ < signedDistPlateau a S x := by
  rw [gt_signedDistPlateau_iff_of_pos ha hδ hSc]
  have hxS : x ∈ S := hsub (Metric.mem_ball_self (hδ.trans hδr))
  refine ⟨hxS, lt_of_lt_of_le hδr ?_⟩
  rw [Metric.le_infDist (Set.nonempty_compl.mpr hSc)]
  intro z hz
  by_contra! hlt
  exact hz (hsub (Metric.mem_ball.mpr (by rwa [dist_comm])))

/-- If `Metric.thickening (2 * δ) A ⊆ S` (`S ≠ Set.univ`, `a < 0 < δ`), then
`δ ≤ signedDistPlateau a S x` for all `x ∈ Metric.thickening δ A`. -/
theorem le_signedDistPlateau_of_thickening_subset {X : Type*} [PseudoMetricSpace X] {a δ : ℝ}
    (ha : a < 0) (hδ : 0 < δ) {A S : Set X} (hSc : S ≠ Set.univ)
    (hsub : Metric.thickening (2 * δ) A ⊆ S) {x : X} (hx : x ∈ Metric.thickening δ A) :
    δ ≤ signedDistPlateau a S x := by
  obtain ⟨y, hyA, hxy⟩ := Metric.mem_thickening_iff.mp hx
  have hxS : x ∈ S := hsub (Metric.mem_thickening_iff.mpr ⟨y, hyA, by linarith⟩)
  rw [signedDistPlateau_of_mem ha hSc hxS, Metric.le_infDist (Set.nonempty_compl.mpr hSc)]
  intro z hz
  by_contra! hlt
  apply hz; apply hsub; rw [Metric.mem_thickening_iff]
  refine ⟨y, hyA, (dist_triangle z x y).trans_lt ?_⟩
  rw [dist_comm z x]
  linarith

/-- Explicit radial formula `signedDistPlateau a (Metric.ball 0 r) x = max a (r - ‖x‖)` on `ℝ^d`
for `1 ≤ d`, `a < 0`, and `0 < r`. -/
theorem signedDistPlateau_ball_zero {d : ℕ} (hd : 1 ≤ d) {a r : ℝ} (ha : a < 0) (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    signedDistPlateau a (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) x = max a (r - ‖x‖) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hr_compl : r • e₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ := by
    simp [Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg hr.le, he₀]
  have hSu : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ≠ Set.univ :=
    fun hu ↦ hr_compl (hu ▸ mem_univ _)
  have hS_ne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).Nonempty :=
    ⟨0, Metric.mem_ball_self hr⟩
  by_cases hx : ‖x‖ < r
  · have hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    rw [signedDistPlateau_of_mem ha hSu hxB, max_eq_right (by linarith)]
    refine le_antisymm ?_ ?_
    · by_cases hx0 : x = 0
      · subst hx0
        simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hr.le, he₀] using
          Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin d))) hr_compl
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : EuclideanSpace ℝ (Fin d) := (r / ‖x‖) • x
        have hy_norm : ‖y‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ r hxn.ne']
        have hy_compl : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ := by
          simp [Metric.mem_ball, dist_eq_norm, hy_norm]
        have hxy : dist x y = r - ‖x‖ := by
          have hsub : x - y = (1 - r / ‖x‖) • x := by
            dsimp only [y]; rw [sub_smul, one_smul]
          have hneg : 1 - r / ‖x‖ ≤ 0 := sub_nonpos.mpr ((one_le_div hxn).mpr hx.le)
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg]
          field_simp [hxn.ne']; ring
        exact (Metric.infDist_le_dist_of_mem hy_compl).trans_eq hxy
    · rw [Metric.le_infDist ⟨r • e₀, hr_compl⟩]
      intro z hz
      have hz_norm : r ≤ ‖z‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hz
      have htri : ‖z‖ - ‖x‖ ≤ dist x z := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le z x
      linarith
  · have hxB : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx_ge : r ≤ ‖x‖ := not_lt.mp hx
    have hxn : 0 < ‖x‖ := hr.trans_le hx_ge
    rw [signedDistPlateau_of_notMem a hS_ne hxB]
    have hdist : Metric.infDist x (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) = ‖x‖ - r := by
      rw [← Metric.infDist_closure, closure_ball (0 : EuclideanSpace ℝ (Fin d)) hr.ne']
      refine le_antisymm ?_ ?_
      · let y : EuclideanSpace ℝ (Fin d) := (r / ‖x‖) • x
        have hy_norm : ‖y‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ r hxn.ne']
        have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
          simp [Metric.mem_closedBall, dist_eq_norm, hy_norm]
        have hxy : dist x y = ‖x‖ - r := by
          have hsub : x - y = (1 - r / ‖x‖) • x := by
            dsimp only [y]; rw [sub_smul, one_smul]
          have hpos : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.mpr ((div_le_one hxn).mpr hx_ge)
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hpos]
          field_simp [hxn.ne']
        exact (Metric.infDist_le_dist_of_mem hy_cb).trans_eq hxy
      · rw [Metric.le_infDist ⟨0, Metric.mem_closedBall_self hr.le⟩]
        intro z hz
        have hz_norm : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have htri : ‖x‖ - ‖z‖ ≤ dist x z := by
          rw [dist_eq_norm]; exact norm_sub_norm_le x z
        linarith
    rw [hdist, neg_sub]

end Papers.arxiv_2403_00358
