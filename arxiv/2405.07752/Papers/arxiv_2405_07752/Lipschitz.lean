module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07752.Basic

/-!
# Uniform Lipschitz Continuity of the Return Map (Appendix A)

This module formalizes shifted-window distance helpers and Appendix A (`A-LIPCONT`, Lemma
`LIPCONT`) establishing uniform Lipschitz continuity of the Poincaré return map for Bastien
Fernandez and Matteo Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits
in populations of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.supNormShiftDiff_nonneg`,
  `Papers.arxiv_2405_07752.supNormShiftDiff_comm`,
  `Papers.arxiv_2405_07752.abs_le_supNormShiftDiff`,
  `Papers.arxiv_2405_07752.supNormShiftDiff_le_iff`,
  `Papers.arxiv_2405_07752.supNormShiftDiff_triangle`,
  `Papers.arxiv_2405_07752.bddAbove_abs_sub_of_lipschitzOnWith`,
  `Papers.arxiv_2405_07752.returnMapTrajA_lipschitzOnWith`: shifted-window supremum distance
  and `LipschitzOnWith` regularity helpers.
* `Papers.arxiv_2405_07752.lipContSeq`, `Papers.arxiv_2405_07752.lipContConst`,
  `Papers.arxiv_2405_07752.lipContConst_pos`: explicit uniform Lipschitz constant independent of
  population size and initial data.
* `Papers.arxiv_2405_07752.lemma_return_map_lipschitz`,
  `Papers.arxiv_2405_07752.lemma_return_map_lipschitz_returnMapTrajA`,
  `Papers.arxiv_2405_07752.lemma_return_map_lipschitz_exists`: Lemma A.1 (`LIPCONT`).

## Source correspondence

* Appendix A (`A-LIPCONT`, Lemma `LIPCONT`, lines 807–859).

## Formalization Notes

None in this module; see `Papers/arxiv_2405_07752/README.md` (`## Formalization Notes`) for other
sections.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral
open scoped NNReal Topology

/-! ### 1. Shifted-Window Distance and `LipschitzOnWith` Helpers -/

theorem supNormShiftDiff_nonneg (A : ℝ → ℝ) (tR : ℝ) (A' : ℝ → ℝ) (tR' τ : ℝ) :
    0 ≤ supNormShiftDiff A tR A' tR' τ := by
  rw [supNormShiftDiff_def, supNormOn_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨s, _, rfl⟩
  exact abs_nonneg _

theorem supNormShiftDiff_comm (A : ℝ → ℝ) (tR : ℝ) (A' : ℝ → ℝ) (tR' τ : ℝ) :
    supNormShiftDiff A tR A' tR' τ = supNormShiftDiff A' tR' A tR τ := by
  simp only [supNormShiftDiff_def, supNormOn_def]
  congr 1
  ext y
  simp only [mem_image]
  constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, abs_sub_comm _ _⟩

theorem abs_le_supNormShiftDiff {A A' : ℝ → ℝ} {tR tR' τ : ℝ}
    (hcont : ContinuousOn (fun s ↦ A (tR + s) - A' (tR' + s)) (Icc (-τ) 0))
    {s : ℝ} (hs : s ∈ Icc (-τ) 0) :
    |A (tR + s) - A' (tR' + s)| ≤ supNormShiftDiff A tR A' tR' τ := by
  rw [supNormShiftDiff_def]
  exact abs_le_supNormOn (bddAbove_abs_image_of_continuousOn hcont) hs

theorem supNormShiftDiff_le_iff {A A' : ℝ → ℝ} {tR tR' τ C : ℝ} (hτ : 0 ≤ τ)
    (hcont : ContinuousOn (fun s ↦ A (tR + s) - A' (tR' + s)) (Icc (-τ) 0)) :
    supNormShiftDiff A tR A' tR' τ ≤ C ↔
      ∀ s ∈ Icc (-τ) 0, |A (tR + s) - A' (tR' + s)| ≤ C := by
  rw [supNormShiftDiff_def]
  exact supNormOn_le_iff (nonempty_Icc.mpr (neg_nonpos.mpr hτ))
    (bddAbove_abs_image_of_continuousOn hcont)

theorem supNormShiftDiff_triangle {A A' A'' : ℝ → ℝ} {tR tR' tR'' τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : ContinuousOn (fun s ↦ A (tR + s) - A' (tR' + s)) (Icc (-τ) 0))
    (h2 : ContinuousOn (fun s ↦ A' (tR' + s) - A'' (tR'' + s)) (Icc (-τ) 0)) :
    supNormShiftDiff A tR A'' tR'' τ ≤
      supNormShiftDiff A tR A' tR' τ + supNormShiftDiff A' tR' A'' tR'' τ := by
  have h12 : ContinuousOn (fun s ↦ A (tR + s) - A'' (tR'' + s)) (Icc (-τ) 0) := by
    have heq : (fun s ↦ A (tR + s) - A'' (tR'' + s)) =
        fun s ↦ (A (tR + s) - A' (tR' + s)) + (A' (tR' + s) - A'' (tR'' + s)) := by
      ext s; ring
    rw [heq]
    exact h1.add h2
  refine (supNormShiftDiff_le_iff hτ h12).mpr fun s hs ↦ ?_
  exact (abs_sub_le (A (tR + s)) (A' (tR' + s)) (A'' (tR'' + s))).trans
    (add_le_add (abs_le_supNormShiftDiff h1 hs) (abs_le_supNormShiftDiff h2 hs))

theorem continuousOn_sub_of_lipschitzOnWith {K₁ K₂ : ℝ≥0} {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : LipschitzOnWith K₁ f s) (hg : LipschitzOnWith K₂ g s) :
    ContinuousOn (fun t ↦ f t - g t) s :=
  hf.continuousOn.sub hg.continuousOn

theorem continuousOn_shift_sub_of_lipschitzOnWith {K₁ K₂ : ℝ≥0} {A A' : ℝ → ℝ}
    {tR tR' τ : ℝ} (hA : LipschitzOnWith K₁ A (Icc (tR - τ) tR))
    (hA' : LipschitzOnWith K₂ A' (Icc (tR' - τ) tR')) :
    ContinuousOn (fun s ↦ A (tR + s) - A' (tR' + s)) (Icc (-τ) 0) := by
  have hc1 : ContinuousOn (fun s ↦ A (tR + s)) (Icc (-τ) 0) :=
    hA.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc2 : ContinuousOn (fun s ↦ A' (tR' + s)) (Icc (-τ) 0) :=
    hA'.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact hc1.sub hc2

theorem bddAbove_abs_sub_of_lipschitzOnWith {K₁ K₂ : ℝ≥0} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : LipschitzOnWith K₁ f (Icc a b)) (hg : LipschitzOnWith K₂ g (Icc a b)) :
    BddAbove ((fun s ↦ |f s - g s|) '' Icc a b) :=
  bddAbove_abs_image_of_continuousOn (continuousOn_sub_of_lipschitzOnWith hf hg)

theorem returnMapTrajA_lipschitzOnWith {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_init : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A_init (Icc (-τ) 0)) :
    LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      (returnMapTrajA R β ν τ x₀ A_init) (Icc (-τ) 0) := by
  let tR := returnTime R ν τ A_init
  have htR_nn : 0 ≤ tR :=
    (returnTime_pos hR hν.le (hA_init (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).1).le
  have hLip := dfTrajA_lipschitzOnWith_of_init hN hR hν hνβ hτ hx₀ hA_init hA_lip htR_nn
  intro s hs t ht
  have hs_mem : tR + s ∈ Icc (-τ) tR := ⟨by linarith [hs.1, htR_nn], by linarith [hs.2]⟩
  have ht_mem : tR + t ∈ Icc (-τ) tR := ⟨by linarith [ht.1, htR_nn], by linarith [ht.2]⟩
  simpa [returnMapTrajA_apply, tR, edist_dist, Real.dist_eq,
    show tR + s - (tR + t) = s - t by ring] using hLip hs_mem ht_mem

theorem supNormShiftDiff_returnMapTrajA (R β ν τ : ℝ) {N : ℕ}
    (x x' : Fin N → ℝ) (A_init A'_init : ℝ → ℝ) :
    supNormShiftDiff (returnMapTrajA R β ν τ x A_init) 0
        (returnMapTrajA R β ν τ x' A'_init) 0 τ =
      supNormShiftDiff (dfTrajA R β ν τ x A_init) (returnTime R ν τ A_init)
        (dfTrajA R β ν τ x' A'_init) (returnTime R ν τ A'_init) τ := by
  simp only [supNormShiftDiff_def, returnMapTrajA_apply, zero_add]

/-! ### 2. Explicit Uniform Lipschitz Constant for Lemma A.1 (`LIPCONT`) -/

/-- Recurrence sequence for the finite-step `τ`-induction bound in Lemma A.1 (`LIPCONT`). -/
noncomputable def lipContSeq (R β ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let tMax := R + ν * aMax R β ν
    1 + 2 * tMax + tMax * (1 + ν * β * aMax R β ν) + (1 + tMax * ν) * lipContSeq R β ν k

@[simp]
theorem lipContSeq_zero (R β ν : ℝ) : lipContSeq R β ν 0 = 1 := by rfl

@[simp]
theorem lipContSeq_succ (R β ν : ℝ) (k : ℕ) :
    lipContSeq R β ν (k + 1) =
      1 + 2 * (R + ν * aMax R β ν) +
        (R + ν * aMax R β ν) * (1 + ν * β * aMax R β ν) +
        (1 + (R + ν * aMax R β ν) * ν) * lipContSeq R β ν k := by
  rfl

private theorem one_le_lipContSeq {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hνβ : ν < β) : ∀ k : ℕ, 1 ≤ lipContSeq R β ν k
  | 0 => le_rfl
  | k + 1 => by
    have hk := (one_le_lipContSeq hR hβ hν hνβ k).trans' zero_le_one
    have ha := (aMax_pos hR hνβ).le
    rw [lipContSeq_succ]
    have h1 : 0 ≤ 2 * (R + ν * aMax R β ν) := by positivity
    have h2 : 0 ≤ (R + ν * aMax R β ν) * (1 + ν * β * aMax R β ν) := by positivity
    have h3 : 0 ≤ (1 + (R + ν * aMax R β ν) * ν) * lipContSeq R β ν k := by positivity
    linarith

private theorem lipContSeq_le_succ {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hνβ : ν < β) (k : ℕ) : lipContSeq R β ν k ≤ lipContSeq R β ν (k + 1) := by
  have hk := (one_le_lipContSeq hR hβ hν hνβ k).trans' zero_le_one
  have ha := (aMax_pos hR hνβ).le
  rw [lipContSeq_succ]
  have h1 : 0 ≤ 2 * (R + ν * aMax R β ν) := by positivity
  have h2 : 0 ≤ (R + ν * aMax R β ν) * (1 + ν * β * aMax R β ν) := by positivity
  have h3 : 0 ≤ (R + ν * aMax R β ν) * ν * lipContSeq R β ν k := by positivity
  linarith

/-- Explicit uniform Lipschitz constant `L > 0` for the Poincaré return map in Lemma A.1
(`LIPCONT`), depending only on the system parameters `R, β, ν, τ`. -/
noncomputable def lipContConst (R β ν τ : ℝ) : ℝ :=
  let tMax := R + ν * aMax R β ν
  let cM := lipContSeq R β ν (Nat.ceil (tMax / τ) + 1)
  max (cM + β * aMax R β ν * ν) (1 + ν * β * aMax R β ν + ν * cM + ν)

theorem lipContConst_def (R β ν τ : ℝ) :
    lipContConst R β ν τ =
      max (lipContSeq R β ν (Nat.ceil ((R + ν * aMax R β ν) / τ) + 1) +
            β * aMax R β ν * ν)
          (1 + ν * β * aMax R β ν +
            ν * lipContSeq R β ν (Nat.ceil ((R + ν * aMax R β ν) / τ) + 1) + ν) := by
  rfl

theorem lipContConst_pos {R β ν τ : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hνβ : ν < β) : 0 < lipContConst R β ν τ := by
  have hc := one_le_lipContSeq hR hβ hν hνβ (Nat.ceil ((R + ν * aMax R β ν) / τ) + 1)
  have ha := aMax_pos hR hνβ
  rw [lipContConst_def]
  exact lt_of_lt_of_le (by nlinarith [mul_nonneg (mul_nonneg hβ.le ha.le) hν.le])
    (le_max_left _ _)

/-! ### 3. Step-of-`τ` Gronwall Estimate and Lemma A.1 (`LIPCONT`) -/

private theorem abs_sub_le_prefixSupNorm {N : ℕ} (hN : 0 < N) {x x' : Fin N → ℝ}
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hx'_last : x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) (i : Fin N) :
    |x i - x' i| ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x') := by
  by_cases hi : i.1 < N - 1
  · let j : Fin (N - 1) := ⟨i.1, hi⟩
    have hj : Fin.castLE (Nat.sub_le N 1) j = i := by ext; rfl
    simpa [hj, Pi.sub_apply] using abs_le_prefixSupNorm (Nat.sub_le N 1) (x - x') j
  · have hi_lt : i.1 < N := i.isLt
    have hi_eq : i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq, hx_last, hx'_last, sub_self, abs_zero]
    exact prefixSupNorm_nonneg _ _ _

private theorem dfTrajX_eq_piecewise_before_return {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    {x : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hA : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A_init (Icc (-τ) 0))
    {tTop : ℝ} (htTop : tTop ≤ returnTime R ν τ A_init)
    (hmax : maxConc hN x < returnTime R ν τ A_init) :
    ∀ i : Fin N, ∀ u ∈ Ioc 0 tTop,
      dfTrajX R β ν τ x A_init u i =
        if u ≤ x i then x i - u
        else x i + R + ν * dfTrajA R β ν τ x A_init (x i - τ) - u := by
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ
    (fun i ↦ (hx i).1) (fun s hs ↦ (hA s hs).1)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ htraj hx hA hA_lip hx_last
    (by simpa [returnTime_def] using hmax)
  intro i u hu
  split_ifs with hle
  · exact htraj.x_before_first i u hu.1.le hle
  · push Not at hle
    have h1 := hord.1 i
    have hgt : firingSeq R ν τ (x i) (dfTrajA R β ν τ x A_init) 0 < u := by
      rwa [h1.1]
    have hle' : u ≤ firingSeq R ν τ (x i) (dfTrajA R β ν τ x A_init) 1 :=
      hu.2.trans (htTop.trans (by simpa [returnTime_def] using h1.2.1))
    rw [htraj.x_between_firings i 0 u hgt hle', firingSeq_succ, firingSeq_zero]

private theorem intervalIntegral_abs_trajX_sub_le {R β ν τ : ℝ} {N : ℕ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β)
    {x x' : Fin N → ℝ} {A A' : ℝ → ℝ} {X X' : ℝ → Fin N → ℝ}
    {t tTop Δ C : ℝ} (ht : 0 < t) (htTop : t ≤ tTop)
    (htTop_le : tTop ≤ R + ν * aMax R β ν) (hΔ : 0 ≤ Δ) (hC : 0 ≤ C)
    (hX_box : ∀ u, 0 ≤ u → ∀ i, X u i ∈ Icc 0 (R + ν * aMax R β ν))
    (hX'_box : ∀ u, 0 ≤ u → ∀ i, X' u i ∈ Icc 0 (R + ν * aMax R β ν))
    (hX_pw : ∀ i, ∀ u ∈ Ioc 0 tTop,
      X u i = if u ≤ x i then x i - u else x i + R + ν * A (x i - τ) - u)
    (hX'_pw : ∀ i, ∀ u ∈ Ioc 0 tTop,
      X' u i = if u ≤ x' i then x' i - u else x' i + R + ν * A' (x' i - τ) - u)
    (i : Fin N) (hxi_nn : 0 ≤ x i) (hx'i_nn : 0 ≤ x' i) (hdx : |x i - x' i| ≤ Δ)
    (h_after : max (x i) (x' i) < t →
      |A (x i - τ) - A' (x' i - τ)| ≤ (β * aMax R β ν + C) * Δ) :
    IntervalIntegrable (fun u ↦ |X u i - X' u i|) volume 0 t ∧
      ∫ u in (0 : ℝ)..t, |X u i - X' u i| ≤
        (2 * (R + ν * aMax R β ν) +
          (R + ν * aMax R β ν) * (1 + ν * β * aMax R β ν) +
          (R + ν * aMax R β ν) * ν * C) * Δ := by
  let tMax := R + ν * aMax R β ν
  have ha_pos : 0 < aMax R β ν := aMax_pos hR hνβ
  have htMax_nn : 0 ≤ tMax := by dsimp [tMax]; have := ha_pos.le; positivity
  let a : ℝ := min t (min (x i) (x' i))
  let b : ℝ := min t (max (x i) (x' i))
  have ha_nn : 0 ≤ a := le_min ht.le (le_min hxi_nn hx'i_nn)
  have hab : a ≤ b := min_le_min le_rfl min_le_max
  have hbt : b ≤ t := min_le_left _ _
  let c₁ : ℝ := |x i - x' i|
  let c₂ : ℝ := if x i ≤ x' i then |x i + R + ν * A (x i - τ) - x' i|
    else |x i - (x' i + R + ν * A' (x' i - τ))|
  let c₃ : ℝ := |(x i - x' i) + ν * (A (x i - τ) - A' (x' i - τ))|
  have h_eq1 : ∀ u ∈ uIoc 0 a, |X u i - X' u i| = c₁ := fun u hu ↦ by
    rw [uIoc_of_le ha_nn] at hu
    have hut : u ∈ Ioc 0 tTop := ⟨hu.1, hu.2.trans (hab.trans (hbt.trans htTop))⟩
    have hux : u ≤ x i := hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hux' : u ≤ x' i := hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hX_pw i u hut, hX'_pw i u hut]; split_ifs
    dsimp [c₁]; congr 1; ring
  have h_eq2 : ∀ u ∈ uIoc a b, |X u i - X' u i| = c₂ := fun u hu ↦ by
    rw [uIoc_of_le hab] at hu
    have hut : u ∈ Ioc 0 tTop := ⟨ha_nn.trans_lt hu.1, hu.2.trans (hbt.trans htTop)⟩
    have ha_lt_t : a < t := lt_of_lt_of_le (hu.1.trans_le hu.2) hbt
    have ha_eq : a = min (x i) (x' i) := by
      dsimp [a] at ha_lt_t ⊢; exact min_eq_right_of_lt (by simpa [min_lt_iff] using ha_lt_t)
    rw [hX_pw i u hut, hX'_pw i u hut]
    by_cases hle : x i ≤ x' i
    · have hx1 : ¬ u ≤ x i := not_le.mpr (by rw [ha_eq, min_eq_left hle] at hu; exact hu.1)
      have hx2 : u ≤ x' i := hu.2.trans ((min_le_right _ _).trans (max_eq_right hle).le)
      dsimp [c₂]; split_ifs; congr 1; ring
    · have hle' : x' i ≤ x i := (not_le.mp hle).le
      have hx1 : u ≤ x i := hu.2.trans ((min_le_right _ _).trans (max_eq_left hle').le)
      have hx2 : ¬ u ≤ x' i := not_le.mpr (by rw [ha_eq, min_eq_right hle'] at hu; exact hu.1)
      dsimp [c₂]; split_ifs; congr 1; ring
  have h_eq3 : ∀ u ∈ uIoc b t, |X u i - X' u i| = c₃ := fun u hu ↦ by
    rw [uIoc_of_le hbt] at hu
    have hut : u ∈ Ioc 0 tTop := ⟨(ha_nn.trans hab).trans_lt hu.1, hu.2.trans htTop⟩
    have hb_lt_t : b < t := lt_of_lt_of_le hu.1 hu.2
    have hb_eq : b = max (x i) (x' i) := by
      dsimp [b] at hb_lt_t ⊢; exact min_eq_right_of_lt (by simpa [min_lt_iff] using hb_lt_t)
    have hmax_lt : max (x i) (x' i) < u := hb_eq ▸ hu.1
    have hx1 : ¬ u ≤ x i := not_le.mpr ((le_max_left _ _).trans_lt hmax_lt)
    have hx2 : ¬ u ≤ x' i := not_le.mpr ((le_max_right _ _).trans_lt hmax_lt)
    rw [hX_pw i u hut, hX'_pw i u hut]; split_ifs
    dsimp [c₃]; congr 1; ring
  have hint1 : IntervalIntegrable (fun u ↦ |X u i - X' u i|) volume 0 a :=
    intervalIntegrable_const.congr fun u hu ↦ (h_eq1 u hu).symm
  have hint2 : IntervalIntegrable (fun u ↦ |X u i - X' u i|) volume a b :=
    intervalIntegrable_const.congr fun u hu ↦ (h_eq2 u hu).symm
  have hint3 : IntervalIntegrable (fun u ↦ |X u i - X' u i|) volume b t :=
    intervalIntegrable_const.congr fun u hu ↦ (h_eq3 u hu).symm
  have hsplit : ∫ u in (0 : ℝ)..t, |X u i - X' u i| = a * c₁ + (b - a) * c₂ + (t - b) * c₃ := by
    have hi1 : ∫ u in (0 : ℝ)..a, |X u i - X' u i| = a * c₁ := by
      rw [integral_congr_ae (ae_of_all _ h_eq1), intervalIntegral.integral_const, smul_eq_mul,
        sub_zero]
    have hi2 : ∫ u in a..b, |X u i - X' u i| = (b - a) * c₂ := by
      rw [integral_congr_ae (ae_of_all _ h_eq2), intervalIntegral.integral_const, smul_eq_mul]
    have hi3 : ∫ u in b..t, |X u i - X' u i| = (t - b) * c₃ := by
      rw [integral_congr_ae (ae_of_all _ h_eq3), intervalIntegral.integral_const, smul_eq_mul]
    rw [← integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← integral_add_adjacent_intervals hint1 hint2, hi1, hi2, hi3]
  have hterm1 : a * c₁ ≤ tMax * Δ :=
    mul_le_mul (hab.trans (hbt.trans (htTop.trans htTop_le))) hdx (abs_nonneg _) htMax_nn
  have hterm2 : (b - a) * c₂ ≤ tMax * Δ := by
    rcases eq_or_lt_of_le hab with h_eq | h_lt
    · rw [← h_eq, sub_self, zero_mul]; exact mul_nonneg htMax_nn hΔ
    · let u₀ : ℝ := (a + b) / 2
      have hu₀_mem : u₀ ∈ uIoc a b := by
        rw [uIoc_of_le hab]; exact ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
      have hu₀_nn : 0 ≤ u₀ := ha_nn.trans (by dsimp [u₀]; linarith)
      have hc₂_eq : c₂ = |X u₀ i - X' u₀ i| := (h_eq2 u₀ hu₀_mem).symm
      have hc₂_le : c₂ ≤ tMax := by
        rw [hc₂_eq, abs_le]
        have h1 := hX_box u₀ hu₀_nn i; have h2 := hX'_box u₀ hu₀_nn i
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hba_le : b - a ≤ Δ := by
        have h1 : b - a ≤ max (x i) (x' i) - min (x i) (x' i) := by
          dsimp [a, b]
          rcases le_total t (min (x i) (x' i)) with htm | hmt
          · rw [min_eq_left htm, min_eq_left (htm.trans min_le_max)]
            linarith [(min_le_max : min (x i) (x' i) ≤ max (x i) (x' i))]
          · rw [min_eq_right hmt]; linarith [min_le_right t (max (x i) (x' i))]
        have h2 : max (x i) (x' i) - min (x i) (x' i) = |x i - x' i| := by
          rcases le_total (x i) (x' i) with h | h
          · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
          · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        linarith
      exact (mul_le_mul hba_le hc₂_le (by rw [hc₂_eq]; exact abs_nonneg _) hΔ).trans_eq
        (mul_comm _ _)
  have hterm3 : (t - b) * c₃ ≤ tMax * ((1 + ν * β * aMax R β ν) + ν * C) * Δ := by
    rcases eq_or_lt_of_le hbt with h_eq | h_lt
    · rw [h_eq, sub_self, zero_mul]
      have := ha_pos.le
      have := (hν.trans hνβ).le
      have hfac : 0 ≤ (1 + ν * β * aMax R β ν) + ν * C := by positivity
      exact mul_nonneg (mul_nonneg htMax_nn hfac) hΔ
    · have hb_eq : b = max (x i) (x' i) := by
        dsimp [b] at h_lt ⊢; exact min_eq_right_of_lt (by simpa [min_lt_iff] using h_lt)
      have hA_diff := h_after (hb_eq ▸ h_lt)
      have hc₃_le : c₃ ≤ ((1 + ν * β * aMax R β ν) + ν * C) * Δ := by
        have htri : c₃ ≤ |x i - x' i| + ν * |A (x i - τ) - A' (x' i - τ)| := by
          dsimp [c₃]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hν])
        have hmul := mul_le_mul_of_nonneg_left hA_diff hν.le
        nlinarith [hdx, htri, hmul]
      have htb_le : t - b ≤ tMax := by linarith [ha_nn.trans hab, htTop.trans htTop_le]
      have h1 : (t - b) * c₃ ≤ tMax * (((1 + ν * β * aMax R β ν) + ν * C) * Δ) :=
        mul_le_mul htb_le hc₃_le (abs_nonneg _) htMax_nn
      linarith
  refine ⟨(hint1.trans hint2).trans hint3, ?_⟩
  rw [hsplit]
  linarith

private theorem dfTrajA_sub_le_add_integral {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    {x x' : Fin N → ℝ} {A_init A'_init : ℝ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i)
    (hA : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) (hA' : ∀ s ∈ Icc (-τ) 0, 0 ≤ A'_init s)
    {t : ℝ} (ht : 0 < t)
    (hint_abs : ∀ i : Fin N, IntervalIntegrable
      (fun u ↦ |dfTrajX R β ν τ x A_init u i - dfTrajX R β ν τ x' A'_init u i|) volume 0 t) :
    |dfTrajA R β ν τ x A_init t - dfTrajA R β ν τ x' A'_init t| ≤
      |A_init 0 - A'_init 0| + (1 / (N : ℝ)) *
        ∑ i : Fin N, ∫ u in (0 : ℝ)..t,
          |dfTrajX R β ν τ x A_init u i - dfTrajX R β ν τ x' A'_init u i| := by
  let X := dfTrajX R β ν τ x A_init
  let A := dfTrajA R β ν τ x A_init
  let X' := dfTrajX R β ν τ x' A'_init
  let A' := dfTrajA R β ν τ x' A'_init
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν hτ hx hA
  have htraj' := isDFTrajectory_dfTraj (β := β) hN hR hν hτ hx' hA'
  let g : ℝ → ℝ := fun u ↦ Real.exp (-β * (t - u)) * meanConc (X u)
  let g' : ℝ → ℝ := fun u ↦ Real.exp (-β * (t - u)) * meanConc (X' u)
  have hg_eq : g = fun u ↦ (Real.exp (β * u) * meanConc (X u)) * Real.exp (-β * t) := by
    ext u; dsimp [g]
    rw [mul_assoc, mul_comm (meanConc (X u)), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hg'_eq : g' = fun u ↦ (Real.exp (β * u) * meanConc (X' u)) * Real.exp (-β * t) := by
    ext u; dsimp [g']
    rw [mul_assoc, mul_comm (meanConc (X' u)), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_g : IntervalIntegrable g volume 0 t := by
    rw [hg_eq]; exact (htraj.mean_integrable t ht.le).mul_const _
  have hint_g' : IntervalIntegrable g' volume 0 t := by
    rw [hg'_eq]; exact (htraj'.mean_integrable t ht.le).mul_const _
  have hdiff_eq : A t - A' t =
      (A 0 - A' 0) * Real.exp (-β * t) + ∫ u in (0 : ℝ)..t, (g u - g' u) := by
    have hA_eq : A t = A 0 * Real.exp (-β * t) + ∫ u in (0 : ℝ)..t, g u := by
      dsimp [A]; rw [htraj.evol_A t ht.le, phiFlow_def, add_mul, hg_eq,
        intervalIntegral.integral_mul_const]
    have hA'_eq : A' t = A' 0 * Real.exp (-β * t) + ∫ u in (0 : ℝ)..t, g' u := by
      dsimp [A']; rw [htraj'.evol_A t ht.le, phiFlow_def, add_mul, hg'_eq,
        intervalIntegral.integral_mul_const]
    rw [hA_eq, hA'_eq, intervalIntegral.integral_sub hint_g hint_g']; ring
  have hterm0 : |(A 0 - A' 0) * Real.exp (-β * t)| ≤ |A_init 0 - A'_init 0| := by
    dsimp [A, A']
    rw [abs_mul, abs_of_pos (Real.exp_pos _), htraj.init_A 0 ⟨by linarith, le_rfl⟩,
      htraj'.init_A 0 ⟨by linarith, le_rfl⟩]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hint_sum : IntervalIntegrable
      (fun u ↦ (1 / (N : ℝ)) * ∑ i : Fin N, |X u i - X' u i|) volume 0 t := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ (fun i _ ↦ hint_abs i)).const_mul (1 / (N : ℝ))
  have hpw_le : ∀ u ∈ Icc 0 t,
      |g u - g' u| ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |X u i - X' u i| := fun u hu ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hexp_le : Real.exp (-β * (t - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.2])
    have h_eq : g u - g' u =
        Real.exp (-β * (t - u)) * ((∑ i : Fin N, (X u i - X' u i)) / (N : ℝ)) := by
      dsimp [g, g']; simp only [meanConc_def]; rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    rw [h_eq, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hN_pos]
    have hsum_le : |∑ i : Fin N, (X u i - X' u i)| / (N : ℝ) ≤
        (1 / (N : ℝ)) * ∑ i : Fin N, |X u i - X' u i| := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN_pos.le
    exact (mul_le_mul_of_nonneg_right hexp_le (div_nonneg (abs_nonneg _) hN_pos.le)).trans
      (by simpa only [one_mul] using hsum_le)
  have h_int_bound : |∫ u in (0 : ℝ)..t, (g u - g' u)| ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, ∫ u in (0 : ℝ)..t, |X u i - X' u i| := by
    have hm := (intervalIntegral.abs_integral_le_integral_abs ht.le).trans
      (integral_mono_on ht.le (hint_g.sub hint_g').abs hint_sum hpw_le)
    rwa [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ ↦ hint_abs i)] at hm
  rw [show dfTrajA R β ν τ x A_init t - dfTrajA R β ν τ x' A'_init t = A t - A' t from rfl,
    hdiff_eq]
  exact (abs_add_le _ _).trans (add_le_add hterm0 h_int_bound)

private theorem dfTrajA_sub_step {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 < τ)
    {x x' : Fin N → ℝ} {A_init A'_init : ℝ → ℝ}
    (hx : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx' : ∀ i, x' i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hx'_last : x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hA : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA' : ∀ s ∈ Icc (-τ) 0, A'_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A_init (Icc (-τ) 0))
    (hA'_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A'_init (Icc (-τ) 0))
    (hmax_x : maxConc hN x < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    (hmax_x' : maxConc hN x' < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    {k : ℕ}
    (ih : ∀ t ∈ Icc (-τ) (min (min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
        ((k : ℝ) * τ)),
      |dfTrajA R β ν τ x A_init t - dfTrajA R β ν τ x' A'_init t| ≤
        lipContSeq R β ν k *
          max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
            (supNormShiftDiff A_init 0 A'_init 0 τ)) :
    ∀ t ∈ Icc (-τ) (min (min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
        (((k + 1 : ℕ) : ℝ) * τ)),
      |dfTrajA R β ν τ x A_init t - dfTrajA R β ν τ x' A'_init t| ≤
        lipContSeq R β ν (k + 1) *
          max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
            (supNormShiftDiff A_init 0 A'_init 0 τ) := by
  have hνβ := condOrder_lt_beta hR hβ hcond
  have ha_pos := aMax_pos hR hνβ
  let tTop := min (returnTime R ν τ A_init) (returnTime R ν τ A'_init)
  let Δ := max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
    (supNormShiftDiff A_init 0 A'_init 0 τ)
  have hΔ_nn : 0 ≤ Δ := le_trans (prefixSupNorm_nonneg _ _ _) (le_max_left _ _)
  intro t ht
  by_cases htk : t ≤ (k : ℝ) * τ
  · exact (ih t ⟨ht.1, le_min (ht.2.trans (min_le_left _ _)) htk⟩).trans
      (mul_le_mul_of_nonneg_right (lipContSeq_le_succ hR hβ hν hνβ k) hΔ_nn)
  · push Not at htk
    have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hτ.le) htk
    have ht_le_top : t ≤ tTop := ht.2.trans (min_le_left _ _)
    have ht_le_succ : t ≤ ((k + 1 : ℕ) : ℝ) * τ := ht.2.trans (min_le_right _ _)
    have htTop_le : tTop ≤ R + ν * aMax R β ν := min_le_of_left_le (by
      rw [returnTime_def]
      linarith [mul_le_mul_of_nonneg_left (hA (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).2 hν.le])
    have hdx : ∀ i : Fin N, |x i - x' i| ≤ Δ := fun i ↦
      (abs_sub_le_prefixSupNorm hN hx_last hx'_last i).trans (le_max_left _ _)
    have hcont_init : ContinuousOn (fun s ↦ A_init (0 + s) - A'_init (0 + s)) (Icc (-τ) 0) := by
      simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hA_lip hA'_lip
    have hdA0 : |A_init 0 - A'_init 0| ≤ Δ := by
      have h0 := abs_le_supNormShiftDiff hcont_init ⟨by linarith, le_rfl⟩
      simp only [zero_add] at h0; exact h0.trans (le_max_right _ _)
    have hA_lip_all := dfTrajA_lipschitzOnWith_of_init hN hR hν hνβ hτ.le hx hA hA_lip
      (T := R + ν * aMax R β ν) (by have := ha_pos.le; positivity)
    have hX_pw := dfTrajX_eq_piecewise_before_return hN hR hν hνβ hcond hτ.le hx hx_last hA
      hA_lip (tTop := tTop) (min_le_left _ _) (hmax_x.trans_le (min_le_left _ _))
    have hX'_pw := dfTrajX_eq_piecewise_before_return hN hR hν hνβ hcond hτ.le hx' hx'_last hA'
      hA'_lip (tTop := tTop) (min_le_right _ _) (hmax_x'.trans_le (min_le_right _ _))
    have h_i : ∀ i : Fin N,
        IntervalIntegrable (fun u ↦
          |dfTrajX R β ν τ x A_init u i - dfTrajX R β ν τ x' A'_init u i|) volume 0 t ∧
          ∫ u in (0 : ℝ)..t,
            |dfTrajX R β ν τ x A_init u i - dfTrajX R β ν τ x' A'_init u i| ≤
            (2 * (R + ν * aMax R β ν) +
              (R + ν * aMax R β ν) * (1 + ν * β * aMax R β ν) +
              (R + ν * aMax R β ν) * ν * lipContSeq R β ν k) * Δ := fun i ↦ by
      refine intervalIntegral_abs_trajX_sub_le hR hν hνβ ht_pos ht_le_top htTop_le hΔ_nn
        ((one_le_lipContSeq hR hβ hν hνβ k).trans' zero_le_one)
        (dfTraj_mem_box hN hR hν hνβ hτ.le hx hA).1
        (dfTraj_mem_box hN hR hν hνβ hτ.le hx' hA').1
        hX_pw hX'_pw i (hx i).1 (hx' i).1 (hdx i) fun hmax_i ↦ ?_
      have hx'_lt_t : x' i < t := (le_max_right _ _).trans_lt hmax_i
      have hLip_A : |dfTrajA R β ν τ x A_init (x i - τ) -
            dfTrajA R β ν τ x A_init (x' i - τ)| ≤ (β * aMax R β ν) * Δ := by
        have hd := hA_lip_all.dist_le_mul
          (x i - τ) ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
          (x' i - τ) ⟨by linarith [(hx' i).1], by linarith [(hx' i).2]⟩
        change |dfTrajA R β ν τ x A_init (x i - τ) - dfTrajA R β ν τ x A_init (x' i - τ)| ≤
          (β * aMax R β ν) * |(x i - τ) - (x' i - τ)| at hd
        rw [show (x i - τ) - (x' i - τ) = x i - x' i by ring] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (hdx i) (mul_nonneg hβ.le ha_pos.le))
      have hx'i_ih : x' i - τ ∈ Icc (-τ) (min tTop ((k : ℝ) * τ)) := by
        refine ⟨by linarith [(hx' i).1], le_min (by linarith [ht_le_top]) ?_⟩
        have h1 : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
        linarith [hx'_lt_t, ht_le_succ]
      exact (abs_sub_le (dfTrajA R β ν τ x A_init (x i - τ))
          (dfTrajA R β ν τ x A_init (x' i - τ))
          (dfTrajA R β ν τ x' A'_init (x' i - τ))).trans
        (by linarith [hLip_A, ih (x' i - τ) hx'i_ih])
    have h_base := dfTrajA_sub_le_add_integral hN hR hβ hν.le hτ.le
      (fun i ↦ (hx i).1) (fun i ↦ (hx' i).1) (fun s hs ↦ (hA s hs).1)
      (fun s hs ↦ (hA' s hs).1) ht_pos (fun i ↦ (h_i i).1)
    have h_avg : (1 / (N : ℝ)) * ∑ i : Fin N, ∫ u in (0 : ℝ)..t,
          |dfTrajX R β ν τ x A_init u i - dfTrajX R β ν τ x' A'_init u i| ≤
        (2 * (R + ν * aMax R β ν) +
          (R + ν * aMax R β ν) * (1 + ν * β * aMax R β ν) +
          (R + ν * aMax R β ν) * ν * lipContSeq R β ν k) * Δ := by
      rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hN)]
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (h_i i).2
    have hk_nn := (one_le_lipContSeq hR hβ hν hνβ k).trans' zero_le_one
    have h_seq_le : 1 + 2 * (R + ν * aMax R β ν) +
          (R + ν * aMax R β ν) * (1 + ν * β * aMax R β ν) +
          (R + ν * aMax R β ν) * ν * lipContSeq R β ν k ≤ lipContSeq R β ν (k + 1) := by
      rw [lipContSeq_succ]; linarith
    exact (h_base.trans (add_le_add hdA0 h_avg)).trans
      (by linarith [mul_le_mul_of_nonneg_right h_seq_le hΔ_nn])

private theorem dfTrajA_sub_le_lipContM {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 < τ)
    {x x' : Fin N → ℝ} {A_init A'_init : ℝ → ℝ}
    (hx : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx' : ∀ i, x' i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hx'_last : x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hA : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA' : ∀ s ∈ Icc (-τ) 0, A'_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A_init (Icc (-τ) 0))
    (hA'_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A'_init (Icc (-τ) 0))
    (hmax_x : maxConc hN x < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    (hmax_x' : maxConc hN x' < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    {t : ℝ} (ht_lo : -τ ≤ t)
    (ht_hi : t ≤ min (returnTime R ν τ A_init) (returnTime R ν τ A'_init)) :
    |dfTrajA R β ν τ x A_init t - dfTrajA R β ν τ x' A'_init t| ≤
      lipContSeq R β ν (Nat.ceil ((R + ν * aMax R β ν) / τ) + 1) *
        max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
          (supNormShiftDiff A_init 0 A'_init 0 τ) := by
  have h_ind : ∀ k : ℕ, ∀ s ∈ Icc (-τ) (min (min (returnTime R ν τ A_init)
        (returnTime R ν τ A'_init)) ((k : ℝ) * τ)),
      |dfTrajA R β ν τ x A_init s - dfTrajA R β ν τ x' A'_init s| ≤
        lipContSeq R β ν k * max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
          (supNormShiftDiff A_init 0 A'_init 0 τ) := by
    intro k; induction k with
    | zero =>
      intro s hs
      have hs0 : s ≤ 0 := (hs.2.trans (min_le_right _ _)).trans (by simp)
      have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.le
        (fun i ↦ (hx i).1) (fun u hu ↦ (hA u hu).1)
      have htraj' := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.le
        (fun i ↦ (hx' i).1) (fun u hu ↦ (hA' u hu).1)
      have hcont : ContinuousOn (fun u ↦ A_init (0 + u) - A'_init (0 + u)) (Icc (-τ) 0) := by
        simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hA_lip hA'_lip
      have h0 := abs_le_supNormShiftDiff hcont ⟨hs.1, hs0⟩
      simp only [zero_add] at h0
      rw [htraj.init_A s ⟨hs.1, hs0⟩, htraj'.init_A s ⟨hs.1, hs0⟩, lipContSeq_zero, one_mul]
      exact h0.trans (le_max_right _ _)
    | succ k ih =>
      exact dfTrajA_sub_step hN hR hβ hν hcond hτ hx hx' hx_last hx'_last hA hA'
        hA_lip hA'_lip hmax_x hmax_x' ih
  let M : ℕ := Nat.ceil ((R + ν * aMax R β ν) / τ) + 1
  have hM_bound : R + ν * aMax R β ν ≤ (M : ℝ) * τ := by
    have h1 : (R + ν * aMax R β ν) / τ ≤ (Nat.ceil ((R + ν * aMax R β ν) / τ) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((R + ν * aMax R β ν) / τ) : ℝ) ≤ (M : ℝ) := by
      dsimp [M]; push_cast; linarith
    exact (div_le_iff₀ hτ).mp (h1.trans h2)
  have ht_top_le : min (returnTime R ν τ A_init) (returnTime R ν τ A'_init) ≤ (M : ℝ) * τ := by
    refine (min_le_left _ _).trans ?_
    rw [returnTime_def]
    linarith [mul_le_mul_of_nonneg_left (hA (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).2 hν.le,
      hM_bound]
  exact h_ind M t ⟨ht_lo, le_min ht_hi (ht_hi.trans ht_top_le)⟩

private theorem returnMap_shiftDiff_bound {R β ν τ : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hτ : 0 < τ) (hτR : τ < R)
    {N : ℕ} (hN : 0 < N) (x x' : Fin N → ℝ) (A_init A'_init : ℝ → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx' : ∀ i, x' i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hx'_last : x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hA : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA' : ∀ s ∈ Icc (-τ) 0, A'_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A_init (Icc (-τ) 0))
    (hA'_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A'_init (Icc (-τ) 0))
    (hmax_x : maxConc hN x < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    (hmax_x' : maxConc hN x' < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init)) :
    supNormShiftDiff (dfTrajA R β ν τ x A_init) (returnTime R ν τ A_init)
        (dfTrajA R β ν τ x' A'_init) (returnTime R ν τ A'_init) τ ≤
      (lipContSeq R β ν (Nat.ceil ((R + ν * aMax R β ν) / τ) + 1) + β * aMax R β ν * ν) *
        max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
          (supNormShiftDiff A_init 0 A'_init 0 τ) := by
  wlog htR : returnTime R ν τ A_init ≤ returnTime R ν τ A'_init generalizing x x' A_init A'_init
  · rw [supNormShiftDiff_comm]
    have hcomm1 : prefixSupNorm (N - 1) (Nat.sub_le N 1) (x' - x) =
        prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x') := prefixSupNorm_sub_comm _ _ _ _
    have hcomm2 : supNormShiftDiff A'_init 0 A_init 0 τ = supNormShiftDiff A_init 0 A'_init 0 τ :=
      supNormShiftDiff_comm _ _ _ _ _
    have hmin : min (returnTime R ν τ A'_init) (returnTime R ν τ A_init) =
        min (returnTime R ν τ A_init) (returnTime R ν τ A'_init) := min_comm _ _
    simpa only [hcomm1, hcomm2] using this x' x A'_init A_init hx' hx hx'_last hx_last hA' hA
      hA'_lip hA_lip (hmin ▸ hmax_x') (hmin ▸ hmax_x) (not_le.mp htR).le
  have hνβ := condOrder_lt_beta hR hβ hcond
  have ha_pos := aMax_pos hR hνβ
  let tMax := R + ν * aMax R β ν
  let tR := returnTime R ν τ A_init
  let tR' := returnTime R ν τ A'_init
  let Δ := max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
    (supNormShiftDiff A_init 0 A'_init 0 τ)
  have htR_ge : R ≤ tR := by
    dsimp [tR]; rw [returnTime_def]
    linarith [mul_nonneg hν.le (hA (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).1]
  have htR'_ge : R ≤ tR' := by
    dsimp [tR']; rw [returnTime_def]
    linarith [mul_nonneg hν.le (hA' (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).1]
  have htR_le_tMax : tR ≤ tMax := by
    dsimp [tR, tMax]; rw [returnTime_def]
    linarith [mul_le_mul_of_nonneg_left (hA (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).2 hν.le]
  have htR'_le_tMax : tR' ≤ tMax := by
    dsimp [tR', tMax]; rw [returnTime_def]
    linarith [mul_le_mul_of_nonneg_left (hA' (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).2 hν.le]
  have htMax_nn : 0 ≤ tMax := by dsimp [tMax]; have := ha_pos.le; positivity
  have hLipA := dfTrajA_lipschitzOnWith_nonneg hN hR hν hνβ hτ.le hx hA htMax_nn
  have hLipA' := dfTrajA_lipschitzOnWith_nonneg hN hR hν hνβ hτ.le hx' hA' htMax_nn
  have hcont_ret : ContinuousOn
      (fun s ↦ dfTrajA R β ν τ x A_init (tR + s) - dfTrajA R β ν τ x' A'_init (tR' + s))
      (Icc (-τ) 0) := by
    have hc1 : ContinuousOn (fun s ↦ dfTrajA R β ν τ x A_init (tR + s)) (Icc (-τ) 0) :=
      hLipA.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        ⟨by linarith [hτR, hs.1, htR_ge], by linarith [hs.2, htR_le_tMax]⟩
    have hc2 : ContinuousOn (fun s ↦ dfTrajA R β ν τ x' A'_init (tR' + s)) (Icc (-τ) 0) :=
      hLipA'.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        ⟨by linarith [hτR, hs.1, htR'_ge], by linarith [hs.2, htR'_le_tMax]⟩
    exact hc1.sub hc2
  have hcont_init : ContinuousOn (fun s ↦ A_init (0 + s) - A'_init (0 + s)) (Icc (-τ) 0) := by
    simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hA_lip hA'_lip
  refine (supNormShiftDiff_le_iff hτ.le hcont_ret).mpr fun s hs ↦ ?_
  have h1 := dfTrajA_sub_le_lipContM hN hR hβ hν hcond hτ hx hx' hx_last hx'_last hA hA'
    hA_lip hA'_lip hmax_x hmax_x' (t := tR + s)
    (by linarith [hs.1, htR_ge, hτ.le]) (le_min (by linarith [hs.2]) (by linarith [hs.2]))
  have h2 : |dfTrajA R β ν τ x' A'_init (tR + s) - dfTrajA R β ν τ x' A'_init (tR' + s)| ≤
      (β * aMax R β ν) * |tR - tR'| := by
    have hd := hLipA'.dist_le_mul (tR + s)
      ⟨by linarith [hτR, hs.1, htR_ge], by linarith [hs.2, htR_le_tMax]⟩
      (tR' + s) ⟨by linarith [hτR, hs.1, htR'_ge], by linarith [hs.2, htR'_le_tMax]⟩
    change |dfTrajA R β ν τ x' A'_init (tR + s) - dfTrajA R β ν τ x' A'_init (tR' + s)| ≤
      (β * aMax R β ν) * |(tR + s) - (tR' + s)| at hd
    rw [show tR + s - (tR' + s) = tR - tR' by ring] at hd
    exact hd
  have htR_diff : |tR - tR'| ≤ ν * Δ := by
    have heq : tR - tR' = ν * (A_init (-τ) - A'_init (-τ)) := by
      dsimp [tR, tR']; rw [returnTime_def, returnTime_def]; ring
    rw [heq, abs_mul, abs_of_pos hν]
    have h0 := abs_le_supNormShiftDiff hcont_init ⟨le_rfl, neg_nonpos.mpr hτ.le⟩
    simp only [zero_add] at h0
    exact mul_le_mul_of_nonneg_left (h0.trans (le_max_right _ _)) hν.le
  have h2' : |dfTrajA R β ν τ x' A'_init (tR + s) - dfTrajA R β ν τ x' A'_init (tR' + s)| ≤
      (β * aMax R β ν * ν) * Δ := by
    have hmul := mul_le_mul_of_nonneg_left htR_diff (mul_nonneg hβ.le ha_pos.le)
    nlinarith [h2, hmul]
  exact (abs_sub_le (dfTrajA R β ν τ x A_init (tR + s))
      (dfTrajA R β ν τ x' A'_init (tR + s)) (dfTrajA R β ν τ x' A'_init (tR' + s))).trans
    (by linarith [h1, h2'])

private theorem returnMap_prefixSupNorm_bound {R β ν τ : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 < τ)
    {N : ℕ} (hN : 0 < N) (x x' : Fin N → ℝ) (A_init A'_init : ℝ → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx' : ∀ i, x' i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hx'_last : x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hA : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA' : ∀ s ∈ Icc (-τ) 0, A'_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A_init (Icc (-τ) 0))
    (hA'_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A'_init (Icc (-τ) 0))
    (hmax_x : maxConc hN x < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    (hmax_x' : maxConc hN x' < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init)) :
    prefixSupNorm (N - 1) (Nat.sub_le N 1)
        (returnMapTrajX R β ν τ x A_init - returnMapTrajX R β ν τ x' A'_init) ≤
      (1 + ν * β * aMax R β ν +
          ν * lipContSeq R β ν (Nat.ceil ((R + ν * aMax R β ν) / τ) + 1) + ν) *
        max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
          (supNormShiftDiff A_init 0 A'_init 0 τ) := by
  have hνβ := condOrder_lt_beta hR hβ hcond
  have ha_pos := aMax_pos hR hνβ
  let cM := lipContSeq R β ν (Nat.ceil ((R + ν * aMax R β ν) / τ) + 1)
  let Δ := max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
    (supNormShiftDiff A_init 0 A'_init 0 τ)
  have hΔ_nn : 0 ≤ Δ := le_trans (prefixSupNorm_nonneg _ _ _) (le_max_left _ _)
  have hcM_nn : 0 ≤ cM :=
    (one_le_lipContSeq hR hβ hν hνβ _).trans' zero_le_one
  have hfac_nn : 0 ≤ (1 + ν * β * aMax R β ν + ν * cM + ν) * Δ := by
    have := ha_pos.le; positivity
  refine (prefixSupNorm_le_iff (Nat.sub_le N 1) hfac_nn).mpr fun j ↦ ?_
  let i := Fin.castLE (Nat.sub_le N 1) j
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.le
    (fun k ↦ (hx k).1) (fun s hs ↦ (hA s hs).1)
  have htraj' := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.le
    (fun k ↦ (hx' k).1) (fun s hs ↦ (hA' s hs).1)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ.le htraj hx hA hA_lip hx_last
    (by simpa [returnTime_def] using hmax_x.trans_le (min_le_left _ _))
  have hord' := firingMap_order_preserved hN hR hν hνβ hcond hτ.le htraj' hx' hA' hA'_lip
    hx'_last (by simpa [returnTime_def] using hmax_x'.trans_le (min_le_right _ _))
  have h_eq : (returnMapTrajX R β ν τ x A_init - returnMapTrajX R β ν τ x' A'_init) i =
      (x i - x' i) + ν * (dfTrajA R β ν τ x A_init (x i - τ) -
        dfTrajA R β ν τ x' A'_init (x' i - τ)) - ν * (A_init (-τ) - A'_init (-τ)) := by
    have hXi : returnMapTrajX R β ν τ x A_init i =
        x i + ν * (dfTrajA R β ν τ x A_init (x i - τ) - A_init (-τ)) := by
      rw [returnMapTrajX_def, returnTime_def]; exact hord.2.1 i
    have hX'i : returnMapTrajX R β ν τ x' A'_init i =
        x' i + ν * (dfTrajA R β ν τ x' A'_init (x' i - τ) - A'_init (-τ)) := by
      rw [returnMapTrajX_def, returnTime_def]; exact hord'.2.1 i
    simp only [Pi.sub_apply, hXi, hX'i]; ring
  have hdx_i : |x i - x' i| ≤ Δ :=
    (abs_sub_le_prefixSupNorm hN hx_last hx'_last i).trans (le_max_left _ _)
  have hcont_init : ContinuousOn (fun s ↦ A_init (0 + s) - A'_init (0 + s)) (Icc (-τ) 0) := by
    simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hA_lip hA'_lip
  have hdA_init : |A_init (-τ) - A'_init (-τ)| ≤ Δ := by
    have h0 := abs_le_supNormShiftDiff hcont_init ⟨le_rfl, neg_nonpos.mpr hτ.le⟩
    simp only [zero_add] at h0
    exact h0.trans (le_max_right _ _)
  have hLipA := dfTrajA_lipschitzOnWith_of_init hN hR hν hνβ hτ.le hx hA hA_lip
    (T := R + ν * aMax R β ν) (by have := ha_pos.le; positivity)
  have hd1 : |dfTrajA R β ν τ x A_init (x i - τ) - dfTrajA R β ν τ x A_init (x' i - τ)| ≤
      (β * aMax R β ν) * Δ := by
    have hd := hLipA.dist_le_mul (x i - τ) ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
      (x' i - τ) ⟨by linarith [(hx' i).1], by linarith [(hx' i).2]⟩
    change |dfTrajA R β ν τ x A_init (x i - τ) - dfTrajA R β ν τ x A_init (x' i - τ)| ≤
      (β * aMax R β ν) * |(x i - τ) - (x' i - τ)| at hd
    rw [show (x i - τ) - (x' i - τ) = x i - x' i by ring] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hdx_i (mul_nonneg hβ.le ha_pos.le))
  have hx'_lt_top : x' i < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init) :=
    (le_maxConc hN x' i).trans_lt hmax_x'
  have hd2 : |dfTrajA R β ν τ x A_init (x' i - τ) - dfTrajA R β ν τ x' A'_init (x' i - τ)| ≤
      cM * Δ :=
    dfTrajA_sub_le_lipContM hN hR hβ hν hcond hτ hx hx' hx_last hx'_last hA hA' hA_lip hA'_lip
      hmax_x hmax_x' (by linarith [(hx' i).1]) (by linarith [hx'_lt_top])
  have h_tri_A : |dfTrajA R β ν τ x A_init (x i - τ) -
        dfTrajA R β ν τ x' A'_init (x' i - τ)| ≤ (β * aMax R β ν + cM) * Δ :=
    (abs_sub_le (dfTrajA R β ν τ x A_init (x i - τ)) (dfTrajA R β ν τ x A_init (x' i - τ))
      (dfTrajA R β ν τ x' A'_init (x' i - τ))).trans (by linarith)
  rw [h_eq]
  have h1 : |(x i - x' i) + ν * (dfTrajA R β ν τ x A_init (x i - τ) -
        dfTrajA R β ν τ x' A'_init (x' i - τ))| ≤
      |x i - x' i| + ν * |dfTrajA R β ν τ x A_init (x i - τ) -
        dfTrajA R β ν τ x' A'_init (x' i - τ)| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hν])
  have h2 : |ν * (A_init (-τ) - A'_init (-τ))| = ν * |A_init (-τ) - A'_init (-τ)| := by
    rw [abs_mul, abs_of_pos hν]
  have hsub := (abs_sub _ _).trans (add_le_add h1 h2.le)
  nlinarith [mul_le_mul_of_nonneg_left h_tri_A hν.le, mul_le_mul_of_nonneg_left hdA_init hν.le]

/-- **Lemma A.1 (`LIPCONT`)**: the Poincaré return map on the section `x_{N-1} = 0` is
uniformly Lipschitz continuous on `Q` with explicit constant `lipContConst R β ν τ > 0`
independent of `N`, `x`, `A_init`, `x'`, and `A'_init`. -/
theorem lemma_return_map_lipschitz {R β ν τ : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hτ : 0 < τ) (hτR : τ < R)
    {N : ℕ} (hN : 0 < N) (x x' : Fin N → ℝ) (A_init A'_init : ℝ → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx' : ∀ i, x' i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hx'_last : x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hA : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA' : ∀ s ∈ Icc (-τ) 0, A'_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A_init (Icc (-τ) 0))
    (hA'_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A'_init (Icc (-τ) 0))
    (hmax_x : maxConc hN x < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    (hmax_x' : maxConc hN x' < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init)) :
    max (prefixSupNorm (N - 1) (Nat.sub_le N 1)
          (returnMapTrajX R β ν τ x A_init - returnMapTrajX R β ν τ x' A'_init))
        (supNormShiftDiff (dfTrajA R β ν τ x A_init) (returnTime R ν τ A_init)
          (dfTrajA R β ν τ x' A'_init) (returnTime R ν τ A'_init) τ) ≤
      lipContConst R β ν τ *
        max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
          (supNormShiftDiff A_init 0 A'_init 0 τ) := by
  have hΔ_nn : 0 ≤ max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
      (supNormShiftDiff A_init 0 A'_init 0 τ) :=
    le_trans (prefixSupNorm_nonneg _ _ _) (le_max_left _ _)
  have h_x := returnMap_prefixSupNorm_bound hR hβ hν hcond hτ hN x x' A_init A'_init hx hx'
    hx_last hx'_last hA hA' hA_lip hA'_lip hmax_x hmax_x'
  have h_A := returnMap_shiftDiff_bound hR hβ hν hcond hτ hτR hN x x' A_init A'_init hx hx'
    hx_last hx'_last hA hA' hA_lip hA'_lip hmax_x hmax_x'
  rw [lipContConst_def]
  exact max_le
    (h_x.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ_nn))
    (h_A.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ_nn))

/-- **Lemma A.1 (`LIPCONT`)**, expressed with `returnMapTrajA`. -/
theorem lemma_return_map_lipschitz_returnMapTrajA {R β ν τ : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hτ : 0 < τ) (hτR : τ < R)
    {N : ℕ} (hN : 0 < N) (x x' : Fin N → ℝ) (A_init A'_init : ℝ → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx' : ∀ i, x' i ∈ Icc 0 (R + ν * aMax R β ν))
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hx'_last : x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hA : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA' : ∀ s ∈ Icc (-τ) 0, A'_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A_init (Icc (-τ) 0))
    (hA'_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
      A'_init (Icc (-τ) 0))
    (hmax_x : maxConc hN x < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init))
    (hmax_x' : maxConc hN x' < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init)) :
    max (prefixSupNorm (N - 1) (Nat.sub_le N 1)
          (returnMapTrajX R β ν τ x A_init - returnMapTrajX R β ν τ x' A'_init))
        (supNormShiftDiff (returnMapTrajA R β ν τ x A_init) 0
          (returnMapTrajA R β ν τ x' A'_init) 0 τ) ≤
      lipContConst R β ν τ *
        max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
          (supNormShiftDiff A_init 0 A'_init 0 τ) := by
  rw [supNormShiftDiff_returnMapTrajA]
  exact lemma_return_map_lipschitz hR hβ hν hcond hτ hτR hN x x' A_init A'_init hx hx'
    hx_last hx'_last hA hA' hA_lip hA'_lip hmax_x hmax_x'

/-- **Lemma A.1 (`LIPCONT`)**, existential form matching the paper statement. -/
theorem lemma_return_map_lipschitz_exists {R β ν τ : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hτ : 0 < τ) (hτR : τ < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ {N : ℕ} (hN : 0 < N) (x x' : Fin N → ℝ) (A_init A'_init : ℝ → ℝ),
      (∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν)) →
      (∀ i, x' i ∈ Icc 0 (R + ν * aMax R β ν)) →
      x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 →
      x' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 →
      (∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν)) →
      (∀ s ∈ Icc (-τ) 0, A'_init s ∈ Icc 0 (aMax R β ν)) →
      LipschitzOnWith
        ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
        A_init (Icc (-τ) 0) →
      LipschitzOnWith
        ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcond)).le⟩
        A'_init (Icc (-τ) 0) →
      maxConc hN x < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init) →
      maxConc hN x' < min (returnTime R ν τ A_init) (returnTime R ν τ A'_init) →
      max (prefixSupNorm (N - 1) (Nat.sub_le N 1)
            (returnMapTrajX R β ν τ x A_init - returnMapTrajX R β ν τ x' A'_init))
          (supNormShiftDiff (dfTrajA R β ν τ x A_init) (returnTime R ν τ A_init)
            (dfTrajA R β ν τ x' A'_init) (returnTime R ν τ A'_init) τ) ≤
        L * max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (x - x'))
          (supNormShiftDiff A_init 0 A'_init 0 τ) :=
  ⟨lipContConst R β ν τ, lipContConst_pos hR hβ hν (condOrder_lt_beta hR hβ hcond),
    fun hN x x' A_init A'_init hx hx' hx_last hx'_last hA hA' hA_lip hA'_lip hmax_x hmax_x' ↦
      lemma_return_map_lipschitz hR hβ hν hcond hτ hτR hN x x' A_init A'_init hx hx'
        hx_last hx'_last hA hA' hA_lip hA'_lip hmax_x hmax_x'⟩

end Papers.arxiv_2405_07752
