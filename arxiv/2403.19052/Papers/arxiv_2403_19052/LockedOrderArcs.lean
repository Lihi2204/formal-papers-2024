module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.FreeCandidates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Geometry: Pairwise & Aggregate Admissible Open Arcs

Geometric characterization of strictly crossing-free labelings under locked order and locked
anchors (`C^free O^locked S A^locked`) in Section 4.1 of *Boundary Labeling in a Circular Orbit*
(`arXiv:2403.19052`): two-piece piecewise-linear orbital angles, exact Euclidean disjointness of
outer avoiding leaders, aggregate per-feature open arc bounds `(L_j, U_j)`, and the canonical
labeling parameterized by the innermost feature's port angle `ψ₀`.

## Main definitions

* `Papers.arxiv_2403_19052.lockedAdmissibleLow`, `lockedAdmissibleHigh`: aggregate open-arc
  bounds `(L_j, U_j)` on `ccwDist ψ₀ φ_j` guaranteeing crossing-freeness with all inner leaders.
* `Papers.arxiv_2403_19052.lockedLabelingAt`: canonical candidate labeling determined by `ψ₀`.
* `Papers.arxiv_2403_19052.lockedTotalLengthAt`: closed-form total leader length `F(ψ₀)`.
* `Papers.arxiv_2403_19052.IsLockedAdmissible`: admissibility predicate on `ψ₀`.

## Main results

* `Papers.arxiv_2403_19052.theta_piecewise_linear_two_pieces`: two-piece linear formula for each
  outer feature's orbital angle as a function of `ψ₀`.
* `Papers.arxiv_2403_19052.disjoint_outer_avoiding_iff`: exact coordinate characterization of when
  two outer avoiding leaders are Euclidean disjoint.
* `Papers.arxiv_2403_19052.admissible_iff_in_open_arcs`: `lockedLabelingAt` is strictly
  crossing-free iff `IsLockedAdmissible`, attains `lockedTotalLengthAt`, and lower-bounds every
  valid crossing-free labeling.
-/

public section

namespace Papers.arxiv_2403_19052

/-! ### Pairwise & Aggregate Admissible Arcs and Two-Piece Linearity -/

/-- Exact two-piece piecewise-linear formula for feature `j`'s avoiding orbital angle
(`paper.md:132`): for `ψ₀ ≢ φ_j (mod 2π)` and `Δ_j ∈ (0, 2π)`, the orbital angle is
`|ccwDist ψ₀ φ_j - Δ_j|`, i.e. `Δ_j - u_j` on `u_j ∈ (0, Δ_j]` and `u_j - Δ_j` on
`u_j ∈ [Δ_j, 2π)`. -/
theorem theta_piecewise_linear_two_pieces {ψ₀ φ Δ : ℝ}
    (hφ : wrapAngle φ ≠ wrapAngle ψ₀) (hΔ0 : 0 < Δ) (hΔ1 : Δ < twoPi) :
    directedAngle (avoidingDir ψ₀ φ (ψ₀ + Δ)) φ (ψ₀ + Δ) =
      if ccwDist ψ₀ φ ≤ Δ then Δ - ccwDist ψ₀ φ else ccwDist ψ₀ φ - Δ := by
  have hccw_Δ : ccwDist ψ₀ (ψ₀ + Δ) = Δ := by
    rw [ccwDist_eq_wrapAngle, show ψ₀ + Δ - ψ₀ = Δ by ring, wrapAngle_eq_self hΔ0.le hΔ1]
  have hψ : wrapAngle (ψ₀ + Δ) ≠ wrapAngle ψ₀ := by
    intro h
    have h0 := (ccwDist_eq_zero_iff ψ₀ (ψ₀ + Δ)).mpr h.symm
    linarith
  rw [directedAngle_avoidingDir hφ hψ, hccw_Δ]
  split_ifs with hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  · push Not at hle
    rw [abs_of_neg (sub_neg.mpr hle), neg_sub]

/-- Exact characterization of when two outer avoiding leaders (`i` inner to `j`, both outer to
`i₀`) are Euclidean disjoint: for `Δ_i ≠ Δ_j ∈ (0, 2π)` and `u_j = ccwDist ψ₀ φ_j ∈ (0, 2π)`,
they are disjoint iff `(Δ_i < Δ_j → Δ_i < u_j)` and `(Δ_j < Δ_i → u_j < Δ_i)`. -/
theorem disjoint_outer_avoiding_iff {D : Disk} {pᵢ pⱼ : Feature D}
    (hr : pᵢ.radius < pⱼ.radius) {ψ₀ Δᵢ Δⱼ : ℝ}
    (hΔᵢ0 : 0 < Δᵢ) (hΔᵢ1 : Δᵢ < twoPi)
    (hΔⱼ0 : 0 < Δⱼ) (hΔⱼ1 : Δⱼ < twoPi)
    (hΔne : Δᵢ ≠ Δⱼ)
    (_hφᵢ : wrapAngle pᵢ.angle ≠ wrapAngle ψ₀)
    (hφⱼ : wrapAngle pⱼ.angle ≠ wrapAngle ψ₀) :
    Disjoint
        ({ portAngle := ψ₀ + Δᵢ, dir := avoidingDir ψ₀ pᵢ.angle (ψ₀ + Δᵢ) } : Leader pᵢ).trace
        ({ portAngle := ψ₀ + Δⱼ, dir := avoidingDir ψ₀ pⱼ.angle (ψ₀ + Δⱼ) } : Leader pⱼ).trace ↔
      (Δᵢ < Δⱼ → Δᵢ < ccwDist ψ₀ pⱼ.angle) ∧ (Δⱼ < Δᵢ → ccwDist ψ₀ pⱼ.angle < Δᵢ) := by
  set γᵢ : Leader pᵢ := ⟨ψ₀ + Δᵢ, avoidingDir ψ₀ pᵢ.angle (ψ₀ + Δᵢ)⟩
  set γⱼ : Leader pⱼ := ⟨ψ₀ + Δⱼ, avoidingDir ψ₀ pⱼ.angle (ψ₀ + Δⱼ)⟩
  have hccw_i : ccwDist ψ₀ (ψ₀ + Δᵢ) = Δᵢ := by
    rw [ccwDist_eq_wrapAngle, show ψ₀ + Δᵢ - ψ₀ = Δᵢ by ring, wrapAngle_eq_self hΔᵢ0.le hΔᵢ1]
  have hccw_j : ccwDist ψ₀ (ψ₀ + Δⱼ) = Δⱼ := by
    rw [ccwDist_eq_wrapAngle, show ψ₀ + Δⱼ - ψ₀ = Δⱼ by ring, wrapAngle_eq_self hΔⱼ0.le hΔⱼ1]
  have hne_port : wrapAngle (ψ₀ + Δᵢ) ≠ wrapAngle (ψ₀ + Δⱼ) := by
    intro h
    have h1 : ccwDist ψ₀ (ψ₀ + Δᵢ) = ccwDist ψ₀ (ψ₀ + Δⱼ) := by
      rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left, h,
        wrapAngle_sub_wrapAngle_left]
    rw [hccw_i, hccw_j] at h1
    exact hΔne h1
  have hu_pos : 0 < ccwDist ψ₀ pⱼ.angle := lt_of_le_of_ne (ccwDist_nonneg _ _)
    (Ne.symm fun h => hφⱼ ((ccwDist_eq_zero_iff _ _).mp h).symm)
  have hu_lt : ccwDist ψ₀ pⱼ.angle < twoPi := ccwDist_lt_twoPi _ _
  have hψⱼ_ne : wrapAngle (ψ₀ + Δⱼ) ≠ wrapAngle ψ₀ := by
    intro h
    have h0 := (ccwDist_eq_zero_iff ψ₀ (ψ₀ + Δⱼ)).mpr h.symm
    linarith
  rw [disjoint_leaderTrace_iff_of_ne_radius hr.ne]
  have hport_true : wrapAngle γᵢ.portAngle ≠ wrapAngle γⱼ.portAngle := hne_port
  have hno_ji : pⱼ.radius < pᵢ.radius → ¬ onArc γᵢ.dir pᵢ.angle γᵢ.orbitalAngle γⱼ.portAngle :=
    fun h => absurd h (not_lt.mpr hr.le)
  have hiff_main :
      ¬ onArc γⱼ.dir pⱼ.angle γⱼ.orbitalAngle γᵢ.portAngle ↔
        (Δᵢ < Δⱼ → Δᵢ < ccwDist ψ₀ pⱼ.angle) ∧ (Δⱼ < Δᵢ → ccwDist ψ₀ pⱼ.angle < Δᵢ) := by
    set u := ccwDist ψ₀ pⱼ.angle
    rw [onArc_iff, Leader.orbitalAngle_eq]
    have horb : directedAngle γⱼ.dir pⱼ.angle γⱼ.portAngle = |Δⱼ - u| := by
      simpa only [γⱼ, hccw_j] using directedAngle_avoidingDir hφⱼ hψⱼ_ne
    rw [horb]
    by_cases hle : u ≤ Δⱼ
    · have hdir : γⱼ.dir = .ccw := by
        dsimp only [γⱼ]; rw [avoidingDir_eq_ccw (by rwa [hccw_j])]
      rw [hdir, directedAngle_ccw, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hccw_u_i : ccwDist pⱼ.angle (ψ₀ + Δᵢ) =
          if u ≤ Δᵢ then Δᵢ - u else twoPi + Δᵢ - u := by
        split_ifs with hui
        · have hwrap : ccwDist pⱼ.angle (ψ₀ + Δᵢ) = wrapAngle (Δᵢ - u) := by
            dsimp only [u]
            rw [← hccw_i, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
              wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
            ring_nf
            rw [wrapAngle_eq_self hΔᵢ0.le hΔᵢ1]
          rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
        · push Not at hui
          have hwrap : ccwDist pⱼ.angle (ψ₀ + Δᵢ) = wrapAngle (twoPi + Δᵢ - u) := by
            dsimp only [u]
            rw [← hccw_i, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
              show twoPi + wrapAngle (ψ₀ + Δᵢ - ψ₀) - wrapAngle (pⱼ.angle - ψ₀) =
                (wrapAngle (ψ₀ + Δᵢ - ψ₀) - wrapAngle (pⱼ.angle - ψ₀)) + twoPi by ring,
              wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
            ring_nf
            rw [wrapAngle_eq_self hΔᵢ0.le hΔᵢ1]
          rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
      change ¬ ccwDist pⱼ.angle (ψ₀ + Δᵢ) ≤ Δⱼ - u ↔ _
      rw [hccw_u_i]
      split_ifs with hui
      · constructor
        · intro h; exact ⟨fun hij => by linarith, fun hji => by linarith⟩
        · rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hΔne with hij | hji
          · linarith [h1 hij]
          · linarith [h2 hji]
      · push Not at hui
        constructor
        · intro _; exact ⟨fun _ => hui, fun hji => by linarith⟩
        · intro _; linarith
    · push Not at hle
      have hdir : γⱼ.dir = .cw := by
        dsimp only [γⱼ]; rw [avoidingDir_eq_cw (by rwa [hccw_j])]
      rw [hdir, directedAngle_cw, abs_of_neg (sub_neg.mpr hle), neg_sub]
      have hcw_u_i : cwDist pⱼ.angle (ψ₀ + Δᵢ) =
          if Δᵢ ≤ u then u - Δᵢ else twoPi + u - Δᵢ := by
        split_ifs with hiu
        · have hwrap : cwDist pⱼ.angle (ψ₀ + Δᵢ) = wrapAngle (u - Δᵢ) := by
            dsimp only [u]
            rw [← hccw_i, cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
              wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
            ring_nf
            rw [wrapAngle_eq_self hΔᵢ0.le hΔᵢ1]
          rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
        · push Not at hiu
          have hwrap : cwDist pⱼ.angle (ψ₀ + Δᵢ) = wrapAngle (twoPi + u - Δᵢ) := by
            dsimp only [u]
            rw [← hccw_i, cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
              show twoPi + wrapAngle (pⱼ.angle - ψ₀) - wrapAngle (ψ₀ + Δᵢ - ψ₀) =
                (wrapAngle (pⱼ.angle - ψ₀) - wrapAngle (ψ₀ + Δᵢ - ψ₀)) + twoPi by ring,
              wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
            ring_nf
            rw [wrapAngle_eq_self hΔᵢ0.le hΔᵢ1]
          rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
      change ¬ cwDist pⱼ.angle (ψ₀ + Δᵢ) ≤ u - Δⱼ ↔ _
      rw [hcw_u_i]
      split_ifs with hiu
      · constructor
        · intro h; exact ⟨fun hij => by linarith, fun hji => by linarith⟩
        · rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hΔne with hij | hji
          · linarith [h1 hij]
          · linarith [h2 hji]
      · push Not at hiu
        constructor
        · intro _; exact ⟨fun hij => by linarith, fun _ => hiu⟩
        · intro _; linarith
  exact ⟨fun h => hiff_main.mp (h.2.2 hr), fun h => ⟨hport_true, hno_ji, fun _ => hiff_main.mpr h⟩⟩

/-- Aggregate lower bound `L_j ∈ [0, Δ_j)` for `ccwDist ψ₀ φ_j`: maximum of `0` and all
`Δ_i < Δ_j` for features `i ≠ i₀` strictly inner to `j`. -/
noncomputable def lockedAdmissibleLow {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ j : Fin n) : ℝ :=
  (List.finRange n).foldl
    (fun acc i =>
      if i ≠ i₀ ∧ (inst.features i).radius < (inst.features j).radius ∧
          lockedPortOffset inst ord ratios i₀ i < lockedPortOffset inst ord ratios i₀ j then
        max acc (lockedPortOffset inst ord ratios i₀ i)
      else acc)
    0

/-- Aggregate upper bound `U_j ∈ (Δ_j, 2π]` for `ccwDist ψ₀ φ_j`: minimum of `2π` and all
`Δ_i > Δ_j` for features `i ≠ i₀` strictly inner to `j`. -/
noncomputable def lockedAdmissibleHigh {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ j : Fin n) : ℝ :=
  (List.finRange n).foldl
    (fun acc i =>
      if i ≠ i₀ ∧ (inst.features i).radius < (inst.features j).radius ∧
          lockedPortOffset inst ord ratios i₀ j < lockedPortOffset inst ord ratios i₀ i then
        min acc (lockedPortOffset inst ord ratios i₀ i)
      else acc)
    twoPi

private lemma foldl_max_lt_iff {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (init x : ℝ) :
    l.foldl (fun acc a => if p a then max acc (f a) else acc) init < x ↔
      init < x ∧ ∀ a ∈ l, p a → f a < x := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    split_ifs with hp
    · rw [max_lt_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun b hb hpb => by rcases hb with rfl | hb; exacts [h2, h3 b hb hpb]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 a (Or.inl rfl) hp⟩, fun b hb hpb => h2 b (Or.inr hb) hpb⟩
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun b hb hpb => by
          rcases hb with rfl | hb
          · exact absurd hpb hp
          · exact h2 b hb hpb⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun b hb hpb => h2 b (Or.inr hb) hpb⟩

private lemma lt_foldl_min_iff {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (init x : ℝ) :
    x < l.foldl (fun acc a => if p a then min acc (f a) else acc) init ↔
      x < init ∧ ∀ a ∈ l, p a → x < f a := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    split_ifs with hp
    · rw [lt_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun b hb hpb => by rcases hb with rfl | hb; exacts [h2, h3 b hb hpb]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 a (Or.inl rfl) hp⟩, fun b hb hpb => h2 b (Or.inr hb) hpb⟩
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun b hb hpb => by
          rcases hb with rfl | hb
          · exact absurd hpb hp
          · exact h2 b hb hpb⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun b hb hpb => h2 b (Or.inr hb) hpb⟩

/-- Characterization of `lockedAdmissibleLow < x`. -/
theorem lockedAdmissibleLow_lt_iff {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ j : Fin n) (x : ℝ) :
    lockedAdmissibleLow inst ord ratios i₀ j < x ↔
      0 < x ∧ ∀ i : Fin n, i ≠ i₀ →
        (inst.features i).radius < (inst.features j).radius →
        lockedPortOffset inst ord ratios i₀ i < lockedPortOffset inst ord ratios i₀ j →
        lockedPortOffset inst ord ratios i₀ i < x := by
  classical
  unfold lockedAdmissibleLow
  rw [foldl_max_lt_iff]
  simp only [List.mem_finRange, true_imp_iff, and_imp]

/-- Characterization of `x < lockedAdmissibleHigh`. -/
theorem lt_lockedAdmissibleHigh_iff {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ j : Fin n) (x : ℝ) :
    x < lockedAdmissibleHigh inst ord ratios i₀ j ↔
      x < twoPi ∧ ∀ i : Fin n, i ≠ i₀ →
        (inst.features i).radius < (inst.features j).radius →
        lockedPortOffset inst ord ratios i₀ j < lockedPortOffset inst ord ratios i₀ i →
        x < lockedPortOffset inst ord ratios i₀ i := by
  classical
  unfold lockedAdmissibleHigh
  rw [lt_foldl_min_iff]
  simp only [List.mem_finRange, true_imp_iff, and_imp]

/-- The canonical labeling determined by innermost port angle `ψ₀` under locked order `ord` and
locked port ratios `ratios`. -/
noncomputable def lockedLabelingAt {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1)
    (i₀ : Fin n) (ψ₀ : ℝ) : RawLabeling inst where
  baseAngle := ψ₀ - (inst.prefixAngle ord (ord.symm i₀) + ratios i₀ * inst.labelAngleSpan i₀)
  order := ord
  ratios := ratios
  ratios_nonneg := h0
  ratios_le_one := h1
  dirs := fun j =>
    if j = i₀ then shortestDir (inst.features i₀).angle ψ₀
    else avoidingDir ψ₀ (inst.features j).angle (ψ₀ + lockedPortOffset inst ord ratios i₀ j)

/-- Base angle of `lockedLabelingAt`. -/
theorem lockedLabelingAt_baseAngle {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1) (i₀ : Fin n) (ψ₀ : ℝ) :
    (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).baseAngle =
      ψ₀ - (inst.prefixAngle ord (ord.symm i₀) + ratios i₀ * inst.labelAngleSpan i₀) := by
  unfold lockedLabelingAt; rfl

/-- Cyclic order of `lockedLabelingAt`. -/
theorem lockedLabelingAt_order {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1) (i₀ : Fin n) (ψ₀ : ℝ) :
    (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).order = ord := by
  unfold lockedLabelingAt; rfl

/-- Port ratios of `lockedLabelingAt`. -/
theorem lockedLabelingAt_ratios {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1) (i₀ : Fin n) (ψ₀ : ℝ) :
    (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).ratios = ratios := by
  unfold lockedLabelingAt; rfl

/-- Leader directions of `lockedLabelingAt`. -/
theorem lockedLabelingAt_dirs {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1) (i₀ : Fin n) (ψ₀ : ℝ) (j : Fin n) :
    (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).dirs j =
      if j = i₀ then shortestDir (inst.features i₀).angle ψ₀
      else avoidingDir ψ₀ (inst.features j).angle (ψ₀ + lockedPortOffset inst ord ratios i₀ j) := by
  unfold lockedLabelingAt; rfl

/-- In `lockedLabelingAt`, the innermost feature `i₀` has exact port angle `ψ₀`. -/
theorem lockedLabelingAt_portAngle_innermost {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1)
    (i₀ : Fin n) (ψ₀ : ℝ) :
    (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).portAngle i₀ = ψ₀ := by
  rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
  simp only [lockedLabelingAt]
  ring

/-- In `lockedLabelingAt`, every feature `j` has port angle congruent to `ψ₀ + Δ_j (mod 2π)`. -/
theorem lockedLabelingAt_portAngle_wrap {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1)
    (i₀ : Fin n) (ψ₀ : ℝ) (j : Fin n) :
    wrapAngle ((lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).portAngle j) =
      wrapAngle (ψ₀ + lockedPortOffset inst ord ratios i₀ j) := by
  have h := portAngle_eq_innermost_add_offset
    (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀) (SameCyclicOrder.refl ord) (fun _ => rfl) i₀ j
  rwa [lockedLabelingAt_portAngle_innermost] at h

/-- Closed-form total leader length function `F(ψ₀)` of `lockedLabelingAt` as a function of `ψ₀`. -/
noncomputable def lockedTotalLengthAt {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) (ψ₀ : ℝ) : ℝ :=
  leaderLengthFn (inst.features i₀) (arcDist (inst.features i₀).angle ψ₀) +
    ∑ j ∈ Finset.univ.erase i₀,
      leaderLengthFn (inst.features j)
        (|lockedPortOffset inst ord ratios i₀ j - ccwDist ψ₀ (inst.features j).angle|)

/-- Semantic equation for `lockedTotalLengthAt`. -/
theorem lockedTotalLengthAt_eq {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) (ψ₀ : ℝ) :
    lockedTotalLengthAt inst ord ratios i₀ ψ₀ =
      leaderLengthFn (inst.features i₀) (arcDist (inst.features i₀).angle ψ₀) +
        ∑ j ∈ Finset.univ.erase i₀,
          leaderLengthFn (inst.features j)
            (|lockedPortOffset inst ord ratios i₀ j - ccwDist ψ₀ (inst.features j).angle|) := by
  unfold lockedTotalLengthAt
  rfl

/-- Admissibility predicate on `ψ₀`: port offsets are injective and every outer feature `j ≠ i₀`
has `ccwDist ψ₀ φ_j` strictly inside `(L_j, U_j)`. -/
def IsLockedAdmissible {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) (ψ₀ : ℝ) : Prop :=
  Function.Injective (lockedPortOffset inst ord ratios i₀) ∧
  ∀ j : Fin n, j ≠ i₀ →
    lockedAdmissibleLow inst ord ratios i₀ j < ccwDist ψ₀ (inst.features j).angle ∧
    ccwDist ψ₀ (inst.features j).angle < lockedAdmissibleHigh inst ord ratios i₀ j

/-- Characterization of `IsLockedAdmissible`. -/
theorem isLockedAdmissible_iff {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) (ψ₀ : ℝ) :
    IsLockedAdmissible inst ord ratios i₀ ψ₀ ↔
      Function.Injective (lockedPortOffset inst ord ratios i₀) ∧
      ∀ j : Fin n, j ≠ i₀ →
        lockedAdmissibleLow inst ord ratios i₀ j < ccwDist ψ₀ (inst.features j).angle ∧
        ccwDist ψ₀ (inst.features j).angle < lockedAdmissibleHigh inst ord ratios i₀ j := by
  unfold IsLockedAdmissible
  rfl

private lemma avoidingDir_eq_of_ccwDist_eq {ψ₀ φ a b : ℝ}
    (h : ccwDist ψ₀ a = ccwDist ψ₀ b) :
    avoidingDir ψ₀ φ a = avoidingDir ψ₀ φ b := by
  by_cases hle : ccwDist ψ₀ φ ≤ ccwDist ψ₀ a
  · rw [avoidingDir_eq_ccw hle, avoidingDir_eq_ccw (h ▸ hle)]
  · push Not at hle
    rw [avoidingDir_eq_cw hle, avoidingDir_eq_cw (h ▸ hle)]

/-- **Aggregate admissible open-arc characterization (`paper.md:134`)**:
For `C^free O^locked S A^locked` with distinct radii and innermost feature `i₀`:
1. `lockedLabelingAt ... ψ₀` is strictly crossing-free iff `IsLockedAdmissible` holds.
2. Whenever `IsLockedAdmissible` holds,
   `(lockedLabelingAt ... ψ₀).totalLength = lockedTotalLengthAt ... ψ₀`.
3. Conversely, for ANY valid crossing-free labeling `L` of `inst`, its innermost port angle
   `ψ₀ = L.portAngle i₀` satisfies `IsLockedAdmissible` and
   `lockedTotalLengthAt ... ψ₀ ≤ L.totalLength`. -/
theorem admissible_iff_in_open_arcs {n : ℕ} {inst : OrbitalInstance n}
    {ord : Equiv.Perm (Fin n)} (hcand : inst.candMode = .free)
    (hord : inst.orderMode = .locked ord)
    {ratios : Fin n → ℝ} (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1)
    (hanc : (inst.anchorMode = .nonUniformLocked ratios h0 h1) ∨
      (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1 ∧ ∀ j, ratios j = k))
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀) :
    (∀ ψ₀ : ℝ,
      IsValidLabeling inst (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀) ↔
        IsLockedAdmissible inst ord ratios i₀ ψ₀) ∧
    (∀ ψ₀ : ℝ, IsLockedAdmissible inst ord ratios i₀ ψ₀ →
      (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).totalLength =
        lockedTotalLengthAt inst ord ratios i₀ ψ₀) ∧
    (∀ L : RawLabeling inst, IsValidLabeling inst L →
      IsLockedAdmissible inst ord ratios i₀ (L.portAngle i₀) ∧
      lockedTotalLengthAt inst ord ratios i₀ (L.portAngle i₀) ≤ L.totalLength) := by
  rw [distinctRadii_iff] at hdr
  rw [isInnermost_iff] at hinn
  have hΔ_self : lockedPortOffset inst ord ratios i₀ i₀ = 0 := by
    rw [lockedPortOffset_eq, sub_self, wrapAngle_zero]
  have hcosa_at : ∀ ψ₀, (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).SatisfiesCOSA := by
    intro ψ₀
    rw [RawLabeling.satisfiesCOSA_iff]
    refine ⟨by rw [hcand]; trivial, by rw [hord]; exact SameCyclicOrder.refl ord, ?_⟩
    rcases hanc with h | ⟨k, _, _, h, hk⟩
    · rw [h]; intro _; rfl
    · rw [h]; exact hk
  -- Part 1: validity of `lockedLabelingAt` iff `IsLockedAdmissible`.
  have hpart1 : ∀ ψ₀ : ℝ,
      IsValidLabeling inst (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀) ↔
        IsLockedAdmissible inst ord ratios i₀ ψ₀ := by
    intro ψ₀
    let L := lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀
    rw [isValidLabeling_iff, and_iff_right (hcosa_at ψ₀), RawLabeling.isCrossingFree_iff]
    constructor
    · intro hcf
      have hinj : Function.Injective (lockedPortOffset inst ord ratios i₀) := by
        intro a b hab
        by_contra hne
        have hdisj := hcf a b hne
        have hne_r : (inst.features a).radius ≠ (inst.features b).radius := fun h => hne (hdr h)
        have hne_p := ((disjoint_leaderTrace_iff_of_ne_radius hne_r (L.leader a) (L.leader b)).mp
          hdisj).1
        rw [RawLabeling.leader_portAngle, RawLabeling.leader_portAngle,
          lockedLabelingAt_portAngle_wrap, lockedLabelingAt_portAngle_wrap, hab] at hne_p
        exact hne_p rfl
      refine ⟨hinj, fun j hj => ?_⟩
      have hΔj0 : 0 < lockedPortOffset inst ord ratios i₀ j := by
        have hm := lockedPortOffset_mem_Ico inst ord ratios i₀ j
        exact lt_of_le_of_ne hm.1 (Ne.symm fun h => hj (hinj (h.trans hΔ_self.symm)))
      have hΔj1 : lockedPortOffset inst ord ratios i₀ j < twoPi :=
        (lockedPortOffset_mem_Ico inst ord ratios i₀ j).2
      have hdisj0 := hcf i₀ j hj.symm
      have hr0j : (inst.features i₀).radius < (inst.features j).radius := hinn j hj
      have hne_p0 : wrapAngle (L.portAngle j) ≠ wrapAngle (L.leader i₀).portAngle := by
        rw [RawLabeling.leader_portAngle]
        have h := ((disjoint_leaderTrace_iff_of_ne_radius hr0j.ne (L.leader i₀) (L.leader j)).mp
          hdisj0).1
        simpa only [RawLabeling.leader_portAngle] using h.symm
      have hφj_ne : wrapAngle (inst.features j).angle ≠ wrapAngle ψ₀ := by
        have hobs := (observation_4_3 hr0j (L.leader i₀) hne_p0).1
        intro heq
        have heq' : wrapAngle (inst.features j).angle = wrapAngle (L.leader i₀).portAngle := by
          rw [RawLabeling.leader_portAngle, lockedLabelingAt_portAngle_innermost]; exact heq
        exact hobs heq' (L.dirs j) (by rwa [← RawLabeling.leader_eq])
      have hu_pos : 0 < ccwDist ψ₀ (inst.features j).angle := lt_of_le_of_ne (ccwDist_nonneg _ _)
        (Ne.symm fun h => hφj_ne ((ccwDist_eq_zero_iff _ _).mp h).symm)
      have hu_lt : ccwDist ψ₀ (inst.features j).angle < twoPi := ccwDist_lt_twoPi _ _
      rw [lockedAdmissibleLow_lt_iff, lt_lockedAdmissibleHigh_iff]
      refine ⟨⟨hu_pos, fun i hi hrij hΔij => ?_⟩, ⟨hu_lt, fun i hi hrij hΔji => ?_⟩⟩
      · have hΔi0 : 0 < lockedPortOffset inst ord ratios i₀ i := by
          have hm := lockedPortOffset_mem_Ico inst ord ratios i₀ i
          exact lt_of_le_of_ne hm.1 (Ne.symm fun h => hi (hinj (h.trans hΔ_self.symm)))
        have hΔi1 : lockedPortOffset inst ord ratios i₀ i < twoPi :=
          (lockedPortOffset_mem_Ico inst ord ratios i₀ i).2
        have hdisj_i0 := hcf i₀ i hi.symm
        have hr0i : (inst.features i₀).radius < (inst.features i).radius := hinn i hi
        have hne_pi0 : wrapAngle (L.portAngle i) ≠ wrapAngle (L.leader i₀).portAngle := by
          rw [RawLabeling.leader_portAngle]
          have h := ((disjoint_leaderTrace_iff_of_ne_radius hr0i.ne (L.leader i₀) (L.leader i)).mp
            hdisj_i0).1
          simpa only [RawLabeling.leader_portAngle] using h.symm
        have hφi_ne : wrapAngle (inst.features i).angle ≠ wrapAngle ψ₀ := by
          have hobs := (observation_4_3 hr0i (L.leader i₀) hne_pi0).1
          intro heq
          have heq' : wrapAngle (inst.features i).angle = wrapAngle (L.leader i₀).portAngle := by
            rw [RawLabeling.leader_portAngle, lockedLabelingAt_portAngle_innermost]; exact heq
          exact hobs heq' (L.dirs i) (by rwa [← RawLabeling.leader_eq])
        have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hrij
        have hdisj_ij := hcf i j hij
        have htrace_eq_i : (L.leader i).trace =
            (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ i,
              avoidingDir ψ₀ (inst.features i).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ i)⟩ :
              Leader (inst.features i)).trace := by
          have hp := lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ i
          have hdir : (L.leader i).dir = avoidingDir ψ₀ (inst.features i).angle
              (ψ₀ + lockedPortOffset inst ord ratios i₀ i) := by
            rw [RawLabeling.leader_dir]; simp [L, lockedLabelingAt, hi]
          have horb : (L.leader i).orbitalAngle =
              (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ i,
                avoidingDir ψ₀ (inst.features i).angle
                  (ψ₀ + lockedPortOffset inst ord ratios i₀ i)⟩ :
                Leader (inst.features i)).orbitalAngle := by
            rw [Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, hdir]
            cases avoidingDir ψ₀ (inst.features i).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ i)
            · rw [directedAngle_ccw, directedAngle_ccw, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_left, hp, wrapAngle_sub_wrapAngle_left]
            · rw [directedAngle_cw, directedAngle_cw, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_right, hp, wrapAngle_sub_wrapAngle_right]
          rw [Leader.trace_eq, Leader.trace_eq, hdir, horb, Leader.bendPoint_eq,
            Leader.bendPoint_eq, Leader.portPoint_eq, Leader.portPoint_eq,
            RawLabeling.leader_portAngle]
          rw [(polarPoint_eq_iff (inst.features i).radius_pos (inst.features i).radius_pos).mpr
            ⟨rfl, hp⟩,
            (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hp⟩]
        have htrace_eq_j : (L.leader j).trace =
            (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ j,
              avoidingDir ψ₀ (inst.features j).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ j)⟩ :
              Leader (inst.features j)).trace := by
          have hp := lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ j
          have hdir : (L.leader j).dir = avoidingDir ψ₀ (inst.features j).angle
              (ψ₀ + lockedPortOffset inst ord ratios i₀ j) := by
            rw [RawLabeling.leader_dir]; simp [L, lockedLabelingAt, hj]
          have horb : (L.leader j).orbitalAngle =
              (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ j,
                avoidingDir ψ₀ (inst.features j).angle
                  (ψ₀ + lockedPortOffset inst ord ratios i₀ j)⟩ :
                Leader (inst.features j)).orbitalAngle := by
            rw [Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, hdir]
            cases avoidingDir ψ₀ (inst.features j).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ j)
            · rw [directedAngle_ccw, directedAngle_ccw, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_left, hp, wrapAngle_sub_wrapAngle_left]
            · rw [directedAngle_cw, directedAngle_cw, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_right, hp, wrapAngle_sub_wrapAngle_right]
          rw [Leader.trace_eq, Leader.trace_eq, hdir, horb, Leader.bendPoint_eq,
            Leader.bendPoint_eq, Leader.portPoint_eq, Leader.portPoint_eq,
            RawLabeling.leader_portAngle]
          rw [(polarPoint_eq_iff (inst.features j).radius_pos (inst.features j).radius_pos).mpr
            ⟨rfl, hp⟩,
            (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hp⟩]
        rw [htrace_eq_i, htrace_eq_j] at hdisj_ij
        exact ((disjoint_outer_avoiding_iff hrij hΔi0 hΔi1 hΔj0 hΔj1 hΔij.ne hφi_ne hφj_ne).mp
          hdisj_ij).1 hΔij
      · have hΔi0 : 0 < lockedPortOffset inst ord ratios i₀ i := by
          have hm := lockedPortOffset_mem_Ico inst ord ratios i₀ i
          exact lt_of_le_of_ne hm.1 (Ne.symm fun h => hi (hinj (h.trans hΔ_self.symm)))
        have hΔi1 : lockedPortOffset inst ord ratios i₀ i < twoPi :=
          (lockedPortOffset_mem_Ico inst ord ratios i₀ i).2
        have hdisj_i0 := hcf i₀ i hi.symm
        have hr0i : (inst.features i₀).radius < (inst.features i).radius := hinn i hi
        have hne_pi0 : wrapAngle (L.portAngle i) ≠ wrapAngle (L.leader i₀).portAngle := by
          rw [RawLabeling.leader_portAngle]
          have h := ((disjoint_leaderTrace_iff_of_ne_radius hr0i.ne (L.leader i₀) (L.leader i)).mp
            hdisj_i0).1
          simpa only [RawLabeling.leader_portAngle] using h.symm
        have hφi_ne : wrapAngle (inst.features i).angle ≠ wrapAngle ψ₀ := by
          have hobs := (observation_4_3 hr0i (L.leader i₀) hne_pi0).1
          intro heq
          have heq' : wrapAngle (inst.features i).angle = wrapAngle (L.leader i₀).portAngle := by
            rw [RawLabeling.leader_portAngle, lockedLabelingAt_portAngle_innermost]; exact heq
          exact hobs heq' (L.dirs i) (by rwa [← RawLabeling.leader_eq])
        have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hrij
        have hdisj_ij := hcf i j hij
        have htrace_eq_i : (L.leader i).trace =
            (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ i,
              avoidingDir ψ₀ (inst.features i).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ i)⟩ :
              Leader (inst.features i)).trace := by
          have hp := lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ i
          have hdir : (L.leader i).dir = avoidingDir ψ₀ (inst.features i).angle
              (ψ₀ + lockedPortOffset inst ord ratios i₀ i) := by
            rw [RawLabeling.leader_dir]; simp [L, lockedLabelingAt, hi]
          have horb : (L.leader i).orbitalAngle =
              (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ i,
                avoidingDir ψ₀ (inst.features i).angle
                  (ψ₀ + lockedPortOffset inst ord ratios i₀ i)⟩ :
                Leader (inst.features i)).orbitalAngle := by
            rw [Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, hdir]
            cases avoidingDir ψ₀ (inst.features i).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ i)
            · rw [directedAngle_ccw, directedAngle_ccw, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_left, hp, wrapAngle_sub_wrapAngle_left]
            · rw [directedAngle_cw, directedAngle_cw, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_right, hp, wrapAngle_sub_wrapAngle_right]
          rw [Leader.trace_eq, Leader.trace_eq, hdir, horb, Leader.bendPoint_eq,
            Leader.bendPoint_eq, Leader.portPoint_eq, Leader.portPoint_eq,
            RawLabeling.leader_portAngle]
          rw [(polarPoint_eq_iff (inst.features i).radius_pos (inst.features i).radius_pos).mpr
            ⟨rfl, hp⟩,
            (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hp⟩]
        have htrace_eq_j : (L.leader j).trace =
            (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ j,
              avoidingDir ψ₀ (inst.features j).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ j)⟩ :
              Leader (inst.features j)).trace := by
          have hp := lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ j
          have hdir : (L.leader j).dir = avoidingDir ψ₀ (inst.features j).angle
              (ψ₀ + lockedPortOffset inst ord ratios i₀ j) := by
            rw [RawLabeling.leader_dir]; simp [L, lockedLabelingAt, hj]
          have horb : (L.leader j).orbitalAngle =
              (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ j,
                avoidingDir ψ₀ (inst.features j).angle
                  (ψ₀ + lockedPortOffset inst ord ratios i₀ j)⟩ :
                Leader (inst.features j)).orbitalAngle := by
            rw [Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, hdir]
            cases avoidingDir ψ₀ (inst.features j).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ j)
            · rw [directedAngle_ccw, directedAngle_ccw, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_left, hp, wrapAngle_sub_wrapAngle_left]
            · rw [directedAngle_cw, directedAngle_cw, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
                ← wrapAngle_sub_wrapAngle_right, hp, wrapAngle_sub_wrapAngle_right]
          rw [Leader.trace_eq, Leader.trace_eq, hdir, horb, Leader.bendPoint_eq,
            Leader.bendPoint_eq, Leader.portPoint_eq, Leader.portPoint_eq,
            RawLabeling.leader_portAngle]
          rw [(polarPoint_eq_iff (inst.features j).radius_pos (inst.features j).radius_pos).mpr
            ⟨rfl, hp⟩,
            (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hp⟩]
        rw [htrace_eq_i, htrace_eq_j] at hdisj_ij
        exact ((disjoint_outer_avoiding_iff hrij hΔi0 hΔi1 hΔj0 hΔj1 hΔji.ne' hφi_ne hφj_ne).mp
          hdisj_ij).2 hΔji
    · rintro ⟨hinj, hadm⟩ i j hij
      have hΔ_pos : ∀ k, k ≠ i₀ → 0 < lockedPortOffset inst ord ratios i₀ k := by
        intro k hk
        have hm := lockedPortOffset_mem_Ico inst ord ratios i₀ k
        exact lt_of_le_of_ne hm.1 (Ne.symm fun h => hk (hinj (h.trans hΔ_self.symm)))
      have hφ_ne : ∀ k, k ≠ i₀ → wrapAngle (inst.features k).angle ≠ wrapAngle ψ₀ := by
        intro k hk heq
        have hpos := ((lockedAdmissibleLow_lt_iff inst ord ratios i₀ k _).mp (hadm k hk).1).1
        have h0' := (ccwDist_eq_zero_iff ψ₀ (inst.features k).angle).mpr heq.symm
        linarith
      have htrace_outer : ∀ k, k ≠ i₀ → (L.leader k).trace =
          (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ k,
            avoidingDir ψ₀ (inst.features k).angle
              (ψ₀ + lockedPortOffset inst ord ratios i₀ k)⟩ :
            Leader (inst.features k)).trace := by
        intro k hk
        have hp := lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ k
        have hdir : (L.leader k).dir = avoidingDir ψ₀ (inst.features k).angle
            (ψ₀ + lockedPortOffset inst ord ratios i₀ k) := by
          rw [RawLabeling.leader_dir]; simp [L, lockedLabelingAt, hk]
        have horb : (L.leader k).orbitalAngle =
            (⟨ψ₀ + lockedPortOffset inst ord ratios i₀ k,
              avoidingDir ψ₀ (inst.features k).angle
                (ψ₀ + lockedPortOffset inst ord ratios i₀ k)⟩ :
              Leader (inst.features k)).orbitalAngle := by
          rw [Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, hdir]
          cases avoidingDir ψ₀ (inst.features k).angle
              (ψ₀ + lockedPortOffset inst ord ratios i₀ k)
          · rw [directedAngle_ccw, directedAngle_ccw, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
              ← wrapAngle_sub_wrapAngle_left, hp, wrapAngle_sub_wrapAngle_left]
          · rw [directedAngle_cw, directedAngle_cw, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
              ← wrapAngle_sub_wrapAngle_right, hp, wrapAngle_sub_wrapAngle_right]
        rw [Leader.trace_eq, Leader.trace_eq, hdir, horb, Leader.bendPoint_eq,
          Leader.bendPoint_eq, Leader.portPoint_eq, Leader.portPoint_eq,
          RawLabeling.leader_portAngle]
        rw [(polarPoint_eq_iff (inst.features k).radius_pos (inst.features k).radius_pos).mpr
          ⟨rfl, hp⟩,
          (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hp⟩]
      by_cases hi : i = i₀
      · subst hi
        have hr0j := hinn j hij.symm
        have hΔj0 := hΔ_pos j hij.symm
        have hΔj1 := (lockedPortOffset_mem_Ico inst ord ratios i j).2
        have hψj_ne : wrapAngle (ψ₀ + lockedPortOffset inst ord ratios i j) ≠
            wrapAngle (L.leader i).portAngle := by
          rw [RawLabeling.leader_portAngle, lockedLabelingAt_portAngle_innermost]
          intro h
          have h0' :=
            (ccwDist_eq_zero_iff ψ₀ (ψ₀ + lockedPortOffset inst ord ratios i j)).mpr h.symm
          rw [ccwDist_eq_wrapAngle, show ψ₀ + lockedPortOffset inst ord ratios i j - ψ₀ =
            lockedPortOffset inst ord ratios i j by ring, wrapAngle_eq_self hΔj0.le hΔj1] at h0'
          linarith
        rw [htrace_outer j hij.symm]
        have hobs := (observation_4_3 hr0j (L.leader i) hψj_ne).2 (by
          rw [RawLabeling.leader_portAngle, lockedLabelingAt_portAngle_innermost]
          exact hφ_ne j hij.symm)
        have hdisj_i : Disjoint (L.leader i).trace
            ({ portAngle := ψ₀ + lockedPortOffset inst ord ratios i j,
               dir := avoidingDir ψ₀ (inst.features j).angle
                 (ψ₀ + lockedPortOffset inst ord ratios i j) } :
              Leader (inst.features j)).trace := by
          have hobs1 := hobs.1
          rw [RawLabeling.leader_portAngle] at hobs1
          have hpi : L.portAngle i = ψ₀ := lockedLabelingAt_portAngle_innermost inst ord ratios
            h0 h1 i ψ₀
          rwa [hpi] at hobs1
        exact hdisj_i
      · by_cases hj : j = i₀
        · subst hj
          have hr0i := hinn i hi
          have hΔi0 := hΔ_pos i hi
          have hΔi1 := (lockedPortOffset_mem_Ico inst ord ratios j i).2
          have hψi_ne : wrapAngle (ψ₀ + lockedPortOffset inst ord ratios j i) ≠
              wrapAngle (L.leader j).portAngle := by
            rw [RawLabeling.leader_portAngle, lockedLabelingAt_portAngle_innermost]
            intro h
            have h0' := (ccwDist_eq_zero_iff ψ₀
              (ψ₀ + lockedPortOffset inst ord ratios j i)).mpr h.symm
            rw [ccwDist_eq_wrapAngle, show ψ₀ + lockedPortOffset inst ord ratios j i - ψ₀ =
              lockedPortOffset inst ord ratios j i by ring, wrapAngle_eq_self hΔi0.le hΔi1] at h0'
            linarith
          rw [htrace_outer i hi]
          have hobs := (observation_4_3 hr0i (L.leader j) hψi_ne).2 (by
            rw [RawLabeling.leader_portAngle, lockedLabelingAt_portAngle_innermost]
            exact hφ_ne i hi)
          have hdisj_j : Disjoint (L.leader j).trace
              ({ portAngle := ψ₀ + lockedPortOffset inst ord ratios j i,
                 dir := avoidingDir ψ₀ (inst.features i).angle
                   (ψ₀ + lockedPortOffset inst ord ratios j i) } :
                Leader (inst.features i)).trace := by
            have hobs1 := hobs.1
            rw [RawLabeling.leader_portAngle] at hobs1
            have hpj : L.portAngle j = ψ₀ := lockedLabelingAt_portAngle_innermost inst ord ratios
              h0 h1 j ψ₀
            rwa [hpj] at hobs1
          exact hdisj_j.symm
        · rw [htrace_outer i hi, htrace_outer j hj]
          have hne_r : (inst.features i).radius ≠ (inst.features j).radius := fun h => hij (hdr h)
          have hΔne : lockedPortOffset inst ord ratios i₀ i ≠
              lockedPortOffset inst ord ratios i₀ j := fun h => hij (hinj h)
          rcases lt_or_gt_of_ne hne_r with hrij | hrji
          · rw [disjoint_outer_avoiding_iff hrij (hΔ_pos i hi)
              (lockedPortOffset_mem_Ico _ _ _ _ _).2 (hΔ_pos j hj)
              (lockedPortOffset_mem_Ico _ _ _ _ _).2 hΔne (hφ_ne i hi) (hφ_ne j hj)]
            exact ⟨fun hlt => ((lockedAdmissibleLow_lt_iff _ _ _ _ _ _).mp (hadm j hj).1).2 i hi
                hrij hlt,
              fun hgt => ((lt_lockedAdmissibleHigh_iff _ _ _ _ _ _).mp (hadm j hj).2).2 i hi
                hrij hgt⟩
          · exact ((disjoint_outer_avoiding_iff hrji (hΔ_pos j hj)
              (lockedPortOffset_mem_Ico _ _ _ _ _).2 (hΔ_pos i hi)
              (lockedPortOffset_mem_Ico _ _ _ _ _).2 hΔne.symm (hφ_ne j hj) (hφ_ne i hi)).mpr
              ⟨fun hlt => ((lockedAdmissibleLow_lt_iff _ _ _ _ _ _).mp (hadm i hi).1).2 j hj
                hrji hlt,
               fun hgt => ((lt_lockedAdmissibleHigh_iff _ _ _ _ _ _).mp (hadm i hi).2).2 j hj
                hrji hgt⟩).symm
  -- Part 2: total length formula when admissible.
  have hpart2 : ∀ ψ₀ : ℝ, IsLockedAdmissible inst ord ratios i₀ ψ₀ →
      (lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀).totalLength =
        lockedTotalLengthAt inst ord ratios i₀ ψ₀ := by
    intro ψ₀ ⟨hinj, hadm⟩
    let L := lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀
    rw [RawLabeling.totalLength_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    unfold lockedTotalLengthAt
    congr 1
    · rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
        RawLabeling.leader_dir, lockedLabelingAt_portAngle_innermost]
      simp only [lockedLabelingAt, ↓reduceIte, directedAngle_shortestDir]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hΔj0 : 0 < lockedPortOffset inst ord ratios i₀ j := by
        have hm := lockedPortOffset_mem_Ico inst ord ratios i₀ j
        exact lt_of_le_of_ne hm.1 (Ne.symm fun h => hjne (hinj (h.trans hΔ_self.symm)))
      have hΔj1 : lockedPortOffset inst ord ratios i₀ j < twoPi :=
        (lockedPortOffset_mem_Ico inst ord ratios i₀ j).2
      have hφ_ne : wrapAngle (inst.features j).angle ≠ wrapAngle ψ₀ := by
        intro heq
        have hpos := ((lockedAdmissibleLow_lt_iff _ _ _ _ _ _).mp (hadm j hjne).1).1
        have h0' := (ccwDist_eq_zero_iff ψ₀ (inst.features j).angle).mpr heq.symm
        linarith
      have hψ_ne : wrapAngle (ψ₀ + lockedPortOffset inst ord ratios i₀ j) ≠ wrapAngle ψ₀ := by
        intro heq
        have h0' := (ccwDist_eq_zero_iff ψ₀
          (ψ₀ + lockedPortOffset inst ord ratios i₀ j)).mpr heq.symm
        rw [ccwDist_eq_wrapAngle, show ψ₀ + lockedPortOffset inst ord ratios i₀ j - ψ₀ =
          lockedPortOffset inst ord ratios i₀ j by ring, wrapAngle_eq_self hΔj0.le hΔj1] at h0'
        linarith
      have hp := lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ j
      rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
        RawLabeling.leader_dir]
      have hdir : L.dirs j = avoidingDir ψ₀ (inst.features j).angle
          (ψ₀ + lockedPortOffset inst ord ratios i₀ j) := by
        simp [L, lockedLabelingAt, hjne]
      rw [hdir]
      have hda_eq : directedAngle (avoidingDir ψ₀ (inst.features j).angle
            (ψ₀ + lockedPortOffset inst ord ratios i₀ j))
          (inst.features j).angle (L.portAngle j) =
        directedAngle (avoidingDir ψ₀ (inst.features j).angle
            (ψ₀ + lockedPortOffset inst ord ratios i₀ j))
          (inst.features j).angle (ψ₀ + lockedPortOffset inst ord ratios i₀ j) := by
        cases avoidingDir ψ₀ (inst.features j).angle
            (ψ₀ + lockedPortOffset inst ord ratios i₀ j)
        · rw [directedAngle_ccw, directedAngle_ccw, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            ← wrapAngle_sub_wrapAngle_left, hp, wrapAngle_sub_wrapAngle_left]
        · rw [directedAngle_cw, directedAngle_cw, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
            ← wrapAngle_sub_wrapAngle_right, hp, wrapAngle_sub_wrapAngle_right]
      rw [hda_eq, directedAngle_avoidingDir hφ_ne hψ_ne]
      have hccw_Δ : ccwDist ψ₀ (ψ₀ + lockedPortOffset inst ord ratios i₀ j) =
          lockedPortOffset inst ord ratios i₀ j := by
        rw [ccwDist_eq_wrapAngle, show ψ₀ + lockedPortOffset inst ord ratios i₀ j - ψ₀ =
          lockedPortOffset inst ord ratios i₀ j by ring, wrapAngle_eq_self hΔj0.le hΔj1]
      rw [hccw_Δ]
  -- Part 3: any valid labeling `L` has admissible `ψ₀ = L.portAngle i₀` and
  -- `F(ψ₀) ≤ L.totalLength`.
  refine ⟨hpart1, hpart2, fun L hval => ?_⟩
  set ψ₀ := L.portAngle i₀
  let L_can := lockedLabelingAt inst ord ratios h0 h1 i₀ ψ₀
  have hval_L := (isValidLabeling_iff inst L).mp hval
  have hcosa_L := (RawLabeling.satisfiesCOSA_iff L).mp hval_L.1
  have hcyc_L : SameCyclicOrder ord L.order := by
    have h := hcosa_L.2.1; rw [hord] at h; exact h
  have hρ_L : ∀ j, L.ratios j = ratios j := by
    rcases hanc with h | ⟨k, _, _, h, hk⟩
    · have h' := hcosa_L.2.2; rw [h] at h'; exact h'
    · have h' := hcosa_L.2.2; rw [h] at h'; intro j; rw [h' j, hk j]
  have hval_can : IsValidLabeling inst L_can := by
    rw [isValidLabeling_iff]
    refine ⟨hcosa_at ψ₀, (RawLabeling.isCrossingFree_iff _).mpr ?_⟩
    have hports_eq : ∀ j, wrapAngle (L_can.portAngle j) = wrapAngle (L.portAngle j) := by
      intro j
      rw [lockedLabelingAt_portAngle_wrap, portAngle_eq_innermost_add_offset L hcyc_L hρ_L i₀ j]
    have htrace_outer_eq : ∀ j, j ≠ i₀ → (L_can.leader j).trace = (L.leader j).trace := by
      intro j hj
      have hdisj := (RawLabeling.isCrossingFree_iff L).mp hval_L.2 i₀ j hj.symm
      have hr := hinn j hj
      have hne_p : wrapAngle (L.portAngle j) ≠ wrapAngle (L.leader i₀).portAngle := by
        rw [RawLabeling.leader_portAngle]
        have h := ((disjoint_leaderTrace_iff_of_ne_radius hr.ne (L.leader i₀) (L.leader j)).mp
          hdisj).1
        simpa only [RawLabeling.leader_portAngle] using h.symm
      have hobs := observation_4_3 hr (L.leader i₀) hne_p
      have hφ : wrapAngle (inst.features j).angle ≠ wrapAngle (L.leader i₀).portAngle :=
        fun heq => hobs.1 heq (L.dirs j) (by rwa [← RawLabeling.leader_eq])
      have h_av := (hobs.2 hφ).2.2 (L.dirs j) (by rwa [← RawLabeling.leader_eq])
      have hdir_eq : (L_can.leader j).dir =
          avoidingDir (L.leader i₀).portAngle (inst.features j).angle (L.portAngle j) := by
        rw [RawLabeling.leader_dir, RawLabeling.leader_portAngle]
        simp only [L_can, lockedLabelingAt, hj, ↓reduceIte]
        have hccw_eq : ccwDist ψ₀ (ψ₀ + lockedPortOffset inst ord ratios i₀ j) =
            ccwDist ψ₀ (L.portAngle j) := by
          rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
            ← lockedLabelingAt_portAngle_wrap inst ord ratios h0 h1 i₀ ψ₀ j, hports_eq j,
            wrapAngle_sub_wrapAngle_left]
        exact avoidingDir_eq_of_ccwDist_eq hccw_eq
      have horb_eq : (L_can.leader j).orbitalAngle =
          (⟨L.portAngle j, avoidingDir (L.leader i₀).portAngle
            (inst.features j).angle (L.portAngle j)⟩ : Leader (inst.features j)).orbitalAngle := by
        rw [Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, hdir_eq]
        cases avoidingDir (L.leader i₀).portAngle (inst.features j).angle (L.portAngle j)
        · rw [directedAngle_ccw, directedAngle_ccw, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            ← wrapAngle_sub_wrapAngle_left, hports_eq j, wrapAngle_sub_wrapAngle_left]
        · rw [directedAngle_cw, directedAngle_cw, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
            ← wrapAngle_sub_wrapAngle_right, hports_eq j, wrapAngle_sub_wrapAngle_right]
      have hbp : (L_can.leader j).bendPoint =
          (⟨L.portAngle j, avoidingDir (L.leader i₀).portAngle
            (inst.features j).angle (L.portAngle j)⟩ : Leader (inst.features j)).bendPoint := by
        rw [Leader.bendPoint_eq, Leader.bendPoint_eq, RawLabeling.leader_portAngle]
        exact (polarPoint_eq_iff (inst.features j).radius_pos (inst.features j).radius_pos).mpr
          ⟨rfl, hports_eq j⟩
      have hpp : (L_can.leader j).portPoint =
          (⟨L.portAngle j, avoidingDir (L.leader i₀).portAngle
            (inst.features j).angle (L.portAngle j)⟩ : Leader (inst.features j)).portPoint := by
        rw [Leader.portPoint_eq, Leader.portPoint_eq, RawLabeling.leader_portAngle]
        exact (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hports_eq j⟩
      calc
        (L_can.leader j).trace
          = (⟨L.portAngle j, avoidingDir (L.leader i₀).portAngle
              (inst.features j).angle (L.portAngle j)⟩ : Leader (inst.features j)).trace := by
              rw [Leader.trace_eq, Leader.trace_eq, hdir_eq, horb_eq, hbp, hpp]
        _ = (⟨L.portAngle j, L.dirs j⟩ : Leader (inst.features j)).trace := h_av.2.2.1.symm
        _ = (L.leader j).trace := by rw [← RawLabeling.leader_eq]
    have hflip := (observation_4_2 ((isInnermost_iff _ _).mpr hinn) L hval (L_can.dirs i₀)).1
    have hcf_flip := (RawLabeling.isCrossingFree_iff _).mp ((isValidLabeling_iff _ _).mp hflip).2
    have hlead0 : L_can.leader i₀ =
        ({ L with dirs := fun j => if j = i₀ then L_can.dirs i₀ else L.dirs j } :
          RawLabeling inst).leader i₀ := by
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, lockedLabelingAt_portAngle_innermost]
      have hp : ({ L with dirs := fun j => if j = i₀ then L_can.dirs i₀ else L.dirs j } :
          RawLabeling inst).portAngle i₀ = ψ₀ := by
        dsimp only [ψ₀]
        rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq,
          RawLabeling.labelStartAngle_eq, RawLabeling.labelStartAngle_eq]
      simp [hp]
    intro i j hij
    by_cases hi : i = i₀
    · subst hi
      rw [hlead0, htrace_outer_eq j hij.symm]
      have hj_f : ({ L with dirs := fun k => if k = i then L_can.dirs i else L.dirs k } :
          RawLabeling inst).leader j = L.leader j := by
        rw [RawLabeling.leader_eq, RawLabeling.leader_eq]
        have hp : ({ L with dirs := fun k => if k = i then L_can.dirs i else L.dirs k } :
            RawLabeling inst).portAngle j = L.portAngle j := by
          rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq,
            RawLabeling.labelStartAngle_eq, RawLabeling.labelStartAngle_eq]
        simp [hp, hij.symm]
      rw [← hj_f]
      exact hcf_flip i j hij
    · by_cases hj : j = i₀
      · subst hj
        rw [hlead0, htrace_outer_eq i hi]
        have hi_f : ({ L with dirs := fun k => if k = j then L_can.dirs j else L.dirs k } :
            RawLabeling inst).leader i = L.leader i := by
          rw [RawLabeling.leader_eq, RawLabeling.leader_eq]
          have hp : ({ L with dirs := fun k => if k = j then L_can.dirs j else L.dirs k } :
              RawLabeling inst).portAngle i = L.portAngle i := by
            rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq,
              RawLabeling.labelStartAngle_eq, RawLabeling.labelStartAngle_eq]
          simp [hp, hi]
        rw [← hi_f]
        exact hcf_flip i j hij
      · rw [htrace_outer_eq i hi, htrace_outer_eq j hj]
        exact (RawLabeling.isCrossingFree_iff L).mp hval_L.2 i j hij
  have hadm : IsLockedAdmissible inst ord ratios i₀ ψ₀ := (hpart1 ψ₀).mp hval_can
  refine ⟨hadm, ?_⟩
  rw [← hpart2 ψ₀ hadm]
  have hanc' : (∃ hk0 hk1, inst.anchorMode = .nonUniformLocked ratios hk0 hk1) ∨
      (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1 ∧ ∀ j, ratios j = k) := by
    rcases hanc with h | h
    · exact Or.inl ⟨h0, h1, h⟩
    · exact Or.inr h
  have h44 := lemma_4_4 hord hanc' ((isInnermost_iff _ _).mpr hinn) hval_can hval (by
    rw [lockedLabelingAt_portAngle_innermost])
  rw [RawLabeling.totalLength_eq, RawLabeling.totalLength_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, (L_can.leader j).length =
      ∑ j ∈ Finset.univ.erase i₀, (L.leader j).length :=
    Finset.sum_congr rfl fun j hj => (h44.2 j (Finset.mem_erase.mp hj).1).2.1
  have h0_le : (L_can.leader i₀).length ≤ (L.leader i₀).length := by
    rw [Leader.length_eq, Leader.length_eq, leaderLengthFn_eq, leaderLengthFn_eq,
      Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
      RawLabeling.leader_portAngle, RawLabeling.leader_dir, RawLabeling.leader_dir,
      lockedLabelingAt_portAngle_innermost]
    simp only [L_can, lockedLabelingAt, ↓reduceIte, directedAngle_shortestDir]
    have hle := arcDist_le_directedAngle (L.dirs i₀) (inst.features i₀).angle ψ₀
    nlinarith [(inst.features i₀).radius_pos]
  linarith

end Papers.arxiv_2403_19052
