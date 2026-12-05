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

public import Papers.arxiv_2403_19052.LockedOrderArcs
public import Papers.arxiv_2403_19052.UniformPorts
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Algorithm: `O(n²)` Exact Solver for Locked Order with Free Candidates

Exact `O(n²)` `TimeM ℕ` algorithm for Section 4.1 (`C^free O^locked S A^locked`, and
`C^free O^locked S_≡ A_≡^free` via Observation 3.1) of *Boundary Labeling in a Circular Orbit*
(`arXiv:2403.19052`, `paper.md:132–135`), handling possibly disconnected admissible arcs and open
strictly-disjoint feasible intervals by scanning all `4n + 4` critical-point open intervals.

## Main definitions

* `Papers.arxiv_2403_19052.affineIntervalInf`: exact greatest lower bound of an affine-linear
  function on an open interval `(a, b)` computed from two interior sample points.
* `Papers.arxiv_2403_19052.lockedCriticalPoints`: sorted list of `4n + 4` critical angles on
  `[0, 2π]` partitioning the circle into constant-admissibility, affine-objective open intervals.
* `Papers.arxiv_2403_19052.adjPairs`: consecutive adjacent pairs of a list.
* `Papers.arxiv_2403_19052.solveLockedOrderFreeCandidates`: exact `O(n²)` `TimeM ℕ` solver.

## Main results

* `Papers.arxiv_2403_19052.solveLockedOrderFreeCandidates_time_le`: `O(n²)` running-time bound
  (`≤ 30n² + 48n + 20`).
* `Papers.arxiv_2403_19052.solveLockedOrderFreeCandidates_correct`: exact feasibility and infimum
  correctness for `C^free O^locked S A^locked`.
* `Papers.arxiv_2403_19052.solveLockedOrderFreeCandidates_uniformFree`: extension to
  `C^free O^locked S_≡ A_≡^free` via Observation 3.1 (`observation_3_1_free`).
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Algorithms.Lean

/-! ### Affine Interval Infimum and Critical-Point Partition -/

/-- Exact greatest lower bound of an affine-linear function `f(x) = m * x + c` on an open interval
`(a, b)`, computed from the two interior trisection points `(2a + b) / 3` and `(a + 2b) / 3`:
`2 * f((2a + b) / 3) - f((a + 2b) / 3) = m * a + c` and
`2 * f((a + 2b) / 3) - f((2a + b) / 3) = m * b + c`. Using interior samples avoids any jump
discontinuities of `f` at the endpoints `a, b`. -/
noncomputable def affineIntervalInf (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  let v₁ := f ((2 * a + b) / 3)
  let v₂ := f ((a + 2 * b) / 3)
  min (2 * v₁ - v₂) (2 * v₂ - v₁)

/-- For any function `f` that is affine-linear (`f(x) = m * x + c`) on the open interval `(a, b)`
with `a < b`, `affineIntervalInf f a b` equals `min (m * a + c) (m * b + c)`. -/
theorem affineIntervalInf_eq_of_affine {f : ℝ → ℝ} {a b m c : ℝ} (hab : a < b)
    (haff : ∀ x ∈ Set.Ioo a b, f x = m * x + c) :
    affineIntervalInf f a b = min (m * a + c) (m * b + c) := by
  have hx1 : (2 * a + b) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hx2 : (a + 2 * b) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  unfold affineIntervalInf
  dsimp only
  rw [haff _ hx1, haff _ hx2,
    show 2 * (m * ((2 * a + b) / 3) + c) - (m * ((a + 2 * b) / 3) + c) = m * a + c by ring,
    show 2 * (m * ((a + 2 * b) / 3) + c) - (m * ((2 * a + b) / 3) + c) = m * b + c by ring]

/-- Exact lower bound and `ε`-attainment for an affine-linear function on `(a, b)`. -/
theorem affineIntervalInf_spec {f : ℝ → ℝ} {a b m c : ℝ} (hab : a < b)
    (haff : ∀ x ∈ Set.Ioo a b, f x = m * x + c) :
    (∀ x ∈ Set.Ioo a b, affineIntervalInf f a b ≤ f x) ∧
    (∀ ε > 0, ∃ x ∈ Set.Ioo a b, f x < affineIntervalInf f a b + ε) := by
  rw [affineIntervalInf_eq_of_affine hab haff]
  constructor
  · intro x ⟨hax, hxb⟩
    rw [haff x ⟨hax, hxb⟩]
    by_cases hm : 0 ≤ m
    · exact (min_le_left _ _).trans (by nlinarith)
    · push Not at hm
      exact (min_le_right _ _).trans (by nlinarith)
  · intro ε hε
    by_cases hm : 0 ≤ m
    · have hmin : min (m * a + c) (m * b + c) = m * a + c := min_eq_left (by nlinarith)
      rw [hmin]
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [haff _ ⟨by linarith, by linarith⟩]; linarith
      · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
        set δ := min ((b - a) / 2) (ε / (2 * m))
        have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hε (by linarith))
        have hδ1 : δ < b - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hδ2 : m * δ < ε := by
          have hle := min_le_right ((b - a) / 2) (ε / (2 * m))
          have hmle : m * δ ≤ m * (ε / (2 * m)) := mul_le_mul_of_nonneg_left hle hmpos.le
          have hsimp : m * (ε / (2 * m)) = ε / 2 := by field_simp [hmpos.ne']
          linarith
        refine ⟨a + δ, ⟨by linarith, by linarith⟩, ?_⟩
        rw [haff _ ⟨by linarith, by linarith⟩]
        linarith
    · push Not at hm
      have hmin : min (m * a + c) (m * b + c) = m * b + c := min_eq_right (by nlinarith)
      rw [hmin]
      set δ := min ((b - a) / 2) (ε / (2 * (-m)))
      have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hε (by linarith))
      have hδ1 : δ < b - a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδ2 : (-m) * δ < ε := by
        have hle := min_le_right ((b - a) / 2) (ε / (2 * (-m)))
        have hmle : (-m) * δ ≤ (-m) * (ε / (2 * (-m))) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
        have hmne : m ≠ 0 := hm.ne
        have hsimp : (-m) * (ε / (2 * (-m))) = ε / 2 := by field_simp [hmne]
        linarith
      refine ⟨b - δ, ⟨by linarith, by linarith⟩, ?_⟩
      rw [haff _ ⟨by linarith, by linarith⟩]
      linarith

/-- The finite sorted list of `4n + 4` critical angles in `[0, 2π]` for Section 4.1:
endpoints `0, 2π`, innermost breakpoints `φ_{i₀}, φ_{i₀} + π`, and for each `j` the admissible arc
endpoints `φ_j - L_j, φ_j - U_j` and objective breakpoints `φ_j, φ_j - Δ_j`. -/
noncomputable def lockedCriticalPoints {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) : List ℝ :=
  let pts : List ℝ :=
    [0, twoPi, wrapAngle (inst.features i₀).angle,
      wrapAngle ((inst.features i₀).angle + Real.pi)] ++
    (List.finRange n).flatMap fun j =>
      let φ := (inst.features j).angle
      [wrapAngle φ,
       wrapAngle (φ - lockedPortOffset inst ord ratios i₀ j),
       wrapAngle (φ - lockedAdmissibleLow inst ord ratios i₀ j),
       wrapAngle (φ - lockedAdmissibleHigh inst ord ratios i₀ j)]
  pts.insertionSort (· ≤ ·)

/-- `lockedCriticalPoints` has length `4 * n + 4`. -/
theorem length_lockedCriticalPoints {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) :
    (lockedCriticalPoints inst ord ratios i₀).length = 4 * n + 4 := by
  unfold lockedCriticalPoints
  rw [List.length_insertionSort, List.length_append]
  have hflat : ((List.finRange n).flatMap fun j =>
      [wrapAngle (inst.features j).angle,
       wrapAngle ((inst.features j).angle - lockedPortOffset inst ord ratios i₀ j),
       wrapAngle ((inst.features j).angle - lockedAdmissibleLow inst ord ratios i₀ j),
       wrapAngle ((inst.features j).angle - lockedAdmissibleHigh inst ord ratios i₀ j)]).length =
      4 * n := by
    rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul]
    omega
  simp only [List.length_cons, List.length_nil, hflat]
  omega

/-- Consecutive adjacent pairs of a list `[a₀, a₁, ..., a_k]`. -/
def adjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)

/-- The number of adjacent pairs is at most the list length. -/
theorem length_adjPairs_le {α : Type*} : ∀ l : List α, (adjPairs l).length ≤ l.length
  | [] => by simp [adjPairs]
  | [_] => by simp [adjPairs]
  | _ :: b :: rest => by
    have ih := length_adjPairs_le (b :: rest)
    simp only [adjPairs, List.length_cons] at ih ⊢
    omega

/-- Every point `x ∈ [0, 2π)` not in a sorted list `l` containing `0` and `2π` lies in the open
interval `(a, b)` for some adjacent pair `(a, b) ∈ adjPairs l` avoiding all elements of `l`. -/
theorem exists_adjPair_mem_Ioo {l : List ℝ} (hsort : l.Pairwise (· ≤ ·))
    (h0 : (0 : ℝ) ∈ l) (h2 : twoPi ∈ l) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < twoPi)
    (hnot : x ∉ l) :
    ∃ p ∈ adjPairs l, x ∈ Set.Ioo p.1 p.2 ∧ ∀ y ∈ l, y ∉ Set.Ioo p.1 p.2 := by
  have hgen : ∀ (xs : List ℝ), xs.Pairwise (· ≤ ·) → (∃ a ∈ xs, a < x) → (∃ b ∈ xs, x < b) →
      x ∉ xs → ∃ p ∈ adjPairs xs, x ∈ Set.Ioo p.1 p.2 ∧ ∀ y ∈ xs, y ∉ Set.Ioo p.1 p.2 := by
    intro xs
    induction xs with
    | nil => rintro _ ⟨_, h, _⟩; simp at h
    | cons a t ih =>
      intro hpw ⟨u, hu, hux⟩ ⟨v, hv, hxv⟩ hxnot
      cases t with
      | nil =>
        simp only [List.mem_singleton] at hu hv
        subst hu; subst hv; linarith
      | cons b r =>
        have hpw_t : (b :: r).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
        have hab : a ≤ b := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
        have ha_le : ∀ y ∈ b :: r, a ≤ y := (List.pairwise_cons.mp hpw).1
        have ha_ne : a ≠ x := fun h => hxnot (h ▸ List.mem_cons_self ..)
        have hb_ne : b ≠ x := fun h => hxnot (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hax : a < x := by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hux
          · exact lt_of_le_of_lt (ha_le u hu') hux
        by_cases hxb : x < b
        · refine ⟨(a, b), List.mem_cons_self .., ⟨hax, hxb⟩, fun y hy hyoo => ?_⟩
          rcases List.mem_cons.mp hy with hy_a | hy'
          · rw [hy_a] at hyoo; exact lt_irrefl a hyoo.1
          · rcases List.mem_cons.mp hy' with hy_b | hy''
            · rw [hy_b] at hyoo; exact lt_irrefl b hyoo.2
            · have hby : b ≤ y := (List.pairwise_cons.mp hpw_t).1 y hy''
              linarith [hyoo.2]
        · push Not at hxb
          have hbx : b < x := lt_of_le_of_ne hxb hb_ne
          have hv_in : ∃ v' ∈ b :: r, x < v' := by
            rcases List.mem_cons.mp hv with rfl | hv'
            · linarith
            · exact ⟨v, hv', hxv⟩
          obtain ⟨p, hp_mem, hpx, hp_av⟩ :=
            ih hpw_t ⟨b, List.mem_cons_self .., hbx⟩ hv_in
              (fun hx' => hxnot (List.mem_cons_of_mem _ hx'))
          refine ⟨p, List.mem_cons_of_mem _ hp_mem, hpx, fun y hy hyoo => ?_⟩
          rcases List.mem_cons.mp hy with hy_a | hy'
          · have hp1_ge : b ≤ p.1 := by
              have hfst_mem : ∀ {zs : List ℝ} {q : ℝ × ℝ}, q ∈ adjPairs zs → q.1 ∈ zs := by
                intro zs; induction zs with
                | nil => intro _ h; simp [adjPairs] at h
                | cons z₁ zs' ihz =>
                  cases zs' with
                  | nil => intro _ h; simp [adjPairs] at h
                  | cons z₂ zs'' =>
                    intro q hq
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · exact List.mem_cons_self ..
                    · exact List.mem_cons_of_mem _ (ihz hq')
              rcases List.mem_cons.mp (hfst_mem hp_mem) with heq | hmem
              · exact heq.ge
              · exact (List.pairwise_cons.mp hpw_t).1 p.1 hmem
            rw [hy_a] at hyoo
            linarith [hab, hp1_ge, hyoo.1]
          · exact hp_av y hy' hyoo
  have hax : 0 < x := lt_of_le_of_ne hx0 (Ne.symm fun h => hnot (h ▸ h0))
  exact hgen l hsort ⟨0, h0, hax⟩ ⟨twoPi, h2, hx2⟩ hnot

/-- Helper: on any open interval `(a, b) ⊆ (0, 2π)` avoiding `wrapAngle φ`, `ψ ↦ ccwDist ψ φ` is
affine with slope `-1` (`ccwDist ψ φ = c - ψ`). -/
private lemma ccwDist_affine_on_avoiding_Ioo {φ a b : ℝ}
    (ha0 : 0 ≤ a) (hb2 : b ≤ twoPi)
    (havoid : wrapAngle φ ∉ Set.Ioo a b) :
    ∃ c : ℝ, ∀ ψ ∈ Set.Ioo a b, ccwDist ψ φ = c - ψ := by
  set φ₀ := wrapAngle φ
  have hφ0 : 0 ≤ φ₀ := wrapAngle_nonneg φ
  have hφ1 : φ₀ < twoPi := wrapAngle_lt_twoPi φ
  by_cases hle : φ₀ ≤ a
  · refine ⟨twoPi + φ₀, fun ψ ⟨h1, h2⟩ => ?_⟩
    have hwrap : ccwDist ψ φ = wrapAngle (twoPi + φ₀ - ψ) := by
      rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
        show twoPi + φ₀ - ψ = (φ₀ - ψ) + twoPi by ring, wrapAngle_add_twoPi]
    rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
  · push Not at hle
    have hge : b ≤ φ₀ := by
      by_contra hlt; push Not at hlt; exact havoid ⟨hle, hlt⟩
    refine ⟨φ₀, fun ψ ⟨h1, h2⟩ => ?_⟩
    have hwrap : ccwDist ψ φ = wrapAngle (φ₀ - ψ) := by
      rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left]
    rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]

/-- On any open interval `(a, b) ⊆ [0, 2π]` avoiding `wrapAngle φ` and `wrapAngle (φ - Δ)`,
`ψ ↦ |Δ - ccwDist ψ φ|` is affine-linear on `(a, b)`. -/
private lemma abs_sub_ccwDist_affine_on_Ioo {φ Δ a b : ℝ}
    (ha0 : 0 ≤ a) (hb2 : b ≤ twoPi) (hab : a < b)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < twoPi)
    (hav1 : wrapAngle φ ∉ Set.Ioo a b)
    (hav2 : wrapAngle (φ - Δ) ∉ Set.Ioo a b) :
    ∃ m c : ℝ, ∀ ψ ∈ Set.Ioo a b, |Δ - ccwDist ψ φ| = m * ψ + c := by
  obtain ⟨c₀, hc₀⟩ := ccwDist_affine_on_avoiding_Ioo ha0 hb2 hav1
  have hno_root : ∀ ψ ∈ Set.Ioo a b, Δ ≠ ccwDist ψ φ := by
    intro ψ hψ heq
    have hwrap : wrapAngle ψ = wrapAngle (φ - Δ) := by
      have h1 : wrapAngle (φ - ψ) = wrapAngle Δ := by
        rw [← ccwDist_eq_wrapAngle, ← heq, wrapAngle_eq_self hΔ0 hΔ1]
      rw [wrapAngle_eq_iff] at h1
      rcases h1 with ⟨k, hk⟩
      rw [wrapAngle_eq_iff]
      exact ⟨-k, by push_cast; linarith⟩
    have hself : wrapAngle ψ = ψ := wrapAngle_eq_self (by linarith [hψ.1]) (by linarith [hψ.2])
    rw [hself] at hwrap
    exact hav2 (hwrap ▸ hψ)
  by_cases hsign : Δ ≤ c₀ - ((a + b) / 2)
  · refine ⟨-1, c₀ - Δ, fun ψ hψ => ?_⟩
    have hle : Δ ≤ ccwDist ψ φ := by
      rw [hc₀ ψ hψ]
      by_contra hlt; push Not at hlt
      have hmid_lt : a < c₀ - Δ := by linarith [hψ.1, hψ.2]
      have hmid_gt : c₀ - Δ < b := by linarith [hψ.1, hψ.2]
      have hroot := hno_root (c₀ - Δ) ⟨hmid_lt, hmid_gt⟩
      rw [hc₀ _ ⟨hmid_lt, hmid_gt⟩] at hroot
      exact hroot (by ring)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, hc₀ ψ hψ]
    ring
  · push Not at hsign
    refine ⟨1, Δ - c₀, fun ψ hψ => ?_⟩
    have hle : ccwDist ψ φ ≤ Δ := by
      rw [hc₀ ψ hψ]
      by_contra hgt; push Not at hgt
      have hmid_lt : a < c₀ - Δ := by linarith [hψ.1, hψ.2]
      have hmid_gt : c₀ - Δ < b := by linarith [hψ.1, hψ.2]
      have hroot := hno_root (c₀ - Δ) ⟨hmid_lt, hmid_gt⟩
      rw [hc₀ _ ⟨hmid_lt, hmid_gt⟩] at hroot
      exact hroot (by ring)
    rw [abs_of_nonneg (sub_nonneg.mpr hle), hc₀ ψ hψ]
    ring

/-- On any open interval `(a, b) ⊆ [0, 2π]` avoiding `wrapAngle φ` and `wrapAngle (φ + π)`,
`ψ ↦ arcDist φ ψ` is affine-linear on `(a, b)`. -/
private lemma arcDist_affine_on_Ioo {φ a b : ℝ}
    (ha0 : 0 ≤ a) (hb2 : b ≤ twoPi) (hab : a < b)
    (hav1 : wrapAngle φ ∉ Set.Ioo a b)
    (hav2 : wrapAngle (φ + Real.pi) ∉ Set.Ioo a b) :
    ∃ m c : ℝ, ∀ ψ ∈ Set.Ioo a b, arcDist φ ψ = m * ψ + c := by
  set φ₀ := wrapAngle φ
  have hφ0 : 0 ≤ φ₀ := wrapAngle_nonneg φ
  have hφ1 : φ₀ < twoPi := wrapAngle_lt_twoPi φ
  have hccw : ∃ c₀ : ℝ, ∀ ψ ∈ Set.Ioo a b, ccwDist φ ψ = ψ + c₀ ∧ 0 < ccwDist φ ψ := by
    by_cases hle : φ₀ ≤ a
    · refine ⟨-φ₀, fun ψ ⟨h1, h2⟩ => ?_⟩
      have hwrap : ccwDist φ ψ = wrapAngle (ψ - φ₀) := by
        rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right]
      have heq : ccwDist φ ψ = ψ + -φ₀ := by
        rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]; ring
      exact ⟨heq, by linarith⟩
    · push Not at hle
      have hge : b ≤ φ₀ := by by_contra hlt; push Not at hlt; exact hav1 ⟨hle, hlt⟩
      refine ⟨twoPi - φ₀, fun ψ ⟨h1, h2⟩ => ?_⟩
      have hwrap : ccwDist φ ψ = wrapAngle (ψ + (twoPi - φ₀)) := by
        rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right,
          show ψ + (twoPi - φ₀) = (ψ - φ₀) + twoPi by ring, wrapAngle_add_twoPi]
      have heq : ccwDist φ ψ = ψ + (twoPi - φ₀) := by
        rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
      exact ⟨heq, by linarith⟩
  rcases hccw with ⟨c₀, hc₀⟩
  have hno_pi : ∀ ψ ∈ Set.Ioo a b, ccwDist φ ψ ≠ Real.pi := by
    intro ψ hψ heq
    have h1 : wrapAngle (ψ - φ) = wrapAngle Real.pi := by
      rw [← ccwDist_eq_wrapAngle, heq,
        wrapAngle_eq_self Real.pi_pos.le
          (by rw [show twoPi = 2 * Real.pi from rfl]; linarith [Real.pi_pos])]
    rw [wrapAngle_eq_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hwrap : wrapAngle ψ = wrapAngle (φ + Real.pi) := by
      rw [wrapAngle_eq_iff]; exact ⟨k, by linarith⟩
    have hself : wrapAngle ψ = ψ := wrapAngle_eq_self (by linarith [hψ.1]) (by linarith [hψ.2])
    rw [hself] at hwrap
    exact hav2 (hwrap ▸ hψ)
  have harc_eq : ∀ ψ ∈ Set.Ioo a b,
      arcDist φ ψ = min (ψ + c₀) (twoPi - (ψ + c₀)) := by
    intro ψ hψ
    have h1 := (hc₀ ψ hψ).1
    have hpos := (hc₀ ψ hψ).2
    have hne : wrapAngle φ ≠ wrapAngle ψ := fun h => by
      have h0 := (ccwDist_eq_zero_iff φ ψ).mpr h; linarith
    have hcw : cwDist φ ψ = twoPi - (ψ + c₀) := by linarith [ccwDist_add_cwDist hne]
    rw [arcDist_eq_min, h1, hcw]
  by_cases hmid : (a + b) / 2 + c₀ ≤ Real.pi
  · refine ⟨1, c₀, fun ψ hψ => ?_⟩
    have hle : ψ + c₀ ≤ Real.pi := by
      by_contra hgt; push Not at hgt
      have hroot_in : Real.pi - c₀ ∈ Set.Ioo a b := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      have := hno_pi (Real.pi - c₀) hroot_in
      rw [(hc₀ _ hroot_in).1] at this; exact this (by ring)
    rw [harc_eq ψ hψ, min_eq_left (by rw [show twoPi = 2 * Real.pi from rfl]; linarith)]
    ring
  · push Not at hmid
    refine ⟨-1, twoPi - c₀, fun ψ hψ => ?_⟩
    have hge : Real.pi ≤ ψ + c₀ := by
      by_contra hlt; push Not at hlt
      have hroot_in : Real.pi - c₀ ∈ Set.Ioo a b := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      have := hno_pi (Real.pi - c₀) hroot_in
      rw [(hc₀ _ hroot_in).1] at this; exact this (by ring)
    rw [harc_eq ψ hψ, min_eq_right (by rw [show twoPi = 2 * Real.pi from rfl]; linarith)]
    ring

/-! ### Exact `O(n²)` `TimeM ℕ` Solver for Section 4.1 (`C^free O^locked S A^locked`) -/

private noncomputable def scanLockedIntervals (n : ℕ) (f : ℝ → ℝ) (isAdm : ℝ → Prop)
    [DecidablePred isAdm] : List (ℝ × ℝ) → Option ℝ → TimeM ℕ (Option ℝ)
  | [], best => pure best
  | (a, b) :: rest, best => do
    TimeM.tick (3 * n + 1)
    let nextBest :=
      if a < b ∧ isAdm ((a + b) / 2) then
        let val := affineIntervalInf f a b
        match best with
        | none => some val
        | some cur => some (min cur val)
      else best
    scanLockedIntervals n f isAdm rest nextBest

private lemma scanLockedIntervals_time (n : ℕ) (f : ℝ → ℝ) (isAdm : ℝ → Prop)
    [DecidablePred isAdm] (ps : List (ℝ × ℝ)) (best : Option ℝ) :
    (scanLockedIntervals n f isAdm ps best).time = ps.length * (3 * n + 1) := by
  induction ps generalizing best with
  | nil => simp [scanLockedIntervals, TimeM.time_pure]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [scanLockedIntervals, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    ring

private lemma scanLockedIntervals_spec (n : ℕ) (f : ℝ → ℝ) (isAdm : ℝ → Prop)
    [DecidablePred isAdm] (ps : List (ℝ × ℝ)) (best : Option ℝ) :
    let res := (scanLockedIntervals n f isAdm ps best).ret
    (res = none ↔ best = none ∧ ∀ p ∈ ps, ¬ (p.1 < p.2 ∧ isAdm ((p.1 + p.2) / 2))) ∧
    (∀ v, res = some v →
      (∀ b, best = some b → v ≤ b) ∧
      (∀ p ∈ ps, p.1 < p.2 → isAdm ((p.1 + p.2) / 2) → v ≤ affineIntervalInf f p.1 p.2) ∧
      ((best = some v) ∨ ∃ p ∈ ps, p.1 < p.2 ∧ isAdm ((p.1 + p.2) / 2) ∧
        v = affineIntervalInf f p.1 p.2)) := by
  induction ps generalizing best with
  | nil =>
    simp only [scanLockedIntervals, TimeM.ret_pure, List.not_mem_nil, false_imp_iff,
      implies_true, and_true, false_and, exists_false, or_false]
    refine ⟨trivial, fun v hv =>
      ⟨fun b hb => by rw [hv] at hb; cases hb; exact le_rfl, trivial, hv⟩⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [scanLockedIntervals, TimeM.ret_bind]
    set nextBest :=
      if a < b ∧ isAdm ((a + b) / 2) then
        match best with
        | none => some (affineIntervalInf f a b)
        | some cur => some (min cur (affineIntervalInf f a b))
      else best
    have hrec := ih nextBest
    constructor
    · rw [hrec.1]
      simp only [List.mem_cons, forall_eq_or_imp]
      by_cases hcond : a < b ∧ isAdm ((a + b) / 2)
      · have hnb : nextBest ≠ none := by
          simp only [nextBest, hcond]
          cases best <;> simp
        simp [hcond, hnb]
      · have hnb : nextBest = best := by simp [nextBest, hcond]
        simp [hcond, hnb]
    · intro v hv
      obtain ⟨h1, h2, h3⟩ := hrec.2 v hv
      by_cases hcond : a < b ∧ isAdm ((a + b) / 2)
      · cases hbest : best with
        | none =>
          have hnb : nextBest = some (affineIntervalInf f a b) := by
            simp [nextBest, hcond, hbest]
          have hvle : v ≤ affineIntervalInf f a b := h1 _ hnb
          refine ⟨?_, ?_, ?_⟩
          · intro _ h; cases h
          · intro q hq hq1 hq2
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hvle
            · exact h2 q hq' hq1 hq2
          · rcases h3 with h3a | ⟨q, hq, hq1, hq2, hq3⟩
            · rw [hnb] at h3a; cases h3a
              exact Or.inr ⟨(a, b), List.mem_cons_self .., hcond.1, hcond.2, rfl⟩
            · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2, hq3⟩
        | some cur =>
          have hnb : nextBest = some (min cur (affineIntervalInf f a b)) := by
            simp [nextBest, hcond, hbest]
          have hvle : v ≤ min cur (affineIntervalInf f a b) := h1 _ hnb
          refine ⟨fun c hc => by cases hc; exact hvle.trans (min_le_left _ _), ?_, ?_⟩
          · intro q hq hq1 hq2
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hvle.trans (min_le_right _ _)
            · exact h2 q hq' hq1 hq2
          · rcases h3 with h3a | ⟨q, hq, hq1, hq2, hq3⟩
            · rw [hnb] at h3a; cases h3a
              rcases min_choice cur (affineIntervalInf f a b) with hm | hm
              · rw [hm]; exact Or.inl rfl
              · rw [hm]; exact Or.inr ⟨(a, b), List.mem_cons_self .., hcond.1, hcond.2, rfl⟩
            · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2, hq3⟩
      · have hnb : nextBest = best := by simp [nextBest, hcond]
        rw [hnb] at h1 h3
        refine ⟨h1, ?_, ?_⟩
        · intro q hq hq1 hq2
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd ⟨hq1, hq2⟩ hcond
          · exact h2 q hq' hq1 hq2
        · rcases h3 with h3a | ⟨q, hq, hq1, hq2, hq3⟩
          · exact Or.inl h3a
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2, hq3⟩

/-- **Section 4.1 `O(n²)` Algorithm (`paper.md:132–135`)** in `Cslib.Algorithms.Lean.TimeM ℕ`:
given `C^free O^locked S A^locked` with innermost feature `i₀`:
1. Checks injectivity of port offsets `Δ` (`n²` ticks).
2. Computes aggregate open-arc bounds `(L_j, U_j)` for all `j` (`n²` ticks).
3. Sorts the `4n + 4` critical angles in `[0, 2π]` (`(4n + 4)²` ticks).
4. Scans all adjacent open intervals `(a, b)`, testing admissibility at midpoint `(a + b) / 2` and
   computing the exact affine infimum `affineIntervalInf` (`≤ (4n + 4) * (3n + 1)` ticks).
Returns `none` iff no strictly crossing-free labeling exists, and `some v` where `v` is the exact
infimum of total leader length over all strictly crossing-free labelings. -/
noncomputable def solveLockedOrderFreeCandidates {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) : TimeM ℕ (Option ℝ) := by
  classical
  exact do
    TimeM.tick (n * n)
    if ¬ Function.Injective (lockedPortOffset inst ord ratios i₀) then
      pure none
    else
      TimeM.tick (n * n)
      let crit := lockedCriticalPoints inst ord ratios i₀
      TimeM.tick ((4 * n + 4) * (4 * n + 4))
      scanLockedIntervals n (lockedTotalLengthAt inst ord ratios i₀)
        (IsLockedAdmissible inst ord ratios i₀) (adjPairs crit) none

/-- **`O(n²)` running-time theorem for Section 4.1 (`paper.md:134`)**:
`solveLockedOrderFreeCandidates` terminates in at most `30 * n² + 48 * n + 20` elementary
operations. -/
theorem solveLockedOrderFreeCandidates_time_le {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ : Fin n) :
    (solveLockedOrderFreeCandidates inst ord ratios i₀).time ≤ 30 * n ^ 2 + 48 * n + 20 := by
  classical
  unfold solveLockedOrderFreeCandidates
  simp only [TimeM.time_bind, TimeM.time_tick]
  by_cases hinj : Function.Injective (lockedPortOffset inst ord ratios i₀)
  · simp only [hinj, not_true_eq_false, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
      scanLockedIntervals_time]
    have hlen : (adjPairs (lockedCriticalPoints inst ord ratios i₀)).length ≤ 4 * n + 4 :=
      (length_adjPairs_le _).trans (length_lockedCriticalPoints inst ord ratios i₀).le
    have hmul : (adjPairs (lockedCriticalPoints inst ord ratios i₀)).length * (3 * n + 1) ≤
        (4 * n + 4) * (3 * n + 1) := Nat.mul_le_mul_right _ hlen
    nlinarith
  · simp only [hinj, not_false_eq_true, ↓reduceIte, TimeM.time_pure]
    nlinarith

/-- **Exact correctness theorem for Section 4.1 (`paper.md:132–135`)**:
For `C^free O^locked S A^locked` with pairwise distinct feature radii and innermost feature `i₀`:
1. `(solveLockedOrderFreeCandidates ...).ret = none` iff no valid crossing-free labeling exists.
2. `(solveLockedOrderFreeCandidates ...).ret = some v` iff valid crossing-free labelings exist AND
   `v` is the exact infimum of `L.totalLength` over all valid crossing-free labelings `L`. -/
theorem solveLockedOrderFreeCandidates_correct {n : ℕ} {inst : OrbitalInstance n}
    {ord : Equiv.Perm (Fin n)} (hcand : inst.candMode = .free)
    (hord : inst.orderMode = .locked ord)
    {ratios : Fin n → ℝ} (h0 : ∀ j, 0 ≤ ratios j) (h1 : ∀ j, ratios j ≤ 1)
    (hanc : (inst.anchorMode = .nonUniformLocked ratios h0 h1) ∨
      (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1 ∧ ∀ j, ratios j = k))
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀) :
    let res := (solveLockedOrderFreeCandidates inst ord ratios i₀).ret
    (res = none ↔ ¬ ∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
    (∀ v : ℝ, res = some v →
      (∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
      (∀ L : RawLabeling inst, IsValidLabeling inst L → v ≤ L.totalLength) ∧
      (∀ ε > 0, ∃ L : RawLabeling inst, IsValidLabeling inst L ∧ L.totalLength < v + ε)) := by
  classical
  intro res
  have hadm_char := admissible_iff_in_open_arcs hcand hord h0 h1 hanc hdr hinn
  let crit := lockedCriticalPoints inst ord ratios i₀
  have hcrit_sort : crit.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hcrit_mem : ∀ x, x ∈ crit ↔
      x = 0 ∨ x = twoPi ∨ x = wrapAngle (inst.features i₀).angle ∨
      x = wrapAngle ((inst.features i₀).angle + Real.pi) ∨
      ∃ j : Fin n,
        x = wrapAngle (inst.features j).angle ∨
        x = wrapAngle ((inst.features j).angle - lockedPortOffset inst ord ratios i₀ j) ∨
        x = wrapAngle ((inst.features j).angle - lockedAdmissibleLow inst ord ratios i₀ j) ∨
        x = wrapAngle ((inst.features j).angle - lockedAdmissibleHigh inst ord ratios i₀ j) := by
    intro x
    unfold crit lockedCriticalPoints
    rw [List.mem_insertionSort]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_finRange, true_and]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rintro (rfl | rfl | rfl | rfl | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr h
  have h0_mem : (0 : ℝ) ∈ crit := (hcrit_mem 0).mpr (Or.inl rfl)
  have h2_mem : twoPi ∈ crit := (hcrit_mem twoPi).mpr (Or.inr (Or.inl rfl))
  have hcrit_bounds : ∀ x ∈ crit, 0 ≤ x ∧ x ≤ twoPi := by
    intro x hx
    rcases (hcrit_mem x).mp hx with rfl | rfl | rfl | rfl | ⟨j, h | h | h | h⟩
    · exact ⟨le_rfl, twoPi_pos.le⟩
    · exact ⟨twoPi_pos.le, le_rfl⟩
    · exact ⟨wrapAngle_nonneg _, (wrapAngle_lt_twoPi _).le⟩
    · exact ⟨wrapAngle_nonneg _, (wrapAngle_lt_twoPi _).le⟩
    · rw [h]; exact ⟨wrapAngle_nonneg _, (wrapAngle_lt_twoPi _).le⟩
    · rw [h]; exact ⟨wrapAngle_nonneg _, (wrapAngle_lt_twoPi _).le⟩
    · rw [h]; exact ⟨wrapAngle_nonneg _, (wrapAngle_lt_twoPi _).le⟩
    · rw [h]; exact ⟨wrapAngle_nonneg _, (wrapAngle_lt_twoPi _).le⟩
  have hadj_props :
      ∀ p ∈ adjPairs crit, 0 ≤ p.1 ∧ p.2 ≤ twoPi ∧ ∀ y ∈ crit, y ∉ Set.Ioo p.1 p.2 := by
    have haux : ∀ (xs : List ℝ), xs.Pairwise (· ≤ ·) → (∀ y ∈ xs, 0 ≤ y ∧ y ≤ twoPi) →
        ∀ p ∈ adjPairs xs, 0 ≤ p.1 ∧ p.2 ≤ twoPi ∧ ∀ y ∈ xs, y ∉ Set.Ioo p.1 p.2 := by
      intro xs
      induction xs with
      | nil => intro _ _ _ h; simp [adjPairs] at h
      | cons a t ih =>
        intro hpw hbnd
        cases t with
        | nil => intro _ h; simp [adjPairs] at h
        | cons b r =>
          intro p hp
          have hpw_t := (List.pairwise_cons.mp hpw).2
          have hbnd_t : ∀ y ∈ b :: r, 0 ≤ y ∧ y ≤ twoPi :=
            fun y hy => hbnd y (List.mem_cons_of_mem _ hy)
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨(hbnd a (List.mem_cons_self ..)).1,
              (hbnd b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2, fun y hy hyoo => ?_⟩
            rcases List.mem_cons.mp hy with hy_a | hy'
            · rw [hy_a] at hyoo; exact lt_irrefl a hyoo.1
            · rcases List.mem_cons.mp hy' with hy_b | hy''
              · rw [hy_b] at hyoo; exact lt_irrefl b hyoo.2
              · have hby := (List.pairwise_cons.mp hpw_t).1 y hy''
                linarith [hyoo.2]
          · obtain ⟨h1, h2, h3⟩ := ih hpw_t hbnd_t p hp'
            refine ⟨h1, h2, fun y hy hyoo => ?_⟩
            rcases List.mem_cons.mp hy with hy_a | hy'
            · have ha_le : a ≤ p.1 := by
                have hfst : ∀ {zs : List ℝ} {q : ℝ × ℝ}, q ∈ adjPairs zs → q.1 ∈ zs := by
                  intro zs; induction zs with
                  | nil => intro _ h; simp [adjPairs] at h
                  | cons z₁ zs' ihz =>
                    cases zs' with
                    | nil => intro _ h; simp [adjPairs] at h
                    | cons z₂ zs'' =>
                      intro q hq
                      rcases List.mem_cons.mp hq with rfl | hq'
                      · exact List.mem_cons_self ..
                      · exact List.mem_cons_of_mem _ (ihz hq')
                exact (List.pairwise_cons.mp hpw).1 p.1 (hfst hp')
              rw [hy_a] at hyoo
              linarith [hyoo.1]
            · exact h3 y hy' hyoo
    exact haux crit hcrit_sort hcrit_bounds
  have hint_const_adm : ∀ p ∈ adjPairs crit, p.1 < p.2 →
      (∀ x y : ℝ, x ∈ Set.Ioo p.1 p.2 → y ∈ Set.Ioo p.1 p.2 →
        (IsLockedAdmissible inst ord ratios i₀ x ↔ IsLockedAdmissible inst ord ratios i₀ y)) := by
    intro p hp hlt x y hx hy
    obtain ⟨hp0, hp2, hpav⟩ := hadj_props p hp
    have hconst_one : ∀ j : Fin n, j ≠ i₀ →
        ((lockedAdmissibleLow inst ord ratios i₀ j < ccwDist x (inst.features j).angle ∧
          ccwDist x (inst.features j).angle < lockedAdmissibleHigh inst ord ratios i₀ j) ↔
        (lockedAdmissibleLow inst ord ratios i₀ j < ccwDist y (inst.features j).angle ∧
          ccwDist y (inst.features j).angle < lockedAdmissibleHigh inst ord ratios i₀ j)) := by
      intro j _
      have hav_φ : wrapAngle (inst.features j).angle ∉ Set.Ioo p.1 p.2 :=
        hpav _ ((hcrit_mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inl rfl⟩)))))
      have hav_L : wrapAngle ((inst.features j).angle -
          lockedAdmissibleLow inst ord ratios i₀ j) ∉ Set.Ioo p.1 p.2 :=
        hpav _ ((hcrit_mem _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩)))))
      have hav_U : wrapAngle ((inst.features j).angle -
          lockedAdmissibleHigh inst ord ratios i₀ j) ∉ Set.Ioo p.1 p.2 :=
        hpav _ ((hcrit_mem _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inr (Or.inr (Or.inr rfl))⟩)))))
      obtain ⟨c₀, hc₀⟩ := ccwDist_affine_on_avoiding_Ioo hp0 hp2 hav_φ
      have hno_eq : ∀ (B : ℝ), 0 ≤ B → B ≤ twoPi →
          wrapAngle ((inst.features j).angle - B) ∉ Set.Ioo p.1 p.2 →
          ∀ ψ ∈ Set.Ioo p.1 p.2, ccwDist ψ (inst.features j).angle ≠ B := by
        intro B hB0 hB2 havB ψ hψ heq
        by_cases hBtop : B = twoPi
        · subst hBtop; linarith [ccwDist_lt_twoPi ψ (inst.features j).angle]
        · have hBlt : B < twoPi := lt_of_le_of_ne hB2 hBtop
          have h1 : wrapAngle ((inst.features j).angle - ψ) = wrapAngle B := by
            rw [← ccwDist_eq_wrapAngle, heq, wrapAngle_eq_self hB0 hBlt]
          rw [wrapAngle_eq_iff] at h1
          rcases h1 with ⟨k, hk⟩
          have hwrap : wrapAngle ψ = wrapAngle ((inst.features j).angle - B) := by
            rw [wrapAngle_eq_iff]; exact ⟨-k, by push_cast; linarith⟩
          have hself : wrapAngle ψ = ψ :=
            wrapAngle_eq_self (by linarith [hψ.1]) (by linarith [hψ.2])
          rw [hself] at hwrap
          exact havB (hwrap ▸ hψ)
      have hL0 : 0 ≤ lockedAdmissibleLow inst ord ratios i₀ j := by
        by_contra hltL; push Not at hltL
        linarith [((lockedAdmissibleLow_lt_iff inst ord ratios i₀ j 0).mp hltL).1]
      have hL2 : lockedAdmissibleLow inst ord ratios i₀ j ≤ twoPi := by
        by_contra hgtL; push Not at hgtL
        have := (lockedAdmissibleLow_lt_iff inst ord ratios i₀ j twoPi).mpr
          ⟨twoPi_pos, fun i _ _ _ => (lockedPortOffset_mem_Ico inst ord ratios i₀ i).2⟩
        linarith
      have hU0 : 0 ≤ lockedAdmissibleHigh inst ord ratios i₀ j := by
        by_contra hltU; push Not at hltU
        have := (lt_lockedAdmissibleHigh_iff inst ord ratios i₀ j 0).mpr
          ⟨twoPi_pos, fun i _ _ h =>
            lt_of_le_of_lt (lockedPortOffset_mem_Ico inst ord ratios i₀ j).1 h⟩
        linarith
      have hU2 : lockedAdmissibleHigh inst ord ratios i₀ j ≤ twoPi := by
        by_contra hgtU; push Not at hgtU
        linarith [((lt_lockedAdmissibleHigh_iff inst ord ratios i₀ j twoPi).mp hgtU).1]
      have hnoL := hno_eq _ hL0 hL2 hav_L
      have hnoU := hno_eq _ hU0 hU2 hav_U
      rw [hc₀ x hx, hc₀ y hy]
      have hsame_lt (B : ℝ) (hno : ∀ ψ ∈ Set.Ioo p.1 p.2, ccwDist ψ (inst.features j).angle ≠ B) :
          B < c₀ - x ↔ B < c₀ - y := by
        constructor <;> intro h <;> by_contra hle <;> push Not at hle
        · have hz : c₀ - B ∈ Set.Ioo p.1 p.2 := by
            rcases lt_or_ge x y with hxy | hyx
            · exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
            · exact ⟨by linarith [hy.1], by linarith [hx.2]⟩
          have := hno (c₀ - B) hz; rw [hc₀ _ hz] at this; exact this (by ring)
        · have hz : c₀ - B ∈ Set.Ioo p.1 p.2 := by
            rcases lt_or_ge x y with hxy | hyx
            · exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
            · exact ⟨by linarith [hy.1], by linarith [hx.2]⟩
          have := hno (c₀ - B) hz; rw [hc₀ _ hz] at this; exact this (by ring)
      have hsame_gt (B : ℝ) (hno : ∀ ψ ∈ Set.Ioo p.1 p.2, ccwDist ψ (inst.features j).angle ≠ B) :
          c₀ - x < B ↔ c₀ - y < B := by
        constructor <;> intro h <;> by_contra hle <;> push Not at hle
        · have hz : c₀ - B ∈ Set.Ioo p.1 p.2 := by
            rcases lt_or_ge x y with hxy | hyx
            · exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
            · exact ⟨by linarith [hy.1], by linarith [hx.2]⟩
          have := hno (c₀ - B) hz; rw [hc₀ _ hz] at this; exact this (by ring)
        · have hz : c₀ - B ∈ Set.Ioo p.1 p.2 := by
            rcases lt_or_ge x y with hxy | hyx
            · exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
            · exact ⟨by linarith [hy.1], by linarith [hx.2]⟩
          have := hno (c₀ - B) hz; rw [hc₀ _ hz] at this; exact this (by ring)
      exact and_congr (hsame_lt _ hnoL) (hsame_gt _ hnoU)
    rw [isLockedAdmissible_iff, isLockedAdmissible_iff]
    exact and_congr Iff.rfl (forall₂_congr hconst_one)
  have hint_affine : ∀ p ∈ adjPairs crit, p.1 < p.2 →
      ∃ m c : ℝ, ∀ ψ ∈ Set.Ioo p.1 p.2,
        lockedTotalLengthAt inst ord ratios i₀ ψ = m * ψ + c := by
    intro p hp hlt
    obtain ⟨hp0, hp2, hpav⟩ := hadj_props p hp
    have hav0a : wrapAngle (inst.features i₀).angle ∉ Set.Ioo p.1 p.2 :=
      hpav _ ((hcrit_mem _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hav0b : wrapAngle ((inst.features i₀).angle + Real.pi) ∉ Set.Ioo p.1 p.2 :=
      hpav _ ((hcrit_mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    obtain ⟨m₀, c₀, hm₀⟩ := arcDist_affine_on_Ioo hp0 hp2 hlt hav0a hav0b
    have hterm : ∀ j : Fin n, ∃ m c : ℝ, ∀ ψ ∈ Set.Ioo p.1 p.2,
        |lockedPortOffset inst ord ratios i₀ j - ccwDist ψ (inst.features j).angle| =
          m * ψ + c := by
      intro j
      have hΔm := lockedPortOffset_mem_Ico inst ord ratios i₀ j
      exact abs_sub_ccwDist_affine_on_Ioo hp0 hp2 hlt hΔm.1 hΔm.2
        (hpav _ ((hcrit_mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inl rfl⟩))))))
        (hpav _ ((hcrit_mem _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, Or.inr (Or.inl rfl)⟩))))))
    choose mj cj hmj using hterm
    refine ⟨(inst.features i₀).radius * m₀ +
        ∑ j ∈ Finset.univ.erase i₀, (inst.features j).radius * mj j,
      (inst.disk.radius - (inst.features i₀).radius + (inst.features i₀).radius * c₀) +
        ∑ j ∈ Finset.univ.erase i₀,
          (inst.disk.radius - (inst.features j).radius + (inst.features j).radius * cj j),
      fun ψ hψ => ?_⟩
    rw [lockedTotalLengthAt_eq, leaderLengthFn_eq, hm₀ ψ hψ]
    have hsum : ∑ j ∈ Finset.univ.erase i₀,
          leaderLengthFn (inst.features j)
            (|lockedPortOffset inst ord ratios i₀ j - ccwDist ψ (inst.features j).angle|) =
        (∑ j ∈ Finset.univ.erase i₀, (inst.features j).radius * mj j) * ψ +
        ∑ j ∈ Finset.univ.erase i₀,
          (inst.disk.radius - (inst.features j).radius + (inst.features j).radius * cj j) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [leaderLengthFn_eq, hmj j ψ hψ]
      ring
    rw [hsum]
    ring
  have hopen_adm : ∀ ψ₀ : ℝ, IsLockedAdmissible inst ord ratios i₀ ψ₀ →
      ∀ ε > 0, ∃ ψ' ∈ Set.Ico (0 : ℝ) twoPi, ψ' ∉ crit ∧
        IsLockedAdmissible inst ord ratios i₀ ψ' ∧
        lockedTotalLengthAt inst ord ratios i₀ ψ' <
          lockedTotalLengthAt inst ord ratios i₀ ψ₀ + ε := by
    intro ψ₀ hadm ε hε
    set w₀ := wrapAngle ψ₀
    have hadm_w : IsLockedAdmissible inst ord ratios i₀ w₀ := by
      rw [isLockedAdmissible_iff] at hadm ⊢
      rcases hadm with ⟨hinj, h⟩
      refine ⟨hinj, fun j hj => ?_⟩
      have hccw : ccwDist w₀ (inst.features j).angle = ccwDist ψ₀ (inst.features j).angle := by
        rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_right]
      rw [hccw]; exact h j hj
    have hf_w : lockedTotalLengthAt inst ord ratios i₀ w₀ =
        lockedTotalLengthAt inst ord ratios i₀ ψ₀ := by
      rw [lockedTotalLengthAt_eq, lockedTotalLengthAt_eq]
      have h0' : arcDist (inst.features i₀).angle w₀ = arcDist (inst.features i₀).angle ψ₀ := by
        rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
          cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_left,
          wrapAngle_sub_wrapAngle_right]
      rw [h0']
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hccw : ccwDist w₀ (inst.features j).angle = ccwDist ψ₀ (inst.features j).angle := by
        rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_right]
      rw [hccw]
    have hmargin : ∃ δ > 0, w₀ + δ < twoPi ∧
        (∀ j : Fin n, j ≠ i₀ →
          δ < ccwDist w₀ (inst.features j).angle - lockedAdmissibleLow inst ord ratios i₀ j) ∧
        (∑ j : Fin n, (inst.features j).radius) * δ < ε ∧
        ∀ y ∈ crit, y ≠ w₀ → w₀ < y → δ < y - w₀ := by
      let posSet : Finset ℝ :=
        insert (twoPi - w₀)
          (insert (ε / (∑ j : Fin n, (inst.features j).radius + 1))
            (((Finset.univ.erase i₀).image fun j =>
                ccwDist w₀ (inst.features j).angle - lockedAdmissibleLow inst ord ratios i₀ j) ∪
             (crit.toFinset.filter (fun y => w₀ < y)).image (fun y => y - w₀)))
      have hpos : ∀ t ∈ posSet, 0 < t := by
        intro t ht
        simp only [posSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, List.mem_toFinset] at ht
        rcases ht with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩
        · linarith [wrapAngle_lt_twoPi ψ₀]
        · exact div_pos hε (by
            have hnn : 0 ≤ ∑ j : Fin n, (inst.features j).radius :=
              Finset.sum_nonneg fun j _ => (inst.features j).radius_pos.le
            linarith)
        · linarith [((isLockedAdmissible_iff ..).mp hadm_w).2 j hj |>.1]
        · linarith
      obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image posSet id
        ⟨twoPi - w₀, Finset.mem_insert_self _ _⟩
      have hm_pos : 0 < m := hpos m hm_mem
      refine ⟨m / 2, by linarith, ?_, ?_, ?_, ?_⟩
      · have hle : m ≤ twoPi - w₀ := hm_min _ (Finset.mem_insert_self _ _)
        linarith
      · intro j hj
        have hle : m ≤ ccwDist w₀ (inst.features j).angle -
            lockedAdmissibleLow inst ord ratios i₀ j :=
          hm_min _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))))
        linarith
      · have hle : m ≤ ε / (∑ j : Fin n, (inst.features j).radius + 1) :=
          hm_min _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hsum_nn : 0 ≤ ∑ j : Fin n, (inst.features j).radius :=
          Finset.sum_nonneg fun j _ => (inst.features j).radius_pos.le
        have hden_pos : 0 < ∑ j : Fin n, (inst.features j).radius + 1 := by linarith
        have h1 : (∑ j : Fin n, (inst.features j).radius + 1) * m ≤ ε :=
          (le_div_iff₀' hden_pos).mp hle
        nlinarith
      · intro y hy _ hwy
        have hle : m ≤ y - w₀ :=
          hm_min _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hwy⟩)))))
        linarith
    rcases hmargin with ⟨δ, hδ0, hδ_lt, hδ_low, hδ_eps, hδ_crit⟩
    refine ⟨w₀ + δ, ⟨by linarith [wrapAngle_nonneg ψ₀], hδ_lt⟩, ?_, ?_, ?_⟩
    · intro hmem
      have hlt : w₀ < w₀ + δ := by linarith
      linarith [hδ_crit (w₀ + δ) hmem hlt.ne' hlt]
    · rw [isLockedAdmissible_iff] at hadm_w ⊢
      refine ⟨hadm_w.1, fun j hj => ?_⟩
      have hL_nn : 0 ≤ lockedAdmissibleLow inst ord ratios i₀ j := by
        by_contra hlt; push Not at hlt
        have := ((lockedAdmissibleLow_lt_iff inst ord ratios i₀ j 0).mp hlt).1
        linarith
      have hu_sub : ccwDist (w₀ + δ) (inst.features j).angle =
          ccwDist w₀ (inst.features j).angle - δ := by
        have h1 : δ < ccwDist w₀ (inst.features j).angle := by linarith [hδ_low j hj]
        have hwrap : ccwDist (w₀ + δ) (inst.features j).angle =
            wrapAngle (ccwDist w₀ (inst.features j).angle - δ) := by
          rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_left]
          ring_nf
        rw [hwrap, wrapAngle_eq_self (by linarith)
          (by linarith [ccwDist_lt_twoPi w₀ (inst.features j).angle])]
      rw [hu_sub]
      exact ⟨by linarith [hδ_low j hj], by linarith [(hadm_w.2 j hj).2]⟩
    · rw [← hf_w, lockedTotalLengthAt_eq, lockedTotalLengthAt_eq]
      have h0_diff :
          leaderLengthFn (inst.features i₀) (arcDist (inst.features i₀).angle (w₀ + δ)) -
          leaderLengthFn (inst.features i₀) (arcDist (inst.features i₀).angle w₀) ≤
          (inst.features i₀).radius * δ := by
        rw [leaderLengthFn_eq, leaderLengthFn_eq]
        have htri : arcDist (inst.features i₀).angle (w₀ + δ) ≤
            arcDist (inst.features i₀).angle w₀ + arcDist w₀ (w₀ + δ) :=
          arcDist_triangle _ _ _
        have hstep : arcDist w₀ (w₀ + δ) ≤ δ :=
          arcDist_le_of_add hδ0.le (Or.inl rfl)
        nlinarith [(inst.features i₀).radius_pos]
      have hj_diff : ∀ j ∈ Finset.univ.erase i₀,
          leaderLengthFn (inst.features j)
            (|lockedPortOffset inst ord ratios i₀ j - ccwDist (w₀ + δ) (inst.features j).angle|) -
          leaderLengthFn (inst.features j)
            (|lockedPortOffset inst ord ratios i₀ j - ccwDist w₀ (inst.features j).angle|) ≤
          (inst.features j).radius * δ := by
        intro j hj
        have hjne := (Finset.mem_erase.mp hj).1
        have hL_nn : 0 ≤ lockedAdmissibleLow inst ord ratios i₀ j := by
          by_contra hlt; push Not at hlt
          linarith [((lockedAdmissibleLow_lt_iff inst ord ratios i₀ j 0).mp hlt).1]
        have hu_sub : ccwDist (w₀ + δ) (inst.features j).angle =
            ccwDist w₀ (inst.features j).angle - δ := by
          have h1 : δ < ccwDist w₀ (inst.features j).angle := by linarith [hδ_low j hjne]
          have hwrap : ccwDist (w₀ + δ) (inst.features j).angle =
              wrapAngle (ccwDist w₀ (inst.features j).angle - δ) := by
            rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_sub_wrapAngle_left]
            ring_nf
          rw [hwrap, wrapAngle_eq_self (by linarith)
            (by linarith [ccwDist_lt_twoPi w₀ (inst.features j).angle])]
        rw [leaderLengthFn_eq, leaderLengthFn_eq, hu_sub]
        have habs : |lockedPortOffset inst ord ratios i₀ j -
              (ccwDist w₀ (inst.features j).angle - δ)| ≤
            |lockedPortOffset inst ord ratios i₀ j - ccwDist w₀ (inst.features j).angle| + δ := by
          have := abs_add_le
            (lockedPortOffset inst ord ratios i₀ j - ccwDist w₀ (inst.features j).angle) δ
          rw [abs_of_pos hδ0] at this
          simpa [sub_sub, add_comm, add_left_comm, sub_eq_add_neg] using this
        nlinarith [(inst.features j).radius_pos]
      have hsum_diff :
          (∑ j ∈ Finset.univ.erase i₀,
            leaderLengthFn (inst.features j)
              (|lockedPortOffset inst ord ratios i₀ j -
                ccwDist (w₀ + δ) (inst.features j).angle|)) -
          (∑ j ∈ Finset.univ.erase i₀,
            leaderLengthFn (inst.features j)
              (|lockedPortOffset inst ord ratios i₀ j -
                ccwDist w₀ (inst.features j).angle|)) ≤
          (∑ j ∈ Finset.univ.erase i₀, (inst.features j).radius) * δ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        exact Finset.sum_le_sum hj_diff
      have htot_r :
          (inst.features i₀).radius + ∑ j ∈ Finset.univ.erase i₀, (inst.features j).radius =
          ∑ j : Fin n, (inst.features j).radius :=
        Finset.add_sum_erase Finset.univ (fun j : Fin n => (inst.features j).radius)
          (Finset.mem_univ i₀)
      linarith [h0_diff, hsum_diff, hδ_eps, show
        (inst.features i₀).radius * δ +
          (∑ j ∈ Finset.univ.erase i₀, (inst.features j).radius) * δ =
        (∑ j : Fin n, (inst.features j).radius) * δ by rw [← add_mul, htot_r]]
  unfold res solveLockedOrderFreeCandidates
  simp only [TimeM.ret_bind]
  by_cases hinj : Function.Injective (lockedPortOffset inst ord ratios i₀)
  · simp only [hinj, not_true_eq_false, ↓reduceIte, TimeM.ret_bind]
    have hsc := scanLockedIntervals_spec n (lockedTotalLengthAt inst ord ratios i₀)
      (IsLockedAdmissible inst ord ratios i₀) (adjPairs crit) none
    constructor
    · rw [hsc.1]
      simp only [true_and]
      constructor
      · rintro hno ⟨L, hval⟩
        have hadm := (hadm_char.2.2 L hval).1
        obtain ⟨ψ', hψ'_Ico, hψ'_not, hψ'_adm, _⟩ := hopen_adm (L.portAngle i₀) hadm 1 one_pos
        obtain ⟨p, hp_mem, hψ'_oo, _⟩ :=
          exists_adjPair_mem_Ioo hcrit_sort h0_mem h2_mem hψ'_Ico.1 hψ'_Ico.2 hψ'_not
        have hlt : p.1 < p.2 := lt_trans hψ'_oo.1 hψ'_oo.2
        have hmid_oo : (p.1 + p.2) / 2 ∈ Set.Ioo p.1 p.2 := ⟨by linarith, by linarith⟩
        have hmid_adm := (hint_const_adm p hp_mem hlt ψ' _ hψ'_oo hmid_oo).mp hψ'_adm
        exact hno p hp_mem ⟨hlt, hmid_adm⟩
      · intro hno p hp ⟨hlt, hmid_adm⟩
        exact hno ⟨lockedLabelingAt inst ord ratios h0 h1 i₀ ((p.1 + p.2) / 2),
          (hadm_char.1 _).mpr hmid_adm⟩
    · intro v hv
      obtain ⟨_, hle_all, hex⟩ := hsc.2 v hv
      rcases hex with hnone | ⟨pOpt, hpOpt_mem, hpOpt_lt, hpOpt_adm, hpOpt_eq⟩
      · cases hnone
      refine ⟨⟨lockedLabelingAt inst ord ratios h0 h1 i₀ ((pOpt.1 + pOpt.2) / 2),
          (hadm_char.1 _).mpr hpOpt_adm⟩, ?_, ?_⟩
      · intro L hval
        obtain ⟨hadm_L, hF_le⟩ := hadm_char.2.2 L hval
        suffices h : v ≤ lockedTotalLengthAt inst ord ratios i₀ (L.portAngle i₀) from
          h.trans hF_le
        by_contra hgt; push Not at hgt
        set ε := v - lockedTotalLengthAt inst ord ratios i₀ (L.portAngle i₀)
        have hε : 0 < ε := by linarith
        obtain ⟨ψ', hψ'_Ico, hψ'_not, hψ'_adm, hψ'_lt⟩ := hopen_adm (L.portAngle i₀) hadm_L ε hε
        obtain ⟨p, hp_mem, hψ'_oo, _⟩ :=
          exists_adjPair_mem_Ioo hcrit_sort h0_mem h2_mem hψ'_Ico.1 hψ'_Ico.2 hψ'_not
        have hlt : p.1 < p.2 := lt_trans hψ'_oo.1 hψ'_oo.2
        have hmid_oo : (p.1 + p.2) / 2 ∈ Set.Ioo p.1 p.2 := ⟨by linarith, by linarith⟩
        have hmid_adm := (hint_const_adm p hp_mem hlt ψ' _ hψ'_oo hmid_oo).mp hψ'_adm
        obtain ⟨m, c, haff⟩ := hint_affine p hp_mem hlt
        have h1 := hle_all p hp_mem hlt hmid_adm
        have h2 := (affineIntervalInf_spec hlt haff).1 ψ' hψ'_oo
        linarith
      · intro ε hε
        obtain ⟨m, c, haff⟩ := hint_affine pOpt hpOpt_mem hpOpt_lt
        obtain ⟨x, hx_oo, hx_lt⟩ := (affineIntervalInf_spec hpOpt_lt haff).2 ε hε
        have hmid_oo : (pOpt.1 + pOpt.2) / 2 ∈ Set.Ioo pOpt.1 pOpt.2 := ⟨by linarith, by linarith⟩
        have hx_adm := (hint_const_adm pOpt hpOpt_mem hpOpt_lt _ x hmid_oo hx_oo).mp hpOpt_adm
        refine ⟨lockedLabelingAt inst ord ratios h0 h1 i₀ x, (hadm_char.1 x).mpr hx_adm, ?_⟩
        rw [hadm_char.2.1 x hx_adm, hpOpt_eq]
        exact hx_lt
  · simp only [hinj, not_false_eq_true, ↓reduceIte, TimeM.ret_pure]
    refine ⟨⟨fun _ ⟨L, hval⟩ => hinj ((isLockedAdmissible_iff ..).mp (hadm_char.2.2 L hval).1).1,
      fun _ => trivial⟩, fun _ h => by cases h⟩

/-- **Section 4.1 extension to `C^free O^locked S_≡ A_≡^free` (`paper.md:135`)**:
By Observation 3.1 (`observation_3_1_free`), fixing the uniform anchor ratio to `0` preserves
feasibility and exact infimum of leader length, so `solveLockedOrderFreeCandidates` also solves
`C^free O^locked S_≡ A_≡^free` in `O(n²)` time. -/
theorem solveLockedOrderFreeCandidates_uniformFree {n : ℕ} {inst : OrbitalInstance n}
    {ord : Equiv.Perm (Fin n)} (hcand : inst.candMode = .free)
    (hord : inst.orderMode = .locked ord) (hsz : inst.sizeMode = .uniform)
    (hanc : inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst) {i₀ : Fin n} (hinn : IsInnermost inst i₀) :
    let inst0 : OrbitalInstance n :=
      { inst with anchorMode := .uniformLocked 0 le_rfl zero_le_one }
    let res := (solveLockedOrderFreeCandidates inst0 ord (fun _ => 0) i₀).ret
    (solveLockedOrderFreeCandidates inst0 ord (fun _ => 0) i₀).time ≤ 30 * n ^ 2 + 48 * n + 20 ∧
    (res = none ↔ ¬ ∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
    (∀ v : ℝ, res = some v →
      (∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
      (∀ L : RawLabeling inst, IsValidLabeling inst L → v ≤ L.totalLength) ∧
      (∀ ε > 0, ∃ L : RawLabeling inst, IsValidLabeling inst L ∧ L.totalLength < v + ε)) := by
  rcases inst with ⟨D, feats, hsum, cm, om, sm, hsc, am⟩
  dsimp only at hcand hord hsz hanc
  subst hcand; subst hord; subst hsz; subst hanc
  let inst : OrbitalInstance n :=
    ⟨D, feats, hsum, .free, .locked ord, .uniform, hsc, .uniformFree⟩
  let inst0 : OrbitalInstance n :=
    { inst with anchorMode := .uniformLocked 0 le_rfl zero_le_one }
  have hdr0 : DistinctRadii inst0 := (distinctRadii_iff inst0).mpr ((distinctRadii_iff inst).mp hdr)
  have hinn0 : IsInnermost inst0 i₀ :=
    (isInnermost_iff inst0 i₀).mpr ((isInnermost_iff inst i₀).mp hinn)
  have hcor0 := solveLockedOrderFreeCandidates_correct (inst := inst0) (ord := ord)
    rfl rfl (ratios := fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    (Or.inr ⟨0, le_rfl, zero_le_one, rfl, fun _ => rfl⟩) hdr0 hinn0
  have hbi := observation_3_1_free D feats hsum (hsc rfl) .free (.locked ord) le_rfl zero_le_one
  refine ⟨solveLockedOrderFreeCandidates_time_le inst0 ord (fun _ => 0) i₀, ?_, ?_⟩
  · rw [hcor0.1]
    constructor
    · rintro hno ⟨L, hval⟩
      obtain ⟨L0, hval0, _⟩ := hbi.1 L hval
      exact hno ⟨L0, hval0⟩
    · rintro hno ⟨L0, hval0⟩
      obtain ⟨L, hval, _⟩ := hbi.2 L0 hval0
      exact hno ⟨L, hval⟩
  · intro v hv
    obtain ⟨⟨L0, hval0⟩, hlb0, heps0⟩ := hcor0.2 v hv
    obtain ⟨L_ex, hval_ex, _⟩ := hbi.2 L0 hval0
    refine ⟨⟨L_ex, hval_ex⟩, fun L hval => ?_, fun ε hε => ?_⟩
    · obtain ⟨L0', hval0', hlen', _⟩ := hbi.1 L hval
      rw [← hlen']
      exact hlb0 L0' hval0'
    · obtain ⟨L0', hval0', hlt'⟩ := heps0 ε hε
      obtain ⟨L', hval', hlen', _⟩ := hbi.2 L0' hval0'
      exact ⟨L', hval', by linarith⟩

end Papers.arxiv_2403_19052
