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

public import Papers.arxiv_2403_19052.UniformPorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Free Candidates — Observations 4.1–4.3 & Lemma 4.4

Formalization of Observations 4.1, 4.2, 4.3 and Lemma 4.4 of
*Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`, Section 4 & Section 4.1).

## Main definitions

* `Papers.arxiv_2403_19052.avoidingDir`: the unique leader direction avoiding the innermost
  feature's radial segment at angle `ψ₀`.
* `Papers.arxiv_2403_19052.lockedPortOffset`: fixed angular offset from the innermost feature's
  port to feature `j`'s port under locked order and locked port ratios.

## Main results

* `Papers.arxiv_2403_19052.observation_4_1`: `leaderLengthFn p θ` is affine-linear in `θ`.
* `Papers.arxiv_2403_19052.observation_4_2`: flipping the innermost feature's leader direction
  between CW and CCW preserves crossing-freeness and COSA validity.
* `Papers.arxiv_2403_19052.observation_4_3`: the innermost leader's port angle uniquely
  determines the avoiding direction (and orbital angle `|ccwDist ψ₀ ψ - ccwDist ψ₀ φ|`) of every
  other feature's leader.
* `Papers.arxiv_2403_19052.lemma_4_4`: in `C^free O^locked S A^locked`, the innermost feature's
  port determines all other label placements, ports, leader traces, orbital angles, and lengths.
-/

public section

namespace Papers.arxiv_2403_19052

/-! ### Observation 4.1: Affine Linearity of `g(p, θ)` -/

/-- **Observation 4.1 (`paper.md:109`)**:
The leader length function `g(p, θ) = C / (2π) - r_p + r_p * θ` is affine-linear in `θ` with
slope `p.radius`. -/
theorem observation_4_1 {D : Disk} (p : Feature D) :
    (∀ θ₁ δ : ℝ, leaderLengthFn p (θ₁ + δ) - leaderLengthFn p θ₁ = p.radius * δ) ∧
    (∀ t θ₁ θ₂ : ℝ,
      leaderLengthFn p ((1 - t) * θ₁ + t * θ₂) =
        (1 - t) * leaderLengthFn p θ₁ + t * leaderLengthFn p θ₂) := by
  constructor
  · intro θ₁ δ; rw [leaderLengthFn_eq, leaderLengthFn_eq]; ring
  · intro t θ₁ θ₂; rw [leaderLengthFn_eq, leaderLengthFn_eq, leaderLengthFn_eq]; ring

/-! ### Observation 4.2: Innermost Feature Can Use CW or CCW Leader -/

/-- **Observation 4.2 (`paper.md:114`)**:
In any crossing-free labeling, replacing the orbital direction of the strictly innermost feature
`i₀` by any direction `d ∈ {ccw, cw}` (keeping the same port and all other labels/leaders fixed)
preserves COSA validity and strict Euclidean crossing-freeness. -/
theorem observation_4_2 {n : ℕ} {inst : OrbitalInstance n} {i₀ : Fin n}
    (hinn : IsInnermost inst i₀) (L : RawLabeling inst) (hval : IsValidLabeling inst L)
    (d : Direction) :
    let L' : RawLabeling inst :=
      { L with dirs := fun j => if j = i₀ then d else L.dirs j }
    IsValidLabeling inst L' ∧ ∀ j, L'.portAngle j = L.portAngle j := by
  intro L'
  rw [isInnermost_iff] at hinn
  rw [isValidLabeling_iff, RawLabeling.isCrossingFree_iff] at hval
  have hport : ∀ j, L'.portAngle j = L.portAngle j := by
    intro j
    rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq,
      RawLabeling.labelStartAngle_eq]
  have hcosa : L'.SatisfiesCOSA := by
    have h := (RawLabeling.satisfiesCOSA_iff L).mp hval.1
    rw [RawLabeling.satisfiesCOSA_iff]
    refine ⟨?_, h.2.1, h.2.2⟩
    cases hcm : inst.candMode with
    | free => trivial
    | locked C =>
      intro j
      have hc := h.1; rw [hcm] at hc
      rw [hport j]; exact hc j
  refine ⟨(isValidLabeling_iff _ _).mpr ⟨hcosa, (RawLabeling.isCrossingFree_iff _).mpr ?_⟩, hport⟩
  intro i j hij
  by_cases hi : i = i₀
  · subst hi
    have hlt : (inst.features i).radius < (inst.features j).radius := hinn j hij.symm
    have hdisj := hval.2 i j hij
    rw [disjoint_leaderTrace_iff_of_ne_radius hlt.ne] at hdisj ⊢
    have hj_lead : L'.leader j = L.leader j := by
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport j]
      simp [L', hij.symm]
    refine ⟨by simpa only [RawLabeling.leader_portAngle, hport] using hdisj.1,
      fun h => absurd h (not_lt.mpr hlt.le), ?_⟩
    simpa only [hj_lead, RawLabeling.leader_portAngle, hport] using hdisj.2.2
  · by_cases hj : j = i₀
    · subst hj
      have hlt : (inst.features j).radius < (inst.features i).radius := hinn i hij
      have hdisj := hval.2 i j hij
      rw [disjoint_leaderTrace_iff_of_ne_radius hlt.ne'] at hdisj ⊢
      have hi_lead : L'.leader i = L.leader i := by
        rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport i]
        simp [L', hi]
      refine ⟨by simpa only [RawLabeling.leader_portAngle, hport] using hdisj.1, ?_,
        fun h => absurd h (not_lt.mpr hlt.le)⟩
      simpa only [hi_lead, RawLabeling.leader_portAngle, hport] using hdisj.2.1
    · have hi_lead : L'.leader i = L.leader i := by
        rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport i]; simp [L', hi]
      have hj_lead : L'.leader j = L.leader j := by
        rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport j]; simp [L', hj]
      rw [hi_lead, hj_lead]
      exact hval.2 i j hij

/-! ### Observation 4.3: Innermost Leader Determines CW/CCW of Every Other Leader -/

/-- Given the cut angle `ψ₀` (port of the innermost feature), the unique direction from angle `φ`
to angle `ψ` avoiding `ψ₀` (when `φ, ψ ≢ ψ₀ mod 2π`). -/
noncomputable def avoidingDir (ψ₀ φ ψ : ℝ) : Direction :=
  if ccwDist ψ₀ φ ≤ ccwDist ψ₀ ψ then .ccw else .cw

/-- Equation lemma for `avoidingDir` when `ccwDist ψ₀ φ ≤ ccwDist ψ₀ ψ`. -/
theorem avoidingDir_eq_ccw {ψ₀ φ ψ : ℝ} (h : ccwDist ψ₀ φ ≤ ccwDist ψ₀ ψ) :
    avoidingDir ψ₀ φ ψ = .ccw := by
  simp [avoidingDir, h]

/-- Equation lemma for `avoidingDir` when `ccwDist ψ₀ ψ < ccwDist ψ₀ φ`. -/
theorem avoidingDir_eq_cw {ψ₀ φ ψ : ℝ} (h : ccwDist ψ₀ ψ < ccwDist ψ₀ φ) :
    avoidingDir ψ₀ φ ψ = .cw := by
  simp [avoidingDir, not_le.mpr h]

/-- Exact orbital angle formula for `avoidingDir ψ₀ φ ψ`: when `φ, ψ ≢ ψ₀ (mod 2π)`, it equals
`|ccwDist ψ₀ ψ - ccwDist ψ₀ φ|`. -/
theorem directedAngle_avoidingDir {ψ₀ φ ψ : ℝ}
    (hφ : wrapAngle φ ≠ wrapAngle ψ₀) (hψ : wrapAngle ψ ≠ wrapAngle ψ₀) :
    directedAngle (avoidingDir ψ₀ φ ψ) φ ψ = |ccwDist ψ₀ ψ - ccwDist ψ₀ φ| := by
  have hφ0 : 0 < ccwDist ψ₀ φ := lt_of_le_of_ne (ccwDist_nonneg _ _)
    (Ne.symm fun h => hφ ((ccwDist_eq_zero_iff _ _).mp h).symm)
  have hψ0 : 0 < ccwDist ψ₀ ψ := lt_of_le_of_ne (ccwDist_nonneg _ _)
    (Ne.symm fun h => hψ ((ccwDist_eq_zero_iff _ _).mp h).symm)
  have hφ1 := ccwDist_lt_twoPi ψ₀ φ
  have hψ1 := ccwDist_lt_twoPi ψ₀ ψ
  unfold avoidingDir
  split_ifs with hle
  · rw [directedAngle_ccw, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hwrap : ccwDist φ ψ = wrapAngle (ccwDist ψ₀ ψ - ccwDist ψ₀ φ) := by
      rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
        wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
      ring_nf
    rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
  · push Not at hle
    rw [directedAngle_cw, abs_of_neg (sub_neg.mpr hle), neg_sub]
    have hwrap : cwDist φ ψ = wrapAngle (ccwDist ψ₀ φ - ccwDist ψ₀ ψ) := by
      rw [cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
        wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
      ring_nf
    rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]

/-- Characterization of when `ψ₀` lies on the directed arc from `φ` to `ψ` (for `φ, ψ ≢ ψ₀`). -/
theorem not_onArc_cut_iff {ψ₀ φ ψ : ℝ} {dir : Direction}
    (hφ : wrapAngle φ ≠ wrapAngle ψ₀) (hψ : wrapAngle ψ ≠ wrapAngle ψ₀) :
    ¬ onArc dir φ (directedAngle dir φ ψ) ψ₀ ↔
      (dir = .ccw ∧ ccwDist ψ₀ φ ≤ ccwDist ψ₀ ψ) ∨
      (dir = .cw ∧ ccwDist ψ₀ ψ ≤ ccwDist ψ₀ φ) := by
  have hφ0 : 0 < ccwDist ψ₀ φ := lt_of_le_of_ne (ccwDist_nonneg _ _)
    (Ne.symm fun h => hφ ((ccwDist_eq_zero_iff _ _).mp h).symm)
  have hψ0 : 0 < ccwDist ψ₀ ψ := lt_of_le_of_ne (ccwDist_nonneg _ _)
    (Ne.symm fun h => hψ ((ccwDist_eq_zero_iff _ _).mp h).symm)
  have hφ1 := ccwDist_lt_twoPi ψ₀ φ
  have hψ1 := ccwDist_lt_twoPi ψ₀ ψ
  have hccw_cut : ccwDist φ ψ₀ = twoPi - ccwDist ψ₀ φ := by
    have hsum := ccwDist_add_cwDist hφ.symm
    rw [cwDist_eq_ccwDist_swap] at hsum
    linarith
  have hcw_cut : cwDist φ ψ₀ = ccwDist ψ₀ φ := cwDist_eq_ccwDist_swap φ ψ₀
  rw [onArc_iff]
  cases dir
  · simp only [directedAngle_ccw, reduceCtorEq, true_and, false_and, or_false, not_le, hccw_cut]
    by_cases hle : ccwDist ψ₀ φ ≤ ccwDist ψ₀ ψ
    · have heq : ccwDist φ ψ = ccwDist ψ₀ ψ - ccwDist ψ₀ φ := by
        have hwrap : ccwDist φ ψ = wrapAngle (ccwDist ψ₀ ψ - ccwDist ψ₀ φ) := by
          rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
          ring_nf
        rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
      rw [heq]
      exact ⟨fun _ => hle, fun _ => by linarith⟩
    · push Not at hle
      have heq : ccwDist φ ψ = twoPi + ccwDist ψ₀ ψ - ccwDist ψ₀ φ := by
        have hwrap : ccwDist φ ψ = wrapAngle (twoPi + ccwDist ψ₀ ψ - ccwDist ψ₀ φ) := by
          rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            show twoPi + wrapAngle (ψ - ψ₀) - wrapAngle (φ - ψ₀) =
              (wrapAngle (ψ - ψ₀) - wrapAngle (φ - ψ₀)) + twoPi by ring,
            wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
          ring_nf
        rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
      rw [heq]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
  · simp only [directedAngle_cw, reduceCtorEq, false_and, true_and, false_or, not_le, hcw_cut]
    by_cases hle : ccwDist ψ₀ ψ ≤ ccwDist ψ₀ φ
    · have heq : cwDist φ ψ = ccwDist ψ₀ φ - ccwDist ψ₀ ψ := by
        have hwrap : cwDist φ ψ = wrapAngle (ccwDist ψ₀ φ - ccwDist ψ₀ ψ) := by
          rw [cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
          ring_nf
        rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
      rw [heq]
      exact ⟨fun _ => hle, fun _ => by linarith⟩
    · push Not at hle
      have heq : cwDist φ ψ = twoPi + ccwDist ψ₀ φ - ccwDist ψ₀ ψ := by
        have hwrap : cwDist φ ψ = wrapAngle (twoPi + ccwDist ψ₀ φ - ccwDist ψ₀ ψ) := by
          rw [cwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
            show twoPi + wrapAngle (φ - ψ₀) - wrapAngle (ψ - ψ₀) =
              (wrapAngle (φ - ψ₀) - wrapAngle (ψ - ψ₀)) + twoPi by ring,
            wrapAngle_add_twoPi, wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
          ring_nf
        rw [hwrap, wrapAngle_eq_self (by linarith) (by linarith)]
      rw [heq]
      exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Observation 4.3 (`paper.md:117`)**:
Let `p₀` be strictly inner to `p` (`p₀.radius < p.radius`) with leader `γ₀` at port angle `ψ₀`.
For any other port angle `ψ ≢ ψ₀ (mod 2π)`:
1. If `p.angle ≡ ψ₀ (mod 2π)`, no leader from `p` to `ψ` avoids `γ₀.trace`.
2. If `p.angle ≢ ψ₀ (mod 2π)`, then `⟨ψ, avoidingDir ψ₀ p.angle ψ⟩` avoids `γ₀.trace`, has
   orbital angle `|ccwDist ψ₀ ψ - ccwDist ψ₀ p.angle|`, and ANY leader `γ` from `p` to `ψ`
   avoiding `γ₀.trace` has the exact same Euclidean trace, orbital angle, and length (and the
   exact same direction whenever `p.angle ≢ ψ (mod 2π)`). -/
theorem observation_4_3 {D : Disk} {p₀ p : Feature D} (hr : p₀.radius < p.radius)
    (γ₀ : Leader p₀) {ψ : ℝ} (hψ : wrapAngle ψ ≠ wrapAngle γ₀.portAngle) :
    (wrapAngle p.angle = wrapAngle γ₀.portAngle →
      ∀ d : Direction, ¬ Disjoint γ₀.trace (⟨ψ, d⟩ : Leader p).trace) ∧
    (wrapAngle p.angle ≠ wrapAngle γ₀.portAngle →
      let γ_av : Leader p := ⟨ψ, avoidingDir γ₀.portAngle p.angle ψ⟩
      Disjoint γ₀.trace γ_av.trace ∧
      γ_av.orbitalAngle = |ccwDist γ₀.portAngle ψ - ccwDist γ₀.portAngle p.angle| ∧
      ∀ d : Direction, Disjoint γ₀.trace (⟨ψ, d⟩ : Leader p).trace →
        (⟨ψ, d⟩ : Leader p).orbitalAngle = γ_av.orbitalAngle ∧
        (⟨ψ, d⟩ : Leader p).length = γ_av.length ∧
        (⟨ψ, d⟩ : Leader p).trace = γ_av.trace ∧
        (wrapAngle p.angle ≠ wrapAngle ψ → d = γ_av.dir)) := by
  constructor
  · intro heq d hdisj
    rw [disjoint_leaderTrace_iff_of_ne_radius hr.ne] at hdisj
    apply hdisj.2.2 hr
    rw [Leader.orbitalAngle_eq]
    exact onArc_of_wrapAngle_eq heq (onArc_start (directedAngle_nonneg d p.angle ψ))
  · intro hφ γ_av
    have horb : γ_av.orbitalAngle =
        |ccwDist γ₀.portAngle ψ - ccwDist γ₀.portAngle p.angle| := by
      rw [Leader.orbitalAngle_eq]
      exact directedAngle_avoidingDir hφ hψ
    have hdisj_av : Disjoint γ₀.trace γ_av.trace := by
      rw [disjoint_leaderTrace_iff_of_ne_radius hr.ne]
      refine ⟨hψ.symm, fun h => absurd h (not_lt.mpr hr.le), fun _ => ?_⟩
      rw [Leader.orbitalAngle_eq, not_onArc_cut_iff hφ hψ]
      dsimp only [γ_av]
      unfold avoidingDir
      split_ifs with hle
      · exact Or.inl ⟨rfl, hle⟩
      · exact Or.inr ⟨rfl, le_of_not_ge hle⟩
    refine ⟨hdisj_av, horb, ?_⟩
    intro d hdisj
    rw [disjoint_leaderTrace_iff_of_ne_radius hr.ne] at hdisj
    have hnot := (not_onArc_cut_iff hφ hψ).mp (by
      simpa only [Leader.orbitalAngle_eq] using hdisj.2.2 hr)
    have hcase : d = γ_av.dir ∨ wrapAngle p.angle = wrapAngle ψ := by
      rcases hnot with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
      · left; dsimp only [γ_av]; exact (avoidingDir_eq_ccw hle).symm
      · by_cases hlt : ccwDist γ₀.portAngle ψ < ccwDist γ₀.portAngle p.angle
        · left; dsimp only [γ_av]; exact (avoidingDir_eq_cw hlt).symm
        · right
          have heq : ccwDist γ₀.portAngle p.angle = ccwDist γ₀.portAngle ψ :=
            le_antisymm (le_of_not_gt hlt) hle
          rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, wrapAngle_eq_iff] at heq
          rcases heq with ⟨k, hk⟩
          rw [wrapAngle_eq_iff]
          exact ⟨k, by linarith⟩
    rcases hcase with rfl | hsame
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · have h0_d : (⟨ψ, d⟩ : Leader p).orbitalAngle = 0 := by
        rw [Leader.orbitalAngle_eq]
        cases d
        · rw [directedAngle_ccw]; exact (ccwDist_eq_zero_iff _ _).mpr hsame
        · rw [directedAngle_cw]; exact (cwDist_eq_zero_iff _ _).mpr hsame
      have h0_av : γ_av.orbitalAngle = 0 := by
        rw [Leader.orbitalAngle_eq]
        cases γ_av.dir
        · rw [directedAngle_ccw]; exact (ccwDist_eq_zero_iff _ _).mpr hsame
        · rw [directedAngle_cw]; exact (cwDist_eq_zero_iff _ _).mpr hsame
      refine ⟨by rw [h0_d, h0_av], by rw [Leader.length_eq, Leader.length_eq, h0_d, h0_av],
        Leader.trace_eq_of_orbitalAngle_zero rfl h0_d h0_av, fun hne => absurd hsame hne⟩

/-! ### Lemma 4.4: Locked Order & Locked Anchors Determined by Innermost Port -/

/-- Fixed angular offset in `[0, 2π)` from feature `i₀`'s port to feature `j`'s port under locked
cyclic order `ord` and locked port ratios `ratios`. -/
noncomputable def lockedPortOffset {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ j : Fin n) : ℝ :=
  wrapAngle ((inst.prefixAngle ord (ord.symm j) + ratios j * inst.labelAngleSpan j) -
    (inst.prefixAngle ord (ord.symm i₀) + ratios i₀ * inst.labelAngleSpan i₀))

/-- Equation lemma for `lockedPortOffset`. -/
theorem lockedPortOffset_eq {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ j : Fin n) :
    lockedPortOffset inst ord ratios i₀ j =
      wrapAngle ((inst.prefixAngle ord (ord.symm j) + ratios j * inst.labelAngleSpan j) -
        (inst.prefixAngle ord (ord.symm i₀) + ratios i₀ * inst.labelAngleSpan i₀)) := by
  unfold lockedPortOffset; rfl

/-- `lockedPortOffset` lies in `[0, 2π)`. -/
theorem lockedPortOffset_mem_Ico {n : ℕ} (inst : OrbitalInstance n)
    (ord : Equiv.Perm (Fin n)) (ratios : Fin n → ℝ) (i₀ j : Fin n) :
    lockedPortOffset inst ord ratios i₀ j ∈ Set.Ico 0 twoPi :=
  wrapAngle_mem_Ico _

/-- Under a cyclic shift `SameCyclicOrder ord σ`, the relative angular difference between the
label start angles of any two features `i, j` is invariant modulo `2π`. -/
theorem prefixAngle_sub_wrap_of_sameCyclicOrder {n : ℕ} (inst : OrbitalInstance n)
    {ord σ : Equiv.Perm (Fin n)} (hcyc : SameCyclicOrder ord σ) (i j : Fin n) :
    wrapAngle (inst.prefixAngle σ (σ.symm j) - inst.prefixAngle σ (σ.symm i)) =
      wrapAngle (inst.prefixAngle ord (ord.symm j) - inst.prefixAngle ord (ord.symm i)) := by
  rw [sameCyclicOrder_iff] at hcyc
  rcases hcyc with ⟨shift, hshift⟩
  let rot : Fin n → Fin n := fun k => ⟨(k.val + shift) % n, Nat.mod_lt _ (Fin.pos k)⟩
  have hrot_eq : ∀ k : Fin n, σ k = ord (rot k) := hshift
  have hrot_symm : ∀ x : Fin n, rot (σ.symm x) = ord.symm x := by
    intro x
    apply ord.injective
    rw [← hrot_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hconst : ∀ k : Fin n,
      wrapAngle (inst.prefixAngle σ k - inst.prefixAngle ord (rot k)) =
        wrapAngle (-inst.prefixAngle ord (rot ⟨0, Fin.pos k⟩)) := by
    intro k
    have hn_pos : 0 < n := Fin.pos k
    set s := shift % n
    have hs_lt : s < n := Nat.mod_lt _ hn_pos
    have hrot_val : ∀ m : Fin n, (rot m).val = (m.val + s) % n := by
      intro m; simp [rot, s, Nat.add_mod]
    have hrot0 : (rot ⟨0, hn_pos⟩).val = s := by simp [rot, s]
    have hsum_eq :
        inst.prefixAngle σ k =
          if k.val + s ≤ n then
            inst.prefixAngle ord (rot k) - inst.prefixAngle ord (rot ⟨0, hn_pos⟩) +
              (if k.val + s = n then twoPi else 0)
          else
            inst.prefixAngle ord (rot k) + twoPi - inst.prefixAngle ord (rot ⟨0, hn_pos⟩) := by
      rw [OrbitalInstance.prefixAngle_eq, OrbitalInstance.prefixAngle_eq,
        OrbitalInstance.prefixAngle_eq]
      have hmap : ∑ m : Fin n with m.val < k.val, inst.labelAngleSpan (σ m) =
          ∑ r ∈ (Finset.univ.filter fun m : Fin n => m.val < k.val).image rot,
            inst.labelAngleSpan (ord r) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun m _ => by rw [hrot_eq m]
        · intro a _ b _ hab
          apply σ.injective
          rw [hrot_eq a, hrot_eq b, hab]
      rw [hmap]
      set img := (Finset.univ.filter fun m : Fin n => m.val < k.val).image rot
      set S_k := Finset.univ.filter fun r : Fin n => r.val < (rot k).val
      set S_0 := Finset.univ.filter fun r : Fin n => r.val < (rot ⟨0, hn_pos⟩).val
      by_cases hle : k.val + s < n
      · have hrotk : (rot k).val = k.val + s := by rw [hrot_val, Nat.mod_eq_of_lt hle]
        have himg_eq : img = S_k \ S_0 := by
          ext r
          simp only [img, S_k, S_0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_sdiff, hrotk, hrot0, not_lt]
          constructor
          · rintro ⟨m, hm, rfl⟩
            have hlt : m.val + s < n := by omega
            rw [hrot_val, Nat.mod_eq_of_lt hlt]
            omega
          · rintro ⟨hr1, hr2⟩
            refine ⟨⟨r.val - s, by omega⟩, by dsimp only; omega, ?_⟩
            apply Fin.ext
            rw [hrot_val]
            have : r.val - s + s = r.val := by omega
            rw [this, Nat.mod_eq_of_lt r.isLt]
        have hsub : S_0 ⊆ S_k := by
          intro r hr
          simp only [S_0, S_k, Finset.mem_filter, Finset.mem_univ, true_and, hrot0, hrotk] at hr ⊢
          omega
        have hle' : k.val + s ≤ n := by omega
        have hne' : k.val + s ≠ n := by omega
        simp only [hle', hne', ↓reduceIte, add_zero]
        rw [himg_eq, Finset.sum_sdiff_eq_sub hsub]
      · by_cases heq : k.val + s = n
        · have hrotk : (rot k).val = 0 := by rw [hrot_val, heq, Nat.mod_self]
          have hSk : S_k = ∅ := by ext r; simp [S_k, hrotk]
          have himg_eq : img = Finset.univ \ S_0 := by
            ext r
            simp only [img, S_0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_sdiff, hrot0, not_lt]
            constructor
            · rintro ⟨m, hm, rfl⟩
              have hlt : m.val + s < n := by omega
              rw [hrot_val, Nat.mod_eq_of_lt hlt]
              omega
            · intro hr
              refine ⟨⟨r.val - s, by omega⟩, by dsimp only; omega, ?_⟩
              apply Fin.ext
              rw [hrot_val]
              have : r.val - s + s = r.val := by omega
              rw [this, Nat.mod_eq_of_lt r.isLt]
          have htot : ∑ r : Fin n, inst.labelAngleSpan (ord r) = twoPi := by
            rw [Equiv.sum_comp ord inst.labelAngleSpan, inst.sum_labelAngleSpan]
          simp only [heq, le_refl, ↓reduceIte]
          rw [hSk, Finset.sum_empty, himg_eq,
            Finset.sum_sdiff_eq_sub (Finset.subset_univ _), htot]
          ring
        · have hgt : n < k.val + s := by omega
          have hrotk : (rot k).val = k.val + s - n := by
            rw [hrot_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hdisj : Disjoint S_k (Finset.univ \ S_0) := by
            rw [Finset.disjoint_left]
            intro r hr1 hr2
            simp only [S_k, S_0, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff, hrotk, hrot0, not_lt] at hr1 hr2
            omega
          have himg_eq : img = S_k ∪ (Finset.univ \ S_0) := by
            ext r
            simp only [img, S_k, S_0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_union, Finset.mem_sdiff, hrotk, hrot0, not_lt]
            constructor
            · rintro ⟨m, hm, rfl⟩
              by_cases hms : m.val + s < n
              · right; rw [hrot_val, Nat.mod_eq_of_lt hms]; omega
              · left
                rw [hrot_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
            · rintro (hr | hr)
              · refine ⟨⟨r.val + n - s, by omega⟩, by dsimp only; omega, ?_⟩
                apply Fin.ext
                rw [hrot_val]
                have h1 : r.val + n - s + s = r.val + n := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
              · refine ⟨⟨r.val - s, by omega⟩, by dsimp only; omega, ?_⟩
                apply Fin.ext
                rw [hrot_val]
                have h1 : r.val - s + s = r.val := by omega
                rw [h1, Nat.mod_eq_of_lt r.isLt]
          have htot : ∑ r : Fin n, inst.labelAngleSpan (ord r) = twoPi := by
            rw [Equiv.sum_comp ord inst.labelAngleSpan, inst.sum_labelAngleSpan]
          have hnotle : ¬ k.val + s ≤ n := by omega
          simp only [hnotle, ↓reduceIte]
          rw [himg_eq, Finset.sum_union hdisj,
            Finset.sum_sdiff_eq_sub (Finset.subset_univ _), htot]
          ring
    rw [hsum_eq]
    split_ifs with h1 h2
    · have : inst.prefixAngle ord (rot k) - inst.prefixAngle ord (rot ⟨0, hn_pos⟩) + twoPi -
          inst.prefixAngle ord (rot k) = -inst.prefixAngle ord (rot ⟨0, hn_pos⟩) + twoPi := by
        ring
      rw [this, wrapAngle_add_twoPi]
    · have : inst.prefixAngle ord (rot k) - inst.prefixAngle ord (rot ⟨0, hn_pos⟩) + 0 -
          inst.prefixAngle ord (rot k) = -inst.prefixAngle ord (rot ⟨0, hn_pos⟩) := by ring
      rw [this]
    · have : inst.prefixAngle ord (rot k) + twoPi - inst.prefixAngle ord (rot ⟨0, hn_pos⟩) -
          inst.prefixAngle ord (rot k) = -inst.prefixAngle ord (rot ⟨0, hn_pos⟩) + twoPi := by
        ring
      rw [this, wrapAngle_add_twoPi]
  have hi := hconst (σ.symm i)
  have hj := hconst (σ.symm j)
  rw [hrot_symm i] at hi
  rw [hrot_symm j] at hj
  have hzero : wrapAngle (inst.prefixAngle σ (σ.symm j) - inst.prefixAngle ord (ord.symm j)) =
      wrapAngle (inst.prefixAngle σ (σ.symm i) - inst.prefixAngle ord (ord.symm i)) := by
    rw [hj, hi]
  rw [wrapAngle_eq_iff] at hzero ⊢
  rcases hzero with ⟨k, hk⟩
  exact ⟨k, by linarith⟩

/-- In any locked-order locked-anchor labeling, feature `j`'s port angle equals
`L.portAngle i₀ + lockedPortOffset inst ord ratios i₀ j` modulo `2π`. -/
theorem portAngle_eq_innermost_add_offset {n : ℕ} {inst : OrbitalInstance n}
    {ord : Equiv.Perm (Fin n)} {ratios : Fin n → ℝ}
    (L : RawLabeling inst) (hcyc : SameCyclicOrder ord L.order)
    (hρ : ∀ j, L.ratios j = ratios j) (i₀ j : Fin n) :
    wrapAngle (L.portAngle j) =
      wrapAngle (L.portAngle i₀ + lockedPortOffset inst ord ratios i₀ j) := by
  rw [lockedPortOffset_eq, wrapAngle_add_wrapAngle_right]
  have hpref := prefixAngle_sub_wrap_of_sameCyclicOrder inst hcyc i₀ j
  rw [wrapAngle_eq_iff] at hpref ⊢
  rcases hpref with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq,
    RawLabeling.labelStartAngle_eq, hρ i₀, hρ j]
  linarith

/-- **Lemma 4.4 (`paper.md:128`)**:
For `C^free O^locked S A^locked`, the choice of the port point of the strictly innermost feature
`i₀` uniquely determines all other label start/end angles, all other port positions, and all other
leaders (their Euclidean traces, orbital angles, and lengths). -/
theorem lemma_4_4 {n : ℕ} {inst : OrbitalInstance n}
    {ord : Equiv.Perm (Fin n)} (hord : inst.orderMode = .locked ord)
    {ratios : Fin n → ℝ}
    (hanc : (∃ hk0 hk1, inst.anchorMode = .nonUniformLocked ratios hk0 hk1) ∨
      (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1 ∧ ∀ j, ratios j = k))
    {i₀ : Fin n} (hinn : IsInnermost inst i₀)
    {L₁ L₂ : RawLabeling inst}
    (hval₁ : IsValidLabeling inst L₁) (hval₂ : IsValidLabeling inst L₂)
    (hport₀ : wrapAngle (L₁.portAngle i₀) = wrapAngle (L₂.portAngle i₀)) :
    (∀ j : Fin n,
      wrapAngle (L₁.labelStartAngle j) = wrapAngle (L₂.labelStartAngle j) ∧
      wrapAngle (L₁.labelEndAngle j) = wrapAngle (L₂.labelEndAngle j) ∧
      wrapAngle (L₁.portAngle j) = wrapAngle (L₂.portAngle j) ∧
      (L₁.leader j).portPoint = (L₂.leader j).portPoint) ∧
    (∀ j : Fin n, j ≠ i₀ →
      (L₁.leader j).orbitalAngle = (L₂.leader j).orbitalAngle ∧
      (L₁.leader j).length = (L₂.leader j).length ∧
      (L₁.leader j).trace = (L₂.leader j).trace) := by
  rw [isInnermost_iff] at hinn
  rw [isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff, RawLabeling.isCrossingFree_iff] at hval₁
  rw [isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff, RawLabeling.isCrossingFree_iff] at hval₂
  have hcyc₁ : SameCyclicOrder ord L₁.order := by
    have h := hval₁.1.2.1; rw [hord] at h; exact h
  have hcyc₂ : SameCyclicOrder ord L₂.order := by
    have h := hval₂.1.2.1; rw [hord] at h; exact h
  have hρ₁ : ∀ j, L₁.ratios j = ratios j := by
    rcases hanc with ⟨_, _, h⟩ | ⟨k, _, _, h, hk⟩
    · have h1 := hval₁.1.2.2; rw [h] at h1; exact h1
    · have h1 := hval₁.1.2.2; rw [h] at h1; intro j; rw [h1 j, hk j]
  have hρ₂ : ∀ j, L₂.ratios j = ratios j := by
    rcases hanc with ⟨_, _, h⟩ | ⟨k, _, _, h, hk⟩
    · have h2 := hval₂.1.2.2; rw [h] at h2; exact h2
    · have h2 := hval₂.1.2.2; rw [h] at h2; intro j; rw [h2 j, hk j]
  have hports : ∀ j, wrapAngle (L₁.portAngle j) = wrapAngle (L₂.portAngle j) := by
    intro j
    rw [portAngle_eq_innermost_add_offset L₁ hcyc₁ hρ₁ i₀ j,
      portAngle_eq_innermost_add_offset L₂ hcyc₂ hρ₂ i₀ j,
      ← wrapAngle_add_wrapAngle_left, hport₀, wrapAngle_add_wrapAngle_left]
  constructor
  · intro j
    have hstart : wrapAngle (L₁.labelStartAngle j) = wrapAngle (L₂.labelStartAngle j) := by
      have hp := hports j
      rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq, hρ₁ j, hρ₂ j,
        wrapAngle_eq_iff] at hp
      rw [wrapAngle_eq_iff]
      rcases hp with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    have hend : wrapAngle (L₁.labelEndAngle j) = wrapAngle (L₂.labelEndAngle j) := by
      rw [RawLabeling.labelEndAngle_eq, RawLabeling.labelEndAngle_eq,
        ← wrapAngle_add_wrapAngle_left, hstart, wrapAngle_add_wrapAngle_left]
    have hpt : (L₁.leader j).portPoint = (L₂.leader j).portPoint := by
      rw [Leader.portPoint_eq, Leader.portPoint_eq, RawLabeling.leader_portAngle,
        RawLabeling.leader_portAngle]
      exact (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hports j⟩
    exact ⟨hstart, hend, hports j, hpt⟩
  · intro j hj
    have hr : (inst.features i₀).radius < (inst.features j).radius := hinn j hj
    have hdisj₁ := hval₁.2 i₀ j hj.symm
    have hdisj₂ := hval₂.2 i₀ j hj.symm
    have hne_p₁ : wrapAngle (L₁.portAngle j) ≠ wrapAngle (L₁.leader i₀).portAngle := by
      rw [RawLabeling.leader_portAngle]
      have h := ((disjoint_leaderTrace_iff_of_ne_radius hr.ne (L₁.leader i₀) (L₁.leader j)).mp
        hdisj₁).1
      simpa only [RawLabeling.leader_portAngle] using h.symm
    have hne_p₂ : wrapAngle (L₂.portAngle j) ≠ wrapAngle (L₂.leader i₀).portAngle := by
      rw [RawLabeling.leader_portAngle]
      have h := ((disjoint_leaderTrace_iff_of_ne_radius hr.ne (L₂.leader i₀) (L₂.leader j)).mp
        hdisj₂).1
      simpa only [RawLabeling.leader_portAngle] using h.symm
    have hobs₁ := observation_4_3 hr (L₁.leader i₀) hne_p₁
    have hobs₂ := observation_4_3 hr (L₂.leader i₀) hne_p₂
    have hφ₁ : wrapAngle (inst.features j).angle ≠ wrapAngle (L₁.leader i₀).portAngle :=
      fun heq => hobs₁.1 heq (L₁.dirs j) (by rwa [← RawLabeling.leader_eq])
    have hφ₂ : wrapAngle (inst.features j).angle ≠ wrapAngle (L₂.leader i₀).portAngle := by
      rw [RawLabeling.leader_portAngle, ← hport₀]
      rwa [RawLabeling.leader_portAngle] at hφ₁
    have h1 := (hobs₁.2 hφ₁).2.2 (L₁.dirs j) (by rwa [← RawLabeling.leader_eq])
    have h2 := (hobs₂.2 hφ₂).2.2 (L₂.dirs j) (by rwa [← RawLabeling.leader_eq])
    have hccw_φ : ccwDist (L₁.portAngle i₀) (inst.features j).angle =
        ccwDist (L₂.portAngle i₀) (inst.features j).angle := by
      rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right, hport₀,
        wrapAngle_sub_wrapAngle_right]
    have hccw_ψ : ccwDist (L₁.portAngle i₀) (L₁.portAngle j) =
        ccwDist (L₂.portAngle i₀) (L₂.portAngle j) := by
      rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
        ← wrapAngle_sub_wrapAngle_right, hports j, hport₀, wrapAngle_sub_wrapAngle_left,
        wrapAngle_sub_wrapAngle_right]
    have horb_eq : (L₁.leader j).orbitalAngle = (L₂.leader j).orbitalAngle := by
      have ha1 : (L₁.leader j).orbitalAngle =
          |ccwDist (L₁.leader i₀).portAngle (L₁.portAngle j) -
            ccwDist (L₁.leader i₀).portAngle (inst.features j).angle| := by
        calc
          (L₁.leader j).orbitalAngle
            = (⟨L₁.portAngle j, L₁.dirs j⟩ : Leader (inst.features j)).orbitalAngle := by
                rw [RawLabeling.leader_eq]
          _ = (⟨L₁.portAngle j, avoidingDir (L₁.leader i₀).portAngle
                (inst.features j).angle (L₁.portAngle j)⟩ :
                Leader (inst.features j)).orbitalAngle := h1.1
          _ = _ := (hobs₁.2 hφ₁).2.1
      have ha2 : (L₂.leader j).orbitalAngle =
          |ccwDist (L₂.leader i₀).portAngle (L₂.portAngle j) -
            ccwDist (L₂.leader i₀).portAngle (inst.features j).angle| := by
        calc
          (L₂.leader j).orbitalAngle
            = (⟨L₂.portAngle j, L₂.dirs j⟩ : Leader (inst.features j)).orbitalAngle := by
                rw [RawLabeling.leader_eq]
          _ = (⟨L₂.portAngle j, avoidingDir (L₂.leader i₀).portAngle
                (inst.features j).angle (L₂.portAngle j)⟩ :
                Leader (inst.features j)).orbitalAngle := h2.1
          _ = _ := (hobs₂.2 hφ₂).2.1
      rw [ha1, ha2]
      simp only [RawLabeling.leader_portAngle, hccw_φ, hccw_ψ]
    have hlen_eq : (L₁.leader j).length = (L₂.leader j).length := by
      rw [Leader.length_eq, Leader.length_eq, horb_eq]
    have htrace_eq : (L₁.leader j).trace = (L₂.leader j).trace := by
      have hdir_eq : avoidingDir (L₁.leader i₀).portAngle (inst.features j).angle
            (L₁.portAngle j) =
          avoidingDir (L₂.leader i₀).portAngle (inst.features j).angle (L₂.portAngle j) := by
        unfold avoidingDir
        simp only [RawLabeling.leader_portAngle, hccw_φ, hccw_ψ]
      have horb_av : (⟨L₁.portAngle j,
            avoidingDir (L₁.leader i₀).portAngle (inst.features j).angle (L₁.portAngle j)⟩ :
            Leader (inst.features j)).orbitalAngle =
          (⟨L₂.portAngle j,
            avoidingDir (L₂.leader i₀).portAngle (inst.features j).angle (L₂.portAngle j)⟩ :
            Leader (inst.features j)).orbitalAngle := by
        rw [← h1.1, ← h2.1, ← RawLabeling.leader_eq, ← RawLabeling.leader_eq, horb_eq]
      have hbp : polarPoint inst.disk.center (inst.features j).radius (L₁.portAngle j) =
          polarPoint inst.disk.center (inst.features j).radius (L₂.portAngle j) :=
        (polarPoint_eq_iff (inst.features j).radius_pos (inst.features j).radius_pos).mpr
          ⟨rfl, hports j⟩
      have hpp : polarPoint inst.disk.center inst.disk.radius (L₁.portAngle j) =
          polarPoint inst.disk.center inst.disk.radius (L₂.portAngle j) :=
        (polarPoint_eq_iff inst.disk.radius_pos inst.disk.radius_pos).mpr ⟨rfl, hports j⟩
      calc
        (L₁.leader j).trace
          = (⟨L₁.portAngle j, L₁.dirs j⟩ : Leader (inst.features j)).trace := by
              rw [RawLabeling.leader_eq]
        _ = (⟨L₁.portAngle j, avoidingDir (L₁.leader i₀).portAngle (inst.features j).angle
              (L₁.portAngle j)⟩ : Leader (inst.features j)).trace := h1.2.2.1
        _ = (⟨L₂.portAngle j, avoidingDir (L₂.leader i₀).portAngle (inst.features j).angle
              (L₂.portAngle j)⟩ : Leader (inst.features j)).trace := by
              rw [Leader.trace_eq, Leader.trace_eq, horb_av, Leader.bendPoint_eq,
                Leader.bendPoint_eq, Leader.portPoint_eq, Leader.portPoint_eq, hbp, hpp]
              simp only [hdir_eq]
        _ = (⟨L₂.portAngle j, L₂.dirs j⟩ : Leader (inst.features j)).trace := h2.2.2.1.symm
        _ = (L₂.leader j).trace := by rw [← RawLabeling.leader_eq]
    exact ⟨horb_eq, hlen_eq, htrace_eq⟩

end Papers.arxiv_2403_19052
