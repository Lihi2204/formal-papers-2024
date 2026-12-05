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

public import Papers.arxiv_2403_19052.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Uniformly Spaced Ports

Formalization of Section 3 of *Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`):
rotation equivalence for uniform label sizes and uniform port ratios (Observation 3.1),
automatic crossing-freeness of leader-length minimal labelings with distinct feature radii
(Lemma 3.2), and a compiling 3-feature counterexample demonstrating that uniform label sizes
`S_≡` are essential for Lemma 3.2.

## Main results

* `Papers.arxiv_2403_19052.observation_3_1_locked`: exact length- and crossing-preserving
  bijection across all uniform locked port ratios `k₁, k₂ ∈ [0, 1]` for `C O S_≡ A_≡^locked`.
* `Papers.arxiv_2403_19052.observation_3_1_free`: equivalence between `C O S_≡ A_≡^free` and
  `C O S_≡ A_≡^locked` for any `k ∈ [0, 1]`.
* `Papers.arxiv_2403_19052.swap_ports_strictly_shorter`: uncrossing two intersecting leaders on
  distinct radii by swapping their ports strictly decreases the sum of their lengths.
* `Papers.arxiv_2403_19052.lemma_3_2`: every leader-length minimal raw labeling of an instance in
  `C O^free S_≡ A_≡` with pairwise distinct feature radii is strictly Euclidean crossing-free.
* `Papers.arxiv_2403_19052.lemma_3_2_nonUniform_counterexample`: for non-uniform label sizes
  `S_≢`, a leader-length minimal raw labeling in `C^free O^free S_≢ A_≡^locked` can have a crossing.
-/

public section

namespace Papers.arxiv_2403_19052

/-! ### Observation 3.1: Rotation Equivalence for Uniform Label Sizes and Uniform Port Ratios -/

/-- Shift the base angle of a uniform-size labeling `L` from uniform port ratio `k₁` to `k₂`
while keeping every port angle, leader, and cyclic order identical (Figure 2). -/
noncomputable def shiftUniformLabeling {n : ℕ} {inst₁ inst₂ : OrbitalInstance n}
    (L : RawLabeling inst₁) (k₁ k₂ : ℝ) (hk₂0 : 0 ≤ k₂) (hk₂1 : k₂ ≤ 1) :
    RawLabeling inst₂ where
  baseAngle := L.baseAngle + (k₁ - k₂) * (twoPi / (n : ℝ))
  order := L.order
  ratios := fun _ => k₂
  ratios_nonneg := fun _ => hk₂0
  ratios_le_one := fun _ => hk₂1
  dirs := L.dirs

/-- Shifting a uniform-size labeling from ratio `k₁` to `k₂` preserves every port angle
identically. -/
theorem shiftUniformLabeling_portAngle {n : ℕ} {inst₁ inst₂ : OrbitalInstance n}
    (hsz₁ : inst₁.sizeMode = .uniform) (hsz₂ : inst₂.sizeMode = .uniform)
    (L : RawLabeling inst₁) {k₁ k₂ : ℝ} (hk₂0 : 0 ≤ k₂) (hk₂1 : k₂ ≤ 1)
    (hρ : ∀ i, L.ratios i = k₁) (i : Fin n) :
    (shiftUniformLabeling (inst₂ := inst₂) L k₁ k₂ hk₂0 hk₂1).portAngle i = L.portAngle i := by
  set k := L.order.symm i
  have hi : i = L.order k := (L.order.apply_symm_apply i).symm
  rw [hi]
  have h1 := L.portAngle_uniform hsz₁ hρ k
  have h2 := (shiftUniformLabeling (inst₂ := inst₂) L k₁ k₂ hk₂0 hk₂1).portAngle_uniform
    hsz₂ (fun _ => rfl) k
  change (shiftUniformLabeling (inst₂ := inst₂) L k₁ k₂ hk₂0 hk₂1).portAngle (L.order k) = _ at h2
  rw [h2, h1]
  simp only [shiftUniformLabeling]
  ring

/-- **Observation 3.1 (locked-to-locked equivalence, `paper.md:90`)**:
For any two instances in `C O S_≡ A_≡^locked` sharing the same disk, features, candidate mode,
and order mode, shifting labels gives a bijection between valid crossing-free labelings
preserving every port position, leader curve, and total leader length. -/
theorem observation_3_1_locked {n : ℕ}
    (D : Disk) (feats : Fin n → Feature D)
    (hsum : ∑ i : Fin n, (feats i).labelLen = D.circumference)
    (hunif : ∀ i, (feats i).labelLen = 1)
    (cm : CandidateMode) (om : OrderMode n)
    {k₁ k₂ : ℝ} (hk₁0 : 0 ≤ k₁) (hk₁1 : k₁ ≤ 1) (hk₂0 : 0 ≤ k₂) (hk₂1 : k₂ ≤ 1) :
    let inst₁ : OrbitalInstance n :=
      ⟨D, feats, hsum, cm, om, .uniform, fun _ => hunif, .uniformLocked k₁ hk₁0 hk₁1⟩
    let inst₂ : OrbitalInstance n :=
      ⟨D, feats, hsum, cm, om, .uniform, fun _ => hunif, .uniformLocked k₂ hk₂0 hk₂1⟩
    ∃ (fwd : RawLabeling inst₁ → RawLabeling inst₂)
      (bwd : RawLabeling inst₂ → RawLabeling inst₁),
      (∀ L, IsValidLabeling inst₁ L →
        IsValidLabeling inst₂ (fwd L) ∧ (fwd L).totalLength = L.totalLength ∧
        ∀ i, (fwd L).portAngle i = L.portAngle i) ∧
      (∀ L, IsValidLabeling inst₂ L →
        IsValidLabeling inst₁ (bwd L) ∧ (bwd L).totalLength = L.totalLength ∧
        ∀ i, (bwd L).portAngle i = L.portAngle i) ∧
      (∀ L, L.SatisfiesCOSA → bwd (fwd L) = L) ∧
      (∀ L, L.SatisfiesCOSA → fwd (bwd L) = L) := by
  intro inst₁ inst₂
  refine ⟨fun L => shiftUniformLabeling L k₁ k₂ hk₂0 hk₂1,
    fun L => shiftUniformLabeling L k₂ k₁ hk₁0 hk₁1, ?_, ?_, ?_, ?_⟩
  · intro L hval
    rw [isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff, RawLabeling.isCrossingFree_iff] at hval
    rcases hval with ⟨hcosa, hcf⟩
    have hport : ∀ i, (shiftUniformLabeling (inst₂ := inst₂) L k₁ k₂ hk₂0 hk₂1).portAngle i =
        L.portAngle i :=
      shiftUniformLabeling_portAngle rfl rfl L hk₂0 hk₂1 hcosa.2.2
    have hlead : ∀ i, (shiftUniformLabeling (inst₂ := inst₂) L k₁ k₂ hk₂0 hk₂1).leader i =
        L.leader i := by
      intro i
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport i]
      rfl
    refine ⟨(isValidLabeling_iff _ _).mpr ⟨(RawLabeling.satisfiesCOSA_iff _).mpr ⟨?_, hcosa.2.1,
        fun _ => rfl⟩, (RawLabeling.isCrossingFree_iff _).mpr ?_⟩, ?_, hport⟩
    · cases cm with
      | free => trivial
      | locked C =>
        intro i
        simpa only [hport i] using hcosa.1 i
    · intro i j hij
      simpa only [hlead i, hlead j] using hcf i j hij
    · simp only [RawLabeling.totalLength_eq, hlead]
  · intro L hval
    rw [isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff, RawLabeling.isCrossingFree_iff] at hval
    rcases hval with ⟨hcosa, hcf⟩
    have hport : ∀ i, (shiftUniformLabeling (inst₂ := inst₁) L k₂ k₁ hk₁0 hk₁1).portAngle i =
        L.portAngle i :=
      shiftUniformLabeling_portAngle rfl rfl L hk₁0 hk₁1 hcosa.2.2
    have hlead : ∀ i, (shiftUniformLabeling (inst₂ := inst₁) L k₂ k₁ hk₁0 hk₁1).leader i =
        L.leader i := by
      intro i
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport i]
      rfl
    refine ⟨(isValidLabeling_iff _ _).mpr ⟨(RawLabeling.satisfiesCOSA_iff _).mpr ⟨?_, hcosa.2.1,
        fun _ => rfl⟩, (RawLabeling.isCrossingFree_iff _).mpr ?_⟩, ?_, hport⟩
    · cases cm with
      | free => trivial
      | locked C =>
        intro i
        simpa only [hport i] using hcosa.1 i
    · intro i j hij
      simpa only [hlead i, hlead j] using hcf i j hij
    · simp only [RawLabeling.totalLength_eq, hlead]
  · intro L hcosa
    rw [RawLabeling.satisfiesCOSA_iff] at hcosa
    ext
    · simp only [shiftUniformLabeling]; ring
    · rfl
    · simp only [shiftUniformLabeling]; exact (hcosa.2.2 _).symm
    · rfl
  · intro L hcosa
    rw [RawLabeling.satisfiesCOSA_iff] at hcosa
    ext
    · simp only [shiftUniformLabeling]; ring
    · rfl
    · simp only [shiftUniformLabeling]; exact (hcosa.2.2 _).symm
    · rfl

/-- **Observation 3.1 (uniform-free to uniform-locked equivalence, `paper.md:90`)**:
For any `k ∈ [0, 1]`, an instance in `C O S_≡ A_≡^free` admits a valid crossing-free labeling of
total length `ℓ` if and only if the corresponding `C O S_≡ A_≡^locked` instance at ratio `k`
admits a valid crossing-free labeling of the same total length `ℓ` (with identical ports and
leaders). -/
theorem observation_3_1_free {n : ℕ}
    (D : Disk) (feats : Fin n → Feature D)
    (hsum : ∑ i : Fin n, (feats i).labelLen = D.circumference)
    (hunif : ∀ i, (feats i).labelLen = 1)
    (cm : CandidateMode) (om : OrderMode n)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    let instFree : OrbitalInstance n :=
      ⟨D, feats, hsum, cm, om, .uniform, fun _ => hunif, .uniformFree⟩
    let instLocked : OrbitalInstance n :=
      ⟨D, feats, hsum, cm, om, .uniform, fun _ => hunif, .uniformLocked k hk0 hk1⟩
    (∀ L : RawLabeling instFree, IsValidLabeling instFree L →
      ∃ L' : RawLabeling instLocked, IsValidLabeling instLocked L' ∧
        L'.totalLength = L.totalLength ∧ ∀ i, L'.portAngle i = L.portAngle i) ∧
    (∀ L : RawLabeling instLocked, IsValidLabeling instLocked L →
      ∃ L' : RawLabeling instFree, IsValidLabeling instFree L' ∧
        L'.totalLength = L.totalLength ∧ ∀ i, L'.portAngle i = L.portAngle i) := by
  intro instFree instLocked
  constructor
  · intro L hval
    rw [isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff, RawLabeling.isCrossingFree_iff] at hval
    rcases hval with ⟨hcosa, hcf⟩
    rcases hcosa.2.2 with ⟨k₁, _, _, hk₁⟩
    let L' : RawLabeling instLocked := shiftUniformLabeling L k₁ k hk0 hk1
    have hport : ∀ i, L'.portAngle i = L.portAngle i :=
      shiftUniformLabeling_portAngle rfl rfl L hk0 hk1 hk₁
    have hlead : ∀ i, L'.leader i = L.leader i := by
      intro i
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport i]
      rfl
    refine ⟨L', (isValidLabeling_iff _ _).mpr ⟨(RawLabeling.satisfiesCOSA_iff _).mpr
        ⟨?_, hcosa.2.1, fun _ => rfl⟩, (RawLabeling.isCrossingFree_iff _).mpr ?_⟩, ?_, hport⟩
    · cases cm with
      | free => trivial
      | locked C =>
        intro i; simpa only [hport i] using hcosa.1 i
    · intro i j hij; simpa only [hlead i, hlead j] using hcf i j hij
    · simp only [RawLabeling.totalLength_eq, hlead]
  · intro L hval
    rw [isValidLabeling_iff, RawLabeling.satisfiesCOSA_iff, RawLabeling.isCrossingFree_iff] at hval
    rcases hval with ⟨hcosa, hcf⟩
    let L' : RawLabeling instFree :=
      ⟨L.baseAngle, L.order, L.ratios, L.ratios_nonneg, L.ratios_le_one, L.dirs⟩
    have hspan : ∀ i, instFree.labelAngleSpan i = instLocked.labelAngleSpan i := by
      intro i; rw [OrbitalInstance.labelAngleSpan_eq, OrbitalInstance.labelAngleSpan_eq]
    have hpref : ∀ ord j, instFree.prefixAngle ord j = instLocked.prefixAngle ord j := by
      intro ord j
      rw [OrbitalInstance.prefixAngle_eq, OrbitalInstance.prefixAngle_eq]
      exact Finset.sum_congr rfl fun m _ => hspan (ord m)
    have hport : ∀ i, L'.portAngle i = L.portAngle i := by
      intro i
      rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq,
        RawLabeling.labelStartAngle_eq, hpref, hspan]
    have hlead : ∀ i, L'.leader i = L.leader i := by
      intro i
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport i]
    refine ⟨L', (isValidLabeling_iff _ _).mpr ⟨(RawLabeling.satisfiesCOSA_iff _).mpr
        ⟨?_, hcosa.2.1, ⟨k, hk0, hk1, hcosa.2.2⟩⟩,
        (RawLabeling.isCrossingFree_iff _).mpr ?_⟩, ?_, hport⟩
    · cases cm with
      | free => trivial
      | locked C =>
        intro i; simpa only [hport i] using hcosa.1 i
    · intro i j hij; simpa only [hlead i, hlead j] using hcf i j hij
    · simp only [RawLabeling.totalLength_eq, hlead]

/-! ### Lemma 3.2: Leader-Length Minimal Labelings Are Crossing-Free -/

/-- Angular decomposition along a directed arc: if `γ` lies on the arc from `a` to `b` in
direction `dir`, then the directed angle from `a` to `b` equals the sum of the directed angles
from `a` to `γ` and from `γ` to `b`. -/
theorem directedAngle_split_of_onArc {dir : Direction} {a b γ : ℝ}
    (hon : onArc dir a (directedAngle dir a b) γ) :
    directedAngle dir a γ + directedAngle dir γ b = directedAngle dir a b := by
  rw [onArc_iff] at hon
  cases dir
  · simp only [directedAngle_ccw] at hon ⊢
    have h1 := ccwDist_nonneg a γ
    have h2 := ccwDist_lt_twoPi a b
    have hdiff : 0 ≤ ccwDist a b - ccwDist a γ := by linarith
    have hlt : ccwDist a b - ccwDist a γ < twoPi := by linarith
    have hwrap : ccwDist γ b = wrapAngle (ccwDist a b - ccwDist a γ) := by
      rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
        wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
      ring_nf
    rw [hwrap, wrapAngle_eq_self hdiff hlt]
    ring
  · simp only [directedAngle_cw] at hon ⊢
    have h1 := cwDist_nonneg a γ
    have h2 := cwDist_lt_twoPi a b
    have hdiff : 0 ≤ cwDist a b - cwDist a γ := by linarith
    have hlt : cwDist a b - cwDist a γ < twoPi := by linarith
    have hwrap : cwDist γ b = wrapAngle (cwDist a b - cwDist a γ) := by
      rw [cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
        wrapAngle_sub_wrapAngle_left, wrapAngle_sub_wrapAngle_right]
      ring_nf
    rw [hwrap, wrapAngle_eq_self hdiff hlt]
    ring

/-- **Core uncrossing swap inequality (Figure 3)**:
If leader `γ₁` (outer feature `p₁`) and leader `γ₂` (inner feature `p₂`, `p₂.radius < p₁.radius`)
have distinct ports and `γ₂`'s port angle lies on `γ₁`'s orbital arc, then swapping their ports
(routing `p₁` to `γ₂.portAngle` along `γ₁.dir` and `p₂` to `γ₁.portAngle` along the shorter arc)
strictly decreases the sum of the two leader lengths. -/
theorem swap_ports_strictly_shorter {D : Disk} {p₁ p₂ : Feature D}
    (hr : p₂.radius < p₁.radius)
    (γ₁ : Leader p₁) (γ₂ : Leader p₂)
    (hport : wrapAngle γ₁.portAngle ≠ wrapAngle γ₂.portAngle)
    (hon : onArc γ₁.dir p₁.angle γ₁.orbitalAngle γ₂.portAngle) :
    let γ₁' : Leader p₁ := ⟨γ₂.portAngle, γ₁.dir⟩
    let γ₂' : Leader p₂ := ⟨γ₁.portAngle, shortestDir p₂.angle γ₁.portAngle⟩
    γ₁'.length + γ₂'.length < γ₁.length + γ₂.length := by
  intro γ₁' γ₂'
  rw [Leader.orbitalAngle_eq] at hon
  have hsplit : directedAngle γ₁.dir p₁.angle γ₂.portAngle +
      directedAngle γ₁.dir γ₂.portAngle γ₁.portAngle = γ₁.orbitalAngle := by
    rw [Leader.orbitalAngle_eq]
    exact directedAngle_split_of_onArc hon
  set α := directedAngle γ₁.dir p₁.angle γ₂.portAngle
  set β := directedAngle γ₁.dir γ₂.portAngle γ₁.portAngle
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne (directedAngle_nonneg _ _ _) (Ne.symm fun h0 => hport ?_)
    dsimp only [β] at h0
    cases hdir : γ₁.dir
    · rw [hdir, directedAngle_ccw] at h0
      exact ((ccwDist_eq_zero_iff _ _).mp h0).symm
    · rw [hdir, directedAngle_cw] at h0
      exact ((cwDist_eq_zero_iff _ _).mp h0).symm
  have htri : γ₂'.orbitalAngle ≤ γ₂.orbitalAngle + β := by
    have h1 : γ₂'.orbitalAngle = arcDist p₂.angle γ₁.portAngle := by
      rw [Leader.orbitalAngle_eq]
      exact directedAngle_shortestDir p₂.angle γ₁.portAngle
    have h2 : arcDist p₂.angle γ₁.portAngle ≤
        arcDist p₂.angle γ₂.portAngle + arcDist γ₂.portAngle γ₁.portAngle :=
      arcDist_triangle p₂.angle γ₂.portAngle γ₁.portAngle
    have h3 : arcDist p₂.angle γ₂.portAngle ≤ γ₂.orbitalAngle := by
      rw [Leader.orbitalAngle_eq]
      exact arcDist_le_directedAngle γ₂.dir p₂.angle γ₂.portAngle
    have h4 : arcDist γ₂.portAngle γ₁.portAngle ≤ β :=
      arcDist_le_directedAngle γ₁.dir γ₂.portAngle γ₁.portAngle
    linarith
  have hγ₁' : γ₁'.orbitalAngle = α := by rw [Leader.orbitalAngle_eq]
  rw [Leader.length_eq, Leader.length_eq, Leader.length_eq, Leader.length_eq,
    leaderLengthFn_eq, leaderLengthFn_eq, leaderLengthFn_eq, leaderLengthFn_eq,
    hγ₁', ← hsplit]
  have hrad_pos : 0 < p₁.radius - p₂.radius := sub_pos.mpr hr
  have hdrop : 0 < (p₁.radius - p₂.radius) * β := mul_pos hrad_pos hβ_pos
  nlinarith [p₂.radius_pos]

/-- Helper for splitting a finite sum over `Fin n` at two distinct indices `i ≠ j`. -/
private lemma sum_split_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase j).erase i, f k := by
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]
  ring

/-- **General fixed-port-set uncrossing theorem**:
Given `n` features on pairwise distinct radii and an injective assignment of `n` ports `ports`,
any permutation `σ` (with shortest-arc leaders) minimizing `∑ i, leaderLengthFn (feats i)
(arcDist (feats i).angle (ports (σ i)))` produces strictly pairwise disjoint Euclidean leaders. -/
theorem min_perm_assignment_isCrossingFree {n : ℕ} {D : Disk}
    (feats : Fin n → Feature D) (hdr : Function.Injective fun i => (feats i).radius)
    (ports : Fin n → ℝ) (hports : Function.Injective fun j => wrapAngle (ports j))
    (σ : Equiv.Perm (Fin n))
    (hmin : ∀ τ : Equiv.Perm (Fin n),
      ∑ i : Fin n, leaderLengthFn (feats i) (arcDist (feats i).angle (ports (σ i))) ≤
      ∑ i : Fin n, leaderLengthFn (feats i) (arcDist (feats i).angle (ports (τ i)))) :
    let L : ∀ i, Leader (feats i) := fun i =>
      ⟨ports (σ i), shortestDir (feats i).angle (ports (σ i))⟩
    ∀ i j : Fin n, i ≠ j → Disjoint (L i).trace (L j).trace := by
  intro L i j hij
  have hne_r : (feats i).radius ≠ (feats j).radius := fun h => hij (hdr h)
  have hne_p : wrapAngle (L i).portAngle ≠ wrapAngle (L j).portAngle :=
    fun h => hij (σ.injective (hports h))
  rw [disjoint_leaderTrace_iff_of_ne_radius hne_r]
  have hL_len : ∀ k, (L k).length =
      leaderLengthFn (feats k) (arcDist (feats k).angle (ports (σ k))) := by
    intro k
    rw [Leader.length_eq, Leader.orbitalAngle_eq]
    simp only [L, directedAngle_shortestDir]
  refine ⟨hne_p, ?_, ?_⟩
  · intro hlt hon
    have hshorter := swap_ports_strictly_shorter hlt (L i) (L j) hne_p hon
    let τ : Equiv.Perm (Fin n) := σ * Equiv.swap i j
    have hτi : τ i = σ j := by simp [τ]
    have hτj : τ j = σ i := by simp [τ]
    have hτ_other : ∀ k, k ≠ i → k ≠ j → τ k = σ k := by
      intro k hki hkj; simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hcost_i : leaderLengthFn (feats i) (arcDist (feats i).angle (ports (τ i))) ≤
        (⟨(L j).portAngle, (L i).dir⟩ : Leader (feats i)).length := by
      rw [hτi, Leader.length_eq, Leader.orbitalAngle_eq, leaderLengthFn_eq, leaderLengthFn_eq]
      have hle := arcDist_le_directedAngle (L i).dir (feats i).angle (ports (σ j))
      nlinarith [(feats i).radius_pos]
    have hcost_j : leaderLengthFn (feats j) (arcDist (feats j).angle (ports (τ j))) =
        (⟨(L i).portAngle, shortestDir (feats j).angle (L i).portAngle⟩ :
          Leader (feats j)).length := by
      rw [hτj, Leader.length_eq, Leader.orbitalAngle_eq, directedAngle_shortestDir]
    have hsum_lt :
        ∑ k : Fin n, leaderLengthFn (feats k) (arcDist (feats k).angle (ports (τ k))) <
        ∑ k : Fin n, leaderLengthFn (feats k) (arcDist (feats k).angle (ports (σ k))) := by
      rw [sum_split_two hij, sum_split_two hij]
      have hrest :
          ∑ k ∈ (Finset.univ.erase j).erase i,
            leaderLengthFn (feats k) (arcDist (feats k).angle (ports (τ k))) =
          ∑ k ∈ (Finset.univ.erase j).erase i,
            leaderLengthFn (feats k) (arcDist (feats k).angle (ports (σ k))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [hτ_other k hki hkj]
      rw [hrest, ← hL_len i, ← hL_len j]
      linarith
    linarith [hmin τ]
  · intro hlt hon
    have hshorter := swap_ports_strictly_shorter hlt (L j) (L i) hne_p.symm hon
    let τ : Equiv.Perm (Fin n) := σ * Equiv.swap i j
    have hτi : τ i = σ j := by simp [τ]
    have hτj : τ j = σ i := by simp [τ]
    have hτ_other : ∀ k, k ≠ i → k ≠ j → τ k = σ k := by
      intro k hki hkj; simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hcost_j : leaderLengthFn (feats j) (arcDist (feats j).angle (ports (τ j))) ≤
        (⟨(L i).portAngle, (L j).dir⟩ : Leader (feats j)).length := by
      rw [hτj, Leader.length_eq, Leader.orbitalAngle_eq, leaderLengthFn_eq, leaderLengthFn_eq]
      have hle := arcDist_le_directedAngle (L j).dir (feats j).angle (ports (σ i))
      nlinarith [(feats j).radius_pos]
    have hcost_i : leaderLengthFn (feats i) (arcDist (feats i).angle (ports (τ i))) =
        (⟨(L j).portAngle, shortestDir (feats i).angle (L j).portAngle⟩ :
          Leader (feats i)).length := by
      rw [hτi, Leader.length_eq, Leader.orbitalAngle_eq, directedAngle_shortestDir]
    have hsum_lt :
        ∑ k : Fin n, leaderLengthFn (feats k) (arcDist (feats k).angle (ports (τ k))) <
        ∑ k : Fin n, leaderLengthFn (feats k) (arcDist (feats k).angle (ports (σ k))) := by
      rw [sum_split_two hij, sum_split_two hij]
      have hrest :
          ∑ k ∈ (Finset.univ.erase j).erase i,
            leaderLengthFn (feats k) (arcDist (feats k).angle (ports (τ k))) =
          ∑ k ∈ (Finset.univ.erase j).erase i,
            leaderLengthFn (feats k) (arcDist (feats k).angle (ports (σ k))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [hτ_other k hki hkj]
      rw [hrest, ← hL_len i, ← hL_len j]
      linarith
    linarith [hmin τ]

/-- **Lemma 3.2 (`paper.md:93`)**:
For any instance in `C O^free S_≡ A_≡` (both `C^free` and `C^locked`, both `A_≡^locked` and
`A_≡^free`) with pairwise distinct feature radii, every leader-length minimal COSA-admissible
raw labeling `L` is strictly Euclidean crossing-free (and hence an optimal valid labeling). -/
theorem lemma_3_2 {n : ℕ} {inst : OrbitalInstance n}
    (hord : inst.orderMode = .free)
    (hsz : inst.sizeMode = .uniform)
    (hanc : (∃ k hk0 hk1, inst.anchorMode = .uniformLocked k hk0 hk1) ∨
      inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst)
    {L : RawLabeling inst} (hmin : IsMinRawLabeling inst L) :
    L.IsCrossingFree := by
  rw [isMinRawLabeling_iff] at hmin
  rw [distinctRadii_iff] at hdr
  have hcosa_L := (RawLabeling.satisfiesCOSA_iff L).mp hmin.1
  have hρ_exists : ∃ ρ : ℝ, ∀ i, L.ratios i = ρ := by
    rcases hanc with ⟨k, hk0, hk1, h⟩ | h
    · refine ⟨k, ?_⟩
      have ha := hcosa_L.2.2; rw [h] at ha; exact ha
    · have ha := hcosa_L.2.2; rw [h] at ha
      rcases ha with ⟨k, _, _, hk⟩
      exact ⟨k, hk⟩
  rcases hρ_exists with ⟨ρ, hρ⟩
  rw [RawLabeling.isCrossingFree_iff]
  intro i j hij
  have hne_r : (inst.features i).radius ≠ (inst.features j).radius := fun h => hij (hdr h)
  have hne_p : wrapAngle (L.leader i).portAngle ≠ wrapAngle (L.leader j).portAngle := by
    simp only [RawLabeling.leader_portAngle]
    exact fun h => hij (L.portAngle_wrap_injective_uniform hsz hρ h)
  rw [disjoint_leaderTrace_iff_of_ne_radius hne_r]
  refine ⟨hne_p, ?_, ?_⟩
  · intro hlt hon
    have hshorter := swap_ports_strictly_shorter hlt (L.leader i) (L.leader j) hne_p hon
    let L' : RawLabeling inst :=
      { baseAngle := L.baseAngle
        order := Equiv.swap i j * L.order
        ratios := L.ratios
        ratios_nonneg := L.ratios_nonneg
        ratios_le_one := L.ratios_le_one
        dirs := fun k =>
          if k = j then shortestDir (inst.features j).angle (L.portAngle i) else L.dirs k }
    have hport' : ∀ k, L'.portAngle k = L.portAngle (Equiv.swap i j k) := by
      intro k
      set m := L.order.symm (Equiv.swap i j k)
      have hk_eq : k = L'.order m := by simp [L', m, Equiv.Perm.mul_apply]
      have hswap_eq : Equiv.swap i j k = L.order m := (L.order.apply_symm_apply _).symm
      rw [hswap_eq, hk_eq, L'.portAngle_uniform hsz hρ m, L.portAngle_uniform hsz hρ m]
    have hcosa' : L'.SatisfiesCOSA := by
      rw [RawLabeling.satisfiesCOSA_iff]
      refine ⟨?_, ?_, hcosa_L.2.2⟩
      · cases hcm : inst.candMode with
        | free => trivial
        | locked C =>
          intro k
          have hc := hcosa_L.1; rw [hcm] at hc
          rw [hport' k]; exact hc (Equiv.swap i j k)
      · rw [hord]; trivial
    have hlead_i : L'.leader i = ⟨(L.leader j).portAngle, (L.leader i).dir⟩ := by
      rw [RawLabeling.leader_eq, hport' i, Equiv.swap_apply_left, RawLabeling.leader_portAngle,
        RawLabeling.leader_dir]
      simp [L', hij]
    have hlead_j : L'.leader j =
        ⟨(L.leader i).portAngle, shortestDir (inst.features j).angle (L.leader i).portAngle⟩ := by
      rw [RawLabeling.leader_eq, hport' j, Equiv.swap_apply_right, RawLabeling.leader_portAngle]
      simp [L']
    have hlead_other : ∀ k, k ≠ i → k ≠ j → L'.leader k = L.leader k := by
      intro k hki hkj
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport' k,
        Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp [L', hkj]
    have htot_lt : L'.totalLength < L.totalLength := by
      rw [RawLabeling.totalLength_eq, RawLabeling.totalLength_eq,
        sum_split_two hij, sum_split_two hij]
      have hrest :
          ∑ k ∈ (Finset.univ.erase j).erase i, (L'.leader k).length =
          ∑ k ∈ (Finset.univ.erase j).erase i, (L.leader k).length := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [hlead_other k hki hkj]
      rw [hrest, hlead_i, hlead_j]
      linarith
    linarith [hmin.2 L' hcosa']
  · intro hlt hon
    have hshorter := swap_ports_strictly_shorter hlt (L.leader j) (L.leader i) hne_p.symm hon
    let L' : RawLabeling inst :=
      { baseAngle := L.baseAngle
        order := Equiv.swap i j * L.order
        ratios := L.ratios
        ratios_nonneg := L.ratios_nonneg
        ratios_le_one := L.ratios_le_one
        dirs := fun k =>
          if k = i then shortestDir (inst.features i).angle (L.portAngle j) else L.dirs k }
    have hport' : ∀ k, L'.portAngle k = L.portAngle (Equiv.swap i j k) := by
      intro k
      set m := L.order.symm (Equiv.swap i j k)
      have hk_eq : k = L'.order m := by simp [L', m, Equiv.Perm.mul_apply]
      have hswap_eq : Equiv.swap i j k = L.order m := (L.order.apply_symm_apply _).symm
      rw [hswap_eq, hk_eq, L'.portAngle_uniform hsz hρ m, L.portAngle_uniform hsz hρ m]
    have hcosa' : L'.SatisfiesCOSA := by
      rw [RawLabeling.satisfiesCOSA_iff]
      refine ⟨?_, ?_, hcosa_L.2.2⟩
      · cases hcm : inst.candMode with
        | free => trivial
        | locked C =>
          intro k
          have hc := hcosa_L.1; rw [hcm] at hc
          rw [hport' k]; exact hc (Equiv.swap i j k)
      · rw [hord]; trivial
    have hlead_j : L'.leader j = ⟨(L.leader i).portAngle, (L.leader j).dir⟩ := by
      rw [RawLabeling.leader_eq, hport' j, Equiv.swap_apply_right, RawLabeling.leader_portAngle,
        RawLabeling.leader_dir]
      simp [L', hij.symm]
    have hlead_i : L'.leader i =
        ⟨(L.leader j).portAngle, shortestDir (inst.features i).angle (L.leader j).portAngle⟩ := by
      rw [RawLabeling.leader_eq, hport' i, Equiv.swap_apply_left, RawLabeling.leader_portAngle]
      simp [L']
    have hlead_other : ∀ k, k ≠ i → k ≠ j → L'.leader k = L.leader k := by
      intro k hki hkj
      rw [RawLabeling.leader_eq, RawLabeling.leader_eq, hport' k,
        Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp [L', hki]
    have htot_lt : L'.totalLength < L.totalLength := by
      rw [RawLabeling.totalLength_eq, RawLabeling.totalLength_eq,
        sum_split_two hij, sum_split_two hij]
      have hrest :
          ∑ k ∈ (Finset.univ.erase j).erase i, (L'.leader k).length =
          ∑ k ∈ (Finset.univ.erase j).erase i, (L.leader k).length := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [hlead_other k hki hkj]
      rw [hrest, hlead_i, hlead_j]
      linarith
    linarith [hmin.2 L' hcosa']

/-! ### Formalization Note Counterexample: Necessity of Uniform Label Sizes `S_≡` in Lemma 3.2 -/

/-- A 3-feature instance of `C^free O^free S_≢ A_≡^locked` with non-uniform label sizes
`λ = (10, 1, 100)` (`C = 111`, `k = 0`) and pairwise distinct radii `1 < 12 < 13 < 111 / (2π)`.
Its leader-length minimal raw labeling contains a crossing between leaders `0` and `1`. -/
noncomputable def nonUniformCounterexampleInstance : OrbitalInstance 3 where
  disk := ⟨0, 111, by norm_num⟩
  features := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨1, 101 * (twoPi / 111), 10, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨1, _⟩ => ⟨12, 102 * (twoPi / 111), 1, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨2, _⟩ => ⟨13, 0, 100, by norm_num, by
        rw [Disk.radius_eq, show twoPi = 2 * Real.pi from rfl, le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
  sum_labelLen := by norm_num [Fin.sum_univ_three]
  candMode := .free
  orderMode := .free
  sizeMode := .nonUniform
  size_compat := fun h => by cases h
  anchorMode := .uniformLocked 0 le_rfl zero_le_one

private lemma nonUniform_arcDist_small (m : ℕ) (hm0 : 0 < m) (hm : 2 * m ≤ 111) :
    arcDist 0 ((m : ℝ) * (twoPi / 111)) = (m : ℝ) * (twoPi / 111) := by
  have h0 : 0 ≤ (m : ℝ) * (twoPi / 111) := by positivity
  have h1 : (m : ℝ) * (twoPi / 111) < twoPi := by
    have : (m : ℝ) < 111 := by exact_mod_cast (by omega : m < 111)
    have hp := twoPi_pos
    nlinarith [div_mul_cancel₀ twoPi (by norm_num : (111 : ℝ) ≠ 0)]
  have hccw : ccwDist 0 ((m : ℝ) * (twoPi / 111)) = (m : ℝ) * (twoPi / 111) := by
    rw [ccwDist_eq_wrapAngle, sub_zero, wrapAngle_eq_self h0 h1]
  have hne : wrapAngle 0 ≠ wrapAngle ((m : ℝ) * (twoPi / 111)) := by
    rw [wrapAngle_zero, wrapAngle_eq_self h0 h1]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
    exact (mul_pos hmpos (div_pos twoPi_pos (by norm_num))).ne
  have hcw : cwDist 0 ((m : ℝ) * (twoPi / 111)) = ((111 - m : ℕ) : ℝ) * (twoPi / 111) := by
    have hsum := ccwDist_add_cwDist hne
    rw [hccw] at hsum
    have hcast : ((111 - m : ℕ) : ℝ) = 111 - (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast]
    linarith
  rw [arcDist_eq_min, hccw, hcw, min_eq_left]
  have hle : (m : ℝ) ≤ ((111 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 111 - m)
  exact mul_le_mul_of_nonneg_right hle (div_nonneg twoPi_pos.le (by norm_num))

private lemma nonUniform_arcDist_complement (m : ℕ) (hm1 : 56 ≤ m) (hm2 : m < 111) :
    arcDist 0 ((m : ℝ) * (twoPi / 111)) = ((111 - m : ℕ) : ℝ) * (twoPi / 111) := by
  have h0 : 0 ≤ ((111 - m : ℕ) : ℝ) * (twoPi / 111) := by positivity
  have hsub : wrapAngle ((m : ℝ) * (twoPi / 111)) =
      wrapAngle (0 - ((111 - m : ℕ) : ℝ) * (twoPi / 111)) := by
    rw [wrapAngle_eq_iff]
    refine ⟨1, ?_⟩
    have hcast : ((111 - m : ℕ) : ℝ) = 111 - (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast]
    push_cast
    ring
  have hcw : cwDist 0 ((m : ℝ) * (twoPi / 111)) = ((111 - m : ℕ) : ℝ) * (twoPi / 111) := by
    rw [cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right, hsub, wrapAngle_sub_wrapAngle_right]
    have hlt : ((111 - m : ℕ) : ℝ) * (twoPi / 111) < twoPi := by
      have : ((111 - m : ℕ) : ℝ) < 111 := by exact_mod_cast (by omega : 111 - m < 111)
      nlinarith [twoPi_pos, div_mul_cancel₀ twoPi (by norm_num : (111 : ℝ) ≠ 0)]
    have hsimp : (0 : ℝ) - (0 - ((111 - m : ℕ) : ℝ) * (twoPi / 111)) =
        ((111 - m : ℕ) : ℝ) * (twoPi / 111) := by ring
    rw [hsimp, wrapAngle_eq_self h0 hlt]
  have hne : wrapAngle 0 ≠ wrapAngle ((m : ℝ) * (twoPi / 111)) := by
    intro h
    have h0' := (cwDist_eq_zero_iff 0 _).mpr h
    rw [hcw] at h0'
    have hpos : 0 < ((111 - m : ℕ) : ℝ) * (twoPi / 111) :=
      mul_pos (by exact_mod_cast (by omega : 0 < 111 - m)) (div_pos twoPi_pos (by norm_num))
    linarith
  have hsum := ccwDist_add_cwDist hne
  rw [hcw] at hsum
  have hcast : ((111 - m : ℕ) : ℝ) = 111 - (m : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hccw_val : ccwDist 0 ((m : ℝ) * (twoPi / 111)) = (m : ℝ) * (twoPi / 111) := by
    rw [hcast] at hsum; linarith
  rw [arcDist_eq_min, hcw, hccw_val, min_eq_right]
  have hle : ((111 - m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 111 - m ≤ m)
  exact mul_le_mul_of_nonneg_right hle (div_nonneg twoPi_pos.le (by norm_num))

/-- **Formalization Note counterexample for Lemma 3.2 without `S_≡` (`paper.md:93`)**:
For the 3-feature non-uniform instance `nonUniformCounterexampleInstance` in
`C^free O^free S_≢ A_≡^locked` (with pairwise distinct feature radii), there exists a
leader-length minimal raw labeling `L₀` that is NOT crossing-free (leaders `0` and `1` intersect
at `(12, 101 · 2π/111)`). -/
theorem lemma_3_2_nonUniform_counterexample :
    DistinctRadii nonUniformCounterexampleInstance ∧
    ∃ L₀ : RawLabeling nonUniformCounterexampleInstance,
      IsMinRawLabeling nonUniformCounterexampleInstance L₀ ∧
      ¬ L₀.IsCrossingFree := by
  have hdr : DistinctRadii nonUniformCounterexampleInstance := by
    rw [distinctRadii_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [nonUniformCounterexampleInstance] at hij ⊢
  let inst := nonUniformCounterexampleInstance
  set α : ℝ := twoPi / 111
  have hα_pos : 0 < α := div_pos twoPi_pos (by norm_num)
  have hspan0 : inst.labelAngleSpan 0 = 10 * α := by
    rw [OrbitalInstance.labelAngleSpan_eq]; simp [inst, nonUniformCounterexampleInstance, α]; ring
  have hspan1 : inst.labelAngleSpan 1 = 1 * α := by
    rw [OrbitalInstance.labelAngleSpan_eq]; simp [inst, nonUniformCounterexampleInstance, α]
  have hspan2 : inst.labelAngleSpan 2 = 100 * α := by
    rw [OrbitalInstance.labelAngleSpan_eq]; simp [inst, nonUniformCounterexampleInstance, α]; ring
  have hα_lt2 : 2 * α < twoPi := by dsimp only [α]; linarith [twoPi_pos]
  let ord₀ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) (2 : Fin 3)
  let L₀ : RawLabeling inst :=
    ⟨0, ord₀, fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one,
      fun i => if i = 1 then .cw else .ccw⟩
  have hL₀_ports :
      L₀.portAngle 2 = 0 ∧ L₀.portAngle 1 = 100 * α ∧ L₀.portAngle 0 = 101 * α := by
    have h0 : ord₀.symm 2 = 0 := by decide
    have h1 : ord₀.symm 1 = 1 := by decide
    have h2 : ord₀.symm 0 = 2 := by decide
    have hs0 : inst.prefixAngle ord₀ 0 = 0 := by
      rw [OrbitalInstance.prefixAngle_eq]; simp
    have hs1 : inst.prefixAngle ord₀ 1 = 100 * α := by
      rw [OrbitalInstance.prefixAngle_eq]
      have hf : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val) = {0} := by decide
      rw [hf, Finset.sum_singleton]
      have : ord₀ 0 = 2 := by decide
      rw [this, hspan2]
    have hs2 : inst.prefixAngle ord₀ 2 = 101 * α := by
      rw [OrbitalInstance.prefixAngle_eq]
      have hf : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val) = {0, 1} := by decide
      rw [hf, Finset.sum_pair (by decide)]
      have ho0 : ord₀ 0 = 2 := by decide
      have ho1 : ord₀ 1 = 1 := by decide
      rw [ho0, ho1, hspan2, hspan1]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
      simp only [L₀, h0, hs0, zero_mul, add_zero]
    · rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
      simp only [L₀, h1, hs1, zero_mul, add_zero, zero_add]
    · rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq]
      simp only [L₀, h2, hs2, zero_mul, add_zero, zero_add]
  have hL₀_len : L₀.totalLength = 3 * inst.disk.radius - 26 + 24 * α := by
    have horb0 : (L₀.leader 0).orbitalAngle = 0 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      simp only [L₀, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, directedAngle_ccw]
      rw [hL₀_ports.2.2]
      exact ccwDist_self _
    have horb2 : (L₀.leader 2).orbitalAngle = 0 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      simp only [L₀, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, directedAngle_ccw]
      rw [hL₀_ports.1]
      exact ccwDist_self _
    have horb1 : (L₀.leader 1).orbitalAngle = 2 * α := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      simp only [L₀, ↓reduceIte, directedAngle_cw]
      rw [hL₀_ports.2.1, cwDist_eq_wrapAngle]
      have hsub : (inst.features 1).angle - 100 * α = 2 * α := by
        simp only [inst, nonUniformCounterexampleInstance, α]; ring
      rw [hsub, wrapAngle_eq_self (by positivity) hα_lt2]
    rw [RawLabeling.totalLength_eq, Fin.sum_univ_three,
      Leader.length_eq, Leader.length_eq, Leader.length_eq,
      leaderLengthFn_eq, leaderLengthFn_eq, leaderLengthFn_eq,
      horb0, horb1, horb2]
    change (inst.disk.radius - 1 + 1 * 0) + (inst.disk.radius - 12 + 12 * (2 * α)) +
      (inst.disk.radius - 13 + 13 * 0) = _
    ring
  refine ⟨hdr, L₀, (isMinRawLabeling_iff _ _).mpr
    ⟨(RawLabeling.satisfiesCOSA_iff _).mpr ⟨trivial, trivial, fun _ => rfl⟩, ?_⟩, ?_⟩
  · intro L hcosa
    rw [RawLabeling.satisfiesCOSA_iff] at hcosa
    have hρ : ∀ i, L.ratios i = 0 := hcosa.2.2
    have hgap : arcDist (L.portAngle 2) (L.portAngle 1) = 11 * α ∨
        arcDist (L.portAngle 2) (L.portAngle 1) = 1 * α := by
      have hshift (a b : ℝ) : arcDist (L.baseAngle + a) (L.baseAngle + b) = arcDist 0 (b - a) := by
        rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
          cwDist_eq_wrapAngle, cwDist_eq_wrapAngle]
        have h1 : L.baseAngle + b - (L.baseAngle + a) = b - a - 0 := by ring
        have h2 : L.baseAngle + a - (L.baseAngle + b) = 0 - (b - a) := by ring
        rw [h1, h2]
      have hp (i : Fin 3) : L.portAngle i =
          L.baseAngle + inst.prefixAngle L.order (L.order.symm i) := by
        rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq, hρ i, zero_mul, add_zero]
      rw [hp 2, hp 1, hshift]
      have hperm_cases :
          inst.prefixAngle L.order (L.order.symm 1) -
            inst.prefixAngle L.order (L.order.symm 2) = 100 * α ∨
          inst.prefixAngle L.order (L.order.symm 1) -
            inst.prefixAngle L.order (L.order.symm 2) = -(11 * α) ∨
          inst.prefixAngle L.order (L.order.symm 1) -
            inst.prefixAngle L.order (L.order.symm 2) = 110 * α ∨
          inst.prefixAngle L.order (L.order.symm 1) -
            inst.prefixAngle L.order (L.order.symm 2) = -(1 * α) := by
        have h012 : ∀ p : Equiv.Perm (Fin 3),
            (p 0 = 2 ∧ p 1 = 1 ∧ p 2 = 0) ∨ (p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 2) ∨
            (p 0 = 0 ∧ p 1 = 2 ∧ p 2 = 1) ∨ (p 0 = 2 ∧ p 1 = 0 ∧ p 2 = 1) ∨
            (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2) ∨ (p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0) := by
          intro p
          have h01 : p 0 ≠ p 1 := p.injective.ne (by decide)
          have h02 : p 0 ≠ p 2 := p.injective.ne (by decide)
          have h12 : p 1 ≠ p 2 := p.injective.ne (by decide)
          generalize hp0 : p 0 = a at h01 h02
          generalize hp1 : p 1 = b at h01 h12
          generalize hp2 : p 2 = c at h02 h12
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h01 h02 h12 ⊢
        have hpref0 : inst.prefixAngle L.order 0 = 0 := by
          rw [OrbitalInstance.prefixAngle_eq]; simp
        have hpref1 : inst.prefixAngle L.order 1 = inst.labelAngleSpan (L.order 0) := by
          rw [OrbitalInstance.prefixAngle_eq]
          have hf : (Finset.univ.filter fun j : Fin 3 => j.val < (1 : Fin 3).val) = {0} := by decide
          rw [hf, Finset.sum_singleton]
        have hpref2 : inst.prefixAngle L.order 2 =
            inst.labelAngleSpan (L.order 0) + inst.labelAngleSpan (L.order 1) := by
          rw [OrbitalInstance.prefixAngle_eq]
          have hf : (Finset.univ.filter fun j : Fin 3 => j.val < (2 : Fin 3).val) = {0, 1} := by
            decide
          rw [hf, Finset.sum_pair (by decide)]
        rcases h012 L.order with
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · left
          have s1 : L.order.symm 1 = 1 := L.order.symm_apply_eq.mpr h1.symm
          have s2 : L.order.symm 2 = 0 := L.order.symm_apply_eq.mpr h0.symm
          rw [s1, s2, hpref1, hpref0, h0, hspan2]; ring
        · right; left
          have s1 : L.order.symm 1 = 0 := L.order.symm_apply_eq.mpr h0.symm
          have s2 : L.order.symm 2 = 2 := L.order.symm_apply_eq.mpr h2.symm
          rw [s1, s2, hpref0, hpref2, h0, h1, hspan1, hspan0]; ring
        · left
          have s1 : L.order.symm 1 = 2 := L.order.symm_apply_eq.mpr h2.symm
          have s2 : L.order.symm 2 = 1 := L.order.symm_apply_eq.mpr h1.symm
          rw [s1, s2, hpref2, hpref1, h1, hspan2]; ring
        · right; right; left
          have s1 : L.order.symm 1 = 2 := L.order.symm_apply_eq.mpr h2.symm
          have s2 : L.order.symm 2 = 0 := L.order.symm_apply_eq.mpr h0.symm
          rw [s1, s2, hpref2, hpref0, h0, h1, hspan2, hspan0]; ring
        · right; right; right
          have s1 : L.order.symm 1 = 1 := L.order.symm_apply_eq.mpr h1.symm
          have s2 : L.order.symm 2 = 2 := L.order.symm_apply_eq.mpr h2.symm
          rw [s1, s2, hpref1, hpref2, h1, hspan1]; ring
        · right; right; right
          have s1 : L.order.symm 1 = 0 := L.order.symm_apply_eq.mpr h0.symm
          have s2 : L.order.symm 2 = 1 := L.order.symm_apply_eq.mpr h1.symm
          rw [s1, s2, hpref0, hpref1, h0, hspan1]; ring
      have harc_neg (x : ℝ) : arcDist 0 (-x) = arcDist 0 x := by
        rw [arcDist_eq_min, arcDist_eq_min, ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle,
          cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, min_comm]
        simp only [sub_neg_eq_add, zero_add, sub_zero, zero_sub]
      rcases hperm_cases with h | h | h | h
      · left; rw [h]
        simpa [α] using nonUniform_arcDist_complement 100 (by omega) (by omega)
      · left; rw [h, harc_neg]
        simpa [α] using nonUniform_arcDist_small 11 (by omega) (by omega)
      · right; rw [h]
        simpa [α] using nonUniform_arcDist_complement 110 (by omega) (by omega)
      · right; rw [h, harc_neg]
        simpa [α] using nonUniform_arcDist_small 1 (by omega) (by omega)
    have hfeat_dist : arcDist 0 (102 * α) = 9 * α := by
      simpa [α] using nonUniform_arcDist_complement 102 (by omega) (by omega)
    have hθ1 : arcDist (102 * α) (L.portAngle 1) ≤ (L.leader 1).orbitalAngle := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      exact arcDist_le_directedAngle _ _ _
    have hθ2 : arcDist 0 (L.portAngle 2) ≤ (L.leader 2).orbitalAngle := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir]
      exact arcDist_le_directedAngle _ _ _
    have hsum_ge : 2 * α ≤ (L.leader 1).orbitalAngle + (L.leader 2).orbitalAngle := by
      rcases hgap with h11 | h1
      · have ht1 := arcDist_triangle (L.portAngle 2) 0 (L.portAngle 1)
        have ht2 := arcDist_triangle 0 (102 * α) (L.portAngle 1)
        rw [h11, arcDist_comm (L.portAngle 2) 0] at ht1
        rw [hfeat_dist] at ht2
        linarith
      · have ht1 := arcDist_triangle 0 (L.portAngle 2) (102 * α)
        have ht2 := arcDist_triangle (L.portAngle 2) (L.portAngle 1) (102 * α)
        rw [hfeat_dist] at ht1
        rw [h1, arcDist_comm (L.portAngle 1) (102 * α)] at ht2
        linarith
    have h0nn : 0 ≤ (L.leader 0).orbitalAngle := (L.leader 0).orbitalAngle_nonneg
    have h2nn : 0 ≤ (L.leader 2).orbitalAngle := (L.leader 2).orbitalAngle_nonneg
    rw [hL₀_len, RawLabeling.totalLength_eq, Fin.sum_univ_three,
      Leader.length_eq, Leader.length_eq, Leader.length_eq,
      leaderLengthFn_eq, leaderLengthFn_eq, leaderLengthFn_eq]
    change 3 * inst.disk.radius - 26 + 24 * α ≤
      (inst.disk.radius - 1 + 1 * (L.leader 0).orbitalAngle) +
      (inst.disk.radius - 12 + 12 * (L.leader 1).orbitalAngle) +
      (inst.disk.radius - 13 + 13 * (L.leader 2).orbitalAngle)
    linarith
  · intro hcf
    rw [RawLabeling.isCrossingFree_iff] at hcf
    have hdisj := hcf 0 1 (by decide)
    have hne : (inst.features 0).radius ≠ (inst.features 1).radius := by
      simp [inst, nonUniformCounterexampleInstance]
    rw [disjoint_leaderTrace_iff_of_ne_radius hne] at hdisj
    have hlt : (inst.features 0).radius < (inst.features 1).radius := by
      simp [inst, nonUniformCounterexampleInstance]
    apply hdisj.2.2 hlt
    rw [onArc_iff, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
      RawLabeling.leader_portAngle, RawLabeling.leader_dir]
    simp only [L₀, ↓reduceIte, directedAngle_cw, hL₀_ports.2.2, hL₀_ports.2.1]
    rw [cwDist_eq_wrapAngle, cwDist_eq_wrapAngle]
    have h1 : (inst.features 1).angle - 101 * α = 1 * α := by
      simp only [inst, nonUniformCounterexampleInstance, α]; ring
    have h2 : (inst.features 1).angle - 100 * α = 2 * α := by
      simp only [inst, nonUniformCounterexampleInstance, α]; ring
    rw [h1, h2, wrapAngle_eq_self (by positivity) (by linarith),
      wrapAngle_eq_self (by positivity) hα_lt2]
    linarith

end Papers.arxiv_2403_19052
