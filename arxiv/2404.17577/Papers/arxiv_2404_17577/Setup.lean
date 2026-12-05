module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Metric Geometry, Decay Functions, and Regularity (`arxiv-2404.17577`)

Section 2.1–2.2 metric-space and decay-function preliminaries on countable metric spaces `(Γ, d)`:
- Finite-subset distance `setDist`, diameter `setDiam`, `r`-inflation `inflationSet`, and
  restricted inflation `localInflation`.
- Decay functions `IsFFunction`, uniform norm `fNorm`, convolution constant `convConst`,
  ball/inflation finsets `ballFinset` / `inflationFinset`, exponential tilts `expTilt`, and tail
  decay function `tailDecay`.
- Volume and surface regularity `IsNuRegular` and `IsNuSurfaceRegular`, including `(283)-(284)`
  showing `ν`-surface regularity implies `ν`-regularity with constant `1 + κ`.
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2404_17577

/-! ### 1. Distances, diameters, and inflations on finite subsets of `(Γ, d)` -/

section MetricFinsets

variable {Γ : Type*} [MetricSpace Γ]

/-- Distance `d(X, Y) = inf_{x ∈ X, y ∈ Y} dist x y` between finite subsets `X, Y : Finset Γ`
(defaulting to `0` when `X` or `Y` is empty). -/
def setDist (X Y : Finset Γ) : ℝ :=
  if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h (fun p ↦ dist p.1 p.2) else 0

lemma setDist_def (X Y : Finset Γ) :
    setDist X Y =
      if h : (X ×ˢ Y).Nonempty then (X ×ˢ Y).inf' h (fun p ↦ dist p.1 p.2) else 0 := (rfl)

lemma setDist_nonneg (X Y : Finset Γ) : 0 ≤ setDist X Y := by
  rw [setDist_def]
  split_ifs with h
  · exact Finset.le_inf' h _ (fun _ _ ↦ dist_nonneg)
  · exact le_rfl

lemma setDist_le {X Y : Finset Γ} {x y : Γ} (hx : x ∈ X) (hy : y ∈ Y) :
    setDist X Y ≤ dist x y := by
  have hne : (X ×ˢ Y).Nonempty := ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
  simp only [setDist_def, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun p : Γ × Γ ↦ dist p.1 p.2)
    (show (x, y) ∈ X ×ˢ Y from Finset.mem_product.mpr ⟨hx, hy⟩)

lemma le_setDist_iff {X Y : Finset Γ} (hX : X.Nonempty) (hY : Y.Nonempty) (r : ℝ) :
    r ≤ setDist X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y := by
  have hne : (X ×ˢ Y).Nonempty := hX.product hY
  simp only [setDist_def, hne, ↓reduceDIte, Finset.le_inf'_iff]
  refine ⟨fun h x hx y hy ↦ h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩), ?_⟩
  rintro h ⟨x, y⟩ hxy
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  exact h x hx y hy

lemma lt_setDist_iff {X Y : Finset Γ} (hX : X.Nonempty) (hY : Y.Nonempty) (r : ℝ) :
    r < setDist X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, r < dist x y := by
  have hne : (X ×ˢ Y).Nonempty := hX.product hY
  simp only [setDist_def, hne, ↓reduceDIte, Finset.lt_inf'_iff]
  refine ⟨fun h x hx y hy ↦ h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩), ?_⟩
  rintro h ⟨x, y⟩ hxy
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  exact h x hx y hy

lemma setDist_comm (X Y : Finset Γ) : setDist X Y = setDist Y X := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [setDist_def]
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp [setDist_def]
  refine le_antisymm ?_ ?_
  · rw [le_setDist_iff hY hX]
    intro y hy x hx
    rw [dist_comm]
    exact setDist_le hx hy
  · rw [le_setDist_iff hX hY]
    intro x hx y hy
    rw [dist_comm]
    exact setDist_le hy hx

lemma setDist_mono {X X' Y Y' : Finset Γ} (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (hX' : X'.Nonempty) (hY' : Y'.Nonempty) :
    setDist X Y ≤ setDist X' Y' := by
  rw [le_setDist_iff hX' hY']
  intro x hx y hy
  exact setDist_le (hX hx) (hY hy)

lemma setDist_pos_of_disjoint {X Y : Finset Γ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdisj : Disjoint X Y) : 0 < setDist X Y := by
  rw [lt_setDist_iff hX hY]
  intro x hx y hy
  exact dist_pos.mpr fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)

/-- Diameter `diam(Z) = sup_{x, y ∈ Z} dist x y` of a finite subset `Z : Finset Γ`. -/
def setDiam (Z : Finset Γ) : ℝ :=
  if h : (Z ×ˢ Z).Nonempty then (Z ×ˢ Z).sup' h (fun p ↦ dist p.1 p.2) else 0

lemma setDiam_def (Z : Finset Γ) :
    setDiam Z =
      if h : (Z ×ˢ Z).Nonempty then (Z ×ˢ Z).sup' h (fun p ↦ dist p.1 p.2) else 0 := (rfl)

lemma setDiam_nonneg (Z : Finset Γ) : 0 ≤ setDiam Z := by
  rw [setDiam_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact le_trans dist_nonneg (Finset.le_sup' (fun p : Γ × Γ ↦ dist p.1 p.2) hp)
  · exact le_rfl

lemma dist_le_setDiam {Z : Finset Γ} {x y : Γ} (hx : x ∈ Z) (hy : y ∈ Z) :
    dist x y ≤ setDiam Z := by
  have hne : (Z ×ˢ Z).Nonempty := ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
  simp only [setDiam_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Γ × Γ ↦ dist p.1 p.2)
    (show (x, y) ∈ Z ×ˢ Z from Finset.mem_product.mpr ⟨hx, hy⟩)

lemma exists_dist_gt_half_of_lt_setDiam {Z : Finset Γ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < setDiam Z) (x : Γ) : ∃ y ∈ Z, R / 2 < dist x y := by
  rw [setDiam_def] at hR
  split_ifs at hR with hne
  · obtain ⟨⟨a, b⟩, hab, heq⟩ := (Z ×ˢ Z).exists_mem_eq_sup' hne (fun p ↦ dist p.1 p.2)
    rw [heq] at hR
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    by_contra! hle
    have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
    rw [dist_comm a x] at htri
    linarith [hle a ha, hle b hb]
  · linarith

/-- The `r`-inflation `X(r) = { y ∈ Γ | ∃ x ∈ X, dist y x ≤ r }` as a `Set Γ`. -/
def inflationSet (X : Finset Γ) (r : ℝ) : Set Γ :=
  { y : Γ | ∃ x ∈ X, dist y x ≤ r }

lemma inflationSet_def (X : Finset Γ) (r : ℝ) :
    inflationSet X r = { y : Γ | ∃ x ∈ X, dist y x ≤ r } := (rfl)

lemma mem_inflationSet {X : Finset Γ} {r : ℝ} {y : Γ} :
    y ∈ inflationSet X r ↔ ∃ x ∈ X, dist y x ≤ r := by
  rw [inflationSet_def, Set.mem_ofPred_eq]

lemma subset_inflationSet {X : Finset Γ} {r : ℝ} (hr : 0 ≤ r) :
    (X : Set Γ) ⊆ inflationSet X r :=
  fun x hx ↦ mem_inflationSet.mpr ⟨x, hx, by simpa using hr⟩

/-- The finite subsystem `X(r)_Λ = X(r) ∩ Λ` inside a finite region `Λ : Finset Γ`. -/
def localInflation (Λ X : Finset Γ) (r : ℝ) : Finset Γ :=
  Λ.filter fun y ↦ ∃ x ∈ X, dist y x ≤ r

@[simp]
lemma mem_localInflation {Λ X : Finset Γ} {r : ℝ} {y : Γ} :
    y ∈ localInflation Λ X r ↔ y ∈ Λ ∧ ∃ x ∈ X, dist y x ≤ r := by
  simp [localInflation]

lemma localInflation_subset {Λ X : Finset Γ} {r : ℝ} :
    localInflation Λ X r ⊆ Λ :=
  Finset.filter_subset _ _

lemma subset_localInflation {Λ X : Finset Γ} {r : ℝ} (hX : X ⊆ Λ) (hr : 0 ≤ r) :
    X ⊆ localInflation Λ X r :=
  fun x hx ↦ mem_localInflation.mpr ⟨hX hx, x, hx, by simpa using hr⟩

lemma localInflation_union [DecidableEq Γ] {Λ X Y : Finset Γ} {r : ℝ} :
    localInflation Λ (X ∪ Y) r = localInflation Λ X r ∪ localInflation Λ Y r := by
  ext z
  simp only [mem_localInflation, Finset.mem_union]
  constructor
  · rintro ⟨hzΛ, x, hx | hx, hzx⟩
    · exact Or.inl ⟨hzΛ, x, hx, hzx⟩
    · exact Or.inr ⟨hzΛ, x, hx, hzx⟩
  · rintro (⟨hzΛ, x, hx, hzx⟩ | ⟨hzΛ, x, hx, hzx⟩)
    · exact ⟨hzΛ, x, Or.inl hx, hzx⟩
    · exact ⟨hzΛ, x, Or.inr hx, hzx⟩

lemma disjoint_localInflation_of_two_mul_lt_setDist {Λ X Y : Finset Γ} {r : ℝ}
    (hdisj : 2 * r < setDist X Y) :
    Disjoint (localInflation Λ X r) (localInflation Λ Y r) := by
  rw [Finset.disjoint_left]
  intro z hzX hzY
  obtain ⟨_, x, hx, hzx⟩ := mem_localInflation.mp hzX
  obtain ⟨_, y, hy, hzy⟩ := mem_localInflation.mp hzY
  have hxy : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at hxy
  have hle : setDist X Y ≤ dist x y := setDist_le hx hy
  linarith

lemma r_lt_setDist_of_disjoint_localInflation {Λ X Z : Finset Γ} {r : ℝ}
    (hZ : Z ⊆ Λ) (hZne : Z.Nonempty) (hXne : X.Nonempty)
    (hdisj : Disjoint Z (localInflation Λ X r)) :
    r < setDist X Z := by
  rw [lt_setDist_iff hXne hZne]
  intro x hx z hz
  by_contra! hle
  have hz_mem : z ∈ localInflation Λ X r :=
    mem_localInflation.mpr ⟨hZ hz, x, hx, by rwa [dist_comm]⟩
  exact Finset.disjoint_left.mp hdisj hz hz_mem

lemma setDist_localInflation_ge_of_diam {Λ X Z : Finset Γ} {r R : ℝ}
    (hZ : Z ⊆ Λ) (hXne : X.Nonempty) (hZ_not : ¬ Z ⊆ localInflation Λ X r)
    (hdiam : setDiam Z ≤ R) :
    r - R < setDist X Z := by
  obtain ⟨z₀, hz₀Z, hz₀_not⟩ := Finset.not_subset.mp hZ_not
  have hZne : Z.Nonempty := ⟨z₀, hz₀Z⟩
  rw [lt_setDist_iff hXne hZne]
  intro x hx z hz
  have hz₀_gt : r < dist z₀ x := by
    by_contra! hle
    exact hz₀_not (mem_localInflation.mpr ⟨hZ hz₀Z, x, hx, hle⟩)
  have htri : dist z₀ x ≤ dist z₀ z + dist z x := dist_triangle z₀ z x
  rw [dist_comm z x] at htri
  have hz₀z : dist z₀ z ≤ R := (dist_le_setDiam hz₀Z hz).trans hdiam
  linarith

end MetricFinsets

/-! ### 2. Decay functions (`F`-functions), convolution constant, tilts, and `G(r)` -/

section DecayFunctions

/-- An `F`-function on `(Γ, d)`: a positive non-increasing function `F : [0, ∞) → (0, ∞)` that is
uniformly summable and satisfies the convolution condition `(234)`. -/
structure IsFFunction {Γ : Type*} [MetricSpace Γ] [Countable Γ] (F : ℝ → ℝ) : Prop where
  pos : ∀ ⦃r : ℝ⦄, 0 ≤ r → 0 < F r
  antitone : AntitoneOn F (Set.Ici 0)
  summable_dist : ∀ x : Γ, Summable fun y : Γ ↦ F (dist x y)
  bddAbove_sum : BddAbove (Set.range fun x : Γ ↦ ∑' y : Γ, F (dist x y))
  conv_cond : ∃ C : ℝ, 0 < C ∧ ∀ x y : Γ,
    ∑' z : Γ, F (dist x z) * F (dist z y) ≤ C * F (dist x y)

variable {Γ : Type*} [MetricSpace Γ]

/-- Uniform norm `‖F‖ = sup_{x ∈ Γ} ∑_{y ∈ Γ} F(d(x, y))` of an `F`-function. -/
def fNorm (F : ℝ → ℝ) : ℝ :=
  ⨆ x : Γ, ∑' y : Γ, F (dist x y)

lemma fNorm_def (F : ℝ → ℝ) : fNorm (Γ := Γ) F = ⨆ x : Γ, ∑' y : Γ, F (dist x y) := (rfl)

lemma fNorm_nonneg [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) :
    0 ≤ fNorm (Γ := Γ) F := by
  rcases isEmpty_or_nonempty Γ with _ | hne
  · simp [fNorm_def]
  · obtain ⟨x₀⟩ := hne
    refine le_trans ?_ (le_ciSup hF.bddAbove_sum x₀)
    exact tsum_nonneg fun _ ↦ (hF.pos dist_nonneg).le

lemma tsum_dist_le_fNorm [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) (x : Γ) :
    ∑' y : Γ, F (dist x y) ≤ fNorm (Γ := Γ) F :=
  le_ciSup hF.bddAbove_sum x

lemma F_zero_le_fNorm [Countable Γ] [Nonempty Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) :
    F 0 ≤ fNorm (Γ := Γ) F := by
  obtain ⟨x⟩ := ‹Nonempty Γ›
  calc F 0 = F (dist x x) := by simp
    _ ≤ ∑' y : Γ, F (dist x y) :=
      (hF.summable_dist x).le_tsum x (fun _ _ ↦ (hF.pos dist_nonneg).le)
    _ ≤ fNorm (Γ := Γ) F := tsum_dist_le_fNorm hF x

lemma fNorm_pos [Countable Γ] [Nonempty Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) :
    0 < fNorm (Γ := Γ) F :=
  lt_of_lt_of_le (hF.pos le_rfl) (F_zero_le_fNorm hF)

lemma summable_mul_dist [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) (x y : Γ) :
    Summable fun z : Γ ↦ F (dist x z) * F (dist z y) := by
  have hsumy : Summable fun z : Γ ↦ F (dist z y) :=
    (hF.summable_dist y).congr fun z ↦ by rw [dist_comm]
  have hle : ∀ z : Γ, ‖F (dist x z) * F (dist z y)‖ ≤ F 0 * F (dist z y) := fun z ↦ by
    have hxz0 : 0 ≤ F (dist x z) := (hF.pos dist_nonneg).le
    have hzy0 : 0 ≤ F (dist z y) := (hF.pos dist_nonneg).le
    have hxz : F (dist x z) ≤ F 0 := hF.antitone (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr dist_nonneg) dist_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg hxz0 hzy0)]
    exact mul_le_mul_of_nonneg_right hxz hzy0
  exact (hsumy.mul_left (F 0)).of_norm_bounded hle

/-- Convolution constant `C_F` defined as the infimum of admissible constants `C > 0`
in `(234)`. -/
def convConst (F : ℝ → ℝ) : ℝ :=
  sInf { C : ℝ | 0 < C ∧ ∀ x y : Γ, ∑' z : Γ, F (dist x z) * F (dist z y) ≤ C * F (dist x y) }

lemma convConst_def (F : ℝ → ℝ) :
    convConst (Γ := Γ) F =
      sInf { C : ℝ | 0 < C ∧ ∀ x y : Γ,
        ∑' z : Γ, F (dist x z) * F (dist z y) ≤ C * F (dist x y) } := (rfl)

lemma convConst_le_of_admissible [Countable Γ] {F : ℝ → ℝ} [Nonempty Γ]
    (hF : IsFFunction (Γ := Γ) F) {C : ℝ} (hC : 0 < C)
    (hconv : ∀ x y : Γ, ∑' z : Γ, F (dist x z) * F (dist z y) ≤ C * F (dist x y)) :
    convConst (Γ := Γ) F ≤ C := by
  obtain ⟨x₀⟩ := ‹Nonempty Γ›
  refine csInf_le ⟨F 0, ?_⟩ ⟨hC, hconv⟩
  rintro C' ⟨_, hC'⟩
  have h0 : F 0 * F 0 ≤ ∑' z : Γ, F (dist x₀ z) * F (dist z x₀) := by
    have hx₀ : F (dist x₀ x₀) * F (dist x₀ x₀) ≤ ∑' z : Γ, F (dist x₀ z) * F (dist z x₀) :=
      (summable_mul_dist hF x₀ x₀).le_tsum x₀
        (fun _ _ ↦ mul_nonneg (hF.pos dist_nonneg).le (hF.pos dist_nonneg).le)
    simpa using hx₀
  have h1 : F 0 * F 0 ≤ C' * F 0 := by simpa using h0.trans (hC' x₀ x₀)
  exact le_of_mul_le_mul_right h1 (hF.pos le_rfl)

lemma F_zero_le_convConst [Countable Γ] [Nonempty Γ] {F : ℝ → ℝ}
    (hF : IsFFunction (Γ := Γ) F) :
    F 0 ≤ convConst (Γ := Γ) F := by
  obtain ⟨x₀⟩ := ‹Nonempty Γ›
  refine le_csInf ⟨hF.conv_cond.choose, hF.conv_cond.choose_spec⟩ ?_
  rintro C ⟨_, hC⟩
  have h0 : F 0 * F 0 ≤ ∑' z : Γ, F (dist x₀ z) * F (dist z x₀) := by
    have hx₀ : F (dist x₀ x₀) * F (dist x₀ x₀) ≤ ∑' z : Γ, F (dist x₀ z) * F (dist z x₀) :=
      (summable_mul_dist hF x₀ x₀).le_tsum x₀
        (fun _ _ ↦ mul_nonneg (hF.pos dist_nonneg).le (hF.pos dist_nonneg).le)
    simpa using hx₀
  have h1 : F 0 * F 0 ≤ C * F 0 := by simpa using h0.trans (hC x₀ x₀)
  exact le_of_mul_le_mul_right h1 (hF.pos le_rfl)

lemma convConst_pos [Countable Γ] [Nonempty Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) :
    0 < convConst (Γ := Γ) F :=
  lt_of_lt_of_le (hF.pos le_rfl) (F_zero_le_convConst hF)

lemma tsum_mul_le_convConst [Countable Γ] {F : ℝ → ℝ}
    (hF : IsFFunction (Γ := Γ) F) (x y : Γ) :
    ∑' z : Γ, F (dist x z) * F (dist z y) ≤ convConst (Γ := Γ) F * F (dist x y) := by
  have hFxy : 0 < F (dist x y) := hF.pos dist_nonneg
  rw [← div_le_iff₀ hFxy]
  refine le_csInf ⟨hF.conv_cond.choose, hF.conv_cond.choose_spec⟩ ?_
  rintro C ⟨_, hC⟩
  exact (div_le_iff₀ hFxy).mpr (hC x y)

/-- Closed ball finiteness follows automatically from any `F`-function since `F(r) > 0`. -/
lemma closedBall_finite_of_isFFunction [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    (x : Γ) (r : ℝ) : (Metric.closedBall x r).Finite := by
  by_contra hinf
  have : Infinite (Metric.closedBall x r) := Set.infinite_coe_iff.mpr hinf
  let r' : ℝ := max r 0
  have hc : 0 < F r' := hF.pos (le_max_right r 0)
  let N : ℕ := Nat.floor (fNorm (Γ := Γ) F / F r') + 1
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (Metric.closedBall x r) N
  let S' : Finset Γ := S.map ⟨Subtype.val, Subtype.coe_injective⟩
  have hS'_card : S'.card = N := by simp [S', hS]
  have hsum : (N : ℝ) * F r' ≤ ∑ y ∈ S', F (dist x y) := by
    have hterm : ∀ y ∈ S', F r' ≤ F (dist x y) := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨⟨y, hyB⟩, _, rfl⟩
      have hdy : dist x y ≤ r' := by
        rw [dist_comm]
        exact (Metric.mem_closedBall.mp hyB).trans (le_max_left r 0)
      exact hF.antitone (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr (le_max_right r 0)) hdy
    calc (N : ℝ) * F r' = ∑ _y ∈ S', F r' := by simp [hS'_card]
      _ ≤ ∑ y ∈ S', F (dist x y) := Finset.sum_le_sum hterm
  have hle_norm : ∑ y ∈ S', F (dist x y) ≤ fNorm (Γ := Γ) F := by
    calc ∑ y ∈ S', F (dist x y) ≤ ∑' y : Γ, F (dist x y) :=
          (hF.summable_dist x).sum_le_tsum S' (fun _ _ ↦ (hF.pos dist_nonneg).le)
      _ ≤ fNorm (Γ := Γ) F := tsum_dist_le_fNorm hF x
  have hN_le : (N : ℝ) ≤ fNorm (Γ := Γ) F / F r' :=
    (le_div_iff₀ hc).mpr (hsum.trans hle_norm)
  have hfloor : fNorm (Γ := Γ) F / F r' < (N : ℝ) := by
    dsimp [N]
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

/-- Closed ball centered at `x` of radius `r` as a `Finset Γ`, for any `F`-function `F`. -/
def ballFinset [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) (x : Γ) (r : ℝ) :
    Finset Γ :=
  (closedBall_finite_of_isFFunction hF x r).toFinset

@[simp]
lemma mem_ballFinset [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {x y : Γ} {r : ℝ} :
    y ∈ ballFinset hF x r ↔ dist y x ≤ r := by
  simp [ballFinset, Metric.mem_closedBall]

/-- Full `r`-inflation `X(r)` as a `Finset Γ` for any `F`-function `F`. -/
def inflationFinset [Countable Γ] [DecidableEq Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    (X : Finset Γ) (r : ℝ) : Finset Γ :=
  X.biUnion fun x ↦ ballFinset hF x r

@[simp]
lemma mem_inflationFinset [Countable Γ] [DecidableEq Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {X : Finset Γ} {r : ℝ} {y : Γ} :
    y ∈ inflationFinset hF X r ↔ ∃ x ∈ X, dist y x ≤ r := by
  simp [inflationFinset]

lemma localInflation_subset_inflationFinset [Countable Γ] [DecidableEq Γ] {F : ℝ → ℝ}
    (hF : IsFFunction (Γ := Γ) F) (Λ X : Finset Γ) (r : ℝ) :
    localInflation Λ X r ⊆ inflationFinset hF X r := by
  intro y hy
  rw [mem_localInflation] at hy
  exact (mem_inflationFinset hF).mpr hy.2

/-- Exponentially tilted decay function `F_a(r) = exp (-a r) * F(r)`. -/
def expTilt (F : ℝ → ℝ) (a r : ℝ) : ℝ :=
  Real.exp (-a * r) * F r

lemma expTilt_def (F : ℝ → ℝ) (a r : ℝ) :
    expTilt F a r = Real.exp (-a * r) * F r := (rfl)

lemma isFFunction_expTilt [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {a : ℝ}
    (ha : 0 ≤ a) :
    IsFFunction (Γ := Γ) (expTilt F a) where
  pos _ hr := mul_pos (Real.exp_pos _) (hF.pos hr)
  antitone _ hr _ hs hrs := by
    simp only [expTilt_def]
    refine mul_le_mul ?_ (hF.antitone hr hs hrs) (hF.pos hs).le (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (by nlinarith)
  summable_dist x := by
    have hle : ∀ y : Γ, ‖expTilt F a (dist x y)‖ ≤ F (dist x y) := fun y ↦ by
      have hexp : Real.exp (-a * dist x y) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) dist_nonneg
      rw [expTilt_def, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF.pos dist_nonneg).le)]
      exact mul_le_of_le_one_left (hF.pos dist_nonneg).le hexp
    exact (hF.summable_dist x).of_norm_bounded hle
  bddAbove_sum := by
    refine ⟨fNorm (Γ := Γ) F, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hsumm : Summable fun y : Γ ↦ expTilt F a (dist x y) := by
      have hle : ∀ y : Γ, ‖expTilt F a (dist x y)‖ ≤ F (dist x y) := fun y ↦ by
        rw [expTilt_def,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF.pos dist_nonneg).le)]
        exact mul_le_of_le_one_left (hF.pos dist_nonneg).le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) dist_nonneg))
      exact (hF.summable_dist x).of_norm_bounded hle
    calc ∑' y : Γ, expTilt F a (dist x y)
        ≤ ∑' y : Γ, F (dist x y) := by
          refine hsumm.tsum_le_tsum (fun y ↦ ?_) (hF.summable_dist x)
          rw [expTilt_def]
          exact mul_le_of_le_one_left (hF.pos dist_nonneg).le
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
              dist_nonneg))
      _ ≤ fNorm (Γ := Γ) F := tsum_dist_le_fNorm hF x
  conv_cond := by
    obtain ⟨C, hC, hconv⟩ := hF.conv_cond
    refine ⟨C, hC, fun x y ↦ ?_⟩
    have hprod_le : ∀ z : Γ, expTilt F a (dist x z) * expTilt F a (dist z y) ≤
        Real.exp (-a * dist x y) * (F (dist x z) * F (dist z y)) := fun z ↦ by
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have hexp : Real.exp (-a * dist x z) * Real.exp (-a * dist z y) ≤
          Real.exp (-a * dist x y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      simp only [expTilt_def]
      calc (Real.exp (-a * dist x z) * F (dist x z)) *
              (Real.exp (-a * dist z y) * F (dist z y))
          = (Real.exp (-a * dist x z) * Real.exp (-a * dist z y)) *
              (F (dist x z) * F (dist z y)) := by ring
        _ ≤ Real.exp (-a * dist x y) * (F (dist x z) * F (dist z y)) :=
            mul_le_mul_of_nonneg_right hexp
              (mul_nonneg (hF.pos dist_nonneg).le (hF.pos dist_nonneg).le)
    have hsummL : Summable fun z : Γ ↦ expTilt F a (dist x z) * expTilt F a (dist z y) :=
      ((summable_mul_dist hF x y).mul_left (Real.exp (-a * dist x y))).of_norm_bounded fun z ↦ by
        have hnn : 0 ≤ expTilt F a (dist x z) * expTilt F a (dist z y) :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (hF.pos dist_nonneg).le)
            (mul_nonneg (Real.exp_pos _).le (hF.pos dist_nonneg).le)
        rw [Real.norm_of_nonneg hnn]
        exact hprod_le z
    calc ∑' z : Γ, expTilt F a (dist x z) * expTilt F a (dist z y)
        ≤ ∑' z : Γ, Real.exp (-a * dist x y) * (F (dist x z) * F (dist z y)) :=
          hsummL.tsum_le_tsum hprod_le ((summable_mul_dist hF x y).mul_left _)
      _ = Real.exp (-a * dist x y) * ∑' z : Γ, F (dist x z) * F (dist z y) := tsum_mul_left
      _ ≤ Real.exp (-a * dist x y) * (C * F (dist x y)) :=
          mul_le_mul_of_nonneg_left (hconv x y) (Real.exp_pos _).le
      _ = C * expTilt F a (dist x y) := by simp [expTilt_def]; ring

lemma fNorm_expTilt_le [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {a : ℝ}
    (ha : 0 ≤ a) :
    fNorm (Γ := Γ) (expTilt F a) ≤ fNorm (Γ := Γ) F := by
  rcases isEmpty_or_nonempty Γ with _ | _
  · simp [fNorm_def]
  have hFa := isFFunction_expTilt hF ha
  refine ciSup_le fun x ↦ ?_
  calc ∑' y : Γ, expTilt F a (dist x y)
      ≤ ∑' y : Γ, F (dist x y) := by
        refine (hFa.summable_dist x).tsum_le_tsum (fun y ↦ ?_) (hF.summable_dist x)
        rw [expTilt_def]
        exact mul_le_of_le_one_left (hF.pos dist_nonneg).le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) dist_nonneg))
    _ ≤ fNorm (Γ := Γ) F := tsum_dist_le_fNorm hF x

lemma convConst_expTilt_le [Countable Γ] [Nonempty Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {a : ℝ} (ha : 0 ≤ a) :
    convConst (Γ := Γ) (expTilt F a) ≤ convConst (Γ := Γ) F := by
  have hFa := isFFunction_expTilt hF ha
  refine convConst_le_of_admissible hFa (convConst_pos hF) fun x y ↦ ?_
  have hprod_le : ∀ z : Γ, expTilt F a (dist x z) * expTilt F a (dist z y) ≤
      Real.exp (-a * dist x y) * (F (dist x z) * F (dist z y)) := fun z ↦ by
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    have hexp : Real.exp (-a * dist x z) * Real.exp (-a * dist z y) ≤
        Real.exp (-a * dist x y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    simp only [expTilt_def]
    calc (Real.exp (-a * dist x z) * F (dist x z)) *
            (Real.exp (-a * dist z y) * F (dist z y))
        = (Real.exp (-a * dist x z) * Real.exp (-a * dist z y)) *
            (F (dist x z) * F (dist z y)) := by ring
      _ ≤ Real.exp (-a * dist x y) * (F (dist x z) * F (dist z y)) :=
          mul_le_mul_of_nonneg_right hexp
            (mul_nonneg (hF.pos dist_nonneg).le (hF.pos dist_nonneg).le)
  calc ∑' z : Γ, expTilt F a (dist x z) * expTilt F a (dist z y)
      ≤ ∑' z : Γ, Real.exp (-a * dist x y) * (F (dist x z) * F (dist z y)) :=
        (summable_mul_dist hFa x y).tsum_le_tsum hprod_le ((summable_mul_dist hF x y).mul_left _)
    _ = Real.exp (-a * dist x y) * ∑' z : Γ, F (dist x z) * F (dist z y) := tsum_mul_left
    _ ≤ Real.exp (-a * dist x y) * (convConst (Γ := Γ) F * F (dist x y)) :=
        mul_le_mul_of_nonneg_left (tsum_mul_le_convConst hF x y) (Real.exp_pos _).le
    _ = convConst (Γ := Γ) F * expTilt F a (dist x y) := by simp [expTilt_def]; ring

/-- Tail decay function `G(r) = sup_{x ∈ Γ} ∑_{y ∈ Γ : dist x y > r} F(d(x, y))` from `(499)`. -/
def tailDecay (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  ⨆ x : Γ, ∑' y : Γ, if r < dist x y then F (dist x y) else 0

lemma tailDecay_def (F : ℝ → ℝ) (r : ℝ) :
    tailDecay (Γ := Γ) F r =
      ⨆ x : Γ, ∑' y : Γ, if r < dist x y then F (dist x y) else 0 := (rfl)

lemma summable_tail [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) (x : Γ) (r : ℝ) :
    Summable fun y : Γ ↦ if r < dist x y then F (dist x y) else 0 := by
  refine (hF.summable_dist x).of_norm_bounded fun y ↦ ?_
  split_ifs
  · exact (Real.norm_of_nonneg (hF.pos dist_nonneg).le).le
  · simp [(hF.pos dist_nonneg).le]

lemma bddAbove_tailDecay [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) (r : ℝ) :
    BddAbove (Set.range fun x : Γ ↦ ∑' y : Γ, if r < dist x y then F (dist x y) else 0) := by
  refine ⟨fNorm (Γ := Γ) F, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc ∑' y : Γ, (if r < dist x y then F (dist x y) else 0)
      ≤ ∑' y : Γ, F (dist x y) := (summable_tail hF x r).tsum_le_tsum
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact (hF.pos dist_nonneg).le])
        (hF.summable_dist x)
    _ ≤ fNorm (Γ := Γ) F := tsum_dist_le_fNorm hF x

lemma tailDecay_nonneg [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) (r : ℝ) :
    0 ≤ tailDecay (Γ := Γ) F r := by
  rcases isEmpty_or_nonempty Γ with _ | hne
  · simp [tailDecay_def]
  · obtain ⟨x₀⟩ := hne
    have h0 : (0 : ℝ) ≤ ∑' y : Γ, if r < dist x₀ y then F (dist x₀ y) else 0 :=
      tsum_nonneg fun _ ↦ by split_ifs <;> [exact (hF.pos dist_nonneg).le; exact le_rfl]
    rw [tailDecay_def]
    exact h0.trans (le_ciSup (bddAbove_tailDecay hF r) x₀)

lemma sum_filter_gt_le_tailDecay [Countable Γ] {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    (Λ : Finset Γ) (x : Γ) (r : ℝ) :
    (∑ y ∈ Λ with r < dist x y, F (dist x y)) ≤ tailDecay (Γ := Γ) F r := by
  have hsum : (∑ y ∈ Λ with r < dist x y, F (dist x y)) =
      ∑ y ∈ Λ, if r < dist x y then F (dist x y) else 0 := by
    rw [Finset.sum_filter]
  rw [hsum]
  calc ∑ y ∈ Λ, (if r < dist x y then F (dist x y) else 0)
      ≤ ∑' y : Γ, (if r < dist x y then F (dist x y) else 0) :=
        (summable_tail hF x r).sum_le_tsum Λ
          (fun _ _ ↦ by split_ifs <;> [exact (hF.pos dist_nonneg).le; exact le_rfl])
    _ ≤ tailDecay (Γ := Γ) F r := le_ciSup (bddAbove_tailDecay hF r) x

end DecayFunctions

/-! ### 3. Volume regularity and surface regularity -/

section Regularity

/-- A metric space `(Γ, d)` is `ν`-regular (`(263)`) if closed unit-offset balls satisfy
`|b_x(n + 1)| ≤ κ (n + 1)^ν` for all `x ∈ Γ` and `n : ℕ`. -/
structure IsNuRegular (Γ : Type*) [MetricSpace Γ] (κ ν : ℝ) : Prop where
  kappa_pos : 0 < κ
  nu_pos : 0 < ν
  finite_ball : ∀ (x : Γ) (n : ℕ), (Metric.closedBall x (n + 1 : ℝ)).Finite
  card_ball_le : ∀ (x : Γ) (n : ℕ),
    ((finite_ball x n).toFinset.card : ℝ) ≤ κ * (n + 1 : ℝ) ^ ν

/-- A metric space `(Γ, d)` is `ν`-surface regular (`(279)`) with `ν > 1` if spherical shells
`b_x(n + 1) \ b_x(n)` satisfy `|b_x(n + 1) \ b_x(n)| ≤ κ (n + 1)^(ν - 1)` for all `x ∈ Γ` and
`n : ℕ`. -/
structure IsNuSurfaceRegular (Γ : Type*) [MetricSpace Γ] (κ ν : ℝ) : Prop where
  kappa_pos : 0 < κ
  one_lt_nu : 1 < ν
  finite_ball : ∀ (x : Γ) (n : ℕ), (Metric.closedBall x (n + 1 : ℝ)).Finite
  card_shell_le : ∀ (x : Γ) (n : ℕ),
    (((finite_ball x n).toFinset.filter fun y ↦ (n : ℝ) < dist y x).card : ℝ) ≤
      κ * (n + 1 : ℝ) ^ (ν - 1)

lemma IsNuSurfaceRegular.card_sdiff_le {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {κ ν : ℝ}
    (hsreg : IsNuSurfaceRegular Γ κ ν) (x : Γ) (n : ℕ) :
    (((hsreg.finite_ball x n).toFinset \
      (if n = 0 then {x} else (hsreg.finite_ball x (n - 1)).toFinset)).card : ℝ) ≤
      κ * (n + 1 : ℝ) ^ (ν - 1) := by
  have heq : (hsreg.finite_ball x n).toFinset \
        (if n = 0 then {x} else (hsreg.finite_ball x (n - 1)).toFinset) =
      (hsreg.finite_ball x n).toFinset.filter (fun y ↦ (n : ℝ) < dist y x) := by
    ext y
    rcases n with _ | n
    ·      simp only [↓reduceIte, Finset.mem_sdiff, Set.Finite.mem_toFinset, Finset.mem_singleton,
        Finset.mem_filter, Nat.cast_zero, dist_pos]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Finset.mem_sdiff, Set.Finite.mem_toFinset, Metric.mem_closedBall,
        Finset.mem_filter, not_le, Nat.cast_succ]
  rw [heq]
  exact hsreg.card_shell_le x n

lemma IsNuRegular.finite_closedBall {Γ : Type*} [MetricSpace Γ] {κ ν : ℝ}
    (hreg : IsNuRegular Γ κ ν) (x : Γ) (r : ℝ) : (Metric.closedBall x r).Finite := by
  let n : ℕ := Nat.ceil (max r 0)
  have hr : r ≤ (n + 1 : ℝ) := by
    have hle : max r 0 ≤ (n : ℝ) := Nat.le_ceil _
    linarith [le_max_left r 0]
  exact Set.Finite.subset (hreg.finite_ball x n) (Metric.closedBall_subset_closedBall hr)

lemma IsNuRegular.card_closedBall_le {Γ : Type*} [MetricSpace Γ] {κ ν : ℝ}
    (hreg : IsNuRegular Γ κ ν) (x : Γ) {r : ℝ} (hr : 0 ≤ r) :
    ((hreg.finite_closedBall x r).toFinset.card : ℝ) ≤ κ * (1 + r) ^ ν := by
  let n : ℕ := Nat.floor r
  have hsub : (hreg.finite_closedBall x r).toFinset ⊆ (hreg.finite_ball x n).toFinset := by
    intro y hy
    simp only [Set.Finite.mem_toFinset, Metric.mem_closedBall] at hy ⊢
    have hlt : r < (n + 1 : ℝ) := Nat.lt_floor_add_one r
    linarith
  have hle_n : ((hreg.finite_ball x n).toFinset.card : ℝ) ≤ κ * ((n : ℝ) + 1) ^ ν :=
    hreg.card_ball_le x n
  have hn_le_r : (n : ℝ) ≤ r := Nat.floor_le hr
  have hcard : ((hreg.finite_closedBall x r).toFinset.card : ℝ) ≤
      ((hreg.finite_ball x n).toFinset.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hrpow : ((n : ℝ) + 1) ^ ν ≤ (1 + r) ^ ν :=
    Real.rpow_le_rpow (by positivity) (by linarith) hreg.nu_pos.le
  calc ((hreg.finite_closedBall x r).toFinset.card : ℝ)
      ≤ ((hreg.finite_ball x n).toFinset.card : ℝ) := hcard
    _ ≤ κ * ((n : ℝ) + 1) ^ ν := hle_n
    _ ≤ κ * (1 + r) ^ ν := mul_le_mul_of_nonneg_left hrpow hreg.kappa_pos.le

lemma IsNuRegular.card_closedBall_le_rpow_of_one_le {Γ : Type*} [MetricSpace Γ] {κ ν : ℝ}
    (hreg : IsNuRegular Γ κ ν) (x : Γ) {r : ℝ} (hr : 1 ≤ r) :
    ((hreg.finite_closedBall x r).toFinset.card : ℝ) ≤ κ * (1 + r) ^ ν :=
  hreg.card_closedBall_le x (by linarith)

/-- `(283)-(284)`: every `ν`-surface regular metric space is `ν`-regular with constant `1 + κ`. -/
lemma IsNuSurfaceRegular.isNuRegular {Γ : Type*} [MetricSpace Γ] {κ ν : ℝ}
    (hsreg : IsNuSurfaceRegular Γ κ ν) : IsNuRegular Γ (1 + κ) ν where
  kappa_pos := by linarith [hsreg.kappa_pos]
  nu_pos := lt_trans zero_lt_one hsreg.one_lt_nu
  finite_ball := hsreg.finite_ball
  card_ball_le x n := by
    classical
    have hsum : ∀ k : ℕ, ((hsreg.finite_ball x k).toFinset.card : ℝ) ≤
        1 + κ * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℝ) ^ (ν - 1) := by
      intro k
      induction k with
      | zero =>
        have hsub : (hsreg.finite_ball x 0).toFinset ⊆
            insert x ((hsreg.finite_ball x 0).toFinset.filter fun y ↦ ((0 : ℕ) : ℝ) < dist y x) :=
          by
          intro y hy
          by_cases hyx : y = x
          · simp [hyx]
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hy, by simpa using dist_pos.mpr hyx⟩)
        have hcard : ((hsreg.finite_ball x 0).toFinset.card : ℝ) ≤
            1 + (((hsreg.finite_ball x 0).toFinset.filter
              fun y ↦ ((0 : ℕ) : ℝ) < dist y x).card : ℝ) := by
          have h1 : (hsreg.finite_ball x 0).toFinset.card ≤
              1 + ((hsreg.finite_ball x 0).toFinset.filter
                fun y ↦ ((0 : ℕ) : ℝ) < dist y x).card :=
            (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _) |>.trans_eq
              (add_comm _ 1)
          exact_mod_cast h1
        have hsh : (((hsreg.finite_ball x 0).toFinset.filter
            fun y ↦ ((0 : ℕ) : ℝ) < dist y x).card : ℝ) ≤ κ := by
          convert hsreg.card_shell_le x 0 using 1
          norm_num
        conv_rhs =>
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
            Real.one_rpow, mul_one]
        exact hcard.trans (add_le_add le_rfl hsh)
      | succ k ih =>
        have hsub : (hsreg.finite_ball x (k + 1)).toFinset ⊆
            (hsreg.finite_ball x k).toFinset ∪
              ((hsreg.finite_ball x (k + 1)).toFinset.filter
                fun y ↦ ((k + 1 : ℕ) : ℝ) < dist y x) := by
          intro y hy
          by_cases hyk : dist y x ≤ (k + 1 : ℝ)
          · refine Finset.mem_union_left _ ?_
            rw [Set.Finite.mem_toFinset, Metric.mem_closedBall]
            exact_mod_cast hyk
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hy, by push_cast; exact lt_of_not_ge hyk⟩)
        have hcard : ((hsreg.finite_ball x (k + 1)).toFinset.card : ℝ) ≤
            ((hsreg.finite_ball x k).toFinset.card : ℝ) +
              (((hsreg.finite_ball x (k + 1)).toFinset.filter
                fun y ↦ ((k + 1 : ℕ) : ℝ) < dist y x).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hsh : (((hsreg.finite_ball x (k + 1)).toFinset.filter
            fun y ↦ ((k + 1 : ℕ) : ℝ) < dist y x).card : ℝ) ≤
              κ * (((k + 1 : ℕ) : ℝ) + 1) ^ (ν - 1) := by
          convert hsreg.card_shell_le x (k + 1) using 1
        calc ((hsreg.finite_ball x (k + 1)).toFinset.card : ℝ)
            ≤ ((hsreg.finite_ball x k).toFinset.card : ℝ) +
                (((hsreg.finite_ball x (k + 1)).toFinset.filter
                  fun y ↦ ((k + 1 : ℕ) : ℝ) < dist y x).card : ℝ) := hcard
          _ ≤ (1 + κ * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℝ) ^ (ν - 1)) +
                κ * (((k + 1 : ℕ) : ℝ) + 1) ^ (ν - 1) := add_le_add ih hsh
          _ = 1 + κ * ∑ m ∈ Finset.range (k + 2), (m + 1 : ℝ) ^ (ν - 1) := by
              conv_rhs => rw [Finset.sum_range_succ]
              push_cast; ring
    have hbd : ∑ m ∈ Finset.range (n + 1), (m + 1 : ℝ) ^ (ν - 1) ≤
        ((n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ (ν - 1) := by
      calc ∑ m ∈ Finset.range (n + 1), (m + 1 : ℝ) ^ (ν - 1)
          ≤ ∑ _m ∈ Finset.range (n + 1), (n + 1 : ℝ) ^ (ν - 1) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
              have : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              exact_mod_cast Nat.succ_le_succ this
            exact Real.rpow_le_rpow (by positivity) hm_le (by linarith [hsreg.one_lt_nu])
        _ = ((n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ (ν - 1) := by simp
    have hpow : ((n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ (ν - 1) = (n + 1 : ℝ) ^ ν := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc ((n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ (ν - 1)
          = (n + 1 : ℝ) ^ (1 : ℝ) * (n + 1 : ℝ) ^ (ν - 1) := by push_cast; simp
        _ = (n + 1 : ℝ) ^ (1 + (ν - 1)) := (Real.rpow_add hpos _ _).symm
        _ = (n + 1 : ℝ) ^ ν := by ring_nf
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ν :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (lt_trans zero_lt_one hsreg.one_lt_nu).le
    calc ((hsreg.finite_ball x n).toFinset.card : ℝ)
        ≤ 1 + κ * ∑ m ∈ Finset.range (n + 1), (m + 1 : ℝ) ^ (ν - 1) := hsum n
      _ ≤ 1 + κ * (n + 1 : ℝ) ^ ν := by
          linarith [mul_le_mul_of_nonneg_left (hbd.trans_eq hpow) hsreg.kappa_pos.le]
      _ ≤ (n + 1 : ℝ) ^ ν + κ * (n + 1 : ℝ) ^ ν := by linarith
      _ = (1 + κ) * (n + 1 : ℝ) ^ ν := by ring

end Regularity

end Papers.arxiv_2404_17577
