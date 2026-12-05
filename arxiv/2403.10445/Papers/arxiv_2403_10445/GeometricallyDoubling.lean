module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, A. Caldera, "Boundedness
   properties of modified averaging operators and geometrically doubling metric spaces",
   arXiv:2403.10445, https://arxiv.org/abs/2403.10445. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.DiracCombination
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_10445.ModifiedAveraging

/-!
# Geometrically Doubling Metric Spaces and $L^1$ Boundedness Characterization

This module formalizes Section 4 (theoretical results before the examples) of J. M. Aldaz and
A. Caldera, "Boundedness properties of modified averaging operators and geometrically doubling
metric spaces" (`arXiv:2403.10445`) under standard Lean axioms.

## Main declarations

1. **Strict and non-strict $r$-nets (`IsStrictRNet`, `IsNonStrictRNet`, `IsRNetOfKind`)**:
   matching strict $r$-nets to closed balls and non-strict $r$-nets to open balls so that half-balls
   $B(x, r/2)$ are pairwise disjoint, any ball of radius $r/2$ contains at most one net point,
   Zorn maximal $r$-nets exist in any subset, and maximal $r$-nets cover at scale $r$.
2. **Geometrically doubling metric spaces (`IsGeometricallyDoubling`, `geomDoublingConst`)**:
   covering predicates `CanCoverBallWith`, finite doubling constant `IsGeometricallyDoublingWith`,
   minimal constant `geomDoublingConst`, and subspace inheritance `isGeometricallyDoubling_subtype`.
3. **Maximal $r$-net cardinalities and ball-kind equivalence (`maxRNetCard`)**: supremum
   `maxRNetCard k X t` of finite $r$-net cardinalities inside $B(x, tr)$, comparisons
   `maxRNetCard k X 1 ≤ geomDoublingConst k X ≤ maxRNetCard k X 2 < ⊤`, and equivalence of open-
   and closed-ball geometrically doubling conditions.
4. **Hytönen covering equivalence (`lemma_hyt`)**: four-step equivalence chain relating
   half-radius covers, arbitrary-scale covers $t \in (0, 1)$, and single-scale contractions
   $t \in (1/2, 1)$.
5. **Operator-theoretic characterization and extrapolation (`theorem_geomdoubling`,
   `corollary_extrapolation`)**: $\tau$-additivity of finite weighted Dirac combinations
   `isTauAdditive_weightedDiracSum`, uniform $L^1(\mu)$ operator norm bounds for $t > 1$ via
   greedy infimum selection on $B(y, ts) \cap \mathrm{supp}\,\mu$, the converse from finite Dirac
   combinations for some $t \in (1, 2)$, and extrapolation to all $t > 1$.

## Source correspondence

- `main.tex` (Section 4, lines 313–507):
  - Strict and non-strict $r$-nets: `IsStrictRNet`, `IsNonStrictRNet`, `IsRNetOfKind`,
    `IsRNetOfKind.disjoint_ballOfKind_half`, `IsRNetOfKind.subsingleton_inter_ballOfKind_half`,
    `exists_maximal_rNet_subset`, `subset_biUnion_ballOfKind_of_maximal_rNet`.
  - Definition `\ref{geomdoub}` and open/closed equivalence: `CanCoverBallWith`,
    `IsGeometricallyDoublingWith`, `IsGeometricallyDoubling`, `geomDoublingConst`,
    `isGeometricallyDoubling_subtype`, `isGeometricallyDoubling_openBall_iff_closedBall`.
  - Remark `\ref{rnetbounds}`: `maxRNetCard`, `maxRNetCard_one_le_geomDoublingConst`,
    `geomDoublingConst_le_maxRNetCard_two`.
  - Lemma `\ref{hyt}`: `hyt_one_imp_two`, `hyt_two_imp_three`, `hyt_three_imp_four`, `lemma_hyt`.
  - Theorem `\ref{geomdoubling}`: `isTauAdditive_weightedDiracSum`, `geomdoubling_one_imp_two`,
    `geomdoubling_two_imp_three`, `geomdoubling_three_imp_four`, `theorem_geomdoubling`.
  - Corollary `\ref{extrapolation}`: `corollary_extrapolation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_10445

/-! ### 1. Strict and Non-Strict $r$-Nets -/

section RNets

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `S : Set X` is a *strict `r`-net* if any two distinct points of `S` lie at distance
strictly greater than `r`. -/
def IsStrictRNet (r : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y

/-- A subset `S : Set X` is a *non-strict `r`-net* if any two distinct points of `S` lie at
distance at least `r`. -/
def IsNonStrictRNet (r : ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y

/-- The `r`-net condition paired with a ball kind `k`: strict `r`-nets for closed balls and
non-strict `r`-nets for open balls, ensuring disjointness of half-radius balls `B(x, r / 2)`. -/
def IsRNetOfKind (k : BallKind) (r : ℝ) (S : Set X) : Prop :=
  match k with
  | .closedBall => IsStrictRNet r S
  | .openBall => IsNonStrictRNet r S

/-- Definitional unfolding of `IsStrictRNet`. -/
theorem isStrictRNet_def (r : ℝ) (S : Set X) :
    IsStrictRNet r S = ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r < dist x y :=
  rfl

/-- Definitional unfolding of `IsNonStrictRNet`. -/
theorem isNonStrictRNet_def (r : ℝ) (S : Set X) :
    IsNonStrictRNet r S = ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y :=
  rfl

/-- Definitional unfolding of `IsRNetOfKind`. -/
theorem isRNetOfKind_def (k : BallKind) (r : ℝ) (S : Set X) :
    IsRNetOfKind k r S =
      match k with
      | .closedBall => IsStrictRNet r S
      | .openBall => IsNonStrictRNet r S :=
  rfl

/-- Closed-ball specialization of `IsRNetOfKind`. -/
@[simp, grind =]
theorem isRNetOfKind_closedBall (r : ℝ) (S : Set X) :
    IsRNetOfKind .closedBall r S = IsStrictRNet r S :=
  rfl

/-- Open-ball specialization of `IsRNetOfKind`. -/
@[simp, grind =]
theorem isRNetOfKind_openBall (r : ℝ) (S : Set X) :
    IsRNetOfKind .openBall r S = IsNonStrictRNet r S :=
  rfl

/-- The empty set is a strict `r`-net for every `r`. -/
@[simp]
theorem isStrictRNet_empty (r : ℝ) : IsStrictRNet r (∅ : Set X) :=
  fun _ hx ↦ False.elim hx

/-- Every singleton is a strict `r`-net for every `r`. -/
@[simp]
theorem isStrictRNet_singleton (r : ℝ) (x : X) : IsStrictRNet r ({x} : Set X) :=
  fun _ ha _ hb hne ↦ False.elim (hne (by simpa [Set.mem_singleton_iff] using ha.trans hb.symm))

/-- The empty set is a non-strict `r`-net for every `r`. -/
@[simp]
theorem isNonStrictRNet_empty (r : ℝ) : IsNonStrictRNet r (∅ : Set X) :=
  fun _ hx ↦ False.elim hx

/-- Every singleton is a non-strict `r`-net for every `r`. -/
@[simp]
theorem isNonStrictRNet_singleton (r : ℝ) (x : X) : IsNonStrictRNet r ({x} : Set X) :=
  fun _ ha _ hb hne ↦ False.elim (hne (by simpa [Set.mem_singleton_iff] using ha.trans hb.symm))

/-- The empty set is an `r`-net of either kind for every `r`. -/
@[simp]
theorem isRNetOfKind_empty (k : BallKind) (r : ℝ) : IsRNetOfKind k r (∅ : Set X) := by
  cases k <;> simp

/-- Every singleton is an `r`-net of either kind for every `r`. -/
@[simp]
theorem isRNetOfKind_singleton (k : BallKind) (r : ℝ) (x : X) :
    IsRNetOfKind k r ({x} : Set X) := by
  cases k <;> simp

/-- Every strict `r`-net is a non-strict `r`-net. -/
theorem IsStrictRNet.isNonStrictRNet {r : ℝ} {S : Set X} (h : IsStrictRNet r S) :
    IsNonStrictRNet r S :=
  fun x hx y hy hne ↦ (h x hx y hy hne).le

/-- Subsets of a strict `r`-net are strict `r`-nets. -/
theorem IsStrictRNet.mono {r : ℝ} {S T : Set X} (hST : S ⊆ T) (hT : IsStrictRNet r T) :
    IsStrictRNet r S :=
  fun x hx y hy hne ↦ hT x (hST hx) y (hST hy) hne

/-- Subsets of a non-strict `r`-net are non-strict `r`-nets. -/
theorem IsNonStrictRNet.mono {r : ℝ} {S T : Set X} (hST : S ⊆ T) (hT : IsNonStrictRNet r T) :
    IsNonStrictRNet r S :=
  fun x hx y hy hne ↦ hT x (hST hx) y (hST hy) hne

/-- Subsets of an `r`-net of kind `k` are `r`-nets of kind `k`. -/
theorem IsRNetOfKind.mono {k : BallKind} {r : ℝ} {S T : Set X} (hST : S ⊆ T)
    (hT : IsRNetOfKind k r T) : IsRNetOfKind k r S := by
  cases k
  · exact IsNonStrictRNet.mono hST hT
  · exact IsStrictRNet.mono hST hT

/-- Decreasing the threshold preserves `IsStrictRNet`. -/
theorem IsStrictRNet.mono_radius {r₁ r₂ : ℝ} {S : Set X} (hr : r₁ ≤ r₂)
    (h : IsStrictRNet r₂ S) : IsStrictRNet r₁ S :=
  fun x hx y hy hne ↦ hr.trans_lt (h x hx y hy hne)

/-- Decreasing the threshold preserves `IsNonStrictRNet`. -/
theorem IsNonStrictRNet.mono_radius {r₁ r₂ : ℝ} {S : Set X} (hr : r₁ ≤ r₂)
    (h : IsNonStrictRNet r₂ S) : IsNonStrictRNet r₁ S :=
  fun x hx y hy hne ↦ hr.trans (h x hx y hy hne)

/-- Decreasing the threshold preserves `IsRNetOfKind`. -/
theorem IsRNetOfKind.mono_radius {k : BallKind} {r₁ r₂ : ℝ} {S : Set X} (hr : r₁ ≤ r₂)
    (h : IsRNetOfKind k r₂ S) : IsRNetOfKind k r₁ S := by
  cases k
  · exact IsNonStrictRNet.mono_radius hr h
  · exact IsStrictRNet.mono_radius hr h

/-- Distinct points in an `IsRNetOfKind k r` set do not lie in each other's `r`-ball. -/
theorem IsRNetOfKind.notMem_ballOfKind {k : BallKind} {r : ℝ} {S : Set X}
    (hS : IsRNetOfKind k r S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    y ∉ ballOfKind k x r := by
  cases k
  · simp only [ballOfKind_openBall, Metric.mem_ball, not_lt]
    rw [dist_comm]
    exact hS x hx y hy hne
  · simp only [ballOfKind_closedBall, Metric.mem_closedBall, not_le]
    rw [dist_comm]
    exact hS x hx y hy hne

/-- Half-radius balls centered at distinct points of an `IsRNetOfKind k r` set are disjoint. -/
theorem IsRNetOfKind.disjoint_ballOfKind_half {k : BallKind} {r : ℝ} {S : Set X}
    (hS : IsRNetOfKind k r S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    Disjoint (ballOfKind k x (r / 2)) (ballOfKind k y (r / 2)) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  have htri : dist x y ≤ dist z x + dist z y := by
    simpa only [dist_comm x z] using dist_triangle x z y
  cases k
  · simp only [ballOfKind_openBall, Metric.mem_ball] at hzx hzy
    exact absurd (hS x hx y hy hne) (not_le_of_gt (by linarith))
  · simp only [ballOfKind_closedBall, Metric.mem_closedBall] at hzx hzy
    exact absurd (hS x hx y hy hne) (not_lt_of_ge (by linarith))

/-- Any ball of radius `r / 2` contains at most one point of an `IsRNetOfKind k r` set. -/
theorem IsRNetOfKind.subsingleton_inter_ballOfKind_half {k : BallKind} {r : ℝ} {S : Set X}
    (hS : IsRNetOfKind k r S) (w : X) : (S ∩ ballOfKind k w (r / 2)).Subsingleton := by
  rintro x ⟨hxS, hxw⟩ y ⟨hyS, hyw⟩
  by_contra hne
  have hdisj := hS.disjoint_ballOfKind_half hxS hyS hne
  have hwx : w ∈ ballOfKind k x (r / 2) := mem_ballOfKind_comm.mp hxw
  have hwy : w ∈ ballOfKind k y (r / 2) := mem_ballOfKind_comm.mp hyw
  exact Set.disjoint_left.mp hdisj hwx hwy

/-- If a finite `r`-net `S` of kind `k` is covered by `r / 2`-balls centered at `F`, then
`S.card ≤ F.card`. -/
theorem finset_card_le_of_isRNetOfKind_subset_biUnion {k : BallKind} {r : ℝ} {S F : Finset X}
    (hS : IsRNetOfKind k r (S : Set X))
    (hcov : (S : Set X) ⊆ ⋃ w ∈ F, ballOfKind k w (r / 2)) :
    S.card ≤ F.card := by
  classical
  have hchoose : ∀ x ∈ S, ∃ w, w ∈ F ∧ x ∈ ballOfKind k w (r / 2) := fun x hx ↦ by
    simpa only [mem_iUnion, exists_prop] using hcov (Finset.mem_coe.mpr hx)
  let f : X → X := fun x ↦ if hx : x ∈ S then (hchoose x hx).choose else x
  refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
  · dsimp only [f]
    split_ifs with hxS
    · exact (hchoose x hxS).choose_spec.1
    · exact absurd (Finset.mem_coe.mp hx) hxS
  · have hx1' : x₁ ∈ ballOfKind k (f x₁) (r / 2) := by
      dsimp only [f]
      split_ifs with hxS
      · exact (hchoose x₁ hxS).choose_spec.2
      · exact absurd (Finset.mem_coe.mp hx₁) hxS
    have hx2' : x₂ ∈ ballOfKind k (f x₁) (r / 2) := by
      rw [heq]
      dsimp only [f]
      split_ifs with hxS
      · exact (hchoose x₂ hxS).choose_spec.2
      · exact absurd (Finset.mem_coe.mp hx₂) hxS
    exact hS.subsingleton_inter_ballOfKind_half (f x₁) ⟨hx₁, hx1'⟩ ⟨hx₂, hx2'⟩

/-- Every subset `B : Set X` contains a maximal `IsRNetOfKind k r` subset. -/
theorem exists_maximal_rNet_subset (k : BallKind) (r : ℝ) (B : Set X) :
    ∃ S : Set X, S ⊆ B ∧ IsRNetOfKind k r S ∧
      ∀ T : Set X, T ⊆ B → IsRNetOfKind k r T → S ⊆ T → T = S := by
  let 𝒜 : Set (Set X) := {S : Set X | S ⊆ B ∧ IsRNetOfKind k r S}
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ s ∈ c, s ⊆ ub := by
    intro c hc𝒜 hc_chain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs ↦ (hc𝒜 hs).1
    · have hnet_sUnion : ∀ x ∈ ⋃₀ c, ∀ y ∈ ⋃₀ c, ∃ T ∈ c, x ∈ T ∧ y ∈ T := by
        intro x hx y hy
        rcases mem_sUnion.mp hx with ⟨S₁, hS₁c, hxS₁⟩
        rcases mem_sUnion.mp hy with ⟨S₂, hS₂c, hyS₂⟩
        rcases hc_chain.total hS₁c hS₂c with h12 | h21
        · exact ⟨S₂, hS₂c, h12 hxS₁, hyS₂⟩
        · exact ⟨S₁, hS₁c, hxS₁, h21 hyS₂⟩
      cases k
      · intro x hx y hy hne
        obtain ⟨T, hTc, hxT, hyT⟩ := hnet_sUnion x hx y hy
        exact (hc𝒜 hTc).2 x hxT y hyT hne
      · intro x hx y hy hne
        obtain ⟨T, hTc, hxT, hyT⟩ := hnet_sUnion x hx y hy
        exact (hc𝒜 hTc).2 x hxT y hyT hne
  obtain ⟨S, ⟨hSB, hSnet⟩, hmax⟩ := zorn_subset 𝒜 hchain
  exact ⟨S, hSB, hSnet, fun T hTB hTnet hST ↦
    Subset.antisymm (hmax ⟨hTB, hTnet⟩ hST) hST⟩

/-- Any maximal `IsRNetOfKind k r` subset of `B` (`0 < r`) covers `B` by `r`-balls of kind `k`. -/
theorem subset_biUnion_ballOfKind_of_maximal_rNet {k : BallKind} {r : ℝ} (hr : 0 < r)
    {B S : Set X} (hSB : S ⊆ B) (hSnet : IsRNetOfKind k r S)
    (hmax : ∀ T : Set X, T ⊆ B → IsRNetOfKind k r T → S ⊆ T → T = S) :
    B ⊆ ⋃ w ∈ S, ballOfKind k w r := by
  intro z hzB
  by_contra hnot
  have hz_not_S : z ∉ S := fun hzS ↦
    hnot (mem_iUnion₂.mpr ⟨z, hzS, mem_ballOfKind_self k z hr⟩)
  have hT_sub : insert z S ⊆ B := Set.insert_subset_iff.mpr ⟨hzB, hSB⟩
  have hT_net : IsRNetOfKind k r (insert z S) := by
    have hnot_w : ∀ w ∈ S, z ∉ ballOfKind k w r := fun w hw hzw ↦
      hnot (mem_iUnion₂.mpr ⟨w, hw, hzw⟩)
    cases k
    · intro x hx y hy hne
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact absurd rfl hne
      · have h := hnot_w y hyS
        simp only [ballOfKind_openBall, Metric.mem_ball, not_lt] at h
        exact h
      · have h := hnot_w x hxS
        simp only [ballOfKind_openBall, Metric.mem_ball, not_lt] at h
        simpa only [dist_comm] using h
      · exact hSnet x hxS y hyS hne
    · intro x hx y hy hne
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact absurd rfl hne
      · have h := hnot_w y hyS
        simp only [ballOfKind_closedBall, Metric.mem_closedBall, not_le] at h
        exact h
      · have h := hnot_w x hxS
        simp only [ballOfKind_closedBall, Metric.mem_closedBall, not_le] at h
        simpa only [dist_comm] using h
      · exact hSnet x hxS y hyS hne
  have heq : insert z S = S := hmax (insert z S) hT_sub hT_net (Set.subset_insert z S)
  exact hz_not_S (heq ▸ Set.mem_insert z S)

end RNets

/-! ### 2. Geometrically Doubling Metric Spaces (`Definition \ref{geomdoub}`) -/

section GeomDoubling

/-- Predicate asserting that `ballOfKind k x r` can be covered by at most `N` balls of kind `k`
and radius `s`. -/
def CanCoverBallWith (k : BallKind) (X : Type*) [PseudoMetricSpace X] (N : ℕ) (x : X)
    (r s : ℝ) : Prop :=
  ∃ F : Finset X, F.card ≤ N ∧ ballOfKind k x r ⊆ ⋃ w ∈ F, ballOfKind k w s

/-- A pseudometric space `X` is geometrically doubling with constant `D : ℕ` (for ball kind `k`)
if `0 < D` and every ball `B(x, r)` of radius `r > 0` can be covered by at most `D` balls of radius
`r / 2`. -/
def IsGeometricallyDoublingWith (k : BallKind) (X : Type*) [PseudoMetricSpace X] (D : ℕ) : Prop :=
  0 < D ∧ ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X D x r (r / 2)

/-- A pseudometric space `X` is geometrically doubling (for ball kind `k`) if it satisfies
`IsGeometricallyDoublingWith k X D` for some positive integer `D`. -/
def IsGeometricallyDoubling (k : BallKind) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ D : ℕ, IsGeometricallyDoublingWith k X D

/-- The geometrically doubling constant of `X` for ball kind `k`, defined as the least positive
integer `D` satisfying `IsGeometricallyDoublingWith k X D`, or `0` if `X` is not geometrically
doubling. -/
noncomputable def geomDoublingConst (k : BallKind) (X : Type*) [PseudoMetricSpace X] : ℕ := by
  classical
  exact if h : IsGeometricallyDoubling k X then Nat.find h else 0

/-- Definitional unfolding of `CanCoverBallWith`. -/
theorem canCoverBallWith_def (k : BallKind) (X : Type*) [PseudoMetricSpace X] (N : ℕ) (x : X)
    (r s : ℝ) :
    CanCoverBallWith k X N x r s =
      ∃ F : Finset X, F.card ≤ N ∧ ballOfKind k x r ⊆ ⋃ w ∈ F, ballOfKind k w s :=
  rfl

/-- Definitional unfolding of `IsGeometricallyDoublingWith`. -/
theorem isGeometricallyDoublingWith_def (k : BallKind) (X : Type*) [PseudoMetricSpace X]
    (D : ℕ) :
    IsGeometricallyDoublingWith k X D =
      (0 < D ∧ ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X D x r (r / 2)) :=
  rfl

/-- Definitional unfolding of `IsGeometricallyDoubling`. -/
theorem isGeometricallyDoubling_def (k : BallKind) (X : Type*) [PseudoMetricSpace X] :
    IsGeometricallyDoubling k X = ∃ D : ℕ, IsGeometricallyDoublingWith k X D :=
  rfl

/-- Monotonicity of `CanCoverBallWith` in the cardinality bound. -/
theorem CanCoverBallWith.mono_card {k : BallKind} {X : Type*} [PseudoMetricSpace X] {N M : ℕ}
    {x : X} {r s : ℝ} (hNM : N ≤ M) (h : CanCoverBallWith k X N x r s) :
    CanCoverBallWith k X M x r s :=
  let ⟨F, hF_card, hF_cov⟩ := h
  ⟨F, hF_card.trans hNM, hF_cov⟩

/-- Decreasing the inner radius preserves `CanCoverBallWith`. -/
theorem CanCoverBallWith.mono_radius_left {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} {x : X} {r₁ r₂ s : ℝ} (hr : r₁ ≤ r₂) (h : CanCoverBallWith k X N x r₂ s) :
    CanCoverBallWith k X N x r₁ s :=
  let ⟨F, hF_card, hF_cov⟩ := h
  ⟨F, hF_card, (ballOfKind_mono k x hr).trans hF_cov⟩

/-- Increasing the covering radius preserves `CanCoverBallWith`. -/
theorem CanCoverBallWith.mono_radius_right {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    {N : ℕ} {x : X} {r s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (h : CanCoverBallWith k X N x r s₁) :
    CanCoverBallWith k X N x r s₂ :=
  let ⟨F, hF_card, hF_cov⟩ := h
  ⟨F, hF_card, hF_cov.trans (iUnion₂_mono fun w _ ↦ ballOfKind_mono k w hs)⟩

/-- Composing two covering scales multiplies the cardinality bounds. -/
theorem CanCoverBallWith.trans {k : BallKind} {X : Type*} [PseudoMetricSpace X] {N M : ℕ}
    {x : X} {r s t : ℝ} (h1 : CanCoverBallWith k X N x r s)
    (h2 : ∀ y : X, CanCoverBallWith k X M y s t) :
    CanCoverBallWith k X (N * M) x r t := by
  classical
  obtain ⟨F₁, hF₁_card, hF₁_cov⟩ := h1
  choose F₂ hF₂_card hF₂_cov using h2
  refine ⟨F₁.biUnion F₂, ?_, ?_⟩
  · calc (F₁.biUnion F₂).card
      _ ≤ ∑ y ∈ F₁, (F₂ y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ F₁, M := Finset.sum_le_sum fun y _ ↦ hF₂_card y
      _ = F₁.card * M := by simp
      _ ≤ N * M := Nat.mul_le_mul_right M hF₁_card
  · intro z hz
    rcases mem_iUnion₂.mp (hF₁_cov hz) with ⟨y, hyF₁, hzy⟩
    rcases mem_iUnion₂.mp (hF₂_cov y hzy) with ⟨w, hwF₂, hzw⟩
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hyF₁, hwF₂⟩, hzw⟩

/-- Monotonicity of `IsGeometricallyDoublingWith` in the constant `D`. -/
theorem IsGeometricallyDoublingWith.mono {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (h : IsGeometricallyDoublingWith k X D₁) :
    IsGeometricallyDoublingWith k X D₂ :=
  ⟨h.1.trans_le hD, fun x r hr ↦ (h.2 x r hr).mono_card hD⟩

/-- Witnessing `IsGeometricallyDoublingWith` yields `IsGeometricallyDoubling`. -/
theorem IsGeometricallyDoublingWith.isGeometricallyDoubling {k : BallKind} {X : Type*}
    [PseudoMetricSpace X] {D : ℕ} (h : IsGeometricallyDoublingWith k X D) :
    IsGeometricallyDoubling k X :=
  ⟨D, h⟩

/-- The geometrically doubling constant is strictly positive when `X` is geometrically doubling. -/
theorem geomDoublingConst_pos {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    (h : IsGeometricallyDoubling k X) : 0 < geomDoublingConst k X := by
  classical
  dsimp only [geomDoublingConst]
  split_ifs
  exact (Nat.find_spec h).1

/-- The geometrically doubling constant satisfies `IsGeometricallyDoublingWith`. -/
theorem isGeometricallyDoublingWith_geomDoublingConst {k : BallKind} {X : Type*}
    [PseudoMetricSpace X] (h : IsGeometricallyDoubling k X) :
    IsGeometricallyDoublingWith k X (geomDoublingConst k X) := by
  classical
  dsimp only [geomDoublingConst]
  split_ifs
  exact Nat.find_spec h

/-- Any geometrically doubling constant `D` bounds `geomDoublingConst k X` from above. -/
theorem geomDoublingConst_le_of_isGeometricallyDoublingWith {k : BallKind} {X : Type*}
    [PseudoMetricSpace X] {D : ℕ} (hD : IsGeometricallyDoublingWith k X D) :
    geomDoublingConst k X ≤ D := by
  classical
  have h : IsGeometricallyDoubling k X := hD.isGeometricallyDoubling
  dsimp only [geomDoublingConst]
  split_ifs
  exact Nat.find_min' h hD

/-- When `X` is geometrically doubling and some `B(x, r)` cannot be covered by `N` half-radius
balls, `N < geomDoublingConst k X`. -/
theorem lt_geomDoublingConst_of_not_canCover {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    (h : IsGeometricallyDoubling k X) {N : ℕ} {x : X} {r : ℝ} (hr : 0 < r)
    (hnot : ¬ CanCoverBallWith k X N x r (r / 2)) :
    N < geomDoublingConst k X := by
  by_contra hle
  push Not at hle
  exact hnot ((isGeometricallyDoublingWith_geomDoublingConst h).2 x r hr |>.mono_card hle)

/-- When `X` is geometrically doubling and some `B(x, r)` cannot be covered by `N` half-radius
balls, `N + 1 ≤ geomDoublingConst k X`. -/
theorem le_geomDoublingConst_of_not_canCover {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    (h : IsGeometricallyDoubling k X) {N : ℕ} {x : X} {r : ℝ} (hr : 0 < r)
    (hnot : ¬ CanCoverBallWith k X N x r (r / 2)) :
    N + 1 ≤ geomDoublingConst k X :=
  lt_geomDoublingConst_of_not_canCover h hr hnot

/-- Subspace inheritance with quantitative constant `D ^ 2`: every subset `S : Set X` of a
`D`-geometrically doubling space is `(D ^ 2)`-geometrically doubling. -/
theorem isGeometricallyDoublingWith_subtype {k : BallKind} {X : Type*} [PseudoMetricSpace X]
    {D : ℕ} (h : IsGeometricallyDoublingWith k X D) (S : Set X) :
    IsGeometricallyDoublingWith k (↥S) (D ^ 2) := by
  classical
  refine ⟨pow_pos h.1 2, fun x r hr ↦ ?_⟩
  have hcover4 : CanCoverBallWith k X (D * D) (x : X) r (r / 4) := by
    have hstep := (h.2 (x : X) r hr).trans fun y ↦ h.2 y (r / 2) (half_pos hr)
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hstep
  obtain ⟨G, hG_card, hG_cov⟩ := hcover4
  let G' : Finset X := G.filter fun w ↦ (ballOfKind k w (r / 4) ∩ S).Nonempty
  let pick : X → ↥S := fun w ↦
    if hw : (ballOfKind k w (r / 4) ∩ S).Nonempty then ⟨hw.some, hw.some_mem.2⟩ else x
  refine ⟨G'.image pick, ?_, fun u hu ↦ ?_⟩
  · calc (G'.image pick).card
      _ ≤ G'.card := Finset.card_image_le
      _ ≤ G.card := Finset.card_filter_le _ _
      _ ≤ D * D := hG_card
      _ = D ^ 2 := (sq D).symm
  · have huX : (u : X) ∈ ballOfKind k (x : X) r := by
      cases k <;> simpa [Subtype.dist_eq] using hu
    rcases mem_iUnion₂.mp (hG_cov huX) with ⟨w, hwG, huw⟩
    have hne : (ballOfKind k w (r / 4) ∩ S).Nonempty := ⟨(u : X), huw, u.2⟩
    have hwG' : w ∈ G' := Finset.mem_filter.mpr ⟨hwG, hne⟩
    refine mem_iUnion₂.mpr ⟨pick w, Finset.mem_image_of_mem pick hwG', ?_⟩
    have hpick_mem : (pick w : X) ∈ ballOfKind k w (r / 4) := by
      dsimp only [pick]
      split_ifs
      exact hne.some_mem.1
    have htri : dist u (pick w) ≤ dist (u : X) w + dist (pick w : X) w := by
      rw [Subtype.dist_eq, dist_comm (pick w : X) w]
      exact dist_triangle (u : X) w (pick w : X)
    cases k
    · simp only [ballOfKind_openBall, Metric.mem_ball] at huw hpick_mem ⊢
      linarith
    · simp only [ballOfKind_closedBall, Metric.mem_closedBall] at huw hpick_mem ⊢
      linarith

/-- Every subset of a geometrically doubling pseudometric space is geometrically doubling. -/
theorem isGeometricallyDoubling_subtype (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    (h : IsGeometricallyDoubling k X) (S : Set X) :
    IsGeometricallyDoubling k (↥S) :=
  let ⟨_, hD⟩ := h
  (isGeometricallyDoublingWith_subtype hD S).isGeometricallyDoubling

end GeomDoubling

/-! ### 3. `maxRNetCard`, `Remark \ref{rnetbounds}`, and Ball-Kind Equivalence -/

section MaxRNetCard

/-- The supremum of cardinalities of finite `r`-nets of kind `k` contained in
`ballOfKind k x (t * r)`, taken over all `x : X` and `r > 0`. -/
noncomputable def maxRNetCard (k : BallKind) (X : Type*) [PseudoMetricSpace X] (t : ℝ) : ℕ∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r) (S : Finset X) (_ : (S : Set X) ⊆ ballOfKind k x (t * r))
    (_ : IsRNetOfKind k r (S : Set X)), (S.card : ℕ∞)

/-- Every finite `r`-net in `ballOfKind k x (t * r)` has cardinality at most `maxRNetCard k X t`. -/
theorem finset_card_le_maxRNetCard {k : BallKind} {X : Type*} [PseudoMetricSpace X] {t : ℝ}
    {x : X} {r : ℝ} (hr : 0 < r) {S : Finset X} (hsub : (S : Set X) ⊆ ballOfKind k x (t * r))
    (hnet : IsRNetOfKind k r (S : Set X)) :
    (S.card : ℕ∞) ≤ maxRNetCard k X t :=
  le_iSup_of_le x <| le_iSup_of_le r <| le_iSup_of_le hr <|
    le_iSup_of_le S <| le_iSup_of_le hsub <| le_iSup (fun _ ↦ (S.card : ℕ∞)) hnet

/-- Upper bound criterion for `maxRNetCard k X t`. -/
theorem maxRNetCard_le {k : BallKind} {X : Type*} [PseudoMetricSpace X] {t : ℝ} {N : ℕ∞}
    (h : ∀ (x : X) (r : ℝ), 0 < r → ∀ S : Finset X,
      (S : Set X) ⊆ ballOfKind k x (t * r) → IsRNetOfKind k r (S : Set X) →
      (S.card : ℕ∞) ≤ N) :
    maxRNetCard k X t ≤ N :=
  iSup₂_le fun x r ↦ iSup_le fun hr ↦ iSup₂_le fun S hsub ↦ iSup_le fun hnet ↦
    h x r hr S hsub hnet

/-- When `X` is nonempty and `0 < t`, `1 ≤ maxRNetCard k X t`. -/
theorem one_le_maxRNetCard (k : BallKind) {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {t : ℝ} (ht : 0 < t) :
    (1 : ℕ∞) ≤ maxRNetCard k X t := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hsub : (({x} : Finset X) : Set X) ⊆ ballOfKind k x (t * 1) := by
    simpa only [Finset.coe_singleton, Set.singleton_subset_iff, mul_one] using
      mem_ballOfKind_self k x ht
  have hcard := finset_card_le_maxRNetCard (k := k) (t := t) (x := x) zero_lt_one hsub
    (by simp)
  simpa only [Finset.card_singleton, Nat.cast_one] using hcard

/-- First inequality of the remark: `M ≤ D`, i.e., `maxRNetCard k X 1 ≤ geomDoublingConst k X`. -/
theorem maxRNetCard_one_le_geomDoublingConst (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    (h : IsGeometricallyDoubling k X) :
    maxRNetCard k X 1 ≤ geomDoublingConst k X := by
  refine maxRNetCard_le fun x r hr S hsub hnet ↦ ?_
  obtain ⟨F, hF_card, hF_cov⟩ := (isGeometricallyDoublingWith_geomDoublingConst h).2 x r hr
  have hcovS : (S : Set X) ⊆ ⋃ w ∈ F, ballOfKind k w (r / 2) :=
    hsub.trans (by simpa only [one_mul] using hF_cov)
  exact Nat.cast_le.mpr
    ((finset_card_le_of_isRNetOfKind_subset_biUnion hnet hcovS).trans hF_card)

/-- Finiteness of `maxRNetCard k X 2` for every geometrically doubling space. -/
theorem maxRNetCard_two_lt_top (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    (h : IsGeometricallyDoubling k X) :
    maxRNetCard k X 2 < ⊤ := by
  have hD := isGeometricallyDoublingWith_geomDoublingConst h
  let D := geomDoublingConst k X
  have hle : maxRNetCard k X 2 ≤ (D ^ 2 : ℕ∞) := by
    refine maxRNetCard_le fun x r hr S hsub hnet ↦ ?_
    have h2r : 0 < 2 * r := by positivity
    have hcov2 := (hD.2 x (2 * r) h2r).trans fun y ↦ hD.2 y ((2 * r) / 2) (half_pos h2r)
    obtain ⟨F, hF_card, hF_cov⟩ := hcov2
    have hcovS : (S : Set X) ⊆ ⋃ w ∈ F, ballOfKind k w (r / 2) := by
      simpa only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using hsub.trans hF_cov
    have hcard : S.card ≤ D ^ 2 :=
      (finset_card_le_of_isRNetOfKind_subset_biUnion hnet hcovS).trans
        (by simpa only [sq] using hF_card)
    exact_mod_cast hcard
  exact hle.trans_lt (ENat.natCast_lt_top (D ^ 2))

/-- Second inequality of the remark: for a nonempty geometrically doubling space,
`geomDoublingConst k X ≤ maxRNetCard k X 2` and `maxRNetCard k X 2 < ⊤`. -/
theorem geomDoublingConst_le_maxRNetCard_two (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] (h : IsGeometricallyDoubling k X) :
    (geomDoublingConst k X : ℕ∞) ≤ maxRNetCard k X 2 ∧ maxRNetCard k X 2 < ⊤ := by
  have hlt : maxRNetCard k X 2 < ⊤ := maxRNetCard_two_lt_top k h
  let M₂ : ℕ := (maxRNetCard k X 2).toNat
  have hM₂_eq : (M₂ : ℕ∞) = maxRNetCard k X 2 := ENat.natCast_toNat_eq_self.mpr hlt.ne
  have hM₂_pos : 0 < M₂ := by
    have h1 : (1 : ℕ∞) ≤ (M₂ : ℕ∞) := hM₂_eq.symm ▸ one_le_maxRNetCard k zero_lt_two
    exact Nat.cast_le.mp h1
  have hdoub : IsGeometricallyDoublingWith k X M₂ := by
    refine ⟨hM₂_pos, fun x r hr ↦ ?_⟩
    obtain ⟨S, hSB, hSnet, hSmax⟩ := exists_maximal_rNet_subset k (r / 2) (ballOfKind k x r)
    have hfin_bound : ∀ F : Finset X, (F : Set X) ⊆ S → F.card ≤ M₂ := fun F hFS ↦ by
      have hsub : (F : Set X) ⊆ ballOfKind k x (2 * (r / 2)) := by
        simpa only [mul_div_cancel₀ r (two_ne_zero (α := ℝ))] using hFS.trans hSB
      have hcard := finset_card_le_maxRNetCard (k := k) (t := 2) (x := x) (half_pos hr) hsub
        (hSnet.mono hFS)
      rw [← hM₂_eq] at hcard
      exact Nat.cast_le.mp hcard
    have hS_fin : S.Finite := by
      by_contra hinf
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M₂ + 1)
      have hle := hfin_bound F hFS
      omega
    refine ⟨hS_fin.toFinset, hfin_bound hS_fin.toFinset (by simp), ?_⟩
    have hcov := subset_biUnion_ballOfKind_of_maximal_rNet (half_pos hr) hSB hSnet hSmax
    simpa only [Set.Finite.mem_toFinset] using hcov
  have hD_le := geomDoublingConst_le_of_isGeometricallyDoublingWith hdoub
  refine ⟨?_, hlt⟩
  rw [← hM₂_eq]
  exact Nat.cast_le.mpr hD_le

/-- Open-ball and closed-ball geometrically doubling conditions are equivalent. -/
theorem isGeometricallyDoubling_openBall_iff_closedBall {X : Type*} [PseudoMetricSpace X] :
    IsGeometricallyDoubling .openBall X ↔ IsGeometricallyDoubling .closedBall X := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D ^ 2, pow_pos hD.1 2, fun x r hr ↦ ?_⟩
    have h2r : 0 < 2 * r := by positivity
    have hcov2 := (hD.2 x (2 * r) h2r).trans fun y ↦ hD.2 y ((2 * r) / 2) (half_pos h2r)
    obtain ⟨F, hF_card, hF_cov⟩ := hcov2
    refine ⟨F, by simpa only [sq] using hF_card, fun z hz ↦ ?_⟩
    have hz_open : z ∈ ballOfKind .openBall x (2 * r) := by
      simp only [ballOfKind_openBall, Metric.mem_ball]
      simp only [ballOfKind_closedBall, Metric.mem_closedBall] at hz
      linarith
    rcases mem_iUnion₂.mp (hF_cov hz_open) with ⟨w, hwF, hzw⟩
    refine mem_iUnion₂.mpr ⟨w, hwF, ball_subset_ballOfKind .closedBall w (r / 2) ?_⟩
    simpa only [ballOfKind_openBall, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using hzw
  · rintro ⟨D, hD⟩
    refine ⟨D ^ 2, pow_pos hD.1 2, fun x r hr ↦ ?_⟩
    have hcov2 := (hD.2 x r hr).trans fun y ↦ hD.2 y (r / 2) (half_pos hr)
    obtain ⟨F, hF_card, hF_cov⟩ := hcov2
    refine ⟨F, by simpa only [sq] using hF_card, fun z hz ↦ ?_⟩
    have hz_closed : z ∈ ballOfKind .closedBall x r :=
      ballOfKind_subset_closedBall .openBall x r hz
    rcases mem_iUnion₂.mp (hF_cov hz_closed) with ⟨w, hwF, hzw⟩
    refine mem_iUnion₂.mpr ⟨w, hwF, ?_⟩
    simp only [ballOfKind_openBall, Metric.mem_ball]
    simp only [ballOfKind_closedBall, Metric.mem_closedBall] at hzw
    linarith

end MaxRNetCard

/-! ### 4. Hytönen Covering Equivalence (`Lemma \ref{hyt}`) -/

section Hytonen

private lemma canCover_div_two_pow {k : BallKind} {X : Type*} [PseudoMetricSpace X] {N : ℕ}
    (h : ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (r / 2)) (m : ℕ) (x : X) {r : ℝ}
    (hr : 0 < r) : CanCoverBallWith k X (N ^ m) x r (r / 2 ^ m) := by
  induction m generalizing x r with
  | zero =>
    refine ⟨{x}, by simp, fun z hz ↦ ?_⟩
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, pow_zero, div_one]
    exact hz
  | succ m ih =>
    have hstep := (h x r hr).trans fun y ↦ ih y (half_pos hr)
    simpa only [div_div, ← pow_succ', mul_comm N (N ^ m), ← pow_succ] using hstep

private lemma canCover_pow_mul {k : BallKind} {X : Type*} [PseudoMetricSpace X] {N : ℕ} {t : ℝ}
    (ht : 0 < t) (h : ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (t * r)) (m : ℕ)
    (x : X) {r : ℝ} (hr : 0 < r) : CanCoverBallWith k X (N ^ m) x r (t ^ m * r) := by
  induction m generalizing x r with
  | zero =>
    refine ⟨{x}, by simp, fun z hz ↦ ?_⟩
    simpa only [pow_zero, one_mul, Finset.mem_singleton, iUnion_iUnion_eq_left] using hz
  | succ m ih =>
    have hstep := (h x r hr).trans fun y ↦ ih y (mul_pos ht hr)
    simpa only [mul_assoc, ← mul_assoc (t ^ m) t r, ← pow_succ, mul_comm N (N ^ m),
      ← pow_succ'] using hstep

/-- Implication `1) → 2)` of Hytönen's covering lemma. -/
theorem hyt_one_imp_two (k : BallKind) (X : Type*) [PseudoMetricSpace X] {N : ℕ}
    (h1 : ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (r / 2)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (x : X) (r : ℝ), 0 < r →
      CanCoverBallWith k X (N ^ Nat.ceil (-Real.logb 2 t)) x r (t * r) := by
  rintro t ⟨ht0, ht1⟩ x r hr
  let m : ℕ := Nat.ceil (-Real.logb 2 t)
  have hm_ge : -Real.logb 2 t ≤ (m : ℝ) := Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ (-(m : ℝ)) ≤ t := by
    calc (2 : ℝ) ^ (-(m : ℝ))
      _ ≤ (2 : ℝ) ^ Real.logb 2 t :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = t := Real.rpow_logb zero_lt_two (by norm_num) ht0
  have hdiv : r / (2 : ℝ) ^ m ≤ t * r := by
    have h2 : (1 : ℝ) / (2 : ℝ) ^ m ≤ t := by
      simpa only [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div] using hrpow
    calc r / (2 : ℝ) ^ m
      _ = ((1 : ℝ) / (2 : ℝ) ^ m) * r := by ring
      _ ≤ t * r := mul_le_mul_of_nonneg_right h2 hr.le
  exact (canCover_div_two_pow h1 m x hr).mono_radius_right hdiv

/-- Implication `2) → 3)` of Hytönen's covering lemma, specialized at `t = 3 / 4`. -/
theorem hyt_two_imp_three (k : BallKind) (X : Type*) [PseudoMetricSpace X] {N : ℕ}
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (x : X) (r : ℝ), 0 < r →
      CanCoverBallWith k X (N ^ Nat.ceil (-Real.logb 2 t)) x r (t * r)) :
    ∃ t ∈ Ioo (1 / 2 : ℝ) 1, ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (t * r) := by
  have ht_mem : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num
  have ht_mem01 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hlog_neg : Real.logb 2 (3 / 4 : ℝ) < 0 :=
    Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  have hlog_ge : (-1 : ℝ) ≤ Real.logb 2 (3 / 4 : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr (by norm_num)
  have hceil : Nat.ceil (-Real.logb 2 (3 / 4 : ℝ)) = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by simp; linarith, by linarith⟩
  refine ⟨3 / 4, ht_mem, fun x r hr ↦ ?_⟩
  simpa only [hceil, pow_one] using h2 (3 / 4) ht_mem01 x r hr

/-- Implication `3) → 4)` of Hytönen's covering lemma. -/
theorem hyt_three_imp_four (k : BallKind) (X : Type*) [PseudoMetricSpace X] {N : ℕ}
    {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1)
    (h3 : ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (t * r)) :
    ∀ (x : X) (r : ℝ), 0 < r →
      CanCoverBallWith k X (N ^ Nat.ceil (-1 / Real.logb 2 t)) x r (r / 2) := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht1 : t < 1 := ht.2
  have hlog_neg : Real.logb 2 t < 0 := Real.logb_neg (by norm_num) ht0 ht1
  have hneg_pos : 0 < -Real.logb 2 t := neg_pos.mpr hlog_neg
  let m : ℕ := Nat.ceil (-1 / Real.logb 2 t)
  have hm_ge : -1 / Real.logb 2 t ≤ (m : ℝ) := Nat.le_ceil _
  have hm_eq : 1 / (-Real.logb 2 t) ≤ (m : ℝ) := by
    simpa only [neg_div, div_neg] using hm_ge
  have hm_mul : (1 : ℝ) ≤ (m : ℝ) * (-Real.logb 2 t) :=
    (div_le_iff₀ hneg_pos).mp hm_eq
  have hlog_pow : Real.logb 2 (t ^ m) ≤ -1 := by
    rw [Real.logb_pow]
    linarith
  have hpow_le : t ^ m ≤ 1 / 2 := by
    have hrpow := (Real.logb_le_iff_le_rpow (by norm_num) (pow_pos ht0 m)).mp hlog_pow
    simpa only [show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num] using hrpow
  intro x r hr
  have hrad : t ^ m * r ≤ r / 2 := by
    calc t ^ m * r
      _ ≤ (1 / 2 : ℝ) * r := mul_le_mul_of_nonneg_right hpow_le hr.le
      _ = r / 2 := by ring
  exact (canCover_pow_mul ht0 h3 m x hr).mono_radius_right hrad

/-- Combined four-statement Hytönen covering equivalence chain. -/
theorem lemma_hyt (k : BallKind) (X : Type*) [PseudoMetricSpace X] (N : ℕ) :
    ((∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (r / 2)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (x : X) (r : ℝ), 0 < r →
        CanCoverBallWith k X (N ^ Nat.ceil (-Real.logb 2 t)) x r (t * r)) ∧
    ((∀ t ∈ Ioo (0 : ℝ) 1, ∀ (x : X) (r : ℝ), 0 < r →
        CanCoverBallWith k X (N ^ Nat.ceil (-Real.logb 2 t)) x r (t * r)) →
      ∃ t ∈ Ioo (1 / 2 : ℝ) 1, ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (t * r)) ∧
    (∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r (t * r)) →
        ∀ (x : X) (r : ℝ), 0 < r →
          CanCoverBallWith k X (N ^ Nat.ceil (-1 / Real.logb 2 t)) x r (r / 2)) :=
  ⟨fun h1 ↦ hyt_one_imp_two k X h1,
   fun h2 ↦ hyt_two_imp_three k X h2,
   fun _ ht h3 ↦ hyt_three_imp_four k X ht h3⟩

end Hytonen

/-! ### 5. Characterization of Geometrically Doubling Spaces and Extrapolation -/

section Characterization

/-- Every finite weighted Dirac combination over a `Finset` is `τ`-additive when open sets
are measurable. -/
theorem isTauAdditive_weightedDiracFinsetSum {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (pts : ι → X) (c : ι → ℝ) :
    IsTauAdditive (weightedDiracFinsetSum s pts c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [weightedDiracFinsetSum_empty]
    exact instIsTauAdditiveZero
  | @insert i s hi ih =>
    rw [weightedDiracFinsetSum_insert hi]
    exact instIsTauAdditiveAdd _ _

/-- Every finite weighted Dirac combination `weightedDiracSum pts c` is `τ`-additive when open
sets are measurable. -/
theorem isTauAdditive_weightedDiracSum {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (pts : ι → X) (c : ι → ℝ) :
    IsTauAdditive (weightedDiracSum pts c) :=
  isTauAdditive_weightedDiracFinsetSum Finset.univ pts c

/-- Quantitative upper bound on `maxRNetCard k X t` for `1 < t` in a geometrically doubling
space: `maxRNetCard k X t ≤ (geomDoublingConst k X ^ Nat.ceil (Real.logb 2 (2 * t)) : ℕ∞)`. -/
theorem maxRNetCard_le_of_isGeometricallyDoubling (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    (h : IsGeometricallyDoubling k X) {t : ℝ} (ht : 1 < t) :
    maxRNetCard k X t ≤
      ((geomDoublingConst k X ^ Nat.ceil (Real.logb 2 (2 * t)) : ℕ) : ℕ∞) := by
  have h1 := (isGeometricallyDoublingWith_geomDoublingConst h).2
  have ht'_mem : 1 / (2 * t) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_lt_one (by positivity)]
    linarith⟩
  have hlog_eq : -Real.logb 2 (1 / (2 * t)) = Real.logb 2 (2 * t) := by
    rw [one_div, Real.logb_inv, neg_neg]
  have hcov_fn := hyt_one_imp_two k X h1 (1 / (2 * t)) ht'_mem
  refine maxRNetCard_le fun x r hr S hsub hnet ↦ ?_
  have htr : 0 < t * r := mul_pos (zero_lt_one.trans ht) hr
  obtain ⟨F, hF_card, hF_cov⟩ := hcov_fn x (t * r) htr
  have hrad : (1 / (2 * t)) * (t * r) = r / 2 := by
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    field_simp [ht0]
  rw [hrad] at hF_cov
  rw [hlog_eq] at hF_card
  exact Nat.cast_le.mpr
    ((finset_card_le_of_isRNetOfKind_subset_biUnion hnet (hsub.trans hF_cov)).trans hF_card)

private lemma ennreal_inv_le_mul_inv {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbtop : b ≠ ⊤)
    (h : a ≤ b * c) : c⁻¹ ≤ b * a⁻¹ := by
  have h1 : (b * c)⁻¹ ≤ a⁻¹ := ENNReal.inv_le_inv.mpr h
  rw [ENNReal.mul_inv (Or.inl hb0) (Or.inl hbtop)] at h1
  calc c⁻¹
    _ = (b * b⁻¹) * c⁻¹ := by rw [ENNReal.mul_inv_cancel hb0 hbtop, one_mul]
    _ = b * (b⁻¹ * c⁻¹) := by ring
    _ ≤ b * a⁻¹ := by gcongr

private lemma exists_pos_le_measure_ballOfKind_on_subset (k : BallKind) {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)
    (h : IsGeometricallyDoubling k X) {t s : ℝ} (ht : 1 < t) (hs : 0 < s) (y : X) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∀ {R : Set X}, R ⊆ ballOfKind k y (t * s) ∩ μ.support →
      ∀ x ∈ R, m ≤ μ (ballOfKind k x s) := by
  classical
  have h1 := (isGeometricallyDoublingWith_geomDoublingConst h).2
  have ht'_mem : 1 / (4 * t) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_lt_one (by positivity)]
    linarith⟩
  have hts : 0 < t * s := mul_pos (zero_lt_one.trans ht) hs
  obtain ⟨F, -, hF_cov⟩ := hyt_one_imp_two k X h1 (1 / (4 * t)) ht'_mem y (t * s) hts
  have hrad : (1 / (4 * t)) * (t * s) = s / 4 := by
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    field_simp [ht0]
  rw [hrad] at hF_cov
  let B : Set X := ballOfKind k y (t * s) ∩ μ.support
  let F_B : Finset X := F.filter fun w ↦ (B ∩ ballOfKind k w (s / 4)).Nonempty
  by_cases hFB_ne : F_B.Nonempty
  · let g : X → ℝ≥0∞ := fun w ↦
      if hw : (B ∩ ballOfKind k w (s / 4)).Nonempty then μ (ballOfKind k hw.some (s / 2)) else 1
    obtain ⟨w₀, hw₀_mem, hm_eq⟩ := F_B.exists_mem_eq_inf' hFB_ne g
    refine ⟨F_B.inf' hFB_ne g, ?_, fun {R} hRB x hxR ↦ ?_⟩
    · rw [hm_eq]
      have hw₀_ne : (B ∩ ballOfKind k w₀ (s / 4)).Nonempty :=
        (Finset.mem_filter.mp hw₀_mem).2
      dsimp only [g]
      split_ifs
      exact measure_ballOfKind_pos k μ hw₀_ne.some_mem.1.2 (half_pos hs)
    · have hxB : x ∈ B := hRB hxR
      rcases mem_iUnion₂.mp (hF_cov hxB.1) with ⟨w, hwF, hxw⟩
      have hw_ne : (B ∩ ballOfKind k w (s / 4)).Nonempty := ⟨x, hxB, hxw⟩
      have hwFB : w ∈ F_B := Finset.mem_filter.mpr ⟨hwF, hw_ne⟩
      have hm_le : F_B.inf' hFB_ne g ≤ g w := Finset.inf'_le g hwFB
      dsimp only [g] at hm_le
      split_ifs at hm_le
      set x₀ : X := hw_ne.some
      have hw_some : x₀ ∈ ballOfKind k w (s / 4) := hw_ne.some_mem.2
      have hsub : ballOfKind k x₀ (s / 2) ⊆ ballOfKind k x s := by
        intro z hz
        have htri : dist z x ≤ dist z x₀ + dist x₀ w + dist x w := by
          have h1 := dist_triangle z x₀ x
          have h2 := dist_triangle x₀ w x
          rw [dist_comm w x] at h2
          linarith
        cases k
        · simp only [ballOfKind_openBall, Metric.mem_ball] at hz hxw hw_some ⊢
          linarith
        · simp only [ballOfKind_closedBall, Metric.mem_closedBall] at hz hxw hw_some ⊢
          linarith
      exact hm_le.trans (measure_mono hsub)
  · refine ⟨1, zero_lt_one, fun {R} hRB x hxR ↦ ?_⟩
    have hxB : x ∈ B := hRB hxR
    rcases mem_iUnion₂.mp (hF_cov hxB.1) with ⟨w, hwF, hxw⟩
    exact False.elim (hFB_ne ⟨w, Finset.mem_filter.mpr ⟨hwF, ⟨x, hxB, hxw⟩⟩⟩)

/-- Pointwise bound `conjugateFn k μ t s y ≤ maxRNetCard k X t` for all `y : X` when `X` is
geometrically doubling, `1 < t`, `0 < s`, and `μ` is `τ`-additive and finite on bounded sets. -/
theorem conjugateFn_le_maxRNetCard (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] (h : IsGeometricallyDoubling k X) {t s : ℝ} (ht : 1 < t)
    (hs : 0 < s) (y : X) :
    conjugateFn k μ t s y ≤ maxRNetCard k X t := by
  classical
  have hmax_le := maxRNetCard_le_of_isGeometricallyDoubling k h ht
  have hmax_lt : maxRNetCard k X t < ⊤ :=
    hmax_le.trans_lt (ENat.natCast_lt_top _)
  let M : ℕ := (maxRNetCard k X t).toNat
  have hM_eq : (M : ℕ∞) = maxRNetCard k X t := ENat.natCast_toNat_eq_self.mpr hmax_lt.ne
  have hM_enn : ((M : ℕ∞) : ℝ≥0∞) = (M : ℝ≥0∞) := ENat.toENNReal_coe M
  rw [← hM_eq, hM_enn]
  let B : Set X := ballOfKind k y (t * s) ∩ μ.support
  obtain ⟨m_lb, hm_lb_pos, hm_lb⟩ :=
    exists_pos_le_measure_ballOfKind_on_subset k μ h ht hs y
  have hconj_eps : ∀ ε : ℝ, 0 < ε →
      conjugateFn k μ t s y ≤ ENNReal.ofReal (1 + ε) * (M : ℝ≥0∞) := by
    intro ε hε
    let c : ℝ≥0∞ := ENNReal.ofReal (1 + ε)
    have hc_gt : (1 : ℝ≥0∞) < c := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr
        (by linarith : (1 : ℝ) < 1 + ε)
    have hc_ne0 : c ≠ 0 := (zero_lt_one.trans hc_gt).ne'
    have hc_netop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    let Good : (n : ℕ) → (Fin n → X) → Prop := fun n u ↦
      (∀ i : Fin n, u i ∈ B) ∧
      (∀ i j : Fin n, j < i → u i ∉ ballOfKind k (u j) s) ∧
      (∀ i : Fin n, ∀ x ∈ B, (∀ j : Fin n, j < i → x ∉ ballOfKind k (u j) s) →
        μ (ballOfKind k (u i) s) ≤ c * μ (ballOfKind k x s))
    have hgood_net : ∀ {n : ℕ} {u : Fin n → X}, Good n u →
        IsRNetOfKind k s (Set.range u) ∧ Function.Injective u := by
      intro n u hu
      have hinj : Function.Injective u := by
        intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact False.elim (hu.2.1 j i hlt (hij ▸ mem_ballOfKind_self k (u i) hs))
        · rfl
        · exact False.elim (hu.2.1 i j hgt (hij.symm ▸ mem_ballOfKind_self k (u j) hs))
      have hnet : IsRNetOfKind k s (Set.range u) := by
        have hstep : ∀ i j : Fin n, i ≠ j → u i ∉ ballOfKind k (u j) s := by
          intro i j hij
          rcases lt_trichotomy i j with hlt | heq | hgt
          · have hji : u j ∉ ballOfKind k (u i) s := hu.2.1 j i hlt
            exact fun hmem ↦ hji (mem_ballOfKind_comm.mp hmem)
          · exact False.elim (hij heq)
          · exact hu.2.1 i j hgt
        cases k
        · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
          have h := hstep i j (fun h ↦ hne (congrArg u h))
          simp only [ballOfKind_openBall, Metric.mem_ball, not_lt] at h
          exact h
        · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
          have h := hstep i j (fun h ↦ hne (congrArg u h))
          simp only [ballOfKind_closedBall, Metric.mem_closedBall, not_le] at h
          exact h
      exact ⟨hnet, hinj⟩
    have hgood_le : ∀ {n : ℕ} {u : Fin n → X}, Good n u → n ≤ M := by
      intro n u hu
      obtain ⟨hnet, hinj⟩ := hgood_net hu
      let S : Finset X := Finset.univ.image u
      have hS_coe : (S : Set X) = Set.range u := by
        ext z
        simp [S]
      have hS_sub : (S : Set X) ⊆ ballOfKind k y (t * s) := by
        rw [hS_coe]
        rintro _ ⟨i, rfl⟩
        exact (hu.1 i).1
      have hS_net : IsRNetOfKind k s (S : Set X) := hS_coe ▸ hnet
      have hcard_le := finset_card_le_maxRNetCard (k := k) (t := t) (x := y) hs hS_sub hS_net
      rw [← hM_eq, Nat.cast_le, Finset.card_image_of_injective Finset.univ hinj,
        Finset.card_fin] at hcard_le
      exact hcard_le
    let S_good : Finset ℕ := (Finset.range (M + 1)).filter fun n ↦ ∃ u : Fin n → X, Good n u
    have h0_mem : 0 ∈ S_good :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M),
        ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    let m : ℕ := S_good.max' ⟨0, h0_mem⟩
    have hm_mem : m ∈ S_good := Finset.max'_mem S_good ⟨0, h0_mem⟩
    have hm_le_M : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hm_mem).2
    have hcov_B : ∀ x ∈ B, ∃ i : Fin m, x ∈ ballOfKind k (u i) s := by
      by_contra hnot
      push Not at hnot
      obtain ⟨x₀, hx₀B, hx₀_miss⟩ := hnot
      let R : Set X := {x ∈ B | ∀ i : Fin m, x ∉ ballOfKind k (u i) s}
      have hR_sub : R ⊆ B := fun _ hx ↦ hx.1
      have hR_ne : R.Nonempty := ⟨x₀, hx₀B, hx₀_miss⟩
      let b : ℝ≥0∞ := ⨅ x : ↥R, μ (ballOfKind k (x : X) s)
      have hb_pos : 0 < b := by
        refine lt_of_lt_of_le hm_lb_pos (le_iInf fun x ↦ hm_lb hR_sub x.1 x.2)
      have hb_lt : b < ⊤ := by
        have hle_x0 : b ≤ μ (ballOfKind k x₀ s) :=
          iInf_le (fun x : ↥R ↦ μ (ballOfKind k (x : X) s)) ⟨x₀, hx₀B, hx₀_miss⟩
        exact hle_x0.trans_lt (measure_ballOfKind_lt_top k μ x₀ s)
      have hlt_cb : b < c * b := by
        nth_rw 1 [← one_mul b]
        exact ENNReal.mul_lt_mul_left hb_pos.ne' hb_lt.ne hc_gt
      have : Nonempty (↥R) := ⟨⟨x₀, hx₀B, hx₀_miss⟩⟩
      obtain ⟨w, hw⟩ := iInf_lt_iff.mp hlt_cb
      let u' : Fin (m + 1) → X := Fin.snoc u w.1
      have hu'_last : u' (Fin.last m) = w.1 := by simp [u']
      have hu'_cast : ∀ i : Fin m, u' i.castSucc = u i := fun i ↦ by simp [u']
      have hGood' : Good (m + 1) u' := by
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i x hxB hmiss ↦ ?_⟩
        · by_cases hi : i = Fin.last m
          · subst hi; rw [hu'_last]; exact w.2.1
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            rw [hu'_cast]; exact hu.1 i'
        · by_cases hi : i = Fin.last m
          · subst hi
            by_cases hj : j = Fin.last m
            · subst hj; exact absurd hij (lt_irrefl _)
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              rw [hu'_last, hu'_cast]; exact w.2.2 j'
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            by_cases hj : j = Fin.last m
            · subst hj; exact absurd hij (not_lt_of_ge (Fin.le_last _))
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              rw [hu'_cast, hu'_cast]
              exact hu.2.1 i' j'
                (Fin.lt_def.mpr (by simpa only [Fin.val_castSucc] using Fin.lt_def.mp hij))
        · by_cases hi : i = Fin.last m
          · subst hi; rw [hu'_last]
            have hxb : b ≤ μ (ballOfKind k x s) :=
              iInf_le (fun z : ↥R ↦ μ (ballOfKind k (z : X) s))
                ⟨x, hxB, fun j ↦ by
                  simpa only [hu'_cast] using hmiss j.castSucc (Fin.castSucc_lt_last j)⟩
            exact hw.le.trans (by gcongr)
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            rw [hu'_cast]
            exact hu.2.2 i' x hxB fun j hj ↦ by
              simpa only [hu'_cast] using hmiss j.castSucc
                (Fin.lt_def.mpr (by simpa only [Fin.val_castSucc] using Fin.lt_def.mp hj))
      have hm1_le : m + 1 ≤ M := hgood_le hGood'
      have hm1_mem : m + 1 ∈ S_good :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm1_le), ⟨u', hGood'⟩⟩
      exact absurd (S_good.le_max' (m + 1) hm1_mem) (Nat.not_le_of_gt (Nat.lt_succ_self m))
    have hpt_le : ∀ x ∈ B,
        (μ (ballOfKind k x s))⁻¹ ≤
          c * ∑ i : Fin m,
            (ballOfKind k (u i) s).indicator (fun _ ↦ (μ (ballOfKind k (u i) s))⁻¹) x := by
      intro x hxB
      have hex : ∃ n : ℕ, ∃ hn : n < m, x ∈ ballOfKind k (u ⟨n, hn⟩) s := by
        obtain ⟨i, hi⟩ := hcov_B x hxB
        exact ⟨i.1, i.2, hi⟩
      let i₀_nat : ℕ := Nat.find hex
      have hi₀_spec := Nat.find_spec hex
      let i₀ : Fin m := ⟨i₀_nat, hi₀_spec.1⟩
      have hi₀_mem : x ∈ ballOfKind k (u i₀) s := hi₀_spec.2
      have hi₀_first : ∀ j : Fin m, j < i₀ → x ∉ ballOfKind k (u j) s := fun j hj hmem ↦
        Nat.find_min hex (show j.1 < i₀_nat from hj) ⟨j.2, hmem⟩
      have hμ_le : μ (ballOfKind k (u i₀) s) ≤ c * μ (ballOfKind k x s) :=
        hu.2.2 i₀ x hxB hi₀_first
      have hinv_le : (μ (ballOfKind k x s))⁻¹ ≤ c * (μ (ballOfKind k (u i₀) s))⁻¹ :=
        ennreal_inv_le_mul_inv hc_ne0 hc_netop hμ_le
      have hterm_le : (μ (ballOfKind k (u i₀) s))⁻¹ ≤
          ∑ i : Fin m,
            (ballOfKind k (u i) s).indicator (fun _ ↦ (μ (ballOfKind k (u i) s))⁻¹) x := by
        have hsingle := Finset.single_le_sum
          (f := fun i : Fin m ↦
            (ballOfKind k (u i) s).indicator (fun _ ↦ (μ (ballOfKind k (u i) s))⁻¹) x)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
        simpa only [Set.indicator_of_mem hi₀_mem] using hsingle
      exact hinv_le.trans (by gcongr)
    have hae_eq :
        (ballOfKind k y (t * s)).indicator (fun x ↦ (μ (ballOfKind k x s))⁻¹) =ᵐ[μ]
          B.indicator (fun x ↦ (μ (ballOfKind k x s))⁻¹) := by
      filter_upwards [mem_ae_iff.mpr (IsTauAdditive.measure_compl_support μ)] with x hx
      by_cases hxy : x ∈ ballOfKind k y (t * s)
      · simp [B, hxy, hx]
      · simp [B, hxy]
    have hm_term : ∀ i : Fin m, Measurable fun x : X ↦
        (ballOfKind k (u i) s).indicator (fun _ ↦ (μ (ballOfKind k (u i) s))⁻¹) x := fun i ↦
      measurable_const.indicator (measurableSet_ballOfKind k (u i) s)
    calc conjugateFn k μ t s y
      _ = ∫⁻ x, B.indicator (fun x ↦ (μ (ballOfKind k x s))⁻¹) x ∂μ := by
          rw [conjugateFn_def]
          exact lintegral_congr_ae hae_eq
      _ ≤ ∫⁻ x, c * ∑ i : Fin m,
            (ballOfKind k (u i) s).indicator (fun _ ↦ (μ (ballOfKind k (u i) s))⁻¹) x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hxB : x ∈ B
          · rw [Set.indicator_of_mem hxB]
            exact hpt_le x hxB
          · rw [Set.indicator_of_notMem hxB]
            exact zero_le
      _ = c * ∫⁻ x, ∑ i : Fin m,
            (ballOfKind k (u i) s).indicator (fun _ ↦ (μ (ballOfKind k (u i) s))⁻¹) x ∂μ :=
          lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ hm_term i)
      _ = c * ∑ i : Fin m, ∫⁻ x,
            (ballOfKind k (u i) s).indicator (fun _ ↦ (μ (ballOfKind k (u i) s))⁻¹) x ∂μ := by
          congr 1
          exact lintegral_finsetSum _ fun i _ ↦ hm_term i
      _ = c * ∑ i : Fin m, (μ (ballOfKind k (u i) s))⁻¹ * μ (ballOfKind k (u i) s) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_indicator (measurableSet_ballOfKind k (u i) s), setLIntegral_const]
      _ ≤ c * ∑ _i : Fin m, (1 : ℝ≥0∞) := by
          gcongr
          exact ENNReal.inv_mul_le_one _
      _ = c * (m : ℝ≥0∞) := by simp
      _ ≤ c * (M : ℝ≥0∞) := by gcongr
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let ε : ℝ := (δ : ℝ) / ((M : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have h1 : ENNReal.ofReal (1 + ε) * (M : ℝ≥0∞) =
      (M : ℝ≥0∞) + ENNReal.ofReal ε * (M : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one, add_mul, one_mul]
  have h2 : ENNReal.ofReal ε * (M : ℝ≥0∞) ≤ (δ : ℝ≥0∞) := by
    have hM_eq_ofReal : (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := by simp
    rw [hM_eq_ofReal, ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ε * (M : ℝ)
      _ = (δ : ℝ) * ((M : ℝ) / ((M : ℝ) + 1)) := by dsimp only [ε]; ring
      _ ≤ (δ : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) δ.coe_nonneg
      _ = (δ : ℝ) := mul_one _
  exact (hconj_eps ε hε).trans (h1.le.trans (by gcongr))

/-- Essential supremum bound `eLpNormEssSup (conjugateFn k μ t s) μ ≤ maxRNetCard k X t`. -/
theorem eLpNormEssSup_conjugateFn_le_maxRNetCard (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsTauAdditive μ]
    [IsFiniteMeasureOnBounded μ] (h : IsGeometricallyDoubling k X) {t s : ℝ} (ht : 1 < t)
    (hs : 0 < s) :
    eLpNormEssSup (conjugateFn k μ t s) μ ≤ maxRNetCard k X t :=
  eLpNormEssSup_le_of_ae_eNorm_bound <| ae_of_all _ fun y ↦ by
    simpa only [eNorm_eq_self] using conjugateFn_le_maxRNetCard k μ h ht hs y

/-- Implication `1) → 2)` of the characterization theorem: if `X` is geometrically doubling,
then for every `t > 1`, `maxRNetCard k X t ≤ geomDoublingConst k X ^ ⌈log_2(2t)⌉`, and every
`τ`-additive finite-on-bounded measure `μ` satisfies `‖A_{t,s,μ}‖_{L^1 → L^1} ≤ maxRNetCard k X t`
for all `s > 0`. -/
theorem geomdoubling_one_imp_two (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (h : IsGeometricallyDoubling k X)
    {t : ℝ} (ht : 1 < t) :
    maxRNetCard k X t ≤
        ((geomDoublingConst k X ^ Nat.ceil (Real.logb 2 (2 * t)) : ℕ) : ℕ∞) ∧
      ∀ (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] {s : ℝ} (hs : 0 < s),
        eLpNormEssSup (conjugateFn k μ t s) μ ≤ maxRNetCard k X t ∧
        (∀ f : Lp ℝ 1 μ,
          MemLp (modifiedAverage k μ t s f) 1 μ ∧
            eLpNorm (modifiedAverage k μ t s f) 1 μ ≤
              (maxRNetCard k X t : ℝ≥0∞) * eLpNorm f 1 μ) ∧
        (∀ ha : eLpNormEssSup (conjugateFn k μ t s) μ < ⊤,
          ‖modifiedAverageCLM k μ t s hs ha‖ ≤
            (maxRNetCard k X t : ℝ≥0∞).toReal ∧
          (maxRNetCard k X t : ℝ≥0∞).toReal ≤
            (geomDoublingConst k X : ℝ) ^ Nat.ceil (Real.logb 2 (2 * t))) := by
  have hmax_le := maxRNetCard_le_of_isGeometricallyDoubling k h ht
  have hmax_lt : maxRNetCard k X t < ⊤ := hmax_le.trans_lt (ENat.natCast_lt_top _)
  let M : ℕ := (maxRNetCard k X t).toNat
  have hM_eq : (M : ℕ∞) = maxRNetCard k X t := ENat.natCast_toNat_eq_self.mpr hmax_lt.ne
  have hM_enn : (maxRNetCard k X t : ℝ≥0∞) = (M : ℝ≥0∞) := by
    rw [← hM_eq, ENat.toENNReal_coe]
  refine ⟨hmax_le, fun μ _ _ s hs ↦ ?_⟩
  have hess := eLpNormEssSup_conjugateFn_le_maxRNetCard k μ h ht hs
  have hl1 : ∀ f : Lp ℝ 1 μ,
      MemLp (modifiedAverage k μ t s f) 1 μ ∧
        eLpNorm (modifiedAverage k μ t s f) 1 μ ≤ (maxRNetCard k X t : ℝ≥0∞) * eLpNorm f 1 μ := by
    rw [hM_enn]
    exact (l1_bound_iff_conjugateFn_essSup_le k μ t hs (M : ℝ≥0)).mpr
      (by simpa only [ENNReal.coe_natCast, hM_enn] using hess)
  refine ⟨hess, hl1, fun ha ↦ ?_⟩
  have hop1 : ‖modifiedAverageCLM k μ t s hs ha‖ ≤
      (maxRNetCard k X t : ℝ≥0∞).toReal := by
    rw [opNorm_modifiedAverageCLM_eq]
    exact ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hmax_lt.ne) hess
  have hop2 : (maxRNetCard k X t : ℝ≥0∞).toReal ≤
      (geomDoublingConst k X : ℝ) ^ Nat.ceil (Real.logb 2 (2 * t)) := by
    have hle_enn : (maxRNetCard k X t : ℝ≥0∞) ≤
        ((geomDoublingConst k X ^ Nat.ceil (Real.logb 2 (2 * t)) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hmax_le
    have hle_real := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle_enn
    rw [ENNReal.toReal_natCast, Nat.cast_pow] at hle_real
    exact hle_real
  exact ⟨hop1, hop2⟩

/-- Implication `2) → 3)` of the characterization theorem, specializing at `t = 3 / 2` and finite
weighted Dirac combinations. -/
theorem geomdoubling_two_imp_three (k : BallKind) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (hfin : ∀ {t : ℝ}, 1 < t → maxRNetCard k X t < ⊤)
    (h2 : ∀ {t : ℝ}, 1 < t → ∀ (μ : Measure X) [IsTauAdditive μ]
      [IsFiniteMeasureOnBounded μ] {s : ℝ}, 0 < s → ∀ f : Lp ℝ 1 μ,
        MemLp (modifiedAverage k μ t s f) 1 μ ∧
          eLpNorm (modifiedAverage k μ t s f) 1 μ ≤
            (maxRNetCard k X t : ℝ≥0∞) * eLpNorm f 1 μ) :
    ∃ t ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ} (pts : Fin N → X) (c : Fin N → ℝ), (∀ i, 0 ≤ c i) →
        ∀ {s : ℝ}, 0 < s → ∀ f : Lp ℝ 1 (weightedDiracSum pts c),
          MemLp (modifiedAverage k (weightedDiracSum pts c) t s f) 1 (weightedDiracSum pts c) ∧
            eLpNorm (modifiedAverage k (weightedDiracSum pts c) t s f) 1
              (weightedDiracSum pts c) ≤
              ENNReal.ofReal C * eLpNorm f 1 (weightedDiracSum pts c) := by
  have ht_mem : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := by norm_num
  have hlt : maxRNetCard k X (3 / 2) < ⊤ := hfin ht_mem.1
  let C : ℝ := max 1 (maxRNetCard k X (3 / 2) : ℝ≥0∞).toReal
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_le : (maxRNetCard k X (3 / 2) : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    have hnetop : (maxRNetCard k X (3 / 2) : ℝ≥0∞) ≠ ⊤ := ENat.toENNReal_ne_top.mpr hlt.ne
    rw [← ENNReal.ofReal_toReal hnetop]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨3 / 2, ht_mem, C, hC_pos, fun {N} pts c _ {s} hs f ↦ ?_⟩
  have htau : IsTauAdditive (weightedDiracSum pts c) := isTauAdditive_weightedDiracSum pts c
  obtain ⟨hmem, hnorm⟩ := h2 ht_mem.1 (weightedDiracSum pts c) hs f
  exact ⟨hmem, hnorm.trans (by gcongr)⟩

/-- Implication `3) → 4)` of the characterization theorem: uniform $L^1$ boundedness over finite
weighted Dirac combinations for a single `t ∈ (1, 2)` implies `IsGeometricallyDoubling k X` with
`geomDoublingConst k X ≤ C ^ ⌈1 / log_2(t)⌉`. -/
theorem geomdoubling_three_imp_four (k : BallKind) {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2)
    {C : ℝ} (hC : 0 < C)
    (h3 : ∀ {N : ℕ} (pts : Fin N → X) (c : Fin N → ℝ), (∀ i, 0 ≤ c i) →
      ∀ {s : ℝ}, 0 < s → ∀ f : Lp ℝ 1 (weightedDiracSum pts c),
        MemLp (modifiedAverage k (weightedDiracSum pts c) t s f) 1 (weightedDiracSum pts c) ∧
          eLpNorm (modifiedAverage k (weightedDiracSum pts c) t s f) 1 (weightedDiracSum pts c) ≤
            ENNReal.ofReal C * eLpNorm f 1 (weightedDiracSum pts c)) :
    IsGeometricallyDoubling k X ∧
      (geomDoublingConst k X : ℝ) ≤ C ^ Nat.ceil (1 / Real.logb 2 t) := by
  have ht1 : 1 < t := ht.1
  have ht2 : t < 2 := ht.2
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hfin_net : ∀ (x : X) (r : ℝ), 0 < r → ∀ S : Finset X,
      (S : Set X) ⊆ ballOfKind k x r → IsRNetOfKind k (r / t) (S : Set X) →
      (S.card : ℝ) ≤ C := by
    intro x r hr S hS_sub hS_net
    let m : ℕ := S.card
    let e := S.equivFin
    let pts : Fin m → X := fun i ↦ (e.symm i : X)
    have hpts_inj : Function.Injective pts := Subtype.coe_injective.comp e.symm.injective
    have hpts_mem : ∀ i : Fin m, pts i ∈ S := fun i ↦ (e.symm i).2
    have hc_bound : ∀ c₀ : ℝ, 0 < c₀ → (m : ℝ) ≤ C * (1 + c₀) := by
      intro c₀ hc₀
      let pts' : Fin (m + 1) → X := Fin.cons x pts
      let c' : Fin (m + 1) → ℝ := Fin.cons c₀ (fun _ ↦ 1)
      let μc : Measure X := weightedDiracSum pts' c'
      have hc'_nn : ∀ i, 0 ≤ c' i := Fin.cases hc₀.le fun _ ↦ zero_le_one
      have htau : IsTauAdditive μc := isTauAdditive_weightedDiracSum pts' c'
      have hrt : 0 < r / t := div_pos hr ht0
      let Cnn : ℝ≥0 := ⟨C, hC.le⟩
      have hCnn_eq : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_eq_coe_nnreal hC.le).symm
      have hess : eLpNormEssSup (conjugateFn k μc t (r / t)) μc ≤ Cnn := by
        refine (l1_bound_iff_conjugateFn_essSup_le k μc t hrt Cnn).mp fun f ↦ ?_
        rw [hCnn_eq]
        exact h3 pts' c' hc'_nn hrt f
      have h_ae_le : ∀ᵐ z ∂μc, conjugateFn k μc t (r / t) z ≤ ENNReal.ofReal C := by
        filter_upwards [ae_le_eLpNormEssSup (f := conjugateFn k μc t (r / t)) (μ := μc)] with z hz
        rw [eNorm_eq_self] at hz
        exact hz.trans (hess.trans hCnn_eq.le)
      have hmeas_set : MeasurableSet {z : X | conjugateFn k μc t (r / t) z ≤ ENNReal.ofReal C} :=
        measurableSet_le (measurable_conjugateFn k μc t (r / t)) measurable_const
      have hconj_x_le : conjugateFn k μc t (r / t) x ≤ ENNReal.ofReal C := by
        have hforall := (ae_weightedDiracFinsetSum_iff_of_measurableSet hmeas_set).mp h_ae_le
        exact hforall 0 (Finset.mem_univ 0) hc₀
      have hball_le : ∀ i : Fin m, μc (ballOfKind k (pts i) (r / t)) ≤ ENNReal.ofReal (1 + c₀) := by
        intro i
        rw [weightedDiracSum_apply pts' c' (measurableSet_ballOfKind k (pts i) (r / t)),
          Fin.sum_univ_succ]
        have h0_le : ENNReal.ofReal (c' 0) *
            (ballOfKind k (pts i) (r / t)).indicator 1 (pts' 0) ≤ ENNReal.ofReal c₀ := by
          have hind : (ballOfKind k (pts i) (r / t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤ 1 := by
            by_cases hx : x ∈ ballOfKind k (pts i) (r / t) <;> simp [hx]
          calc ENNReal.ofReal (c' 0) *
                (ballOfKind k (pts i) (r / t)).indicator 1 (pts' 0)
            _ = ENNReal.ofReal c₀ *
                  (ballOfKind k (pts i) (r / t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
                simp only [Fin.cons_zero, pts', c']
                rfl
            _ ≤ ENNReal.ofReal c₀ * 1 := by gcongr
            _ = ENNReal.ofReal c₀ := mul_one _
        have hsum_eq : ∑ j : Fin m, ENNReal.ofReal (c' j.succ) *
            (ballOfKind k (pts i) (r / t)).indicator 1 (pts' j.succ) = 1 := by
          have hterm : ∀ j : Fin m,
              ENNReal.ofReal (c' j.succ) *
                (ballOfKind k (pts i) (r / t)).indicator 1 (pts' j.succ) =
              if j = i then 1 else 0 := fun j ↦ by
            simp only [c', pts', Fin.cons_succ, ENNReal.ofReal_one, one_mul]
            by_cases hji : j = i
            · subst hji
              rw [Set.indicator_of_mem (mem_ballOfKind_self k (pts j) hrt)]
              simp
            · have hnot : pts j ∉ ballOfKind k (pts i) (r / t) :=
                hS_net.notMem_ballOfKind (hpts_mem i) (hpts_mem j) (fun h ↦ hji (hpts_inj h).symm)
              simp [hji, Set.indicator_of_notMem hnot]
          simp_rw [hterm]
          simp
        rw [hsum_eq]
        have hadd : ENNReal.ofReal c₀ + 1 = ENNReal.ofReal (1 + c₀) := by
          rw [ENNReal.ofReal_add zero_le_one hc₀.le, ENNReal.ofReal_one, add_comm]
        exact (add_le_add h0_le le_rfl).trans hadd.le
      have hmeas_int : Measurable fun z : X ↦
          (ballOfKind k x (t * (r / t))).indicator
            (fun w ↦ (μc (ballOfKind k w (r / t)))⁻¹) z :=
        ((measurable_measure_ballOfKind k μc (r / t)).inv).indicator
          (measurableSet_ballOfKind k x (t * (r / t)))
      have hconj_x_ge : (m : ℝ≥0∞) * (ENNReal.ofReal (1 + c₀))⁻¹ ≤
          conjugateFn k μc t (r / t) x := by
        rw [conjugateFn_def, lintegral_weightedDiracSum pts' c' hmeas_int, Fin.sum_univ_succ]
        have hsum_ge : (m : ℝ≥0∞) * (ENNReal.ofReal (1 + c₀))⁻¹ ≤
            ∑ i : Fin m, ENNReal.ofReal (c' i.succ) *
              (ballOfKind k x (t * (r / t))).indicator
                (fun w ↦ (μc (ballOfKind k w (r / t)))⁻¹) (pts' i.succ) := by
          have hterm : ∀ i : Fin m,
              (ENNReal.ofReal (1 + c₀))⁻¹ ≤
                ENNReal.ofReal (c' i.succ) *
                  (ballOfKind k x (t * (r / t))).indicator
                    (fun w ↦ (μc (ballOfKind k w (r / t)))⁻¹) (pts' i.succ) := fun i ↦ by
            have hmem_ball : pts i ∈ ballOfKind k x (t * (r / t)) := by
              rw [mul_div_cancel₀ r ht0.ne']
              exact hS_sub (Finset.mem_coe.mpr (hpts_mem i))
            simp only [c', pts', Fin.cons_succ, ENNReal.ofReal_one, one_mul,
              Set.indicator_of_mem hmem_ball]
            exact ENNReal.inv_le_inv.mpr (hball_le i)
          calc (m : ℝ≥0∞) * (ENNReal.ofReal (1 + c₀))⁻¹
            _ = ∑ _i : Fin m, (ENNReal.ofReal (1 + c₀))⁻¹ := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i
        exact hsum_ge.trans (le_add_self)
      have hmul_le : (m : ℝ≥0∞) ≤ ENNReal.ofReal (C * (1 + c₀)) := by
        have hle1 : (m : ℝ≥0∞) * (ENNReal.ofReal (1 + c₀))⁻¹ ≤ ENNReal.ofReal C :=
          hconj_x_ge.trans hconj_x_le
        have hpos : ENNReal.ofReal (1 + c₀) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        have hle2 : ENNReal.ofReal (1 + c₀) * ((m : ℝ≥0∞) * (ENNReal.ofReal (1 + c₀))⁻¹) ≤
            ENNReal.ofReal (1 + c₀) * ENNReal.ofReal C := by gcongr
        rw [mul_comm (ENNReal.ofReal (1 + c₀)), mul_assoc,
          ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, mul_one,
          mul_comm _ (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC.le] at hle2
        exact hle2
      rw [show (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ) from by simp] at hmul_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (by linarith))).mp hmul_le
    by_contra hlt
    push Not at hlt
    let c₀ : ℝ := ((m : ℝ) - C) / (2 * C)
    have hc₀ : 0 < c₀ := div_pos (sub_pos.mpr hlt) (by positivity)
    have hcontra := hc_bound c₀ hc₀
    have hcalc : C * (1 + c₀) = (C + (m : ℝ)) / 2 := by
      dsimp only [c₀]
      field_simp [hC.ne']
      ring
    linarith
  have h1_le_C : 1 ≤ C := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hsub : (({x₀} : Finset X) : Set X) ⊆ ballOfKind k x₀ 1 := by
      simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using
        mem_ballOfKind_self k x₀ zero_lt_one
    have h1 := hfin_net x₀ 1 zero_lt_one {x₀} hsub (by simp)
    simpa only [Finset.card_singleton, Nat.cast_one] using h1
  let N : ℕ := Nat.floor C
  have hN_pos : 0 < N := Nat.floor_pos.mpr h1_le_C
  have hN_le_C : (N : ℝ) ≤ C := Nat.floor_le hC.le
  have hcov_1t : ∀ (x : X) (r : ℝ), 0 < r → CanCoverBallWith k X N x r ((1 / t) * r) := by
    intro x r hr
    obtain ⟨S, hSB, hSnet, hSmax⟩ := exists_maximal_rNet_subset k (r / t) (ballOfKind k x r)
    have hfin_bound : ∀ F : Finset X, (F : Set X) ⊆ S → F.card ≤ N := fun F hFS ↦
      Nat.le_floor (hfin_net x r hr F (hFS.trans hSB) (hSnet.mono hFS))
    have hS_fin : S.Finite := by
      by_contra hinf
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
      have hle := hfin_bound F hFS
      omega
    refine ⟨hS_fin.toFinset, hfin_bound hS_fin.toFinset (by simp), ?_⟩
    have hcov := subset_biUnion_ballOfKind_of_maximal_rNet (div_pos hr ht0) hSB hSnet hSmax
    simpa only [Set.Finite.mem_toFinset, one_div, div_eq_mul_inv, mul_comm r t⁻¹,
      one_mul] using hcov
  have ht'_mem : 1 / t ∈ Ioo (1 / 2 : ℝ) 1 := ⟨one_div_lt_one_div_of_lt ht0 ht2, by
    rw [div_lt_one ht0]
    exact ht1⟩
  have hlog_eq : -1 / Real.logb 2 (1 / t) = 1 / Real.logb 2 t := by
    rw [one_div, Real.logb_inv, neg_div_neg_eq]
  have hcov_half := hyt_three_imp_four k X ht'_mem hcov_1t
  rw [hlog_eq] at hcov_half
  have hdoub : IsGeometricallyDoublingWith k X (N ^ Nat.ceil (1 / Real.logb 2 t)) :=
    ⟨pow_pos hN_pos _, hcov_half⟩
  refine ⟨hdoub.isGeometricallyDoubling, ?_⟩
  have hD_le : (geomDoublingConst k X : ℝ) ≤ ((N ^ Nat.ceil (1 / Real.logb 2 t) : ℕ) : ℝ) := by
    exact_mod_cast geomDoublingConst_le_of_isGeometricallyDoublingWith hdoub
  exact hD_le.trans (by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_C _)

/-- Full four-statement operator-theoretic characterization of geometrically doubling metric
spaces. -/
theorem theorem_geomdoubling (k : BallKind) (X : Type*) [PseudoMetricSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    (IsGeometricallyDoubling k X →
      ∀ {t : ℝ}, 1 < t →
        maxRNetCard k X t ≤
            ((geomDoublingConst k X ^ Nat.ceil (Real.logb 2 (2 * t)) : ℕ) : ℕ∞) ∧
          ∀ (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] {s : ℝ} (hs : 0 < s),
            (∀ f : Lp ℝ 1 μ,
              MemLp (modifiedAverage k μ t s f) 1 μ ∧
                eLpNorm (modifiedAverage k μ t s f) 1 μ ≤
                  (maxRNetCard k X t : ℝ≥0∞) * eLpNorm f 1 μ) ∧
            (∀ ha : eLpNormEssSup (conjugateFn k μ t s) μ < ⊤,
              ‖modifiedAverageCLM k μ t s hs ha‖ ≤
                (maxRNetCard k X t : ℝ≥0∞).toReal ∧
              (maxRNetCard k X t : ℝ≥0∞).toReal ≤
                (geomDoublingConst k X : ℝ) ^ Nat.ceil (Real.logb 2 (2 * t)))) ∧
    ((∀ {t : ℝ}, 1 < t →
      maxRNetCard k X t < ⊤ ∧
        ∀ (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] {s : ℝ}, 0 < s →
          ∀ f : Lp ℝ 1 μ,
            MemLp (modifiedAverage k μ t s f) 1 μ ∧
              eLpNorm (modifiedAverage k μ t s f) 1 μ ≤
                (maxRNetCard k X t : ℝ≥0∞) * eLpNorm f 1 μ) →
      ∃ t ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ, 0 < C ∧
        ∀ {N : ℕ} (pts : Fin N → X) (c : Fin N → ℝ), (∀ i, 0 ≤ c i) →
          ∀ {s : ℝ}, 0 < s → ∀ f : Lp ℝ 1 (weightedDiracSum pts c),
            MemLp (modifiedAverage k (weightedDiracSum pts c) t s f) 1
              (weightedDiracSum pts c) ∧
              eLpNorm (modifiedAverage k (weightedDiracSum pts c) t s f) 1
                (weightedDiracSum pts c) ≤
                ENNReal.ofReal C * eLpNorm f 1 (weightedDiracSum pts c)) ∧
    (∀ t ∈ Ioo (1 : ℝ) 2, ∀ {C : ℝ}, 0 < C →
      (∀ {N : ℕ} (pts : Fin N → X) (c : Fin N → ℝ), (∀ i, 0 ≤ c i) →
        ∀ {s : ℝ}, 0 < s → ∀ f : Lp ℝ 1 (weightedDiracSum pts c),
          MemLp (modifiedAverage k (weightedDiracSum pts c) t s f) 1
            (weightedDiracSum pts c) ∧
            eLpNorm (modifiedAverage k (weightedDiracSum pts c) t s f) 1
              (weightedDiracSum pts c) ≤
              ENNReal.ofReal C * eLpNorm f 1 (weightedDiracSum pts c)) →
      IsGeometricallyDoubling k X ∧
        (geomDoublingConst k X : ℝ) ≤ C ^ Nat.ceil (1 / Real.logb 2 t)) := by
  refine ⟨fun h {t} ht ↦ ?_, fun h2 ↦ ?_, fun t ht {C} hC h3 ↦ ?_⟩
  · obtain ⟨hmax, hrest⟩ := geomdoubling_one_imp_two k h ht
    exact ⟨hmax, fun μ _ _ {s} hs ↦ ⟨(hrest μ hs).2.1, (hrest μ hs).2.2⟩⟩
  · exact geomdoubling_two_imp_three k (fun ht ↦ (h2 ht).1)
      (fun {t} ht μ _ _ {s} hs ↦ (h2 ht).2 μ hs)
  · exact geomdoubling_three_imp_four k ht hC h3

/-- Extrapolation corollary: uniform $L^1$ boundedness of superaveraging operators over finite
weighted Dirac sums for one `t₀ > 1` yields uniform $L^1$ boundedness for every `t > 1` and every
`τ`-additive finite-on-bounded measure `μ`. -/
theorem corollary_extrapolation (k : BallKind) (X : Type*) [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {t₀ : ℝ} (ht₀ : 1 < t₀) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hdirac : ∀ {N : ℕ} (pts : Fin N → X) (c : Fin N → ℝ), (∀ i, 0 ≤ c i) →
      ∀ {s : ℝ}, 0 < s → ∀ f : Lp ℝ 1 (weightedDiracSum pts c),
        MemLp (modifiedAverage k (weightedDiracSum pts c) t₀ s f) 1 (weightedDiracSum pts c) ∧
          eLpNorm (modifiedAverage k (weightedDiracSum pts c) t₀ s f) 1
            (weightedDiracSum pts c) ≤
            ENNReal.ofReal C₀ * eLpNorm f 1 (weightedDiracSum pts c)) :
    ∀ (t : ℝ), 1 < t → ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure X) [IsTauAdditive μ] [IsFiniteMeasureOnBounded μ] {s : ℝ} (hs : 0 < s),
        (∀ f : Lp ℝ 1 μ,
          MemLp (modifiedAverage k μ t s f) 1 μ ∧
            eLpNorm (modifiedAverage k μ t s f) 1 μ ≤ ENNReal.ofReal C * eLpNorm f 1 μ) ∧
        (∀ ha : eLpNormEssSup (conjugateFn k μ t s) μ < ⊤,
          ‖modifiedAverageCLM k μ t s hs ha‖ ≤ C) := by
  by_cases hne : Nonempty X
  · have hdoub : IsGeometricallyDoubling k X := by
      by_cases ht₀2 : t₀ < 2
      · exact (geomdoubling_three_imp_four k ⟨ht₀, ht₀2⟩ hC₀ hdirac).1
      · push Not at ht₀2
        have h32 : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := by norm_num
        refine (geomdoubling_three_imp_four k h32 hC₀ fun {N} pts c hc {s} hs f ↦ ?_).1
        let μ : Measure X := weightedDiracSum pts c
        have htau : IsTauAdditive μ := isTauAdditive_weightedDiracSum pts c
        let Cnn : ℝ≥0 := ⟨C₀, hC₀.le⟩
        have hCnn_eq : (Cnn : ℝ≥0∞) = ENNReal.ofReal C₀ :=
          (ENNReal.ofReal_eq_coe_nnreal hC₀.le).symm
        have hess0 : eLpNormEssSup (conjugateFn k μ t₀ s) μ ≤ Cnn := by
          refine (l1_bound_iff_conjugateFn_essSup_le k μ t₀ hs Cnn).mp fun g ↦ ?_
          rw [hCnn_eq]
          exact hdirac pts c hc hs g
        have hpt : ∀ y : X, conjugateFn k μ (3 / 2) s y ≤ conjugateFn k μ t₀ s y := fun y ↦ by
          rw [conjugateFn_def, conjugateFn_def]
          refine lintegral_mono fun z ↦ Set.indicator_le_indicator_of_subset
            (ballOfKind_mono k y (mul_le_mul_of_nonneg_right (by linarith) hs.le))
            (fun _ ↦ zero_le) _
        have hess1 : eLpNormEssSup (conjugateFn k μ (3 / 2) s) μ ≤ Cnn := by
          refine (eLpNormEssSup_mono_eNorm_ae (ae_of_all _ fun y ↦ by
            simpa only [eNorm_eq_self] using hpt y)).trans hess0
        rw [← hCnn_eq]
        exact (l1_bound_iff_conjugateFn_essSup_le k μ (3 / 2) hs Cnn).mpr hess1 f
    intro t ht
    obtain ⟨hmax_le, hrest⟩ := geomdoubling_one_imp_two k hdoub ht
    have hmax_lt : maxRNetCard k X t < ⊤ := hmax_le.trans_lt (ENat.natCast_lt_top _)
    have hnetop : (maxRNetCard k X t : ℝ≥0∞) ≠ ⊤ := ENat.toENNReal_ne_top.mpr hmax_lt.ne
    let C : ℝ := max 1 (maxRNetCard k X t : ℝ≥0∞).toReal
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hC_ge : (maxRNetCard k X t : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hnetop]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    refine ⟨C, hC_pos, fun μ _ _ s hs ↦ ?_⟩
    obtain ⟨_, hl1, hop⟩ := hrest μ hs
    refine ⟨fun f ↦ ?_, fun ha ↦ (hop ha).1.trans (le_max_right _ _)⟩
    exact ⟨(hl1 f).1, (hl1 f).2.trans (by gcongr)⟩
  · rw [not_nonempty_iff] at hne
    intro t ht
    refine ⟨1, zero_lt_one, fun μ _ _ s hs ↦ ⟨fun f ↦ ?_, fun ha ↦ ?_⟩⟩
    · have hμ0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
      subst hμ0
      simp [MemLp]
    · have hμ0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
      subst hμ0
      rw [opNorm_modifiedAverageCLM_eq]
      simp [eLpNormEssSup_measure_zero]

end Characterization

end Papers.arxiv_2403_10445
