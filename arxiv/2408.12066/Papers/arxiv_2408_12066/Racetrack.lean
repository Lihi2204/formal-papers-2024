module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.SurfaceSpin
public import Papers.arxiv_2408_12066.RacetrackResolution

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Racetrack Construction, Crossing Resolution, and Kasteleyn Blowup Sign Factorization

Formalizes the racetrack projection construction of Section IV.A and the crossing-resolution spin
sign and Kasteleyn blowup sign factorization arguments of Section IV.B in Sri Tata,
*Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Geometric racetrack construction (`main.tex:738-790`, Figs. `racetrack.pdf`,
   `racetrack_and_examples.pdf`)**:
   - Bipartite strip `K_{N,N}` chord segments `RacetrackEdgeSegment N := Fin N × Fin N` with
     intersection predicate `EdgeSegmentCrosses`.
   - Racetrack on-ramp / off-ramp coordinates `RacetrackRamp d N := Fin d × Fin N` with explicit
     piecewise-linear coordinates `racetrackRampAngle N r = N * r.1.val + r.2.val` and
     `racetrackOvalHeight N r = N - 1 - r.2.val`, geometric crossing predicate `RampCrosses`, and
     exact equivalence `rampCrosses_iff : RampCrosses r₁ r₂ ↔ r₁.1 < r₂.1 ∧ r₂.2 < r₁.2`
     (main text line 784, showing wires in the same slot never cross).
   - Edge, black-ramp, and white-ramp crossing finsets `racetrackEdgeCrossings`,
     `racetrackBlackRampCrossings`, `racetrackWhiteRampCrossings`, and total crossing count
     `racetrackTotalCrossings`, proving item 4(c)(iii) (`main.tex:786`):
     `racetrackTotalCrossings M R = M.totalInversions R.ciliation` and
     `(-1 : ℤˣ) ^ racetrackTotalCrossings M R = M.blowupSignUnits R.ciliation`.
2. **Algebraic Kasteleyn blowup sign factorization (`main.tex:817-836`)**:
   - Combines `BlowupLoopQuadForm.permSign_blowupMatching_eq`,
     `BlowupLoopQuadForm.sign_liftBlowup_matchingPerm`, and
     `SurfaceSpin.kasteleynQuadRefinement_apply` to prove `kasteleyn_blowupMatching_sign_eq`,
     factoring the Kasteleyn determinant term sign into the global `N`-th power reference sign, the
     racetrack crossing sign `M.blowupSignUnits R.ciliation`, and the discrete spin quadratic
     refinement sign
     `(-1) ^ (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val`.
3. **Crossing-resolution spin sign theorem (`main.tex:919-958`, Lemma 6 & Lemma 10)**:
   - Builds on `RacetrackLoops` (`racetrackLoops`, `racetrackLoopWinding`,
     `prod_racetrackLoops_loopSpinSign_eq_canonical`, `prod_loopSpinSign_after_resolutions`) and
     `RacetrackResolution` (`exists_racetrack_crossingResolutionTrace`) to prove
     `prod_loopSpinSign_racetrack_of_uncrossed`, `racetrack_crossingResolution_eq_spin_sign`,
     `prod_loopSpinSign_racetrack_kasteleyn`, `prod_loopSpinSign_racetrack`, and
     `exists_kasteleynSigning_racetrack_eq_quadRefinement` directly on the genuine racetrack loop
     decomposition.
4. **Non-vacuity check on `TauCeti.BipartiteRibbonGraph.torusDessin`**:
   - Concrete rank-2 blowup matchings realizing strictly positive edge crossings, black-ramp
     crossings, white-ramp crossings, sign `-1`, and a genuine 1-step `CrossingResolutionTrace`
     on `racetrackLoops` and `racetrackLoopWinding` reducing 2 loops to 1 uncrossed loop and
     verifying both the resolved and unresolved spin-sign equalities
     (`torusDessin_racetrack_verification`).

## Main declarations

- `Papers.arxiv_2408_12066.RacetrackEdgeSegment`,
  `Papers.arxiv_2408_12066.EdgeSegmentCrosses`
- `Papers.arxiv_2408_12066.RacetrackRamp`,
  `Papers.arxiv_2408_12066.racetrackRampAngle`,
  `Papers.arxiv_2408_12066.racetrackOvalHeight`,
  `Papers.arxiv_2408_12066.RampCrosses`,
  `Papers.arxiv_2408_12066.rampCrosses_iff`
- `Papers.arxiv_2408_12066.racetrackEdgeCrossings`,
  `Papers.arxiv_2408_12066.racetrackBlackRampCrossings`,
  `Papers.arxiv_2408_12066.racetrackWhiteRampCrossings`,
  `Papers.arxiv_2408_12066.racetrackTotalCrossings`
- `Papers.arxiv_2408_12066.racetrackTotalCrossings_eq_totalInversions`,
  `Papers.arxiv_2408_12066.neg_one_pow_racetrackTotalCrossings_units`
- `Papers.arxiv_2408_12066.kasteleyn_blowupMatching_sign_eq`
- `Papers.arxiv_2408_12066.blowupDiffCycle_eq_of_toMultiweb_eq`,
  `Papers.arxiv_2408_12066.prod_loopSpinSign_racetrack_of_uncrossed`,
  `Papers.arxiv_2408_12066.racetrack_crossingResolution_eq_spin_sign`,
  `Papers.arxiv_2408_12066.prod_loopSpinSign_racetrack_kasteleyn`,
  `Papers.arxiv_2408_12066.prod_loopSpinSign_racetrack`,
  `Papers.arxiv_2408_12066.exists_kasteleynSigning_racetrack_eq_quadRefinement`
- `Papers.arxiv_2408_12066.torusDessin_racetrack_verification`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section IV.A (lines 738–790, item 4(c)(iii) at line 786,
  Figs. `racetrack.pdf`, `racetrack_and_examples.pdf`) and Section IV.B (lines 817–836, 919–958).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib PaperLib.SpinStructure TauCeti
open scoped BigOperators

universe u

section Helpers

private lemma zmod2_eq_zero_or_one_rt (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma neg_one_pow_zmod2_val_add_rt (a b : ZMod 2) :
    (-1 : ℤˣ) ^ (a + b).val = (-1 : ℤˣ) ^ a.val * (-1 : ℤˣ) ^ b.val := by
  rcases zmod2_eq_zero_or_one_rt a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_rt b with rfl | rfl <;> decide

private lemma neg_one_pow_zmod2_val_sum_rt {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤˣ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤˣ) ^ (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, neg_one_pow_zmod2_val_add_rt, ih, Finset.prod_insert ha]

private lemma units_int_sq_eq_one (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma neg_one_pow_nat_mul_zmod2 (m : ℕ) (b : ZMod 2) :
    (-1 : ℤˣ) ^ (((m : ZMod 2) * b).val) = ((-1 : ℤˣ) ^ b.val) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, neg_one_pow_zmod2_val_add_rt, ih, pow_succ]

end Helpers

/-! ### 1. Geometric Racetrack Construction -/

section RacetrackGeometry

/-- A chord segment `(i, j)` inside the planar `K_{N,N}` strip associated to a base edge,
connecting black blowup copy `i : Fin N` to white blowup copy `j : Fin N`. -/
abbrev RacetrackEdgeSegment (N : ℕ) : Type := Fin N × Fin N

/-- Planar chord intersection predicate on `RacetrackEdgeSegment N`: two chords `(i₁, j₁)` and
`(i₂, j₂)` cross with `p₁` left of `p₂` on the black side and right of `p₂` on the white side iff
`p₁.1 < p₂.1 ∧ p₂.2 < p₁.2`. -/
def EdgeSegmentCrosses {N : ℕ} (p₁ p₂ : RacetrackEdgeSegment N) : Prop :=
  p₁.1 < p₂.1 ∧ p₂.2 < p₁.2

/-- Definitional unfolding of `EdgeSegmentCrosses`. -/
theorem edgeSegmentCrosses_def {N : ℕ} (p₁ p₂ : RacetrackEdgeSegment N) :
    EdgeSegmentCrosses p₁ p₂ ↔ p₁.1 < p₂.1 ∧ p₂.2 < p₁.2 := by
  exact Iff.rfl

/-- Characterization of `EdgeSegmentCrosses` in terms of endpoint coordinates. -/
@[simp]
theorem edgeSegmentCrosses_iff {N : ℕ} (p₁ p₂ : RacetrackEdgeSegment N) :
    EdgeSegmentCrosses p₁ p₂ ↔ p₁.1 < p₂.1 ∧ p₂.2 < p₁.2 := by
  exact Iff.rfl

/-- Decidability of `EdgeSegmentCrosses`. -/
instance instDecidableRelEdgeSegmentCrosses {N : ℕ} :
    DecidableRel (EdgeSegmentCrosses (N := N)) :=
  fun p₁ p₂ ↦ inferInstanceAs (Decidable (p₁.1 < p₂.1 ∧ p₂.2 < p₁.2))

/-- No edge segment crosses itself. -/
theorem not_edgeSegmentCrosses_self {N : ℕ} (p : RacetrackEdgeSegment N) :
    ¬ EdgeSegmentCrosses p p :=
  fun h ↦ lt_irrefl _ h.1

/-- Edge-segment crossing is asymmetric. -/
theorem edgeSegmentCrosses_asymm {N : ℕ} {p₁ p₂ : RacetrackEdgeSegment N}
    (h : EdgeSegmentCrosses p₁ p₂) : ¬ EdgeSegmentCrosses p₂ p₁ :=
  fun h' ↦ lt_asymm h.1 h'.1

/-- An on-ramp (or off-ramp) attachment `(s, i)` at a vertex of degree `d` in the rank-`N`
racetrack, indexed by ciliation slot `s : Fin d` away from the reference edge and concentric oval
sheet `i : Fin N`. -/
abbrev RacetrackRamp (d N : ℕ) : Type := Fin d × Fin N

/-- Horizontal coordinate `N * r.1.val + r.2.val` along the racetrack where the vertical ramp of
`r` drops from the outer boundary to its oval height. -/
def racetrackRampAngle {d : ℕ} (N : ℕ) (r : RacetrackRamp d N) : ℕ :=
  N * r.1.val + r.2.val

/-- Definitional unfolding of `racetrackRampAngle`. -/
theorem racetrackRampAngle_def {d : ℕ} (N : ℕ) (r : RacetrackRamp d N) :
    racetrackRampAngle N r = N * r.1.val + r.2.val := by
  rfl

/-- Radial oval height `N - 1 - r.2.val` of the concentric oval sheet `r.2` (outermost oval `0`
has height `N - 1`, innermost oval `N - 1` has height `0`). -/
def racetrackOvalHeight {d : ℕ} (N : ℕ) (r : RacetrackRamp d N) : ℕ :=
  N - 1 - r.2.val

/-- Definitional unfolding of `racetrackOvalHeight`. -/
theorem racetrackOvalHeight_def {d : ℕ} (N : ℕ) (r : RacetrackRamp d N) :
    racetrackOvalHeight N r = N - 1 - r.2.val := by
  rfl

/-- `racetrackRampAngle` strictly orders ramps lexicographically by `(slot, sheet)`. -/
theorem racetrackRampAngle_lt_iff {d N : ℕ} (r₁ r₂ : RacetrackRamp d N) :
    racetrackRampAngle N r₁ < racetrackRampAngle N r₂ ↔
      r₁.1 < r₂.1 ∨ (r₁.1 = r₂.1 ∧ r₁.2 < r₂.2) := by
  have h1 : r₁.2.val < N := r₁.2.isLt
  have h2 : r₂.2.val < N := r₂.2.isLt
  rw [racetrackRampAngle_def, racetrackRampAngle_def]
  constructor
  · intro hlt
    rcases lt_trichotomy r₁.1 r₂.1 with hs | hseq | hs
    · exact Or.inl hs
    · refine Or.inr ⟨hseq, ?_⟩
      rw [hseq] at hlt
      rw [Fin.lt_def]
      omega
    · exfalso
      have hle : r₂.1.val + 1 ≤ r₁.1.val := Fin.lt_def.mp hs
      have hmul : N * (r₂.1.val + 1) ≤ N * r₁.1.val := Nat.mul_le_mul_left N hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  · rintro (hs | ⟨hseq, hi⟩)
    · have hle : r₁.1.val + 1 ≤ r₂.1.val := Fin.lt_def.mp hs
      have hmul : N * (r₁.1.val + 1) ≤ N * r₂.1.val := Nat.mul_le_mul_left N hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · rw [hseq]
      rw [Fin.lt_def] at hi
      omega

/-- `racetrackOvalHeight` reverses the sheet order `r.2`. -/
theorem racetrackOvalHeight_lt_iff {d N : ℕ} (r₁ r₂ : RacetrackRamp d N) :
    racetrackOvalHeight N r₁ < racetrackOvalHeight N r₂ ↔ r₂.2 < r₁.2 := by
  have h1 : r₁.2.val < N := r₁.2.isLt
  have h2 : r₂.2.val < N := r₂.2.isLt
  rw [racetrackOvalHeight_def, racetrackOvalHeight_def, Fin.lt_def]
  omega

/-- Geometric crossing predicate on the piecewise-linear racetrack: the vertical ramp of `r₁` at
`x = racetrackRampAngle N r₁` drops from height `N` to `racetrackOvalHeight N r₁`, intersecting the
clockwise oval segment `[0, racetrackRampAngle N r₂] × {racetrackOvalHeight N r₂}` of `r₂`. -/
def RampCrosses {d N : ℕ} (r₁ r₂ : RacetrackRamp d N) : Prop :=
  racetrackRampAngle N r₁ < racetrackRampAngle N r₂ ∧
    racetrackOvalHeight N r₁ < racetrackOvalHeight N r₂

/-- Definitional unfolding of `RampCrosses`. -/
theorem rampCrosses_def {d N : ℕ} (r₁ r₂ : RacetrackRamp d N) :
    RampCrosses r₁ r₂ ↔
      racetrackRampAngle N r₁ < racetrackRampAngle N r₂ ∧
        racetrackOvalHeight N r₁ < racetrackOvalHeight N r₂ := by
  exact Iff.rfl

/-- Decidability of `RampCrosses`. -/
instance instDecidableRelRampCrosses {d N : ℕ} :
    DecidableRel (RampCrosses (d := d) (N := N)) :=
  fun r₁ r₂ ↦ inferInstanceAs (Decidable
    (racetrackRampAngle N r₁ < racetrackRampAngle N r₂ ∧
      racetrackOvalHeight N r₁ < racetrackOvalHeight N r₂))

/-- Exact slot-and-sheet characterization of racetrack ramp crossings: `r₁` crosses `r₂` iff `r₁`
lies closer to the reference edge (`r₁.1 < r₂.1`) and `r₂` lies on an outer oval relative to `r₁`
(`r₂.2 < r₁.2`). -/
@[simp]
theorem rampCrosses_iff {d N : ℕ} (r₁ r₂ : RacetrackRamp d N) :
    RampCrosses r₁ r₂ ↔ r₁.1 < r₂.1 ∧ r₂.2 < r₁.2 := by
  rw [rampCrosses_def, racetrackRampAngle_lt_iff, racetrackOvalHeight_lt_iff]
  constructor
  · rintro ⟨hs | ⟨_, hi⟩, hj⟩
    · exact ⟨hs, hj⟩
    · exact absurd hi (lt_asymm hj)
  · rintro ⟨hs, hj⟩
    exact ⟨Or.inl hs, hj⟩

/-- Two parallel on-ramps in the same ciliation slot never cross each other. -/
theorem not_rampCrosses_same_slot {d N : ℕ} {r₁ r₂ : RacetrackRamp d N} (h : r₁.1 = r₂.1) :
    ¬ RampCrosses r₁ r₂ := by
  rw [rampCrosses_iff, h]
  exact fun ⟨hlt, _⟩ ↦ lt_irrefl _ hlt

/-- No racetrack ramp crosses itself. -/
theorem not_rampCrosses_self {d N : ℕ} (r : RacetrackRamp d N) : ¬ RampCrosses r r :=
  not_rampCrosses_same_slot rfl

/-- Racetrack ramp crossing is asymmetric. -/
theorem rampCrosses_asymm {d N : ℕ} {r₁ r₂ : RacetrackRamp d N} (h : RampCrosses r₁ r₂) :
    ¬ RampCrosses r₂ r₁ := by
  rw [rampCrosses_iff] at h ⊢
  exact fun h' ↦ lt_asymm h.1 h'.1

/-- Ordered pairs of crossing bipartite strip segments `(p₁, p₂)` in the racetrack above edge `e`
for a blowup matching `M`. -/
def racetrackEdgeCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} (M : BlowupMatching Γ N)
    (e : Γ.E) : Finset (RacetrackEdgeSegment N × RacetrackEdgeSegment N) :=
  (M.edgePairs e ×ˢ M.edgePairs e).filter fun p ↦ EdgeSegmentCrosses p.1 p.2

/-- Definitional unfolding of `racetrackEdgeCrossings`. -/
theorem racetrackEdgeCrossings_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) :
    racetrackEdgeCrossings M e =
      (M.edgePairs e ×ˢ M.edgePairs e).filter fun p ↦ EdgeSegmentCrosses p.1 p.2 := by rfl

/-- Membership characterization for `racetrackEdgeCrossings`. -/
@[simp]
theorem mem_racetrackEdgeCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) (p : RacetrackEdgeSegment N × RacetrackEdgeSegment N) :
    p ∈ racetrackEdgeCrossings M e ↔
      p.1 ∈ M.edgePairs e ∧ p.2 ∈ M.edgePairs e ∧ EdgeSegmentCrosses p.1 p.2 := by
  simp [racetrackEdgeCrossings_def M e, and_assoc]

/-- Edge crossings in the racetrack above `e` equal `M.edgeInversions e`. -/
theorem card_racetrackEdgeCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (e : Γ.E) :
    (racetrackEdgeCrossings M e).card = M.edgeInversions e := by
  rw [racetrackEdgeCrossings_def, M.edgeInversions_def]
  congr 1

/-- Set of occupied black on-ramps `(M.blackSlot R.ciliation b i, i)` at vertex `b`. -/
noncomputable def racetrackBlackRamps {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (b : Γ.B) :
    Finset (RacetrackRamp (Γ.blackDegree b) N) :=
  Finset.univ.image fun i : Fin N ↦ (M.blackSlot R.ciliation b i, i)

/-- Definitional unfolding of `racetrackBlackRamps`. -/
theorem racetrackBlackRamps_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (b : Γ.B) :
    racetrackBlackRamps M R b =
      Finset.univ.image fun i : Fin N ↦ (M.blackSlot R.ciliation b i, i) := by rfl

/-- Membership characterization for `racetrackBlackRamps`. -/
@[simp]
theorem mem_racetrackBlackRamps {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (b : Γ.B)
    (r : RacetrackRamp (Γ.blackDegree b) N) :
    r ∈ racetrackBlackRamps M R b ↔ r.1 = M.blackSlot R.ciliation b r.2 := by
  simp only [racetrackBlackRamps_def, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; rfl
  · intro h; exact ⟨r.2, Prod.ext h.symm rfl⟩

/-- Pairs `(r₁, r₂)` of occupied black ramps at `b` whose ramp-and-oval segments cross in the
racetrack under `R.ciliation`. -/
noncomputable def racetrackBlackRampCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (b : Γ.B) :
    Finset (RacetrackRamp (Γ.blackDegree b) N × RacetrackRamp (Γ.blackDegree b) N) :=
  (racetrackBlackRamps M R b ×ˢ racetrackBlackRamps M R b).filter fun p ↦ RampCrosses p.1 p.2

/-- Definitional unfolding of `racetrackBlackRampCrossings`. -/
theorem racetrackBlackRampCrossings_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (b : Γ.B) :
    racetrackBlackRampCrossings M R b =
      (racetrackBlackRamps M R b ×ˢ racetrackBlackRamps M R b).filter fun p ↦
        RampCrosses p.1 p.2 := by rfl

/-- Membership characterization for `racetrackBlackRampCrossings`. -/
@[simp]
theorem mem_racetrackBlackRampCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (b : Γ.B)
    (p : RacetrackRamp (Γ.blackDegree b) N × RacetrackRamp (Γ.blackDegree b) N) :
    p ∈ racetrackBlackRampCrossings M R b ↔
      p.1 ∈ racetrackBlackRamps M R b ∧ p.2 ∈ racetrackBlackRamps M R b ∧
        RampCrosses p.1 p.2 := by
  simp [racetrackBlackRampCrossings_def M R b, and_assoc]

/-- Black-ramp crossings at `b` equal `M.blackVertexInversions R.ciliation b`. -/
theorem card_racetrackBlackRampCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (b : Γ.B) :
    (racetrackBlackRampCrossings M R b).card = M.blackVertexInversions R.ciliation b := by
  rw [racetrackBlackRampCrossings_def, M.blackVertexInversions_def]
  refine Finset.card_bij
    (fun p _ ↦ (p.2.2, p.1.2))
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, mem_racetrackBlackRamps,
      rampCrosses_iff] at hp
    rcases hp with ⟨⟨h1, h2⟩, hs, hi⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi, ?_⟩
    rwa [← h1, ← h2]
  · simp only [Finset.mem_filter, Finset.mem_product, mem_racetrackBlackRamps] at hp₁ hp₂
    rcases hp₁ with ⟨⟨h11, h12⟩, _⟩
    rcases hp₂ with ⟨⟨h21, h22⟩, _⟩
    have hq1 : p₁.2.2 = p₂.2.2 := (Prod.ext_iff.mp h).1
    have hq2 : p₁.1.2 = p₂.1.2 := (Prod.ext_iff.mp h).2
    exact Prod.ext
      (Prod.ext (h11.trans (hq2 ▸ h21.symm)) hq2)
      (Prod.ext (h12.trans (hq1 ▸ h22.symm)) hq1)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    refine ⟨((M.blackSlot R.ciliation b q.2, q.2), (M.blackSlot R.ciliation b q.1, q.1)),
      ?_, rfl⟩
    simp [hq.1, hq.2]

/-- Set of occupied white on-ramps `(M.whiteSlot R.ciliation w j, j)` at vertex `w`. -/
noncomputable def racetrackWhiteRamps {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (w : Γ.W) :
    Finset (RacetrackRamp (Γ.whiteDegree w) N) :=
  Finset.univ.image fun j : Fin N ↦ (M.whiteSlot R.ciliation w j, j)

/-- Definitional unfolding of `racetrackWhiteRamps`. -/
theorem racetrackWhiteRamps_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (w : Γ.W) :
    racetrackWhiteRamps M R w =
      Finset.univ.image fun j : Fin N ↦ (M.whiteSlot R.ciliation w j, j) := by rfl

/-- Membership characterization for `racetrackWhiteRamps`. -/
@[simp]
theorem mem_racetrackWhiteRamps {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (w : Γ.W)
    (r : RacetrackRamp (Γ.whiteDegree w) N) :
    r ∈ racetrackWhiteRamps M R w ↔ r.1 = M.whiteSlot R.ciliation w r.2 := by
  simp only [racetrackWhiteRamps_def, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro h; exact ⟨r.2, Prod.ext h.symm rfl⟩

/-- Pairs `(r₁, r₂)` of occupied white ramps at `w` whose ramp-and-oval segments cross in the
racetrack under `R.ciliation`. -/
noncomputable def racetrackWhiteRampCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (w : Γ.W) :
    Finset (RacetrackRamp (Γ.whiteDegree w) N × RacetrackRamp (Γ.whiteDegree w) N) :=
  (racetrackWhiteRamps M R w ×ˢ racetrackWhiteRamps M R w).filter fun p ↦ RampCrosses p.1 p.2

/-- Definitional unfolding of `racetrackWhiteRampCrossings`. -/
theorem racetrackWhiteRampCrossings_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (w : Γ.W) :
    racetrackWhiteRampCrossings M R w =
      (racetrackWhiteRamps M R w ×ˢ racetrackWhiteRamps M R w).filter fun p ↦
        RampCrosses p.1 p.2 := by rfl

/-- Membership characterization for `racetrackWhiteRampCrossings`. -/
@[simp]
theorem mem_racetrackWhiteRampCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (w : Γ.W)
    (p : RacetrackRamp (Γ.whiteDegree w) N × RacetrackRamp (Γ.whiteDegree w) N) :
    p ∈ racetrackWhiteRampCrossings M R w ↔
      p.1 ∈ racetrackWhiteRamps M R w ∧ p.2 ∈ racetrackWhiteRamps M R w ∧
        RampCrosses p.1 p.2 := by
  simp [racetrackWhiteRampCrossings_def M R w, and_assoc]

/-- White-ramp crossings at `w` equal `M.whiteVertexInversions R.ciliation w`. -/
theorem card_racetrackWhiteRampCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (w : Γ.W) :
    (racetrackWhiteRampCrossings M R w).card = M.whiteVertexInversions R.ciliation w := by
  rw [racetrackWhiteRampCrossings_def, M.whiteVertexInversions_def]
  refine Finset.card_bij
    (fun p _ ↦ (p.2.2, p.1.2))
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, mem_racetrackWhiteRamps,
      rampCrosses_iff] at hp
    rcases hp with ⟨⟨h1, h2⟩, hs, hj⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hj, ?_⟩
    rwa [← h1, ← h2]
  · simp only [Finset.mem_filter, Finset.mem_product, mem_racetrackWhiteRamps] at hp₁ hp₂
    rcases hp₁ with ⟨⟨h11, h12⟩, _⟩
    rcases hp₂ with ⟨⟨h21, h22⟩, _⟩
    have hq1 : p₁.2.2 = p₂.2.2 := (Prod.ext_iff.mp h).1
    have hq2 : p₁.1.2 = p₂.1.2 := (Prod.ext_iff.mp h).2
    exact Prod.ext
      (Prod.ext (h11.trans (hq2 ▸ h21.symm)) hq2)
      (Prod.ext (h12.trans (hq1 ▸ h22.symm)) hq1)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    refine ⟨((M.whiteSlot R.ciliation w q.2, q.2), (M.whiteSlot R.ciliation w q.1, q.1)),
      ?_, rfl⟩
    simp [hq.1, hq.2]

/-- Total number of edge-strip and black/white on-ramp crossings of `M` in the racetrack
determined by the reference dimer cover `R`. -/
noncomputable def racetrackTotalCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) : ℕ :=
  (∑ e : Γ.E, (racetrackEdgeCrossings M e).card) +
    (∑ b : Γ.B, (racetrackBlackRampCrossings M R b).card) +
    (∑ w : Γ.W, (racetrackWhiteRampCrossings M R w).card)

/-- Definitional unfolding of `racetrackTotalCrossings`. -/
theorem racetrackTotalCrossings_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    racetrackTotalCrossings M R =
      (∑ e : Γ.E, (racetrackEdgeCrossings M e).card) +
        (∑ b : Γ.B, (racetrackBlackRampCrossings M R b).card) +
        (∑ w : Γ.W, (racetrackWhiteRampCrossings M R w).card) := by rfl

/-- Total crossings in the racetrack projection equal `M.totalInversions R.ciliation`. -/
theorem racetrackTotalCrossings_eq_totalInversions {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    racetrackTotalCrossings M R = M.totalInversions R.ciliation := by
  rw [racetrackTotalCrossings_def M R, M.totalInversions_def R.ciliation]
  simp_rw [card_racetrackEdgeCrossings, card_racetrackBlackRampCrossings,
    card_racetrackWhiteRampCrossings]

/-- Unit crossing sign `(-1) ^ racetrackTotalCrossings M R` equals `M.blowupSignUnits R.ciliation`.
-/
theorem neg_one_pow_racetrackTotalCrossings_units {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    (-1 : ℤˣ) ^ racetrackTotalCrossings M R = M.blowupSignUnits R.ciliation := by
  rw [racetrackTotalCrossings_eq_totalInversions M R,
    M.blowupSignUnits_eq_neg_one_pow R.ciliation]

/-- Integer crossing sign `(-1 : ℤ) ^ racetrackTotalCrossings M R` equals
`M.blowupSign R.ciliation`. -/
theorem neg_one_pow_racetrackTotalCrossings {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    (-1 : ℤ) ^ racetrackTotalCrossings M R = M.blowupSign R.ciliation := by
  rw [racetrackTotalCrossings_eq_totalInversions M R, M.blowupSign_eq_neg_one_pow R.ciliation]

/-- The lifted reference matching `R.liftBlowup N` has zero racetrack crossings. -/
@[simp]
theorem racetrackTotalCrossings_liftBlowup {Γ : BipartiteRibbonGraph.{u}}
    (R : DimerCover Γ) (N : ℕ) :
    racetrackTotalCrossings (R.liftBlowup N) R = 0 := by
  rw [racetrackTotalCrossings_eq_totalInversions, R.totalInversions_liftBlowup]

end RacetrackGeometry

/-! ### 2. Algebraic Kasteleyn Blowup Sign Factorization -/

section KasteleynSignFactorization

/-- Exact Kasteleyn-bit pairing identity on `blowupDiffChain M R`:
`(-1) ^ (∑ e, blowupDiffChain M R e * ε.bit e).val` equals
`(∏ x ∈ M.edges, ε.sign x.1) * (∏ e ∈ R.edges, ε.sign e) ^ N`. -/
theorem neg_one_pow_sum_blowupDiffChain_bit {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (-1 : ℤˣ) ^ (∑ e : Γ.E, blowupDiffChain M R e * ε.bit e).val =
      (∏ x ∈ M.edges, ε.sign x.1) * (∏ e ∈ R.edges, ε.sign e) ^ N := by
  classical
  have hM_prod : (∏ e : Γ.E, (ε.sign e) ^ M.multiplicity e) = ∏ x ∈ M.edges, ε.sign x.1 := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := M.edges) (t := (Finset.univ : Finset Γ.E))
      (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ ε.sign x.1)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hcongr : (∏ x ∈ M.edges.filter (fun x ↦ x.1 = e), ε.sign x.1) =
        ∏ _ ∈ M.edges.filter (fun x ↦ x.1 = e), ε.sign e :=
      Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.prod_const]
    congr 1
    rw [M.multiplicity_def]
    refine (Finset.card_bij (fun x _ ↦ x.2)
      (fun x hx ↦ M.mem_edgePairs.mpr ((Finset.mem_filter.mp hx).2 ▸ (Finset.mem_filter.mp hx).1))
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        rcases x₁ with ⟨e₁, p₁⟩; rcases x₂ with ⟨e₂, p₂⟩
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        dsimp at h h1 h2; rw [h1, h2, h])
      (fun p hp ↦ ⟨(e, p), Finset.mem_filter.mpr ⟨M.mem_edgePairs.mp hp, rfl⟩, rfl⟩)).symm
  have hR_prod :
      (∏ e : Γ.E, (-1 : ℤˣ) ^ (((N : ZMod 2) * (dimerChain R e * ε.bit e)).val)) =
        (∏ e ∈ R.edges, ε.sign e) ^ N := by
    rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun e : Γ.E ↦ e ∈ R.edges)]
    have h1 : (∏ e ∈ Finset.univ.filter (fun e : Γ.E ↦ e ∈ R.edges),
        (-1 : ℤˣ) ^ (((N : ZMod 2) * (dimerChain R e * ε.bit e)).val)) =
        ∏ e ∈ R.edges, (ε.sign e) ^ N := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      rw [dimerChain_apply, ite_eq_left_iff.mpr (fun h ↦ absurd he h), one_mul,
        neg_one_pow_nat_mul_zmod2, ← ε.sign_eq_neg_one_pow_bit]
    have h2 : (∏ e ∈ Finset.univ.filter (fun e : Γ.E ↦ e ∉ R.edges),
        (-1 : ℤˣ) ^ (((N : ZMod 2) * (dimerChain R e * ε.bit e)).val)) = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        have hnot : e ∉ R.edges := (Finset.mem_filter.mp he).2
        rw [dimerChain_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        simp
    rw [h1, h2, mul_one]
  rw [neg_one_pow_zmod2_val_sum_rt]
  have hterm : ∀ e : Γ.E,
      (-1 : ℤˣ) ^ (blowupDiffChain M R e * ε.bit e).val =
        (ε.sign e) ^ M.multiplicity e *
          (-1 : ℤˣ) ^ (((N : ZMod 2) * (dimerChain R e * ε.bit e)).val) := fun e ↦ by
    rw [blowupDiffChain_apply, add_mul, mul_assoc, neg_one_pow_zmod2_val_add_rt,
      neg_one_pow_nat_mul_zmod2, ← ε.sign_eq_neg_one_pow_bit]
  simp_rw [hterm, Finset.prod_mul_distrib, hM_prod, hR_prod]

/-- Exact unit sign relation between `kasteleynQuadRefinement R ε` and `invQuadForm R.ciliation` on
`blowupDiffCycle M R`. -/
theorem neg_one_pow_kasteleynQuadRefinement_blowupDiff {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (-1 : ℤˣ) ^
        (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val =
      (-1 : ℤˣ) ^ (invQuadForm R.ciliation (blowupDiffCycle M R)).val *
        (∏ x ∈ M.edges, ε.sign x.1) * (∏ e ∈ R.edges, ε.sign e) ^ N := by
  rw [kasteleynQuadRefinement_apply R ε (blowupDiffCycle M R), coe_blowupDiffCycle,
    neg_one_pow_zmod2_val_add_rt, neg_one_pow_sum_blowupDiffChain_bit, mul_assoc]

/-- **Kasteleyn blowup sign factorization**: expresses the sign contribution
`(M.matchingPerm bIdx wIdx).sign * ∏ x ∈ M.edges, ε.sign x.1` of a blowup matching `M` as the
global `N`-th power reference sign `((R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e) ^ N`
times `M.blowupSignUnits R.ciliation * (-1) ^ q_{R, ε}([M ⊔ ℛ̃])`. -/
theorem kasteleyn_blowupMatching_sign_eq {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) :
    (M.matchingPerm bIdx wIdx).sign * (∏ x ∈ M.edges, ε.sign x.1) =
      ((R.matchingPerm bIdx wIdx).sign * (∏ e ∈ R.edges, ε.sign e)) ^ N *
        M.blowupSignUnits R.ciliation *
        (-1 : ℤˣ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
  have hperm := permSign_blowupMatching_eq bIdx wIdx M R
  rw [sign_liftBlowup_matchingPerm] at hperm
  have hinv_eq : (M.matchingPerm bIdx wIdx).sign =
      (R.matchingPerm bIdx wIdx).sign ^ N * M.blowupSignUnits R.ciliation *
        (-1 : ℤˣ) ^ (invQuadForm R.ciliation (blowupDiffCycle M R)).val := by
    calc
      (M.matchingPerm bIdx wIdx).sign
        = ((M.matchingPerm bIdx wIdx).sign * (R.matchingPerm bIdx wIdx).sign ^ N) *
            (R.matchingPerm bIdx wIdx).sign ^ N := by
          rw [mul_assoc, ← mul_pow, units_int_sq_eq_one, one_pow, mul_one]
      _ = (M.blowupSignUnits R.ciliation *
            (-1 : ℤˣ) ^ (invQuadForm R.ciliation (blowupDiffCycle M R)).val) *
            (R.matchingPerm bIdx wIdx).sign ^ N := by rw [hperm]
      _ = _ := by
        rw [mul_comm _ ((R.matchingPerm bIdx wIdx).sign ^ N), ← mul_assoc]
  have hquad := neg_one_pow_kasteleynQuadRefinement_blowupDiff M R ε
  have hinv_kq : (-1 : ℤˣ) ^ (invQuadForm R.ciliation (blowupDiffCycle M R)).val =
      (∏ x ∈ M.edges, ε.sign x.1) * (∏ e ∈ R.edges, ε.sign e) ^ N *
        (-1 : ℤˣ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
    let pM := ∏ x ∈ M.edges, ε.sign x.1
    let pR := (∏ e ∈ R.edges, ε.sign e) ^ N
    let qInv := (-1 : ℤˣ) ^ (invQuadForm R.ciliation (blowupDiffCycle M R)).val
    let qK := (-1 : ℤˣ) ^
      (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val
    have hq : qK = qInv * (pM * pR) := by
      simpa [qK, qInv, pM, pR, mul_assoc] using hquad
    calc
      qInv = qInv * ((pM * pR) * (pM * pR)) := by
        rw [units_int_sq_eq_one, mul_one]
      _ = (qInv * (pM * pR)) * (pM * pR) := (mul_assoc _ _ _).symm
      _ = qK * (pM * pR) := by rw [← hq]
      _ = (pM * pR) * qK := mul_comm _ _
  rw [hinv_eq, hinv_kq, mul_pow]
  let aR := (R.matchingPerm bIdx wIdx).sign ^ N
  let bSign := M.blowupSignUnits R.ciliation
  let pM := ∏ x ∈ M.edges, ε.sign x.1
  let pR := (∏ e ∈ R.edges, ε.sign e) ^ N
  let qK := (-1 : ℤˣ) ^
    (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val
  change aR * bSign * (pM * pR * qK) * pM = (aR * pR) * bSign * qK
  calc
    aR * bSign * (pM * pR * qK) * pM
      = (aR * pR) * bSign * qK * (pM * pM) := by ac_rfl
    _ = (aR * pR) * bSign * qK := by rw [units_int_sq_eq_one, mul_one]

/-- Racetrack-crossing form of `kasteleyn_blowupMatching_sign_eq`, substituting
`M.blowupSignUnits R.ciliation = (-1 : ℤˣ) ^ racetrackTotalCrossings M R`. -/
theorem kasteleyn_blowupMatching_sign_eq_racetrack {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) :
    (M.matchingPerm bIdx wIdx).sign * (∏ x ∈ M.edges, ε.sign x.1) =
      ((R.matchingPerm bIdx wIdx).sign * (∏ e ∈ R.edges, ε.sign e)) ^ N *
        (-1 : ℤˣ) ^ racetrackTotalCrossings M R *
        (-1 : ℤˣ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
  rw [kasteleyn_blowupMatching_sign_eq bIdx wIdx M R ε,
    neg_one_pow_racetrackTotalCrossings_units M R]

/-- Gauge-fixed specialization of `kasteleyn_blowupMatching_sign_eq` when `ε` equals `+1` on all
edges of the reference dimer cover `R`. -/
theorem kasteleyn_blowupMatching_sign_eq_of_ref_one {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (ε : KasteleynSigning Γ) (hε : ∀ e ∈ R.edges, ε.sign e = 1) :
    (M.matchingPerm bIdx wIdx).sign * (∏ x ∈ M.edges, ε.sign x.1) =
      ((R.matchingPerm bIdx wIdx).sign) ^ N *
        M.blowupSignUnits R.ciliation *
        (-1 : ℤˣ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
  have hprod : (∏ e ∈ R.edges, ε.sign e) = 1 := Finset.prod_eq_one hε
  rw [kasteleyn_blowupMatching_sign_eq, hprod, mul_one]

/-- On the lifted reference matching `R.liftBlowup N`, the blowup sign and quadratic refinement
contributions are both `+1`, leaving only the `N`-th power of the reference Kasteleyn term sign.
-/
@[simp]
theorem kasteleyn_liftBlowup_sign_eq {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ((R.liftBlowup N).matchingPerm bIdx wIdx).sign *
        (∏ x ∈ (R.liftBlowup N).edges, ε.sign x.1) =
      ((R.matchingPerm bIdx wIdx).sign * (∏ e ∈ R.edges, ε.sign e)) ^ N := by
  rw [kasteleyn_blowupMatching_sign_eq, R.blowupSignUnits_liftBlowup,
    blowupDiffCycle_liftBlowup_self, map_zero, QuadraticRefinement.map_zero, ZMod.val_zero,
    pow_zero, mul_one, mul_one]

end KasteleynSignFactorization

/-! ### 3. Racetrack Crossing Resolution Spin-Sign Theorems -/

section RacetrackCrossingSpin

/-- Two blowup matchings with the same underlying multiweb induce the same projected difference
cycle `blowupDiffCycle _ R`. -/
theorem blowupDiffCycle_eq_of_toMultiweb_eq {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    {M₁ M₂ : BlowupMatching Γ N} (R : DimerCover Γ) (h : M₁.toMultiweb = M₂.toMultiweb) :
    blowupDiffCycle M₁ R = blowupDiffCycle M₂ R := by
  refine Subtype.ext (funext fun e ↦ ?_)
  have hmult : M₁.multiplicity e = M₂.multiplicity e := by
    simp only [← BlowupMatching.toMultiweb_mult, h]
  rw [coe_blowupDiffCycle M₁ R, coe_blowupDiffCycle M₂ R, blowupDiffChain_apply,
    blowupDiffChain_apply, hmult]

/-- For an uncrossed blowup matching `M_res` (`M_res.totalInversions R.ciliation = 0`), the
product of `PoincareHopf.loopSpinSign` over `racetrackLoops M_res R` equals
`(-1 : ℤ) ^ (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M_res R))).val`.
-/
theorem prod_loopSpinSign_racetrack_of_uncrossed {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M_res : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ)
    (h0 : M_res.totalInversions R.ciliation = 0) :
    (∏ C ∈ racetrackLoops M_res R,
      PoincareHopf.loopSpinSign (racetrackLoopWinding ε M_res R C)) =
      (-1 : ℤ) ^
        (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M_res R))).val := by
  let bIdx := (Fintype.equivFin Γ.B).symm
  let wIdx := bIdx.trans R.toEquiv
  have hprod := prod_racetrackLoops_loopSpinSign_eq_canonical M_res R ε
  dsimp only at hprod
  rw [hprod, kasteleyn_blowupMatching_sign_eq bIdx wIdx M_res R ε,
    kasteleyn_liftBlowup_sign_eq bIdx wIdx R ε, M_res.blowupSignUnits_eq_neg_one_pow, h0,
    pow_zero, mul_one]
  set uRef : ℤˣ := ((R.matchingPerm bIdx wIdx).sign * ∏ e ∈ R.edges, ε.sign e) ^ N
  set qUnit : ℤˣ :=
    (-1 : ℤˣ) ^
      (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M_res R))).val
  have hu : ((uRef * qUnit : ℤˣ) : ℤ) * (uRef : ℤ) = (qUnit : ℤ) := by
    calc
      ((uRef * qUnit : ℤˣ) : ℤ) * (uRef : ℤ)
        = (((uRef * qUnit) * uRef : ℤˣ) : ℤ) := (Units.val_mul _ _).symm
      _ = (((uRef * uRef) * qUnit : ℤˣ) : ℤ) := by rw [mul_right_comm]
      _ = (qUnit : ℤ) := by rw [units_int_sq_eq_one, one_mul]
  rw [hu]
  simp [qUnit]

/-- Constructive crossing-resolution spin-sign theorem (`main.tex:919–958`): every blowup
matching `M` resolves in `racetrackTotalCrossings M R` steps to an uncrossed matching `M_res`
having the same multiweb, realizing both the resolved spin-sign product
`(-1) ^ q_{R, ε}([M ⊔ ℛ̃])` and the unresolved product
`(-1) ^ q_{R, ε}([M ⊔ ℛ̃]) * M.blowupSign R.ciliation`. -/
theorem racetrack_crossingResolution_eq_spin_sign {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ∃ M_res : BlowupMatching Γ N,
      M_res.toMultiweb = M.toMultiweb ∧
      M_res.totalInversions R.ciliation = 0 ∧
      CrossingResolutionTrace (racetrackTotalCrossings M R)
        (racetrackLoops M R, racetrackLoopWinding ε M R)
        (racetrackLoops M_res R, racetrackLoopWinding ε M_res R) ∧
      (∏ C ∈ racetrackLoops M_res R,
        PoincareHopf.loopSpinSign (racetrackLoopWinding ε M_res R C) =
        (-1 : ℤ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val) ∧
      (∏ C ∈ racetrackLoops M R,
        PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) =
        (-1 : ℤ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val *
          M.blowupSign R.ciliation) := by
  obtain ⟨M_res, hmw, h0, htrace⟩ := exists_racetrack_crossingResolutionTrace M R ε
  rw [← racetrackTotalCrossings_eq_totalInversions M R] at htrace
  have hres_spin :
      (∏ C ∈ racetrackLoops M_res R,
        PoincareHopf.loopSpinSign (racetrackLoopWinding ε M_res R C)) =
        (-1 : ℤ) ^
          (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val := by
    rw [prod_loopSpinSign_racetrack_of_uncrossed M_res R ε h0,
      blowupDiffCycle_eq_of_toMultiweb_eq R hmw]
  refine ⟨M_res, hmw, h0, htrace, hres_spin, ?_⟩
  rw [prod_loopSpinSign_after_resolutions htrace, hres_spin,
    neg_one_pow_racetrackTotalCrossings, mul_comm]

/-- Kasteleyn spin-structure specialization of the racetrack loop spin-sign product
(`main.tex:920–922`): for any `M`, `R`, and `ε`, the product of `PoincareHopf.loopSpinSign` over
`racetrackLoops M R` equals
`(-1) ^ (kasteleynQuadRefinement R ε [M ⊔ ℛ̃]).val * M.blowupSign R.ciliation`. -/
theorem prod_loopSpinSign_racetrack_kasteleyn {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (∏ C ∈ racetrackLoops M R,
      PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C)) =
      (-1 : ℤ) ^
        (kasteleynQuadRefinement R ε (toSurfaceHomology Γ (blowupDiffCycle M R))).val *
        M.blowupSign R.ciliation := by
  obtain ⟨_, _, _, _, _, hmain⟩ := racetrack_crossingResolution_eq_spin_sign M R ε
  exact hmain

/-- Spin quadratic refinement formulation of the racetrack loop spin-sign product
(`main.tex:920–922`) for any Kasteleyn signing `ε` realizing `η` via
`kasteleynQuadRefinement R ε = η`. -/
theorem prod_loopSpinSign_racetrack {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) (ε : KasteleynSigning Γ)
    (hη : kasteleynQuadRefinement R ε = η) :
    (∏ C ∈ racetrackLoops M R,
      PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C)) =
      (-1 : ℤ) ^ (η (toSurfaceHomology Γ (blowupDiffCycle M R))).val *
        M.blowupSign R.ciliation := by
  rw [← hη]
  exact prod_loopSpinSign_racetrack_kasteleyn M R ε

/-- For any blowup matching `M`, reference dimer cover `R`, and quadratic refinement `η`, there
exists a gauge-fixed Kasteleyn signing `ε` equal to `+1` on `R.edges` realizing `η` and
satisfying the racetrack loop spin-sign formula. -/
theorem exists_kasteleynSigning_racetrack_eq_quadRefinement
    {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (η : QuadraticRefinement (surfaceIntersectionForm Γ)) :
    ∃ ε : KasteleynSigning Γ,
      kasteleynQuadRefinement R ε = η ∧
      (∀ e ∈ R.edges, ε.sign e = 1) ∧
      (∏ C ∈ racetrackLoops M R,
        PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C)) =
        (-1 : ℤ) ^ (η (toSurfaceHomology Γ (blowupDiffCycle M R))).val *
          M.blowupSign R.ciliation := by
  obtain ⟨ε, hη, hR⟩ := exists_kasteleynSigning_ref_one R η
  exact ⟨ε, hη, hR, prod_loopSpinSign_racetrack M R η ε hη⟩

end RacetrackCrossingSpin

/-! ### 4. Concrete Non-Vacuity Instantiation on `torusDessin` -/

section NonVacuity

private lemma torusDessin_black_unique' (b₁ b₂ : BipartiteRibbonGraph.torusDessin.B) :
    b₁ = b₂ := by
  have hc : Fintype.card BipartiteRibbonGraph.torusDessin.B = 1 :=
    BipartiteRibbonGraph.card_B_torusDessin
  exact (Fintype.card_le_one_iff.mp hc.le) b₁ b₂

private lemma torusDessin_white_unique' (w₁ w₂ : BipartiteRibbonGraph.torusDessin.W) :
    w₁ = w₂ := by
  have hc : Fintype.card BipartiteRibbonGraph.torusDessin.W = 1 :=
    BipartiteRibbonGraph.card_W_torusDessin
  exact (Fintype.card_le_one_iff.mp hc.le) w₁ w₂

private def torusEdge (i : Fin 4) : BipartiteRibbonGraph.torusDessin.E := i

private def torusEdgeEquiv : Fin 4 ≃ BipartiteRibbonGraph.torusDessin.E where
  toFun := torusEdge
  invFun e := e
  left_inv _ := rfl
  right_inv _ := rfl

private lemma torusEdge_inj : Function.Injective torusEdge :=
  torusEdgeEquiv.injective

private lemma torusEdge_eq_iff (a b : Fin 4) : torusEdge a = torusEdge b ↔ a = b :=
  torusEdge_inj.eq_iff

private lemma torusEdgeEquiv_apply (a : Fin 4) : torusEdgeEquiv a = torusEdge a :=
  rfl

private lemma torusEdgeEquiv_symm_torusEdge (a : Fin 4) :
    torusEdgeEquiv.symm (torusEdge a) = a :=
  rfl

private noncomputable def mkTorusBlowup2 (e₀ e₁ : Fin 4) (j₀ j₁ : Fin 2) (hne : j₀ ≠ j₁) :
    BlowupMatching BipartiteRibbonGraph.torusDessin 2 where
  edges := {(torusEdge e₀, 0, j₀), (torusEdge e₁, 1, j₁)}
  existsUnique_black b i := by
    fin_cases i
    · refine ⟨(torusEdge e₀, 0, j₀),
        ⟨Finset.mem_insert_self _ _, torusDessin_black_unique' _ _, rfl⟩, ?_⟩
      rintro x ⟨hmem, _, hi⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h
      · rw [Finset.mem_singleton.mp h] at hi; dsimp only at hi; exact absurd hi (by decide)
    · refine ⟨(torusEdge e₁, 1, j₁),
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          torusDessin_black_unique' _ _, rfl⟩, ?_⟩
      rintro x ⟨hmem, _, hi⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h] at hi; dsimp only at hi; exact absurd hi (by decide)
      · exact Finset.mem_singleton.mp h
  existsUnique_white w j := by
    by_cases hj : j = j₀
    · refine ⟨(torusEdge e₀, 0, j₀),
        ⟨Finset.mem_insert_self _ _, torusDessin_white_unique' _ _, hj.symm⟩, ?_⟩
      rintro x ⟨hmem, _, hjx⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h
      · rw [Finset.mem_singleton.mp h] at hjx; exact absurd (hj.symm.trans hjx.symm) hne
    · have hj1 : j = j₁ := by
        fin_cases j <;> fin_cases j₀ <;> fin_cases j₁ <;>
          first | rfl | exact absurd rfl hj | exact absurd rfl hne
      refine ⟨(torusEdge e₁, 1, j₁),
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          torusDessin_white_unique' _ _, hj1.symm⟩, ?_⟩
      rintro x ⟨hmem, _, hjx⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h] at hjx; exact absurd (hj1.symm.trans hjx.symm) hne.symm
      · exact Finset.mem_singleton.mp h

private lemma mkTorusBlowup2_edgePairs (e₀ e₁ : Fin 4) (j₀ j₁ : Fin 2) (hne : j₀ ≠ j₁)
    (e : Fin 4) :
    (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).edgePairs (torusEdge e) =
      Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
        (e = e₀ ∧ p.1 = 0 ∧ p.2 = j₀) ∨ (e = e₁ ∧ p.1 = 1 ∧ p.2 = j₁) := by
  ext ⟨i, j⟩
  simp only [BlowupMatching.mem_edgePairs, Finset.mem_filter, Finset.mem_univ, true_and]
  change (torusEdge e, i, j) ∈
      ({(torusEdge e₀, (0 : Fin 2), j₀), (torusEdge e₁, (1 : Fin 2), j₁)} :
        Finset (BlowupEdge BipartiteRibbonGraph.torusDessin 2)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, torusEdge_eq_iff]

private lemma mkTorusBlowup2_blackEdge_zero (e₀ e₁ : Fin 4) (j₀ j₁ : Fin 2) (hne : j₀ ≠ j₁)
    (b : BipartiteRibbonGraph.torusDessin.B) :
    (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).blackEdge b 0 = (torusEdge e₀, 0, j₀) :=
  ((mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).eq_blackEdge_of_mem (Finset.mem_insert_self _ _)
    (torusDessin_black_unique' _ _) rfl).symm

private lemma mkTorusBlowup2_blackEdge_one (e₀ e₁ : Fin 4) (j₀ j₁ : Fin 2) (hne : j₀ ≠ j₁)
    (b : BipartiteRibbonGraph.torusDessin.B) :
    (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).blackEdge b 1 = (torusEdge e₁, 1, j₁) :=
  ((mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).eq_blackEdge_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (torusDessin_black_unique' _ _) rfl).symm

private lemma mkTorusBlowup2_whiteEdge_fst (e₀ e₁ : Fin 4) (j₀ j₁ : Fin 2) (hne : j₀ ≠ j₁)
    (w : BipartiteRibbonGraph.torusDessin.W) :
    (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).whiteEdge w j₀ = (torusEdge e₀, 0, j₀) :=
  ((mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).eq_whiteEdge_of_mem (Finset.mem_insert_self _ _)
    (torusDessin_white_unique' _ _) rfl).symm

private lemma mkTorusBlowup2_whiteEdge_snd (e₀ e₁ : Fin 4) (j₀ j₁ : Fin 2) (hne : j₀ ≠ j₁)
    (w : BipartiteRibbonGraph.torusDessin.W) :
    (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).whiteEdge w j₁ = (torusEdge e₁, 1, j₁) :=
  ((mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).eq_whiteEdge_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (torusDessin_white_unique' _ _) rfl).symm

/-- Rank-2 blowup matching on `torusDessin` placing edge `1` with swapped sheets `(0, 1)` and
`(1, 0)`, witnessing a nontrivial edge crossing in the bipartite strip `K_{2,2}`. -/
noncomputable def torusEdgeCrossBlowup : BlowupMatching BipartiteRibbonGraph.torusDessin 2 :=
  mkTorusBlowup2 1 1 1 0 (by decide)

/-- Rank-2 blowup matching on `torusDessin` matching `((1, 0, 1), (2, 1, 0))`, witnessing
simultaneously nonzero black-ramp and white-ramp crossings on the racetrack. -/
noncomputable def torusRampCrossBlowup : BlowupMatching BipartiteRibbonGraph.torusDessin 2 :=
  mkTorusBlowup2 1 2 1 0 (by decide)

/-- Rank-2 blowup matching on `torusDessin` matching `((1, 0, 0), (2, 1, 1))`, witnessing
`racetrackTotalCrossings = 1` and `blowupSign = -1`. -/
noncomputable def torusOddRampBlowup : BlowupMatching BipartiteRibbonGraph.torusDessin 2 :=
  mkTorusBlowup2 1 2 0 1 (by decide)

private lemma torusDessin_rotB_apply (e : Fin 4) :
    BipartiteRibbonGraph.torusDessin.rotB (torusEdge e) = torusEdge (finRotate 4 e) := by
  change PermutationTriple.torusTriple.ribbonGraph.rotB e = finRotate 4 e
  rw [PermutationTriple.rotB_ribbonGraph, PermutationTriple.torusTriple_σ0]
  rfl

private lemma torusDessin_rotB_inv_apply (e : Fin 4) :
    BipartiteRibbonGraph.torusDessin.rotB⁻¹ (torusEdge e) = torusEdge ((finRotate 4)⁻¹ e) := by
  rw [Equiv.Perm.inv_eq_iff_eq, torusDessin_rotB_apply]; simp

private lemma torusDessin_rotW_apply (e : Fin 4) :
    BipartiteRibbonGraph.torusDessin.rotW (torusEdge e) = torusEdge (finRotate 4 e) := by
  change PermutationTriple.torusTriple.ribbonGraph.rotW e = finRotate 4 e
  rw [PermutationTriple.rotW_ribbonGraph, PermutationTriple.torusTriple_σ1]
  rfl

private lemma torusDessin_rotW_inv_apply (e : Fin 4) :
    BipartiteRibbonGraph.torusDessin.rotW⁻¹ (torusEdge e) = torusEdge ((finRotate 4)⁻¹ e) := by
  rw [Equiv.Perm.inv_eq_iff_eq, torusDessin_rotW_apply]; simp

private lemma torusDessin_rotB_inv_pow_apply (m : ℕ) (e : Fin 4) :
    (BipartiteRibbonGraph.torusDessin.rotB⁻¹ ^ m) (torusEdge e) =
      torusEdge (((finRotate 4)⁻¹ ^ m) e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      torusDessin_rotB_inv_apply]

private lemma torusDessin_rotW_pow_apply (m : ℕ) (e : Fin 4) :
    (BipartiteRibbonGraph.torusDessin.rotW ^ m) (torusEdge e) =
      torusEdge (((finRotate 4) ^ m) e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      torusDessin_rotW_apply]

private noncomputable def racetrackRefDimer : DimerCover BipartiteRibbonGraph.torusDessin where
  edges := {torusEdge 0}
  existsUnique_black _b := ⟨torusEdge 0,
    ⟨Finset.mem_singleton_self _, torusDessin_black_unique' _ _⟩,
    fun _ ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
  existsUnique_white _w := ⟨torusEdge 0,
    ⟨Finset.mem_singleton_self _, torusDessin_white_unique' _ _⟩,
    fun _ ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩

private noncomputable def racetrackOddSigning :
    KasteleynSigning BipartiteRibbonGraph.torusDessin where
  sign e := ![(1 : ℤˣ), -1, -1, -1] (torusEdgeEquiv.symm e)
  face_cond f := by
    have hfp : BipartiteRibbonGraph.torusDessin.facePerm = (finRotate 4 ^ 2)⁻¹ := by
      rw [BipartiteRibbonGraph.facePerm_def]; rfl
    obtain ⟨e, he⟩ := Quotient.exists_rep f
    obtain ⟨e', rfl⟩ : ∃ e' : Fin 4, f = Quotient.mk'' (torusEdge e') :=
      ⟨torusEdgeEquiv.symm e, he.symm⟩
    have hsame : ∀ a b : Fin 4,
        ((Quotient.mk'' (torusEdge a) : BipartiteRibbonGraph.torusDessin.Face) =
            Quotient.mk'' (torusEdge b)) ↔ (a = b ∨ a = (finRotate 4 ^ 2) b) := fun a b ↦ by
      have hq : ((Quotient.mk'' (torusEdge a) : BipartiteRibbonGraph.torusDessin.Face) =
          Quotient.mk'' (torusEdge b)) ↔
          (BipartiteRibbonGraph.torusDessin.facePerm).SameCycle (torusEdge a) (torusEdge b) :=
        Quotient.eq''
      have hsc :
          (BipartiteRibbonGraph.torusDessin.facePerm).SameCycle (torusEdge a) (torusEdge b) ↔
            ((finRotate 4 ^ 2)⁻¹).SameCycle a b := by rw [hfp]; rfl
      rw [hq, hsc, Equiv.Perm.sameCycle_inv]
      fin_cases a <;> fin_cases b <;> decide
    let S : Fin 4 → Finset (Fin 4) := fun e₀ ↦
      Finset.univ.filter fun x : Fin 4 ↦ x = e₀ ∨ x = (finRotate 4 ^ 2) e₀
    have hset :
        faceOrbitEdges BipartiteRibbonGraph.torusDessin (Quotient.mk'' (torusEdge e')) =
          (S e').map torusEdgeEquiv.toEmbedding := by
      refine Finset.ext fun x ↦ ?_
      obtain ⟨y, rfl⟩ := torusEdgeEquiv.surjective x
      rw [show torusEdgeEquiv y = torusEdge y from rfl, mem_faceOrbitEdges_iff, Finset.mem_map]
      simp only [Equiv.toEmbedding_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨y, (hsame y e').mp h, rfl⟩,
        fun ⟨a, ha, hax⟩ ↦ (torusEdge_inj hax) ▸ (hsame a e').mpr ha⟩
    have hcard :
        (faceOrbitEdges BipartiteRibbonGraph.torusDessin (Quotient.mk'' (torusEdge e'))).card =
          2 := by
      rw [hset, Finset.card_map]; dsimp only [S]; fin_cases e' <;> decide
    have hdeg :
        faceDegree BipartiteRibbonGraph.torusDessin (Quotient.mk'' (torusEdge e')) % 4 = 0 := by
      rw [faceDegree_def, hcard]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by rw [hdeg]; decide), hset,
      Finset.prod_map, Finset.prod_map]
    have hrotW : ∀ x : Fin 4,
        ![(1 : ℤˣ), -1, -1, -1]
            (torusEdgeEquiv.symm (BipartiteRibbonGraph.torusDessin.rotW⁻¹ (torusEdgeEquiv x))) =
          ![(1 : ℤˣ), -1, -1, -1] ((finRotate 4)⁻¹ x) := fun x ↦ by
      rw [torusEdgeEquiv_apply, torusDessin_rotW_inv_apply, torusEdgeEquiv_symm_torusEdge]
    simp only [Equiv.toEmbedding_apply, hrotW, torusEdgeEquiv.symm_apply_apply]
    dsimp only [S]
    fin_cases e' <;> decide

private lemma blackOrder_symm_val_eq {b₁ b₂ : BipartiteRibbonGraph.torusDessin.B} (_ : b₁ = b₂)
    (e₀ : BipartiteRibbonGraph.torusDessin.E)
    (h1 : BipartiteRibbonGraph.torusDessin.blackEnd e₀ = b₁)
    (h2 : BipartiteRibbonGraph.torusDessin.blackEnd e₀ = b₂) :
    ((racetrackRefDimer.ciliation.blackOrder b₁).symm ⟨e₀, h1⟩).val =
      ((racetrackRefDimer.ciliation.blackOrder b₂).symm ⟨e₀, h2⟩).val := by
  subst_vars; rfl

private lemma whiteOrder_symm_val_eq {w₁ w₂ : BipartiteRibbonGraph.torusDessin.W} (_ : w₁ = w₂)
    (e₀ : BipartiteRibbonGraph.torusDessin.E)
    (h1 : BipartiteRibbonGraph.torusDessin.whiteEnd e₀ = w₁)
    (h2 : BipartiteRibbonGraph.torusDessin.whiteEnd e₀ = w₂) :
    ((racetrackRefDimer.ciliation.whiteOrder w₁).symm ⟨e₀, h1⟩).val =
      ((racetrackRefDimer.ciliation.whiteOrder w₂).symm ⟨e₀, h2⟩).val := by
  subst_vars; rfl

private lemma racetrackRefDimer_blackPos_val (e : Fin 4) :
    (racetrackRefDimer.ciliation.blackPos (torusEdge e)).val = 3 - e.val := by
  let b := BipartiteRibbonGraph.torusDessin.blackEnd (torusEdge 0)
  have hbe : (racetrackRefDimer.blackEdge b).1 = torusEdge 0 :=
    (racetrackRefDimer.eq_blackEdge_of_mem (Finset.mem_singleton_self _)
      (torusDessin_black_unique' _ _)).symm
  have hk_eq : ∀ k : Fin (BipartiteRibbonGraph.torusDessin.blackDegree b),
      (racetrackRefDimer.ciliation.blackOrder b k).1 =
        torusEdge (((finRotate 4)⁻¹ ^ (k.val + 1)) (0 : Fin 4)) := fun k ↦ by
    rw [Ciliation.blackOrder_apply, DimerCover.ciliation_firstBlack, coe_rotBInvFiber_apply, hbe,
      torusDessin_rotB_inv_apply, torusDessin_rotB_inv_pow_apply, ← Equiv.Perm.mul_apply,
      ← pow_succ]
  have hval : ∀ x : IncidentBlack BipartiteRibbonGraph.torusDessin b,
      ((racetrackRefDimer.ciliation.blackOrder b).symm x).val =
        (racetrackRefDimer.ciliation.blackPos x.1).val := fun ⟨e', hb'⟩ ↦ by
    rw [Ciliation.blackPos_def]; exact blackOrder_symm_val_eq hb'.symm e' hb' rfl
  have hlt : 3 - e.val < BipartiteRibbonGraph.torusDessin.blackDegree b := by
    have hc : Fintype.card {e' : BipartiteRibbonGraph.torusDessin.E //
        BipartiteRibbonGraph.torusDessin.blackEnd e' = b} = 4 := by
      simp [fun e' ↦ torusDessin_black_unique' (BipartiteRibbonGraph.torusDessin.blackEnd e') b,
        BipartiteRibbonGraph.card_E_torusDessin]
    rw [BipartiteRibbonGraph.blackDegree_def, hc]; omega
  let k₀ : Fin (BipartiteRibbonGraph.torusDessin.blackDegree b) := ⟨3 - e.val, hlt⟩
  have hk₀_img : racetrackRefDimer.ciliation.blackOrder b k₀ =
      ⟨torusEdge e, torusDessin_black_unique' _ _⟩ := Subtype.ext <| by
    rw [hk_eq k₀]; dsimp only [k₀]; congr 1; fin_cases e <;> decide
  have hsymm := congrArg Fin.val ((racetrackRefDimer.ciliation.blackOrder b).symm_apply_eq.mpr
    hk₀_img.symm)
  rwa [hval] at hsymm

private lemma racetrackRefDimer_whitePos_val (e : Fin 4) :
    (racetrackRefDimer.ciliation.whitePos (torusEdge e)).val =
      if e = 0 then 3 else e.val - 1 := by
  let w := BipartiteRibbonGraph.torusDessin.whiteEnd (torusEdge 0)
  have hwe : (racetrackRefDimer.whiteEdge w).1 = torusEdge 0 :=
    (racetrackRefDimer.eq_whiteEdge_of_mem (Finset.mem_singleton_self _)
      (torusDessin_white_unique' _ _)).symm
  have hk_eq : ∀ k : Fin (BipartiteRibbonGraph.torusDessin.whiteDegree w),
      (racetrackRefDimer.ciliation.whiteOrder w k).1 =
        torusEdge (((finRotate 4) ^ (k.val + 1)) (0 : Fin 4)) := fun k ↦ by
    rw [Ciliation.whiteOrder_apply, DimerCover.ciliation_firstWhite, coe_rotWFiber_apply, hwe,
      torusDessin_rotW_apply, torusDessin_rotW_pow_apply, ← Equiv.Perm.mul_apply, ← pow_succ]
  have hval : ∀ x : IncidentWhite BipartiteRibbonGraph.torusDessin w,
      ((racetrackRefDimer.ciliation.whiteOrder w).symm x).val =
        (racetrackRefDimer.ciliation.whitePos x.1).val := fun ⟨e', hw'⟩ ↦ by
    rw [Ciliation.whitePos_def]; exact whiteOrder_symm_val_eq hw'.symm e' hw' rfl
  have hlt : (if e = 0 then 3 else e.val - 1) <
      BipartiteRibbonGraph.torusDessin.whiteDegree w := by
    have hc : Fintype.card {e' : BipartiteRibbonGraph.torusDessin.E //
        BipartiteRibbonGraph.torusDessin.whiteEnd e' = w} = 4 := by
      simp [fun e' ↦ torusDessin_white_unique' (BipartiteRibbonGraph.torusDessin.whiteEnd e') w,
        BipartiteRibbonGraph.card_E_torusDessin]
    rw [BipartiteRibbonGraph.whiteDegree_def, hc]; split_ifs <;> omega
  let k₀ : Fin (BipartiteRibbonGraph.torusDessin.whiteDegree w) :=
    ⟨if e = 0 then 3 else e.val - 1, hlt⟩
  have hk₀_img : racetrackRefDimer.ciliation.whiteOrder w k₀ =
      ⟨torusEdge e, torusDessin_white_unique' _ _⟩ := Subtype.ext <| by
    rw [hk_eq k₀]; dsimp only [k₀]; congr 1; fin_cases e <;> decide
  have hsymm := congrArg Fin.val ((racetrackRefDimer.ciliation.whiteOrder w).symm_apply_eq.mpr
    hk₀_img.symm)
  rwa [hval] at hsymm

private lemma torus_blackSlot_val (M : BlowupMatching BipartiteRibbonGraph.torusDessin 2)
    (b : BipartiteRibbonGraph.torusDessin.B) (i : Fin 2) :
    (M.blackSlot racetrackRefDimer.ciliation b i).val =
      (racetrackRefDimer.ciliation.blackPos (M.blackEdge b i).1).val := by
  rw [BlowupMatching.blackSlot_def, Ciliation.blackPos_def]
  exact blackOrder_symm_val_eq (M.blackEnd_blackEdge b i).symm (M.blackEdge b i).1
    (M.blackEnd_blackEdge b i) rfl

private lemma torus_whiteSlot_val (M : BlowupMatching BipartiteRibbonGraph.torusDessin 2)
    (w : BipartiteRibbonGraph.torusDessin.W) (j : Fin 2) :
    (M.whiteSlot racetrackRefDimer.ciliation w j).val =
      (racetrackRefDimer.ciliation.whitePos (M.whiteEdge w j).1).val := by
  rw [BlowupMatching.whiteSlot_def, Ciliation.whitePos_def]
  exact whiteOrder_symm_val_eq (M.whiteEnd_whiteEdge w j).symm (M.whiteEdge w j).1
    (M.whiteEnd_whiteEdge w j) rfl

private lemma filter_fin2_lt_eq_singleton {d : ℕ} {f : Fin 2 → Fin d} (h10 : f 1 < f 0) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p ↦
      p.1 < p.2 ∧ f p.2 < f p.1) = {(0, 1)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_singleton, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> constructor <;> intro h <;>
    first | exact absurd h.1 (by decide) | exact absurd h (by decide) |
      exact ⟨by decide, h10⟩ | exact ⟨rfl, rfl⟩

private lemma filter_fin2_lt_eq_empty {d : ℕ} {f : Fin 2 → Fin d} (h01 : f 0 ≤ f 1) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin 2 × Fin 2)).filter fun p ↦
      p.1 < p.2 ∧ f p.2 < f p.1) = ∅ := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  rintro hab hlt
  fin_cases a <;> fin_cases b <;>
    first | exact absurd hab (by decide) | exact (not_lt.mpr h01) hlt

private lemma mkTorusBlowup2_blackRamp_card_one {e₀ e₁ : Fin 4} {j₀ j₁ : Fin 2} (hne : j₀ ≠ j₁)
    (hlt : 3 - e₁.val < 3 - e₀.val) (b : BipartiteRibbonGraph.torusDessin.B) :
    (racetrackBlackRampCrossings (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne) racetrackRefDimer b).card =
      1 := by
  have h10 : (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).blackSlot racetrackRefDimer.ciliation b 1 <
      (mkTorusBlowup2 e₀ e₁ j₀ j₁ hne).blackSlot racetrackRefDimer.ciliation b 0 := by
    rw [Fin.lt_def, torus_blackSlot_val, torus_blackSlot_val,
      mkTorusBlowup2_blackEdge_zero, mkTorusBlowup2_blackEdge_one,
      racetrackRefDimer_blackPos_val, racetrackRefDimer_blackPos_val]
    exact hlt
  rw [card_racetrackBlackRampCrossings, BlowupMatching.blackVertexInversions_def,
    filter_fin2_lt_eq_singleton h10, Finset.card_singleton]

private lemma card_permCycles_le {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    (permCycles π).card ≤ Fintype.card α := by
  have hsum : (permCycles π).card ≤ ∑ C ∈ permCycles π, C.card := by
    calc
      (permCycles π).card = ∑ _ ∈ permCycles π, 1 := by simp
      _ ≤ ∑ C ∈ permCycles π, C.card :=
        Finset.sum_le_sum fun C hC ↦ Finset.card_pos.mpr (permCycles_nonempty hC)
  have hbi := Finset.card_biUnion (permCycles_pairwiseDisjoint π)
  rw [biUnion_permCycles, Finset.card_univ] at hbi
  simpa [id_eq] using hsum.trans_eq hbi.symm

private lemma card_permCycles_one {α : Type*} [Fintype α] [DecidableEq α] :
    (permCycles (1 : Equiv.Perm α)).card = Fintype.card α := by
  have hcf : cycleFinset (1 : Equiv.Perm α) = fun x : α ↦ ({x} : Finset α) := funext fun x ↦ by
    ext y
    simp [Equiv.Perm.sameCycle_one, eq_comm]
  rw [permCycles_def, hcf, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ]

/-- Joint non-vacuity verification on `TauCeti.BipartiteRibbonGraph.torusDessin`:
1. `torusEdgeCrossBlowup` has `1` racetrack edge crossing (`racetrackTotalCrossings = 1`,
   `blowupSign = -1`).
2. `torusRampCrossBlowup` has `1` black-ramp crossing and `1` white-ramp crossing
   (`racetrackTotalCrossings = 2`).
3. `torusOddRampBlowup` has `racetrackTotalCrossings = 1`, `blowupSign = -1`, `2` initial
   racetrack loops, and resolves in `1` step to an uncrossed matching `M_res` with the same
   multiweb and `1` racetrack loop satisfying both resolved and unresolved spin-sign equalities.
-/
theorem torusDessin_racetrack_verification :
    (∃ e : BipartiteRibbonGraph.torusDessin.E,
      (racetrackEdgeCrossings torusEdgeCrossBlowup e).card = 1) ∧
    ∃ (R : DimerCover BipartiteRibbonGraph.torusDessin)
      (ε : KasteleynSigning BipartiteRibbonGraph.torusDessin),
      racetrackTotalCrossings torusEdgeCrossBlowup R = 1 ∧
      torusEdgeCrossBlowup.blowupSign R.ciliation = -1 ∧
      (∃ b, (racetrackBlackRampCrossings torusRampCrossBlowup R b).card = 1) ∧
      (∃ w, (racetrackWhiteRampCrossings torusRampCrossBlowup R w).card = 1) ∧
      racetrackTotalCrossings torusRampCrossBlowup R = 2 ∧
      racetrackTotalCrossings torusOddRampBlowup R = 1 ∧
      torusOddRampBlowup.blowupSign R.ciliation = -1 ∧
      (∃ M_res : BlowupMatching BipartiteRibbonGraph.torusDessin 2,
        M_res.toMultiweb = torusOddRampBlowup.toMultiweb ∧
        M_res.totalInversions R.ciliation = 0 ∧
        (racetrackLoops torusOddRampBlowup R).card = 2 ∧
        (racetrackLoops M_res R).card = 1 ∧
        CrossingResolutionTrace (racetrackTotalCrossings torusOddRampBlowup R)
          (racetrackLoops torusOddRampBlowup R, racetrackLoopWinding ε torusOddRampBlowup R)
          (racetrackLoops M_res R, racetrackLoopWinding ε M_res R) ∧
        (∏ C ∈ racetrackLoops M_res R,
          PoincareHopf.loopSpinSign (racetrackLoopWinding ε M_res R C)) =
          (-1 : ℤ) ^
            (kasteleynQuadRefinement R ε
              (toSurfaceHomology _ (blowupDiffCycle torusOddRampBlowup R))).val ∧
        (∏ C ∈ racetrackLoops torusOddRampBlowup R,
          PoincareHopf.loopSpinSign (racetrackLoopWinding ε torusOddRampBlowup R C)) =
          (-1 : ℤ) ^
            (kasteleynQuadRefinement R ε
              (toSurfaceHomology _ (blowupDiffCycle torusOddRampBlowup R))).val *
            torusOddRampBlowup.blowupSign R.ciliation) := by
  have hec_card : (racetrackEdgeCrossings torusEdgeCrossBlowup (torusEdge 1)).card = 1 := by
    rw [card_racetrackEdgeCrossings, BlowupMatching.edgeInversions_def, torusEdgeCrossBlowup,
      mkTorusBlowup2_edgePairs]
    decide
  have hec_tot : racetrackTotalCrossings torusEdgeCrossBlowup racetrackRefDimer = 1 := by
    rw [racetrackTotalCrossings_eq_totalInversions, BlowupMatching.totalInversions_def]
    have hE : (∑ e : BipartiteRibbonGraph.torusDessin.E,
        torusEdgeCrossBlowup.edgeInversions e) = 1 := by
      rw [← torusEdgeEquiv.sum_comp]
      simp only [torusEdgeEquiv_apply, BlowupMatching.edgeInversions_def, torusEdgeCrossBlowup,
        mkTorusBlowup2_edgePairs]
      decide
    have hB : ∀ b, torusEdgeCrossBlowup.blackVertexInversions racetrackRefDimer.ciliation b = 0 :=
      fun b ↦ by
        have h01 : torusEdgeCrossBlowup.blackSlot racetrackRefDimer.ciliation b 0 ≤
            torusEdgeCrossBlowup.blackSlot racetrackRefDimer.ciliation b 1 := by
          rw [Fin.le_def, torus_blackSlot_val, torus_blackSlot_val,
            show (torusEdgeCrossBlowup.blackEdge b 0).1 = torusEdge 1 from
              congrArg Prod.fst (mkTorusBlowup2_blackEdge_zero _ _ _ _ _ b),
            show (torusEdgeCrossBlowup.blackEdge b 1).1 = torusEdge 1 from
              congrArg Prod.fst (mkTorusBlowup2_blackEdge_one _ _ _ _ _ b)]
        rw [BlowupMatching.blackVertexInversions_def, filter_fin2_lt_eq_empty h01,
          Finset.card_empty]
    have hW : ∀ w, torusEdgeCrossBlowup.whiteVertexInversions racetrackRefDimer.ciliation w = 0 :=
      fun w ↦ by
        have h01 : torusEdgeCrossBlowup.whiteSlot racetrackRefDimer.ciliation w 0 ≤
            torusEdgeCrossBlowup.whiteSlot racetrackRefDimer.ciliation w 1 := by
          rw [Fin.le_def, torus_whiteSlot_val, torus_whiteSlot_val,
            show (torusEdgeCrossBlowup.whiteEdge w 0).1 = torusEdge 1 from
              congrArg Prod.fst (mkTorusBlowup2_whiteEdge_snd _ _ _ _ _ w),
            show (torusEdgeCrossBlowup.whiteEdge w 1).1 = torusEdge 1 from
              congrArg Prod.fst (mkTorusBlowup2_whiteEdge_fst _ _ _ _ _ w)]
        rw [BlowupMatching.whiteVertexInversions_def, filter_fin2_lt_eq_empty h01,
          Finset.card_empty]
    rw [hE, Finset.sum_eq_zero (fun b _ ↦ hB b), Finset.sum_eq_zero (fun w _ ↦ hW w),
      add_zero, add_zero]
  have hec_sign : torusEdgeCrossBlowup.blowupSign racetrackRefDimer.ciliation = -1 := by
    rw [← neg_one_pow_racetrackTotalCrossings, hec_tot, pow_one]
  have hrc_b : ∀ b,
      (racetrackBlackRampCrossings torusRampCrossBlowup racetrackRefDimer b).card = 1 :=
    mkTorusBlowup2_blackRamp_card_one _ (by decide)
  have hrc_w : ∀ w,
      (racetrackWhiteRampCrossings torusRampCrossBlowup racetrackRefDimer w).card = 1 :=
    fun w ↦ by
      have h10 : torusRampCrossBlowup.whiteSlot racetrackRefDimer.ciliation w 1 <
          torusRampCrossBlowup.whiteSlot racetrackRefDimer.ciliation w 0 := by
        rw [Fin.lt_def, torus_whiteSlot_val, torus_whiteSlot_val, torusRampCrossBlowup,
          mkTorusBlowup2_whiteEdge_snd, mkTorusBlowup2_whiteEdge_fst,
          racetrackRefDimer_whitePos_val, racetrackRefDimer_whitePos_val]
        decide
      rw [card_racetrackWhiteRampCrossings, BlowupMatching.whiteVertexInversions_def,
        filter_fin2_lt_eq_singleton h10, Finset.card_singleton]
  have hrc_tot : racetrackTotalCrossings torusRampCrossBlowup racetrackRefDimer = 2 := by
    rw [racetrackTotalCrossings_def]
    have hE : (∑ e : BipartiteRibbonGraph.torusDessin.E,
        (racetrackEdgeCrossings torusRampCrossBlowup e).card) = 0 := by
      rw [← torusEdgeEquiv.sum_comp]
      simp only [torusEdgeEquiv_apply, card_racetrackEdgeCrossings,
        BlowupMatching.edgeInversions_def, torusRampCrossBlowup, mkTorusBlowup2_edgePairs]
      decide
    simp only [hE, hrc_b, hrc_w, Finset.sum_const, Finset.card_univ,
      BipartiteRibbonGraph.card_B_torusDessin, BipartiteRibbonGraph.card_W_torusDessin,
      smul_eq_mul, mul_one, zero_add]
  have hor_b : ∀ b,
      (racetrackBlackRampCrossings torusOddRampBlowup racetrackRefDimer b).card = 1 :=
    mkTorusBlowup2_blackRamp_card_one _ (by decide)
  have hor_w : ∀ w,
      (racetrackWhiteRampCrossings torusOddRampBlowup racetrackRefDimer w).card = 0 :=
    fun w ↦ by
      have h01 : torusOddRampBlowup.whiteSlot racetrackRefDimer.ciliation w 0 ≤
          torusOddRampBlowup.whiteSlot racetrackRefDimer.ciliation w 1 := by
        rw [Fin.le_def, torus_whiteSlot_val, torus_whiteSlot_val, torusOddRampBlowup,
          mkTorusBlowup2_whiteEdge_fst, mkTorusBlowup2_whiteEdge_snd,
          racetrackRefDimer_whitePos_val, racetrackRefDimer_whitePos_val]
        decide
      rw [card_racetrackWhiteRampCrossings, BlowupMatching.whiteVertexInversions_def,
        filter_fin2_lt_eq_empty h01, Finset.card_empty]
  have hor_tot : racetrackTotalCrossings torusOddRampBlowup racetrackRefDimer = 1 := by
    rw [racetrackTotalCrossings_def]
    have hE : (∑ e : BipartiteRibbonGraph.torusDessin.E,
        (racetrackEdgeCrossings torusOddRampBlowup e).card) = 0 := by
      rw [← torusEdgeEquiv.sum_comp]
      simp only [torusEdgeEquiv_apply, card_racetrackEdgeCrossings,
        BlowupMatching.edgeInversions_def, torusOddRampBlowup, mkTorusBlowup2_edgePairs]
      decide
    simp only [hE, hor_b, hor_w, Finset.sum_const, Finset.card_univ,
      BipartiteRibbonGraph.card_B_torusDessin, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
  have hor_sign : torusOddRampBlowup.blowupSign racetrackRefDimer.ciliation = -1 := by
    rw [← neg_one_pow_racetrackTotalCrossings, hor_tot, pow_one]
  let b₀ := BipartiteRibbonGraph.torusDessin.blackEnd (torusEdge 0)
  let w₀ := BipartiteRibbonGraph.torusDessin.whiteEnd (torusEdge 0)
  refine ⟨⟨torusEdge 1, hec_card⟩, racetrackRefDimer, racetrackOddSigning, hec_tot, hec_sign,
    ⟨b₀, hrc_b b₀⟩, ⟨w₀, hrc_w w₀⟩, hrc_tot, hor_tot, hor_sign, ?_⟩
  have hcard_prod : Fintype.card (BipartiteRibbonGraph.torusDessin.B × Fin 2) = 2 := by
    rw [Fintype.card_prod, BipartiteRibbonGraph.card_B_torusDessin, Fintype.card_fin]
  have hperm_one : blowupLoopPerm torusOddRampBlowup racetrackRefDimer = 1 := by
    refine Equiv.ext fun p ↦ ?_
    rcases p with ⟨b, i⟩
    refine Prod.ext (torusDessin_black_unique' _ _) ?_
    rw [Equiv.Perm.one_apply, blowupLoopPerm_def, Equiv.trans_apply,
      BlowupMatching.toEquiv_symm_apply, DimerCover.whiteEdge_liftBlowup,
      BlowupMatching.toEquiv_apply]
    fin_cases i
    · change (torusOddRampBlowup.blackEdge b 0).2.2 = 0
      rw [torusOddRampBlowup, mkTorusBlowup2_blackEdge_zero]
    · change (torusOddRampBlowup.blackEdge b 1).2.2 = 1
      rw [torusOddRampBlowup, mkTorusBlowup2_blackEdge_one]
  have hloops_card : (racetrackLoops torusOddRampBlowup racetrackRefDimer).card = 2 := by
    rw [racetrackLoops_def, hperm_one, card_permCycles_one, hcard_prod]
  obtain ⟨M_res, hmw, h0, htrace, hres_spin, h_spin⟩ :=
    racetrack_crossingResolution_eq_spin_sign torusOddRampBlowup racetrackRefDimer
      racetrackOddSigning
  have htrace1 :
      CrossingResolutionTrace 1
        (racetrackLoops torusOddRampBlowup racetrackRefDimer,
          racetrackLoopWinding racetrackOddSigning torusOddRampBlowup racetrackRefDimer)
        (racetrackLoops M_res racetrackRefDimer,
          racetrackLoopWinding racetrackOddSigning M_res racetrackRefDimer) := by
    simpa [hor_tot] using htrace
  cases htrace1 with
  | step hstep hrest =>
    cases hrest with
    | refl _ =>
      have hdiff := hstep.card_diff
      dsimp only at hdiff
      have hle : (racetrackLoops M_res racetrackRefDimer).card ≤ 2 := by
        rw [racetrackLoops_def]
        exact (card_permCycles_le _).trans_eq hcard_prod
      have hmres_card : (racetrackLoops M_res racetrackRefDimer).card = 1 := by omega
      exact ⟨M_res, hmw, h0, hloops_card, hmres_card, htrace, hres_spin, h_spin⟩

end NonVacuity

end Papers.arxiv_2408_12066
end
