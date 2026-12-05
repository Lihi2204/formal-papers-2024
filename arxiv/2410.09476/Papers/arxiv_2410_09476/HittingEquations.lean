module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09476.Kernels

/-!
# Hitting-Time Finiteness and Real-Valued Jump Equations

This module establishes lower bounds on active-edge expansion probabilities, characterizes when
expected colonization times under the continuous and classic Moran processes are finite
(if and only if `(D, M)` is a starting state), and derives the real-valued one-step jump Poisson
equations for general entrance times `hittingTimeFrom` and `classicHittingTimeFrom`.

## Main declarations

* `Papers.arxiv_2410_09476.hittingTimeENNReal`, `hittingTimeFrom`,
  `classicHittingTimeENNReal`, `classicHittingTimeFrom`: expected entrance times into arbitrary
  target families `B : Set (Set V)` under the continuous and classic Moran kernels.
* `Papers.arxiv_2410_09476.colonizationTimeENNReal_lt_top_iff`,
  `classicColonizationTimeENNReal_lt_top_iff`: expected colonization time is finite if and only if
  `IsStartingState D M`.
* `Papers.arxiv_2410_09476.hittingTimeFrom_jump_eq`, `classicHittingTimeFrom_jump_eq`:
  real-valued jump equations `gainP · T(M) = 1 + ∑_w expP(w) · T(insert w M)` outside `B`.

## Source correspondence

* Starting states and finite absorption — `arxiv.tex`,
  lines 583–606.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_09476

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

section FiniteComplementCard

variable {V : Type*} [Finite V]

/-- Inserting a non-member vertex decreases the complement cardinality by `1`. -/
theorem ncard_compl_insert_add_one {M : Set V} {w : V} (hw : w ∉ M) :
    ((insert w M)ᶜ).ncard + 1 = (Mᶜ).ncard := by
  have heq : insert w ((insert w M)ᶜ) = Mᶜ := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_compl_iff, not_or]
    constructor
    · rintro (rfl | ⟨_, hxM⟩) <;> assumption
    · intro hxM
      by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr ⟨hxw, hxM⟩
  have hnot : w ∉ (insert w M)ᶜ := by simp
  rw [← heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]

end FiniteComplementCard

section ActiveEdgeProbBounds

variable {V : Type*} [Fintype V]

/-- An active edge `(u, w)` contributes at least `1 / (n · outDeg(u))` to `continuousExpandProb`. -/
theorem inv_card_mul_outDegree_le_continuousExpandProb {D : Digraph V} {M : Set V} {u w : V}
    (he : IsActiveEdge D M (u, w)) :
    (Fintype.card V : ℝ)⁻¹ * (D.outDegree u : ℝ)⁻¹ ≤ continuousExpandProb D M w := by
  rcases isActiveEdge_iff.mp he with ⟨hu, hw, hadj⟩
  rw [continuousExpandProb_of_notMem hw, inMutantWeight_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsingle := Finset.single_le_sum
    (f := fun x : V ↦ {x : V | x ∈ M ∧ D.Adj x w}.indicator (fun x ↦ (D.outDegree x : ℝ)⁻¹) x)
    (fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
    (Finset.mem_univ u)
  simpa [hu, hadj] using hsingle

/-- An active edge `(u, w)` contributes at least `1 / (|M| · outDeg(u))` to `classicExpandProb`. -/
theorem inv_ncard_mul_outDegree_le_classicExpandProb {D : Digraph V} {M : Set V} {u w : V}
    (he : IsActiveEdge D M (u, w)) :
    (M.ncard : ℝ)⁻¹ * (D.outDegree u : ℝ)⁻¹ ≤ classicExpandProb D M w := by
  rcases isActiveEdge_iff.mp he with ⟨hu, hw, hadj⟩
  rw [classicExpandProb_of_notMem hw, inMutantWeight_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsingle := Finset.single_le_sum
    (f := fun x : V ↦ {x : V | x ∈ M ∧ D.Adj x w}.indicator (fun x ↦ (D.outDegree x : ℝ)⁻¹) x)
    (fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
    (Finset.mem_univ u)
  simpa [hu, hadj] using hsingle

/-- Each vertex's continuous expansion probability is bounded by the stage gain probability. -/
theorem continuousExpandProb_le_continuousGainProb (D : Digraph V) (M : Set V) (w : V) :
    continuousExpandProb D M w ≤ continuousGainProb D M := by
  rw [continuousGainProb_def]
  exact Finset.single_le_sum (fun x _ ↦ continuousExpandProb_nonneg D M x) (Finset.mem_univ w)

/-- Each vertex's classic expansion probability is bounded by the stage gain probability. -/
theorem classicExpandProb_le_classicGainProb (D : Digraph V) (M : Set V) (w : V) :
    classicExpandProb D M w ≤ classicGainProb D M := by
  rw [classicGainProb_def]
  exact Finset.single_le_sum (fun x _ ↦ classicExpandProb_nonneg D M x) (Finset.mem_univ w)

/-- Every vertex out-degree in a finite digraph is at most `|V|`. -/
theorem outDegree_le_card (D : Digraph V) (u : V) : D.outDegree u ≤ Fintype.card V := by
  rw [Digraph.outDegree_eq_ncard]
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
    ((Set.ncard_univ V).trans Nat.card_eq_fintype_card)

/-- Any active edge `(u, w)` gives `continuousExpandProb D M w ≥ 1 / |V|²`. -/
theorem inv_card_sq_le_continuousExpandProb {D : Digraph V} {M : Set V} {u w : V}
    (he : IsActiveEdge D M (u, w)) :
    ((Fintype.card V : ℝ) ^ 2)⁻¹ ≤ continuousExpandProb D M w := by
  have : Nonempty V := ⟨u⟩
  have hd : 0 < D.outDegree u := Digraph.outDegree_pos_iff.mpr ⟨w, (isActiveEdge_iff.mp he).2.2⟩
  have hd_le : (D.outDegree u : ℝ) ≤ Fintype.card V := by exact_mod_cast outDegree_le_card D u
  have hinv : (Fintype.card V : ℝ)⁻¹ ≤ (D.outDegree u : ℝ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast hd) hd_le
  calc ((Fintype.card V : ℝ) ^ 2)⁻¹
      = (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ := by ring
    _ ≤ (Fintype.card V : ℝ)⁻¹ * (D.outDegree u : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ continuousExpandProb D M w := inv_card_mul_outDegree_le_continuousExpandProb he

/-- Any non-fixated starting state has `continuousGainProb D M ≥ 1 / |V|²`. -/
theorem IsStartingState.inv_card_sq_le_continuousGainProb {D : Digraph V} {M : Set V}
    (h : IsStartingState D M) (hne : M ≠ Set.univ) :
    ((Fintype.card V : ℝ) ^ 2)⁻¹ ≤ continuousGainProb D M := by
  obtain ⟨u, w, he⟩ := h.exists_isActiveEdge hne
  exact (inv_card_sq_le_continuousExpandProb he).trans
    (continuousExpandProb_le_continuousGainProb D M w)

/-- Any non-fixated starting state has strictly positive continuous stage gain probability. -/
theorem IsStartingState.continuousGainProb_pos {D : Digraph V} {M : Set V}
    (h : IsStartingState D M) (hne : M ≠ Set.univ) :
    0 < continuousGainProb D M := by
  obtain ⟨u, _, _⟩ := h.exists_isActiveEdge hne
  have : Nonempty V := ⟨u⟩
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact lt_of_lt_of_le (by positivity) (h.inv_card_sq_le_continuousGainProb hne)

/-- Any non-fixated starting state has strictly positive classic stage gain probability. -/
theorem IsStartingState.classicGainProb_pos {D : Digraph V} {M : Set V}
    (h : IsStartingState D M) (hne : M ≠ Set.univ) :
    0 < classicGainProb D M :=
  lt_of_lt_of_le (h.continuousGainProb_pos hne) (continuousGainProb_le_classicGainProb D M)

end ActiveEdgeProbBounds

section HittingAndJumpEquations

variable {V : Type*} [Fintype V]

/-- Extended-real expected entrance time into a target family `B : Set (Set V)` under the
continuous Moran process starting from `M`. -/
noncomputable def hittingTimeENNReal (D : Digraph V) (B : Set (Set V)) (M : Set V) : ℝ≥0∞ :=
  (continuousKernel D).meanSetHittingTime B M

lemma hittingTimeENNReal_def (D : Digraph V) (B : Set (Set V)) (M : Set V) :
    hittingTimeENNReal D B M = (continuousKernel D).meanSetHittingTime B M := by
  unfold hittingTimeENNReal; rfl

/-- Real-valued expected entrance time into `B : Set (Set V)` under the continuous Moran process
starting from `M`. -/
noncomputable def hittingTimeFrom (D : Digraph V) (B : Set (Set V)) (M : Set V) : ℝ :=
  (hittingTimeENNReal D B M).toReal

lemma hittingTimeFrom_def (D : Digraph V) (B : Set (Set V)) (M : Set V) :
    hittingTimeFrom D B M = (hittingTimeENNReal D B M).toReal := by
  unfold hittingTimeFrom; rfl

/-- Extended-real expected entrance time into `B : Set (Set V)` under the classic Moran process
starting from `M`. -/
noncomputable def classicHittingTimeENNReal (D : Digraph V) (B : Set (Set V)) (M : Set V) :
    ℝ≥0∞ :=
  (classicMoranKernel D).meanSetHittingTime B M

lemma classicHittingTimeENNReal_def (D : Digraph V) (B : Set (Set V)) (M : Set V) :
    classicHittingTimeENNReal D B M = (classicMoranKernel D).meanSetHittingTime B M := by
  unfold classicHittingTimeENNReal; rfl

/-- Real-valued expected entrance time into `B : Set (Set V)` under the classic Moran process
starting from `M`. -/
noncomputable def classicHittingTimeFrom (D : Digraph V) (B : Set (Set V)) (M : Set V) : ℝ :=
  (classicHittingTimeENNReal D B M).toReal

lemma classicHittingTimeFrom_def (D : Digraph V) (B : Set (Set V)) (M : Set V) :
    classicHittingTimeFrom D B M = (classicHittingTimeENNReal D B M).toReal := by
  unfold classicHittingTimeFrom; rfl

/-- Identifies `colonizationTimeENNReal` with `hittingTimeENNReal` for target `{Set.univ}`. -/
theorem colonizationTimeENNReal_eq_hittingTimeENNReal (D : Digraph V) (M : Set V) :
    colonizationTimeENNReal D M = hittingTimeENNReal D {Set.univ} M := by
  rw [colonizationTimeENNReal_def, hittingTimeENNReal_def]

/-- Identifies `colonizationTimeFrom` with `hittingTimeFrom` for target `{Set.univ}`. -/
theorem colonizationTimeFrom_eq_hittingTimeFrom (D : Digraph V) (M : Set V) :
    colonizationTimeFrom D M = hittingTimeFrom D {Set.univ} M := by
  rw [colonizationTimeFrom_def, colonizationTimeENNReal_eq_hittingTimeENNReal, hittingTimeFrom_def]

/-- Identifies `classicColonizationTimeENNReal` with `classicHittingTimeENNReal` for target
`{Set.univ}`. -/
theorem classicColonizationTimeENNReal_eq_classicHittingTimeENNReal (D : Digraph V) (M : Set V) :
    classicColonizationTimeENNReal D M = classicHittingTimeENNReal D {Set.univ} M := by
  rw [classicColonizationTimeENNReal_def, classicHittingTimeENNReal_def]

/-- Identifies `classicColonizationTimeFrom` with `classicHittingTimeFrom` for target
`{Set.univ}`. -/
theorem classicColonizationTimeFrom_eq_classicHittingTimeFrom (D : Digraph V) (M : Set V) :
    classicColonizationTimeFrom D M = classicHittingTimeFrom D {Set.univ} M := by
  rw [classicColonizationTimeFrom_def,
    classicColonizationTimeENNReal_eq_classicHittingTimeENNReal, classicHittingTimeFrom_def]

/-- Real-valued continuous hitting time is nonnegative. -/
theorem hittingTimeFrom_nonneg (D : Digraph V) (B : Set (Set V)) (M : Set V) :
    0 ≤ hittingTimeFrom D B M := by
  rw [hittingTimeFrom_def]
  exact ENNReal.toReal_nonneg

/-- Real-valued classic Moran hitting time is nonnegative. -/
theorem classicHittingTimeFrom_nonneg (D : Digraph V) (B : Set (Set V)) (M : Set V) :
    0 ≤ classicHittingTimeFrom D B M := by
  rw [classicHittingTimeFrom_def]
  exact ENNReal.toReal_nonneg

/-- Real-valued continuous colonization time is nonnegative. -/
theorem colonizationTimeFrom_nonneg (D : Digraph V) (M : Set V) :
    0 ≤ colonizationTimeFrom D M := by
  rw [colonizationTimeFrom_def]
  exact ENNReal.toReal_nonneg

/-- Real-valued classic Moran colonization time is nonnegative. -/
theorem classicColonizationTimeFrom_nonneg (D : Digraph V) (M : Set V) :
    0 ≤ classicColonizationTimeFrom D M := by
  rw [classicColonizationTimeFrom_def]
  exact ENNReal.toReal_nonneg

/-- Continuous hitting time vanishes on states belonging to the target set `B`. -/
theorem hittingTimeFrom_eq_zero_of_mem {D : Digraph V} {B : Set (Set V)} {M : Set V}
    (hM : M ∈ B) : hittingTimeFrom D B M = 0 := by
  have hB : MeasurableSet B := (Set.toFinite B).countable.measurableSet
  have h0 : hittingTimeENNReal D B M = 0 := by
    rw [hittingTimeENNReal_def]
    exact (continuousKernel D).meanSetHittingTime_eq_zero_of_mem hB hM
  simp [hittingTimeFrom_def, h0]

/-- Classic Moran hitting time vanishes on states belonging to the target set `B`. -/
theorem classicHittingTimeFrom_eq_zero_of_mem {D : Digraph V} {B : Set (Set V)} {M : Set V}
    (hM : M ∈ B) : classicHittingTimeFrom D B M = 0 := by
  have hB : MeasurableSet B := (Set.toFinite B).countable.measurableSet
  have h0 : classicHittingTimeENNReal D B M = 0 := by
    rw [classicHittingTimeENNReal_def]
    exact (classicMoranKernel D).meanSetHittingTime_eq_zero_of_mem hB hM
  simp [classicHittingTimeFrom_def, h0]

private lemma hittingTimeENNReal_lt_top_of_kernel {D : Digraph V} {B : Set (Set V)} {M : Set V}
    (κ : Kernel (Set V) (Set V)) [IsMarkovKernel κ]
    (expP : Set V → V → ℝ) (gainP : Set V → ℝ)
    (hexp_nn : ∀ X w, 0 ≤ expP X w)
    (hexp_mem : ∀ X w, w ∈ X → expP X w = 0)
    (hgain_def : ∀ X, gainP X = ∑ w : V, expP X w)
    (hgain_le : ∀ X, gainP X ≤ 1)
    (hgain_lb : ∀ X, IsStartingState D X → X ≠ Set.univ →
      ((Fintype.card V : ℝ) ^ 2)⁻¹ ≤ gainP X)
    (hlint : ∀ X (f : Set V → ℝ≥0∞), ∫⁻ Y, f Y ∂(κ X) =
      ENNReal.ofReal (1 - gainP X) * f X +
        ∑ w : V, ENNReal.ofReal (expP X w) * f (insert w X))
    (huniv : Set.univ ∈ B) (hM : IsStartingState D M) :
    κ.meanSetHittingTime B M < ⊤ := by
  classical
  have hB : MeasurableSet B := (Set.toFinite B).countable.measurableSet
  let g : Set V → ℝ≥0∞ := fun X ↦
    if IsStartingState D X then
      ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * ((Xᶜ).ncard : ℝ))
    else ⊤
  have hg : Measurable g := measurable_of_countable g
  refine lt_of_le_of_lt (κ.meanSetHittingTime_le_of_superharmonic hB hg ?_ M) ?_
  · intro X hXB
    by_cases hX : IsStartingState D X
    · have hne : X ≠ Set.univ := fun heq ↦ hXB (heq ▸ huniv)
      obtain ⟨u₀, _, _⟩ := hX.exists_isActiveEdge hne
      have : Nonempty V := ⟨u₀⟩
      have hN : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
        have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
        positivity
      rw [hlint]
      have hX_eq : g X = ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * ((Xᶜ).ncard : ℝ)) := by
        dsimp only [g]
        split_ifs
        rfl
      rw [hX_eq]
      have hterm : ∑ w : V, ENNReal.ofReal (expP X w) * g (insert w X) =
          ENNReal.ofReal (∑ w : V, expP X w *
            ((Fintype.card V : ℝ) ^ 2 * (((insert w X)ᶜ).ncard : ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ mul_nonneg (hexp_nn X w) (by positivity))]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hins_eq : g (insert w X) =
            ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * (((insert w X)ᶜ).ncard : ℝ)) := by
          have hins_start : IsStartingState D (insert w X) := hX.insert w
          dsimp only [g]
          split_ifs
          rfl
        rw [hins_eq, ENNReal.ofReal_mul (hexp_nn X w)]
      have hnn1 : 0 ≤ (1 - gainP X) * ((Fintype.card V : ℝ) ^ 2 * ((Xᶜ).ncard : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr (hgain_le X)) (by positivity)
      have hnn2 : 0 ≤ ∑ w : V, expP X w *
          ((Fintype.card V : ℝ) ^ 2 * (((insert w X)ᶜ).ncard : ℝ)) :=
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (hexp_nn X w) (by positivity)
      rw [hterm, ← ENNReal.ofReal_mul (sub_nonneg.mpr (hgain_le X)),
        ← ENNReal.ofReal_add hnn1 hnn2,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (add_nonneg hnn1 hnn2)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_step : ∑ w : V, expP X w *
            ((Fintype.card V : ℝ) ^ 2 * (((insert w X)ᶜ).ncard : ℝ)) =
          gainP X * ((Fintype.card V : ℝ) ^ 2 * (((Xᶜ).ncard : ℝ) - 1)) := by
        rw [hgain_def X, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : w ∈ X
        · simp [hexp_mem X w hw]
        · have hc : (((insert w X)ᶜ).ncard : ℝ) = ((Xᶜ).ncard : ℝ) - 1 := by
            have hcast : ((((insert w X)ᶜ).ncard + 1 : ℕ) : ℝ) = ((Xᶜ).ncard : ℝ) := by
              exact_mod_cast ncard_compl_insert_add_one hw
            push_cast at hcast
            linarith
          rw [hc]
      rw [hsum_step]
      have hmul : 1 ≤ gainP X * (Fintype.card V : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hgain_lb X hX hne) hN.le
        rwa [inv_mul_cancel₀ hN.ne'] at this
      linarith
    · have htop : g X = ⊤ := by
        dsimp only [g]
        split_ifs
        rfl
      rw [htop]; exact le_top
  · dsimp only [g]
    split_ifs
    exact ENNReal.ofReal_lt_top

/-- Continuous expected hitting time of any target containing `Set.univ` is finite from any
starting state. -/
theorem IsStartingState.hittingTimeENNReal_lt_top {D : Digraph V} {B : Set (Set V)} {M : Set V}
    (huniv : Set.univ ∈ B) (hM : IsStartingState D M) :
    hittingTimeENNReal D B M < ⊤ := by
  rw [hittingTimeENNReal_def]
  exact hittingTimeENNReal_lt_top_of_kernel (continuousKernel D)
    (continuousExpandProb D) (continuousGainProb D)
    (continuousExpandProb_nonneg D) (fun _ _ hw ↦ continuousExpandProb_of_mem hw)
    (continuousGainProb_def D) (continuousGainProb_le_one D)
    (fun _ hX hne ↦ hX.inv_card_sq_le_continuousGainProb hne)
    (lintegral_continuousKernel D) huniv hM

/-- Classic Moran expected hitting time of any target containing `Set.univ` is finite from any
starting state. -/
theorem IsStartingState.classicHittingTimeENNReal_lt_top {D : Digraph V} {B : Set (Set V)}
    {M : Set V} (huniv : Set.univ ∈ B) (hM : IsStartingState D M) :
    classicHittingTimeENNReal D B M < ⊤ := by
  rw [classicHittingTimeENNReal_def]
  exact hittingTimeENNReal_lt_top_of_kernel (classicMoranKernel D)
    (classicExpandProb D) (classicGainProb D)
    (classicExpandProb_nonneg D) (fun _ _ hw ↦ classicExpandProb_of_mem hw)
    (classicGainProb_def D) (classicGainProb_le_one D)
    (fun X hX hne ↦ (hX.inv_card_sq_le_continuousGainProb hne).trans
      (continuousGainProb_le_classicGainProb D X))
    (lintegral_classicMoranKernel D) huniv hM

private lemma meanSetHittingTime_univ_eq_top_of_not_isStartingState {D : Digraph V} {M : Set V}
    (κ : Kernel (Set V) (Set V)) [IsMarkovKernel κ]
    (expP : Set V → V → ℝ) (gainP : Set V → ℝ)
    (hexp_nn : ∀ X w, 0 ≤ expP X w)
    (hexp_edge : ∀ {X w}, w ∉ X → 0 < expP X w → ∃ u ∈ X, D.Adj u w)
    (hgain_def : ∀ X, gainP X = ∑ w : V, expP X w)
    (hgain_le : ∀ X, gainP X ≤ 1)
    (hlint : ∀ X (f : Set V → ℝ≥0∞), ∫⁻ Y, f Y ∂(κ X) =
      ENNReal.ofReal (1 - gainP X) * f X +
        ∑ w : V, ENNReal.ofReal (expP X w) * f (insert w X))
    (hnot : ¬ IsStartingState D M) :
    κ.meanSetHittingTime {Set.univ} M = ⊤ := by
  let R : Set V := {z : V | z ∈ M ∨ ∃ v ∈ M, Relation.ReflTransGen D.Adj v z}
  have hMR : M ⊆ R := fun z hz ↦ Or.inl hz
  have hR_ne : R ≠ Set.univ := by
    intro hR
    apply hnot
    rw [isStartingState_iff]
    intro u hu
    have huR : u ∈ R := hR ▸ Set.mem_univ u
    rcases huR with huM | ⟨v, hv, hvu⟩
    · exact False.elim (hu huM)
    · exact ⟨v, hv, hvu⟩
  have hclosed : ∀ {X : Set V}, X ⊆ R → ∀ {w : V}, w ∉ X → 0 < expP X w → insert w X ⊆ R := by
    intro X hXR w hw hpos
    obtain ⟨u, huX, hadj⟩ := hexp_edge hw hpos
    have hwR : w ∈ R := by
      rcases hXR huX with huM | ⟨v, hv, hvu⟩
      · exact Or.inr ⟨u, huM, Relation.ReflTransGen.single hadj⟩
      · exact Or.inr ⟨v, hv, hvu.tail hadj⟩
    exact Set.insert_subset hwR hXR
  have hall : ∀ (N : ℕ) {X : Set V}, X ⊆ R → (N : ℝ≥0∞) ≤ κ.meanSetHittingTime {Set.univ} X := by
    intro N
    induction N with
    | zero => intros; simp
    | succ N ih =>
      intro X hXR
      have hX_ne : X ≠ Set.univ := fun heq ↦ hR_ne (Set.eq_univ_of_subset hXR heq)
      rw [κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton Set.univ)
        (Set.mem_singleton_iff.not.mpr hX_ne), hlint]
      have hsum_ge : ∑ w : V, ENNReal.ofReal (expP X w) * (N : ℝ≥0∞) ≤
          ∑ w : V, ENNReal.ofReal (expP X w) * κ.meanSetHittingTime {Set.univ} (insert w X) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hpos : 0 < expP X w
        · by_cases hw : w ∈ X
          · rw [Set.insert_eq_of_mem hw]
            exact mul_le_mul_of_nonneg_left (ih hXR) zero_le
          · exact mul_le_mul_of_nonneg_left (ih (hclosed hXR hw hpos)) zero_le
        · have h0 : expP X w = 0 := le_antisymm (not_lt.mp hpos) (hexp_nn X w)
          simp [h0]
      have h1 : ENNReal.ofReal (1 - gainP X) + ∑ w : V, ENNReal.ofReal (expP X w) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ hexp_nn X w), ← hgain_def X,
          ← ENNReal.ofReal_add (sub_nonneg.mpr (hgain_le X))
            (by rw [hgain_def X]; exact Finset.sum_nonneg fun w _ ↦ hexp_nn X w),
          sub_add_cancel, ENNReal.ofReal_one]
      calc ((N + 1 : ℕ) : ℝ≥0∞)
          = 1 + (ENNReal.ofReal (1 - gainP X) + ∑ w : V, ENNReal.ofReal (expP X w)) * (N : ℝ≥0∞) :=
            by rw [h1, one_mul, Nat.cast_add, Nat.cast_one, add_comm]
        _ = 1 + (ENNReal.ofReal (1 - gainP X) * (N : ℝ≥0∞) +
              ∑ w : V, ENNReal.ofReal (expP X w) * (N : ℝ≥0∞)) := by
            rw [add_mul, Finset.sum_mul]
        _ ≤ 1 + (ENNReal.ofReal (1 - gainP X) * κ.meanSetHittingTime {Set.univ} X +
              ∑ w : V, ENNReal.ofReal (expP X w) *
                κ.meanSetHittingTime {Set.univ} (insert w X)) :=
            add_le_add_right
              (add_le_add (mul_le_mul_of_nonneg_left (ih hXR) zero_le) hsum_ge) 1
  by_contra hne_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne_top
  exact (not_le_of_gt hN) (hall N hMR)

private lemma exists_adj_of_inMutantWeight_pos {D : Digraph V} {X : Set V} {w : V}
    (hpos : 0 < inMutantWeight D X w) : ∃ u ∈ X, D.Adj u w := by
  rw [inMutantWeight_def] at hpos
  by_contra! hall
  have h0 : ∑ u : V, {u : V | u ∈ X ∧ D.Adj u w}.indicator
      (fun u ↦ (D.outDegree u : ℝ)⁻¹) u = 0 :=
    Finset.sum_eq_zero fun u _ ↦
      Set.indicator_of_notMem (fun h : u ∈ X ∧ D.Adj u w ↦ hall u h.1 h.2) _
  rw [h0] at hpos
  exact lt_irrefl 0 hpos

/-- Continuous colonization time is finite if and only if `(D, M)` is a starting state. -/
theorem colonizationTimeENNReal_lt_top_iff {D : Digraph V} {M : Set V} :
    colonizationTimeENNReal D M < ⊤ ↔ IsStartingState D M := by
  constructor
  · intro hlt
    by_contra hnot
    rw [colonizationTimeENNReal_def] at hlt
    have htop := meanSetHittingTime_univ_eq_top_of_not_isStartingState (continuousKernel D)
      (continuousExpandProb D) (continuousGainProb D)
      (continuousExpandProb_nonneg D)
      (fun {X w} hw hpos ↦ by
        rw [continuousExpandProb_of_notMem hw] at hpos
        exact exists_adj_of_inMutantWeight_pos
          (pos_of_mul_pos_right hpos (inv_nonneg.mpr (Nat.cast_nonneg _))))
      (continuousGainProb_def D) (continuousGainProb_le_one D)
      (lintegral_continuousKernel D) hnot
    exact hlt.ne htop
  · intro hM
    rw [colonizationTimeENNReal_eq_hittingTimeENNReal]
    exact hM.hittingTimeENNReal_lt_top rfl

/-- Classic Moran colonization time is finite if and only if `(D, M)` is a starting state. -/
theorem classicColonizationTimeENNReal_lt_top_iff {D : Digraph V} {M : Set V} :
    classicColonizationTimeENNReal D M < ⊤ ↔ IsStartingState D M := by
  constructor
  · intro hlt
    by_contra hnot
    rw [classicColonizationTimeENNReal_def] at hlt
    have htop := meanSetHittingTime_univ_eq_top_of_not_isStartingState (classicMoranKernel D)
      (classicExpandProb D) (classicGainProb D)
      (classicExpandProb_nonneg D)
      (fun {X w} hw hpos ↦ by
        rw [classicExpandProb_of_notMem hw] at hpos
        exact exists_adj_of_inMutantWeight_pos
          (pos_of_mul_pos_right hpos (inv_nonneg.mpr (Nat.cast_nonneg _))))
      (classicGainProb_def D) (classicGainProb_le_one D)
      (lintegral_classicMoranKernel D) hnot
    exact hlt.ne htop
  · intro hM
    rw [classicColonizationTimeENNReal_eq_classicHittingTimeENNReal]
    exact hM.classicHittingTimeENNReal_lt_top rfl

/-- Real-valued jump equation for `hittingTimeFrom` outside `B` on any starting state. -/
theorem hittingTimeFrom_jump_eq {D : Digraph V} {B : Set (Set V)} {M : Set V}
    (huniv : Set.univ ∈ B) (hM : IsStartingState D M) (hMB : M ∉ B) :
    continuousGainProb D M * hittingTimeFrom D B M =
      1 + ∑ w : V, continuousExpandProb D M w * hittingTimeFrom D B (insert w M) := by
  have hB : MeasurableSet B := (Set.toFinite B).countable.measurableSet
  have hfin : hittingTimeENNReal D B M ≠ ⊤ := (hM.hittingTimeENNReal_lt_top huniv).ne
  have hfin_ins : ∀ w : V, hittingTimeENNReal D B (insert w M) ≠ ⊤ :=
    fun w ↦ ((hM.insert w).hittingTimeENNReal_lt_top huniv).ne
  have hpois := (continuousKernel D).meanSetHittingTime_eq_one_add_lintegral hB hMB
  rw [lintegral_continuousKernel] at hpois
  simp_rw [← hittingTimeENNReal_def] at hpois
  have hsum_ne_top : ∑ w : V, ENNReal.ofReal (continuousExpandProb D M w) *
      hittingTimeENNReal D B (insert w M) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun w _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_ins w)
  have hself_ne_top : ENNReal.ofReal (1 - continuousGainProb D M) *
      hittingTimeENNReal D B M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hreal := congrArg ENNReal.toReal hpois
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.add_ne_top.mpr ⟨hself_ne_top, hsum_ne_top⟩),
    ENNReal.toReal_one, ENNReal.toReal_add hself_ne_top hsum_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (continuousGainProb_le_one D M)),
    ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_ins w))] at hreal
  have hsum_eq : ∑ w : V, (ENNReal.ofReal (continuousExpandProb D M w) *
        hittingTimeENNReal D B (insert w M)).toReal =
      ∑ w : V, continuousExpandProb D M w * hittingTimeFrom D B (insert w M) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (continuousExpandProb_nonneg D M w),
      ← hittingTimeFrom_def]
  rw [hsum_eq, ← hittingTimeFrom_def] at hreal
  linarith

/-- Real-valued jump equation for `classicHittingTimeFrom` outside `B` on any starting state. -/
theorem classicHittingTimeFrom_jump_eq {D : Digraph V} {B : Set (Set V)} {M : Set V}
    (huniv : Set.univ ∈ B) (hM : IsStartingState D M) (hMB : M ∉ B) :
    classicGainProb D M * classicHittingTimeFrom D B M =
      1 + ∑ w : V, classicExpandProb D M w * classicHittingTimeFrom D B (insert w M) := by
  have hB : MeasurableSet B := (Set.toFinite B).countable.measurableSet
  have hfin : classicHittingTimeENNReal D B M ≠ ⊤ := (hM.classicHittingTimeENNReal_lt_top huniv).ne
  have hfin_ins : ∀ w : V, classicHittingTimeENNReal D B (insert w M) ≠ ⊤ :=
    fun w ↦ ((hM.insert w).classicHittingTimeENNReal_lt_top huniv).ne
  have hpois := (classicMoranKernel D).meanSetHittingTime_eq_one_add_lintegral hB hMB
  rw [lintegral_classicMoranKernel] at hpois
  simp_rw [← classicHittingTimeENNReal_def] at hpois
  have hsum_ne_top : ∑ w : V, ENNReal.ofReal (classicExpandProb D M w) *
      classicHittingTimeENNReal D B (insert w M) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun w _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_ins w)
  have hself_ne_top : ENNReal.ofReal (1 - classicGainProb D M) *
      classicHittingTimeENNReal D B M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hreal := congrArg ENNReal.toReal hpois
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.add_ne_top.mpr ⟨hself_ne_top, hsum_ne_top⟩),
    ENNReal.toReal_one, ENNReal.toReal_add hself_ne_top hsum_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (classicGainProb_le_one D M)),
    ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_ins w))] at hreal
  have hsum_eq : ∑ w : V, (ENNReal.ofReal (classicExpandProb D M w) *
        classicHittingTimeENNReal D B (insert w M)).toReal =
      ∑ w : V, classicExpandProb D M w * classicHittingTimeFrom D B (insert w M) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (classicExpandProb_nonneg D M w),
      ← classicHittingTimeFrom_def]
  rw [hsum_eq, ← classicHittingTimeFrom_def] at hreal
  linarith

/-- **Expected duration of a single stage under the continuous Moran process**
(Definition 5, `arxiv.tex:L594-597`): from any non-fixated starting state `M`, the expected number
of steps until the mutant count strictly increases equals `1 / P_k = (continuousGainProb D M)⁻¹`. -/
theorem hittingTimeFrom_stage_eq_inv_continuousGainProb {D : Digraph V} {M : Set V}
    (hM : IsStartingState D M) (hne : M ≠ Set.univ) :
    hittingTimeFrom D {Y : Set V | M.ncard < Y.ncard} M = (continuousGainProb D M)⁻¹ := by
  let B : Set (Set V) := {Y : Set V | M.ncard < Y.ncard}
  have huniv : Set.univ ∈ B :=
    Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne) (Set.toFinite Set.univ)
  have hMB : M ∉ B := Nat.lt_irrefl M.ncard
  have hjump := hittingTimeFrom_jump_eq huniv hM hMB
  have hsum0 : ∑ w : V, continuousExpandProb D M w * hittingTimeFrom D B (insert w M) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ M
    · simp [continuousExpandProb_of_mem hw]
    · have hins : insert w M ∈ B := by
        dsimp only [B]
        rw [Set.mem_ofPred_eq, Set.ncard_insert_of_notMem hw (Set.toFinite M)]
        omega
      simp [hittingTimeFrom_eq_zero_of_mem hins]
  rw [hsum0, add_zero] at hjump
  have hpos := hM.continuousGainProb_pos hne
  exact eq_inv_of_mul_eq_one_right hjump

/-- **Expected duration of a single stage under the classic Moran process**
(Definition 5, `arxiv.tex:L594-597`): from any non-fixated starting state `M`, the expected number
of classic Moran steps until the mutant count strictly increases equals
`1 / P_k^L = (classicGainProb D M)⁻¹`. -/
theorem classicHittingTimeFrom_stage_eq_inv_classicGainProb {D : Digraph V} {M : Set V}
    (hM : IsStartingState D M) (hne : M ≠ Set.univ) :
    classicHittingTimeFrom D {Y : Set V | M.ncard < Y.ncard} M = (classicGainProb D M)⁻¹ := by
  let B : Set (Set V) := {Y : Set V | M.ncard < Y.ncard}
  have huniv : Set.univ ∈ B :=
    Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne) (Set.toFinite Set.univ)
  have hMB : M ∉ B := Nat.lt_irrefl M.ncard
  have hjump := classicHittingTimeFrom_jump_eq huniv hM hMB
  have hsum0 : ∑ w : V, classicExpandProb D M w * classicHittingTimeFrom D B (insert w M) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ M
    · simp [classicExpandProb_of_mem hw]
    · have hins : insert w M ∈ B := by
        dsimp only [B]
        rw [Set.mem_ofPred_eq, Set.ncard_insert_of_notMem hw (Set.toFinite M)]
        omega
      simp [classicHittingTimeFrom_eq_zero_of_mem hins]
  rw [hsum0, add_zero] at hjump
  have hpos := hM.classicGainProb_pos hne
  exact eq_inv_of_mul_eq_one_right hjump

end HittingAndJumpEquations

end Papers.arxiv_2410_09476
