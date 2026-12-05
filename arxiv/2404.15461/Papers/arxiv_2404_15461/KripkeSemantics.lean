module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nino Guallart, "Modal Semantics for
   Reasoning with Probability and Uncertainty", arXiv:2404.15461 (v1),
   https://arxiv.org/abs/2404.15461. Original paper copyright (c) 2024 Nino Guallart, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2404_15461.Defs

/-!
# Probabilistic Kripke Semantics of $\mathcal{L}_{PR}$ (`arXiv:2404.15461v1`)

This module formalizes probabilistic Kripke frames, induced probability and belief measures,
carrier-equivalence transport, and Tarskian satisfaction semantics from Sections 2 and 4.1 of Nino
Guallart, *Modal Semantics for Reasoning with Probability and Uncertainty* (`arXiv:2404.15461v1`,
`main.tex`, lines 48–90 and 113–164), under standard Lean axioms:

- Positive-weight accessibility `ProbKripkeFrame.rel` and seriality
  (`ProbKripkeFrame.isSerial_rel`), induced probability and belief measures (`ProbKripkeFrame.prob`,
  `ProbKripkeFrame.bel`), and realization as finitely additive Boolean probability measures and
  Dempster–Shafer belief functions (`ProbKripkeFrame.isFinitelyAdditive_prob`,
  `ProbKripkeFrame.isBooleanProbMeasure_prob`, `ProbKripkeFrame.isBeliefFunction_bel`).
- Tarskian truth sets and satisfaction (`ProbModalFormula.kripkeTruthSet`,
  `ProbModalFormula.KripkeSatisfies`) for all primitive and derived connectives, together with
  invariance under carrier equivalences (`ProbKripkeModel.mapEquiv`).

## Main declarations

- `Papers.arxiv_2404_15461.ProbKripkeFrame.ofMatrix`, `ProbKripkeFrame.rel`,
  `ProbKripkeFrame.isSerial_rel`, `ProbKripkeFrame.prob`, `ProbKripkeFrame.bel`,
  `ProbKripkeFrame.isFinitelyAdditive_prob`, `ProbKripkeFrame.isBooleanProbMeasure_prob`,
  `ProbKripkeFrame.isBeliefFunction_bel`, `ProbKripkeFrame.mapEquiv`: probabilistic Kripke frame
  operations, seriality, Boolean probability/belief bridges, and equivalence transport.
- `Papers.arxiv_2404_15461.ProbKripkeModel.mapEquiv`, `ProbModalFormula.kripkeTruthSet`,
  `ProbModalFormula.KripkeSatisfies`, `ProbModalFormula.kripkeTruthSet_mapEquiv`,
  `ProbModalFormula.kripkeSatisfies_mapEquiv_iff`: model transport and Kripke satisfaction for
  $\mathcal{L}_{PR}$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sect-0}`, Remark `\label{prandbel}`,
  lines 48–90): `ProbKripkeFrame.isFinitelyAdditive_prob`,
  `ProbKripkeFrame.isBooleanProbMeasure_prob`, `ProbKripkeFrame.isBeliefFunction_bel`.
- `main.tex`, Section 4.1 (`\label{subsec:KM}`, Definition
  `\label{prm-k}`, Remark `\label{accessK}`, lines 113–144): `ProbKripkeFrame.ofMatrix`,
  `ProbKripkeFrame.rel`, `ProbKripkeFrame.isSerial_rel`, `ProbKripkeFrame.prob`,
  `ProbKripkeFrame.bel`, `ProbKripkeFrame.prob_eq_prob_inter_succ`.
- `main.tex`, Section 4.1 (lines 146–164):
  `ProbModalFormula.kripkeTruthSet`, `ProbModalFormula.KripkeSatisfies`,
  `ProbModalFormula.kripkeTruthSet_mapEquiv`, `ProbModalFormula.kripkeSatisfies_mapEquiv_iff`.

## Formalization Notes

In `main.tex` line 74 (Section 2, item 3 of the belief function definition, titled
"Superadditivity"), `$=$` is printed where `$\geqslant$` is intended (compare line 292, item 2,
which states the superadditivity inequality with `$\geqslant$`); `MeasureTheory.IsBeliefFunction`
uses the standard superadditivity inequality `$\geqslant$`, under which additive belief functions
coincide with Boolean probability measures.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

open MeasureTheory SetRel

universe u v w w₁ w₂

/-! ### Probabilistic Kripke Frames and Induced Probability/Belief Measures -/

namespace ProbKripkeFrame

section General

variable {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- For every world `w`, the transition weight function `F.μ w` is summable. -/
theorem summable_μ (F : ProbKripkeFrame W) (w : W) : Summable (F.μ w) := by
  by_contra h
  have hzero : ∑' w' : W, F.μ w w' = 0 := tsum_eq_zero_of_not_summable h
  linarith [F.tsum_eq_one w]

/-- For every world `w` and event `X : Set W`, `X.indicator (F.μ w)` is summable. -/
theorem summable_indicator_μ (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    Summable (X.indicator (F.μ w)) :=
  (F.summable_μ w).indicator X

/-- Every transition probability `F.μ w w'` is bounded above by `1`. -/
theorem μ_le_one (F : ProbKripkeFrame W) (w w' : W) : F.μ w w' ≤ 1 :=
  ((F.summable_μ w).le_tsum w' fun u _ ↦ F.nonneg w u).trans_eq (F.tsum_eq_one w)

/-- Every transition probability `F.μ w w'` lies in `Set.Icc 0 1`. -/
theorem μ_mem_Icc (F : ProbKripkeFrame W) (w w' : W) : F.μ w w' ∈ Set.Icc 0 1 :=
  ⟨F.nonneg w w', F.μ_le_one w w'⟩

/-- Constructs a `ProbKripkeFrame` on a `Fintype` world carrier `W` from a nonnegative transition
matrix `μ : W → W → ℝ` whose finite row sums equal `1`. -/
def ofMatrix [Fintype W] (μ : W → W → ℝ) (hnn : ∀ w w' : W, 0 ≤ μ w w')
    (hsum : ∀ w : W, ∑ w' : W, μ w w' = 1) : ProbKripkeFrame W where
  μ := μ
  nonneg := hnn
  tsum_eq_one w := (tsum_fintype (μ w)).trans (hsum w)

/-- Definitional expansion of `ProbKripkeFrame.ofMatrix`. -/
lemma ofMatrix_def [Fintype W] (μ : W → W → ℝ) (hnn : ∀ w w' : W, 0 ≤ μ w w')
    (hsum : ∀ w : W, ∑ w' : W, μ w w' = 1) :
    ofMatrix μ hnn hsum = ⟨μ, hnn, fun w ↦ (tsum_fintype (μ w)).trans (hsum w)⟩ := rfl

@[simp, grind =]
theorem ofMatrix_μ [Fintype W] (μ : W → W → ℝ) (hnn : ∀ w w' : W, 0 ≤ μ w w')
    (hsum : ∀ w : W, ∑ w' : W, μ w w' = 1) : (ofMatrix μ hnn hsum).μ = μ := rfl

/-- On a `Fintype` world carrier `W`, the finite row sum `∑ w' : W, F.μ w w'` equals `1`. -/
@[simp, grind =]
theorem sum_mu_eq_one [Fintype W] (F : ProbKripkeFrame W) (w : W) :
    ∑ w' : W, F.μ w w' = 1 :=
  (tsum_fintype (F.μ w)).symm.trans (F.tsum_eq_one w)

/-- Induced accessibility relation `{(w, w') | 0 < F.μ w w'}` of positive-probability transitions.
-/
def rel (F : ProbKripkeFrame W) : SetRel W W :=
  {p : W × W | 0 < F.μ p.1 p.2}

/-- Definitional expansion of `ProbKripkeFrame.rel`. -/
lemma rel_def (F : ProbKripkeFrame W) : F.rel = {p : W × W | 0 < F.μ p.1 p.2} := rfl

@[simp, grind =]
theorem mem_rel_iff {F : ProbKripkeFrame W} {w w' : W} :
    (w, w') ∈ F.rel ↔ 0 < F.μ w w' := Iff.rfl

/-- A pair `(w, w')` is not in `F.rel` if and only if `F.μ w w' = 0`. -/
theorem notMem_rel_iff {F : ProbKripkeFrame W} {w w' : W} :
    (w, w') ∉ F.rel ↔ F.μ w w' = 0 := by
  rw [mem_rel_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h (F.nonneg w w'), fun h ↦ h.le⟩

/-- A world `w'` belongs to the `F.rel`-successor set of `w` if and only if `0 < F.μ w w'`. -/
theorem mem_succ_rel_iff {F : ProbKripkeFrame W} {w w' : W} :
    w' ∈ F.rel.succ w ↔ 0 < F.μ w w' := Iff.rfl

/-- The induced accessibility relation `F.rel` of any `ProbKripkeFrame` is serial: for every world
`w`, there exists at least one world `w'` with `0 < F.μ w w'`. -/
theorem isSerial_rel (F : ProbKripkeFrame W) : F.rel.IsSerial := by
  intro w
  by_contra h
  push Not at h
  have hzero : ∀ w' : W, F.μ w w' = 0 := fun w' ↦ notMem_rel_iff.mp (h w')
  have hsum : ∑' w' : W, F.μ w w' = 0 := by simp [hzero]
  linarith [F.tsum_eq_one w]

/-- Probability measure `pr(w, X) = ∑' w' : W, X.indicator (F.μ w) w'` of an event `X ⊆ W` at world
`w` in a probabilistic Kripke frame `F`. -/
noncomputable def prob (F : ProbKripkeFrame W) (w : W) (X : Set W) : ℝ :=
  ∑' w' : W, X.indicator (F.μ w) w'

/-- Definitional expansion of `ProbKripkeFrame.prob`. -/
lemma prob_def (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.prob w X = ∑' w' : W, X.indicator (F.μ w) w' := rfl

/-- Belief measure `bel(w, X)` of an event `X ⊆ W` at world `w` in a probabilistic Kripke frame
`F`, coinciding with `F.prob w X`. -/
noncomputable def bel (F : ProbKripkeFrame W) (w : W) (X : Set W) : ℝ :=
  F.prob w X

/-- Definitional expansion of `ProbKripkeFrame.bel`. -/
lemma bel_def (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.bel w X = F.prob w X := rfl

@[simp, grind =]
theorem bel_eq_prob (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.bel w X = F.prob w X := rfl

@[simp, grind =]
theorem prob_empty (F : ProbKripkeFrame W) (w : W) : F.prob w ∅ = 0 := by
  simp [prob_def]

@[simp, grind =]
theorem prob_univ (F : ProbKripkeFrame W) (w : W) : F.prob w Set.univ = 1 := by
  simpa [prob_def] using F.tsum_eq_one w

@[simp, grind =]
theorem prob_singleton (F : ProbKripkeFrame W) (w w' : W) : F.prob w {w'} = F.μ w w' := by
  rw [prob_def, tsum_eq_single w']
  · simp
  · intro u hu
    exact Set.indicator_of_notMem (by simpa using hu) (F.μ w)

/-- On a `Fintype` world carrier `W`, `F.prob w X` equals the finite sum
`∑ w' : W, X.indicator (F.μ w) w'`. -/
theorem prob_eq_sum_indicator [Fintype W] (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.prob w X = ∑ w' : W, X.indicator (F.μ w) w' :=
  tsum_fintype _

/-- Restricting an event `X` to the accessible successor set `F.rel.succ w` leaves `F.prob w X`
unchanged, since non-accessible worlds carry weight `0`. -/
theorem prob_eq_prob_inter_succ (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.prob w X = F.prob w (X ∩ F.rel.succ w) := by
  rw [prob_def, prob_def]
  congr 1
  ext w'
  by_cases hw' : w' ∈ X
  · by_cases hrel : (w, w') ∈ F.rel
    · have hmem : w' ∈ X ∩ F.rel.succ w := ⟨hw', hrel⟩
      rw [Set.indicator_of_mem hw', Set.indicator_of_mem hmem]
    · have hnot : w' ∉ X ∩ F.rel.succ w := fun h ↦ hrel h.2
      rw [Set.indicator_of_mem hw', Set.indicator_of_notMem hnot, notMem_rel_iff.mp hrel]
  · have hnot : w' ∉ X ∩ F.rel.succ w := fun h ↦ hw' h.1
    rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hnot]

/-- At every world `w`, `F.prob w` is nonnegative on all events `X ⊆ W`. -/
theorem prob_nonneg (F : ProbKripkeFrame W) (w : W) (X : Set W) : 0 ≤ F.prob w X := by
  rw [prob_def]
  refine tsum_nonneg fun w' ↦ ?_
  by_cases hw' : w' ∈ X
  · rw [Set.indicator_of_mem hw']
    exact F.nonneg w w'
  · rw [Set.indicator_of_notMem hw']

/-- At every world `w`, `F.prob w : Set W → ℝ` is finitely additive on the power-set Boolean
algebra `Set W`. -/
theorem isFinitelyAdditive_prob (F : ProbKripkeFrame W) (w : W) :
    IsFinitelyAdditive (F.prob w) := by
  refine ⟨F.prob_empty w, fun A B hAB ↦ ?_⟩
  change F.prob w (A ∪ B) = F.prob w A + F.prob w B
  rw [prob_def, prob_def, prob_def,
    ← (F.summable_indicator_μ w A).tsum_add (F.summable_indicator_μ w B)]
  congr 1
  exact Set.indicator_union_of_disjoint hAB (F.μ w)

/-- At every world `w`, `F.prob w : Set W → ℝ` is a finitely additive Boolean probability measure.
-/
theorem isBooleanProbMeasure_prob (F : ProbKripkeFrame W) (w : W) :
    IsBooleanProbMeasure (F.prob w) :=
  ⟨F.prob_nonneg w, F.prob_univ w, F.isFinitelyAdditive_prob w⟩

/-- At every world `w`, `F.bel w : Set W → ℝ` is a Dempster–Shafer belief function. -/
theorem isBeliefFunction_bel (F : ProbKripkeFrame W) (w : W) :
    IsBeliefFunction (F.bel w) := by
  change IsBeliefFunction (F.prob w)
  exact (isBooleanProbMeasure_iff_isBeliefFunction_and_isFinitelyAdditive.mp
    (F.isBooleanProbMeasure_prob w)).1

/-- At every world `w`, `F.prob w X ≤ 1` for all `X ⊆ W`. -/
theorem prob_le_one (F : ProbKripkeFrame W) (w : W) (X : Set W) : F.prob w X ≤ 1 :=
  (F.isBooleanProbMeasure_prob w).apply_le_one X

/-- Complement probability identity `F.prob w X + F.prob w Xᶜ = 1`. -/
theorem prob_add_prob_compl (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.prob w X + F.prob w Xᶜ = 1 :=
  (F.isBooleanProbMeasure_prob w).add_compl_eq_one X

/-- Complement probability formula `F.prob w Xᶜ = 1 - F.prob w X`. -/
theorem prob_compl (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.prob w Xᶜ = 1 - F.prob w X := by
  linarith [F.prob_add_prob_compl w X]

/-- Transports a `ProbKripkeFrame` across an equivalence `e : W₁ ≃ W₂` of world carriers. -/
def mapEquiv (e : W₁ ≃ W₂) (F : ProbKripkeFrame W₁) : ProbKripkeFrame W₂ where
  μ w w' := F.μ (e.symm w) (e.symm w')
  nonneg w w' := F.nonneg (e.symm w) (e.symm w')
  tsum_eq_one w := (e.symm.tsum_eq (F.μ (e.symm w))).trans (F.tsum_eq_one (e.symm w))

/-- Definitional expansion of `ProbKripkeFrame.mapEquiv`. -/
lemma mapEquiv_def (e : W₁ ≃ W₂) (F : ProbKripkeFrame W₁) :
    F.mapEquiv e =
      ⟨fun w w' ↦ F.μ (e.symm w) (e.symm w'),
        fun w w' ↦ F.nonneg (e.symm w) (e.symm w'),
        fun w ↦ (e.symm.tsum_eq (F.μ (e.symm w))).trans (F.tsum_eq_one (e.symm w))⟩ := rfl

@[simp, grind =]
theorem mapEquiv_μ (e : W₁ ≃ W₂) (F : ProbKripkeFrame W₁) (w w' : W₂) :
    (F.mapEquiv e).μ w w' = F.μ (e.symm w) (e.symm w') := rfl

/-- Accessibility under `F.mapEquiv e` pulls back along `e : W₁ ≃ W₂`. -/
@[grind =]
theorem mem_rel_mapEquiv_iff {e : W₁ ≃ W₂} {F : ProbKripkeFrame W₁} {w w' : W₂} :
    (w, w') ∈ (F.mapEquiv e).rel ↔ (e.symm w, e.symm w') ∈ F.rel := Iff.rfl

/-- Probability under `F.mapEquiv e` pulls back along `e : W₁ ≃ W₂`. -/
@[simp, grind =]
theorem prob_mapEquiv (e : W₁ ≃ W₂) (F : ProbKripkeFrame W₁) (w : W₂) (X : Set W₂) :
    (F.mapEquiv e).prob w X = F.prob (e.symm w) (e ⁻¹' X) := by
  rw [prob_def, prob_def, ← e.tsum_eq]
  congr 1
  ext u
  by_cases hu : e u ∈ X
  · have hu' : u ∈ e ⁻¹' X := hu
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', mapEquiv_μ, e.symm_apply_apply]
  · have hu' : u ∉ e ⁻¹' X := hu
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']

end General

end ProbKripkeFrame

/-! ### Probabilistic Kripke Models and Interpretation of $\mathcal{L}_{PR}$ -/

namespace ProbKripkeModel

variable {At : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Transports a `ProbKripkeModel` across an equivalence `e : W₁ ≃ W₂` of world carriers. -/
def mapEquiv (e : W₁ ≃ W₂) (M : ProbKripkeModel At W₁) : ProbKripkeModel At W₂ where
  frame := M.frame.mapEquiv e
  val p := e.symm ⁻¹' M.val p

/-- Definitional expansion of `ProbKripkeModel.mapEquiv`. -/
lemma mapEquiv_def (e : W₁ ≃ W₂) (M : ProbKripkeModel At W₁) :
    M.mapEquiv e = ⟨M.frame.mapEquiv e, fun p ↦ e.symm ⁻¹' M.val p⟩ := rfl

@[simp, grind =]
theorem mapEquiv_frame (e : W₁ ≃ W₂) (M : ProbKripkeModel At W₁) :
    (M.mapEquiv e).frame = M.frame.mapEquiv e := rfl

@[simp, grind =]
theorem mapEquiv_val (e : W₁ ≃ W₂) (M : ProbKripkeModel At W₁) (p : At) :
    (M.mapEquiv e).val p = e.symm ⁻¹' M.val p := rfl

end ProbKripkeModel

namespace ProbModalFormula

section KripkeSemantics

variable {At : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- The truth set $\llbracket \varphi \rrbracket_M \subseteq W$ of worlds satisfying `φ` in a
probabilistic Kripke model `M`. -/
noncomputable def kripkeTruthSet (M : ProbKripkeModel At W) : ProbModalFormula At → Set W
  | .atom p => M.val p
  | .neg φ => (kripkeTruthSet M φ)ᶜ
  | .or φ ψ => kripkeTruthSet M φ ∪ kripkeTruthSet M ψ
  | .probGe α φ => {w : W | α.toReal ≤ M.frame.prob w (kripkeTruthSet M φ)}
  | .belGe α φ => {w : W | α.toReal ≤ M.frame.bel w (kripkeTruthSet M φ)}

/-- Structural match expansion of `ProbModalFormula.kripkeTruthSet`. -/
lemma kripkeTruthSet_def (M : ProbKripkeModel At W) (φ : ProbModalFormula At) :
    φ.kripkeTruthSet M = match φ with
      | .atom p => M.val p
      | .neg ψ => (ψ.kripkeTruthSet M)ᶜ
      | .or ψ χ => ψ.kripkeTruthSet M ∪ χ.kripkeTruthSet M
      | .probGe α ψ => {w : W | α.toReal ≤ M.frame.prob w (ψ.kripkeTruthSet M)}
      | .belGe α ψ => {w : W | α.toReal ≤ M.frame.bel w (ψ.kripkeTruthSet M)} := by
  cases φ <;> rfl

/-- Pointed satisfaction relation $M, w \models_K \varphi$ in a probabilistic Kripke model `M`. -/
def KripkeSatisfies (M : ProbKripkeModel At W) (w : W) (φ : ProbModalFormula At) : Prop :=
  w ∈ φ.kripkeTruthSet M

/-- Definitional expansion of `ProbModalFormula.KripkeSatisfies`. -/
lemma kripkeSatisfies_def (M : ProbKripkeModel At W) (w : W) (φ : ProbModalFormula At) :
    φ.KripkeSatisfies M w = (w ∈ φ.kripkeTruthSet M) := rfl

/-- Unfolding characterization of `ProbModalFormula.KripkeSatisfies` via membership in
`ProbModalFormula.kripkeTruthSet`. -/
theorem kripkeSatisfies_iff {M : ProbKripkeModel At W} {w : W} {φ : ProbModalFormula At} :
    φ.KripkeSatisfies M w ↔ w ∈ φ.kripkeTruthSet M := Iff.rfl

@[simp, grind =] theorem kripkeTruthSet_atom (M : ProbKripkeModel At W) (p : At) :
    (atom p).kripkeTruthSet M = M.val p := rfl

@[simp, grind =] theorem kripkeTruthSet_neg (M : ProbKripkeModel At W) (φ : ProbModalFormula At) :
    φ.neg.kripkeTruthSet M = (φ.kripkeTruthSet M)ᶜ := rfl

@[simp, grind =] theorem kripkeTruthSet_or (M : ProbKripkeModel At W)
    (φ ψ : ProbModalFormula At) :
    (φ.or ψ).kripkeTruthSet M = φ.kripkeTruthSet M ∪ ψ.kripkeTruthSet M := rfl

@[simp, grind =] theorem kripkeTruthSet_probGe (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probGe α φ).kripkeTruthSet M = {w : W | α.toReal ≤ M.frame.prob w (φ.kripkeTruthSet M)} := rfl

@[simp, grind =] theorem kripkeTruthSet_belGe (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belGe α φ).kripkeTruthSet M = {w : W | α.toReal ≤ M.frame.bel w (φ.kripkeTruthSet M)} := rfl

@[simp, grind =] theorem kripkeTruthSet_and (M : ProbKripkeModel At W)
    (φ ψ : ProbModalFormula At) :
    (φ.and ψ).kripkeTruthSet M = φ.kripkeTruthSet M ∩ ψ.kripkeTruthSet M := by
  ext w; simp [and_def]

@[simp, grind =] theorem kripkeTruthSet_imp (M : ProbKripkeModel At W)
    (φ ψ : ProbModalFormula At) :
    (φ.imp ψ).kripkeTruthSet M = (φ.kripkeTruthSet M)ᶜ ∪ ψ.kripkeTruthSet M := rfl

@[simp, grind =] theorem kripkeTruthSet_iff (M : ProbKripkeModel At W)
    (φ ψ : ProbModalFormula At) :
    (φ.iff ψ).kripkeTruthSet M =
      ((φ.kripkeTruthSet M)ᶜ ∪ ψ.kripkeTruthSet M) ∩
        ((ψ.kripkeTruthSet M)ᶜ ∪ φ.kripkeTruthSet M) := by
  simp [iff_def, imp_def]

@[simp, grind =] theorem kripkeTruthSet_top (M : ProbKripkeModel At W) (p : At) :
    (top p).kripkeTruthSet M = Set.univ := Set.union_compl_self _

@[simp, grind =] theorem kripkeTruthSet_bot (M : ProbKripkeModel At W) (p : At) :
    (bot p).kripkeTruthSet M = ∅ := by simp [bot_def]

@[simp, grind =] theorem kripkeTruthSet_probLe (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probLe α φ).kripkeTruthSet M = {w : W | M.frame.prob w (φ.kripkeTruthSet M) ≤ α.toReal} := by
  ext w
  simp only [probLe_def, kripkeTruthSet_probGe, kripkeTruthSet_neg, UnitRat.toReal_symm,
    M.frame.prob_compl, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

@[simp, grind =] theorem kripkeTruthSet_probEq (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probEq α φ).kripkeTruthSet M = {w : W | M.frame.prob w (φ.kripkeTruthSet M) = α.toReal} := by
  ext w
  simp only [probEq_def, kripkeTruthSet_and, kripkeTruthSet_probGe, kripkeTruthSet_probLe,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

@[simp, grind =] theorem kripkeTruthSet_probLt (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probLt α φ).kripkeTruthSet M = {w : W | M.frame.prob w (φ.kripkeTruthSet M) < α.toReal} := by
  ext w; simp [probLt_def]

@[simp, grind =] theorem kripkeTruthSet_probGt (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (probGt α φ).kripkeTruthSet M = {w : W | α.toReal < M.frame.prob w (φ.kripkeTruthSet M)} := by
  ext w
  simp only [probGt_def, kripkeTruthSet_neg, kripkeTruthSet_probGe, UnitRat.toReal_symm,
    M.frame.prob_compl, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  constructor <;> intro h <;> linarith

@[simp, grind =] theorem kripkeTruthSet_belLe (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belLe α φ).kripkeTruthSet M = {w : W | M.frame.bel w (φ.kripkeTruthSet M) ≤ α.toReal} := by
  ext w
  simp only [belLe_def, kripkeTruthSet_belGe, kripkeTruthSet_neg, UnitRat.toReal_symm,
    ProbKripkeFrame.bel_eq_prob, M.frame.prob_compl, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

@[simp, grind =] theorem kripkeTruthSet_belEq (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belEq α φ).kripkeTruthSet M = {w : W | M.frame.bel w (φ.kripkeTruthSet M) = α.toReal} := by
  ext w
  simp only [belEq_def, kripkeTruthSet_and, kripkeTruthSet_belGe, kripkeTruthSet_belLe,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

@[simp, grind =] theorem kripkeTruthSet_belLt (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belLt α φ).kripkeTruthSet M = {w : W | M.frame.bel w (φ.kripkeTruthSet M) < α.toReal} := by
  ext w; simp [belLt_def]

@[simp, grind =] theorem kripkeTruthSet_belGt (M : ProbKripkeModel At W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    (belGt α φ).kripkeTruthSet M = {w : W | α.toReal < M.frame.bel w (φ.kripkeTruthSet M)} := by
  ext w
  simp only [belGt_def, kripkeTruthSet_neg, kripkeTruthSet_belGe, UnitRat.toReal_symm,
    ProbKripkeFrame.bel_eq_prob, M.frame.prob_compl, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  constructor <;> intro h <;> linarith

@[simp, grind =] theorem kripkeSatisfies_atom {M : ProbKripkeModel At W} {w : W} {p : At} :
    (atom p).KripkeSatisfies M w ↔ w ∈ M.val p := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_neg {M : ProbKripkeModel At W} {w : W}
    {φ : ProbModalFormula At} :
    φ.neg.KripkeSatisfies M w ↔ ¬ φ.KripkeSatisfies M w := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_or {M : ProbKripkeModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.or ψ).KripkeSatisfies M w ↔ φ.KripkeSatisfies M w ∨ ψ.KripkeSatisfies M w := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_probGe {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probGe α φ).KripkeSatisfies M w ↔ α.toReal ≤ M.frame.prob w (φ.kripkeTruthSet M) := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_belGe {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belGe α φ).KripkeSatisfies M w ↔ α.toReal ≤ M.frame.bel w (φ.kripkeTruthSet M) := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_and {M : ProbKripkeModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.and ψ).KripkeSatisfies M w ↔ φ.KripkeSatisfies M w ∧ ψ.KripkeSatisfies M w := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_imp {M : ProbKripkeModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.imp ψ).KripkeSatisfies M w ↔ (φ.KripkeSatisfies M w → ψ.KripkeSatisfies M w) := by
  classical simp [imp_def, imp_iff_not_or]

@[simp, grind =] theorem kripkeSatisfies_iff_iff {M : ProbKripkeModel At W} {w : W}
    {φ ψ : ProbModalFormula At} :
    (φ.iff ψ).KripkeSatisfies M w ↔ (φ.KripkeSatisfies M w ↔ ψ.KripkeSatisfies M w) := by
  rw [iff_def, kripkeSatisfies_and, kripkeSatisfies_imp, kripkeSatisfies_imp,
    ← iff_iff_implies_and_implies]

@[simp] theorem kripkeSatisfies_top (M : ProbKripkeModel At W) (w : W) (p : At) :
    (top p).KripkeSatisfies M w := by simp [kripkeSatisfies_iff]

@[simp] theorem kripkeSatisfies_bot (M : ProbKripkeModel At W) (w : W) (p : At) :
    ¬ (bot p).KripkeSatisfies M w := by simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_probLe {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probLe α φ).KripkeSatisfies M w ↔ M.frame.prob w (φ.kripkeTruthSet M) ≤ α.toReal := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_probEq {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probEq α φ).KripkeSatisfies M w ↔ M.frame.prob w (φ.kripkeTruthSet M) = α.toReal := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_probLt {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probLt α φ).KripkeSatisfies M w ↔ M.frame.prob w (φ.kripkeTruthSet M) < α.toReal := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_probGt {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (probGt α φ).KripkeSatisfies M w ↔ α.toReal < M.frame.prob w (φ.kripkeTruthSet M) := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_belLe {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belLe α φ).KripkeSatisfies M w ↔ M.frame.bel w (φ.kripkeTruthSet M) ≤ α.toReal := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_belEq {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belEq α φ).KripkeSatisfies M w ↔ M.frame.bel w (φ.kripkeTruthSet M) = α.toReal := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_belLt {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belLt α φ).KripkeSatisfies M w ↔ M.frame.bel w (φ.kripkeTruthSet M) < α.toReal := by
  simp [kripkeSatisfies_iff]

@[simp, grind =] theorem kripkeSatisfies_belGt {M : ProbKripkeModel At W} {w : W} {α : UnitRat}
    {φ : ProbModalFormula At} :
    (belGt α φ).KripkeSatisfies M w ↔ α.toReal < M.frame.bel w (φ.kripkeTruthSet M) := by
  simp [kripkeSatisfies_iff]

/-- Truth sets commute with carrier equivalences `e : W₁ ≃ W₂` via preimage along `e.symm`. -/
@[simp, grind =] theorem kripkeTruthSet_mapEquiv (e : W₁ ≃ W₂) (M : ProbKripkeModel At W₁)
    (φ : ProbModalFormula At) :
    φ.kripkeTruthSet (M.mapEquiv e) = e.symm ⁻¹' φ.kripkeTruthSet M := by
  induction φ with
  | atom p => rfl
  | neg φ ih => simp [ih]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | probGe α φ ih =>
    ext w
    have hpre : e ⁻¹' (e.symm ⁻¹' φ.kripkeTruthSet M) = φ.kripkeTruthSet M := by ext u; simp
    simp [ih, hpre]
  | belGe α φ ih =>
    ext w
    have hpre : e ⁻¹' (e.symm ⁻¹' φ.kripkeTruthSet M) = φ.kripkeTruthSet M := by ext u; simp
    simp [ih, hpre]

/-- Satisfaction in `M.mapEquiv e` at `w : W₂` coincides with satisfaction in `M` at `e.symm w`. -/
@[simp, grind =] theorem kripkeSatisfies_mapEquiv_iff {e : W₁ ≃ W₂} {M : ProbKripkeModel At W₁}
    {w : W₂} {φ : ProbModalFormula At} :
    φ.KripkeSatisfies (M.mapEquiv e) w ↔ φ.KripkeSatisfies M (e.symm w) := by
  simp [kripkeSatisfies_iff]

end KripkeSemantics

end ProbModalFormula

end Papers.arxiv_2404_15461
