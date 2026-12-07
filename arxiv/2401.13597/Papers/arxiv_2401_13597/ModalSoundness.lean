module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v2),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ModalCompleteness
public import Mathlib.Tactic.TFAE

import Mathlib.Tactic.Push

/-!
# Modal Base-Extension Soundness and Main Equivalence Theorem

Formalization of Section 5 soundness and the main three-way equivalence
theorem for the normal modal logics `K`, `KT`, `K4`, and `S4` under
standard Lean axioms, following Eckhardt and Pym, *Base-extension Semantics for Modal Logic*
(`arXiv:2401.13597v2`).

Given a finite Kripke countermodel over an infinite atom language `[Infinite At]`, fresh atoms
`q w` distinguish all worlds in `soundnessModel'`, induce maximally-consistent world bases
`worldBase` via `worldSeedBase`, generate a `γ`-modal relation `SoundnessRel` satisfying the Truth
Lemma `modalValidAt_soundnessRel_iff`, and combine with finite filtration reduction from
`KripkeHilbert.lean` and completeness from `ModalCompleteness.lean` to prove the three-way
equivalence of modal base-extension validity, Kripke validity, and modal Hilbert provability.

## Main declarations

- `Papers.arxiv_2401_13597.soundnessModel'`,
  `Papers.arxiv_2401_13597.satisfies_soundnessModel'_iff`,
  `Papers.arxiv_2401_13597.exists_fresh_inj_of_infinite`: distinct-valuation model separation
  over fresh atoms in an infinite atom type.
- `Papers.arxiv_2401_13597.worldSeedBase`, `Papers.arxiv_2401_13597.worldBase`,
  `Papers.arxiv_2401_13597.mem_baseClosure_worldBase_iff`,
  `Papers.arxiv_2401_13597.worldBase_injective`: world seed bases and maximally-consistent
  world bases representing `soundnessModel'`.
- `Papers.arxiv_2401_13597.SoundnessRel`,
  `Papers.arxiv_2401_13597.isModalRelation_soundnessRel`,
  `Papers.arxiv_2401_13597.isGammaModalRelation_soundnessRel`: inductive `γ`-modal relation on
  bases extending the Kripke accessibility relation.
- `Papers.arxiv_2401_13597.modalValidAt_soundnessRel_iff`,
  `Papers.arxiv_2401_13597.ModalBESValid.kripkeValid_of_finite`,
  `Papers.arxiv_2401_13597.ModalBESValid.kripkeValidUniv`,
  `Papers.arxiv_2401_13597.ModalBESValid.kripkeValid`: Truth Lemma and soundness of modal
  base-extension semantics with respect to Kripke semantics.
- `Papers.arxiv_2401_13597.modal_tfae_of_mem_supported`,
  `Papers.arxiv_2401_13597.modal_tfae_univ_of_mem_supported`,
  `Papers.arxiv_2401_13597.modal_kripkeFormula_tfae_of_mem_supported`,
  `Papers.arxiv_2401_13597.modalBESValid_iff_kripkeValid`,
  `Papers.arxiv_2401_13597.modalBESValid_iff_modalTheorem`,
  `Papers.arxiv_2401_13597.not_modalBESValid_systemK4_axT`: three-way equivalence theorem for
  `K`, `KT`, `K4`, and `S4` and axiom-separation non-vacuity check.

## Source correspondence

Corresponds to `modalPTS.tex` (`arXiv:2401.13597v2`):

- Section 5 (`\label{sec:Completeness}`, lines 747–760): `modal_tfae_of_mem_supported`,
  `modal_tfae_univ_of_mem_supported`, `modal_kripkeFormula_tfae_of_mem_supported`,
  `modalBESValid_iff_kripkeValid`, `modalBESValid_iff_modalTheorem`.
- Section 5 (`\label{Soundness}`, lines 931–1053):
  - Step 1 (line 956): `soundnessModel'`, `mem_soundnessModel'_val_q`,
    `mem_soundnessModel'_val_of_not_range`, `satisfies_soundnessModel'_iff`,
    `exists_fresh_inj_of_infinite`.
  - Step 2 (lines 960–970): `worldSeedBase`, `isClosedUnder_worldSeedBase`,
    `q_notMem_baseClosure_worldSeedBase`, `worldBase`, `mem_baseClosure_worldBase_iff`,
    `worldBase_injective`.
  - Step 3 (lines 979–995): `SoundnessRel`.
  - Step 4 (lines 1007–1024): `soundnessRel_isConsistent_iff`, `isModalRelation_soundnessRel`,
    `isGammaFrame_soundnessRel`, `isGammaModalRelation_soundnessRel`.
  - Steps 5–6 (lines 1025–1053): `exists_rel_eq_worldBase_of_soundnessRel`,
    `exists_rel_isUniqueMaxSuperset_of_soundnessRel`, `modalValidAt_soundnessRel_iff`,
    `ModalBESValid.kripkeValid_of_finite`, `ModalBESValid.kripkeValidUniv`,
    `ModalBESValid.kripkeValid`.

## Formalization Notes

None beyond the repaired modal-relation conditions in `Papers/arxiv_2401_13597/ModalBES.lean`
(for arbitrary world universes `Type v`, `ModalBESValid.kripkeValidUniv` reduces to `Fin n`
countermodels via `exists_fin_countermodel_of_not_kripkeValidUniv`).
-/

public section

universe u w

namespace Papers.arxiv_2401_13597

/-! ### Step 1: Distinct-Valuation Model Separation over Fresh Atoms -/

/-- Countermodel modification separating all worlds by valuation: each fresh atom `q v` is set
true at every world except `v`, while all other atoms retain their valuation from `M`. -/
noncomputable def soundnessModel' {At : Type u} {W : Type w} (M : KripkeModel At W)
    (q : W → At) : KripkeModel At W where
  rel := M.rel
  val p := by
    classical
    exact if ∃ v : W, q v = p then {u : W | q u ≠ p} else M.val p

/-- Definitional expansion of `soundnessModel'`. -/
lemma soundnessModel'_def {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At) :
    soundnessModel' M q =
      { rel := M.rel
        val := fun p ↦ by
          classical
          exact if ∃ v : W, q v = p then {u : W | q u ≠ p} else M.val p } := by
  rfl

/-- The accessibility relation of `soundnessModel' M q` coincides with `M.rel`. -/
@[simp, grind =]
theorem soundnessModel'_rel {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At) :
    (soundnessModel' M q).rel = M.rel := by
  rfl

/-- Pointwise characterization of the valuation of `soundnessModel' M q`. -/
theorem mem_soundnessModel'_val_iff {At : Type u} {W : Type w} (M : KripkeModel At W)
    (q : W → At) (p : At) (u : W) :
    u ∈ (soundnessModel' M q).val p ↔
      (∃ v : W, q v = p) ∧ q u ≠ p ∨ (∀ v : W, q v ≠ p) ∧ u ∈ M.val p := by
  classical
  change u ∈ (if ∃ v : W, q v = p then {u : W | q u ≠ p} else M.val p) ↔ _
  split_ifs with h
  · simp [h]
  · push Not at h
    simp [h]

/-- At any fresh atom `q v`, `soundnessModel' M q` validates `q v` at `u` iff `u ≠ v`. -/
theorem mem_soundnessModel'_val_q {At : Type u} {W : Type w} (M : KripkeModel At W)
    {q : W → At} (hq : Function.Injective q) {u v : W} :
    u ∈ (soundnessModel' M q).val (q v) ↔ u ≠ v := by
  rw [mem_soundnessModel'_val_iff]
  constructor
  · rintro (⟨_, hne⟩ | ⟨hnot, _⟩)
    · exact hq.ne_iff.mp hne
    · exact False.elim (hnot v rfl)
  · intro huv
    exact Or.inl ⟨⟨v, rfl⟩, hq.ne huv⟩

/-- On every atom `p` outside the range of `q`, `soundnessModel' M q` agrees with `M`. -/
theorem mem_soundnessModel'_val_of_not_range {At : Type u} {W : Type w} (M : KripkeModel At W)
    {q : W → At} {p : At} (hp : ∀ v : W, q v ≠ p) (u : W) :
    u ∈ (soundnessModel' M q).val p ↔ u ∈ M.val p := by
  rw [mem_soundnessModel'_val_iff]
  constructor
  · rintro (⟨⟨v, hv⟩, _⟩ | ⟨_, h⟩)
    · exact False.elim (hp v hv)
    · exact h
  · intro h
    exact Or.inr ⟨hp, h⟩

/-- Satisfaction of any formula `φ` in which no `q v` occurs agrees between `soundnessModel' M q`
and `M` at every world `u`. -/
theorem satisfies_soundnessModel'_iff {At : Type u} {W : Type w} (M : KripkeModel At W)
    {q : W → At} {φ : UnimodalFormula At} (hfresh : ∀ v : W, ¬ OccursIn (q v) φ) (u : W) :
    UnimodalFormula.satisfies (soundnessModel' M q).rel (soundnessModel' M q).val u φ ↔
      UnimodalFormula.satisfies M.rel M.val u φ := by
  rw [soundnessModel'_rel]
  refine satisfies_congr_occursIn_iff (fun p hp x ↦ ?_) u
  refine mem_soundnessModel'_val_of_not_range M (fun v hv ↦ ?_) x
  exact hfresh v (hv ▸ hp)

/-- Over any infinite atom language `[Infinite At]`, every `n : ℕ` and formula `φ` admit an
injective family `q : Fin n → At` of atoms not occurring in `φ`. -/
theorem exists_fresh_inj_of_infinite {At : Type u} [Infinite At] (n : ℕ)
    (φ : UnimodalFormula At) :
    ∃ q : Fin n → At, Function.Injective q ∧ ∀ i : Fin n, ¬ OccursIn (q i) φ := by
  have hinf : {a : At | ¬ OccursIn a φ}.Infinite := infinite_setOf_not_occursIn φ
  have _ : Infinite {a : At // ¬ OccursIn a φ} := hinf.to_subtype
  let f : ℕ ↪ {a : At // ¬ OccursIn a φ} := Infinite.natEmbedding _
  refine ⟨fun i ↦ (f i.1).1, fun i j hij ↦ ?_, fun i ↦ (f i.1).2⟩
  exact Fin.val_injective (f.injective (Subtype.ext hij))

/-! ### Step 2: World Seed Bases and Maximally-Consistent World Bases -/

/-- Seed base $\mathscr{A}_w$ associated to a world `w : W` in a Kripke model `M'` with fresh
atom map `q : W → At`. -/
def worldSeedBase {At : Type u} {W : Type w} (M' : KripkeModel At W) (q : W → At) (w : W) :
    Base At :=
  {r : BaseRule At |
    (∃ p : At, w ∈ M'.val p ∧ r = BaseRule.ofAxiom p) ∨
    (∃ v : W, v ≠ w ∧ r = BaseRule.ofAxiom (q v)) ∨
    (∃ p : At, w ∉ M'.val p ∧ r = BaseRule.ofSingle p (q w)) ∨
    (∃ p : At, w ∉ M'.val p ∧ r = BaseRule.ofSingle (q w) p)}

/-- Definitional expansion of `worldSeedBase`. -/
lemma worldSeedBase_def {At : Type u} {W : Type w} (M' : KripkeModel At W) (q : W → At)
    (w : W) :
    worldSeedBase M' q w =
      {r : BaseRule At |
        (∃ p : At, w ∈ M'.val p ∧ r = BaseRule.ofAxiom p) ∨
        (∃ v : W, v ≠ w ∧ r = BaseRule.ofAxiom (q v)) ∨
        (∃ p : At, w ∉ M'.val p ∧ r = BaseRule.ofSingle p (q w)) ∨
        (∃ p : At, w ∉ M'.val p ∧ r = BaseRule.ofSingle (q w) p)} := by
  rfl

/-- Membership characterization for `worldSeedBase M' q w`. -/
@[simp, grind =]
theorem mem_worldSeedBase_iff {At : Type u} {W : Type w} {M' : KripkeModel At W}
    {q : W → At} {w : W} {r : BaseRule At} :
    r ∈ worldSeedBase M' q w ↔
      (∃ p : At, w ∈ M'.val p ∧ r = BaseRule.ofAxiom p) ∨
      (∃ v : W, v ≠ w ∧ r = BaseRule.ofAxiom (q v)) ∨
      (∃ p : At, w ∉ M'.val p ∧ r = BaseRule.ofSingle p (q w)) ∨
      (∃ p : At, w ∉ M'.val p ∧ r = BaseRule.ofSingle (q w) p) := by
  rfl

/-- The set of atoms satisfied at `w` in `M'` is closed under `worldSeedBase M' q w` whenever
`w ∈ M'.val (q v)` for all `v ≠ w` and `w ∉ M'.val (q w)`. -/
theorem isClosedUnder_worldSeedBase {At : Type u} {W : Type w} {M' : KripkeModel At W}
    {q : W → At} {w : W} (hother : ∀ v : W, v ≠ w → w ∈ M'.val (q v))
    (hnot : w ∉ M'.val (q w)) :
    IsClosedUnder (worldSeedBase M' q w) {p : At | w ∈ M'.val p} := by
  rintro r hr hprem
  rcases (mem_worldSeedBase_iff.mp hr) with
    ⟨p, hp, rfl⟩ | ⟨v, hvw, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact hp
  · exact hother v hvw
  · exact False.elim (hp (hprem (by simp)))
  · exact False.elim (hnot (hprem (by simp)))

/-- Under the separation hypotheses on `q`, the world-marker atom `q w` does not belong to
`baseClosure (worldSeedBase M' q w)`. -/
theorem q_notMem_baseClosure_worldSeedBase {At : Type u} {W : Type w} {M' : KripkeModel At W}
    {q : W → At} {w : W} (hother : ∀ v : W, v ≠ w → w ∈ M'.val (q v))
    (hnot : w ∉ M'.val (q w)) :
    q w ∉ baseClosure (worldSeedBase M' q w) :=
  fun hmem ↦ hnot (baseClosure_minimal (isClosedUnder_worldSeedBase hother hnot) hmem)

/-- Every world `w : W` in `soundnessModel' M q` admits a maximally-consistent base extending
`worldSeedBase (soundnessModel' M q) q w` and omitting `q w`. -/
theorem exists_worldBase {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At)
    (hq : Function.Injective q) (w : W) :
    ∃ B : Base At, worldSeedBase (soundnessModel' M q) q w ⊆ B ∧ IsMaxConsistent B ∧
      q w ∉ baseClosure B := by
  have hother : ∀ v : W, v ≠ w → w ∈ (soundnessModel' M q).val (q v) :=
    fun v hvw ↦ (mem_soundnessModel'_val_q M hq).mpr hvw.symm
  have hnot : w ∉ (soundnessModel' M q).val (q w) :=
    fun h ↦ ((mem_soundnessModel'_val_q M hq).mp h) rfl
  exact exists_isMaxConsistent_superset_not_mem_baseClosure
    (q_notMem_baseClosure_worldSeedBase hother hnot)

/-- Maximally-consistent world base $\mathscr{B}_w$ extending `worldSeedBase` of
`soundnessModel' M q` while omitting `q w`. -/
noncomputable def worldBase {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At)
    (hq : Function.Injective q) (w : W) : Base At :=
  Classical.choose (exists_worldBase M q hq w)

/-- The seed base `worldSeedBase (soundnessModel' M q) q w` is contained in
`worldBase M q hq w`. -/
theorem worldSeedBase_subset_worldBase {At : Type u} {W : Type w} (M : KripkeModel At W)
    (q : W → At) (hq : Function.Injective q) (w : W) :
    worldSeedBase (soundnessModel' M q) q w ⊆ worldBase M q hq w :=
  (Classical.choose_spec (exists_worldBase M q hq w)).1

/-- Every world base `worldBase M q hq w` is maximally-consistent. -/
theorem isMaxConsistent_worldBase {At : Type u} {W : Type w} (M : KripkeModel At W)
    (q : W → At) (hq : Function.Injective q) (w : W) :
    IsMaxConsistent (worldBase M q hq w) :=
  (Classical.choose_spec (exists_worldBase M q hq w)).2.1

/-- The world-marker atom `q w` does not belong to `baseClosure (worldBase M q hq w)`. -/
theorem q_notMem_baseClosure_worldBase {At : Type u} {W : Type w} (M : KripkeModel At W)
    (q : W → At) (hq : Function.Injective q) (w : W) :
    q w ∉ baseClosure (worldBase M q hq w) :=
  (Classical.choose_spec (exists_worldBase M q hq w)).2.2

/-- Atomic truth equivalence for `worldBase`: `p ∈ baseClosure (worldBase M q hq w)` holds iff
`w ∈ (soundnessModel' M q).val p`. -/
theorem mem_baseClosure_worldBase_iff {At : Type u} {W : Type w} (M : KripkeModel At W)
    (q : W → At) (hq : Function.Injective q) (w : W) (p : At) :
    p ∈ baseClosure (worldBase M q hq w) ↔ w ∈ (soundnessModel' M q).val p := by
  constructor
  · intro hp
    by_contra hnot
    have hrule : BaseRule.ofSingle p (q w) ∈ worldBase M q hq w :=
      worldSeedBase_subset_worldBase M q hq w
        (mem_worldSeedBase_iff.mpr (Or.inr (Or.inr (Or.inl ⟨p, hnot, rfl⟩))))
    exact q_notMem_baseClosure_worldBase M q hq w
      (mem_baseClosure_of_rule hrule (by simpa using hp))
  · intro hp
    have hrule : BaseRule.ofAxiom p ∈ worldBase M q hq w :=
      worldSeedBase_subset_worldBase M q hq w
        (mem_worldSeedBase_iff.mpr (Or.inl ⟨p, hp, rfl⟩))
    exact mem_baseClosure_of_ofAxiom hrule

/-- Explicit canonical representation of `worldBase M q hq w` as `maxBase` of the true atoms
at `w` in `soundnessModel' M q`. -/
theorem worldBase_eq_maxBase {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At)
    (hq : Function.Injective q) (w : W) :
    worldBase M q hq w = maxBase {p : At | w ∈ (soundnessModel' M q).val p} := by
  rw [eq_maxBase_baseClosure_of_isMaxConsistent (isMaxConsistent_worldBase M q hq w)]
  congr 1
  ext p
  exact mem_baseClosure_worldBase_iff M q hq w p

/-- Distinct worlds `w ≠ v` map to distinct maximally-consistent bases `worldBase M q hq`. -/
theorem worldBase_injective {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At)
    (hq : Function.Injective q) : Function.Injective (worldBase M q hq) := by
  intro w v heq
  by_contra hne
  have hmem_w : q v ∈ baseClosure (worldBase M q hq w) :=
    (mem_baseClosure_worldBase_iff M q hq w (q v)).mpr
      ((mem_soundnessModel'_val_q M hq).mpr hne)
  rw [heq] at hmem_w
  exact q_notMem_baseClosure_worldBase M q hq v hmem_w

/-! ### Step 3: Inductive Modal Relation `SoundnessRel` -/

/-- Least relation `SoundnessRel γ M q hq` on classical bases extending the Kripke accessibility
relation `M.rel` along `worldBase M q hq` into a `γ`-modal relation. -/
inductive SoundnessRel (γ : Set TableAxiom) {At : Type u} {W : Type w}
    (M : KripkeModel At W) (q : W → At) (hq : Function.Injective q) :
    Base At → Base At → Prop
  | step_rel {w v : W} :
      M.rel w v → SoundnessRel γ M q hq (worldBase M q hq w) (worldBase M q hq v)
  | inconsistent {X Y : Base At} :
      IsInconsistent X → IsInconsistent Y → SoundnessRel γ M q hq X Y
  | down_subset {X Y D : Base At} :
      IsConsistent D → X ⊆ D → SoundnessRel γ M q hq D Y → SoundnessRel γ M q hq X Y
  | trans_step {X Y Z : Base At} :
      .axFour ∈ γ → SoundnessRel γ M q hq X Y → SoundnessRel γ M q hq Y Z →
        SoundnessRel γ M q hq X Z
  | refl_self {X : Base At} :
      .axT ∈ γ → SoundnessRel γ M q hq X X
  | refl_nonWorld {X Y : Base At} :
      .axT ∈ γ → IsMaxConsistent X → Y ⊆ X → (∀ w : W, X ≠ worldBase M q hq w) →
        SoundnessRel γ M q hq X Y
  | refl_uniqueWorld {w : W} {Y : Base At} :
      .axT ∈ γ → IsUniqueMaxSuperset (worldBase M q hq w) Y →
        SoundnessRel γ M q hq (worldBase M q hq w) Y

/-! ### Step 4: Verification that `SoundnessRel` is a `γ`-Modal Relation -/

/-- Parity invariant: `SoundnessRel γ M q hq` never relates a consistent base to an inconsistent
base in either direction. -/
theorem soundnessRel_isConsistent_iff {γ : Set TableAxiom} {At : Type u} {W : Type w}
    {M : KripkeModel At W} {q : W → At} {hq : Function.Injective q} {X Y : Base At}
    (hXY : SoundnessRel γ M q hq X Y) : IsConsistent X ↔ IsConsistent Y := by
  induction hXY with
  | @step_rel w v _ =>
    exact iff_of_true (isMaxConsistent_worldBase M q hq w).isConsistent
      (isMaxConsistent_worldBase M q hq v).isConsistent
  | inconsistent hX hY =>
    exact iff_of_false (not_isConsistent_iff_isInconsistent.mpr hX)
      (not_isConsistent_iff_isInconsistent.mpr hY)
  | down_subset hD hXD _ ih =>
    exact iff_of_true (hD.mono hXD) (ih.mp hD)
  | trans_step _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | refl_self _ => exact Iff.rfl
  | refl_nonWorld _ hX hYX _ => exact iff_of_true hX.isConsistent (hX.isConsistent.mono hYX)
  | @refl_uniqueWorld w Y _ hu =>
    exact iff_of_true hu.1.isConsistent (hu.1.isConsistent.mono hu.2.1)

private lemma exists_maxSuperset_nonWorld_or_uniqueWorld {At : Type u} {W : Type w}
    (M : KripkeModel At W) (q : W → At) (hq : Function.Injective q)
    {X : Base At} (hX : IsConsistent X) :
    (∃ D : Base At, X ⊆ D ∧ IsMaxConsistent D ∧ ∀ w : W, D ≠ worldBase M q hq w) ∨
      (∃ w : W, IsUniqueMaxSuperset (worldBase M q hq w) X) := by
  by_cases hnon :
      ∃ D : Base At, X ⊆ D ∧ IsMaxConsistent D ∧ ∀ w : W, D ≠ worldBase M q hq w
  · exact Or.inl hnon
  · push Not at hnon
    obtain ⟨D₀, hXD₀, hD₀max⟩ := hX.exists_isMaxConsistent_superset
    obtain ⟨w, rfl⟩ := hnon D₀ hXD₀ hD₀max
    refine Or.inr ⟨w, isMaxConsistent_worldBase M q hq w, hXD₀, fun D' hD'max hXD' ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hnon D' hXD' hD'max
    by_contra hne
    have hvw : v ≠ w := fun h ↦ hne (congrArg (worldBase M q hq) h)
    let T : Set At :=
      baseClosure (worldBase M q hq w) ∩ baseClosure (worldBase M q hq v)
    have hclosed : IsClosedUnder X T := by
      intro r hr hprem
      exact ⟨isClosedUnder_baseClosure _ r (hXD₀ hr) (fun _ hq ↦ (hprem hq).1),
        isClosedUnder_baseClosure _ r (hXD' hr) (fun _ hq ↦ (hprem hq).2)⟩
    have hXT : X ⊆ maxBase T := subset_maxBase_iff_isClosedUnder.mpr hclosed
    have hTne : T ≠ Set.univ := by
      intro huni
      have hmem : q w ∈ T := huni ▸ trivial
      exact q_notMem_baseClosure_worldBase M q hq w hmem.1
    obtain ⟨u, heq⟩ := hnon (maxBase T) hXT (isMaxConsistent_maxBase hTne)
    have hcl : T = baseClosure (worldBase M q hq u) := by
      have := congrArg baseClosure heq
      rwa [baseClosure_maxBase] at this
    by_cases huw : u = w
    · subst huw
      have hqv : q v ∈ baseClosure (worldBase M q hq u) :=
        (mem_baseClosure_worldBase_iff M q hq u (q v)).mpr
          ((mem_soundnessModel'_val_q M hq).mpr hvw.symm)
      rw [← hcl] at hqv
      exact q_notMem_baseClosure_worldBase M q hq v hqv.2
    · have hqw : q w ∈ baseClosure (worldBase M q hq u) :=
        (mem_baseClosure_worldBase_iff M q hq u (q w)).mpr
          ((mem_soundnessModel'_val_q M hq).mpr huw)
      rw [← hcl] at hqw
      exact q_notMem_baseClosure_worldBase M q hq w hqw.1

/-- `SoundnessRel γ M q hq` satisfies all four conditions of `IsModalRelation`. -/
theorem isModalRelation_soundnessRel (γ : Set TableAxiom) {At : Type u} {W : Type w}
    (M : KripkeModel At W) (q : W → At) (hq : Function.Injective q) :
    IsModalRelation (SoundnessRel γ M q hq) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    refine ⟨⟨X, SoundnessRel.inconsistent hX hX, hX⟩, fun D hXD ↦ ?_⟩
    exact not_isConsistent_iff_isInconsistent.mp fun hDcons ↦
      (not_isConsistent_iff_isInconsistent.mpr hX)
        ((soundnessRel_isConsistent_iff hXD).mpr hDcons)
  · exact fun _ _ hX hXY ↦ (soundnessRel_isConsistent_iff hXY).mp hX
  · intro X Y hX hXY
    induction hXY with
    | @step_rel w v hrel =>
      exact ⟨worldBase M q hq w, Set.Subset.rfl, isMaxConsistent_worldBase M q hq w,
        SoundnessRel.step_rel hrel⟩
    | inconsistent hXins _ => exact False.elim (hX hXins)
    | down_subset hDcons hXD _ ih =>
      obtain ⟨D', hDD', hD'max, hD'Y⟩ := ih hDcons
      exact ⟨D', hXD.trans hDD', hD'max, hD'Y⟩
    | trans_step hFour _ hYZ ihXY _ =>
      obtain ⟨D, hXD, hDmax, hDY⟩ := ihXY hX
      exact ⟨D, hXD, hDmax, SoundnessRel.trans_step hFour hDY hYZ⟩
    | @refl_self Z hT =>
      rcases exists_maxSuperset_nonWorld_or_uniqueWorld M q hq hX with
        ⟨D, hZD, hDmax, hnot⟩ | ⟨w, hw⟩
      · exact ⟨D, hZD, hDmax, SoundnessRel.refl_nonWorld hT hDmax hZD hnot⟩
      · exact ⟨worldBase M q hq w, hw.2.1, hw.1, SoundnessRel.refl_uniqueWorld hT hw⟩
    | @refl_nonWorld Z W' hT hZmax hWZ hnot =>
      exact ⟨Z, Set.Subset.rfl, hZmax, SoundnessRel.refl_nonWorld hT hZmax hWZ hnot⟩
    | @refl_uniqueWorld w Z hT hu =>
      exact ⟨worldBase M q hq w, Set.Subset.rfl, isMaxConsistent_worldBase M q hq w,
        SoundnessRel.refl_uniqueWorld hT hu⟩
  · exact fun _ _ hX hXY _ hDX ↦ SoundnessRel.down_subset hX hDX hXY

/-- Whenever `.axFive ∉ γ`, `SoundnessRel γ M q hq` satisfies every frame condition in `γ`. -/
theorem isGammaFrame_soundnessRel {γ : Set TableAxiom} (hγ : ∀ ax ∈ γ, ax ≠ .axFive)
    {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At) (hq : Function.Injective q) :
    IsGammaFrame γ (SoundnessRel γ M q hq) := by
  intro ax hax
  cases ax with
  | axK => trivial
  | axT => exact fun X ↦ SoundnessRel.refl_self hax
  | axFour => exact fun _ _ _ hXY hYZ ↦ SoundnessRel.trans_step hax hXY hYZ
  | axFive => exact False.elim (hγ .axFive hax rfl)

/-- Whenever `.axFive ∉ γ`, `SoundnessRel γ M q hq` is a `γ`-modal relation. -/
theorem isGammaModalRelation_soundnessRel {γ : Set TableAxiom} (hγ : ∀ ax ∈ γ, ax ≠ .axFive)
    {At : Type u} {W : Type w} (M : KripkeModel At W) (q : W → At) (hq : Function.Injective q) :
    IsGammaModalRelation γ (SoundnessRel γ M q hq) :=
  ⟨isModalRelation_soundnessRel γ M q hq, isGammaFrame_soundnessRel hγ M q hq⟩

/-! ### Steps 5 & 6: Successor Characterization, Truth Lemma, and Soundness Theorem -/

private lemma exists_rel_eq_worldBase_aux {γ : Set TableAxiom} (hnT : .axT ∉ γ)
    {At : Type u} {W : Type w} {M : KripkeModel At W} (hframe : IsGammaFrame γ M.rel)
    {q : W → At} {hq : Function.Injective q} {X C : Base At}
    (hXC : SoundnessRel γ M q hq X C) :
    IsMaxConsistent X → ∀ w : W, X = worldBase M q hq w →
      ∃ v : W, M.rel w v ∧ C = worldBase M q hq v := by
  induction hXC with
  | @step_rel w' v hrel =>
    intro _ w hww'
    obtain rfl : w' = w := worldBase_injective M q hq hww'
    exact ⟨v, hrel, rfl⟩
  | inconsistent hXins _ =>
    intro hXmax _ _
    exact False.elim (hXmax.isConsistent hXins)
  | @down_subset X' C' D hDcons hXD _ ih =>
    intro hXmax w hXw
    obtain rfl : D = X' := hXmax.eq_of_subset_of_isConsistent hXD hDcons
    exact ih hXmax w hXw
  | @trans_step X' Y' Z' hFour _ _ ihXY ihYZ =>
    intro hXmax w hXw
    obtain ⟨u, hwu, rfl⟩ := ihXY hXmax w hXw
    obtain ⟨v, huv, rfl⟩ := ihYZ (isMaxConsistent_worldBase M q hq u) u rfl
    exact ⟨v, hframe .axFour hFour w u v hwu huv, rfl⟩
  | refl_self hT => exact False.elim (hnT hT)
  | refl_nonWorld hT _ _ _ => exact False.elim (hnT hT)
  | refl_uniqueWorld hT _ => exact False.elim (hnT hT)

/-- Successor characterization when `.axT ∉ γ`: any `SoundnessRel`-successor of
`worldBase M q hq w` is of the form `worldBase M q hq v` for an `M.rel`-successor `v` of `w`. -/
theorem exists_rel_eq_worldBase_of_soundnessRel {γ : Set TableAxiom} (hnT : .axT ∉ γ)
    {At : Type u} {W : Type w} {M : KripkeModel At W} (hframe : IsGammaFrame γ M.rel)
    {q : W → At} {hq : Function.Injective q} {w : W} {C : Base At}
    (hrel : SoundnessRel γ M q hq (worldBase M q hq w) C) :
    ∃ v : W, M.rel w v ∧ C = worldBase M q hq v :=
  exists_rel_eq_worldBase_aux hnT hframe hrel (isMaxConsistent_worldBase M q hq w) w rfl

private lemma exists_rel_isUniqueMaxSuperset_aux {γ : Set TableAxiom} (hT : .axT ∈ γ)
    {At : Type u} {W : Type w} {M : KripkeModel At W} (hframe : IsGammaFrame γ M.rel)
    {q : W → At} {hq : Function.Injective q} {X C : Base At}
    (hXC : SoundnessRel γ M q hq X C) :
    ∀ w : W, IsUniqueMaxSuperset (worldBase M q hq w) X →
      ∃ v : W, M.rel w v ∧ IsUniqueMaxSuperset (worldBase M q hq v) C := by
  induction hXC with
  | @step_rel w' v hrel =>
    intro w hw
    have heq : worldBase M q hq w = worldBase M q hq w' :=
      (isMaxConsistent_worldBase M q hq w').eq_of_subset_of_isConsistent hw.2.1
        (isMaxConsistent_worldBase M q hq w).isConsistent
    obtain rfl : w = w' := worldBase_injective M q hq heq
    exact ⟨v, hrel, (isMaxConsistent_worldBase M q hq v).isUniqueMaxSuperset_self⟩
  | inconsistent hXins _ =>
    intro w hw
    exact False.elim (hw.1.isConsistent.mono hw.2.1 hXins)
  | @down_subset X' C' D hDcons hXD _ ih =>
    intro w hw
    have hDBw : D ⊆ worldBase M q hq w :=
      subset_of_isConsistent_of_isUniqueMaxSuperset hw hXD hDcons
    exact ih w (hw.of_subset hXD hDBw)
  | @trans_step X' Y' Z' hFour _ _ ihXY ihYZ =>
    intro w hw
    obtain ⟨u, hwu, hYu⟩ := ihXY w hw
    obtain ⟨v, huv, hZv⟩ := ihYZ u hYu
    exact ⟨v, hframe .axFour hFour w u v hwu huv, hZv⟩
  | refl_self _ =>
    intro w hw
    exact ⟨w, hframe .axT hT w, hw⟩
  | @refl_nonWorld X' _ _ hXmax _ hnot =>
    intro w hw
    have heq : worldBase M q hq w = X' :=
      hXmax.eq_of_subset_of_isConsistent hw.2.1 hw.1.isConsistent
    exact False.elim (hnot w heq.symm)
  | @refl_uniqueWorld u Y _ hu =>
    intro w hw
    have heq : worldBase M q hq w = worldBase M q hq u :=
      (isMaxConsistent_worldBase M q hq u).eq_of_subset_of_isConsistent hw.2.1 hw.1.isConsistent
    obtain rfl : w = u := worldBase_injective M q hq heq
    exact ⟨w, hframe .axT hT w, hu⟩

/-- Successor characterization when `.axT ∈ γ`: any `SoundnessRel`-successor `C` of
`worldBase M q hq w` has `worldBase M q hq v` as its unique maximally-consistent superset for some
`M.rel`-successor `v` of `w`. -/
theorem exists_rel_isUniqueMaxSuperset_of_soundnessRel {γ : Set TableAxiom} (hT : .axT ∈ γ)
    {At : Type u} {W : Type w} {M : KripkeModel At W} (hframe : IsGammaFrame γ M.rel)
    {q : W → At} {hq : Function.Injective q} {w : W} {C : Base At}
    (hrel : SoundnessRel γ M q hq (worldBase M q hq w) C) :
    ∃ v : W, M.rel w v ∧ IsUniqueMaxSuperset (worldBase M q hq v) C :=
  exists_rel_isUniqueMaxSuperset_aux hT hframe hrel w
    (isMaxConsistent_worldBase M q hq w).isUniqueMaxSuperset_self

/-- Truth Lemma: for every formula `ψ : UnimodalFormula At` and world `w : W`, modal
base-extension satisfaction at `worldBase M q hq w` under `SoundnessRel γ M q hq` coincides with
Kripke satisfaction at `w` in `soundnessModel' M q`. -/
theorem modalValidAt_soundnessRel_iff {γ : Set TableAxiom} {At : Type u} {W : Type w}
    (M : KripkeModel At W) (hframe : IsGammaFrame γ M.rel) (q : W → At)
    (hq : Function.Injective q) (w : W) (ψ : UnimodalFormula At) :
    ModalValidAt (SoundnessRel γ M q hq) (worldBase M q hq w) ψ ↔
      UnimodalFormula.satisfies (soundnessModel' M q).rel (soundnessModel' M q).val w ψ := by
  let R := SoundnessRel γ M q hq
  have hR : IsModalRelation R := isModalRelation_soundnessRel γ M q hq
  induction ψ generalizing w with
  | var p =>
    rw [modalValidAt_var, mem_baseClosure_worldBase_iff]
    rfl
  | bot =>
    have hnot_base : ¬ ModalValidAt R (worldBase M q hq w) .bot :=
      (isMaxConsistent_worldBase M q hq w).not_modalValidAt_bot R
    have hnot_kripke : ¬ UnimodalFormula.satisfies (soundnessModel' M q).rel
        (soundnessModel' M q).val w .bot := by simp
    exact iff_of_false hnot_base hnot_kripke
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    rw [(isMaxConsistent_worldBase M q hq w).modalValidAt_imp_iff_imp hR,
      UnimodalFormula.satisfies_imp]
    exact imp_congr (ih₁ w) (ih₂ w)
  | box ψ ih =>
    rw [(isMaxConsistent_worldBase M q hq w).modalValidAt_box_iff hR,
      UnimodalFormula.satisfies_box, soundnessModel'_rel]
    constructor
    · intro h v hrel
      exact (ih v).mp (h (worldBase M q hq v) (SoundnessRel.step_rel hrel))
    · intro h C hBC
      by_cases hT : .axT ∈ γ
      · obtain ⟨v, hrel, huniq⟩ := exists_rel_isUniqueMaxSuperset_of_soundnessRel hT hframe hBC
        exact (hR.modalValidAt_iff_of_isUniqueMaxSuperset huniq ψ).mpr ((ih v).mpr (h v hrel))
      · obtain ⟨v, hrel, rfl⟩ := exists_rel_eq_worldBase_of_soundnessRel hT hframe hBC
        exact (ih v).mpr (h v hrel)

/-- Finite-model soundness for any normal modal logic `γ` excluding `.axFive`: every formula
valid in modal base-extension semantics for `γ` holds in all finite `γ`-Kripke models. -/
theorem ModalBESValid.kripkeValid_of_finite_of_ne_axFive {At : Type u} [Infinite At]
    {γ : Set TableAxiom} (hγ : ∀ ax ∈ γ, ax ≠ .axFive) {φ : UnimodalFormula At}
    (hvalid : ModalBESValid γ φ) (n : ℕ) (M : KripkeModel At (Fin n))
    (hframe : IsGammaFrame γ M.rel) : ValidInKripkeModel M φ := by
  intro w
  obtain ⟨q, hq, hfresh⟩ := exists_fresh_inj_of_infinite n φ
  have hrel : IsGammaModalRelation γ (SoundnessRel γ M q hq) :=
    isGammaModalRelation_soundnessRel hγ M q hq
  have hsat_base : ModalValidAt (SoundnessRel γ M q hq) (worldBase M q hq w) φ :=
    hvalid (worldBase M q hq w) (SoundnessRel γ M q hq) hrel
  have hsat_M' :
      UnimodalFormula.satisfies (soundnessModel' M q).rel (soundnessModel' M q).val w φ :=
    (modalValidAt_soundnessRel_iff M hframe q hq w φ).mp hsat_base
  exact (satisfies_soundnessModel'_iff M hfresh w).mp hsat_M'

/-- Finite-model soundness for `K`, `KT`, `K4`, and `S4`: every formula valid in modal
base-extension semantics for `γ ∈ {systemK, systemKT, systemK4, systemS4}` holds in all finite
`γ`-Kripke models. -/
theorem ModalBESValid.kripkeValid_of_finite {At : Type u} [Infinite At] {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    {φ : UnimodalFormula At} (hvalid : ModalBESValid γ φ) (n : ℕ)
    (M : KripkeModel At (Fin n)) (hframe : IsGammaFrame γ M.rel) :
    ValidInKripkeModel M φ := by
  refine hvalid.kripkeValid_of_finite_of_ne_axFive (fun ax hax ↦ ?_) n M hframe
  rcases hγ with rfl | rfl | rfl | rfl
  · rcases hax with rfl; simp
  · rcases hax with rfl | rfl <;> simp
  · rcases hax with rfl | rfl <;> simp
  · rcases hax with rfl | rfl | rfl <;> simp

/-- Universe-polymorphic Soundness Theorem: for
`γ ∈ {systemK, systemKT, systemK4, systemS4}` over an infinite atom language `[Infinite At]`,
modal base-extension validity implies Kripke validity across arbitrary world universes
`Type v`. -/
theorem ModalBESValid.kripkeValidUniv.{v, u₁} {At : Type u₁} [Infinite At] {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    {φ : UnimodalFormula At} (hvalid : ModalBESValid γ φ) :
    KripkeValidUniv.{v, u₁} γ φ := by
  by_contra hnot
  obtain ⟨n, M, w₀, hframe, hnot_sat⟩ :=
    exists_fin_countermodel_of_not_kripkeValidUniv.{v, u₁} hγ hnot
  exact hnot_sat (hvalid.kripkeValid_of_finite hγ n M hframe w₀)

/-- Soundness Theorem: for `γ ∈ {systemK, systemKT, systemK4, systemS4}`
over an infinite atom language `[Infinite At]`, modal base-extension validity implies Kripke
validity. -/
theorem ModalBESValid.kripkeValid {At : Type u} [Infinite At] {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    {φ : UnimodalFormula At} (hvalid : ModalBESValid γ φ) : KripkeValid γ φ :=
  hvalid.kripkeValidUniv.{u, u} hγ

/-! ### Main Equivalence Theorem and Non-Vacuity Check -/

/-- Main Equivalence Theorem in `List.TFAE` form: for
`γ ∈ {systemK, systemKT, systemK4, systemS4}` over `[Infinite At]`, modal base-extension validity,
Kripke validity, and Hilbert provability are equivalent. -/
theorem modal_tfae_of_mem_supported {At : Type u} [Infinite At] {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (φ : UnimodalFormula At) :
    List.TFAE [ModalBESValid γ φ, KripkeValid γ φ, ModalTheorem γ φ] := by
  tfae_have 1 → 2 := fun h ↦ h.kripkeValid hγ
  tfae_have 2 → 3 := fun h ↦ (modalTheorem_iff_kripkeValid γ φ).mpr h
  tfae_have 3 → 1 := fun h ↦ modalBESValid_of_mem_supported hγ h
  tfae_finish

/-- Universe-polymorphic Main Equivalence Theorem in `List.TFAE` form
across arbitrary Kripke world universes `Type v`. -/
theorem modal_tfae_univ_of_mem_supported.{v, u₁} {At : Type u₁} [Infinite At]
    {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (φ : UnimodalFormula At) :
    List.TFAE [ModalBESValid γ φ, KripkeValidUniv.{v, u₁} γ φ, ModalTheorem γ φ] := by
  tfae_have 1 → 2 := fun h ↦ h.kripkeValidUniv.{v, u₁} hγ
  tfae_have 2 → 3 := fun h ↦
    (modalTheorem_iff_kripkeValid γ φ).mpr ((kripkeValidUniv_iff_kripkeValid hγ φ).mp h)
  tfae_have 3 → 1 := fun h ↦ modalBESValid_of_mem_supported hγ h
  tfae_finish

/-- Six-connective Kripke-language formulation of the Main Equivalence Theorem for
`γ ∈ {systemK, systemKT, systemK4, systemS4}`. -/
theorem modal_kripkeFormula_tfae_of_mem_supported {At : Type u} [Infinite At]
    {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (ψ : KripkeFormula At) :
    List.TFAE [ModalBESValid γ ψ.toUnimodal, KripkeFormulaValid γ ψ,
      ModalTheorem γ ψ.toUnimodal] := by
  tfae_have 1 → 2 := fun h ↦
    (kripkeFormulaValidUniv_iff_toUnimodal γ ψ).mpr (h.kripkeValid hγ)
  tfae_have 2 → 3 := fun h ↦ (modalTheorem_toUnimodal_iff_kripkeFormulaValid γ ψ).mpr h
  tfae_have 3 → 1 := fun h ↦ modalBESValid_of_mem_supported hγ h
  tfae_finish

/-- Equivalence between modal base-extension validity and Kripke validity for
`γ ∈ {systemK, systemKT, systemK4, systemS4}` over `[Infinite At]`. -/
theorem modalBESValid_iff_kripkeValid {At : Type u} [Infinite At] {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (φ : UnimodalFormula At) : ModalBESValid γ φ ↔ KripkeValid γ φ :=
  (modal_tfae_of_mem_supported hγ φ).out 1 2

/-- Universe-polymorphic equivalence between modal base-extension validity and Kripke validity
across `Type v` for `γ ∈ {systemK, systemKT, systemK4, systemS4}` over `[Infinite At]`. -/
theorem modalBESValid_iff_kripkeValidUniv.{v, u₁} {At : Type u₁} [Infinite At]
    {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (φ : UnimodalFormula At) : ModalBESValid γ φ ↔ KripkeValidUniv.{v, u₁} γ φ :=
  (modal_tfae_univ_of_mem_supported.{v, u₁} hγ φ).out 1 2

/-- Equivalence between modal base-extension validity and Hilbert provability for
`γ ∈ {systemK, systemKT, systemK4, systemS4}` over `[Infinite At]`. -/
theorem modalBESValid_iff_modalTheorem {At : Type u} [Infinite At] {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (φ : UnimodalFormula At) : ModalBESValid γ φ ↔ ModalTheorem γ φ :=
  (modal_tfae_of_mem_supported hγ φ).out 1 3

/-- Six-connective Kripke-language equivalence between modal base-extension validity and Kripke
validity for `γ ∈ {systemK, systemKT, systemK4, systemS4}` over `[Infinite At]`. -/
theorem modalBESValid_toUnimodal_iff_kripkeFormulaValid {At : Type u} [Infinite At]
    {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (ψ : KripkeFormula At) : ModalBESValid γ ψ.toUnimodal ↔ KripkeFormulaValid γ ψ :=
  (modal_kripkeFormula_tfae_of_mem_supported hγ ψ).out 1 2

/-- Non-vacuity check: the reflexivity schema `□p → p` is not valid in modal base-extension
semantics for `systemK4`, showing `ModalBESValid systemK4` does not collapse to trivial truth. -/
theorem not_modalBESValid_systemK4_axT {At : Type u} [Infinite At] (p : At) :
    ¬ ModalBESValid systemK4 ((UnimodalFormula.var p).box.imp (.var p)) := by
  rw [modalBESValid_iff_modalTheorem (Or.inr (Or.inr (Or.inl rfl)))]
  exact not_modalTheorem_systemK4_axT p

end Papers.arxiv_2401_13597
