module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt and David Pym,
   "Base-extension Semantics for S5 Modal Logic", arXiv:2403.19431 (v1),
   https://arxiv.org/abs/2403.19431v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19431.S5Semantics
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Cell-Balanced Countermodels, Seed World-Bases, and Orbit $S5$-Modal Relations

This module formalizes Steps (i)–(iv) of the proof of Theorem 5.4 (*Soundness*) of Timo Eckhardt
and David Pym, *Base-extension Semantics for S5 Modal Logic* (`arXiv:2403.19431v1`), constructing:
1. atom-permutation actions on base rules and bases (`permRule`, `permBase`);
2. the tweaked cell-balanced Kripke countermodel `cellModel`, the atomic seed bases
   `worldSeedBase` ($\mathscr{A}_w$), and their unique maximally consistent extensions `worldBase`
   ($\mathscr{B}_w$); and
3. the orbit $S5$-modal relation family `countermodelRel` induced by frame-preserving atom
   permutations (`ClassPerm`), together with exact world-base accessibility correspondence.

## Main declarations

- `Papers.arxiv_2403_19431.BaseExtension.permRule`,
  `Papers.arxiv_2403_19431.BaseExtension.permBase`,
  `Papers.arxiv_2403_19431.BaseExtension.closure_permBase`,
  `Papers.arxiv_2403_19431.BaseExtension.permBase_maxConOfVal`.
- `Papers.arxiv_2403_19431.BaseExtension.exists_cellEmbedding`,
  `Papers.arxiv_2403_19431.BaseExtension.cellModel`,
  `Papers.arxiv_2403_19431.BaseExtension.freshAtom`,
  `Papers.arxiv_2403_19431.BaseExtension.worldSeedBase`,
  `Papers.arxiv_2403_19431.BaseExtension.closure_worldSeedBase`,
  `Papers.arxiv_2403_19431.BaseExtension.worldBase`,
  `Papers.arxiv_2403_19431.BaseExtension.not_isMaxCon_worldSeedBase_supports_freshAtom`,
  `Papers.arxiv_2403_19431.BaseExtension.eq_worldBase_iff_isMaxCon_superset_worldSeedBase`,
  `Papers.arxiv_2403_19431.BaseExtension.worldBase_injective`.
- `Papers.arxiv_2403_19431.BaseExtension.ClassPerm`,
  `Papers.arxiv_2403_19431.BaseExtension.countermodelRel`,
  `Papers.arxiv_2403_19431.BaseExtension.isS5ModalRelFamily_countermodelRel`,
  `Papers.arxiv_2403_19431.BaseExtension.mem_countermodelRel_worldBase_iff`.

## Source correspondence

Corresponds to `S5-igpl_1_.tex` (`arXiv:2403.19431v1`):

- Section 5, Theorem 5.4 proof Steps 1–4 (`lines 924–937`) & Appendix Steps (i)–(iv)
  (`lines 1344–1421`): `cellModel`, `freshAtom`, `worldSeedBase`, `closure_worldSeedBase`,
  `worldBase`, `eq_worldBase_iff_isMaxCon_superset_worldSeedBase`, `ClassPerm`, `countermodelRel`,
  `isS5ModalRelFamily_countermodelRel`, `mem_countermodelRel_worldBase_iff`.

## Formalization Notes

- Appendix Step (ii) (`line 1359`): writes `⊩_C q_w` in place of `⊭_C q_w`; any superset of
  `worldSeedBase` supporting `freshAtom` is inconsistent
  (`not_isMaxCon_worldSeedBase_supports_freshAtom`), while `worldBase` is the
  unique maximally consistent superset of `worldSeedBase` omitting `freshAtom`
  (`eq_worldBase_iff_isMaxCon_superset_worldSeedBase`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_19431

namespace BaseExtension

open EpistemicModal

universe u v

/-! ### Atom Permutations Acting on Base Rules and Bases -/

section PermBase

variable {P : Type u}

/-- Action of an atom permutation `π : Equiv.Perm P` on atomic production rules. -/
@[expose] def permRule (π : Equiv.Perm P) (r : BaseRule P) : BaseRule P :=
  ⟨r.premises.map π.toEmbedding, π r.conclusion⟩

lemma permRule_def (π : Equiv.Perm P) (r : BaseRule P) :
    permRule π r = ⟨r.premises.map π.toEmbedding, π r.conclusion⟩ := rfl

private lemma permRule_one (r : BaseRule P) : permRule (1 : Equiv.Perm P) r = r := by
  ext p
  · simp [permRule]
    rfl
  · simp [permRule]

private lemma permRule_mul (π₁ π₂ : Equiv.Perm P) (r : BaseRule P) :
    permRule (π₁ * π₂) r = permRule π₁ (permRule π₂ r) := by
  ext p
  · simp [permRule]
    rfl
  · simp [permRule]

private lemma permRule_inv_cancel (π : Equiv.Perm P) (r : BaseRule P) :
    permRule π⁻¹ (permRule π r) = r := by
  rw [← permRule_mul, inv_mul_cancel, permRule_one]

private lemma permRule_cancel_inv (π : Equiv.Perm P) (r : BaseRule P) :
    permRule π (permRule π⁻¹ r) = r := by
  rw [← permRule_mul, mul_inv_cancel, permRule_one]

/-- Action of an atom permutation `π : Equiv.Perm P` on bases `Base P`. -/
@[expose] def permBase (π : Equiv.Perm P) (B : Base P) : Base P := permRule π '' B

lemma permBase_def (π : Equiv.Perm P) (B : Base P) : permBase π B = permRule π '' B := rfl

@[simp] theorem mem_permBase_iff {π : Equiv.Perm P} {B : Base P} {r : BaseRule P} :
    r ∈ permBase π B ↔ permRule π⁻¹ r ∈ B := by
  refine ⟨fun ⟨s, hs, hEq⟩ ↦ ?_, fun h ↦ ⟨permRule π⁻¹ r, h, permRule_cancel_inv π r⟩⟩
  rw [← hEq, permRule_inv_cancel]
  exact hs

@[simp] theorem permBase_one (B : Base P) : permBase (1 : Equiv.Perm P) B = B := by
  ext r; simp [permRule_one]

/-- Multiplicativity of `permBase` with respect to composition in `Equiv.Perm P`. -/
theorem permBase_mul (π₁ π₂ : Equiv.Perm P) (B : Base P) :
    permBase (π₁ * π₂) B = permBase π₁ (permBase π₂ B) := by
  ext r; simp [permRule_mul]

/-- Monotonicity of `permBase` under base inclusion. -/
theorem permBase_mono {π : Equiv.Perm P} {B₁ B₂ : Base P} (h : B₁ ⊆ B₂) :
    permBase π B₁ ⊆ permBase π B₂ := Set.image_mono h

/-- `S` is closed under `permBase π B` iff `π ⁻¹' S` is closed under `B`. -/
theorem isClosedUnder_permBase_iff {π : Equiv.Perm P} {B : Base P} {S : Set P} :
    IsClosedUnder (permBase π B) S ↔ IsClosedUnder B (π ⁻¹' S) := by
  refine ⟨fun h r hr hpre ↦ ?_, fun h r hr hpre ↦ ?_⟩
  · have hmem : permRule π r ∈ permBase π B := ⟨r, hr, rfl⟩
    have hpre' : (↑(permRule π r).premises : Set P) ⊆ S := by
      intro y hy
      simp only [permRule, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image,
        Finset.mem_coe] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hpre hx
    exact h _ hmem hpre'
  · rw [mem_permBase_iff] at hr
    have hpre' : (↑(permRule π⁻¹ r).premises : Set P) ⊆ π ⁻¹' S := by
      intro x hx
      simp only [permRule, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image,
        Finset.mem_coe] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa using hpre hy
    simpa [permRule] using h _ hr hpre'

/-- Atomic closure commutes with `permBase π`. -/
@[simp] theorem closure_permBase (π : Equiv.Perm P) (B : Base P) :
    closure (permBase π B) = π '' closure B := by
  refine Set.Subset.antisymm (closure_subset_of_isClosedUnder ?_) ?_
  · rw [isClosedUnder_permBase_iff]
    intro r hr hpre
    refine ⟨r.conclusion, mem_closure_of_rule hr fun x hx ↦ ?_, rfl⟩
    obtain ⟨y, hy, hyEq⟩ := hpre hx
    exact (π.injective hyEq) ▸ hy
  · intro y ⟨p, hp, hEq⟩
    subst hEq
    rw [mem_closure_iff]
    intro S hS
    rw [isClosedUnder_permBase_iff] at hS
    exact closure_subset_of_isClosedUnder hS hp

@[simp] theorem isInconsistent_permBase_iff {π : Equiv.Perm P} {B : Base P} :
    IsInconsistent (permBase π B) ↔ IsInconsistent B := by
  simp only [isInconsistent_iff, closure_permBase]
  exact ⟨fun h p ↦ by obtain ⟨q, hq, heq⟩ := h (π p); exact (π.injective heq) ▸ hq,
    fun h p ↦ ⟨π⁻¹ p, h (π⁻¹ p), π.apply_symm_apply p⟩⟩

@[simp] theorem isConsistent_permBase_iff {π : Equiv.Perm P} {B : Base P} :
    IsConsistent (permBase π B) ↔ IsConsistent B := by
  simp only [isConsistent_iff, isInconsistent_permBase_iff]

@[simp] theorem isMaxCon_permBase_iff {π : Equiv.Perm P} {B : Base P} :
    IsMaxCon (permBase π B) ↔ IsMaxCon B := by
  refine ⟨fun ⟨hC, hmax⟩ ↦ ⟨isConsistent_permBase_iff.mp hC, fun r ↦ ?_⟩,
    fun ⟨hC, hmax⟩ ↦ ⟨isConsistent_permBase_iff.mpr hC, fun r ↦ ?_⟩⟩
  · rcases hmax (permRule π r) with hmem | hinc
    · left; simpa [permRule_inv_cancel] using mem_permBase_iff.mp hmem
    · right
      rw [← isInconsistent_permBase_iff (π := π)]
      simpa [permBase_def, Set.image_insert_eq] using hinc
  · rcases hmax (permRule π⁻¹ r) with hmem | hinc
    · left; exact mem_permBase_iff.mpr hmem
    · right
      have : insert r (permBase π B) = permBase π (insert (permRule π⁻¹ r) B) := by
        simp [permBase_def, Set.image_insert_eq, permRule_cancel_inv]
      rw [this, isInconsistent_permBase_iff]
      exact hinc

/-- `permBase π` transports `maxConOfVal S` to `maxConOfVal (π '' S)`. -/
theorem permBase_maxConOfVal (π : Equiv.Perm P) (S : Set P) :
    permBase π (maxConOfVal S) = maxConOfVal (π '' S) := by
  ext r
  simp only [mem_permBase_iff, mem_maxConOfVal_iff, permRule, Finset.coe_map,
    Equiv.coe_toEmbedding]
  refine ⟨fun h hpre ↦ ?_, fun h hpre ↦ ?_⟩
  · have hsub : (⇑π⁻¹ : P → P) '' (↑r.premises : Set P) ⊆ S := by
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hpre hx
      exact (π.injective (hzx.trans (π.apply_symm_apply x).symm)) ▸ hz
    exact ⟨π⁻¹ r.conclusion, h hsub, π.apply_symm_apply r.conclusion⟩
  · have hsub : (↑r.premises : Set P) ⊆ π '' S := by
      intro x hx
      exact ⟨π⁻¹ x, hpre (Set.mem_image_of_mem (⇑π⁻¹) hx), π.apply_symm_apply x⟩
    obtain ⟨z, hz, hzc⟩ := h hsub
    exact (π.injective (hzc.trans (π.apply_symm_apply r.conclusion).symm)) ▸ hz

end PermBase

/-! ### Cell-Balanced Countermodel, Seed Bases $\mathscr{A}_w$, and World-Bases $\mathscr{B}_w$ -/

section CellModel

variable {A : Type v} {P : Type u}

/-- Given an infinite atom type `P`, a formula `φ : EpistemicFormula A P`, and `n : ℕ`, there
exists an embedding `f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)` supplying countably many
fresh atoms for each truth-table cell `b : Fin n → Bool`. -/
theorem exists_cellEmbedding [Infinite P] (n : ℕ) (φ : EpistemicFormula A P) :
    Nonempty ((Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) := by
  classical
  have hinf : (φ.varSetᶜ : Set P).Infinite := φ.finite_varSet.infinite_compl
  have : Infinite (φ.varSetᶜ : Set P) := hinf.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ((Fin n → Bool) × ℕ)
  let emb : ℕ ↪ (φ.varSetᶜ : Set P) := Infinite.natEmbedding (φ.varSetᶜ : Set P)
  exact ⟨⟨fun x ↦ emb (g x), fun _ _ h ↦ hg (emb.injective h)⟩⟩

/-- Cell-balanced tweaked Kripke model `cellModel M φ f`: identical to `M` on `φ.varSet`, assigns
truth set `{w | b w = true}` to `f (b, k)`, and assigns `∅` to all remaining atoms. -/
@[expose] def cellModel {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) : MultiModel A P (Fin n) where
  frame := M.frame
  val p := {w : Fin n | (p ∈ φ.varSet ∧ w ∈ M.val p) ∨
    ∃ (b : Fin n → Bool) (k : ℕ), (f (b, k)).1 = p ∧ b w = true}

lemma cellModel_def {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) :
    cellModel M φ f = ⟨M.frame, fun p ↦ {w : Fin n | (p ∈ φ.varSet ∧ w ∈ M.val p) ∨
      ∃ (b : Fin n → Bool) (k : ℕ), (f (b, k)).1 = p ∧ b w = true}⟩ := rfl

@[simp, grind =] theorem cellModel_frame {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) :
    (cellModel M φ f).frame = M.frame := rfl

@[simp] theorem mem_cellModel_val_of_varSet {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    {p : P} (hp : p ∈ φ.varSet) (w : Fin n) :
    w ∈ (cellModel M φ f).val p ↔ w ∈ M.val p := by
  refine ⟨fun h ↦ h.elim And.right fun ⟨b, k, heq, _⟩ ↦ False.elim ((f (b, k)).2 (heq ▸ hp)),
    fun hw ↦ Or.inl ⟨hp, hw⟩⟩

@[simp] theorem mem_cellModel_val_cell {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (b : Fin n → Bool) (k : ℕ) (w : Fin n) :
    w ∈ (cellModel M φ f).val (f (b, k)).1 ↔ b w = true := by
  refine ⟨fun h ↦ h.elim (fun ⟨hp, _⟩ ↦ False.elim ((f (b, k)).2 hp))
    fun ⟨b', k', heq, hb'⟩ ↦ ?_, fun hb ↦ Or.inr ⟨b, k, rfl, hb⟩⟩
  have hpair : (b', k') = (b, k) := f.injective (Subtype.ext heq)
  exact (Prod.mk.inj hpair).1 ▸ hb'

/-- `cellModel M φ f` agrees with `M` on `φ` at every world `w : Fin n`. -/
theorem satisfies_cellModel_iff {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    φ.Satisfies (cellModel M φ f) w ↔ φ.Satisfies M w := by
  refine EpistemicFormula.satisfies_congr_val (F := M.frame) (V₁ := (cellModel M φ f).val) ?_ w
  intro p hp
  ext u
  exact mem_cellModel_val_of_varSet M φ f hp u

/-- Distinguishing fresh atom `q v := (f (fun w ↦ decide (w ≠ v), 0)).1` for world `v : Fin n`.
-/
@[expose] def freshAtom {n : ℕ} {φ : EpistemicFormula A P}
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (v : Fin n) : P :=
  (f (fun w ↦ decide (w ≠ v), 0)).1

/-- `freshAtom f v` does not occur syntactically in `φ`. -/
theorem freshAtom_notMem_varSet {n : ℕ} {φ : EpistemicFormula A P}
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (v : Fin n) :
    freshAtom f v ∉ φ.varSet := (f _).2

/-- In `cellModel M φ f`, `freshAtom f v` holds at world `w` iff `w ≠ v`. -/
theorem mem_cellModel_val_freshAtom {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (v w : Fin n) :
    w ∈ (cellModel M φ f).val (freshAtom f v) ↔ w ≠ v := by
  rw [freshAtom, mem_cellModel_val_cell, decide_eq_true_iff]

/-- Set of atoms `{p | w ∈ (cellModel M φ f).val p}` true at world `w : Fin n`. -/
@[expose] def worldVal {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) : Set P :=
  {p : P | w ∈ (cellModel M φ f).val p}

@[simp, grind =] theorem mem_worldVal_iff {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (w : Fin n) (p : P) :
    p ∈ worldVal M φ f w ↔ w ∈ (cellModel M φ f).val p := Iff.rfl

/-- `freshAtom f w` is omitted from `worldVal M φ f w`. -/
theorem freshAtom_notMem_worldVal_self {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    freshAtom f w ∉ worldVal M φ f w := fun h ↦
  ((mem_cellModel_val_freshAtom M φ f w w).mp h) rfl

/-- `worldVal M φ f w ≠ Set.univ` since `freshAtom f w ∉ worldVal M φ f w`. -/
theorem worldVal_ne_univ {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    worldVal M φ f w ≠ Set.univ := fun heq ↦
  freshAtom_notMem_worldVal_self M φ f w (heq ▸ Set.mem_univ _)

/-- Seed base $\mathscr{A}_w$ associated to world `w : Fin n` of `cellModel M φ f`, consisting of
`⇒ p` for atoms true at `w`, `⇒ q_v` for `v ≠ w`, and `p ⇒ q_w`, `q_w ⇒ p` for atoms false at
`w`. -/
@[expose] def worldSeedBase {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) : Base P :=
  {r : BaseRule P |
    (∃ p ∈ worldVal M φ f w, r = ⟨∅, p⟩) ∨
    (∃ v : Fin n, v ≠ w ∧ r = ⟨∅, freshAtom f v⟩) ∨
    (∃ p ∉ worldVal M φ f w, r = ⟨{p}, freshAtom f w⟩ ∨ r = ⟨{freshAtom f w}, p⟩)}

/-- `worldVal M φ f w` is closed under `worldSeedBase M φ f w`. -/
theorem isClosedUnder_worldSeedBase_worldVal {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    IsClosedUnder (worldSeedBase M φ f w) (worldVal M φ f w) := by
  rintro r (⟨p, hp, rfl⟩ | ⟨v, hvw, rfl⟩ | ⟨p, hnp, rfl | rfl⟩) hpre
  · exact hp
  · exact (mem_cellModel_val_freshAtom M φ f v w).mpr hvw.symm
  · exact False.elim (hnp (hpre (Finset.mem_coe.mpr (Finset.mem_singleton_self p))))
  · exact False.elim (freshAtom_notMem_worldVal_self M φ f w
      (hpre (Finset.mem_coe.mpr (Finset.mem_singleton_self _))))

/-- The atomic closure of `worldSeedBase M φ f w` equals `worldVal M φ f w`. -/
@[simp, grind =] theorem closure_worldSeedBase {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    closure (worldSeedBase M φ f w) = worldVal M φ f w :=
  Set.Subset.antisymm
    (closure_subset_of_isClosedUnder (isClosedUnder_worldSeedBase_worldVal M φ f w))
    fun p hp ↦ mem_closure_of_axiom (Or.inl ⟨p, hp, rfl⟩)

/-- Maximally consistent world-base
$\mathscr{B}_w := \mathrm{maxConOfVal}(\mathrm{worldVal}(M, \varphi, f, w))$. -/
@[expose] def worldBase {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) : Base P :=
  maxConOfVal (worldVal M φ f w)

/-- `worldSeedBase M φ f w` is contained in `worldBase M φ f w`. -/
theorem worldSeedBase_subset_worldBase {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    worldSeedBase M φ f w ⊆ worldBase M φ f w :=
  isClosedUnder_worldSeedBase_worldVal M φ f w

/-- Every `worldBase M φ f w` is maximally consistent. -/
theorem isMaxCon_worldBase {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    IsMaxCon (worldBase M φ f w) := isMaxCon_maxConOfVal (worldVal_ne_univ M φ f w)

/-- Every `worldBase M φ f w` is consistent. -/
theorem isConsistent_worldBase {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    IsConsistent (worldBase M φ f w) := (isMaxCon_worldBase M φ f w).isConsistent

@[simp, grind =] theorem closure_worldBase {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    closure (worldBase M φ f w) = worldVal M φ f w := closure_maxConOfVal _

/-- Any superset `C ⊇ worldSeedBase M φ f w` supporting `freshAtom f w` is inconsistent, showing
that no maximally consistent superset of `worldSeedBase M φ f w` can support `freshAtom f w`. -/
theorem not_isMaxCon_worldSeedBase_supports_freshAtom {n : ℕ}
    (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (w : Fin n) :
    ¬ ∃ C : Base P, worldSeedBase M φ f w ⊆ C ∧ IsMaxCon C ∧
        ClassicalSupports C (.var (freshAtom f w)) := by
  rintro ⟨C, hsub, hMax, hq⟩
  refine hMax.isConsistent fun p ↦ ?_
  by_cases hp : p ∈ worldVal M φ f w
  · exact mem_closure_of_axiom (hsub (Or.inl ⟨p, hp, rfl⟩))
  · refine mem_closure_of_rule (r := ⟨{freshAtom f w}, p⟩)
      (hsub (Or.inr (Or.inr ⟨p, hp, Or.inr rfl⟩))) fun x hx ↦ ?_
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    exact hx ▸ hq

/-- `worldBase M φ f w` is the unique maximally consistent superset `C ⊇ worldSeedBase M φ f w`
omitting `freshAtom f w` (and in fact the unique maximally consistent superset of
`worldSeedBase M φ f w`). -/
theorem eq_worldBase_iff_isMaxCon_superset_worldSeedBase {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (w : Fin n) (C : Base P) :
    C = worldBase M φ f w ↔
      worldSeedBase M φ f w ⊆ C ∧ IsMaxCon C ∧ ¬ ClassicalSupports C (.var (freshAtom f w)) := by
  refine ⟨?_, fun ⟨hsub, hMax, hnotq⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨worldSeedBase_subset_worldBase M φ f w, isMaxCon_worldBase M φ f w, fun hq ↦
      freshAtom_notMem_worldVal_self M φ f w (by simpa using hq)⟩
  · refine hMax.eq_of_closure_eq (isMaxCon_worldBase M φ f w) ?_
    rw [closure_worldBase]
    refine Set.Subset.antisymm (fun p hpC ↦ ?_)
      (closure_worldSeedBase M φ f w ▸ closure_mono hsub)
    by_contra hp
    have hr : (⟨{p}, freshAtom f w⟩ : BaseRule P) ∈ C :=
      hsub (Or.inr (Or.inr ⟨p, hp, Or.inl rfl⟩))
    exact hnotq (mem_closure_of_rule hr fun x hx ↦ by
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; exact hx ▸ hpC)

/-- Distinct worlds `w₁ ≠ w₂` map to distinct world-bases `worldBase M φ f w₁ ≠ worldBase M φ f w₂`.
-/
theorem worldBase_injective {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) :
    Function.Injective (worldBase M φ f) := by
  intro w₁ w₂ heq
  by_contra hne
  have hmem : freshAtom f w₂ ∈ closure (worldBase M φ f w₁) := by
    rw [closure_worldBase, mem_worldVal_iff, mem_cellModel_val_freshAtom]; exact hne
  rw [heq, closure_worldBase, mem_worldVal_iff, mem_cellModel_val_freshAtom] at hmem
  exact hmem rfl

end CellModel

/-! ### Atom-Permutation Orbit $S5$-Modal Relation Family -/

section CountermodelRelation

variable {A : Type v} {P : Type u}

private def activeAtoms {n : ℕ} (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) : Set P :=
  φ.varSet ∪ Set.range fun x ↦ (f x).1

private lemma mem_activeAtoms_of_cell {n : ℕ} {φ : EpistemicFormula A P}
    {f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)} (b : Fin n → Bool) (k : ℕ) :
    (f (b, k)).1 ∈ activeAtoms φ f := Or.inr ⟨(b, k), rfl⟩

private lemma countable_activeAtoms {n : ℕ} (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) : (activeAtoms φ f).Countable :=
  φ.finite_varSet.countable.union (Set.countable_range _)

private noncomputable def truthVec {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (p : P) :
    Fin n → Bool :=
  let _ := Classical.propDecidable
  fun w ↦ decide (w ∈ (cellModel M φ f).val p)

private lemma truthVec_eq_true_iff {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (p : P)
    (w : Fin n) : truthVec M φ f p w = true ↔ w ∈ (cellModel M φ f).val p := by
  classical simp [truthVec]

private lemma truthVec_eq_false_of_not_mem_active {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) {p : P}
    (hp : p ∉ activeAtoms φ f) (w : Fin n) :
    w ∉ (cellModel M φ f).val p := by
  rintro (⟨h1, _⟩ | ⟨b, k, h2, _⟩)
  · exact hp (Or.inl h1)
  · exact hp (Or.inr ⟨(b, k), h2⟩)

private def cellBucket {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (b : Fin n → Bool) : Set P :=
  {p : P | p ∈ activeAtoms φ f ∧ truthVec M φ f p = b}

private lemma mem_cellBucket_self {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    {p : P} (hp : p ∈ activeAtoms φ f) :
    p ∈ cellBucket M φ f (truthVec M φ f p) := ⟨hp, rfl⟩

private lemma countable_cellBucket {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (b : Fin n → Bool) : Countable (cellBucket M φ f b) :=
  ((countable_activeAtoms φ f).mono (s₁ := cellBucket M φ f b) fun _ h ↦ h.1).to_subtype

private lemma infinite_cellBucket {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (b : Fin n → Bool) : Infinite (cellBucket M φ f b) := by
  refine Infinite.of_injective (fun k : ℕ ↦ ⟨(f (b, k)).1,
    mem_activeAtoms_of_cell b k, funext fun w ↦ by
      rw [Bool.eq_iff_iff, truthVec_eq_true_iff, mem_cellModel_val_cell]⟩) fun k₁ k₂ h ↦ ?_
  have hsub : f (b, k₁) = f (b, k₂) :=
    Subtype.ext (congrArg (fun x : cellBucket M φ f b ↦ x.1) h)
  exact (Prod.mk.inj (f.injective hsub)).2

private lemma nonempty_cellBucket_equiv {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (b₁ b₂ : Fin n → Bool) :
    Nonempty (cellBucket M φ f b₁ ≃ cellBucket M φ f b₂) := by
  have : Countable (cellBucket M φ f b₁) := countable_cellBucket M φ f b₁
  have : Infinite (cellBucket M φ f b₁) := infinite_cellBucket M φ f b₁
  have : Countable (cellBucket M φ f b₂) := countable_cellBucket M φ f b₂
  have : Infinite (cellBucket M φ f b₂) := infinite_cellBucket M φ f b₂
  obtain ⟨f₁, hf₁⟩ := Countable.exists_injective_nat (cellBucket M φ f b₁)
  obtain ⟨f₂, hf₂⟩ := Countable.exists_injective_nat (cellBucket M φ f b₂)
  let g₁ := Infinite.natEmbedding (cellBucket M φ f b₁)
  let g₂ := Infinite.natEmbedding (cellBucket M φ f b₂)
  obtain ⟨h₁, hh₁⟩ := Function.Embedding.schroeder_bernstein hf₁ g₁.injective
  obtain ⟨h₂, hh₂⟩ := Function.Embedding.schroeder_bernstein hf₂ g₂.injective
  exact ⟨(Equiv.ofBijective h₁ hh₁).trans (Equiv.ofBijective h₂ hh₂).symm⟩

private lemma exists_atomPerm_of_worldPerm {n : ℕ} (M : MultiModel A P (Fin n))
    (φ : EpistemicFormula A P) (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P))
    (σ : Equiv.Perm (Fin n)) :
    ∃ π : Equiv.Perm P, ∀ (w : Fin n) (p : P),
      w ∈ (cellModel M φ f).val (π p) ↔ σ⁻¹ w ∈ (cellModel M φ f).val p := by
  classical
  let e : ∀ b : Fin n → Bool, cellBucket M φ f b ≃ cellBucket M φ f (fun w ↦ b (σ⁻¹ w)) :=
    fun b ↦ (nonempty_cellBucket_equiv M φ f b (fun w ↦ b (σ⁻¹ w))).some
  let toFun : P → P := fun p ↦
    if hp : p ∈ activeAtoms φ f then (e (truthVec M φ f p) ⟨p, mem_cellBucket_self M φ f hp⟩).1
    else p
  let invFun : P → P := fun q ↦
    if hq : q ∈ activeAtoms φ f then
      ((e (fun w ↦ truthVec M φ f q (σ w))).symm ⟨q, hq, by ext w; simp⟩).1
    else q
  have hto_act : ∀ p, p ∈ activeAtoms φ f → toFun p ∈ activeAtoms φ f := fun p hp ↦ by
    simp only [toFun, hp, ↓reduceDIte]
    exact (e (truthVec M φ f p) ⟨p, mem_cellBucket_self M φ f hp⟩).2.1
  have hto_tv : ∀ p (hp : p ∈ activeAtoms φ f),
      truthVec M φ f (toFun p) = fun w ↦ truthVec M φ f p (σ⁻¹ w) := fun p hp ↦ by
    simp only [toFun, hp, ↓reduceDIte]
    exact (e (truthVec M φ f p) ⟨p, mem_cellBucket_self M φ f hp⟩).2.2
  have hinv_act : ∀ q, q ∈ activeAtoms φ f → invFun q ∈ activeAtoms φ f := fun q hq ↦ by
    simp only [invFun, hq, ↓reduceDIte]
    exact ((e (fun w ↦ truthVec M φ f q (σ w))).symm ⟨q, hq, by ext w; simp⟩).2.1
  have hinv_tv : ∀ q (hq : q ∈ activeAtoms φ f),
      truthVec M φ f (invFun q) = fun w ↦ truthVec M φ f q (σ w) := fun q hq ↦ by
    simp only [invFun, hq, ↓reduceDIte]
    exact ((e (fun w ↦ truthVec M φ f q (σ w))).symm ⟨q, hq, by ext w; simp⟩).2.2
  have he_symm_val : ∀ {b₁ b₂ : Fin n → Bool} (hb : b₁ = b₂)
      (x₁ : cellBucket M φ f (fun w ↦ b₁ (σ⁻¹ w)))
      (x₂ : cellBucket M φ f (fun w ↦ b₂ (σ⁻¹ w))),
      x₁.1 = x₂.1 → ((e b₁).symm x₁).1 = ((e b₂).symm x₂).1 := by
    intro b₁ b₂ hb x₁ x₂ hx
    subst hb
    have : x₁ = x₂ := Subtype.ext hx
    rw [this]
  have he_val : ∀ {b₁ b₂ : Fin n → Bool} (hb : b₁ = b₂)
      (x₁ : cellBucket M φ f b₁) (x₂ : cellBucket M φ f b₂),
      x₁.1 = x₂.1 → (e b₁ x₁).1 = (e b₂ x₂).1 := by
    intro b₁ b₂ hb x₁ x₂ hx
    subst hb
    have : x₁ = x₂ := Subtype.ext hx
    rw [this]
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    by_cases hp : p ∈ activeAtoms φ f
    · have hq : toFun p ∈ activeAtoms φ f := hto_act p hp
      have htv : (fun w ↦ truthVec M φ f (toFun p) (σ w)) = truthVec M φ f p := by
        ext w; rw [hto_tv p hp]; simp
      simp only [invFun, hq, ↓reduceDIte]
      have hsub : (e (truthVec M φ f p) ⟨p, mem_cellBucket_self M φ f hp⟩).1 = toFun p := by
        simp [toFun, hp]
      rw [he_symm_val htv _ (e (truthVec M φ f p) ⟨p, mem_cellBucket_self M φ f hp⟩) hsub.symm]
      simp [Equiv.symm_apply_apply]
    · simp [toFun, invFun, hp]
  have hright : Function.RightInverse invFun toFun := fun q ↦ by
    by_cases hq : q ∈ activeAtoms φ f
    · have hp : invFun q ∈ activeAtoms φ f := hinv_act q hq
      have htv : truthVec M φ f (invFun q) = fun w ↦ truthVec M φ f q (σ w) := hinv_tv q hq
      simp only [toFun, hp, ↓reduceDIte]
      have hinv_eq : (⟨invFun q, hp, htv⟩ : cellBucket M φ f (fun w ↦ truthVec M φ f q (σ w))) =
          (e (fun w ↦ truthVec M φ f q (σ w))).symm ⟨q, hq, by ext w; simp⟩ := by
        ext; simp [invFun, hq]
      have hsub : (⟨invFun q, mem_cellBucket_self M φ f hp⟩ :
          cellBucket M φ f (truthVec M φ f (invFun q))).1 =
          (⟨invFun q, hp, htv⟩ : cellBucket M φ f (fun w ↦ truthVec M φ f q (σ w))).1 := rfl
      rw [he_val htv _ ⟨invFun q, hp, htv⟩ hsub, hinv_eq, Equiv.apply_symm_apply]
    · simp [toFun, invFun, hq]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun w p ↦ ?_⟩
  by_cases hp : p ∈ activeAtoms φ f
  · change w ∈ (cellModel M φ f).val (toFun p) ↔ σ⁻¹ w ∈ (cellModel M φ f).val p
    rw [← truthVec_eq_true_iff, ← truthVec_eq_true_iff, hto_tv p hp]
  · have hn : toFun p ∉ activeAtoms φ f := by simp [toFun, hp]
    exact ⟨fun hw ↦ False.elim (truthVec_eq_false_of_not_mem_active M φ f hn w hw),
      fun hw ↦ False.elim (truthVec_eq_false_of_not_mem_active M φ f hp (σ⁻¹ w) hw)⟩

/-- Atom permutations inducing equivalence-class-preserving world permutations for agent `a`. -/
@[expose] def ClassPerm {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (a : A) : Set (Equiv.Perm P) :=
  {π : Equiv.Perm P | ∃ σ : Equiv.Perm (Fin n),
    (∀ w : Fin n, (w, σ w) ∈ M.frame.rel a) ∧
    ∀ (w : Fin n) (p : P), w ∈ (cellModel M φ f).val (π p) ↔ σ⁻¹ w ∈ (cellModel M φ f).val p}

private lemma one_mem_classPerm {n : ℕ} {M : MultiModel A P (Fin n)} (hM : M.frame.IsS5Frame)
    {φ : EpistemicFormula A P} {f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)} (a : A) :
    (1 : Equiv.Perm P) ∈ ClassPerm M φ f a :=
  ⟨1, fun w ↦ hM.refl a w, fun _ _ ↦ Iff.rfl⟩

private lemma inv_mem_classPerm {n : ℕ} {M : MultiModel A P (Fin n)} (hM : M.frame.IsS5Frame)
    {φ : EpistemicFormula A P} {f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)} {a : A}
    {π : Equiv.Perm P} (hπ : π ∈ ClassPerm M φ f a) :
    π⁻¹ ∈ ClassPerm M φ f a := by
  obtain ⟨σ, hσ, hval⟩ := hπ
  refine ⟨σ⁻¹, fun w ↦ hM.symm (by simpa using hσ (σ⁻¹ w)), fun w p ↦ ?_⟩
  have h := (hval (σ w) (π⁻¹ p)).symm
  simpa using h

private lemma mul_mem_classPerm {n : ℕ} {M : MultiModel A P (Fin n)} (hM : M.frame.IsS5Frame)
    {φ : EpistemicFormula A P} {f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)} {a : A}
    {π₁ π₂ : Equiv.Perm P} (h₁ : π₁ ∈ ClassPerm M φ f a) (h₂ : π₂ ∈ ClassPerm M φ f a) :
    π₁ * π₂ ∈ ClassPerm M φ f a := by
  obtain ⟨σ₁, hσ₁, hv₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hv₂⟩ := h₂
  refine ⟨σ₁ * σ₂, fun w ↦ hM.trans (hσ₂ w) (hσ₁ (σ₂ w)), fun w p ↦ ?_⟩
  change w ∈ (cellModel M φ f).val (π₁ (π₂ p)) ↔ (σ₁ * σ₂)⁻¹ w ∈ (cellModel M φ f).val p
  rw [hv₁ w (π₂ p), hv₂ (σ₁⁻¹ w) p]
  rfl

/-- Canonical $S5$-modal relation family `countermodelRel M φ f` induced on `Base P` by the orbit
action of `ClassPerm M φ f a` on consistent bases, together with the universal relation on
inconsistent bases. -/
@[expose] def countermodelRel {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (a : A) : SetRel (Base P) (Base P) :=
  {p : Base P × Base P | (IsInconsistent p.1 ∧ IsInconsistent p.2) ∨
    (IsConsistent p.1 ∧ IsConsistent p.2 ∧
      ∃ π ∈ ClassPerm M φ f a, p.2 = permBase π p.1)}

lemma countermodelRel_def {n : ℕ} (M : MultiModel A P (Fin n)) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (a : A) :
    countermodelRel M φ f a =
      {p : Base P × Base P | (IsInconsistent p.1 ∧ IsInconsistent p.2) ∨
        (IsConsistent p.1 ∧ IsConsistent p.2 ∧
          ∃ π ∈ ClassPerm M φ f a, p.2 = permBase π p.1)} := rfl

/-- The orbit relation family `countermodelRel M φ f` is a family of $S5$-modal relations whenever
`M.frame` is an $S5$-frame. -/
theorem isS5ModalRelFamily_countermodelRel {n : ℕ} {M : MultiModel A P (Fin n)}
    (hM : M.frame.IsS5Frame) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) :
    IsS5ModalRelFamily (countermodelRel M φ f) := by
  intro a
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_⟩, ⟨?_⟩, SetRel.isEuclidean_iff.mpr ?_⟩
  · intro B hB
    refine ⟨⟨B, Or.inl ⟨hB, hB⟩, hB⟩, fun D hBD ↦ ?_⟩
    exact hBD.elim And.right fun ⟨hBc, _⟩ ↦ False.elim (hBc hB)
  · intro B hB C hBC
    exact hBC.elim (fun ⟨hBi, _⟩ ↦ False.elim (hB hBi)) fun ⟨_, hCc, _⟩ ↦ hCc
  · intro B C hBC D hD hBD
    rcases hBC with ⟨hBi, _⟩ | ⟨_, _, π, hπ, hCeq⟩
    · exact False.elim (hD (hBi.superset hBD))
    · dsimp only at hCeq
      refine ⟨permBase π D, hCeq ▸ permBase_mono hBD, Or.inr ⟨hD, isConsistent_permBase_iff.mpr hD,
        π, hπ, rfl⟩⟩
  · intro B C hC hBC D hDB
    rcases hBC with ⟨_, hCi⟩ | ⟨hBc, _, π, hπ, hCeq⟩
    · exact False.elim (hC hCi)
    · dsimp only at hCeq
      refine ⟨permBase π D, hCeq ▸ permBase_mono hDB, Or.inr ⟨hBc.subset hDB,
        isConsistent_permBase_iff.mpr (hBc.subset hDB), π, hπ, rfl⟩⟩
  · intro B
    by_cases hB : IsInconsistent B
    · exact Or.inl ⟨hB, hB⟩
    · exact Or.inr ⟨hB, hB, 1, one_mem_classPerm hM a, (permBase_one B).symm⟩
  · intro B C D hBC hCD
    rcases hBC with ⟨hBi, hCi⟩ | ⟨hBc, _, π₁, hπ₁, hCeq⟩ <;>
      rcases hCD with ⟨hCi', hDi⟩ | ⟨hCc, hDc, π₂, hπ₂, hDeq⟩
    · exact Or.inl ⟨hBi, hDi⟩
    · exact False.elim (hCc hCi)
    · dsimp only at hCeq
      rw [hCeq, isInconsistent_permBase_iff] at hCi'
      exact False.elim (hBc hCi')
    · dsimp only at hCeq hDeq
      exact Or.inr ⟨hBc, hDc, π₂ * π₁, mul_mem_classPerm hM hπ₂ hπ₁,
        by rw [hDeq, hCeq, permBase_mul]⟩
  · intro B C D hBC hBD
    rcases hBC with ⟨hBi, hCi⟩ | ⟨hBc, hCc, π₁, hπ₁, hCeq⟩ <;>
      rcases hBD with ⟨hBi', hDi⟩ | ⟨hBc', hDc, π₂, hπ₂, hDeq⟩
    · exact Or.inl ⟨hCi, hDi⟩
    · exact False.elim (hBc' hBi)
    · exact False.elim (hBc hBi')
    · dsimp only at hCeq hDeq
      refine Or.inr ⟨hCc, hDc, π₂ * π₁⁻¹, mul_mem_classPerm hM hπ₂ (inv_mem_classPerm hM hπ₁), ?_⟩
      rw [hDeq, hCeq, permBase_mul, ← permBase_mul π₁⁻¹ π₁ B, inv_mul_cancel, permBase_one]

/-- Exact world-base accessibility correspondence under `countermodelRel M φ f`:
`(worldBase M φ f w, C) ∈ countermodelRel M φ f a` iff `C = worldBase M φ f v` for some `v` with
`(w, v) ∈ M.frame.rel a`. -/
theorem mem_countermodelRel_worldBase_iff {n : ℕ} {M : MultiModel A P (Fin n)}
    (hM : M.frame.IsS5Frame) (φ : EpistemicFormula A P)
    (f : (Fin n → Bool) × ℕ ↪ (φ.varSetᶜ : Set P)) (a : A) (w : Fin n) (C : Base P) :
    (worldBase M φ f w, C) ∈ countermodelRel M φ f a ↔
      ∃ v : Fin n, (w, v) ∈ M.frame.rel a ∧ C = worldBase M φ f v := by
  refine ⟨fun hrel ↦ ?_, fun ⟨v, hwv, hEq⟩ ↦ ?_⟩
  · rcases hrel with ⟨hwi, _⟩ | ⟨_, _, π, ⟨σ, hσ, hval⟩, hCeq⟩
    · exact False.elim (isConsistent_worldBase M φ f w hwi)
    · dsimp only at hCeq
      refine ⟨σ w, hσ w, ?_⟩
      have hMax : IsMaxCon (permBase π (worldBase M φ f w)) :=
        isMaxCon_permBase_iff.mpr (isMaxCon_worldBase M φ f w)
      rw [hCeq]
      refine hMax.eq_of_closure_eq (isMaxCon_worldBase M φ f (σ w)) ?_
      rw [closure_permBase, closure_worldBase, closure_worldBase]
      ext p
      refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ?_⟩
      · subst hqp; exact (hval (σ w) q).mpr (by simpa using hq)
      · refine ⟨π⁻¹ p, ?_, π.apply_symm_apply p⟩
        have h := (hval (σ w) (π⁻¹ p)).mp (by simpa using hp)
        simpa using h
  · subst hEq
    classical
    let σ : Equiv.Perm (Fin n) := Equiv.swap w v
    have hσ : ∀ u : Fin n, (u, σ u) ∈ M.frame.rel a := fun u ↦ by
      by_cases huw : u = w
      · subst huw; simpa [σ] using hwv
      · by_cases huv : u = v
        · subst huv; simpa [σ] using hM.symm hwv
        · simpa only [σ, Equiv.swap_apply_of_ne_of_ne huw huv] using hM.refl a u
    obtain ⟨π, hval⟩ := exists_atomPerm_of_worldPerm M φ f σ
    refine Or.inr ⟨isConsistent_worldBase M φ f w, isConsistent_worldBase M φ f v,
      π, ⟨σ, hσ, hval⟩, ?_⟩
    have hMax : IsMaxCon (permBase π (worldBase M φ f w)) :=
      isMaxCon_permBase_iff.mpr (isMaxCon_worldBase M φ f w)
    refine (isMaxCon_worldBase M φ f v).eq_of_closure_eq hMax ?_
    rw [closure_permBase, closure_worldBase, closure_worldBase]
    ext p
    refine ⟨fun hp ↦ ?_, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
    · refine ⟨π⁻¹ p, ?_, π.apply_symm_apply p⟩
      have h := (hval v (π⁻¹ p)).mp (by simpa using hp)
      have hσv : σ⁻¹ v = w := by simp [σ]
      rwa [hσv] at h
    · subst hqp
      exact (hval v q).mpr (by simpa [σ] using hq)

end CountermodelRelation

end BaseExtension

end Papers.arxiv_2403_19431
