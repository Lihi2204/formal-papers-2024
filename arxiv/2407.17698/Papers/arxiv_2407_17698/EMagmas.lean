module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Equidecomposable magmas",
   arXiv:2407.17698, https://arxiv.org/abs/2407.17698, DOI:
   https://doi.org/10.1007/s00012-020-00685-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17698.InitialAndGraded
public import Papers.arxiv_2407_17698.QuotientsAndCongruences
public import Papers.arxiv_2407_17698.TreesAndLanguages

/-!
# Structure, Initial Part, Rank, Conjugation, and Cyclic $\mathbb{E}$-Magmas

Formalization in Lean with standard axioms of the structural, isomorphism, and cyclic results on
$\mathbb{E}$-magmas in Section 8 (*$\mathbb{E}$-magmas*: Example 8.4, Lemma 8.8, Definition 8.9,
Theorem 8.10, and Example 8.11) of Carles Cardó, *Equidecomposable magmas*, Algebra Universalis
81, 57 (2020), `arXiv:2407.17698v1` (`equi.tex`).

## Main declarations

- **Identity E-form, fixed generators, tree evaluation, and initial part of $\mathbb{E}$-magmas**:
  `FreeAddMagma.isEForm_of`, `AddMagma.EMagma.proj_surjective`, `AddMagma.EMagma.equivFreeOfId`,
  `AddMagma.EMagma.fixedSet`, `AddMagma.EMagma.exists_add_of_notMem_fixedSet`,
  `AddMagma.EMagma.toLabelledPlanarTree`, `AddMagma.EMagma.gen_injOn_fixedSet`,
  `AddMagma.EMagma.isIndecomposable_gen_of_mem_fixedSet`,
  `AddMagma.EMagma.isIndecomposable_gen_iff_mem_fixedSet`,
  `AddMagma.EMagma.indecSet_eq_image_fixedSet`, `AddMagma.EMagma.fixedSetEquivIndecSet`,
  `AddMagma.EMagma.initialSubmagmaEquivFree`, `AddMagma.EMagma.initialSubmagmaEquivEMagmaId`,
  `AddMagma.EMagma.gen_notMem_initialSubmagma_of_notMem_fixedSet`,
  `AddMagma.EMagma.gen_mem_initialSubmagma_iff`, `AddMagma.EMagma.isFree_iff_fixedSet_eq_univ`,
  `AddMagma.EMagma.isFree_iff_eq_of`, `AddMagma.EMagma.indecSet_eq_empty_iff_fixedSet_eq_empty`,
  `AddMagma.EMagma.forall_isDecomposable_iff_fixedSet_eq_empty`.
- **Generator projection, equivalence closure $\Xi(\varphi)$, and rank counterexample**:
  `AddMagma.EMagma.gen_injective_of_subsingleton`, `AddMagma.EMagma.gen_injective_of_eq_of`,
  `FreeAddMagma.IsEForm.eqvGen_iff`, `FreeAddMagma.IsEForm.eqvGen_of_iff`,
  `AddMagma.EMagma.rankCounterexamplePhi`, `AddMagma.EMagma.isEForm_rankCounterexamplePhi`,
  `AddMagma.EMagma.gen_rankCounterexamplePhi_false_eq_true`,
  `AddMagma.EMagma.not_injective_gen_rankCounterexamplePhi`,
  `AddMagma.EMagma.not_forall_isEForm_injective_gen`,
  `AddMagma.EMagma.instSubsingletonRankCounterexample`,
  `AddMagma.EMagma.rankCounterexampleEquivPUnit`,
  `AddMagma.EMagma.nonempty_rankCounterexample_equiv_punit`.
- **Free magma automorphisms, conjugation of mappings, and $\mathbb{E}$-magma isomorphisms**:
  `FreeAddMagma.equivEquivAddEquiv`, `FreeAddMagma.AreConjugated`,
  `FreeAddMagma.areConjugated_iff_exists_addEquiv`, `FreeAddMagma.AreConjugated.refl`,
  `FreeAddMagma.AreConjugated.symm`, `FreeAddMagma.AreConjugated.trans`,
  `FreeAddMagma.AreConjugated.isEForm_iff`, `FreeAddMagma.areConjugated_const_unit_iff`,
  `AddMagma.EMagma.equivOfConjugation`, `AddMagma.EMagma.nonempty_equiv_of_areConjugated`,
  `AddMagma.EMagma.fixedSetEquivOfEquiv`,
  `AddMagma.EMagma.nonempty_equiv_of_right_iff_areConjugated`,
  `AddMagma.EMagma.nonempty_equiv_of_iff_areConjugated`,
  `AddMagma.EMagma.not_forall_isEForm_equiv_iff_areConjugated`,
  `AddMagma.EMagma.not_forall_unit_isEForm_equiv_iff_areConjugated`.
- **Cyclic $\mathbb{E}$-magmas $\mathcal{C}_x$ and converse counterexamples**:
  `AddMagma.CyclicEquidecMagma.oneEquivCyclicFree`, `AddMagma.CyclicEquidecMagma.twoEquivPUnit`,
  `AddMagma.CyclicEquidecMagma.nonempty_equiv_gen_iff`,
  `AddMagma.CyclicEquidecMagma.isFree_iff_eq_gen`,
  `AddMagma.CyclicEquidecMagma.forall_isDecomposable_iff_ne_gen`,
  `AddMagma.EMagma.rankCounterexampleEquivTwo`,
  `AddMagma.EMagma.not_areConjugated_rankCounterexample_two`,
  `CyclicFreeAddMagma.cyclicCounterexampleLeft`, `CyclicFreeAddMagma.cyclicCounterexampleRight`,
  `CyclicFreeAddMagma.cyclicCounterexampleLeft_ne_right`,
  `CyclicFreeAddMagma.not_areConjugated_cyclicCounterexample`,
  `AddMagma.CyclicEquidecMagma.counterexampleEquiv`,
  `AddMagma.CyclicEquidecMagma.instNontrivialCyclicCounterexampleLeft`,
  `AddMagma.CyclicEquidecMagma.instInfiniteCyclicCounterexampleLeft`,
  `AddMagma.CyclicEquidecMagma.not_forall_equiv_iff_eq`.

## Source correspondence

Coverage of `equi.tex` (`arXiv:2407.17698v1`):
- Section 8 (`\label{ISoCharac}`, lines 1031–1145):
  - Example 8.4 (`\label{FreeFullEmagmas}`, lines 1031–1036): `AddMagma.EMagma.equivFreeOfId`,
    `AddMagma.EMagma.fixedSet`, `AddMagma.EMagma.toLabelledPlanarTree`,
    `AddMagma.EMagma.indecSet_eq_image_fixedSet`, `AddMagma.EMagma.initialSubmagmaEquivFree`,
    `AddMagma.EMagma.initialSubmagmaEquivEMagmaId`, `AddMagma.EMagma.isFree_iff_fixedSet_eq_univ`,
    `AddMagma.EMagma.isFree_iff_eq_of`,
    `AddMagma.EMagma.forall_isDecomposable_iff_fixedSet_eq_empty`.
  - Lemma 8.8 (`\label{LemaRank}`, lines 1066–1081): `AddMagma.EMagma.gen_injOn_fixedSet`,
    `AddMagma.EMagma.gen_injective_of_subsingleton`, `AddMagma.EMagma.gen_injective_of_eq_of`,
    `FreeAddMagma.IsEForm.eqvGen_iff`, `FreeAddMagma.IsEForm.eqvGen_of_iff`,
    `AddMagma.EMagma.rankCounterexamplePhi`,
    `AddMagma.EMagma.not_injective_gen_rankCounterexamplePhi`,
    `AddMagma.EMagma.not_forall_isEForm_injective_gen`.
  - Definition 8.9 (lines 1083–1088): `FreeAddMagma.equivEquivAddEquiv`,
    `FreeAddMagma.AreConjugated`, `FreeAddMagma.areConjugated_iff_exists_addEquiv`.
  - Theorem 8.10 (lines 1090–1133): `AddMagma.EMagma.equivOfConjugation`,
    `AddMagma.EMagma.nonempty_equiv_of_areConjugated`, `AddMagma.EMagma.fixedSetEquivOfEquiv`,
    `AddMagma.EMagma.nonempty_equiv_of_right_iff_areConjugated`,
    `AddMagma.EMagma.nonempty_equiv_of_iff_areConjugated`,
    `AddMagma.EMagma.not_forall_isEForm_equiv_iff_areConjugated`,
    `AddMagma.EMagma.not_forall_unit_isEForm_equiv_iff_areConjugated`.
  - Example 8.11 (`\label{ExampCyclic}`, lines 1135–1145):
    `AddMagma.CyclicEquidecMagma.oneEquivCyclicFree`, `AddMagma.CyclicEquidecMagma.twoEquivPUnit`,
    `AddMagma.CyclicEquidecMagma.nonempty_equiv_gen_iff`,
    `CyclicFreeAddMagma.cyclicCounterexampleLeft`, `CyclicFreeAddMagma.cyclicCounterexampleRight`,
    `AddMagma.CyclicEquidecMagma.counterexampleEquiv`,
    `AddMagma.CyclicEquidecMagma.not_forall_equiv_iff_eq`.

## Formalization Notes

- **`arXiv:2407.17698v1`, Section 8, Lemma 8.8 (`\label{LemaRank}`, lines 1066–1081)**:
  The unqualified claim that the generator projection $\pi : A \to \pi(A)$ into
  $\mathbb{E}(\varphi)$ is injective for every E-form mapping $\varphi : A \to \mathbb{M}_A$ is a
  statement discrepancy. Lines 1072–1080 establish that distinct generators cannot be identified
  within the pure equivalence closure $\Xi(\varphi)$ (`FreeAddMagma.IsEForm.eqvGen_iff`,
  `FreeAddMagma.IsEForm.eqvGen_of_iff`), while line 1068 overlooks that congruence compatibility
  on sums in $\Theta(\varphi) \subseteq \boxminus(\varphi)$ can produce transitively new
  identifications between generators. Concretely, for $A = \{0, 1\}$ with $\varphi(0) = 0 + 1$ and
  $\varphi(1) = (0 + 1) + 1$ (`AddMagma.EMagma.rankCounterexamplePhi`), $\varphi$ is in E-form
  (`AddMagma.EMagma.isEForm_rankCounterexamplePhi`), yet
  $[1] = ([0] + [1]) + [1] = [0] + [1] = [0]$, so $\pi(0) = \pi(1)$ and
  $\mathbb{E}(\varphi) \cong \mathcal{I}$
  (`AddMagma.EMagma.not_injective_gen_rankCounterexamplePhi`,
  `AddMagma.EMagma.rankCounterexampleEquivPUnit`). Generator injectivity holds on the fixed
  generator set $\varphi \cap \Delta(A)$ (`AddMagma.EMagma.gen_injOn_fixedSet`), when $|A| \le 1$
  (`AddMagma.EMagma.gen_injective_of_subsingleton`), and when $\varphi = \mathrm{id}$
  (`AddMagma.EMagma.gen_injective_of_eq_of`).
- **`arXiv:2407.17698v1`, Section 8, Theorem 8.10 & Example 8.11 (`\label{ExampCyclic}`,
  lines 1090–1145)**:
  Sufficiency ($\varphi, \psi$ conjugated $\implies \mathbb{E}(\varphi) \cong \mathbb{E}(\psi)$)
  holds unconditionally (`AddMagma.EMagma.equivOfConjugation`), and any isomorphism
  $\mathbb{E}(\varphi) \cong \mathbb{E}(\psi)$ between E-form magmas induces a bijection between
  their fixed generator sets (`AddMagma.EMagma.fixedSetEquivOfEquiv`), yielding the full converse
  whenever one mapping is the identity (`AddMagma.EMagma.nonempty_equiv_of_right_iff_areConjugated`,
  `AddMagma.EMagma.nonempty_equiv_of_iff_areConjugated`). However, the unrestricted converse
  ($\mathbb{E}(\varphi) \cong \mathbb{E}(\psi) \implies \varphi, \psi$ conjugated) and the cyclic
  classification $\mathcal{C}_x \cong \mathcal{C}_y \iff x = y$ are statement discrepancies:
  (1) `rankCounterexamplePhi` on two generators and $1 \mapsto 2$ on one generator are
  non-conjugated E-form mappings with $\mathbb{E}(\varphi) \cong \mathcal{I} \cong \mathcal{C}_2$
  (`AddMagma.EMagma.rankCounterexampleEquivTwo`,
  `AddMagma.EMagma.not_areConjugated_rankCounterexample_two`), because the proof on lines 1098–1102
  invokes Lemma 8.8; and (2) even on a single generator (where $\pi$ is trivially injective), line
  1101 assumes $f([1]_A) \in \pi_B(B)$, whereas for $L = 2 + (2 + 2)$ and $R = (1 + 2) + (1 + 2)$
  in $\mathbb{M}$, $L \ne R$ (`CyclicFreeAddMagma.cyclicCounterexampleLeft_ne_right`) yet
  $\mathcal{C}_L \cong \mathcal{C}_R$ is an infinite nontrivial equidecomposable magma via
  $[1]_L \mapsto [1 + 2]_R$ and $[1]_R \mapsto [2]_L$
  (`AddMagma.CyclicEquidecMagma.counterexampleEquiv`,
  `AddMagma.CyclicEquidecMagma.instInfiniteCyclicCounterexampleLeft`). The cyclic uniqueness holds
  sharply at $y = 1$: $\mathcal{C}_x \cong \mathcal{C}_1 \iff x = 1$
  (`AddMagma.CyclicEquidecMagma.nonempty_equiv_gen_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17698

universe u

/-! ### 1. Structure, Tree Evaluation, Initial Part, Freeness, and Fullness -/

namespace FreeAddMagma

/-- The canonical generator inclusion `FreeAddMagma.of : A → FreeAddMagma A` is in E-form. -/
theorem isEForm_of (A : Type u) : IsEForm (@FreeAddMagma.of A) :=
  (isEForm_def _).mpr ⟨of_injective, fun a ↦ by simp⟩

end FreeAddMagma

namespace AddMagma.EMagma
section StructureAndInitialPart
variable {A : Type u}

/-- The canonical projection `EMagma.proj φ : FreeAddMagma A →ₙ+ EMagma φ` is surjective. -/
theorem proj_surjective (φ : A → FreeAddMagma A) : Function.Surjective (proj φ) := by
  rw [proj_def]; exact PresentedEquidec.mk_surjective _

/-- When `φ` is `FreeAddMagma.of`, `EMagma (@FreeAddMagma.of A)` is canonically isomorphic to
`FreeAddMagma A` ($\mathbb{E}(\Delta(A)) \cong \mathbb{M}_A$). -/
def equivFreeOfId (A : Type u) : EMagma (@FreeAddMagma.of A) ≃+ FreeAddMagma A :=
  let toHom : EMagma (@FreeAddMagma.of A) →ₙ+ FreeAddMagma A :=
    lift (@FreeAddMagma.of A) (@FreeAddMagma.of A) (fun _ ↦ rfl)
  let invHom : FreeAddMagma A →ₙ+ EMagma (@FreeAddMagma.of A) := proj (@FreeAddMagma.of A)
  have hleft : invHom.comp toHom = AddHom.id _ := by ext a; rfl
  have hright : toHom.comp invHom = AddHom.id _ := by ext a; rfl
  { toFun := toHom, invFun := invHom
    left_inv := fun z ↦ DFunLike.congr_fun hleft z
    right_inv := fun x ↦ DFunLike.congr_fun hright x
    map_add' := map_add toHom }

@[simp, grind =] theorem equivFreeOfId_proj (A : Type u) (x : FreeAddMagma A) :
    equivFreeOfId A (proj (@FreeAddMagma.of A) x) = x := (equivFreeOfId A).right_inv x
theorem equivFreeOfId_gen (A : Type u) (a : A) :
    equivFreeOfId A (gen (@FreeAddMagma.of A) a) = FreeAddMagma.of a := rfl
@[simp, grind =] theorem equivFreeOfId_symm_apply (A : Type u) (x : FreeAddMagma A) :
    (equivFreeOfId A).symm x = proj (@FreeAddMagma.of A) x := rfl

/-- The set $\{a \in A \mid \varphi(a) = \mathrm{of}(a)\}$ of generators fixed by `φ`, corresponding
to the diagonal intersection $\varphi \cap \Delta(A)$. -/
def fixedSet (φ : A → FreeAddMagma A) : Set A := {a : A | φ a = FreeAddMagma.of a}
lemma fixedSet_def (φ : A → FreeAddMagma A) :
    fixedSet φ = {a : A | φ a = FreeAddMagma.of a} := rfl
@[simp, grind =] theorem mem_fixedSet {φ : A → FreeAddMagma A} {a : A} :
    a ∈ fixedSet φ ↔ φ a = FreeAddMagma.of a := Iff.rfl
@[simp] theorem fixedSet_of (A : Type u) : fixedSet (@FreeAddMagma.of A) = Set.univ :=
  Set.ext fun _ ↦ iff_true_intro rfl

/-- `fixedSet φ` is all of `A` if and only if `φ = FreeAddMagma.of`. -/
theorem fixedSet_eq_univ_iff {φ : A → FreeAddMagma A} :
    fixedSet φ = Set.univ ↔ φ = FreeAddMagma.of :=
  Set.eq_univ_iff_forall.trans ⟨fun h ↦ funext h, fun h a ↦ congrFun h a⟩

/-- For an E-form mapping `φ : A → FreeAddMagma A`, every non-fixed generator `a ∉ fixedSet φ`
maps to a composite sum `φ a = u + v`. -/
theorem exists_add_of_notMem_fixedSet {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {a : A} (ha : a ∉ fixedSet φ) :
    ∃ u v : FreeAddMagma A, φ a = u + v := by
  obtain ⟨-, hvar⟩ := (FreeAddMagma.isEForm_def φ).mp hφ
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (φ a).length_pos) with h1 | hgt
  · obtain ⟨b, hb⟩ := FreeAddMagma.length_eq_one_iff.mp h1.symm
    have hm := hvar a; rw [hb, FreeAddMagma.varSet_of, Set.mem_singleton_iff] at hm
    exact (ha (hm ▸ hb)).elim
  · exact FreeAddMagma.one_lt_length_iff.mp hgt

/-- Canonical tree-unfolding additive homomorphism from `EMagma φ` (for `φ` in E-form) into
`LabelledPlanarTree (fixedSet φ)`, induced by the guarded fixed point of `φ`. -/
noncomputable def toLabelledPlanarTree {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    EMagma φ →ₙ+ LabelledPlanarTree (fixedSet φ) :=
  let F := LabelledPlanarTree.guardedFixedPoint φ
    (fun _ ha ↦ exists_add_of_notMem_fixedSet hφ ha)
  lift φ F fun a ↦ (LabelledPlanarTree.guardedFixedPoint_eq_eval
    (fun _ ha ↦ exists_add_of_notMem_fixedSet hφ ha) a).trans (FreeAddMagma.eval_def (φ a) F)

lemma toLabelledPlanarTree_def {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    toLabelledPlanarTree hφ = lift φ (LabelledPlanarTree.guardedFixedPoint φ
      (fun _ ha ↦ exists_add_of_notMem_fixedSet hφ ha))
      (fun a ↦ (LabelledPlanarTree.guardedFixedPoint_eq_eval
        (fun _ ha ↦ exists_add_of_notMem_fixedSet hφ ha) a).trans
        (FreeAddMagma.eval_def (φ a) _)) := rfl

@[simp, grind =] theorem toLabelledPlanarTree_proj {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) (x : FreeAddMagma A) :
    toLabelledPlanarTree hφ (proj φ x) = FreeAddMagma.eval x (LabelledPlanarTree.guardedFixedPoint φ
      (fun _ ha ↦ exists_add_of_notMem_fixedSet hφ ha)) := rfl

/-- `toLabelledPlanarTree hφ` sends every fixed generator `a ∈ fixedSet φ` to `leaf ⟨a, ha⟩`. -/
theorem toLabelledPlanarTree_gen_of_mem_fixedSet {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {a : A} (ha : a ∈ fixedSet φ) :
    toLabelledPlanarTree hφ (gen φ a) = LabelledPlanarTree.leaf ⟨a, ha⟩ :=
  LabelledPlanarTree.guardedFixedPoint_of_mem
    (hguard := fun _ h ↦ exists_add_of_notMem_fixedSet hφ h) ha

/-- `toLabelledPlanarTree hφ` sends every non-fixed generator `b ∉ fixedSet φ` to an infinite
planar binary tree. -/
theorem not_isFinite_toLabelledPlanarTree_gen_of_notMem_fixedSet {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {b : A} (hb : b ∉ fixedSet φ) :
    ¬ (toLabelledPlanarTree hφ (gen φ b)).IsFinite :=
  LabelledPlanarTree.not_isFinite_guardedFixedPoint_of_mem_varSet
    (hguard := fun _ h ↦ exists_add_of_notMem_fixedSet hφ h) hb
    (((FreeAddMagma.isEForm_def φ).mp hφ).2 b)

/-- For any E-form mapping `φ`, the generator map `EMagma.gen φ` is injective on `fixedSet φ`. -/
theorem gen_injOn_fixedSet {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    Set.InjOn (gen φ) (fixedSet φ) := fun a₁ ha₁ a₂ ha₂ hgen ↦ by
  have hleaf : (LabelledPlanarTree.leaf ⟨a₁, ha₁⟩ : LabelledPlanarTree (fixedSet φ)) =
      LabelledPlanarTree.leaf ⟨a₂, ha₂⟩ := by
    rw [← toLabelledPlanarTree_gen_of_mem_fixedSet hφ ha₁,
      ← toLabelledPlanarTree_gen_of_mem_fixedSet hφ ha₂, hgen]
  exact congrArg Subtype.val (LabelledPlanarTree.leaf_injective hleaf)

/-- Every fixed generator `a ∈ fixedSet φ` projects to an indecomposable element of `EMagma φ`. -/
theorem isIndecomposable_gen_of_mem_fixedSet {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {a : A} (ha : a ∈ fixedSet φ) :
    IsIndecomposable (gen φ a) := fun hdec ↦ by
  have htree := hdec.map (toLabelledPlanarTree hφ)
  rw [toLabelledPlanarTree_gen_of_mem_fixedSet hφ ha] at htree
  exact LabelledPlanarTree.isIndecomposable_leaf (⟨a, ha⟩ : fixedSet φ) htree

/-- Every non-fixed generator `a ∉ fixedSet φ` projects to a decomposable element of `EMagma φ`. -/
theorem isDecomposable_gen_of_notMem_fixedSet {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {a : A} (ha : a ∉ fixedSet φ) :
    IsDecomposable (gen φ a) := by
  obtain ⟨u, v, huv⟩ := exists_add_of_notMem_fixedSet hφ ha
  exact (isDecomposable_def _).mpr ⟨proj φ u, proj φ v, by rw [gen_eq_proj_apply, huv, map_add]⟩

/-- For an E-form mapping `φ`, `gen φ a` is indecomposable in `EMagma φ` iff `a ∈ fixedSet φ`. -/
theorem isIndecomposable_gen_iff_mem_fixedSet {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {a : A} :
    IsIndecomposable (gen φ a) ↔ a ∈ fixedSet φ :=
  ⟨fun hind ↦ Classical.byContradiction fun ha ↦
      hind (isDecomposable_gen_of_notMem_fixedSet hφ ha),
    isIndecomposable_gen_of_mem_fixedSet hφ⟩

/-- For an E-form mapping `φ`, the indecomposable elements of `EMagma φ` are precisely the images
under `gen φ` of `fixedSet φ`. -/
theorem indecSet_eq_image_fixedSet {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    indecSet (EMagma φ) = gen φ '' fixedSet φ := by
  ext z; rw [mem_indecSet]; refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := proj_surjective φ z
    induction t using FreeAddMagma.recOnAdd with
    | ih1 a =>
      rw [proj_of] at hz ⊢; exact ⟨a, (isIndecomposable_gen_iff_mem_fixedSet hφ).mp hz, rfl⟩
    | ih2 u v _ _ => rw [map_add] at hz; exact (not_isIndecomposable_add _ _ hz).elim
  · rintro ⟨a, ha, rfl⟩; exact isIndecomposable_gen_of_mem_fixedSet hφ ha

/-- Canonical bijection between `fixedSet φ` and `indecSet (EMagma φ)` for `φ` in E-form. -/
noncomputable def fixedSetEquivIndecSet {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    fixedSet φ ≃ indecSet (EMagma φ) :=
  Equiv.ofBijective (fun a ↦ ⟨gen φ a.1, isIndecomposable_gen_of_mem_fixedSet hφ a.2⟩)
    ⟨fun a₁ a₂ h ↦ Subtype.ext (gen_injOn_fixedSet hφ a₁.2 a₂.2 (congrArg Subtype.val h)),
      fun ⟨z, hz⟩ ↦ by
        rw [indecSet_eq_image_fixedSet hφ] at hz; obtain ⟨a, ha, rfl⟩ := hz; exact ⟨⟨a, ha⟩, rfl⟩⟩

@[simp, grind =] theorem coe_fixedSetEquivIndecSet_apply {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) (a : fixedSet φ) :
    (fixedSetEquivIndecSet hφ a : EMagma φ) = gen φ a.1 := rfl

/-- For any E-form mapping `φ`, the initial part $\mathfrak{I}(\mathbb{E}(\varphi))$ is canonically
isomorphic to `FreeAddMagma (fixedSet φ)`. -/
noncomputable def initialSubmagmaEquivFree {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) :
    AddMagma.initialSubmagma (EMagma φ) ≃+ FreeAddMagma (fixedSet φ) :=
  (AddMagma.initialSubmagmaEquivFree (EMagma φ)).trans
    (FreeAddMagma.mapEquiv (fixedSetEquivIndecSet hφ).symm)

theorem coe_initialSubmagmaEquivFree_symm_of {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) (a : fixedSet φ) :
    ((initialSubmagmaEquivFree hφ).symm (FreeAddMagma.of a) : EMagma φ) = gen φ a.1 := by
  change (AddMagma.freeToInitialSubmagma (EMagma φ)
    (FreeAddMagma.mapEquiv (fixedSetEquivIndecSet hφ) (FreeAddMagma.of a)) : EMagma φ) = gen φ a.1
  rw [FreeAddMagma.mapEquiv_of, AddMagma.coe_freeToInitialSubmagma_of,
    coe_fixedSetEquivIndecSet_apply]

theorem initialSubmagmaEquivFree_gen {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) (a : fixedSet φ) :
    initialSubmagmaEquivFree hφ
      ⟨gen φ a.1, subset_initialSubmagma _ (isIndecomposable_gen_of_mem_fixedSet hφ a.2)⟩ =
        FreeAddMagma.of a :=
  (initialSubmagmaEquivFree hφ).symm.injective <| by
    rw [AddEquiv.symm_apply_apply]
    exact Subtype.ext (coe_initialSubmagmaEquivFree_symm_of hφ a).symm

/-- For any E-form mapping `φ`, the initial part $\mathfrak{I}(\mathbb{E}(\varphi))$ is canonically
isomorphic to $\mathbb{E}(\varphi \cap \Delta(A))$, modeled as
`EMagma (@FreeAddMagma.of (fixedSet φ))`. -/
noncomputable def initialSubmagmaEquivEMagmaId {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) :
    AddMagma.initialSubmagma (EMagma φ) ≃+ EMagma (@FreeAddMagma.of (fixedSet φ)) :=
  (initialSubmagmaEquivFree hφ).trans (equivFreeOfId (fixedSet φ)).symm

/-- Every element of `initialSubmagma (EMagma φ)` maps to a finite planar binary tree under
`toLabelledPlanarTree hφ`. -/
theorem isFinite_toLabelledPlanarTree_of_mem_initialSubmagma {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {z : EMagma φ} (hz : z ∈ initialSubmagma (EMagma φ)) :
    (toLabelledPlanarTree hφ z).IsFinite := by
  rw [initialSubmagma_def] at hz
  induction hz using AddSubsemigroup.closure_induction with
  | mem w hw =>
    rw [indecSet_eq_image_fixedSet hφ] at hw; obtain ⟨a, ha, rfl⟩ := hw
    rw [toLabelledPlanarTree_gen_of_mem_fixedSet hφ ha]
    exact LabelledPlanarTree.isFinite_leaf (⟨a, ha⟩ : fixedSet φ)
  | add x y _ _ ihx ihy => rw [map_add]; exact LabelledPlanarTree.isFinite_add_iff.mpr ⟨ihx, ihy⟩

/-- For an E-form mapping `φ`, any non-fixed generator `b ∉ fixedSet φ` lies outside
`initialSubmagma (EMagma φ)`. -/
theorem gen_notMem_initialSubmagma_of_notMem_fixedSet {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {b : A} (hb : b ∉ fixedSet φ) :
    gen φ b ∉ initialSubmagma (EMagma φ) :=
  fun hmem ↦ not_isFinite_toLabelledPlanarTree_gen_of_notMem_fixedSet hφ hb
    (isFinite_toLabelledPlanarTree_of_mem_initialSubmagma hφ hmem)

/-- For an E-form mapping `φ`, `gen φ a ∈ initialSubmagma (EMagma φ)` iff `a ∈ fixedSet φ`. -/
theorem gen_mem_initialSubmagma_iff {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) {a : A} :
    gen φ a ∈ initialSubmagma (EMagma φ) ↔ a ∈ fixedSet φ :=
  ⟨fun hmem ↦ Classical.byContradiction fun ha ↦
      gen_notMem_initialSubmagma_of_notMem_fixedSet hφ ha hmem,
    fun ha ↦ subset_initialSubmagma _ (isIndecomposable_gen_of_mem_fixedSet hφ ha)⟩

/-- For an E-form mapping `φ`, `EMagma φ` is initial iff `fixedSet φ = Set.univ`. -/
theorem isInitial_iff_fixedSet_eq_univ {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    IsInitial (EMagma φ) ↔ fixedSet φ = Set.univ := by
  rw [isInitial_iff_forall_mem, Set.eq_univ_iff_forall]
  refine ⟨fun h a ↦ (gen_mem_initialSubmagma_iff hφ).mp (h (gen φ a)), fun h ↦ ?_⟩
  have hφ_eq : φ = FreeAddMagma.of := funext h; subst hφ_eq
  exact isInitial_iff_forall_mem.mp
    ((AddEquiv.isInitial_iff (equivFreeOfId A)).mpr (FreeAddMagma.isInitial A))

/-- For an E-form mapping `φ`, `EMagma φ` is a free additive magma iff `fixedSet φ = Set.univ`. -/
theorem isFree_iff_fixedSet_eq_univ {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    IsFree (EMagma φ) ↔ fixedSet φ = Set.univ := by
  rw [isFree_iff_isInitial_and_isEquidec, isInitial_iff_fixedSet_eq_univ hφ]
  exact ⟨And.left, fun h ↦ ⟨h, inferInstance⟩⟩

/-- For an E-form mapping `φ`, `EMagma φ` is a free additive magma iff `φ = FreeAddMagma.of`
($\varphi \cap \Delta(A) = \varphi$). -/
theorem isFree_iff_eq_of {φ : A → FreeAddMagma A} (hφ : FreeAddMagma.IsEForm φ) :
    IsFree (EMagma φ) ↔ φ = FreeAddMagma.of :=
  (isFree_iff_fixedSet_eq_univ hφ).trans fixedSet_eq_univ_iff

/-- For an E-form mapping `φ`, `EMagma φ` has no indecomposable elements iff `fixedSet φ = ∅`. -/
theorem indecSet_eq_empty_iff_fixedSet_eq_empty {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) : indecSet (EMagma φ) = ∅ ↔ fixedSet φ = ∅ := by
  rw [indecSet_eq_image_fixedSet hφ, Set.image_eq_empty]

/-- For an E-form mapping `φ`, every element of `EMagma φ` is decomposable (i.e., `EMagma φ` is
full) if and only if `fixedSet φ = ∅` ($\varphi \cap \Delta(A) = \emptyset$). -/
theorem forall_isDecomposable_iff_fixedSet_eq_empty {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) : (∀ z : EMagma φ, IsDecomposable z) ↔ fixedSet φ = ∅ := by
  rw [← indecSet_eq_empty_iff_fixedSet_eq_empty hφ, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun z ↦ by rw [mem_indecSet, isIndecomposable_def, Classical.not_not]

/-- For an E-form mapping `φ`, `initialSubmagma (EMagma φ) = ⊥` iff `fixedSet φ = ∅`. -/
theorem initialSubmagma_eq_bot_iff_fixedSet_eq_empty {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) : initialSubmagma (EMagma φ) = ⊥ ↔ fixedSet φ = ∅ := by
  rw [initialSubmagma_def, ← indecSet_eq_empty_iff_fixedSet_eq_empty hφ]
  exact ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      (h ▸ AddSubsemigroup.subset_closure hz : z ∈ (⊥ : AddSubsemigroup (EMagma φ))),
    fun h ↦ by rw [h, AddSubsemigroup.closure_empty]⟩

end StructureAndInitialPart
end AddMagma.EMagma

/-! ### 2. Generator Projection, Equivalence Closure $\Xi(\varphi)$, and Rank Counterexample -/

namespace FreeAddMagma

open _root_.FreeAddMagma

/-- Explicit description of the equivalence closure $\Xi(\varphi)$ of
$\{(\mathrm{of}(a), \varphi(a)) \mid a \in A\}$ when `φ` is in E-form: two terms are related iff
they are equal, a forward pair `(of a, φ a)`, or a reversed pair `(φ a, of a)`. -/
theorem IsEForm.eqvGen_iff {A : Type u} {φ : A → FreeAddMagma A} (hφ : IsEForm φ)
    {x y : FreeAddMagma A} :
    Relation.EqvGen (fun u v ↦ ∃ a : A, u = of a ∧ v = φ a) x y ↔
      x = y ∨ (∃ a : A, x = of a ∧ y = φ a) ∨ (∃ a : A, x = φ a ∧ y = of a) := by
  obtain ⟨hinj, hvar⟩ := (isEForm_def φ).mp hφ
  let E : FreeAddMagma A → FreeAddMagma A → Prop := fun u v ↦
    u = v ∨ (∃ a : A, u = of a ∧ v = φ a) ∨ (∃ a : A, u = φ a ∧ v = of a)
  have hof_eq : ∀ {a b : A}, φ a = of b → a = b := fun {a b} hab ↦ by
    have hm := hvar a; rw [hab, varSet_of, Set.mem_singleton_iff] at hm; exact hm
  have htrans : ∀ {u v w : FreeAddMagma A}, E u v → E v w → E u w := by
    rintro u v w (rfl | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) (rfl | ⟨b, hvb, rfl⟩ | ⟨b, hvb, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨b, hvb, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, hvb, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)
    · obtain rfl := hof_eq hvb; exact Or.inl hvb.symm
    · obtain rfl := hinj hvb; exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨a, rfl, rfl⟩)
    · obtain rfl := of_injective hvb; exact Or.inl rfl
    · obtain rfl := hof_eq hvb.symm; exact Or.inl hvb.symm
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | rel _ _ huv => exact Or.inr (Or.inl huv)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨a, rfl, rfl⟩), Or.inr (Or.inl ⟨a, rfl, rfl⟩)]
    | trans _ _ _ _ _ ih₁ ih₂ => exact htrans ih₁ ih₂
  · rintro (rfl | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
    exacts [.refl _, .rel _ _ ⟨a, rfl, rfl⟩, .symm _ _ (.rel _ _ ⟨a, rfl, rfl⟩)]

/-- For any E-form mapping `φ`, distinct generators `of a` and `of b` are never identified in the
pure equivalence closure $\Xi(\varphi)$ (`Relation.EqvGen`). -/
theorem IsEForm.eqvGen_of_iff {A : Type u} {φ : A → FreeAddMagma A} (hφ : IsEForm φ) {a b : A} :
    Relation.EqvGen (fun u v ↦ ∃ c : A, u = of c ∧ v = φ c) (of a) (of b) ↔ a = b := by
  rw [hφ.eqvGen_iff]; obtain ⟨-, hvar⟩ := (isEForm_def φ).mp hφ
  refine ⟨?_, fun h ↦ Or.inl (congrArg of h)⟩
  rintro (h | ⟨c, hac, hbc⟩ | ⟨c, hac, hbc⟩)
  · exact of_injective h
  · obtain rfl := of_injective hac
    have hm := hvar a; rw [← hbc, varSet_of, Set.mem_singleton_iff] at hm; exact hm
  · obtain rfl := of_injective hbc
    have hm := hvar b; rw [← hac, varSet_of, Set.mem_singleton_iff] at hm; exact hm.symm

end FreeAddMagma

namespace AddMagma.EMagma
section RankAndCounterexample

/-- When `A` is a subsingleton (empty or single-generator), `EMagma.gen φ` is injective for every
`φ : A → FreeAddMagma A`. -/
theorem gen_injective_of_subsingleton {A : Type u} [Subsingleton A] (φ : A → FreeAddMagma A) :
    Function.Injective (gen φ) := fun _ _ _ ↦ Subsingleton.elim _ _

/-- When `φ = FreeAddMagma.of`, `EMagma.gen φ` is injective. -/
theorem gen_injective_of_eq_of {A : Type u} {φ : A → FreeAddMagma A} (h : φ = FreeAddMagma.of) :
    Function.Injective (gen φ) := by
  subst h; exact fun _ _ hgen ↦ FreeAddMagma.of_injective (congrArg (equivFreeOfId A) hgen)

/-- Concrete two-generator E-form mapping `Bool → FreeAddMagma Bool` sending `false` to
`of false + of true` and `true` to `(of false + of true) + of true`, witnessing that `EMagma.gen φ`
need not be injective. -/
def rankCounterexamplePhi : Bool → FreeAddMagma Bool
  | false => FreeAddMagma.of false + FreeAddMagma.of true
  | true => (FreeAddMagma.of false + FreeAddMagma.of true) + FreeAddMagma.of true

lemma rankCounterexamplePhi_def (b : Bool) : rankCounterexamplePhi b =
    match b with
    | false => FreeAddMagma.of false + FreeAddMagma.of true
    | true => (FreeAddMagma.of false + FreeAddMagma.of true) + FreeAddMagma.of true := rfl
@[simp, grind =] theorem rankCounterexamplePhi_false :
    rankCounterexamplePhi false = FreeAddMagma.of false + FreeAddMagma.of true := rfl
@[simp, grind =] theorem rankCounterexamplePhi_true :
    rankCounterexamplePhi true =
      (FreeAddMagma.of false + FreeAddMagma.of true) + FreeAddMagma.of true := rfl

/-- `rankCounterexamplePhi` satisfies `FreeAddMagma.IsEForm`. -/
theorem isEForm_rankCounterexamplePhi : FreeAddMagma.IsEForm rankCounterexamplePhi := by
  rw [FreeAddMagma.isEForm_def]; refine ⟨fun b₁ b₂ h ↦ ?_, fun b ↦ by cases b <;> simp⟩
  cases b₁ <;> cases b₂
  · rfl
  · exact (FreeAddMagma.of_ne_add false _ _ (FreeAddMagma.add_eq_add_iff.mp h).1).elim
  · exact (FreeAddMagma.add_ne_of _ _ false (FreeAddMagma.add_eq_add_iff.mp h).1).elim
  · rfl

/-- In `EMagma rankCounterexamplePhi`, `[true] = ([false] + [true]) + [true] = [false]`. -/
theorem gen_rankCounterexamplePhi_false_eq_true :
    gen rankCounterexamplePhi false = gen rankCounterexamplePhi true := by
  have hf : gen rankCounterexamplePhi false =
      gen rankCounterexamplePhi false + gen rankCounterexamplePhi true := by
    have h := gen_eq_proj_apply rankCounterexamplePhi false
    rwa [rankCounterexamplePhi_false, map_add, proj_of, proj_of] at h
  have ht : gen rankCounterexamplePhi true =
      (gen rankCounterexamplePhi false + gen rankCounterexamplePhi true) +
        gen rankCounterexamplePhi true := by
    have h := gen_eq_proj_apply rankCounterexamplePhi true
    rwa [rankCounterexamplePhi_true, map_add, map_add, proj_of, proj_of] at h
  rw [← hf] at ht; exact hf.trans ht.symm

/-- `EMagma.gen rankCounterexamplePhi` is not injective, despite `rankCounterexamplePhi` being in
E-form. -/
theorem not_injective_gen_rankCounterexamplePhi :
    ¬ Function.Injective (gen rankCounterexamplePhi) := fun hinj ↦
  Bool.false_ne_true (hinj gen_rankCounterexamplePhi_false_eq_true)

/-- Irreparable refutation of Lemma 8.8: the generator projection `EMagma.gen φ` is not in
general injective for E-form mappings `φ : B → FreeAddMagma B` on finite types `B`. -/
theorem not_forall_isEForm_injective_gen :
    ¬ ∀ {B : Type} [Finite B] (φ : B → FreeAddMagma B),
      FreeAddMagma.IsEForm φ → Function.Injective (gen φ) :=
  fun H ↦ not_injective_gen_rankCounterexamplePhi
    (H rankCounterexamplePhi isEForm_rankCounterexamplePhi)

/-- `EMagma rankCounterexamplePhi` collapses to a single element. -/
instance instSubsingletonRankCounterexample : Subsingleton (EMagma rankCounterexamplePhi) := by
  have hadd : gen rankCounterexamplePhi false + gen rankCounterexamplePhi false =
      gen rankCounterexamplePhi false := by
    have h := gen_eq_proj_apply rankCounterexamplePhi false
    rw [rankCounterexamplePhi_false, map_add, proj_of, proj_of,
      ← gen_rankCounterexamplePhi_false_eq_true] at h
    exact h.symm
  have hall : ∀ t : FreeAddMagma Bool,
      proj rankCounterexamplePhi t = gen rankCounterexamplePhi false := fun t ↦ by
    induction t using FreeAddMagma.recOnAdd with
    | ih1 b => cases b; exacts [rfl, gen_rankCounterexamplePhi_false_eq_true.symm]
    | ih2 u v ihu ihv => rw [map_add, ihu, ihv, hadd]
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  obtain ⟨t₁, rfl⟩ := proj_surjective rankCounterexamplePhi z₁
  obtain ⟨t₂, rfl⟩ := proj_surjective rankCounterexamplePhi z₂
  exact (hall t₁).trans (hall t₂).symm

/-- Explicit isomorphism between `EMagma rankCounterexamplePhi` and the trivial magma `PUnit`. -/
def rankCounterexampleEquivPUnit : EMagma rankCounterexamplePhi ≃+ PUnit :=
  AddEquiv.punitOfSubsingleton _ (gen rankCounterexamplePhi false)

/-- `EMagma rankCounterexamplePhi` is isomorphic to `PUnit`. -/
theorem nonempty_rankCounterexample_equiv_punit :
    Nonempty (EMagma rankCounterexamplePhi ≃+ PUnit) := ⟨rankCounterexampleEquivPUnit⟩

end RankAndCounterexample
end AddMagma.EMagma

/-! ### 3. Free Magma Automorphisms, Conjugation of Mappings, and $\mathbb{E}$-Magma Isomorphisms -/

namespace FreeAddMagma
open _root_.FreeAddMagma
section Conjugation

/-- Every additive isomorphism `g : FreeAddMagma α ≃+ FreeAddMagma β` sends each generator `of a`
to a generator `of b`. -/
theorem exists_of_eq_apply {α β : Type*} (g : FreeAddMagma α ≃+ FreeAddMagma β) (a : α) :
    ∃ b : β, g (of a) = of b := by
  have hmem : g (of a) ∈ AddMagma.indecSet (FreeAddMagma β) := by
    rw [← AddEquiv.image_indecSet g, indecSet_eq_range_of]; exact ⟨of a, ⟨a, rfl⟩, rfl⟩
  rw [indecSet_eq_range_of] at hmem; obtain ⟨b, hb⟩ := hmem; exact ⟨b, hb.symm⟩

/-- Bijection between equivalences of generator types `A ≃ B` and additive magma isomorphisms
`FreeAddMagma A ≃+ FreeAddMagma B`, given forward by `FreeAddMagma.mapEquiv` and backward by
restriction to indecomposable generators. -/
noncomputable def equivEquivAddEquiv (A B : Type u) :
    (A ≃ B) ≃ (FreeAddMagma A ≃+ FreeAddMagma B) where
  toFun := mapEquiv
  invFun g :=
    { toFun := fun a ↦ Classical.choose (exists_of_eq_apply g a)
      invFun := fun b ↦ Classical.choose (exists_of_eq_apply g.symm b)
      left_inv := fun a ↦ of_injective <| by
        have ha := Classical.choose_spec (exists_of_eq_apply g a)
        have hb := Classical.choose_spec (exists_of_eq_apply g.symm
          (Classical.choose (exists_of_eq_apply g a)))
        rw [← hb, ← ha, g.symm_apply_apply]
      right_inv := fun b ↦ of_injective <| by
        have hb := Classical.choose_spec (exists_of_eq_apply g.symm b)
        have ha := Classical.choose_spec (exists_of_eq_apply g
          (Classical.choose (exists_of_eq_apply g.symm b)))
        rw [← ha, ← hb, g.apply_symm_apply] }
  left_inv e := Equiv.ext fun a ↦ of_injective <|
    (Classical.choose_spec (exists_of_eq_apply (mapEquiv e) a)).symm.trans (mapEquiv_of e a)
  right_inv g := AddEquiv.ext fun x ↦ by
    induction x using FreeAddMagma.recOnAdd with
    | ih1 a => exact (Classical.choose_spec (exists_of_eq_apply g a)).symm
    | ih2 u v ihu ihv =>
      change map _ (u + v) = g (u + v); rw [map_add, map_add]; exact congrArg₂ (· + ·) ihu ihv

@[simp, grind =] theorem equivEquivAddEquiv_apply (A B : Type u) (e : A ≃ B) :
    equivEquivAddEquiv A B e = mapEquiv e := rfl
@[simp, grind =] theorem of_equivEquivAddEquiv_symm_apply (A B : Type u)
    (g : FreeAddMagma A ≃+ FreeAddMagma B) (a : A) :
    of ((equivEquivAddEquiv A B).symm g a) = g (of a) :=
  (Classical.choose_spec (exists_of_eq_apply g a)).symm
@[simp, grind =] theorem map_equivEquivAddEquiv_symm (A B : Type u)
    (g : FreeAddMagma A ≃+ FreeAddMagma B) (x : FreeAddMagma A) :
    map ((equivEquivAddEquiv A B).symm g) x = g x :=
  DFunLike.congr_fun ((equivEquivAddEquiv A B).apply_symm_apply g) x

/-- Two mappings `φ : A → FreeAddMagma A` and `ψ : B → FreeAddMagma B` are conjugated if there is a
bijection `e : A ≃ B` such that `FreeAddMagma.map e (φ a) = ψ (e a)` for every `a : A`. -/
def AreConjugated {A B : Type u} (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) : Prop :=
  ∃ e : A ≃ B, ∀ a : A, map e (φ a) = ψ (e a)
lemma areConjugated_def {A B : Type u} (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) :
    AreConjugated φ ψ ↔ ∃ e : A ≃ B, ∀ a : A, map e (φ a) = ψ (e a) := Iff.rfl

/-- Commutative-diagram characterization of `AreConjugated`: `φ` and `ψ` are conjugated iff there
exists a free magma isomorphism `g : FreeAddMagma A ≃+ FreeAddMagma B` sending each generator
`of a` to a generator `of b` with `g (φ a) = ψ b`. -/
theorem areConjugated_iff_exists_addEquiv {A B : Type u}
    (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B) :
    AreConjugated φ ψ ↔ ∃ g : FreeAddMagma A ≃+ FreeAddMagma B,
      ∀ a : A, ∃ b : B, g (of a) = of b ∧ g (φ a) = ψ b := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨mapEquiv e, fun a ↦ ⟨e a, rfl, he a⟩⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  refine ⟨(equivEquivAddEquiv A B).symm g, fun a ↦ ?_⟩
  obtain ⟨b, hb_of, hb_φ⟩ := hg a
  have heb : (equivEquivAddEquiv A B).symm g a = b :=
    of_injective ((of_equivEquivAddEquiv_symm_apply A B g a).trans hb_of)
  rw [map_equivEquivAddEquiv_symm, heb, hb_φ]

private lemma map_id_eq {α : Type*} (x : FreeAddMagma α) : map id x = x := by
  induction x using FreeAddMagma.recOnAdd with
  | ih1 _ => rfl
  | ih2 _ _ ihu ihv => rw [map_add, ihu, ihv]

private lemma map_comp_eq {α β γ : Type*} (f : α → β) (g : β → γ) (x : FreeAddMagma α) :
    map g (map f x) = map (g ∘ f) x := by
  induction x using FreeAddMagma.recOnAdd with
  | ih1 _ => rfl
  | ih2 _ _ ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]

/-- `AreConjugated` is reflexive. -/
theorem AreConjugated.refl {A : Type u} (φ : A → FreeAddMagma A) : AreConjugated φ φ :=
  ⟨Equiv.refl A, fun a ↦ map_id_eq (φ a)⟩

/-- `AreConjugated` is symmetric. -/
theorem AreConjugated.symm {A B : Type u} {φ : A → FreeAddMagma A} {ψ : B → FreeAddMagma B}
    (h : AreConjugated φ ψ) : AreConjugated ψ φ := by
  obtain ⟨e, he⟩ := h; refine ⟨e.symm, fun b ↦ ?_⟩
  have h1 := congrArg (map e.symm) (he (e.symm b))
  rw [map_comp_eq, Equiv.symm_comp_self, map_id_eq, e.apply_symm_apply] at h1; exact h1.symm

/-- `AreConjugated` is transitive. -/
theorem AreConjugated.trans {A B C : Type u} {φ : A → FreeAddMagma A} {ψ : B → FreeAddMagma B}
    {χ : C → FreeAddMagma C} (h₁ : AreConjugated φ ψ) (h₂ : AreConjugated ψ χ) :
    AreConjugated φ χ := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂; refine ⟨e₁.trans e₂, fun a ↦ ?_⟩
  change map (e₂ ∘ e₁) (φ a) = χ (e₂ (e₁ a)); rw [← map_comp_eq, he₁, he₂]

/-- `IsEForm` is preserved under conjugation of mappings. -/
theorem IsEForm.of_areConjugated {A B : Type u} {φ : A → FreeAddMagma A}
    {ψ : B → FreeAddMagma B} (hφ : IsEForm φ) (h : AreConjugated φ ψ) : IsEForm ψ := by
  obtain ⟨hinj, hvar⟩ := (isEForm_def φ).mp hφ; obtain ⟨e, he⟩ := h; rw [isEForm_def]
  refine ⟨fun b₁ b₂ hb ↦ ?_, fun b ↦ ?_⟩
  · have hmap : mapEquiv e (φ (e.symm b₁)) = mapEquiv e (φ (e.symm b₂)) := by
      change map e (φ (e.symm b₁)) = map e (φ (e.symm b₂))
      rw [he, he, e.apply_symm_apply, e.apply_symm_apply, hb]
    exact e.symm.injective (hinj ((mapEquiv e).injective hmap))
  · have hEq : ψ b = map e (φ (e.symm b)) := by rw [he, e.apply_symm_apply]
    rw [hEq, varSet_map]; exact ⟨e.symm b, hvar (e.symm b), e.apply_symm_apply b⟩

/-- Conjugated mappings satisfy `IsEForm` simultaneously. -/
theorem AreConjugated.isEForm_iff {A B : Type u} {φ : A → FreeAddMagma A}
    {ψ : B → FreeAddMagma B} (h : AreConjugated φ ψ) : IsEForm φ ↔ IsEForm ψ :=
  ⟨fun hφ ↦ hφ.of_areConjugated h, fun hψ ↦ hψ.of_areConjugated h.symm⟩

/-- Constant single-generator mappings `Unit → CyclicFreeAddMagma` are conjugated iff their target
terms are equal. -/
@[simp] theorem areConjugated_const_unit_iff {x y : CyclicFreeAddMagma} :
    AreConjugated (fun _ : Unit ↦ x) (fun _ : Unit ↦ y) ↔ x = y := by
  refine ⟨?_, fun h ↦ h ▸ AreConjugated.refl _⟩; rintro ⟨e, he⟩
  have he_id : (e : Unit → Unit) = id := funext fun _ ↦ Subsingleton.elim _ _
  have h1 := he (); rwa [he_id, map_id_eq] at h1

/-- Two generator inclusions `FreeAddMagma.of` on `A` and `B` are conjugated iff `Nonempty (A ≃ B)`.
-/
theorem areConjugated_of_iff_nonempty_equiv (A B : Type u) :
    AreConjugated (@of A) (@of B) ↔ Nonempty (A ≃ B) :=
  ⟨fun ⟨e, _⟩ ↦ ⟨e⟩, fun ⟨e⟩ ↦ ⟨e, fun _ ↦ rfl⟩⟩

end Conjugation
end FreeAddMagma

namespace AddMagma.EMagma
section ConjugationIso

private lemma lift_gen_comp_eq_proj_map {A B : Type u} (ψ : B → FreeAddMagma B) (f : A → B)
    (x : FreeAddMagma A) :
    FreeAddMagma.lift (fun a ↦ gen ψ (f a)) x = proj ψ (FreeAddMagma.map f x) := by
  induction x using FreeAddMagma.recOnAdd with
  | ih1 _ => rfl
  | ih2 _ _ ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]

/-- Additive magma isomorphism `EMagma φ ≃+ EMagma ψ` induced by a conjugation `e : A ≃ B`
satisfying `FreeAddMagma.map e (φ a) = ψ (e a)` for all `a : A`. -/
def equivOfConjugation {A B : Type u} {φ : A → FreeAddMagma A} {ψ : B → FreeAddMagma B}
    (e : A ≃ B) (h : ∀ a : A, FreeAddMagma.map e (φ a) = ψ (e a)) : EMagma φ ≃+ EMagma ψ :=
  have hsymm : ∀ b : B, FreeAddMagma.map e.symm (ψ b) = φ (e.symm b) := fun b ↦ by
    have hb := congrArg (FreeAddMagma.map e.symm) (h (e.symm b))
    rw [FreeAddMagma.map_comp_eq, Equiv.symm_comp_self, FreeAddMagma.map_id_eq,
      e.apply_symm_apply] at hb; exact hb.symm
  let toHom : EMagma φ →ₙ+ EMagma ψ := lift φ (fun a ↦ gen ψ (e a)) fun a ↦ by
    rw [lift_gen_comp_eq_proj_map, h a, ← gen_eq_proj_apply]
  let invHom : EMagma ψ →ₙ+ EMagma φ := lift ψ (fun b ↦ gen φ (e.symm b)) fun b ↦ by
    rw [lift_gen_comp_eq_proj_map, hsymm b, ← gen_eq_proj_apply]
  have hleft : invHom.comp toHom = AddHom.id _ := by
    ext a; change invHom (gen ψ (e a)) = gen φ a; rw [lift_gen, e.symm_apply_apply]
  have hright : toHom.comp invHom = AddHom.id _ := by
    ext b; change toHom (gen φ (e.symm b)) = gen ψ b; rw [lift_gen, e.apply_symm_apply]
  { toFun := toHom, invFun := invHom
    left_inv := fun z ↦ DFunLike.congr_fun hleft z
    right_inv := fun w ↦ DFunLike.congr_fun hright w
    map_add' := map_add toHom }

@[simp, grind =] theorem equivOfConjugation_proj {A B : Type u} {φ : A → FreeAddMagma A}
    {ψ : B → FreeAddMagma B} (e : A ≃ B) (h : ∀ a : A, FreeAddMagma.map e (φ a) = ψ (e a))
    (x : FreeAddMagma A) :
    equivOfConjugation e h (proj φ x) = proj ψ (FreeAddMagma.map e x) :=
  lift_gen_comp_eq_proj_map ψ e x
theorem equivOfConjugation_gen {A B : Type u} {φ : A → FreeAddMagma A} {ψ : B → FreeAddMagma B}
    (e : A ≃ B) (h : ∀ a : A, FreeAddMagma.map e (φ a) = ψ (e a)) (a : A) :
    equivOfConjugation e h (gen φ a) = gen ψ (e a) := rfl
@[simp, grind =] theorem equivOfConjugation_symm_proj {A B : Type u} {φ : A → FreeAddMagma A}
    {ψ : B → FreeAddMagma B} (e : A ≃ B) (h : ∀ a : A, FreeAddMagma.map e (φ a) = ψ (e a))
    (y : FreeAddMagma B) :
    (equivOfConjugation e h).symm (proj ψ y) = proj φ (FreeAddMagma.map e.symm y) :=
  lift_gen_comp_eq_proj_map φ e.symm y

/-- Conjugated mappings yield isomorphic $\mathbb{E}$-magmas. -/
theorem nonempty_equiv_of_areConjugated {A B : Type u} {φ : A → FreeAddMagma A}
    {ψ : B → FreeAddMagma B} (h : FreeAddMagma.AreConjugated φ ψ) :
    Nonempty (EMagma φ ≃+ EMagma ψ) :=
  let ⟨e, he⟩ := h; ⟨equivOfConjugation e he⟩

/-- Any additive isomorphism `e : EMagma φ ≃+ EMagma ψ` between E-form $\mathbb{E}$-magmas induces
a canonical bijection `fixedSet φ ≃ fixedSet ψ` via their indecomposable elements. -/
noncomputable def fixedSetEquivOfEquiv {A B : Type u} {φ : A → FreeAddMagma A}
    {ψ : B → FreeAddMagma B} (hφ : FreeAddMagma.IsEForm φ) (hψ : FreeAddMagma.IsEForm ψ)
    (e : EMagma φ ≃+ EMagma ψ) : fixedSet φ ≃ fixedSet ψ :=
  let eind : indecSet (EMagma φ) ≃ indecSet (EMagma ψ) :=
    { toFun := fun x ↦ ⟨e x.1, (AddEquiv.isIndecomposable_iff e).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (AddEquiv.isIndecomposable_iff e.symm).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  (fixedSetEquivIndecSet hφ).trans (eind.trans (fixedSetEquivIndecSet hψ).symm)

theorem gen_fixedSetEquivOfEquiv {A B : Type u} {φ : A → FreeAddMagma A}
    {ψ : B → FreeAddMagma B} (hφ : FreeAddMagma.IsEForm φ) (hψ : FreeAddMagma.IsEForm ψ)
    (e : EMagma φ ≃+ EMagma ψ) (a : fixedSet φ) :
    gen ψ (fixedSetEquivOfEquiv hφ hψ e a).1 = e (gen φ a.1) :=
  congrArg Subtype.val <| (fixedSetEquivIndecSet hψ).apply_symm_apply
    ⟨e (gen φ a.1),
      (AddEquiv.isIndecomposable_iff e).mpr (isIndecomposable_gen_of_mem_fixedSet hφ a.2)⟩

/-- When `φ` is in E-form and the right-hand mapping is `FreeAddMagma.of`, `EMagma φ` and
`EMagma (@FreeAddMagma.of B)` are isomorphic iff `φ` and `FreeAddMagma.of` are conjugated. -/
theorem nonempty_equiv_of_right_iff_areConjugated {A B : Type u} {φ : A → FreeAddMagma A}
    (hφ : FreeAddMagma.IsEForm φ) :
    Nonempty (EMagma φ ≃+ EMagma (@FreeAddMagma.of B)) ↔
      FreeAddMagma.AreConjugated φ (@FreeAddMagma.of B) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, nonempty_equiv_of_areConjugated⟩
  have hfreeB : IsFree (EMagma (@FreeAddMagma.of B)) := ⟨B, ⟨equivFreeOfId B⟩⟩
  have hφ_of : φ = FreeAddMagma.of := (isFree_iff_eq_of hφ).mp (hfreeB.of_equiv f.symm)
  subst hφ_of
  let g : FreeAddMagma A ≃+ FreeAddMagma B :=
    (equivFreeOfId A).symm.trans (f.trans (equivFreeOfId B))
  exact ⟨(FreeAddMagma.equivEquivAddEquiv A B).symm g, fun _ ↦ rfl⟩

/-- Free $\mathbb{E}$-magmas `EMagma (@FreeAddMagma.of A)` and `EMagma (@FreeAddMagma.of B)` are
isomorphic iff their identity mappings are conjugated. -/
theorem nonempty_equiv_of_iff_areConjugated (A B : Type u) :
    Nonempty (EMagma (@FreeAddMagma.of A) ≃+ EMagma (@FreeAddMagma.of B)) ↔
      FreeAddMagma.AreConjugated (@FreeAddMagma.of A) (@FreeAddMagma.of B) :=
  nonempty_equiv_of_right_iff_areConjugated (FreeAddMagma.isEForm_of A)

end ConjugationIso
end AddMagma.EMagma

/-! ### 4. Cyclic $\mathbb{E}$-Magmas $\mathcal{C}_x$ and Single-Generator Counterexample -/

namespace CyclicFreeAddMagma

/-- Left cyclic counterexample term $2 + (2 + 2) = (1 + 1) + ((1 + 1) + (1 + 1))$ in $\mathbb{M}$.
-/
def cyclicCounterexampleLeft : CyclicFreeAddMagma := two + (two + two)
lemma cyclicCounterexampleLeft_def : cyclicCounterexampleLeft = two + (two + two) := rfl

/-- Right cyclic counterexample term $(1 + 2) + (1 + 2) = (1 + (1 + 1)) + (1 + (1 + 1))$ in
$\mathbb{M}$. -/
def cyclicCounterexampleRight : CyclicFreeAddMagma := (gen + two) + (gen + two)
lemma cyclicCounterexampleRight_def :
    cyclicCounterexampleRight = (gen + two) + (gen + two) := rfl

/-- `cyclicCounterexampleLeft` and `cyclicCounterexampleRight` are distinct elements of
`CyclicFreeAddMagma`. -/
theorem cyclicCounterexampleLeft_ne_right :
    cyclicCounterexampleLeft ≠ cyclicCounterexampleRight := fun h ↦ by
  rw [cyclicCounterexampleLeft_def, cyclicCounterexampleRight_def] at h
  have hlen := congrArg FreeAddMagma.pnatLength (FreeAddMagma.add_eq_add_iff.mp h).1
  revert hlen; decide

/-- The constant E-form mappings on `Unit` associated to `cyclicCounterexampleLeft` and
`cyclicCounterexampleRight` are not conjugated. -/
theorem not_areConjugated_cyclicCounterexample :
    ¬ FreeAddMagma.AreConjugated (fun _ : Unit ↦ cyclicCounterexampleLeft)
      (fun _ : Unit ↦ cyclicCounterexampleRight) := by
  rw [FreeAddMagma.areConjugated_const_unit_iff]; exact cyclicCounterexampleLeft_ne_right

end CyclicFreeAddMagma

namespace AddMagma.CyclicEquidecMagma
section PositiveResults

theorem proj_gen (x : CyclicFreeAddMagma) : proj x CyclicFreeAddMagma.gen = gen x := rfl

/-- The first cyclic equidecomposable magma $\mathcal{C}_1 = \mathbb{E}(1 \approx 1)$ is
canonically isomorphic to the cyclic free magma $\mathbb{M}$ (`CyclicFreeAddMagma`). -/
def oneEquivCyclicFree : CyclicEquidecMagma CyclicFreeAddMagma.gen ≃+ CyclicFreeAddMagma :=
  let toHom : CyclicEquidecMagma CyclicFreeAddMagma.gen →ₙ+ CyclicFreeAddMagma :=
    EMagma.lift (fun _ : Unit ↦ CyclicFreeAddMagma.gen)
      (fun _ ↦ CyclicFreeAddMagma.gen) (fun _ ↦ rfl)
  let invHom : CyclicFreeAddMagma →ₙ+ CyclicEquidecMagma CyclicFreeAddMagma.gen :=
    proj CyclicFreeAddMagma.gen
  have hleft : invHom.comp toHom = AddHom.id _ := by apply EMagma.hom_ext; intro u; cases u; rfl
  have hright : toHom.comp invHom = AddHom.id _ := by ext u; cases u; rfl
  { toFun := toHom, invFun := invHom
    left_inv := fun z ↦ DFunLike.congr_fun hleft z
    right_inv := fun x ↦ DFunLike.congr_fun hright x
    map_add' := map_add toHom }

@[simp, grind =] theorem oneEquivCyclicFree_proj (x : CyclicFreeAddMagma) :
    oneEquivCyclicFree (proj CyclicFreeAddMagma.gen x) = x := oneEquivCyclicFree.right_inv x
theorem oneEquivCyclicFree_gen :
    oneEquivCyclicFree (gen CyclicFreeAddMagma.gen) = CyclicFreeAddMagma.gen := rfl
@[simp, grind =] theorem oneEquivCyclicFree_symm_apply (x : CyclicFreeAddMagma) :
    oneEquivCyclicFree.symm x = proj CyclicFreeAddMagma.gen x := rfl

/-- $\mathcal{C}_2 = \mathbb{E}(1 \approx 1 + 1)$ is a subsingleton. -/
instance instSubsingletonTwo : Subsingleton (CyclicEquidecMagma CyclicFreeAddMagma.two) := by
  have hproj : proj CyclicFreeAddMagma.two CyclicFreeAddMagma.two =
      gen CyclicFreeAddMagma.two + gen CyclicFreeAddMagma.two := by
    rw [congrArg (proj CyclicFreeAddMagma.two) CyclicFreeAddMagma.two_def, map_add, proj_gen]
  have hg : gen CyclicFreeAddMagma.two + gen CyclicFreeAddMagma.two =
      gen CyclicFreeAddMagma.two := ((gen_eq_proj_self _).trans hproj).symm
  have hall : ∀ t : CyclicFreeAddMagma,
      proj CyclicFreeAddMagma.two t = gen CyclicFreeAddMagma.two := fun t ↦ by
    induction t using FreeAddMagma.recOnAdd with
    | ih1 u => cases u; rfl
    | ih2 x y ihx ihy => rw [map_add, ihx, ihy, hg]
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t, proj CyclicFreeAddMagma.two t = z₁ := EMagma.proj_surjective _ z₁
  obtain ⟨t₂, ht₂⟩ : ∃ t, proj CyclicFreeAddMagma.two t = z₂ := EMagma.proj_surjective _ z₂
  rw [← ht₁, ← ht₂, hall t₁, hall t₂]

/-- Explicit isomorphism $\mathcal{C}_2 \cong \mathcal{I}$ between
`CyclicEquidecMagma CyclicFreeAddMagma.two` and `PUnit`. -/
def twoEquivPUnit : CyclicEquidecMagma CyclicFreeAddMagma.two ≃+ PUnit :=
  AddEquiv.punitOfSubsingleton _ (gen CyclicFreeAddMagma.two)

private lemma const_unit_eq_of_iff {x : CyclicFreeAddMagma} :
    (fun _ : Unit ↦ x) = @FreeAddMagma.of Unit ↔ x = CyclicFreeAddMagma.gen := by
  refine ⟨fun h ↦ congrFun h (), fun h ↦ ?_⟩; subst h; ext u; cases u; rfl

private lemma fixedSet_const_unit_eq_empty_iff {x : CyclicFreeAddMagma} :
    EMagma.fixedSet (fun _ : Unit ↦ x) = ∅ ↔ x ≠ CyclicFreeAddMagma.gen := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h hx ↦ h () hx, fun h u hu ↦ by cases u; exact h hu⟩

/-- A cyclic equidecomposable magma $\mathcal{C}_x$ is isomorphic to $\mathcal{C}_1$ iff
`x = CyclicFreeAddMagma.gen`. -/
theorem nonempty_equiv_gen_iff {x : CyclicFreeAddMagma} :
    Nonempty (CyclicEquidecMagma x ≃+ CyclicEquidecMagma CyclicFreeAddMagma.gen) ↔
      x = CyclicFreeAddMagma.gen := by
  have hgen_eq : (fun _ : Unit ↦ CyclicFreeAddMagma.gen) = @FreeAddMagma.of Unit :=
    const_unit_eq_of_iff.mpr rfl
  change Nonempty (EMagma (fun _ : Unit ↦ x) ≃+
    EMagma (fun _ : Unit ↦ CyclicFreeAddMagma.gen)) ↔ x = CyclicFreeAddMagma.gen
  rw [hgen_eq, EMagma.nonempty_equiv_of_right_iff_areConjugated (FreeAddMagma.isEForm_const_unit x),
    ← hgen_eq, FreeAddMagma.areConjugated_const_unit_iff]

/-- A cyclic equidecomposable magma $\mathcal{C}_x$ is free iff `x = CyclicFreeAddMagma.gen`. -/
theorem isFree_iff_eq_gen {x : CyclicFreeAddMagma} :
    IsFree (CyclicEquidecMagma x) ↔ x = CyclicFreeAddMagma.gen :=
  (EMagma.isFree_iff_eq_of (FreeAddMagma.isEForm_const_unit x)).trans const_unit_eq_of_iff

/-- A cyclic equidecomposable magma $\mathcal{C}_x$ has empty indecomposable set iff
`x ≠ CyclicFreeAddMagma.gen`. -/
theorem indecSet_eq_empty_iff_ne_gen {x : CyclicFreeAddMagma} :
    indecSet (CyclicEquidecMagma x) = ∅ ↔ x ≠ CyclicFreeAddMagma.gen :=
  (EMagma.indecSet_eq_empty_iff_fixedSet_eq_empty (FreeAddMagma.isEForm_const_unit x)).trans
    fixedSet_const_unit_eq_empty_iff

/-- Every cyclic equidecomposable magma $\mathcal{C}_x$ with `x ≠ CyclicFreeAddMagma.gen` has all
elements decomposable (i.e., is full), whereas $\mathcal{C}_1$ is not full. -/
theorem forall_isDecomposable_iff_ne_gen {x : CyclicFreeAddMagma} :
    (∀ z : CyclicEquidecMagma x, IsDecomposable z) ↔ x ≠ CyclicFreeAddMagma.gen :=
  (EMagma.forall_isDecomposable_iff_fixedSet_eq_empty (FreeAddMagma.isEForm_const_unit x)).trans
    fixedSet_const_unit_eq_empty_iff

end PositiveResults

section Counterexample

/-- Explicit additive magma isomorphism $\mathcal{C}_{2 + (2 + 2)} \simeq_+
\mathcal{C}_{(1 + 2) + (1 + 2)}$, sending `[1] ↦ [1 + 2]` forward and `[1] ↦ [2]` backward. -/
def counterexampleEquiv :
    CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleLeft ≃+
      CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleRight :=
  let L := CyclicFreeAddMagma.cyclicCounterexampleLeft
  let R := CyclicFreeAddMagma.cyclicCounterexampleRight
  let u : CyclicEquidecMagma R := gen R; let v : CyclicEquidecMagma R := u + (u + u)
  let a : CyclicEquidecMagma L := gen L; let b : CyclicEquidecMagma L := a + a
  have hprojR : proj R ((CyclicFreeAddMagma.gen + CyclicFreeAddMagma.two) +
      (CyclicFreeAddMagma.gen + CyclicFreeAddMagma.two)) = v + v := by
    rw [CyclicFreeAddMagma.two_def, map_add, map_add, map_add, proj_gen]
  have hu_eq : v + v = u := ((gen_eq_proj_self R).trans hprojR).symm
  have hprojL : proj L (CyclicFreeAddMagma.two +
      (CyclicFreeAddMagma.two + CyclicFreeAddMagma.two)) = b + (b + b) := by
    rw [CyclicFreeAddMagma.two_def, map_add, map_add, map_add, map_add, proj_gen]
  have ha_eq : b + (b + b) = a := ((gen_eq_proj_self L).trans hprojL).symm
  let toHom : CyclicEquidecMagma L →ₙ+ CyclicEquidecMagma R :=
    EMagma.lift (fun _ : Unit ↦ L) (fun _ ↦ v) fun _ ↦ by
      change v = (v + v) + ((v + v) + (v + v)); rw [hu_eq]
  let invHom : CyclicEquidecMagma R →ₙ+ CyclicEquidecMagma L :=
    EMagma.lift (fun _ : Unit ↦ R) (fun _ ↦ b) fun _ ↦ by
      change b = (b + (b + b)) + (b + (b + b)); rw [ha_eq]
  have hleft : invHom.comp toHom = AddHom.id _ := by
    apply EMagma.hom_ext; intro x; cases x
    change invHom (u + (u + u)) = a; rw [map_add, map_add]; exact ha_eq
  have hright : toHom.comp invHom = AddHom.id _ := by
    apply EMagma.hom_ext; intro x; cases x
    change toHom (a + a) = u; rw [map_add]; exact hu_eq
  { toFun := toHom, invFun := invHom
    left_inv := fun z ↦ DFunLike.congr_fun hleft z
    right_inv := fun w ↦ DFunLike.congr_fun hright w
    map_add' := map_add toHom }

theorem counterexampleEquiv_gen :
    counterexampleEquiv (gen CyclicFreeAddMagma.cyclicCounterexampleLeft) =
      gen CyclicFreeAddMagma.cyclicCounterexampleRight +
        (gen CyclicFreeAddMagma.cyclicCounterexampleRight +
          gen CyclicFreeAddMagma.cyclicCounterexampleRight) := rfl
theorem counterexampleEquiv_symm_gen :
    counterexampleEquiv.symm (gen CyclicFreeAddMagma.cyclicCounterexampleRight) =
      gen CyclicFreeAddMagma.cyclicCounterexampleLeft +
        gen CyclicFreeAddMagma.cyclicCounterexampleLeft := rfl

/-- Nonempty isomorphism witness between `CyclicEquidecMagma cyclicCounterexampleLeft` and
`CyclicEquidecMagma cyclicCounterexampleRight`. -/
theorem nonempty_counterexampleEquiv :
    Nonempty (CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleLeft ≃+
      CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleRight) :=
  ⟨counterexampleEquiv⟩

private def threeRuleOp : FreeAddMagma (Fin 3) → FreeAddMagma (Fin 3) → FreeAddMagma (Fin 3)
  | .of i, .of j =>
    if i = 0 ∧ j = 0 then .of 1 else if i = 1 ∧ j = 1 then .of 2
    else if i = 1 ∧ j = 2 then .of 0 else .of i + .of j
  | x, y => x + y

private def threeRuleUnOp :
    FreeAddMagma (Fin 3) → FreeAddMagma (Fin 3) × FreeAddMagma (Fin 3)
  | .of i => if i = 0 then (.of 1, .of 2) else if i = 1 then (.of 0, .of 0) else (.of 1, .of 1)
  | x + y => (x, y)

private lemma threeRuleUnOp_op (x y : FreeAddMagma (Fin 3)) :
    threeRuleUnOp (threeRuleOp x y) = (x, y) := by
  rcases x with i | ⟨x₁, x₂⟩
  · rcases y with j | ⟨y₁, y₂⟩
    · rcases i with ⟨_ | _ | _ | _, hi⟩ <;> try omega
      all_goals
        rcases j with ⟨_ | _ | _ | _, hj⟩ <;> try omega
        all_goals rfl
    · rfl
  · rfl

/-- In `CyclicEquidecMagma cyclicCounterexampleLeft`, `[1] ≠ [1] + [1]`. -/
theorem gen_ne_add_self_cyclicCounterexampleLeft :
    gen CyclicFreeAddMagma.cyclicCounterexampleLeft ≠
      gen CyclicFreeAddMagma.cyclicCounterexampleLeft +
        gen CyclicFreeAddMagma.cyclicCounterexampleLeft := by
  let addThree : Add (FreeAddMagma (Fin 3)) := ⟨threeRuleOp⟩
  have hequi : @IsEquidecAddMagma (FreeAddMagma (Fin 3)) addThree :=
    { eq_of_add_eq_add := fun {x y x' y'} h ↦ Prod.mk.inj <| by
        rw [← threeRuleUnOp_op x y, ← threeRuleUnOp_op x' y']
        exact congrArg threeRuleUnOp h }
  let evalThree : @AddHom (CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleLeft)
      (FreeAddMagma (Fin 3)) _ addThree :=
    @EMagma.lift Unit (FreeAddMagma (Fin 3)) addThree hequi
      (fun _ : Unit ↦ CyclicFreeAddMagma.cyclicCounterexampleLeft)
      (fun _ ↦ FreeAddMagma.of 0) (fun _ ↦ rfl)
  intro hEq
  have hval : evalThree (gen CyclicFreeAddMagma.cyclicCounterexampleLeft) =
      evalThree (gen CyclicFreeAddMagma.cyclicCounterexampleLeft +
        gen CyclicFreeAddMagma.cyclicCounterexampleLeft) := congrArg evalThree hEq
  have hmap : evalThree (gen CyclicFreeAddMagma.cyclicCounterexampleLeft +
      gen CyclicFreeAddMagma.cyclicCounterexampleLeft) = FreeAddMagma.of 1 :=
    evalThree.map_add' _ _
  have ha0 : evalThree (gen CyclicFreeAddMagma.cyclicCounterexampleLeft) = FreeAddMagma.of 0 := rfl
  rw [ha0, hmap] at hval
  exact absurd (FreeAddMagma.of_injective hval : (0 : Fin 3) = 1) (by decide)

/-- `CyclicEquidecMagma cyclicCounterexampleLeft` is nontrivial (has at least two elements). -/
instance instNontrivialCyclicCounterexampleLeft :
    Nontrivial (CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleLeft) :=
  ⟨⟨gen _, gen _ + gen _, gen_ne_add_self_cyclicCounterexampleLeft⟩⟩

/-- `CyclicEquidecMagma cyclicCounterexampleLeft` is infinite. -/
instance instInfiniteCyclicCounterexampleLeft :
    Infinite (CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleLeft) := by
  refine ⟨fun hfin ↦ ?_⟩
  have := @IsEquidecAddMagma.subsingleton_of_finite
    (CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleLeft) _ hfin inferInstance
  exact gen_ne_add_self_cyclicCounterexampleLeft (Subsingleton.elim _ _)

/-- `CyclicEquidecMagma cyclicCounterexampleRight` is nontrivial. -/
instance instNontrivialCyclicCounterexampleRight :
    Nontrivial (CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleRight) :=
  counterexampleEquiv.symm.toEquiv.nontrivial

/-- `CyclicEquidecMagma cyclicCounterexampleRight` is infinite. -/
instance instInfiniteCyclicCounterexampleRight :
    Infinite (CyclicEquidecMagma CyclicFreeAddMagma.cyclicCounterexampleRight) :=
  Infinite.of_injective counterexampleEquiv counterexampleEquiv.injective

/-- Cyclic equidecomposable magmas $\mathcal{C}_x$ and $\mathcal{C}_y$ need not satisfy
$\mathcal{C}_x \cong \mathcal{C}_y \iff x = y$, witnessed by `cyclicCounterexampleLeft` and
`cyclicCounterexampleRight`. -/
theorem not_forall_equiv_iff_eq :
    ¬ ∀ x y : CyclicFreeAddMagma,
      Nonempty (CyclicEquidecMagma x ≃+ CyclicEquidecMagma y) ↔ x = y := fun H ↦
  CyclicFreeAddMagma.cyclicCounterexampleLeft_ne_right
    ((H _ _).mp nonempty_counterexampleEquiv)

end Counterexample
end AddMagma.CyclicEquidecMagma

namespace AddMagma.EMagma

/-- `rankCounterexamplePhi` (`Bool`) and `fun _ : Unit ↦ CyclicFreeAddMagma.two` (`Unit`) have
isomorphic $\mathbb{E}$-magmas (`≃+ PUnit`). -/
def rankCounterexampleEquivTwo :
    EMagma rankCounterexamplePhi ≃+ EMagma (fun _ : Unit ↦ CyclicFreeAddMagma.two) :=
  (rankCounterexampleEquivPUnit : _ ≃+ PUnit.{1}).trans CyclicEquidecMagma.twoEquivPUnit.symm

/-- Nonempty isomorphism witness between `EMagma rankCounterexamplePhi` and
`EMagma (fun _ : Unit ↦ CyclicFreeAddMagma.two)`. -/
theorem nonempty_rankCounterexample_equiv_two :
    Nonempty (EMagma rankCounterexamplePhi ≃+
      EMagma (fun _ : Unit ↦ CyclicFreeAddMagma.two)) :=
  ⟨rankCounterexampleEquivTwo⟩

/-- Although `rankCounterexamplePhi` and `fun _ : Unit ↦ CyclicFreeAddMagma.two` are both in E-form
and yield isomorphic $\mathbb{E}$-magmas, they are not conjugated. -/
theorem not_areConjugated_rankCounterexample_two :
    ¬ FreeAddMagma.AreConjugated rankCounterexamplePhi
      (fun _ : Unit ↦ CyclicFreeAddMagma.two) := fun ⟨e, _⟩ ↦
  Bool.false_ne_true (e.injective (Subsingleton.elim (e false) (e true)))

/-- Irreparable refutation of Theorem 8.10's converse: isomorphic $\mathbb{E}$-magmas in E-form
need not come from conjugated mappings, even over finite generator types. -/
theorem not_forall_isEForm_equiv_iff_areConjugated :
    ¬ ∀ {A B : Type} [Finite A] [Finite B] (φ : A → FreeAddMagma A) (ψ : B → FreeAddMagma B),
      FreeAddMagma.IsEForm φ → FreeAddMagma.IsEForm ψ →
      (Nonempty (EMagma φ ≃+ EMagma ψ) ↔ FreeAddMagma.AreConjugated φ ψ) :=
  fun H ↦ not_areConjugated_rankCounterexample_two
    ((H rankCounterexamplePhi (fun _ : Unit ↦ CyclicFreeAddMagma.two)
      isEForm_rankCounterexamplePhi (FreeAddMagma.isEForm_const_unit _)).mp
      nonempty_rankCounterexample_equiv_two)

/-- Irreparable refutation of Theorem 8.10's converse on a single fixed finite generator type:
even on `Unit`, `EMagma φ ≃+ EMagma ψ` does not imply `FreeAddMagma.AreConjugated φ ψ`. -/
theorem not_forall_unit_isEForm_equiv_iff_areConjugated :
    ¬ ∀ (φ ψ : Unit → FreeAddMagma Unit),
      FreeAddMagma.IsEForm φ → FreeAddMagma.IsEForm ψ →
      (Nonempty (EMagma φ ≃+ EMagma ψ) ↔ FreeAddMagma.AreConjugated φ ψ) :=
  fun H ↦ CyclicFreeAddMagma.not_areConjugated_cyclicCounterexample
    ((H _ _ (FreeAddMagma.isEForm_const_unit _) (FreeAddMagma.isEForm_const_unit _)).mp
      CyclicEquidecMagma.nonempty_counterexampleEquiv)

end AddMagma.EMagma

end Papers.arxiv_2407_17698
