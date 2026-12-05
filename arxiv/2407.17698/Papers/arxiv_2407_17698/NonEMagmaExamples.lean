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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2407_17698.QuotientsAndCongruences

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Example 8.7: A Non-Finitely-Generated Equidecomposable Magma Presentation

Formalization under standard Lean axioms of Section 8, Example 8.7 (`\label{ExempNonEmagma}`,
lines 1055–1061) of Carles Cardó, *Equidecomposable magmas*, Algebra Universalis 81, 57 (2020),
`arXiv:2407.17698v1` (`equi.tex`).

Over the two-letter alphabet $\Sigma = \{p, q\}$ modeled by `Bool` (`false` = $p$, `true` = $q$),
the presented equidecomposable magma
$\langle \Sigma^* \mid x \approx px + qx,\; x \in \Sigma^* \rangle_\boxminus$ is modeled by
`NonEMagmaJT`. Every element is decomposable, the defining map $\Sigma^* \to \mathbb{M}_{\Sigma^*}$
is injective yet not in E-form, every finite subset of generators is redundant while some infinite
subsets are not, and the magma is neither finitely generated nor finitely presented.

## Main declarations

- **Presentation carrier and universal property**: `nonEMagmaJTRelSet`, `nonEMagmaJTMap`,
  `nonEMagmaJTMap_injective`, `not_mem_varSet_nonEMagmaJTMap`, `not_isEForm_nonEMagmaJTMap`,
  `NonEMagmaJT`, `NonEMagmaJT.instAdd`, `NonEMagmaJT.instIsEquidecAddMagma`,
  `NonEMagmaJT.proj`, `NonEMagmaJT.proj_surjective`, `NonEMagmaJT.gen`,
  `NonEMagmaJT.gen_eq_add`, `NonEMagmaJT.hom_ext`, `NonEMagmaJT.lift`.
- **Fullness (decomposability of every element)**: `NonEMagmaJT.isDecomposable_gen`,
  `NonEMagmaJT.forall_isDecomposable`, `NonEMagmaJT.add_surjective`,
  `NonEMagmaJT.indecSet_eq_empty`.
- **Normal-form equidecomposable model and generator injectivity**:
  `NonEMagmaJT.gen_injective`, `NonEMagmaJT.instNontrivial`, `NonEMagmaJT.instInfinite`.
- **Redundancy of finite generator subsets vs. infinite subsets**:
  `NonEMagmaJT.closure_diff_finset_eq_top`, `NonEMagmaJT.closure_diff_singleton_eq_top`,
  `NonEMagmaJT.exists_infinite_closure_diff_ne_top`.
- **Non-finite generation and non-finite presentability**:
  `NonEMagmaJT.not_exists_finite_closure_eq_top`,
  `NonEMagmaJT.not_isFinitelyPresentedEquidec`.

## Source correspondence

- `equi.tex` Section 8, Example 8.7 (`\label{ExempNonEmagma}`, lines 1055–1061):
  - Presentation $\langle \Sigma^* \mid x \approx px + qx \rangle_\boxminus$:
    `nonEMagmaJTRelSet`, `NonEMagmaJT`, `NonEMagmaJT.gen_eq_add`,
    `NonEMagmaJT.forall_isDecomposable`, `NonEMagmaJT.add_surjective`.
  - Injective non-E-form map $\Sigma^* \to \mathbb{M}_{\Sigma^*}$:
    `nonEMagmaJTMap`, `nonEMagmaJTMap_injective`, `not_mem_varSet_nonEMagmaJTMap`,
    `not_isEForm_nonEMagmaJTMap`.
  - Superfluity of every generator / every finite subset, and failure for infinite subsets:
    `NonEMagmaJT.closure_diff_finset_eq_top`, `NonEMagmaJT.closure_diff_singleton_eq_top`,
    `NonEMagmaJT.exists_infinite_closure_diff_ne_top`.
  - Non-finite generation and non-finite presentability:
    `NonEMagmaJT.not_exists_finite_closure_eq_top`,
    `NonEMagmaJT.not_isFinitelyPresentedEquidec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17698

/-! ### 1. Presentation Relations, Defining Map, and Carrier `NonEMagmaJT` -/

/-- The defining map `w ↦ of (false :: w) + of (true :: w)` from `List Bool` into
`FreeAddMagma (List Bool)`. -/
def nonEMagmaJTMap (w : List Bool) : FreeAddMagma (List Bool) :=
  _root_.FreeAddMagma.of (false :: w) + _root_.FreeAddMagma.of (true :: w)

lemma nonEMagmaJTMap_def (w : List Bool) :
    nonEMagmaJTMap w =
      _root_.FreeAddMagma.of (false :: w) + _root_.FreeAddMagma.of (true :: w) := by
  exact Eq.refl _

/-- The defining map `nonEMagmaJTMap` is injective on `List Bool`. -/
theorem nonEMagmaJTMap_injective : Function.Injective nonEMagmaJTMap := by
  intro w₁ w₂ h
  rw [nonEMagmaJTMap_def, nonEMagmaJTMap_def] at h
  have hL := (FreeAddMagma.add_eq_add_iff.mp h).1
  exact (List.cons.inj (FreeAddMagma.of_injective hL)).2

/-- No word `w` occurs in the variable set of `nonEMagmaJTMap w`. -/
theorem not_mem_varSet_nonEMagmaJTMap (w : List Bool) :
    w ∉ FreeAddMagma.varSet (nonEMagmaJTMap w) := by
  rw [nonEMagmaJTMap_def, FreeAddMagma.varSet_add, FreeAddMagma.varSet_of, FreeAddMagma.varSet_of]
  rintro (h | h) <;>
    exact Nat.ne_of_lt (Nat.lt_succ_self w.length) (congrArg List.length h)

/-- Although `nonEMagmaJTMap` is injective, it is not in E-form because `w ∉ varSet (φ w)`. -/
theorem not_isEForm_nonEMagmaJTMap : ¬ FreeAddMagma.IsEForm nonEMagmaJTMap := fun h ↦
  not_mem_varSet_nonEMagmaJTMap [] (((FreeAddMagma.isEForm_def _).mp h).2 [])

/-- The defining relation set `{(of w, of (false :: w) + of (true :: w)) | w : List Bool}` for
the equidecomposable magma $\langle \Sigma^* \mid x \approx px + qx \rangle_\boxminus$. -/
def nonEMagmaJTRelSet : Set (FreeAddMagma (List Bool) × FreeAddMagma (List Bool)) :=
  Set.range fun w : List Bool ↦
    (_root_.FreeAddMagma.of w,
      _root_.FreeAddMagma.of (false :: w) + _root_.FreeAddMagma.of (true :: w))

lemma nonEMagmaJTRelSet_def :
    nonEMagmaJTRelSet = Set.range fun w : List Bool ↦
      (_root_.FreeAddMagma.of w,
        _root_.FreeAddMagma.of (false :: w) + _root_.FreeAddMagma.of (true :: w)) := by
  exact Eq.refl _

/-- `nonEMagmaJTRelSet` coincides with the graph of `nonEMagmaJTMap` on generators. -/
theorem nonEMagmaJTRelSet_eq_range_map :
    nonEMagmaJTRelSet = Set.range fun w : List Bool ↦
      (_root_.FreeAddMagma.of w, nonEMagmaJTMap w) := by
  exact Eq.refl _

/-- The presented equidecomposable magma
$\langle \Sigma^* \mid x \approx px + qx,\; x \in \Sigma^* \rangle_\boxminus$ over
$\Sigma = \{\mathrm{false}, \mathrm{true}\}$. -/
def NonEMagmaJT : Type := AddMagma.PresentedEquidec (List Bool) nonEMagmaJTRelSet

namespace NonEMagmaJT

/-- Magma addition on `NonEMagmaJT`. -/
instance instAdd : Add NonEMagmaJT :=
  inferInstanceAs (Add (AddMagma.PresentedEquidec (List Bool) nonEMagmaJTRelSet))

/-- `NonEMagmaJT` is an equidecomposable additive magma. -/
instance instIsEquidecAddMagma : IsEquidecAddMagma NonEMagmaJT :=
  inferInstanceAs (IsEquidecAddMagma (AddMagma.PresentedEquidec (List Bool) nonEMagmaJTRelSet))

/-- Canonical isomorphism identifying `NonEMagmaJT` with its presentation carrier. -/
def equivPresented : NonEMagmaJT ≃+ AddMagma.PresentedEquidec (List Bool) nonEMagmaJTRelSet :=
  AddEquiv.refl _

/-- Canonical surjective projection `FreeAddMagma (List Bool) →ₙ+ NonEMagmaJT`. -/
def proj : FreeAddMagma (List Bool) →ₙ+ NonEMagmaJT :=
  AddMagma.PresentedEquidec.mk nonEMagmaJTRelSet

/-- The canonical projection `NonEMagmaJT.proj` is surjective. -/
theorem proj_surjective : Function.Surjective proj :=
  AddMagma.PresentedEquidec.mk_surjective nonEMagmaJTRelSet

/-- Canonical generator `[w]` of `NonEMagmaJT` indexed by `w : List Bool`. -/
def gen (w : List Bool) : NonEMagmaJT :=
  AddMagma.PresentedEquidec.of nonEMagmaJTRelSet w

@[simp, grind =] theorem proj_of (w : List Bool) : proj (_root_.FreeAddMagma.of w) = gen w := by
  exact Eq.refl _

/-- Defining decomposition identity `[w] = [false :: w] + [true :: w]` in `NonEMagmaJT`. -/
theorem gen_eq_add (w : List Bool) :
    gen w = gen (false :: w) + gen (true :: w) :=
  AddMagma.PresentedEquidec.mk_eq_of_mem ⟨w, rfl⟩

/-- Homomorphisms out of `NonEMagmaJT` are determined by their values on `NonEMagmaJT.gen`. -/
@[ext] theorem hom_ext {N : Type*} [Add N] {f g : NonEMagmaJT →ₙ+ N}
    (h : ∀ w : List Bool, f (gen w) = g (gen w)) : f = g :=
  AddMagma.PresentedEquidec.hom_ext h

/-- Universal property of `NonEMagmaJT` into any equidecomposable additive magma `N`. -/
def lift {N : Type*} [Add N] [IsEquidecAddMagma N] (f : List Bool → N)
    (hf : ∀ w : List Bool, f w = f (false :: w) + f (true :: w)) : NonEMagmaJT →ₙ+ N :=
  AddMagma.PresentedEquidec.lift nonEMagmaJTRelSet f <| by
    rintro _ ⟨w, rfl⟩
    exact hf w

@[simp, grind =] theorem lift_proj {N : Type*} [Add N] [IsEquidecAddMagma N] (f : List Bool → N)
    (hf : ∀ w : List Bool, f w = f (false :: w) + f (true :: w)) (t : FreeAddMagma (List Bool)) :
    lift f hf (proj t) = _root_.FreeAddMagma.lift f t := by
  exact Eq.refl _

theorem lift_gen {N : Type*} [Add N] [IsEquidecAddMagma N] (f : List Bool → N)
    (hf : ∀ w : List Bool, f w = f (false :: w) + f (true :: w)) (w : List Bool) :
    lift f hf (gen w) = f w := by
  exact Eq.refl _

/-! ### 2. Fullness (Decomposability of Every Element) -/

/-- Every generator `gen w` of `NonEMagmaJT` is decomposable. -/
theorem isDecomposable_gen (w : List Bool) : AddMagma.IsDecomposable (gen w) :=
  ⟨gen (false :: w), gen (true :: w), gen_eq_add w⟩

/-- Every element of `NonEMagmaJT` is decomposable (equivalently, `NonEMagmaJT` is full). -/
theorem forall_isDecomposable (z : NonEMagmaJT) : AddMagma.IsDecomposable z := by
  obtain ⟨t, rfl⟩ := proj_surjective z
  induction t using _root_.FreeAddMagma.recOnAdd with
  | ih1 w => exact isDecomposable_gen w
  | ih2 u v _ _ => rw [map_add]; exact AddMagma.isDecomposable_add (proj u) (proj v)

/-- Addition `NonEMagmaJT × NonEMagmaJT → NonEMagmaJT` is surjective. -/
theorem add_surjective :
    Function.Surjective (fun p : NonEMagmaJT × NonEMagmaJT ↦ p.1 + p.2) := fun z ↦ by
  obtain ⟨x, y, hxy⟩ := forall_isDecomposable z
  exact ⟨(x, y), hxy.symm⟩

/-- `NonEMagmaJT` has no indecomposable elements. -/
@[simp] theorem indecSet_eq_empty : AddMagma.indecSet NonEMagmaJT = ∅ := by
  ext z
  simp only [AddMagma.mem_indecSet, AddMagma.isIndecomposable_def, Set.mem_empty_iff_false,
    iff_false, not_not]
  exact forall_isDecomposable z

/-! ### 3. Normal-Form Equidecomposable Model and Generator Injectivity -/

private def normAdd :
    FreeAddMagma (List Bool) → FreeAddMagma (List Bool) → FreeAddMagma (List Bool)
  | .of (false :: w₁), .of (true :: w₂) =>
      if w₁ = w₂ then .of w₁ else .of (false :: w₁) + .of (true :: w₂)
  | x, y => x + y

private def normUnAdd :
    FreeAddMagma (List Bool) → FreeAddMagma (List Bool) × FreeAddMagma (List Bool)
  | .of w => (.of (false :: w), .of (true :: w))
  | x + y => (x, y)

private lemma normUnAdd_normAdd (x y : FreeAddMagma (List Bool)) :
    normUnAdd (normAdd x y) = (x, y) := by
  rcases x with w₁ | ⟨x₁, x₂⟩
  · rcases w₁ with _ | ⟨b₁, w₁⟩
    · rfl
    · cases b₁
      · rcases y with w₂ | ⟨y₁, y₂⟩
        · rcases w₂ with _ | ⟨b₂, w₂⟩
          · rfl
          · cases b₂
            · rfl
            · simp only [normAdd]
              split_ifs with hw
              · subst hw; rfl
              · rfl
        · rfl
      · rfl
  · rfl

private lemma normAdd_of_cons (w : List Bool) :
    normAdd (.of (false :: w)) (.of (true :: w)) = .of w := by
  simp [normAdd]

private structure NormalJTModel where
  term : FreeAddMagma (List Bool)

private instance instAddNormalJTModel : Add NormalJTModel where
  add x y := ⟨normAdd x.term y.term⟩

private instance instIsEquidecNormalJTModel : IsEquidecAddMagma NormalJTModel where
  eq_of_add_eq_add {x y x' y'} h := by
    have hterm : normAdd x.term y.term = normAdd x'.term y'.term :=
      congrArg NormalJTModel.term h
    have hun := congrArg normUnAdd hterm
    rw [normUnAdd_normAdd, normUnAdd_normAdd] at hun
    obtain ⟨hx, hy⟩ := Prod.mk.inj hun
    cases x; cases y; cases x'; cases y'
    simp only at hx hy
    subst hx; subst hy
    exact ⟨rfl, rfl⟩

private def toNormalModel : NonEMagmaJT →ₙ+ NormalJTModel :=
  lift (fun w ↦ ⟨_root_.FreeAddMagma.of w⟩) fun w ↦ by
    change (⟨_root_.FreeAddMagma.of w⟩ : NormalJTModel) = ⟨normAdd _ _⟩
    rw [normAdd_of_cons]

/-- The canonical generator map `NonEMagmaJT.gen : List Bool → NonEMagmaJT` is injective. -/
theorem gen_injective : Function.Injective gen := fun _ _ h ↦
  FreeAddMagma.of_injective (congrArg (fun z ↦ (toNormalModel z).term) h)

@[simp, grind =] theorem gen_inj {w₁ w₂ : List Bool} : gen w₁ = gen w₂ ↔ w₁ = w₂ :=
  gen_injective.eq_iff

/-- `NonEMagmaJT` is nontrivial. -/
instance instNontrivial : Nontrivial NonEMagmaJT :=
  ⟨⟨gen [], gen [false], fun h ↦ by simpa using gen_injective h⟩⟩

/-- `NonEMagmaJT` is infinite. -/
instance instInfinite : Infinite NonEMagmaJT :=
  Infinite.of_injective gen gen_injective

/-! ### 4. Generator Redundancy for Finite vs. Infinite Subsets -/

/-- Removing any finite subset of generators from `Set.range NonEMagmaJT.gen` still generates
all of `NonEMagmaJT`. -/
theorem closure_diff_finset_eq_top (F : Finset (List Bool)) :
    AddSubsemigroup.closure (Set.range gen \ (gen '' (F : Set (List Bool)))) = ⊤ := by
  let S : Set NonEMagmaJT := Set.range gen \ (gen '' (F : Set (List Bool)))
  let m : ℕ := F.sup List.length + 1
  have hgen_mem : ∀ k : ℕ, ∀ w : List Bool, m - w.length = k →
      gen w ∈ AddSubsemigroup.closure S := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have hlen : m ≤ w.length := Nat.sub_eq_zero_iff_le.mp hw
      refine AddSubsemigroup.subset_closure ⟨⟨w, rfl⟩, ?_⟩
      rintro ⟨v, hvF, hvw⟩
      have heq : v = w := gen_injective hvw
      subst heq
      have hle : v.length ≤ F.sup List.length := Finset.le_sup (f := List.length) hvF
      omega
    | succ k ih =>
      intro w hw
      rw [gen_eq_add w]
      exact add_mem (ih (false :: w) (by simp only [List.length_cons]; omega))
        (ih (true :: w) (by simp only [List.length_cons]; omega))
  refine (AddSubsemigroup.eq_top_iff' _).mpr fun z ↦ ?_
  obtain ⟨t, rfl⟩ := proj_surjective z
  induction t using _root_.FreeAddMagma.recOnAdd with
  | ih1 w => exact hgen_mem (m - w.length) w rfl
  | ih2 u v ihu ihv => rw [map_add]; exact add_mem ihu ihv

/-- Every individual generator `gen w` is superfluous in `Set.range NonEMagmaJT.gen`. -/
theorem closure_diff_singleton_eq_top (w : List Bool) :
    AddSubsemigroup.closure (Set.range gen \ {gen w}) = ⊤ := by
  simpa [Finset.coe_singleton, Set.image_singleton] using closure_diff_finset_eq_top {w}

private def hasNoPosAllFalse : FreeAddMagma (List Bool) → Prop
  | .of w => ∀ n : ℕ, w ≠ List.replicate (n + 1) false
  | x + y => hasNoPosAllFalse x ∧ hasNoPosAllFalse y

private lemma hasNoPosAllFalse_normAdd {x y : FreeAddMagma (List Bool)}
    (hx : hasNoPosAllFalse x) (hy : hasNoPosAllFalse y) :
    hasNoPosAllFalse (normAdd x y) := by
  rcases x with w₁ | ⟨x₁, x₂⟩
  · rcases w₁ with _ | ⟨b₁, w₁⟩
    · exact ⟨hx, hy⟩
    · cases b₁
      · rcases y with w₂ | ⟨y₁, y₂⟩
        · rcases w₂ with _ | ⟨b₂, w₂⟩
          · exact ⟨hx, hy⟩
          · cases b₂
            · exact ⟨hx, hy⟩
            · simp only [normAdd]
              split_ifs with hw
              · intro n hn
                exact hx (n + 1) (by rw [hn]; rfl)
              · exact ⟨hx, hy⟩
        · exact ⟨hx, hy⟩
      · exact ⟨hx, hy⟩
  · exact ⟨hx, hy⟩

/-- In contrast to finite subsets, there exists an infinite subset of generators whose removal
produces a proper submagma of `NonEMagmaJT`. -/
theorem exists_infinite_closure_diff_ne_top :
    ∃ I : Set (List Bool), I.Infinite ∧
      AddSubsemigroup.closure (Set.range gen \ (gen '' I)) ≠ ⊤ := by
  let I : Set (List Bool) := Set.range fun n : ℕ ↦ List.replicate (n + 1) false
  refine ⟨I, Set.infinite_range_of_injective (fun n₁ n₂ h ↦ by
      have hl := congrArg List.length h
      simp only [List.length_replicate] at hl
      omega), fun htop ↦ ?_⟩
  have hmem : gen [false] ∈ AddSubsemigroup.closure (Set.range gen \ (gen '' I)) :=
    htop.symm ▸ trivial
  have hinv : ∀ z ∈ AddSubsemigroup.closure (Set.range gen \ (gen '' I)),
      hasNoPosAllFalse (toNormalModel z).term := by
    intro z hz
    induction hz using AddSubsemigroup.closure_induction with
    | mem y hy =>
      obtain ⟨⟨w, rfl⟩, hnot⟩ := hy
      intro n hn
      exact hnot ⟨w, ⟨n, hn.symm⟩, rfl⟩
    | add a b _ _ iha ihb =>
      rw [map_add]
      exact hasNoPosAllFalse_normAdd iha ihb
  exact hinv (gen [false]) hmem 0 rfl

/-! ### 5. Non-Finite Generation and Non-Finite Presentability -/

private def maxWordLen : FreeAddMagma (List Bool) → ℕ
  | .of w => w.length
  | x + y => max (maxWordLen x) (maxWordLen y)

private lemma maxWordLen_normAdd_le (x y : FreeAddMagma (List Bool)) :
    maxWordLen (normAdd x y) ≤ max (maxWordLen x) (maxWordLen y) := by
  rcases x with w₁ | ⟨x₁, x₂⟩
  · rcases w₁ with _ | ⟨b₁, w₁⟩
    · exact le_rfl
    · cases b₁
      · rcases y with w₂ | ⟨y₁, y₂⟩
        · rcases w₂ with _ | ⟨b₂, w₂⟩
          · exact le_rfl
          · cases b₂
            · exact le_rfl
            · simp only [normAdd]
              split_ifs with hw
              · simp only [maxWordLen, List.length_cons]
                omega
              · exact le_rfl
        · exact le_rfl
      · exact le_rfl
  · exact le_rfl

/-- `NonEMagmaJT` is not finitely generated as an additive magma. -/
theorem not_exists_finite_closure_eq_top :
    ¬ ∃ S : Set NonEMagmaJT, S.Finite ∧ AddSubsemigroup.closure S = ⊤ := by
  rintro ⟨S, hS, htop⟩
  let M : ℕ := hS.toFinset.sup fun z ↦ maxWordLen (toNormalModel z).term
  have hbound : ∀ z ∈ AddSubsemigroup.closure S,
      maxWordLen (toNormalModel z).term ≤ M := by
    intro z hz
    induction hz using AddSubsemigroup.closure_induction with
    | mem y hy =>
      exact Finset.le_sup (f := fun z ↦ maxWordLen (toNormalModel z).term)
        (hS.mem_toFinset.mpr hy)
    | add a b _ _ iha ihb =>
      rw [map_add]
      exact (maxWordLen_normAdd_le _ _).trans (max_le iha ihb)
  have hmem : gen (List.replicate (M + 1) false) ∈ AddSubsemigroup.closure S :=
    htop.symm ▸ trivial
  have hle := hbound _ hmem
  change (List.replicate (M + 1) false).length ≤ M at hle
  rw [List.length_replicate] at hle
  omega

/-- `NonEMagmaJT` is not finitely presented as an equidecomposable magma. -/
theorem not_isFinitelyPresentedEquidec : ¬ AddMagma.IsFinitelyPresentedEquidec NonEMagmaJT := by
  rintro ⟨A, hA, R, -, ⟨e⟩⟩
  refine not_exists_finite_closure_eq_top
    ⟨Set.range fun a : A ↦ e.symm (AddMagma.PresentedEquidec.of R a), Set.finite_range _, ?_⟩
  refine (AddSubsemigroup.eq_top_iff' _).mpr fun z ↦ ?_
  obtain ⟨t, ht⟩ := AddMagma.PresentedEquidec.mk_surjective R (e z)
  have hmem : ∀ t : FreeAddMagma A, e.symm (AddMagma.PresentedEquidec.mk R t) ∈
      AddSubsemigroup.closure
        (Set.range fun a : A ↦ e.symm (AddMagma.PresentedEquidec.of R a)) := fun t ↦ by
    induction t using _root_.FreeAddMagma.recOnAdd with
    | ih1 a => exact AddSubsemigroup.subset_closure ⟨a, rfl⟩
    | ih2 u v ihu ihv =>
      rw [map_add, map_add]
      exact add_mem ihu ihv
  have hmem_t := hmem t
  rwa [ht, e.symm_apply_apply] at hmem_t

end NonEMagmaJT

end Papers.arxiv_2407_17698
