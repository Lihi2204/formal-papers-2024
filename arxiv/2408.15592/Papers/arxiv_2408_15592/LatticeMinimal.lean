module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Basic.Real.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Algebra.Field.ZMod
import TauCeti.Order.Chain

/-!
# General $r$-Minimal Codes Supported on Lattices

Formalization of Section 3 (intro, Section 3.2, Section 3.3) of Yang Xu, Haibin Kan, and
Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*
(`main.tex`, `lines 332–356`, `435–621`, `629–672`).

## Main declarations

- `exists_sup_eq_and_disjoint_of_le`, `exists_le_and_le_and_finrank_eq`.
- `LatticeSupport`: `HasLatticeLength`, `latticeRk`, `latticeSup`, `setSupport`,
  `IsSublinearSupport`, `supportSubmodule`, `IsSigmaMinimalSubcode`, `IsSigmaMinimalCode`,
  `IsSigmaMaximalSubcode`, `genLatticeWeight`, `nonMinimalCount` (`_def`/`_iff` API).
- Section 3.2: Lemma 3.1, Theorem 3.1 (`exists_subcode_finrank_sub_one_setSupport_ne`),
  Remark 3.1 (`genLatticeWeight_strictMono`), Theorem 3.2 (`isSigmaMinimalSubcode_tfae` + `iff`s),
  Theorem 3.3 (`isSigmaMinimalCode_tfae` + `iff`s), Proposition 3.1, Corollaries 3.1–3.3.
- Section 3.3: Theorems 3.4–3.5 (`nonMinimalCount_le_mul_qBinom`,
  `exists_isSigmaMinimalCode_of_nonMinimalCount_lt`, `nonMinimalCount_succ_le_sum`,
  `exists_isSigmaMinimalCode_of_sum_lt`), and `exists_nonTrivial_sigmaMinimalCode` (Example 3.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15592


section Helpers

variable {R X : Type*} [DivisionRing R] [AddCommGroup X] [Module R X]

/-- Any submodule `A ≤ D` has a complement `B ≤ D` inside `D` (`A ⊔ B = D` and `Disjoint A B`). -/
theorem exists_sup_eq_and_disjoint_of_le {A D : Submodule R X} (hAD : A ≤ D) :
    ∃ B : Submodule R X, A ⊔ B = D ∧ Disjoint A B := by
  obtain ⟨B', hB'⟩ := (A.comap D.subtype).exists_isCompl
  have hA : (A.comap D.subtype).map D.subtype = A := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hAD]
  exact ⟨B'.map D.subtype,
    by rw [← hA, ← Submodule.map_sup, hB'.codisjoint.eq_top, Submodule.map_top,
      Submodule.range_subtype],
    by rw [disjoint_iff, ← hA, ← Submodule.map_inf _ D.injective_subtype,
      hB'.disjoint.eq_bot, Submodule.map_bot]⟩

variable [FiniteDimensional R X]

private lemma exists_le_and_le_and_finrank_eq_add {W C : Submodule R X} (hWC : W ≤ C) {d : ℕ}
    (hd : d ≤ Module.finrank R C - Module.finrank R W) :
    ∃ L : Submodule R X, W ≤ L ∧ L ≤ C ∧ Module.finrank R L = Module.finrank R W + d := by
  induction d with
  | zero => exact ⟨W, le_rfl, hWC, (Nat.add_zero _).symm⟩
  | succ d ih =>
    obtain ⟨L, hWL, hLC, hLdim⟩ := ih (Nat.le_of_succ_le hd)
    have hnot : ¬ C ≤ L := fun hCL ↦ by have := Submodule.finrank_mono hCL; omega
    obtain ⟨v, hvC, hvL⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    exact ⟨L ⊔ R ∙ v, hWL.trans le_sup_left, sup_le hLC (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hvC)),
      by rw [Submodule.finrank_sup_span_singleton hvL, hLdim, add_assoc]⟩

/-- Given `W ≤ C` and `dim W ≤ t ≤ dim C`, there exists `L` of dimension `t` with `W ≤ L ≤ C`. -/
theorem exists_le_and_le_and_finrank_eq {W C : Submodule R X} (hWC : W ≤ C) {t : ℕ}
    (htW : Module.finrank R W ≤ t) (htC : t ≤ Module.finrank R C) :
    ∃ L : Submodule R X, W ≤ L ∧ L ≤ C ∧ Module.finrank R L = t :=
  let ⟨L, hWL, hLC, hdim⟩ := exists_le_and_le_and_finrank_eq_add hWC
    (d := t - Module.finrank R W) (Nat.sub_le_sub_right htC _)
  ⟨L, hWL, hLC, by rw [hdim, Nat.add_sub_of_le htW]⟩

end Helpers


namespace LatticeSupport

section FiniteLengthLattice

variable {Y : Type*}

/-- A poset `Y` has length `n : ℕ` (Davey–Priestley) when every chain in `Y` is finite of
cardinality at most `n + 1`, and some chain has cardinality `n + 1`. -/
def HasLatticeLength (Y : Type*) [PartialOrder Y] (n : ℕ) : Prop :=
  (∀ I : Set Y, IsChain (· ≤ ·) I → I.Finite ∧ I.ncard ≤ n + 1) ∧
    (∃ I : Set Y, IsChain (· ≤ ·) I ∧ I.Finite ∧ I.ncard = n + 1)

/-- Definitional expansion of `HasLatticeLength`. -/
theorem hasLatticeLength_def [PartialOrder Y] (n : ℕ) : HasLatticeLength Y n =
    ((∀ I : Set Y, IsChain (· ≤ ·) I → I.Finite ∧ I.ncard ≤ n + 1) ∧
      (∃ I : Set Y, IsChain (· ≤ ·) I ∧ I.Finite ∧ I.ncard = n + 1)) := rfl

@[simp, grind =] theorem hasLatticeLength_iff [PartialOrder Y] (n : ℕ) : HasLatticeLength Y n ↔
    (∀ I : Set Y, IsChain (· ≤ ·) I → I.Finite ∧ I.ncard ≤ n + 1) ∧
      (∃ I : Set Y, IsChain (· ≤ ·) I ∧ I.Finite ∧ I.ncard = n + 1) := Iff.rfl

/-- Length function `rk(y)`: maximum of `|I| - 1` over finite chains `I` with top element `y`. -/
noncomputable def latticeRk {Y : Type*} [PartialOrder Y] (y : Y) : ℕ :=
  sSup {k : ℕ | ∃ I : Set Y, IsChain (· ≤ ·) I ∧ IsGreatest I y ∧ I.Finite ∧ I.ncard = k + 1}

/-- Definitional expansion of `latticeRk`. -/
theorem latticeRk_def [PartialOrder Y] (y : Y) : latticeRk y = sSup {k : ℕ |
    ∃ I : Set Y, IsChain (· ≤ ·) I ∧ IsGreatest I y ∧ I.Finite ∧ I.ncard = k + 1} := rfl

private lemma zero_mem_chainLengthSet [PartialOrder Y] (y : Y) : 0 ∈ {k : ℕ |
    ∃ I : Set Y, IsChain (· ≤ ·) I ∧ IsGreatest I y ∧ I.Finite ∧ I.ncard = k + 1} :=
  ⟨{y}, Set.subsingleton_singleton.isChain, isGreatest_singleton, Set.finite_singleton y,
    Set.ncard_singleton y⟩

private lemma bddAbove_chainLengthSet [PartialOrder Y] {n : ℕ} (hY : HasLatticeLength Y n)
    (y : Y) : BddAbove {k : ℕ |
      ∃ I : Set Y, IsChain (· ≤ ·) I ∧ IsGreatest I y ∧ I.Finite ∧ I.ncard = k + 1} :=
  ⟨n, fun _ ⟨I, hI, _, _, _⟩ ↦ by have := (hY.1 I hI).2; omega⟩

/-- In a poset of length `n`, `latticeRk y ≤ n`. -/
theorem latticeRk_le_length [PartialOrder Y] {n : ℕ} (hY : HasLatticeLength Y n) (y : Y) :
    latticeRk y ≤ n := by
  rw [latticeRk_def]
  exact csSup_le ⟨0, zero_mem_chainLengthSet y⟩ fun _ ⟨I, hI, _, _, _⟩ ↦ by
    have := (hY.1 I hI).2; omega

/-- In a poset of length `n`, `latticeRk y` is attained by a chain with top `y` of size
`latticeRk y + 1`. -/
theorem exists_chain_ncard_eq_latticeRk_add_one [PartialOrder Y] {n : ℕ}
    (hY : HasLatticeLength Y n) (y : Y) :
    ∃ I : Set Y, IsChain (· ≤ ·) I ∧ IsGreatest I y ∧ I.Finite ∧ I.ncard = latticeRk y + 1 :=
  Nat.sSup_mem ⟨0, zero_mem_chainLengthSet y⟩ (bddAbove_chainLengthSet hY y)

/-- In any partial order with `⊥`, `latticeRk ⊥ = 0`. -/
@[simp, grind =] theorem latticeRk_bot [PartialOrder Y] [OrderBot Y] : latticeRk (⊥ : Y) = 0 := by
  rw [latticeRk_def]
  have hb : ∀ k ∈ {k : ℕ | ∃ I : Set Y, IsChain (· ≤ ·) I ∧ IsGreatest I (⊥ : Y) ∧
      I.Finite ∧ I.ncard = k + 1}, k ≤ 0 := fun k ⟨I, _, hImax, _, hcard⟩ ↦ by
    have hIeq : I = {⊥} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hImax.1, fun x hx ↦ le_antisymm (hImax.2 hx) bot_le⟩
    rw [hIeq, Set.ncard_singleton] at hcard; omega
  exact le_antisymm (csSup_le ⟨0, zero_mem_chainLengthSet (⊥ : Y)⟩ hb)
    (le_csSup ⟨0, hb⟩ (zero_mem_chainLengthSet (⊥ : Y)))

/-- In a poset of length `n`, `latticeRk` is strictly monotone. -/
theorem latticeRk_lt_of_lt [PartialOrder Y] {n : ℕ} (hY : HasLatticeLength Y n)
    {u v : Y} (huv : u < v) : latticeRk u < latticeRk v := by
  obtain ⟨I, hI, hImax, hIfin, hIcard⟩ := exists_chain_ncard_eq_latticeRk_add_one hY u
  have hvI : v ∉ I := fun hv ↦ absurd (hImax.2 hv) huv.not_ge
  have hle := le_csSup (bddAbove_chainLengthSet hY v)
    ⟨insert v I, hI.insert fun z hz _ ↦ Or.inr ((hImax.2 hz).trans huv.le),
      ⟨Set.mem_insert v I, by rintro z (rfl | hz); exacts [le_rfl, (hImax.2 hz).trans huv.le]⟩,
      hIfin.insert v, by rw [Set.ncard_insert_of_notMem hvI hIfin, hIcard]⟩
  rw [← latticeRk_def] at hle; omega

/-- In a poset of length `n`, `latticeRk` is monotone. -/
theorem latticeRk_mono [PartialOrder Y] {n : ℕ} (hY : HasLatticeLength Y n)
    {u v : Y} (huv : u ≤ v) : latticeRk u ≤ latticeRk v :=
  huv.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (latticeRk_lt_of_lt hY h).le

/-- In a poset of length `n`, `u ≤ v` and `latticeRk v ≤ latticeRk u` imply `u = v`. -/
theorem eq_of_le_of_latticeRk_le [PartialOrder Y] {n : ℕ} (hY : HasLatticeLength Y n)
    {u v : Y} (huv : u ≤ v) (hrk : latticeRk v ≤ latticeRk u) : u = v :=
  huv.eq_or_lt.elim id fun h ↦ absurd (latticeRk_lt_of_lt hY h) hrk.not_gt

/-- If `1 ≤ latticeRk y` in a poset of length `n`, `y` has a predecessor `w ≤ y` with
`latticeRk w = latticeRk y - 1`. -/
theorem exists_le_and_latticeRk_eq_sub_one [PartialOrder Y] {n : ℕ} (hY : HasLatticeLength Y n)
    {y : Y} (hy : 1 ≤ latticeRk y) : ∃ w : Y, w ≤ y ∧ latticeRk w = latticeRk y - 1 := by
  obtain ⟨I, hI, hImax, hIfin, hIcard⟩ := exists_chain_ncard_eq_latticeRk_add_one hY y
  let I' : Set Y := I \ {y}; have hI'fin : I'.Finite := hIfin.sdiff
  have hins : insert y I' = I := by ext z; by_cases hzy : z = y <;> simp [I', hzy, hImax.1]
  have hyI' : y ∉ I' := fun h ↦ h.2 rfl
  have hI'card_add : I'.ncard + 1 = I.ncard := by
    rw [← Set.ncard_insert_of_notMem hyI' hI'fin, hins]
  have hI'card : I'.ncard = latticeRk y := by omega
  have hI'ne : I'.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty] at hI'card; omega
  obtain ⟨w, hwmax⟩ := (hI.mono Set.sdiff_subset).exists_isGreatest hI'fin hI'ne
  have hwy_lt : w < y := (hImax.2 hwmax.1.1).lt_of_ne hwmax.1.2
  have hlow := le_csSup (bddAbove_chainLengthSet hY w)
    (⟨I', hI.mono Set.sdiff_subset, hwmax, hI'fin, by omega⟩ : latticeRk y - 1 ∈ {k : ℕ |
      ∃ J : Set Y, IsChain (· ≤ ·) J ∧ IsGreatest J w ∧ J.Finite ∧ J.ncard = k + 1})
  rw [← latticeRk_def] at hlow; have hhigh := latticeRk_lt_of_lt hY hwy_lt
  exact ⟨w, hwy_lt.le, by omega⟩

end FiniteLengthLattice

section CanonicalSup

section LatticeOrderBot

variable {Y : Type*} [Lattice Y] [OrderBot Y]

/-- Every subset of a lattice with `⊥` and finite length `n` admits a least upper bound. -/
theorem exists_isLUB_of_hasLatticeLength {n : ℕ} (hY : HasLatticeLength Y n) (S : Set Y) :
    ∃ b : Y, IsLUB S b := by
  classical
  let F : Set Y := {b : Y | ∃ s : Finset Y, (s : Set Y) ⊆ S ∧ b = s.sup id}
  have hmax : ∃ m ∈ F, ∀ b ∈ F, ¬ m < b := by
    by_contra hno; push Not at hno
    choose g hg using fun x : {b : Y // b ∈ F} ↦
      let ⟨b', hb', hlt⟩ := hno x.1 x.2; (⟨⟨b', hb'⟩, hlt⟩ : ∃ y : {b : Y // b ∈ F}, x.1 < y.1)
    let f : ℕ → {b : Y // b ∈ F} := Nat.rec ⟨⊥, ⟨∅, by simp⟩⟩ (fun _ cur ↦ g cur)
    have hf : StrictMono (fun k : ℕ ↦ (f k).1) := strictMono_nat_of_lt_succ fun k ↦ hg (f k)
    have hchain : IsChain (· ≤ ·) (Set.range (fun k : ℕ ↦ (f k).1)) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
      exact (le_total i j).imp (fun h ↦ hf.monotone h) (fun h ↦ hf.monotone h)
    exact absurd (hY.1 _ hchain).1 (Set.infinite_range_of_injective hf.injective)
  obtain ⟨m, ⟨s, hsS, rfl⟩, hmmax⟩ := hmax
  refine ⟨s.sup id, ⟨fun x hxS ↦ ?_, fun u hu ↦ Finset.sup_le fun x hx ↦ hu (hsS hx)⟩⟩
  have hsupF : s.sup id ⊔ x ∈ F := ⟨insert x s,
    by simp [Set.insert_subset_iff, hxS, hsS], by simp [Finset.sup_insert, sup_comm]⟩
  exact le_sup_right.trans
    ((le_sup_left : s.sup id ≤ s.sup id ⊔ x).eq_or_lt.resolve_right (hmmax _ hsupF)).symm.le

/-- Canonical supremum of `S : Set Y` in a finite-length lattice with `⊥`. -/
noncomputable def latticeSup {n : ℕ} (hY : HasLatticeLength Y n) (S : Set Y) : Y :=
  (exists_isLUB_of_hasLatticeLength hY S).choose

/-- `latticeSup hY S` is a least upper bound of `S`. -/
theorem isLUB_latticeSup {n : ℕ} (hY : HasLatticeLength Y n) (S : Set Y) :
    IsLUB S (latticeSup hY S) := (exists_isLUB_of_hasLatticeLength hY S).choose_spec

/-- Every element of `S` is at most `latticeSup hY S`. -/
theorem le_latticeSup {n : ℕ} (hY : HasLatticeLength Y n) {S : Set Y} {a : Y} (ha : a ∈ S) :
    a ≤ latticeSup hY S := (isLUB_latticeSup hY S).1 ha

/-- `latticeSup hY S ≤ b ↔ ∀ a ∈ S, a ≤ b`. -/
theorem latticeSup_le_iff {n : ℕ} (hY : HasLatticeLength Y n) {S : Set Y} {b : Y} :
    latticeSup hY S ≤ b ↔ ∀ a ∈ S, a ≤ b := isLUB_le_iff (isLUB_latticeSup hY S)

/-- `latticeSup hY ∅ = ⊥`. -/
@[simp, grind =] theorem latticeSup_empty {n : ℕ} (hY : HasLatticeLength Y n) :
    latticeSup hY (∅ : Set Y) = ⊥ :=
  le_antisymm ((latticeSup_le_iff hY).mpr fun _ h ↦ False.elim h) bot_le

/-- `latticeSup hY {a} = a`. -/
@[simp, grind =] theorem latticeSup_singleton {n : ℕ} (hY : HasLatticeLength Y n) (a : Y) :
    latticeSup hY ({a} : Set Y) = a :=
  le_antisymm ((latticeSup_le_iff hY).mpr fun _ h ↦ h.le) (le_latticeSup hY rfl)

/-- Monotonicity of `latticeSup` under set inclusion. -/
theorem latticeSup_mono {n : ℕ} (hY : HasLatticeLength Y n) {S T : Set Y} (hST : S ⊆ T) :
    latticeSup hY S ≤ latticeSup hY T :=
  (latticeSup_le_iff hY).mpr fun _ ha ↦ le_latticeSup hY (hST ha)

/-- `latticeSup hY (S ∪ T) = latticeSup hY S ⊔ latticeSup hY T`. -/
@[simp] theorem latticeSup_union {n : ℕ} (hY : HasLatticeLength Y n) (S T : Set Y) :
    latticeSup hY (S ∪ T) = latticeSup hY S ⊔ latticeSup hY T := by
  refine le_antisymm ((latticeSup_le_iff hY).mpr ?_)
    (sup_le (latticeSup_mono hY Set.subset_union_left) (latticeSup_mono hY Set.subset_union_right))
  rintro a (ha | ha)
  exacts [(le_latticeSup hY ha).trans le_sup_left, (le_latticeSup hY ha).trans le_sup_right]

end LatticeOrderBot

/-- In a complete lattice of finite length `n`, `latticeSup hY S = sSup S`. -/
theorem latticeSup_eq_sSup {Y : Type*} [CompleteLattice Y] {n : ℕ}
    (hY : HasLatticeLength Y n) (S : Set Y) : latticeSup hY S = sSup S :=
  (isLUB_latticeSup hY S).unique (isLUB_sSup S)

end CanonicalSup

section SupportAndDefinition

section SetSupport

variable {X Y : Type*} [Lattice Y] [OrderBot Y]

/-- Support `λ(A) = ⋁_{α ∈ A} σ(α)` of a subset `A ⊆ X`. -/
noncomputable def setSupport {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y) (A : Set X) : Y :=
  latticeSup hY (σ '' A)

/-- Definitional expansion of `setSupport`. -/
theorem setSupport_def {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y) (A : Set X) :
    setSupport hY σ A = latticeSup hY (σ '' A) := rfl

/-- `setSupport hY σ A ≤ y ↔ ∀ α ∈ A, σ α ≤ y`. -/
theorem setSupport_le_iff {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y) {A : Set X} {y : Y} :
    setSupport hY σ A ≤ y ↔ ∀ α ∈ A, σ α ≤ y := by
  rw [setSupport_def, latticeSup_le_iff]
  exact ⟨fun h α hα ↦ h (σ α) ⟨α, hα, rfl⟩, fun h _ ⟨α, hα, heq⟩ ↦ heq ▸ h α hα⟩

/-- `σ α ≤ setSupport hY σ A` whenever `α ∈ A`. -/
theorem le_setSupport_of_mem {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y) {A : Set X}
    {α : X} (hα : α ∈ A) : σ α ≤ setSupport hY σ A := le_latticeSup hY ⟨α, hα, rfl⟩

/-- `setSupport hY σ ∅ = ⊥`. -/
@[simp, grind =] theorem setSupport_empty {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y) :
    setSupport hY σ (∅ : Set X) = ⊥ := by rw [setSupport_def, Set.image_empty, latticeSup_empty]

/-- `setSupport hY σ {α} = σ α`. -/
@[simp, grind =] theorem setSupport_singleton {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (α : X) : setSupport hY σ ({α} : Set X) = σ α := by
  rw [setSupport_def, Set.image_singleton, latticeSup_singleton]

/-- Monotonicity of `setSupport` under subset inclusion. -/
theorem setSupport_mono {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y) {A B : Set X}
    (hAB : A ⊆ B) : setSupport hY σ A ≤ setSupport hY σ B := latticeSup_mono hY (Set.image_mono hAB)

end SetSupport

section SublinearSupport

/-- A map `σ : X → Y` is sublinear if `σ 0 = ⊥`, `σ (α + β) ≤ σ α ⊔ σ β`, and
`σ (c • β) ≤ σ β`. -/
def IsSublinearSupport (R : Type*) [DivisionRing R] {X Y : Type*} [AddCommGroup X] [Module R X]
    [Lattice Y] [OrderBot Y] (σ : X → Y) : Prop :=
  σ 0 = ⊥ ∧ (∀ α β : X, σ (α + β) ≤ σ α ⊔ σ β) ∧ (∀ (c : R) (β : X), σ (c • β) ≤ σ β)

/-- Definitional expansion of `IsSublinearSupport`. -/
theorem isSublinearSupport_def (R : Type*) [DivisionRing R] {X Y : Type*} [AddCommGroup X]
    [Module R X] [Lattice Y] [OrderBot Y] (σ : X → Y) : IsSublinearSupport R σ =
    (σ 0 = ⊥ ∧ (∀ α β : X, σ (α + β) ≤ σ α ⊔ σ β) ∧ (∀ (c : R) (β : X), σ (c • β) ≤ σ β)) := rfl

@[simp, grind =] theorem isSublinearSupport_iff (R : Type*) [DivisionRing R] {X Y : Type*}
    [AddCommGroup X] [Module R X] [Lattice Y] [OrderBot Y] (σ : X → Y) : IsSublinearSupport R σ ↔
    σ 0 = ⊥ ∧ (∀ α β : X, σ (α + β) ≤ σ α ⊔ σ β) ∧ (∀ (c : R) (β : X), σ (c • β) ≤ σ β) :=
  Iff.rfl

/-- Submodule `μ(y) = {α ∈ X | σ α ≤ y}` for `y : Y` and a sublinear support `σ`. -/
def supportSubmodule (R : Type*) [DivisionRing R] {X Y : Type*} [AddCommGroup X] [Module R X]
    [Lattice Y] [OrderBot Y] (σ : X → Y) (hσ : IsSublinearSupport R σ) (y : Y) :
    Submodule R X where
  carrier := {α : X | σ α ≤ y}; zero_mem' := by simp [hσ.1]
  add_mem' ha hb := (hσ.2.1 _ _).trans (sup_le ha hb); smul_mem' c _ hb := (hσ.2.2 c _).trans hb

variable {R X Y : Type*} [DivisionRing R] [AddCommGroup X] [Module R X] [Lattice Y] [OrderBot Y]

@[simp, grind =] theorem mem_supportSubmodule_iff (σ : X → Y) (hσ : IsSublinearSupport R σ)
    (y : Y) (α : X) : α ∈ supportSubmodule R σ hσ y ↔ σ α ≤ y := Iff.rfl

/-- Monotonicity of `supportSubmodule` in `Y`. -/
theorem supportSubmodule_mono (σ : X → Y) (hσ : IsSublinearSupport R σ) {u v : Y} (huv : u ≤ v) :
    supportSubmodule R σ hσ u ≤ supportSubmodule R σ hσ v := fun _ h ↦ h.trans huv

/-- `D ≤ C` is `σ`-minimal in `C` if any `B ≤ C` of equal dimension with `λ(B) ≤ λ(D)` satisfies
`λ(B) = λ(D)`. -/
def IsSigmaMinimalSubcode {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C D : Submodule R X) : Prop :=
  D ≤ C ∧ ∀ B : Submodule R X, B ≤ C → Module.finrank R B = Module.finrank R D →
    setSupport hY σ (B : Set X) ≤ setSupport hY σ (D : Set X) →
    setSupport hY σ (B : Set X) = setSupport hY σ (D : Set X)

/-- Definitional expansion of `IsSigmaMinimalSubcode`. -/
theorem isSigmaMinimalSubcode_def {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C D : Submodule R X) : IsSigmaMinimalSubcode hY σ C D = (D ≤ C ∧ ∀ B : Submodule R X, B ≤ C →
      Module.finrank R B = Module.finrank R D →
      setSupport hY σ (B : Set X) ≤ setSupport hY σ (D : Set X) →
      setSupport hY σ (B : Set X) = setSupport hY σ (D : Set X)) := rfl

@[simp, grind =] theorem isSigmaMinimalSubcode_iff {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C D : Submodule R X) : IsSigmaMinimalSubcode hY σ C D ↔ D ≤ C ∧ ∀ B : Submodule R X, B ≤ C →
      Module.finrank R B = Module.finrank R D →
      setSupport hY σ (B : Set X) ≤ setSupport hY σ (D : Set X) →
      setSupport hY σ (B : Set X) = setSupport hY σ (D : Set X) := Iff.rfl

/-- `C` is `(σ, r)`-minimal if every `r`-dimensional `D ≤ C` is `σ`-minimal in `C`. -/
def IsSigmaMinimalCode {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C : Submodule R X) (r : ℕ) : Prop :=
  ∀ D : Submodule R X, D ≤ C → Module.finrank R D = r → IsSigmaMinimalSubcode hY σ C D

/-- Definitional expansion of `IsSigmaMinimalCode`. -/
theorem isSigmaMinimalCode_def {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C : Submodule R X) (r : ℕ) : IsSigmaMinimalCode hY σ C r =
    (∀ D : Submodule R X, D ≤ C → Module.finrank R D = r → IsSigmaMinimalSubcode hY σ C D) := rfl

@[simp, grind =] theorem isSigmaMinimalCode_iff {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C : Submodule R X) (r : ℕ) : IsSigmaMinimalCode hY σ C r ↔
    ∀ D : Submodule R X, D ≤ C → Module.finrank R D = r → IsSigmaMinimalSubcode hY σ C D := Iff.rfl

/-- `D ≤ C` is `σ`-maximal in `C` if any `B ≤ C` of equal dimension with `λ(D) ≤ λ(B)` equals
`D`. -/
def IsSigmaMaximalSubcode {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C D : Submodule R X) : Prop :=
  D ≤ C ∧ ∀ B : Submodule R X, B ≤ C → Module.finrank R B = Module.finrank R D →
    setSupport hY σ (D : Set X) ≤ setSupport hY σ (B : Set X) → B = D

/-- Definitional expansion of `IsSigmaMaximalSubcode`. -/
theorem isSigmaMaximalSubcode_def {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C D : Submodule R X) : IsSigmaMaximalSubcode hY σ C D = (D ≤ C ∧ ∀ B : Submodule R X, B ≤ C →
      Module.finrank R B = Module.finrank R D →
      setSupport hY σ (D : Set X) ≤ setSupport hY σ (B : Set X) → B = D) := rfl

@[simp, grind =] theorem isSigmaMaximalSubcode_iff {n : ℕ} (hY : HasLatticeLength Y n) (σ : X → Y)
    (C D : Submodule R X) : IsSigmaMaximalSubcode hY σ C D ↔ D ≤ C ∧ ∀ B : Submodule R X, B ≤ C →
      Module.finrank R B = Module.finrank R D →
      setSupport hY σ (D : Set X) ≤ setSupport hY σ (B : Set X) → B = D := Iff.rfl

end SublinearSupport

end SupportAndDefinition

section Section3_2

variable {R X Y : Type*} [DivisionRing R] [AddCommGroup X] [Module R X] [Lattice Y] [OrderBot Y]
variable {n : ℕ} (hY : HasLatticeLength Y n)

/-- Lemma 3.1(2): `λ(A) ≤ y ↔ A ⊆ μ(y)`. -/
theorem setSupport_le_iff_subset_supportSubmodule {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (A : Set X) (y : Y) : setSupport hY σ A ≤ y ↔ A ⊆ (supportSubmodule R σ hσ y : Set X) :=
  setSupport_le_iff hY σ

/-- Submodule form of Lemma 3.1(2): `λ(D) ≤ y ↔ D ≤ μ(y)`. -/
theorem setSupport_submodule_le_iff {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (D : Submodule R X) (y : Y) : setSupport hY σ (D : Set X) ≤ y ↔ D ≤ supportSubmodule R σ hσ y :=
  setSupport_le_iff hY σ

/-- Lemma 3.1(3a): `A ⊆ μ(λ(A))`. -/
theorem subset_supportSubmodule_setSupport {σ : X → Y} (hσ : IsSublinearSupport R σ) (A : Set X) :
    A ⊆ (supportSubmodule R σ hσ (setSupport hY σ A) : Set X) :=
  (setSupport_le_iff_subset_supportSubmodule hY hσ A _).mp le_rfl

/-- Submodule form of Lemma 3.1(3a): `D ≤ μ(λ(D))`. -/
theorem le_supportSubmodule_setSupport {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (D : Submodule R X) : D ≤ supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) :=
  subset_supportSubmodule_setSupport hY hσ (D : Set X)

/-- Lemma 3.1(3b): `dim_R(μ(λ(A))) = rk(λ(A))`. -/
theorem finrank_supportSubmodule_setSupport {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y) (A : Set X) :
    Module.finrank R (supportSubmodule R σ hσ (setSupport hY σ A)) =
      latticeRk (setSupport hY σ A) := hμ _

/-- Lemma 3.1(4): `λ(U + V) = λ(U) ⊔ λ(V)` for submodules `U, V ≤ X`. -/
theorem setSupport_sup_eq {σ : X → Y} (hσ : IsSublinearSupport R σ) (U V : Submodule R X) :
    setSupport hY σ ((U ⊔ V : Submodule R X) : Set X) =
      setSupport hY σ (U : Set X) ⊔ setSupport hY σ (V : Set X) := by
  refine le_antisymm ?_ (sup_le (setSupport_mono hY σ (le_sup_left : U ≤ U ⊔ V))
    (setSupport_mono hY σ (le_sup_right : V ≤ U ⊔ V)))
  rw [setSupport_le_iff]; intro α hα
  rw [SetLike.mem_coe, Submodule.mem_sup] at hα; obtain ⟨u, hu, v, hv, rfl⟩ := hα
  exact (hσ.2.1 u v).trans (sup_le ((le_setSupport_of_mem hY σ hu).trans le_sup_left)
    ((le_setSupport_of_mem hY σ hv).trans le_sup_right))

/-- Lemma 3.1(5c): if `D` is `σ`-minimal in `C` and `D ≤ W ≤ C`, `D` is `σ`-minimal in `W`. -/
theorem IsSigmaMinimalSubcode.mono_right {σ : X → Y} {C W D : Submodule R X} (hWC : W ≤ C)
    (hDW : D ≤ W) (hCD : IsSigmaMinimalSubcode hY σ C D) : IsSigmaMinimalSubcode hY σ W D :=
  ⟨hDW, fun B hBW hBD hle ↦ hCD.2 B (hBW.trans hWC) hBD hle⟩

/-- Generalized lattice weight `φ_r(C) = min { rk(λ(D)) | D ≤ C, dim_R(D) = r }`. -/
noncomputable def genLatticeWeight (σ : X → Y) (C : Submodule R X) (r : ℕ) : ℕ :=
  sInf ((fun D : Submodule R X ↦ latticeRk (setSupport hY σ (D : Set X))) ''
    {D : Submodule R X | D ≤ C ∧ Module.finrank R D = r})

/-- Definitional expansion of `genLatticeWeight`. -/
theorem genLatticeWeight_def (σ : X → Y) (C : Submodule R X) (r : ℕ) :
    genLatticeWeight hY σ C r = sInf ((fun D : Submodule R X ↦
      latticeRk (setSupport hY σ (D : Set X))) ''
      {D : Submodule R X | D ≤ C ∧ Module.finrank R D = r}) := rfl

/-- Proposition 3.1(1): `D ≤ C` minimizing `rk(λ(D))` at its dimension is `σ`-minimal in `C`. -/
theorem isSigmaMinimalSubcode_of_forall_latticeRk_le {σ : X → Y} {C D : Submodule R X} (hDC : D ≤ C)
    (hmin : ∀ B : Submodule R X, B ≤ C → Module.finrank R B = Module.finrank R D →
      latticeRk (setSupport hY σ (D : Set X)) ≤ latticeRk (setSupport hY σ (B : Set X))) :
    IsSigmaMinimalSubcode hY σ C D :=
  ⟨hDC, fun B hBC hBD hle ↦ eq_of_le_of_latticeRk_le hY hle (hmin B hBC hBD)⟩

/-- Proposition 3.1(2): constant `rk(λ(D))` on `r`-dim subcodes gives `(σ, r)`-minimality. -/
theorem isSigmaMinimalCode_of_forall_latticeRk_eq {σ : X → Y} {C : Submodule R X} {r : ℕ}
    (hconst : ∀ D B : Submodule R X, D ≤ C → B ≤ C → Module.finrank R D = r →
      Module.finrank R B = r →
      latticeRk (setSupport hY σ (D : Set X)) = latticeRk (setSupport hY σ (B : Set X))) :
    IsSigmaMinimalCode hY σ C r :=
  fun D hDC hD ↦ isSigmaMinimalSubcode_of_forall_latticeRk_le hY hDC fun B hBC hBD ↦
    (hconst D B hDC hBC hD (hBD.trans hD)).le

section FiniteDimAmbient

variable [FiniteDimensional R X]

/-- Lemma 3.1(5a): every code `C` is `(σ, 0)`-minimal. -/
theorem isSigmaMinimalCode_zero (σ : X → Y) (C : Submodule R X) : IsSigmaMinimalCode hY σ C 0 := by
  intro D hDC hD; refine ⟨hDC, fun B _ hB _ ↦ ?_⟩
  rw [Submodule.finrank_eq_zero.mp hD, finrank_bot] at hB
  rw [Submodule.finrank_eq_zero.mp hB, Submodule.finrank_eq_zero.mp hD]

/-- Lemma 3.1(5b): every code `C` is `(σ, r)`-minimal for `r ≥ dim_R(C)`. -/
theorem isSigmaMinimalCode_of_finrank_le (σ : X → Y) (C : Submodule R X) {r : ℕ}
    (hCr : Module.finrank R C ≤ r) : IsSigmaMinimalCode hY σ C r := by
  intro D hDC hD; refine ⟨hDC, fun B hBC hB _ ↦ ?_⟩
  have h1 := Submodule.finrank_mono hBC; have h2 := Submodule.finrank_mono hDC
  rw [Submodule.eq_of_le_of_finrank_eq hBC (by omega),
    Submodule.eq_of_le_of_finrank_eq hDC (by omega)]

/-- Theorem 3.1: every `V ≠ ⊥` contains a codimension-`1` subcode `U ≤ V` with `λ(U) ≠ λ(V)`. -/
theorem exists_subcode_finrank_sub_one_setSupport_ne {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
    {V : Submodule R X} (hV : V ≠ ⊥) :
    ∃ U : Submodule R X, U ≤ V ∧ Module.finrank R U = Module.finrank R V - 1 ∧
      setSupport hY σ (U : Set X) ≠ setSupport hY σ (V : Set X) := by
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  have hVpos : 1 ≤ Module.finrank R V := Module.finrank_pos
  have hVle := le_supportSubmodule_setSupport hY hσ V
  have hrk_pos : 1 ≤ latticeRk (setSupport hY σ (V : Set X)) := by
    have := Submodule.finrank_mono hVle; rw [hμ] at this; omega
  obtain ⟨w, hw_le, hw_rk⟩ := exists_le_and_latticeRk_eq_sub_one hY hrk_pos
  refine ⟨V ⊓ supportSubmodule R σ hσ w, inf_le_left, ?_, ?_⟩
  · have hnotVW : ¬ V ≤ supportSubmodule R σ hσ w := fun hVW ↦ by
      have := latticeRk_mono hY ((setSupport_submodule_le_iff hY hσ V w).mpr hVW); omega
    have hlt_sup : supportSubmodule R σ hσ w < V ⊔ supportSubmodule R σ hσ w :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hnotVW (heq ▸ le_sup_left)
    have hlt := Submodule.finrank_lt_finrank_of_lt hlt_sup
    have h2 := Submodule.finrank_mono (sup_le hVle (supportSubmodule_mono σ hσ hw_le))
    rw [hμ, hw_rk] at hlt; rw [hμ] at h2
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (supportSubmodule R σ hσ w)
    rw [show Module.finrank R ↥(V ⊔ supportSubmodule R σ hσ w) =
      latticeRk (setSupport hY σ (V : Set X)) by omega, hμ, hw_rk] at hsum; omega
  · intro heq; have hle_w := (setSupport_submodule_le_iff hY hσ _ w).mpr
      (inf_le_right : V ⊓ supportSubmodule R σ hσ w ≤ _)
    rw [heq] at hle_w; have := latticeRk_mono hY hle_w; omega

/-- When `r ≤ dim_R(C)`, the set defining `genLatticeWeight hY σ C r` is nonempty. -/
theorem genLatticeWeight_image_nonempty (σ : X → Y) {C : Submodule R X} {r : ℕ}
    (hr : r ≤ Module.finrank R C) : ((fun D : Submodule R X ↦
      latticeRk (setSupport hY σ (D : Set X))) ''
      {D : Submodule R X | D ≤ C ∧ Module.finrank R D = r}).Nonempty :=
  let ⟨D, hDC, hDdim⟩ := Submodule.exists_le_and_finrank_eq C hr; ⟨_, D, ⟨hDC, hDdim⟩, rfl⟩

/-- Remark 3.1: `φ_r(C) < φ_{r+1}(C)` for `r < dim_R(C)`. -/
theorem genLatticeWeight_strictMono {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
    {C : Submodule R X} {r : ℕ} (hr : r < Module.finrank R C) :
    genLatticeWeight hY σ C r < genLatticeWeight hY σ C (r + 1) := by
  obtain ⟨V, ⟨hVC, hVdim⟩, hVmin⟩ := Nat.sInf_mem (genLatticeWeight_image_nonempty hY σ hr)
  dsimp only at hVmin; have hVne : V ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hVdim; omega
  obtain ⟨U, hUV, hUdim, hUne⟩ := exists_subcode_finrank_sub_one_setSupport_ne hY hσ hμ hVne
  have hphi_le : genLatticeWeight hY σ C r ≤ latticeRk (setSupport hY σ (U : Set X)) :=
    Nat.sInf_le ⟨U, ⟨hUV.trans hVC, by omega⟩, rfl⟩
  rw [genLatticeWeight_def]; exact lt_of_le_of_lt hphi_le
    (lt_of_lt_of_eq (latticeRk_lt_of_lt hY (lt_of_le_of_ne (setSupport_mono hY σ hUV) hUne)) hVmin)

private lemma inf_supportSubmodule_eq_of_forall_setSupport_ne {σ : X → Y}
    (hσ : IsSublinearSupport R σ) {C D : Submodule R X} (hDC : D ≤ C)
    (h3 : ∀ W : Submodule R X, D ≤ W → W ≤ C → Module.finrank R W = Module.finrank R D + 1 →
      setSupport hY σ (D : Set X) ≠ setSupport hY σ (W : Set X)) :
    C ⊓ supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) = D := by
  by_contra hne
  obtain ⟨v, hv_inf, hv_notD⟩ := IsConcreteLE.not_le_iff_exists.mp
    fun hle ↦ hne (le_antisymm hle (le_inf hDC (le_supportSubmodule_setSupport hY hσ D)))
  have hWeq : setSupport hY σ (D : Set X) =
      setSupport hY σ ((D ⊔ R ∙ v : Submodule R X) : Set X) :=
    le_antisymm (setSupport_mono hY σ (le_sup_left : D ≤ D ⊔ R ∙ v))
      ((setSupport_submodule_le_iff hY hσ _ _).mpr (sup_le (le_supportSubmodule_setSupport hY hσ D)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_inf.2))))
  exact h3 (D ⊔ R ∙ v) le_sup_left
    (sup_le hDC (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_inf.1)))
    (Submodule.finrank_sup_span_singleton hv_notD) hWeq

section SublinearRank

variable {σ : X → Y} (hσ : IsSublinearSupport R σ)
  (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
include hσ hμ

/-- Theorem 3.2: eight-way equivalence characterizing when `D ≤ C` is `σ`-minimal in `C`. -/
theorem isSigmaMinimalSubcode_tfae {C D : Submodule R X} (hDC : D ≤ C) : List.TFAE [
    IsSigmaMinimalSubcode hY σ C D,
    ∀ W : Submodule R X, D ≤ W → W ≤ C → Module.finrank R W = Module.finrank R D + 1 →
      IsSigmaMinimalSubcode hY σ W D,
    ∀ W : Submodule R X, D ≤ W → W ≤ C → Module.finrank R W = Module.finrank R D + 1 →
      setSupport hY σ (D : Set X) ≠ setSupport hY σ (W : Set X),
    C ⊓ supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) = D,
    Module.finrank R C - Module.finrank R D =
      Module.finrank R ↥(supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) ⊔ C) -
        latticeRk (setSupport hY σ (D : Set X)),
    ∀ A : Set X, A ⊆ (C : Set X) → setSupport hY σ A ≤ setSupport hY σ (D : Set X) →
      A ⊆ (D : Set X),
    ∀ B : Submodule R X, B ≤ C → Module.finrank R B = Module.finrank R D →
      setSupport hY σ (B : Set X) ≤ setSupport hY σ (D : Set X) → B = D,
    ∀ z : Y, z ≤ setSupport hY σ (D : Set X) →
      Module.finrank R D ≤ Module.finrank R ↥(C ⊓ supportSubmodule R σ hσ z) →
      z = setSupport hY σ (D : Set X)] := by
  tfae_have 1 → 2 := fun h1 W _ hWC _ ↦ h1.mono_right hY hWC ‹_›
  tfae_have 2 → 3 := fun h2 W hDW hWC hWdim heq ↦ by
    have hWne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hWdim; omega
    obtain ⟨B, hBW, hBdim, hBne⟩ := exists_subcode_finrank_sub_one_setSupport_ne hY hσ hμ hWne
    exact hBne ((h2 W hDW hWC hWdim).2 B hBW (by omega)
      (heq ▸ setSupport_mono hY σ hBW) |>.trans heq)
  tfae_have 3 → 4 := inf_supportSubmodule_eq_of_forall_setSupport_ne hY hσ hDC
  tfae_have 4 ↔ 5 := by
    have hDle := le_inf hDC (le_supportSubmodule_setSupport hY hσ D)
    have hDleC := Submodule.finrank_mono hDC
    have hmu_le : latticeRk (setSupport hY σ (D : Set X)) ≤
        Module.finrank R ↥(supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) ⊔ C) := by
      rw [← hμ]; exact Submodule.finrank_mono le_sup_left
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (supportSubmodule R σ hσ (setSupport hY σ (D : Set X))) C; rw [hμ, inf_comm] at hsum
    exact ⟨fun h4 ↦ by rw [h4] at hsum; omega,
      fun h5 ↦ (Submodule.eq_of_le_of_finrank_eq hDle (by omega)).symm⟩
  tfae_have 4 → 6 := fun h4 A hAC hAle ↦ by
    have hAmu := (setSupport_le_iff_subset_supportSubmodule hY hσ A _).mp hAle
    rw [← h4]; exact fun x hx ↦ ⟨hAC hx, hAmu hx⟩
  tfae_have 6 → 7 := fun h6 B hBC hBdim hBle ↦
    Submodule.eq_of_le_of_finrank_eq (h6 (B : Set X) hBC hBle) hBdim
  tfae_have 7 → 1 := fun h7 ↦ ⟨hDC, fun B hBC hBD hle ↦ by rw [h7 B hBC hBD hle]⟩
  tfae_have 6 → 8 := fun h6 z hz hdim ↦ by
    let B := C ⊓ supportSubmodule R σ hσ z
    have hBD : B ≤ D := h6 (B : Set X) inf_le_left
      (((setSupport_submodule_le_iff hY hσ B z).mpr inf_le_right).trans hz)
    have hBeqD := (Submodule.eq_of_le_of_finrank_eq hBD
      (le_antisymm (Submodule.finrank_mono hBD) hdim)).symm
    exact le_antisymm hz ((setSupport_submodule_le_iff hY hσ D z).mpr (hBeqD ▸ inf_le_right))
  tfae_have 8 → 1 := fun h8 ↦ ⟨hDC, fun B hBC hBD hle ↦
    have := Submodule.finrank_mono (le_inf hBC (le_supportSubmodule_setSupport hY hσ B))
    h8 _ hle (by omega)⟩
  tfae_finish

/-- Theorem 3.2 (`(1) ↔ (2)`). -/
theorem isSigmaMinimalSubcode_iff_forall_finrank_add_one {C D : Submodule R X} (hDC : D ≤ C) :
    IsSigmaMinimalSubcode hY σ C D ↔ ∀ W : Submodule R X, D ≤ W → W ≤ C →
      Module.finrank R W = Module.finrank R D + 1 → IsSigmaMinimalSubcode hY σ W D :=
  (isSigmaMinimalSubcode_tfae hY hσ hμ hDC).out 1 2

/-- Theorem 3.2 (`(1) ↔ (3)`). -/
theorem isSigmaMinimalSubcode_iff_forall_setSupport_ne {C D : Submodule R X} (hDC : D ≤ C) :
    IsSigmaMinimalSubcode hY σ C D ↔ ∀ W : Submodule R X, D ≤ W → W ≤ C →
      Module.finrank R W = Module.finrank R D + 1 →
      setSupport hY σ (D : Set X) ≠ setSupport hY σ (W : Set X) :=
  (isSigmaMinimalSubcode_tfae hY hσ hμ hDC).out 1 3

/-- Theorem 3.2 (`(1) ↔ (4)`). -/
theorem isSigmaMinimalSubcode_iff_inf_supportSubmodule_eq {C D : Submodule R X} (hDC : D ≤ C) :
    IsSigmaMinimalSubcode hY σ C D ↔
      C ⊓ supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) = D :=
  (isSigmaMinimalSubcode_tfae hY hσ hμ hDC).out 1 4

/-- Theorem 3.2 (`(1) ↔ (5)`). -/
theorem isSigmaMinimalSubcode_iff_finrank_sub_eq {C D : Submodule R X} (hDC : D ≤ C) :
    IsSigmaMinimalSubcode hY σ C D ↔ Module.finrank R C - Module.finrank R D =
      Module.finrank R ↥(supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) ⊔ C) -
        latticeRk (setSupport hY σ (D : Set X)) :=
  (isSigmaMinimalSubcode_tfae hY hσ hμ hDC).out 1 5

/-- Theorem 3.2 (`(1) ↔ (6)`). -/
theorem isSigmaMinimalSubcode_iff_forall_subset_of_setSupport_le {C D : Submodule R X}
    (hDC : D ≤ C) : IsSigmaMinimalSubcode hY σ C D ↔ ∀ A : Set X, A ⊆ (C : Set X) →
      setSupport hY σ A ≤ setSupport hY σ (D : Set X) → A ⊆ (D : Set X) :=
  (isSigmaMinimalSubcode_tfae hY hσ hμ hDC).out 1 6

/-- Theorem 3.2 (`(1) ↔ (7)`). -/
theorem isSigmaMinimalSubcode_iff_forall_eq_of_setSupport_le {C D : Submodule R X} (hDC : D ≤ C) :
    IsSigmaMinimalSubcode hY σ C D ↔ ∀ B : Submodule R X, B ≤ C →
      Module.finrank R B = Module.finrank R D →
      setSupport hY σ (B : Set X) ≤ setSupport hY σ (D : Set X) → B = D :=
  (isSigmaMinimalSubcode_tfae hY hσ hμ hDC).out 1 7

/-- Theorem 3.2 (`(1) ↔ (8)`). -/
theorem isSigmaMinimalSubcode_iff_forall_eq_of_le_finrank_inf {C D : Submodule R X} (hDC : D ≤ C) :
    IsSigmaMinimalSubcode hY σ C D ↔ ∀ z : Y, z ≤ setSupport hY σ (D : Set X) →
      Module.finrank R D ≤ Module.finrank R ↥(C ⊓ supportSubmodule R σ hσ z) →
      z = setSupport hY σ (D : Set X) := (isSigmaMinimalSubcode_tfae hY hσ hμ hDC).out 1 8

/-- Theorem 3.3: four-way equivalence characterizing `(σ, r)`-minimal codes. -/
theorem isSigmaMinimalCode_tfae (C : Submodule R X) (r : ℕ) : List.TFAE [
    IsSigmaMinimalCode hY σ C r,
    ∀ D B : Submodule R X, D ≤ C → B ≤ C → Module.finrank R D = r → Module.finrank R B = r →
      setSupport hY σ (D : Set X) ≤ setSupport hY σ (B : Set X) → D = B,
    ∀ D : Submodule R X, D ≤ C → Module.finrank R D = r → IsSigmaMaximalSubcode hY σ C D,
    ∀ W D : Submodule R X, W ≤ C → D ≤ W → Module.finrank R W = r + 1 →
      Module.finrank R D = r → setSupport hY σ (D : Set X) ≠ setSupport hY σ (W : Set X)] := by
  tfae_have 1 → 2 := fun h1 D B hDC hBC hD hB hle ↦
    ((isSigmaMinimalSubcode_iff_forall_eq_of_setSupport_le hY hσ hμ hBC).mp (h1 B hBC hB))
      D hDC (hD.trans hB.symm) hle
  tfae_have 2 → 1 := fun h2 D hDC hD ↦
    ⟨hDC, fun B hBC hBD hle ↦ by rw [h2 B D hBC hDC (hBD.trans hD) hD hle]⟩
  tfae_have 2 → 3 := fun h2 D hDC hD ↦
    ⟨hDC, fun B hBC hBD hle ↦ (h2 D B hDC hBC hD (hBD.trans hD) hle).symm⟩
  tfae_have 3 → 2 := fun h3 D B hDC hBC hD hB hle ↦
    ((h3 D hDC hD).2 B hBC (hB.trans hD.symm) hle).symm
  tfae_have 1 → 4 := fun h1 W D hWC hDW hW hD ↦
    (isSigmaMinimalSubcode_iff_forall_setSupport_ne hY hσ hμ (hDW.trans hWC)).mp
      (h1 D (hDW.trans hWC) hD) W hDW hWC (by rw [hD, hW])
  tfae_have 4 → 1 := fun h4 D hDC hD ↦
    (isSigmaMinimalSubcode_iff_forall_setSupport_ne hY hσ hμ hDC).mpr
      fun W hDW hWC hW ↦ h4 W D hWC hDW (by rw [hW, hD]) hD
  tfae_finish

/-- Theorem 3.3 (`(1) ↔ (2)`). -/
theorem isSigmaMinimalCode_iff_forall_eq_of_setSupport_le (C : Submodule R X) (r : ℕ) :
    IsSigmaMinimalCode hY σ C r ↔ ∀ D B : Submodule R X, D ≤ C → B ≤ C →
      Module.finrank R D = r → Module.finrank R B = r →
      setSupport hY σ (D : Set X) ≤ setSupport hY σ (B : Set X) → D = B :=
  (isSigmaMinimalCode_tfae hY hσ hμ C r).out 1 2

/-- Theorem 3.3 (`(1) ↔ (3)`). -/
theorem isSigmaMinimalCode_iff_forall_isSigmaMaximalSubcode (C : Submodule R X) (r : ℕ) :
    IsSigmaMinimalCode hY σ C r ↔
      ∀ D : Submodule R X, D ≤ C → Module.finrank R D = r → IsSigmaMaximalSubcode hY σ C D :=
  (isSigmaMinimalCode_tfae hY hσ hμ C r).out 1 3

/-- Theorem 3.3 (`(1) ↔ (4)`). -/
theorem isSigmaMinimalCode_iff_forall_setSupport_ne (C : Submodule R X) (r : ℕ) :
    IsSigmaMinimalCode hY σ C r ↔ ∀ W D : Submodule R X, W ≤ C → D ≤ W →
      Module.finrank R W = r + 1 → Module.finrank R D = r →
      setSupport hY σ (D : Set X) ≠ setSupport hY σ (W : Set X) :=
  (isSigmaMinimalCode_tfae hY hσ hμ C r).out 1 4

/-- Corollary 3.1(1a): `dim C - dim D ≤ rk(λ(C)) - rk(λ(D))` for `σ`-minimal `D` in `C`. -/
theorem finrank_sub_le_latticeRk_sub_of_isSigmaMinimalSubcode {C D : Submodule R X}
    (hCD : IsSigmaMinimalSubcode hY σ C D) : Module.finrank R C - Module.finrank R D ≤
      latticeRk (setSupport hY σ (C : Set X)) - latticeRk (setSupport hY σ (D : Set X)) := by
  have h5 := (isSigmaMinimalSubcode_iff_finrank_sub_eq hY hσ hμ hCD.1).mp hCD
  have hdim_le := Submodule.finrank_mono (sup_le (supportSubmodule_mono σ hσ
    (setSupport_mono hY σ hCD.1)) (le_supportSubmodule_setSupport hY hσ C))
  rw [hμ] at hdim_le; omega

/-- Corollary 3.1(1b): equality in Corollary 3.1(1a) iff `μ(λ(D)) + C = μ(λ(C))`. -/
theorem finrank_sub_eq_latticeRk_sub_iff {C D : Submodule R X}
    (hCD : IsSigmaMinimalSubcode hY σ C D) : Module.finrank R C - Module.finrank R D =
        latticeRk (setSupport hY σ (C : Set X)) - latticeRk (setSupport hY σ (D : Set X)) ↔
      supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) ⊔ C =
        supportSubmodule R σ hσ (setSupport hY σ (C : Set X)) := by
  have h5 := (isSigmaMinimalSubcode_iff_finrank_sub_eq hY hσ hμ hCD.1).mp hCD
  have hsup_le : supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) ⊔ C ≤
      supportSubmodule R σ hσ (setSupport hY σ (C : Set X)) :=
    sup_le (supportSubmodule_mono σ hσ (setSupport_mono hY σ hCD.1))
      (le_supportSubmodule_setSupport hY hσ C)
  have hmuD_le : latticeRk (setSupport hY σ (D : Set X)) ≤
      Module.finrank R ↥(supportSubmodule R σ hσ (setSupport hY σ (D : Set X)) ⊔ C) := by
    rw [← hμ]; exact Submodule.finrank_mono le_sup_left
  have hDleC_rk := latticeRk_mono hY (setSupport_mono hY σ hCD.1)
  refine ⟨fun heq ↦ Submodule.eq_of_le_of_finrank_eq hsup_le (by rw [hμ]; omega),
    fun heq ↦ by rw [h5, heq, hμ]⟩

/-- Corollary 3.1(2): for `(σ, r)`-minimal `C` of dimension `k ≥ r`, every `r`-dimensional
`D ≤ C` satisfies `rk(λ(D)) ≤ rk(λ(C)) - k + r`. -/
theorem latticeRk_setSupport_le_of_isSigmaMinimalCode {C D : Submodule R X} {k r : ℕ}
    (hCk : Module.finrank R C = k) (hrk : r ≤ k) (hCmin : IsSigmaMinimalCode hY σ C r)
    (hDC : D ≤ C) (hDr : Module.finrank R D = r) :
    latticeRk (setSupport hY σ (D : Set X)) ≤ latticeRk (setSupport hY σ (C : Set X)) - k + r := by
  have hbound := finrank_sub_le_latticeRk_sub_of_isSigmaMinimalSubcode hY hσ hμ (hCmin D hDC hDr)
  have hCle : k ≤ latticeRk (setSupport hY σ (C : Set X)) := by
    have := Submodule.finrank_mono (le_supportSubmodule_setSupport hY hσ C)
    rw [hμ, hCk] at this; exact this
  have hDleC_rk := latticeRk_mono hY (setSupport_mono hY σ hDC); omega

/-- Corollary 3.2: for `r + 1 ≤ t ≤ k` and `dim C = k`, `C` is `(σ, r)`-minimal iff every
`t`-dimensional submodule of `C` is `(σ, r)`-minimal. -/
theorem isSigmaMinimalCode_iff_forall_finrank_eq {C : Submodule R X} {k r t : ℕ}
    (hrt : r + 1 ≤ t) (htk : t ≤ k) (hCk : Module.finrank R C = k) :
    IsSigmaMinimalCode hY σ C r ↔
      ∀ L : Submodule R X, L ≤ C → Module.finrank R L = t → IsSigmaMinimalCode hY σ L r := by
  refine ⟨fun hC L hLC _ D hDL hDr ↦ (hC D (hDL.trans hLC) hDr).mono_right hY hLC hDL, fun hL ↦ ?_⟩
  rw [isSigmaMinimalCode_iff_forall_setSupport_ne hY hσ hμ]; intro W D hWC hDW hW hD
  obtain ⟨L, hWL, hLC, hLdim⟩ := exists_le_and_le_and_finrank_eq hWC
    (by omega : Module.finrank R W ≤ t) (by omega : t ≤ Module.finrank R C)
  exact (isSigmaMinimalCode_iff_forall_setSupport_ne hY hσ hμ L r).mp (hL L hLC hLdim)
    W D hWL hDW hW hD

end SublinearRank

/-- Corollary 3.3(1): if `D < C` is `σ`-maximal in `C`, every `U ≤ D` is `σ`-maximal in `C`. -/
theorem isSigmaMaximalSubcode_of_le {σ : X → Y} (hσ : IsSublinearSupport R σ)
    {C D U : Submodule R X} (hDC : D < C) (hDmax : IsSigmaMaximalSubcode hY σ C D) (hUD : U ≤ D) :
    IsSigmaMaximalSubcode hY σ C U := by
  refine ⟨hUD.trans hDC.le, fun V hVC hVU hle ↦ ?_⟩
  have hstep : ∀ W : Submodule R X, U ⊔ W = D → Disjoint U W → V ⊔ W = D ∧ Disjoint V W := by
    intro W hUW hdisj
    have hD_sup : setSupport hY σ (D : Set X) ≤
        setSupport hY σ ((V ⊔ W : Submodule R X) : Set X) := by
      rw [← hUW, setSupport_sup_eq hY hσ U W, setSupport_sup_eq hY hσ V W]
      exact sup_le_sup_right hle _
    have hVW_dim : Module.finrank R ↥(V ⊔ W) ≤ Module.finrank R D := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq V W
      rw [hUW, hdisj.eq_bot, finrank_bot, add_zero] at h1; omega
    have hVWC : V ⊔ W ≤ C := sup_le hVC ((hUW ▸ le_sup_right).trans hDC.le)
    obtain ⟨P, hVWP, hPC, hPdim⟩ := exists_le_and_le_and_finrank_eq hVWC
      hVW_dim (Submodule.finrank_mono hDC.le)
    have hDeqP := hDmax.2 P hPC hPdim (hD_sup.trans (setSupport_mono hY σ hVWP))
    have hVW_eq_D : V ⊔ W = D := by
      by_contra hne; have hVW_lt_D : V ⊔ W < D := lt_of_le_of_ne (hDeqP ▸ hVWP) hne
      obtain ⟨x, hxC, hxD⟩ := IsConcreteLE.not_le_iff_exists.mp hDC.not_ge
      have hVWI_dim : Module.finrank R ↥(V ⊔ W ⊔ R ∙ x) ≤ Module.finrank R D := by
        have := Submodule.finrank_lt_finrank_of_lt hVW_lt_D
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ W) (R ∙ x)
        rw [finrank_span_singleton fun (h0 : x = 0) ↦ hxD (h0 ▸ D.zero_mem)] at hadd; omega
      obtain ⟨Q, hVWIQ, hQC, hQdim⟩ := exists_le_and_le_and_finrank_eq
        (sup_le hVWC (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxC)))
        hVWI_dim (Submodule.finrank_mono hDC.le)
      have hDeqQ := hDmax.2 Q hQC hQdim
        (hD_sup.trans (setSupport_mono hY σ ((le_sup_left : V ⊔ W ≤ V ⊔ W ⊔ R ∙ x).trans hVWIQ)))
      exact hxD (((le_sup_right : R ∙ x ≤ V ⊔ W ⊔ R ∙ x).trans (hDeqQ ▸ hVWIQ))
        (Submodule.mem_span_singleton_self x))
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hUW, hdisj.eq_bot, finrank_bot, add_zero] at h1; rw [hVW_eq_D, hVU] at h2
    exact ⟨hVW_eq_D, disjoint_iff.mpr ((Submodule.finrank_eq_zero (R := R)).mp (by omega))⟩
  obtain ⟨L, hUL, hUL_disj⟩ := exists_sup_eq_and_disjoint_of_le hUD
  have hVD : V ≤ D := le_sup_left.trans (hstep L hUL hUL_disj).1.le
  by_contra hVneU
  obtain ⟨x, hxV, hxU⟩ := IsConcreteLE.not_le_iff_exists.mp
    fun hVU_le ↦ hVneU (Submodule.eq_of_le_of_finrank_eq hVU_le hVU)
  have hIV : R ∙ x ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxV)
  have hUI_disj := Submodule.disjoint_span_singleton_of_notMem hxU
  obtain ⟨M₀, hUIM₀, hUIM₀_disj⟩ := exists_sup_eq_and_disjoint_of_le
    (sup_le hUD (hIV.trans hVD))
  let M : Submodule R X := R ∙ x ⊔ M₀
  have hUM : U ⊔ M = D := by rw [← sup_assoc]; exact hUIM₀
  have hUM_disj : Disjoint U M := by
    have hIM₀ : R ∙ x ⊓ M₀ = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_right M₀ le_sup_right).trans hUIM₀_disj.le_bot)
    have hMdim : Module.finrank R M = Module.finrank R ↥(R ∙ x ⊔ M₀) := rfl
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ R ∙ x) M₀
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U (R ∙ x)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq U M
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (R ∙ x) M₀
    rw [hUIM₀, hUIM₀_disj.eq_bot, finrank_bot, add_zero] at h1
    rw [hUI_disj.eq_bot, finrank_bot, add_zero] at h2; rw [hUM] at h3
    rw [hIM₀, finrank_bot, add_zero] at h4
    exact disjoint_iff.mpr ((Submodule.finrank_eq_zero (R := R)).mp (by omega))
  have hIbot : R ∙ x ⊓ M = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right M hIV).trans (hstep M hUM hUM_disj).2.le_bot)
  have hmem0 : x ∈ (⊥ : Submodule R X) := by
    rw [← hIbot]; exact ⟨Submodule.mem_span_singleton_self x,
      Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)⟩
  exact hxU ((Submodule.mem_bot R).mp hmem0 ▸ U.zero_mem)

/-- Corollary 3.3(2): if `C` is `(σ, r)`-minimal with `r < dim C`, `C` is `(σ, s)`-minimal for
`s ≤ r`. -/
theorem isSigmaMinimalCode_of_le {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
    {C : Submodule R X} {r s : ℕ} (hrC : r < Module.finrank R C)
    (hCr : IsSigmaMinimalCode hY σ C r) (hsr : s ≤ r) : IsSigmaMinimalCode hY σ C s := by
  rw [isSigmaMinimalCode_iff_forall_isSigmaMaximalSubcode hY hσ hμ]; intro B hBC hBs
  obtain ⟨D, hBD, hDC, hDr⟩ := exists_le_and_le_and_finrank_eq hBC
    (by omega : Module.finrank R B ≤ r) hrC.le
  exact isSigmaMaximalSubcode_of_le hY hσ (lt_of_le_of_ne hDC fun heq ↦ by rw [heq] at hDr; omega)
    ((isSigmaMinimalCode_iff_forall_isSigmaMaximalSubcode hY hσ hμ C r).mp hCr D hDC hDr) hBD

end FiniteDimAmbient

end Section3_2

section Section3_3

section CountDef

variable {R X Y : Type*} [DivisionRing R] [AddCommGroup X] [Module R X] [Lattice Y] [OrderBot Y]
  {n : ℕ} (hY : HasLatticeLength Y n)

/-- Number `ψ(k, r)` of `k`-dimensional `R`-subcodes of `X` that are not `(σ, r)`-minimal. -/
noncomputable def nonMinimalCount (σ : X → Y) (k r : ℕ) : ℕ :=
  Nat.card {C : Submodule R X // Module.finrank R C = k ∧ ¬ IsSigmaMinimalCode hY σ C r}

/-- Definitional expansion of `nonMinimalCount`. -/
theorem nonMinimalCount_def (σ : X → Y) (k r : ℕ) : nonMinimalCount (R := R) (X := X) hY σ k r =
    Nat.card {C : Submodule R X // Module.finrank R C = k ∧ ¬ IsSigmaMinimalCode hY σ C r} := rfl

end CountDef

variable {R X Y : Type*} [Field R] [Fintype R] [AddCommGroup X] [Module R X]
  [FiniteDimensional R X] [Lattice Y] [OrderBot Y] {n : ℕ} (hY : HasLatticeLength Y n)

private lemma qBinom_eq_prod_Icc_real {q : ℝ} (hq : 1 < q) {m k : ℕ} (hk : k ≤ m) :
    qBinom q m k = ∏ i ∈ Finset.Icc 1 k, ((q ^ (i + m - k) - 1) / (q ^ i - 1)) := by
  rw [qBinom_eq_prod_div_prod hq hk]
  have hrefl : ∏ j ∈ Finset.range k, (q ^ (m - j) - 1) =
      ∏ j ∈ Finset.range k, (q ^ ((j + 1) + m - k) - 1) := by
    calc ∏ j ∈ Finset.range k, (q ^ (m - j) - 1)
        = ∏ j ∈ Finset.range k, (q ^ (m - (k - 1 - j)) - 1) := by
          simpa using (Finset.prod_range_reflect (fun j ↦ q ^ (m - j) - 1) k).symm
      _ = ∏ j ∈ Finset.range k, (q ^ ((j + 1) + m - k) - 1) :=
          Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; congr 2; omega
  rw [hrefl, ← Finset.prod_div_distrib]
  exact Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hi; omega), by have := Finset.mem_Icc.mp hi; omega⟩)
    fun _ _ ↦ rfl

private lemma prod_Icc_mul_qBinom_eq_real {q : ℝ} (hq : 1 < q) {n k t : ℕ}
    (htk : t ≤ k) (hkn : k ≤ n) :
    (∏ i ∈ Finset.Icc (k - t + 1) k, ((q ^ (i + n - k) - 1) / (q ^ i - 1))) *
        qBinom q (n - t) (k - t) = qBinom q n k := by
  rw [qBinom_eq_prod_Icc_real hq (by omega : k - t ≤ n - t), qBinom_eq_prod_Icc_real hq hkn]
  have hcongr : ∏ i ∈ Finset.Icc 1 (k - t), ((q ^ (i + (n - t) - (k - t)) - 1) / (q ^ i - 1)) =
      ∏ i ∈ Finset.Icc 1 (k - t), ((q ^ (i + n - k) - 1) / (q ^ i - 1)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have := (Finset.mem_Icc.mp hi).2; rw [show i + (n - t) - (k - t) = i + n - k by omega]
  have hdisj : Disjoint (Finset.Icc 1 (k - t)) (Finset.Icc (k - t + 1) k) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
  have hunion : Finset.Icc 1 (k - t) ∪ Finset.Icc (k - t + 1) k = Finset.Icc 1 k := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hcongr, mul_comm, ← Finset.prod_union hdisj, hunion]

/-- Theorem 3.4(a): for `r + 1 ≤ t ≤ k`, `ψ(k, r) ≤ ψ(t, r) * bin_q(n - t, k - t)`. -/
theorem nonMinimalCount_le_mul_qBinom (hX : Module.finrank R X = n) {σ : X → Y}
    (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
    {k r t : ℕ} (hrt : r + 1 ≤ t) (htk : t ≤ k) :
    nonMinimalCount (R := R) (X := X) hY σ k r ≤
      nonMinimalCount (R := R) (X := X) hY σ t r * qBinom (Fintype.card R) (n - t) (k - t) := by
  have _ : Finite X := Module.finite_of_finite R; cases nonempty_fintype X; classical
  let Sk := Finset.univ.filter
    (fun C : Submodule R X ↦ Module.finrank R C = k ∧ ¬ IsSigmaMinimalCode hY σ C r)
  let St := Finset.univ.filter
    (fun A : Submodule R X ↦ Module.finrank R A = t ∧ ¬ IsSigmaMinimalCode hY σ A r)
  let T := St.sigma (fun A ↦ Finset.univ.filter
    (fun C : Submodule R X ↦ A ≤ C ∧ Module.finrank R C = k))
  have hsub : Sk ⊆ T.image Sigma.snd := fun C hC ↦ by
    simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    have hnot := mt (isSigmaMinimalCode_iff_forall_finrank_eq hY hσ hμ hrt htk hC.1).mpr hC.2
    push Not at hnot; obtain ⟨A, hAC, hAt, hAnon⟩ := hnot
    exact Finset.mem_image.mpr ⟨Sigma.mk A C, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAt, hAnon⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAC, hC.1⟩⟩, rfl⟩
  have hTcard : T.card = St.card * qBinom (Fintype.card R) (n - t) (k - t) := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    simp only [St, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    have heq : Finset.univ.filter (fun C : Submodule R X ↦ A ≤ C ∧ Module.finrank R C = k) =
        Finset.univ.filter (fun C : Submodule R X ↦
          A ≤ C ∧ C ≤ (⊤ : Submodule R X) ∧ Module.finrank R C = Module.finrank R A + (k - t)) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h.1, le_top, by omega⟩, fun h ↦ ⟨h.1, by omega⟩⟩
    rw [heq, Submodule.card_le_and_le_and_finrank_eq (u := A) (a := (⊤ : Submodule R X)) le_top
      (k - t), finrank_top, hX, hA.1]
  rw [nonMinimalCount_def, nonMinimalCount_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq hTcard

/-- Theorem 3.4(b): if `ψ(t, r) < ∏_{i = k - t + 1}^k (q^{i + n - k} - 1) / (q^i - 1)`, there
exists a `k`-dimensional `(σ, r)`-minimal code `C ≤ X`. -/
theorem exists_isSigmaMinimalCode_of_nonMinimalCount_lt (hX : Module.finrank R X = n)
    {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
    {k r t : ℕ} (hrt : r + 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hlt : (nonMinimalCount (R := R) (X := X) hY σ t r : ℝ) <
      ∏ i ∈ Finset.Icc (k - t + 1) k,
        (((Fintype.card R : ℝ) ^ (i + n - k) - 1) / ((Fintype.card R : ℝ) ^ i - 1))) :
    ∃ C : Submodule R X, Module.finrank R C = k ∧ IsSigmaMinimalCode hY σ C r := by
  have _ : Finite X := Module.finite_of_finite R; cases nonempty_fintype X; classical
  have hq1 : (1 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := R)
  have hbin_pos : (0 : ℝ) < ((qBinom (Fintype.card R) (n - t) (k - t) : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos (Fintype.card R) (by omega : k - t ≤ n - t)
  have hbound : (nonMinimalCount (R := R) (X := X) hY σ k r : ℝ) ≤
      (nonMinimalCount (R := R) (X := X) hY σ t r : ℝ) *
        qBinom (Fintype.card R : ℝ) (n - t) (k - t) := by
    rw [← qBinom_natCast]; exact_mod_cast nonMinimalCount_le_mul_qBinom hY hX hσ hμ hrt htk
  have hmul_lt := mul_lt_mul_of_pos_right hlt hbin_pos
  rw [qBinom_natCast, prod_Icc_mul_qBinom_eq_real hq1 htk hkn] at hmul_lt
  have hlt_nat : nonMinimalCount (R := R) (X := X) hY σ k r < qBinom (Fintype.card R) n k := by
    exact_mod_cast show (nonMinimalCount (R := R) (X := X) hY σ k r : ℝ) <
      ((qBinom (Fintype.card R) n k : ℕ) : ℝ) from by
        rw [qBinom_natCast]; exact lt_of_le_of_lt hbound hmul_lt
  have htot : Nat.card {C : Submodule R X // Module.finrank R C = k} =
      qBinom (Fintype.card R) n k := by
    rw [Submodule.natCard_finrank_eq, hX, Nat.card_eq_fintype_card]
  rw [← htot, nonMinimalCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype] at hlt_nat
  by_contra hno; push Not at hno
  have heq : Finset.univ.filter (fun C : Submodule R X ↦ Module.finrank R C = k) =
      Finset.univ.filter (fun C : Submodule R X ↦
        Module.finrank R C = k ∧ ¬ IsSigmaMinimalCode hY σ C r) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hCk ↦ ⟨hCk, hno C hCk⟩, fun h ↦ h.1⟩
  rw [heq] at hlt_nat; exact absurd hlt_nat (lt_irrefl _)

/-- Theorem 3.5(a): for `r < n`,
`ψ(r + 1, r) ≤ (q - 1)⁻¹ ∑_{s = r + 1}^n |{B ≤ X | dim B = r, rk(λ(B)) = s}| (q^{s - r} - 1)`. -/
theorem nonMinimalCount_succ_le_sum {σ : X → Y} (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
    {r : ℕ} (hrn : r < n) :
    (nonMinimalCount (R := R) (X := X) hY σ (r + 1) r : ℝ) ≤
      (1 / ((Fintype.card R : ℝ) - 1)) * ∑ s ∈ Finset.Icc (r + 1) n,
        (Nat.card {B : Submodule R X //
          Module.finrank R B = r ∧ latticeRk (setSupport hY σ (B : Set X)) = s} : ℝ) *
          ((Fintype.card R : ℝ) ^ (s - r) - 1) := by
  have _ : Finite X := Module.finite_of_finite R; cases nonempty_fintype X; classical
  let q := Fintype.card R; have hq_gt1 : 1 < q := Fintype.one_lt_card (α := R)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt1
    linarith
  let Sr1 := Finset.univ.filter
    (fun C : Submodule R X ↦ Module.finrank R C = r + 1 ∧ ¬ IsSigmaMinimalCode hY σ C r)
  let Sr := Finset.univ.filter (fun B : Submodule R X ↦ Module.finrank R B = r)
  let T := Sr.sigma (fun B ↦ Finset.univ.filter (fun C : Submodule R X ↦ B ≤ C ∧
    C ≤ supportSubmodule R σ hσ (setSupport hY σ (B : Set X)) ∧ Module.finrank R C = r + 1))
  have hsub : Sr1 ⊆ T.image Sigma.snd := fun C hC ↦ by
    simp only [Sr1, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    have hnot := mt (isSigmaMinimalCode_iff_forall_setSupport_ne hY hσ hμ C r).mpr hC.2
    push Not at hnot; obtain ⟨W, B, hWC, hBW, hWdim, hBdim, hBeq⟩ := hnot
    have hWeqC : W = C := Submodule.eq_of_le_of_finrank_eq hWC (by omega)
    have hCmu : C ≤ supportSubmodule R σ hσ (setSupport hY σ (B : Set X)) := by
      rw [← hWeqC, hBeq]; exact le_supportSubmodule_setSupport hY hσ W
    exact Finset.mem_image.mpr ⟨Sigma.mk B C, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBdim⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWeqC ▸ hBW, hCmu, hC.1⟩⟩, rfl⟩
  have hTmul : T.card * (q - 1) =
      ∑ B ∈ Sr, (q ^ (latticeRk (setSupport hY σ (B : Set X)) - r) - 1) := by
    rw [Finset.card_sigma, Finset.sum_mul]; refine Finset.sum_congr rfl fun B hB ↦ ?_
    simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    have heq : Finset.univ.filter (fun C : Submodule R X ↦ B ≤ C ∧
          C ≤ supportSubmodule R σ hσ (setSupport hY σ (B : Set X)) ∧ Module.finrank R C = r + 1) =
        Finset.univ.filter (fun C : Submodule R X ↦ B ≤ C ∧
          C ≤ supportSubmodule R σ hσ (setSupport hY σ (B : Set X)) ∧
          Module.finrank R C = Module.finrank R B + 1) := by ext C; simp [hB]
    rw [heq, Submodule.card_le_and_le_and_finrank_eq (le_supportSubmodule_setSupport hY hσ B) 1,
      hμ, hB, qBinom_one_right_mul_sub_one]
  have hmaps : ∀ B ∈ Sr, latticeRk (setSupport hY σ (B : Set X)) ∈ Finset.Icc r n := fun B hB ↦ by
    simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    have hr_le : r ≤ latticeRk (setSupport hY σ (B : Set X)) := by
      have := Submodule.finrank_mono (le_supportSubmodule_setSupport hY hσ B)
      rw [hμ, hB] at this; exact this
    exact Finset.mem_Icc.mpr ⟨hr_le, latticeRk_le_length hY _⟩
  have hsum_eq : ∑ B ∈ Sr, (q ^ (latticeRk (setSupport hY σ (B : Set X)) - r) - 1) =
      ∑ s ∈ Finset.Icc (r + 1) n, (Finset.univ.filter (fun B : Submodule R X ↦
        Module.finrank R B = r ∧ latticeRk (setSupport hY σ (B : Set X)) = s)).card *
        (q ^ (s - r) - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.insert_Icc_add_one_left_eq_Icc hrn.le,
      Finset.sum_insert (fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega),
      Finset.sum_eq_zero fun B hB ↦ by
        simp only [Finset.mem_filter] at hB; rw [hB.2, Nat.sub_self, pow_zero, Nat.sub_self],
      zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcongr : ∑ B ∈ Sr.filter (fun B : Submodule R X ↦
            latticeRk (setSupport hY σ (B : Set X)) = s),
          (q ^ (latticeRk (setSupport hY σ (B : Set X)) - r) - 1) =
        ∑ _B ∈ Finset.univ.filter (fun B : Submodule R X ↦
            Module.finrank R B = r ∧ latticeRk (setSupport hY σ (B : Set X)) = s),
          (q ^ (s - r) - 1) :=
      Finset.sum_congr (by ext B; simp [Sr]) fun B hB ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB; rw [hB.2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hnat : Sr1.card * (q - 1) ≤ ∑ s ∈ Finset.Icc (r + 1) n,
      (Finset.univ.filter (fun B : Submodule R X ↦
        Module.finrank R B = r ∧ latticeRk (setSupport hY σ (B : Set X)) = s)).card *
        (q ^ (s - r) - 1) :=
    (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans_eq
      (hTmul.trans hsum_eq)
  have hreal : (Sr1.card : ℝ) * ((q : ℝ) - 1) ≤ ∑ s ∈ Finset.Icc (r + 1) n,
      (Nat.card {B : Submodule R X //
        Module.finrank R B = r ∧ latticeRk (setSupport hY σ (B : Set X)) = s} : ℝ) *
        ((q : ℝ) ^ (s - r) - 1) := by
    have hnat_real : ((Sr1.card * (q - 1) : ℕ) : ℝ) ≤ ((∑ s ∈ Finset.Icc (r + 1) n,
          (Finset.univ.filter (fun B : Submodule R X ↦
            Module.finrank R B = r ∧ latticeRk (setSupport hY σ (B : Set X)) = s)).card *
            (q ^ (s - r) - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub hq_gt1.le, Nat.cast_one] at hnat_real
    refine hnat_real.trans_eq ?_; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdiv := (le_div_iff₀ hqm1_pos).mpr hreal
  rw [nonMinimalCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa [Sr1, q, one_div, div_eq_inv_mul] using hdiv

/-- Theorem 3.5(b): if the upper bound of Theorem 3.5(a) is strictly less than
`∏_{i = k - r}^k (q^{i + n - k} - 1) / (q^i - 1)` for `r + 1 ≤ k ≤ n`, there exists a
`k`-dimensional `(σ, r)`-minimal code `C ≤ X`. -/
theorem exists_isSigmaMinimalCode_of_sum_lt (hX : Module.finrank R X = n) {σ : X → Y}
    (hσ : IsSublinearSupport R σ)
    (hμ : ∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y)
    {k r : ℕ} (hrk : r + 1 ≤ k) (hkn : k ≤ n)
    (hlt : (1 / ((Fintype.card R : ℝ) - 1)) * ∑ s ∈ Finset.Icc (r + 1) n,
        (Nat.card {B : Submodule R X //
          Module.finrank R B = r ∧ latticeRk (setSupport hY σ (B : Set X)) = s} : ℝ) *
          ((Fintype.card R : ℝ) ^ (s - r) - 1) <
      ∏ i ∈ Finset.Icc (k - r) k,
        (((Fintype.card R : ℝ) ^ (i + n - k) - 1) / ((Fintype.card R : ℝ) ^ i - 1))) :
    ∃ C : Submodule R X, Module.finrank R C = k ∧ IsSigmaMinimalCode hY σ C r := by
  have hbound := nonMinimalCount_succ_le_sum hY hσ hμ (by omega : r < n)
  rw [← show k - (r + 1) + 1 = k - r by omega] at hlt
  exact exists_isSigmaMinimalCode_of_nonMinimalCount_lt hY hX hσ hμ le_rfl hrk hkn
    (lt_of_le_of_lt hbound hlt)

end Section3_3

section Witnesses

/-- Non-vacuity witness (Example 3.2): the `[3, 2, 2]` binary even-weight code over `ZMod 2`
with Hamming coordinate support `σ : (Fin 3 → ZMod 2) → Finset (Fin 3)` satisfies all hypotheses
(`HasLatticeLength`, `IsSublinearSupport`, `dim(μ(y)) = rk(y)`, `dim X = 3`), is `(σ, 1)`-minimal,
while `⊤` is not `(σ, 1)`-minimal. -/
theorem exists_nonTrivial_sigmaMinimalCode :
    ∃ (R : Type) (_ : Field R) (_ : Fintype R)
      (X : Type) (_ : AddCommGroup X) (_ : Module R X) (_ : FiniteDimensional R X)
      (Y : Type) (_ : Lattice Y) (_ : OrderBot Y) (n : ℕ) (hY : HasLatticeLength Y n)
      (σ : X → Y) (hσ : IsSublinearSupport R σ),
      (∀ y : Y, Module.finrank R (supportSubmodule R σ hσ y) = latticeRk y) ∧
      Module.finrank R X = n ∧
      ∃ C : Submodule R X, 0 < Module.finrank R C ∧ Module.finrank R C < n ∧
        IsSigmaMinimalCode hY σ C 1 ∧ ¬ IsSigmaMinimalCode hY σ (⊤ : Submodule R X) 1 := by
  have card_inj : ∀ {I : Set (Finset (Fin 3))}, IsChain (· ≤ ·) I → Set.InjOn Finset.card I :=
    fun hI a ha b hb hc ↦ (hI.total ha hb).elim
      (fun h ↦ Finset.eq_of_subset_of_card_le h hc.ge)
      (fun h ↦ (Finset.eq_of_subset_of_card_le h hc.le).symm)
  let J : Finset (Finset (Fin 3)) := {∅, {0}, {0, 1}, Finset.univ}
  have hJchain : IsChain (· ≤ ·) (J : Set (Finset (Fin 3))) :=
    have hdec : ∀ a ∈ J, ∀ b ∈ J, a ≤ b ∨ b ≤ a := by decide
    fun a ha b hb _ ↦ hdec a ha b hb
  have hY : HasLatticeLength (Finset (Fin 3)) 3 := by
    refine ⟨fun I hI ↦ ⟨Set.toFinite I, ?_⟩,
      ⟨(J : Set _), hJchain, J.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩⟩
    calc I.ncard ≤ (Finset.range 4 : Set ℕ).ncard := Set.ncard_le_ncard_of_injOn Finset.card
          (fun s _ ↦ by
            simp only [Finset.mem_coe, Finset.mem_range]
            exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s))
          (card_inj hI) (Finset.finite_toSet _)
      _ = 4 := by rw [Set.ncard_coe_finset, Finset.card_range]
  let σ : (Fin 3 → ZMod 2) → Finset (Fin 3) := fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hσ : IsSublinearSupport (ZMod 2) σ := by
    refine ⟨by simp [σ], fun α β i hi ↦ ?_, fun c β i ↦ ?_⟩
    · rw [Finset.mem_union]
      simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi ⊢
      contrapose! hi; rw [hi.1, hi.2, add_zero]
    · simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
      exact fun h h0 ↦ h (by simp [h0])
  have hrk : ∀ y : Finset (Fin 3), latticeRk y = y.card := fun y ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨I, hI, hImax, _, hIcard⟩ := exists_chain_ncard_eq_latticeRk_add_one hY y
      have hle : I.ncard ≤ (Finset.range (y.card + 1) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn Finset.card (fun s hs ↦ by
          simp only [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le (Finset.card_le_card (hImax.2 hs)))
          (card_inj hI) (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Finset.card_range] at hle; omega
    · induction y using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha]
        have := latticeRk_lt_of_lt hY (Finset.ssubset_insert ha); omega
  have hμ : ∀ y : Finset (Fin 3),
      Module.finrank (ZMod 2) (supportSubmodule (ZMod 2) σ hσ y) = latticeRk y := fun y ↦ by
    rw [hrk y]
    let e : supportSubmodule (ZMod 2) σ hσ y ≃ₗ[ZMod 2] (↥y → ZMod 2) :=
      { toFun := fun x i ↦ x.1 i.1
        invFun := fun z ↦ ⟨fun i ↦ if hi : i ∈ y then z ⟨i, hi⟩ else 0, by
          intro i hi; simp only [σ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_contra hni; simp [hni] at hi⟩
        left_inv := fun x ↦ by
          ext i; by_cases hi : i ∈ y
          · simp [hi]
          · have hx : x.1 i = 0 := by_contra fun hne ↦ hi (x.2 (by simp [σ, hne]))
            simp [hi, hx]
        right_inv := fun z ↦ by ext ⟨i, hi⟩; simp [hi]
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  let v₁ : Fin 3 → ZMod 2 := ![1, 1, 0]; let v₂ : Fin 3 → ZMod 2 := ![0, 1, 1]
  let C : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2 ∙ v₁) ⊔ (ZMod 2 ∙ v₂)
  have hv₂_not : v₂ ∉ ZMod 2 ∙ v₁ := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have := congrFun hc 2; simp [v₁, v₂] at this
  have hCdim : Module.finrank (ZMod 2) C = 2 := by
    rw [Submodule.finrank_sup_span_singleton hv₂_not, finrank_span_singleton (by decide)]
  have hrk_one : ∀ D : Submodule (ZMod 2) (Fin 3 → ZMod 2), D ≤ C →
      Module.finrank (ZMod 2) D = 1 → latticeRk (setSupport hY σ (D : Set _)) = 2 := by
    intro D hDC hD
    have : Nontrivial D :=
      Submodule.nontrivial_iff_ne_bot.mpr (fun h ↦ by rw [h, finrank_bot] at hD; omega)
    obtain ⟨⟨x, hxD⟩, hx0⟩ := exists_ne (0 : D)
    have hxne : x ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
    have hDspan : D = ZMod 2 ∙ x :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxD))
        (by rw [finrank_span_singleton hxne, hD])).symm
    have hsupp : setSupport hY σ (D : Set _) = σ x := by
      refine le_antisymm ((setSupport_le_iff hY σ).mpr ?_) (le_setSupport_of_mem hY σ hxD)
      intro y hy; rw [SetLike.mem_coe, hDspan, Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy; exact hσ.2.2 c x
    rw [hsupp, hrk (σ x)]
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hDC hxD)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    fin_cases a <;> fin_cases b <;>
      first | (exfalso; apply hxne; decide) | (dsimp only [Fin.zero_eta, Fin.isValue]; decide)
  refine ⟨ZMod 2, inferInstance, inferInstance, Fin 3 → ZMod 2, inferInstance, inferInstance,
    inferInstance, Finset (Fin 3), inferInstance, inferInstance, 3, hY, σ, hσ, hμ,
    by rw [Module.finrank_fin_fun], C, by omega, by omega,
    isSigmaMinimalCode_of_forall_latticeRk_eq hY fun D B hDC hBC hD hB ↦
      (hrk_one D hDC hD).trans (hrk_one B hBC hB).symm, ?_⟩
  intro htop; let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let D₁ := ZMod 2 ∙ e₀; let D₂ := ZMod 2 ∙ v₁
  have hle : setSupport hY σ (D₁ : Set _) ≤ setSupport hY σ (D₂ : Set _) := by
    rw [setSupport_le_iff]; intro y hy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hy; obtain ⟨c, rfl⟩ := hy
    exact (hσ.2.2 c e₀).trans ((by decide : σ e₀ ≤ σ v₁).trans
      (le_setSupport_of_mem hY σ (Submodule.mem_span_singleton_self v₁)))
  have heq := (isSigmaMinimalCode_iff_forall_eq_of_setSupport_le hY hσ hμ ⊤ 1).mp htop
    D₁ D₂ le_top le_top (finrank_span_singleton (by decide))
    (finrank_span_singleton (by decide)) hle
  have he₀_mem : e₀ ∈ D₂ := by rw [← heq]; exact Submodule.mem_span_singleton_self e₀
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₀_mem
  have h0 : (1 : ZMod 2) = c * 1 := by simpa [e₀, v₁] using (congrFun hc 0).symm
  have h1 : (0 : ZMod 2) = c * 1 := by simpa [e₀, v₁] using (congrFun hc 1).symm
  exact zero_ne_one (h1.trans h0.symm)

end Witnesses

end LatticeSupport

end Papers.arxiv_2408_15592

end
