module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, "Generalized
   Cayley graphs and perfect code", arXiv:2401.11180, https://arxiv.org/abs/2401.11180. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCayley
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2401_11180.AbelianSubgroupCodes
public import Papers.arxiv_2401_11180.SubsetPerfectCode
public import Papers.arxiv_2401_11180.SymmetryAndProduct
public import Papers.arxiv_2401_11180.TotalPerfectCode

/-!
# Errata Counterexamples

Compiling counterexamples on finite groups with nontrivial involutory automorphisms for every
statement discrepancy identified in `main.tex` (`arXiv:2401.11180`).

## Main declarations

- **Auxiliary finite-group subgroups**:
  `Papers.«arxiv-2401.11180».sFourBlockSubgroup`,
  `Papers.«arxiv-2401.11180».dihedralFourSrOneSubgroup`.
- **Errata counterexamples**:
  - `Papers.«arxiv-2401.11180».lem1_empty_counterexample`,
    `Papers.«arxiv-2401.11180».lem1_empty_generator_counterexample`: empty-set failure of the
    literal equality `(α '' X⁻¹) * (α '' X) ∩ (S * S⁻¹) = {1}` in Lemma 2.1(iii)
    (`main.tex:110`).
  - `Papers.«arxiv-2401.11180».lem4_nonempty_counterexample`: nonempty perfect-code counterexample
    refuting `... = ∅` in Lemma 2.4(iii) (`main.tex:160`).
  - `Papers.«arxiv-2401.11180».sec3_totalPerfectCode_nonempty_counterexample`: nonempty
    total-perfect-code counterexample refuting `... = ∅` in Section 3 (`main.tex:524`).
  - `Papers.«arxiv-2401.11180».pro2_12_counterexample`: counterexample on `Equiv.Perm (Fin 4)`
    refuting the un-conjugated `H^β` conclusion of Proposition 2.12 (`main.tex:280-283`).
  - `Papers.«arxiv-2401.11180».sec3_pro2_12_totalPerfectCode_counterexample`: counterexample on
    `DihedralGroup 4` refuting the Section 3 transfer of Proposition 2.12 (`main.tex:540`) to
    total perfect codes without `g⁻¹ · g` conjugation of `H^β`.
  - `Papers.«arxiv-2401.11180».sec2_product_totalPerfectCode_counterexample`: counterexample on
    `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)` refuting the second Section 2 product
    proposition (`main.tex:340-343`) when factor codes are only subgroup perfect codes.
  - `Papers.«arxiv-2401.11180».cor4_odd_order_inv_counterexample`: counterexample on
    `Multiplicative (ZMod 3 × ZMod 3)` showing an odd-order abelian subgroup need not be a
    subgroup perfect code with respect to inversion `MulEquiv.inv`.

## Source correspondence

Corresponds to `README.md#formalization-notes` and `main.tex`
(`arXiv:2401.11180`):
- Lemma 2.1(iii) (`\label{lem1}`, `main.tex:110`): `lem1_empty_counterexample`,
  `lem1_empty_generator_counterexample`.
- Lemma 2.4(iii) (`\label{lem4}`, `main.tex:160`): `lem4_nonempty_counterexample`.
- Proposition 3.1(iii) (`main.tex:524`): `sec3_totalPerfectCode_nonempty_counterexample`.
- Proposition 2.12 (`\label{pro2.12}`, `main.tex:280-283`): `pro2_12_counterexample`.
- Section 3 transfer of Proposition 2.12 (`main.tex:540`):
  `sec3_pro2_12_totalPerfectCode_counterexample`.
- Proposition 2.15 (`main.tex:340-343`): `sec2_product_totalPerfectCode_counterexample`.
- Corollary 2.20 (`\label{cor4}`, `main.tex:480-489`): `cor4_odd_order_inv_counterexample`.

## Formalization notes

Each counterexample here witnesses a documented discrepancy in `README.md#formalization-notes`
while satisfying all standing paper hypotheses (`Finite G`, `α ^ 2 = 1`, `α ≠ 1`).
-/

public section

namespace Papers.arxiv_2401_11180

open Pointwise SimpleGraph

/-! ### 1. Auxiliary Finite-Group Subgroups -/

section Helpers

/-- Sylow `2`-subgroup of `Equiv.Perm (Fin 4)` stabilizing the partition `{{0, 1}, {2, 3}}`. -/
def sFourBlockSubgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {p | ∃ b : Bool, ∀ x : Fin 4, decide ((p x).val < 2) = xor b (decide (x.val < 2))}
  one_mem' := ⟨false, fun x ↦ by simp⟩
  mul_mem' {a b} := by
    rintro ⟨ba, ha⟩ ⟨bb, hb⟩
    refine ⟨xor ba bb, fun x ↦ ?_⟩
    change decide ((a (b x)).val < 2) = xor (xor ba bb) (decide (x.val < 2))
    rw [ha (b x), hb x, Bool.xor_assoc]
  inv_mem' {a} := by
    rintro ⟨b, ha⟩
    refine ⟨b, fun x ↦ ?_⟩
    have hx := ha (a.symm x)
    rw [a.apply_symm_apply x] at hx
    change decide ((a.symm x).val < 2) = xor b (decide (x.val < 2))
    rw [hx, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

@[simp, grind =]
theorem mem_sFourBlockSubgroup_iff {p : Equiv.Perm (Fin 4)} :
    p ∈ sFourBlockSubgroup ↔
      ∃ b : Bool, ∀ x : Fin 4, decide ((p x).val < 2) = xor b (decide (x.val < 2)) :=
  Iff.rfl

/-- Carrier characterization of `sFourBlockSubgroup`. -/
theorem coe_sFourBlockSubgroup :
    (sFourBlockSubgroup : Set (Equiv.Perm (Fin 4))) =
      {p | ∃ b : Bool, ∀ x : Fin 4, decide ((p x).val < 2) = xor b (decide (x.val < 2))} :=
  Set.ext fun _ ↦ mem_sFourBlockSubgroup_iff

private instance instDecidablePredMemSFourBlockSubgroup :
    DecidablePred (· ∈ sFourBlockSubgroup) := fun p ↦
  inferInstanceAs (Decidable (∃ b : Bool, ∀ x : Fin 4,
    decide ((p x).val < 2) = xor b (decide (x.val < 2))))

/-- Reflection subgroup `{r 0, sr 1}` of order `2` in `DihedralGroup 4`. -/
def dihedralFourSrOneSubgroup : Subgroup (DihedralGroup 4) where
  carrier := {g | g = .r 0 ∨ g = .sr 1}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl <;> decide

@[simp, grind =]
theorem mem_dihedralFourSrOneSubgroup_iff {g : DihedralGroup 4} :
    g ∈ dihedralFourSrOneSubgroup ↔ g = .r 0 ∨ g = .sr 1 :=
  Iff.rfl

/-- Carrier characterization of `dihedralFourSrOneSubgroup`. -/
theorem coe_dihedralFourSrOneSubgroup :
    (dihedralFourSrOneSubgroup : Set (DihedralGroup 4)) = {g | g = .r 0 ∨ g = .sr 1} :=
  Set.ext fun _ ↦ mem_dihedralFourSrOneSubgroup_iff

private instance instDecidablePredMemDihedralFourSrOneSubgroup :
    DecidablePred (· ∈ dihedralFourSrOneSubgroup) := fun g ↦
  inferInstanceAs (Decidable (g = .r 0 ∨ g = .sr 1))

private abbrev zmodFourInvAut : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _

private abbrev zmodFourOneSet : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 1}

private abbrev zmodFourTwoSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.closure {Multiplicative.ofAdd 2}

private lemma zmodFour_two_closure_mem_iff (x : Multiplicative (ZMod 4)) :
    x ∈ zmodFourTwoSubgroup ↔
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 2 := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact Or.inr (Set.mem_singleton_iff.mp hy)
    | one => exact Or.inl rfl
    | mul y z _ _ hy hz =>
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
    | inv y _ hy =>
      rcases hy with rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure rfl

private lemma zmodFour_isPerfectCode_two_subgroup :
    zmodFourInvAut ^ 2 = 1 ∧ zmodFourInvAut ≠ 1 ∧
      MulAut.IsGenCayleySubset zmodFourInvAut zmodFourOneSet ∧
      (genCayley zmodFourOneSet zmodFourInvAut).IsPerfectCode
        (zmodFourTwoSubgroup : Set (Multiplicative (ZMod 4))) ∧
      zmodFourOneSet⁻¹ ≠ zmodFourOneSet := by
  have hα : zmodFourInvAut ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ inv_inv x
  have hα_ne : zmodFourInvAut ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : MulAut (Multiplicative (ZMod 4)) ↦
      Multiplicative.toAdd (f (Multiplicative.ofAdd 1))) h
    change (-1 : ZMod 4) = 1 at h0
    revert h0; decide
  have hs : MulAut.IsGenCayleySubset zmodFourInvAut zmodFourOneSet := by
    rw [MulAut.isGenCayleySubset_mulEquivInv_iff, Set.disjoint_singleton_left]
    rintro ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    have ha : (2 : ZMod 4) * a = 1 := by
      simpa [sq, two_mul] using congrArg Multiplicative.toAdd hg
    fin_cases a <;> revert ha <;> decide
  have hmap : zmodFourTwoSubgroup.map
      (zmodFourInvAut : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4)) =
      zmodFourTwoSubgroup := by
    ext x
    simp only [Subgroup.mem_map, zmodFour_two_closure_mem_iff]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩ <;> decide
    · rintro (rfl | rfl)
      · exact ⟨Multiplicative.ofAdd 0, Or.inl rfl, by decide⟩
      · exact ⟨Multiplicative.ofAdd 2, Or.inr rfl, by decide⟩
  have hcomp : Subgroup.IsComplement (zmodFourTwoSubgroup : Set (Multiplicative (ZMod 4)))
      (insert 1 zmodFourOneSet) := by
    rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
    intro g
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hsolve (t₀ t₁ : Multiplicative (ZMod 4))
        (ht₀ : t₀ ∈ insert (1 : Multiplicative (ZMod 4)) zmodFourOneSet)
        (hm₀ : Multiplicative.ofAdd a * t₀⁻¹ ∈ zmodFourTwoSubgroup)
        (hnm₁ : Multiplicative.ofAdd a * t₁⁻¹ ∉ zmodFourTwoSubgroup)
        (ht_cases : ∀ t ∈ insert (1 : Multiplicative (ZMod 4)) zmodFourOneSet,
          t = t₀ ∨ t = t₁) :
        ∃! t : ↑(insert (1 : Multiplicative (ZMod 4)) zmodFourOneSet),
          Multiplicative.ofAdd a * (t : Multiplicative (ZMod 4))⁻¹ ∈
            (zmodFourTwoSubgroup : Set _) :=
      ⟨⟨t₀, ht₀⟩, hm₀, fun ⟨t, ht⟩ hmt ↦ Subtype.ext <|
        (ht_cases t ht).elim id fun ht1 ↦ False.elim (hnm₁ (ht1 ▸ hmt))⟩
    fin_cases a
    · exact hsolve (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
        (Set.mem_insert 1 zmodFourOneSet)
        ((zmodFour_two_closure_mem_iff _).mpr (Or.inl (by decide)))
        (fun hm ↦ by
          rcases (zmodFour_two_closure_mem_iff _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inl rfl; exact Or.inr ht]
    · exact hsolve (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0)
        (Set.mem_insert_of_mem 1 rfl)
        ((zmodFour_two_closure_mem_iff _).mpr (Or.inl (by decide)))
        (fun hm ↦ by
          rcases (zmodFour_two_closure_mem_iff _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inr rfl; exact Or.inl ht]
    · exact hsolve (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
        (Set.mem_insert 1 zmodFourOneSet)
        ((zmodFour_two_closure_mem_iff _).mpr (Or.inr (by decide)))
        (fun hm ↦ by
          rcases (zmodFour_two_closure_mem_iff _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inl rfl; exact Or.inr ht]
    · exact hsolve (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0)
        (Set.mem_insert_of_mem 1 rfl)
        ((zmodFour_two_closure_mem_iff _).mpr (Or.inr (by decide)))
        (fun hm ↦ by
          rcases (zmodFour_two_closure_mem_iff _).mp hm with h | h <;> revert h <;> decide)
        fun t ht ↦ by rcases ht with rfl | ht <;> [exact Or.inr rfl; exact Or.inl ht]
  have hpc : (genCayley zmodFourOneSet zmodFourInvAut).IsPerfectCode
      (zmodFourTwoSubgroup : Set (Multiplicative (ZMod 4))) :=
    (isPerfectCode_subgroup_iff hα hs zmodFourTwoSubgroup).mpr ⟨hmap, hcomp⟩
  have hS_inv : zmodFourOneSet⁻¹ ≠ zmodFourOneSet := by
    intro h
    have hmem : Multiplicative.ofAdd (3 : ZMod 4) ∈ zmodFourOneSet⁻¹ := by
      rw [Set.mem_inv]
      change Multiplicative.ofAdd (-3 : ZMod 4) = Multiplicative.ofAdd 1
      decide
    rw [h] at hmem
    revert hmem; decide
  exact ⟨hα, hα_ne, hs, hpc, hS_inv⟩

end Helpers

/-! ### 2. Compiling Counterexamples for Errata Items -/

section ErrataCounterexamples

/-- On `Multiplicative (ZMod 4)` with inversion `α = MulEquiv.inv _`, `S = {ofAdd 1}` (`α ^ 2 = 1`,
`α ≠ 1`, `IsGenCayleySubset α S`), and `X = ∅`, every vertex of `genCayley S α` has at most one
neighbor in `X` and the translates `(α '' X) * {s}` (`s ∈ S`) are pairwise disjoint, while
`((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = ∅ ≠ {1}`. -/
theorem lem1_empty_counterexample :
    let α : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _
    let S : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 1}
    let X : Set (Multiplicative (ZMod 4)) := ∅
    α ^ 2 = 1 ∧ α ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (∀ g : Multiplicative (ZMod 4), ∀ x₁ ∈ X, ∀ x₂ ∈ X,
        (genCayley S α).Adj g x₁ → (genCayley S α).Adj g x₂ → x₁ = x₂) ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint ((α '' X) * {s₁}) ((α '' X) * {s₂})) ∧
      ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ≠ {1} := by
  obtain ⟨hα, hα_ne, hs, -, -⟩ := zmodFour_isPerfectCode_two_subgroup
  refine ⟨hα, hα_ne, hs, fun _ _ hx ↦ False.elim hx, fun _ _ _ _ _ ↦ by simp, ?_⟩
  intro h
  have hmem := h.symm.subset (Set.mem_singleton (1 : Multiplicative (ZMod 4)))
  simp at hmem

/-- With `S = ∅` and `X = {1}` on `Multiplicative (ZMod 4)` under inversion `α = MulEquiv.inv _`,
every vertex of `genCayley S α` has at most one neighbor in `X` and the translates `(α '' X) * {s}`
(`s ∈ S`) are pairwise disjoint, while `((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = ∅ ≠ {1}`. -/
theorem lem1_empty_generator_counterexample :
    let α : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _
    let S : Set (Multiplicative (ZMod 4)) := ∅
    let X : Set (Multiplicative (ZMod 4)) := {1}
    α ^ 2 = 1 ∧ α ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (∀ g : Multiplicative (ZMod 4), ∀ x₁ ∈ X, ∀ x₂ ∈ X,
        (genCayley S α).Adj g x₁ → (genCayley S α).Adj g x₂ → x₁ = x₂) ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint ((α '' X) * {s₁}) ((α '' X) * {s₂})) ∧
      ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ≠ {1} := by
  obtain ⟨hα, hα_ne, -, -, -⟩ := zmodFour_isPerfectCode_two_subgroup
  refine ⟨hα, hα_ne, MulAut.isGenCayleySubset_empty zmodFourInvAut,
    fun g x₁ hx₁ x₂ hx₂ _ _ ↦ by simp_all, fun _ hs₁ ↦ False.elim hs₁, ?_⟩
  intro h
  have hmem := h.symm.subset (Set.mem_singleton (1 : Multiplicative (ZMod 4)))
  simp at hmem

/-- On `Multiplicative (ZMod 4)` with inversion `α = MulEquiv.inv _`, `S = {ofAdd 1}`, and
`H = Subgroup.closure {ofAdd 2}`, `(H : Set _)` is a perfect code of `genCayley S α` satisfying
`|G| = |H|(|S| + 1)` and `Disjoint ((α '' H⁻¹) * H) S`, yet
`((α '' H⁻¹) * (α '' H)) ∩ (S * S⁻¹) ≠ ∅` because `1` belongs to the intersection. -/
theorem lem4_nonempty_counterexample :
    let α : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _
    let S : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 1}
    let H : Subgroup (Multiplicative (ZMod 4)) := Subgroup.closure {Multiplicative.ofAdd 2}
    α ^ 2 = 1 ∧ α ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (genCayley S α).IsPerfectCode (H : Set (Multiplicative (ZMod 4))) ∧
      Nat.card (Multiplicative (ZMod 4)) = Nat.card (H : Set (Multiplicative (ZMod 4))) *
        (S.ncard + 1) ∧
      Disjoint ((α '' (H : Set (Multiplicative (ZMod 4)))⁻¹) * (H : Set _)) S ∧
      ((α '' (H : Set (Multiplicative (ZMod 4)))⁻¹) * (α '' (H : Set _))) ∩ (S * S⁻¹) ≠ ∅ := by
  obtain ⟨hα, hα_ne, hs, hpc, -⟩ := zmodFour_isPerfectCode_two_subgroup
  have htfae := isPerfectCode_genCayley_tfae_of_finite_nonempty hα hs
    (X := (zmodFourTwoSubgroup : Set _))
    ⟨1, zmodFourTwoSubgroup.one_mem⟩ ⟨Multiplicative.ofAdd 1, rfl⟩
  have h3 := (htfae.out 1 3).mp hpc
  refine ⟨hα, hα_ne, hs, hpc, h3.1, h3.2.1, ?_⟩
  change ((zmodFourInvAut '' (zmodFourTwoSubgroup : Set _)⁻¹) *
    (zmodFourInvAut '' (zmodFourTwoSubgroup : Set _))) ∩
    (zmodFourOneSet * zmodFourOneSet⁻¹) ≠ ∅
  rw [h3.2.2]
  exact Set.singleton_ne_empty 1

/-- On `Multiplicative (ZMod 2 × ZMod 2)` with coordinate swap `α = zmodTwoProdSwapAut`,
`S = {ofAdd (1, 0), ofAdd (0, 1)}`, and `H = Subgroup.closure {ofAdd (1, 0)}`, `(H : Set _)` is a
total perfect code of `genCayley S α` with `|G| = |H||S|`, yet
`((α '' H⁻¹) * (α '' H)) ∩ (S * S⁻¹) ≠ ∅` because `1` belongs to the intersection. -/
theorem sec3_totalPerfectCode_nonempty_counterexample :
    let α : MulAut (Multiplicative (ZMod 2 × ZMod 2)) := zmodTwoProdSwapAut
    let H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
      Subgroup.closure {Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))}
    let S : Set (Multiplicative (ZMod 2 × ZMod 2)) :=
      {Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)),
        Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))}
    α ^ 2 = 1 ∧ α ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (genCayley S α).IsTotalPerfectCode (H : Set (Multiplicative (ZMod 2 × ZMod 2))) ∧
      Nat.card (Multiplicative (ZMod 2 × ZMod 2)) =
        Nat.card (H : Set (Multiplicative (ZMod 2 × ZMod 2))) * S.ncard ∧
      ((α '' (H : Set (Multiplicative (ZMod 2 × ZMod 2)))⁻¹) * (α '' (H : Set _))) ∩
        (S * S⁻¹) ≠ ∅ := by
  intro α H S
  obtain ⟨hα, hα_ne, hs, hTPC, -, -⟩ := zmodTwoProd_totalPerfectCode_nonInvariant_witness
  have htfae := isTotalPerfectCode_genCayley_tfae_of_finite_nonempty hα hs (X := (H : Set _))
    ⟨1, H.one_mem⟩ ⟨Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)), Or.inl rfl⟩
  have h3 := (htfae.out 1 3).mp hTPC
  refine ⟨hα, hα_ne, hs, hTPC, h3.1, ?_⟩
  change ((zmodTwoProdSwapAut '' (H : Set _)⁻¹) * (zmodTwoProdSwapAut '' (H : Set _))) ∩
    (S * S⁻¹) ≠ ∅
  rw [h3.2]
  exact Set.singleton_ne_empty 1

/-- On `Equiv.Perm (Fin 4)` with `α = MulAut.conj (Equiv.swap 0 3 * Equiv.swap 1 2)`,
`H = sFourBlockSubgroup`, `S = {Equiv.swap 1 2, Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1}`,
`β = α`, and `g = Equiv.swap 1 2 ∈ TauCeti.fixedSubgroup (β * α * β⁻¹)`, `H` is a perfect code of
`genCayley S α`, yet `H.map (β : _ →* _)` is **not** a perfect code of
`genCayley (g⁻¹ (β '' S) g) (β * α * β⁻¹)` (only `g⁻¹ H^β g` is). -/
theorem pro2_12_counterexample :
    let t : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    let α : MulAut (Equiv.Perm (Fin 4)) := MulAut.conj t
    let β : MulAut (Equiv.Perm (Fin 4)) := α
    let s₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let s₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1
    let S : Set (Equiv.Perm (Fin 4)) := {s₁, s₂}
    let H : Subgroup (Equiv.Perm (Fin 4)) := sFourBlockSubgroup
    let g : Equiv.Perm (Fin 4) := s₁
    let Hβ : Subgroup (Equiv.Perm (Fin 4)) :=
      H.map (β : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 4))
    α ^ 2 = 1 ∧ α ≠ 1 ∧ β ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (genCayley S α).IsPerfectCode (H : Set (Equiv.Perm (Fin 4))) ∧
      g ∈ TauCeti.fixedSubgroup
        ((β * α * β⁻¹ : MulAut (Equiv.Perm (Fin 4))) :
          Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 4)) ∧
      ¬ (genCayley ((fun x ↦ g⁻¹ * x * g) '' ((β : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4)) '' S))
          (β * α * β⁻¹)).IsPerfectCode (Hβ : Set (Equiv.Perm (Fin 4))) := by
  intro t α β s₁ s₂ S H g Hβ
  have hα : α ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ by
    change t * (t * x * t⁻¹) * t⁻¹ = x
    have ht_inv : t⁻¹ = t := by decide
    have ht2 : t * t = 1 := by decide
    calc
      t * (t * x * t⁻¹) * t⁻¹ = (t * t) * x * (t * t) := by rw [ht_inv]; simp [mul_assoc]
      _ = x := by rw [ht2, one_mul, mul_one]
  have hα_ne : α ≠ 1 := by
    intro h
    have h0 : α s₂ = s₂ := congrFun (congrArg DFunLike.coe h) s₂
    revert h0; decide
  have hs : MulAut.IsGenCayleySubset α S := by
    rw [MulAut.isGenCayleySubset_iff_of_sq_eq_one hα]
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro x (rfl | rfl) ⟨q, hq⟩
      · have hq' : ∀ q : Equiv.Perm (Fin 4), (α q)⁻¹ * q ≠ s₁ := by decide
        exact hq' q hq
      · have hq' : ∀ q : Equiv.Perm (Fin 4), (α q)⁻¹ * q ≠ s₂ := by decide
        exact hq' q hq
    · rintro x (rfl | rfl)
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
  have hmap : Hβ = H := by
    have hsub : Hβ ≤ H := by
      rintro _ ⟨p, hp, rfl⟩
      have hdec : ∀ p : Equiv.Perm (Fin 4), p ∈ H → α p ∈ H := by decide
      exact hdec p hp
    refine le_antisymm hsub fun p hp ↦ ⟨α p, hsub ⟨p, hp, rfl⟩, ?_⟩
    exact MulAut.apply_apply_of_sq_eq_one hα p
  have hcomp : Subgroup.IsComplement (H : Set (Equiv.Perm (Fin 4))) (insert 1 S) := by
    rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
    intro p
    let rep : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) := fun q ↦
      if q ∈ H then 1 else if q * s₁⁻¹ ∈ H then s₁ else s₂
    have hmem_rep : ∀ q : Equiv.Perm (Fin 4), rep q ∈ ({1, s₁, s₂} : Set (Equiv.Perm (Fin 4))) := by
      decide
    have hcos_rep : ∀ q : Equiv.Perm (Fin 4), q * (rep q)⁻¹ ∈ H := by decide
    have huniq_1 : ∀ q : Equiv.Perm (Fin 4), q * (1 : Equiv.Perm (Fin 4))⁻¹ ∈ H → 1 = rep q := by
      decide
    have huniq_s1 : ∀ q : Equiv.Perm (Fin 4), q * s₁⁻¹ ∈ H → s₁ = rep q := by decide
    have huniq_s2 : ∀ q : Equiv.Perm (Fin 4), q * s₂⁻¹ ∈ H → s₂ = rep q := by decide
    have hset : insert (1 : Equiv.Perm (Fin 4)) S = ({1, s₁, s₂} : Set (Equiv.Perm (Fin 4))) := rfl
    refine ⟨⟨rep p, hset ▸ hmem_rep p⟩, hcos_rep p, fun ⟨u, hu⟩ hpu ↦ Subtype.ext ?_⟩
    rcases hu with rfl | rfl | rfl
    · exact huniq_1 p hpu
    · exact huniq_s1 p hpu
    · exact huniq_s2 p hpu
  have hpc : (genCayley S α).IsPerfectCode (H : Set (Equiv.Perm (Fin 4))) :=
    (isPerfectCode_subgroup_iff hα hs H).mpr ⟨hmap, hcomp⟩
  have hg_fix : g ∈ TauCeti.fixedSubgroup
      ((β * α * β⁻¹ : MulAut (Equiv.Perm (Fin 4))) :
        Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 4)) := by
    change (β * α * β⁻¹) g = g
    decide
  have hnot : ¬ (genCayley ((fun x ↦ g⁻¹ * x * g) ''
      ((β : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4)) '' S))
      (β * α * β⁻¹)).IsPerfectCode (Hβ : Set (Equiv.Perm (Fin 4))) := by
    intro hpc'
    let w : Equiv.Perm (Fin 4) := g⁻¹ * (β s₂) * g
    have hw_H : w ∈ Hβ := by
      have hw_mem : w ∈ H := by decide
      exact hmap.symm ▸ hw_mem
    have hw_ne : (1 : Equiv.Perm (Fin 4)) ≠ w := by decide
    have hw_adj : (genCayley ((fun x ↦ g⁻¹ * x * g) ''
        ((β : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4)) '' S)) (β * α * β⁻¹)).Adj 1 w := by
      rw [genCayley_adj]
      refine ⟨hw_ne, Or.inl ?_⟩
      refine ⟨β s₂, ⟨s₂, Or.inr rfl, rfl⟩, ?_⟩
      simp [w]
    exact hpc'.isIndepSet Hβ.one_mem hw_H hw_ne hw_adj
  exact ⟨hα, hα_ne, hα_ne, hs, hpc, hg_fix, hnot⟩

/-- On `DihedralGroup 4` with `α = MulAut.conj (.sr 0)`, `H = dihedralFourSrOneSubgroup`,
`S = {.sr 3, .r 1, .sr 1, .sr 2}`, `β = α`, and `g = .sr 0 ∈ TauCeti.fixedSubgroup (β * α * β⁻¹)`,
`H` is a total perfect code of `genCayley S α`, yet `H.map (β : _ →* _)` is **not** a total
perfect code of `genCayley (g⁻¹ (β '' S) g) (β * α * β⁻¹)`. -/
theorem sec3_pro2_12_totalPerfectCode_counterexample :
    let α : MulAut (DihedralGroup 4) := MulAut.conj (.sr 0)
    let β : MulAut (DihedralGroup 4) := α
    let S : Set (DihedralGroup 4) := {.sr 3, .r 1, .sr 1, .sr 2}
    let H : Subgroup (DihedralGroup 4) := dihedralFourSrOneSubgroup
    let g : DihedralGroup 4 := .sr 0
    let Hβ : Subgroup (DihedralGroup 4) :=
      H.map (β : DihedralGroup 4 →* DihedralGroup 4)
    α ^ 2 = 1 ∧ α ≠ 1 ∧ β ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (genCayley S α).IsTotalPerfectCode (H : Set (DihedralGroup 4)) ∧
      g ∈ TauCeti.fixedSubgroup
        ((β * α * β⁻¹ : MulAut (DihedralGroup 4)) : DihedralGroup 4 →* DihedralGroup 4) ∧
      ¬ (genCayley ((fun x ↦ g⁻¹ * x * g) '' ((β : DihedralGroup 4 → DihedralGroup 4) '' S))
          (β * α * β⁻¹)).IsTotalPerfectCode (Hβ : Set (DihedralGroup 4)) := by
  intro α β S H g Hβ
  have hα : α ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ by
    cases x <;> simp [α, MulAut.conj_apply]
  have hα_ne : α ≠ 1 := by
    intro h
    have h0 : α (.r 1) = .r 1 := congrFun (congrArg DFunLike.coe h) (.r 1)
    revert h0; decide
  have hs : MulAut.IsGenCayleySubset α S := by
    rw [MulAut.isGenCayleySubset_iff_of_sq_eq_one hα]
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro x hx ⟨q, hq⟩
      have hω : ∀ q : DihedralGroup 4,
          (α q)⁻¹ * q ∉ ({.sr 3, .r 1, .sr 1, .sr 2} : Finset (DihedralGroup 4)) := by
        decide
      have hx' : x ∈ ({.sr 3, .r 1, .sr 1, .sr 2} : Finset (DihedralGroup 4)) := by
        simpa [S] using hx
      exact hω q (hq.symm ▸ hx')
    · rintro x (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl (by decide)))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inr (Or.inr (by decide)))
  have hmemK : ∀ x : DihedralGroup 4, x ∈ Hβ ↔ x = .r 0 ∨ x = .sr 3 := by
    intro x
    simp only [Hβ, Subgroup.mem_map]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩ <;> decide
    · rintro (rfl | rfl)
      · exact ⟨.r 0, Or.inl rfl, by decide⟩
      · exact ⟨.sr 1, Or.inr rfl, by decide⟩
  have hcomp : Subgroup.IsComplement (Hβ : Set (DihedralGroup 4)) S := by
    rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
    intro q
    let rep : DihedralGroup 4 → DihedralGroup 4 := fun x ↦ match x with
      | .r 0 | .sr 3 => .sr 3
      | .r 1 | .sr 0 => .r 1
      | .r 2 | .sr 1 => .sr 1
      | .r 3 | .sr 2 => .sr 2
    have hrep_S : ∀ x : DihedralGroup 4, rep x ∈ S := fun x ↦ by
      rcases x with i | i <;> fin_cases i <;> simp [rep, S]
    have hrep_K : ∀ x : DihedralGroup 4, x * (rep x)⁻¹ ∈ Hβ := fun x ↦ by
      rw [hmemK]
      rcases x with i | i <;> fin_cases i <;> decide
    have huniq_mem : ∀ x s : DihedralGroup 4, s ∈ S → x * s⁻¹ ∈ Hβ → s = rep x := by
      intro x s hs0 hxK
      rw [hmemK] at hxK
      rcases x with i | i <;> fin_cases i <;>
        rcases hs0 with rfl | rfl | rfl | rfl <;> revert hxK <;> decide
    refine ⟨⟨rep q, hrep_S q⟩, hrep_K q, fun ⟨s, hs0⟩ hqs ↦ Subtype.ext (huniq_mem q s hs0 hqs)⟩
  have hTPC : (genCayley S α).IsTotalPerfectCode (H : Set (DihedralGroup 4)) :=
    (isTotalPerfectCode_subgroup_iff hα hs H).mpr hcomp
  have hg_fix : g ∈ TauCeti.fixedSubgroup
      ((β * α * β⁻¹ : MulAut (DihedralGroup 4)) : DihedralGroup 4 →* DihedralGroup 4) := by
    change (β * α * β⁻¹) g = g
    decide
  have hnot : ¬ (genCayley ((fun x ↦ g⁻¹ * x * g) ''
      ((β : DihedralGroup 4 → DihedralGroup 4) '' S))
      (β * α * β⁻¹)).IsTotalPerfectCode (Hβ : Set (DihedralGroup 4)) := by
    intro hTPC'
    obtain ⟨c, ⟨hc, hadj⟩, -⟩ := hTPC'.existsUnique_adj (.r 3)
    have hc' : c = .r 0 ∨ c = .sr 3 := (hmemK c).mp hc
    rw [genCayley_adj] at hadj
    rcases hadj with ⟨_, h | h⟩
    · rcases h with ⟨_, ⟨s, hs0, rfl⟩, hEq⟩
      rcases hc' with rfl | rfl <;>
        rcases hs0 with rfl | rfl | rfl | rfl <;> revert hEq <;> decide
    · rcases h with ⟨_, ⟨s, hs0, rfl⟩, hEq⟩
      rcases hc' with rfl | rfl <;>
        rcases hs0 with rfl | rfl | rfl | rfl <;> revert hEq <;> decide
  exact ⟨hα, hα_ne, hα_ne, hs, hTPC, hg_fix, hnot⟩

/-- With `G₁ = G₂ = Multiplicative (ZMod 4)`, `α = MulEquiv.inv _`, `S = {ofAdd 1}`, and
`H = Subgroup.closure {ofAdd 2}`, `H` is a subgroup perfect code of `genCayley S α`, yet
`H.prod H` is **not** a total perfect code of `genCayley (S ×ˢ S) (α.prodCongr α)` (because
`(1, 1)` has no neighbor in `H.prod H`). -/
theorem sec2_product_totalPerfectCode_counterexample :
    let α : MulAut (Multiplicative (ZMod 4)) := MulEquiv.inv _
    let S : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 1}
    let H : Subgroup (Multiplicative (ZMod 4)) := Subgroup.closure {Multiplicative.ofAdd 2}
    α ^ 2 = 1 ∧ α ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (genCayley S α).IsPerfectCode (H : Set (Multiplicative (ZMod 4))) ∧
      MulAut.IsGenCayleySubset (α.prodCongr α) (S ×ˢ S) ∧
      ¬ (genCayley (S ×ˢ S) (α.prodCongr α)).IsTotalPerfectCode
          ((H.prod H : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))) : Set _) := by
  obtain ⟨hα, hα_ne, hs, hpc, -⟩ := zmodFour_isPerfectCode_two_subgroup
  refine ⟨hα, hα_ne, hs, hpc, hs.prod hs, fun hTPC ↦ ?_⟩
  obtain ⟨c, ⟨hc, hadj⟩, -⟩ := hTPC.existsUnique_adj (1, 1)
  have hc1 : c.1 = Multiplicative.ofAdd 0 ∨ c.1 = Multiplicative.ofAdd 2 :=
    (zmodFour_two_closure_mem_iff c.1).mp hc.1
  have hadj1 : (genCayley zmodFourOneSet zmodFourInvAut).Adj 1 c.1 :=
    ((genCayley_prod_adj_iff hα hα hs hs (1, 1) c).mp hadj).1
  rw [genCayley_adj_of_isGenCayleySubset hα hs] at hadj1
  change zmodFourInvAut 1⁻¹ * c.1 = Multiplicative.ofAdd 1 at hadj1
  rcases hc1 with h | h <;> rw [h] at hadj1 <;> revert hadj1 <;> decide

/-- On `G = Multiplicative (ZMod 3 × ZMod 3)`, the nontrivial odd-order subgroup
`H = Subgroup.closure {ofAdd (1, 0)}` (of order `3`) is a subgroup perfect code of the ordinary
Cayley graph (`α = 1`), yet is **not** a subgroup perfect code with respect to the inversion
automorphism `ι = MulEquiv.inv G` because `(H : Set G) ≠ MulAut.omegaSet ι`. -/
theorem cor4_odd_order_inv_counterexample :
    let G := Multiplicative (ZMod 3 × ZMod 3)
    let ι : MulAut G := MulEquiv.inv G
    let H : Subgroup G := Subgroup.closure {Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))}
    ι ^ 2 = 1 ∧ ι ≠ 1 ∧ Odd (Nat.card H) ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
      IsSubgroupPerfectCode (1 : MulAut G) H ∧ ¬ IsSubgroupPerfectCode ι H := by
  intro G ι H
  have hι : ι ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun x ↦ inv_inv x
  have hι_ne : ι ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : MulAut G ↦
      Multiplicative.toAdd (f (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))))) h
    change (-((1 : ZMod 3), (0 : ZMod 3))) = ((1 : ZMod 3), (0 : ZMod 3)) at h0
    revert h0; decide
  have hmemH : ∀ x : G, x ∈ H ↔ ∃ a : ZMod 3, x = Multiplicative.ofAdd (a, (0 : ZMod 3)) := by
    intro x
    constructor
    · intro hx
      induction hx using Subgroup.closure_induction with
      | mem y hy => exact ⟨1, Set.mem_singleton_iff.mp hy⟩
      | one => exact ⟨0, rfl⟩
      | mul y z _ _ hy hz =>
        rcases hy with ⟨a, rfl⟩; rcases hz with ⟨b, rfl⟩
        exact ⟨a + b, rfl⟩
      | inv y _ hy =>
        rcases hy with ⟨a, rfl⟩
        refine ⟨-a, ?_⟩
        apply Multiplicative.toAdd.injective
        change (-a, -(0 : ZMod 3)) = (-a, 0)
        simp
    · rintro ⟨a, rfl⟩
      fin_cases a
      · exact H.one_mem
      · exact Subgroup.subset_closure rfl
      · exact (by decide : Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) *
          Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) =
          Multiplicative.ofAdd ((2 : ZMod 3), (0 : ZMod 3))) ▸
          H.mul_mem (Subgroup.subset_closure rfl) (Subgroup.subset_closure rfl)
  have hcard : Nat.card H = 3 := by
    have e : H ≃ ZMod 3 :=
      { toFun := fun x ↦ (Multiplicative.toAdd (x : G)).1
        invFun := fun a ↦ ⟨Multiplicative.ofAdd (a, 0), (hmemH _).mpr ⟨a, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          obtain ⟨a, ha⟩ := (hmemH x).mp hx
          ext <;> simp [ha]
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have hodd : Odd (Nat.card H) := ⟨1, hcard⟩
  have hne_bot : H ≠ ⊥ := by
    intro hbot
    have hmem : Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) ∈ (⊥ : Subgroup G) :=
      hbot ▸ Subgroup.subset_closure rfl
    rw [Subgroup.mem_bot] at hmem
    revert hmem; decide
  have hne_top : H ≠ ⊤ := by
    intro htop
    obtain ⟨a, ha⟩ := (hmemH (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)))).mp
      (htop ▸ Subgroup.mem_top _)
    have ha' := congrArg (fun z ↦ (Multiplicative.toAdd z).2) ha
    change (1 : ZMod 3) = 0 at ha'
    revert ha'; decide
  refine ⟨hι, hι_ne, hodd, hne_bot, hne_top, isSubgroupPerfectCode_one_of_odd hodd, fun hcode ↦ ?_⟩
  rw [isSubgroupPerfectCode_mulEquivInv_iff_of_odd hodd] at hcode
  have hω : Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) ∈ MulAut.omegaSet ι := by
    rw [MulAut.mem_omegaSet_mulEquivInv_iff]
    exact ⟨Multiplicative.ofAdd ((0 : ZMod 3), (2 : ZMod 3)), by decide⟩
  have hmem : Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) ∈ H :=
    SetLike.mem_coe.mp (hcode ▸ hω)
  obtain ⟨a, ha⟩ := (hmemH _).mp hmem
  have ha' := congrArg (fun z ↦ (Multiplicative.toAdd z).2) ha
  change (1 : ZMod 3) = 0 at ha'
  revert ha'; decide

end ErrataCounterexamples

end Papers.arxiv_2401_11180
