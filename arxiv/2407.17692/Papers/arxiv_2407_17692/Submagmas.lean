module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Atoms
public import Papers.arxiv_2407_17692.Endomorphisms

/-!
# Submagmas, Longitudinal Families, and Unique Minimal Generating Sets

This module formalizes the first part of Section 4 of Carles
Cardó, *Arithmetic and $k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under
standard Lean axioms: freeness of submagmas, right and left multiples, principal and maximal proper
submagmas, longitudinal and tail submagmas, relative leaf decompositions, unique minimal generating
sets $\mathcal{G}(N)$, and submagma rank.

## Main declarations

- `Papers.arxiv_2407_17692.AddSubsemigroup.subtypeOrderIso`,
  `Papers.arxiv_2407_17692.AddSubsemigroup.instIsFreeSubtype`,
  `FreeAddMagma.isFree_submagma`, `FreeAddMagma.mul_mem_right`,
  `Papers.arxiv_2407_17692.FreeAddMagma.mulLeftSubmagma`,
  `Papers.arxiv_2407_17692.FreeAddMagma.principalSubmagma`,
  `Papers.arxiv_2407_17692.FreeAddMagma.maximalProperSubmagma`
- `Papers.arxiv_2407_17692.FreeAddMagma.IsLongitudinal`,
  `Papers.arxiv_2407_17692.FreeAddMagma.longitudinalOrderIsoPNat`,
  `Papers.arxiv_2407_17692.FreeAddMagma.divisorLongitudinal`,
  `Papers.arxiv_2407_17692.FreeAddMagma.tailSubmagma`,
  `FreeAddMagma.not_isLongitudinal_sup`
- `Papers.arxiv_2407_17692.FreeAddMagma.decompLeaves`,
  `Papers.arxiv_2407_17692.FreeAddMagma.minGenSet`,
  `FreeAddMagma.add_mem_iff_mem_and_mem_or_mem_minGenSet`,
  `FreeAddMagma.le_closure_iff_minGenSet_subset_closure`,
  `FreeAddMagma.giClosureCoe`, `FreeAddMagma.freeAddMagmaMinGenEquiv`,
  `Papers.arxiv_2407_17692.FreeAddMagma.submagmaRank`

## Source correspondence

- `\label{SubmagmasAndGenerators}`: `AddSubsemigroup.instIsFreeSubtype`,
  `FreeAddMagma.mul_mem_right`, `FreeAddMagma.mulLeftSubmagma`, `FreeAddMagma.principalSubmagma`,
  `FreeAddMagma.maximalProperSubmagma`, `FreeAddMagma.IsLongitudinal`,
  `FreeAddMagma.longitudinalOrderIsoPNat`, `FreeAddMagma.divisorLongitudinal`,
  `FreeAddMagma.tailSubmagma`, `FreeAddMagma.decompLeaves`, `FreeAddMagma.minGenSet`,
  `FreeAddMagma.submagmaRank`.
- `\label{SubmagmaCondition}`: `FreeAddMagma.add_mem_iff_mem_and_mem_or_mem_minGenSet`.

## Formalization Notes

- **Longitudinal joins, tail `min`/`max` order, and unit boundary (Example 4.3, lines 484–488,
  `arXiv:2407.17692v1`)**: Longitudinal submagmas are closed under `⊥`, `⊤`, `⊓`, and `sInf`
  (`IsLongitudinal.inf`, `IsLongitudinal.sInf`), but not under submagma join `⊔`
  (`not_isLongitudinal_sup`). Because `tailSubmagma i` is antitone in `i`, meet and join exchange
  `min` and `max` (`tailSubmagma_inf`, `tailSubmagma_sup`), and `⨅ i ≥ 1, tailSubmagma i = ⊥`
  (`iInf_tailSubmagma`). Finally, $a\mathbb{M} \subsetneq \ell^{-1}(\ell(a)\mathbb{N})$
  holds iff $a \neq 1$ (`principalSubmagma_lt_divisorLongitudinal_iff`).
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

universe u v

/-! ### Part 1: Submagma lattice intervals, freeness of submagmas, and multiples -/

namespace AddSubsemigroup
open _root_.AddSubsemigroup

variable {M : Type u} [Add M]

/-- Order isomorphism $\mathbf{Sub}(S) \cong [\emptyset, S]$ for `S : AddSubsemigroup M`. -/
def subtypeOrderIso (S : AddSubsemigroup M) : AddSubsemigroup S ≃o Set.Iic S where
  toFun T := ⟨T.map (AddMemClass.subtype S), fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2⟩
  invFun U := U.1.comap (AddMemClass.subtype S)
  left_inv T := comap_map_eq_of_injective Subtype.val_injective T
  right_inv U := Subtype.ext <| SetLike.ext fun x ↦ by
    simp only [mem_map, mem_comap, AddMemClass.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, U.2 hx⟩, hx, rfl⟩⟩
  map_rel_iff' := map_le_map_iff_of_injective Subtype.val_injective
@[simp] theorem subtypeOrderIso_apply_coe (S : AddSubsemigroup M) (T : AddSubsemigroup S) :
    (subtypeOrderIso S T).1 = T.map (AddMemClass.subtype S) := rfl
@[simp] theorem subtypeOrderIso_symm_apply (S : AddSubsemigroup M) (U : Set.Iic S) :
    (subtypeOrderIso S).symm U = U.1.comap (AddMemClass.subtype S) := rfl

/-- Every subset of a minimal generating set is itself a minimal generating set. -/
theorem IsMinGeneratingSet.mono {X Y : Set M} (hY : IsMinGeneratingSet Y) (hXY : X ⊆ Y) :
    IsMinGeneratingSet X := by
  rw [isMinGeneratingSet_iff_forall_notMem_closure_diff] at hY ⊢
  intro x hx hxmem
  have hsub : X \ {x} ⊆ Y \ {x} := fun _ hy ↦ ⟨hXY hy.1, hy.2⟩
  exact hY x (hXY hx) (closure_mono hsub hxmem)

/-- Every submagma of a free additive magma is a free additive magma. -/
instance instIsFreeSubtype [AddMagma.IsFree M] (S : AddSubsemigroup M) : AddMagma.IsFree S := by
  obtain ⟨_, _⟩ := (AddMagma.isFree_iff_isGraded_and_isUnidecomposable M).mp ‹AddMagma.IsFree M›
  exact (AddMagma.isFree_iff_isGraded_and_isUnidecomposable S).mpr ⟨inferInstance, inferInstance⟩

end AddSubsemigroup

namespace FreeAddMagma
open _root_.FreeAddMagma

/-- Every submagma of `FreeAddMagma X` is a free additive magma. -/
theorem isFree_submagma {X : Type u} (S : AddSubsemigroup (FreeAddMagma X)) :
    AddMagma.IsFree S := inferInstance

/-- Every submagma `S` of `FreeAddMagma Unit` is closed under right multiplication. -/
theorem mul_mem_right {S : AddSubsemigroup (FreeAddMagma Unit)} {x : FreeAddMagma Unit}
    (hx : x ∈ S) (a : FreeAddMagma Unit) : x * a ∈ S := by
  induction a with
  | ih1 _ => rwa [of_unit_eq_one, mul_one]
  | ih2 _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂

/-- Right-multiplying a submagma `S` of `FreeAddMagma Unit` by `a` stays inside `S`. -/
theorem mul_singleton_subset (S : AddSubsemigroup (FreeAddMagma Unit)) (a : FreeAddMagma Unit) :
    (S : Set (FreeAddMagma Unit)) * {a} ⊆ S := by
  rintro _ ⟨x, hx, b, rfl, rfl⟩; exact mul_mem_right hx b

/-- $\langle 3_+ \rangle \cdot 2$ is not closed under addition in `FreeAddMagma Unit`. -/
theorem not_exists_coe_eq_closure_rightComb_three_mul_two :
    ¬ ∃ S : AddSubsemigroup (FreeAddMagma Unit),
      (S : Set (FreeAddMagma Unit)) =
        (AddSubsemigroup.closure {rightComb 3} : Set (FreeAddMagma Unit)) * {two} := by
  rintro ⟨S, hS⟩
  have h0 : rightComb 3 ∈ AddSubsemigroup.closure ({rightComb 3} : Set _) :=
    AddSubsemigroup.subset_closure rfl
  have h1 : rightComb 3 * two ∈ S := by rw [← SetLike.mem_coe, hS]; exact Set.mul_mem_mul h0 rfl
  have h2 : (rightComb 3 + rightComb 3) * two ∈ S := by
    rw [← SetLike.mem_coe, hS]; exact Set.mul_mem_mul (add_mem h0 h0) rfl
  have hsum : rightComb 3 * two + (rightComb 3 + rightComb 3) * two ∈
      (AddSubsemigroup.closure {rightComb 3} : Set (FreeAddMagma Unit)) * {two} := by
    rw [← hS]; exact add_mem h1 h2
  rcases hsum with ⟨u, _, _, rfl, heq⟩; dsimp only at heq
  have hu : u * two = u + u := by rw [two_def, mul_add, mul_one]
  rw [hu, add_inj] at heq
  have hlen := congrArg length (heq.1.symm.trans heq.2)
  simp only [length_mul, length_add, length_two, length_rightComb (by omega : 1 ≤ 3)] at hlen
  omega

/-- Left multiple $a S$ of a submagma `S` of `FreeAddMagma Unit` as an `AddSubsemigroup`. -/
def mulLeftSubmagma (a : FreeAddMagma Unit) (S : AddSubsemigroup (FreeAddMagma Unit)) :
    AddSubsemigroup (FreeAddMagma Unit) := S.map (mulLeftAddHom a)
theorem mulLeftSubmagma_def (a : FreeAddMagma Unit) (S : AddSubsemigroup (FreeAddMagma Unit)) :
    mulLeftSubmagma a S = S.map (mulLeftAddHom a) := rfl
@[simp, grind =] theorem mem_mulLeftSubmagma_iff {a x : FreeAddMagma Unit}
    {S : AddSubsemigroup (FreeAddMagma Unit)} :
    x ∈ mulLeftSubmagma a S ↔ ∃ y ∈ S, a * y = x := AddSubsemigroup.mem_map

/-- Left multiplication $y \mapsto a y$ defines an additive isomorphism $S \simeq_+ a S$. -/
noncomputable def mulLeftSubmagmaAddEquiv (a : FreeAddMagma Unit)
    (S : AddSubsemigroup (FreeAddMagma Unit)) : S ≃+ mulLeftSubmagma a S :=
  S.equivMapOfInjective (mulLeftAddHom a) (addHom_injective (mulLeftAddHom a))
@[simp] theorem mulLeftSubmagmaAddEquiv_apply_coe (a : FreeAddMagma Unit)
    (S : AddSubsemigroup (FreeAddMagma Unit)) (x : S) :
    (mulLeftSubmagmaAddEquiv a S x : FreeAddMagma Unit) = a * x := rfl

/-! ### Part 2: Principal submagmas and the unique maximal proper submagma -/

/-- The principal submagma $a\mathbb{M} = \{x \mid a \mid x\}$ in `FreeAddMagma Unit`. -/
def principalSubmagma (a : FreeAddMagma Unit) : AddSubsemigroup (FreeAddMagma Unit) :=
  (mulLeftAddHom a).srange
theorem principalSubmagma_def (a : FreeAddMagma Unit) :
    principalSubmagma a = (mulLeftAddHom a).srange := rfl
@[simp, grind =] theorem mem_principalSubmagma_iff {a x : FreeAddMagma Unit} :
    x ∈ principalSubmagma a ↔ a ∣ x :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

/-- The principal submagma $a\mathbb{M}$ coincides with $\langle a \rangle$. -/
theorem principalSubmagma_eq_closure (a : FreeAddMagma Unit) :
    principalSubmagma a = AddSubsemigroup.closure {a} := by
  refine le_antisymm (fun x hx ↦ ?_)
    ((AddSubsemigroup.closure_singleton_le_iff_mem a _).mpr (mem_principalSubmagma_iff.mpr dvd_rfl))
  rcases mem_principalSubmagma_iff.mp hx with ⟨y, rfl⟩
  exact mul_mem_right (AddSubsemigroup.subset_closure rfl) y

/-- $2 \langle 3_+ \rangle \not\subseteq \langle 3_+ \rangle$ in `FreeAddMagma Unit`. -/
theorem not_mulLeftSubmagma_two_closure_rightComb_three_le :
    ¬ mulLeftSubmagma two (AddSubsemigroup.closure {rightComb 3}) ≤
      AddSubsemigroup.closure {rightComb 3} := by
  intro hle
  have hmem := hle (mem_mulLeftSubmagma_iff.mpr
    ⟨rightComb 3, AddSubsemigroup.subset_closure rfl, rfl⟩)
  rw [← principalSubmagma_eq_closure, mem_principalSubmagma_iff] at hmem
  obtain ⟨_, hw⟩ := hmem
  have h3 := irreducible_rightComb_of_prime Nat.prime_three
  have hlen := congrArg length (eq_and_eq_of_irreducible_mul_eq_mul irreducible_two h3 hw).1
  rw [length_two, length_rightComb (by omega)] at hlen; omega

@[simp] theorem principalSubmagma_one : principalSubmagma 1 = ⊤ := SetLike.ext fun _ ↦ by simp

/-- Canonical additive isomorphism $\mathbb{M} \simeq_+ a\mathbb{M}$ given by $x \mapsto a x$. -/
noncomputable def principalSubmagmaAddEquiv (a : FreeAddMagma Unit) :
    FreeAddMagma Unit ≃+ principalSubmagma a :=
  let f : FreeAddMagma Unit →ₙ+ principalSubmagma a :=
    { toFun := fun x ↦ ⟨a * x, mem_principalSubmagma_iff.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x y) }
  AddEquiv.ofBijective f ⟨fun _ _ h ↦ mul_left_cancel (congrArg Subtype.val h),
    fun ⟨_, x, hzx⟩ ↦ ⟨x, Subtype.ext hzx⟩⟩
@[simp] theorem principalSubmagmaAddEquiv_apply_coe (a x : FreeAddMagma Unit) :
    (principalSubmagmaAddEquiv a x : FreeAddMagma Unit) = a * x := rfl

/-- The submagma $\mathbb{M} \setminus \{1\} = \{x \mid x \neq 1\}$ of `FreeAddMagma Unit`. -/
def maximalProperSubmagma : AddSubsemigroup (FreeAddMagma Unit) where
  carrier := {x : FreeAddMagma Unit | x ≠ 1}
  add_mem' {_ _} _ _ := add_ne_one _ _
theorem maximalProperSubmagma_def :
    (maximalProperSubmagma : Set (FreeAddMagma Unit)) = {x : FreeAddMagma Unit | x ≠ 1} := rfl
@[simp, grind =] theorem mem_maximalProperSubmagma_iff {x : FreeAddMagma Unit} :
    x ∈ maximalProperSubmagma ↔ x ≠ 1 := Iff.rfl

/-- `maximalProperSubmagma` is a proper submagma of `FreeAddMagma Unit`. -/
theorem maximalProperSubmagma_lt_top : maximalProperSubmagma < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦
    mem_maximalProperSubmagma_iff.mp (h.symm ▸ AddSubsemigroup.mem_top 1) rfl

/-- A submagma of `FreeAddMagma Unit` is proper (`S < ⊤`) iff `S ≤ maximalProperSubmagma`. -/
theorem le_maximalProperSubmagma_iff_lt_top {S : AddSubsemigroup (FreeAddMagma Unit)} :
    S ≤ maximalProperSubmagma ↔ S < ⊤ := by
  refine ⟨fun h ↦ lt_of_le_of_lt h maximalProperSubmagma_lt_top, fun h x hx hx1 ↦ h.ne ?_⟩
  subst hx1; refine top_unique ?_
  rwa [← principalSubmagma_one, principalSubmagma_eq_closure,
    AddSubsemigroup.closure_singleton_le_iff_mem]

/-- `maximalProperSubmagma` is a coatom in `AddSubsemigroup (FreeAddMagma Unit)`. -/
theorem isCoatom_maximalProperSubmagma : IsCoatom maximalProperSubmagma :=
  ⟨maximalProperSubmagma_lt_top.ne, fun _ hlt ↦ by
    by_contra hne
    exact hlt.not_ge (le_maximalProperSubmagma_iff_lt_top.mpr (lt_top_iff_ne_top.mpr hne))⟩

/-- `maximalProperSubmagma` is the unique maximal proper submagma of `FreeAddMagma Unit`. -/
theorem isCoatom_iff_eq_maximalProperSubmagma {S : AddSubsemigroup (FreeAddMagma Unit)} :
    IsCoatom S ↔ S = maximalProperSubmagma := by
  refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ isCoatom_maximalProperSubmagma⟩
  rcases (le_maximalProperSubmagma_iff_lt_top.mpr (lt_top_iff_ne_top.mpr hS.1)).eq_or_lt with
    rfl | hlt
  · rfl
  · exact (maximalProperSubmagma_lt_top.ne (hS.2 maximalProperSubmagma hlt)).elim

/-! ### Part 3: Longitudinal, modular-length, and tail submagmas -/

/-- Tree length `FreeAddMagma.length` bundled as an additive magma homomorphism into `ℕ`. -/
def lengthAddHom (X : Type u) : FreeAddMagma X →ₙ+ ℕ := ⟨length, length_add⟩
@[simp, grind =] theorem lengthAddHom_apply {X : Type u} (x : FreeAddMagma X) :
    lengthAddHom X x = x.length := rfl

/-- Surjective additive magma homomorphism `FreeAddMagma Unit →ₙ+ ℕ+` given by tree length. -/
def pnatLengthAddHom : FreeAddMagma Unit →ₙ+ ℕ+ where
  toFun x := ⟨x.length, length_pos x⟩
  map_add' x y := Subtype.ext (length_add x y)
@[simp, grind =] theorem coe_pnatLengthAddHom (x : FreeAddMagma Unit) :
    (pnatLengthAddHom x : ℕ) = x.length := rfl

/-- `pnatLengthAddHom` is surjective, witnessed by `leftComb`. -/
theorem pnatLengthAddHom_surjective : Function.Surjective pnatLengthAddHom :=
  fun n ↦ ⟨leftComb n.1, Subtype.ext (length_leftComb n.2)⟩

/-- Longitudinal submagma $\ell^{-1}(L)$ pulled back from `L : AddSubsemigroup ℕ`. -/
def longitudinalOfNat (L : AddSubsemigroup ℕ) : AddSubsemigroup (FreeAddMagma Unit) :=
  L.comap (lengthAddHom Unit)
theorem longitudinalOfNat_def (L : AddSubsemigroup ℕ) :
    longitudinalOfNat L = L.comap (lengthAddHom Unit) := rfl
@[simp, grind =] theorem mem_longitudinalOfNat_iff {L : AddSubsemigroup ℕ}
    {x : FreeAddMagma Unit} : x ∈ longitudinalOfNat L ↔ x.length ∈ L := Iff.rfl

/-- A submagma `S` is longitudinal if `S = longitudinalOfNat L` for some `L : AddSubsemigroup ℕ`. -/
def IsLongitudinal (S : AddSubsemigroup (FreeAddMagma Unit)) : Prop :=
  ∃ L : AddSubsemigroup ℕ, S = longitudinalOfNat L
theorem isLongitudinal_def (S : AddSubsemigroup (FreeAddMagma Unit)) :
    IsLongitudinal S = ∃ L : AddSubsemigroup ℕ, S = longitudinalOfNat L := rfl
@[simp] theorem isLongitudinal_bot : IsLongitudinal ⊥ :=
  ⟨⊥, SetLike.ext fun _ ↦ by simp [AddSubsemigroup.notMem_bot]⟩
@[simp] theorem isLongitudinal_top : IsLongitudinal ⊤ := ⟨⊤, SetLike.ext fun _ ↦ by simp⟩

/-- The longitudinal closure $\ell^{-1}(\ell(S))$ of a submagma `S` of `FreeAddMagma Unit`. -/
def longitudinalClosure (S : AddSubsemigroup (FreeAddMagma Unit)) :
    AddSubsemigroup (FreeAddMagma Unit) := (S.map (lengthAddHom Unit)).comap (lengthAddHom Unit)
theorem longitudinalClosure_def (S : AddSubsemigroup (FreeAddMagma Unit)) :
    longitudinalClosure S = (S.map (lengthAddHom Unit)).comap (lengthAddHom Unit) := rfl
@[simp, grind =] theorem mem_longitudinalClosure_iff {S : AddSubsemigroup (FreeAddMagma Unit)}
    {x : FreeAddMagma Unit} :
    x ∈ longitudinalClosure S ↔ ∃ y ∈ S, y.length = x.length := AddSubsemigroup.mem_map

/-- `longitudinalClosure S` is longitudinal. -/
theorem isLongitudinal_longitudinalClosure (S : AddSubsemigroup (FreeAddMagma Unit)) :
    IsLongitudinal (longitudinalClosure S) := ⟨S.map (lengthAddHom Unit), rfl⟩

/-- Inclusion $S \subseteq \ell^{-1}(\ell(S))$. -/
theorem le_longitudinalClosure (S : AddSubsemigroup (FreeAddMagma Unit)) :
    S ≤ longitudinalClosure S := fun x hx ↦ mem_longitudinalClosure_iff.mpr ⟨x, hx, rfl⟩

/-- `IsLongitudinal S` holds iff membership in `S` depends only on tree length. -/
theorem isLongitudinal_iff_forall_length_eq {S : AddSubsemigroup (FreeAddMagma Unit)} :
    IsLongitudinal S ↔ ∀ x y : FreeAddMagma Unit, x.length = y.length → (x ∈ S ↔ y ∈ S) := by
  refine ⟨fun ⟨L, hL⟩ x y hxy ↦ by simp [hL, hxy], fun h ↦ ?_⟩
  refine ⟨S.map (lengthAddHom Unit), le_antisymm (le_longitudinalClosure S) fun x hx ↦ ?_⟩
  rcases mem_longitudinalClosure_iff.mp hx with ⟨y, hy, hyx⟩; exact (h y x hyx).mp hy

/-- `longitudinalClosure S` is the least longitudinal submagma containing `S`. -/
theorem longitudinalClosure_le_iff {S T : AddSubsemigroup (FreeAddMagma Unit)}
    (hT : IsLongitudinal T) : longitudinalClosure S ≤ T ↔ S ≤ T := by
  refine ⟨fun h ↦ (le_longitudinalClosure S).trans h, fun hST x hx ↦ ?_⟩
  rcases mem_longitudinalClosure_iff.mp hx with ⟨y, hy, hyx⟩
  exact (isLongitudinal_iff_forall_length_eq.mp hT y x hyx).mp (hST hy)

@[simp] theorem longitudinalClosure_eq_self_iff {S : AddSubsemigroup (FreeAddMagma Unit)} :
    longitudinalClosure S = S ↔ IsLongitudinal S :=
  ⟨fun h ↦ h ▸ isLongitudinal_longitudinalClosure S,
    fun hS ↦ le_antisymm ((longitudinalClosure_le_iff hS).mpr le_rfl) (le_longitudinalClosure S)⟩

/-- Order isomorphism between longitudinal submagmas and `AddSubsemigroup ℕ+`. -/
def longitudinalOrderIsoPNat :
    {S : AddSubsemigroup (FreeAddMagma Unit) // IsLongitudinal S} ≃o AddSubsemigroup ℕ+ where
  toFun S := S.1.map pnatLengthAddHom
  invFun L := ⟨L.comap pnatLengthAddHom, isLongitudinal_iff_forall_length_eq.mpr fun x y hxy ↦ by
    simp only [AddSubsemigroup.mem_comap]
    have hp : pnatLengthAddHom x = pnatLengthAddHom y := Subtype.ext hxy; rw [hp]⟩
  left_inv S := Subtype.ext <| le_antisymm
    (fun x hx ↦ by
      rcases AddSubsemigroup.mem_map.mp (AddSubsemigroup.mem_comap.mp hx) with ⟨y, hy, hyx⟩
      exact (isLongitudinal_iff_forall_length_eq.mp S.2 y x (congrArg PNat.val hyx)).mp hy)
    (fun _ hx ↦ AddSubsemigroup.mem_comap.mpr (AddSubsemigroup.mem_map_of_mem pnatLengthAddHom hx))
  right_inv L := AddSubsemigroup.map_comap_eq_of_surjective pnatLengthAddHom_surjective L
  map_rel_iff' := by
    rintro ⟨S₁, _⟩ ⟨S₂, h₂⟩
    refine ⟨fun h x hx ↦ ?_, fun h ↦ AddSubsemigroup.monotone_map h⟩
    rcases AddSubsemigroup.mem_map.mp (h (AddSubsemigroup.mem_map_of_mem pnatLengthAddHom hx)) with
      ⟨y, hy, hyx⟩
    exact (isLongitudinal_iff_forall_length_eq.mp h₂ y x (congrArg PNat.val hyx)).mp hy

/-- Binary intersection preserves `IsLongitudinal`. -/
theorem IsLongitudinal.inf {S T : AddSubsemigroup (FreeAddMagma Unit)}
    (hS : IsLongitudinal S) (hT : IsLongitudinal T) : IsLongitudinal (S ⊓ T) := by
  rcases hS with ⟨L₁, rfl⟩; rcases hT with ⟨L₂, rfl⟩
  exact ⟨L₁ ⊓ L₂, (AddSubsemigroup.comap_inf L₁ L₂ (lengthAddHom Unit)).symm⟩

/-- Arbitrary infimum (`sInf`) preserves `IsLongitudinal`. -/
theorem IsLongitudinal.sInf {𝒜 : Set (AddSubsemigroup (FreeAddMagma Unit))}
    (h𝒜 : ∀ S ∈ 𝒜, IsLongitudinal S) : IsLongitudinal (sInf 𝒜) := by
  refine isLongitudinal_iff_forall_length_eq.mpr fun x y hxy ↦ ?_
  simp only [AddSubsemigroup.mem_sInf]
  exact forall₂_congr fun S hS ↦ isLongitudinal_iff_forall_length_eq.mp (h𝒜 S hS) x y hxy

/-- The modular-length submagma $\ell^{-1}(\alpha\mathbb{N}) = \{x \mid \alpha \mid \ell(x)\}$. -/
def divisorLongitudinal (α : ℕ) : AddSubsemigroup (FreeAddMagma Unit) where
  carrier := {x : FreeAddMagma Unit | α ∣ x.length}
  add_mem' hx hy := by rw [Set.mem_ofPred_eq, length_add]; exact Nat.dvd_add hx hy
theorem divisorLongitudinal_def (α : ℕ) :
    (divisorLongitudinal α : Set (FreeAddMagma Unit)) = {x : FreeAddMagma Unit | α ∣ x.length} :=
  rfl
@[simp, grind =] theorem mem_divisorLongitudinal_iff {α : ℕ} {x : FreeAddMagma Unit} :
    x ∈ divisorLongitudinal α ↔ α ∣ x.length := Iff.rfl

/-- Every `divisorLongitudinal α` is longitudinal. -/
theorem isLongitudinal_divisorLongitudinal (α : ℕ) : IsLongitudinal (divisorLongitudinal α) :=
  isLongitudinal_iff_forall_length_eq.mpr fun _ _ hxy ↦ by simp [hxy]

/-- The least longitudinal submagma containing $a\mathbb{M}$ is $\ell^{-1}(\ell(a)\mathbb{N})$. -/
theorem longitudinalClosure_principalSubmagma (a : FreeAddMagma Unit) :
    longitudinalClosure (principalSubmagma a) = divisorLongitudinal a.length := by
  ext x
  simp only [mem_longitudinalClosure_iff, mem_principalSubmagma_iff, mem_divisorLongitudinal_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ length_dvd_length_of_dvd hy, fun ⟨k, hk⟩ ↦ ?_⟩
  have hkpos : 1 ≤ k := by
    have hxpos := length_pos x
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · simp at hk; omega
    · exact hkp
  exact ⟨a * leftComb k, ⟨leftComb k, rfl⟩, by rw [length_mul, length_leftComb hkpos, ← hk]⟩

/-- Strict inclusion $a\mathbb{M} \subsetneq \ell^{-1}(\ell(a)\mathbb{N})$ holds iff `a ≠ 1`. -/
theorem principalSubmagma_lt_divisorLongitudinal_iff {a : FreeAddMagma Unit} :
    principalSubmagma a < divisorLongitudinal a.length ↔ a ≠ 1 := by
  have hle : principalSubmagma a ≤ divisorLongitudinal a.length :=
    longitudinalClosure_principalSubmagma a ▸ le_longitudinalClosure (principalSubmagma a)
  refine ⟨fun h ha1 ↦ ?_, fun ha1 ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
  · subst ha1; exact h.ne (SetLike.ext fun _ ↦ by simp)
  · have ha_len : 2 ≤ a.length := ne_one_iff_two_le_length.mp ha1
    let z : FreeAddMagma Unit := 1 + leftComb (2 * a.length - 1)
    have hz_len : z.length = 2 * a.length := by
      change 1 + (leftComb (2 * a.length - 1)).length = 2 * a.length
      rw [length_leftComb (by omega)]; omega
    have hz_mem : z ∈ divisorLongitudinal a.length :=
      mem_divisorLongitudinal_iff.mpr (hz_len ▸ ⟨2, (Nat.mul_comm a.length 2).symm⟩)
    rcases dvd_add_iff.mp (mem_principalSubmagma_iff.mp (heq.symm ▸ hz_mem)) with ⟨hd1, _⟩ | ha_eq
    · exact ha1 (dvd_one_iff.mp hd1)
    · have hlen := congrArg length ha_eq; change a.length = z.length at hlen; omega

/-- The tail submagma $M_i = \{x \in \mathbb{M} \mid i \le \ell(x)\}$ of `FreeAddMagma Unit`. -/
def tailSubmagma (i : ℕ) : AddSubsemigroup (FreeAddMagma Unit) where
  carrier := {x : FreeAddMagma Unit | i ≤ x.length}
  add_mem' {_ y} hx _ := by
    have hypos := length_pos y; simp only [Set.mem_ofPred_eq, length_add] at hx ⊢; omega
theorem tailSubmagma_def (i : ℕ) :
    (tailSubmagma i : Set (FreeAddMagma Unit)) = {x : FreeAddMagma Unit | i ≤ x.length} := rfl
@[simp, grind =] theorem mem_tailSubmagma_iff {i : ℕ} {x : FreeAddMagma Unit} :
    x ∈ tailSubmagma i ↔ i ≤ x.length := Iff.rfl

/-- Every `tailSubmagma i` is longitudinal. -/
theorem isLongitudinal_tailSubmagma (i : ℕ) : IsLongitudinal (tailSubmagma i) :=
  isLongitudinal_iff_forall_length_eq.mpr fun _ _ hxy ↦ by simp [hxy]

/-- `tailSubmagma 2` coincides with `maximalProperSubmagma`. -/
theorem tailSubmagma_two : tailSubmagma 2 = maximalProperSubmagma :=
  SetLike.ext fun _ ↦ by simp [ne_one_iff_two_le_length]

/-- `tailSubmagma` is antitone in `i`. -/
theorem tailSubmagma_anti : Antitone tailSubmagma := fun _ _ hij _ hx ↦ hij.trans hx

/-- Strict antitonicity of `tailSubmagma` on `{i : ℕ | 1 ≤ i}`. -/
theorem tailSubmagma_strictAntiOn : StrictAntiOn tailSubmagma (Set.Ici 1) := by
  intro i hi j _ hij
  refine lt_of_le_of_ne (tailSubmagma_anti hij.le) fun heq ↦ ?_
  have hmem : leftComb i ∈ tailSubmagma j := by rw [heq, mem_tailSubmagma_iff, length_leftComb hi]
  rw [mem_tailSubmagma_iff, length_leftComb hi] at hmem; omega

/-- Meet of tail submagmas: $M_i \cap M_j = M_{\max(i, j)}$. -/
@[simp] theorem tailSubmagma_inf (i j : ℕ) :
    tailSubmagma i ⊓ tailSubmagma j = tailSubmagma (max i j) :=
  SetLike.ext fun _ ↦ by simp [max_le_iff]

/-- Join of tail submagmas: $M_i \vee M_j = M_{\min(i, j)}$. -/
@[simp] theorem tailSubmagma_sup (i j : ℕ) :
    tailSubmagma i ⊔ tailSubmagma j = tailSubmagma (min i j) := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, sup_eq_left]; exact tailSubmagma_anti hij
  · rw [min_eq_right hji, sup_eq_right]; exact tailSubmagma_anti hji

/-- Counterexample to $M_i \cap M_j = M_{\min(i, j)}$. -/
theorem tailSubmagma_two_inf_three_ne_min :
    tailSubmagma 2 ⊓ tailSubmagma 3 ≠ tailSubmagma (min 2 3) := fun h ↦ by
  have hmem : two ∈ tailSubmagma 2 ⊓ tailSubmagma 3 := by rw [h]; simp
  simp at hmem

/-- Every `tailSubmagma i` is nonempty. -/
theorem tailSubmagma_ne_bot (i : ℕ) : tailSubmagma i ≠ ⊥ := fun h ↦ by
  have hmem : leftComb (max i 1) ∈ tailSubmagma i := by
    rw [mem_tailSubmagma_iff, length_leftComb (le_max_right i 1)]; exact le_max_left i 1
  exact AddSubsemigroup.notMem_bot (h ▸ hmem)

/-- The intersection of all tail submagmas `tailSubmagma i` is `⊥`. -/
theorem iInf_tailSubmagma : (⨅ i : ℕ, tailSubmagma i) = ⊥ :=
  SetLike.ext fun x ↦ by
    simp only [AddSubsemigroup.mem_iInf, mem_tailSubmagma_iff, AddSubsemigroup.notMem_bot,
      iff_false, not_forall, not_le]
    exact ⟨x.length + 1, Nat.lt_succ_self x.length⟩

/-! ### Part 4: Relative leaf decomposition, minimal generating sets, and rank -/

section MinGenSetAndRank

variable {X : Type u}

/-- Recursive relative leaf decomposition $g_S(z)$ on `FreeAddMagma X`: splits `x + y` whenever
`x ∈ S ∧ y ∈ S`, and returns `{z}` otherwise. -/
noncomputable def decompLeaves (S : AddSubsemigroup (FreeAddMagma X)) :
    FreeAddMagma X → Finset (FreeAddMagma X)
  | of a => {of a}
  | x + y => by
    classical exact if x ∈ S ∧ y ∈ S then decompLeaves S x ∪ decompLeaves S y else {x + y}

@[simp] theorem decompLeaves_of (S : AddSubsemigroup (FreeAddMagma X)) (a : X) :
    decompLeaves S (of a) = {of a} := rfl

theorem decompLeaves_add_of_mem {S : AddSubsemigroup (FreeAddMagma X)} {x y : FreeAddMagma X}
    (hx : x ∈ S) (hy : y ∈ S) :
    (decompLeaves S (x + y) : Set (FreeAddMagma X)) =
      (decompLeaves S x : Set (FreeAddMagma X)) ∪ decompLeaves S y := by
  classical
  change ((if x ∈ S ∧ y ∈ S then decompLeaves S x ∪ decompLeaves S y else {x + y} :
      Finset (FreeAddMagma X)) : Set (FreeAddMagma X)) = _
  have h : x ∈ S ∧ y ∈ S := ⟨hx, hy⟩; split_ifs; exact Finset.coe_union _ _

theorem decompLeaves_add_of_not_and_mem {S : AddSubsemigroup (FreeAddMagma X)}
    {x y : FreeAddMagma X} (h : ¬ (x ∈ S ∧ y ∈ S)) : decompLeaves S (x + y) = {x + y} := by
  classical
  change (if x ∈ S ∧ y ∈ S then decompLeaves S x ∪ decompLeaves S y else {x + y}) = {x + y}
  split_ifs; rfl

private theorem mem_closure_decompLeaves (S : AddSubsemigroup (FreeAddMagma X))
    (z : FreeAddMagma X) :
    z ∈ AddSubsemigroup.closure (decompLeaves S z : Set (FreeAddMagma X)) := by
  induction z with
  | ih1 _ => exact AddSubsemigroup.subset_closure (by simp)
  | ih2 x y ihx ihy =>
    by_cases h : x ∈ S ∧ y ∈ S
    · rw [decompLeaves_add_of_mem h.1 h.2]
      exact add_mem (AddSubsemigroup.closure_mono Set.subset_union_left ihx)
        (AddSubsemigroup.closure_mono Set.subset_union_right ihy)
    · rw [decompLeaves_add_of_not_and_mem h]; exact AddSubsemigroup.subset_closure (by simp)

/-- `z ∈ S` holds iff all of its relative leaves `decompLeaves S z` belong to `S`. -/
theorem mem_iff_decompLeaves_subset {S : AddSubsemigroup (FreeAddMagma X)}
    {z : FreeAddMagma X} : z ∈ S ↔ (decompLeaves S z : Set (FreeAddMagma X)) ⊆ S := by
  refine ⟨fun hz ↦ ?_, fun hsub ↦
    AddSubsemigroup.closure_le.mpr hsub (mem_closure_decompLeaves S z)⟩
  induction z with
  | ih1 _ => simpa using hz
  | ih2 x y ihx ihy =>
    by_cases h : x ∈ S ∧ y ∈ S
    · rw [decompLeaves_add_of_mem h.1 h.2]; exact Set.union_subset (ihx h.1) (ihy h.2)
    · rw [decompLeaves_add_of_not_and_mem h, Finset.coe_singleton, Set.singleton_subset_iff]
      exact hz

private theorem forall_mem_decompLeaves_ne_add {S : AddSubsemigroup (FreeAddMagma X)}
    {z w : FreeAddMagma X} (hw : w ∈ decompLeaves S z) : ∀ a ∈ S, ∀ b ∈ S, w ≠ a + b := by
  induction z with
  | ih1 c =>
    simp only [decompLeaves_of, Finset.mem_singleton] at hw
    exact fun a _ b _ ↦ hw ▸ of_ne_add c a b
  | ih2 x y ihx ihy =>
    by_cases h : x ∈ S ∧ y ∈ S
    · have hw' : w ∈ (decompLeaves S x : Set (FreeAddMagma X)) ∪ decompLeaves S y := by
        rw [← decompLeaves_add_of_mem h.1 h.2]; exact hw
      exact hw'.elim ihx ihy
    · rw [decompLeaves_add_of_not_and_mem h, Finset.mem_singleton] at hw
      exact fun a ha b hb heq ↦ h <| by
        obtain ⟨rfl, rfl⟩ := add_inj.mp (hw.symm.trans heq); exact ⟨ha, hb⟩

private theorem decompLeaves_eq_singleton_iff {S : AddSubsemigroup (FreeAddMagma X)}
    {z : FreeAddMagma X} : decompLeaves S z = {z} ↔ ∀ a ∈ S, ∀ b ∈ S, z ≠ a + b := by
  refine ⟨fun h ↦ forall_mem_decompLeaves_ne_add (h ▸ Finset.mem_singleton_self z), ?_⟩
  induction z with
  | ih1 _ => exact fun _ ↦ rfl
  | ih2 x y _ _ => exact fun h ↦ decompLeaves_add_of_not_and_mem fun ⟨hx, hy⟩ ↦ h x hx y hy rfl

/-- The canonical minimal generating set $\mathcal{G}(S) = \{x \in S \mid g_S(x) = \{x\}\}$. -/
def minGenSet (S : AddSubsemigroup (FreeAddMagma X)) : Set (FreeAddMagma X) :=
  {x ∈ (S : Set (FreeAddMagma X)) | decompLeaves S x = {x}}
theorem minGenSet_def (S : AddSubsemigroup (FreeAddMagma X)) :
    minGenSet S = {x ∈ (S : Set (FreeAddMagma X)) | decompLeaves S x = {x}} := rfl

/-- `minGenSet S` coincides with $\bigcup_{x \in S} g_S(x)$. -/
theorem biUnion_decompLeaves_eq_minGenSet (S : AddSubsemigroup (FreeAddMagma X)) :
    (⋃ x ∈ S, (decompLeaves S x : Set (FreeAddMagma X))) = minGenSet S :=
  Set.ext fun w ↦ by
    simp only [Set.mem_iUnion, minGenSet_def, SetLike.mem_coe]
    exact ⟨fun ⟨_, hz, hw⟩ ↦ ⟨mem_iff_decompLeaves_subset.mp hz hw,
        decompLeaves_eq_singleton_iff.mpr (forall_mem_decompLeaves_ne_add hw)⟩,
      fun ⟨hwS, hweq⟩ ↦ ⟨w, hwS, hweq ▸ Finset.mem_singleton_self w⟩⟩

/-- `x ∈ minGenSet S` iff `x ∈ S` and `x` is indecomposable within `S`. -/
@[simp, grind =] theorem mem_minGenSet_iff {S : AddSubsemigroup (FreeAddMagma X)}
    {x : FreeAddMagma X} : x ∈ minGenSet S ↔ x ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, x ≠ a + b := by
  rw [minGenSet_def, Set.mem_sep_iff, SetLike.mem_coe, decompLeaves_eq_singleton_iff]

/-- Every element of `minGenSet S` belongs to `S`. -/
theorem minGenSet_subset (S : AddSubsemigroup (FreeAddMagma X)) : minGenSet S ⊆ S :=
  fun _ hx ↦ (mem_minGenSet_iff.mp hx).1
@[simp] theorem minGenSet_bot : minGenSet (⊥ : AddSubsemigroup (FreeAddMagma X)) = ∅ :=
  Set.ext fun _ ↦ by simp [AddSubsemigroup.notMem_bot]
@[simp] theorem minGenSet_top :
    minGenSet (⊤ : AddSubsemigroup (FreeAddMagma X)) = Set.range (of (α := X)) :=
  Set.ext fun _ ↦ by simp [forall_ne_add_iff_mem_range_of]

/-- Sum membership criterion: `x + y ∈ S` iff `(x ∈ S ∧ y ∈ S)` or `x + y ∈ minGenSet S`. -/
theorem add_mem_iff_mem_and_mem_or_mem_minGenSet {S : AddSubsemigroup (FreeAddMagma X)}
    {x y : FreeAddMagma X} : x + y ∈ S ↔ (x ∈ S ∧ y ∈ S) ∨ x + y ∈ minGenSet S := by
  refine ⟨fun hxy ↦ ?_,
    fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ add_mem hx hy) fun hmin ↦ minGenSet_subset S hmin⟩
  by_cases h : x ∈ S ∧ y ∈ S
  · exact Or.inl h
  · refine Or.inr (mem_minGenSet_iff.mpr ⟨hxy, fun a ha b hb heq ↦ h ?_⟩)
    obtain ⟨rfl, rfl⟩ := add_inj.mp heq; exact ⟨ha, hb⟩

/-- `minGenSet (closure A) ⊆ A` for every subset `A` of `FreeAddMagma X`. -/
theorem minGenSet_closure_subset (A : Set (FreeAddMagma X)) :
    minGenSet (AddSubsemigroup.closure A) ⊆ A := fun _ hx ↦ by
  obtain ⟨hxcl, hind⟩ := mem_minGenSet_iff.mp hx
  rcases AddSubsemigroup.mem_closure_iff_mem_or_exists_add.mp hxcl with hxA | ⟨a, ha, b, hb, rfl⟩
  · exact hxA
  · exact (hind a ha b hb rfl).elim

/-- Every submagma `S` of `FreeAddMagma X` is generated by `minGenSet S`. -/
@[simp] theorem closure_minGenSet (S : AddSubsemigroup (FreeAddMagma X)) :
    AddSubsemigroup.closure (minGenSet S) = S := by
  refine le_antisymm (AddSubsemigroup.closure_le.mpr (minGenSet_subset S)) fun x hx ↦ ?_
  have hsub : (decompLeaves S x : Set (FreeAddMagma X)) ⊆ minGenSet S := by
    rw [← biUnion_decompLeaves_eq_minGenSet]; exact fun _ hw ↦ Set.mem_biUnion hx hw
  exact AddSubsemigroup.closure_mono hsub (mem_closure_decompLeaves S x)

/-- `minGenSet S` is a minimal generating set of `S`. -/
theorem isMinGeneratingSet_minGenSet (S : AddSubsemigroup (FreeAddMagma X)) :
    AddSubsemigroup.IsMinGeneratingSet (minGenSet S) := by
  rw [AddSubsemigroup.isMinGeneratingSet_iff_forall_notMem_closure_diff]
  intro x hx hxmem
  obtain ⟨_, hind⟩ := mem_minGenSet_iff.mp hx
  rcases AddSubsemigroup.mem_closure_iff_mem_or_exists_add.mp hxmem with hdiff | ⟨a, ha, b, hb, rfl⟩
  · exact hdiff.2 rfl
  · have hle : AddSubsemigroup.closure (minGenSet S \ {a + b}) ≤ S :=
      AddSubsemigroup.closure_le.mpr (Set.sdiff_subset.trans (minGenSet_subset S))
    exact hind a (hle ha) b (hle hb) rfl

/-- Every generating set of `S` contains `minGenSet S`. -/
theorem minGenSet_subset_of_closure_eq {A : Set (FreeAddMagma X)}
    {S : AddSubsemigroup (FreeAddMagma X)} (h : AddSubsemigroup.closure A = S) :
    minGenSet S ⊆ A := h ▸ minGenSet_closure_subset A

/-- Uniqueness of the minimal generating set of `S`. -/
theorem eq_minGenSet_of_closure_eq_of_isMinGeneratingSet {A : Set (FreeAddMagma X)}
    {S : AddSubsemigroup (FreeAddMagma X)} (h : AddSubsemigroup.closure A = S)
    (hmin : AddSubsemigroup.IsMinGeneratingSet A) : A = minGenSet S := by
  have hsub := minGenSet_subset_of_closure_eq h
  by_contra hne
  have hlt := hmin (lt_of_le_of_ne hsub (Ne.symm hne))
  rw [closure_minGenSet, h] at hlt; exact lt_irrefl _ hlt
@[simp] theorem minGenSet_closure_of_isMinGeneratingSet {A : Set (FreeAddMagma X)}
    (hmin : AddSubsemigroup.IsMinGeneratingSet A) :
    minGenSet (AddSubsemigroup.closure A) = A :=
  (eq_minGenSet_of_closure_eq_of_isMinGeneratingSet rfl hmin).symm

/-- If `minGenSet S ⊆ A`, then `S ≤ closure A`. -/
theorem le_closure_of_minGenSet_subset {S : AddSubsemigroup (FreeAddMagma X)}
    {A : Set (FreeAddMagma X)} (h : minGenSet S ⊆ A) : S ≤ AddSubsemigroup.closure A :=
  closure_minGenSet S ▸ AddSubsemigroup.closure_mono h

/-- `S ≤ closure A` holds iff `minGenSet S ⊆ closure A`. -/
theorem le_closure_iff_minGenSet_subset_closure {S : AddSubsemigroup (FreeAddMagma X)}
    {A : Set (FreeAddMagma X)} :
    S ≤ AddSubsemigroup.closure A ↔ minGenSet S ⊆ AddSubsemigroup.closure A := by
  rw [← closure_minGenSet S, AddSubsemigroup.closure_le, closure_minGenSet]

/-- Galois insertion between `AddSubsemigroup.closure` and `SetLike.coe` on `FreeAddMagma X`. -/
def giClosureCoe (X : Type u) :
    GaloisInsertion (AddSubsemigroup.closure (M := FreeAddMagma X)) SetLike.coe :=
  AddSubsemigroup.gi (FreeAddMagma X)

/-- Canonical additive isomorphism from `FreeAddMagma (minGenSet S)` onto `S`. -/
noncomputable def freeAddMagmaMinGenEquiv (S : AddSubsemigroup (FreeAddMagma X)) :
    FreeAddMagma (minGenSet S) ≃+ S :=
  let e : minGenSet S ≃ {x : S // ∀ y z : S, x ≠ y + z} :=
    { toFun := fun g ↦ ⟨⟨g.1, (mem_minGenSet_iff.mp g.2).1⟩, fun y z h ↦
        (mem_minGenSet_iff.mp g.2).2 y.1 y.2 z.1 z.2 (congrArg Subtype.val h)⟩
      invFun := fun p ↦ ⟨p.1.1, mem_minGenSet_iff.mpr ⟨p.1.2, fun a ha b hb h ↦
        p.2 ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext h)⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  (Equiv.freeAddMagmaCongr e).trans (AddMagma.freeAddMagmaIndecompEquiv S)
@[simp] theorem freeAddMagmaMinGenEquiv_of (S : AddSubsemigroup (FreeAddMagma X))
    (g : minGenSet S) : (freeAddMagmaMinGenEquiv S (of g) : FreeAddMagma X) = g.1 := by
  simp [freeAddMagmaMinGenEquiv]

/-- The rank $\mathrm{rk}(S) = |\mathcal{G}(S)| \in \mathbb{N}_\infty$ of a submagma `S`. -/
noncomputable def submagmaRank (S : AddSubsemigroup (FreeAddMagma X)) : ℕ∞ :=
  (minGenSet S).encard
theorem submagmaRank_def (S : AddSubsemigroup (FreeAddMagma X)) :
    submagmaRank S = (minGenSet S).encard := rfl
@[simp] theorem submagmaRank_bot : submagmaRank (⊥ : AddSubsemigroup (FreeAddMagma X)) = 0 := by
  simp [submagmaRank]
@[simp] theorem submagmaRank_top :
    submagmaRank (⊤ : AddSubsemigroup (FreeAddMagma X)) = (Set.univ : Set X).encard := by
  rw [submagmaRank, minGenSet_top, ← Set.image_univ, of_injective.encard_image]

/-- `minGenSet (S ⊔ T) ⊆ minGenSet S ∪ minGenSet T`. -/
theorem minGenSet_sup (S T : AddSubsemigroup (FreeAddMagma X)) :
    minGenSet (S ⊔ T) ⊆ minGenSet S ∪ minGenSet T := by
  have hsup : S ⊔ T = AddSubsemigroup.closure (minGenSet S ∪ minGenSet T) := by
    rw [AddSubsemigroup.closure_union, closure_minGenSet, closure_minGenSet]
  exact hsup ▸ minGenSet_closure_subset _

/-- Subadditivity $\mathrm{rk}(S \vee T) \le \mathrm{rk}(S) + \mathrm{rk}(T)$ in `ℕ∞`. -/
theorem submagmaRank_sup_le (S T : AddSubsemigroup (FreeAddMagma X)) :
    submagmaRank (S ⊔ T) ≤ submagmaRank S + submagmaRank T :=
  (Set.encard_le_encard (minGenSet_sup S T)).trans (Set.encard_union_le _ _)

end MinGenSetAndRank

/-- Longitudinal submagmas are not closed under `⊔` in `AddSubsemigroup (FreeAddMagma Unit)`. -/
theorem not_isLongitudinal_sup :
    ¬ IsLongitudinal (divisorLongitudinal 2 ⊔ divisorLongitudinal 3) := by
  intro hL
  let S := divisorLongitudinal 2 ⊔ divisorLongitudinal 3
  have hmem1 : two + leftComb 3 ∈ S :=
    add_mem ((le_sup_left : divisorLongitudinal 2 ≤ S) (by simp))
      ((le_sup_right : divisorLongitudinal 3 ≤ S) (by simp [length_leftComb (by omega : 1 ≤ 3)]))
  have hle2 : S ≤ tailSubmagma 2 :=
    sup_le (fun u hu ↦ Nat.le_of_dvd (length_pos u) hu)
      (fun u hu ↦ (by omega : 2 ≤ 3).trans (Nat.le_of_dvd (length_pos u) hu))
  have hnot : 1 + leftComb 4 ∉ S := by
    rw [add_mem_iff_mem_and_mem_or_mem_minGenSet]
    rintro (⟨h1, _⟩ | hmin)
    · have h1len := hle2 h1; simp at h1len
    · rcases minGenSet_sup _ _ hmin with h2 | h3 <;>
        · have h := minGenSet_subset _ ‹_›; simp [length_leftComb (by omega : 1 ≤ 4)] at h
  have hlen_eq : (two + leftComb 3).length = (1 + leftComb 4).length := by
    simp [length_leftComb (by omega : 1 ≤ 3), length_leftComb (by omega : 1 ≤ 4)]
  exact hnot ((isLongitudinal_iff_forall_length_eq.mp hL _ _ hlen_eq).mp hmem1)


end FreeAddMagma

end Papers.arxiv_2407_17692
