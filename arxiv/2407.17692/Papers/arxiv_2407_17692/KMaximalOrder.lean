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

public import Mathlib.Order.Height
public import Mathlib.Order.KrullDimension
public import Papers.arxiv_2407_17692.SubmagmaCardinality

/-!
# $k$-Maximality, Antichain Width, and Failure of ACC in the Submagma Lattice

This module formalizes $k$-maximal and $k$-minimal elements of bounded orders, poset antichain
width, $k$-maximality transfer from $\mathbb{M}^2$, absence of nonempty $k$-minimal submagmas,
and failure of the ascending chain condition in Section 6 (`\label{MaximalAndAdditivePrime}`,
lines 680–690) of Carles Cardó, *Arithmetic and $k$-maximality of the cyclic free magma*
(`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.Order.IsKMaximal`,
  `Papers.arxiv_2407_17692.Order.IsKMinimal`,
  `Order.isKMaximal_iff_exists_ltSeries_top`,
  `Papers.arxiv_2407_17692.Order.antichainWidthENat`,
  `OrderIso.isKMaximal_iff`, `OrderIso.antichainWidthENat_eq`
- `Papers.arxiv_2407_17692.FreeAddMagma.embedProdSubmagma`,
  `FreeAddMagma.isKMaximal_embedProdSubmagma_succ_iff`,
  `FreeAddMagma.isKMinimal_addSubsemigroup_iff`,
  `FreeAddMagma.not_wellFoundedGT_addSubsemigroup_unit`,
  `FreeAddMagma.not_isKMaximal_principalSubmagma_two`

## Source correspondence

- `\label{MaximalAndAdditivePrime}`: `Order.IsKMaximal`, `Order.IsKMinimal`,
  `Order.antichainWidthENat`, `FreeAddMagma.embedProdSubmagma`,
  `FreeAddMagma.isKMaximal_embedProdSubmagma_succ_iff`,
  `FreeAddMagma.isKMinimal_addSubsemigroup_iff`,
  `FreeAddMagma.not_wellFoundedGT_addSubsemigroup_unit`.

## Formalization Notes

- **Chain length vs open-interval cardinality in $k$-maximality (line 680, `arXiv:2407.17692v1`)**:
  `Order.IsKMaximal` formalizes the primary chain-length definition (`Order.coheight x = k`);
  the gloss $|(X, U)| = k - 1$ holds iff $[X, U]$ is linearly ordered.
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

/-! ### Part 1: $k$-maximality, $k$-minimality, and poset antichain width -/

namespace Order
open _root_.Order

section KMaximalAndKMinimal

variable {L : Type*} [Preorder L]

/-- An element `x` of a preorder `L` is $k$-maximal (`k : ℕ`) if `Order.coheight x = k`. -/
def IsKMaximal (x : L) (k : ℕ) : Prop := Order.coheight x = k
theorem isKMaximal_def (x : L) (k : ℕ) : IsKMaximal x k = (Order.coheight x = k) := rfl
@[simp, grind =] theorem isKMaximal_iff {x : L} {k : ℕ} :
    IsKMaximal x k ↔ Order.coheight x = k := Iff.rfl

/-- An element `x` of a preorder `L` is $k$-minimal (`k : ℕ`) if `Order.height x = k`. -/
def IsKMinimal (x : L) (k : ℕ) : Prop := Order.height x = k
theorem isKMinimal_def (x : L) (k : ℕ) : IsKMinimal x k = (Order.height x = k) := rfl
@[simp, grind =] theorem isKMinimal_iff {x : L} {k : ℕ} :
    IsKMinimal x k ↔ Order.height x = k := Iff.rfl

/-- Passing to the dual order exchanges `IsKMaximal` and `IsKMinimal`. -/
theorem isKMaximal_toDual_iff {x : L} {k : ℕ} :
    IsKMaximal (OrderDual.toDual x) k ↔ IsKMinimal x k := by simp
/-- Passing to the dual order exchanges `IsKMinimal` and `IsKMaximal`. -/
theorem isKMinimal_toDual_iff {x : L} {k : ℕ} :
    IsKMinimal (OrderDual.toDual x) k ↔ IsKMaximal x k := by simp

/-- `IsKMaximal x k` holds iff the upper interval `Set.Ici x` has Krull dimension `k`. -/
theorem isKMaximal_iff_krullDim_Ici {x : L} {k : ℕ} :
    IsKMaximal x k ↔ Order.krullDim (Set.Ici x) = k := by
  rw [isKMaximal_iff, ← WithBot.coe_inj, coheight_eq_krullDim_Ici, WithBot.coe_natCast]
/-- `IsKMinimal x k` holds iff the lower interval `Set.Iic x` has Krull dimension `k`. -/
theorem isKMinimal_iff_krullDim_Iic {x : L} {k : ℕ} :
    IsKMinimal x k ↔ Order.krullDim (Set.Iic x) = k := by
  rw [isKMinimal_iff, ← WithBot.coe_inj, height_eq_krullDim_Iic, WithBot.coe_natCast]

end KMaximalAndKMinimal

section BoundedCharacterizations

/-- In a partial order with `⊤`, `x` is $k$-maximal iff the longest strictly ascending chain from
`x` to `⊤` has length `k`. -/
theorem isKMaximal_iff_exists_ltSeries_top {L : Type*} [PartialOrder L] [OrderTop L] {x : L}
    {k : ℕ} : IsKMaximal x k ↔
      (∃ p : LTSeries L, p.head = x ∧ p.last = ⊤ ∧ p.length = k) ∧
        ∀ p : LTSeries L, p.head = x → p.last = ⊤ → p.length ≤ k := by
  rw [isKMaximal_iff]
  refine ⟨fun hx ↦ ⟨?_, fun p hhead _ ↦ Nat.cast_le.mp (hx ▸ length_le_coheight hhead.ge)⟩,
    fun ⟨⟨p₀, hhead₀, _, hlen₀⟩, hmax⟩ ↦ ?_⟩
  · obtain ⟨p, hhead, hlen⟩ := exists_series_of_coheight_eq_coe x hx
    refine ⟨p, hhead, by_contra fun hne ↦ ?_, hlen⟩
    have hle := length_le_coheight (x := x) (p := p.snoc ⊤ (lt_top_iff_ne_top.mpr hne))
      (by simp [hhead])
    rw [hx, RelSeries.snoc_length, hlen] at hle; exact absurd hle (by norm_cast; omega)
  · refine le_antisymm (coheight_le fun p hhead ↦ Nat.cast_le.mpr ?_)
      (hlen₀ ▸ length_le_coheight hhead₀.ge)
    by_cases hlast : p.last = ⊤
    · exact hmax p hhead hlast
    · have hsnoc := hmax (p.snoc ⊤ (lt_top_iff_ne_top.mpr hlast)) (by simp [hhead]) (by simp)
      rw [RelSeries.snoc_length] at hsnoc; omega

/-- In a partial order with `⊥`, `x` is $k$-minimal iff the longest strictly ascending chain from
`⊥` to `x` has length `k`. -/
theorem isKMinimal_iff_exists_ltSeries_bot {L : Type*} [PartialOrder L] [OrderBot L] {x : L}
    {k : ℕ} : IsKMinimal x k ↔
      (∃ p : LTSeries L, p.head = ⊥ ∧ p.last = x ∧ p.length = k) ∧
        ∀ p : LTSeries L, p.head = ⊥ → p.last = x → p.length ≤ k := by
  rw [isKMinimal_iff]
  refine ⟨fun hx ↦ ⟨?_, fun p _ hlast ↦ Nat.cast_le.mp (hx ▸ length_le_height hlast.le)⟩,
    fun ⟨⟨p₀, _, hlast₀, hlen₀⟩, hmax⟩ ↦ ?_⟩
  · obtain ⟨p, hlast, hlen⟩ := exists_series_of_height_eq_coe x hx
    refine ⟨p, by_contra fun hne ↦ ?_, hlast, hlen⟩
    have hle := length_le_height (x := x) (p := p.cons ⊥ (bot_lt_iff_ne_bot.mpr hne))
      (by simp [hlast])
    rw [hx, RelSeries.cons_length, hlen] at hle; exact absurd hle (by norm_cast; omega)
  · refine le_antisymm (height_le fun p hlast ↦ Nat.cast_le.mpr ?_)
      (hlen₀ ▸ length_le_height hlast₀.le)
    by_cases hhead : p.head = ⊥
    · exact hmax p hhead hlast
    · have hcons := hmax (p.cons ⊥ (bot_lt_iff_ne_bot.mpr hhead)) (by simp) (by simp [hlast])
      rw [RelSeries.cons_length] at hcons; omega

/-- In a partial order with `⊤`, `x` is $0$-maximal if and only if `x = ⊤`. -/
theorem isKMaximal_zero_iff {L : Type*} [PartialOrder L] [OrderTop L] {x : L} :
    IsKMaximal x 0 ↔ x = ⊤ := by simp
/-- In a partial order with `⊤`, `x` is $1$-maximal if and only if `x` is a coatom. -/
theorem isKMaximal_one_iff_isCoatom {L : Type*} [PartialOrder L] [OrderTop L] {x : L} :
    IsKMaximal x 1 ↔ IsCoatom x := by
  rw [isKMaximal_iff, Nat.cast_one]
  refine ⟨fun hx ↦ ⟨fun htop ↦ by subst htop; simp at hx, fun y hxy ↦ ?_⟩,
    fun hx ↦ le_antisymm ?_ ?_⟩
  · have hfin : coheight y < ⊤ :=
      (coheight_anti hxy.le).trans_lt (by rw [hx, ← Nat.cast_one]; exact ENat.natCast_lt_top 1)
    exact isMax_iff_eq_top.mp (coheight_eq_zero.mp (Order.lt_one_iff.mp
      (hx ▸ coheight_strictAnti hxy hfin)))
  · rw [← Nat.cast_one, coheight_le_coe_iff]
    intro y hxy; rw [hx.2 y hxy, coheight_top, Nat.cast_one]; exact zero_lt_one
  · exact Order.one_le_iff_pos.mpr (coheight_pos_of_lt_top (lt_top_iff_ne_top.mpr hx.1))

end BoundedCharacterizations

section AntichainWidth

/-- Poset antichain width $\mathrm{width}(P) \in \mathbb{N}_\infty$, defined as the supremum of
extended cardinalities of antichains in `P`. -/
noncomputable def antichainWidthENat (P : Type*) [Preorder P] : ℕ∞ :=
  ⨆ A : {A : Set P // IsAntichain (· ≤ ·) A}, A.1.encard
theorem antichainWidthENat_def (P : Type*) [Preorder P] :
    antichainWidthENat P = ⨆ A : {A : Set P // IsAntichain (· ≤ ·) A}, A.1.encard := rfl
/-- Every antichain in `P` has extended cardinality at most `antichainWidthENat P`. -/
theorem encard_le_antichainWidthENat {P : Type*} [Preorder P] {A : Set P}
    (hA : IsAntichain (· ≤ ·) A) : A.encard ≤ antichainWidthENat P :=
  le_iSup (fun B : {A : Set P // IsAntichain (· ≤ ·) A} ↦ B.1.encard) ⟨A, hA⟩
/-- Upper-bound universal property of `antichainWidthENat P`. -/
theorem antichainWidthENat_le_iff {P : Type*} [Preorder P] {n : ℕ∞} :
    antichainWidthENat P ≤ n ↔ ∀ A : Set P, IsAntichain (· ≤ ·) A → A.encard ≤ n :=
  iSup_le_iff.trans Subtype.forall
/-- `antichainWidthENat P = 0` holds if and only if `P` is empty. -/
@[simp] theorem antichainWidthENat_eq_zero_iff {P : Type*} [Preorder P] :
    antichainWidthENat P = 0 ↔ IsEmpty P := by
  rw [← nonpos_iff_eq_zero, antichainWidthENat_le_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ A _ ↦ by simp [Set.eq_empty_of_isEmpty A]⟩
  have hx := h {x} IsAntichain.singleton; simp at hx
/-- `1 ≤ antichainWidthENat P` holds if and only if `P` is nonempty. -/
@[simp] theorem one_le_antichainWidthENat_iff {P : Type*} [Preorder P] :
    1 ≤ antichainWidthENat P ↔ Nonempty P := by
  rw [Order.one_le_iff_ne_zero, ne_eq, antichainWidthENat_eq_zero_iff, not_isEmpty_iff]
/-- Any totally preordered type `P` has `antichainWidthENat P ≤ 1`. -/
theorem antichainWidthENat_le_one_of_isTotal (P : Type*) [Preorder P] [@Std.Total P (· ≤ ·)] :
    antichainWidthENat P ≤ 1 := by
  refine antichainWidthENat_le_iff.mpr fun A hA ↦
    Set.encard_le_one_iff_subsingleton.mpr fun x hx y hy ↦ by_contra fun hne ↦ ?_
  exact (Std.Total.total (r := (· ≤ ·)) x y).elim (hA hx hy hne) (hA hy hx (Ne.symm hne))
/-- Every finite preorder `P` admits an antichain attaining `antichainWidthENat P`. -/
theorem exists_isAntichain_encard_eq_of_finite (P : Type*) [Preorder P] [Finite P] :
    ∃ A : Set P, IsAntichain (· ≤ ·) A ∧ A.encard = antichainWidthENat P := by
  have : Nonempty {A : Set P // IsAntichain (· ≤ ·) A} := ⟨⟨∅, IsAntichain.empty⟩⟩
  have hlt : antichainWidthENat P < ⊤ :=
    lt_of_le_of_lt (antichainWidthENat_le_iff.mpr fun A _ ↦
      Set.encard_le_encard (Set.subset_univ A))
      (lt_top_iff_ne_top.mpr (Set.encard_ne_top_iff.mpr Set.finite_univ))
  obtain ⟨A, hA⟩ := ENat.exists_eq_iSup_of_lt_top hlt; exact ⟨A.1, A.2, hA⟩

end AntichainWidth

end Order

namespace OrderIso
open _root_.OrderIso

/-- Order isomorphisms preserve `Order.IsKMaximal`. -/
theorem isKMaximal_iff {L₁ L₂ : Type*} [Preorder L₁] [Preorder L₂] (e : L₁ ≃o L₂) {x : L₁}
    {k : ℕ} : Order.IsKMaximal (e x) k ↔ Order.IsKMaximal x k := by
  rw [Order.isKMaximal_iff, Order.isKMaximal_iff, Order.coheight_orderIso]
/-- Order isomorphisms preserve `Order.IsKMinimal`. -/
theorem isKMinimal_iff {L₁ L₂ : Type*} [Preorder L₁] [Preorder L₂] (e : L₁ ≃o L₂) {x : L₁}
    {k : ℕ} : Order.IsKMinimal (e x) k ↔ Order.IsKMinimal x k := by
  rw [Order.isKMinimal_iff, Order.isKMinimal_iff, Order.height_orderIso]
/-- Order-isomorphic preorders have equal `Order.antichainWidthENat`. -/
theorem antichainWidthENat_eq {P₁ P₂ : Type*} [Preorder P₁] [Preorder P₂] (e : P₁ ≃o P₂) :
    Order.antichainWidthENat P₁ = Order.antichainWidthENat P₂ := by
  refine le_antisymm (Order.antichainWidthENat_le_iff.mpr fun A hA ↦ ?_)
    (Order.antichainWidthENat_le_iff.mpr fun B hB ↦ ?_)
  · rw [← e.injective.encard_image A]; exact Order.encard_le_antichainWidthENat (hA.image_iso e)
  · rw [← e.symm.injective.encard_image B]
    exact Order.encard_le_antichainWidthENat (hB.image_iso e.symm)

end OrderIso

/-! ### Part 2: Submagma $k$-maximality, $k$-minimality, and failure of ACC -/

namespace FreeAddMagma
open _root_.FreeAddMagma

/-- The full cyclic free magma `⊤` is $0$-maximal in `AddSubsemigroup (FreeAddMagma Unit)`. -/
theorem isKMaximal_top_zero : Order.IsKMaximal (⊤ : AddSubsemigroup (FreeAddMagma Unit)) 0 := by
  simp
/-- A submagma of `FreeAddMagma Unit` is $0$-maximal if and only if it equals `⊤`. -/
theorem isKMaximal_zero_iff_eq_top {N : AddSubsemigroup (FreeAddMagma Unit)} :
    Order.IsKMaximal N 0 ↔ N = ⊤ := Order.isKMaximal_zero_iff
/-- $\mathbb{M} \setminus \{1\}$ is $1$-maximal in `AddSubsemigroup (FreeAddMagma Unit)`. -/
theorem isKMaximal_maximalProperSubmagma_one : Order.IsKMaximal maximalProperSubmagma 1 :=
  Order.isKMaximal_one_iff_isCoatom.mpr isCoatom_maximalProperSubmagma
/-- A submagma of `FreeAddMagma Unit` is $1$-maximal iff it equals `maximalProperSubmagma`. -/
theorem isKMaximal_one_iff_eq_maximalProperSubmagma {N : AddSubsemigroup (FreeAddMagma Unit)} :
    Order.IsKMaximal N 1 ↔ N = maximalProperSubmagma :=
  Order.isKMaximal_one_iff_isCoatom.trans isCoatom_iff_eq_maximalProperSubmagma

/-- Pushforward of a submagma `M` of `FreeAddMagma Unit × FreeAddMagma Unit` into
`FreeAddMagma Unit` along $\mathbb{M}^2 \simeq_+ \mathbb{M} \setminus \{1\} \hookrightarrow
\mathbb{M}$. -/
noncomputable def embedProdSubmagma
    (M : AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)) :
    AddSubsemigroup (FreeAddMagma Unit) :=
  M.map ((AddMemClass.subtype maximalProperSubmagma).comp prodUnitAddEquivMaximalProper.toAddHom)
theorem embedProdSubmagma_def (M : AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)) :
    embedProdSubmagma M =
      M.map ((AddMemClass.subtype maximalProperSubmagma).comp
        prodUnitAddEquivMaximalProper.toAddHom) := rfl
@[simp, grind =] theorem mem_embedProdSubmagma_iff
    {M : AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)} {x : FreeAddMagma Unit} :
    x ∈ embedProdSubmagma M ↔
      ∃ p ∈ M, (prodUnitAddEquivMaximalProper p : FreeAddMagma Unit) = x :=
  AddSubsemigroup.mem_map

private theorem embedProdSubmagma_le_maximalProper
    (M : AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)) :
    embedProdSubmagma M ≤ maximalProperSubmagma := by
  rintro _ ⟨p, _, rfl⟩; exact (prodUnitAddEquivMaximalProper p).2

/-- Embedding `M` from $\mathbb{M}^2$ into $\mathbb{M} \setminus \{1\} \subset \mathbb{M}$ shifts
its coheight by `1`. -/
theorem coheight_embedProdSubmagma
    (M : AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)) :
    Order.coheight (embedProdSubmagma M) = Order.coheight M + 1 := by
  let φ := (AddMemClass.subtype maximalProperSubmagma).comp prodUnitAddEquivMaximalProper.toAddHom
  have hφ : Function.Injective φ :=
    Subtype.val_injective.comp prodUnitAddEquivMaximalProper.injective
  have hlt_iff : ∀ {A B}, embedProdSubmagma A < embedProdSubmagma B ↔ A < B := fun {A B} ↦ by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, embedProdSubmagma_def, embedProdSubmagma_def]
    exact and_congr (AddSubsemigroup.map_le_map_iff_of_injective hφ)
      (AddSubsemigroup.map_le_map_iff_of_injective hφ).not
  let g : WithTop (AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)) →
      AddSubsemigroup (FreeAddMagma Unit) := WithTop.recTopCoe ⊤ embedProdSubmagma
  have hg_mono : StrictMono g := by
    intro a b hab; cases a with
    | top => exact (not_top_lt hab).elim
    | coe M₁ =>
      cases b with
      | top =>
        exact lt_of_le_of_lt (embedProdSubmagma_le_maximalProper M₁) maximalProperSubmagma_lt_top
      | coe M₂ => exact hlt_iff.mpr (WithTop.coe_lt_coe.mp hab)
  have hg_up : ∀ a b, g a < b → ∃ a', a < a' ∧ g a' = b := by
    intro a b hlt; cases a with
    | top => exact (not_top_lt hlt).elim
    | coe M₁ =>
      by_cases htop : b = ⊤
      · exact ⟨⊤, WithTop.coe_lt_top M₁, htop.symm⟩
      · have hb : b ≤ maximalProperSubmagma :=
          le_maximalProperSubmagma_iff_lt_top.mpr (lt_top_iff_ne_top.mpr htop)
        let M₂ := b.comap φ
        have hmap : embedProdSubmagma M₂ = b := SetLike.ext fun x ↦ by
          rw [mem_embedProdSubmagma_iff]
          exact ⟨fun ⟨_, hp, hpx⟩ ↦ hpx ▸ hp, fun hxb ↦
            ⟨prodUnitAddEquivMaximalProper.symm ⟨x, hb hxb⟩, by
              change (prodUnitAddEquivMaximalProper
                (prodUnitAddEquivMaximalProper.symm ⟨x, hb hxb⟩) : FreeAddMagma Unit) ∈ b
              simpa using hxb,
              congrArg Subtype.val (prodUnitAddEquivMaximalProper.apply_symm_apply ⟨x, hb hxb⟩)⟩⟩
        exact ⟨(M₂ : WithTop _), WithTop.coe_lt_coe.mpr (hlt_iff.mp (hmap.symm ▸ hlt)),
          by simpa [g] using hmap⟩
  simpa [g] using (Order.coheight_eq_of_strictMono g hg_mono hg_up (M : WithTop _)).symm

/-- `embedProdSubmagma M` is $(k + 1)$-maximal in `AddSubsemigroup (FreeAddMagma Unit)` if and
only if `M` is $k$-maximal in `AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)`. -/
theorem isKMaximal_embedProdSubmagma_succ_iff
    {M : AddSubsemigroup (FreeAddMagma Unit × FreeAddMagma Unit)} {k : ℕ} :
    Order.IsKMaximal (embedProdSubmagma M) (k + 1) ↔ Order.IsKMaximal M k := by
  rw [Order.isKMaximal_iff, Order.isKMaximal_iff, coheight_embedProdSubmagma, Nat.cast_add,
    Nat.cast_one]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (· + 1) h⟩
  cases hM : Order.coheight M with
  | top => rw [hM, top_add, ← Nat.cast_add_one] at h; exact absurd h (ENat.top_ne_natCast _)
  | coe m => rw [hM] at h; norm_cast at h ⊢; omega
/-- For every `a : FreeAddMagma Unit`, `(a * two)\mathbb{M} < a\mathbb{M}`. -/
theorem principalSubmagma_mul_two_lt (a : FreeAddMagma Unit) :
    principalSubmagma (a * two) < principalSubmagma a := by
  refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ ?_
  · rw [mem_principalSubmagma_iff] at hx ⊢; exact dvd_trans ⟨two, rfl⟩ hx
  · have ha : a ∈ principalSubmagma (a * two) := heq.symm ▸ mem_principalSubmagma_iff.mpr dvd_rfl
    have hlen := length_le_of_dvd (mem_principalSubmagma_iff.mp ha)
    have hpos := length_pos a; rw [length_mul, length_two] at hlen; omega
/-- For any generator `a ∈ minGenSet N`, `(a * two)\mathbb{M} < a\mathbb{M} ≤ N`. -/
theorem principalSubmagma_mul_two_lt_and_le_of_mem_minGenSet
    {N : AddSubsemigroup (FreeAddMagma Unit)} {a : FreeAddMagma Unit} (ha : a ∈ minGenSet N) :
    principalSubmagma (a * two) < principalSubmagma a ∧ principalSubmagma a ≤ N :=
  ⟨principalSubmagma_mul_two_lt a, by
    rw [principalSubmagma_eq_closure, AddSubsemigroup.closure_singleton_le_iff_mem]
    exact minGenSet_subset N ha⟩
/-- Every nonempty submagma `N ≠ ⊥` of `FreeAddMagma Unit` has infinite height (`⊤ : ℕ∞`). -/
theorem height_addSubsemigroup_eq_top_of_ne_bot {N : AddSubsemigroup (FreeAddMagma Unit)}
    (hN : N ≠ ⊥) : Order.height N = ⊤ := by
  let P := {S : AddSubsemigroup (FreeAddMagma Unit) // S ≠ ⊥}
  have : NoMinOrder P := ⟨fun ⟨S, hS⟩ ↦ by
    obtain ⟨a, ha⟩ : (minGenSet S).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hempty ↦
      hS (by rw [← closure_minGenSet S, hempty, AddSubsemigroup.closure_empty])
    obtain ⟨hlt, hle⟩ := principalSubmagma_mul_two_lt_and_le_of_mem_minGenSet ha
    have hne_bot : principalSubmagma (a * two) ≠ ⊥ := fun hbot ↦
      AddSubsemigroup.notMem_bot (hbot ▸ mem_principalSubmagma_iff.mpr dvd_rfl)
    exact ⟨⟨principalSubmagma (a * two), hne_bot⟩, Subtype.mk_lt_mk.mpr (lt_of_lt_of_le hlt hle)⟩⟩
  have hle := Order.height_le_height_apply_of_strictMono
    (Subtype.val : P → AddSubsemigroup (FreeAddMagma Unit)) (fun _ _ h ↦ h) ⟨N, hN⟩
  rw [Order.height_of_noMinOrder] at hle; exact top_unique hle
/-- In `AddSubsemigroup (FreeAddMagma Unit)`, `N` is $k$-minimal iff `N = ⊥ ∧ k = 0`. -/
theorem isKMinimal_addSubsemigroup_iff {N : AddSubsemigroup (FreeAddMagma Unit)} {k : ℕ} :
    Order.IsKMinimal N k ↔ N = ⊥ ∧ k = 0 := by
  rw [Order.isKMinimal_iff]
  by_cases hN : N = ⊥
  · subst hN; simp [eq_comm]
  · simp [height_addSubsemigroup_eq_top_of_ne_bot hN, hN]
/-- The right-comb submagma $\mathscr{N}_2^+$ coincides with $2\mathbb{M}$. -/
theorem rightCombSubmagma_two_eq_principalSubmagma_two :
    rightCombSubmagma 2 = principalSubmagma two := by
  rw [rightCombSubmagma_def, Set.Icc_self, Set.image_singleton, rightComb_two_eq_two,
    principalSubmagma_eq_closure]
/-- `n ↦ rightCombSubmagma n` is strictly increasing on `Set.Ici 2`. -/
theorem rightCombSubmagma_strictMonoOn : StrictMonoOn rightCombSubmagma (Set.Ici 2) := by
  intro m hm n hn hmn; rw [Set.mem_Ici] at hm hn
  refine lt_of_le_of_ne (AddSubsemigroup.closure_mono
    (Set.image_mono (Set.Icc_subset_Icc_right hmn.le))) fun heq ↦ ?_
  have hrk := congrArg submagmaRank heq
  rw [submagmaRank_rightCombSubmagma (by omega), submagmaRank_rightCombSubmagma (by omega),
    Nat.cast_inj] at hrk
  omega

private theorem strictMono_rightCombSubmagma_add_two :
    StrictMono (fun k : ℕ ↦ rightCombSubmagma (k + 2)) := fun i j hij ↦
  rightCombSubmagma_strictMonoOn (show 2 ≤ i + 2 by omega) (show 2 ≤ j + 2 by omega) (by omega)

/-- `AddSubsemigroup (FreeAddMagma Unit)` fails the ascending chain condition
(`¬ WellFoundedGT`). -/
theorem not_wellFoundedGT_addSubsemigroup_unit :
    ¬ WellFoundedGT (AddSubsemigroup (FreeAddMagma Unit)) := by
  intro hwf
  let f : ℕ → AddSubsemigroup (FreeAddMagma Unit) := fun k ↦ rightCombSubmagma (k + 2)
  have hf := strictMono_rightCombSubmagma_add_two
  obtain ⟨_, ⟨⟨k, rfl⟩, hmax⟩⟩ := hwf.exists_maximal (Set.range f) ⟨f 0, 0, rfl⟩
  exact (hf (Nat.lt_succ_self k)).not_ge (hmax ⟨k + 1, rfl⟩ (hf (Nat.lt_succ_self k)).le)
/-- The principal submagma $2\mathbb{M}$ has infinite coheight (`⊤ : ℕ∞`). -/
theorem coheight_principalSubmagma_two_eq_top : Order.coheight (principalSubmagma two) = ⊤ := by
  have hle := Order.coheight_le_coheight_apply_of_strictMono _
    strictMono_rightCombSubmagma_add_two 0
  rw [Order.coheight_nat, rightCombSubmagma_two_eq_principalSubmagma_two] at hle
  exact top_unique hle
/-- The principal submagma $2\mathbb{M}$ is not $k$-maximal for any `k : ℕ`. -/
theorem not_isKMaximal_principalSubmagma_two (k : ℕ) :
    ¬ Order.IsKMaximal (principalSubmagma two) k := by
  rw [Order.isKMaximal_iff, coheight_principalSubmagma_two_eq_top]; exact ENat.top_ne_natCast k

end FreeAddMagma


end Papers.arxiv_2407_17692
