module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "Distribution-Free
   Normal Modal Logics", arXiv:2412.15736 (v1), https://arxiv.org/abs/2412.15736v1, DOI:
   https://doi.org/10.3390/logics3020003. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Implicative Modal Lattices and Canonical Extensions

Algebraic foundations of distribution-free normal modal logics from Chrysafis Hartonas,
*Distribution-Free Normal Modal Logics* (`arXiv:2412.15736v1`).

## Main definitions and results

* `SortSign`, `DistType`, `SimilarityType`: order polarities (`1`, `∂`), distribution types, and
  similarity types of normal lattice expansions.
* `IsNormalLatticeOp`, `IsCompleteNormalOp`, `NormalLatticeExpansion`: normal and completely
  additive lattice operators with coordinatewise and joint monotonicity.
* `ImplicativeLattice`, `SatisfiesHeyting`, `ImplicativeModalLattice`, `ModalOp`, `modalSimType`:
  implicative bounded lattices, equivalence with `HeytingAlgebra`, and implicative modal lattices
  as normal lattice expansions.
* `SatisfiesK`, `SatisfiesD`, `SatisfiesTBox`, `SatisfiesTDia`, `SatisfiesB`, `SatisfiesS4Box`,
  `SatisfiesS4Dia`, `SatisfiesS5`, and the Galois-connection characterization of `(B)`.
* `BoundedLatticeEmb`, `ClosedElems`, `OpenElems`, `IsCanonicalExtension`, unary and general
  `n`-ary `σ`/`π`-extensions, and `IsNLECanonicalExtension`.
* `DiamondM3`: five-element non-distributive diamond lattice witnessing an implicative modal
  lattice validating `K`, `D`, `T`, `B`, `S4`, and `S5`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

/-! ### Sort signs and distribution types -/

/-- Polarity sign indicating either the lattice `L` (`one`) or its order dual `Lᵒᵈ` (`dual`). -/
inductive SortSign : Type
  | one
  | dual
  deriving DecidableEq, Repr

/-- Flip a polarity sign between `one` and `dual`. -/
@[expose] def SortSign.flip : SortSign → SortSign
  | .one => .dual
  | .dual => .one

@[simp] theorem SortSign.flip_one : SortSign.flip .one = .dual := rfl
@[simp] theorem SortSign.flip_dual : SortSign.flip .dual = .one := rfl
@[simp] theorem SortSign.flip_flip (s : SortSign) : s.flip.flip = s := by cases s <;> rfl
theorem SortSign.flip_involutive : Function.Involutive SortSign.flip := SortSign.flip_flip

/-- Signed order relation on `L`: `a ≤ b` for `one` and `b ≤ a` for `dual`. -/
@[expose] def SortSign.le {L : Type*} [LE L] : SortSign → L → L → Prop
  | .one, a, b => a ≤ b
  | .dual, a, b => b ≤ a

@[simp] theorem SortSign.le_one {L : Type*} [LE L] (a b : L) :
    SortSign.one.le a b ↔ a ≤ b := Iff.rfl
@[simp] theorem SortSign.le_dual {L : Type*} [LE L] (a b : L) :
    SortSign.dual.le a b ↔ b ≤ a := Iff.rfl
@[simp] theorem SortSign.le_refl {L : Type*} [Preorder L] (s : SortSign) (a : L) :
    s.le a a := by cases s <;> exact _root_.le_rfl
@[simp] theorem SortSign.le_flip {L : Type*} [LE L] (s : SortSign) (a b : L) :
    s.flip.le a b ↔ s.le b a := by cases s <;> rfl

theorem SortSign.le_trans {L : Type*} [Preorder L] {s : SortSign} {a b c : L}
    (hab : s.le a b) (hbc : s.le b c) : s.le a c := by
  cases s <;> [exact _root_.le_trans hab hbc; exact _root_.le_trans hbc hab]

theorem SortSign.le_antisymm {L : Type*} [PartialOrder L] {s : SortSign} {a b : L}
    (hab : s.le a b) (hba : s.le b a) : a = b := by
  cases s <;> [exact _root_.le_antisymm hab hba; exact _root_.le_antisymm hba hab]

/-- Signed binary join on a lattice: `a ⊔ b` for `one` and `a ⊓ b` for `dual`. -/
@[expose] def SortSign.join {L : Type*} [Lattice L] : SortSign → L → L → L
  | .one, a, b => a ⊔ b
  | .dual, a, b => a ⊓ b

section SortSignLattice
variable {L : Type*} [Lattice L]

@[simp] theorem SortSign.join_one (a b : L) : SortSign.one.join a b = a ⊔ b := rfl
@[simp] theorem SortSign.join_dual (a b : L) : SortSign.dual.join a b = a ⊓ b := rfl
@[simp] theorem SortSign.le_join_left (s : SortSign) (a b : L) : s.le a (s.join a b) := by
  cases s <;> [exact le_sup_left; exact inf_le_left]
@[simp] theorem SortSign.le_join_right (s : SortSign) (a b : L) : s.le b (s.join a b) := by
  cases s <;> [exact le_sup_right; exact inf_le_right]
theorem SortSign.join_le {s : SortSign} {a b c : L} (ha : s.le a c) (hb : s.le b c) :
    s.le (s.join a b) c := by cases s <;> [exact sup_le ha hb; exact le_inf ha hb]
@[simp] theorem SortSign.join_le_iff (s : SortSign) (a b c : L) :
    s.le (s.join a b) c ↔ s.le a c ∧ s.le b c := by
  cases s <;> [exact sup_le_iff; exact le_inf_iff]
@[simp] theorem SortSign.join_eq_right_iff (s : SortSign) (a b : L) :
    s.join a b = b ↔ s.le a b := by cases s <;> [exact sup_eq_right; exact inf_eq_right]
@[simp] theorem SortSign.join_eq_left_iff (s : SortSign) (a b : L) :
    s.join a b = a ↔ s.le b a := by cases s <;> [exact sup_eq_left; exact inf_eq_left]
@[simp] theorem SortSign.join_idem (s : SortSign) (a : L) : s.join a a = a := by
  cases s <;> [exact sup_idem a; exact inf_idem a]
theorem SortSign.join_comm (s : SortSign) (a b : L) : s.join a b = s.join b a := by
  cases s <;> [exact sup_comm a b; exact inf_comm a b]
theorem SortSign.join_assoc (s : SortSign) (a b c : L) :
    s.join (s.join a b) c = s.join a (s.join b c) := by
  cases s <;> [exact sup_assoc a b c; exact inf_assoc a b c]

end SortSignLattice

/-- Signed bottom element on a bounded order: `⊥` for `one` and `⊤` for `dual`. -/
@[expose] def SortSign.zero {L : Type*} [LE L] [BoundedOrder L] : SortSign → L
  | .one => ⊥
  | .dual => ⊤

@[simp] theorem SortSign.zero_one {L : Type*} [LE L] [BoundedOrder L] :
    (SortSign.one.zero : L) = ⊥ := rfl
@[simp] theorem SortSign.zero_dual {L : Type*} [LE L] [BoundedOrder L] :
    (SortSign.dual.zero : L) = ⊤ := rfl
@[simp] theorem SortSign.zero_le {L : Type*} [LE L] [BoundedOrder L] (s : SortSign) (a : L) :
    s.le s.zero a := by cases s <;> [exact bot_le; exact le_top]
@[simp] theorem SortSign.join_zero_left {L : Type*} [Lattice L] [BoundedOrder L]
    (s : SortSign) (a : L) : s.join s.zero a = a := by
  cases s <;> [exact bot_sup_eq a; exact top_inf_eq a]
@[simp] theorem SortSign.join_zero_right {L : Type*} [Lattice L] [BoundedOrder L]
    (s : SortSign) (a : L) : s.join a s.zero = a := by
  cases s <;> [exact sup_bot_eq a; exact inf_top_eq a]

/-- Signed set-level join in a complete lattice: `sSup` for `one` and `sInf` for `dual`. -/
@[expose] def SortSign.sJoin {L : Type*} [CompleteLattice L] : SortSign → Set L → L
  | .one, S => sSup S
  | .dual, S => sInf S

/-- Signed indexed join in a complete lattice: `iSup` for `one` and `iInf` for `dual`. -/
@[expose] def SortSign.iJoin {L : Type*} {ι : Sort*} [CompleteLattice L] :
    SortSign → (ι → L) → L
  | .one, g => ⨆ i, g i
  | .dual, g => ⨅ i, g i

section SortSignComplete
variable {L : Type*} [CompleteLattice L]

@[simp] theorem SortSign.sJoin_one (S : Set L) : SortSign.one.sJoin S = sSup S := rfl
@[simp] theorem SortSign.sJoin_dual (S : Set L) : SortSign.dual.sJoin S = sInf S := rfl
@[simp] theorem SortSign.sJoin_empty (s : SortSign) : s.sJoin (∅ : Set L) = s.zero := by
  cases s <;> [exact sSup_empty; exact sInf_empty]
@[simp] theorem SortSign.sJoin_pair (s : SortSign) (a b : L) :
    s.sJoin {a, b} = s.join a b := by cases s <;> [exact sSup_pair; exact sInf_pair]
theorem SortSign.le_sJoin (s : SortSign) {S : Set L} {a : L} (ha : a ∈ S) :
    s.le a (s.sJoin S) := by cases s <;> [exact le_sSup ha; exact sInf_le ha]
theorem SortSign.sJoin_le (s : SortSign) {S : Set L} {b : L} (hb : ∀ a ∈ S, s.le a b) :
    s.le (s.sJoin S) b := by cases s <;> [exact sSup_le hb; exact le_sInf hb]
@[simp] theorem SortSign.sJoin_le_iff (s : SortSign) (S : Set L) (b : L) :
    s.le (s.sJoin S) b ↔ ∀ a ∈ S, s.le a b := by
  cases s <;> [exact sSup_le_iff; exact le_sInf_iff]
@[simp] theorem SortSign.iJoin_one {ι : Sort*} (g : ι → L) :
    SortSign.one.iJoin g = ⨆ i, g i := rfl
@[simp] theorem SortSign.iJoin_dual {ι : Sort*} (g : ι → L) :
    SortSign.dual.iJoin g = ⨅ i, g i := rfl
theorem SortSign.iJoin_eq_sJoin_range {ι : Sort*} (s : SortSign) (g : ι → L) :
    s.iJoin g = s.sJoin (Set.range g) := by
  cases s <;> [exact sSup_range.symm; exact sInf_range.symm]
theorem SortSign.le_iJoin {ι : Sort*} (s : SortSign) (g : ι → L) (i : ι) :
    s.le (g i) (s.iJoin g) := by cases s <;> [exact le_iSup g i; exact iInf_le g i]
theorem SortSign.iJoin_le {ι : Sort*} (s : SortSign) {g : ι → L} {b : L}
    (hb : ∀ i, s.le (g i) b) : s.le (s.iJoin g) b := by
  cases s <;> [exact iSup_le hb; exact le_iInf hb]
@[simp] theorem SortSign.iJoin_le_iff {ι : Sort*} (s : SortSign) (g : ι → L) (b : L) :
    s.le (s.iJoin g) b ↔ ∀ i, s.le (g i) b := by
  cases s <;> [exact iSup_le_iff; exact le_iInf_iff]

end SortSignComplete

/-- Distribution type `(j₁, …, jₙ; jₙ₊₁)` of an `n`-ary normal lattice operator. -/
structure DistType where
  /-- Arity `n` of the operator. -/
  arity : ℕ
  /-- Input polarity signs `j₁, …, jₙ`. -/
  input : Fin arity → SortSign
  /-- Output polarity sign `jₙ₊₁`. -/
  output : SortSign

/-- A similarity type assigns a distribution type to each operator index `j ∈ J`. -/
abbrev SimilarityType (J : Type*) := J → DistType

/-! ### Normal lattice operators and expansions -/

/-- A function `f : Lⁿ → L` is a normal lattice operator of distribution type `d` if it
distributes over finite joins (including the empty join) in each coordinate with respect to
the signed lattice orders. -/
structure IsNormalLatticeOp {L : Type*} [Lattice L] [BoundedOrder L]
    (d : DistType) (f : (Fin d.arity → L) → L) : Prop where
  /-- Binary additivity in each coordinate. -/
  map_join : ∀ (k : Fin d.arity) (v : Fin d.arity → L) (a b : L),
    f (Function.update v k ((d.input k).join a b)) =
      d.output.join (f (Function.update v k a)) (f (Function.update v k b))
  /-- Normality (preservation of the signed bottom) in each coordinate. -/
  map_zero : ∀ (k : Fin d.arity) (v : Fin d.arity → L),
    f (Function.update v k (d.input k).zero) = d.output.zero

/-- A normal lattice operator is monotone in each coordinate with respect to its signed orders. -/
theorem IsNormalLatticeOp.mono_coord {L : Type*} [Lattice L] [BoundedOrder L]
    {d : DistType} {f : (Fin d.arity → L) → L} (hf : IsNormalLatticeOp d f)
    (k : Fin d.arity) (v : Fin d.arity → L) {a b : L} (hab : (d.input k).le a b) :
    d.output.le (f (Function.update v k a)) (f (Function.update v k b)) := by
  rw [← SortSign.join_eq_right_iff, ← hf.map_join k v a b,
    (SortSign.join_eq_right_iff (d.input k) a b).mpr hab]

/-- A normal lattice operator is jointly monotone in all coordinates with respect to its
distribution type. -/
theorem IsNormalLatticeOp.mono {L : Type*} [Lattice L] [BoundedOrder L]
    {d : DistType} {f : (Fin d.arity → L) → L} (hf : IsNormalLatticeOp d f)
    {v w : Fin d.arity → L} (h : ∀ k : Fin d.arity, (d.input k).le (v k) (w k)) :
    d.output.le (f v) (f w) := by
  let u : ℕ → Fin d.arity → L := fun m k => if k.1 < m then w k else v k
  have hstep : ∀ m ≤ d.arity, d.output.le (f (u 0)) (f (u m)) := by
    intro m hm
    induction m with
    | zero => exact SortSign.le_refl d.output _
    | succ m ih =>
      have hm' : m < d.arity := Nat.lt_of_succ_le hm
      let k₀ : Fin d.arity := ⟨m, hm'⟩
      have hu_m : Function.update (u m) k₀ (v k₀) = u m := by
        ext k; by_cases hk : k = k₀
        · subst hk; simp [u, k₀]
        · simp [Function.update, hk]
      have hu_succ : Function.update (u m) k₀ (w k₀) = u (m + 1) := by
        ext k; by_cases hk : k = k₀
        · subst hk; simp [u, k₀]
        · have hne : k.1 ≠ m := fun hkm => hk (Fin.ext hkm)
          have hlt : k.1 < m + 1 ↔ k.1 < m := by omega
          simp [Function.update, hk, u, hlt]
      have hcoord := hf.mono_coord k₀ (u m) (h k₀)
      rw [hu_m, hu_succ] at hcoord
      exact SortSign.le_trans (ih (Nat.le_of_lt hm')) hcoord
  have h0 : u 0 = v := by ext k; simp [u]
  have hn : u d.arity = w := by ext k; simp [u, k.isLt]
  simpa [h0, hn] using hstep d.arity le_rfl

/-- A normal lattice expansion of similarity type `τ` on a bounded lattice `L`. -/
class NormalLatticeExpansion {J : Type*} (τ : SimilarityType J) (L : Type*)
    [Lattice L] [BoundedOrder L] where
  /-- Interpretation of each operation symbol `j ∈ J`. -/
  op : ∀ j : J, (Fin (τ j).arity → L) → L
  /-- Each operation is a normal lattice operator of its prescribed distribution type. -/
  isNormal : ∀ j : J, IsNormalLatticeOp (τ j) (op j)

/-- A completely additive (complete normal) operator on a complete lattice preserves arbitrary
signed joins in each coordinate. -/
structure IsCompleteNormalOp {L : Type*} [CompleteLattice L]
    (d : DistType) (f : (Fin d.arity → L) → L) : Prop where
  /-- Preservation of arbitrary signed joins in each coordinate. -/
  map_sJoin : ∀ (k : Fin d.arity) (v : Fin d.arity → L) (S : Set L),
    f (Function.update v k ((d.input k).sJoin S)) =
      d.output.sJoin ((fun a => f (Function.update v k a)) '' S)

/-- A complete normal operator preserves arbitrary indexed signed joins in each coordinate. -/
theorem IsCompleteNormalOp.map_iJoin {L : Type*} {ι : Sort*} [CompleteLattice L]
    {d : DistType} {f : (Fin d.arity → L) → L} (hf : IsCompleteNormalOp d f)
    (k : Fin d.arity) (v : Fin d.arity → L) (g : ι → L) :
    f (Function.update v k ((d.input k).iJoin g)) =
      d.output.iJoin (fun i => f (Function.update v k (g i))) := by
  rw [SortSign.iJoin_eq_sJoin_range, hf.map_sJoin, SortSign.iJoin_eq_sJoin_range]
  congr 1; ext y; simp

/-- Every complete normal operator is a normal lattice operator. -/
theorem IsCompleteNormalOp.toIsNormalLatticeOp {L : Type*} [CompleteLattice L]
    {d : DistType} {f : (Fin d.arity → L) → L} (hf : IsCompleteNormalOp d f) :
    IsNormalLatticeOp d f where
  map_join k v a b := by simpa [Set.image_pair] using hf.map_sJoin k v {a, b}
  map_zero k v := by simpa using hf.map_sJoin k v ∅

/-! ### Implicative lattices, Heyting equivalence, and implicative modal lattices -/

/-- An implicative lattice is a bounded lattice equipped with a binary implication operation
of distribution type `(1, ∂; ∂)`. -/
class ImplicativeLattice (L : Type*) [Lattice L] [BoundedOrder L] where
  /-- Binary implication operation `a → b`. -/
  imp : L → L → L
  /-- Left co-distribution over joins: `(a ⊔ b) → c = (a → c) ⊓ (b → c)`. -/
  imp_sup_left (a b c : L) : imp (a ⊔ b) c = imp a c ⊓ imp b c
  /-- Right distribution over meets: `a → (b ⊓ c) = (a → b) ⊓ (a → c)`. -/
  imp_inf_right (a b c : L) : imp a (b ⊓ c) = imp a b ⊓ imp a c
  /-- Left normality: `⊥ → a = ⊤`. -/
  bot_imp (a : L) : imp ⊥ a = ⊤
  /-- Right normality: `a → ⊤ = ⊤`. -/
  imp_top (a : L) : imp a ⊤ = ⊤

attribute [simp] ImplicativeLattice.bot_imp ImplicativeLattice.imp_top

section Implicative
variable {L : Type*} [Lattice L] [BoundedOrder L] [ImplicativeLattice L]
open ImplicativeLattice

theorem ImplicativeLattice.imp_anti_left {a b : L} (hab : a ≤ b) (c : L) :
    imp b c ≤ imp a c := by
  have h : imp b c = imp a c ⊓ imp b c := by rw [← imp_sup_left, sup_eq_right.mpr hab]
  exact h ▸ inf_le_left

theorem ImplicativeLattice.imp_mono_right (a : L) {b c : L} (hbc : b ≤ c) :
    imp a b ≤ imp a c := by
  have h : imp a b = imp a b ⊓ imp a c := by rw [← imp_inf_right, inf_eq_left.mpr hbc]
  exact h ▸ inf_le_right

theorem ImplicativeLattice.imp_mono {a₁ a₂ b₁ b₂ : L} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    imp a₁ b₁ ≤ imp a₂ b₂ :=
  le_trans (imp_anti_left ha b₁) (imp_mono_right a₂ hb)

end Implicative

/-- The Heyting axioms `(H1)` and `(H2)` on an implicative lattice. -/
def SatisfiesHeyting (L : Type*) [Lattice L] [BoundedOrder L] [ImplicativeLattice L] : Prop :=
  (∀ a b : L, a ⊓ ImplicativeLattice.imp a b ≤ b) ∧
    (∀ a b : L, b ≤ ImplicativeLattice.imp a (a ⊓ b))

@[simp] theorem satisfiesHeyting_iff (L : Type*) [Lattice L] [BoundedOrder L]
    [ImplicativeLattice L] :
    SatisfiesHeyting L ↔
      (∀ a b : L, a ⊓ ImplicativeLattice.imp a b ≤ b) ∧
        (∀ a b : L, b ≤ ImplicativeLattice.imp a (a ⊓ b)) := Iff.rfl

/-- An implicative lattice satisfies the Heyting axioms if and only if its implication is right
adjoint to meet. -/
theorem satisfiesHeyting_iff_adj (L : Type*) [Lattice L] [BoundedOrder L]
    [ImplicativeLattice L] :
    SatisfiesHeyting L ↔ ∀ a b c : L, a ⊓ c ≤ b ↔ c ≤ ImplicativeLattice.imp a b := by
  constructor
  · rintro ⟨h1, h2⟩ a b c
    exact ⟨fun hac => le_trans (h2 a c) (ImplicativeLattice.imp_mono_right a hac),
      fun hc => le_trans (inf_le_inf_left a hc) (h1 a b)⟩
  · intro hadj
    exact ⟨fun a b => (hadj a b _).mpr le_rfl, fun a b => (hadj a (a ⊓ b) b).mp le_rfl⟩

/-- Construct a `HeytingAlgebra` structure from an implicative lattice satisfying the Heyting
axioms. -/
@[expose, instance_reducible] def ImplicativeLattice.toHeytingAlgebra {L : Type*} [Lattice L]
    [BoundedOrder L] [ImplicativeLattice L] (h : SatisfiesHeyting L) : HeytingAlgebra L where
  himp := ImplicativeLattice.imp
  compl a := ImplicativeLattice.imp a ⊥
  le_himp_iff a b c := by
    rw [inf_comm]; exact ((satisfiesHeyting_iff_adj L).mp h b c a).symm
  himp_bot _ := rfl

@[simp] theorem ImplicativeLattice.toHeytingAlgebra_himp {L : Type*} [Lattice L]
    [BoundedOrder L] [ImplicativeLattice L] (h : SatisfiesHeyting L) (a b : L) :
    @HImp.himp L (ImplicativeLattice.toHeytingAlgebra h).toHImp a b =
      ImplicativeLattice.imp a b := rfl

@[simp] theorem ImplicativeLattice.toHeytingAlgebra_compl {L : Type*} [Lattice L]
    [BoundedOrder L] [ImplicativeLattice L] (h : SatisfiesHeyting L) (a : L) :
    @Compl.compl L (ImplicativeLattice.toHeytingAlgebra h).toCompl a =
      ImplicativeLattice.imp a ⊥ := rfl

/-- Construct an `ImplicativeLattice` structure from any `HeytingAlgebra`. -/
@[expose, instance_reducible] def heytingToImplicativeLattice (L : Type*) [HeytingAlgebra L] :
    ImplicativeLattice L where
  imp a b := a ⇨ b
  imp_sup_left := sup_himp_distrib
  imp_inf_right := himp_inf_distrib
  bot_imp _ := himp_eq_top_iff.mpr bot_le
  imp_top _ := himp_top

@[simp] theorem heytingToImplicativeLattice_imp {L : Type*} [HeytingAlgebra L] (a b : L) :
    (heytingToImplicativeLattice L).imp a b = a ⇨ b := rfl

/-- Every Heyting algebra, viewed as an implicative lattice, satisfies `SatisfiesHeyting`. -/
theorem heytingToImplicativeLattice_satisfiesHeyting (L : Type*) [HeytingAlgebra L] :
    @SatisfiesHeyting L _ _ (heytingToImplicativeLattice L) := by
  let _ : ImplicativeLattice L := heytingToImplicativeLattice L
  rw [satisfiesHeyting_iff_adj]
  intro a b c; rw [inf_comm]; exact le_himp_iff.symm

/-- An implicative modal lattice is an implicative lattice equipped with normal box and diamond
operators. -/
class ImplicativeModalLattice (L : Type*) [Lattice L] [BoundedOrder L]
    extends ImplicativeLattice L where
  /-- Normal necessity operator `□`. -/
  box : L → L
  /-- Normal possibility operator `◇`. -/
  dia : L → L
  /-- Multiplicativity of box: `□(a ⊓ b) = □a ⊓ □b`. -/
  box_inf (a b : L) : box (a ⊓ b) = box a ⊓ box b
  /-- Normality of box: `□⊤ = ⊤`. -/
  box_top : box ⊤ = ⊤
  /-- Additivity of diamond: `◇(a ⊔ b) = ◇a ⊔ ◇b`. -/
  dia_sup (a b : L) : dia (a ⊔ b) = dia a ⊔ dia b
  /-- Normality of diamond: `◇⊥ = ⊥`. -/
  dia_bot : dia ⊥ = ⊥

attribute [simp] ImplicativeModalLattice.box_top ImplicativeModalLattice.dia_bot

theorem ImplicativeModalLattice.box_mono {L : Type*} [Lattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] {a b : L} (hab : a ≤ b) : box a ≤ box b := by
  have h : box a = box a ⊓ box b := by rw [← box_inf, inf_eq_left.mpr hab]
  exact h ▸ inf_le_right

theorem ImplicativeModalLattice.dia_mono {L : Type*} [Lattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] {a b : L} (hab : a ≤ b) : dia a ≤ dia b := by
  have h : dia b = dia a ⊔ dia b := by rw [← dia_sup, sup_eq_right.mpr hab]
  exact h ▸ le_sup_left

/-- Operator symbols of the implicative modal similarity type. -/
inductive ModalOp : Type
  | dia
  | box
  | imp
  deriving DecidableEq, Repr

/-- Similarity type of implicative modal lattices: `◇ : (1; 1)`, `□ : (∂; ∂)`,
and `→ : (1, ∂; ∂)`. -/
abbrev modalSimType : SimilarityType ModalOp
  | .dia => ⟨1, fun _ => .one, .one⟩
  | .box => ⟨1, fun _ => .dual, .dual⟩
  | .imp => ⟨2, fun i => if i.1 = 0 then .one else .dual, .dual⟩

/-- View an implicative modal lattice as a normal lattice expansion of similarity type
`modalSimType`. -/
@[expose, instance_reducible] def ImplicativeModalLattice.toNLE (L : Type*) [Lattice L]
    [BoundedOrder L] [ImplicativeModalLattice L] : NormalLatticeExpansion modalSimType L where
  op
    | .dia => fun v => dia (v 0)
    | .box => fun v => box (v 0)
    | .imp => fun v => ImplicativeLattice.imp (v 0) (v 1)
  isNormal
    | .dia =>
      { map_join := fun k _ a b => by
          have hk : k = 0 := Subsingleton.elim k 0; subst hk; simpa using dia_sup a b
        map_zero := fun k _ => by have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp }
    | .box =>
      { map_join := fun k _ a b => by
          have hk : k = 0 := Subsingleton.elim k 0; subst hk; simpa using box_inf a b
        map_zero := fun k _ => by have hk : k = 0 := Subsingleton.elim k 0; subst hk; simp }
    | .imp =>
      { map_join := fun k v a b => by
          match k with
          | ⟨0, _⟩ => simpa using ImplicativeLattice.imp_sup_left a b (v 1)
          | ⟨1, _⟩ => simpa using ImplicativeLattice.imp_inf_right (v 0) a b
        map_zero := fun k _ => by match k with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp }

@[simp] theorem ImplicativeModalLattice.toNLE_op_dia {L : Type*} [Lattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] (v : Fin 1 → L) :
    (ImplicativeModalLattice.toNLE L).op .dia v = dia (v 0) := rfl

@[simp] theorem ImplicativeModalLattice.toNLE_op_box {L : Type*} [Lattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] (v : Fin 1 → L) :
    (ImplicativeModalLattice.toNLE L).op .box v = box (v 0) := rfl

@[simp] theorem ImplicativeModalLattice.toNLE_op_imp {L : Type*} [Lattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] (v : Fin 2 → L) :
    (ImplicativeModalLattice.toNLE L).op .imp v = ImplicativeLattice.imp (v 0) (v 1) := rfl

private theorem update_fin1 {α : Type*} (a x : α) :
    Function.update (fun _ : Fin 1 => a) 0 x = fun _ => x := by
  ext i; rw [Subsingleton.elim i 0]; rfl

private theorem update_fin2_zero {α : Type*} (a b x : α) :
    Function.update (fun i : Fin 2 => if i = 0 then a else b) 0 x =
      fun i => if i = 0 then x else b := by
  ext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

private theorem update_fin2_one {α : Type*} (a b x : α) :
    Function.update (fun i : Fin 2 => if i = 0 then a else b) 1 x =
      fun i => if i = 0 then a else x := by
  ext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Construct an `ImplicativeModalLattice` from any normal lattice expansion of similarity type
`modalSimType`. -/
@[expose, instance_reducible] def NormalLatticeExpansion.toImplicativeModalLattice (L : Type*)
    [Lattice L] [BoundedOrder L] [NormalLatticeExpansion modalSimType L] :
    ImplicativeModalLattice L where
  imp a b := op (τ := modalSimType) .imp (fun i => if i = 0 then a else b)
  imp_sup_left a b c := by
    simpa [update_fin2_zero] using (isNormal (τ := modalSimType) (L := L) .imp).map_join
      0 (fun i => if i = 0 then a else c) a b
  imp_inf_right a b c := by
    simpa [update_fin2_one] using (isNormal (τ := modalSimType) (L := L) .imp).map_join
      1 (fun i => if i = 0 then a else b) b c
  bot_imp a := by
    simpa [update_fin2_zero] using (isNormal (τ := modalSimType) (L := L) .imp).map_zero
      0 (fun i => if i = 0 then ⊥ else a)
  imp_top a := by
    simpa [update_fin2_one] using (isNormal (τ := modalSimType) (L := L) .imp).map_zero
      1 (fun i => if i = 0 then a else ⊤)
  box a := op (τ := modalSimType) .box (fun _ => a)
  dia a := op (τ := modalSimType) .dia (fun _ => a)
  box_inf a b := by
    simpa [update_fin1] using
      (isNormal (τ := modalSimType) (L := L) .box).map_join 0 (fun _ => a) a b
  box_top := by
    simpa [update_fin1] using (isNormal (τ := modalSimType) (L := L) .box).map_zero 0 (fun _ => ⊤)
  dia_sup a b := by
    simpa [update_fin1] using
      (isNormal (τ := modalSimType) (L := L) .dia).map_join 0 (fun _ => a) a b
  dia_bot := by
    simpa [update_fin1] using (isNormal (τ := modalSimType) (L := L) .dia).map_zero 0 (fun _ => ⊥)

@[simp] theorem NormalLatticeExpansion.toImplicativeModalLattice_imp {L : Type*} [Lattice L]
    [BoundedOrder L] [NormalLatticeExpansion modalSimType L] (a b : L) :
    (NormalLatticeExpansion.toImplicativeModalLattice L).imp a b =
      op (τ := modalSimType) .imp (fun i => if i = 0 then a else b) := rfl

@[simp] theorem NormalLatticeExpansion.toImplicativeModalLattice_box {L : Type*} [Lattice L]
    [BoundedOrder L] [NormalLatticeExpansion modalSimType L] (a : L) :
    (NormalLatticeExpansion.toImplicativeModalLattice L).box a =
      op (τ := modalSimType) .box (fun _ => a) := rfl

@[simp] theorem NormalLatticeExpansion.toImplicativeModalLattice_dia {L : Type*} [Lattice L]
    [BoundedOrder L] [NormalLatticeExpansion modalSimType L] (a : L) :
    (NormalLatticeExpansion.toImplicativeModalLattice L).dia a =
      op (τ := modalSimType) .dia (fun _ => a) := rfl

/-! ### Algebraic modal axioms -/

section ModalAxioms
variable (L : Type*) [Lattice L] [BoundedOrder L] [ImplicativeModalLattice L]
open ImplicativeLattice ImplicativeModalLattice

/-- Algebraic modal axiom `(K)`: `□(a → b) ≤ □a → □b`. -/
def SatisfiesK : Prop := ∀ a b : L, box (imp a b) ≤ imp (box a) (box b)
@[simp] theorem satisfiesK_iff :
    SatisfiesK L ↔ ∀ a b : L, box (imp a b) ≤ imp (box a) (box b) := Iff.rfl

/-- Algebraic modal axiom `(D)`: `□a ≤ ◇a`. -/
def SatisfiesD : Prop := ∀ a : L, box a ≤ dia a
@[simp] theorem satisfiesD_iff : SatisfiesD L ↔ ∀ a : L, box a ≤ dia a := Iff.rfl

/-- Algebraic modal axiom `(T□)`: `□a ≤ a`. -/
def SatisfiesTBox : Prop := ∀ a : L, box a ≤ a
@[simp] theorem satisfiesTBox_iff : SatisfiesTBox L ↔ ∀ a : L, box a ≤ a := Iff.rfl

/-- Algebraic modal axiom `(T◇)`: `a ≤ ◇a`. -/
def SatisfiesTDia : Prop := ∀ a : L, a ≤ dia a
@[simp] theorem satisfiesTDia_iff : SatisfiesTDia L ↔ ∀ a : L, a ≤ dia a := Iff.rfl

/-- Algebraic modal axiom `(B)`: `a ≤ □◇a` and `◇□a ≤ a`. -/
def SatisfiesB : Prop := (∀ a : L, a ≤ box (dia a)) ∧ (∀ a : L, dia (box a) ≤ a)
@[simp] theorem satisfiesB_iff :
    SatisfiesB L ↔ (∀ a : L, a ≤ box (dia a)) ∧ (∀ a : L, dia (box a) ≤ a) := Iff.rfl

/-- Algebraic modal axiom `(S4□)`: `□a ≤ □□a`. -/
def SatisfiesS4Box : Prop := ∀ a : L, box a ≤ box (box a)
@[simp] theorem satisfiesS4Box_iff : SatisfiesS4Box L ↔ ∀ a : L, box a ≤ box (box a) := Iff.rfl

/-- Algebraic modal axiom `(S4◇)`: `◇◇a ≤ ◇a`. -/
def SatisfiesS4Dia : Prop := ∀ a : L, dia (dia a) ≤ dia a
@[simp] theorem satisfiesS4Dia_iff : SatisfiesS4Dia L ↔ ∀ a : L, dia (dia a) ≤ dia a := Iff.rfl

/-- Algebraic modal axiom `(S5)`: `◇a ≤ □◇a` and `◇□a ≤ □a`. -/
def SatisfiesS5 : Prop := (∀ a : L, dia a ≤ box (dia a)) ∧ (∀ a : L, dia (box a) ≤ box a)
@[simp] theorem satisfiesS5_iff :
    SatisfiesS5 L ↔ (∀ a : L, dia a ≤ box (dia a)) ∧ (∀ a : L, dia (box a) ≤ box a) := Iff.rfl

/-- Axiom `(B)` holds if and only if diamond and box form a Galois connection. -/
theorem satisfiesB_iff_galoisConnection :
    SatisfiesB L ↔ GaloisConnection (dia (L := L)) (box (L := L)) := by
  constructor
  · rintro ⟨h1, h2⟩ a b
    exact ⟨fun h => le_trans (h1 a) (box_mono h), fun h => le_trans (dia_mono h) (h2 b)⟩
  · intro hgc
    exact ⟨fun a => (hgc a (dia a)).mp le_rfl, fun a => (hgc (box a) a).mpr le_rfl⟩

/-- Axioms `(T□)` and `(T◇)` together imply `(D)`. -/
theorem satisfiesD_of_tBox_tDia (hB : SatisfiesTBox L) (hD : SatisfiesTDia L) :
    SatisfiesD L := fun a => le_trans (hB a) (hD a)

end ModalAxioms

/-! ### Canonical extensions and `σ`/`π`-extensions -/

/-- A bounded lattice embedding is an order embedding preserving `⊔`, `⊓`, `⊥`, and `⊤`. -/
structure BoundedLatticeEmb (L C : Type*) [Lattice L] [BoundedOrder L]
    [Lattice C] [BoundedOrder C] extends L ↪o C where
  /-- Preservation of binary joins. -/
  map_sup' : ∀ a b : L, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of binary meets. -/
  map_inf' : ∀ a b : L, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of bottom. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of top. -/
  map_top' : toFun ⊤ = ⊤

section BoundedLatticeEmbAPI
variable {L C : Type*} [Lattice L] [BoundedOrder L] [Lattice C] [BoundedOrder C]

instance : CoeFun (BoundedLatticeEmb L C) (fun _ => L → C) where
  coe α := α.toRelEmbedding

/-- Underlying order embedding `L ↪o C`. -/
abbrev BoundedLatticeEmb.toOrderEmbedding (α : BoundedLatticeEmb L C) : L ↪o C :=
  α.toRelEmbedding

@[simp] theorem BoundedLatticeEmb.map_sup (α : BoundedLatticeEmb L C) (a b : L) :
    α (a ⊔ b) = α a ⊔ α b := α.map_sup' a b
@[simp] theorem BoundedLatticeEmb.map_inf (α : BoundedLatticeEmb L C) (a b : L) :
    α (a ⊓ b) = α a ⊓ α b := α.map_inf' a b
@[simp] theorem BoundedLatticeEmb.map_bot (α : BoundedLatticeEmb L C) : α ⊥ = ⊥ := α.map_bot'
@[simp] theorem BoundedLatticeEmb.map_top (α : BoundedLatticeEmb L C) : α ⊤ = ⊤ := α.map_top'
theorem BoundedLatticeEmb.le_iff_le (α : BoundedLatticeEmb L C) (a b : L) :
    α a ≤ α b ↔ a ≤ b := α.toRelEmbedding.map_rel_iff
theorem BoundedLatticeEmb.eq_iff_eq (α : BoundedLatticeEmb L C) (a b : L) :
    α a = α b ↔ a = b := α.toRelEmbedding.injective.eq_iff
@[simp] theorem BoundedLatticeEmb.signed_le_iff (α : BoundedLatticeEmb L C)
    (s : SortSign) (a b : L) : s.le (α a) (α b) ↔ s.le a b := by
  cases s <;> exact α.le_iff_le _ _
@[simp] theorem BoundedLatticeEmb.map_join (α : BoundedLatticeEmb L C)
    (s : SortSign) (a b : L) : α (s.join a b) = s.join (α a) (α b) := by
  cases s <;> [exact α.map_sup a b; exact α.map_inf a b]
@[simp] theorem BoundedLatticeEmb.map_zero (α : BoundedLatticeEmb L C) (s : SortSign) :
    α s.zero = s.zero := by cases s <;> [exact α.map_bot; exact α.map_top]

theorem BoundedLatticeEmb.injective (α : BoundedLatticeEmb L C) : Function.Injective α :=
  α.toRelEmbedding.injective

theorem BoundedLatticeEmb.monotone (α : BoundedLatticeEmb L C) : Monotone α :=
  fun _ _ h => (α.le_iff_le _ _).mpr h

@[ext] theorem BoundedLatticeEmb.ext {α β : BoundedLatticeEmb L C}
    (h : ∀ a : L, α a = β a) : α = β := by
  cases α; cases β; congr; exact RelEmbedding.ext h

end BoundedLatticeEmbAPI

/-- The identity bounded lattice embedding. -/
def BoundedLatticeEmb.id (L : Type*) [Lattice L] [BoundedOrder L] : BoundedLatticeEmb L L where
  toRelEmbedding := RelEmbedding.refl (· ≤ ·)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl

@[simp] theorem BoundedLatticeEmb.id_apply {L : Type*} [Lattice L] [BoundedOrder L] (a : L) :
    BoundedLatticeEmb.id L a = a := by simp only [BoundedLatticeEmb.id]; rfl

section CanonicalExtension
variable {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
variable (α : BoundedLatticeEmb L C)

/-- Closed (filter) elements of a completion `C`: arbitrary meets of embedded elements of `L`. -/
def ClosedElems : Set C := {k | ∃ S : Set L, k = ⨅ a ∈ S, α a}
theorem closedElems_def : ClosedElems α = {k | ∃ S : Set L, k = ⨅ a ∈ S, α a} := by
  simp only [ClosedElems]
@[simp] theorem mem_closedElems_iff {k : C} :
    k ∈ ClosedElems α ↔ ∃ S : Set L, k = ⨅ a ∈ S, α a := Iff.rfl

/-- Open (ideal) elements of a completion `C`: arbitrary joins of embedded elements of `L`. -/
def OpenElems : Set C := {o | ∃ S : Set L, o = ⨆ a ∈ S, α a}
theorem openElems_def : OpenElems α = {o | ∃ S : Set L, o = ⨆ a ∈ S, α a} := by
  simp only [OpenElems]
@[simp] theorem mem_openElems_iff {o : C} :
    o ∈ OpenElems α ↔ ∃ S : Set L, o = ⨆ a ∈ S, α a := Iff.rfl

/-- Signed closed elements: closed elements for `one` and open elements for `dual`. -/
def SignedClosed : SortSign → Set C
  | .one => ClosedElems α
  | .dual => OpenElems α
@[simp] theorem signedClosed_one : SignedClosed α .one = ClosedElems α := by
  simp only [SignedClosed]
@[simp] theorem signedClosed_dual : SignedClosed α .dual = OpenElems α := by
  simp only [SignedClosed]

theorem apply_mem_closedElems (a : L) : α a ∈ ClosedElems α := ⟨{a}, by simp⟩
theorem apply_mem_openElems (a : L) : α a ∈ OpenElems α := ⟨{a}, by simp⟩
theorem apply_mem_signedClosed (s : SortSign) (a : L) : α a ∈ SignedClosed α s := by
  cases s <;> [exact apply_mem_closedElems α a; exact apply_mem_openElems α a]

/-- Closed elements are closed under arbitrary meets. -/
theorem sInf_mem_closedElems {A : Set C} (hA : A ⊆ ClosedElems α) : sInf A ∈ ClosedElems α := by
  refine ⟨{a : L | ∃ k ∈ A, k ≤ α a}, le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun _ ⟨_, hk, hka⟩ => le_trans (sInf_le hk) hka
  · refine le_sInf fun k hk => ?_
    rcases hA hk with ⟨S, rfl⟩
    refine le_iInf₂ fun a ha => iInf_le_of_le a (iInf_le_of_le ⟨_, hk, ?_⟩ le_rfl)
    exact iInf_le_of_le a (iInf_le_of_le ha le_rfl)

/-- Open elements are closed under arbitrary joins. -/
theorem sSup_mem_openElems {B : Set C} (hB : B ⊆ OpenElems α) : sSup B ∈ OpenElems α := by
  refine ⟨{a : L | ∃ o ∈ B, α a ≤ o}, le_antisymm ?_ ?_⟩
  · refine sSup_le fun o ho => ?_
    rcases hB ho with ⟨S, rfl⟩
    refine iSup₂_le fun a ha => le_iSup_of_le a (le_iSup_of_le ⟨_, ho, ?_⟩ le_rfl)
    exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
  · exact iSup₂_le fun _ ⟨_, ho, hao⟩ => le_trans hao (le_sSup ho)

/-- A completion `(α, C)` of a bounded lattice `L` is a canonical extension (in the sense of
Gehrke-Harding) if `α[L]` is dense and compact in `C`. -/
structure IsCanonicalExtension : Prop where
  /-- Join-density of closed elements. -/
  dense_join : ∀ u : C, u = ⨆ k ∈ {k ∈ ClosedElems α | k ≤ u}, k
  /-- Meet-density of open elements. -/
  dense_meet : ∀ u : C, u = ⨅ o ∈ {o ∈ OpenElems α | u ≤ o}, o
  /-- Compactness: `⋀ A ≤ ⋁ B` implies `⋀ A₁ ≤ ⋁ B₁` for finite `A₁ ⊆ A` and `B₁ ⊆ B`. -/
  compact : ∀ (A B : Set C), A ⊆ ClosedElems α → B ⊆ OpenElems α → sInf A ≤ sSup B →
    ∃ (A₁ B₁ : Finset C), (↑A₁ : Set C) ⊆ A ∧ (↑B₁ : Set C) ⊆ B ∧ A₁.inf id ≤ B₁.sup id

/-- Biconditional formulation of compactness for a canonical extension. -/
theorem IsCanonicalExtension.compact_iff {α : BoundedLatticeEmb L C}
    (hα : IsCanonicalExtension α) {A B : Set C}
    (hA : A ⊆ ClosedElems α) (hB : B ⊆ OpenElems α) :
    sInf A ≤ sSup B ↔
      ∃ (A₁ B₁ : Finset C), (↑A₁ : Set C) ⊆ A ∧ (↑B₁ : Set C) ⊆ B ∧
        A₁.inf id ≤ B₁.sup id := by
  refine ⟨hα.compact A B hA hB, ?_⟩
  rintro ⟨A₁, B₁, hA₁, hB₁, hle⟩
  exact le_trans (Finset.le_inf fun x hx => sInf_le (hA₁ hx))
    (le_trans hle (Finset.sup_le fun y hy => le_sSup (hB₁ hy)))

/-- Auxiliary unary `σ`-extension on closed elements: `f^σ(k) = ⋀ { α (f a) | k ≤ α a }`. -/
def unarySigmaOnClosed (f : L → L) (k : C) : C := ⨅ (a : L) (_ : k ≤ α a), α (f a)
@[simp] theorem unarySigmaOnClosed_apply (f : L → L) (k : C) :
    unarySigmaOnClosed α f k = ⨅ (a : L) (_ : k ≤ α a), α (f a) := by
  simp only [unarySigmaOnClosed]
theorem unarySigmaOnClosed_def (f : L → L) :
    unarySigmaOnClosed α f = fun k => ⨅ (a : L) (_ : k ≤ α a), α (f a) :=
  funext fun k => unarySigmaOnClosed_apply α f k

/-- Unary `σ`-extension: `f_σ(u) = ⋁ { f^σ(k) | k ∈ K, k ≤ u }`. -/
def unarySigmaExt (f : L → L) (u : C) : C :=
  ⨆ (k : C) (_ : k ∈ ClosedElems α ∧ k ≤ u), unarySigmaOnClosed α f k
theorem unarySigmaExt_apply (f : L → L) (u : C) :
    unarySigmaExt α f u =
      ⨆ (k : C) (_ : k ∈ ClosedElems α ∧ k ≤ u), unarySigmaOnClosed α f k := by
  simp only [unarySigmaExt]
theorem unarySigmaExt_def (f : L → L) :
    unarySigmaExt α f =
      fun u => ⨆ (k : C) (_ : k ∈ ClosedElems α ∧ k ≤ u), unarySigmaOnClosed α f k :=
  funext fun u => unarySigmaExt_apply α f u

/-- Auxiliary unary `π`-extension on open elements: `f^π(o) = ⋁ { α (f a) | α a ≤ o }`. -/
def unaryPiOnOpen (f : L → L) (o : C) : C := ⨆ (a : L) (_ : α a ≤ o), α (f a)
@[simp] theorem unaryPiOnOpen_apply (f : L → L) (o : C) :
    unaryPiOnOpen α f o = ⨆ (a : L) (_ : α a ≤ o), α (f a) := by simp only [unaryPiOnOpen]
theorem unaryPiOnOpen_def (f : L → L) :
    unaryPiOnOpen α f = fun o => ⨆ (a : L) (_ : α a ≤ o), α (f a) :=
  funext fun o => unaryPiOnOpen_apply α f o

/-- Unary `π`-extension: `f_π(u) = ⋀ { f^π(o) | o ∈ O, u ≤ o }`. -/
def unaryPiExt (f : L → L) (u : C) : C :=
  ⨅ (o : C) (_ : o ∈ OpenElems α ∧ u ≤ o), unaryPiOnOpen α f o
theorem unaryPiExt_apply (f : L → L) (u : C) :
    unaryPiExt α f u = ⨅ (o : C) (_ : o ∈ OpenElems α ∧ u ≤ o), unaryPiOnOpen α f o := by
  simp only [unaryPiExt]
theorem unaryPiExt_def (f : L → L) :
    unaryPiExt α f = fun u => ⨅ (o : C) (_ : o ∈ OpenElems α ∧ u ≤ o), unaryPiOnOpen α f o :=
  funext fun u => unaryPiExt_apply α f u

/-- Auxiliary `n`-ary `σ`-extension on tuples of signed-closed elements. -/
def narySigmaOnClosed (d : DistType) (f : (Fin d.arity → L) → L) (p : Fin d.arity → C) : C :=
  ⨅ (a : Fin d.arity → L) (_ : ∀ k, (d.input k).le (p k) (α (a k))), α (f a)
@[simp] theorem narySigmaOnClosed_apply (d : DistType) (f : (Fin d.arity → L) → L)
    (p : Fin d.arity → C) :
    narySigmaOnClosed α d f p =
      ⨅ (a : Fin d.arity → L) (_ : ∀ k, (d.input k).le (p k) (α (a k))), α (f a) := by
  simp only [narySigmaOnClosed]
theorem narySigmaOnClosed_def (d : DistType) (f : (Fin d.arity → L) → L) :
    narySigmaOnClosed α d f =
      fun p => ⨅ (a : Fin d.arity → L) (_ : ∀ k, (d.input k).le (p k) (α (a k))), α (f a) :=
  funext fun p => narySigmaOnClosed_apply α d f p

/-- General `n`-ary `σ`-extension of an operator of distribution type `d`. -/
def narySigmaExt (d : DistType) (f : (Fin d.arity → L) → L) (u : Fin d.arity → C) : C :=
  ⨆ (p : Fin d.arity → C)
    (_ : ∀ k, p k ∈ SignedClosed α (d.input k) ∧ (d.input k).le (p k) (u k)),
    narySigmaOnClosed α d f p
theorem narySigmaExt_apply (d : DistType) (f : (Fin d.arity → L) → L) (u : Fin d.arity → C) :
    narySigmaExt α d f u = ⨆ (p : Fin d.arity → C)
      (_ : ∀ k, p k ∈ SignedClosed α (d.input k) ∧ (d.input k).le (p k) (u k)),
      narySigmaOnClosed α d f p := by simp only [narySigmaExt]
theorem narySigmaExt_def (d : DistType) (f : (Fin d.arity → L) → L) :
    narySigmaExt α d f = fun u => ⨆ (p : Fin d.arity → C)
      (_ : ∀ k, p k ∈ SignedClosed α (d.input k) ∧ (d.input k).le (p k) (u k)),
      narySigmaOnClosed α d f p := funext fun u => narySigmaExt_apply α d f u

/-- Auxiliary `n`-ary `π`-extension on tuples of signed-closed elements. -/
def naryPiOnClosed (d : DistType) (f : (Fin d.arity → L) → L) (p : Fin d.arity → C) : C :=
  ⨆ (a : Fin d.arity → L) (_ : ∀ k, (d.input k).le (p k) (α (a k))), α (f a)
@[simp] theorem naryPiOnClosed_apply (d : DistType) (f : (Fin d.arity → L) → L)
    (p : Fin d.arity → C) :
    naryPiOnClosed α d f p =
      ⨆ (a : Fin d.arity → L) (_ : ∀ k, (d.input k).le (p k) (α (a k))), α (f a) := by
  simp only [naryPiOnClosed]
theorem naryPiOnClosed_def (d : DistType) (f : (Fin d.arity → L) → L) :
    naryPiOnClosed α d f =
      fun p => ⨆ (a : Fin d.arity → L) (_ : ∀ k, (d.input k).le (p k) (α (a k))), α (f a) :=
  funext fun p => naryPiOnClosed_apply α d f p

/-- General `n`-ary `π`-extension of an operator of distribution type `d`. -/
def naryPiExt (d : DistType) (f : (Fin d.arity → L) → L) (u : Fin d.arity → C) : C :=
  ⨅ (p : Fin d.arity → C)
    (_ : ∀ k, p k ∈ SignedClosed α (d.input k) ∧ (d.input k).le (p k) (u k)),
    naryPiOnClosed α d f p
theorem naryPiExt_apply (d : DistType) (f : (Fin d.arity → L) → L) (u : Fin d.arity → C) :
    naryPiExt α d f u = ⨅ (p : Fin d.arity → C)
      (_ : ∀ k, p k ∈ SignedClosed α (d.input k) ∧ (d.input k).le (p k) (u k)),
      naryPiOnClosed α d f p := by simp only [naryPiExt]
theorem naryPiExt_def (d : DistType) (f : (Fin d.arity → L) → L) :
    naryPiExt α d f = fun u => ⨅ (p : Fin d.arity → C)
      (_ : ∀ k, p k ∈ SignedClosed α (d.input k) ∧ (d.input k).le (p k) (u k)),
      naryPiOnClosed α d f p := funext fun u => naryPiExt_apply α d f u

/-- Canonical extension of an `n`-ary normal operator of distribution type `d`: `narySigmaExt`
when `d.output = .one` and `naryPiExt` when `d.output = .dual`. -/
def naryCanonicalExt (d : DistType) (f : (Fin d.arity → L) → L) (u : Fin d.arity → C) : C :=
  match d.output with
  | .one => narySigmaExt α d f u
  | .dual => naryPiExt α d f u

theorem naryCanonicalExt_def (d : DistType) (f : (Fin d.arity → L) → L) :
    naryCanonicalExt α d f = fun u => match d.output with
      | .one => narySigmaExt α d f u
      | .dual => naryPiExt α d f u :=
  funext fun _ => by cases h : d.output <;> simp only [naryCanonicalExt, h]

theorem naryCanonicalExt_eq_sigma {d : DistType} (hd : d.output = .one)
    (f : (Fin d.arity → L) → L) (u : Fin d.arity → C) :
    naryCanonicalExt α d f u = narySigmaExt α d f u := by rw [naryCanonicalExt_def, hd]

theorem naryCanonicalExt_eq_pi {d : DistType} (hd : d.output = .dual)
    (f : (Fin d.arity → L) → L) (u : Fin d.arity → C) :
    naryCanonicalExt α d f u = naryPiExt α d f u := by rw [naryCanonicalExt_def, hd]

@[simp] theorem naryCanonicalExt_mk_one (n : ℕ) (inp : Fin n → SortSign)
    (f : (Fin n → L) → L) (u : Fin n → C) :
    naryCanonicalExt α ⟨n, inp, .one⟩ f u = narySigmaExt α ⟨n, inp, .one⟩ f u := by
  simp only [naryCanonicalExt]

@[simp] theorem naryCanonicalExt_mk_dual (n : ℕ) (inp : Fin n → SortSign)
    (f : (Fin n → L) → L) (u : Fin n → C) :
    naryCanonicalExt α ⟨n, inp, .dual⟩ f u = naryPiExt α ⟨n, inp, .dual⟩ f u := by
  simp only [naryCanonicalExt]

/-- On closed elements, the `1`-ary `(1; 1)` `narySigmaOnClosed` agrees with
`unarySigmaOnClosed`. -/
theorem narySigmaOnClosed_unary_one (f : L → L) (k : C) :
    narySigmaOnClosed α ⟨1, fun _ => .one, .one⟩ (fun v => f (v 0)) (fun _ => k) =
      unarySigmaOnClosed α f k :=
  le_antisymm
    (le_iInf₂ fun a ha => iInf_le_of_le (fun _ => a) (iInf_le_of_le (fun _ => ha) le_rfl))
    (le_iInf₂ fun a ha => iInf_le_of_le (a 0) (iInf_le_of_le (ha 0) le_rfl))

/-- The `1`-ary `(1; 1)` `narySigmaExt` agrees with `unarySigmaExt`. -/
theorem narySigmaExt_unary_one (f : L → L) (u : C) :
    narySigmaExt α ⟨1, fun _ => .one, .one⟩ (fun v => f (v 0)) (fun _ => u) =
      unarySigmaExt α f u := by
  rw [narySigmaExt_apply, unarySigmaExt_apply]
  apply le_antisymm
  · refine iSup₂_le fun p hp => ?_
    have hp_eq : p = fun _ => p 0 := by ext i; exact congrArg p (Subsingleton.elim i 0)
    rw [hp_eq, narySigmaOnClosed_unary_one]
    exact le_iSup_of_le (p 0) (le_iSup_of_le (hp 0) le_rfl)
  · refine iSup₂_le fun k hk => ?_
    rw [← narySigmaOnClosed_unary_one α f k]
    exact le_iSup_of_le (fun _ => k) (le_iSup_of_le (fun _ => hk) le_rfl)

/-- On open elements, the `1`-ary `(∂; ∂)` `naryPiOnClosed` agrees with `unaryPiOnOpen`. -/
theorem naryPiOnClosed_unary_dual (f : L → L) (o : C) :
    naryPiOnClosed α ⟨1, fun _ => .dual, .dual⟩ (fun v => f (v 0)) (fun _ => o) =
      unaryPiOnOpen α f o :=
  le_antisymm
    (iSup₂_le fun a ha => le_iSup_of_le (a 0) (le_iSup_of_le (ha 0) le_rfl))
    (iSup₂_le fun a ha => le_iSup_of_le (fun _ => a) (le_iSup_of_le (fun _ => ha) le_rfl))

/-- The `1`-ary `(∂; ∂)` `naryPiExt` agrees with `unaryPiExt`. -/
theorem naryPiExt_unary_dual (f : L → L) (u : C) :
    naryPiExt α ⟨1, fun _ => .dual, .dual⟩ (fun v => f (v 0)) (fun _ => u) =
      unaryPiExt α f u := by
  rw [naryPiExt_apply, unaryPiExt_apply]
  apply le_antisymm
  · refine le_iInf₂ fun o ho => ?_
    rw [← naryPiOnClosed_unary_dual α f o]
    exact iInf_le_of_le (fun _ => o) (iInf_le_of_le (fun _ => ho) le_rfl)
  · refine le_iInf₂ fun p hp => ?_
    have hp_eq : p = fun _ => p 0 := by ext i; exact congrArg p (Subsingleton.elim i 0)
    rw [hp_eq, naryPiOnClosed_unary_dual]
    exact iInf_le_of_le (p 0) (iInf_le_of_le (hp 0) le_rfl)

/-- The canonical extension of a normal lattice operator agrees with the original operator on
the embedded sublattice `α[L]`. -/
theorem naryCanonicalExt_apply_emb {d : DistType} {f : (Fin d.arity → L) → L}
    (hf : IsNormalLatticeOp d f) (a : Fin d.arity → L) :
    naryCanonicalExt α d f (α ∘ a) = α (f a) := by
  cases hout : d.output with
  | one =>
    rw [naryCanonicalExt_eq_sigma α hout, narySigmaExt_apply]
    have hclosed : narySigmaOnClosed α d f (α ∘ a) = α (f a) := by
      apply le_antisymm
      · exact iInf_le_of_le a (iInf_le_of_le (fun k => SortSign.le_refl (d.input k) _) le_rfl)
      · refine le_iInf₂ fun b hb => ?_
        have hmono := hf.mono (fun k => (α.signed_le_iff (d.input k) (a k) (b k)).mp (hb k))
        rw [hout] at hmono; exact α.monotone hmono
    apply le_antisymm
    · exact iSup₂_le fun _ hp => iInf_le_of_le a (iInf_le_of_le (fun k => (hp k).2) le_rfl)
    · rw [← hclosed]
      exact le_iSup_of_le (α ∘ a) (le_iSup_of_le
        (fun k => ⟨apply_mem_signedClosed α (d.input k) (a k), SortSign.le_refl _ _⟩) le_rfl)
  | dual =>
    rw [naryCanonicalExt_eq_pi α hout, naryPiExt_apply]
    have hclosed : naryPiOnClosed α d f (α ∘ a) = α (f a) := by
      apply le_antisymm
      · refine iSup₂_le fun b hb => ?_
        have hmono := hf.mono (fun k => (α.signed_le_iff (d.input k) (a k) (b k)).mp (hb k))
        rw [hout] at hmono; exact α.monotone hmono
      · exact le_iSup_of_le a (le_iSup_of_le (fun k => SortSign.le_refl (d.input k) _) le_rfl)
    apply le_antisymm
    · rw [← hclosed]
      exact iInf_le_of_le (α ∘ a) (iInf_le_of_le
        (fun k => ⟨apply_mem_signedClosed α (d.input k) (a k), SortSign.le_refl _ _⟩) le_rfl)
    · exact le_iInf₂ fun _ hp => le_iSup_of_le a (le_iSup_of_le (fun k => (hp k).2) le_rfl)

end CanonicalExtension

/-- A canonical extension of a normal lattice expansion `(L, (fⱼ)_{j ∈ J})` is a canonical
extension `(α, C)` of the underlying bounded lattice whose operations are the canonical
`σ`/`π`-extensions of `fⱼ`. -/
structure IsNLECanonicalExtension {J : Type*} {τ : SimilarityType J}
    {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    [NormalLatticeExpansion τ L] [NormalLatticeExpansion τ C]
    (α : BoundedLatticeEmb L C) : Prop extends IsCanonicalExtension α where
  /-- Each operation on `C` equals the canonical `σ`/`π`-extension of the operation on `L`. -/
  op_eq_ext : ∀ (j : J) (u : Fin (τ j).arity → C),
    NormalLatticeExpansion.op (τ := τ) j u =
      naryCanonicalExt α (τ j) (NormalLatticeExpansion.op (τ := τ) j) u
  /-- The embedding `α` commutes with every operation of the expansion. -/
  map_op : ∀ (j : J) (a : Fin (τ j).arity → L),
    NormalLatticeExpansion.op (τ := τ) j (α ∘ a) =
      α (NormalLatticeExpansion.op (τ := τ) j a)

/-- Construct an `IsNLECanonicalExtension` proof from `IsCanonicalExtension` and `op_eq_ext`;
commutation with `α` follows automatically from normality. -/
theorem IsNLECanonicalExtension.of_op_eq_ext {J : Type*} {τ : SimilarityType J}
    {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    [NormalLatticeExpansion τ L] [NormalLatticeExpansion τ C]
    {α : BoundedLatticeEmb L C} (hα : IsCanonicalExtension α)
    (hext : ∀ (j : J) (u : Fin (τ j).arity → C),
      NormalLatticeExpansion.op (τ := τ) j u =
        naryCanonicalExt α (τ j) (NormalLatticeExpansion.op (τ := τ) j) u) :
    IsNLECanonicalExtension (τ := τ) α where
  toIsCanonicalExtension := hα
  op_eq_ext := hext
  map_op j a := by
    rw [hext j (α ∘ a)]
    exact naryCanonicalExt_apply_emb α (NormalLatticeExpansion.isNormal (τ := τ) j) a

/-! ### Non-distributive intended-domain witness (`M₃`) -/

/-- The five-element non-distributive diamond lattice `M₃` with three incomparable atoms
`a`, `b`, `c`. -/
inductive DiamondM3 : Type
  | bot | a | b | c | top
  deriving DecidableEq, Repr

instance : Lattice DiamondM3 where
  le
    | .bot, _ | _, .top | .a, .a | .b, .b | .c, .c => True
    | _, _ => False
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all
  sup
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .top
  le_sup_left x y := by cases x <;> cases y <;> trivial
  le_sup_right x y := by cases x <;> cases y <;> trivial
  sup_le x y z hx hy := by cases x <;> cases y <;> cases z <;> simp_all
  inf
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .bot
  inf_le_left x y := by cases x <;> cases y <;> trivial
  inf_le_right x y := by cases x <;> cases y <;> trivial
  le_inf x y z hx hy := by cases x <;> cases y <;> cases z <;> simp_all

instance : BoundedOrder DiamondM3 where
  bot := .bot
  top := .top
  bot_le x := by cases x <;> trivial
  le_top x := by cases x <;> trivial

instance : ImplicativeModalLattice DiamondM3 where
  imp
    | .bot, _ | _, .top => .top
    | _, _ => .bot
  imp_sup_left x y z := by cases x <;> cases y <;> cases z <;> rfl
  imp_inf_right x y z := by cases x <;> cases y <;> cases z <;> rfl
  bot_imp x := by cases x <;> rfl
  imp_top x := by cases x <;> rfl
  box := id
  dia := id
  box_inf _ _ := rfl
  box_top := rfl
  dia_sup _ _ := rfl
  dia_bot := rfl

@[simp] theorem DiamondM3.box_apply (x : DiamondM3) : ImplicativeModalLattice.box x = x := rfl
@[simp] theorem DiamondM3.dia_apply (x : DiamondM3) : ImplicativeModalLattice.dia x = x := rfl

/-- The diamond lattice `M₃` fails distributivity of meet over join. -/
theorem not_distrib_diamondM3 :
    ¬ (DiamondM3.a ⊓ (DiamondM3.b ⊔ DiamondM3.c) =
        (DiamondM3.a ⊓ DiamondM3.b) ⊔ (DiamondM3.a ⊓ DiamondM3.c)) :=
  fun h => DiamondM3.noConfusion h

/-- The diamond lattice `M₃` does not satisfy the Heyting axioms. -/
theorem not_satisfiesHeyting_diamondM3 : ¬ SatisfiesHeyting DiamondM3 :=
  fun h => h.2 DiamondM3.a DiamondM3.b

/-- The non-distributive implicative modal lattice `M₃` validates all algebraic modal axioms
`K`, `D`, `T□`, `T◇`, `B`, `S4□`, `S4◇`, and `S5`. -/
theorem diamondM3_satisfies_all :
    SatisfiesK DiamondM3 ∧ SatisfiesD DiamondM3 ∧ SatisfiesTBox DiamondM3 ∧
      SatisfiesTDia DiamondM3 ∧ SatisfiesB DiamondM3 ∧ SatisfiesS4Box DiamondM3 ∧
      SatisfiesS4Dia DiamondM3 ∧ SatisfiesS5 DiamondM3 :=
  ⟨fun _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
    ⟨fun _ => le_rfl, fun _ => le_rfl⟩, fun _ => le_rfl, fun _ => le_rfl,
    ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩

end Papers.arxiv_2412_15736
