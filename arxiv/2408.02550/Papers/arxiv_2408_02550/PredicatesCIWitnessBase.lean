module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCISound

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesCISlots

/-!
# Slot-Block Combinators and Support Congruence Helpers for `compileAEIP`

Provides periodic tiling shifts, support-equivalence information-theoretic congruence helpers,
and `SlotBlock` composition combinators (`rvSlot`, `concatSlot`, `arraySlot`, `castSlot`,
`dummySlot`, `MatchesBlock`, `Realizes`) used by `PredicatesCIWitnessSlots` and
`PredicatesCIWitness`.

## Main declarations

- `isPeriodicTiling_shift`: cyclic shift of a periodic tiling placing `(i₀, j₀)` at `(0, 0)`.
- `SlotBlock`, `MatchesBlock`, `Realizes`: block-level realization infrastructure.
- `cmiBit_eq_zero_of_realizes`, `ce_bit_eq_zero_of_realizes`, `mi_bit_eq_zero_of_realizes`:
  zero-CMI transfer lemmas via `Realizes`.

## Source correspondence

- `ci-conexptime.tex`, Sections 4.7 and 5.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section PeriodicShift

lemma isPeriodicTiling_shift {D : TilingSystem} {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (grid : Fin K → Fin L → Fin D.numTiles) (hper : IsPeriodicTiling D grid)
    (i₀ : Fin K) (j₀ : Fin L) :
    let grid' : Fin K → Fin L → Fin D.numTiles := fun i j ↦ grid (i + i₀) (j + j₀)
    IsPeriodicTiling D grid' ∧ grid' ⟨0, by omega⟩ ⟨0, by omega⟩ = grid i₀ j₀ := by
  intro grid'
  have hK0 : 0 < K := by omega
  have hL0 : 0 < L := by omega
  have hHoriz : ∀ (i : Fin K) (n : Fin L),
      D.horiz (grid i n) (grid (i + ⟨1, by omega⟩) n) = true := fun i n ↦ by
    by_cases hi : i.1 + 1 < K
    · have heq : i + ⟨1, by omega⟩ = ⟨i.1 + 1, hi⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi])
      rw [heq]; exact hper.1.1 i.1 hi n
    · have hik : i.1 = K - 1 := by omega
      have heq1 : i = ⟨K - 1, by omega⟩ := Fin.ext hik
      have heq2 : i + ⟨1, by omega⟩ = ⟨0, hK0⟩ := Fin.ext (by
        simp [Fin.val_add, hik, show K - 1 + 1 = K by omega])
      rw [heq2, heq1]; exact hper.2.1 hK0 n
  have hVert : ∀ (m : Fin K) (j : Fin L),
      D.vert (grid m j) (grid m (j + ⟨1, by omega⟩)) = true := fun m j ↦ by
    by_cases hj : j.1 + 1 < L
    · have heq : j + ⟨1, by omega⟩ = ⟨j.1 + 1, hj⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hj])
      rw [heq]; exact hper.1.2 m j.1 hj
    · have hjl : j.1 = L - 1 := by omega
      have heq1 : j = ⟨L - 1, by omega⟩ := Fin.ext hjl
      have heq2 : j + ⟨1, by omega⟩ = ⟨0, hL0⟩ := Fin.ext (by
        simp [Fin.val_add, hjl, show L - 1 + 1 = L by omega])
      rw [heq2, heq1]; exact hper.2.2 m hL0
  refine ⟨⟨⟨fun m hm n ↦ ?_, fun m n hn ↦ ?_⟩, fun hk n ↦ ?_, fun m hl ↦ ?_⟩, ?_⟩
  · have hstep : (⟨m, by omega⟩ : Fin K) + i₀ + ⟨1, by omega⟩ = ⟨m + 1, hm⟩ + i₀ := by
      rw [add_right_comm]; congr 1; exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hm])
    dsimp only [grid']; rw [← hstep]; exact hHoriz _ _
  · have hstep : (⟨n, by omega⟩ : Fin L) + j₀ + ⟨1, by omega⟩ = ⟨n + 1, hn⟩ + j₀ := by
      rw [add_right_comm]; congr 1; exact Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hn])
    dsimp only [grid']; rw [← hstep]; exact hVert _ _
  · have hstep : (⟨K - 1, by omega⟩ : Fin K) + i₀ + ⟨1, by omega⟩ = ⟨0, hk⟩ + i₀ := by
      rw [add_right_comm]; congr 1
      exact Fin.ext (by simp [Fin.val_add, show K - 1 + 1 = K by omega])
    dsimp only [grid']; rw [← hstep]; exact hHoriz _ _
  · have hstep : (⟨L - 1, by omega⟩ : Fin L) + j₀ + ⟨1, by omega⟩ = ⟨0, hl⟩ + j₀ := by
      rw [add_right_comm]; congr 1
      exact Fin.ext (by simp [Fin.val_add, show L - 1 + 1 = L by omega])
    dsimp only [grid']; rw [← hstep]; exact hVert _ _
  · dsimp only [grid']
    have hz1 : (⟨0, by omega⟩ : Fin K) + i₀ = i₀ :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt i₀.2])
    have hz2 : (⟨0, by omega⟩ : Fin L) + j₀ = j₀ :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt j₀.2])
    rw [hz1, hz2]

end PeriodicShift

section SupportHelpers

lemma condEntropyBits_eq_zero_of_eq_iff_on_support {Ω α β : Type*}
    [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, Y ω₁ = Y ω₂ → X ω₁ = X ω₂) :
    condEntropyBits p X Y = 0 := by
  classical
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  let g : β → α := fun b ↦
    if hb : ∃ ω ∈ p.support, Y ω = b then X (Classical.choose hb) else X ω₀
  refine (condEntropyBits_eq_zero_iff_exists_fun p X Y).2 ⟨g, fun ω hω ↦ ?_⟩
  have hex : ∃ ω' ∈ p.support, Y ω' = Y ω := ⟨ω, hω, rfl⟩
  dsimp only [g]; rw [dite_eq_left hex]
  exact h ω hω (Classical.choose hex) (Classical.choose_spec hex).1
    (Classical.choose_spec hex).2.symm

lemma cmi_congr_of_eq_iff_on_support {Ω α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂]
    {p : PMF Ω} {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B₁ : Ω → β₁} {B₂ : Ω → β₂}
    {C₁ : Ω → γ₁} {C₂ : Ω → γ₂}
    (hA : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, A₁ ω₁ = A₁ ω₂ ↔ A₂ ω₁ = A₂ ω₂)
    (hB : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, B₁ ω₁ = B₁ ω₂ ↔ B₂ ω₁ = B₂ ω₂)
    (hC : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, C₁ ω₁ = C₁ ω₂ ↔ C₂ ω₁ = C₂ ω₂) :
    condMutualInfoBits p A₁ B₁ C₁ = condMutualInfoBits p A₂ B₂ C₂ := by
  have hA1 := condEntropyBits_eq_zero_of_eq_iff_on_support p A₁ A₂
    fun ω₁ h1 ω₂ h2 h ↦ (hA ω₁ h1 ω₂ h2).2 h
  have hA2 := condEntropyBits_eq_zero_of_eq_iff_on_support p A₂ A₁
    fun ω₁ h1 ω₂ h2 h ↦ (hA ω₁ h1 ω₂ h2).1 h
  have hB1 := condEntropyBits_eq_zero_of_eq_iff_on_support p B₁ B₂
    fun ω₁ h1 ω₂ h2 h ↦ (hB ω₁ h1 ω₂ h2).2 h
  have hB2 := condEntropyBits_eq_zero_of_eq_iff_on_support p B₂ B₁
    fun ω₁ h1 ω₂ h2 h ↦ (hB ω₁ h1 ω₂ h2).1 h
  have hC1 := condEntropyBits_eq_zero_of_eq_iff_on_support p C₁ C₂
    fun ω₁ h1 ω₂ h2 h ↦ (hC ω₁ h1 ω₂ h2).2 h
  have hC2 := condEntropyBits_eq_zero_of_eq_iff_on_support p C₂ C₁
    fun ω₁ h1 ω₂ h2 h ↦ (hC ω₁ h1 ω₂ h2).1 h
  rw [condMutualInfoBits_congr_func_left hA1 hA2 B₁ C₁,
    condMutualInfoBits_comm p A₂ B₁ C₁,
    condMutualInfoBits_congr_func_left hB1 hB2 A₂ C₁,
    condMutualInfoBits_comm p B₂ A₂ C₁,
    condMutualInfoBits_congr_func_cond hC1 hC2 A₂ B₂]

lemma mi_congr_of_eq_iff_on_support {Ω α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {p : PMF Ω} {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B₁ : Ω → β₁} {B₂ : Ω → β₂}
    (hA : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, A₁ ω₁ = A₁ ω₂ ↔ A₂ ω₁ = A₂ ω₂)
    (hB : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, B₁ ω₁ = B₁ ω₂ ↔ B₂ ω₁ = B₂ ω₂) :
    mutualInfoBits p A₁ B₁ = mutualInfoBits p A₂ B₂ := by
  rw [mutualInfoBits_def, mutualInfoBits_def]
  exact cmi_congr_of_eq_iff_on_support hA hB (fun _ _ _ _ ↦ Iff.rfl)

lemma pmf_map_equiv_apply' {Ω Ω' : Type*} (p : PMF Ω) (e : Ω' ≃ Ω) (ω' : Ω') :
    p.map e.symm ω' = p (e ω') := by
  rw [PMF.map_apply, tsum_eq_single (e ω')]
  · simp
  · intro x hx
    have hne : ω' ≠ e.symm x := fun h ↦ hx (by rw [h, e.apply_symm_apply])
    simp [hne]

lemma entropyBits_map_equiv {Ω Ω' α : Type*} [Fintype α]
    (p : PMF Ω) (e : Ω' ≃ Ω) (X : Ω → α) :
    entropyBits (p.map e.symm) (X ∘ e) = entropyBits p X := by
  rw [entropyBits_def, entropyBits_def, PMF.map_comp]
  have hcomp : (X ∘ e) ∘ e.symm = X := by ext ω; simp
  rw [hcomp]

lemma condEntropyBits_map_equiv {Ω Ω' α β : Type*}
    [Fintype α] [Fintype β] (p : PMF Ω) (e : Ω' ≃ Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyBits (p.map e.symm) (X ∘ e) (Y ∘ e) = condEntropyBits p X Y := by
  rw [condEntropyBits_def, condEntropyBits_def,
    show (fun ω' ↦ ((X ∘ e) ω', (Y ∘ e) ω')) = (fun ω ↦ (X ω, Y ω)) ∘ e from rfl,
    entropyBits_map_equiv, entropyBits_map_equiv]

lemma cmi_map_equiv {Ω Ω' α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (p : PMF Ω) (e : Ω' ≃ Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoBits (p.map e.symm) (X ∘ e) (Y ∘ e) (Z ∘ e) = condMutualInfoBits p X Y Z := by
  rw [condMutualInfoBits_def, condMutualInfoBits_def,
    show (fun ω' ↦ ((X ∘ e) ω', (Y ∘ e) ω')) = (fun ω ↦ (X ω, Y ω)) ∘ e from rfl,
    condEntropyBits_map_equiv, condEntropyBits_map_equiv, condEntropyBits_map_equiv]

lemma supportCard_le_of_lt {nv : ℕ} (T : JointDiscreteTuple nv) (j : Fin nv)
    (b : ℕ) (hlt : ∀ ω : Fin T.cardΩ, (T.var j ω).1 < b) :
    T.supportCard j ≤ b := by
  classical
  have hb0 : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt ⟨0, T.cardΩ_pos⟩)
  let supp := Finset.univ.filter fun ω : Fin T.cardΩ ↦ T.pmf ω ≠ 0
  have hsc : T.supportCard j = (supp.image (T.var j)).card := rfl
  let f : Fin T.valBound → Fin b := fun x ↦ if hx : x.1 < b then ⟨x.1, hx⟩ else ⟨0, hb0⟩
  have hinj : Set.InjOn f (supp.image (T.var j)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨ω₂, _, rfl⟩ := Finset.mem_image.1 hx₂
    dsimp only [f] at heq
    rw [dite_eq_left (hlt ω₁), dite_eq_left (hlt ω₂)] at heq
    have heq' : (⟨(T.var j ω₁).1, hlt ω₁⟩ : Fin b) = ⟨(T.var j ω₂).1, hlt ω₂⟩ := heq
    exact Fin.ext (congrArg (fun z : Fin b ↦ z.1) heq')
  rw [hsc]
  simpa using Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj

/-- Compresses a random variable `X : Ω₀ → α` with `supportCardRV p X ≤ b` into `Fin b`
preserving equality on `p.support`. -/
noncomputable def compressTo {Ω₀ α : Type*} [Fintype Ω₀] (p : PMF Ω₀) (X : Ω₀ → α)
    {b : ℕ} (hb : supportCardRV p X ≤ b) (hb_pos : 0 < b) (ω : Ω₀) : Fin b := by
  classical
  let imgX := Finset.image X {ω' | p ω' ≠ 0}
  have hcard : imgX.card ≤ b := by dsimp only [imgX]; simpa [supportCardRV_def] using hb
  let e : imgX ≃ Fin imgX.card := imgX.equivFin
  exact if h : X ω ∈ imgX then Fin.castLE hcard (e ⟨X ω, h⟩) else ⟨0, hb_pos⟩

/-- `compressTo p X` preserves and reflects equality on `p.support`. -/
lemma compressTo_eq_iff {Ω₀ α : Type*} [Fintype Ω₀] (p : PMF Ω₀) (X : Ω₀ → α)
    {b : ℕ} (hb : supportCardRV p X ≤ b) (hb_pos : 0 < b)
    {ω₁ ω₂ : Ω₀} (h1 : ω₁ ∈ p.support) (h2 : ω₂ ∈ p.support) :
    compressTo p X hb hb_pos ω₁ = compressTo p X hb hb_pos ω₂ ↔ X ω₁ = X ω₂ := by
  classical
  let imgX := Finset.image X {ω' | p ω' ≠ 0}
  have hm1 : X ω₁ ∈ imgX :=
    (@Finset.mem_image Ω₀ α (Classical.decEq α) _ _ _).2
      ⟨ω₁, by simp [(p.mem_support_iff ω₁).1 h1], rfl⟩
  have hm2 : X ω₂ ∈ imgX :=
    (@Finset.mem_image Ω₀ α (Classical.decEq α) _ _ _).2
      ⟨ω₂, by simp [(p.mem_support_iff ω₂).1 h2], rfl⟩
  dsimp only [compressTo]; rw [dite_eq_left hm1, dite_eq_left hm2]
  constructor
  · intro h
    have he := congrArg Fin.val h; simp only [Fin.val_castLE] at he
    exact congrArg Subtype.val ((imgX.equivFin).injective (Fin.ext he))
  · intro h; congr 1; simp [h]

/-- Encodes a `Fin cap`-valued random variable either as a single slot (`isConst = false`)
or as binary bit slots (`isConst = true`). -/
@[expose] def encodeRV {Ω₀ : Type*} (isConst : Bool) (cap : ℕ) (Y : Ω₀ → Fin cap)
    (j : ℕ) (ω : Ω₀) : ℕ :=
  if isConst then (if (Y ω).1.testBit j then 1 else 0) else (Y ω).1

/-- Pointwise bound on `encodeRV` in terms of `varBound`. -/
lemma encodeRV_lt {Ω₀ : Type*} (isConst : Bool) (cap : ℕ) (Y : Ω₀ → Fin cap)
    (j : ℕ) (ω : Ω₀) : encodeRV isConst cap Y j ω < varBound isConst cap := by
  have hvb : varBound isConst cap = if isConst then 2 else cap := rfl
  rw [hvb]
  cases isConst
  · simp only [encodeRV, Bool.false_eq_true, ↓reduceIte]; exact (Y ω).2
  · simp only [encodeRV, ↓reduceIte]; split_ifs <;> decide

/-- Slot-assignment function induced by compressing `X : Ω₀ → α` into `Fin cap`. -/
@[expose] noncomputable def slotOfRV {Ω₀ α : Type*} [Fintype Ω₀] (p : PMF Ω₀) (isConst : Bool)
    (cap : ℕ) (X : Ω₀ → α) (hb : supportCardRV p X ≤ cap) (hb_pos : 0 < cap) :
    ℕ → Ω₀ → ℕ :=
  encodeRV isConst cap (compressTo p X hb hb_pos)

/-- Pointwise bound on `slotOfRV`. -/
lemma slotOfRV_lt {Ω₀ α : Type*} [Fintype Ω₀] (p : PMF Ω₀) (isConst : Bool)
    (cap : ℕ) (X : Ω₀ → α) (hb : supportCardRV p X ≤ cap) (hb_pos : 0 < cap)
    (j : ℕ) (ω : Ω₀) : slotOfRV p isConst cap X hb hb_pos j ω < varBound isConst cap :=
  encodeRV_lt isConst cap _ j ω

/-- Contiguous block of `vars` finite-valued random-variable slots over `Ω₀` with slot-wise
cardinality bounds `boundAt`. -/
structure SlotBlock (Ω₀ : Type) (vars : ℕ) (boundAt : ℕ → ℕ) where
  /-- Slot value function `fn j ω` for relative slot index `j`. -/
  fn : ℕ → Ω₀ → ℕ
  /-- Strict upper bound `fn j ω < boundAt j` for every active slot `j < vars`. -/
  lt_bound : ∀ j < vars, ∀ ω : Ω₀, fn j ω < boundAt j

/-- Constant-zero dummy `SlotBlock` used for inactive branches of fixed-stride gadgets. -/
@[expose] def dummySlot {Ω₀ : Type} (vars : ℕ) (boundAt : ℕ → ℕ)
    (hpos : ∀ j < vars, 0 < boundAt j) : SlotBlock Ω₀ vars boundAt where
  fn _ _ := 0
  lt_bound j hj _ := hpos j hj

/-- `SlotBlock` representing a single random variable `X : Ω₀ → α` with capacity `cap`. -/
@[expose] noncomputable def rvSlot {Ω₀ α : Type} [Fintype Ω₀] (p₀ : PMF Ω₀)
    (isConst : Bool) (cap : ℕ) (X : Ω₀ → α) (hb : supportCardRV p₀ X ≤ cap)
    (hb_pos : 0 < cap) :
    SlotBlock Ω₀ (constWidth isConst cap) (fun _ ↦ varBound isConst cap) where
  fn := slotOfRV p₀ isConst cap X hb hb_pos
  lt_bound _ _ _ := slotOfRV_lt p₀ isConst cap X hb hb_pos _ _

/-- Concatenated slot-bound profile for two adjacent slot blocks of sizes `v₁` and `v₂`. -/
@[expose] def concatBound (v₁ : ℕ) (b₁ b₂ : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < v₁ then b₁ j else b₂ (j - v₁)

/-- Concatenation of two adjacent `SlotBlock`s `s₁` and `s₂`. -/
@[expose] def concatSlot {Ω₀ : Type} {v₁ v₂ : ℕ} {b₁ b₂ : ℕ → ℕ}
    (s₁ : SlotBlock Ω₀ v₁ b₁) (s₂ : SlotBlock Ω₀ v₂ b₂) :
    SlotBlock Ω₀ (v₁ + v₂) (concatBound v₁ b₁ b₂) where
  fn j ω := if j < v₁ then s₁.fn j ω else s₂.fn (j - v₁) ω
  lt_bound j hj ω := by
    dsimp only [concatBound]
    by_cases h1 : j < v₁
    · rw [ite_eq_left h1, ite_eq_left h1]; exact s₁.lt_bound j h1 ω
    · rw [ite_eq_right h1, ite_eq_right h1]; exact s₂.lt_bound (j - v₁) (by omega) ω

/-- Fixed-stride array slot-bound profile for `q` blocks of stride `step`. -/
@[expose] def arrayBound (step : ℕ) (b : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  b (j / step) (j % step)

/-- Fixed-stride array concatenation of `q` `SlotBlock`s of width `step`. -/
@[expose] def arraySlot {Ω₀ : Type} (q step : ℕ) {b : ℕ → ℕ → ℕ}
    (s : ∀ i : Fin q, SlotBlock Ω₀ step (b i.1)) :
    SlotBlock Ω₀ (q * step) (arrayBound step b) where
  fn j ω := if h : j / step < q then (s ⟨j / step, h⟩).fn (j % step) ω else 0
  lt_bound j hj ω := by
    have hs : 0 < step := by
      rcases Nat.eq_zero_or_pos step with rfl | hs
      · simp at hj
      · exact hs
    have hq : j / step < q := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rw [dite_eq_left hq]
    exact (s ⟨j / step, hq⟩).lt_bound (j % step) (Nat.mod_lt j hs) ω

/-- Re-indexes a `SlotBlock` along a variable-count equality `v = v'` and pointwise bound
monotonicity `∀ j < v', b j ≤ b' j`. -/
@[expose] def castSlot {Ω₀ : Type} {v v' : ℕ} {b b' : ℕ → ℕ}
    (hv : v = v') (hb : ∀ j < v', b j ≤ b' j) (s : SlotBlock Ω₀ v b) :
    SlotBlock Ω₀ v' b' where
  fn := s.fn
  lt_bound j hj ω := lt_of_lt_of_le (s.lt_bound j (hv ▸ hj) ω) (hb j hj)

/-- Predicate stating that tuple `T` agrees with slot function `fn` on the `vars` variables
starting at offset `off` under sample-space equivalence `e`. -/
@[expose] def MatchesBlock {nv : ℕ} {Ω₀ : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (off vars : ℕ) (fn : ℕ → Ω₀ → ℕ) : Prop :=
  ∀ (j : ℕ), j < vars → ∀ (hjt : off + j < nv) (ω : Fin T.cardΩ),
    (T.var ⟨off + j, hjt⟩ ω).1 = fn j (e ω)

/-- Predicate stating that the projection of tuple `T` onto block `b` induces the exact same
equivalence relation on `p₀.support` as random variable `X`. -/
@[expose] def Realizes {nv : ℕ} {Ω₀ α : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (b : Blk) (X : Ω₀ → α) : Prop :=
  ∀ ω₁ ω₂ : Fin T.cardΩ, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
    (T.proj (boolSet nv (blkMem b)) ω₁ = T.proj (boolSet nv (blkMem b)) ω₂ ↔
      X (e ω₁) = X (e ω₂))

lemma matchesBlock_offset {nv : ℕ} {Ω₀ : Type*} {T : JointDiscreteTuple nv}
    {e : Fin T.cardΩ ≃ Ω₀} {off₁ off₂ vars : ℕ} {fn : ℕ → Ω₀ → ℕ} (h : off₁ = off₂)
    (hm : MatchesBlock T e off₁ vars fn) : MatchesBlock T e off₂ vars fn := by
  subst h; exact hm

lemma matchesBlock_cast {nv : ℕ} {Ω₀ : Type} {T : JointDiscreteTuple nv}
    {e : Fin T.cardΩ ≃ Ω₀} {off v v' : ℕ} {b b' : ℕ → ℕ}
    {hv : v = v'} {hb : ∀ j < v', b j ≤ b' j} {s : SlotBlock Ω₀ v b}
    (hm : MatchesBlock T e off v' (castSlot hv hb s).fn) :
    MatchesBlock T e off v s.fn := fun j hj hjt ω ↦ hm j (hv ▸ hj) hjt ω

lemma matchesBlock_concat_left {nv : ℕ} {Ω₀ : Type} {T : JointDiscreteTuple nv}
    {e : Fin T.cardΩ ≃ Ω₀} {off v₁ v₂ : ℕ} {b₁ b₂ : ℕ → ℕ}
    {s₁ : SlotBlock Ω₀ v₁ b₁} {s₂ : SlotBlock Ω₀ v₂ b₂}
    (hm : MatchesBlock T e off (v₁ + v₂) (concatSlot s₁ s₂).fn) :
    MatchesBlock T e off v₁ s₁.fn := fun j hj hjt ω ↦ by
  have h := hm j (by omega) hjt ω; dsimp only [concatSlot] at h; rwa [ite_eq_left hj] at h

lemma matchesBlock_concat_right {nv : ℕ} {Ω₀ : Type} {T : JointDiscreteTuple nv}
    {e : Fin T.cardΩ ≃ Ω₀} {off v₁ v₂ : ℕ} {b₁ b₂ : ℕ → ℕ}
    {s₁ : SlotBlock Ω₀ v₁ b₁} {s₂ : SlotBlock Ω₀ v₂ b₂}
    (hm : MatchesBlock T e off (v₁ + v₂) (concatSlot s₁ s₂).fn) :
    MatchesBlock T e (off + v₁) v₂ s₂.fn := fun j hj hjt ω ↦ by
  have h := hm (v₁ + j) (by omega) (by omega) ω; dsimp only [concatSlot] at h
  simp only [show off + (v₁ + j) = off + v₁ + j by omega] at h
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at h; exact h

lemma matchesBlock_arraySlot {nv : ℕ} {Ω₀ : Type} {T : JointDiscreteTuple nv}
    {e : Fin T.cardΩ ≃ Ω₀} {off q step : ℕ} {b : ℕ → ℕ → ℕ} (hs : 0 < step)
    {s : ∀ i : Fin q, SlotBlock Ω₀ step (b i.1)}
    (hm : MatchesBlock T e off (q * step) (arraySlot q step s).fn) :
    ∀ i : Fin q, MatchesBlock T e (off + i.1 * step) step (s i).fn := fun i j hj hjt ω ↦ by
  have hlt : i.1 * step + j < q * step := by
    calc i.1 * step + j < i.1 * step + step := Nat.add_lt_add_left hj _
      _ = (i.1 + 1) * step := by ring
      _ ≤ q * step := Nat.mul_le_mul_right step i.2
  have h := hm (i.1 * step + j) hlt (by omega) ω
  have hdiv : (i.1 * step + j) / step = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i.1 * step + j) % step = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  dsimp only [arraySlot] at h
  rw [dite_eq_left (by rw [hdiv]; exact i.2)] at h
  have heq : ∀ (k : Fin q) (_hk : k = i) (r : ℕ) (_hr : r = j),
      (s k).fn r (e ω) = (s i).fn j (e ω) := by rintro k rfl r rfl; rfl
  rw [heq _ (Fin.ext hdiv) _ hmod] at h
  simpa [show off + (i.1 * step + j) = off + i.1 * step + j by omega] using h

lemma realizes_of_slotOfRV {nv : ℕ} {Ω₀ α : Type*} [Fintype Ω₀]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (isConst : Bool) (w cap : ℕ) (hw : 0 < w)
    (hcap : if isConst then cap ≤ 2 ^ w else w = 1)
    (X : Ω₀ → α) (hb : supportCardRV p₀ X ≤ cap) (hb_pos : 0 < cap)
    (off : ℕ) (hoff : off + w ≤ nv)
    (hm : MatchesBlock T e off w (slotOfRV p₀ isConst cap X hb hb_pos)) :
    Realizes T e p₀ (off, w) X := by
  intro ω₁ ω₂ h1 h2
  let Y := compressTo p₀ X hb hb_pos
  have hY : Y (e ω₁) = Y (e ω₂) ↔ X (e ω₁) = X (e ω₂) :=
    compressTo_eq_iff p₀ X hb hb_pos h1 h2
  rw [← hY]
  constructor
  · intro heq
    cases isConst
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcap
      have hidx : (⟨off, by omega⟩ : Fin nv) ∈ boolSet nv (blkMem (off, w)) := by
        rw [mem_boolSet, blkMem_eq_dec, decide_eq_true_eq]; dsimp only; omega
      have hv := congrArg Fin.val (congrFun heq ⟨⟨off, by omega⟩, hidx⟩)
      have hm1 := hm 0 hw (by omega) ω₁; have hm2 := hm 0 hw (by omega) ω₂
      simp only [Nat.add_zero, slotOfRV, encodeRV, Bool.false_eq_true, ↓reduceIte] at hm1 hm2
      change (T.var ⟨off, by omega⟩ ω₁).1 = (T.var ⟨off, by omega⟩ ω₂).1 at hv
      exact Fin.ext (hm1.symm.trans (hv.trans hm2))
    · simp only [↓reduceIte] at hcap
      refine Fin.ext (Nat.eq_of_testBit_eq fun b ↦ ?_)
      by_cases hb_lt : b < w
      · have hidx : (⟨off + b, by omega⟩ : Fin nv) ∈ boolSet nv (blkMem (off, w)) := by
          rw [mem_boolSet, blkMem_eq_dec, decide_eq_true_eq]; dsimp only; omega
        have hv := congrArg Fin.val (congrFun heq ⟨⟨off + b, by omega⟩, hidx⟩)
        have hm1 := hm b hb_lt (by omega) ω₁; have hm2 := hm b hb_lt (by omega) ω₂
        simp only [slotOfRV, encodeRV, ↓reduceIte] at hm1 hm2
        change (T.var ⟨off + b, by omega⟩ ω₁).1 = (T.var ⟨off + b, by omega⟩ ω₂).1 at hv
        rw [hm1, hm2] at hv
        change (if (Y (e ω₁)).1.testBit b then 1 else 0) =
          (if (Y (e ω₂)).1.testBit b then 1 else 0) at hv
        cases htb1 : (Y (e ω₁)).1.testBit b <;> cases htb2 : (Y (e ω₂)).1.testBit b <;>
          simp_all
      · have hge : w ≤ b := by omega
        have hl1 : (Y (e ω₁)).1 < 2 ^ b :=
          (Y (e ω₁)).2.trans_le (hcap.trans (Nat.pow_le_pow_right (by decide) hge))
        have hl2 : (Y (e ω₂)).1 < 2 ^ b :=
          (Y (e ω₂)).2.trans_le (hcap.trans (Nat.pow_le_pow_right (by decide) hge))
        rw [Nat.testBit_lt_two_pow hl1, Nat.testBit_lt_two_pow hl2]
  · intro heq; funext j
    have hj := (mem_boolSet _ j.1).1 j.2; rw [blkMem_eq_dec, decide_eq_true_eq] at hj
    have hm1 := hm (j.1.1 - off) (by omega) (by omega) ω₁
    have hm2 := hm (j.1.1 - off) (by omega) (by omega) ω₂
    have hidx : (⟨off + (j.1.1 - off), by omega⟩ : Fin nv) = j.1 := Fin.ext (by dsimp; omega)
    rw [hidx] at hm1 hm2
    change T.var j.1 ω₁ = T.var j.1 ω₂
    rw [Fin.ext_iff, hm1, hm2]
    dsimp only [slotOfRV]
    have hYeq : compressTo p₀ X hb hb_pos (e ω₁) = compressTo p₀ X hb hb_pos (e ω₂) := heq
    simp only [encodeRV, hYeq]

lemma realizes_constWidth {nv : ℕ} {Ω₀ α : Type*} [Fintype Ω₀]
    (T : JointDiscreteTuple nv) (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀)
    (isConst : Bool) (bound : ℕ) (X : Ω₀ → α)
    (hb : supportCardRV p₀ X ≤ bound) (hb_pos : 0 < bound)
    (off : ℕ) (hoff : off + constWidth isConst bound ≤ nv)
    (hm : MatchesBlock T e off (constWidth isConst bound)
      (slotOfRV p₀ isConst bound X hb hb_pos)) :
    Realizes T e p₀ (off, constWidth isConst bound) X :=
  realizes_of_slotOfRV T e p₀ isConst (constWidth isConst bound) bound
    (constWidth_pos isConst bound)
    (by
      cases isConst
      · have hcw : constWidth false bound = 1 := rfl
        rw [hcw]; exact rfl
      · exact bound_le_two_pow_constWidth bound)
    X hb hb_pos off hoff hm

lemma cmi_eq_zero_of_realizes {nv : ℕ} {Ω₀ α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (hpmf : T.pmf = p₀.map e.symm)
    (sA sB sC : ℕ → Bool) (A₀ : Ω₀ → α) (B₀ : Ω₀ → β) (C₀ : Ω₀ → γ)
    (hA : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sA) ω₁ = T.proj (boolSet nv sA) ω₂ ↔ A₀ (e ω₁) = A₀ (e ω₂)))
    (hB : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sB) ω₁ = T.proj (boolSet nv sB) ω₂ ↔ B₀ (e ω₁) = B₀ (e ω₂)))
    (hC : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sC) ω₁ = T.proj (boolSet nv sC) ω₂ ↔ C₀ (e ω₁) = C₀ (e ω₂)))
    (hcmi : condMutualInfoBits p₀ A₀ B₀ C₀ = 0) :
    condMutualInfoBits T.pmf (T.proj (boolSet nv sA))
      (T.proj (boolSet nv sB)) (T.proj (boolSet nv sC)) = 0 := by
  have hsupp : ∀ ω : Fin T.cardΩ, ω ∈ T.pmf.support → e ω ∈ p₀.support := fun ω hω ↦ by
    have := (T.pmf.mem_support_iff ω).1 hω
    rw [hpmf, pmf_map_equiv_apply'] at this
    exact (p₀.mem_support_iff _).2 this
  rw [cmi_congr_of_eq_iff_on_support
    (fun ω₁ h1 ω₂ h2 ↦ hA ω₁ ω₂ (hsupp ω₁ h1) (hsupp ω₂ h2))
    (fun ω₁ h1 ω₂ h2 ↦ hB ω₁ ω₂ (hsupp ω₁ h1) (hsupp ω₂ h2))
    (fun ω₁ h1 ω₂ h2 ↦ hC ω₁ ω₂ (hsupp ω₁ h1) (hsupp ω₂ h2)), hpmf]
  exact (cmi_map_equiv p₀ e A₀ B₀ C₀).trans hcmi

lemma cmiBit_eq_zero_of_realizes {nv : ℕ} {Ω₀ α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (hpmf : T.pmf = p₀.map e.symm)
    (bit : ℕ → ℕ → Bool) (A₀ : Ω₀ → α) (B₀ : Ω₀ → β) (C₀ : Ω₀ → γ)
    (hA : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (bit 0)) ω₁ = T.proj (boolSet nv (bit 0)) ω₂ ↔ A₀ (e ω₁) = A₀ (e ω₂)))
    (hB : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (bit 1)) ω₁ = T.proj (boolSet nv (bit 1)) ω₂ ↔ B₀ (e ω₁) = B₀ (e ω₂)))
    (hC : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (bit 2)) ω₁ = T.proj (boolSet nv (bit 2)) ω₂ ↔ C₀ (e ω₁) = C₀ (e ω₂)))
    (hcmi : condMutualInfoBits p₀ A₀ B₀ C₀ = 0) :
    cmiBit T bit = 0 := by
  rw [cmiBit_eq]; exact cmi_eq_zero_of_realizes T e p₀ hpmf _ _ _ A₀ B₀ C₀ hA hB hC hcmi

lemma ce_bit_eq_zero_of_realizes {nv : ℕ} {Ω₀ α β : Type*}
    [Fintype α] [Fintype β] (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (hpmf : T.pmf = p₀.map e.symm)
    (sA sC : ℕ → Bool) (A₀ : Ω₀ → α) (C₀ : Ω₀ → β)
    (hA : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sA) ω₁ = T.proj (boolSet nv sA) ω₂ ↔ A₀ (e ω₁) = A₀ (e ω₂)))
    (hC : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sC) ω₁ = T.proj (boolSet nv sC) ω₂ ↔ C₀ (e ω₁) = C₀ (e ω₂)))
    (hce : condEntropyBits p₀ A₀ C₀ = 0) :
    cmiBit T (fun s j ↦ if s < 2 then sA j else sC j) = 0 := by
  refine cmiBit_eq_zero_of_realizes T e p₀ hpmf _ A₀ A₀ C₀ ?_ ?_ ?_ ?_
  · simpa [boolSet_eq_of_forall] using hA
  · simpa [boolSet_eq_of_forall] using hA
  · simpa [boolSet_eq_of_forall] using hC
  · rwa [← condEntropyBits_eq_condMutualInfoBits_self]

lemma mi_bit_eq_zero_of_realizes {nv : ℕ} {Ω₀ α β : Type*}
    [Fintype α] [Fintype β] (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (hpmf : T.pmf = p₀.map e.symm)
    (sA sB : ℕ → Bool) (A₀ : Ω₀ → α) (B₀ : Ω₀ → β)
    (hA : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sA) ω₁ = T.proj (boolSet nv sA) ω₂ ↔ A₀ (e ω₁) = A₀ (e ω₂)))
    (hB : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv sB) ω₁ = T.proj (boolSet nv sB) ω₂ ↔ B₀ (e ω₁) = B₀ (e ω₂)))
    (hmi : mutualInfoBits p₀ A₀ B₀ = 0) :
    cmiBit T (fun s j ↦ if s = 0 then sA j else if s = 1 then sB j else false) = 0 := by
  refine cmiBit_eq_zero_of_realizes T e p₀ hpmf _ A₀ B₀ (fun _ ↦ ()) ?_ ?_ ?_ ?_
  · simpa [boolSet_eq_of_forall] using hA
  · simpa [boolSet_eq_of_forall] using hB
  · intro _ _ _ _
    have h2 : boolSet nv (fun j ↦ if 2 = 0 then sA j else if 2 = 1 then sB j else false) = ∅ := by
      rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun _ _ ↦ rfl
    rw [h2]; exact iff_of_true (Subsingleton.elim _ _) rfl
  · rwa [← mutualInfoBits_def]

lemma cmiBit_false_eq_zero {nv : ℕ} (T : JointDiscreteTuple nv) :
    cmiBit T (fun _ _ ↦ false) = 0 := by
  rw [cmiBit_eq, boolSet_false nv, cmi_proj_empty]

lemma realizes_union {nv : ℕ} {Ω₀ α β : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (s₁ s₂ : ℕ → Bool) (X₁ : Ω₀ → α) (X₂ : Ω₀ → β)
    (h1 : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv s₁) ω₁ = T.proj (boolSet nv s₁) ω₂ ↔ X₁ (e ω₁) = X₁ (e ω₂)))
    (h2 : ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv s₂) ω₁ = T.proj (boolSet nv s₂) ω₂ ↔ X₂ (e ω₁) = X₂ (e ω₂))) :
    ∀ ω₁ ω₂, e ω₁ ∈ p₀.support → e ω₂ ∈ p₀.support →
      (T.proj (boolSet nv (fun j ↦ s₁ j || s₂ j)) ω₁ =
          T.proj (boolSet nv (fun j ↦ s₁ j || s₂ j)) ω₂ ↔
        (X₁ (e ω₁), X₂ (e ω₁)) = (X₁ (e ω₂), X₂ (e ω₂))) := fun ω₁ ω₂ he1 he2 ↦ by
  rw [proj_union_eq_iff, h1 ω₁ ω₂ he1 he2, h2 ω₁ ω₂ he1 he2, Prod.mk.injEq]

lemma realizes_concat {nv : ℕ} {Ω₀ α : Type*} (T : JointDiscreteTuple nv)
    (e : Fin T.cardΩ ≃ Ω₀) (p₀ : PMF Ω₀) (off w q : ℕ) (Z : Fin q → Ω₀ → α)
    (hZ : ∀ i : Fin q, Realizes T e p₀ (off + i.1 * w, w) (Z i)) :
    Realizes T e p₀ (off, q * w) (fun ω (i : Fin q) ↦ Z i ω) := fun ω₁ ω₂ he1 he2 ↦ by
  rw [proj_concat_eq_iff]
  constructor
  · intro heq; funext i
    have hi := congrFun heq i; rw [compressFin_eq_iff] at hi
    exact (hZ i ω₁ ω₂ he1 he2).1 hi
  · intro heq; funext i
    rw [compressFin_eq_iff]; exact (hZ i ω₁ ω₂ he1 he2).2 (congrFun heq i)

lemma predUnifEq_of_comp_inj_left {Ω α α' β : Type*} [Fintype Ω] [Fintype α]
    [Fintype α'] [Fintype β] {p : PMF Ω} {Y : Ω → α} {Z : Ω → β} {f : α → α'}
    (hf : Function.Injective f) (h : predUnifEq p (f ∘ Y) Z) : predUnifEq p Y Z := by
  rw [predUnifEq_def] at h ⊢
  rcases h with ⟨U₁, U₂, U₃, h1, h2, h3, htY, htZ⟩
  rw [supportCardRV_comp_inj p Y hf] at h1 h2 h3
  rw [predTriple_def] at htY; rcases htY with ⟨c1, c2, c3, m12, m13, m23⟩
  have hY' : predTriple p Y U₁ U₂ := by
    rw [predTriple_def]
    refine ⟨(condEntropyBits_comp_inj_left p Y _ hf).1 c1,
      (condEntropyBits_comp_inj_right p U₁ (fun ω ↦ (Y ω, U₂ ω))
        (hf.prodMap Function.injective_id)).1 c2,
      (condEntropyBits_comp_inj_right p U₂ (fun ω ↦ (Y ω, U₁ ω))
        (hf.prodMap Function.injective_id)).1 c3, ?_, ?_, m23⟩
    · rw [mutualInfoBits_def] at m12 ⊢
      exact (condMutualInfoBits_comp_inj_left p Y U₁ _ hf).1 m12
    · rw [mutualInfoBits_def] at m13 ⊢
      exact (condMutualInfoBits_comp_inj_left p Y U₂ _ hf).1 m13
  exact ⟨U₁, U₂, U₃, h1, h2, h3, hY', htZ⟩

end SupportHelpers

end Papers.arxiv_2408_02550
