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

public import Papers.arxiv_2407_17692.PrimeSets

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Additive Prime Spectra and Characterization of $k$-Maximal Submagmas

This module formalizes the additive prime spectrum $\mathbf{Spec}_+(X)$, the exact chain-length
equality $\mathrm{length}(\mathbf{Spec}_+(\mathfrak{p})) = |\mathfrak{p}|$, and the
characterization of $k$-maximal submagmas of `FreeAddMagma Unit` via $|N^\complement| = k$ in
Section 6 of
Carles Cardó, *Arithmetic and $k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.AddPrimeSpectrum`,
  `FreeAddMagma.AddPrimeSpectrum.instCompleteLattice`,
  `FreeAddMagma.iciSubmagmaOrderIsoDualSpectrum`
- `FreeAddMagma.krullDim_addPrimeSpectrum_of_finite`,
  `FreeAddMagma.coheight_eq_encard_compl`,
  `FreeAddMagma.isKMaximal_iff_encard_compl_eq`,
  `FreeAddMagma.isKMaximal_iff_finite_and_ncard_compl_eq`,
  `FreeAddMagma.isKMaximal_and_ncard_Ioo_complSubmagma_example_three`

## Source correspondence

- `\label{SpectraExample}`: `FreeAddMagma.AddPrimeSpectrum`,
  `FreeAddMagma.isKMaximal_and_ncard_Ioo_complSubmagma_example_three`.
- `\label{LemaLong}`: `FreeAddMagma.krullDim_addPrimeSpectrum_of_finite`,
  `FreeAddMagma.chainHeight_addPrimeSpectrum`, `FreeAddMagma.coheight_eq_encard_compl`.
- `\label{KMaximalArePrime}`: `FreeAddMagma.isKMaximal_iff_encard_compl_eq`,
  `FreeAddMagma.isKMaximal_iff_finite_and_ncard_compl_eq`.

## Formalization Notes

- **Open-interval cardinality vs chain length (`\label{SpectraExample}`, line 680,
  `arXiv:2407.17692v1`)**: For $N = \{1, 3_-, 5_+\}^\complement$, $N$ is $3$-maximal while
  $|(N, \mathbb{M})| = 3 \neq 2$ (`isKMaximal_and_ncard_Ioo_complSubmagma_example_three`).
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

namespace FreeAddMagma
open _root_.FreeAddMagma

private theorem ne_of_length_ne {x y : FreeAddMagma Unit} (h : x.length ≠ y.length) : x ≠ y :=
  fun heq ↦ h (congrArg length heq)
private theorem len_left3 : (leftComb 3).length = 3 := length_leftComb (by omega)
private theorem len_right5 : (rightComb 5).length = 5 := length_rightComb (by omega)
private theorem len_two_sq : ((two : FreeAddMagma Unit) ^ 2).length = 4 := by
  rw [length_pow, length_two]; rfl

/-! ### Part 4: Prime spectrum $\mathbf{Spec}_+(X)$, exact length, and $k$-maximal submagmas -/

/-- The additive prime spectrum $\mathbf{Spec}_+(X) = \{\mathfrak{q} \subseteq X \mid
\mathfrak{q} \text{ is prime}\}$ of a subset `X` of `FreeAddMagma Unit`. -/
def AddPrimeSpectrum (X : Set (FreeAddMagma Unit)) : Type :=
  {q : Set (FreeAddMagma Unit) // q ⊆ X ∧ AddMagma.IsAddPrimeSet q}

namespace AddPrimeSpectrum

@[ext] theorem ext {X : Set (FreeAddMagma Unit)} {q₁ q₂ : AddPrimeSpectrum X}
    (h : q₁.1 = q₂.1) : q₁ = q₂ := Subtype.ext h

/-- Inclusion partial order on `AddPrimeSpectrum X` (`q₁ ≤ q₂ ↔ q₁.1 ⊆ q₂.1`). -/
instance instPartialOrder (X : Set (FreeAddMagma Unit)) : PartialOrder (AddPrimeSpectrum X) :=
  PartialOrder.lift (fun q : AddPrimeSpectrum X ↦ q.1) fun _ _ ↦ Subtype.ext
@[simp] theorem le_iff {X : Set (FreeAddMagma Unit)} {q₁ q₂ : AddPrimeSpectrum X} :
    q₁ ≤ q₂ ↔ q₁.1 ⊆ q₂.1 := Iff.rfl
@[simp] theorem lt_iff {X : Set (FreeAddMagma Unit)} {q₁ q₂ : AddPrimeSpectrum X} :
    q₁ < q₂ ↔ q₁.1 ⊂ q₂.1 := Iff.rfl

/-- `AddPrimeSpectrum X` forms a complete lattice ordered by inclusion, with `⊥ = ∅`, `⊔` and
`sSup` given by setwise union, and `⊓` and `sInf` given by the union of all prime subsets
contained in the setwise intersection. -/
instance instCompleteLattice (X : Set (FreeAddMagma Unit)) :
    CompleteLattice (AddPrimeSpectrum X) where
  __ := instPartialOrder X
  sup q₁ q₂ := ⟨q₁.1 ∪ q₂.1, Set.union_subset q₁.2.1 q₂.2.1, q₁.2.2.union q₂.2.2⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  inf q₁ q₂ := ⟨⋃₀ {r | r ⊆ q₁.1 ∩ q₂.1 ∧ AddMagma.IsAddPrimeSet r},
    Set.sUnion_subset fun _ hr ↦ hr.1.trans (Set.inter_subset_left.trans q₁.2.1),
    AddMagma.isAddPrimeSet_sUnion fun _ hr ↦ hr.2⟩
  inf_le_left _ _ := Set.sUnion_subset fun _ hr ↦ hr.1.trans Set.inter_subset_left
  inf_le_right _ _ := Set.sUnion_subset fun _ hr ↦ hr.1.trans Set.inter_subset_right
  le_inf q _ _ h₁ h₂ := Set.subset_sUnion_of_mem ⟨Set.subset_inter h₁ h₂, q.2.2⟩
  sSup S := ⟨⋃ q ∈ S, q.1, Set.iUnion₂_subset fun q _ ↦ q.2.1,
    AddMagma.isAddPrimeSet_iUnion fun q ↦ AddMagma.isAddPrimeSet_iUnion fun _ ↦ q.2.2⟩
  isLUB_sSup _ :=
    ⟨fun _ hq ↦ Set.subset_biUnion_of_mem hq, fun _ hb ↦ Set.iUnion₂_subset fun _ hq ↦ hb hq⟩
  sInf S := ⟨⋃₀ {r | r ⊆ X ∧ (∀ q ∈ S, r ⊆ q.1) ∧ AddMagma.IsAddPrimeSet r},
    Set.sUnion_subset fun _ hr ↦ hr.1, AddMagma.isAddPrimeSet_sUnion fun _ hr ↦ hr.2.2⟩
  isGLB_sInf _ := ⟨fun _ hq ↦ Set.sUnion_subset fun _ hr ↦ hr.2.1 _ hq,
    fun q hb ↦ Set.subset_sUnion_of_mem ⟨q.2.1, fun _ hq ↦ hb hq, q.2.2⟩⟩
  top := ⟨⋃₀ {r | r ⊆ X ∧ AddMagma.IsAddPrimeSet r},
    Set.sUnion_subset fun _ hr ↦ hr.1, AddMagma.isAddPrimeSet_sUnion fun _ hr ↦ hr.2⟩
  le_top q := Set.subset_sUnion_of_mem ⟨q.2.1, q.2.2⟩
  bot := ⟨∅, Set.empty_subset X, AddMagma.isAddPrimeSet_empty⟩
  bot_le _ := Set.empty_subset _

theorem coe_bot (X : Set (FreeAddMagma Unit)) : (⊥ : AddPrimeSpectrum X).1 = ∅ := rfl
theorem coe_sup {X : Set (FreeAddMagma Unit)} (q₁ q₂ : AddPrimeSpectrum X) :
    (q₁ ⊔ q₂).1 = q₁.1 ∪ q₂.1 := rfl
theorem coe_sSup {X : Set (FreeAddMagma Unit)} (S : Set (AddPrimeSpectrum X)) :
    (sSup S).1 = ⋃ q ∈ S, q.1 := rfl

/-- For any nonempty family `S` in `AddPrimeSpectrum X`, `(sInf S).1` is the union of all
additive prime subsets contained in `⋂ q ∈ S, q.1`. -/
theorem coe_sInf_of_nonempty {X : Set (FreeAddMagma Unit)} {S : Set (AddPrimeSpectrum X)}
    (hS : S.Nonempty) : (sInf S).1 =
      ⋃₀ {r : Set (FreeAddMagma Unit) | r ⊆ (⋂ q ∈ S, q.1) ∧ AddMagma.IsAddPrimeSet r} := by
  obtain ⟨q₀, hq₀⟩ := hS; refine congrArg Set.sUnion (Set.ext fun r ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.subset_iInter₂_iff]
  exact ⟨fun ⟨_, hall, hr⟩ ↦ ⟨hall, hr⟩, fun ⟨hall, hr⟩ ↦ ⟨(hall q₀ hq₀).trans q₀.2.1, hall, hr⟩⟩
/-- When `p` is an additive prime set, `(⊤ : AddPrimeSpectrum p)` has carrier `p`. -/
theorem top_eq_of_isAddPrimeSet {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p) :
    (⊤ : AddPrimeSpectrum p) = ⟨p, Set.Subset.rfl, hp⟩ :=
  ext <| le_antisymm (Set.sUnion_subset fun _ hr ↦ hr.1)
    (Set.subset_sUnion_of_mem ⟨Set.Subset.rfl, hp⟩)
theorem coe_top_of_isAddPrimeSet {p : Set (FreeAddMagma Unit)} (hp : AddMagma.IsAddPrimeSet p) :
    (⊤ : AddPrimeSpectrum p).1 = p :=
  congrArg (fun r : AddPrimeSpectrum p ↦ r.1) (top_eq_of_isAddPrimeSet hp)
private def monoOrderEmbedding {X Y : Set (FreeAddMagma Unit)} (hXY : X ⊆ Y) :
    AddPrimeSpectrum X ↪o AddPrimeSpectrum Y where
  toFun q := ⟨q.1, q.2.1.trans hXY, q.2.2⟩
  inj' _ _ h := ext (congrArg (fun r : AddPrimeSpectrum Y ↦ r.1) h)
  map_rel_iff' := Iff.rfl
private theorem finite_of_finite {X : Set (FreeAddMagma Unit)} (hX : X.Finite) :
    Finite (AddPrimeSpectrum X) := by
  have : Finite X := hX
  refine Finite.of_injective (fun q : AddPrimeSpectrum X ↦ (Subtype.val ⁻¹' q.1 : Set X)) ?_
  intro q₁ q₂ h; ext z
  exact ⟨fun hz ↦ (Set.ext_iff.mp h ⟨z, q₁.2.1 hz⟩).mp hz,
    fun hz ↦ (Set.ext_iff.mp h ⟨z, q₂.2.1 hz⟩).mpr hz⟩

end AddPrimeSpectrum

/-- Removing a `≤`-maximal element `a` from an additive prime set `p` of `FreeAddMagma Unit`
yields an additive prime set `p \ {a}`. -/
theorem isAddPrimeSet_diff_singleton_of_maximal {p : Set (FreeAddMagma Unit)}
    {a : FreeAddMagma Unit} (hp : AddMagma.IsAddPrimeSet p) (ha : Maximal (· ∈ p) a) :
    AddMagma.IsAddPrimeSet (p \ {a}) := by
  rintro x y ⟨hxyp, _⟩; rcases hp hxyp with hx | hy
  · refine Or.inl ⟨hx, fun hxa ↦ ?_⟩; subst hxa
    exact (lt_add_left x y).not_ge (ha.2 hxyp (le_add_left x y))
  · refine Or.inr ⟨hy, fun hya ↦ ?_⟩; subst hya
    exact (lt_add_right x y).not_ge (ha.2 hxyp (le_add_right x y))
/-- Intersecting any additive prime set `p` of `FreeAddMagma Unit` with `subtreeSeg x` gives a
finite additive prime subset of `p`. -/
theorem isAddPrimeSet_and_finite_inter_subtreeSeg {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (x : FreeAddMagma Unit) :
    AddMagma.IsAddPrimeSet (p ∩ subtreeSeg x) ∧ (p ∩ subtreeSeg x).Finite :=
  ⟨hp.inter_isAddClosedSet (isAddClosedSet_subtreeSeg x),
    (finite_subtreeSeg x).subset Set.inter_subset_right⟩
private theorem exists_ltSeries_addPrimeSpectrum_of_ncard :
    ∀ (n : ℕ) {p : Set (FreeAddMagma Unit)}, AddMagma.IsAddPrimeSet p → p.Finite → p.ncard = n →
      ∃ s : LTSeries (AddPrimeSpectrum p), s.length = n ∧ s.last.1 = p := by
  intro n; induction n with
  | zero => intro p hp _ _; exact ⟨RelSeries.singleton _ ⟨p, Set.Subset.rfl, hp⟩, rfl, rfl⟩
  | succ m ih =>
    intro p hp hfin hcard
    obtain ⟨a, ha⟩ := hfin.exists_maximal (Set.nonempty_of_ncard_ne_zero (by omega))
    have hp' := isAddPrimeSet_diff_singleton_of_maximal hp ha
    have hcard' : (p \ {a}).ncard = m := by
      rw [Set.ncard_sdiff_singleton_of_mem ha.1, hcard]; rfl
    obtain ⟨s', hlen', hlast'⟩ := ih hp' hfin.sdiff hcard'
    let incl := AddPrimeSpectrum.monoOrderEmbedding (Set.sdiff_subset (s := p) (t := {a}))
    let s₁ := s'.map incl incl.strictMono
    let topP : AddPrimeSpectrum p := ⟨p, Set.Subset.rfl, hp⟩
    have hlt : s₁.last < topP := by
      rw [AddPrimeSpectrum.lt_iff]
      have hl1 : s₁.last.1 = p \ {a} := hlast'
      rw [hl1]; exact ⟨Set.sdiff_subset, fun hsub ↦ (hsub ha.1).2 rfl⟩
    exact ⟨s₁.snoc topP hlt, by simp [s₁, hlen'],
      congrArg (fun r : AddPrimeSpectrum p ↦ r.1) (RelSeries.last_snoc s₁ topP hlt)⟩

private theorem le_apply_of_strictMono_fin {n : ℕ} {g : Fin (n + 1) → ℕ} (hg : StrictMono g) :
    ∀ k (hk : k < n + 1), k ≤ g ⟨k, hk⟩
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
      have ih := le_apply_of_strictMono_fin hg k (Nat.lt_of_succ_lt hk)
      have hstep := hg (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (n + 1)) < ⟨k + 1, hk⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      omega

/-- For every finite additive prime set `p` in `FreeAddMagma Unit`, the length (Krull dimension)
of `AddPrimeSpectrum p` equals `p.ncard`. -/
theorem krullDim_addPrimeSpectrum_of_finite {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hfin : p.Finite) :
    Order.krullDim (AddPrimeSpectrum p) = (p.ncard : WithBot ℕ∞) := by
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · let g : Fin (s.length + 1) → ℕ := fun i ↦ (s i).1.ncard
    have hg : StrictMono g := fun i j hij ↦
      Set.ncard_lt_ncard (AddPrimeSpectrum.lt_iff.mp (s.strictMono hij)) (hfin.subset (s j).2.1)
    have h1 : s.length ≤ g (Fin.last s.length) :=
      le_apply_of_strictMono_fin hg s.length (Nat.lt_succ_self s.length)
    exact mod_cast h1.trans (Set.ncard_le_ncard s.last.2.1 hfin)
  · rw [Order.le_krullDim_iff]
    obtain ⟨s, hlen, _⟩ := exists_ltSeries_addPrimeSpectrum_of_ncard p.ncard hp hfin rfl
    exact ⟨s, hlen⟩

private theorem exists_ltSeries_of_finite_isChain {α : Type*} [PartialOrder α] :
    ∀ (m : ℕ) {C : Set α}, C.Finite → IsChain (· ≤ ·) C → C.ncard = m + 1 →
      ∃ s : LTSeries α, (∀ i, s i ∈ C) ∧ s.length = m := by
  intro m; induction m with
  | zero =>
    intro C _ _ hcard
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hcard]; exact Nat.succ_ne_zero 0)
    exact ⟨RelSeries.singleton _ x, fun _ ↦ hx, rfl⟩
  | succ k ih =>
    intro C hfin hchain hcard
    obtain ⟨a, ha⟩ := hfin.exists_maximal
      (Set.nonempty_of_ncard_ne_zero (by rw [hcard]; exact Nat.succ_ne_zero _))
    have hcard' : (C \ {a}).ncard = k + 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem ha.1, hcard]; rfl
    obtain ⟨s', hmem', hlen'⟩ := ih hfin.sdiff (hchain.mono Set.sdiff_subset) hcard'
    have hlast_mem : s'.last ∈ C \ {a} := hmem' (Fin.last s'.length)
    have hlt : s'.last < a := by
      rcases hchain hlast_mem.1 ha.1 hlast_mem.2 with hle | hge
      exacts [lt_of_le_of_ne hle hlast_mem.2,
        (hlast_mem.2 (le_antisymm (ha.2 hlast_mem.1 hge) hge)).elim]
    refine ⟨s'.snoc a hlt, fun i ↦ ?_, by simp [hlen']⟩
    have hi : (s'.snoc a hlt) i ∈ s'.snoc a hlt := ⟨i, rfl⟩
    rcases RelSeries.mem_snoc.mp hi with ⟨j, hj⟩ | heq
    · rw [← hj]; exact (hmem' j).1
    · rw [heq]; exact ha.1

/-- For every finite additive prime set `p` in `FreeAddMagma Unit`, the maximal chain cardinality
`chainHeight` of `AddPrimeSpectrum p` equals `p.encard + 1`. -/
theorem chainHeight_addPrimeSpectrum {p : Set (FreeAddMagma Unit)}
    (hp : AddMagma.IsAddPrimeSet p) (hfin : p.Finite) :
    (Set.univ : Set (AddPrimeSpectrum p)).chainHeight (· ≤ ·) = p.encard + 1 := by
  have : Finite (AddPrimeSpectrum p) := AddPrimeSpectrum.finite_of_finite hfin
  rw [← hfin.cast_ncard_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨C, _, hCeq, hCchain⟩ := Set.exists_eq_chainHeight_of_finite
      (Set.univ : Set (AddPrimeSpectrum p)) (· ≤ ·) Set.finite_univ
    rw [← hCeq]
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp
    · have hCfin : C.Finite := Set.toFinite C
      have hpos : 0 < C.ncard := (Set.ncard_pos hCfin).mpr hCne
      obtain ⟨s, _, hlen⟩ := exists_ltSeries_of_finite_isChain (C.ncard - 1) hCfin hCchain
        (Nat.sub_add_cancel hpos).symm
      have hsle : (s.length : WithBot ℕ∞) ≤ (p.ncard : WithBot ℕ∞) :=
        krullDim_addPrimeSpectrum_of_finite hp hfin ▸ Order.LTSeries.length_le_krullDim s
      have hnat : s.length ≤ p.ncard := Nat.cast_le.mp hsle
      rw [← hCfin.cast_ncard_eq]; exact mod_cast (by omega : C.ncard ≤ p.ncard + 1)
  · obtain ⟨s, hlen, _⟩ := exists_ltSeries_addPrimeSpectrum_of_ncard p.ncard hp hfin rfl
    have hchain : IsChain (· ≤ ·) (Set.range s) := fun _ ⟨i, h₁⟩ _ ⟨j, h₂⟩ _ ↦
      h₁ ▸ h₂ ▸ (le_total i j).imp (fun hij ↦ s.monotone hij) (fun hji ↦ s.monotone hji)
    have hcard : (Set.range s).encard = (p.ncard : ℕ∞) + 1 := by
      rw [← Set.image_univ, s.strictMono.injective.encard_image, ← Finset.coe_univ,
        Set.encard_coe_eq_coe_finsetCard, Finset.card_fin, hlen]
      norm_cast
    rw [← hcard]; exact Set.encard_le_chainHeight_of_isChain _ _ (Set.subset_univ _) hchain

/-- Order isomorphism between `Set.Ici N` in `AddSubsemigroup (FreeAddMagma Unit)` and
`(AddPrimeSpectrum ((N : Set _)ᶜ))ᵒᵈ`. -/
def iciSubmagmaOrderIsoDualSpectrum (N : AddSubsemigroup (FreeAddMagma Unit)) :
    Set.Ici N ≃o (AddPrimeSpectrum ((N : Set (FreeAddMagma Unit))ᶜ))ᵒᵈ where
  toFun M := OrderDual.toDual ⟨(M.1 : Set _)ᶜ, fun _ hxM hxN ↦ hxM (M.2 hxN),
    AddMagma.isAddPrimeSet_compl_coe M.1⟩
  invFun q := ⟨AddMagma.complSubmagma (OrderDual.ofDual q).2.2,
    fun _ hxN hxnot ↦ (OrderDual.ofDual q).2.1 hxnot hxN⟩
  left_inv M := Subtype.ext <| SetLike.ext fun x ↦ by
    change x ∈ ((M.1 : Set (FreeAddMagma Unit))ᶜ)ᶜ ↔ x ∈ M.1; rw [compl_compl, SetLike.mem_coe]
  right_inv q := OrderDual.toDual_inj.mpr <| AddPrimeSpectrum.ext <|
    compl_compl (OrderDual.ofDual q).1
  map_rel_iff' := ⟨fun h _ hx₁ ↦ by_contra fun hx₂ ↦ h hx₂ hx₁, fun h _ hx₂ hx₁ ↦ hx₂ (h hx₁)⟩
/-- Unconditional coheight formula on `AddSubsemigroup (FreeAddMagma Unit)`: for every submagma
`N` (with finite or infinite complement), `Order.coheight N` equals `(Nᶜ).encard`. -/
theorem coheight_eq_encard_compl (N : AddSubsemigroup (FreeAddMagma Unit)) :
    Order.coheight N = ((N : Set (FreeAddMagma Unit))ᶜ).encard := by
  let p : Set (FreeAddMagma Unit) := (N : Set (FreeAddMagma Unit))ᶜ
  have hp : AddMagma.IsAddPrimeSet p := AddMagma.isAddPrimeSet_compl_coe N
  rw [← WithBot.coe_inj, Order.coheight_eq_krullDim_Ici,
    Order.krullDim_eq_of_orderIso (iciSubmagmaOrderIsoDualSpectrum N), Order.krullDim_orderDual]
  by_cases hfin : p.Finite
  · rw [krullDim_addPrimeSpectrum_of_finite hp hfin, ← hfin.cast_ncard_eq, WithBot.coe_natCast]
  · have hinf : p.Infinite := hfin
    rw [Set.encard_eq_top_iff.mpr hinf, WithBot.coe_top]
    refine ENat.WithBot.eq_top_iff_forall_ge.mpr fun n ↦ ?_
    obtain ⟨A, hAp, hAcard⟩ := hinf.exists_subset_card_eq n
    let q : Set (FreeAddMagma Unit) := p ∩ subtreeSegSet (A : Set (FreeAddMagma Unit))
    have hq_prime := hp.inter_isAddClosedSet (isAddClosedSet_subtreeSegSet (A : Set _))
    have hq_fin : q.Finite :=
      (A.finite_toSet.biUnion fun x _ ↦ finite_subtreeSeg x).subset Set.inter_subset_right
    have hn_le : n ≤ q.ncard := by
      have hAn : (A : Set (FreeAddMagma Unit)).ncard = n := by rw [Set.ncard_coe_finset, hAcard]
      exact hAn ▸ Set.ncard_le_ncard (Set.subset_inter hAp (subset_subtreeSegSet _)) hq_fin
    calc (n : WithBot ℕ∞)
      _ ≤ (q.ncard : WithBot ℕ∞) := mod_cast hn_le
      _ = Order.krullDim (AddPrimeSpectrum q) :=
          (krullDim_addPrimeSpectrum_of_finite hq_prime hq_fin).symm
      _ ≤ Order.krullDim (AddPrimeSpectrum p) :=
          Order.krullDim_le_of_orderEmbedding
            (AddPrimeSpectrum.monoOrderEmbedding Set.inter_subset_left)

/-- A submagma `N` of `FreeAddMagma Unit` is $k$-maximal iff `(Nᶜ).encard = k`. -/
theorem isKMaximal_iff_encard_compl_eq {N : AddSubsemigroup (FreeAddMagma Unit)} {k : ℕ} :
    Order.IsKMaximal N k ↔ ((N : Set (FreeAddMagma Unit))ᶜ).encard = k := by
  rw [Order.isKMaximal_iff, coheight_eq_encard_compl]
/-- A submagma `N` of `FreeAddMagma Unit` is $k$-maximal iff `Nᶜ` is finite and
`(Nᶜ).ncard = k`. -/
theorem isKMaximal_iff_finite_and_ncard_compl_eq {N : AddSubsemigroup (FreeAddMagma Unit)}
    {k : ℕ} : Order.IsKMaximal N k ↔
      ((N : Set (FreeAddMagma Unit))ᶜ).Finite ∧ ((N : Set (FreeAddMagma Unit))ᶜ).ncard = k := by
  rw [isKMaximal_iff_encard_compl_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hfin, hcard⟩ ↦ by rw [← hcard, hfin.cast_ncard_eq]⟩
  have hfin : ((N : Set (FreeAddMagma Unit))ᶜ).Finite :=
    Set.encard_ne_top_iff.mp (h ▸ ENat.natCast_ne_top k)
  exact ⟨hfin, Nat.cast_inj.mp (hfin.cast_ncard_eq.trans h)⟩

/-! #### Benchmark spectrum lengths, widths, and intermediate submagma counts -/

private theorem antichainWidthENat_le_two_of_univ_subset_chain_union {P : Type*} [Preorder P]
    (C₁ C₂ : Set P) (h₁ : IsChain (· ≤ ·) C₁) (h₂ : IsChain (· ≤ ·) C₂)
    (hcov : (Set.univ : Set P) ⊆ C₁ ∪ C₂) : Order.antichainWidthENat P ≤ 2 := by
  refine Order.antichainWidthENat_le_iff.mpr fun A hA ↦ ?_
  have hsub : A ⊆ (A ∩ C₁) ∪ (A ∩ C₂) := fun x hx ↦
    (hcov (Set.mem_univ x)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)
  calc A.encard
    _ ≤ ((A ∩ C₁) ∪ (A ∩ C₂)).encard := Set.encard_le_encard hsub
    _ ≤ (A ∩ C₁).encard + (A ∩ C₂).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add
        (Set.encard_le_one_iff_subsingleton.mpr
          (inter_subsingleton_of_isAntichain_of_isChain hA h₁))
        (Set.encard_le_one_iff_subsingleton.mpr
          (inter_subsingleton_of_isAntichain_of_isChain hA h₂))
    _ = 2 := rfl

private theorem two_le_antichainWidthENat_of_incomp {P : Type*} [Preorder P] (a b : P)
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) : 2 ≤ Order.antichainWidthENat P := by
  have hne : a ≠ b := fun h ↦ hab h.le
  rw [← Set.encard_pair hne]
  exact Order.encard_le_antichainWidthENat <| isAntichain_insert.mpr
    ⟨IsAntichain.singleton, fun _ hc _ ↦ Set.mem_singleton_iff.mp hc ▸ ⟨hab, hba⟩⟩

private theorem one_ne_left3 : (1 : FreeAddMagma Unit) ≠ leftComb 3 :=
  ne_of_length_ne (by rw [length_one, len_left3]; decide)
private theorem one_ne_right5 : (1 : FreeAddMagma Unit) ≠ rightComb 5 :=
  ne_of_length_ne (by rw [length_one, len_right5]; decide)
private theorem left3_ne_right5 : leftComb 3 ≠ rightComb 5 :=
  ne_of_length_ne (by rw [len_left3, len_right5]; decide)

private theorem ncard_example_three :
    ({1, leftComb 3, rightComb 5} : Set (FreeAddMagma Unit)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    one_ne_left3, one_ne_right5, or_self, not_false_eq_true]),
    Set.ncard_insert_of_notMem (by simp only [Set.mem_singleton_iff, left3_ne_right5,
    not_false_eq_true]), Set.ncard_singleton]

private theorem mem_example_three_cases
    (q : AddPrimeSpectrum ({1, leftComb 3, rightComb 5} : Set (FreeAddMagma Unit))) :
    q.1 = ∅ ∨ q.1 = {1} ∨ q.1 = {1, leftComb 3} ∨ q.1 = {1, rightComb 5} ∨
      q.1 = {1, leftComb 3, rightComb 5} := by
  rcases q.1.eq_empty_or_nonempty with h0 | hne
  · exact Or.inl h0
  · have h1 := one_mem_of_isAddPrimeSet q.2.2 hne
    by_cases h3 : leftComb 3 ∈ q.1 <;> by_cases h5 : rightComb 5 ∈ q.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Set.ext fun x ↦ ⟨fun hx ↦ q.2.1 hx,
        by rintro (rfl | rfl | rfl) <;> assumption⟩))))
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ ?_,
        by rintro (rfl | rfl) <;> assumption⟩)))
      rcases q.2.1 hx with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr rfl, (h5 hx).elim]
    · refine Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ ?_,
        by rintro (rfl | rfl) <;> assumption⟩))))
      rcases q.2.1 hx with rfl | rfl | rfl; exacts [Or.inl rfl, (h3 hx).elim, Or.inr rfl]
    · refine Or.inr (Or.inl (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ h1⟩))
      rcases q.2.1 hx with rfl | rfl | rfl; exacts [rfl, (h3 hx).elim, (h5 hx).elim]

/-- The spectrum of `{1, leftComb 3, rightComb 5}` has length `3`. -/
theorem krullDim_addPrimeSpectrum_example_three :
    Order.krullDim (AddPrimeSpectrum ({1, leftComb 3, rightComb 5} : Set (FreeAddMagma Unit))) =
      3 := by
  rw [krullDim_addPrimeSpectrum_of_finite isAddPrimeSet_example_three (Set.toFinite _),
    ncard_example_three]; rfl

/-- The spectrum of `{1, leftComb 3, rightComb 5}` has width `2`. -/
theorem antichainWidthENat_addPrimeSpectrum_example_three :
    Order.antichainWidthENat
      (AddPrimeSpectrum ({1, leftComb 3, rightComb 5} : Set (FreeAddMagma Unit))) = 2 := by
  let P := AddPrimeSpectrum ({1, leftComb 3, rightComb 5} : Set (FreeAddMagma Unit))
  let qL : P := ⟨{1, leftComb 3}, by rintro _ (rfl | rfl) <;> simp,
    isAddPrimeSet_pair_one_leftComb_three⟩
  let qR : P := ⟨{1, rightComb 5}, by rintro _ (rfl | rfl) <;> simp,
    isAddPrimeSet_pair_one_rightComb_five⟩
  refine le_antisymm ?_ (two_le_antichainWidthENat_of_incomp qL qR ?_ ?_)
  · refine antichainWidthENat_le_two_of_univ_subset_chain_union
      {q : P | q.1 = ∅ ∨ q.1 = {1} ∨ q.1 = {1, leftComb 3} ∨
        q.1 = {1, leftComb 3, rightComb 5}} {qR} ?_
      (fun _ ha _ hb hne ↦ False.elim (hne (ha.trans hb.symm))) fun q _ ↦ ?_
    · intro a ha b hb _; dsimp only; rw [AddPrimeSpectrum.le_iff, AddPrimeSpectrum.le_iff]
      rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        rw [ha, hb] <;> simp [Set.insert_subset_iff]
    · rcases mem_example_three_cases q with h0 | h1 | h3 | h5 | hall
      exacts [Or.inl (Or.inl h0), Or.inl (Or.inr (Or.inl h1)),
        Or.inl (Or.inr (Or.inr (Or.inl h3))), Or.inr (AddPrimeSpectrum.ext h5),
        Or.inl (Or.inr (Or.inr (Or.inr hall)))]
  · rw [AddPrimeSpectrum.le_iff]
    exact fun h ↦ (h (Or.inr rfl)).elim (one_ne_left3 ∘ Eq.symm) left3_ne_right5
  · rw [AddPrimeSpectrum.le_iff]
    exact fun h ↦ (h (Or.inr rfl)).elim (one_ne_right5 ∘ Eq.symm) (left3_ne_right5 ∘ Eq.symm)

/-- For $N = \{1, 3_-, 5_+\}^\complement$, `N` is $3$-maximal in
`AddSubsemigroup (FreeAddMagma Unit)`, while `Set.Ioo N ⊤` is finite of cardinality `3 ≠ 3 - 1`. -/
theorem isKMaximal_and_ncard_Ioo_complSubmagma_example_three :
    let N := AddMagma.complSubmagma isAddPrimeSet_example_three
    Order.IsKMaximal N 3 ∧ (Set.Ioo N ⊤).Finite ∧ (Set.Ioo N ⊤).ncard = 3 ∧
      (Set.Ioo N ⊤).ncard ≠ 3 - 1 := by
  dsimp only
  let p : Set (FreeAddMagma Unit) := {1, leftComb 3, rightComb 5}
  let N := AddMagma.complSubmagma isAddPrimeSet_example_three
  have hcompl : (N : Set (FreeAddMagma Unit))ᶜ = p := compl_compl p
  have hkmax : Order.IsKMaximal N 3 := isKMaximal_iff_finite_and_ncard_compl_eq.mpr
    ⟨hcompl ▸ Set.toFinite p, hcompl.symm ▸ ncard_example_three⟩
  let S₁ := AddMagma.complSubmagma isAddPrimeSet_singleton_one
  let S₂ := AddMagma.complSubmagma isAddPrimeSet_pair_one_leftComb_three
  let S₃ := AddMagma.complSubmagma isAddPrimeSet_pair_one_rightComb_five
  have h5notL : rightComb 5 ∉ ({1, leftComb 3} : Set (FreeAddMagma Unit)) := by
    rintro (h1 | h3); exacts [one_ne_right5.symm h1, left3_ne_right5 h3.symm]
  have h3notR : leftComb 3 ∉ ({1, rightComb 5} : Set (FreeAddMagma Unit)) := by
    rintro (h1 | h5); exacts [one_ne_left3.symm h1, left3_ne_right5 h5]
  have htop : (⊤ : AddSubsemigroup (FreeAddMagma Unit)) =
      AddMagma.complSubmagma AddMagma.isAddPrimeSet_empty := SetLike.ext fun _ ↦ by simp
  have hmemIoo : ∀ {r : Set (FreeAddMagma Unit)} (hr : AddMagma.IsAddPrimeSet r),
      r ⊆ p → r.Nonempty → (∃ z ∈ p, z ∉ r) → AddMagma.complSubmagma hr ∈ Set.Ioo N ⊤ :=
    fun hr hrp ⟨w, hw⟩ ⟨z, hzp, hzr⟩ ↦
      ⟨lt_of_le_of_ne ((AddMagma.complSubmagma_le_complSubmagma_iff _ _).mpr hrp) fun h ↦
        hzr ((Set.ext_iff.mp ((AddMagma.complSubmagma_inj _ _).mp h) z).mp hzp),
        lt_top_iff_ne_top.mpr fun h ↦ Set.notMem_empty w
          ((Set.ext_iff.mp ((AddMagma.complSubmagma_inj _ _).mp (h.trans htop)) w).mp hw)⟩
  have hIoo : Set.Ioo N ⊤ = {S₁, S₂, S₃} := by
    ext M
    have hM : M = AddMagma.complSubmagma (AddMagma.isAddPrimeSet_compl_coe M) :=
      SetLike.ext fun _ ↦ by simp
    simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hNM, hMtop⟩ ↦ ?_, ?_⟩
    · let q : AddPrimeSpectrum p := ⟨(M : Set _)ᶜ, hcompl ▸ Set.compl_subset_compl.mpr hNM.le,
        AddMagma.isAddPrimeSet_compl_coe M⟩
      rcases mem_example_three_cases q with h0 | h1 | h3 | h5 | hall
      · exact (hMtop.ne (hM.trans (htop.symm ▸ (AddMagma.complSubmagma_inj _ _).mpr h0))).elim
      · exact Or.inl (hM.trans ((AddMagma.complSubmagma_inj _ _).mpr h1))
      · exact Or.inr (Or.inl (hM.trans ((AddMagma.complSubmagma_inj _ _).mpr h3)))
      · exact Or.inr (Or.inr (hM.trans ((AddMagma.complSubmagma_inj _ _).mpr h5)))
      · exact (hNM.ne (hM.trans ((AddMagma.complSubmagma_inj _ _).mpr hall)).symm).elim
    · rintro (rfl | rfl | rfl)
      · exact hmemIoo _ (by simp [p]) ⟨1, rfl⟩ ⟨leftComb 3, Or.inr (Or.inl rfl), one_ne_left3.symm⟩
      · exact hmemIoo _ (by rintro _ (rfl | rfl) <;> simp [p]) ⟨1, Or.inl rfl⟩
          ⟨rightComb 5, Or.inr (Or.inr rfl), h5notL⟩
      · exact hmemIoo _ (by rintro _ (rfl | rfl) <;> simp [p]) ⟨1, Or.inl rfl⟩
          ⟨leftComb 3, Or.inr (Or.inl rfl), h3notR⟩
  have h12 : S₁ ≠ S₂ := fun h ↦
    one_ne_left3.symm ((Set.ext_iff.mp ((AddMagma.complSubmagma_inj _ _).mp h) _).mpr (Or.inr rfl))
  have h13 : S₁ ≠ S₃ := fun h ↦
    one_ne_right5.symm ((Set.ext_iff.mp ((AddMagma.complSubmagma_inj _ _).mp h) _).mpr (Or.inr rfl))
  have h23 : S₂ ≠ S₃ := fun h ↦
    h3notR ((Set.ext_iff.mp ((AddMagma.complSubmagma_inj _ _).mp h) _).mp (Or.inr rfl))
  have hcard : (Set.Ioo N ⊤).ncard = 3 := by
    rw [hIoo, Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
  exact ⟨hkmax, hIoo ▸ Set.toFinite _, hcard, by rw [hcard]; decide⟩

private theorem ncard_example_four :
    ({1, two, two ^ 2, leftComb 3} : Set (FreeAddMagma Unit)).ncard = 4 := by
  have h12 := ne_of_length_ne (x := 1) (y := two) (by decide)
  have h14 := ne_of_length_ne (x := 1) (y := two ^ 2) (by rw [length_one, len_two_sq]; decide)
  have h24 := ne_of_length_ne (x := two) (y := two ^ 2) (by rw [length_two, len_two_sq]; decide)
  have h23 := ne_of_length_ne (x := two) (y := leftComb 3) (by rw [length_two, len_left3]; decide)
  have h43 := ne_of_length_ne (x := two ^ 2) (y := leftComb 3)
    (by rw [len_two_sq, len_left3]; decide)
  rw [Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h12,
    h14, one_ne_left3, or_self, not_false_eq_true]),
    Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h24,
    h23, or_self, not_false_eq_true]),
    Set.ncard_insert_of_notMem (by simp only [Set.mem_singleton_iff, h43, not_false_eq_true]),
    Set.ncard_singleton]

/-- The spectrum of `{1, two, two ^ 2, leftComb 3}` has length `4`. -/
theorem krullDim_addPrimeSpectrum_example_four :
    Order.krullDim (AddPrimeSpectrum ({1, two, two ^ 2, leftComb 3} : Set (FreeAddMagma Unit))) =
      4 := by
  rw [krullDim_addPrimeSpectrum_of_finite isAddPrimeSet_example_four (Set.toFinite _),
    ncard_example_four]; rfl

/-- The spectrum of `{1, two, two ^ 2, leftComb 3}` has width `2`. -/
theorem antichainWidthENat_addPrimeSpectrum_example_four :
    Order.antichainWidthENat
      (AddPrimeSpectrum ({1, two, two ^ 2, leftComb 3} : Set (FreeAddMagma Unit))) = 2 := by
  let P := AddPrimeSpectrum ({1, two, two ^ 2, leftComb 3} : Set (FreeAddMagma Unit))
  have h22 : (two : FreeAddMagma Unit) ^ 2 = two + two := by
    rw [two_pow_eq_dyadicTree, dyadicTree_succ, dyadicTree_one]
  have hp₂ : AddMagma.IsAddPrimeSet ({1, two} : Set (FreeAddMagma Unit)) := by
    rintro x y (h1 | h2); exacts [(add_ne_one x y h1).elim, Or.inl (Or.inl (add_inj.mp h2).1)]
  let q₁ : P := ⟨{1, two}, by rintro _ (rfl | rfl) <;> simp, hp₂⟩
  let q₂ : P := ⟨{1, leftComb 3}, by rintro _ (rfl | rfl) <;> simp,
    isAddPrimeSet_pair_one_leftComb_three⟩
  refine le_antisymm ?_ (two_le_antichainWidthENat_of_incomp q₁ q₂ ?_ ?_)
  · refine antichainWidthENat_le_two_of_univ_subset_chain_union
      {q : P | leftComb 3 ∉ q.1 ∨ (two : FreeAddMagma Unit) ^ 2 ∈ q.1}
      {q : P | leftComb 3 ∈ q.1 ∧ (two : FreeAddMagma Unit) ^ 2 ∉ q.1} ?_ ?_ fun q _ ↦ ?_
    · intro a ha b hb _; dsimp only; rw [AddPrimeSpectrum.le_iff, AddPrimeSpectrum.le_iff]
      by_contra hnot; push Not at hnot
      obtain ⟨⟨x, hxa, hxb⟩, ⟨y, hyb, hya⟩⟩ := Set.not_subset.mp hnot.1, Set.not_subset.mp hnot.2
      have h1a := one_mem_of_isAddPrimeSet a.2.2 ⟨x, hxa⟩
      have h4imp2 : ∀ r : P, (two : FreeAddMagma Unit) ^ 2 ∈ r.1 → two ∈ r.1 := fun r h4 ↦
        (r.2.2 (h22 ▸ h4)).elim id id
      rcases a.2.1 hxa with rfl | rfl | rfl | rfl
      · exact hxb (one_mem_of_isAddPrimeSet b.2.2 ⟨y, hyb⟩)
      · have hb4 : (two : FreeAddMagma Unit) ^ 2 ∉ b.1 := fun h4 ↦ hxb (h4imp2 b h4)
        rcases b.2.1 hyb with rfl | rfl | rfl | rfl
        exacts [hya h1a, hxb hyb, hb4 hyb, hb.resolve_right hb4 hyb]
      · rcases b.2.1 hyb with rfl | rfl | rfl | rfl
        exacts [hya h1a, hya (h4imp2 a hxa), hxb hyb, hb.resolve_right hxb hyb]
      · have ha4 := ha.resolve_left (not_not.mpr hxa)
        rcases b.2.1 hyb with rfl | rfl | rfl | rfl
        exacts [hya h1a, hya (h4imp2 a ha4), hya ha4, hya hxa]
    · intro a ha b hb _; dsimp only; rw [AddPrimeSpectrum.le_iff, AddPrimeSpectrum.le_iff]
      by_cases h2a : two ∈ a.1
      · refine Or.inr fun y hyb ↦ ?_
        rcases b.2.1 hyb with rfl | rfl | rfl | rfl
        exacts [one_mem_of_isAddPrimeSet a.2.2 ⟨_, ha.1⟩, h2a, (hb.2 hyb).elim, ha.1]
      · refine Or.inl fun x hxa ↦ ?_
        rcases a.2.1 hxa with rfl | rfl | rfl | rfl
        exacts [one_mem_of_isAddPrimeSet b.2.2 ⟨_, hb.1⟩, (h2a hxa).elim, (ha.2 hxa).elim, hb.1]
    · by_cases h3 : leftComb 3 ∈ q.1
      · by_cases h4 : (two : FreeAddMagma Unit) ^ 2 ∈ q.1
        exacts [Or.inl (Or.inr h4), Or.inr ⟨h3, h4⟩]
      · exact Or.inl (Or.inl h3)
  · rw [AddPrimeSpectrum.le_iff]; exact fun h ↦ (h (Or.inr rfl)).elim (ne_of_length_ne (by decide))
      (ne_of_length_ne (by rw [length_two, len_left3]; decide))
  · rw [AddPrimeSpectrum.le_iff]; exact fun h ↦ (h (Or.inr rfl)).elim one_ne_left3.symm
      (ne_of_length_ne (by rw [len_left3, length_two]; decide))

private theorem two_pow_mem_downward_of_isAddPrimeSet {q : Set (FreeAddMagma Unit)}
    (hq : AddMagma.IsAddPrimeSet q) {j k : ℕ} (hjk : j ≤ k)
    (hk : (two : FreeAddMagma Unit) ^ k ∈ q) : (two : FreeAddMagma Unit) ^ j ∈ q := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact hk
  | succ m ih =>
    rcases Nat.of_le_succ hjk with hjm | rfl
    · have hpow : (two : FreeAddMagma Unit) ^ (m + 1) = two ^ m + two ^ m := by
        rw [two_pow_eq_dyadicTree, dyadicTree_succ, ← two_pow_eq_dyadicTree]
      exact ih hjm ((hq (hpow ▸ hk)).elim id id)
    · exact hk

/-- The spectrum of `{1, two, two ^ 2, two ^ 3, two ^ 4}` has length `5`. -/
theorem krullDim_addPrimeSpectrum_example_five :
    Order.krullDim
      (AddPrimeSpectrum ({1, two, two ^ 2, two ^ 3, two ^ 4} : Set (FreeAddMagma Unit))) = 5 := by
  have hncard : ({1, two, two ^ 2, two ^ 3, two ^ 4} : Set (FreeAddMagma Unit)).ncard = 5 := by
    rw [← image_two_pow_Iic_four]
    have hinj : Set.InjOn (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) (Set.Iic 4) :=
      fun _ _ _ _ hij ↦ Nat.pow_right_injective (by omega : 1 < 2) <| by
        have hl := congrArg length hij; rwa [length_pow, length_pow, length_two] at hl
    rw [hinj.ncard_image]
    have hIic : (Set.Iic 4 : Set ℕ) = (Finset.range 5 : Set ℕ) := by ext k; simp; omega
    rw [hIic, Set.ncard_coe_finset, Finset.card_range]
  rw [krullDim_addPrimeSpectrum_of_finite isAddPrimeSet_example_five (Set.toFinite _), hncard]; rfl

/-- The spectrum of `{1, two, two ^ 2, two ^ 3, two ^ 4}` is linearly ordered by inclusion and
therefore has width `1`. -/
theorem antichainWidthENat_addPrimeSpectrum_example_five :
    Order.antichainWidthENat
      (AddPrimeSpectrum ({1, two, two ^ 2, two ^ 3, two ^ 4} : Set (FreeAddMagma Unit))) = 1 := by
  have : @Std.Total
      (AddPrimeSpectrum ({1, two, two ^ 2, two ^ 3, two ^ 4} : Set (FreeAddMagma Unit)))
      (· ≤ ·) := ⟨fun q₁ q₂ ↦ by
    by_contra hnot; push Not at hnot
    rw [AddPrimeSpectrum.le_iff, AddPrimeSpectrum.le_iff] at hnot
    obtain ⟨⟨x, hx₁, hx₂⟩, ⟨y, hy₂, hy₁⟩⟩ := Set.not_subset.mp hnot.1, Set.not_subset.mp hnot.2
    obtain ⟨i, _, rfl⟩ : x ∈ (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) '' Set.Iic 4 :=
      image_two_pow_Iic_four.symm ▸ q₁.2.1 hx₁
    obtain ⟨j, _, rfl⟩ : y ∈ (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) '' Set.Iic 4 :=
      image_two_pow_Iic_four.symm ▸ q₂.2.1 hy₂
    exact (le_total i j).elim
      (fun hij ↦ hx₂ (two_pow_mem_downward_of_isAddPrimeSet q₂.2.2 hij hy₂))
      (fun hji ↦ hy₁ (two_pow_mem_downward_of_isAddPrimeSet q₁.2.2 hji hx₁))⟩
  exact le_antisymm (Order.antichainWidthENat_le_one_of_isTotal _)
    (Order.one_le_antichainWidthENat_iff.mpr ⟨⊥⟩)

end FreeAddMagma

end Papers.arxiv_2407_17692
