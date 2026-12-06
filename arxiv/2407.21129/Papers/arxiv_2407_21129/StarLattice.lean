module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.PNat.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Atoms

/-!
# Down-Sets, Prime-Factor Product Lattices, and Uniqueness of Decompositions

Formalization of the down-set lattices $D(l)$, prime chains $p_*$, product lattices $n_*$, and
uniqueness of finite ordinal product decompositions from Section 2.6 of Robert Paré,
*Taut functors and the difference operator* (`arXiv:2407.21129`,
`Section2.tex`, lines 1327–1388 and 1790–1870).

## Main declarations

- `downsetCompleteLattice`, `downsetOrderIsoTop`, `finOrdCompleteLattice`, `downsetFinOrderIso`
- `primeStarSet`, `mem_primeStarSet_iff`, `primeStarOrderIso`
- `NatStar`, `natStarOneIso`, `piFinOrderIsoOfEquiv`, `natStarPrimeIso`, `natStarMulIso`
- `piFinOrd_orderIso_iff`, `natStar_orderIso_iff`

## Source correspondence

- `\label{Ex-RedPow}` ↔ `downsetCompleteLattice`, `downsetOrderIsoTop`,
  `finOrdCompleteLattice`, `downsetFinOrderIso`.
- `\label{Def-Star}` ↔ `primeStarSet`, `primeStarOrderIso`, `NatStar`, `natStarOneIso`,
  `natStarPrimeIso`, `natStarMulIso`.
- `\label{Prop-nStarDiff}` ↔ `piFinOrd_orderIso_iff`, `natStar_orderIso_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

section Downsets

/-- The down-set `Set.Iic l` of an element `l` in a complete lattice `L` carries a canonical
complete lattice structure whose top element is `l`. -/
@[instance_reducible]
noncomputable def downsetCompleteLattice (L : Type*) [CompleteLattice L] (l : L) :
    CompleteLattice (Set.Iic l) :=
  Set.Iic.instCompleteLattice

/-- If `l` is a top element of a preorder `L`, then its down-set `Set.Iic l` is order-isomorphic
to `L`. -/
def downsetOrderIsoTop {L : Type*} [Preorder L] {l : L} (h : IsTop l) : Set.Iic l ≃o L where
  toEquiv := Equiv.subtypeUnivEquiv h
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem downsetOrderIsoTop_apply {L : Type*} [Preorder L] {l : L} (h : IsTop l)
    (x : Set.Iic l) : downsetOrderIsoTop h x = (x : L) := rfl

@[simp, grind =]
theorem downsetOrderIsoTop_coe_symm_apply {L : Type*} [Preorder L] {l : L} (h : IsTop l)
    (y : L) : ((downsetOrderIsoTop h).symm y : L) = y := rfl

/-- Every nonempty finite ordinal `Fin (n + 1)` carries a canonical complete lattice structure. -/
@[instance_reducible]
noncomputable def finOrdCompleteLattice (n : ℕ) : CompleteLattice (Fin (n + 1)) :=
  inferInstance

/-- In the finite ordinal `Fin (n + 1)`, the down-set `Set.Iic k` of `k` is order-isomorphic to
`Fin (k.val + 1)`. -/
def downsetFinOrderIso {n : ℕ} (k : Fin (n + 1)) : Set.Iic k ≃o Fin (k.val + 1) where
  toFun x := ⟨x.1.val, Nat.lt_succ_of_le x.2⟩
  invFun y := ⟨⟨y.val, Nat.lt_of_lt_of_le y.isLt k.isLt⟩, Nat.le_of_lt_succ y.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem downsetFinOrderIso_apply {n : ℕ} (k : Fin (n + 1)) (x : Set.Iic k) :
    (downsetFinOrderIso k x : ℕ) = (x : Fin (n + 1)).val := rfl

@[simp, grind =]
theorem downsetFinOrderIso_symm_apply {n : ℕ} (k : Fin (n + 1)) (y : Fin (k.val + 1)) :
    ((downsetFinOrderIso k).symm y : Fin (n + 1)).val = y.val := rfl

end Downsets

section DefStar

/-- For a natural number `p`, `primeStarSet p` is the finite chain `{ q : ℕ | q ≤ p ∧ (q = 1 ∨
q.Prime) }` modeling $p_*$. -/
def primeStarSet (p : ℕ) : Set ℕ :=
  {q : ℕ | q ≤ p ∧ (q = 1 ∨ q.Prime)}

@[simp, grind =]
theorem mem_primeStarSet_iff {p q : ℕ} : q ∈ primeStarSet p ↔ q ≤ p ∧ (q = 1 ∨ q.Prime) :=
  Iff.rfl

/-- Every `primeStarSet p` is finite and carries a canonical `Fintype` instance. -/
instance instFintypePrimeStarSet (p : ℕ) : Fintype (primeStarSet p) :=
  Fintype.ofFinset ((Finset.range (p + 1)).filter (fun r ↦ r = 1 ∨ r.Prime))
    fun _ ↦ by simp

/-- For every nonzero `p`, `primeStarSet p` is bounded with bottom `1`. -/
instance instBoundedOrderPrimeStarSet (p : ℕ) [NeZero p] : BoundedOrder (primeStarSet p) where
  bot := ⟨1, Nat.one_le_iff_ne_zero.mpr (NeZero.ne p), Or.inl rfl⟩
  bot_le x := by
    change 1 ≤ (x : ℕ)
    rcases x.2.2 with h1 | hx
    · exact h1 ▸ le_rfl
    · exact hx.one_le
  top :=
    ⟨((Finset.range (p + 1)).filter (fun r ↦ r = 1 ∨ r.Prime)).max'
        ⟨1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))),
            Or.inl rfl⟩⟩,
      by
        simpa [Nat.lt_succ_iff] using Finset.max'_mem
          ((Finset.range (p + 1)).filter (fun r ↦ r = 1 ∨ r.Prime))
          ⟨1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))),
              Or.inl rfl⟩⟩⟩
  le_top x := by
    change (x : ℕ) ≤ _
    exact Finset.le_max' _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le x.2.1), x.2.2⟩)

/-- For every nonzero `p`, `primeStarSet p` is a complete linear order (and hence a complete
lattice). -/
noncomputable instance instCompleteLinearOrderPrimeStarSet (p : ℕ) [NeZero p] :
    CompleteLinearOrder (primeStarSet p) :=
  Fintype.toCompleteLinearOrder _

/-- The bottom element of `primeStarSet p` (`[NeZero p]`) is `1`. -/
theorem primeStarSet_coe_bot (p : ℕ) [NeZero p] : ((⊥ : primeStarSet p) : ℕ) = 1 := rfl

/-- For every nonzero `p`, `primeStarSet p` is order-isomorphic to the finite ordinal
`Fin (Nat.primeCounting p + 1)`. -/
noncomputable def primeStarOrderIso (p : ℕ) [NeZero p] :
    primeStarSet p ≃o Fin (Nat.primeCounting p + 1) :=
  let s := (Finset.range (p + 1)).filter (fun r ↦ r = 1 ∨ r.Prime)
  have hcoe : (s : Set ℕ) = primeStarSet p := Set.ext fun _ ↦ by simp [s]
  have hcard : s.card = Nat.primeCounting p + 1 := by
    have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
    have hins : s = insert 1 (Nat.primesLE p) := by
      ext q
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_insert,
        Nat.mem_primesLE]
      exact ⟨fun ⟨hq, h⟩ ↦ h.elim Or.inl fun hq' ↦ Or.inr ⟨hq, hq'⟩,
        fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hp, Or.inl h1⟩) fun ⟨hq, hq'⟩ ↦ ⟨hq, Or.inr hq'⟩⟩
    rw [hins, Finset.card_insert_of_notMem, Nat.primesLE_card_eq_primeCounting]
    exact fun h ↦ Nat.not_prime_one (Nat.prime_of_mem_primesLE h)
  (Set.orderIsoOfEq _ _ hcoe).symm.trans (s.orderIsoOfFin hcard).symm

/-- The complete lattice $n_*$ associated to a positive integer `n : ℕ+`, defined canonically as
the product of the prime chains `Fin (Nat.primeCounting p + 1)` over `(n : ℕ).primeFactorsList`.
It inherits `CompleteLattice (NatStar n)` from `Pi.instCompleteLattice`. -/
abbrev NatStar (n : ℕ+) : Type :=
  (i : Fin (n : ℕ).primeFactorsList.length) →
    Fin (Nat.primeCounting ((n : ℕ).primeFactorsList[i]) + 1)

/-- The lattice `NatStar 1` is order-isomorphic to `Fin 1`. -/
noncomputable def natStarOneIso : NatStar 1 ≃o Fin 1 where
  toFun _ := 0
  invFun _ i := False.elim (by
    have h : i.val < ((1 : ℕ+) : ℕ).primeFactorsList.length := i.isLt
    simp at h)
  left_inv _ := funext fun i ↦ False.elim (by
    have h : i.val < ((1 : ℕ+) : ℕ).primeFactorsList.length := i.isLt
    simp at h)
  right_inv _ := Subsingleton.elim _ _
  map_rel_iff' := by
    intro f g
    refine iff_of_true le_rfl fun i ↦ False.elim (by
      have h : i.val < ((1 : ℕ+) : ℕ).primeFactorsList.length := i.isLt
      simp at h)

/-- Reindexing order isomorphism for dependent products of finite ordinals along an equivalence of
index types preserving factor sizes. -/
def piFinOrderIsoOfEquiv {ι κ : Type*} {N : ι → ℕ} {M : κ → ℕ}
    (e : ι ≃ κ) (h : ∀ i, N i = M (e i)) :
    (∀ i, Fin (N i)) ≃o (∀ j, Fin (M j)) where
  toFun f j := Fin.cast (by rw [h (e.symm j), e.apply_symm_apply]) (f (e.symm j))
  invFun g i := Fin.cast (h i).symm (g (e i))
  left_inv f := by
    have hval : ∀ {a b : ι} (_ : a = b) (u : ∀ x, Fin (N x)), (u a : ℕ) = (u b : ℕ) := by
      rintro a _ rfl _; rfl
    ext i; simp only [Fin.val_cast]; exact hval (e.symm_apply_apply i) f
  right_inv g := by
    have hval : ∀ {a b : κ} (_ : a = b) (u : ∀ x, Fin (M x)), (u a : ℕ) = (u b : ℕ) := by
      rintro a _ rfl _; rfl
    ext j; simp only [Fin.val_cast]; exact hval (e.apply_symm_apply j) g
  map_rel_iff' := by
    intro f g
    have hval : ∀ {a b : ι} (_ : a = b) (u : ∀ x, Fin (N x)), (u a : ℕ) = (u b : ℕ) := by
      rintro a _ rfl _; rfl
    simp only [Pi.le_def, Fin.le_iff_val_le_val]
    refine ⟨fun hle i ↦ ?_, fun hle j ↦ hle (e.symm j)⟩
    have h1 := hle (e i)
    change (Fin.cast (by rw [h (e.symm (e i)), e.apply_symm_apply]) (f (e.symm (e i))) : ℕ) ≤
      (Fin.cast (by rw [h (e.symm (e i)), e.apply_symm_apply]) (g (e.symm (e i))) : ℕ) at h1
    simp only [Fin.val_cast] at h1
    rwa [hval (e.symm_apply_apply i) f, hval (e.symm_apply_apply i) g] at h1

/-- For a prime `p`, `NatStar ⟨p, hp.pos⟩` is order-isomorphic to `primeStarSet p`. -/
noncomputable def natStarPrimeIso {p : ℕ} (hp : p.Prime) :
    NatStar ⟨p, hp.pos⟩ ≃o primeStarSet p :=
  let eIdx : Fin ((⟨p, hp.pos⟩ : ℕ+) : ℕ).primeFactorsList.length ≃ Fin 1 :=
    (Fin.castOrderIso (by
      change p.primeFactorsList.length = 1
      simp [Nat.primeFactorsList_prime hp])).toEquiv
  have hlen : ∀ i : Fin ((⟨p, hp.pos⟩ : ℕ+) : ℕ).primeFactorsList.length,
      Nat.primeCounting (((⟨p, hp.pos⟩ : ℕ+) : ℕ).primeFactorsList[i]) + 1 =
        (fun _ : Fin 1 ↦ Nat.primeCounting p + 1) (eIdx i) := fun i ↦ by
    have hm : ((⟨p, hp.pos⟩ : ℕ+) : ℕ).primeFactorsList[i] ∈ [p] := by
      convert List.getElem_mem i.isLt
      exact (Nat.primeFactorsList_prime hp).symm
    rw [List.mem_singleton.mp hm]
  ((piFinOrderIsoOfEquiv eIdx hlen).trans
    (OrderIso.funUnique (Fin 1) (Fin (Nat.primeCounting p + 1)))).trans
    (@primeStarOrderIso p ⟨hp.ne_zero⟩).symm

/-- For positive integers `m, n : ℕ+`, `NatStar (m * n)` is order-isomorphic to
`NatStar m × NatStar n`. -/
noncomputable def natStarMulIso (m n : ℕ+) : NatStar (m * n) ≃o NatStar m × NatStar n :=
  let lm := (m : ℕ).primeFactorsList
  let ln := (n : ℕ).primeFactorsList
  let lmn := ((m * n : ℕ+) : ℕ).primeFactorsList
  have hex : ∃ e : Fin lmn.length ≃ Fin (lm ++ ln).length, ∀ i, (lm ++ ln)[e i] = lmn[i] := by
    suffices ∀ {l₁ l₂ : List ℕ}, List.Perm l₁ l₂ →
        ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂[e i] = l₁[i] from
      this (Nat.perm_primeFactorsList_mul m.ne_zero n.ne_zero)
    intro l₁ l₂ hp
    induction hp with
    | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 (Fin.cast rfl i)⟩
    | @cons a l₁ l₂ _ ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm),
        fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa using he j
    | @swap a b l =>
      refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
      rcases i with ⟨_ | _ | k, hi⟩
      · simp
      · simp
      · have hk0 : (⟨k + 2, hi⟩ : Fin (b :: a :: l).length) ≠ 0 := by simp [Fin.ext_iff]
        have hk1 : (⟨k + 2, hi⟩ : Fin (b :: a :: l).length) ≠ 1 := by simp [Fin.ext_iff]
        simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
      exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩
  let ePerm := Classical.choose hex
  have hePerm : ∀ i, (lm ++ ln)[ePerm i] = lmn[i] := Classical.choose_spec hex
  let eSum : Fin lmn.length ≃ Fin lm.length ⊕ Fin ln.length :=
    (ePerm.trans (Fin.castOrderIso (List.length_append)).toEquiv).trans finSumFinEquiv.symm
  have heSum : ∀ i, Nat.primeCounting (lmn[i]) + 1 =
      Nat.primeCounting (Sum.elim (fun j ↦ lm[j]) (fun k ↦ ln[k]) (eSum i)) + 1 := by
    intro i
    have hval := (hePerm i).symm
    have h1 : (ePerm i).val < lm.length + ln.length := by
      simpa [List.length_append] using (ePerm i).isLt
    rcases lt_or_ge (ePerm i).val lm.length with hlt | hge
    · have heq : eSum i = .inl ⟨(ePerm i).val, hlt⟩ := by
        apply finSumFinEquiv.injective
        simp only [eSum, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
        exact Fin.ext rfl
      rw [heq, Sum.elim_inl]
      exact congrArg (fun q ↦ Nat.primeCounting q + 1)
        (hval.trans (List.getElem_append_left hlt))
    · have hsub : (ePerm i).val - lm.length < ln.length := by omega
      have heq : eSum i = .inr ⟨(ePerm i).val - lm.length, hsub⟩ := by
        apply finSumFinEquiv.injective
        simp only [eSum, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
        apply Fin.ext
        simp only [Fin.val_natAdd]
        change (ePerm i).val = lm.length + ((ePerm i).val - lm.length)
        omega
      rw [heq, Sum.elim_inr]
      exact congrArg (fun q ↦ Nat.primeCounting q + 1)
        (hval.trans (List.getElem_append_right hge))
  (piFinOrderIsoOfEquiv eSum heSum).trans
    { toEquiv := Equiv.sumPiEquivProdPi (fun s : Fin lm.length ⊕ Fin ln.length ↦
        Fin (Nat.primeCounting (Sum.elim (fun j ↦ lm[j]) (fun k ↦ ln[k]) s) + 1))
      map_rel_iff' := by intro f g; simp only [Prod.le_def, Pi.le_def, Sum.forall]; rfl }

end DefStar

section PropNStarDiff

private lemma isAtom_fin_iff {N : ℕ} [NeZero N] (hN : 1 < N) (a : Fin N) :
    IsAtom a ↔ a = 1 := by
  rw [← bot_covBy_iff]
  constructor
  · intro h
    have hne0 : a ≠ 0 := by simpa [bot_eq_zero] using h.lt.ne'
    have hpos : 0 < a.val := Nat.pos_of_ne_zero fun hv ↦ hne0 (Fin.ext hv)
    by_contra hne
    have h1 : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hN
    have hlt1 : (⊥ : Fin N) < 1 := by rw [bot_eq_zero, Fin.lt_def, h1]; exact Nat.zero_lt_one
    have hlt2 : (1 : Fin N) < a := by
      rw [Fin.lt_def, h1]
      have : a.val ≠ 1 := fun hv ↦ hne (Fin.ext (hv.trans h1.symm))
      omega
    exact h.2 hlt1 hlt2
  · rintro rfl
    have h1 : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hN
    refine ⟨by rw [bot_eq_zero, Fin.lt_def, h1]; exact Nat.zero_lt_one, fun c hc1 hc2 ↦ ?_⟩
    rw [bot_eq_zero, Fin.lt_def] at hc1
    rw [Fin.lt_def, h1] at hc2
    omega

private lemma piFin_e_atom {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 1 < n i)
    [∀ i, NeZero (n i)] (i : Fin k) :
    IsAtom (Function.update (⊥ : ∀ r, Fin (n r)) i 1) :=
  Pi.isAtom_single ((isAtom_fin_iff (hn i) 1).mpr rfl)

private lemma piFin_e_inj {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 1 < n i)
    [∀ i, NeZero (n i)] :
    Function.Injective (fun i : Fin k ↦ Function.update (⊥ : ∀ r, Fin (n r)) i 1) := by
  intro i₁ i₂ h
  by_contra hne
  have hv := congrFun h i₁
  dsimp only at hv
  rw [Function.update_self, Function.update_of_ne hne] at hv
  have h1 : (1 : Fin (n i₁)).val = 1 := Nat.mod_eq_of_lt (hn i₁)
  have h0 : ((⊥ : ∀ r, Fin (n r)) i₁).val = 0 := rfl
  have := congrArg Fin.val hv
  omega

private def piFinSliceOrderIso {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 1 < n i)
    [∀ i, NeZero (n i)] (i : Fin k) :
    Fin (n i) ≃o
      {a : ∀ r, Fin (n r) // ∀ r ≠ i, ¬(Function.update (⊥ : ∀ s, Fin (n s)) r 1 ≤ a)} where
  toFun x :=
    ⟨Function.update (⊥ : ∀ r, Fin (n r)) i x, fun r hri hle ↦ by
      have hr := hle r
      rw [Function.update_self, Function.update_of_ne hri] at hr
      have h1 : (1 : Fin (n r)).val ≤ ((⊥ : ∀ s, Fin (n s)) r).val :=
        Fin.le_iff_val_le_val.mp hr
      have h0 : ((⊥ : ∀ s, Fin (n s)) r).val = 0 := by rw [Pi.bot_apply, bot_eq_zero, Fin.val_zero]
      have hmod : (1 : Fin (n r)).val = 1 := Nat.mod_eq_of_lt (hn r)
      omega⟩
  invFun a := a.1 i
  left_inv x := by simp
  right_inv a := by
    apply Subtype.ext; ext r
    dsimp only
    by_cases hr : r = i
    · subst hr; simp
    · rw [Function.update_of_ne hr]
      by_cases hr0 : (a.1 r).val = 0
      · simpa only [Pi.bot_apply, bot_eq_zero, Fin.val_zero] using hr0.symm
      · exfalso
        refine a.2 r hr fun s ↦ ?_
        by_cases hs : s = r
        · subst hs
          rw [Function.update_self, Fin.le_iff_val_le_val]
          have h1 : (1 : Fin (n s)).val = 1 := Nat.mod_eq_of_lt (hn s)
          rw [h1]
          exact Nat.pos_of_ne_zero hr0
        · rw [Function.update_of_ne hs]; exact bot_le
  map_rel_iff' := by
    intro x y
    change Function.update (⊥ : ∀ s, Fin (n s)) i x ≤
      Function.update (⊥ : ∀ s, Fin (n s)) i y ↔ x ≤ y
    rw [Pi.le_def]
    refine ⟨fun h ↦ by simpa using h i, fun h r ↦ ?_⟩
    by_cases hr : r = i
    · subst hr; simpa using h
    · rw [Function.update_of_ne hr, Function.update_of_ne hr]

private lemma piFinOrd_of_orderIso_aux {k l : ℕ} {n : Fin k → ℕ} {m : Fin l → ℕ}
    [∀ i, NeZero (n i)] [∀ j, NeZero (m j)]
    (hn : ∀ i, 1 < n i) (hm : ∀ j, 1 < m j)
    (φ : (∀ i, Fin (n i)) ≃o (∀ j, Fin (m j))) :
    k = l ∧ ∃ σ : Fin k ≃ Fin l, ∀ i, n i = m (σ i) := by
  let e : Fin k → ∀ i, Fin (n i) := fun i ↦ Function.update ⊥ i 1
  let e' : Fin l → ∀ j, Fin (m j) := fun j ↦ Function.update ⊥ j 1
  have hσ : ∀ i : Fin k, ∃ j : Fin l, φ (e i) = e' j := by
    intro i
    obtain ⟨j, hj, hzero⟩ := Pi.isAtom_iff.mp ((φ.isAtom_iff _).mpr (piFin_e_atom hn i))
    refine ⟨j, funext fun s ↦ ?_⟩
    dsimp only [e']
    by_cases hs : s = j
    · subst hs; rw [Function.update_self]; exact (isAtom_fin_iff (hm s) _).mp hj
    · rw [Function.update_of_ne hs]; exact hzero s hs
  have hτ : ∀ j : Fin l, ∃ i : Fin k, φ.symm (e' j) = e i := by
    intro j
    obtain ⟨i, hi, hzero⟩ := Pi.isAtom_iff.mp ((φ.symm.isAtom_iff _).mpr (piFin_e_atom hm j))
    refine ⟨i, funext fun r ↦ ?_⟩
    dsimp only [e]
    by_cases hr : r = i
    · subst hr; rw [Function.update_self]; exact (isAtom_fin_iff (hn r) _).mp hi
    · rw [Function.update_of_ne hr]; exact hzero r hr
  let f : Fin k → Fin l := fun i ↦ Classical.choose (hσ i)
  let g : Fin l → Fin k := fun j ↦ Classical.choose (hτ j)
  have hf : ∀ i, φ (e i) = e' (f i) := fun i ↦ Classical.choose_spec (hσ i)
  have hg : ∀ j, φ.symm (e' j) = e (g j) := fun j ↦ Classical.choose_spec (hτ j)
  let σ : Fin k ≃ Fin l :=
    { toFun := f
      invFun := g
      left_inv := fun i ↦ piFin_e_inj hn
        (by change e (g (f i)) = e i; rw [← hg, ← hf, φ.symm_apply_apply])
      right_inv := fun j ↦ piFin_e_inj hm
        (by change e' (f (g j)) = e' j; rw [← hf, ← hg, φ.apply_symm_apply]) }
  refine ⟨by simpa using Fintype.card_congr σ, σ, fun i ↦ ?_⟩
  let isoAB :
      {a : ∀ r, Fin (n r) // ∀ r ≠ i, ¬(e r ≤ a)} ≃o
        {b : ∀ s, Fin (m s) // ∀ s ≠ σ i, ¬(e' s ≤ b)} :=
    { toFun := fun a ↦ ⟨φ a.1, fun s hs hle ↦ by
        obtain ⟨r, rfl⟩ := σ.surjective s
        apply a.2 r (fun heq ↦ hs (congrArg σ heq))
        rwa [← φ.le_iff_le, hf r]⟩
      invFun := fun b ↦ ⟨φ.symm b.1, fun r hr hle ↦ by
        apply b.2 (σ r) (fun heq ↦ hr (σ.injective heq))
        rwa [← φ.symm.le_iff_le, show φ.symm (e' (σ r)) = e r by
          change φ.symm (e' (f r)) = e r; rw [← hf r, φ.symm_apply_apply]]⟩
      left_inv := fun a ↦ Subtype.ext (φ.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (φ.apply_symm_apply b.1)
      map_rel_iff' := fun {_ _} ↦ φ.le_iff_le }
  simpa using Fintype.card_congr
    (((piFinSliceOrderIso hn i).trans isoAB).trans (piFinSliceOrderIso hm (σ i)).symm).toEquiv

/-- Let `n : Fin k → ℕ` and `m : Fin l → ℕ` satisfy `1 < n i` and `1 < m j` for all indices.
Then `(∀ i, Fin (n i))` and `(∀ j, Fin (m j))` are order-isomorphic if and only if `k = l` and
there exists a permutation `σ : Fin k ≃ Fin l` such that `n i = m (σ i)` for all `i`. -/
theorem piFinOrd_orderIso_iff {k l : ℕ} {n : Fin k → ℕ} {m : Fin l → ℕ}
    (hn : ∀ i, 1 < n i) (hm : ∀ j, 1 < m j) :
    Nonempty ((∀ i, Fin (n i)) ≃o (∀ j, Fin (m j))) ↔
      k = l ∧ ∃ σ : Fin k ≃ Fin l, ∀ i, n i = m (σ i) := by
  constructor
  · rintro ⟨φ⟩
    have hn' : ∀ i, NeZero (n i) := fun i ↦ ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn i))⟩
    have hm' : ∀ j, NeZero (m j) := fun j ↦ ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hm j))⟩
    exact @piFinOrd_of_orderIso_aux k l n m hn' hm' hn hm φ
  · rintro ⟨_, σ, hσ⟩
    exact ⟨piFinOrderIsoOfEquiv σ hσ⟩

private lemma eq_of_primeCounting_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : Nat.primeCounting p = Nat.primeCounting q) : p = q := by
  have mono : ∀ {a b : ℕ}, b.Prime → a < b → Nat.primeCounting a < Nat.primeCounting b := by
    intro a b hb hab
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Nat.primesLE_mono hab.le)]
    exact ⟨b, Nat.mem_primesLE.mpr ⟨le_rfl, hb⟩,
      fun h ↦ (Nat.lt_irrefl b) (lt_of_le_of_lt (Nat.le_of_mem_primesLE h) hab)⟩
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact absurd h (mono hq hpq).ne
  · rfl
  · exact absurd h.symm (mono hp hqp).ne

private lemma count_eq_card_fin_filter {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.count a = (Finset.univ.filter fun i : Fin l.length ↦ l[i] = a).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, add_comm]
    simp only [beq_iff_eq]
    by_cases hxa : x = a <;> simp [hxa]

private lemma perm_of_fin_equiv {α : Type*} {l₁ l₂ : List α}
    (σ : Fin l₁.length ≃ Fin l₂.length) (hσ : ∀ i, l₁[i] = l₂[σ i]) : List.Perm l₁ l₂ := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [count_eq_card_fin_filter, count_eq_card_fin_filter]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← hσ i, hi]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hs : l₁[σ.symm j] = l₂[j] :=
      (hσ (σ.symm j)).trans (congrArg (fun k : Fin l₂.length ↦ l₂[k]) (σ.apply_symm_apply j))
    exact hs.trans hj

/-- The prime-factor complete lattices $m_*$ and $n_*$ are order-isomorphic if and only if
`m = n`. -/
theorem natStar_orderIso_iff (m n : ℕ+) : Nonempty (NatStar m ≃o NatStar n) ↔ m = n := by
  constructor
  · intro h
    have hgt : ∀ (k : ℕ+) (i : Fin (k : ℕ).primeFactorsList.length),
        1 < Nat.primeCounting ((k : ℕ).primeFactorsList[i]) + 1 := fun k i ↦ by
      have hp : ((k : ℕ).primeFactorsList[i]).Prime :=
        Nat.prime_of_mem_primeFactorsList (List.getElem_mem _)
      have h2 : Nat.primeCounting 2 = 1 := by
        rw [← Nat.primesLE_card_eq_primeCounting]; decide
      have h1 : 1 ≤ Nat.primeCounting ((k : ℕ).primeFactorsList[i]) :=
        h2 ▸ Nat.monotone_primeCounting hp.two_le
      omega
    obtain ⟨_, σ, hσ⟩ := (piFinOrd_orderIso_iff (hgt m) (hgt n)).mp h
    have hperm : List.Perm (m : ℕ).primeFactorsList (n : ℕ).primeFactorsList :=
      perm_of_fin_equiv σ fun i ↦ eq_of_primeCounting_eq
        (Nat.prime_of_mem_primeFactorsList (List.getElem_mem _))
        (Nat.prime_of_mem_primeFactorsList (List.getElem_mem _)) (Nat.succ.inj (hσ i))
    exact PNat.coe_inj.mp (Nat.eq_of_perm_primeFactorsList m.ne_zero n.ne_zero hperm)
  · rintro rfl
    exact ⟨OrderIso.refl _⟩

end PropNStarDiff

end Papers.arxiv_2407_21129
