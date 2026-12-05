module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v1), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.RelClasses

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.WellFounded

/-!
# Multi-Exponents, Poset Chains, Minkowski Steps, and Straightening Sum Identities

Shared combinatorial infrastructure for positive-root multi-exponents, minimal FFLV inequality
violations, height-lexicographic linear orders, poset chains and antichains, Minkowski sum
reductions, and strictly upper-triangular finite-sum identities used across types $A_n$ and
$C_n$.

## Main declarations

* `Papers.arxiv_2401_01634.expDegree`: total degree $\sum_\alpha s_\alpha$ of a multi-exponent.
* `Papers.arxiv_2401_01634.IsSupportedOn`: support containment of a multi-exponent in a list.
* `Papers.arxiv_2401_01634.exists_minimal_violation`: existence of a minimal inequality
  violation below any violating multi-exponent.
* `Papers.arxiv_2401_01634.heightLexLinearOrder`: height-graded linear order on pairs of
  indices.
* `Papers.arxiv_2401_01634.exists_antichain_minkowski_step`: fundamental-antichain extraction
  step for FFLV Minkowski sum decompositions.
* `Papers.arxiv_2401_01634.minkowski_of_add_single`: induction from fundamental-weight steps to
  general Minkowski sum decompositions.
* `Papers.arxiv_2401_01634.upperTri_rect_sub_quadrant`: straightening finite-sum identity for
  strictly upper-triangular matrices with equal row and column sums.

## Source correspondence

* Sections 2.1–2.2 (including Definition 4) and Section 3 (Steps 2–3) of `arXiv:2401.01634v1`,
  verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_01634

/-! ### Multi-exponents, degree, support, and general minimal violations -/

section MultiExponents
variable {α : Type*}

/-- The total degree $\deg(\mathbf{s}) = \sum_\alpha s_\alpha$ of a multi-exponent. -/
def expDegree (s : α →₀ ℕ) : ℕ := s.sum fun _ k ↦ k

theorem expDegree_def (s : α →₀ ℕ) : expDegree s = s.sum fun _ k ↦ k := by rfl

@[simp] theorem expDegree_zero : expDegree (0 : α →₀ ℕ) = 0 := by simp [expDegree]

@[simp] theorem expDegree_single (x : α) (k : ℕ) : expDegree (Finsupp.single x k) = k := by
  simp [expDegree]

@[simp] theorem expDegree_add (s t : α →₀ ℕ) : expDegree (s + t) = expDegree s + expDegree t := by
  classical
  simpa [expDegree] using
    Finsupp.sum_add_index' (f := s) (g := t) (h := fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp] theorem expDegree_smul (c : ℕ) (s : α →₀ ℕ) : expDegree (c • s) = c * expDegree s := by
  induction c with
  | zero => simp
  | succ k ih => rw [ succ_nsmul, expDegree_add, ih, Nat.succ_mul, add_comm]

/-- A multi-exponent has degree zero if and only if it is zero. -/
theorem expDegree_eq_zero_iff {s : α →₀ ℕ} : expDegree s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ expDegree_zero⟩
  ext x; by_contra hx
  have := Finset.single_le_sum (f := fun y ↦ s y) (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hx)
  rw [expDegree_def, Finsupp.sum] at h; simp only [Finsupp.coe_zero, Pi.zero_apply] at *; omega

private lemma expDegree_eq_sum_union [DecidableEq α] (t s : α →₀ ℕ) :
    expDegree t = ∑ x ∈ t.support ∪ s.support, t x :=
  Finsupp.sum_of_support_subset t Finset.subset_union_left (fun _ k ↦ k) (fun _ _ ↦ rfl)

/-- Componentwise inequality of multi-exponents implies inequality of total degrees. -/
theorem expDegree_le_expDegree {t s : α →₀ ℕ} (hts : t ≤ s) : expDegree t ≤ expDegree s := by
  classical
  rw [expDegree_eq_sum_union t s, Finset.union_comm, expDegree_eq_sum_union s t]
  exact Finset.sum_le_sum fun x _ ↦ hts x

/-- If `t ≤ s` componentwise and `expDegree t = expDegree s`, then `t = s`. -/
theorem eq_of_le_of_expDegree_eq {t s : α →₀ ℕ}
    (hts : t ≤ s) (hdeg : expDegree t = expDegree s) : t = s := by
  classical
  have hsum : ∑ x ∈ t.support ∪ s.support, t x = ∑ x ∈ t.support ∪ s.support, s x := by
    rw [expDegree_eq_sum_union t s, expDegree_eq_sum_union s t,
      Finset.union_comm s.support t.support] at hdeg
    exact hdeg
  have hall := (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hts x).mp hsum
  ext x; by_cases hx : x ∈ t.support ∪ s.support
  · exact hall x hx
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hx
    exact hx.1.trans hx.2.symm

/-- A multi-exponent $\mathbf{s}$ is supported on a list $L$ if every nonzero entry lies in $L$. -/
def IsSupportedOn (s : α →₀ ℕ) (L : List α) : Prop := ∀ x, s x ≠ 0 → x ∈ L

theorem isSupportedOn_def (s : α →₀ ℕ) (L : List α) :
    IsSupportedOn s L ↔ ∀ x, s x ≠ 0 → x ∈ L := Iff.rfl

/-- Support on a list is downward closed under componentwise inequality of multi-exponents. -/
theorem IsSupportedOn.mono {t s : α →₀ ℕ} {L : List α}
    (hts : t ≤ s) (hs : IsSupportedOn s L) : IsSupportedOn t L :=
  fun x htx ↦ hs x (by have := hts x; omega)

/-- If `s` is supported on `L`, its total degree equals the sum over `L.toFinset`. -/
theorem expDegree_eq_sum_toFinset [DecidableEq α] {s : α →₀ ℕ} {L : List α}
    (hs : IsSupportedOn s L) : expDegree s = ∑ x ∈ L.toFinset, s x :=
  Finsupp.sum_of_support_subset s (fun x hx ↦ List.mem_toFinset.mpr
    (hs x (Finsupp.mem_support_iff.mp hx))) (fun _ k ↦ k) (fun _ _ ↦ rfl)

private lemma expDegree_filter_mem_finset [DecidableEq α] (s : α →₀ ℕ) (S : Finset α) :
    expDegree (s.filter (· ∈ S)) = ∑ x ∈ S, s x := by
  rw [expDegree_def, Finsupp.sum, Finsupp.support_filter,
    Finset.sum_congr rfl fun x hx ↦ Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hx).2,
    show s.support.filter (· ∈ S) = S.filter (· ∈ s.support) by ext x; simp [and_comm],
    Finset.sum_subset (Finset.filter_subset _ _)]
  intro x hxS hxnot
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and, not_not] at hxnot
  exact hxnot hxS

/-- Subtracting a unit basis multi-exponent at a positive coordinate decreases `expDegree` by 1. -/
theorem expDegree_sub_single_one {u : α →₀ ℕ} {x : α} (hx : 1 ≤ u x) :
    expDegree (u - Finsupp.single x 1) + 1 = expDegree u := by
  classical
  have hle : Finsupp.single x 1 ≤ u := fun y ↦ by
    rw [Finsupp.single_apply]; split_ifs with hxy <;> [subst hxy; skip] <;> omega
  simpa using congrArg expDegree (tsub_add_cancel_of_le hle)

private lemma exists_le_expDegree_eq {u : α →₀ ℕ} {B : ℕ}
    (hB : B + 1 ≤ expDegree u) : ∃ v ≤ u, expDegree v = B + 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hB; induction d generalizing u with
  | zero => exact ⟨u, le_rfl, by omega⟩
  | succ d ih =>
    have hu0 : u ≠ 0 := by rintro rfl; rw [expDegree_zero] at hd; omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hu0
    have hdeg :=
      expDegree_sub_single_one (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    obtain ⟨v, hvu', hvdeg⟩ := ih (u := u - Finsupp.single x 1) (by omega) (by omega)
    exact ⟨v, hvu'.trans (Finsupp.le_def.mpr fun _ ↦ Nat.sub_le _ _), hvdeg⟩

/-- Any multi-exponent violating at least one inequality dominates a minimal violation `t ≤ s`
supported on some index `p` with degree `boundOf p + 1` whose strict sub-exponents satisfy all
inequalities. -/
theorem exists_minimal_violation {ι : Type*} [DecidableEq α]
    (rootsOf : ι → List α) (boundOf : ι → ℕ) {s : α →₀ ℕ}
    (hs : ¬ ∀ p : ι, (∑ x ∈ (rootsOf p).toFinset, s x) ≤ boundOf p) :
    ∃ t ≤ s, (∃ p : ι, IsSupportedOn t (rootsOf p) ∧ expDegree t = boundOf p + 1) ∧
      ∀ u : α →₀ ℕ, u ≠ t → u ≤ t → ∀ q : ι, IsSupportedOn u (rootsOf q) →
        expDegree u ≤ boundOf q := by
  push Not at hs; obtain ⟨p₀, hp₀⟩ := hs
  let u₀ : α →₀ ℕ := s.filter (· ∈ (rootsOf p₀).toFinset)
  have hu₀_le : u₀ ≤ s := fun x ↦ by
    simp only [u₀, Finsupp.filter_apply]; split_ifs <;> omega
  have hu₀_supp : IsSupportedOn u₀ (rootsOf p₀) := fun x hx ↦ by
    by_cases h : x ∈ (rootsOf p₀).toFinset
    · exact List.mem_toFinset.mp h
    · exact absurd (Finsupp.filter_apply_neg _ _ h) hx
  obtain ⟨v₀, hv₀_u₀, hv₀_deg⟩ := exists_le_expDegree_eq (u := u₀) (B := boundOf p₀)
    (by rw [expDegree_filter_mem_finset]; omega)
  suffices hmain : ∀ k : ℕ, ∀ w ≤ s, expDegree w = k →
      (∃ p : ι, IsSupportedOn w (rootsOf p) ∧ boundOf p + 1 ≤ expDegree w) →
      ∃ t ≤ s, (∃ p : ι, IsSupportedOn t (rootsOf p) ∧ expDegree t = boundOf p + 1) ∧
        ∀ u : α →₀ ℕ, u ≠ t → u ≤ t → ∀ q : ι, IsSupportedOn u (rootsOf q) →
          expDegree u ≤ boundOf q from
    hmain (expDegree v₀) v₀ (hv₀_u₀.trans hu₀_le) rfl ⟨p₀, hu₀_supp.mono hv₀_u₀, by omega⟩
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hws hwk ⟨p, hsupp, hdeg⟩; by_cases hgt : boundOf p + 1 < expDegree w
    · obtain ⟨w', hw'w, _⟩ := exists_le_expDegree_eq hdeg
      exact ih (expDegree w') (by omega) w' (hw'w.trans hws) rfl ⟨p, hsupp.mono hw'w, by omega⟩
    · by_cases hmin : ∀ u : α →₀ ℕ, u ≠ w → u ≤ w →
          ∀ q : ι, IsSupportedOn u (rootsOf q) → expDegree u ≤ boundOf q
      · exact ⟨w, hws, ⟨p, hsupp, by omega⟩, hmin⟩
      · push Not at hmin; obtain ⟨u, hne, huw, q, huq, hudeg⟩ := hmin
        have hlt : expDegree u < k := by
          have := expDegree_le_expDegree huw; by_contra hge
          exact hne (eq_of_le_of_expDegree_eq huw (by omega))
        exact ih (expDegree u) hlt u (huw.trans hws) rfl ⟨q, huq, by omega⟩

end MultiExponents

/-! ### Poset, height-lexicographic order, chain, interval, and Minkowski helpers -/

/-- Strict inequality characterization on subtypes of products of partial orders. -/
theorem prodPosRoot_lt_iff {β γ : Type*} [PartialOrder β] [PartialOrder γ]
    {P : β × γ → Prop} (α₁ α₂ : Subtype P) :
    α₁ < α₂ ↔ (α₁.1.1 ≤ α₂.1.1 ∧ α₁.1.2 ≤ α₂.1.2) ∧ (α₁.1.1 < α₂.1.1 ∨ α₁.1.2 < α₂.1.2) := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, hlt⟩ ↦ ⟨⟨h1, h2⟩, fun e ↦ ?_⟩⟩
  · by_contra hnot; push Not at hnot
    exact hne (Subtype.ext (Prod.ext (eq_of_le_of_not_lt h1 hnot.1)
      (eq_of_le_of_not_lt h2 hnot.2)))
  · rcases hlt with h | h <;> simp [e] at h

/-- Partial order instance witness for interval containment `(l y ≤ l x ∧ r x ≤ r y)`. -/
theorem isPartialOrder_rootLE {α β γ : Type*} [PartialOrder β] [PartialOrder γ]
    (l : α → β) (r : α → γ) (hinj : ∀ x y : α, l x = l y → r x = r y → x = y) :
    IsPartialOrder α (fun x y ↦ l y ≤ l x ∧ r x ≤ r y) where
  refl _ := ⟨le_rfl, le_rfl⟩
  trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  antisymm x y h1 h2 := hinj x y (le_antisymm h2.1 h1.1) (le_antisymm h1.2 h2.2)

/-- Every `LinearOrder` structure induces `IsLinearOrder` on its `le` relation. -/
theorem linearOrder_isLinearOrder {α : Type*} (lo : LinearOrder α) : IsLinearOrder α lo.le where
  refl := lo.le_refl
  trans := lo.le_trans
  antisymm := lo.le_antisymm
  total := lo.le_total

/-- A linear order refining `R` preserves strict inequalities `R x y ∧ x ≠ y`. -/
theorem linearOrder_lt_of_rootLT {α : Type*} (lo : LinearOrder α) {R : α → α → Prop}
    (href : ∀ x y, R x y → lo.le x y) {x y : α} (h : R x y ∧ x ≠ y) : lo.lt x y :=
  (lo.lt_iff_le_not_ge x y).mpr
    ⟨href x y h.1, fun hba ↦ h.2 (lo.le_antisymm x y (href x y h.1) hba)⟩

/-- Height-graded reverse-left lexicographic comparison forms a linear order. -/
theorem heightLex_isLinearOrder {α : Type*} (l r : α → ℕ)
    (hlr : ∀ x, l x ≤ r x) (hinj : ∀ x y, l x = l y → r x = r y → x = y) :
    IsLinearOrder α
      (fun x y ↦ r x - l x < r y - l y ∨ (r x - l x = r y - l y ∧ l y ≤ l x)) where
  refl _ := Or.inr ⟨rfl, le_rfl⟩
  trans _ _ _ h1 h2 := by omega
  antisymm x y h1 h2 := by
    have := hlr x; have := hlr y; exact hinj x y (by omega) (by omega)
  total _ _ := by omega

/-- Strict height-graded reverse-left lexicographic comparison on a finite type is a well-order. -/
theorem heightLex_isWellOrder {α : Type*} [Finite α] (l r : α → ℕ)
    (hlr : ∀ x, l x ≤ r x) (hinj : ∀ x y, l x = l y → r x = r y → x = y) :
    IsWellOrder α (fun x y ↦ r x - l x < r y - l y ∨ (r x - l x = r y - l y ∧ l y < l x)) :=
  let R (x y : α) : Prop := r x - l x < r y - l y ∨ (r x - l x = r y - l y ∧ l y < l x)
  have : Std.Trichotomous R := ⟨fun x y h1 h2 ↦ by
    dsimp [R] at h1 h2; have := hlr x; have := hlr y; exact hinj x y (by omega) (by omega)⟩
  have : IsTrans α R := ⟨fun _ _ _ h1 h2 ↦ by dsimp [R] at *; omega⟩
  have : Std.Irrefl R := ⟨fun _ h ↦ by dsimp [R] at h; omega⟩
  { wf := Finite.wellFounded_of_trans_of_irrefl R }

/-- Bundled `LinearOrder` induced by height-graded reverse-left lexicographic comparison. -/
@[instance_reducible]
def heightLexLinearOrder {α : Type*} [DecidableEq α] (l r : α → ℕ)
    (hlr : ∀ x, l x ≤ r x) (hinj : ∀ x y, l x = l y → r x = r y → x = y) : LinearOrder α :=
  let hlo := heightLex_isLinearOrder l r hlr hinj
  { le := fun x y ↦ r x - l x < r y - l y ∨ (r x - l x = r y - l y ∧ l y ≤ l x)
    lt := fun x y ↦ r x - l x < r y - l y ∨ (r x - l x = r y - l y ∧ l y < l x)
    le_refl := hlo.refl
    le_trans := hlo.trans
    le_antisymm := hlo.antisymm
    le_total := hlo.total
    lt_iff_le_not_ge := fun _ _ ↦ by omega
    toDecidableLE := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
    toDecidableEq := inferInstance
    toDecidableLT := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _)) }

@[simp] theorem heightLexLinearOrder_le_iff {α : Type*} [DecidableEq α] (l r : α → ℕ)
    (hlr : ∀ x, l x ≤ r x) (hinj : ∀ x y, l x = l y → r x = r y → x = y) (x y : α) :
    (heightLexLinearOrder l r hlr hinj).le x y ↔
      r x - l x < r y - l y ∨ (r x - l x = r y - l y ∧ l y ≤ l x) := Iff.rfl

@[simp] theorem heightLexLinearOrder_lt_iff {α : Type*} [DecidableEq α] (l r : α → ℕ)
    (hlr : ∀ x, l x ≤ r x) (hinj : ∀ x y, l x = l y → r x = r y → x = y) (x y : α) :
    (heightLexLinearOrder l r hlr hinj).lt x y ↔
      r x - l x < r y - l y ∨ (r x - l x = r y - l y ∧ l y < l x) := Iff.rfl

/-- Every element of a strictly increasing list is bounded below by its head. -/
theorem pairwise_ge_of_head? {α : Type*} [PartialOrder α] {L : List α} {a : α}
    (hpair : L.Pairwise (· < ·)) (hhead : L.head? = some a) : ∀ x ∈ L, a ≤ x := by
  cases L with
  | nil => simp at hhead
  | cons y tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.pairwise_cons] at hpair
    exact fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ le_rfl) fun hx' ↦ (hpair.1 x hx').le

/-- Every element of a strictly increasing list is bounded above by its last element. -/
theorem pairwise_le_of_getLast? {α : Type*} [PartialOrder α] :
    ∀ {L : List α} {b : α}, L.Pairwise (· < ·) → L.getLast? = some b → ∀ x ∈ L, x ≤ b
  | [], _, _, hlast, _ => by simp at hlast
  | [y], _, _, hlast, x => fun hx ↦ by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    rw [List.mem_singleton.mp hx]; exact hlast.le
  | y :: z :: tl, b, hpair, hlast, x => by
    rw [List.pairwise_cons] at hpair; rw [List.getLast?_cons_cons] at hlast
    have ih := pairwise_le_of_getLast? hpair.2 hlast; intro hx; exact (List.mem_cons.mp hx).elim
      (· ▸ (hpair.1 z List.mem_cons_self).le.trans (ih z List.mem_cons_self)) (ih x)

/-- Distinct elements of a strictly increasing list are strictly comparable. -/
theorem pairwise_lt_or_gt {α : Type*} [PartialOrder α] :
    ∀ {L : List α}, L.Pairwise (· < ·) → ∀ {x y : α}, x ∈ L → y ∈ L → x ≠ y → x < y ∨ y < x
  | [], _, _, _, hx, _, _ => by simp at hx
  | _ :: _, hpair, _, _, hx, hy, hne => by
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact Or.inl (hpair.1 _ hy')
    · exact Or.inr (hpair.1 _ hx')
    · exact pairwise_lt_or_gt hpair.2 hx' hy' hne

/-- Any finite subset contained in a strictly increasing list is pairwise comparable. -/
theorem chain_of_pairwise_lt {α : Type*} [PartialOrder α] {L : List α}
    (hpair : L.Pairwise (· < ·)) {S : Finset α} (hS : ∀ x ∈ S, x ∈ L) :
    ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x := fun x hx y hy ↦ by
  by_cases e : x = y
  · exact Or.inl e.le
  · exact (pairwise_lt_or_gt hpair (hS x hx) (hS y hy) e).imp le_of_lt le_of_lt

private lemma exists_min_of_chain {α : Type*} [PartialOrder α] {C : Finset α}
    (hne : C.Nonempty) (hch : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ m ∈ C, ∀ x ∈ C, m ≤ x := by
  classical
  induction C using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs fun x hx y hy ↦
        hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      rcases hch a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with ham | hma
      · exact ⟨a, Finset.mem_insert_self a s, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ le_rfl) fun hxs ↦ ham.trans (hmin x hxs)⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ hma) (hmin x)⟩
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs; subst hs0
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx).symm.le⟩

private lemma exists_max_of_chain {α : Type*} [PartialOrder α] {C : Finset α}
    (hne : C.Nonempty) (hch : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) : ∃ m ∈ C, ∀ x ∈ C, x ≤ m :=
  exists_min_of_chain (α := αᵒᵈ) hne fun x hx y hy ↦ (hch x hx y hy).symm

private lemma exists_pairwise_lt_list_of_chain {α : Type*} [PartialOrder α] (C : Finset α)
    (hch : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) :
    ∃ L : List α, L.Pairwise (· < ·) ∧ ∀ x, x ∈ L ↔ x ∈ C := by
  classical
  induction hcard : C.card generalizing C with
  | zero =>
    have h0 := Finset.card_eq_zero.mp hcard; subst h0
    exact ⟨[], .nil, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm, hmin⟩ := exists_min_of_chain (Finset.card_pos.mp (by omega)) hch
    obtain ⟨L, hpair, hmem⟩ := ih (C.erase m)
      (fun x hx y hy ↦ hch x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      (by rw [Finset.card_erase_of_mem hm, hcard]; simp)
    refine ⟨m :: L, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpair⟩, fun x ↦ ?_⟩
    · have hx' := Finset.mem_erase.mp ((hmem x).mp hx)
      exact lt_of_le_of_ne (hmin x hx'.2) hx'.1.symm
    · rw [List.mem_cons, hmem, Finset.mem_erase]
      refine ⟨fun h ↦ h.elim (· ▸ hm) And.right, fun hx ↦ ?_⟩
      exact if e : x = m then Or.inl e else Or.inr ⟨e, hx⟩

private lemma exists_chain_between {α : Type*} [PartialOrder α]
    {L : List α} {a b : α} (hpair : L.Pairwise (· < ·)) (hab : a ≤ b)
    (ha : ∀ x ∈ L, a ≤ x) (hb : ∀ x ∈ L, x ≤ b) :
    ∃ M : List α, M.head? = some a ∧ M.getLast? = some b ∧
      M.Pairwise (· < ·) ∧ ∀ x ∈ L, x ∈ M := by
  classical
  cases L with
  | nil =>
    by_cases heq : a = b
    · exact ⟨[a], rfl, by simp [heq], List.pairwise_singleton _ _, by simp⟩
    · exact ⟨[a, b], rfl, rfl, List.pairwise_pair.mpr (lt_of_le_of_ne hab heq), by simp⟩
  | cons y tl =>
    have hM1 : ∃ M₁ : List α, M₁.head? = some a ∧ M₁.Pairwise (· < ·) ∧
        (∀ x ∈ M₁, x ≤ b) ∧ ∀ x ∈ y :: tl, x ∈ M₁ := by
      by_cases hay : y = a
      · exact ⟨y :: tl, by simp [hay], hpair, hb, fun _ hx ↦ hx⟩
      · refine ⟨a :: y :: tl, rfl, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpair⟩,
          fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hab) (hb x), fun _ ↦ List.mem_cons_of_mem a⟩
        have hlt : a < y := lt_of_le_of_ne (ha y List.mem_cons_self) (Ne.symm hay)
        exact (List.mem_cons.mp hx).elim (· ▸ hlt)
          fun hxtl ↦ lt_trans hlt ((List.pairwise_cons.mp hpair).1 x hxtl)
    obtain ⟨M₁, hhead1, hpair1, hb1, hsub1⟩ := hM1
    have hne1 : M₁ ≠ [] := fun hemp ↦ by simp [hemp] at hhead1
    by_cases hlast : M₁.getLast? = some b
    · exact ⟨M₁, hhead1, hlast, hpair1, hsub1⟩
    · refine ⟨M₁ ++ [b], ?_, by simp, ?_, fun x hx ↦ List.mem_append_left _ (hsub1 x hx)⟩
      · cases M₁ with | nil => exact absurd rfl hne1 | cons z zs => simpa using hhead1
      · rw [List.pairwise_append]
        refine ⟨hpair1, List.pairwise_singleton _ _, fun x hx z hz ↦ ?_⟩
        rw [List.mem_singleton.mp hz]; have hgl := List.getLast?_eq_some_getLast hne1
        exact lt_of_le_of_lt (pairwise_le_of_getLast? hpair1 hgl x hx)
          (lt_of_le_of_ne (hb1 _ (List.getLast_mem hne1)) fun heq ↦ hlast (by rw [hgl, heq]))

/-- Any finite chain `C` bounded between `a ≤ b` extends to a strictly increasing list from `a`
to `b`. -/
theorem exists_chain_list_between {α : Type*} [PartialOrder α]
    {C : Finset α} {a b : α} (hch : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)
    (hab : a ≤ b) (ha : ∀ x ∈ C, a ≤ x) (hb : ∀ x ∈ C, x ≤ b) :
    ∃ M : List α, M.head? = some a ∧ M.getLast? = some b ∧
      M.Pairwise (· < ·) ∧ ∀ x ∈ C, x ∈ M := by
  obtain ⟨L, hpair, hmem⟩ := exists_pairwise_lt_list_of_chain C hch
  obtain ⟨M, hh, hl, hp, hsub⟩ := exists_chain_between hpair hab
    (fun x hx ↦ ha x ((hmem x).mp hx)) (fun x hx ↦ hb x ((hmem x).mp hx))
  exact ⟨M, hh, hl, hp, fun x hx ↦ hsub x ((hmem x).mpr hx)⟩

/-- A multi-exponent supported on an antichain meets any strictly increasing list in at most one
support element. -/
theorem chain_antichain_sum {α : Type*} [PartialOrder α] [DecidableEq α]
    {L : List α} {s : α →₀ ℕ} (hpair : L.Pairwise (· < ·))
    (hanti : ∀ x ∈ s.support, ∀ y ∈ s.support, ¬ (x < y)) :
    (∑ x ∈ L.toFinset, s x) = 0 ∨ ∃ x ∈ L, x ∈ s.support ∧ (∑ y ∈ L.toFinset, s y) = s x := by
  let S := L.toFinset.filter (· ∈ s.support)
  have hsum_eq : ∑ x ∈ L.toFinset, s x = ∑ x ∈ S, s x := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases h : x ∈ s.support <;> simp [h, Finsupp.notMem_support_iff.mp]
  rw [hsum_eq]; by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hS : S = {x} := by
      ext y; simp only [Finset.mem_singleton]; refine ⟨fun hy ↦ ?_, fun e ↦ e ▸ hx⟩
      by_contra hne'
      rcases pairwise_lt_or_gt hpair (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
        (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1) hne' with hlt | hlt
      · exact hanti y (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).2 hlt
      · exact hanti x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 hlt
    exact Or.inr ⟨x, List.mem_toFinset.mp (Finset.mem_filter.mp hx).1,
      (Finset.mem_filter.mp hx).2, by rw [hS, Finset.sum_singleton]⟩
  · exact Or.inl (by rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty])

/-- Abstract antichain characterization for fundamental-weight polytope lattice points. -/
theorem fundamental_iff_of_bounds {α : Type*} [LT α] {P : Set (α →₀ ℕ)} (inRk : α → Prop)
    (h1 : ∀ {s}, s ∈ P → ∀ x, s x ≤ 1 ∧ (s x ≠ 0 → inRk x))
    (hpair : ∀ {s}, s ∈ P → ∀ {x y : α}, 1 ≤ s x → 1 ≤ s y → x < y → False)
    (hrev : ∀ {s}, (∀ x, s x ≤ 1) → (∀ x ∈ s.support, inRk x) →
      (∀ x ∈ s.support, ∀ y ∈ s.support, ¬ (x < y)) → s ∈ P) (s : α →₀ ℕ) :
    s ∈ P ↔ (∀ x, s x ≤ 1) ∧ (∀ x ∈ s.support, inRk x) ∧
      (∀ x ∈ s.support, ∀ y ∈ s.support, ¬ (x < y)) :=
  ⟨fun hs ↦ ⟨fun x ↦ (h1 hs x).1,
    fun x hx ↦ (h1 hs x).2 (Finsupp.mem_support_iff.mp hx),
    fun x hx y hy hlt ↦ hpair hs (x := x) (y := y)
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)) hlt⟩,
   fun ⟨h01, hsupp, hanti⟩ ↦ hrev h01 hsupp hanti⟩

/-- Splits `∑ r ∈ Finset.Icc i j, m r` at an intermediate index `k` (`i ≤ k ≤ j`). -/
theorem sum_Icc_eq_Ico_add_add_Ioc {n : ℕ} (m : Fin n → ℕ) {i k j : Fin n}
    (hik : i ≤ k) (hkj : k ≤ j) :
    ∑ r ∈ Finset.Icc i j, m r =
      (∑ r ∈ Finset.Ico i k, m r) + m k + ∑ r ∈ Finset.Ioc k j, m r := by
  have h1 : Finset.Icc i j = Finset.Ico i k ∪ Finset.Icc k j := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.Ico i k) (Finset.Icc k j) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  have h2 : Finset.Icc k j = insert k (Finset.Ioc k j) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    refine ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun e ↦ Or.inl e.symm)
      (fun h ↦ Or.inr ⟨h, h2⟩), ?_⟩
    rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_rfl, hkj⟩
    · exact ⟨h1.le, h2⟩
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_insert (by simp), add_assoc]

/-- Splits `∑ r ∈ Finset.Ici i, m r` at an index `k ≥ i`. -/
theorem sum_Ici_eq_Ico_add_add_Ioi {n : ℕ} (m : Fin n → ℕ) {i k : Fin n} (hik : i ≤ k) :
    ∑ r ∈ Finset.Ici i, m r = (∑ r ∈ Finset.Ico i k, m r) + m k + ∑ r ∈ Finset.Ioi k, m r := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.2
  have h1 : Finset.Ici i = Finset.Icc i ⟨n - 1, by omega⟩ := by
    ext r; simp only [Finset.mem_Ici, Finset.mem_Icc, Fin.le_def]; omega
  have h2 : Finset.Ioi k = Finset.Ioc k ⟨n - 1, by omega⟩ := by
    ext r; simp only [Finset.mem_Ioi, Finset.mem_Ioc, Fin.le_def, Fin.lt_def]; omega
  rw [h1, h2]; exact sum_Icc_eq_Ico_add_add_Ioc m hik (by change k.1 ≤ n - 1; omega)

/-- Rewrites `Finset.Icc i (k - 1)` as `Finset.Ico i k` in `Fin n`. -/
theorem finset_Icc_pred_eq_Ico {n : ℕ} (i k : Fin n) (hk : 0 < k.1) :
    Finset.Icc i ⟨k.1 - 1, by omega⟩ = Finset.Ico i k := by
  ext r; simp only [Finset.mem_Icc, Finset.mem_Ico, Fin.le_def, Fin.lt_def]; omega

/-- Rewrites `Finset.Icc (k + 1) j` as `Finset.Ioc k j` in `Fin n`. -/
theorem finset_Icc_succ_eq_Ioc {n : ℕ} (k j : Fin n) (hk : k.1 + 1 < n) :
    Finset.Icc ⟨k.1 + 1, hk⟩ j = Finset.Ioc k j := by
  ext r; simp only [Finset.mem_Icc, Finset.mem_Ioc, Fin.le_def, Fin.lt_def]; omega

/-- Rewrites `Finset.Ici (k + 1)` as `Finset.Ioi k` in `Fin n`. -/
theorem finset_Ici_succ_eq_Ioi {n : ℕ} (k : Fin n) (hk : k.1 + 1 < n) :
    Finset.Ici ⟨k.1 + 1, hk⟩ = Finset.Ioi k := by
  ext r; simp only [Finset.mem_Ici, Finset.mem_Ioi, Fin.le_def, Fin.lt_def]; omega

/-- Prefix chain bound before index `k` for `m + Pi.single k 1`. -/
theorem prefix_bound_of_lt_k {n : ℕ} {α : Type*} (leftOf rightVal : α → ℕ)
    (hlr : ∀ γ, leftOf γ ≤ rightVal γ) (k : Fin n) (m : Fin n → ℕ) (s : α → ℕ) {i : Fin n}
    {C : Finset α} (hC : ∀ γ ∈ C, i.1 ≤ leftOf γ ∧ rightVal γ < k.1)
    (hchain : ∀ (hk : 0 < k.1) (_ : i ≤ ⟨k.1 - 1, by omega⟩),
      (∑ γ ∈ C, s γ) ≤ ∑ r ∈ Finset.Icc i ⟨k.1 - 1, by omega⟩, (m + Pi.single k 1 : Fin n → ℕ) r) :
    (∑ γ ∈ C, s γ) ≤ ∑ r ∈ Finset.Ico i k, m r := by
  by_cases hne : C.Nonempty
  · obtain ⟨γ₀, hγ₀⟩ := hne
    have h1 := (hC γ₀ hγ₀).1; have h2 := (hC γ₀ hγ₀).2; have h3 := hlr γ₀
    have hk : 0 < k.1 := by omega
    have hle := hchain hk (by change i.1 ≤ k.1 - 1; omega)
    rw [finset_Icc_pred_eq_Ico i k hk] at hle
    refine hle.trans_eq (Finset.sum_congr rfl fun r hr ↦ ?_)
    have hrk : r ≠ k := fun e ↦ by subst e; simp at hr
    simp [Pi.add_apply, hrk]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact Nat.zero_le _

/-- Any multi-exponent of degree `boundOf p + 1` is nonzero. -/
theorem min_viol_ne_zero {ι α : Type*} {rootsOf : ι → List α} {boundOf : ι → ℕ}
    {s : α →₀ ℕ} (h : ∃ p : ι, IsSupportedOn s (rootsOf p) ∧ expDegree s = boundOf p + 1) :
    s ≠ 0 := by
  obtain ⟨_, _, hdeg⟩ := h; intro h0; rw [h0, expDegree_zero] at hdeg; omega

/-- Distinct minimal violations of a family of path-sum bounds are incomparable. -/
theorem min_viol_not_le {ι α : Type*} {rootsOf : ι → List α} {boundOf : ι → ℕ}
    {s t : α →₀ ℕ} (hs : ∃ p : ι, IsSupportedOn s (rootsOf p) ∧ expDegree s = boundOf p + 1)
    (ht : ∀ u, u ≠ t → u ≤ t → ∀ q : ι, IsSupportedOn u (rootsOf q) → expDegree u ≤ boundOf q)
    (hne : s ≠ t) : ¬ (s ≤ t) := fun hst ↦ by
  obtain ⟨p, hsupp, hdeg⟩ := hs; have := ht s hne hst p hsupp; omega

/-- Minimality forces any witnessing path bound `boundOf p₀ + 1 ≤ expDegree s` to be an equality. -/
theorem min_viol_eq_of_le {ι α : Type*} {rootsOf : ι → List α} {boundOf : ι → ℕ}
    {s : α →₀ ℕ} (hs : s ≠ 0) {p₀ : ι} (hsupp₀ : IsSupportedOn s (rootsOf p₀))
    (hmin : ∀ u, u ≠ s → u ≤ s → ∀ q : ι, IsSupportedOn u (rootsOf q) → expDegree u ≤ boundOf q)
    (hle : boundOf p₀ + 1 ≤ expDegree s) : expDegree s = boundOf p₀ + 1 := by
  obtain ⟨α, hα⟩ := Finsupp.support_nonempty_iff.mpr hs
  have hts : s - Finsupp.single α 1 ≤ s := Finsupp.le_def.mpr fun _ ↦ Nat.sub_le _ _
  have htdeg :=
    expDegree_sub_single_one (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hα))
  have htne : s - Finsupp.single α 1 ≠ s := fun e ↦ by rw [e] at htdeg; omega
  have htle := hmin (s - Finsupp.single α 1) htne hts p₀ (hsupp₀.mono hts); omega

/-- Disjointness and chain preservation when splicing a chain bounded by `γ` before a chain
bounded below by `β > γ`. -/
theorem chain_union_of_lt {α : Type*} [PartialOrder α] [DecidableEq α]
    {C' P : Finset α} {γ β : α} (hγltβ : γ < β)
    (hC'le : ∀ x ∈ C', x ≤ γ) (hC'ch : ∀ x ∈ C', ∀ y ∈ C', x ≤ y ∨ y ≤ x)
    (hPch : ∀ x ∈ P, ∀ y ∈ P, x ≤ y ∨ y ≤ x) (hPle : ∀ y ∈ P, β ≤ y) :
    Disjoint C' P ∧ ∀ x ∈ C' ∪ P, ∀ y ∈ C' ∪ P, x ≤ y ∨ y ≤ x := by
  refine ⟨Finset.disjoint_left.mpr fun x hxC hxP ↦
      not_lt_of_ge ((hPle x hxP).trans (hC'le x hxC)) hγltβ, fun x hx y hy ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hC'ch x hx y hy
  · exact Or.inl (((hC'le x hx).trans hγltβ.le).trans (hPle y hy))
  · exact Or.inr (((hC'le y hy).trans hγltβ.le).trans (hPle x hx))
  · exact hPch x hx y hy

private def validRootPairs {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLE α] (leftOf : α → Fin n) (β : α) : Finset (Fin n × Finset α) :=
  Finset.univ.filter fun p ↦ p.1 ≤ leftOf β ∧ β ∈ p.2 ∧
    (∀ γ ∈ p.2, p.1 ≤ leftOf γ ∧ γ ≤ β) ∧ ∀ γ₁ ∈ p.2, ∀ γ₂ ∈ p.2, γ₁ ≤ γ₂ ∨ γ₂ ≤ γ₁

private lemma mem_validRootPairs {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] {leftOf : α → Fin n} {β : α} {p : Fin n × Finset α} :
    p ∈ validRootPairs leftOf β ↔ p.1 ≤ leftOf β ∧ β ∈ p.2 ∧
      (∀ γ ∈ p.2, p.1 ≤ leftOf γ ∧ γ ≤ β) ∧ ∀ γ₁ ∈ p.2, ∀ γ₂ ∈ p.2, γ₁ ≤ γ₂ ∨ γ₂ ≤ γ₁ := by
  simp [validRootPairs]

private lemma validRootPairs_nonempty {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] (leftOf : α → Fin n) (β : α) :
    (validRootPairs leftOf β).Nonempty :=
  ⟨(leftOf β, {β}), mem_validRootPairs.mpr ⟨le_rfl, Finset.mem_singleton_self β,
    by simp, by simp⟩⟩

private def chainExcessScore {n : ℕ} {α : Type*} (m : Fin n → ℕ) (k : Fin n) (s : α →₀ ℕ)
    (p : Fin n × Finset α) : ℤ := (∑ γ ∈ p.2, (s γ : ℤ)) - ∑ r ∈ Finset.Ico p.1 k, (m r : ℤ)

private def excessLowerSet {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLE α] (leftOf : α → Fin n) (inRk : α → Prop) [DecidablePred inRk]
    (m : Fin n → ℕ) (k : Fin n) (s : α →₀ ℕ) : Finset α :=
  (Finset.univ.filter inRk).filter fun β ↦ ((m k : ℤ) + 1) ≤
    (validRootPairs leftOf β).sup' (validRootPairs_nonempty leftOf β) (chainExcessScore m k s)

private def excessMinimalAntichain {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] (leftOf : α → Fin n) (inRk : α → Prop)
    [DecidablePred inRk] (m : Fin n → ℕ) (k : Fin n) (s : α →₀ ℕ) : Finset α :=
  let U := excessLowerSet leftOf inRk m k s
  U.filter fun β ↦ ∀ γ ∈ U, ¬ (γ < β)

private lemma mem_excessLowerSet {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] {leftOf : α → Fin n} {inRk : α → Prop} [DecidablePred inRk]
    {m : Fin n → ℕ} {k : Fin n} {s : α →₀ ℕ} {β : α} :
    β ∈ excessLowerSet leftOf inRk m k s ↔
      inRk β ∧ ((m k : ℤ) + 1) ≤
        (validRootPairs leftOf β).sup' (validRootPairs_nonempty leftOf β)
          (chainExcessScore m k s) := by
  simp [excessLowerSet]

private lemma mem_excessMinimalAntichain {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] {leftOf : α → Fin n} {inRk : α → Prop}
    [DecidablePred inRk] {m : Fin n → ℕ} {k : Fin n} {s : α →₀ ℕ} {β : α} :
    β ∈ excessMinimalAntichain leftOf inRk m k s ↔ β ∈ excessLowerSet leftOf inRk m k s ∧
      ∀ γ ∈ excessLowerSet leftOf inRk m k s, ¬ (γ < β) := by
  simp [excessMinimalAntichain]

private lemma antichain_step_le_support {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] (leftOf : α → Fin n) (inRk : α → Prop)
    [DecidablePred inRk] (m : Fin n → ℕ) (k : Fin n) (s : α →₀ ℕ)
    (hleft_mono : Monotone leftOf) (hRk_left : ∀ β, inRk β → leftOf β ≤ k)
    (hRk_up : ∀ {γ β}, γ ≤ β → inRk γ → leftOf β ≤ k → inRk β)
    (hprefix : ∀ {i : Fin n} {C : Finset α}, (∀ γ ∈ C, i ≤ leftOf γ ∧ leftOf γ ≤ k ∧ ¬ inRk γ) →
      (∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ ≤ γ₂ ∨ γ₂ ≤ γ₁) → (∑ γ ∈ C, s γ) ≤ ∑ r ∈ Finset.Ico i k, m r)
    {β : α} (hβA : β ∈ excessMinimalAntichain leftOf inRk m k s) : 1 ≤ s β := by
  by_contra hlt; have hs0 : s β = 0 := by omega
  obtain ⟨hβU, hβmin⟩ := mem_excessMinimalAntichain.mp hβA
  obtain ⟨hβRk, hLβ⟩ := mem_excessLowerSet.mp hβU
  obtain ⟨⟨i, C⟩, hvp, hvp_eq⟩ :=
    Finset.exists_mem_eq_sup' (validRootPairs_nonempty leftOf β) (chainExcessScore m k s)
  have hvp' := mem_validRootPairs.mp hvp
  have hscore_ge : ((m k : ℤ) + 1) ≤ chainExcessScore m k s (i, C) := by omega
  let C' := C.erase β; have hsum_eq : (∑ γ ∈ C', (s γ : ℤ)) = ∑ γ ∈ C, (s γ : ℤ) := by
    simpa [C', hs0] using Finset.add_sum_erase C (fun γ ↦ (s γ : ℤ)) hvp'.2.1
  have hch' : ∀ γ₁ ∈ C', ∀ γ₂ ∈ C', γ₁ ≤ γ₂ ∨ γ₂ ≤ γ₁ := fun γ₁ h1 γ₂ h2 ↦
    hvp'.2.2.2 γ₁ (Finset.mem_of_mem_erase h1) γ₂ (Finset.mem_of_mem_erase h2)
  by_cases hC'ne : C'.Nonempty
  · obtain ⟨γ₀, hγ₀, hmax⟩ := exists_max_of_chain hC'ne hch'
    have hγ₀_lt : γ₀ < β := lt_of_le_of_ne
      (hvp'.2.2.1 γ₀ (Finset.mem_of_mem_erase hγ₀)).2 (Finset.mem_erase.mp hγ₀).1
    by_cases hkγ₀ : inRk γ₀
    · have hLγ₀ : ((m k : ℤ) + 1) ≤ (validRootPairs leftOf γ₀).sup'
          (validRootPairs_nonempty leftOf γ₀) (chainExcessScore m k s) := by
        have hmem_vp : (i, C') ∈ validRootPairs leftOf γ₀ := mem_validRootPairs.mpr
          ⟨(hvp'.2.2.1 γ₀ (Finset.mem_of_mem_erase hγ₀)).1, hγ₀,
            fun γ hγ ↦ ⟨(hvp'.2.2.1 γ (Finset.mem_of_mem_erase hγ)).1, hmax γ hγ⟩, hch'⟩
        have hle := Finset.le_sup' (chainExcessScore m k s) hmem_vp
        have : chainExcessScore m k s (i, C') = chainExcessScore m k s (i, C) := by
          simp [chainExcessScore, hsum_eq]
        omega
      exact hβmin γ₀ (mem_excessLowerSet.mpr ⟨hkγ₀, hLγ₀⟩) hγ₀_lt
    · have hbound_int : (∑ γ ∈ C', (s γ : ℤ)) ≤ ∑ r ∈ Finset.Ico i k, (m r : ℤ) := by
        exact_mod_cast hprefix (i := i) (C := C') (fun γ hγ ↦
          ⟨(hvp'.2.2.1 γ (Finset.mem_of_mem_erase hγ)).1,
           (hleft_mono ((hmax γ hγ).trans hγ₀_lt.le)).trans (hRk_left β hβRk),
           fun hin ↦ hkγ₀ (hRk_up (hmax γ hγ) hin
             ((hleft_mono hγ₀_lt.le).trans (hRk_left β hβRk)))⟩) hch'
      dsimp [chainExcessScore] at hscore_ge; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC'ne, Finset.sum_empty] at hsum_eq
    have : (0 : ℤ) ≤ ∑ r ∈ Finset.Ico i k, (m r : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    dsimp [chainExcessScore] at hscore_ge; omega

/-- Extracts a `{0, 1}`-valued antichain multi-exponent `a ≤ s` supported on `inRk` reducing all
excess chains for `m + Pi.single k 1` to chains bounded by `m`. -/
theorem exists_antichain_minkowski_step {n : ℕ} {α : Type*} [Finite α] [PartialOrder α]
    (leftOf : α → Fin n) (inRk : α → Prop) (m : Fin n → ℕ) (k : Fin n) (s : α →₀ ℕ)
    (hleft_mono : Monotone leftOf) (hRk_left : ∀ β, inRk β → leftOf β ≤ k)
    (hRk_up : ∀ {γ β}, γ ≤ β → inRk γ → leftOf β ≤ k → inRk β)
    (hprefix : ∀ {i : Fin n} {C : Finset α}, (∀ γ ∈ C, i ≤ leftOf γ ∧ leftOf γ ≤ k ∧ ¬ inRk γ) →
      (∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ ≤ γ₂ ∨ γ₂ ≤ γ₁) → (∑ γ ∈ C, s γ) ≤ ∑ r ∈ Finset.Ico i k, m r) :
    ∃ a : α →₀ ℕ, (∀ x, a x ≤ 1) ∧ (∀ x ∈ a.support, inRk x) ∧
      (∀ x ∈ a.support, ∀ y ∈ a.support, ¬ (x < y)) ∧ a ≤ s ∧
      ∀ (i : Fin n) (Rtail : Finset (Fin n)) (P : Finset α), i ≤ k →
        (∀ x ∈ P, ∀ y ∈ P, x ≤ y ∨ y ≤ x) → (∀ x ∈ P, i ≤ leftOf x) →
        ((∑ x ∈ P, s x) ≤ (∑ r ∈ Finset.Ico i k, m r) + m k + 1 + ∑ r ∈ Rtail, m r) →
        (∀ P₂ ⊆ P, (∀ x ∈ P₂, k < leftOf x) → (∑ x ∈ P₂, s x) ≤ ∑ r ∈ Rtail, m r) →
        (∀ (i' : Fin n) (C' P₂ : Finset α) (γ β : α), i' ≤ leftOf γ → inRk γ →
          (∀ x ∈ C', i' ≤ leftOf x ∧ x ≤ γ) → (∀ x₁ ∈ C', ∀ x₂ ∈ C', x₁ ≤ x₂ ∨ x₂ ≤ x₁) →
          β ∈ P → γ < β → P₂ ⊆ P → (∀ y ∈ P₂, β ≤ y) →
          (∑ x ∈ C', s x) + (∑ y ∈ P₂, s y) ≤
            (∑ r ∈ Finset.Ico i' k, m r) + m k + 1 + ∑ r ∈ Rtail, m r) →
        (∑ x ∈ P, (s - a) x) ≤ (∑ r ∈ Finset.Ico i k, m r) + m k + ∑ r ∈ Rtail, m r := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let U := excessLowerSet leftOf inRk m k s
  let A := excessMinimalAntichain leftOf inRk m k s
  let a : α →₀ ℕ := ⟨A, fun x ↦ if x ∈ A then 1 else 0, by simp⟩
  have ha_le : a ≤ s := fun β ↦ by
    change (if β ∈ A then 1 else 0) ≤ s β; split_ifs with hβA
    · exact antichain_step_le_support leftOf inRk m k s hleft_mono hRk_left hRk_up hprefix hβA
    · exact Nat.zero_le _
  refine ⟨a, fun x ↦ by change (if x ∈ A then 1 else 0) ≤ 1; split_ifs <;> omega,
    fun x hx ↦ (mem_excessLowerSet.mp (mem_excessMinimalAntichain.mp (show x ∈ A from hx)).1).1,
    fun x hx y hy hlt ↦ (mem_excessMinimalAntichain.mp (show y ∈ A from hy)).2 x
      (mem_excessMinimalAntichain.mp (show x ∈ A from hx)).1 hlt, ha_le, ?_⟩
  intro i Rtail P hik hPch hPleft hPs hPtail hsplice
  have hsum_split : (∑ x ∈ P, a x) + ∑ x ∈ P, (s - a) x = ∑ x ∈ P, s x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦
      DFunLike.congr_fun (add_tsub_cancel_of_le ha_le) x
  by_cases hhit : ∃ β ∈ P, β ∈ A
  · obtain ⟨β, hβP, hβA⟩ := hhit
    have haβ : a β = 1 := by change (if β ∈ A then 1 else 0) = 1; simp [hβA]
    have ha1 : 1 ≤ ∑ x ∈ P, a x := haβ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hβP
    omega
  · push Not at hhit; by_contra hgt; push Not at hgt
    have ha0 : ∑ x ∈ P, a x = 0 := Finset.sum_eq_zero fun x hx ↦ by
      change (if x ∈ A then 1 else 0) = 0; simp [hhit x hx]
    let P₁ := P.filter fun x ↦ leftOf x ≤ k
    have hP12 : ∑ x ∈ P, s x =
        (∑ x ∈ P₁, s x) + ∑ x ∈ P.filter (fun x ↦ k < leftOf x), s x := by
      simpa only [not_le] using
        (Finset.sum_filter_add_sum_filter_not P (fun x ↦ leftOf x ≤ k) s).symm
    have hP2_le := hPtail _ (Finset.filter_subset _ _) fun _ h ↦ (Finset.mem_filter.mp h).2
    have hP1_ge : (∑ r ∈ Finset.Ico i k, m r) + m k + 1 ≤ ∑ x ∈ P₁, s x := by omega
    have hP1_ne : P₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [hemp, Finset.sum_empty] at hP1_ge; omega
    have hch1 : ∀ x ∈ P₁, ∀ y ∈ P₁, x ≤ y ∨ y ≤ x := fun x hx y hy ↦
      hPch x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    obtain ⟨βmax, hβmax_mem, hβmax⟩ := exists_max_of_chain hP1_ne hch1
    have hβmax_in : inRk βmax := by
      by_contra hnot; have := hprefix (i := i) (C := P₁) (fun x hx ↦
        ⟨hPleft x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2,
         fun hin ↦ hnot (hRk_up (hβmax x hx) hin (Finset.mem_filter.mp hβmax_mem).2)⟩) hch1
      omega
    have hβmax_U : βmax ∈ U := mem_excessLowerSet.mpr ⟨hβmax_in, by
      have hge_int : ((m k : ℤ) + 1) ≤ chainExcessScore m k s (i, P₁) := by
        dsimp [chainExcessScore]
        have : (∑ r ∈ Finset.Ico i k, (m r : ℤ)) + (m k : ℤ) + 1 ≤ ∑ x ∈ P₁, (s x : ℤ) := by
          exact_mod_cast hP1_ge
        omega
      have hmem_vp1 : (i, P₁) ∈ validRootPairs leftOf βmax := mem_validRootPairs.mpr
        ⟨hPleft βmax (Finset.mem_filter.mp hβmax_mem).1, hβmax_mem,
          fun x hx ↦ ⟨hPleft x (Finset.mem_filter.mp hx).1, hβmax x hx⟩, hch1⟩
      exact hge_int.trans (Finset.le_sup' (chainExcessScore m k s) hmem_vp1)⟩
    obtain ⟨β, hβPU, hβmin⟩ := exists_min_of_chain
      ⟨βmax, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hβmax_mem).1, hβmax_U⟩⟩
      fun x hx y hy ↦ hPch x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    obtain ⟨hβP, hβU⟩ := Finset.mem_filter.mp hβPU
    obtain ⟨hβRk, _⟩ := mem_excessLowerSet.mp hβU
    obtain ⟨γ, hγU, hγltβ⟩ : ∃ γ ∈ U, γ < β := by
      by_contra hnone; push Not at hnone
      exact hhit β hβP (mem_excessMinimalAntichain.mpr ⟨hβU, hnone⟩)
    obtain ⟨hγRk, hγsup⟩ := mem_excessLowerSet.mp hγU
    obtain ⟨⟨i', C'⟩, hvp', hvp'_eq⟩ :=
      Finset.exists_mem_eq_sup' (validRootPairs_nonempty leftOf γ) (chainExcessScore m k s)
    have hvp'm := mem_validRootPairs.mp hvp'
    have hC'_ge : (∑ r ∈ Finset.Ico i' k, m r) + m k + 1 ≤ ∑ x ∈ C', s x := by
      have hsc : ((m k : ℤ) + 1) ≤ chainExcessScore m k s (i', C') := by omega
      dsimp [chainExcessScore] at hsc
      have : ((∑ r ∈ Finset.Ico i' k, m r + m k + 1 : ℕ) : ℤ) ≤ ((∑ x ∈ C', s x : ℕ) : ℤ) := by
        push_cast; omega
      exact_mod_cast this
    let P_lt := P.filter fun x ↦ x < β; let P_ge := P.filter fun y ↦ β ≤ y
    have hP_split : ∑ x ∈ P, s x = (∑ x ∈ P_lt, s x) + ∑ y ∈ P_ge, s y := by
      have h := (Finset.sum_filter_add_sum_filter_not P (fun x ↦ β ≤ x) s).symm
      have hlt_eq : P.filter (fun x ↦ ¬ β ≤ x) = P_lt := by
        ext x; simp only [P_lt, Finset.mem_filter]
        refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, not_le_of_gt hlt⟩⟩
        rcases hPch x hx β hβP with hle | hle
        · exact lt_of_le_of_ne hle fun e ↦ hnot e.symm.le
        · exact absurd hle hnot
      rw [hlt_eq, add_comm] at h; exact h
    have hP_ge_bound := hsplice i' C' P_ge γ β hvp'm.1 hγRk hvp'm.2.2.1 hvp'm.2.2.2 hβP hγltβ
      (Finset.filter_subset _ _) fun _ h ↦ (Finset.mem_filter.mp h).2
    have hP_lt_bound : (∑ x ∈ P_lt, s x) ≤ (∑ r ∈ Finset.Ico i k, m r) + m k := by
      by_cases hne_lt : P_lt.Nonempty
      · have hch_lt : ∀ x ∈ P_lt, ∀ y ∈ P_lt, x ≤ y ∨ y ≤ x := fun x hx y hy ↦
          hPch x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        obtain ⟨β', hβ'mem, hβ'max⟩ := exists_max_of_chain hne_lt hch_lt
        obtain ⟨hβ'P, hβ'lt⟩ := Finset.mem_filter.mp hβ'mem
        by_cases hkβ' : inRk β'
        · have hLβ'_lt : (validRootPairs leftOf β').sup'
              (validRootPairs_nonempty leftOf β') (chainExcessScore m k s) < ((m k : ℤ) + 1) := by
            by_contra hge; push Not at hge
            exact not_le_of_gt hβ'lt
              (hβmin β' (Finset.mem_filter.mpr ⟨hβ'P, mem_excessLowerSet.mpr ⟨hkβ', hge⟩⟩))
          have hmem_vp_lt : (i, P_lt) ∈ validRootPairs leftOf β' := mem_validRootPairs.mpr
            ⟨hPleft β' hβ'P, hβ'mem,
              fun x hx ↦ ⟨hPleft x (Finset.mem_filter.mp hx).1, hβ'max x hx⟩, hch_lt⟩
          have hsc_le := Finset.le_sup' (chainExcessScore m k s) hmem_vp_lt
          dsimp [chainExcessScore] at hsc_le; have : ((∑ x ∈ P_lt, s x : ℕ) : ℤ) ≤
              ((∑ r ∈ Finset.Ico i k, m r + m k : ℕ) : ℤ) := by push_cast; omega
          exact_mod_cast this
        · have := hprefix (i := i) (C := P_lt) (fun x hx ↦
            ⟨hPleft x (Finset.mem_filter.mp hx).1,
             (hleft_mono ((hβ'max x hx).trans hβ'lt.le)).trans (hRk_left β hβRk),
             fun hin ↦ hkβ' (hRk_up (hβ'max x hx) hin
               ((hleft_mono hβ'lt.le).trans (hRk_left β hβRk)))⟩) hch_lt
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_lt, Finset.sum_empty]; exact Nat.zero_le _
    omega

/-- Inductively extends a fundamental-weight Minkowski decomposition step `m + Pi.single k 1` to
general weights `m₁ + m₂`. -/
theorem minkowski_of_add_single {n : ℕ} {α : Type*}
    (S : (Fin n → ℕ) → Set (α →₀ ℕ)) (hzero : (0 : α →₀ ℕ) ∈ S 0)
    (hadd : ∀ {m₁ m₂ a b}, a ∈ S m₁ → b ∈ S m₂ → a + b ∈ S (m₁ + m₂))
    (hsingle : ∀ (m : Fin n → ℕ) (k : Fin n) {s}, s ∈ S (m + Pi.single k 1) →
      ∃ a ∈ S (Pi.single k 1), ∃ b ∈ S m, a + b = s)
    {m₁ m₂ : Fin n → ℕ} {s : α →₀ ℕ} (hs : s ∈ S (m₁ + m₂)) :
    ∃ a ∈ S m₁, ∃ b ∈ S m₂, a + b = s := by
  classical
  induction hN : (∑ r : Fin n, m₁ r) generalizing m₁ s with
  | zero =>
    have hm1 : m₁ = 0 := by
      ext r; simp only [Pi.zero_apply]
      have := Finset.single_le_sum (f := m₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      omega
    subst hm1; exact ⟨0, hzero, s, by simpa using hs, zero_add s⟩
  | succ d ih =>
    obtain ⟨k, hk⟩ : ∃ k : Fin n, 0 < m₁ k := by
      by_contra hnot; push Not at hnot; have : ∑ r : Fin n, m₁ r = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (hnot r)
      omega
    let m₁' : Fin n → ℕ := Function.update m₁ k (m₁ k - 1)
    have hm1_eq : m₁ = m₁' + Pi.single k 1 := by
      ext r; simp only [m₁', Pi.add_apply, Function.update_apply, Pi.single_apply]
      split_ifs with hr <;> [subst hr; skip] <;> omega
    have hsum' : ∑ r : Fin n, m₁' r = d := by
      have h1 : ∑ r : Fin n, m₁ r = (∑ r : Fin n, m₁' r) + ∑ r : Fin n, Pi.single k 1 r := by
        simp only [hm1_eq, Pi.add_apply, Finset.sum_add_distrib]
      have h2 : ∑ r : Fin n, Pi.single k (1 : ℕ) r = 1 := by simp [Pi.single_apply]
      omega
    have hs' : s ∈ S ((m₁' + m₂) + Pi.single k 1) := by
      rwa [show (m₁' + m₂) + Pi.single k 1 = m₁ + m₂ by rw [hm1_eq, add_right_comm]]
    obtain ⟨a₁, ha₁, s', hs'mem, ha₁s'⟩ := hsingle (m₁' + m₂) k hs'
    obtain ⟨a₂, ha₂, b, hb, ha₂b⟩ := ih hs'mem hsum'
    exact ⟨a₂ + a₁, hm1_eq ▸ hadd ha₂ ha₁, b, hb,
      by rw [← ha₁s', ← ha₂b, add_comm a₂ a₁, add_assoc]⟩

/-! ### Strictly upper-triangular finite-sum identity for straightening -/

private lemma upperTri_rect_sub_quadrant_aux {m : ℕ} (u : Fin m → Fin m → ℕ)
    (hu : ∀ i j : Fin m, j ≤ i → u i j = 0) {i₀ j₀ : Fin m} (hij : i₀ ≤ j₀) :
    (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (u i j : ℤ)) -
      (∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (u i j : ℤ)) =
    (∑ j ∈ Finset.Iic j₀, ∑ i : Fin m, (u i j : ℤ)) -
      (∑ i ∈ Finset.Iio i₀, ∑ j : Fin m, (u i j : ℤ)) := by
  have hcol_split : (∑ j ∈ Finset.Iic j₀, ∑ i : Fin m, (u i j : ℤ)) =
      (∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Iic j₀, (u i j : ℤ)) +
        ∑ i ∈ Finset.Ici i₀, ∑ j ∈ Finset.Iic j₀, (u i j : ℤ) := by
    rw [Finset.sum_comm]
    have huniv : (Finset.univ : Finset (Fin m)) = Finset.Iio i₀ ∪ Finset.Ici i₀ := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
        true_iff]; exact lt_or_ge i i₀
    have hdisj : Disjoint (Finset.Iio i₀) (Finset.Ici i₀) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        not_le_of_gt (Finset.mem_Iio.mp h1) (Finset.mem_Ici.mp h2)
    rw [huniv, Finset.sum_union hdisj]
  have hrow_split : (∑ i ∈ Finset.Iio i₀, ∑ j : Fin m, (u i j : ℤ)) =
      (∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Iic j₀, (u i j : ℤ)) +
        ∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (u i j : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have huniv : (Finset.univ : Finset (Fin m)) = Finset.Iic j₀ ∪ Finset.Ioi j₀ := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi,
        true_iff]; exact le_or_gt j j₀
    have hdisj : Disjoint (Finset.Iic j₀) (Finset.Ioi j₀) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦
        not_lt_of_ge (Finset.mem_Iic.mp h1) (Finset.mem_Ioi.mp h2)
    rw [huniv, Finset.sum_union hdisj]
  have hrect : (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (u i j : ℤ)) =
      ∑ i ∈ Finset.Ici i₀, ∑ j ∈ Finset.Iic j₀, (u i j : ℤ) := by
    have hIci : Finset.Ici i₀ = Finset.Icc i₀ j₀ ∪ Finset.Ioi j₀ := by
      ext i; simp only [Finset.mem_Ici, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioi]
      exact ⟨fun hi ↦ (le_or_gt i j₀).imp (fun hij' ↦ ⟨hi, hij'⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ hij.trans hgt.le⟩
    have hd1 : Disjoint (Finset.Icc i₀ j₀) (Finset.Ioi j₀) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦
        not_lt_of_ge (Finset.mem_Icc.mp h1).2 (Finset.mem_Ioi.mp h2)
    rw [hIci, Finset.sum_union hd1]
    have htail : (∑ i ∈ Finset.Ioi j₀, ∑ j ∈ Finset.Iic j₀, (u i j : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [hu i j ((Finset.mem_Iic.mp hj).trans (Finset.mem_Ioi.mp hi).le)]; rfl
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub : Finset.Icc i₀ j₀ ⊆ Finset.Iic j₀ := fun j hj ↦
      Finset.mem_Iic.mpr (Finset.mem_Icc.mp hj).2
    refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
    have hji : j ≤ i := by
      have hj1 := Finset.mem_Iic.mp hj
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hlt : j < i₀ := lt_of_not_ge fun hge ↦ hnot (Finset.mem_Icc.mpr ⟨hge, hj1⟩)
      exact hlt.le.trans hi1
    rw [hu i j hji]; rfl
  rw [hcol_split, hrow_split, hrect]; omega

/-- For strictly upper-triangular matrices `M` and `N` with identical row sums and identical
column sums, the difference of their sums over any square `[i₀, j₀] × [i₀, j₀]` (`i₀ < j₀`)
equals the difference of their sums over the strict upper-right quadrant `[0, i₀) × (j₀, m)`. -/
theorem upperTri_rect_sub_quadrant {m : ℕ} (M N : Fin m → Fin m → ℕ)
    (hM : ∀ i j : Fin m, j ≤ i → M i j = 0)
    (hN : ∀ i j : Fin m, j ≤ i → N i j = 0)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, M i j = ∑ j : Fin m, N i j)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, M i j = ∑ i : Fin m, N i j)
    {i₀ j₀ : Fin m} (hij : i₀ < j₀) :
    (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (M i j : ℤ)) -
      (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (N i j : ℤ)) =
    (∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (M i j : ℤ)) -
      (∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (N i j : ℤ)) := by
  have h1 := upperTri_rect_sub_quadrant_aux M hM hij.le
  have h2 := upperTri_rect_sub_quadrant_aux N hN hij.le
  have hcol_eq : (∑ j ∈ Finset.Iic j₀, ∑ i : Fin m, (M i j : ℤ)) =
      ∑ j ∈ Finset.Iic j₀, ∑ i : Fin m, (N i j : ℤ) :=
    Finset.sum_congr rfl fun j _ ↦ by exact_mod_cast hcol j
  have hrow_eq : (∑ i ∈ Finset.Iio i₀, ∑ j : Fin m, (M i j : ℤ)) =
      ∑ i ∈ Finset.Iio i₀, ∑ j : Fin m, (N i j : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ by exact_mod_cast hrow i
  omega

end Papers.arxiv_2401_01634
