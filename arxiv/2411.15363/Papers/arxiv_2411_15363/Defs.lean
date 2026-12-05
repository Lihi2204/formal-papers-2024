module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert P. Streit, Vijay K. Garg, "The
   Polymatroid Representation of a Greedoid, and Associated Galois Connections",
   arXiv:2411.15363, https://arxiv.org/abs/2411.15363. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Greedoid.FlatLattice
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Closure
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Core Definitions for Streit–Garg (arXiv:2411.15363)

This module defines the paper-specific structures, predicates, and basic API for
*The Polymatroid Representation of a Greedoid, and Associated Galois Connections*
(`arXiv:2411.15363`) on top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Polymatroid span closure operator `polymatroidSpan` and closed-set lattice `PolymatroidCloseds`
- Lemma `lem:gc-join` (`galoisConnection_lower_iff_map_sup`, `galoisConnection_upper_iff_map_inf`)
- Polymatroid representations (`IsPolymatroidRep`), integral representations (`IsIntegralRep`),
  and aligned representations (`IsAlignedWith`, `IsAligned`, `IsAlignedRep`)
- Optimistic and strongly optimistic greedoids (`IsOptimistic`, `IsStronglyOptimistic`)
- Greedy words, linear greedy optimality, and strong exchange (`IsGreedyWord`, `GreedyOptimal`,
  `HasStrongExchange`)
- The greedy representation (`minorBasisRank`, `psiFn`, `IsGreedyRepFeasible`, `greedyRep`)
- The greatest representation (`greatestRepNat`, `greatestRep`), Moore-family flat supports
  (`FlatSupportsClosedUnderInter`), strong polymatroid greedoids (`IsStrongPolymatroidGreedoid`),
  and distributive supermatroids (`IsDistributiveSupermatroid`).
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid

variable {α : Type*} [DecidableEq α]

/-! ### Polymatroid Span and Lattice of Closed Sets -/

/-- The raw span map `σ_ρ(X) = {y ∈ Σ | ρ(X ∪ {y}) = ρ(X)}` of any real-valued set function `ρ`. -/
noncomputable def polymatroidSpanFn [Fintype α] (ρ : Finset α → ℝ) (X : Finset α) : Finset α :=
  @Finset.filter α (fun y ↦ ρ (insert y X) = ρ X) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_polymatroidSpanFn_iff [Fintype α] (ρ : Finset α → ℝ) (X : Finset α) (y : α) :
    y ∈ polymatroidSpanFn ρ X ↔ ρ (insert y X) = ρ X := by
  simp [polymatroidSpanFn]

/-- Adding any finite set of zero-marginal elements leaves a polymatroid rank function unchanged. -/
theorem rho_union_eq_of_forall_insert_eq {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    {X S : Finset α} (hS : ∀ y ∈ S, ρ (insert y X) = ρ X) : ρ (X ∪ S) = ρ X := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hT : ρ (X ∪ T) = ρ X := ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))
    have haX : ρ (insert a X) = ρ X := hS a (Finset.mem_insert_self a T)
    have h1 : marginalReturn ρ a (X ∪ T) ≤ marginalReturn ρ a X :=
      hρ.marginalReturn_le_of_subset Finset.subset_union_left a
    have h2 : 0 ≤ marginalReturn ρ a (X ∪ T) := hρ.marginalReturn_nonneg a (X ∪ T)
    rw [marginalReturn_def, marginalReturn_def, haX, sub_self] at h1
    rw [marginalReturn_def] at h2
    have heq : ρ (insert a (X ∪ T)) = ρ (X ∪ T) := by linarith
    rw [Finset.union_insert, heq, hT]

/-- A polymatroid rank function is invariant under its span operator: `ρ(σ_ρ(X)) = ρ(X)`. -/
theorem rho_polymatroidSpanFn [Fintype α] {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    (X : Finset α) : ρ (polymatroidSpanFn ρ X) = ρ X := by
  have hsub : X ⊆ polymatroidSpanFn ρ X := by
    intro y hy
    rw [mem_polymatroidSpanFn_iff, Finset.insert_eq_of_mem hy]
  have hunion : X ∪ polymatroidSpanFn ρ X = polymatroidSpanFn ρ X :=
    Finset.union_eq_right.mpr hsub
  rw [← hunion]
  exact rho_union_eq_of_forall_insert_eq hρ (fun y hy ↦ (mem_polymatroidSpanFn_iff ρ X y).mp hy)

/-- The span `σ_ρ` of a polymatroid rank function as a canonical `ClosureOperator (Finset α)`. -/
noncomputable def polymatroidSpan [Fintype α] (ρ : Finset α → ℝ) (hρ : IsPolymatroidFn ρ) :
    ClosureOperator (Finset α) :=
  ClosureOperator.mk' (polymatroidSpanFn ρ)
    (fun X Y hXY y hy ↦ by
      rw [mem_polymatroidSpanFn_iff] at hy ⊢
      have h1 : marginalReturn ρ y Y ≤ marginalReturn ρ y X := hρ.marginalReturn_le_of_subset hXY y
      have h2 : 0 ≤ marginalReturn ρ y Y := hρ.marginalReturn_nonneg y Y
      rw [marginalReturn_def, marginalReturn_def, hy, sub_self] at h1
      rw [marginalReturn_def] at h2
      linarith)
    (fun X y hy ↦ by rw [mem_polymatroidSpanFn_iff, Finset.insert_eq_of_mem hy])
    (fun X y hy ↦ by
      rw [mem_polymatroidSpanFn_iff] at hy ⊢
      have hsub : X ⊆ polymatroidSpanFn ρ X := fun z hz ↦ by
        rw [mem_polymatroidSpanFn_iff, Finset.insert_eq_of_mem hz]
      have hle1 : ρ X ≤ ρ (insert y X) := hρ.monotone (Finset.subset_insert y X)
      have hle2 : ρ (insert y X) ≤ ρ (insert y (polymatroidSpanFn ρ X)) :=
        hρ.monotone (Finset.insert_subset_insert y hsub)
      rw [hy, rho_polymatroidSpanFn hρ X] at hle2
      linarith)

@[simp]
theorem polymatroidSpan_apply [Fintype α] {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    (X : Finset α) : polymatroidSpan ρ hρ X = polymatroidSpanFn ρ X := by rfl

theorem mem_polymatroidSpan_iff [Fintype α] {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    (X : Finset α) (y : α) : y ∈ polymatroidSpan ρ hρ X ↔ ρ (insert y X) = ρ X :=
  mem_polymatroidSpanFn_iff ρ X y

theorem rho_polymatroidSpan [Fintype α] {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    (X : Finset α) : ρ (polymatroidSpan ρ hρ X) = ρ X :=
  rho_polymatroidSpanFn hρ X

/-- The lattice `L(ρ)` of `ρ`-closed subsets of `α`. -/
abbrev PolymatroidCloseds [Fintype α] (ρ : Finset α → ℝ) (hρ : IsPolymatroidFn ρ) : Type _ :=
  (polymatroidSpan ρ hρ).Closeds

/-- The lattice structure on `L(ρ)` lifted via the Galois insertion of `polymatroidSpan`. -/
noncomputable scoped instance instLatticePolymatroidCloseds [Fintype α]
    {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ) : Lattice (PolymatroidCloseds ρ hρ) :=
  (polymatroidSpan ρ hρ).gi.liftLattice

/-- The bounded order structure on `L(ρ)` with bottom `σ_ρ(∅)` and top `Finset.univ`. -/
noncomputable scoped instance instBoundedOrderPolymatroidCloseds [Fintype α]
    {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ) : BoundedOrder (PolymatroidCloseds ρ hρ) where
  top := ⟨Finset.univ, by
    rw [ClosureOperator.isClosed_iff]
    exact Finset.Subset.antisymm (Finset.subset_univ _) ((polymatroidSpan ρ hρ).le_closure _)⟩
  le_top C := Finset.subset_univ (C : Finset α)
  bot := (polymatroidSpan ρ hρ).toCloseds ∅
  bot_le C := by
    change polymatroidSpan ρ hρ ∅ ⊆ (C : Finset α)
    exact (polymatroidSpan ρ hρ).closure_min (Finset.empty_subset _) C.2

theorem polymatroidCloseds_inf_val [Fintype α] {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    (C₁ C₂ : PolymatroidCloseds ρ hρ) :
    ((C₁ ⊓ C₂ : PolymatroidCloseds ρ hρ) : Finset α) = (C₁ : Finset α) ∩ (C₂ : Finset α) := by
  have hcl : (polymatroidSpan ρ hρ).IsClosed ((C₁ : Finset α) ∩ (C₂ : Finset α)) := by
    rw [ClosureOperator.isClosed_iff_closure_le]
    have h := (polymatroidSpan ρ hρ).closure_inf_le (C₁ : Finset α) (C₂ : Finset α)
    simpa only [C₁.2.closure_eq, C₂.2.closure_eq] using h
  let M : PolymatroidCloseds ρ hρ := ⟨(C₁ : Finset α) ∩ (C₂ : Finset α), hcl⟩
  have h1 : C₁ ⊓ C₂ ≤ M := Finset.subset_inter (inf_le_left (a := C₁) (b := C₂))
    (inf_le_right (a := C₁) (b := C₂))
  have h2 : M ≤ C₁ ⊓ C₂ := le_inf (Finset.inter_subset_left : M ≤ C₁)
    (Finset.inter_subset_right : M ≤ C₂)
  exact Finset.Subset.antisymm h1 h2

theorem polymatroidCloseds_sup_val [Fintype α] {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    (C₁ C₂ : PolymatroidCloseds ρ hρ) :
    ((C₁ ⊔ C₂ : PolymatroidCloseds ρ hρ) : Finset α) =
      polymatroidSpan ρ hρ ((C₁ : Finset α) ∪ (C₂ : Finset α)) := by
  let S : PolymatroidCloseds ρ hρ :=
    (polymatroidSpan ρ hρ).toCloseds ((C₁ : Finset α) ∪ (C₂ : Finset α))
  have h1 : C₁ ⊔ C₂ ≤ S := sup_le
    ((Finset.subset_union_left).trans ((polymatroidSpan ρ hρ).le_closure _))
    ((Finset.subset_union_right).trans ((polymatroidSpan ρ hρ).le_closure _))
  have h2 : S ≤ C₁ ⊔ C₂ := (polymatroidSpan ρ hρ).closure_min
    (Finset.union_subset (le_sup_left (a := C₁) (b := C₂)) (le_sup_right (a := C₁) (b := C₂)))
    (C₁ ⊔ C₂).2
  exact Finset.Subset.antisymm h1 h2

theorem polymatroidCloseds_lt_iff_rho_lt [Fintype α] {ρ : Finset α → ℝ} (hρ : IsPolymatroidFn ρ)
    {C₁ C₂ : PolymatroidCloseds ρ hρ} (hle : C₁ ≤ C₂) :
    C₁ < C₂ ↔ ρ (C₁ : Finset α) < ρ (C₂ : Finset α) := by
  constructor
  · intro hlt
    have hss : (C₁ : Finset α) ⊂ (C₂ : Finset α) := hlt
    obtain ⟨y, hy₂, hy₁⟩ := Finset.exists_of_ssubset hss
    have hnot : ρ (insert y (C₁ : Finset α)) ≠ ρ (C₁ : Finset α) := by
      intro heq
      have hmem : y ∈ polymatroidSpan ρ hρ (C₁ : Finset α) :=
        (mem_polymatroidSpan_iff hρ _ _).mpr heq
      rw [C₁.2.closure_eq] at hmem
      exact hy₁ hmem
    have h1 : ρ (C₁ : Finset α) ≤ ρ (insert y (C₁ : Finset α)) :=
      hρ.monotone (Finset.subset_insert y _)
    have h2 : ρ (insert y (C₁ : Finset α)) ≤ ρ (C₂ : Finset α) :=
      hρ.monotone (Finset.insert_subset hy₂ hle)
    exact lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm hnot)) h2
  · intro hlt
    exact lt_of_le_of_ne hle (fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt)

theorem polymatroidCloseds_eq_of_le_of_rho_eq [Fintype α] {ρ : Finset α → ℝ}
    (hρ : IsPolymatroidFn ρ) {C₁ C₂ : PolymatroidCloseds ρ hρ}
    (hle : C₁ ≤ C₂) (heq : ρ (C₁ : Finset α) = ρ (C₂ : Finset α)) : C₁ = C₂ := by
  by_contra hne
  have hlt := (polymatroidCloseds_lt_iff_rho_lt hρ hle).mp (lt_of_le_of_ne hle hne)
  linarith

/-! ### Lemma `lem:gc-join` (Davey–Priestley Adjoint Characterization on Finite Lattices) -/

/-- **Lemma (`lem:gc-join`, lower adjoint)**: On finite lattices `P` and `Q`, a map `φ : P → Q`
preserves all finite joins (`φ ⊥ = ⊥` and `∀ a b, φ (a ⊔ b) = φ a ⊔ φ b`) if and only if it is
the lower adjoint of a Galois connection `P ⇄ Q`. -/
theorem galoisConnection_lower_iff_map_sup {P Q : Type*}
    [Lattice P] [BoundedOrder P] [Finite P] [Lattice Q] [BoundedOrder Q]
    (φ : P → Q) :
    (φ ⊥ = ⊥ ∧ ∀ a b : P, φ (a ⊔ b) = φ a ⊔ φ b) ↔ ∃ ψ : Q → P, GaloisConnection φ ψ := by
  have : Fintype P := Fintype.ofFinite P
  constructor
  · rintro ⟨hbot, hsup⟩
    classical
    let ψ : Q → P := fun y ↦ (Finset.univ.filter (fun x : P ↦ φ x ≤ y)).sup id
    have hφ_sup : ∀ s : Finset P, φ (s.sup id) = s.sup φ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hbot
      | insert a t ha ih => rw [Finset.sup_insert, Finset.sup_insert, hsup, ih]; rfl
    refine ⟨ψ, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩)
    · have hmono : Monotone φ := fun a b hab ↦ by
        have := hsup a b
        rw [sup_eq_right.mpr hab] at this
        exact le_sup_left.trans this.symm.le
      calc φ x ≤ φ (ψ y) := hmono hxy
        _ = (Finset.univ.filter (fun z : P ↦ φ z ≤ y)).sup φ := hφ_sup _
        _ ≤ y := Finset.sup_le (fun z hz ↦ (Finset.mem_filter.mp hz).2)
  · rintro ⟨ψ, hgc⟩
    exact ⟨hgc.l_bot, fun a b ↦ hgc.l_sup⟩

/-- **Lemma (`lem:gc-join`, upper adjoint)**: On finite lattices `P` and `Q`, a map `ψ : Q → P`
preserves all finite meets (`ψ ⊤ = ⊤` and `∀ a b, ψ (a ⊓ b) = ψ a ⊓ ψ b`) if and only if it is
the upper adjoint of a Galois connection `P ⇄ Q`. -/
theorem galoisConnection_upper_iff_map_inf {P Q : Type*}
    [Lattice P] [BoundedOrder P] [Lattice Q] [BoundedOrder Q] [Finite Q]
    (ψ : Q → P) :
    (ψ ⊤ = ⊤ ∧ ∀ a b : Q, ψ (a ⊓ b) = ψ a ⊓ ψ b) ↔ ∃ φ : P → Q, GaloisConnection φ ψ := by
  have : Fintype Q := Fintype.ofFinite Q
  constructor
  · rintro ⟨htop, hinf⟩
    classical
    let φ : P → Q := fun x ↦ (Finset.univ.filter (fun y : Q ↦ x ≤ ψ y)).inf id
    have hψ_inf : ∀ s : Finset Q, ψ (s.inf id) = s.inf ψ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using htop
      | insert a t ha ih => rw [Finset.inf_insert, Finset.inf_insert, hinf, ih]; rfl
    refine ⟨φ, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
    · have hmono : Monotone ψ := fun a b hab ↦ by
        have := hinf a b
        rw [inf_eq_left.mpr hab] at this
        exact this.le.trans inf_le_right
      calc x ≤ (Finset.univ.filter (fun z : Q ↦ x ≤ ψ z)).inf ψ :=
            Finset.le_inf (fun z hz ↦ (Finset.mem_filter.mp hz).2)
        _ = ψ (φ x) := (hψ_inf _).symm
        _ ≤ ψ y := hmono hxy
    · exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩)
  · rintro ⟨φ, hgc⟩
    exact ⟨hgc.u_top, fun a b ↦ hgc.u_inf⟩

/-! ### Polymatroid Representations, Integrality, and Alignment -/

/-- A real-valued polymatroid rank function `ρ` represents a language greedoid `G` if the feasible
words of `G` are precisely the simple words `x₁ … x_k` with `ρ({x₁, …, x_i}) = i` for all
`1 ≤ i ≤ k` (Equation `eq:rep`). -/
def IsPolymatroidRep (G : LanguageGreedoid α) (ρ : Finset α → ℝ) : Prop :=
  IsPolymatroidFn ρ ∧
    ∀ w : List α, w ∈ G.words ↔
      w.Nodup ∧ ∀ i : Fin w.length, ρ ((w.take (i.1 + 1)).toFinset) = (i.1 + 1 : ℝ)

theorem isPolymatroidRep_def (G : LanguageGreedoid α) (ρ : Finset α → ℝ) :
    IsPolymatroidRep G ρ ↔
      IsPolymatroidFn ρ ∧
        ∀ w : List α, w ∈ G.words ↔
          w.Nodup ∧ ∀ i : Fin w.length, ρ ((w.take (i.1 + 1)).toFinset) = (i.1 + 1 : ℝ) := by
  rfl

theorem IsPolymatroidRep.isPolymatroidFn {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (h : IsPolymatroidRep G ρ) : IsPolymatroidFn ρ := h.1

theorem IsPolymatroidRep.rho_toFinset {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (h : IsPolymatroidRep G ρ) {w : List α} (hw : w ∈ G.words) :
    ρ w.toFinset = (w.length : ℝ) := by
  cases hw_len : w.length with
  | zero =>
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw_len
    subst hw0
    simpa using h.1.map_empty
  | succ k =>
    have hi := ((h.2 w).mp hw).2 ⟨k, by omega⟩
    have htake : w.take (k + 1) = w := List.take_of_length_le (by omega)
    rw [htake] at hi
    simpa [hw_len] using hi

theorem IsPolymatroidRep.append_singleton_mem_iff {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (h : IsPolymatroidRep G ρ) {w : List α} (hw : w ∈ G.words) (x : α) :
    w ++ [x] ∈ G.words ↔ marginalReturn ρ x w.toFinset = 1 := by
  rw [marginalReturn_def, h.rho_toFinset hw]
  constructor
  · intro hwx
    have h1 := h.rho_toFinset hwx
    have hsupp : (w ++ [x]).toFinset = insert x w.toFinset := by
      ext z; simp
    rw [hsupp, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h1
    linarith
  · intro hmr
    have hx_not : x ∉ w := by
      intro hxw
      have hins : insert x w.toFinset = w.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr hxw)
      rw [hins, h.rho_toFinset hw] at hmr
      linarith
    rw [h.2]
    refine ⟨List.nodup_append.mpr ⟨G.nodup hw, List.nodup_singleton x,
      fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb
        exact fun heq ↦ hx_not (heq ▸ ha)⟩, ?_⟩
    intro ⟨i, hi⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < w.length
    · have htake : (w ++ [x]).take (i + 1) = w.take (i + 1) :=
        List.take_append_of_le_length (by omega)
      rw [htake]
      exact ((h.2 w).mp hw).2 ⟨i, hlt⟩
    · have hi_eq : i = w.length := by omega
      subst hi_eq
      have htake : (w ++ [x]).take (w.length + 1) = w ++ [x] :=
        List.take_of_length_le (by simp)
      have hsupp : (w ++ [x]).toFinset = insert x w.toFinset := by
        ext z; simp
      rw [htake, hsupp]
      linarith

theorem IsPolymatroidRep.mem_cont_iff [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (h : IsPolymatroidRep G ρ) {w : List α} (hw : w ∈ G.words) (x : α) :
    x ∈ G.cont w ↔ marginalReturn ρ x w.toFinset = 1 := by
  rw [G.mem_cont_iff, h.append_singleton_mem_iff hw x]

/-- Characterization of polymatroid representations via the step-by-step continuation condition. -/
theorem isPolymatroidRep_iff_step {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (hρ : IsPolymatroidFn ρ) :
    IsPolymatroidRep G ρ ↔
      ∀ (w : List α), w ∈ G.words → ∀ x : α,
        w ++ [x] ∈ G.words ↔ marginalReturn ρ x w.toFinset = 1 := by
  refine ⟨fun h w hw x ↦ h.append_singleton_mem_iff hw x, fun hstep ↦ ⟨hρ, fun w ↦ ?_⟩⟩
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ ⟨List.nodup_nil, fun i ↦ (Nat.not_lt_zero _ i.2).elim⟩, fun _ ↦ G.nil_mem⟩
  | append_singleton u x ih =>
    constructor
    · intro hux
      have hu : u ∈ G.words := G.prefix_closed hux
      have ⟨hnd_u, hpref_u⟩ := ih.mp hu
      have hmr : marginalReturn ρ x u.toFinset = 1 := (hstep u hu x).mp hux
      have hx_not : x ∉ u := G.notMem_of_append_singleton_mem hux
      have hrho_u : ρ u.toFinset = (u.length : ℝ) := by
        cases hlen : u.length with
        | zero =>
          have hu0 : u = [] := List.eq_nil_of_length_eq_zero hlen
          subst hu0; simpa using hρ.map_empty
        | succ k =>
          have hk := hpref_u ⟨k, by omega⟩
          have htake : u.take (k + 1) = u := List.take_of_length_le (by omega)
          simpa [htake, hlen] using hk
      refine ⟨List.nodup_append.mpr ⟨hnd_u, List.nodup_singleton x,
        fun a ha b hb ↦ by
          simp only [List.mem_singleton] at hb; subst hb
          exact fun heq ↦ hx_not (heq ▸ ha)⟩, ?_⟩
      intro ⟨i, hi⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < u.length
      · have htake : (u ++ [x]).take (i + 1) = u.take (i + 1) :=
          List.take_append_of_le_length (by omega)
        simpa [htake] using hpref_u ⟨i, hlt⟩
      · have hi_eq : i = u.length := by omega
        subst hi_eq
        have htake : (u ++ [x]).take (u.length + 1) = u ++ [x] :=
          List.take_of_length_le (by simp)
        have hsupp : (u ++ [x]).toFinset = insert x u.toFinset := by ext z; simp
        simp only [htake, hsupp]
        rw [marginalReturn_def] at hmr
        linarith
    · rintro ⟨hnd, hpref⟩
      have hnd_u : u.Nodup := (List.nodup_append.mp hnd).1
      have hpref_u : ∀ i : Fin u.length, ρ ((u.take (i.1 + 1)).toFinset) = (i.1 + 1 : ℝ) := by
        intro ⟨i, hi⟩
        have htake : (u ++ [x]).take (i + 1) = u.take (i + 1) :=
          List.take_append_of_le_length (by omega)
        simpa [htake] using hpref ⟨i, by simp; omega⟩
      have hu : u ∈ G.words := ih.mpr ⟨hnd_u, hpref_u⟩
      have hrho_u : ρ u.toFinset = (u.length : ℝ) := by
        cases hlen : u.length with
        | zero =>
          have hu0 : u = [] := List.eq_nil_of_length_eq_zero hlen
          subst hu0; simpa using hρ.map_empty
        | succ k =>
          have hk := hpref_u ⟨k, by omega⟩
          have htake : u.take (k + 1) = u := List.take_of_length_le (by omega)
          simpa [htake, hlen] using hk
      have hlast := hpref ⟨u.length, by simp⟩
      have htake : (u ++ [x]).take (u.length + 1) = u ++ [x] :=
        List.take_of_length_le (by simp)
      have hsupp : (u ++ [x]).toFinset = insert x u.toFinset := by ext z; simp
      simp only [htake, hsupp] at hlast
      rw [hstep u hu x, marginalReturn_def, hrho_u, hlast]
      ring

/-- An integral polymatroid representation is a polymatroid representation taking integer values. -/
def IsIntegralRep (G : LanguageGreedoid α) (ρ : Finset α → ℝ) : Prop :=
  IsPolymatroidRep G ρ ∧ ∀ X : Finset α, ∃ n : ℤ, ρ X = (n : ℝ)

theorem isIntegralRep_def (G : LanguageGreedoid α) (ρ : Finset α → ℝ) :
    IsIntegralRep G ρ ↔ IsPolymatroidRep G ρ ∧ ∀ X : Finset α, ∃ n : ℤ, ρ X = (n : ℝ) := by
  rfl

theorem IsIntegralRep.isPolymatroidRep {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (h : IsIntegralRep G ρ) : IsPolymatroidRep G ρ := h.1

theorem IsIntegralRep.exists_int {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    (h : IsIntegralRep G ρ) (X : Finset α) : ∃ n : ℤ, ρ X = (n : ℝ) := h.2 X

/-- Witness predicate for Definition `def:aligned`: `φ : L(G) → L(ρ)` is order-preserving and
satisfies Agreement, Inclusion, and Cover-Preservation. -/
def IsAlignedWith [Fintype α] (G : LanguageGreedoid α) (ρ : Finset α → ℝ)
    (hρ : IsPolymatroidFn ρ) (φ : G.Flat → PolymatroidCloseds ρ hρ) : Prop :=
  Monotone φ ∧
    (∀ (w : List α) (hw : w ∈ G.words), ρ w.toFinset = ρ (φ (G.toFlat w hw) : Finset α)) ∧
    (∀ (w : List α) (hw : w ∈ G.words), w.toFinset ⊆ (φ (G.toFlat w hw) : Finset α)) ∧
    (∀ F₁ F₂ : G.Flat, F₁ ⋖ F₂ → φ F₁ ⋖ φ F₂)

theorem isAlignedWith_def [Fintype α] (G : LanguageGreedoid α) (ρ : Finset α → ℝ)
    (hρ : IsPolymatroidFn ρ) (φ : G.Flat → PolymatroidCloseds ρ hρ) :
    IsAlignedWith G ρ hρ φ ↔
      Monotone φ ∧
        (∀ (w : List α) (hw : w ∈ G.words), ρ w.toFinset = ρ (φ (G.toFlat w hw) : Finset α)) ∧
        (∀ (w : List α) (hw : w ∈ G.words), w.toFinset ⊆ (φ (G.toFlat w hw) : Finset α)) ∧
        (∀ F₁ F₂ : G.Flat, F₁ ⋖ F₂ → φ F₁ ⋖ φ F₂) := by
  rfl

theorem IsAlignedWith.monotone [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    {hρ : IsPolymatroidFn ρ} {φ : G.Flat → PolymatroidCloseds ρ hρ}
    (hφ : IsAlignedWith G ρ hρ φ) : Monotone φ := hφ.1

theorem IsAlignedWith.agreement [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    {hρ : IsPolymatroidFn ρ} {φ : G.Flat → PolymatroidCloseds ρ hρ}
    (hφ : IsAlignedWith G ρ hρ φ) {w : List α} (hw : w ∈ G.words) :
    ρ w.toFinset = ρ (φ (G.toFlat w hw) : Finset α) := hφ.2.1 w hw

theorem IsAlignedWith.inclusion [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    {hρ : IsPolymatroidFn ρ} {φ : G.Flat → PolymatroidCloseds ρ hρ}
    (hφ : IsAlignedWith G ρ hρ φ) {w : List α} (hw : w ∈ G.words) :
    w.toFinset ⊆ (φ (G.toFlat w hw) : Finset α) := hφ.2.2.1 w hw

theorem IsAlignedWith.covBy [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    {hρ : IsPolymatroidFn ρ} {φ : G.Flat → PolymatroidCloseds ρ hρ}
    (hφ : IsAlignedWith G ρ hρ φ) {F₁ F₂ : G.Flat} (hcov : F₁ ⋖ F₂) : φ F₁ ⋖ φ F₂ :=
  hφ.2.2.2 F₁ F₂ hcov

/-- `L(G)` and `L(ρ)` are aligned (Definition `def:aligned`). -/
def IsAligned [Fintype α] (G : LanguageGreedoid α) (ρ : Finset α → ℝ)
    (hρ : IsPolymatroidFn ρ) : Prop :=
  ∃ φ : G.Flat → PolymatroidCloseds ρ hρ, IsAlignedWith G ρ hρ φ

theorem isAligned_def [Fintype α] (G : LanguageGreedoid α) (ρ : Finset α → ℝ)
    (hρ : IsPolymatroidFn ρ) :
    IsAligned G ρ hρ ↔ ∃ φ : G.Flat → PolymatroidCloseds ρ hρ, IsAlignedWith G ρ hρ φ := by
  rfl

/-- `ρ` is an aligned polymatroid representation of `G`. -/
def IsAlignedRep [Fintype α] (G : LanguageGreedoid α) (ρ : Finset α → ℝ) : Prop :=
  ∃ h : IsPolymatroidRep G ρ, IsAligned G ρ h.isPolymatroidFn

theorem isAlignedRep_def [Fintype α] (G : LanguageGreedoid α) (ρ : Finset α → ℝ) :
    IsAlignedRep G ρ ↔ ∃ h : IsPolymatroidRep G ρ, IsAligned G ρ h.isPolymatroidFn := by
  rfl

theorem IsAlignedWith.flatKappa_subset [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    {hρ : IsPolymatroidFn ρ} {φ : G.Flat → PolymatroidCloseds ρ hρ}
    (hφ : IsAlignedWith G ρ hρ φ) (F : G.Flat) : G.flatKappa F ⊆ (φ F : Finset α) := by
  intro x hx
  obtain ⟨w, hw, hF, hxw⟩ := (G.mem_flatKappa_iff).mp hx
  rw [← hF]
  exact hφ.2.2.1 w hw (List.mem_toFinset.mpr hxw)

theorem IsAlignedWith.rho_flatKappa [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    {hρ : IsPolymatroidFn ρ} {φ : G.Flat → PolymatroidCloseds ρ hρ}
    (hrep : IsPolymatroidRep G ρ) (hφ : IsAlignedWith G ρ hρ φ) (F : G.Flat) :
    ρ (G.flatKappa F) = (G.flatRank F : ℝ) := by
  obtain ⟨w, hw, rfl⟩ := G.exists_rep_toFlat F
  have h1 : ρ w.toFinset ≤ ρ (G.flatKappa (G.toFlat w hw)) :=
    hρ.monotone (G.toFinset_subset_flatKappa hw)
  have h2 : ρ (G.flatKappa (G.toFlat w hw)) ≤ ρ (φ (G.toFlat w hw) : Finset α) :=
    hρ.monotone (hφ.flatKappa_subset (G.toFlat w hw))
  have h3 : ρ (φ (G.toFlat w hw) : Finset α) = ρ w.toFinset := (hφ.2.1 w hw).symm
  rw [flatRank_toFlat, ← hrep.rho_toFinset hw]
  linarith

theorem IsAlignedWith.eq_span_flatKappa [Fintype α] {G : LanguageGreedoid α} {ρ : Finset α → ℝ}
    {hρ : IsPolymatroidFn ρ} {φ : G.Flat → PolymatroidCloseds ρ hρ}
    (hφ : IsAlignedWith G ρ hρ φ) (F : G.Flat) :
    (φ F : Finset α) = polymatroidSpan ρ hρ (G.flatKappa F) := by
  obtain ⟨w, hw, rfl⟩ := G.exists_rep_toFlat F
  apply Finset.Subset.antisymm
  · intro x hx
    rw [mem_polymatroidSpan_iff]
    have h1 : ρ (G.flatKappa (G.toFlat w hw)) ≤ ρ (insert x (G.flatKappa (G.toFlat w hw))) :=
      hρ.monotone (Finset.subset_insert x _)
    have h2 : ρ (insert x (G.flatKappa (G.toFlat w hw))) ≤ ρ (φ (G.toFlat w hw) : Finset α) :=
      hρ.monotone (Finset.insert_subset hx (hφ.flatKappa_subset (G.toFlat w hw)))
    have h3 : ρ w.toFinset ≤ ρ (G.flatKappa (G.toFlat w hw)) :=
      hρ.monotone (G.toFinset_subset_flatKappa hw)
    have h4 : ρ w.toFinset = ρ (φ (G.toFlat w hw) : Finset α) := hφ.2.1 w hw
    linarith
  · have hcl := (polymatroidSpan ρ hρ).monotone (hφ.flatKappa_subset (G.toFlat w hw))
    rwa [(φ (G.toFlat w hw)).2.closure_eq] at hcl

/-! ### Optimism and Strong Optimism -/

/-- A greedoid is *optimistic* if for every non-loop `y` and every basic word `w`, some prefix of
`w` has `y` as a continuation (Definition `def:optimism`). -/
def IsOptimistic [Fintype α] (G : LanguageGreedoid α) : Prop :=
  ∀ y : α, ¬ G.IsLoop y → ∀ w : List α, G.IsBasic w → ∃ i ≤ w.length, y ∈ G.cont (w.take i)

theorem isOptimistic_def [Fintype α] (G : LanguageGreedoid α) :
    IsOptimistic G ↔
      ∀ y : α, ¬ G.IsLoop y → ∀ w : List α, G.IsBasic w →
        ∃ i ≤ w.length, y ∈ G.cont (w.take i) := by
  rfl

/-- A greedoid is *strongly optimistic* if for every non-loop `y` and every basic word `w`, there
exists `i ≤ w.length` with `y ∈ Γ[w.take i]` such that `y ∈ Γ[w.take j] ↔ i ≤ j ∧ y ∉ κ[w.take j]`
for all `j ≤ w.length` (Definition `def:optimism`). -/
def IsStronglyOptimistic [Fintype α] (G : LanguageGreedoid α) : Prop :=
  ∀ y : α, ¬ G.IsLoop y → ∀ (w : List α) (hw : G.IsBasic w),
    ∃ i ≤ w.length, y ∈ G.cont (w.take i) ∧ ∀ (j : ℕ) (_hj : j ≤ w.length),
      y ∈ G.cont (w.take j) ↔
        i ≤ j ∧ y ∉ G.flatKappa
          (G.toFlat (w.take j) (G.mem_of_prefix (List.take_prefix j w) hw.mem))

theorem isStronglyOptimistic_def [Fintype α] (G : LanguageGreedoid α) :
    IsStronglyOptimistic G ↔
      ∀ y : α, ¬ G.IsLoop y → ∀ (w : List α) (hw : G.IsBasic w),
        ∃ i ≤ w.length, y ∈ G.cont (w.take i) ∧ ∀ (j : ℕ) (_hj : j ≤ w.length),
          y ∈ G.cont (w.take j) ↔
            i ≤ j ∧ y ∉ G.flatKappa
              (G.toFlat (w.take j) (G.mem_of_prefix (List.take_prefix j w) hw.mem)) := by
  rfl

theorem IsStronglyOptimistic.isOptimistic [Fintype α] {G : LanguageGreedoid α}
    (hSO : IsStronglyOptimistic G) : IsOptimistic G := by
  intro y hy w hw
  obtain ⟨i, hi, hyi, -⟩ := hSO y hy w hw
  exact ⟨i, hi, hyi⟩

/-! ### Greedy Algorithm, Linear Optimality, and Strong Exchange -/

/-- A basic word `u` is a greedy output of `G` under weighting `w : α → ℝ` if at each step `i` it
selects a continuation of minimum weight (`alg:greedy`). -/
def IsGreedyWord [Fintype α] (G : LanguageGreedoid α) (w : α → ℝ) (u : List α) : Prop :=
  G.IsBasic u ∧ ∀ (i : ℕ) (hi : i < u.length), ∀ y ∈ G.cont (u.take i), w (u[i]) ≤ w y

theorem isGreedyWord_def [Fintype α] (G : LanguageGreedoid α) (w : α → ℝ) (u : List α) :
    IsGreedyWord G w u ↔
      G.IsBasic u ∧ ∀ (i : ℕ) (hi : i < u.length), ∀ y ∈ G.cont (u.take i), w (u[i]) ≤ w y := by
  rfl

/-- The greedy algorithm correctly solves every linear minimization over basic words of `G`
(`prog:lin-greedoid`). -/
def GreedyOptimal [Fintype α] (G : LanguageGreedoid α) : Prop :=
  ∀ (w : α → ℝ) (u : List α), IsGreedyWord G w u →
    ∀ v : List α, G.IsBasic v → ∑ x ∈ u.toFinset, w x ≤ ∑ x ∈ v.toFinset, w x

theorem greedyOptimal_def [Fintype α] (G : LanguageGreedoid α) :
    GreedyOptimal G ↔
      ∀ (w : α → ℝ) (u : List α), IsGreedyWord G w u →
        ∀ v : List α, G.IsBasic v → ∑ x ∈ u.toFinset, w x ≤ ∑ x ∈ v.toFinset, w x := by
  rfl

/-- The strong exchange property of Korte–Lovász (`app:greedy-minors`). -/
def HasStrongExchange [Fintype α] (G : LanguageGreedoid α) : Prop :=
  ∀ (u v : List α), u ∈ G.words → G.IsBasic v → u.toFinset ⊆ v.toFinset →
    ∀ x : α, x ∉ v.toFinset → x ∈ G.cont u →
      ∃ y ∈ v.toFinset \ u.toFinset,
        y ∈ G.cont u ∧ insert x (v.toFinset.erase y) ∈ G.feasibleSupports

theorem hasStrongExchange_def [Fintype α] (G : LanguageGreedoid α) :
    HasStrongExchange G ↔
      ∀ (u v : List α), u ∈ G.words → G.IsBasic v → u.toFinset ⊆ v.toFinset →
        ∀ x : α, x ∉ v.toFinset → x ∈ G.cont u →
          ∃ y ∈ v.toFinset \ u.toFinset,
            y ∈ G.cont u ∧ insert x (v.toFinset.erase y) ∈ G.feasibleSupports := by
  rfl

/-! ### The Greedy Representation `ψ_F` and `ρ̈` -/

/-- The basis rank `b_F(X)` of the contraction minor `G / F`. -/
noncomputable def minorBasisRank [Fintype α] (G : LanguageGreedoid α) (F : G.Flat)
    (X : Finset α) : ℕ :=
  (G.flatMinor F).basisRank X

theorem minorBasisRank_def [Fintype α] (G : LanguageGreedoid α) (F : G.Flat) (X : Finset α) :
    minorBasisRank G F X = (G.flatMinor F).basisRank X := by
  rfl

theorem minorBasisRank_le_greedoidRank [Fintype α] (G : LanguageGreedoid α) (F : G.Flat)
    (X : Finset α) : minorBasisRank G F X ≤ G.greedoidRank := by
  obtain ⟨s, hs, hcard⟩ := (G.flatMinor F).exists_basic_card_inter_eq_basisRank X
  rw [minorBasisRank, ← hcard]
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  have hus : u ++ s ∈ G.words := (G.mem_flatMinor_iff hu).mp hs.mem
  have hle1 : (s.toFinset ∩ X).card ≤ s.toFinset.card :=
    Finset.card_le_card Finset.inter_subset_left
  rw [← (G.flatMinor (G.toFlat u hu)).length_eq_card_toFinset hs.mem] at hle1
  have hle2 : u.length + s.length ≤ G.greedoidRank := by
    rw [← List.length_append]
    exact G.length_le_greedoidRank hus
  omega

/-- The penalized flat objective `ψ_F(X) = r(F) + (1 + 1 / (r(G) + 1)) · b_F(X)`. -/
noncomputable def psiFn [Fintype α] (G : LanguageGreedoid α) (F : G.Flat) (X : Finset α) : ℝ :=
  (G.flatRank F : ℝ) + (1 + 1 / ((G.greedoidRank : ℝ) + 1)) * (minorBasisRank G F X : ℝ)

theorem psiFn_def [Fintype α] (G : LanguageGreedoid α) (F : G.Flat) (X : Finset α) :
    psiFn G F X =
      (G.flatRank F : ℝ) + (1 + 1 / ((G.greedoidRank : ℝ) + 1)) * (minorBasisRank G F X : ℝ) := by
  rfl

/-- Equation `eq:floor-psi`: `⌊ψ_F(X)⌋ = r(F) + b_F(X)`. -/
theorem floor_psiFn [Fintype α] (G : LanguageGreedoid α) (F : G.Flat) (X : Finset α) :
    Int.floor (psiFn G F X) = (G.flatRank F + minorBasisRank G F X : ℤ) := by
  have hb : minorBasisRank G F X ≤ G.greedoidRank := minorBasisRank_le_greedoidRank G F X
  have hrpos : (0 : ℝ) < (G.greedoidRank : ℝ) + 1 := by positivity
  have hfrac_nonneg : (0 : ℝ) ≤ (minorBasisRank G F X : ℝ) / ((G.greedoidRank : ℝ) + 1) := by
    positivity
  have hfrac_lt : (minorBasisRank G F X : ℝ) / ((G.greedoidRank : ℝ) + 1) < 1 := by
    rw [div_lt_one hrpos]
    have : (minorBasisRank G F X : ℝ) ≤ (G.greedoidRank : ℝ) := by exact_mod_cast hb
    linarith
  have hsplit : psiFn G F X =
      ((G.flatRank F + minorBasisRank G F X : ℤ) : ℝ) +
        (minorBasisRank G F X : ℝ) / ((G.greedoidRank : ℝ) + 1) := by
    simp only [psiFn, Int.cast_add, Int.cast_natCast]
    ring
  rw [Int.floor_eq_iff, hsplit]
  constructor <;> linarith

/-- A flat `F` is `ρ̈(X)`-feasible if some word `w ∈ F` has support contained in `X`. -/
def IsGreedyRepFeasible (G : LanguageGreedoid α) (X : Finset α) (F : G.Flat) : Prop :=
  ∃ (w : List α) (hw : w ∈ G.words), G.toFlat w hw = F ∧ w.toFinset ⊆ X

theorem isGreedyRepFeasible_def (G : LanguageGreedoid α) (X : Finset α) (F : G.Flat) :
    IsGreedyRepFeasible G X F ↔
      ∃ (w : List α) (hw : w ∈ G.words), G.toFlat w hw = F ∧ w.toFinset ⊆ X := by
  rfl

theorem isGreedyRepFeasible_bot (G : LanguageGreedoid α) [Finite α] (X : Finset α) :
    IsGreedyRepFeasible G X ⊥ :=
  ⟨[], G.nil_mem, rfl, by simp⟩

/-- The greedy representation `ρ̈(X) = min {ψ_F(X) | F is ρ̈(X)-feasible}`. -/
noncomputable def greedyRep [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : ℝ :=
  sInf {r : ℝ | ∃ F : G.Flat, IsGreedyRepFeasible G X F ∧ r = psiFn G F X}

theorem greedyRep_def [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    greedyRep G X = sInf {r : ℝ | ∃ F : G.Flat, IsGreedyRepFeasible G X F ∧ r = psiFn G F X} := by
  rfl

theorem greedyRep_set_finite [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    {r : ℝ | ∃ F : G.Flat, IsGreedyRepFeasible G X F ∧ r = psiFn G F X}.Finite := by
  let S : Finset (ℕ × ℕ) :=
    Finset.range (Fintype.card α + 1) ×ˢ Finset.range (Fintype.card α + 1)
  let f : ℕ × ℕ → ℝ := fun p ↦
    (p.1 : ℝ) + (1 + 1 / ((G.greedoidRank : ℝ) + 1)) * (p.2 : ℝ)
  refine (S.image f).finite_toSet.subset ?_
  rintro r ⟨F, -, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, Finset.mem_product,
    Finset.mem_range]
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  refine ⟨(G.flatRank (G.toFlat u hu), minorBasisRank G (G.toFlat u hu) X), ⟨?_, ?_⟩, rfl⟩
  · have := G.length_le_card hu; simp only [flatRank_toFlat]; omega
  · have h1 := minorBasisRank_le_greedoidRank G (G.toFlat u hu) X
    obtain ⟨w, hw⟩ := G.exists_basic
    have h2 := G.length_le_card hw.mem
    rw [hw.length_eq_greedoidRank] at h2
    omega

theorem greedyRep_le [Fintype α] (G : LanguageGreedoid α) {X : Finset α} {F : G.Flat}
    (hF : IsGreedyRepFeasible G X F) : greedyRep G X ≤ psiFn G F X :=
  csInf_le (greedyRep_set_finite G X).bddBelow ⟨F, hF, rfl⟩

theorem exists_greedyRep_optimal [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    ∃ F : G.Flat, IsGreedyRepFeasible G X F ∧ greedyRep G X = psiFn G F X := by
  let S : Set ℝ := {r : ℝ | ∃ F : G.Flat, IsGreedyRepFeasible G X F ∧ r = psiFn G F X}
  have hfin : S.Finite := greedyRep_set_finite G X
  have hne : hfin.toFinset.Nonempty :=
    ⟨psiFn G ⊥ X, hfin.mem_toFinset.mpr ⟨⊥, isGreedyRepFeasible_bot G X, rfl⟩⟩
  let m : ℝ := hfin.toFinset.min' hne
  have hm_mem : m ∈ S := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hm_least : IsLeast S m :=
    ⟨hm_mem, fun r hr ↦ Finset.min'_le _ _ (hfin.mem_toFinset.mpr hr)⟩
  have hInf : greedyRep G X = m := hm_least.csInf_eq
  obtain ⟨F, hF, hEq⟩ := hm_mem
  exact ⟨F, hF, hInf.trans hEq⟩

/-! ### Greatest Representation, Strong Polymatroid Greedoids, and Distributive Supermatroids -/

/-- Natural-number version of the greatest representation `ρ^∨(X) = min {r(F) | X ⊆ κ(F)}`. -/
noncomputable def greatestRepNat [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : ℕ :=
  sInf {n : ℕ | ∃ F : G.Flat, X ⊆ G.flatKappa F ∧ G.flatRank F = n}

theorem greatestRepNat_def [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    greatestRepNat G X = sInf {n : ℕ | ∃ F : G.Flat, X ⊆ G.flatKappa F ∧ G.flatRank F = n} := by
  rfl

/-- The greatest representation `ρ^∨ : 2^Σ → ℝ` (Section `subsec:lattice-embeddings`). -/
noncomputable def greatestRep [Fintype α] (G : LanguageGreedoid α) (X : Finset α) : ℝ :=
  (greatestRepNat G X : ℝ)

theorem greatestRep_def [Fintype α] (G : LanguageGreedoid α) (X : Finset α) :
    greatestRep G X = (greatestRepNat G X : ℝ) := by
  rfl

theorem greatestRepNat_le [Fintype α] (G : LanguageGreedoid α) {X : Finset α} {F : G.Flat}
    (hsub : X ⊆ G.flatKappa F) : greatestRepNat G X ≤ G.flatRank F :=
  Nat.sInf_le ⟨F, hsub, rfl⟩

theorem exists_flat_eq_greatestRepNat [Fintype α] (G : LanguageGreedoid α) (hN : G.IsNormal)
    (X : Finset α) : ∃ F : G.Flat, X ⊆ G.flatKappa F ∧ G.flatRank F = greatestRepNat G X := by
  have hne : {n : ℕ | ∃ F : G.Flat, X ⊆ G.flatKappa F ∧ G.flatRank F = n}.Nonempty :=
    ⟨G.flatRank ⊤, ⊤, by rw [G.flatKappa_top_eq_univ hN]; exact Finset.subset_univ X, rfl⟩
  exact Nat.sInf_mem hne

/-- The flat supports of `G` are closed under binary intersection (form a Moore family on normal
greedoids). -/
def FlatSupportsClosedUnderInter [Fintype α] (G : LanguageGreedoid α) : Prop :=
  ∀ F₁ F₂ : G.Flat, ∃ F₃ : G.Flat, G.flatKappa F₁ ∩ G.flatKappa F₂ = G.flatKappa F₃

theorem flatSupportsClosedUnderInter_def [Fintype α] (G : LanguageGreedoid α) :
    FlatSupportsClosedUnderInter G ↔
      ∀ F₁ F₂ : G.Flat, ∃ F₃ : G.Flat, G.flatKappa F₁ ∩ G.flatKappa F₂ = G.flatKappa F₃ := by
  rfl

/-- A greedoid is a *strong polymatroid greedoid* if its greatest representation `ρ^∨` is a
polymatroid representation of `G`. -/
def IsStrongPolymatroidGreedoid [Fintype α] (G : LanguageGreedoid α) : Prop :=
  IsPolymatroidRep G (greatestRep G)

theorem isStrongPolymatroidGreedoid_def [Fintype α] (G : LanguageGreedoid α) :
    IsStrongPolymatroidGreedoid G ↔ IsPolymatroidRep G (greatestRep G) := by
  rfl

/-- A *distributive supermatroid* is a greedoid whose feasible supports are ideals of some partial
order on `α` and are closed under taking sub-ideals (Section `subsec:lattice-embeddings`). -/
def IsDistributiveSupermatroid (G : LanguageGreedoid α) : Prop :=
  ∃ (po : PartialOrder α),
    (∀ w ∈ G.words, @IsLowerSet α po.toLE (w.toFinset : Set α)) ∧
    (∀ w ∈ G.words, ∀ X : Finset α, @IsLowerSet α po.toLE (X : Set α) →
      X ⊆ w.toFinset → X ∈ G.feasibleSupports)

theorem isDistributiveSupermatroid_def (G : LanguageGreedoid α) :
    IsDistributiveSupermatroid G ↔
      ∃ (po : PartialOrder α),
        (∀ w ∈ G.words, @IsLowerSet α po.toLE (w.toFinset : Set α)) ∧
        (∀ w ∈ G.words, ∀ X : Finset α, @IsLowerSet α po.toLE (X : Set α) →
          X ⊆ w.toFinset → X ∈ G.feasibleSupports) := by
  rfl

end Papers.arxiv_2411_15363
