module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.ComparabilityGallaiOrientation
public import PaperLib.Order.Dimension.LexSum

/-!
# Comparability Invariance of Poset Dimension

This module establishes the order-theoretic bridge cited in Section 2 (`paper.tex`, line 94) and
Section 4.2 (`paper.tex`, line 341): any two finite partial orders (equivalently, any two transitive
orientations) with the same comparability graph $G$ have the same Dushnik–Miller order dimension,
so $\dim(P_G) \le \mathcal{R}^p(G)$ for every transitive orientation of $G$.

## Main declarations

- `Papers.arxiv_2401_01954.posetDim_eq_subsingleton_compl_of_orderTwin`: deleting one element of
  an order-twin pair preserves Dushnik–Miller dimension when $|V| \ge 3$.
- `Papers.arxiv_2401_01954.posetDim_eq_of_comparabilityGraph_eq`: two finite partial orders with
  the same comparability graph have equal order dimension.
- `Papers.arxiv_2401_01954.posetDim_toPartialOrder_le_prn`: for any transitive orientation $\rho$
  of a finite simple graph $C$, $\dim(P_\rho) \le \mathcal{R}^p(C)$.

## Source correspondence

- Section 2 (`paper.tex`, lines 93–94) and Section 4.2
  (`paper.tex`, line 341): $\mathcal{R}^p(G) = k \iff \dim(P_G) = k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section ComparabilityDimension

/-- If $m_1 < m_2$ in a finite partial order $P$ on at least $3$ elements and every
$z \notin \{m_1, m_2\}$ has the same order relations with $m_1$ and $m_2$, then
$\dim(P) = \dim(P \setminus \{m_1\})$. -/
lemma posetDim_eq_subsingleton_compl_of_orderTwin {V : Type*} (P : PartialOrder V) [Finite V]
    {m₁ m₂ : V} [Nontrivial {x : V // x ≠ m₁}]
    (hlt : @LT.lt V P.toLT m₁ m₂)
    (htwin : ∀ z : V, z ≠ m₁ → z ≠ m₂ →
      ((@LT.lt V P.toLT z m₁ ↔ @LT.lt V P.toLT z m₂) ∧
       (@LT.lt V P.toLT m₁ z ↔ @LT.lt V P.toLT m₂ z))) :
    @Order.posetDim V P inferInstance =
      @Order.posetDim {x : V // x ≠ m₁} (Subtype.partialOrder (· ≠ m₁)) inferInstance := by
  classical
  let _ : PartialOrder V := P
  let Q := {x : V // x ≠ m₁}
  let _ : PartialOrder Q := Subtype.partialOrder (· ≠ m₁)
  let _ : Finite Q := inferInstance
  let emb : Q ↪o V := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  refine le_antisymm ?_ (emb.posetDim_le)
  let d := @Order.posetDim Q _ _
  obtain ⟨L0, hL0⟩ := Order.exists_isRealizer_posetDim (P := Q)
  rw [Order.posetDim_le_iff_exists_isRealizer]
  have hm₂_ne : m₂ ≠ m₁ := ne_of_gt hlt
  let q₂ : Q := ⟨m₂, hm₂_ne⟩
  let M : Fin d → V → V → Prop := fun i u v ↦
    if hu : u = m₁ then
      if hv : v = m₁ then True else L0 i q₂ ⟨v, hv⟩
    else
      if hv : v = m₁ then L0 i ⟨u, hu⟩ q₂ ∧ u ≠ m₂
      else L0 i ⟨u, hu⟩ ⟨v, hv⟩
  have hlin : ∀ i : Fin d, IsLinearOrder V (M i) := by
    intro i
    have hL := hL0.isLinearOrder i
    refine
      { refl := fun u ↦ by
          by_cases hu : u = m₁ <;> simp only [M, hu, ↓reduceDIte, hL.refl]
        trans := fun u v w huv hvw ↦ by
          by_cases hu : u = m₁ <;> by_cases hv : v = m₁ <;> by_cases hw : w = m₁
          · simp only [M, hu, hw, ↓reduceDIte]
          · simp only [M, hu, hv, hw, ↓reduceDIte] at huv hvw ⊢
            exact hvw
          · simp only [M, hu, hw, ↓reduceDIte]
          · simp only [M, hu, hv, hw, ↓reduceDIte] at huv hvw ⊢
            exact hL.trans _ _ _ huv hvw
          · simp only [M, hu, hv, hw, ↓reduceDIte] at huv hvw ⊢
            exact huv
          · simp only [M, hu, hv, hw, ↓reduceDIte] at huv hvw ⊢
            exact hL.trans _ _ _ huv.1 hvw
          · subst hw
            simp only [M, hu, hv, ↓reduceDIte] at huv hvw ⊢
            exact ⟨hL.trans _ _ _ huv hvw.1, fun hu₂ ↦ hvw.2 (by
              have heq : (⟨u, hu⟩ : Q) = q₂ := Subtype.ext hu₂
              rw [heq] at huv
              exact congrArg Subtype.val (hL.antisymm q₂ ⟨v, hv⟩ huv hvw.1).symm)⟩
          · simp only [M, hu, hv, hw, ↓reduceDIte] at huv hvw ⊢
            exact hL.trans _ _ _ huv hvw
        antisymm := fun u v huv hvu ↦ by
          by_cases hu : u = m₁ <;> by_cases hv : v = m₁
          · exact hu.trans hv.symm
          · simp only [M, hu, hv, ↓reduceDIte] at huv hvu
            exact absurd (congrArg Subtype.val (hL.antisymm _ _ hvu.1 huv)) hvu.2
          · simp only [M, hu, hv, ↓reduceDIte] at huv hvu
            exact absurd (congrArg Subtype.val (hL.antisymm _ _ huv.1 hvu)) huv.2
          · simp only [M, hu, hv, ↓reduceDIte] at huv hvu
            exact congrArg Subtype.val (hL.antisymm _ _ huv hvu)
        total := fun u v ↦ by
          by_cases hu : u = m₁ <;> by_cases hv : v = m₁
          · exact Or.inl (by simp only [M, hu, hv, ↓reduceDIte])
          · simp only [M, hu, hv, ↓reduceDIte]
            by_cases hv₂ : v = m₂
            · subst hv₂; exact Or.inl (hL.refl _)
            · rcases hL.total q₂ ⟨v, hv⟩ with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨h2, hv₂⟩
          · simp only [M, hu, hv, ↓reduceDIte]
            by_cases hu₂ : u = m₂
            · subst hu₂; exact Or.inr (hL.refl _)
            · rcases hL.total ⟨u, hu⟩ q₂ with h1 | h2
              · exact Or.inl ⟨h1, hu₂⟩
              · exact Or.inr h2
          · simp only [M, hu, hv, ↓reduceDIte]; exact hL.total _ _ }
  refine ⟨M, Order.IsRealizer.of_forall_isLinearOrder hlin fun u v ↦ ?_⟩
  by_cases hu : u = m₁ <;> by_cases hv : v = m₁
  · subst hu hv
    refine ⟨fun _ i ↦ ?_, fun _ ↦ le_rfl⟩
    simp only [M, ↓reduceDIte]
  · subst hu
    simp only [M, hv, ↓reduceDIte]
    by_cases hv₂ : v = m₂
    · subst hv₂
      refine ⟨fun _ i ↦ (hL0.isLinearOrder i).refl _, fun _ ↦ le_of_lt hlt⟩
    · refine ⟨fun hmu i ↦ ?_, fun hall ↦ ?_⟩
      · have hm₂v : q₂ ≤ ⟨v, hv⟩ :=
          Subtype.mk_le_mk.mpr (le_of_lt ((htwin v hv hv₂).2.mp (lt_of_le_of_ne hmu (Ne.symm hv))))
        exact hL0.le_of_le i hm₂v
      · have hm₂v : m₂ ≤ v := Subtype.mk_le_mk.mp (hL0.le_iff.mpr hall)
        exact le_of_lt ((htwin v hv hv₂).2.mpr (lt_of_le_of_ne hm₂v (Ne.symm hv₂)))
  · subst hv
    simp only [M, hu, ↓reduceDIte]
    by_cases hu₂ : u = m₂
    · subst hu₂
      refine ⟨fun hm₂m₁ ↦ absurd hlt (not_lt_of_ge hm₂m₁), fun hall ↦ ?_⟩
      have hd_pos : 0 < d := Order.posetDim_pos_iff.mpr inferInstance
      exact absurd rfl (hall ⟨0, hd_pos⟩).2
    · refine ⟨fun hum i ↦ ?_, fun hall ↦ ?_⟩
      · have hum₂ : (⟨u, hu⟩ : Q) ≤ q₂ :=
          Subtype.mk_le_mk.mpr (le_of_lt ((htwin u hu hu₂).1.mp (lt_of_le_of_ne hum hu)))
        exact ⟨hL0.le_of_le i hum₂, hu₂⟩
      · have hum₂ : u ≤ m₂ := Subtype.mk_le_mk.mp (hL0.le_iff.mpr fun i ↦ (hall i).1)
        exact le_of_lt ((htwin u hu hu₂).1.mpr (lt_of_le_of_ne hum₂ hu₂))
  · simp only [M, hu, hv, ↓reduceDIte]
    exact ⟨fun huv i ↦ hL0.le_of_le i (Subtype.mk_le_mk.mpr huv),
      fun hall ↦ Subtype.mk_le_mk.mp (hL0.le_iff.mpr hall)⟩

/-- Quotient carrier `V / N` obtained by collapsing `N` to a single point `.collapsed`. -/
private inductive UnsplitQuot {V : Type*} (N : Set V) : Type _
  | ofOut : {x : V // x ∉ N} → UnsplitQuot N
  | collapsed : UnsplitQuot N

private def unsplitQuotEquivSum {V : Type*} (N : Set V) :
    UnsplitQuot N ≃ ({x : V // x ∉ N} ⊕ Unit) where
  toFun
    | .ofOut x => .inl x
    | .collapsed => .inr .unit
  invFun
    | .inl x => .ofOut x
    | .inr _ => .collapsed
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a with | inl _ => rfl | inr u => cases u; rfl

private noncomputable instance instFintypeUnsplitQuot {V : Type*} (N : Set V) [Fintype V] :
    Fintype (UnsplitQuot N) := by
  classical
  exact Fintype.ofEquiv _ (unsplitQuotEquivSum N).symm

/-- Quotient partial order `P / N` obtained by collapsing an unsplit subset `N` with representative
`n₀ ∈ N` to `.collapsed`. -/
@[instance_reducible]
private def unsplitQuotOrder {V : Type*} (P : PartialOrder V) (N : Set V) (n₀ : V) :
    PartialOrder (UnsplitQuot N) where
  le a b := match a, b with
    | .ofOut x, .ofOut y => @LE.le V P.toLE x.1 y.1
    | .collapsed, .collapsed => True
    | .ofOut x, .collapsed => @LT.lt V P.toLT x.1 n₀
    | .collapsed, .ofOut y => @LT.lt V P.toLT n₀ y.1
  lt a b := match a, b with
    | .ofOut x, .ofOut y => @LT.lt V P.toLT x.1 y.1
    | .collapsed, .collapsed => False
    | .ofOut x, .collapsed => @LT.lt V P.toLT x.1 n₀
    | .collapsed, .ofOut y => @LT.lt V P.toLT n₀ y.1
  le_refl a := by cases a with | ofOut x => exact P.le_refl x.1 | collapsed => trivial
  le_trans a b c hab hbc := by
    let _ : PartialOrder V := P
    cases a with
    | ofOut x => cases b with
      | ofOut y => cases c with
        | ofOut z => exact le_trans hab hbc
        | collapsed => exact lt_of_le_of_lt hab hbc
      | collapsed => cases c with
        | ofOut z => exact le_of_lt (lt_trans hab hbc)
        | collapsed => trivial
    | collapsed => cases b with
      | ofOut y => cases c with
        | ofOut z => exact lt_of_lt_of_le hab hbc
        | collapsed => exact absurd (lt_trans hab hbc) (lt_irrefl _)
      | collapsed => cases c with
        | ofOut z => exact hbc
        | collapsed => trivial
  lt_iff_le_not_ge a b := by
    let _ : PartialOrder V := P
    cases a with
    | ofOut x => cases b with
      | ofOut y => exact lt_iff_le_not_ge
      | collapsed => exact ⟨fun h ↦ ⟨h, lt_asymm h⟩, fun ⟨h, _⟩ ↦ h⟩
    | collapsed => cases b with
      | ofOut y => exact ⟨fun h ↦ ⟨h, lt_asymm h⟩, fun ⟨h, _⟩ ↦ h⟩
      | collapsed => simp
  le_antisymm a b hab hba := by
    let _ : PartialOrder V := P
    cases a with
    | ofOut x => cases b with
      | ofOut y => exact congrArg UnsplitQuot.ofOut (Subtype.ext (le_antisymm hab hba))
      | collapsed => exact absurd (lt_trans hab hba) (lt_irrefl _)
    | collapsed => cases b with
      | ofOut y => exact absurd (lt_trans hab hba) (lt_irrefl _)
      | collapsed => rfl

/-- Lexicographic-sum decomposition of order dimension along a non-spanning unsplit subset $N$
with $|N| \ge 2$: if every $z \notin N$ is strictly below all of $N$, strictly above all of $N$,
or incomparable to all of $N$, then $\dim(P) = \max(\dim(P / N), \dim(P|_N))$. -/
private lemma posetDim_eq_max_quot_of_unsplit {V : Type*} (P : PartialOrder V) [Fintype V]
    {N : Set V} [Nontrivial {x : V // x ∈ N}] {n₀ : V} (hn₀ : n₀ ∈ N) (hne_univ : N ≠ Set.univ)
    (hunsplit : ∀ z ∉ N,
      (∀ x ∈ N, @LT.lt V P.toLT x z) ∨
      (∀ x ∈ N, @LT.lt V P.toLT z x) ∨
      (∀ x ∈ N, ¬ (@LT.lt V P.toLT x z ∨ @LT.lt V P.toLT z x))) :
    Fintype.card (UnsplitQuot N) < Fintype.card V ∧
    (∀ a b : UnsplitQuot N,
      (@Order.comparabilityGraph (UnsplitQuot N) (unsplitQuotOrder P N n₀)).Adj a b ↔
        match a, b with
        | .ofOut x, .ofOut y => (@Order.comparabilityGraph V P).Adj x.1 y.1
        | .ofOut x, .collapsed => (@Order.comparabilityGraph V P).Adj x.1 n₀
        | .collapsed, .ofOut y => (@Order.comparabilityGraph V P).Adj n₀ y.1
        | .collapsed, .collapsed => False) ∧
    @Order.posetDim V P inferInstance =
      max (@Order.posetDim (UnsplitQuot N) (unsplitQuotOrder P N n₀) inferInstance)
        (@Order.posetDim {x : V // x ∈ N} (Subtype.partialOrder (· ∈ N)) inferInstance) := by
  classical
  let _ : PartialOrder V := P
  let Q := UnsplitQuot N
  let PQ : PartialOrder Q := unsplitQuotOrder P N n₀
  let _ : PartialOrder Q := PQ
  let Fiber : Q → Type _
    | .ofOut _ => PUnit
    | .collapsed => {x : V // x ∈ N}
  let instFiber : ∀ q : Q, PartialOrder (Fiber q)
    | .ofOut _ => inferInstanceAs (PartialOrder PUnit)
    | .collapsed => Subtype.partialOrder (· ∈ N)
  let instFinFiber : ∀ q : Q, Finite (Fiber q)
    | .ofOut _ => inferInstanceAs (Finite PUnit)
    | .collapsed => inferInstance
  let instNeFiber : ∀ q : Q, Nonempty (Fiber q)
    | .ofOut _ => ⟨PUnit.unit⟩
    | .collapsed => ⟨⟨n₀, hn₀⟩⟩
  let eIso : V ≃o Σₗ q : Q, Fiber q :=
    { toFun := fun v ↦
        if hv : v ∈ N then toLex ⟨.collapsed, ⟨v, hv⟩⟩ else toLex ⟨.ofOut ⟨v, hv⟩, ⟨⟩⟩
      invFun := fun p ↦ match (ofLex p).1, (ofLex p).2 with
        | .ofOut x, _ => x.1
        | .collapsed, y => y.1
      left_inv := fun v ↦ by
        dsimp only
        by_cases hv : v ∈ N
        · rw [dite_eq_left hv]; rfl
        · rw [dite_eq_right hv]; rfl
      right_inv := fun p ↦ by
        induction p using Lex.rec with
        | h p =>
          obtain ⟨q, y⟩ := p
          cases q with
          | ofOut x =>
            cases y
            dsimp only [ofLex_toLex]
            rw [dite_eq_right x.2]
          | collapsed =>
            dsimp only [ofLex_toLex]
            rw [dite_eq_left y.2]
      map_rel_iff' := by
        intro u v
        by_cases hu : u ∈ N <;> by_cases hv : v ∈ N
        · simp only [Equiv.coe_fn_mk, dite_eq_left hu, dite_eq_left hv]
          rw [Sigma.Lex.le_def]
          refine ⟨fun h ↦ ?_, fun huv ↦ Or.inr ⟨rfl, Subtype.mk_le_mk.mpr huv⟩⟩
          rcases h with hlt | ⟨_, hle⟩
          · exact absurd hlt (lt_irrefl _)
          · exact Subtype.mk_le_mk.mp hle
        · simp only [Equiv.coe_fn_mk, dite_eq_left hu, dite_eq_right hv]
          rw [Sigma.Lex.le_def]
          refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
          · rcases h with hlt | ⟨heq, _⟩
            · have hn₀v : n₀ < v := hlt
              rcases hunsplit v hv with h1 | h2 | h3
              · exact le_of_lt (h1 u hu)
              · exact absurd hn₀v (lt_asymm (h2 n₀ hn₀))
              · exact absurd (Or.inl hn₀v) (h3 n₀ hn₀)
            · cases heq
          · left
            have huv_lt : u < v := lt_of_le_of_ne huv (fun h ↦ hv (h ▸ hu))
            rcases hunsplit v hv with h1 | h2 | h3
            · exact h1 n₀ hn₀
            · exact absurd huv_lt (lt_asymm (h2 u hu))
            · exact absurd (Or.inl huv_lt) (h3 u hu)
        · simp only [Equiv.coe_fn_mk, dite_eq_right hu, dite_eq_left hv]
          rw [Sigma.Lex.le_def]
          refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
          · rcases h with hlt | ⟨heq, _⟩
            · have hun₀ : u < n₀ := hlt
              rcases hunsplit u hu with h1 | h2 | h3
              · exact absurd hun₀ (lt_asymm (h1 n₀ hn₀))
              · exact le_of_lt (h2 v hv)
              · exact absurd (Or.inr hun₀) (h3 n₀ hn₀)
            · cases heq
          · left
            have huv_lt : u < v := lt_of_le_of_ne huv (fun h ↦ hu (h ▸ hv))
            rcases hunsplit u hu with h1 | h2 | h3
            · exact absurd huv_lt (lt_asymm (h1 v hv))
            · exact h2 n₀ hn₀
            · exact absurd (Or.inr huv_lt) (h3 v hv)
        · simp only [Equiv.coe_fn_mk, dite_eq_right hu, dite_eq_right hv]
          rw [Sigma.Lex.le_def]
          refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
          · rcases h with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · injection heq with hsub
              exact le_of_eq (congrArg Subtype.val hsub)
          · by_cases huv_eq : u = v
            · subst huv_eq; exact Or.inr ⟨rfl, le_rfl⟩
            · exact Or.inl (@lt_of_le_of_ne V _ u v huv huv_eq) }
  have hex_out : ∃ z : V, z ∉ N := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨z₀, hz₀⟩ := hex_out
  have hq_nontriv : Nontrivial Q := ⟨⟨.ofOut ⟨z₀, hz₀⟩, .collapsed, nofun⟩⟩
  refine ⟨?_, fun a b ↦ ?_, ?_⟩
  · have hsplit := Fintype.card_subtype_compl (· ∈ N)
    have hleV : Fintype.card {x : V // x ∈ N} ≤ Fintype.card V := Fintype.card_subtype_le _
    have h2N : 2 ≤ Fintype.card {x : V // x ∈ N} := Fintype.one_lt_card
    have hcardQ : Fintype.card Q = Fintype.card ({x : V // x ∉ N} ⊕ Unit) :=
      Fintype.card_congr (unsplitQuotEquivSum N)
    rw [hcardQ, Fintype.card_sum, @Fintype.card_unique Unit _ _]
    omega
  · cases a with
    | ofOut x => cases b with
      | ofOut y =>
        rw [Order.comparabilityGraph_adj]; dsimp only [PQ, unsplitQuotOrder]
        exact Iff.rfl
      | collapsed =>
        rw [Order.comparabilityGraph_adj]; dsimp only [PQ, unsplitQuotOrder]
        exact Iff.rfl
    | collapsed => cases b with
      | ofOut y =>
        rw [Order.comparabilityGraph_adj]; dsimp only [PQ, unsplitQuotOrder]
        exact Iff.rfl
      | collapsed =>
        rw [Order.comparabilityGraph_adj]; dsimp only [PQ, unsplitQuotOrder]
        simp
  · have hdim_eq := eIso.posetDim_eq.trans (@Order.posetDim_sigmaLex Q PQ _ inferInstance Fiber
      instFiber instFinFiber instNeFiber)
    have hsup : (⨆ q : Q, @Order.posetDim (Fiber q) (instFiber q) (instFinFiber q)) =
        @Order.posetDim {x : V // x ∈ N} (Subtype.partialOrder (· ∈ N)) inferInstance := by
      refine le_antisymm (ciSup_le fun q ↦ ?_) ?_
      · cases q with
        | ofOut x =>
          change @Order.posetDim PUnit _ _ ≤ _
          rw [Order.posetDim_of_subsingleton PUnit]
          exact Nat.zero_le _
        | collapsed => exact le_rfl
      · exact le_ciSup (f := fun q : Q ↦ @Order.posetDim (Fiber q) (instFiber q) (instFinFiber q))
          (Set.finite_range _).bddAbove .collapsed
    dsimp only [Q, PQ] at hdim_eq hsup
    have hq_pos : 1 ≤ @Order.posetDim (UnsplitQuot N) (unsplitQuotOrder P N n₀) inferInstance :=
      Order.posetDim_pos_iff.mpr hq_nontriv
    omega

/-- Deleting a global minimum `b₀` from a finite poset on at least `3` elements preserves
Dushnik–Miller dimension. -/
private lemma posetDim_erase_bot {V : Type*} (P : PartialOrder V) [Finite V]
    {b₀ : V} [Nontrivial {x : V // x ≠ b₀}] (hbot : ∀ v : V, @LE.le V P.toLE b₀ v) :
    @Order.posetDim V P inferInstance =
      @Order.posetDim {x : V // x ≠ b₀} (@Subtype.partialOrder V P (· ≠ b₀)) inferInstance := by
  classical
  let _ : PartialOrder V := P
  let Q := {x : V // x ≠ b₀}
  let emb : Q ↪o V := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  refine le_antisymm ?_ emb.posetDim_le
  let d := @Order.posetDim Q inferInstance inferInstance
  obtain ⟨L0, hL0⟩ := Order.exists_isRealizer_posetDim (P := Q)
  rw [Order.posetDim_le_iff_exists_isRealizer]
  have hd_pos : 0 < d := Order.posetDim_pos_iff.mpr inferInstance
  let M : Fin d → V → V → Prop := fun i u v ↦
    if hu : u = b₀ then True else if hv : v = b₀ then False else L0 i ⟨u, hu⟩ ⟨v, hv⟩
  have hlin : ∀ i : Fin d, IsLinearOrder V (M i) := fun i ↦
    { refl := fun u ↦ by
        by_cases hu : u = b₀ <;> simp only [M, hu, ↓reduceDIte, (hL0.isLinearOrder i).refl]
      trans := fun u v w huv hvw ↦ by
        by_cases hu : u = b₀ <;> by_cases hv : v = b₀ <;> by_cases hw : w = b₀ <;>
          simp only [M, hu, hv, hw, ↓reduceDIte] at huv hvw ⊢
        exact (hL0.isLinearOrder i).trans _ _ _ huv hvw
      antisymm := fun u v huv hvu ↦ by
        dsimp only [M] at huv hvu
        split_ifs at huv hvu with h1 h2
        · exact h1.trans h2.symm
        · exact congrArg Subtype.val ((hL0.isLinearOrder i).antisymm _ _ huv hvu)
      total := fun u v ↦ by
        by_cases hu : u = b₀ <;> by_cases hv : v = b₀ <;>
          simp only [M, hu, hv, ↓reduceDIte]
        · exact Or.inl trivial
        · exact Or.inl trivial
        · exact Or.inr trivial
        · exact (hL0.isLinearOrder i).total _ _ }
  refine ⟨M, Order.IsRealizer.of_forall_isLinearOrder hlin fun u v ↦ ?_⟩
  by_cases hu : u = b₀ <;> by_cases hv : v = b₀ <;> simp only [M, hu, hv, ↓reduceDIte]
  · subst hu hv; exact ⟨fun _ _ ↦ trivial, fun _ ↦ le_rfl⟩
  · subst hu; exact ⟨fun _ _ ↦ trivial, fun _ ↦ hbot v⟩
  · subst hv
    exact ⟨fun hub ↦ absurd (le_antisymm hub (hbot u)) hu,
      fun hall ↦ False.elim (hall ⟨0, hd_pos⟩)⟩
  · exact ⟨fun huv i ↦ hL0.le_of_le i (Subtype.mk_le_mk.mpr huv),
      fun hall ↦ Subtype.mk_le_mk.mp (hL0.le_iff.mpr hall)⟩

/-- Deleting a global maximum `t₀` from a finite poset on at least `3` elements preserves
Dushnik–Miller dimension. -/
private lemma posetDim_erase_top {V : Type*} (P : PartialOrder V) [Finite V]
    {t₀ : V} [hnt : Nontrivial {x : V // x ≠ t₀}] (htop : ∀ v : V, @LE.le V P.toLE v t₀) :
    @Order.posetDim V P inferInstance =
      @Order.posetDim {x : V // x ≠ t₀} (@Subtype.partialOrder V P (· ≠ t₀)) inferInstance := by
  have h1 := @Order.posetDim_orderDual V P inferInstance
  have h2 := @Order.posetDim_orderDual {x : V // x ≠ t₀}
    (@Subtype.partialOrder V P (· ≠ t₀)) inferInstance
  have hbot := @posetDim_erase_bot V (@OrderDual.instPartialOrder V P) _ t₀ hnt htop
  exact h1.symm.trans (hbot.trans h2)

/-- Deleting all but one vertex `m₀` of a clique module `M` (`|M| ≥ 2`) preserves Dushnik–Miller
dimension. -/
private lemma posetDim_eq_of_clique_module_aux (n : ℕ) :
    ∀ {V : Type*} (P : PartialOrder V) [Fintype V], Fintype.card V = n →
      ∀ {M : Set V} [Nontrivial {x : V // x ∈ M}] {m₀ : V}, m₀ ∈ M → M ≠ Set.univ →
        IsModule (@Order.comparabilityGraph V P) M →
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (@Order.comparabilityGraph V P).Adj x y) →
        @Order.posetDim V P inferInstance =
          @Order.posetDim {w : V // w ∉ M ∨ w = m₀}
            (@Subtype.partialOrder V P (fun w ↦ w ∉ M ∨ w = m₀)) inferInstance := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V P _ hcard M hntM m₀ hm₀ hne_univ hmod hclique
    classical
    let _ : PartialOrder V := P
    let G := @Order.comparabilityGraph V P
    have hex_out : ∃ z : V, z ∉ M := by
      by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨z₀, hz₀⟩ := hex_out
    have hM_chain : ∀ x ∈ M, ∀ y ∈ M, x ≤ y ∨ y ≤ x := by
      intro x hx y hy
      by_cases hxy : x = y
      · exact Or.inl (le_of_eq hxy)
      · exact (hclique x hx y hy hxy).imp le_of_lt le_of_lt
    have hex_minmax : ∃ x_min ∈ M, ∃ x_max ∈ M,
        (∀ x ∈ M, x_min ≤ x) ∧ (∀ x ∈ M, x ≤ x_max) := by
      have hfin : ∀ (s : Finset V), (∀ x ∈ s, x ∈ M) → s.Nonempty →
          ∃ a ∈ s, ∃ b ∈ s, (∀ x ∈ s, a ≤ x) ∧ (∀ x ∈ s, x ≤ b) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
        | @insert u t hu ih_s =>
          intro hsub _
          by_cases ht : t.Nonempty
          · obtain ⟨a, ha, b, hb, hmin, hmax⟩ :=
              ih_s (fun x hx ↦ hsub x (Finset.mem_insert_of_mem hx)) ht
            have haM := hsub a (Finset.mem_insert_of_mem ha)
            have hbM := hsub b (Finset.mem_insert_of_mem hb)
            have huM := hsub u (Finset.mem_insert_self u t)
            rcases hM_chain u huM a haM with hua | hau <;>
              rcases hM_chain u huM b hbM with hub | hbu
            · exact ⟨u, Finset.mem_insert_self _ _, b, Finset.mem_insert_of_mem hb,
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact le_rfl
                  · exact le_trans hua (hmin x hxt),
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact hub
                  · exact hmax x hxt⟩
            · exact ⟨u, Finset.mem_insert_self _ _, u, Finset.mem_insert_self _ _,
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact le_rfl
                  · exact le_trans hua (hmin x hxt),
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact le_rfl
                  · exact le_trans (hmax x hxt) hbu⟩
            · exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb,
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact hau
                  · exact hmin x hxt,
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact hub
                  · exact hmax x hxt⟩
            · exact ⟨a, Finset.mem_insert_of_mem ha, u, Finset.mem_insert_self _ _,
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact hau
                  · exact hmin x hxt,
                fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact le_rfl
                  · exact le_trans (hmax x hxt) hbu⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
            exact ⟨u, Finset.mem_singleton_self u, u, Finset.mem_singleton_self u,
              fun x hx ↦ le_of_eq (Finset.mem_singleton.mp hx).symm,
              fun x hx ↦ le_of_eq (Finset.mem_singleton.mp hx)⟩
      obtain ⟨a, ha, b, hb, hmin, hmax⟩ := hfin (Finset.univ.filter (· ∈ M))
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩
      exact ⟨a, (Finset.mem_filter.mp ha).2, b, (Finset.mem_filter.mp hb).2,
        fun x hx ↦ hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
        fun x hx ↦ hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩
    obtain ⟨x_min, hx_min, x_max, hx_max, hmin_le, hle_max⟩ := hex_minmax
    have hminmax_ne : x_min ≠ x_max := by
      obtain ⟨a, b, hab⟩ := hntM.exists_pair_ne
      intro heq
      apply hab; apply Subtype.ext
      have ha1 := hmin_le a.1 a.2
      have ha2 := hle_max a.1 a.2
      have hb1 := hmin_le b.1 b.2
      have hb2 := hle_max b.1 b.2
      rw [← heq] at ha2 hb2
      exact (le_antisymm ha2 ha1).trans (le_antisymm hb1 hb2)
    let Mbar : Set V := {y : V | ∃ x₁ ∈ M, ∃ x₂ ∈ M, x₁ ≤ y ∧ y ≤ x₂}
    have hM_sub_Mbar : ∀ x ∈ M, x ∈ Mbar := fun x hx ↦ ⟨x, hx, x, hx, le_rfl, le_rfl⟩
    by_cases hMbar_univ : Mbar = Set.univ
    · have hbot : ∀ v : V, x_min ≤ v := by
        intro v
        obtain ⟨x₁, hx₁, _, _, hx₁v, _⟩ := hMbar_univ ▸ Set.mem_univ v
        exact le_trans (hmin_le x₁ hx₁) hx₁v
      have htop : ∀ v : V, v ≤ x_max := by
        intro v
        obtain ⟨_, _, x₂, hx₂, _, hvx₂⟩ := hMbar_univ ▸ Set.mem_univ v
        exact le_trans hvx₂ (hle_max x₂ hx₂)
      have herase_step : ∀ (x_ext : V) (hx_extM : x_ext ∈ M) (hx_ne_m₀ : x_ext ≠ m₀)
          (heq_dim : @Order.posetDim V P inferInstance =
            @Order.posetDim {x : V // x ≠ x_ext}
              (@Subtype.partialOrder V P (· ≠ x_ext)) inferInstance),
          @Order.posetDim V P inferInstance =
            @Order.posetDim {w : V // w ∉ M ∨ w = m₀}
              (@Subtype.partialOrder V P (fun w ↦ w ∉ M ∨ w = m₀)) inferInstance := by
        intro x_ext hx_extM hx_ne_m₀ heq_dim
        let V' := {x : V // x ≠ x_ext}
        let P' : PartialOrder V' := @Subtype.partialOrder V P (· ≠ x_ext)
        let M' : Set V' := {x : V' | x.1 ∈ M}
        let m₀' : V' := ⟨m₀, hx_ne_m₀.symm⟩
        have hm₀' : m₀' ∈ M' := hm₀
        have hcardV' : Fintype.card V' < n := hcard ▸ Fintype.card_subtype_lt (p := (· ≠ x_ext))
          (not_not.mpr rfl)
        have hne_univ' : M' ≠ Set.univ := fun h ↦ hz₀ ((Set.eq_univ_iff_forall.mp h)
          ⟨z₀, fun hze ↦ hz₀ (hze ▸ hx_extM)⟩)
        have hisoQ : {w : V' // w ∉ M' ∨ w = m₀'} ≃o {w : V // w ∉ M ∨ w = m₀} :=
          { toFun := fun w ↦ ⟨w.1.1, w.2.imp id (congrArg Subtype.val)⟩
            invFun := fun w ↦ ⟨⟨w.1, fun hwe ↦ by
              rcases w.2 with hwM | hwm
              · exact hwM (hwe ▸ hx_extM)
              · exact hx_ne_m₀ (hwe.symm.trans hwm)⟩,
              w.2.imp id (fun hwm ↦ Subtype.ext hwm)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        rw [heq_dim]
        by_cases hntM' : Nontrivial {x : V' // x ∈ M'}
        · have hmod' : IsModule (@Order.comparabilityGraph V' P') M' := by
            intro z hz
            rcases hmod z.1 hz with hall | hnone
            · exact Or.inl fun x hx ↦ hall x.1 hx
            · exact Or.inr fun x hx ↦ hnone x.1 hx
          have hclique' : ∀ x ∈ M', ∀ y ∈ M', x ≠ y → (@Order.comparabilityGraph V' P').Adj x y :=
            fun x hx y hy hxy ↦ hclique x.1 hx y.1 hy (fun h ↦ hxy (Subtype.ext h))
          exact (ih (Fintype.card V') hcardV' P' rfl hm₀' hne_univ' hmod' hclique').trans
            hisoQ.posetDim_eq
        · rw [not_nontrivial_iff_subsingleton] at hntM'
          have hisoV' : V' ≃o {w : V' // w ∉ M' ∨ w = m₀'} :=
            { toFun := fun w ↦ ⟨w, if hw : w ∈ M' then
                Or.inr (congrArg Subtype.val (@Subsingleton.elim _ hntM' ⟨w, hw⟩ ⟨m₀', hm₀'⟩))
              else Or.inl hw⟩
              invFun := Subtype.val
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          exact hisoV'.posetDim_eq.trans hisoQ.posetDim_eq
      by_cases hmin_m₀ : x_min = m₀
      · have hmax_ne : x_max ≠ m₀ := hmin_m₀ ▸ hminmax_ne.symm
        have hntV' : Nontrivial {x : V // x ≠ x_max} :=
          ⟨⟨⟨z₀, fun h ↦ hz₀ (h ▸ hx_max)⟩, ⟨m₀, hmax_ne.symm⟩,
            fun h ↦ hz₀ (Subtype.mk.inj h ▸ hm₀)⟩⟩
        exact herase_step x_max hx_max hmax_ne (posetDim_erase_top P htop)
      · have hntV' : Nontrivial {x : V // x ≠ x_min} :=
          ⟨⟨⟨z₀, fun h ↦ hz₀ (h ▸ hx_min)⟩, ⟨m₀, Ne.symm hmin_m₀⟩,
            fun h ↦ hz₀ (Subtype.mk.inj h ▸ hm₀)⟩⟩
        exact herase_step x_min hx_min hmin_m₀ (posetDim_erase_bot P hbot)
    · have hntMbar : Nontrivial {x : V // x ∈ Mbar} := by
        obtain ⟨a, b, hab⟩ := hntM.exists_pair_ne
        exact ⟨⟨⟨a.1, hM_sub_Mbar a.1 a.2⟩, ⟨b.1, hM_sub_Mbar b.1 b.2⟩,
          fun h ↦ hab (Subtype.ext (Subtype.mk.inj h))⟩⟩
      have hunsplit_Mbar : ∀ z ∉ Mbar,
          (∀ x ∈ Mbar, x < z) ∨ (∀ x ∈ Mbar, z < x) ∨ (∀ x ∈ Mbar, ¬ (x < z ∨ z < x)) := by
        intro z hz
        have hzM : z ∉ M := fun h ↦ hz (hM_sub_Mbar z h)
        rcases hmod z hzM with hall | hnone
        · rcases hall m₀ hm₀ with hzm₀ | hm₀z
          · right; left
            intro y ⟨y₁, hy₁, y₂, hy₂, hy₁y, hyy₂⟩
            rcases hall y₁ hy₁ with hzy₁ | hy₁z
            · exact lt_of_lt_of_le hzy₁ hy₁y
            · exact absurd ⟨y₁, hy₁, m₀, hm₀, le_of_lt hy₁z, le_of_lt hzm₀⟩ hz
          · left
            intro y ⟨y₁, hy₁, y₂, hy₂, hy₁y, hyy₂⟩
            rcases hall y₂ hy₂ with hzy₂ | hy₂z
            · exact absurd ⟨m₀, hm₀, y₂, hy₂, le_of_lt hm₀z, le_of_lt hzy₂⟩ hz
            · exact lt_of_le_of_lt hyy₂ hy₂z
        · right; right
          intro y ⟨y₁, hy₁, y₂, hy₂, hy₁y, hyy₂⟩ hor
          rcases hor with hyz | hzy
          · exact hnone y₁ hy₁ (Or.inr (lt_of_le_of_lt hy₁y hyz))
          · exact hnone y₂ hy₂ (Or.inl (lt_of_lt_of_le hzy hyy₂))
      obtain ⟨_, _, hdim_P⟩ :=
        posetDim_eq_max_quot_of_unsplit P (hM_sub_Mbar m₀ hm₀) hMbar_univ hunsplit_Mbar
      let Q := {w : V // w ∉ M ∨ w = m₀}
      let PQ : PartialOrder Q := @Subtype.partialOrder V P (fun w ↦ w ∉ M ∨ w = m₀)
      by_cases hMbar_eq_M : Mbar = M
      · rw [hMbar_eq_M] at hdim_P
        let _ : PartialOrder (UnsplitQuot M) := unsplitQuotOrder P M m₀
        have hisoQM : UnsplitQuot M ≃o Q :=
          { toFun := fun a ↦ match a with
              | .ofOut x => ⟨x.1, Or.inl x.2⟩
              | .collapsed => ⟨m₀, Or.inr rfl⟩
            invFun := fun w ↦ if hw : w.1 ∈ M then .collapsed else .ofOut ⟨w.1, hw⟩
            left_inv := fun a ↦ by
              cases a with
              | ofOut x => simp [x.2]
              | collapsed => simp [hm₀]
            right_inv := fun w ↦ by
              rcases w with ⟨wv, hwM | rfl⟩
              · simp [hwM]
              · simp [hm₀]
            map_rel_iff' := by
              intro a b
              simp only [Equiv.coe_fn_mk]
              cases a with
              | ofOut x => cases b with
                | ofOut y => exact Iff.rfl
                | collapsed =>
                  change x.1 ≤ m₀ ↔ x.1 < m₀
                  exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ x.2 (heq ▸ hm₀)), le_of_lt⟩
              | collapsed => cases b with
                | ofOut y =>
                  change m₀ ≤ y.1 ↔ m₀ < y.1
                  exact ⟨fun hle ↦ lt_of_le_of_ne hle (fun heq ↦ y.2 (heq.symm ▸ hm₀)), le_of_lt⟩
                | collapsed =>
                  change m₀ ≤ m₀ ↔ True
                  exact iff_of_true le_rfl trivial }
        have hdimM_le1 : @Order.posetDim {x : V // x ∈ M}
            (Subtype.partialOrder (· ∈ M)) inferInstance ≤ 1 := by
          rw [Order.posetDim_le_one_iff]
          exact ⟨fun a b ↦ hM_chain a.1 a.2 b.1 b.2⟩
        have hq_nontriv : Nontrivial Q :=
          ⟨⟨⟨z₀, Or.inl hz₀⟩, ⟨m₀, Or.inr rfl⟩, fun h ↦ hz₀ (Subtype.mk.inj h ▸ hm₀)⟩⟩
        have hdimQ_ge1 : 1 ≤ @Order.posetDim Q PQ inferInstance :=
          Order.posetDim_pos_iff.mpr hq_nontriv
        have hquot_eq : @Order.posetDim (UnsplitQuot M)
            (unsplitQuotOrder P M m₀) inferInstance = @Order.posetDim Q PQ inferInstance :=
          @OrderIso.posetDim_eq _ _ (unsplitQuotOrder P M m₀) inferInstance
            PQ inferInstance hisoQM
        dsimp only [Q, PQ] at hquot_eq hdimQ_ge1
        rw [hdim_P, hquot_eq]
        omega
      · have hex_diff : ∃ y ∈ Mbar, y ∉ M := by
          by_contra hall; push Not at hall
          exact hMbar_eq_M (Set.Subset.antisymm hall hM_sub_Mbar)
        obtain ⟨y_diff, hy_diff_Mbar, hy_diff_notM⟩ := hex_diff
        have hex_notMbar : ∃ z : V, z ∉ Mbar := by
          by_contra hall; push Not at hall
          exact hMbar_univ (Set.eq_univ_iff_forall.mpr hall)
        obtain ⟨z_out, hz_out⟩ := hex_notMbar
        let VMbar := {x : V // x ∈ Mbar}
        let PMbar : PartialOrder VMbar := @Subtype.partialOrder V P (· ∈ Mbar)
        let MMbar : Set VMbar := {x : VMbar | x.1 ∈ M}
        let m₀Mbar : VMbar := ⟨m₀, hM_sub_Mbar m₀ hm₀⟩
        have hcard_Mbar : Fintype.card VMbar < n := hcard ▸ Fintype.card_subtype_lt hz_out
        have hnt_MMbar : Nontrivial {x : VMbar // x ∈ MMbar} := by
          obtain ⟨a, b, hab⟩ := hntM.exists_pair_ne
          exact ⟨⟨⟨⟨a.1, hM_sub_Mbar a.1 a.2⟩, a.2⟩, ⟨⟨b.1, hM_sub_Mbar b.1 b.2⟩, b.2⟩,
            fun h ↦ hab (Subtype.ext (Subtype.mk.inj (Subtype.mk.inj h)))⟩⟩
        have hne_univ_MMbar : MMbar ≠ Set.univ := fun h ↦ hy_diff_notM
          ((Set.eq_univ_iff_forall.mp h) ⟨y_diff, hy_diff_Mbar⟩)
        have hdim_Mbar : @Order.posetDim VMbar PMbar inferInstance =
            @Order.posetDim {w : VMbar // w ∉ MMbar ∨ w = m₀Mbar}
              (@Subtype.partialOrder VMbar PMbar (fun w ↦ w ∉ MMbar ∨ w = m₀Mbar))
              inferInstance := by
          refine ih (Fintype.card VMbar) hcard_Mbar PMbar rfl
            (m₀ := m₀Mbar) hm₀ hne_univ_MMbar ?_ ?_
          · intro z hz
            rcases hmod z.1 hz with hall | hnone
            · exact Or.inl fun x hx ↦ hall x.1 hx
            · exact Or.inr fun x hx ↦ hnone x.1 hx
          · intro x hx y hy hxy
            exact hclique x.1 hx y.1 hy (fun h ↦ hxy (Subtype.ext h))
        let NQ : Set Q := {w : Q | w.1 ∈ Mbar}
        let m₀Q : Q := ⟨m₀, Or.inr rfl⟩
        have hm₀_NQ : m₀Q ∈ NQ := hM_sub_Mbar m₀ hm₀
        have hnt_NQ : Nontrivial {w : Q // w ∈ NQ} :=
          ⟨⟨⟨⟨y_diff, Or.inl hy_diff_notM⟩, hy_diff_Mbar⟩, ⟨m₀Q, hm₀_NQ⟩,
            fun h ↦ hy_diff_notM (by
              have hv : y_diff = m₀ := congrArg Subtype.val (Subtype.mk.inj h)
              rwa [hv])⟩⟩
        have hne_univ_NQ : NQ ≠ Set.univ := fun h ↦ hz_out
          ((Set.eq_univ_iff_forall.mp h) ⟨z_out, Or.inl (fun hM ↦ hz_out (hM_sub_Mbar z_out hM))⟩)
        have hunsplit_NQ : ∀ z ∉ NQ,
            (∀ x ∈ NQ, @LT.lt Q PQ.toLT x z) ∨
            (∀ x ∈ NQ, @LT.lt Q PQ.toLT z x) ∨
            (∀ x ∈ NQ, ¬ (@LT.lt Q PQ.toLT x z ∨ @LT.lt Q PQ.toLT z x)) := by
          intro z hz
          rcases hunsplit_Mbar z.1 hz with h1 | h2 | h3
          · exact Or.inl fun x hx ↦ h1 x.1 hx
          · exact Or.inr (Or.inl fun x hx ↦ h2 x.1 hx)
          · exact Or.inr (Or.inr fun x hx ↦ h3 x.1 hx)
        obtain ⟨_, _, hdim_Q⟩ :=
          @posetDim_eq_max_quot_of_unsplit Q PQ inferInstance NQ hnt_NQ m₀Q hm₀_NQ
            hne_univ_NQ hunsplit_NQ
        let _ : PartialOrder (UnsplitQuot NQ) := unsplitQuotOrder PQ NQ m₀Q
        let _ : PartialOrder (UnsplitQuot Mbar) := unsplitQuotOrder P Mbar m₀
        have hiso_quot : UnsplitQuot NQ ≃o UnsplitQuot Mbar :=
          { toFun := fun a ↦ match a with
              | .ofOut w => .ofOut ⟨w.1.1, w.2⟩
              | .collapsed => .collapsed
            invFun := fun a ↦ match a with
              | .ofOut x => .ofOut ⟨⟨x.1, Or.inl fun hM ↦ x.2 (hM_sub_Mbar x.1 hM)⟩, x.2⟩
              | .collapsed => .collapsed
            left_inv := fun a ↦ by cases a <;> rfl
            right_inv := fun a ↦ by cases a <;> rfl
            map_rel_iff' := by
              intro a b
              cases a with
              | ofOut x => cases b with
                | ofOut y => exact Iff.rfl
                | collapsed => exact Iff.rfl
              | collapsed => cases b with
                | ofOut y => exact Iff.rfl
                | collapsed => exact Iff.rfl }
        have hiso_sub : {w : Q // w ∈ NQ} ≃o {w : VMbar // w ∉ MMbar ∨ w = m₀Mbar} :=
          { toFun := fun w ↦ ⟨⟨w.1.1, w.2⟩, w.1.2.imp id (fun h ↦ Subtype.ext h)⟩
            invFun := fun w ↦ ⟨⟨w.1.1, w.2.imp id (congrArg Subtype.val)⟩, w.1.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have hquot_dim_eq : @Order.posetDim (UnsplitQuot NQ)
            (unsplitQuotOrder PQ NQ m₀Q) inferInstance =
            @Order.posetDim (UnsplitQuot Mbar)
              (unsplitQuotOrder P Mbar m₀) inferInstance :=
          @OrderIso.posetDim_eq _ _ (unsplitQuotOrder PQ NQ m₀Q) inferInstance
            (unsplitQuotOrder P Mbar m₀) inferInstance hiso_quot
        have hsub_dim_eq : @Order.posetDim {w : Q // w ∈ NQ}
            (Subtype.partialOrder (· ∈ NQ)) inferInstance =
            @Order.posetDim {w : VMbar // w ∉ MMbar ∨ w = m₀Mbar}
              (@Subtype.partialOrder VMbar PMbar (fun w ↦ w ∉ MMbar ∨ w = m₀Mbar)) inferInstance :=
          @OrderIso.posetDim_eq _ _ (Subtype.partialOrder (· ∈ NQ)) inferInstance
            (@Subtype.partialOrder VMbar PMbar (fun w ↦ w ∉ MMbar ∨ w = m₀Mbar))
            inferInstance hiso_sub
        rw [hdim_P, hdim_Mbar, hdim_Q, hquot_dim_eq, hsub_dim_eq]

private lemma posetDim_eq_of_clique_module {V : Type*} (P : PartialOrder V) [Fintype V]
    {M : Set V} [Nontrivial {x : V // x ∈ M}] {m₀ : V} (hm₀ : m₀ ∈ M) (hne_univ : M ≠ Set.univ)
    (hmod : IsModule (@Order.comparabilityGraph V P) M)
    (hclique : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → (@Order.comparabilityGraph V P).Adj x y) :
    (∀ (inst : Fintype {w : V // w ∉ M ∨ w = m₀}),
      @Fintype.card {w : V // w ∉ M ∨ w = m₀} inst < Fintype.card V) ∧
    (@Order.comparabilityGraph {w : V // w ∉ M ∨ w = m₀}
      (@Subtype.partialOrder V P (fun w ↦ w ∉ M ∨ w = m₀)) =
      (@Order.comparabilityGraph V P).induce {w : V | w ∉ M ∨ w = m₀}) ∧
    @Order.posetDim V P inferInstance =
      @Order.posetDim {w : V // w ∉ M ∨ w = m₀}
        (@Subtype.partialOrder V P (fun w ↦ w ∉ M ∨ w = m₀)) inferInstance := by
  classical
  refine ⟨fun inst ↦ ?_, ?_,
    posetDim_eq_of_clique_module_aux (Fintype.card V) P rfl hm₀ hne_univ hmod hclique⟩
  · obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial {x : V // x ∈ M}).exists_pair_ne
    have hex_omitted : ∃ x : V, x ∉ ({w : V | w ∉ M ∨ w = m₀} : Set V) := by
      by_cases ha : a.1 = m₀
      · refine ⟨b.1, fun hb ↦ ?_⟩
        rcases hb with hnot | hbeq
        · exact hnot b.2
        · exact hab (Subtype.ext (ha.trans hbeq.symm))
      · refine ⟨a.1, fun haS ↦ ?_⟩
        rcases haS with hnot | haeq
        · exact hnot a.2
        · exact ha haeq
    obtain ⟨x_om, hx_om⟩ := hex_omitted
    have hcard_eq : @Fintype.card {w : V // w ∉ M ∨ w = m₀} inst =
        Fintype.card {w : V // w ∉ M ∨ w = m₀} :=
      congrArg (@Fintype.card _) (Subsingleton.elim inst inferInstance)
    rw [hcard_eq]
    exact Fintype.card_subtype_lt hx_om
  · ext u v
    simp [Order.comparabilityGraph_adj]

private lemma posetDim_eq_of_comparabilityGraph_eq_aux (n : ℕ) :
    ∀ {V : Type*} (P₁ P₂ : PartialOrder V) [Fintype V],
      Fintype.card V = n →
      @Order.comparabilityGraph V P₁ = @Order.comparabilityGraph V P₂ →
      @Order.posetDim V P₁ inferInstance = @Order.posetDim V P₂ inferInstance := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V P₁ P₂ _ hcard hcomp
    classical
    by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hcard.symm ▸ hn1)
      exact (@Order.posetDim_of_subsingleton V P₁ hsub).trans
        (@Order.posetDim_of_subsingleton V P₂ hsub).symm
    by_cases hn2 : n = 2
    · have hdim2 : ∀ (P : PartialOrder V),
          @Order.posetDim V P inferInstance =
            if ∀ a b : V, (@Order.comparabilityGraph V P).Adj a b ∨ a = b then 1 else 2 := by
        intro P
        let _ : PartialOrder V := P
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        by_cases htot : ∀ a b : V, (@Order.comparabilityGraph V P).Adj a b ∨ a = b
        · simp only [htot, forall_const, ↓reduceIte]
          have hlin : Std.Total P.le := ⟨fun a b ↦ by
            rcases htot a b with hadj | rfl
            · rcases hadj with h | h
              · exact Or.inl (le_of_lt h)
              · exact Or.inr (le_of_lt h)
            · exact Or.inl le_rfl⟩
          exact le_antisymm (Order.posetDim_le_one_iff.mpr hlin)
            (Order.posetDim_pos_iff.mpr hnt)
        · simp only [htot, ↓reduceIte]
          push Not at htot
          obtain ⟨a, b, hnot_adj, hne⟩ := htot
          have hall2 : ∀ x : V, x = a ∨ x = b := by
            intro x
            by_contra hneither
            push Not at hneither
            have h3 : 3 ≤ Fintype.card V := by
              have hsub_le := Fintype.card_subtype_le (fun y : V ↦ y = a ∨ y = b ∨ y = x)
              have hcard3 : Fintype.card {y : V // y = a ∨ y = b ∨ y = x} = 3 := by
                let e : Fin 3 ≃ {y : V // y = a ∨ y = b ∨ y = x} :=
                  { toFun := fun i ↦ match i with
                      | 0 => ⟨a, Or.inl rfl⟩
                      | 1 => ⟨b, Or.inr (Or.inl rfl)⟩
                      | 2 => ⟨x, Or.inr (Or.inr rfl)⟩
                    invFun := fun y ↦ if y.1 = a then 0 else if y.1 = b then 1 else 2
                    left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm, hneither.1, hneither.2]
                    right_inv := fun y ↦ by
                      rcases y with ⟨yv, hy⟩
                      rcases hy with rfl | rfl | rfl <;> simp [hne.symm, hneither.1,
                        hneither.2] }
                exact (Fintype.card_congr e).symm.trans (Fintype.card_fin 3)
              omega
            omega
          have hle2 : @Order.posetDim V P inferInstance ≤ 2 := by
            rw [Order.posetDim_le_iff_exists_isRealizer]
            let L : Fin 2 → V → V → Prop := fun i u v ↦
              if i = 0 then u = v ∨ u = a else u = v ∨ u = b
            refine ⟨L, Order.IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun u v ↦ ?_)⟩
            · fin_cases i
              · exact
                  { refl := fun u ↦ Or.inl rfl
                    trans := fun u v w huv hvw ↦ by
                      simp only [L] at huv hvw ⊢
                      rcases huv with rfl | rfl
                      · exact hvw
                      · exact Or.inr rfl
                    antisymm := fun u v huv hvu ↦ by
                      simp only [L] at huv hvu
                      rcases huv with rfl | rfl
                      · rfl
                      · rcases hvu with rfl | hba
                        · rfl
                        · exact hba.symm
                    total := fun u v ↦ by
                      simp only [L]
                      rcases hall2 u with rfl | rfl
                      · exact Or.inl (Or.inr rfl)
                      · rcases hall2 v with rfl | rfl
                        · exact Or.inr (Or.inr rfl)
                        · exact Or.inl (Or.inl rfl) }
              · exact
                  { refl := fun u ↦ Or.inl rfl
                    trans := fun u v w huv hvw ↦ by
                      simp only [L] at huv hvw ⊢
                      rcases huv with rfl | rfl
                      · exact hvw
                      · exact Or.inr rfl
                    antisymm := fun u v huv hvu ↦ by
                      simp only [L] at huv hvu
                      rcases huv with rfl | rfl
                      · rfl
                      · rcases hvu with rfl | hab
                        · rfl
                        · exact hab.symm
                    total := fun u v ↦ by
                      simp only [L]
                      rcases hall2 u with rfl | rfl
                      · rcases hall2 v with rfl | rfl
                        · exact Or.inl (Or.inl rfl)
                        · exact Or.inr (Or.inr rfl)
                      · exact Or.inl (Or.inr rfl) }
            · refine ⟨fun huv i ↦ ?_, fun hall ↦ ?_⟩
              · rcases hall2 u with rfl | rfl <;> rcases hall2 v with rfl | rfl
                · fin_cases i <;> simp [L]
                · exact absurd (Or.inl (lt_of_le_of_ne huv hne)) hnot_adj
                · exact absurd (Or.inr (lt_of_le_of_ne huv hne.symm)) hnot_adj
                · fin_cases i <;> simp [L]
              · have h0 := hall 0
                have h1 := hall 1
                simp only [L, ↓reduceIte, Fin.one_eq_zero_iff] at h0 h1
                rcases hall2 u with rfl | rfl <;> rcases hall2 v with rfl | rfl
                · exact le_rfl
                · rcases h1 with hab | hba
                  · exact absurd hab hne
                  · exact absurd hba hne
                · rcases h0 with hba | hba
                  · exact absurd hba hne.symm
                  · exact absurd hba hne.symm
                · exact le_rfl
          have hgt1 : ¬ @Order.posetDim V P inferInstance ≤ 1 := by
            rw [Order.posetDim_le_one_iff]
            intro ⟨ht⟩
            rcases ht a b with hab | hba
            · exact hnot_adj (Or.inl (lt_of_le_of_ne hab hne))
            · exact hnot_adj (Or.inr (lt_of_le_of_ne hba hne.symm))
          omega
      rw [hdim2 P₁, hdim2 P₂, hcomp]
    have hn3 : 3 ≤ Fintype.card V := by omega
    let G := @Order.comparabilityGraph V P₁
    by_cases hprime : ∀ M : Set V, IsModule G M → Nontrivial {x : V // x ∈ M} → M = Set.univ
    · rcases partialOrder_eq_or_eq_dual_of_no_proper_module P₁ P₂ hn3 hcomp hprime with hsame |
      hdual
      · have hp_eq : P₂ = P₁ := PartialOrder.ext fun u v ↦ ⟨(hsame u v).mp, (hsame u v).mpr⟩
        subst hp_eq; rfl
      · have hp_eq : P₂ = @OrderDual.instPartialOrder V P₁ :=
          PartialOrder.ext fun u v ↦ ⟨(hdual u v).mp, (hdual u v).mpr⟩
        subst hp_eq
        exact (Order.posetDim_orderDual (P := V)).symm
    · push Not at hprime
      obtain ⟨M, hmod, hnt, hne_univ⟩ := hprime
      have _ : Nontrivial {x : V // x ∈ M} := hnt
      obtain ⟨⟨m₀, hm₀⟩, _, _⟩ := hnt.exists_pair_ne
      by_cases hex_comp : ∃ a b : {x : V // x ∈ M}, a ≠ b ∧ (G.induce M)ᶜ.Reachable a b
      · obtain ⟨a, b, hab_ne, hab_reach⟩ := hex_comp
        let K : Set V := {x : V | ∃ hx : x ∈ M, (G.induce M)ᶜ.Reachable a ⟨x, hx⟩}
        have haK : a.1 ∈ K := ⟨a.2, Reachable.refl a⟩
        have hbK : b.1 ∈ K := ⟨b.2, hab_reach⟩
        have hntK : Nontrivial {x : V // x ∈ K} :=
          ⟨⟨⟨a.1, haK⟩, ⟨b.1, hbK⟩, fun h ↦ hab_ne (Subtype.ext (Subtype.mk.inj h))⟩⟩
        have hne_univK : K ≠ Set.univ := fun hK ↦ hne_univ (Set.eq_univ_iff_forall.mpr fun x ↦
          ((Set.eq_univ_iff_forall.mp hK) x).1)
        have hmodK : IsModule G K := by
          intro z hz
          by_cases hzM : z ∈ M
          · left
            intro x hx
            by_contra hnot_adj
            apply hz
            refine ⟨hzM, hx.2.trans (Adj.reachable ?_)⟩
            simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
            refine ⟨fun heq ↦ hz (Subtype.mk.inj heq ▸ hx), fun h ↦ hnot_adj h.symm⟩
          · rcases hmod z hzM with hall | hnone
            · exact Or.inl fun x hx ↦ hall x hx.1
            · exact Or.inr fun x hx ↦ hnone x hx.1
        have hunsplit_of_comp : ∀ (P : PartialOrder V),
            @Order.comparabilityGraph V P = G →
            ∀ z ∉ K,
              (∀ x ∈ K, @LT.lt V P.toLT x z) ∨
              (∀ x ∈ K, @LT.lt V P.toLT z x) ∨
              (∀ x ∈ K, ¬ (@LT.lt V P.toLT x z ∨ @LT.lt V P.toLT z x)) := by
          intro P hPG z hz
          let _ : PartialOrder V := P
          rcases hmodK z hz with hall | hnone
          · have hadj_za := hall a.1 haK
            rw [← hPG] at hadj_za
            rcases hadj_za with hza | haz
            · right; left
              intro x hx
              rcases hx.2 with ⟨p⟩
              have hstep : ∀ {u v : {w : V // w ∈ M}} (q : (G.induce M)ᶜ.Walk u v),
                  u.1 ∈ K → z < u.1 → z < v.1 := by
                intro u v q
                induction q with
                | nil => exact fun _ h ↦ h
                | @cons u w v huw hwv ih =>
                  intro huK hzu
                  have hwK : w.1 ∈ K := ⟨w.2, huK.2.trans huw.reachable⟩
                  have hadj_zw := hall w.1 hwK
                  rw [← hPG] at hadj_zw
                  rcases hadj_zw with hzw | hwz
                  · exact ih hwK hzw
                  · exfalso
                    have hwu : w.1 < u.1 := lt_trans hwz hzu
                    have hadj_wu : G.Adj w.1 u.1 := by
                      rw [← hPG]; exact Or.inl hwu
                    exact huw.2 hadj_wu.symm
              exact hstep p haK hza
            · left
              intro x hx
              rcases hx.2 with ⟨p⟩
              have hstep : ∀ {u v : {w : V // w ∈ M}} (q : (G.induce M)ᶜ.Walk u v),
                  u.1 ∈ K → u.1 < z → v.1 < z := by
                intro u v q
                induction q with
                | nil => exact fun _ h ↦ h
                | @cons u w v huw hwv ih =>
                  intro huK huz
                  have hwK : w.1 ∈ K := ⟨w.2, huK.2.trans huw.reachable⟩
                  have hadj_zw := hall w.1 hwK
                  rw [← hPG] at hadj_zw
                  rcases hadj_zw with hzw | hwz
                  · exfalso
                    have huw_lt : u.1 < w.1 := lt_trans huz hzw
                    have hadj_uw : G.Adj u.1 w.1 := by
                      rw [← hPG]; exact Or.inl huw_lt
                    exact huw.2 hadj_uw
                  · exact ih hwK hwz
              exact hstep p haK haz
          · right; right
            intro x hx hor
            apply hnone x hx
            rw [← hPG]
            exact hor.symm
        obtain ⟨hcardQ₁, hcompQ₁, hdim1⟩ :=
          posetDim_eq_max_quot_of_unsplit P₁ haK hne_univK (hunsplit_of_comp P₁ rfl)
        obtain ⟨_, hcompQ₂, hdim2⟩ :=
          posetDim_eq_max_quot_of_unsplit P₂ haK hne_univK (hunsplit_of_comp P₂ hcomp.symm)
        have hcomp_Q12 :
            @Order.comparabilityGraph (UnsplitQuot K) (unsplitQuotOrder P₁ K a.1) =
            @Order.comparabilityGraph (UnsplitQuot K) (unsplitQuotOrder P₂ K a.1) := by
          ext u v
          rw [hcompQ₁, hcompQ₂]
          cases u <;> cases v <;> simp [hcomp]
        have hcomp_K12 :
            @Order.comparabilityGraph {x : V // x ∈ K} (@Subtype.partialOrder V P₁ (· ∈ K)) =
            @Order.comparabilityGraph {x : V // x ∈ K} (@Subtype.partialOrder V P₂ (· ∈ K)) := by
          ext u v
          exact (congrFun (congrFun (congrArg SimpleGraph.Adj hcomp) u.1) v.1).to_iff
        have hex_notK : ∃ z : V, z ∉ K := by
          by_contra hall
          push Not at hall
          exact hne_univK (Set.eq_univ_iff_forall.mpr hall)
        obtain ⟨zK, hzK⟩ := hex_notK
        have hcardK : Fintype.card {x : V // x ∈ K} < n := hcard ▸ Fintype.card_subtype_lt hzK
        rw [hdim1, hdim2]
        rw [ih (Fintype.card (UnsplitQuot K)) (hcard ▸ hcardQ₁)
          (unsplitQuotOrder P₁ K a.1) (unsplitQuotOrder P₂ K a.1) rfl hcomp_Q12]
        congr 1
        exact ih (Fintype.card {x : V // x ∈ K}) hcardK
          (@Subtype.partialOrder V P₁ (· ∈ K)) (@Subtype.partialOrder V P₂ (· ∈ K))
          rfl hcomp_K12
      · push Not at hex_comp
        have hclique : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj x y := by
          intro x hx y hy hxy
          by_contra hnot_adj
          exact hex_comp ⟨x, hx⟩ ⟨y, hy⟩ (fun h ↦ hxy (Subtype.mk.inj h))
            (Adj.reachable (by simp [SimpleGraph.compl_adj, hnot_adj, hxy]))
        have hclique2 : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → (@Order.comparabilityGraph V P₂).Adj x y :=
          fun x hx y hy hxy ↦ hcomp ▸ hclique x hx y hy hxy
        have hmod2 : IsModule (@Order.comparabilityGraph V P₂) M := hcomp ▸ hmod
        obtain ⟨hcardQ₁, hcompQ₁, hdim1⟩ :=
          posetDim_eq_of_clique_module P₁ hm₀ hne_univ hmod hclique
        obtain ⟨_, hcompQ₂, hdim2⟩ :=
          posetDim_eq_of_clique_module P₂ hm₀ hne_univ hmod2 hclique2
        have hcomp_Q12 :
            @Order.comparabilityGraph {w : V // w ∉ M ∨ w = m₀}
              (@Subtype.partialOrder V P₁ (fun w ↦ w ∉ M ∨ w = m₀)) =
            @Order.comparabilityGraph {w : V // w ∉ M ∨ w = m₀}
              (@Subtype.partialOrder V P₂ (fun w ↦ w ∉ M ∨ w = m₀)) := by
          rw [hcompQ₁, hcompQ₂, hcomp]
        rw [hdim1, hdim2]
        exact ih (Fintype.card {w : V // w ∉ M ∨ w = m₀}) (hcard ▸ hcardQ₁ inferInstance)
          (@Subtype.partialOrder V P₁ (fun w ↦ w ∉ M ∨ w = m₀))
          (@Subtype.partialOrder V P₂ (fun w ↦ w ∉ M ∨ w = m₀))
          rfl hcomp_Q12

/-- Any two finite partial orders with the same comparability graph have the same
Dushnik–Miller order dimension (`paper.tex`, line 94 and line 341). -/
theorem posetDim_eq_of_comparabilityGraph_eq {V : Type*} (P₁ P₂ : PartialOrder V) [Finite V]
    (hcomp : @Order.comparabilityGraph V P₁ = @Order.comparabilityGraph V P₂) :
    @Order.posetDim V P₁ inferInstance = @Order.posetDim V P₂ inferInstance := by
  let _ : Fintype V := Fintype.ofFinite V
  exact posetDim_eq_of_comparabilityGraph_eq_aux (Fintype.card V) P₁ P₂ rfl hcomp

/-- For any transitive orientation $\rho$ of a finite simple graph $C$, the Dushnik–Miller
dimension of the associated partial order $P_\rho$ is at most $\mathcal{R}^p(C)$
(`paper.tex`, line 94 and line 341). -/
theorem posetDim_toPartialOrder_le_prn {V : Type*} {C : SimpleGraph V} [Finite V]
    (ρ : C.TransitiveOrientation) :
    @Order.posetDim V ρ.toPartialOrder inferInstance ≤ prn C := by
  by_cases hne : Nonempty V
  · have hcomp : IsComparabilityGraph C := ⟨ρ⟩
    have hprn : IsPermutationallyRepresentable C (prn C) :=
      isPermutationallyRepresentable_prn
      (IsComparabilityGraph.exists_isPermutationallyRepresentable hcomp)
    obtain ⟨P₀, _, hcomp₀, hdim₀⟩ := hprn.exists_partialOrder_realizer hprn.pos
    have heq_comp : @Order.comparabilityGraph V ρ.toPartialOrder = @Order.comparabilityGraph V P₀ :=
      ρ.comparabilityGraph_toPartialOrder.trans hcomp₀.symm
    rw [posetDim_eq_of_comparabilityGraph_eq ρ.toPartialOrder P₀ heq_comp]
    exact Order.posetDim_le_iff_exists_isRealizer.mpr ⟨_, hdim₀⟩
  · have hsub : Subsingleton V := ⟨fun a ↦ False.elim (hne ⟨a⟩)⟩
    rw [@Order.posetDim_of_subsingleton V ρ.toPartialOrder hsub]
    exact Nat.zero_le _

end ComparabilityDimension

end Papers.arxiv_2401_01954
