module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2401_06095.BasisBijection

/-!
# Nowhere-Zero Flow Polynomials and Monicity of the Basis Pairing Determinant

This module constructs nowhere-zero $\mathbb{F}_2^k$-flow spaces and boundary-partitioned flow
polynomials `flowPoly σ G : Polynomial ℤ` on planar pre-diagrams, and proves that the pairing
matrix `(flowPoly σ (betaPreDiagram π))_{π, σ ∈ P_{2n}}` has monic determinant in `ℤ[X]`, providing
the algebraic invariant needed for Proposition 3.6 of Ethan Yi-Heng Liu, *On the Structure and
Generators of the $n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), proved under standard Lean
axioms.

## Main declarations

* `F2Vec`, `NzVec`, `HalfEdge`, `HalfFlowSpace`, `HalfNzFlowSpace`, and `halfNzFlowPoly`:
  Kirchhoff $\mathbb{F}_2^k$-flows and the subset-expansion nowhere-zero flow polynomial on finite
  half-edge multigraphs.
* `GluedVertex`, `gluedVtx`, `flowPoly`, `eval_two_pow_flowPoly`, and `flowPoly_eq_of_iso`:
  boundary-contracted flow polynomial of a `PreDiagram n` against a singleton-free noncrossing
  partition `σ ∈ P_{2n}` and its isotopy invariance.
* `monic_flowPoly_beta_self` and `monic_det_flowPoly_beta`: monicity of the diagonal entries and of
  the full determinant `det (fun π σ ↦ flowPoly σ (betaPreDiagram π))` over `ℤ[X]`.

## Source correspondence

* `arXiv:2401.06095v1`, Section 3.1 & Section 3.3 (Proposition 3.6, chromatic/flow evaluation of
  chromatic diagrams and linear independence of the basis $B_n$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06095

open Equiv Polynomial

/-! ### 1. Characteristic-Two Flow Groups and Polynomial Identity Helper -/

/-- The finite elementary abelian $2$-group $\mathbb{F}_2^k = (\mathrm{Fin}\; k \to
\mathrm{ZMod}\; 2)$ used to count nowhere-zero flows at $Q = 2^k$. -/
abbrev F2Vec (k : ℕ) : Type := Fin k → ZMod 2

/-- Nonzero elements of `F2Vec k`, of cardinality $2^k - 1$. -/
abbrev NzVec (k : ℕ) : Type := {v : F2Vec k // v ≠ 0}

theorem f2Vec_add_self {k : ℕ} (x : F2Vec k) : x + x = 0 := by
  ext i
  change x i + x i = 0
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc x i + x i = 2 * x i := (two_mul (x i)).symm
    _ = 0 := by rw [h2, zero_mul]

theorem f2Vec_eq_of_add_eq_zero {k : ℕ} {x y : F2Vec k} (h : x + y = 0) : x = y := by
  calc x = x + (x + y) := by rw [h, add_zero]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = y := by rw [f2Vec_add_self, zero_add]

theorem card_f2Vec (k : ℕ) : Fintype.card (F2Vec k) = 2 ^ k := by
  simp [F2Vec]

theorem card_nzVec (k : ℕ) : Fintype.card (NzVec k) = 2 ^ k - 1 := by
  have h : Fintype.card {x : F2Vec k // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hv⟩ ↦ Subtype.ext hv⟩
  change Fintype.card {v : F2Vec k // v ≠ 0} = 2 ^ k - 1
  rw [Fintype.card_subtype_compl, h, card_f2Vec]

/-- Two integer polynomials agreeing at `(2 : ℤ) ^ k` for every `k : ℕ` are equal. -/
theorem poly_eq_of_eval_two_pow_eq {p q : Polynomial ℤ}
    (h : ∀ k : ℕ, p.eval ((2 : ℤ) ^ k) = q.eval ((2 : ℤ) ^ k)) : p = q := by
  let N := max p.natDegree q.natDegree + 1
  have hinj : Function.Injective (fun i : Fin N ↦ ((2 : ℤ) ^ i.val)) := fun i j hij ↦ by
    apply Fin.ext
    dsimp only at hij
    have hnat : (2 : ℕ) ^ i.val = (2 : ℕ) ^ j.val := by exact_mod_cast hij
    exact Nat.pow_right_injective le_rfl hnat
  exact Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q hinj (fun i ↦ h i.val)
    (by simp [N])

/-! ### 2. Half-Edge Multigraphs, Connected Components, and Cycle Rank -/

/-- Unoriented edges of a half-edge set `D` under a fixed-point-free involution `rev`. -/
abbrev HalfEdge {D : Type} (rev : Perm D) : Type :=
  Quotient (Perm.SameCycle.setoid rev)

instance instFintypeHalfEdge {D : Type} [Fintype D] [DecidableEq D] (rev : Perm D) :
    Fintype (HalfEdge rev) :=
  @Quotient.fintype D _ (Perm.SameCycle.setoid rev)
    (inferInstanceAs (DecidableRel (Perm.SameCycle rev)))

instance instDecidableEqHalfEdge {D : Type} [Fintype D] [DecidableEq D] (rev : Perm D) :
    DecidableEq (HalfEdge rev) :=
  @Quotient.decidableEq D (Perm.SameCycle.setoid rev)
    (inferInstanceAs (DecidableRel (Perm.SameCycle rev)))

/-- Quotient map sending a half-edge `d : D` to its unoriented edge in `HalfEdge rev`. -/
@[expose] def halfEdgeOf {D : Type} (rev : Perm D) (d : D) : HalfEdge rev :=
  Quotient.mk (Perm.SameCycle.setoid rev) d

theorem halfEdgeOf_rev {D : Type} (rev : Perm D) (d : D) :
    halfEdgeOf rev (rev d) = halfEdgeOf rev d :=
  Quotient.sound ⟨-1, by simp⟩

theorem halfEdgeOf_eq_iff {D : Type} {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev)
    (d₁ d₂ : D) :
    halfEdgeOf rev d₁ = halfEdgeOf rev d₂ ↔ d₁ = d₂ ∨ d₁ = rev d₂ := by
  obtain ⟨hinv, _⟩ := TauCeti.isPerfectMatching_iff.mp hpm
  have hrev_inv : rev⁻¹ = rev := Perm.ext fun x ↦ rev.injective (by simp [hinv x])
  have hpow : ∀ m : ℤ, (rev ^ m) d₁ = d₁ ∨ (rev ^ m) d₁ = rev d₁ := fun m ↦ by
    induction m using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      exact ih.elim (fun h ↦ Or.inr (congrArg rev h))
        (fun h ↦ Or.inl ((congrArg rev h).trans (hinv d₁)))
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, hrev_inv]
      exact ih.elim (fun h ↦ Or.inr (congrArg rev h))
        (fun h ↦ Or.inl ((congrArg rev h).trans (hinv d₁)))
  rw [halfEdgeOf, halfEdgeOf, Quotient.eq]
  change rev.SameCycle d₁ d₂ ↔ _
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hpow m with h | h
    · exact Or.inl (h.symm.trans hm)
    · exact Or.inr ((hinv d₁).symm.trans (congrArg rev (h.symm.trans hm)))
  · rcases h with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact ⟨-1, by rw [zpow_neg_one, hrev_inv, hinv]⟩

theorem two_mul_card_halfEdge {D : Type} [Fintype D] [DecidableEq D] {rev : Perm D}
    (hpm : TauCeti.IsPerfectMatching rev) :
    2 * Fintype.card (HalfEdge rev) = Fintype.card D := by
  obtain ⟨hinv, hne⟩ := TauCeti.isPerfectMatching_iff.mp hpm
  have hfib : ∀ e : HalfEdge rev,
      (Finset.univ.filter (fun d : D ↦ halfEdgeOf rev d = e)).card = 2 := by
    refine Quotient.ind fun d₀ ↦ ?_
    have hset : Finset.univ.filter (fun d : D ↦ halfEdgeOf rev d = halfEdgeOf rev d₀) =
        {d₀, rev d₀} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, halfEdgeOf_eq_iff hpm,
        Finset.mem_insert, Finset.mem_singleton]
    change (Finset.univ.filter (fun d : D ↦ halfEdgeOf rev d = halfEdgeOf rev d₀)).card = 2
    rw [hset, Finset.card_pair (hne d₀).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset (HalfEdge rev)))
    (f := halfEdgeOf rev) (fun d _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl (fun e _ ↦ hfib e), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- Edge-adjacency on vertex type `V` restricted to an edge subset `S : Finset (HalfEdge rev)`. -/
@[expose] def AdjHalfEdge {V D : Type} (rev : Perm D) (vtx : D → V)
    (S : Finset (HalfEdge rev)) (u w : V) : Prop :=
  ∃ d : D, halfEdgeOf rev d ∈ S ∧ vtx d = u ∧ vtx (rev d) = w

/-- Connectedness relation on `V` generated by `AdjHalfEdge rev vtx S`. -/
abbrev SameHalfComp {V D : Type} (rev : Perm D) (vtx : D → V)
    (S : Finset (HalfEdge rev)) : V → V → Prop :=
  Relation.ReflTransGen (AdjHalfEdge rev vtx S)

theorem adjHalfEdge_symm {V D : Type} {rev : Perm D}
    (hpm : TauCeti.IsPerfectMatching rev) {vtx : D → V} {S : Finset (HalfEdge rev)}
    {u w : V} (h : AdjHalfEdge rev vtx S u w) : AdjHalfEdge rev vtx S w u := by
  obtain ⟨hinv, _⟩ := TauCeti.isPerfectMatching_iff.mp hpm
  obtain ⟨d, hd, hu, hw⟩ := h
  exact ⟨rev d, (halfEdgeOf_rev rev d).symm ▸ hd, hw, (hinv d).symm ▸ hu⟩

theorem sameHalfComp_symm {V D : Type} {rev : Perm D}
    (hpm : TauCeti.IsPerfectMatching rev) {vtx : D → V} {S : Finset (HalfEdge rev)}
    {u w : V} (h : SameHalfComp rev vtx S u w) : SameHalfComp rev vtx S w u := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact (Relation.ReflTransGen.single (adjHalfEdge_symm hpm hadj)).trans ih

/-- Equivalence relation on `V` identifying vertices in the same connected component of `(V, S)`. -/
@[expose] def sameHalfCompSetoid {V D : Type} {rev : Perm D}
    (hpm : TauCeti.IsPerfectMatching rev) (vtx : D → V) (S : Finset (HalfEdge rev)) : Setoid V where
  r := SameHalfComp rev vtx S
  iseqv := ⟨fun _ ↦ .refl, fun h ↦ sameHalfComp_symm hpm h, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Connected components of `(V, S)`. -/
abbrev HalfComp {V D : Type} {rev : Perm D}
    (hpm : TauCeti.IsPerfectMatching rev) (vtx : D → V) (S : Finset (HalfEdge rev)) : Type :=
  Quotient (sameHalfCompSetoid hpm vtx S)

noncomputable instance instFintypeHalfComp {V D : Type} [Fintype V]
    {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev) (vtx : D → V)
    (S : Finset (HalfEdge rev)) : Fintype (HalfComp hpm vtx S) :=
  @Quotient.fintype V _ (sameHalfCompSetoid hpm vtx S) (Classical.decRel _)

/-- Number of connected components of `(V, S)`. -/
@[expose] noncomputable def halfCompCount {V D : Type} [Fintype V]
    {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev) (vtx : D → V)
    (S : Finset (HalfEdge rev)) : ℕ :=
  Fintype.card (HalfComp hpm vtx S)

/-- Cycle rank (first Betti number) `|S| + c(V, S) - |V|` of `(V, S)`. -/
@[expose] noncomputable def halfCycleRank {V D : Type} [Fintype V]
    {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev) (vtx : D → V)
    (S : Finset (HalfEdge rev)) : ℕ :=
  S.card + halfCompCount hpm vtx S - Fintype.card V

private theorem halfCompCount_empty {V D : Type} [Fintype V]
    {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) :
    halfCompCount hpm vtx ∅ = Fintype.card V := by
  classical
  have hiff : ∀ u w : V, SameHalfComp rev vtx ∅ u w ↔ u = w := fun u w ↦
    ⟨fun h ↦ by
      induction h with
      | refl => rfl
      | tail _ hadj _ => obtain ⟨_, hm, _, _⟩ := hadj; exact (Finset.notMem_empty _ hm).elim,
     fun h ↦ h ▸ .refl⟩
  refine Fintype.card_congr (Equiv.ofBijective
    (Quotient.lift id fun u w h ↦ (hiff u w).mp h)
    ⟨Quotient.ind₂ fun u w h ↦ Quotient.sound ((hiff u w).mpr h),
     fun v ↦ ⟨Quotient.mk _ v, rfl⟩⟩)

private theorem halfCompCount_insert_of_sameComp {V D : Type} [Fintype V]
    {rev : Perm D} [DecidableEq (HalfEdge rev)] (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) (S : Finset (HalfEdge rev)) (d₀ : D)
    (hsame : SameHalfComp rev vtx S (vtx d₀) (vtx (rev d₀))) :
    halfCompCount hpm vtx (insert (halfEdgeOf rev d₀) S) = halfCompCount hpm vtx S := by
  classical
  obtain ⟨hinv, _⟩ := TauCeti.isPerfectMatching_iff.mp hpm
  let S' := insert (halfEdgeOf rev d₀) S
  have hiff : ∀ u w : V, SameHalfComp rev vtx S' u w ↔ SameHalfComp rev vtx S u w := by
    intro u w
    refine ⟨fun h ↦ ?_, fun h ↦ by
      induction h with
      | refl => exact .refl
      | tail _ hadj ih =>
        obtain ⟨d, hd, h1, h2⟩ := hadj
        exact ih.trans (.single ⟨d, Finset.mem_insert_of_mem hd, h1, h2⟩)⟩
    induction h with
    | refl => exact .refl
    | tail _ hadj ih =>
      obtain ⟨d, hd, h1, h2⟩ := hadj
      rcases Finset.mem_insert.mp hd with heq | hmem
      · rcases (halfEdgeOf_eq_iff hpm d d₀).mp heq with rfl | rfl
        · exact ih.trans (h1 ▸ h2 ▸ hsame)
        · rw [hinv d₀] at h2
          exact ih.trans (h1 ▸ h2 ▸ sameHalfComp_symm hpm hsame)
      · exact ih.trans (.single ⟨d, hmem, h1, h2⟩)
  exact Fintype.card_congr (Equiv.ofBijective
    (Quotient.map id fun u w h ↦ (hiff u w).mp h)
    ⟨Quotient.ind₂ fun u w h ↦ Quotient.sound ((hiff u w).mpr (Quotient.exact h)),
     Quotient.ind fun v ↦ ⟨Quotient.mk _ v, rfl⟩⟩)

private theorem halfCompCount_insert_of_not_sameComp {V D : Type} [Fintype V]
    {rev : Perm D} [DecidableEq (HalfEdge rev)] (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) (S : Finset (HalfEdge rev)) (d₀ : D)
    (hdiff : ¬ SameHalfComp rev vtx S (vtx d₀) (vtx (rev d₀))) :
    halfCompCount hpm vtx S = halfCompCount hpm vtx (insert (halfEdgeOf rev d₀) S) + 1 := by
  classical
  obtain ⟨hinv, _⟩ := TauCeti.isPerfectMatching_iff.mp hpm
  let S' := insert (halfEdgeOf rev d₀) S
  let u₀ := vtx d₀
  let w₀ := vtx (rev d₀)
  have hiff : ∀ x y : V, SameHalfComp rev vtx S' x y ↔
      SameHalfComp rev vtx S x y ∨
        (SameHalfComp rev vtx S x u₀ ∧ SameHalfComp rev vtx S y w₀) ∨
        (SameHalfComp rev vtx S x w₀ ∧ SameHalfComp rev vtx S y u₀) := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | refl => exact Or.inl .refl
      | tail _ hadj ih =>
        obtain ⟨d, hd, h1, h2⟩ := hadj
        subst h1; subst h2
        rcases Finset.mem_insert.mp hd with heq | hmem
        · rcases (halfEdgeOf_eq_iff hpm d d₀).mp heq with rfl | rfl
          · rcases ih with hxy | ⟨hxu, hyw⟩ | ⟨hxw, _⟩
            · exact Or.inr (Or.inl ⟨hxy, .refl⟩)
            · exact (hdiff hyw).elim
            · exact Or.inl hxw
          · rw [hinv d₀]
            rcases ih with hxy | ⟨hxu, _⟩ | ⟨_, hyu⟩
            · exact Or.inr (Or.inr ⟨hxy, .refl⟩)
            · exact Or.inl hxu
            · exact (hdiff (sameHalfComp_symm hpm hyu)).elim
        · have hstep : SameHalfComp rev vtx S (vtx d) (vtx (rev d)) :=
            .single ⟨d, hmem, rfl, rfl⟩
          rcases ih with hxy | ⟨hxu, hyw⟩ | ⟨hxw, hyu⟩
          · exact Or.inl (hxy.trans hstep)
          · exact Or.inr (Or.inl ⟨hxu, (sameHalfComp_symm hpm hstep).trans hyw⟩)
          · exact Or.inr (Or.inr ⟨hxw, (sameHalfComp_symm hpm hstep).trans hyu⟩)
    · have hmono : ∀ a b, SameHalfComp rev vtx S a b → SameHalfComp rev vtx S' a b :=
        fun a b hab ↦ by
          induction hab with
          | refl => exact .refl
          | tail _ hadj ih =>
            obtain ⟨d, hd, h1, h2⟩ := hadj
            exact ih.trans (.single ⟨d, Finset.mem_insert_of_mem hd, h1, h2⟩)
      have he₀ : SameHalfComp rev vtx S' u₀ w₀ :=
        .single ⟨d₀, Finset.mem_insert_self _ _, rfl, rfl⟩
      rcases h with hxy | ⟨hxu, hyw⟩ | ⟨hxw, hyu⟩
      · exact hmono _ _ hxy
      · exact (hmono _ _ hxu).trans (he₀.trans (sameHalfComp_symm hpm (hmono _ _ hyw)))
      · exact (hmono _ _ hxw).trans
          ((sameHalfComp_symm hpm he₀).trans (sameHalfComp_symm hpm (hmono _ _ hyu)))
  let π : HalfComp hpm vtx S → HalfComp hpm vtx S' :=
    Quotient.map id fun a b h ↦ (hiff a b).mpr (Or.inl h)
  let c₁ : HalfComp hpm vtx S := Quotient.mk _ u₀
  let c₂ : HalfComp hpm vtx S := Quotient.mk _ w₀
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hdiff (Quotient.exact h)
  have hπ_eq : π c₁ = π c₂ :=
    Quotient.sound ((hiff u₀ w₀).mpr (Or.inr (Or.inl ⟨.refl, .refl⟩)))
  let φ : HalfComp hpm vtx S → HalfComp hpm vtx S' ⊕ Unit :=
    fun c ↦ if c = c₂ then Sum.inr () else Sum.inl (π c)
  have hinj : Function.Injective φ := by
    intro a b hab
    dsimp only [φ] at hab
    by_cases ha : a = c₂ <;> by_cases hb : b = c₂
    · exact ha.trans hb.symm
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha),
        ite_eq_right_of_eq_false _ _ (eq_false hb)] at hab
      cases hab
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_left_of_eq_true _ _ (eq_true hb)] at hab
      cases hab
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_right_of_eq_false _ _ (eq_false hb)] at hab
      induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
      rcases (hiff x y).mp (Quotient.exact (Sum.inl.inj hab)) with hxy | ⟨_, hyw⟩ | ⟨hxw, _⟩
      · exact Quotient.sound hxy
      · exact (hb (Quotient.sound hyw)).elim
      · exact (ha (Quotient.sound hxw)).elim
  have hsurj : Function.Surjective φ := by
    rintro (q | ⟨⟩)
    · induction q using Quotient.inductionOn with | _ x =>
      by_cases hx : (Quotient.mk (sameHalfCompSetoid hpm vtx S) x : HalfComp hpm vtx S) = c₂
      · refine ⟨c₁, ?_⟩
        dsimp only [φ]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc_ne), hπ_eq, ← hx]; rfl
      · refine ⟨Quotient.mk _ x, ?_⟩
        dsimp only [φ]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]; rfl
    · exact ⟨c₂, ite_eq_left_of_eq_true _ _ (eq_true rfl)⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [Fintype.card_sum, Fintype.card_unit] at hcard
  exact hcard

theorem card_le_card_add_halfCompCount {V D : Type} [Fintype V]
    {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) (S : Finset (HalfEdge rev)) :
    Fintype.card V ≤ S.card + halfCompCount hpm vtx S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.card_empty, zero_add, halfCompCount_empty]
  | insert e S hne ih =>
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep e
    rw [Finset.card_insert_of_notMem hne]
    change Fintype.card V ≤ S.card + 1 + halfCompCount hpm vtx (insert (halfEdgeOf rev d₀) S)
    by_cases hsame : SameHalfComp rev vtx S (vtx d₀) (vtx (rev d₀))
    · rw [halfCompCount_insert_of_sameComp hpm vtx S d₀ hsame]; omega
    · have hc := halfCompCount_insert_of_not_sameComp hpm vtx S d₀ hsame; omega

theorem halfCycleRank_mono {V D : Type} [Fintype V]
    {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) {A B : Finset (HalfEdge rev)} (hAB : A ⊆ B) :
    halfCycleRank hpm vtx A ≤ halfCycleRank hpm vtx B := by
  classical
  have hdiff : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hAB).symm
  rw [hdiff]
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  revert hdisj
  generalize B \ A = C
  induction C using Finset.induction_on with
  | empty => intro _; simp
  | insert e C hneC ih =>
    intro hd
    have hdC : Disjoint A C := hd.mono_right (Finset.subset_insert e C)
    have heA : e ∉ A := Finset.disjoint_right.mp hd (Finset.mem_insert_self e C)
    have heAC : e ∉ A ∪ C := by simp [heA, hneC]
    rw [Finset.union_insert]
    refine (ih hdC).trans ?_
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep e
    have hle := card_le_card_add_halfCompCount hpm vtx (A ∪ C)
    dsimp only [halfCycleRank]
    rw [Finset.card_insert_of_notMem heAC]
    change (A ∪ C).card + halfCompCount hpm vtx (A ∪ C) - Fintype.card V ≤
      (A ∪ C).card + 1 + halfCompCount hpm vtx (insert (halfEdgeOf rev d₀) (A ∪ C)) -
        Fintype.card V
    by_cases hsame : SameHalfComp rev vtx (A ∪ C) (vtx d₀) (vtx (rev d₀))
    · rw [halfCompCount_insert_of_sameComp hpm vtx (A ∪ C) d₀ hsame]; omega
    · have hc := halfCompCount_insert_of_not_sameComp hpm vtx (A ∪ C) d₀ hsame; omega

/-! ### 3. Kirchhoff Flow Spaces and Inclusion-Exclusion Polynomial -/

/-- Kirchhoff $\mathbb{F}_2^k$-flow predicate supported on an edge subset `S`. -/
@[expose] def IsHalfSubFlow {V D : Type} [DecidableEq V] [Fintype D]
    (k : ℕ) (rev : Perm D) (vtx : D → V) (S : Finset (HalfEdge rev))
    (f : D → F2Vec k) : Prop :=
  (∀ d, halfEdgeOf rev d ∉ S → f d = 0) ∧
    (∀ d, f (rev d) = f d) ∧
    (∀ v : V, ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), f d = 0)

instance instDecidablePredIsHalfSubFlow {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (k : ℕ) (rev : Perm D) (vtx : D → V)
    (S : Finset (HalfEdge rev)) : DecidablePred (IsHalfSubFlow k rev vtx S) :=
  fun f ↦
    (inferInstance :
      Decidable ((∀ d, halfEdgeOf rev d ∉ S → f d = 0) ∧
        (∀ d, f (rev d) = f d) ∧
        (∀ v : V, ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), f d = 0)))

/-- Finite space of $\mathbb{F}_2^k$-flows supported on `S`. -/
abbrev HalfFlowSpace {V D : Type} [DecidableEq V] [Fintype D]
    (k : ℕ) (rev : Perm D) (vtx : D → V) (S : Finset (HalfEdge rev)) : Type :=
  {f : D → F2Vec k // IsHalfSubFlow k rev vtx S f}

/-- Nowhere-zero $\mathbb{F}_2^k$-flows on `(V, D, rev, vtx)`. -/
abbrev HalfNzFlowSpace {V D : Type} [DecidableEq V] [Fintype D]
    (k : ℕ) (rev : Perm D) (vtx : D → V) : Type :=
  {f : D → NzVec k //
    (∀ d, f (rev d) = f d) ∧
    (∀ v : V, ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), (f d).1 = 0)}

private theorem ite_xor_f2Vec {k : ℕ} (b₁ b₂ : Bool) (val : F2Vec k) :
    (if bne b₁ b₂ then val else 0) = (if b₁ then val else 0) + (if b₂ then val else 0) := by
  cases b₁ <;> cases b₂ <;> simp [f2Vec_add_self]

private theorem exists_path_indicator {V D : Type} [DecidableEq V]
    [Fintype D] {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) (S : Finset (HalfEdge rev)) {u w : V}
    (hconn : SameHalfComp rev vtx S u w) :
    ∃ p : D → Bool,
      (∀ d, halfEdgeOf rev d ∉ S → p d = false) ∧
      (∀ d, p (rev d) = p d) ∧
      (∀ (k : ℕ) (val : F2Vec k) (v : V),
        ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), (if p d then val else 0) =
          (if v = u then val else 0) + (if v = w then val else 0)) := by
  classical
  obtain ⟨hinv, hne⟩ := TauCeti.isPerfectMatching_iff.mp hpm
  induction hconn with
  | refl =>
    refine ⟨fun _ ↦ false, fun _ _ ↦ rfl, fun _ ↦ rfl, fun k val v ↦ ?_⟩
    simp [f2Vec_add_self]
  | @tail y z _ hadj ih =>
    obtain ⟨p₁, hp₁_supp, hp₁_rev, hp₁_sum⟩ := ih
    obtain ⟨d₁, hd₁_mem, hy, hz⟩ := hadj
    let edgeB : D → Bool := fun d ↦ decide (d = d₁ ∨ d = rev d₁)
    have hedge_supp : ∀ d, halfEdgeOf rev d ∉ S → edgeB d = false := fun d hd ↦ by
      rw [Bool.eq_false_iff]; intro hdec
      rcases of_decide_eq_true hdec with rfl | rfl
      · exact hd hd₁_mem
      · exact hd ((halfEdgeOf_rev rev d₁).symm ▸ hd₁_mem)
    have hedge_rev : ∀ d, edgeB (rev d) = edgeB d := fun d ↦ by
      dsimp only [edgeB]; apply decide_eq_decide.mpr
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (hinv d ▸ congrArg rev h1))
          (fun h2 ↦ Or.inl (rev.injective h2)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (congrArg rev h1))
          (fun h2 ↦ Or.inl ((congrArg rev h2).trans (hinv d₁)))⟩
    have hedge_sum : ∀ (k : ℕ) (val : F2Vec k) (v : V),
        ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), (if edgeB d then val else 0) =
          (if v = y then val else 0) + (if v = z then val else 0) := by
      intro k val v
      have hpair : ∑ d ∈ ({d₁, rev d₁} : Finset D),
          (if vtx d = v then val else (0 : F2Vec k)) =
          (if v = y then val else 0) + (if v = z then val else 0) := by
        rw [Finset.sum_pair (hne d₁).symm, hy, hz]
        congr 1
        · by_cases h : v = y; · subst h; rfl
          · simp [h, Ne.symm h]
        · by_cases h : v = z; · subst h; rfl
          · simp [h, Ne.symm h]
      have hset : Finset.univ.filter (fun d : D ↦ vtx d = v ∧ edgeB d = true) =
          ({d₁, rev d₁} : Finset D).filter (fun d ↦ vtx d = v) := by
        ext d; simp [edgeB, and_comm]
      rw [← hpair, ← Finset.sum_filter, Finset.filter_filter, hset, Finset.sum_filter]
    refine ⟨fun d ↦ bne (p₁ d) (edgeB d), fun d hd ↦ by simp [hp₁_supp d hd, hedge_supp d hd],
      fun d ↦ by simp [hp₁_rev d, hedge_rev d], fun k val v ↦ ?_⟩
    simp_rw [ite_xor_f2Vec, Finset.sum_add_distrib, hp₁_sum, hedge_sum]
    calc ((if v = u then val else 0) + (if v = y then val else 0)) +
          ((if v = y then val else 0) + (if v = z then val else 0))
        = (if v = u then val else 0) +
          ((if v = y then val else 0) + (if v = y then val else 0)) +
          (if v = z then val else 0) := by abel
      _ = (if v = u then val else 0) + (if v = z then val else 0) := by
          rw [f2Vec_add_self, add_zero]

theorem card_halfFlowSpace {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (k : ℕ) {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) (S : Finset (HalfEdge rev)) :
    Fintype.card (HalfFlowSpace k rev vtx S) = (2 ^ k) ^ (halfCycleRank hpm vtx S) := by
  classical
  obtain ⟨hinv, hne⟩ := TauCeti.isPerfectMatching_iff.mp hpm
  induction S using Finset.induction_on with
  | empty =>
    have hcr : halfCycleRank hpm vtx ∅ = 0 := by
      simp [halfCycleRank, halfCompCount_empty]
    rw [hcr, pow_zero, Fintype.card_eq_one_iff]
    refine ⟨⟨0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by simp⟩, fun f ↦ Subtype.ext ?_⟩
    funext d; exact f.2.1 d (Finset.notMem_empty _)
  | insert e₀ S hneS ih =>
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep e₀
    have hneS' : halfEdgeOf rev d₀ ∉ S := hneS
    let S' := insert (halfEdgeOf rev d₀) S
    change Fintype.card (HalfFlowSpace k rev vtx S') = (2 ^ k) ^ (halfCycleRank hpm vtx S')
    have hle := card_le_card_add_halfCompCount hpm vtx S
    by_cases hsame : SameHalfComp rev vtx S (vtx d₀) (vtx (rev d₀))
    · have hcr : halfCycleRank hpm vtx S' = halfCycleRank hpm vtx S + 1 := by
        dsimp only [halfCycleRank, S']
        rw [Finset.card_insert_of_notMem hneS', halfCompCount_insert_of_sameComp hpm vtx S d₀ hsame]
        omega
      obtain ⟨p, hp_supp, hp_rev, hp_sum⟩ := exists_path_indicator hpm vtx S hsame
      let edge₀ : D → Bool := fun d ↦ decide (d = d₀ ∨ d = rev d₀)
      let p₀ : D → Bool := fun d ↦ bne (p d) (edge₀ d)
      have hp₀_d₀ : p₀ d₀ = true := by
        have hp0 : p d₀ = false := hp_supp d₀ hneS'
        simp [p₀, edge₀, hp0]
      have hp₀_e₀ : ∀ d, halfEdgeOf rev d = halfEdgeOf rev d₀ → p₀ d = true := fun d hd ↦ by
        have hp0 : p d = false := hp_supp d (hd.symm ▸ hneS')
        rcases (halfEdgeOf_eq_iff hpm d d₀).mp hd with rfl | rfl <;> simp [p₀, edge₀, hp0]
      have hp₀_supp : ∀ d, halfEdgeOf rev d ∉ S' → p₀ d = false := fun d hd ↦ by
        have hdS : halfEdgeOf rev d ∉ S := fun h ↦ hd (Finset.mem_insert_of_mem h)
        have hde : ¬ (d = d₀ ∨ d = rev d₀) := fun h ↦ hd (Finset.mem_insert.mpr
          (Or.inl ((halfEdgeOf_eq_iff hpm d d₀).mpr h)))
        dsimp only [p₀, edge₀]; rw [hp_supp d hdS, decide_eq_false hde]; rfl
      have hp₀_rev : ∀ d, p₀ (rev d) = p₀ d := fun d ↦ by
        have he : edge₀ (rev d) = edge₀ d := by
          dsimp only [edge₀]; apply decide_eq_decide.mpr
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (hinv d ▸ congrArg rev h1))
              (fun h2 ↦ Or.inl (rev.injective h2)),
            fun h ↦ h.elim (fun h1 ↦ Or.inr (congrArg rev h1))
              (fun h2 ↦ Or.inl ((congrArg rev h2).trans (hinv d₀)))⟩
        simp [p₀, hp_rev d, he]
      have hp₀_sum : ∀ (val : F2Vec k) (v : V),
          ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), (if p₀ d then val else 0) = 0 := by
        intro val v
        have hedge_sum : ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v),
            (if edge₀ d then val else 0) =
            (if v = vtx d₀ then val else 0) + (if v = vtx (rev d₀) then val else 0) := by
          have hpair : ∑ d ∈ ({d₀, rev d₀} : Finset D),
              (if vtx d = v then val else (0 : F2Vec k)) =
              (if v = vtx d₀ then val else 0) + (if v = vtx (rev d₀) then val else 0) := by
            rw [Finset.sum_pair (hne d₀).symm]
            by_cases h1 : v = vtx d₀ <;> by_cases h2 : v = vtx (rev d₀)
            · simp [← h1, ← h2]
            · simp [← h1, h2, Ne.symm h2]
            · simp [h1, Ne.symm h1, ← h2]
            · simp [h1, Ne.symm h1, h2, Ne.symm h2]
          have hset : Finset.univ.filter (fun d : D ↦ vtx d = v ∧ edge₀ d = true) =
              ({d₀, rev d₀} : Finset D).filter (fun d ↦ vtx d = v) := by
            ext d; simp [edge₀, and_comm]
          rw [← hpair, ← Finset.sum_filter, Finset.filter_filter, hset, Finset.sum_filter]
        simp_rw [p₀, ite_xor_f2Vec, Finset.sum_add_distrib, hp_sum, hedge_sum, f2Vec_add_self]
      let equiv : HalfFlowSpace k rev vtx S' ≃ F2Vec k × HalfFlowSpace k rev vtx S :=
        { toFun := fun f ↦
            (f.1 d₀, ⟨fun d ↦ f.1 d + (if p₀ d then f.1 d₀ else 0),
              ⟨fun d hd ↦ by
                dsimp only
                by_cases hde : halfEdgeOf rev d = halfEdgeOf rev d₀
                · have hfd : f.1 d = f.1 d₀ := by
                    rcases (halfEdgeOf_eq_iff hpm d d₀).mp hde with rfl | rfl
                    · rfl
                    · exact f.2.2.1 d₀
                  rw [hfd, hp₀_e₀ d hde, ite_eq_left_of_eq_true _ _ (eq_true rfl), f2Vec_add_self]
                · have hdS' : halfEdgeOf rev d ∉ S' := fun hm ↦
                    (Finset.mem_insert.mp hm).elim hde hd
                  rw [f.2.1 d hdS', hp₀_supp d hdS']; simp,
               fun d ↦ by dsimp only; rw [f.2.2.1 d, hp₀_rev d],
               fun v ↦ by
                 dsimp only
                 simp_rw [Finset.sum_add_distrib, f.2.2.2 v, hp₀_sum, add_zero]⟩⟩)
          invFun := fun ⟨val, g⟩ ↦
            ⟨fun d ↦ g.1 d + (if p₀ d then val else 0),
              ⟨fun d hd ↦ by
                dsimp only
                have hdS : halfEdgeOf rev d ∉ S := fun hm ↦ hd (Finset.mem_insert_of_mem hm)
                rw [g.2.1 d hdS, hp₀_supp d hd]; simp,
               fun d ↦ by dsimp only; rw [g.2.2.1 d, hp₀_rev d],
               fun v ↦ by
                 dsimp only
                 simp_rw [Finset.sum_add_distrib, g.2.2.2 v, hp₀_sum, add_zero]⟩⟩
          left_inv := fun f ↦ Subtype.ext <| funext fun d ↦ by
            dsimp only
            rw [add_assoc, f2Vec_add_self, add_zero]
          right_inv := fun ⟨val, g⟩ ↦ by
            have hg0 : g.1 d₀ = 0 := g.2.1 d₀ hneS'
            have hval : g.1 d₀ + (if p₀ d₀ then val else 0) = val := by
              rw [hg0, hp₀_d₀, zero_add]; rfl
            refine Prod.ext hval (Subtype.ext <| funext fun d ↦ ?_)
            dsimp only
            rw [hval, add_assoc, f2Vec_add_self, add_zero] }
      rw [Fintype.card_congr equiv, Fintype.card_prod, card_f2Vec, ih, hcr, pow_succ, mul_comm]
    · have hcr : halfCycleRank hpm vtx S' = halfCycleRank hpm vtx S := by
        dsimp only [halfCycleRank, S']
        rw [Finset.card_insert_of_notMem hneS']
        have hc := halfCompCount_insert_of_not_sameComp hpm vtx S d₀ hsame
        omega
      let C : Finset V := Finset.univ.filter (fun v ↦ SameHalfComp rev vtx S (vtx d₀) v)
      have huC : vtx d₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
      have hwC : vtx (rev d₀) ∉ C := fun hm ↦ hsame (Finset.mem_filter.mp hm).2
      have hvanish : ∀ f : HalfFlowSpace k rev vtx S', f.1 d₀ = 0 := fun f ↦ by
        have htot : ∑ v ∈ C, ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), f.1 d = 0 :=
          Finset.sum_eq_zero fun v _ ↦ f.2.2.2 v
        have hbi : ∑ v ∈ C, ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d = v), f.1 d =
            ∑ d ∈ Finset.univ.filter (fun d ↦ vtx d ∈ C), f.1 d := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext d; simp
          · intro v₁ _ v₂ _ hne
            exact Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦
              hne ((Finset.mem_filter.mp hd₁).2.symm.trans (Finset.mem_filter.mp hd₂).2)
        rw [hbi] at htot
        let Din := Finset.univ.filter (fun d : D ↦ vtx d ∈ C ∧ vtx (rev d) ∈ C)
        let Dout := Finset.univ.filter (fun d : D ↦ vtx d ∈ C ∧ vtx (rev d) ∉ C)
        have hsplit : Finset.univ.filter (fun d : D ↦ vtx d ∈ C) = Din ∪ Dout := by
          ext d; by_cases h : vtx (rev d) ∈ C <;> simp [Din, Dout, h]
        have hdisj : Disjoint Din Dout :=
          Finset.disjoint_left.mpr fun d h1 h2 ↦ (Finset.mem_filter.mp h2).2.2
            (Finset.mem_filter.mp h1).2.2
        have hin0 : ∑ d ∈ Din, f.1 d = 0 :=
          Finset.sum_involution (fun d _ ↦ rev d)
            (fun d _ ↦ by rw [f.2.2.1 d, f2Vec_add_self])
            (fun d _ _ ↦ hne d)
            (fun d hd ↦ by
              obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hd
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, (hinv d).symm ▸ h1⟩)
            (fun d _ ↦ hinv d)
        have hout : ∑ d ∈ Dout, f.1 d = f.1 d₀ := by
          have hd₀_out : d₀ ∈ Dout := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC, hwC⟩
          refine Finset.sum_eq_single d₀ (fun d hd hne_d ↦ ?_) (fun h ↦ (h hd₀_out).elim)
          obtain ⟨_, hd1, hd2⟩ := Finset.mem_filter.mp hd
          by_cases hdS' : halfEdgeOf rev d ∈ S'
          · rcases Finset.mem_insert.mp hdS' with heq | hdS
            · rcases (halfEdgeOf_eq_iff hpm d d₀).mp heq with rfl | rfl
              · exact (hne_d rfl).elim
              · exact (hwC hd1).elim
            · exfalso; exact hd2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hd1).2.trans (.single ⟨d, hdS, rfl, rfl⟩)⟩)
          · exact f.2.1 d hdS'
        rw [hsplit, Finset.sum_union hdisj, hin0, zero_add, hout] at htot
        exact htot
      let equiv : HalfFlowSpace k rev vtx S' ≃ HalfFlowSpace k rev vtx S :=
        { toFun := fun f ↦ ⟨f.1, ⟨fun d hd ↦ by
            by_cases hde : halfEdgeOf rev d = halfEdgeOf rev d₀
            · rcases (halfEdgeOf_eq_iff hpm d d₀).mp hde with rfl | rfl
              · exact hvanish f
              · exact (f.2.2.1 d₀).trans (hvanish f)
            · exact f.2.1 d fun hm ↦ (Finset.mem_insert.mp hm).elim hde hd,
            f.2.2.1, f.2.2.2⟩⟩
          invFun := fun g ↦ ⟨g.1,
            ⟨fun d hd ↦ g.2.1 d fun hm ↦ hd (Finset.mem_insert_of_mem hm),
             g.2.2.1, g.2.2.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr equiv, ih, hcr]

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (T : Finset α) :
    ∑ B ∈ T.powerset, (-1 : ℤ) ^ B.card = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_left.mpr fun B h1 h2 ↦ by
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp h2
        exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a C))),
      Finset.sum_image (fun B₁ h₁ B₂ h₂ heq ↦ by
        have ha₁ : a ∉ B₁ := fun h ↦ ha (Finset.mem_powerset.mp h₁ h)
        have ha₂ : a ∉ B₂ := fun h ↦ ha (Finset.mem_powerset.mp h₂ h)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun X ↦ X.erase a) heq)]
    have hneg : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
        - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hx h)), pow_succ]
      ring
    rw [hneg, add_neg_cancel, ite_eq_right_of_eq_false _ _ (eq_false (Finset.insert_ne_empty a s))]

/-- Subset-expansion nowhere-zero flow polynomial of a finite half-edge multigraph. -/
@[expose] noncomputable def halfNzFlowPoly {V D : Type} [Fintype V] [Fintype D] [DecidableEq D]
    {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev) (vtx : D → V) : Polynomial ℤ :=
  ∑ A ∈ (Finset.univ : Finset (HalfEdge rev)).powerset,
    (-1 : Polynomial ℤ) ^ ((Finset.univ \ A).card) *
      Polynomial.X ^ (halfCycleRank hpm vtx A)

theorem eval_two_pow_halfNzFlowPoly {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] {rev : Perm D} (hpm : TauCeti.IsPerfectMatching rev)
    (vtx : D → V) (k : ℕ) :
    (halfNzFlowPoly hpm vtx).eval ((2 : ℤ) ^ k) =
      (Fintype.card (HalfNzFlowSpace k rev vtx) : ℤ) := by
  classical
  let U : Finset (HalfEdge rev) := Finset.univ
  let supp : HalfFlowSpace k rev vtx U → Finset (HalfEdge rev) :=
    fun f ↦ U.filter fun e ↦ ∃ d : D, halfEdgeOf rev d = e ∧ f.1 d ≠ 0
  have hsub_iff : ∀ (f : HalfFlowSpace k rev vtx U) (A : Finset (HalfEdge rev)),
      supp f ⊆ A ↔ IsHalfSubFlow k rev vtx A f.1 := by
    intro f A
    refine ⟨fun hsub ↦ ⟨fun d hdA ↦ ?_, f.2.2.1, f.2.2.2⟩, fun hf e he ↦ ?_⟩
    · by_contra hne0
      exact hdA (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, hne0⟩))
    · obtain ⟨_, d, rfl, hne0⟩ := Finset.mem_filter.mp he
      by_contra hdA
      exact hne0 (hf.1 d hdA)
  have hcard_A : ∀ A : Finset (HalfEdge rev),
      (Fintype.card (HalfFlowSpace k rev vtx A) : ℤ) =
        ∑ f : HalfFlowSpace k rev vtx U, if supp f ⊆ A then (1 : ℤ) else 0 := by
    intro A
    rw [Finset.sum_boole, Nat.cast_inj, ← Fintype.card_subtype]
    let eqA : HalfFlowSpace k rev vtx A ≃ {f : HalfFlowSpace k rev vtx U // supp f ⊆ A} :=
      { toFun := fun g ↦ ⟨⟨g.1, ⟨fun _ h ↦ (h (Finset.mem_univ _)).elim, g.2.2.1, g.2.2.2⟩⟩,
          (hsub_iff _ A).mpr g.2⟩
        invFun := fun h ↦ ⟨h.1.1, (hsub_iff h.1 A).mp h.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr eqA
  dsimp only [halfNzFlowPoly]
  rw [Polynomial.eval_finsetSum]
  have hstep : ∀ A ∈ U.powerset,
      ((-1 : Polynomial ℤ) ^ ((U \ A).card) *
        Polynomial.X ^ (halfCycleRank hpm vtx A)).eval ((2 : ℤ) ^ k) =
      (-1 : ℤ) ^ ((U \ A).card) * (Fintype.card (HalfFlowSpace k rev vtx A) : ℤ) := by
    intro A _
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, card_halfFlowSpace k hpm vtx A]
    push_cast; rfl
  rw [Finset.sum_congr rfl hstep]
  simp_rw [hcard_A, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hf_sum : ∀ f : HalfFlowSpace k rev vtx U,
      (∑ A ∈ U.powerset, (-1 : ℤ) ^ ((U \ A).card) * (if supp f ⊆ A then 1 else 0)) =
      if supp f = U then 1 else 0 := by
    intro f
    let T := U \ supp f
    have hbij : ∑ A ∈ U.powerset.filter (fun A ↦ supp f ⊆ A), (-1 : ℤ) ^ ((U \ A).card) =
        ∑ B ∈ T.powerset, (-1 : ℤ) ^ B.card := by
      refine Finset.sum_bij (fun A _ ↦ U \ A)
        (fun A hA ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl U) (Finset.mem_filter.mp hA).2))
        (fun A₁ _ A₂ _ heq ↦ by
          ext e; constructor <;> intro he
          · by_contra hne2
            have hm : e ∈ U \ A₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hne2⟩
            rw [← heq] at hm; exact (Finset.mem_sdiff.mp hm).2 he
          · by_contra hne1
            have hm : e ∈ U \ A₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hne1⟩
            rw [heq] at hm; exact (Finset.mem_sdiff.mp hm).2 he)
        (fun B hB ↦ ⟨U \ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            fun e he ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heB ↦
              (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hB heB)).2 he⟩⟩,
          by ext e; simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]⟩)
        (fun _ _ ↦ by simp)
    have hmul : ∀ A : Finset (HalfEdge rev),
        (-1 : ℤ) ^ ((U \ A).card) * (if supp f ⊆ A then 1 else 0) =
        if supp f ⊆ A then (-1 : ℤ) ^ ((U \ A).card) else 0 := fun A ↦ by
      split_ifs <;> ring
    simp_rw [hmul, Finset.sum_ite, Finset.sum_const_zero, add_zero, hbij, sum_powerset_neg_one_pow]
    have hT_empty : T = ∅ ↔ supp f = U := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h ↦ le_antisymm (Finset.subset_univ _) h,
        fun h ↦ h ▸ Finset.Subset.refl U⟩
    by_cases hTU : T = ∅ <;> simp [hTU, hT_empty.mp, hT_empty.not.mp]
  rw [Fintype.sum_congr _ _ hf_sum, Finset.sum_boole, Nat.cast_inj, ← Fintype.card_subtype]
  have hnz_iff : ∀ f : HalfFlowSpace k rev vtx U, supp f = U ↔ ∀ d : D, f.1 d ≠ 0 := by
    intro f
    refine ⟨fun hU d ↦ ?_, fun hnz ↦ le_antisymm (Finset.subset_univ _) fun e _ ↦ ?_⟩
    · have hm : halfEdgeOf rev d ∈ supp f := hU ▸ Finset.mem_univ _
      obtain ⟨_, d', hd', hne0⟩ := Finset.mem_filter.mp hm
      rcases (halfEdgeOf_eq_iff hpm d d').mp hd'.symm with rfl | rfl
      · exact hne0
      · rwa [f.2.2.1 d']
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, rfl, hnz d⟩
  let eqNz : HalfNzFlowSpace k rev vtx ≃ {f : HalfFlowSpace k rev vtx U // supp f = U} :=
    { toFun := fun g ↦ ⟨⟨fun d ↦ (g.1 d).1, ⟨fun _ h ↦ (h (Finset.mem_univ _)).elim,
          fun d ↦ congrArg Subtype.val (g.2.1 d), g.2.2⟩⟩,
        (hnz_iff _).mpr fun d ↦ (g.1 d).2⟩
      invFun := fun h ↦
        let hnz := (hnz_iff h.1).mp h.2
        ⟨fun d ↦ ⟨h.1.1 d, hnz d⟩, ⟨fun d ↦ Subtype.ext (h.1.2.2.1 d), h.1.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr eqNz).symm

/-! ### 4. Boundary-Glued Flow Polynomials on `PreDiagram` -/

/-- Vertex type obtained by gluing the `2 * n` boundary darts of `G` according to the blocks of a
singleton-free noncrossing partition `σ`. -/
abbrev GluedVertex {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n)) (G : PreDiagram n) :
    Type :=
  {q : Finset (Fin (2 * n)) // q ∈ σ.1.1.parts} ⊕ G.ActiveInnerVertex

/-- Incidence map sending each dart of `G` to its vertex in `GluedVertex σ G`. -/
@[expose] def gluedVtx {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n)) (G : PreDiagram n) :
    Fin (2 * n) ⊕ G.D → GluedVertex σ G
  | Sum.inl j => Sum.inl ⟨σ.1.1.part j, σ.1.1.part_mem.mpr (Finset.mem_univ j)⟩
  | Sum.inr d => Sum.inr (Quotient.mk (Perm.SameCycle.setoid G.rot) d)

/-- Boundary-contracted flow polynomial of `G` against `σ`, weighted by `(X - 1)^|G.circles|`. -/
@[expose] noncomputable def flowPoly {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n))
    (G : PreDiagram n) : Polynomial ℤ :=
  (Polynomial.X - 1) ^ (Fintype.card G.circles) *
    halfNzFlowPoly G.isPerfectMatching_edgeRev (gluedVtx σ G)

theorem eval_two_pow_flowPoly {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n))
    (G : PreDiagram n) (k : ℕ) :
    (flowPoly σ G).eval ((2 : ℤ) ^ k) =
      ((2 : ℤ) ^ k - 1) ^ (Fintype.card G.circles) *
        (Fintype.card (HalfNzFlowSpace k G.edgeRev (gluedVtx σ G)) : ℤ) := by
  rw [flowPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, eval_two_pow_halfNzFlowPoly]

private lemma semiconj_zpow {α β : Type*} {f : α → β} {σ : Perm α} {τ : Perm β}
    (hf : ∀ x, f (σ x) = τ (f x)) (m : ℤ) (x : α) : f ((σ ^ m) x) = (τ ^ m) (f x) := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
      Perm.mul_apply, Perm.mul_apply, hf, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-m : ℤ) (-1), zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply]
    exact τ.injective (by simpa [← hf] using ih)

theorem flowPoly_eq_of_iso {n : ℕ} (σ : SingletonFreeNoncrossingPartition (2 * n))
    {G₁ G₂ : PreDiagram n} (e : G₁.Iso G₂) :
    flowPoly σ G₁ = flowPoly σ G₂ := by
  apply poly_eq_of_eval_two_pow_eq; intro k
  rw [eval_two_pow_flowPoly, eval_two_pow_flowPoly, Fintype.card_congr e.circleEquiv]
  congr 2
  let φ := (Equiv.refl (Fin (2 * n))).sumCongr e.dartEquiv
  have hrot_symm : ∀ z, e.dartEquiv.symm (G₂.rot z) = G₁.rot (e.dartEquiv.symm z) :=
    fun z ↦ e.dartEquiv.injective (by simp [e.map_rot])
  let aEq : G₁.ActiveInnerVertex ≃ G₂.ActiveInnerVertex :=
    { toFun := Quotient.map e.dartEquiv fun x y ⟨m, hm⟩ ↦ ⟨m,
        (semiconj_zpow e.map_rot m x).symm.trans (congrArg e.dartEquiv hm)⟩
      invFun := Quotient.map e.dartEquiv.symm fun x y ⟨m, hm⟩ ↦ ⟨m,
        (semiconj_zpow hrot_symm m x).symm.trans (congrArg e.dartEquiv.symm hm)⟩
      left_inv := Quotient.ind fun x ↦ congrArg _ (e.dartEquiv.symm_apply_apply x)
      right_inv := Quotient.ind fun x ↦ congrArg _ (e.dartEquiv.apply_symm_apply x) }
  let ψ : GluedVertex σ G₁ ≃ GluedVertex σ G₂ := (Equiv.refl _).sumCongr aEq
  have hvtx : ∀ z : Fin (2 * n) ⊕ G₁.D, gluedVtx σ G₂ (φ z) = ψ (gluedVtx σ G₁ z) := by
    rintro (j | d) <;> rfl
  exact Fintype.card_congr
    { toFun := fun f ↦ ⟨fun y ↦ f.1 (φ.symm y),
        ⟨fun y ↦ by
          have h : φ (G₁.edgeRev (φ.symm y)) = G₂.edgeRev (φ (φ.symm y)) :=
            e.map_edgeRev (φ.symm y)
          rw [φ.apply_symm_apply] at h
          dsimp only
          rw [← h, φ.symm_apply_apply, f.2.1],
         fun v ↦ by
          have hbij : (∑ y : Fin (2 * n) ⊕ G₂.D,
              if gluedVtx σ G₂ y = v then (f.1 (φ.symm y)).1 else 0) =
              ∑ z : Fin (2 * n) ⊕ G₁.D,
                if gluedVtx σ G₁ z = ψ.symm v then (f.1 z).1 else 0 :=
            Fintype.sum_equiv φ.symm _ _ fun y ↦ by
              by_cases hy : gluedVtx σ G₂ y = v
              · have hz : gluedVtx σ G₁ (φ.symm y) = ψ.symm v :=
                  ψ.injective (by rw [← hvtx, φ.apply_symm_apply, hy, ψ.apply_symm_apply])
                rw [ite_eq_left_of_eq_true _ _ (eq_true hy),
                  ite_eq_left_of_eq_true _ _ (eq_true hz)]
              · have hz : gluedVtx σ G₁ (φ.symm y) ≠ ψ.symm v := fun h ↦
                  hy (by rw [← φ.apply_symm_apply y, hvtx, h, ψ.apply_symm_apply])
                rw [ite_eq_right_of_eq_false _ _ (eq_false hy),
                  ite_eq_right_of_eq_false _ _ (eq_false hz)]
          rw [Finset.sum_filter]
          exact hbij.trans (by rw [← Finset.sum_filter]; exact f.2.2 (ψ.symm v))⟩⟩
      invFun := fun g ↦ ⟨fun z ↦ g.1 (φ z),
        ⟨fun z ↦ by
          have h : φ (G₁.edgeRev z) = G₂.edgeRev (φ z) := e.map_edgeRev z
          dsimp only
          rw [h, g.2.1],
         fun v ↦ by
          have hbij : (∑ z : Fin (2 * n) ⊕ G₁.D,
              if gluedVtx σ G₁ z = v then (g.1 (φ z)).1 else 0) =
              ∑ y : Fin (2 * n) ⊕ G₂.D,
                if gluedVtx σ G₂ y = ψ v then (g.1 y).1 else 0 :=
            Fintype.sum_equiv φ _ _ fun z ↦ by
              by_cases hz : gluedVtx σ G₁ z = v
              · have hy : gluedVtx σ G₂ (φ z) = ψ v := by rw [hvtx, hz]
                rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
                  ite_eq_left_of_eq_true _ _ (eq_true hy)]
              · have hy : gluedVtx σ G₂ (φ z) ≠ ψ v := fun h ↦
                  hz (ψ.injective (by rw [← hvtx, h]))
                rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
                  ite_eq_right_of_eq_false _ _ (eq_false hy)]
          rw [Finset.sum_filter]
          exact hbij.trans (by rw [← Finset.sum_filter]; exact g.2.2 (ψ v))⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun z ↦ congrArg f.1 (φ.symm_apply_apply z)
      right_inv := fun g ↦ Subtype.ext <| funext fun y ↦ congrArg g.1 (φ.apply_symm_apply y) }

/-! ### 5. Degree Bounds and Monicity on `betaPreDiagram` -/

private theorem biUnion_parts_eq_univ {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) :
    P.parts.biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), P.mem_part (Finset.mem_univ x)⟩

private theorem card_parts_two_mul_le {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    2 * π.1.1.parts.card ≤ 2 * n := by
  have hsum : ∑ p ∈ π.1.1.parts, p.card = 2 * n := by
    have h := Finset.card_biUnion (s := π.1.1.parts) (t := id)
      (fun a ha b hb hne ↦ π.1.1.disjoint ha hb hne)
    rw [biUnion_parts_eq_univ π.1.1, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  calc 2 * π.1.1.parts.card
      = ∑ _p ∈ π.1.1.parts, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ π.1.1.parts, p.card := Finset.sum_le_sum fun p hp ↦ π.two_le_card hp
    _ = 2 * n := hsum

private theorem card_halfEdge_beta_identity {n : ℕ}
    (π σ : SingletonFreeNoncrossingPartition (2 * n)) :
    Fintype.card (HalfEdge (betaPreDiagram π).edgeRev) +
      π.1.1.parts.card + σ.1.1.parts.card =
    2 * n + Fintype.card (GluedVertex σ (betaPreDiagram π)) := by
  let P := π.1.1
  let P3 := P.parts.filter (fun p ↦ 3 ≤ p.card)
  have hD_card : Fintype.card (betaPreDiagram π).D = ∑ p ∈ P3, p.card := by
    have hbi : (Finset.univ : Finset (Fin (2 * n))).filter (fun k ↦ 3 ≤ (P.part k).card) =
        P3.biUnion id := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P3, id_eq]
      exact ⟨fun hk ↦ ⟨P.part k, ⟨P.part_mem.mpr (Finset.mem_univ k), hk⟩,
          P.mem_part (Finset.mem_univ k)⟩,
        fun ⟨p, ⟨hp, hp3⟩, hkp⟩ ↦ by rwa [P.part_eq_of_mem hp hkp]⟩
    have hc := Finset.card_biUnion (s := P3) (t := id)
      (fun a ha b hb hne ↦ P.disjoint (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne)
    rw [← hbi] at hc
    exact (Fintype.card_subtype (fun k : Fin (2 * n) ↦ 3 ≤ (P.part k).card)).trans hc
  have hact_card : Fintype.card (betaPreDiagram π).ActiveInnerVertex = P3.card := by
    let φ : (betaPreDiagram π).ActiveInnerVertex → {p // p ∈ P3} :=
      Quotient.lift
        (fun d : {k : Fin (2 * n) // 3 ≤ (P.part k).card} ↦
          ⟨P.part d.1, Finset.mem_filter.mpr ⟨P.part_mem.mpr (Finset.mem_univ d.1), d.2⟩⟩)
        (fun d₁ d₂ hsc ↦ Subtype.ext <|
          (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ d₁.1))
            ((sameCycle_betaPreDiagram_iff π d₁ d₂).mp hsc)).symm)
    have hbij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ h
        induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        apply Quotient.sound
        have hp_eq : P.part d₁.1 = P.part d₂.1 := congrArg Subtype.val h
        exact (sameCycle_betaPreDiagram_iff π d₁ d₂).mpr
          (hp_eq ▸ P.mem_part (Finset.mem_univ d₂.1))
      · rintro ⟨p, hp⟩
        obtain ⟨hp_mem, hp3⟩ := Finset.mem_filter.mp hp
        obtain ⟨k, hk⟩ :=
          Finset.Nonempty.exists_mem (Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hp3))
        have hpk : P.part k = p := P.part_eq_of_mem hp_mem hk
        exact ⟨Quotient.mk _ ⟨k, hpk ▸ hp3⟩, Subtype.ext hpk⟩
    exact (Fintype.card_congr (Equiv.ofBijective φ hbij)).trans (Fintype.card_coe P3)
  let P2 := P.parts.filter (fun p ↦ ¬ 3 ≤ p.card)
  have hp_union : P.parts = P3 ∪ P2 := by
    ext p
    by_cases h : 3 ≤ p.card <;>
      simp only [Finset.mem_union, Finset.mem_filter, P3, P2, h, not_true_eq_false,
        not_false_eq_true, and_false, and_true, or_false, false_or]
  have hp_disj : Disjoint P3 P2 :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hP2_sum : ∑ p ∈ P2, p.card = 2 * P2.card := by
    have h2 : ∀ p ∈ P2, p.card = 2 := fun p hp ↦ by
      obtain ⟨hpm, hn3⟩ := Finset.mem_filter.mp hp
      have hge2 := π.two_le_card hpm; omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have htot_sum : ∑ p ∈ P3, p.card + 2 * P2.card = 2 * n := by
    rw [← hP2_sum, ← Finset.sum_union hp_disj, ← hp_union]
    have h := Finset.card_biUnion (s := P.parts) (t := id)
      (fun a ha b hb hne ↦ P.disjoint ha hb hne)
    rw [biUnion_parts_eq_univ P, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hp_cards : P.parts.card = P3.card + P2.card := by
    rw [hp_union, Finset.card_union_of_disjoint hp_disj]
  have h2E := two_mul_card_halfEdge (betaPreDiagram π).isPerfectMatching_edgeRev
  rw [Fintype.card_sum, Fintype.card_fin, hD_card] at h2E
  have hV : Fintype.card (GluedVertex σ (betaPreDiagram π)) = σ.1.1.parts.card + P3.card := by
    dsimp only [GluedVertex]
    rw [Fintype.card_sum, Fintype.card_coe, hact_card]
  dsimp only [P] at *
  omega

private theorem beta_sameHalfComp_of_mem_same_part {n : ℕ}
    (π σ : SingletonFreeNoncrossingPartition (2 * n)) {k₁ k₂ : Fin (2 * n)}
    (hpart : π.1.1.part k₁ = π.1.1.part k₂) :
    SameHalfComp (betaPreDiagram π).edgeRev (gluedVtx σ (betaPreDiagram π)) Finset.univ
      (gluedVtx σ (betaPreDiagram π) (Sum.inl k₁))
      (gluedVtx σ (betaPreDiagram π) (Sum.inl k₂)) := by
  let P := π.1.1
  let Gπ := betaPreDiagram π
  by_cases hk12 : k₁ = k₂
  · rw [hk12]
  · by_cases hk3 : 3 ≤ (P.part k₁).card
    · let d₁ : {k : Fin (2 * n) // 3 ≤ (P.part k).card} := ⟨k₁, hk3⟩
      let d₂ : {k : Fin (2 * n) // 3 ≤ (P.part k).card} := ⟨k₂, hpart ▸ hk3⟩
      have hsc : Gπ.rot.SameCycle d₁ d₂ :=
        (sameCycle_betaPreDiagram_iff π d₁ d₂).mpr
          (hpart ▸ P.mem_part (Finset.mem_univ k₂))
      have hv_eq : gluedVtx σ Gπ (Sum.inr d₁) = gluedVtx σ Gπ (Sum.inr d₂) :=
        congrArg Sum.inr (Quotient.sound hsc)
      have hrev₁ : Gπ.edgeRev (Sum.inl k₁) = Sum.inr d₁ := by
        change betaEdgeRevFun π (Sum.inl k₁) = Sum.inr d₁
        exact dite_eq_left_of_eq_true (eq_true hk3)
      have hrev₂ : Gπ.edgeRev (Sum.inr d₂) = Sum.inl k₂ := rfl
      exact (Relation.ReflTransGen.single
          ⟨Sum.inl k₁, Finset.mem_univ _, rfl, by rw [hrev₁]; rfl⟩).trans
        (Relation.ReflTransGen.single
          ⟨Sum.inr d₂, Finset.mem_univ _, hv_eq.symm, by rw [hrev₂]⟩)
    · have hge2 := π.two_le_card (P.part_mem.mpr (Finset.mem_univ k₁))
      have hcard2 : (P.part k₁).card = 2 := by omega
      have hmem2 : k₂ ∈ P.part k₁ := hpart ▸ P.mem_part (Finset.mem_univ k₂)
      obtain ⟨u₁, u₂, _, hpair⟩ := Finset.card_eq_two.mp hcard2
      have hk₁_mem : k₁ ∈ P.part k₁ := P.mem_part (Finset.mem_univ k₁)
      have hfp_mem : P.formPerm k₁ ∈ P.part k₁ := by
        rw [← P.part_formPerm_apply k₁]; exact P.mem_part (Finset.mem_univ _)
      have hfp_ne : P.formPerm k₁ ≠ k₁ := fun h ↦ by
        have hle := P.formPerm_apply_eq_self_iff.mp h; omega
      have hfp_eq : P.formPerm k₁ = k₂ := by
        rw [hpair] at hk₁_mem hmem2 hfp_mem
        rcases Finset.mem_insert.mp hk₁_mem with rfl | hk₁'
        · rcases Finset.mem_insert.mp hmem2 with rfl | hk₂'
          · exact (hk12 rfl).elim
          · obtain rfl := Finset.mem_singleton.mp hk₂'
            rcases Finset.mem_insert.mp hfp_mem with h1 | h2
            · exact (hfp_ne h1).elim
            · exact Finset.mem_singleton.mp h2
        · obtain rfl := Finset.mem_singleton.mp hk₁'
          rcases Finset.mem_insert.mp hmem2 with rfl | hk₂'
          · rcases Finset.mem_insert.mp hfp_mem with h1 | h2
            · exact h1
            · exact (hfp_ne (Finset.mem_singleton.mp h2)).elim
          · exact (hk12 (Finset.mem_singleton.mp hk₂').symm).elim
      have hrev : Gπ.edgeRev (Sum.inl k₁) = Sum.inl k₂ := by
        change betaEdgeRevFun π (Sum.inl k₁) = Sum.inl k₂
        rw [← hfp_eq]; exact dite_eq_right_of_eq_false (eq_false hk3)
      exact Relation.ReflTransGen.single ⟨Sum.inl k₁, Finset.mem_univ _, rfl, by rw [hrev]⟩

private theorem halfCompCount_beta_le_and_iff {n : ℕ}
    (π σ : SingletonFreeNoncrossingPartition (2 * n)) :
    halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
        (gluedVtx σ (betaPreDiagram π)) Finset.univ ≤ π.1.1.parts.card ∧
      (halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
          (gluedVtx σ (betaPreDiagram π)) Finset.univ = π.1.1.parts.card →
        σ.1.1 ≤ π.1.1) := by
  classical
  let Gπ := betaPreDiagram π
  let hpm := Gπ.isPerfectMatching_edgeRev
  let vtx := gluedVtx σ Gπ
  let f : {p // p ∈ π.1.1.parts} → HalfComp hpm vtx Finset.univ := fun p ↦
    let k := (π.1.1.nonempty_of_mem_parts p.2).choose
    Quotient.mk _ (vtx (Sum.inl k))
  have hf_spec : ∀ (p : {p // p ∈ π.1.1.parts}) (k : Fin (2 * n)), k ∈ p.1 →
      f p = Quotient.mk _ (vtx (Sum.inl k)) := fun p k hkp ↦ by
    let k₀ := (π.1.1.nonempty_of_mem_parts p.2).choose
    have hk₀ : k₀ ∈ p.1 := (π.1.1.nonempty_of_mem_parts p.2).choose_spec
    have hpart : π.1.1.part k₀ = π.1.1.part k :=
      (π.1.1.part_eq_of_mem p.2 hk₀).trans (π.1.1.part_eq_of_mem p.2 hkp).symm
    exact Quotient.sound (beta_sameHalfComp_of_mem_same_part π σ hpart)
  have hsurj : Function.Surjective f := by
    refine Quotient.ind fun v ↦ ?_
    rcases v with ⟨q, hq⟩ | v_in
    · obtain ⟨k, hkq⟩ := σ.1.1.nonempty_of_mem_parts hq
      have hqk : σ.1.1.part k = q := σ.1.1.part_eq_of_mem hq hkq
      refine ⟨⟨π.1.1.part k, π.1.1.part_mem.mpr (Finset.mem_univ k)⟩, ?_⟩
      rw [hf_spec _ k (π.1.1.mem_part (Finset.mem_univ k))]
      exact congrArg (Quotient.mk _ ∘ Sum.inl) (Subtype.ext hqk)
    · induction v_in using Quotient.inductionOn with | _ d =>
      let d' : {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card} := d
      refine ⟨⟨π.1.1.part d'.1, π.1.1.part_mem.mpr (Finset.mem_univ d'.1)⟩, ?_⟩
      rw [hf_spec _ d'.1 (π.1.1.mem_part (Finset.mem_univ d'.1))]
      exact (Quotient.sound
        (Relation.ReflTransGen.single ⟨Sum.inr d', Finset.mem_univ _, rfl, rfl⟩)).symm
  have hle : halfCompCount hpm vtx Finset.univ ≤ π.1.1.parts.card := by
    rw [← Fintype.card_coe π.1.1.parts]
    exact Fintype.card_le_of_surjective f hsurj
  refine ⟨hle, fun heq q hq ↦ ?_⟩
  have hcard_eq : Fintype.card {p // p ∈ π.1.1.parts} =
      Fintype.card (HalfComp hpm vtx Finset.univ) :=
    (Fintype.card_coe _).trans heq.symm
  have hinj : Function.Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩ |>.1
  obtain ⟨k₀, hk₀⟩ := σ.1.1.nonempty_of_mem_parts hq
  refine ⟨π.1.1.part k₀, π.1.1.part_mem.mpr (Finset.mem_univ k₀), fun k hk ↦ ?_⟩
  have hqk : σ.1.1.part k = σ.1.1.part k₀ :=
    (σ.1.1.part_eq_of_mem hq hk).trans (σ.1.1.part_eq_of_mem hq hk₀).symm
  have hv_eq : vtx (Sum.inl k) = vtx (Sum.inl k₀) :=
    congrArg Sum.inl (Subtype.ext hqk)
  have hf_eq : f ⟨π.1.1.part k, π.1.1.part_mem.mpr (Finset.mem_univ k)⟩ =
      f ⟨π.1.1.part k₀, π.1.1.part_mem.mpr (Finset.mem_univ k₀)⟩ := by
    rw [hf_spec _ k (π.1.1.mem_part (Finset.mem_univ k)),
      hf_spec _ k₀ (π.1.1.mem_part (Finset.mem_univ k₀)), hv_eq]
  have hp_eq : π.1.1.part k = π.1.1.part k₀ := congrArg Subtype.val (hinj hf_eq)
  exact hp_eq ▸ π.1.1.mem_part (Finset.mem_univ k)

private theorem halfCompCount_beta_self {n : ℕ}
    (π : SingletonFreeNoncrossingPartition (2 * n)) :
    halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
      (gluedVtx π (betaPreDiagram π)) Finset.univ = π.1.1.parts.card := by
  let Gπ := betaPreDiagram π
  let hpm := Gπ.isPerfectMatching_edgeRev
  let vtx := gluedVtx π Gπ
  let blockOf : GluedVertex π Gπ → {p // p ∈ π.1.1.parts} := fun
    | Sum.inl q => q
    | Sum.inr v_in =>
      Quotient.lift
        (fun d : {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card} ↦
          ⟨π.1.1.part d.1, π.1.1.part_mem.mpr (Finset.mem_univ d.1)⟩)
        (fun d₁ d₂ hsc ↦ Subtype.ext <|
          (π.1.1.part_eq_of_mem (π.1.1.part_mem.mpr (Finset.mem_univ d₁.1))
            ((sameCycle_betaPreDiagram_iff π d₁ d₂).mp hsc)).symm)
        v_in
  have hinv_edge : ∀ d : Fin (2 * n) ⊕ Gπ.D, blockOf (vtx d) = blockOf (vtx (Gπ.edgeRev d)) := by
    rintro (k | d)
    · by_cases hk3 : 3 ≤ (π.1.1.part k).card
      · have hrev : Gπ.edgeRev (Sum.inl k) = Sum.inr ⟨k, hk3⟩ := by
          change betaEdgeRevFun π (Sum.inl k) = Sum.inr ⟨k, hk3⟩
          exact dite_eq_left_of_eq_true (eq_true hk3)
        rw [hrev]; rfl
      · have hrev : Gπ.edgeRev (Sum.inl k) = Sum.inl (π.1.1.formPerm k) := by
          change betaEdgeRevFun π (Sum.inl k) = Sum.inl (π.1.1.formPerm k)
          exact dite_eq_right_of_eq_false (eq_false hk3)
        rw [hrev]; exact Subtype.ext (π.1.1.part_formPerm_apply k).symm
    · rfl
  have hinv_comp : ∀ u w : GluedVertex π Gπ,
      SameHalfComp Gπ.edgeRev vtx Finset.univ u w → blockOf u = blockOf w := by
    intro u w h
    induction h with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨d, _, rfl, rfl⟩ := hadj
      exact ih.trans (hinv_edge d)
  let proj : HalfComp hpm vtx Finset.univ → {p // p ∈ π.1.1.parts} :=
    Quotient.lift blockOf fun u w h ↦ hinv_comp u w h
  have hsurj : Function.Surjective proj := fun p ↦ ⟨Quotient.mk _ (Sum.inl p), rfl⟩
  have hge : π.1.1.parts.card ≤ halfCompCount hpm vtx Finset.univ := by
    rw [← Fintype.card_coe π.1.1.parts]
    exact Fintype.card_le_of_surjective proj hsurj
  exact le_antisymm (halfCompCount_beta_le_and_iff π π).1 hge

private theorem natDegree_flowPoly_beta_le {n : ℕ}
    (π σ : SingletonFreeNoncrossingPartition (2 * n)) :
    (flowPoly σ (betaPreDiagram π)).natDegree + π.1.1.parts.card + σ.1.1.parts.card ≤
      2 * n + halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
        (gluedVtx σ (betaPreDiagram π)) Finset.univ := by
  let Gπ := betaPreDiagram π
  let hpm := Gπ.isPerfectMatching_edgeRev
  let vtx := gluedVtx σ Gπ
  have hcir0 : Fintype.card Gπ.circles = 0 := @Fintype.card_eq_zero _ _ ⟨PEmpty.elim⟩
  have hfp : flowPoly σ Gπ = halfNzFlowPoly hpm vtx := by
    rw [flowPoly, hcir0, pow_zero, one_mul]
  have hid := card_halfEdge_beta_identity π σ
  have hcr_univ : halfCycleRank hpm vtx Finset.univ + π.1.1.parts.card + σ.1.1.parts.card =
      2 * n + halfCompCount hpm vtx Finset.univ := by
    have hle := card_le_card_add_halfCompCount hpm vtx Finset.univ
    dsimp only [halfCycleRank]
    rw [Finset.card_univ] at hle ⊢
    dsimp only [Gπ, hpm, vtx] at *
    omega
  suffices hdeg : (halfNzFlowPoly hpm vtx).natDegree ≤ halfCycleRank hpm vtx Finset.univ by
    rw [hfp]
    dsimp only [Gπ, hpm, vtx] at *
    omega
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun A _ ↦ ?_
  have hmono := halfCycleRank_mono hpm vtx (Finset.subset_univ A)
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hneg : ((-1 : Polynomial ℤ) ^ ((Finset.univ \ A).card)).natDegree = 0 := by
    have hc : (-1 : Polynomial ℤ) ^ ((Finset.univ \ A).card) =
        Polynomial.C ((-1 : ℤ) ^ ((Finset.univ \ A).card)) := by simp
    rw [hc, Polynomial.natDegree_C]
  rw [hneg, zero_add, Polynomial.natDegree_X_pow]
  exact hmono

private lemma exists_mem_ne_of_one_lt_card {α : Type*} {s : Finset α} (hs : 1 < s.card) (a : α) :
    ∃ b ∈ s, b ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
  by_cases hxa : x = a
  · exact ⟨y, hy, fun hya ↦ hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hx, hxa⟩

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- For every `π ∈ P_{2n}`, the diagonal entry `flowPoly π (betaPreDiagram π)` is monic of degree
`2 * n - π.1.1.parts.card`. -/
theorem monic_flowPoly_beta_self {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    (flowPoly π (betaPreDiagram π)).Monic ∧
      (flowPoly π (betaPreDiagram π)).natDegree = 2 * n - π.1.1.parts.card := by
  classical
  let Gπ := betaPreDiagram π
  let hpm := Gπ.isPerfectMatching_edgeRev
  let vtx := gluedVtx π Gπ
  have hcir0 : Fintype.card Gπ.circles = 0 := @Fintype.card_eq_zero _ _ ⟨PEmpty.elim⟩
  have hfp : flowPoly π Gπ = halfNzFlowPoly hpm vtx := by
    rw [flowPoly, hcir0, pow_zero, one_mul]
  have hcc_self := halfCompCount_beta_self π
  have h2le := card_parts_two_mul_le π
  have hid := card_halfEdge_beta_identity π π
  have hcr_univ : halfCycleRank hpm vtx Finset.univ = 2 * n - π.1.1.parts.card := by
    dsimp only [halfCycleRank]
    rw [Finset.card_univ, hcc_self]
    dsimp only [Gπ, hpm, vtx] at *
    omega
  have hnobridge : ∀ e : HalfEdge Gπ.edgeRev,
      halfCycleRank hpm vtx (Finset.univ.erase e) < 2 * n - π.1.1.parts.card := by
    intro e
    obtain ⟨d₀, rfl⟩ := Quotient.exists_rep e
    let S₀ := (Finset.univ : Finset (HalfEdge Gπ.edgeRev)).erase (halfEdgeOf Gπ.edgeRev d₀)
    have hsame : SameHalfComp Gπ.edgeRev vtx S₀ (vtx d₀) (vtx (Gπ.edgeRev d₀)) := by
      rcases d₀ with k | d
      · by_cases hk3 : 3 ≤ (π.1.1.part k).card
        · have hrev : Gπ.edgeRev (Sum.inl k) = Sum.inr ⟨k, hk3⟩ := by
            change betaEdgeRevFun π (Sum.inl k) = Sum.inr ⟨k, hk3⟩
            exact dite_eq_left_of_eq_true (eq_true hk3)
          rw [hrev]
          obtain ⟨k', hk'_mem, hk'_ne⟩ :=
            exists_mem_ne_of_one_lt_card (s := π.1.1.part k) (by omega) k
          have hk'_part : π.1.1.part k' = π.1.1.part k :=
            π.1.1.part_eq_of_mem (π.1.1.part_mem.mpr (Finset.mem_univ k)) hk'_mem
          let d' : {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card} := ⟨k', hk'_part.symm ▸ hk3⟩
          have hne_edge : halfEdgeOf Gπ.edgeRev (Sum.inl k') ≠
              halfEdgeOf Gπ.edgeRev (Sum.inl k) := fun heq ↦ by
            rcases (halfEdgeOf_eq_iff hpm (Sum.inl k') (Sum.inl k)).mp heq with h1 | h2
            · exact hk'_ne (Sum.inl.inj h1)
            · rw [hrev] at h2; cases h2
          have hmS₀ : halfEdgeOf Gπ.edgeRev (Sum.inl k') ∈ S₀ :=
            Finset.mem_erase.mpr ⟨hne_edge, Finset.mem_univ _⟩
          have hrev' : Gπ.edgeRev (Sum.inl k') = Sum.inr d' := by
            change betaEdgeRevFun π (Sum.inl k') = Sum.inr d'
            exact dite_eq_left_of_eq_true (eq_true (hk'_part.symm ▸ hk3))
          have hv1 : vtx (Sum.inl k') = vtx (Sum.inl k) :=
            congrArg Sum.inl (Subtype.ext hk'_part)
          have hv2 : vtx (Sum.inr d') = vtx (Sum.inr ⟨k, hk3⟩) :=
            congrArg Sum.inr (Quotient.sound
              ((sameCycle_betaPreDiagram_iff π d' ⟨k, hk3⟩).mpr
                (hk'_part ▸ π.1.1.mem_part (Finset.mem_univ k))))
          exact Relation.ReflTransGen.single ⟨Sum.inl k', hmS₀, hv1, hrev'.symm ▸ hv2⟩
        · have hrev : Gπ.edgeRev (Sum.inl k) = Sum.inl (π.1.1.formPerm k) := by
            change betaEdgeRevFun π (Sum.inl k) = Sum.inl (π.1.1.formPerm k)
            exact dite_eq_right_of_eq_false (eq_false hk3)
          rw [hrev]
          have hv_eq : vtx (Sum.inl k) = vtx (Sum.inl (π.1.1.formPerm k)) :=
            congrArg Sum.inl (Subtype.ext (π.1.1.part_formPerm_apply k).symm)
          rw [← hv_eq]
      · let d₀' : {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card} := d
        obtain ⟨k', hk'_mem, hk'_ne⟩ :=
          exists_mem_ne_of_one_lt_card (s := π.1.1.part d₀'.1) (by have := d₀'.2; omega) d₀'.1
        have hk'_part : π.1.1.part k' = π.1.1.part d₀'.1 :=
          π.1.1.part_eq_of_mem (π.1.1.part_mem.mpr (Finset.mem_univ d₀'.1)) hk'_mem
        let d' : {k : Fin (2 * n) // 3 ≤ (π.1.1.part k).card} := ⟨k', hk'_part.symm ▸ d₀'.2⟩
        have hne_edge : halfEdgeOf Gπ.edgeRev (Sum.inr d') ≠
            halfEdgeOf Gπ.edgeRev (Sum.inr d₀') := fun heq ↦ by
          rcases (halfEdgeOf_eq_iff hpm (Sum.inr d') (Sum.inr d₀')).mp heq with h1 | h2
          · exact hk'_ne (congrArg Subtype.val (Sum.inr.inj h1))
          · cases h2
        have hmS₀ : halfEdgeOf Gπ.edgeRev (Sum.inr d') ∈ S₀ :=
          Finset.mem_erase.mpr ⟨hne_edge, Finset.mem_univ _⟩
        have hv1 : vtx (Sum.inr d') = vtx (Sum.inr d₀') :=
          congrArg Sum.inr (Quotient.sound
            ((sameCycle_betaPreDiagram_iff π d' d₀').mpr
              (hk'_part ▸ π.1.1.mem_part (Finset.mem_univ d₀'.1))))
        have hv2 : vtx (Gπ.edgeRev (Sum.inr d')) = vtx (Gπ.edgeRev (Sum.inr d₀')) :=
          congrArg Sum.inl (Subtype.ext hk'_part)
        exact Relation.ReflTransGen.single ⟨Sum.inr d', hmS₀, hv1, hv2⟩
    have hins : insert (halfEdgeOf Gπ.edgeRev d₀) S₀ = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ _)
    have hcc_eq : halfCompCount hpm vtx S₀ = π.1.1.parts.card := by
      have h := halfCompCount_insert_of_sameComp hpm vtx S₀ d₀ hsame
      rw [hins, hcc_self] at h
      exact h.symm
    have hcard_pos : 1 ≤ Fintype.card (HalfEdge Gπ.edgeRev) :=
      Fintype.card_pos_iff.mpr ⟨halfEdgeOf Gπ.edgeRev d₀⟩
    have hle_S₀ := card_le_card_add_halfCompCount hpm vtx S₀
    have hcard_S₀ : S₀.card = Fintype.card (HalfEdge Gπ.edgeRev) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    dsimp only [halfCycleRank]
    change S₀.card + halfCompCount hpm vtx S₀ - Fintype.card (GluedVertex π Gπ) < _
    rw [hcard_S₀, hcc_eq] at hle_S₀ ⊢
    dsimp only [Gπ, hpm, vtx] at *
    omega
  have hcoeff1 : (flowPoly π Gπ).coeff (2 * n - π.1.1.parts.card) = 1 := by
    rw [hfp, halfNzFlowPoly, coeff_finset_sum]
    refine (Finset.sum_eq_single Finset.univ (fun A _ hne_univ ↦ ?_)
      (fun h ↦ (h (Finset.mem_powerset.mpr (Finset.subset_univ _))).elim)).trans ?_
    · have hnot_sub : ¬ Finset.univ ⊆ A := fun h ↦ hne_univ (le_antisymm (Finset.subset_univ A) h)
      obtain ⟨e, _, heA⟩ := Finset.not_subset.mp hnot_sub
      have hsub : A ⊆ Finset.univ.erase e := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxe ↦ heA (hxe ▸ hx), Finset.mem_univ x⟩
      have hlt : halfCycleRank hpm vtx A < 2 * n - π.1.1.parts.card :=
        (halfCycleRank_mono hpm vtx hsub).trans_lt (hnobridge e)
      have hc : (-1 : Polynomial ℤ) ^ ((Finset.univ \ A).card) =
          Polynomial.C ((-1 : ℤ) ^ ((Finset.univ \ A).card)) := by simp
      rw [hc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hlt)), mul_zero]
    · rw [sdiff_self, Finset.bot_eq_empty, Finset.card_empty, pow_zero, one_mul, hcr_univ,
        Polynomial.coeff_X_pow_self]
  have hdeg_le : (flowPoly π Gπ).natDegree ≤ 2 * n - π.1.1.parts.card := by
    have hb := natDegree_flowPoly_beta_le π π
    rw [hcc_self] at hb
    dsimp only [Gπ] at *
    omega
  have hdeg_eq : (flowPoly π Gπ).natDegree = 2 * n - π.1.1.parts.card :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (hcoeff1 ▸ one_ne_zero)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff1], hdeg_eq⟩

private theorem perm_eq_one_of_forall_le {α β : Type*} [Finite α] [PartialOrder β]
    (f : α → β) (hf : Function.Injective f) (τ : Perm α) (hle : ∀ x : α, f (τ x) ≤ f x) :
    τ = 1 := by
  ext x
  have hpow : ∀ m : ℕ, f ((τ ^ (m + 1)) x) ≤ f (τ x) := fun m ↦ by
    induction m with
    | zero => rw [zero_add, pow_one]
    | succ m ih => rw [pow_succ', Perm.mul_apply]; exact (hle _).trans ih
  have hpos : 1 ≤ orderOf τ := orderOf_pos τ
  have hord : f ((τ ^ orderOf τ) x) ≤ f (τ x) := by
    rw [← Nat.sub_add_cancel hpos]; exact hpow (orderOf τ - 1)
  rw [pow_orderOf_eq_one, Perm.one_apply] at hord
  exact hf (le_antisymm (hle x) hord)

/-- The $P_{2n} \times P_{2n}$ matrix `(flowPoly σ (betaPreDiagram π))` has monic determinant in
`Polynomial ℤ` for every order `n : ℕ`. -/
theorem monic_det_flowPoly_beta (n : ℕ) :
    (Matrix.of fun π σ : SingletonFreeNoncrossingPartition (2 * n) ↦
      flowPoly σ (betaPreDiagram π)).det.Monic := by
  classical
  let P2n := SingletonFreeNoncrossingPartition (2 * n)
  let entry (π σ : P2n) : Polynomial ℤ := flowPoly σ (betaPreDiagram π)
  let D : ℕ := ∑ π : P2n, (2 * n - π.1.1.parts.card)
  have hdiag_monic : (∏ π : P2n, entry π π).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun π _ ↦ (monic_flowPoly_beta_self π).1
  have hdiag_deg : (∏ π : P2n, entry π π).natDegree = D :=
    (Polynomial.natDegree_prod_of_monic _ _ fun π _ ↦ (monic_flowPoly_beta_self π).1).trans
      (Finset.sum_congr rfl fun π _ ↦ (monic_flowPoly_beta_self π).2)
  have hoff_lt : ∀ τ : Perm P2n, τ ≠ 1 →
      ((Perm.sign τ : Polynomial ℤ) * ∏ π : P2n, entry (τ π) π).natDegree < D := by
    intro τ hτ_ne
    let τ' := τ⁻¹
    have hτ'_ne : τ' ≠ 1 := inv_ne_one.mpr hτ_ne
    have hprod_eq : (∏ π : P2n, entry (τ π) π) = ∏ π : P2n, entry π (τ' π) :=
      Equiv.prod_comp τ' (fun π ↦ entry (τ π) π) |>.symm.trans
        (Finset.prod_congr rfl fun π _ ↦ by simp [τ'])
    rw [hprod_eq]
    have hsign_deg : ((Perm.sign τ : Polynomial ℤ)).natDegree = 0 := by
      rcases Int.units_eq_one_or (Perm.sign τ) with hs | hs <;> simp [hs]
    have hdeg_prod : ((Perm.sign τ : Polynomial ℤ) * ∏ π : P2n, entry π (τ' π)).natDegree ≤
        ∑ π : P2n, (entry π (τ' π)).natDegree :=
      (Polynomial.natDegree_mul_le).trans (by
        rw [hsign_deg, zero_add]; exact Polynomial.natDegree_prod_le _ _)
    refine lt_of_le_of_lt hdeg_prod ?_
    have hsum_tau : ∑ π : P2n, (τ' π).1.1.parts.card = ∑ π : P2n, π.1.1.parts.card :=
      Equiv.sum_comp τ' (fun π : P2n ↦ π.1.1.parts.card)
    have hterm_le : ∀ π : P2n,
        (entry π (τ' π)).natDegree + π.1.1.parts.card + (τ' π).1.1.parts.card ≤
          2 * n + halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
            (gluedVtx (τ' π) (betaPreDiagram π)) Finset.univ :=
      fun π ↦ natDegree_flowPoly_beta_le π (τ' π)
    have hsum_le :=
      Finset.sum_le_sum (s := (Finset.univ : Finset P2n)) fun (π : P2n) _ ↦ hterm_le π
    simp only [Finset.sum_add_distrib] at hsum_le
    rw [hsum_tau] at hsum_le
    have hcc_le : ∀ π : P2n,
        halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
          (gluedVtx (τ' π) (betaPreDiagram π)) Finset.univ ≤ π.1.1.parts.card :=
      fun π ↦ (halfCompCount_beta_le_and_iff π (τ' π)).1
    have hstrict_cc : ∃ π : P2n,
        halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
          (gluedVtx (τ' π) (betaPreDiagram π)) Finset.univ < π.1.1.parts.card := by
      by_contra hall; push Not at hall
      have hle_all : ∀ π : P2n, (τ' π).1.1 ≤ π.1.1 := fun π ↦
        (halfCompCount_beta_le_and_iff π (τ' π)).2 (le_antisymm (hcc_le π) (hall π))
      exact hτ'_ne (perm_eq_one_of_forall_le (fun π : P2n ↦ π.1.1)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) τ' hle_all)
    obtain ⟨π₀, hπ₀⟩ := hstrict_cc
    have hsum_cc_lt : (∑ π : P2n,
          halfCompCount (betaPreDiagram π).isPerfectMatching_edgeRev
            (gluedVtx (τ' π) (betaPreDiagram π)) Finset.univ) <
        ∑ π : P2n, π.1.1.parts.card :=
      Finset.sum_lt_sum (fun π _ ↦ hcc_le π) ⟨π₀, Finset.mem_univ π₀, hπ₀⟩
    have hD_add : D + ∑ π : P2n, π.1.1.parts.card = ∑ _π : P2n, 2 * n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have h2 := card_parts_two_mul_le π; omega
    omega
  have hsmul_sign : ∀ τ : Perm P2n,
      Perm.sign τ • (∏ π : P2n, entry (τ π) π) =
        (Perm.sign τ : Polynomial ℤ) * ∏ π : P2n, entry (τ π) π := fun τ ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
  let detSum : Polynomial ℤ :=
    ∑ τ : Perm P2n, Perm.sign τ • ∏ π : P2n, entry (τ π) π
  have hdet_eq : (Matrix.of entry).det = detSum := by
    rw [Matrix.det_apply]; rfl
  have hdet_deg_le : detSum.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun τ _ ↦ ?_
    rw [hsmul_sign τ]
    by_cases h1 : τ = 1
    · subst h1; simp [hdiag_deg]
    · exact le_of_lt (hoff_lt τ h1)
  have hdet_coeff : detSum.coeff D = 1 := by
    dsimp only [detSum]
    rw [coeff_finset_sum]
    refine (Finset.sum_eq_single 1 (fun τ _ h1 ↦ by
        rw [hsmul_sign τ]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hoff_lt τ h1))
      (fun h ↦ (h (Finset.mem_univ 1)).elim)).trans ?_
    rw [hsmul_sign 1]
    simp only [Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Perm.one_apply]
    rw [← hdiag_deg]; exact hdiag_monic
  have hdet_deg : detSum.natDegree = D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdet_deg_le (hdet_coeff ▸ one_ne_zero)
  change (Matrix.of entry).det.Monic
  rw [hdet_eq, Polynomial.Monic, Polynomial.leadingCoeff, hdet_deg, hdet_coeff]

end Papers.arxiv_2401_06095
