module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2405_11584.KleinPlucker
public import Papers.arxiv_2405_11584.SecantPlanePair
public import Papers.arxiv_2405_11584.UpperBound

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# Klein Correspondence Isomorphism and Geometric Helpers

Provides the Klein correspondence graph isomorphism `qKneserGraphFourTwoOneIsoKleinQuadric`
between $K_q(4, 2, 1)$ and `kleinQuadricGraph F`, together with shared arithmetic, projective,
ruling-connectivity, and $4$-cycle helper lemmas used in the treewidth analysis of
`kleinQuadricGraph F` from Klaus Metsch, "On the treewidth of generalized $q$-Kneser graphs"
(`arXiv:2405.11584v1`), Section 4, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.11584».qKneserGraphFourTwoOneIsoKleinQuadric`,
  `Papers.«arxiv-2405.11584».qKneserGraphFourTwoOneIsoKleinQuadric_apply`
* `Papers.«arxiv-2405.11584».kleinQuadricGraph_indepNum_and_treewidth_le`
* `Papers.«arxiv-2405.11584».connected_ruling_pair_left`,
  `Papers.«arxiv-2405.11584».connected_ruling_pair_right`
* `Papers.«arxiv-2405.11584».exists_fourCycle_of_isSecantPlanePair`,
  `Papers.«arxiv-2405.11584».exists_path_three_avoiding_bag`
* Arithmetic bounds for the Section 4 case analysis: `sq_add_add_two_le_mul_card`,
  `two_mul_add_one_lt_sq_add_add_two`, `eq_two_of_sq_add_two_le_two_mul_add_four`,
  `eq_two_of_sq_add_two_le_four_mul_add_one`
-/

public section

namespace Papers.arxiv_2405_11584

open scoped LinearAlgebra.Projectivization

/-! ### 1. Klein Correspondence Graph Isomorphism -/

section Isomorphism

/-- Graph isomorphism `qKneserGraph F V 2 1 ≃g kleinQuadricGraph F` for any `4`-dimensional
`F`-vector space `V`, composed from coordinate congruence and the Plücker correspondence. -/
@[expose] noncomputable def qKneserGraphFourTwoOneIsoKleinQuadric
    (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hdim : Module.finrank F V = 4) :
    qKneserGraph F V 2 1 ≃g kleinQuadricGraph F :=
  let isoFin := qKneserGraphFinEquiv F V hdim 2 1
  let isoPlucker : qKneserGraph F (Fin 4 → F) 2 1 ≃g kleinQuadricGraph F :=
    { toEquiv := pluckerQuadricEquiv F
      map_rel_iff' := by
        intro W₁ W₂
        rw [kleinQuadricGraph_adj, arePolarOrthogonal_pluckerQuadricEquiv_iff, not_not,
          qKneserGraph_adj_iff_of_le (by omega : 1 ≤ 2), disjoint_iff,
          ← Submodule.finrank_eq_zero]
        omega }
  isoFin.trans isoPlucker

/-- Pointwise evaluation of `qKneserGraphFourTwoOneIsoKleinQuadric`. -/
@[simp, grind =]
theorem qKneserGraphFourTwoOneIsoKleinQuadric_apply
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hdim : Module.finrank F V = 4) (A : Grassmann.Slice F V 2) :
    qKneserGraphFourTwoOneIsoKleinQuadric F V hdim A =
      pluckerQuadricEquiv F (qKneserGraphFinEquiv F V hdim 2 1 A) :=
  rfl

end Isomorphism

/-! ### 2. Arithmetic, Projective, and Graph-Theoretic Helpers -/

section Helpers

/-- Closed-form identity for the Gaussian binomial coefficient $\binom{4}{2}_q$. -/
theorem qBinom_four_two (q : ℕ) :
    qBinom q 4 2 = (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
  rw [qBinom_succ_succ q 3 1, qBinom_succ_succ q 2 1, qBinom_self q 2,
    qBinom_one_right q 3, qBinom_one_right q 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

/-- Closed-form identity for the Gaussian binomial coefficient $\binom{3}{1}_q$. -/
theorem qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right q 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

/-- For $q > 1$, the lower-bound deficit $q^2 + q + 2$ does not exceed $|Q^+(5, q)|$. -/
theorem sq_add_add_two_le_mul_card {q : ℕ} (hq : 1 < q) :
    q ^ 2 + q + 2 ≤ (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
  nlinarith

/-- For $q > 1$, $2(q + 1) < q^2 + q + 2$. -/
theorem two_mul_add_one_lt_sq_add_add_two {q : ℕ} (hq : 1 < q) :
    2 * (q + 1) < q ^ 2 + q + 2 := by
  nlinarith

/-- If $q > 1$ and $q^2 + q + 2 \le 2 + 2(q + 1)$, then $q = 2$. -/
theorem eq_two_of_sq_add_two_le_two_mul_add_four {q : ℕ} (hq : 1 < q)
    (h : q ^ 2 + q + 2 ≤ 2 + 2 * (q + 1)) : q = 2 := by
  nlinarith

/-- If $q > 1$ and $q^2 + q + 2 \le 4q + 1$, then $q = 2$. -/
theorem eq_two_of_sq_add_two_le_four_mul_add_one {q : ℕ} (hq : 1 < q)
    (h : q ^ 2 + q + 2 ≤ 4 * q + 1) : q = 2 := by
  nlinarith

/-- Two projective points with comparable `1`-dimensional submodules are equal. -/
theorem eq_of_submodule_le {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {p r : ℙ K V} (hle : p.submodule ≤ r.submodule) : p = r :=
  Projectivization.submodule_injective
    (Submodule.eq_of_le_of_finrank_eq hle (by rw [p.finrank_submodule, r.finrank_submodule]))

/-- The number of quadric points lying in a subspace `π` is at most $\binom{\dim \pi}{1}_q$. -/
theorem ncard_le_qBinom_one_of_le {F : Type*} [Field F] [Fintype F]
    {π : Submodule F (Fin 6 → F)}
    {S : Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    (hS : ∀ p ∈ S, p.1.submodule ≤ π) :
    S.ncard ≤ qBinom (Fintype.card F) (Module.finrank F π) 1 := by
  classical
  let _ : Fintype ↥S := Fintype.ofFinite _
  let _ : Fintype {w : Submodule F (Fin 6 → F) // w ≤ π ∧ Module.finrank F w = 1} :=
    Fintype.ofFinite _
  let f : ↥S → {w : Submodule F (Fin 6 → F) // w ≤ π ∧ Module.finrank F w = 1} :=
    fun p ↦ ⟨p.1.1.submodule, hS p.1 p.2, p.1.1.finrank_submodule⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Projectivization.submodule_injective (congrArg Subtype.val h)))
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective f hfinj).trans_eq ?_
  rw [← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq π 1,
    Nat.card_eq_fintype_card]

/-- For $d \le 2$, $\binom{d}{1}_q \le q + 1$. -/
theorem qBinom_one_le_add_one_of_le_two {q d : ℕ} (hd : d ≤ 2) :
    qBinom q d 1 ≤ q + 1 := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · simp
  · simp
  · simp [qBinom_one_right, Finset.sum_range_succ]
    omega

/-- A secant line spanned by two adjacent Klein-quadric points contains no other quadric point. -/
theorem mem_pair_of_le_sup_adj {F : Type*} [Field F]
    {v₁ v₂ x : Projectivization.projectiveQuadric (kleinSixForm F)}
    (hadj : (kleinQuadricGraph F).Adj v₁ v₂)
    (hx : x.1.submodule ≤ v₁.1.submodule ⊔ v₂.1.submodule) :
    x = v₁ ∨ x = v₂ := by
  have hsp : v₁.1.submodule ⊔ v₂.1.submodule = Submodule.span F {v₁.1.rep, v₂.1.rep} := by
    rw [submodule_eq_span_rep v₁.1, submodule_eq_span_rep v₂.1, ← Submodule.span_insert]
  have hx_rep : x.1.rep ∈ Submodule.span F {v₁.1.rep, v₂.1.rep} := by
    rw [← hsp]
    exact hx (by rw [submodule_eq_span_rep x.1]; exact Submodule.mem_span_singleton_self _)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx_rep
  have hQx : kleinSixForm F x.1.rep = 0 :=
    (Projectivization.mem_projectiveQuadric_iff_rep).mp x.2
  rw [← hab, QuadraticMap.map_add (kleinSixForm F), QuadraticMap.map_smul,
    QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    (Projectivization.mem_projectiveQuadric_iff_rep).mp v₁.2,
    (Projectivization.mem_projectiveQuadric_iff_rep).mp v₂.2, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hQx
  have hpol : QuadraticMap.polar (kleinSixForm F) v₁.1.rep v₂.1.rep ≠ 0 := by
    simpa [kleinQuadricGraph_adj, Projectivization.arePolarOrthogonal_iff_rep] using hadj
  simp only [mul_zero, zero_add, add_zero, mul_eq_zero] at hQx
  rcases hQx with rfl | rfl | hpol'
  · right
    rw [zero_smul, zero_add] at hab
    apply Subtype.ext
    rw [← x.1.mk_rep, ← v₂.1.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨b, hab⟩
  · left
    rw [zero_smul, add_zero] at hab
    apply Subtype.ext
    rw [← x.1.mk_rep, ← v₁.1.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨a, hab⟩
  · exact absurd hpol' hpol

private lemma exists_mem_notMem_pair_of_three_le {L : Type*} [Finite L]
    (hL : 3 ≤ Nat.card L) (b₁ b₂ : L) : ∃ b : L, b ≠ b₁ ∧ b ≠ b₂ := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : ({b₁, b₂} : Finset L).card ≤ 2 := Finset.card_le_two
  have hlt : ({b₁, b₂} : Finset L).card < Fintype.card L := by
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact ⟨b, hb.1, hb.2⟩

/-- In the non-collinearity graph on $L \times L$ with $|L| \ge 3$, the union of two distinct
left-coordinate rulings induces a connected subgraph. -/
theorem connected_ruling_pair_left {L : Type*} [Finite L]
    (hL : 3 ≤ Nat.card L) {G_prod : SimpleGraph (L × L)}
    (hadj_iff : ∀ x y : L × L, G_prod.Adj x y ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2)
    {a₁ a₂ : L} (ha : a₁ ≠ a₂) {S : Set (L × L)}
    (hS : ∀ x : L × L, x ∈ S ↔ x.1 = a₁ ∨ x.1 = a₂) :
    (G_prod.induce S).Connected := by
  classical
  obtain ⟨b₀, _, _⟩ := exists_mem_notMem_pair_of_three_le hL a₁ a₂
  have hne : Nonempty ↥S := ⟨⟨(a₁, b₀), (hS (a₁, b₀)).mpr (Or.inl rfl)⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  by_cases hx1 : x.1.1 = y.1.1
  · by_cases hx2 : x.1.2 = y.1.2
    · have hxy : x = y := Subtype.ext (Prod.ext hx1 hx2)
      subst hxy
      exact .refl _
    · let a' : L := if x.1.1 = a₁ then a₂ else a₁
      have ha'_mem : a' = a₁ ∨ a' = a₂ := by
        dsimp only [a']
        split_ifs <;> simp
      have ha'_ne : a' ≠ x.1.1 := by
        dsimp only [a']
        split_ifs with h
        · rw [h]; exact ha.symm
        · rcases (hS x.1).mp x.2 with h1 | h2
          · exact absurd h1 h
          · rw [h2]; exact ha
      obtain ⟨b, hb1, hb2⟩ := exists_mem_notMem_pair_of_three_le hL x.1.2 y.1.2
      let z : ↥S := ⟨(a', b), (hS (a', b)).mpr ha'_mem⟩
      have hxz : (G_prod.induce S).Adj x z := (hadj_iff x.1 z.1).mpr ⟨ha'_ne.symm, hb1.symm⟩
      have hzy : (G_prod.induce S).Adj z y :=
        (hadj_iff z.1 y.1).mpr ⟨hx1 ▸ ha'_ne, hb2⟩
      exact hxz.reachable.trans hzy.reachable
  · by_cases hx2 : x.1.2 = y.1.2
    · obtain ⟨b₁, hb₁, _⟩ := exists_mem_notMem_pair_of_three_le hL x.1.2 x.1.2
      obtain ⟨b₂, hb₂x, hb₂1⟩ := exists_mem_notMem_pair_of_three_le hL x.1.2 b₁
      let z₁ : ↥S := ⟨(y.1.1, b₁), (hS (y.1.1, b₁)).mpr ((hS y.1).mp y.2)⟩
      let z₂ : ↥S := ⟨(x.1.1, b₂), (hS (x.1.1, b₂)).mpr ((hS x.1).mp x.2)⟩
      have hx1' : (G_prod.induce S).Adj x z₁ := (hadj_iff x.1 z₁.1).mpr ⟨hx1, hb₁.symm⟩
      have h12 : (G_prod.induce S).Adj z₁ z₂ := (hadj_iff z₁.1 z₂.1).mpr ⟨Ne.symm hx1, hb₂1.symm⟩
      have h2y : (G_prod.induce S).Adj z₂ y :=
        (hadj_iff z₂.1 y.1).mpr ⟨hx1, hx2 ▸ hb₂x⟩
      exact (hx1'.reachable.trans h12.reachable).trans h2y.reachable
    · have hxy : (G_prod.induce S).Adj x y := (hadj_iff x.1 y.1).mpr ⟨hx1, hx2⟩
      exact hxy.reachable

/-- In the non-collinearity graph on $L \times L$ with $|L| \ge 3$, the union of two distinct
right-coordinate rulings induces a connected subgraph. -/
theorem connected_ruling_pair_right {L : Type*} [Finite L]
    (hL : 3 ≤ Nat.card L) {G_prod : SimpleGraph (L × L)}
    (hadj_iff : ∀ x y : L × L, G_prod.Adj x y ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2)
    {b₁ b₂ : L} (hb : b₁ ≠ b₂) {S : Set (L × L)}
    (hS : ∀ x : L × L, x ∈ S ↔ x.2 = b₁ ∨ x.2 = b₂) :
    (G_prod.induce S).Connected := by
  let G_swap : SimpleGraph (L × L) := G_prod.comap Prod.swap
  have hadj_swap : ∀ x y : L × L, G_swap.Adj x y ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
    intro x y
    change G_prod.Adj (Prod.swap x) (Prod.swap y) ↔ _
    rw [hadj_iff]
    exact and_comm
  let S_swap : Set (L × L) := Prod.swap '' S
  have hS_swap : ∀ x : L × L, x ∈ S_swap ↔ x.1 = b₁ ∨ x.1 = b₂ := by
    rintro ⟨u, v⟩
    refine ⟨?_, fun h ↦ ⟨(v, u), (hS (v, u)).mpr h, rfl⟩⟩
    rintro ⟨⟨x₁, x₂⟩, hx, heq⟩
    have hx' := (hS (x₁, x₂)).mp hx
    have hu : u = x₂ := (congrArg Prod.fst heq).symm
    rwa [hu]
  have hconn := connected_ruling_pair_left hL hadj_swap hb hS_swap
  let e : (G_prod.induce S) ≃g (G_swap.induce S_swap) :=
    { toFun := fun x ↦ ⟨Prod.swap x.1, Set.mem_image_of_mem Prod.swap x.2⟩
      invFun := fun y ↦ ⟨Prod.swap y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have hy : Prod.swap y.1 = x := by rw [← hxy, Prod.swap_swap]
        exact hy ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (Prod.swap_swap x.1)
      right_inv := fun y ↦ Subtype.ext (Prod.swap_swap y.1)
      map_rel_iff' := by
        intro x y
        change G_prod.Adj (Prod.swap (Prod.swap x.1)) (Prod.swap (Prod.swap y.1)) ↔ _
        simp }
  exact e.connected_iff.mpr hconn

private lemma ncard_quadric_of_isotropic_line {F : Type*} [Field F] [Fintype F]
    {L : Submodule F (Fin 6 → F)} (hdim : Module.finrank F L = 2)
    (hiso : ∀ x ∈ L, kleinSixForm F x = 0) :
    {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ L}.ncard =
      Fintype.card F + 1 := by
  let e : ℙ F L ≃ {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ L} :=
    (Equiv.subtypeUnivEquiv (fun q : ℙ F L ↦ hiso q.rep.1 q.rep.2)).symm.trans
      (submoduleQuadricEquiv L)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, natCard_proj_eq_add_one F L hdim]

/-- Over $\mathbb{F}_2$, the four non-intersection quadric points of a secant plane pair form an
induced $4$-cycle in `kleinQuadricGraph F`. -/
theorem exists_fourCycle_of_isSecantPlanePair {F : Type*} [Field F] [Fintype F]
    (hq2 : Fintype.card F = 2) {π L₁ L₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h : IsSecantPlanePair F π L₁ L₂ z) :
    ∃ a₁ a₂ b₁ b₂ : Projectivization.projectiveQuadric (kleinSixForm F),
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ ≠ z ∧ a₂ ≠ z ∧ b₁ ≠ z ∧ b₂ ≠ z ∧
      a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ ∧
      a₁.1.submodule ≤ L₁ ∧ a₂.1.submodule ≤ L₁ ∧
      b₁.1.submodule ≤ L₂ ∧ b₂.1.submodule ≤ L₂ ∧
      ¬ b₁.1.submodule ≤ L₁ ∧ ¬ b₂.1.submodule ≤ L₁ ∧
      ¬ a₁.1.submodule ≤ L₂ ∧ ¬ a₂.1.submodule ≤ L₂ ∧
      {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} \ {z} =
        {a₁, b₁, a₂, b₂} ∧
      (kleinQuadricGraph F).Adj a₁ b₁ ∧ (kleinQuadricGraph F).Adj b₁ a₂ ∧
      (kleinQuadricGraph F).Adj a₂ b₂ ∧ (kleinQuadricGraph F).Adj b₂ a₁ := by
  classical
  rcases h with ⟨hdimπ, hdim1, hdim2, hsup, hinter, hiso1, hiso2, hset⟩
  have hpair : IsSecantPlanePair F π L₁ L₂ z :=
    ⟨hdimπ, hdim1, hdim2, hsup, hinter, hiso1, hiso2, hset⟩
  let A₁ : Set (Projectivization.projectiveQuadric (kleinSixForm F)) := {p | p.1.submodule ≤ L₁}
  let A₂ : Set (Projectivization.projectiveQuadric (kleinSixForm F)) := {p | p.1.submodule ≤ L₂}
  have hz1 : z ∈ A₁ := show z.1.submodule ≤ L₁ from hinter ▸ inf_le_left
  have hz2 : z ∈ A₂ := show z.1.submodule ≤ L₂ from hinter ▸ inf_le_right
  have hA1 : A₁.ncard = 3 := (ncard_quadric_of_isotropic_line hdim1 hiso1).trans (by omega)
  have hA2 : A₂.ncard = 3 := (ncard_quadric_of_isotropic_line hdim2 hiso2).trans (by omega)
  let _ : Fintype ↥(A₁ \ {z}) := Fintype.ofFinite _
  let _ : Fintype ↥(A₂ \ {z}) := Fintype.ofFinite _
  have hA1_diff : (A₁ \ {z}).toFinset.card = 2 := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hz1)
      (Set.toFinite A₁)
    rw [Set.ncard_singleton, hA1] at hadd
    omega
  have hA2_diff : (A₂ \ {z}).toFinset.card = 2 := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hz2)
      (Set.toFinite A₂)
    rw [Set.ncard_singleton, hA2] at hadd
    omega
  obtain ⟨a₁, a₂, ha12, ha_set⟩ := Finset.card_eq_two.mp hA1_diff
  obtain ⟨b₁, b₂, hb12, hb_set⟩ := Finset.card_eq_two.mp hA2_diff
  have ha_mem : ∀ p, p ∈ A₁ \ {z} ↔ p = a₁ ∨ p = a₂ := fun p ↦ by
    rw [← Set.mem_toFinset, ha_set, Finset.mem_insert, Finset.mem_singleton]
  have hb_mem : ∀ p, p ∈ A₂ \ {z} ↔ p = b₁ ∨ p = b₂ := fun p ↦ by
    rw [← Set.mem_toFinset, hb_set, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨ha1_L1, ha1_z⟩ := (ha_mem a₁).mpr (Or.inl rfl)
  obtain ⟨ha2_L1, ha2_z⟩ := (ha_mem a₂).mpr (Or.inr rfl)
  obtain ⟨hb1_L2, hb1_z⟩ := (hb_mem b₁).mpr (Or.inl rfl)
  obtain ⟨hb2_L2, hb2_z⟩ := (hb_mem b₂).mpr (Or.inr rfl)
  have not_L2_of_L1_ne : ∀ {p}, p ∈ A₁ → p ≠ z → ¬ p.1.submodule ≤ L₂ := fun hp1 hpz hp2 ↦
    hpz (Subtype.ext (eq_of_submodule_le (hinter ▸ le_inf hp1 hp2)))
  have not_L1_of_L2_ne : ∀ {p}, p ∈ A₂ → p ≠ z → ¬ p.1.submodule ≤ L₁ := fun hp2 hpz hp1 ↦
    hpz (Subtype.ext (eq_of_submodule_le (hinter ▸ le_inf hp1 hp2)))
  have ha1_n2 : ¬ a₁.1.submodule ≤ L₂ := not_L2_of_L1_ne ha1_L1 ha1_z
  have ha2_n2 : ¬ a₂.1.submodule ≤ L₂ := not_L2_of_L1_ne ha2_L1 ha2_z
  have hb1_n1 : ¬ b₁.1.submodule ≤ L₁ := not_L1_of_L2_ne hb1_L2 hb1_z
  have hb2_n1 : ¬ b₂.1.submodule ≤ L₁ := not_L1_of_L2_ne hb2_L2 hb2_z
  have ha1b1 : a₁ ≠ b₁ := fun h ↦ hb1_n1 (h ▸ ha1_L1)
  have ha1b2 : a₁ ≠ b₂ := fun h ↦ hb2_n1 (h ▸ ha1_L1)
  have ha2b1 : a₂ ≠ b₁ := fun h ↦ hb1_n1 (h ▸ ha2_L1)
  have ha2b2 : a₂ ≠ b₂ := fun h ↦ hb2_n1 (h ▸ ha2_L1)
  have hdiff_eq :
      {p : Projectivization.projectiveQuadric (kleinSixForm F) | p.1.submodule ≤ π} \ {z} =
        {a₁, b₁, a₂, b₂} := by
    rw [hset]
    ext p
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hp1 | hp2, hpz⟩
      · rcases (ha_mem p).mp ⟨hp1, hpz⟩ with rfl | rfl <;> tauto
      · rcases (hb_mem p).mp ⟨hp2, hpz⟩ with rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl ha1_L1, ha1_z⟩
      · exact ⟨Or.inr hb1_L2, hb1_z⟩
      · exact ⟨Or.inl ha2_L1, ha2_z⟩
      · exact ⟨Or.inr hb2_L2, hb2_z⟩
  refine ⟨a₁, a₂, b₁, b₂, ha12, hb12, ha1_z, ha2_z, hb1_z, hb2_z,
    ha1b1, ha1b2, ha2b1, ha2b2, ha1_L1, ha2_L1, hb1_L2, hb2_L2,
    hb1_n1, hb2_n1, ha1_n2, ha2_n2, hdiff_eq,
    hpair.adj_between_lines ha1_L1 ha1_z hb1_L2 hb1_z,
    (hpair.adj_between_lines ha2_L1 ha2_z hb1_L2 hb1_z).symm,
    hpair.adj_between_lines ha2_L1 ha2_z hb2_L2 hb2_z,
    (hpair.adj_between_lines ha1_L1 ha1_z hb2_L2 hb2_z).symm⟩

/-- Over $\mathbb{F}_2$, if a bag $B_t$ contains at most one of the four non-intersection points
of a secant plane pair, then the remaining points contain a non-collinear $3$-vertex path
avoiding $B_t$. -/
theorem exists_path_three_avoiding_bag {F : Type*} [Field F] [Fintype F]
    (hq2 : Fintype.card F = 2) {π L₁ L₂ : Submodule F (Fin 6 → F)}
    {z : Projectivization.projectiveQuadric (kleinSixForm F)}
    (h : IsSecantPlanePair F π L₁ L₂ z)
    {B_t : Set (Projectivization.projectiveQuadric (kleinSixForm F))}
    (hle : (B_t ∩ ({p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ π} \ {z})).ncard ≤ 1) :
    ∃ u v w : Projectivization.projectiveQuadric (kleinSixForm F),
      u.1.submodule ≤ π ∧ v.1.submodule ≤ π ∧ w.1.submodule ≤ π ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ∉ B_t ∧ v ∉ B_t ∧ w ∉ B_t ∧
      ¬ (u.1.submodule ≤ L₁ ∧ v.1.submodule ≤ L₁ ∧ w.1.submodule ≤ L₁) ∧
      ¬ (u.1.submodule ≤ L₂ ∧ v.1.submodule ≤ L₂ ∧ w.1.submodule ≤ L₂) ∧
      (kleinQuadricGraph F).Adj u v ∧ (kleinQuadricGraph F).Adj v w := by
  obtain ⟨a₁, a₂, b₁, b₂, ha12, hb12, _, _, _, _, ha1b1, ha1b2, ha2b1, ha2b2,
    _, _, _, _, hb1_n1, hb2_n1, ha1_n2, ha2_n2, hdiff, h12, h23, h34, h41⟩ :=
    exists_fourCycle_of_isSecantPlanePair hq2 h
  have hsub_le : ∀ {p q}, p ≠ q →
      p ∈ ({p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ π} \ {z}) →
      q ∈ ({p : Projectivization.projectiveQuadric (kleinSixForm F) |
        p.1.submodule ≤ π} \ {z}) →
      p ∈ B_t → q ∉ B_t := by
    intro p q hpq hpC hqC hpB hqB
    have hpair_sub : ({p, q} : Set _) ⊆
        B_t ∩ ({p : Projectivization.projectiveQuadric (kleinSixForm F) |
          p.1.submodule ≤ π} \ {z}) := by
      intro r hr
      rcases hr with rfl | rfl
      · exact ⟨hpB, hpC⟩
      · exact ⟨hqB, hqC⟩
    have hcard := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
    rw [Set.ncard_pair hpq] at hcard
    omega
  have ha1C : a₁ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
  have ha2C : a₂ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
  have hb1C : b₁ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
  have hb2C : b₂ ∈ {p : Projectivization.projectiveQuadric (kleinSixForm F) |
      p.1.submodule ≤ π} \ {z} := by rw [hdiff]; simp
  have ha1π : a₁.1.submodule ≤ π := ha1C.1
  have ha2π : a₂.1.submodule ≤ π := ha2C.1
  have hb1π : b₁.1.submodule ≤ π := hb1C.1
  have hb2π : b₂.1.submodule ≤ π := hb2C.1
  by_cases ha1B : a₁ ∈ B_t
  · exact ⟨b₁, a₂, b₂, hb1π, ha2π, hb2π, ha2b1.symm, hb12, ha2b2,
      hsub_le ha1b1 ha1C hb1C ha1B, hsub_le ha12 ha1C ha2C ha1B, hsub_le ha1b2 ha1C hb2C ha1B,
      fun ⟨h1, _, _⟩ ↦ hb1_n1 h1, fun ⟨_, h2, _⟩ ↦ ha2_n2 h2, h23, h34⟩
  · by_cases hb1B : b₁ ∈ B_t
    · exact ⟨a₂, b₂, a₁, ha2π, hb2π, ha1π, ha2b2, ha12.symm, ha1b2.symm,
        hsub_le ha2b1.symm hb1C ha2C hb1B, hsub_le hb12 hb1C hb2C hb1B, ha1B,
        fun ⟨_, h2, _⟩ ↦ hb2_n1 h2, fun ⟨h1, _, _⟩ ↦ ha2_n2 h1, h34, h41⟩
    · by_cases ha2B : a₂ ∈ B_t
      · exact ⟨b₂, a₁, b₁, hb2π, ha1π, hb1π, ha1b2.symm, hb12.symm, ha1b1,
          hsub_le ha2b2 ha2C hb2C ha2B, ha1B, hb1B,
          fun ⟨h1, _, _⟩ ↦ hb2_n1 h1, fun ⟨_, h2, _⟩ ↦ ha1_n2 h2, h41, h12⟩
      · exact ⟨a₁, b₁, a₂, ha1π, hb1π, ha2π, ha1b1, ha12, ha2b1.symm, ha1B, hb1B, ha2B,
          fun ⟨_, h2, _⟩ ↦ hb1_n1 h2, fun ⟨h1, _, _⟩ ↦ ha1_n2 h1, h12, h23⟩

/-- Independence number and treewidth upper bound for `kleinQuadricGraph F` transferred from
$K_q(4, 2, 1)$ via `qKneserGraphFourTwoOneIsoKleinQuadric`. -/
theorem kleinQuadricGraph_indepNum_and_treewidth_le {F : Type*} [Field F] [Fintype F] :
    (kleinQuadricGraph F).indepNum = Fintype.card F ^ 2 + Fintype.card F + 1 ∧
      (kleinQuadricGraph F).treewidth ≤
        (Projectivization.projectiveQuadric (kleinSixForm F)).ncard -
          (Fintype.card F ^ 2 + Fintype.card F + 2) := by
  let q : ℕ := Fintype.card F
  have hN_eq : (Projectivization.projectiveQuadric (kleinSixForm F)).ncard =
      (q ^ 2 + 1) * (q ^ 2 + q + 1) := card_projectiveQuadric_kleinSixForm F
  let iso := qKneserGraphFourTwoOneIsoKleinQuadric F (Fin 4 → F) (Module.finrank_fin_fun F)
  have htw_eq : (kleinQuadricGraph F).treewidth = (qKneserGraph F (Fin 4 → F) 2 1).treewidth :=
    (SimpleGraph.Iso.treewidth_eq iso).symm
  have hind_eq : (kleinQuadricGraph F).indepNum = q ^ 2 + q + 1 := by
    rw [← SimpleGraph.indepNum_eq_of_iso iso,
      indepNum_qKneserGraph_eq_of_two_mul_le (F := F) (V := Fin 4 → F) (t := 1) (k := 2)
        (by omega) (by omega) (by rw [Module.finrank_fin_fun]),
      Module.finrank_fin_fun, Nat.card_eq_fintype_card]
    exact qBinom_three_one q
  have htw_le :
      (kleinQuadricGraph F).treewidth ≤
        (Projectivization.projectiveQuadric (kleinSixForm F)).ncard - (q ^ 2 + q + 2) := by
    rw [htw_eq]
    have h := treewidth_qKneserGraph_le_of_two_mul_le (F := F) (V := Fin 4 → F) (k := 2) (t := 1)
      (by omega) (by omega) (by rw [Module.finrank_fin_fun])
    rw [Module.finrank_fin_fun, Nat.card_eq_fintype_card] at h
    have h42 :
        qBinom (Fintype.card F) 4 2 =
          (Projectivization.projectiveQuadric (kleinSixForm F)).ncard := by
      change qBinom q 4 2 = _
      rw [qBinom_four_two q, hN_eq]
    have h31 : qBinom (Fintype.card F) 3 1 = q ^ 2 + q + 1 := qBinom_three_one q
    rw [show (4 - 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, h42, h31] at h
    omega
  exact ⟨hind_eq, htw_le⟩

end Helpers

end Papers.arxiv_2405_11584
