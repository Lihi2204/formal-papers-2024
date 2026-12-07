module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08924.ProjectiveTriangles
public import Papers.arxiv_2411_08924.QuasiArcAsymptotics

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_08924.Expectation

/-!
# Recovery Counts and Expectations for Balanced Quasi-Arcs with Multiplicity

Exact fundamental recovery counts, closed-form random access expectations, constructive multiset
realizations, and asymptotic upper bounds for balanced quasi-arcs $\mathcal{G}_{x, y}$ with
fundamental-point multiplicity $y \ge 1$ in $\mathrm{PG}(2, F)$ from Section 4.2
(`\label{subsec:mp}`, `main.tex:546-680`) of Anina Gruica, Maria Montanucci, and Ferdinando Zullo,
*The Geometry of Codes for Random Access in DNA Storage* (`arXiv:2411.08924v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08924.IsBalancedQuasiArcMultiset`,
  `Papers.arxiv_2411_08924.quasiArcMultisetOfPartition`,
  `Papers.arxiv_2411_08924.canonicalBalancedQuasiArcMult`: multiset predicate $\mathcal{G}_{x, y}$
  with fundamental-point multiplicity $y$, constructive realization from a balanced quasi-arc
  partition, and unconditional prime-field family.
* `Papers.arxiv_2411_08924.alpha_eq_of_isBalancedQuasiArcMultiset_one`,
  `Papers.arxiv_2411_08924.alpha_eq_of_isBalancedQuasiArcMultiset_two`,
  `Papers.arxiv_2411_08924.alpha_eq_of_isBalancedQuasiArcMultiset_sub`,
  `Papers.arxiv_2411_08924.alpha_eq_of_isBalancedQuasiArcMultiset_choose`,
  `Papers.arxiv_2411_08924.isFundamentalBalanced_of_isBalancedQuasiArcMultiset`: exact recovery
  counts $\alpha_F(\mathcal{G}_{x, y}, s)$ and fundamental balancedness.
* `Papers.arxiv_2411_08924.randomAccessExpectation_of_isBalancedQuasiArcMultiset`,
  `Papers.arxiv_2411_08924.maxFundamentalExpectation_of_isBalancedQuasiArcMultiset`: closed-form
  expectation $\mathbb{E}[\tau_F(\mathcal{G}_{x, y})]$.
* `Papers.arxiv_2411_08924.tendsto_randomAccessExpectation_of_isBalancedQuasiArcMultiset`,
  `Papers.arxiv_2411_08924.limsup_randomAccessExpectation_le_of_isBalancedQuasiArcMultiset`,
  `Papers.arxiv_2411_08924.canonicalBalancedQuasiArcMult_expectation_tendsto`: finite-$x$ upper
  bound and asymptotic limit $3 - 53 / 150$ for equal multiplicity $y = x$.

## Source correspondence

* Section 4.2: multiset construction $\mathcal{G}_{x, y}$ (`main.tex:548`),
  Proposition 4.6 (`\label{prop:alphamult}`, `main.tex:550-569`), Corollary 4.7
  (`\label{cor:expconstrm}`, `main.tex:572-599`), Theorem 4.8 (`main.tex:603-680`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08924

section MultisetDefinition

/-- A point multiset $\mathcal{G}_{x, y} : \mathrm{Fin}(3x + 3y) \to \mathrm{PG}(2, F)$ built
from a balanced quasi-arc $\mathcal{G}_0 = \mathcal{F} \sqcup \mathcal{G}_1 \sqcup \mathcal{G}_2
\sqcup \mathcal{G}_3$ of weight $x$ by repeating each fundamental point $E_i$ with multiplicity $y$
and each non-fundamental point $P \in \mathcal{G}_1 \cup \mathcal{G}_2 \cup \mathcal{G}_3$ with
multiplicity $1$. -/
def IsBalancedQuasiArcMultiset {F : Type*} [Field F] {x y : ℕ}
    (G : Fin (3 * x + 3 * y) → PG 3 F) : Prop :=
  ∃ G₀ G₁ G₂ G₃ : Finset (PG 3 F),
    IsBalancedQuasiArcPartition G₀ G₁ G₂ G₃ x ∧
    (∀ j : Fin (3 * x + 3 * y), G j ∈ G₀) ∧
    (∀ i : Fin 3, Nat.card {j : Fin (3 * x + 3 * y) // G j = fundamentalPoint F i} = y) ∧
    (∀ P : PG 3 F, P ∈ G₁ ∨ P ∈ G₂ ∨ P ∈ G₃ →
      Nat.card {j : Fin (3 * x + 3 * y) // G j = P} = 1)

theorem isBalancedQuasiArcMultiset_def {F : Type*} [Field F] {x y : ℕ}
    (G : Fin (3 * x + 3 * y) → PG 3 F) :
    IsBalancedQuasiArcMultiset G ↔
      ∃ G₀ G₁ G₂ G₃ : Finset (PG 3 F),
        IsBalancedQuasiArcPartition G₀ G₁ G₂ G₃ x ∧
        (∀ j : Fin (3 * x + 3 * y), G j ∈ G₀) ∧
        (∀ i : Fin 3, Nat.card {j : Fin (3 * x + 3 * y) // G j = fundamentalPoint F i} = y) ∧
        (∀ P : PG 3 F, P ∈ G₁ ∨ P ∈ G₂ ∨ P ∈ G₃ →
          Nat.card {j : Fin (3 * x + 3 * y) // G j = P} = 1) := by
  rfl

/-- Constructive multiset enumeration $\mathcal{G}_{x, y} : \mathrm{Fin}(3x + 3y) \to
\mathrm{PG}(2, F)$ obtained from a balanced quasi-arc partition $(\mathcal{G}_0, \mathcal{G}_1,
\mathcal{G}_2, \mathcal{G}_3)$ by repeating each fundamental point $y$ times and each point of
$\mathcal{G}_1 \cup \mathcal{G}_2 \cup \mathcal{G}_3$ once. -/
noncomputable def quasiArcMultisetOfPartition {F : Type*} [Field F]
    {G₀ G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (hp : IsBalancedQuasiArcPartition G₀ G₁ G₂ G₃ x) (y : ℕ) :
    Fin (3 * x + 3 * y) → PG 3 F :=
  let e : Fin (3 * x + 3 * y) ≃ (Fin 3 × Fin y) ⊕ (G₁ ⊕ G₂ ⊕ G₃) :=
    Fintype.equivOfCardEq (by
      rcases (isBalancedQuasiArcPartition_def G₀ G₁ G₂ G₃ x).mp hp with
        ⟨_, _, _, _, _, _, _, hc₁, hc₂, hc₃, _⟩
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
        hc₁, hc₂, hc₃]
      omega)
  fun j ↦ match e j with
    | Sum.inl (i, _) => fundamentalPoint F i
    | Sum.inr (Sum.inl p) => p.val
    | Sum.inr (Sum.inr (Sum.inl p)) => p.val
    | Sum.inr (Sum.inr (Sum.inr p)) => p.val

theorem quasiArcMultisetOfPartition_def {F : Type*} [Field F]
    {G₀ G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (hp : IsBalancedQuasiArcPartition G₀ G₁ G₂ G₃ x) (y : ℕ) :
    quasiArcMultisetOfPartition hp y =
      let e : Fin (3 * x + 3 * y) ≃ (Fin 3 × Fin y) ⊕ (G₁ ⊕ G₂ ⊕ G₃) :=
        Fintype.equivOfCardEq (by
          rcases (isBalancedQuasiArcPartition_def G₀ G₁ G₂ G₃ x).mp hp with
            ⟨_, _, _, _, _, _, _, hc₁, hc₂, hc₃, _⟩
          simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
            hc₁, hc₂, hc₃]
          omega)
      fun j ↦ match e j with
        | Sum.inl (i, _) => fundamentalPoint F i
        | Sum.inr (Sum.inl p) => p.val
        | Sum.inr (Sum.inr (Sum.inl p)) => p.val
        | Sum.inr (Sum.inr (Sum.inr p)) => p.val := by
  rfl

/-- The constructive enumeration `quasiArcMultisetOfPartition hp y` satisfies
`IsBalancedQuasiArcMultiset` for all $x, y \in \mathbb{N}$. -/
theorem isBalancedQuasiArcMultiset_quasiArcMultisetOfPartition {F : Type*} [Field F]
    {G₀ G₁ G₂ G₃ : Finset (PG 3 F)} {x : ℕ}
    (hp : IsBalancedQuasiArcPartition G₀ G₁ G₂ G₃ x) (y : ℕ) :
    IsBalancedQuasiArcMultiset (quasiArcMultisetOfPartition hp y) := by
  rcases (isBalancedQuasiArcPartition_def G₀ G₁ G₂ G₃ x).mp hp with
    ⟨hG₀, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, _⟩
  let e : Fin (3 * x + 3 * y) ≃ (Fin 3 × Fin y) ⊕ (G₁ ⊕ G₂ ⊕ G₃) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
        hc₁, hc₂, hc₃]
      omega)
  let eval : (Fin 3 × Fin y) ⊕ (G₁ ⊕ G₂ ⊕ G₃) → PG 3 F
    | Sum.inl (i, _) => fundamentalPoint F i
    | Sum.inr (Sum.inl p) => p.val
    | Sum.inr (Sum.inr (Sum.inl p)) => p.val
    | Sum.inr (Sum.inr (Sum.inr p)) => p.val
  have hG_eq : ∀ j, quasiArcMultisetOfPartition hp y j = eval (e j) := fun _ ↦ rfl
  refine ⟨G₀, G₁, G₂, G₃, hp, ?_, ?_, ?_⟩
  · intro j
    rw [hG_eq, ← Finset.mem_coe, hG₀]
    cases h : e j with
    | inl ir =>
      exact Or.inl (Or.inl (Or.inl (mem_fundamentalPointSet_iff.mpr
        (isFundamentalPoint_fundamentalPoint ir.1))))
    | inr s =>
      cases s with
      | inl p => exact Or.inl (Or.inl (Or.inr (Finset.mem_coe.mpr p.2)))
      | inr s' =>
        cases s' with
        | inl p => exact Or.inl (Or.inr (Finset.mem_coe.mpr p.2))
        | inr p => exact Or.inr (Finset.mem_coe.mpr p.2)
  · intro i
    have h_inl : ∀ z, eval z = fundamentalPoint F i → ∃ r, z = Sum.inl (i, r) := by
      intro z hz
      cases z with
      | inl ir =>
        have hi : ir.1 = i := fundamentalPoint_injective hz
        rcases ir with ⟨i', r⟩; dsimp only at hi; subst hi; exact ⟨r, rfl⟩
      | inr s =>
        cases s with
        | inl p =>
          dsimp only [eval] at hz
          exact False.elim (Set.disjoint_left.mp hd₁
            (mem_fundamentalPointSet_iff.mpr (hz ▸ isFundamentalPoint_fundamentalPoint i)) p.2)
        | inr s' =>
          cases s' with
          | inl p =>
            dsimp only [eval] at hz
            exact False.elim (Set.disjoint_left.mp hd₂
              (mem_fundamentalPointSet_iff.mpr (hz ▸ isFundamentalPoint_fundamentalPoint i)) p.2)
          | inr p =>
            dsimp only [eval] at hz
            exact False.elim (Set.disjoint_left.mp hd₃
              (mem_fundamentalPointSet_iff.mpr (hz ▸ isFundamentalPoint_fundamentalPoint i)) p.2)
    let P_pred : (Fin 3 × Fin y) ⊕ (G₁ ⊕ G₂ ⊕ G₃) → Prop :=
      fun z ↦ eval z = fundamentalPoint F i
    have hsub : {z // P_pred z} ≃ Fin y :=
      { toFun := fun ⟨z, hz⟩ ↦ (h_inl z hz).choose
        invFun := fun r ↦ ⟨Sum.inl (i, r), rfl⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (h_inl z hz).choose_spec.symm
        right_inv := fun r ↦ by
          have hspec := (h_inl (Sum.inl (i, r)) rfl).choose_spec
          exact Prod.mk.inj (Sum.inl.inj hspec.symm) |>.2 }
    exact (Nat.card_congr ((Equiv.subtypeEquiv e fun j ↦ by rw [hG_eq]).trans hsub)).trans
      (Nat.card_fin y)
  · intro P hP
    let Q_pred : (Fin 3 × Fin y) ⊕ (G₁ ⊕ G₂ ⊕ G₃) → Prop := fun z ↦ eval z = P
    have hnotF : ∀ i' : Fin 3, fundamentalPoint F i' ≠ P := fun i' hEq ↦ by
      have hmemF : P ∈ fundamentalPointSet F 3 :=
        mem_fundamentalPointSet_iff.mpr (hEq ▸ isFundamentalPoint_fundamentalPoint i')
      rcases hP with (h | h | h)
      · exact Set.disjoint_left.mp hd₁ hmemF h
      · exact Set.disjoint_left.mp hd₂ hmemF h
      · exact Set.disjoint_left.mp hd₃ hmemF h
    have hex : ∃ z₀, eval z₀ = P ∧ ∀ z, eval z = P → z = z₀ := by
      rcases hP with (hP1 | hP2 | hP3)
      · refine ⟨Sum.inr (Sum.inl ⟨P, hP1⟩), rfl, ?_⟩
        rintro (⟨i', _⟩ | ⟨p⟩ | ⟨p⟩ | ⟨p⟩) hp' <;> dsimp only [eval] at hp'
        · exact False.elim (hnotF i' hp')
        · exact congr_arg (Sum.inr ∘ Sum.inl) (Subtype.ext hp')
        · exact False.elim (Finset.disjoint_left.mp hd12 hP1 (hp' ▸ p.2))
        · exact False.elim (Finset.disjoint_left.mp hd31 (hp' ▸ p.2) hP1)
      · refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨P, hP2⟩)), rfl, ?_⟩
        rintro (⟨i', _⟩ | ⟨p⟩ | ⟨p⟩ | ⟨p⟩) hp' <;> dsimp only [eval] at hp'
        · exact False.elim (hnotF i' hp')
        · exact False.elim (Finset.disjoint_left.mp hd12 (hp' ▸ p.2) hP2)
        · exact congr_arg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Subtype.ext hp')
        · exact False.elim (Finset.disjoint_left.mp hd23 hP2 (hp' ▸ p.2))
      · refine ⟨Sum.inr (Sum.inr (Sum.inr ⟨P, hP3⟩)), rfl, ?_⟩
        rintro (⟨i', _⟩ | ⟨p⟩ | ⟨p⟩ | ⟨p⟩) hp' <;> dsimp only [eval] at hp'
        · exact False.elim (hnotF i' hp')
        · exact False.elim (Finset.disjoint_left.mp hd31 hP3 (hp' ▸ p.2))
        · exact False.elim (Finset.disjoint_left.mp hd23 (hp' ▸ p.2) hP3)
        · exact congr_arg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Subtype.ext hp')
    rcases hex with ⟨z₀, hz₀, huniq⟩
    have hu : {z // Q_pred z} ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨z₀, hz₀⟩,
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (huniq z hz).symm, right_inv := fun ⟨⟩ ↦ rfl }
    exact (Nat.card_congr ((Equiv.subtypeEquiv e fun j ↦ by rw [hG_eq]).trans hu)).trans
      Nat.card_unique

/-- Unconditional prime-field balanced quasi-arc multiset $\mathcal{G}_{x, y}$ over
$\mathbb{F}_p$ ($p \ge 2x + 3$ prime). -/
noncomputable def canonicalBalancedQuasiArcMult (x y : ℕ) :
    Fin (3 * x + 3 * y) → PG 3 (ZMod (oddPrimeForWeight x)) :=
  quasiArcMultisetOfPartition (canonicalBalancedQuasiArcPartition x) y

theorem canonicalBalancedQuasiArcMult_def (x y : ℕ) :
    canonicalBalancedQuasiArcMult x y =
      quasiArcMultisetOfPartition (canonicalBalancedQuasiArcPartition x) y := by
  rfl

theorem isBalancedQuasiArcMultiset_canonicalBalancedQuasiArcMult (x y : ℕ) :
    IsBalancedQuasiArcMultiset (canonicalBalancedQuasiArcMult x y) :=
  isBalancedQuasiArcMultiset_quasiArcMultisetOfPartition (canonicalBalancedQuasiArcPartition x) y

/-- For $y \ge 1$, every balanced quasi-arc multiset $\mathcal{G}_{x, y}$ has full projective
rank $3$. -/
theorem IsBalancedQuasiArcMultiset.hasFullProjectiveRank {F : Type*} [Field F] {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hy : 1 ≤ y) (hG : IsBalancedQuasiArcMultiset G) :
    HasFullProjectiveRank G := by
  rcases hG with ⟨_, _, _, _, _, _, hcardF, _⟩
  rw [hasFullProjectiveRank_def]
  refine Set.eq_univ_of_univ_subset
    (projectiveSpan_range_fundamentalPoint (F := F) (k := 3) ▸ projectiveSpan_mono ?_)
  rintro _ ⟨i, rfl⟩
  have hpos : 0 < Nat.card {j : Fin (3 * x + 3 * y) // G j = fundamentalPoint F i} := by
    rw [hcardF i]; omega
  rcases Nat.card_pos_iff.mp hpos with ⟨⟨j, hj⟩⟩
  exact ⟨j, hj⟩

end MultisetDefinition

section CyclicSymmetryMult

private def cycFin3Mult : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def linearEquivOfPermMult {F : Type*} [Field F] (σ : Fin 3 ≃ Fin 3) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun v j := v (σ.symm j)
  invFun v j := v (σ j)
  left_inv v := funext fun j ↦ by simp
  right_inv v := funext fun j ↦ by simp
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl

private lemma map_symm_map_pgMult {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (P : PG 3 F) :
    Projectivization.map e.symm.toLinearMap e.symm.injective
      (Projectivization.map e.toLinearMap e.injective P) = P := by
  conv_lhs => rw [← P.mk_rep]
  rw [Projectivization.map_mk, Projectivization.map_mk]
  conv_rhs => rw [← P.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨1, by simp⟩

private noncomputable def pgEquivOfLinearMult {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) : PG 3 F ≃ PG 3 F where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv := map_symm_map_pgMult e
  right_inv := map_symm_map_pgMult e.symm

private lemma coe_pgEquivOfLinearMult {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    ⇑(pgEquivOfLinearMult e) = Projectivization.map e.toLinearMap e.injective := rfl

private lemma pgEquivOfLinearMult_apply {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (P : PG 3 F) :
    pgEquivOfLinearMult e P = Projectivization.map e.toLinearMap e.injective P := rfl

private lemma pgEquivOfLinearMult_perm_fundamentalPoint {F : Type*} [Field F]
    (σ : Fin 3 ≃ Fin 3) (i : Fin 3) :
    pgEquivOfLinearMult (linearEquivOfPermMult (F := F) σ) (fundamentalPoint F i) =
      fundamentalPoint F (σ i) := by
  rw [pgEquivOfLinearMult_apply, fundamentalPoint_def, fundamentalPoint_def,
    Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨1, funext fun j ↦ ?_⟩
  simp only [linearEquivOfPermMult, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
  by_cases hj : j = σ i
  · subst hj; simp
  · have hne : σ.symm j ≠ i := fun h ↦ hj (by rw [← h, σ.apply_symm_apply])
    simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]

private lemma image_pgEquivOfLinearMult_projectiveSpan {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (A : Set (PG 3 F)) :
    pgEquivOfLinearMult e '' projectiveSpan A = projectiveSpan (pgEquivOfLinearMult e '' A) := by
  rw [coe_pgEquivOfLinearMult, image_projectivizationMap_projectiveSpan]

private lemma image_pgEquivOfLinearMult_projectiveLine {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (P₁ P₂ : PG 3 F) :
    pgEquivOfLinearMult e '' projectiveLine P₁ P₂ =
      projectiveLine (pgEquivOfLinearMult e P₁) (pgEquivOfLinearMult e P₂) := by
  rw [coe_pgEquivOfLinearMult, image_projectivizationMap_projectiveLine]

private lemma alpha_comp_pgEquivOfLinearMult {F : Type*} [Field F] {n : ℕ}
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (G : Fin n → PG 3 F) (P : PG 3 F) (s : ℕ) :
    alpha (fun j ↦ pgEquivOfLinearMult e (G j)) (pgEquivOfLinearMult e P) s = alpha G P s := by
  classical
  let φ := pgEquivOfLinearMult e
  rw [alpha_def, alpha_def]
  refine congr_arg Finset.card (Finset.filter_congr fun S _ ↦ ?_)
  have himg := image_pgEquivOfLinearMult_projectiveSpan e (G '' (S : Set (Fin n)))
  have hcomp : (fun j ↦ φ (G j)) '' (S : Set (Fin n)) =
      pgEquivOfLinearMult e '' (G '' (S : Set (Fin n))) :=
    (Set.image_image φ G (S : Set (Fin n))).symm
  rw [hcomp, ← himg]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ Set.mem_image_of_mem _ hmem⟩
  rcases hmem with ⟨Q, hQ, hQP⟩
  exact φ.injective hQP ▸ hQ

private lemma isBalancedQuasiArcMultiset_cyc {F : Type*} [Field F] {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) :
    IsBalancedQuasiArcMultiset
      (fun j ↦ pgEquivOfLinearMult (linearEquivOfPermMult cycFin3Mult) (G j)) := by
  classical
  let e := linearEquivOfPermMult (F := F) cycFin3Mult
  let φ := pgEquivOfLinearMult e
  rcases hG with ⟨G₀, G₁, G₂, G₃, hp, hGmem, hcardF, hcardN⟩
  rcases isBalancedQuasiArcPartition_iff_span_eq_univ.mp hp with
    ⟨hG₀, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hspan⟩
  have hφ0 : φ (fundamentalPoint F 0) = fundamentalPoint F 1 :=
    pgEquivOfLinearMult_perm_fundamentalPoint cycFin3Mult 0
  have hφ1 : φ (fundamentalPoint F 1) = fundamentalPoint F 2 :=
    pgEquivOfLinearMult_perm_fundamentalPoint cycFin3Mult 1
  have hφ2 : φ (fundamentalPoint F 2) = fundamentalPoint F 0 :=
    pgEquivOfLinearMult_perm_fundamentalPoint cycFin3Mult 2
  have hFimg : φ '' fundamentalPointSet F 3 = fundamentalPointSet F 3 := by
    ext P
    simp only [Set.mem_image, mem_fundamentalPointSet_iff, isFundamentalPoint_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨cycFin3Mult i, pgEquivOfLinearMult_perm_fundamentalPoint cycFin3Mult i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fundamentalPoint F (cycFin3Mult.symm i), ⟨cycFin3Mult.symm i, rfl⟩,
        by rw [pgEquivOfLinearMult_perm_fundamentalPoint, cycFin3Mult.apply_symm_apply]⟩
  have hL12 : φ '' fundamentalLine12 F = fundamentalLine23 F := by
    rw [fundamentalLine12_def, fundamentalLine23_def, image_pgEquivOfLinearMult_projectiveLine,
      hφ0, hφ1]
  have hL23 : φ '' fundamentalLine23 F = fundamentalLine31 F := by
    rw [fundamentalLine23_def, fundamentalLine31_def, image_pgEquivOfLinearMult_projectiveLine,
      hφ1, hφ2]
  have hL31 : φ '' fundamentalLine31 F = fundamentalLine12 F := by
    rw [fundamentalLine31_def, fundamentalLine12_def, image_pgEquivOfLinearMult_projectiveLine,
      hφ2, hφ0]
  have hcoe_map : ∀ U : Finset (PG 3 F),
      (U.map φ.toEmbedding : Set (PG 3 F)) = φ '' (U : Set (PG 3 F)) := fun U ↦ by
    simp [Finset.coe_map]
  refine ⟨G₀.map φ.toEmbedding, G₃.map φ.toEmbedding, G₁.map φ.toEmbedding,
    G₂.map φ.toEmbedding, isBalancedQuasiArcPartition_iff_span_eq_univ.mpr
      ⟨?_, ?_, ?_, ?_, by simpa, by simpa, by simpa, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hcoe_map, hcoe_map, hcoe_map, hcoe_map, hG₀, Set.image_union, Set.image_union,
      Set.image_union, hFimg]
    ac_rfl
  · rw [hcoe_map, ← hFimg]; exact Set.disjoint_image_of_injective φ.injective hd₃
  · rw [hcoe_map, ← hFimg]; exact Set.disjoint_image_of_injective φ.injective hd₁
  · rw [hcoe_map, ← hFimg]; exact Set.disjoint_image_of_injective φ.injective hd₂
  · rw [hcoe_map, ← hL31]; exact Set.image_mono hs₃
  · rw [hcoe_map, ← hL12]; exact Set.image_mono hs₁
  · rw [hcoe_map, ← hL23]; exact Set.image_mono hs₂
  · intro Q₁ hQ₁ Q₂ hQ₂ Q₃ hQ₃
    rcases Finset.mem_map.mp hQ₁ with ⟨P₃, hP₃, rfl⟩
    rcases Finset.mem_map.mp hQ₂ with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_map.mp hQ₃ with ⟨P₂, hP₂, rfl⟩
    have himg := image_pgEquivOfLinearMult_projectiveSpan e ({P₁, P₂, P₃} : Set (PG 3 F))
    rw [hspan P₁ hP₁ P₂ hP₂ P₃ hP₃, Set.image_univ_of_surjective φ.surjective, Set.image_insert_eq,
      Set.image_insert_eq, Set.image_singleton] at himg
    have hset : ({φ P₃, φ P₁, φ P₂} : Set (PG 3 F)) = {φ P₁, φ P₂, φ P₃} := by
      ext R; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    simp only [Equiv.coe_toEmbedding]
    rw [hset, ← himg]
  · intro j
    exact Finset.mem_map.mpr ⟨G j, hGmem j, rfl⟩
  · intro i
    have hpre : fundamentalPoint F i = φ (fundamentalPoint F (cycFin3Mult.symm i)) := by
      rw [pgEquivOfLinearMult_perm_fundamentalPoint, cycFin3Mult.apply_symm_apply]
    have heq : {j : Fin (3 * x + 3 * y) // φ (G j) = fundamentalPoint F i} ≃
        {j : Fin (3 * x + 3 * y) // G j = fundamentalPoint F (cycFin3Mult.symm i)} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun j ↦ by
        rw [hpre]
        exact ⟨fun h ↦ φ.injective h, fun h ↦ congr_arg φ h⟩
    exact (Nat.card_congr heq).trans (hcardF _)
  · intro Q hQ
    have hQ' : ∃ P, (P ∈ G₁ ∨ P ∈ G₂ ∨ P ∈ G₃) ∧ φ P = Q := by
      rcases hQ with (hQ3 | hQ1 | hQ2)
      · rcases Finset.mem_map.mp hQ3 with ⟨P, hP, rfl⟩; exact ⟨P, Or.inr (Or.inr hP), rfl⟩
      · rcases Finset.mem_map.mp hQ1 with ⟨P, hP, rfl⟩; exact ⟨P, Or.inl hP, rfl⟩
      · rcases Finset.mem_map.mp hQ2 with ⟨P, hP, rfl⟩; exact ⟨P, Or.inr (Or.inl hP), rfl⟩
    rcases hQ' with ⟨P, hP, rfl⟩
    have heq : {j : Fin (3 * x + 3 * y) // φ (G j) = φ P} ≃
        {j : Fin (3 * x + 3 * y) // G j = P} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ ⟨fun h ↦ φ.injective h, fun h ↦ congr_arg φ h⟩
    exact (Nat.card_congr heq).trans (hcardN P hP)

end CyclicSymmetryMult

section Proposition46

variable {F : Type*} [Field F]

private lemma natCard_fiber_eq_card_filter [DecidableEq (PG 3 F)] {n : ℕ}
    (G : Fin n → PG 3 F) (P : PG 3 F) :
    Nat.card {j : Fin n // G j = P} = (Finset.univ.filter (fun j : Fin n ↦ G j = P)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_image_pair_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) :
    ((A ×ˢ B).image (fun p ↦ ({p.1, p.2} : Finset α))).card = A.card * B.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro p₁ hp₁ p₂ hp₂ hEq
  dsimp only at hEq
  rw [Finset.coe_product, Set.mem_prod] at hp₁ hp₂
  have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset α) := hEq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
  have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset α) :=
    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
  rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  exact Prod.ext
    (h1.resolve_right fun h ↦ Finset.disjoint_left.mp hdisj hp₁.1 (h ▸ hp₂.2))
    (h2.resolve_left fun h ↦ Finset.disjoint_left.mp hdisj hp₂.1 (h ▸ hp₁.2))

private lemma card_image_insert_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) (r : ℕ) :
    ((A ×ˢ B.powersetCard r).image (fun p ↦ insert p.1 p.2)).card =
      A.card * Nat.choose B.card r := by
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_powersetCard]
  intro p₁ hp₁ p₂ hp₂ hEq
  dsimp only at hEq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard] at hp₁ hp₂
  have h1 : p₁.1 ∈ insert p₂.1 p₂.2 := hEq ▸ Finset.mem_insert_self _ _
  rw [Finset.mem_insert] at h1
  have ha : p₁.1 = p₂.1 := h1.resolve_right fun h ↦
    Finset.disjoint_left.mp hdisj hp₁.1 (hp₂.2.1 h)
  have hn1 : p₁.1 ∉ p₁.2 := fun h ↦ Finset.disjoint_left.mp hdisj hp₁.1 (hp₁.2.1 h)
  have hn2 : p₂.1 ∉ p₂.2 := fun h ↦ Finset.disjoint_left.mp hdisj hp₂.1 (hp₂.2.1 h)
  have hb : p₁.2 = p₂.2 := by
    have her : (insert p₁.1 p₁.2).erase p₁.1 = (insert p₂.1 p₂.2).erase p₂.1 := by
      rw [hEq, ha]
    rwa [Finset.erase_insert hn1, Finset.erase_insert hn2] at her
  exact Prod.ext ha hb

private lemma preimage_nonFund_props [DecidableEq (PG 3 F)] {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} {G₁ G₂ G₃ : Finset (PG 3 F)}
    (hcardN : ∀ P : PG 3 F, P ∈ G₁ ∨ P ∈ G₂ ∨ P ∈ G₃ →
      Nat.card {j : Fin (3 * x + 3 * y) // G j = P} = 1)
    {U : Finset (PG 3 F)} (hU : ∀ P ∈ U, P ∈ G₁ ∨ P ∈ G₂ ∨ P ∈ G₃) :
    (Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j ∈ U)).card = U.card ∧
      Set.InjOn G (Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j ∈ U) : Set _) := by
  let pre := Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j ∈ U)
  have hinj : Set.InjOn G (pre : Set (Fin (3 * x + 3 * y))) := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
    have hP := hU (G j₁) (Finset.mem_filter.mp hj₁).2
    have h1 : (Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = G j₁)).card ≤ 1 := by
      rw [← natCard_fiber_eq_card_filter G (G j₁), hcardN (G j₁) hP]
    exact Finset.card_le_one.mp h1 j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩)
  have himg : pre.image G = U := by
    ext P
    simp only [pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hPU ↦ ?_⟩
    have hpos : 0 < (Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = P)).card := by
      rw [← natCard_fiber_eq_card_filter G P, hcardN P (hU P hPU)]; omega
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2 ▸ hPU, (Finset.mem_filter.mp hj).2⟩
  exact ⟨(Finset.card_image_of_injOn hinj).symm.trans (congr_arg Finset.card himg), hinj⟩

private lemma mem_projectiveSpan_pair_of_subset_line {n : ℕ} (G : Fin n → PG 3 F)
    {ℓ : Set (PG 3 F)} (hℓ : IsProjectiveLine ℓ) {P : PG 3 F} (hPℓ : P ∈ ℓ)
    {a b : Fin n} (ha : G a ∈ ℓ) (hb : G b ∈ ℓ) (hGab : G a ≠ G b) :
    P ∈ projectiveSpan (G '' (({a, b} : Finset (Fin n)) : Set (Fin n))) := by
  have himg : G '' (({a, b} : Finset (Fin n)) : Set (Fin n)) = {G a, G b} := by
    simp [Set.image_insert_eq]
  rw [himg, ← projectiveLine_def, projectiveLine_eq_of_isProjectiveLine hℓ hGab ha hb]
  exact hPℓ

private lemma subset_fundamentalLine23_of_triple_notMem_span {G₀ G₁ G₂ G₃ : Finset (PG 3 F)}
    {x : ℕ} (hp : IsBalancedQuasiArcPartition G₀ G₁ G₂ G₃ x) {U : Finset (PG 3 F)}
    (hU_sub : U ⊆ G₀) (hU3 : 3 ≤ U.card)
    (hnot : fundamentalPoint F 0 ∉ projectiveSpan (U : Set (PG 3 F))) :
    ∀ P ∈ U, P ∈ fundamentalLine23 F := by
  rcases (isBalancedQuasiArcPartition_def G₀ G₁ G₂ G₃ x).mp hp with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hline⟩
  obtain ⟨A, hAU, B, hBU, C, hCU, hAB, hAC, hBC⟩ := Finset.two_lt_card.mp (by omega : 2 < U.card)
  have hcol : ∀ X ∈ U, ∀ Y ∈ U, ∀ Z ∈ U, X ≠ Y → X ≠ Z → Y ≠ Z →
      ∃ ℓ : Set (PG 3 F), IsProjectiveLine ℓ ∧ ({X, Y, Z} : Set (PG 3 F)) ⊆ ℓ := by
    intro X hXU Y hYU Z hZU hXY hXZ hYZ
    by_contra hno
    have huniv : projectiveSpan ({X, Y, Z} : Set (PG 3 F)) = Set.univ :=
      projectiveSpan_triple_eq_univ_iff.mpr ⟨hXY, hXZ, hYZ, hno⟩
    have hsub : ({X, Y, Z} : Set (PG 3 F)) ⊆ (U : Set (PG 3 F)) := by
      intro R hR
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
      rcases hR with (rfl | rfl | rfl) <;> exact Finset.mem_coe.mpr ‹_›
    exact hnot (projectiveSpan_mono hsub (huniv ▸ Set.mem_univ _))
  obtain ⟨ℓ, hℓ, hABC⟩ := hcol A hAU B hBU C hCU hAB hAC hBC
  have hℓ_eq : ℓ = projectiveLine A B :=
    (projectiveLine_eq_of_isProjectiveLine hℓ hAB (hABC (by simp)) (hABC (by simp))).symm
  have hUℓ : (U : Set (PG 3 F)) ⊆ ℓ := by
    intro D hDU
    by_cases hDA : D = A
    · subst hDA; exact hABC (by simp)
    · by_cases hDB : D = B
      · subst hDB; exact hABC (by simp)
      · obtain ⟨ℓ', hℓ', hABD⟩ := hcol A hAU B hBU D hDU hAB (Ne.symm hDA) (Ne.symm hDB)
        have hℓ'_eq : ℓ' = projectiveLine A B :=
          (projectiveLine_eq_of_isProjectiveLine hℓ' hAB (hABD (by simp)) (hABD (by simp))).symm
        rw [hℓ_eq, ← hℓ'_eq]; exact hABD (by simp)
  have hfund : IsFundamentalLine F ℓ := by
    by_contra hnf
    have := hline ℓ hℓ hnf U hU_sub hUℓ
    omega
  have hAB_span : projectiveLine A B ⊆ projectiveSpan (U : Set (PG 3 F)) := by
    rw [projectiveLine_def]
    refine projectiveSpan_mono fun R hR ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with (rfl | rfl) <;> exact Finset.mem_coe.mpr ‹_›
  rcases isFundamentalLine_iff.mp hfund with (hEq | hEq | hEq)
  · exact False.elim (hnot (hAB_span (hℓ_eq ▸ hEq ▸ (by
      rw [fundamentalLine12_def]; exact left_mem_projectiveLine _ _))))
  · exact fun P hPU ↦ hEq ▸ hUℓ (Finset.mem_coe.mpr hPU)
  · exact False.elim (hnot (hAB_span (hℓ_eq ▸ hEq ▸ (by
      rw [fundamentalLine31_def]; exact right_mem_projectiveLine _ _))))

private lemma alpha_fundamentalPoint_zero_one_mult {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) :
    alpha G (fundamentalPoint F 0) 1 = y := by
  classical
  rcases hG with ⟨_, _, _, _, _, _, hcardF, _⟩
  let E₀ : PG 3 F := fundamentalPoint F 0
  let F₀ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j = E₀)
  have hF₀_card : F₀.card = y := by rw [← natCard_fiber_eq_card_filter G E₀, hcardF 0]
  rw [alpha_def]
  have hfilt : ((Finset.univ : Finset (Fin (3 * x + 3 * y))).powersetCard 1).filter
      (fun S : Finset (Fin (3 * x + 3 * y)) ↦
        E₀ ∈ projectiveSpan (G '' (S : Set (Fin (3 * x + 3 * y))))) =
      F₀.image (fun j ↦ ({j} : Finset (Fin (3 * x + 3 * y)))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    refine ⟨fun ⟨hSc, hspan⟩ ↦ ?_, ?_⟩
    · rcases Finset.card_eq_one.mp hSc with ⟨j, rfl⟩
      rw [Finset.coe_singleton, Set.image_singleton, projectiveSpan_singleton,
        Set.mem_singleton_iff] at hspan
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspan.symm⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Finset.card_singleton j, ?_⟩
      rw [Finset.coe_singleton, Set.image_singleton, projectiveSpan_singleton,
        Set.mem_singleton_iff]
      exact (Finset.mem_filter.mp hj).2.symm
  rw [hfilt, Finset.card_image_of_injective _ Finset.singleton_injective, hF₀_card]

private lemma line_pair_family_props {n : ℕ}
    {G : Fin n → PG 3 F} {E₀ : PG 3 F} {ℓ : Set (PG 3 F)} (hℓ : IsProjectiveLine ℓ)
    (hE₀ : E₀ ∈ ℓ) {F_pt N_pt : Finset (Fin n)} {H : Finset (PG 3 F)}
    (hdisj_FN : Disjoint F_pt N_pt) (hF_pt : ∀ j ∈ F_pt, G j ∈ ℓ ∧ G j ∉ H)
    (hN_pt : ∀ j ∈ N_pt, G j ∈ H) (hH_sub : (H : Set (PG 3 F)) ⊆ ℓ)
    (hN_inj : Set.InjOn G (N_pt : Set (Fin n))) :
    (((F_pt ×ˢ N_pt).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))) ∪
        N_pt.powersetCard 2).card = F_pt.card * N_pt.card + Nat.choose N_pt.card 2 ∧
      ∀ S ∈ ((F_pt ×ˢ N_pt).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))) ∪
          N_pt.powersetCard 2,
        S.card = 2 ∧ S ⊆ F_pt ∪ N_pt ∧ E₀ ∈ projectiveSpan (G '' (S : Set (Fin n))) := by
  classical
  have hdisj_fams : Disjoint
      ((F_pt ×ˢ N_pt).image (fun p ↦ ({p.1, p.2} : Finset (Fin n))))
      (N_pt.powersetCard 2) := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, hab, rfl⟩
    exact Finset.disjoint_left.mp hdisj_FN (Finset.mem_product.mp hab).1
      ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self a {b}))
  refine ⟨?_, fun S hS ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_fams, card_image_pair_of_disjoint hdisj_FN,
      Finset.card_powersetCard]
  · rcases Finset.mem_union.mp hS with (h1 | h2)
    · rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_product] at hab
      refine ⟨Finset.card_pair fun h ↦ Finset.disjoint_left.mp hdisj_FN hab.1 (h ▸ hab.2),
        fun r hr ↦ ?_,
        mem_projectiveSpan_pair_of_subset_line G hℓ hE₀ (hF_pt a hab.1).1
          (hH_sub (hN_pt b hab.2)) fun hEq ↦ (hF_pt a hab.1).2 (hEq ▸ hN_pt b hab.2)⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with (rfl | rfl)
      · exact Finset.mem_union_left _ hab.1
      · exact Finset.mem_union_right _ hab.2
    · rcases Finset.mem_powersetCard.mp h2 with ⟨hsub, hSc⟩
      refine ⟨hSc, hsub.trans Finset.subset_union_right, ?_⟩
      rcases Finset.card_eq_two.mp hSc with ⟨a, b, hab, rfl⟩
      have ha : a ∈ N_pt := hsub (Finset.mem_insert_self a {b})
      have hb : b ∈ N_pt := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      exact mem_projectiveSpan_pair_of_subset_line G hℓ hE₀
        (hH_sub (hN_pt a ha)) (hH_sub (hN_pt b hb)) fun hEq ↦ hab (hN_inj ha hb hEq)

private lemma alpha_fundamentalPoint_zero_two_mult {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) :
    alpha G (fundamentalPoint F 0) 2 =
      2 * (x * y + Nat.choose x 2) + y * (3 * x + 2 * y) + y * (y - 1) / 2 := by
  classical
  rcases hG with ⟨G₀, G₁, G₂, G₃, hp, hGmem, hcardF, hcardN⟩
  rcases (isBalancedQuasiArcPartition_def G₀ G₁ G₂ G₃ x).mp hp with
    ⟨hG₀, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hline⟩
  let E₀ : PG 3 F := fundamentalPoint F 0
  let E₁ : PG 3 F := fundamentalPoint F 1
  let E₂ : PG 3 F := fundamentalPoint F 2
  let F₀ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j = E₀)
  let F₁ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j = E₁)
  let F₂ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j = E₂)
  let N₁ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j ∈ G₁)
  let N₃ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j ∈ G₃)
  have hF₀_card : F₀.card = y := by rw [← natCard_fiber_eq_card_filter G E₀, hcardF 0]
  have hF₁_card : F₁.card = y := by rw [← natCard_fiber_eq_card_filter G E₁, hcardF 1]
  have hF₂_card : F₂.card = y := by rw [← natCard_fiber_eq_card_filter G E₂, hcardF 2]
  obtain ⟨hN₁_card, hN₁_inj⟩ := preimage_nonFund_props hcardN (U := G₁) fun _ h ↦ Or.inl h
  obtain ⟨hN₃_card, hN₃_inj⟩ :=
    preimage_nonFund_props hcardN (U := G₃) fun _ h ↦ Or.inr (Or.inr h)
  have hF₀c_card : F₀ᶜ.card = 3 * x + 2 * y := by
    rw [Finset.card_compl, Fintype.card_fin, hF₀_card]; omega
  have hnot_inter : ∀ {Q : PG 3 F} {L₁ L₂ : Set (PG 3 F)} {m : Fin 3},
      L₁ ∩ L₂ = {fundamentalPoint F m} → Q ∈ L₁ → Q ∈ L₂ → Q = fundamentalPoint F m :=
    fun hI h1 h2 ↦ Set.mem_singleton_iff.mp (hI.subset ⟨h1, h2⟩)
  have hdisj_F₁_N₁ : Disjoint F₁ N₁ := Finset.disjoint_left.mpr fun j h1 h2 ↦
    Set.disjoint_left.mp hd₁
      (mem_fundamentalPointSet_iff.mpr ((Finset.mem_filter.mp h1).2 ▸
        isFundamentalPoint_fundamentalPoint 1)) (Finset.mem_filter.mp h2).2
  have hdisj_F₂_N₃ : Disjoint F₂ N₃ := Finset.disjoint_left.mpr fun j h1 h2 ↦
    Set.disjoint_left.mp hd₃
      (mem_fundamentalPointSet_iff.mpr ((Finset.mem_filter.mp h1).2 ▸
        isFundamentalPoint_fundamentalPoint 2)) (Finset.mem_filter.mp h2).2
  have hdisj_12_31 : Disjoint (F₁ ∪ N₁) (F₂ ∪ N₃) := Finset.disjoint_left.mpr fun j ha hb ↦ by
    have haL : G j ∈ fundamentalLine12 F := by
      rcases Finset.mem_union.mp ha with (h1 | h2)
      · rw [(Finset.mem_filter.mp h1).2, fundamentalLine12_def]; exact right_mem_projectiveLine _ _
      · exact hs₁ (Finset.mem_filter.mp h2).2
    have hbL : G j ∈ fundamentalLine31 F := by
      rcases Finset.mem_union.mp hb with (h1 | h2)
      · rw [(Finset.mem_filter.mp h1).2, fundamentalLine31_def]; exact left_mem_projectiveLine _ _
      · exact hs₃ (Finset.mem_filter.mp h2).2
    have hE0 := hnot_inter fundamentalLine31_inter_fundamentalLine12 hbL haL
    rcases Finset.mem_union.mp ha with (h1 | h2)
    · exact fundamentalPoint_injective.ne (by decide : (1 : Fin 3) ≠ 0)
        ((Finset.mem_filter.mp h1).2.symm.trans hE0)
    · exact Set.disjoint_left.mp hd₁
        (mem_fundamentalPointSet_iff.mpr (hE0 ▸ isFundamentalPoint_fundamentalPoint 0))
        (Finset.mem_filter.mp h2).2
  let FamA := F₀.powersetCard 2
  let FamB := (F₀ ×ˢ F₀ᶜ).image (fun p ↦ ({p.1, p.2} : Finset (Fin (3 * x + 3 * y))))
  let FamC1 := ((F₁ ×ˢ N₁).image (fun p ↦ ({p.1, p.2} : Finset (Fin (3 * x + 3 * y))))) ∪
    N₁.powersetCard 2
  let FamC2 := ((F₂ ×ˢ N₃).image (fun p ↦ ({p.1, p.2} : Finset (Fin (3 * x + 3 * y))))) ∪
    N₃.powersetCard 2
  have hE0_L12 : E₀ ∈ fundamentalLine12 F := by
    rw [fundamentalLine12_def]; exact left_mem_projectiveLine _ _
  have hE0_L31 : E₀ ∈ fundamentalLine31 F := by
    rw [fundamentalLine31_def]; exact right_mem_projectiveLine _ _
  have hmem_F1N1 : ∀ j ∈ F₁ ∪ N₁, G j ∈ fundamentalLine12 F ∧ G j ≠ E₀ := by
    intro j hj
    rcases Finset.mem_union.mp hj with (h1 | h2)
    · rw [(Finset.mem_filter.mp h1).2]
      exact ⟨by rw [fundamentalLine12_def]; exact right_mem_projectiveLine _ _,
        fundamentalPoint_injective.ne (by decide)⟩
    · have hG1 := (Finset.mem_filter.mp h2).2
      exact ⟨hs₁ hG1, fun hEq ↦ Set.disjoint_left.mp hd₁
        (mem_fundamentalPointSet_iff.mpr (hEq ▸ isFundamentalPoint_fundamentalPoint 0)) hG1⟩
  have hmem_F2N3 : ∀ j ∈ F₂ ∪ N₃, G j ∈ fundamentalLine31 F ∧ G j ≠ E₀ := by
    intro j hj
    rcases Finset.mem_union.mp hj with (h1 | h2)
    · rw [(Finset.mem_filter.mp h1).2]
      exact ⟨by rw [fundamentalLine31_def]; exact left_mem_projectiveLine _ _,
        fundamentalPoint_injective.ne (by decide)⟩
    · have hG3 := (Finset.mem_filter.mp h2).2
      exact ⟨hs₃ hG3, fun hEq ↦ Set.disjoint_left.mp hd₃
        (mem_fundamentalPointSet_iff.mpr (hEq ▸ isFundamentalPoint_fundamentalPoint 0)) hG3⟩
  obtain ⟨hC1_card, hC1_props⟩ := line_pair_family_props isProjectiveLine_fundamentalLine12
    hE0_L12 hdisj_F₁_N₁
    (fun j hj ↦ ⟨(hmem_F1N1 j (Finset.mem_union_left _ hj)).1, fun hG1 ↦
      Set.disjoint_left.mp hd₁ (mem_fundamentalPointSet_iff.mpr
        ((Finset.mem_filter.mp hj).2 ▸ isFundamentalPoint_fundamentalPoint 1)) hG1⟩)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2) hs₁ hN₁_inj
  obtain ⟨hC2_card, hC2_props⟩ := line_pair_family_props isProjectiveLine_fundamentalLine31
    hE0_L31 hdisj_F₂_N₃
    (fun j hj ↦ ⟨(hmem_F2N3 j (Finset.mem_union_left _ hj)).1, fun hG3 ↦
      Set.disjoint_left.mp hd₃ (mem_fundamentalPointSet_iff.mpr
        ((Finset.mem_filter.mp hj).2 ▸ isFundamentalPoint_fundamentalPoint 2)) hG3⟩)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2) hs₃ hN₃_inj
  have hfilt : ((Finset.univ : Finset (Fin (3 * x + 3 * y))).powersetCard 2).filter
      (fun S : Finset (Fin (3 * x + 3 * y)) ↦
        E₀ ∈ projectiveSpan (G '' (S : Set (Fin (3 * x + 3 * y))))) =
      FamA ∪ FamB ∪ FamC1 ∪ FamC2 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_union]
    refine ⟨fun ⟨hSc, hspan⟩ ↦ ?_, ?_⟩
    · by_cases hA : S ⊆ F₀
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_powersetCard.mpr ⟨hA, hSc⟩)))
      · rcases Finset.card_eq_two.mp hSc with ⟨j₁, j₂, hj12, rfl⟩
        by_cases hj1 : j₁ ∈ F₀
        · have hj2 : j₂ ∈ F₀ᶜ := Finset.mem_compl.mpr fun h2 ↦ hA fun r hr ↦ by
            rw [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with (rfl | rfl) <;> assumption
          exact Or.inl (Or.inl (Or.inr
            (Finset.mem_image.mpr ⟨(j₁, j₂), Finset.mem_product.mpr ⟨hj1, hj2⟩, rfl⟩)))
        · by_cases hj2 : j₂ ∈ F₀
          · exact Or.inl (Or.inl (Or.inr
              (Finset.mem_image.mpr ⟨(j₂, j₁),
                Finset.mem_product.mpr ⟨hj2, Finset.mem_compl.mpr hj1⟩,
                Finset.pair_comm j₂ j₁⟩)))
          · have hG1_ne : G j₁ ≠ E₀ := fun h ↦ hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hG2_ne : G j₂ ≠ E₀ := fun h ↦ hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hG12_ne : G j₁ ≠ G j₂ := by
              intro hEq
              have himg : G '' (({j₁, j₂} : Finset (Fin (3 * x + 3 * y))) : Set _) = {G j₁} := by
                ext Q; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
                  Set.mem_insert_iff, Set.mem_singleton_iff]
                exact ⟨by rintro ⟨r, rfl | rfl, rfl⟩; exacts [rfl, hEq.symm],
                  fun h ↦ ⟨j₁, Or.inl rfl, h.symm⟩⟩
              rw [himg, projectiveSpan_singleton, Set.mem_singleton_iff] at hspan
              exact hG1_ne hspan.symm
            let ℓ := projectiveLine (G j₁) (G j₂)
            have hℓ : IsProjectiveLine ℓ := isProjectiveLine_projectiveLine hG12_ne
            have hfund : IsFundamentalLine F ℓ := by
              by_contra hnf
              let T : Finset (PG 3 F) := {E₀, G j₁, G j₂}
              have hTG : T ⊆ G₀ := fun R hR ↦ by
                simp only [T, Finset.mem_insert, Finset.mem_singleton] at hR
                rcases hR with (rfl | rfl | rfl)
                · rw [← Finset.mem_coe, hG₀]
                  exact Or.inl (Or.inl (Or.inl (mem_fundamentalPointSet_iff.mpr
                    (isFundamentalPoint_fundamentalPoint 0))))
                · exact hGmem j₁
                · exact hGmem j₂
              have hTℓ : (T : Set (PG 3 F)) ⊆ ℓ := fun R hR ↦ by
                simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at hR
                rcases hR with (hR | hR | hR)
                · rw [hR]; simpa [ℓ, projectiveLine_def] using hspan
                · rw [hR]; exact left_mem_projectiveLine _ _
                · rw [hR]; exact right_mem_projectiveLine _ _
              have hTc : T.card = 3 := by
                rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hG1_ne.symm, hG2_ne.symm⟩),
                  Finset.card_pair hG12_ne]
              have := hline ℓ hℓ hnf T hTG hTℓ
              omega
            have hclassify : ∀ j, G j ≠ E₀ →
                (G j ∈ fundamentalLine12 F → j ∈ F₁ ∪ N₁) ∧
                (G j ∈ fundamentalLine31 F → j ∈ F₂ ∪ N₃) := by
              intro j hne0
              have hm : G j ∈ (G₀ : Set (PG 3 F)) := Finset.mem_coe.mpr (hGmem j)
              rw [hG₀] at hm
              refine ⟨fun h12 ↦ ?_, fun h31 ↦ ?_⟩
              · rcases hm with (((hF | h1) | h2) | h3)
                · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hF) with ⟨m, hm'⟩
                  fin_cases m
                  · exact False.elim (hne0 hm')
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)
                  · exact False.elim (fundamentalPoint_injective.ne (by decide)
                      (hnot_inter fundamentalLine31_inter_fundamentalLine12
                        (by rw [fundamentalLine31_def]; exact left_mem_projectiveLine _ _)
                        (hm' ▸ h12)))
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                · exact False.elim (Set.disjoint_left.mp hd₂ (mem_fundamentalPointSet_iff.mpr
                    (hnot_inter fundamentalLine12_inter_fundamentalLine23 h12 (hs₂ h2) ▸
                      isFundamentalPoint_fundamentalPoint 1)) h2)
                · exact False.elim (hne0
                    (hnot_inter fundamentalLine31_inter_fundamentalLine12 (hs₃ h3) h12))
              · rcases hm with (((hF | h1) | h2) | h3)
                · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hF) with ⟨m, hm'⟩
                  fin_cases m
                  · exact False.elim (hne0 hm')
                  · exact False.elim (fundamentalPoint_injective.ne (by decide)
                      (hnot_inter fundamentalLine31_inter_fundamentalLine12 (hm' ▸ h31)
                        (by rw [fundamentalLine12_def]; exact right_mem_projectiveLine _ _)))
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)
                · exact False.elim (hne0
                    (hnot_inter fundamentalLine31_inter_fundamentalLine12 h31 (hs₁ h1)))
                · exact False.elim (Set.disjoint_left.mp hd₂ (mem_fundamentalPointSet_iff.mpr
                    (hnot_inter fundamentalLine23_inter_fundamentalLine31 (hs₂ h2) h31 ▸
                      isFundamentalPoint_fundamentalPoint 2)) h2)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
            have hpair_mem : ∀ {F_pt N_pt : Finset (Fin (3 * x + 3 * y))},
                (∀ a ∈ F_pt, ∀ b ∈ F_pt, G a = G b) →
                j₁ ∈ F_pt ∪ N_pt → j₂ ∈ F_pt ∪ N_pt →
                ({j₁, j₂} : Finset (Fin (3 * x + 3 * y))) ∈
                  ((F_pt ×ˢ N_pt).image (fun p ↦ ({p.1, p.2} : Finset _))) ∪
                    N_pt.powersetCard 2 := by
              intro F_pt N_pt hFeq hm1 hm2
              rcases Finset.mem_union.mp hm1 with (h1F | h1N) <;>
                rcases Finset.mem_union.mp hm2 with (h2F | h2N)
              · exact False.elim (hG12_ne (hFeq j₁ h1F j₂ h2F))
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(j₁, j₂), Finset.mem_product.mpr ⟨h1F, h2N⟩, rfl⟩)
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(j₂, j₁), Finset.mem_product.mpr ⟨h2F, h1N⟩, Finset.pair_comm j₂ j₁⟩)
              · refine Finset.mem_union_right _
                  (Finset.mem_powersetCard.mpr ⟨fun r hr ↦ ?_, Finset.card_pair hj12⟩)
                rw [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with (rfl | rfl) <;> assumption
            rcases isFundamentalLine_iff.mp hfund with (hEq | hEq | hEq)
            · exact Or.inl (Or.inr (hpair_mem
                (fun a ha b hb ↦ (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
                ((hclassify j₁ hG1_ne).1 (hEq ▸ left_mem_projectiveLine _ _))
                ((hclassify j₂ hG2_ne).1 (hEq ▸ right_mem_projectiveLine _ _))))
            · have hE0_23 : E₀ ∈ fundamentalLine23 F := by
                rw [← hEq]; simpa [ℓ, projectiveLine_def] using hspan
              exact False.elim (((rep_fundamentalPoint_eq_zero_iff 0 0).mp
                (mem_fundamentalLine23_iff.mp hE0_23)) rfl)
            · exact Or.inr (hpair_mem
                (fun a ha b hb ↦ (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
                ((hclassify j₁ hG1_ne).2 (hEq ▸ left_mem_projectiveLine _ _))
                ((hclassify j₂ hG2_ne).2 (hEq ▸ right_mem_projectiveLine _ _)))
    · rintro (((hA | hB) | hC1) | hC2)
      · rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hSc⟩
        refine ⟨hSc, ?_⟩
        rcases Finset.card_eq_two.mp hSc with ⟨j₁, j₂, _, rfl⟩
        exact subset_projectiveSpan _ ⟨j₁, Finset.mem_coe.mpr (Finset.mem_insert_self j₁ {j₂}),
          (Finset.mem_filter.mp (hsub (Finset.mem_insert_self j₁ {j₂}))).2⟩
      · rcases Finset.mem_image.mp hB with ⟨⟨a, b⟩, hab, rfl⟩
        rw [Finset.mem_product, Finset.mem_compl] at hab
        exact ⟨Finset.card_pair fun h ↦ hab.2 (h ▸ hab.1),
          subset_projectiveSpan _ ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self a {b}),
            (Finset.mem_filter.mp hab.1).2⟩⟩
      · exact ⟨(hC1_props S hC1).1, (hC1_props S hC1).2.2⟩
      · exact ⟨(hC2_props S hC2).1, (hC2_props S hC2).2.2⟩
  have hd_AB : Disjoint FamA FamB := Finset.disjoint_left.mpr fun S hA hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product, Finset.mem_compl] at hab
    exact hab.2 ((Finset.mem_powersetCard.mp hA).1
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have hF0_mem : ∀ S ∈ FamA ∪ FamB, ∃ a ∈ S, a ∈ F₀ := fun S hAB ↦ by
    rcases Finset.mem_union.mp hAB with (hA | hB)
    · rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2 with ⟨a, b, _, rfl⟩
      exact ⟨a, Finset.mem_insert_self a {b},
        (Finset.mem_powersetCard.mp hA).1 (Finset.mem_insert_self a {b})⟩
    · rcases Finset.mem_image.mp hB with ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨a, Finset.mem_insert_self a {b}, (Finset.mem_product.mp hab).1⟩
  have hd_AB_C1 : Disjoint (FamA ∪ FamB) FamC1 := Finset.disjoint_left.mpr fun S hAB hC1 ↦ by
    rcases hF0_mem S hAB with ⟨a, haS, ha0⟩
    exact (hmem_F1N1 a ((hC1_props _ hC1).2.1 haS)).2 (Finset.mem_filter.mp ha0).2
  have hd_ABC1_C2 : Disjoint (FamA ∪ FamB ∪ FamC1) FamC2 :=
    Finset.disjoint_left.mpr fun S h1 hC2 ↦ by
      rcases Finset.mem_union.mp h1 with (hAB | hC1)
      · rcases hF0_mem S hAB with ⟨a, haS, ha0⟩
        exact (hmem_F2N3 a ((hC2_props _ hC2).2.1 haS)).2 (Finset.mem_filter.mp ha0).2
      · rcases Finset.card_eq_two.mp (hC1_props S hC1).1 with ⟨a, b, _, rfl⟩
        exact Finset.disjoint_left.mp hdisj_12_31
          ((hC1_props _ hC1).2.1 (Finset.mem_insert_self a {b}))
          ((hC2_props _ hC2).2.1 (Finset.mem_insert_self a {b}))
  rw [alpha_def, hfilt, Finset.card_union_of_disjoint hd_ABC1_C2,
    Finset.card_union_of_disjoint hd_AB_C1, Finset.card_union_of_disjoint hd_AB,
    Finset.card_powersetCard, hF₀_card, Nat.choose_two_right,
    card_image_pair_of_disjoint disjoint_compl_right, hF₀_card, hF₀c_card,
    hC1_card, hF₁_card, hN₁_card, hc₁, hC2_card, hF₂_card, hN₃_card, hc₃]
  ring

private lemma fiber_nonFund_insert_erase [DecidableEq (PG 3 F)] {x y s : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} {E_pt Q : PG 3 F} {H : Finset (PG 3 F)}
    (hQ : Q ∈ H) (hQE : Q ≠ E_pt)
    (hfib1 : Nat.card {j : Fin (3 * x + 3 * y) // G j = Q} = 1)
    {S : Finset (Fin (3 * x + 3 * y))} (hSc : S.card = s) (hQU : Q ∈ S.image G)
    (hGj : ∀ j ∈ S, G j = E_pt ∨ G j = Q) :
    S ∈ ((Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j ∈ H)) ×ˢ
      (Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = E_pt)).powersetCard (s - 1)).image
        (fun p ↦ insert p.1 p.2) := by
  let Q_fib := Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = Q)
  have hfib_card : Q_fib.card = 1 := by rw [← natCard_fiber_eq_card_filter G Q, hfib1]
  rcases Finset.card_eq_one.mp hfib_card with ⟨j₀, hj₀_eq⟩
  have hj₀_G : G j₀ = Q :=
    (Finset.mem_filter.mp (hj₀_eq ▸ Finset.mem_singleton_self j₀ : j₀ ∈ Q_fib)).2
  have hj₀_H : j₀ ∈ Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j ∈ H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_G ▸ hQ⟩
  have huniq_Q : ∀ j, G j = Q → j = j₀ := fun j hGQ ↦
    Finset.mem_singleton.mp (hj₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGQ⟩)
  have hj₀_S : j₀ ∈ S := by
    rcases Finset.mem_image.mp hQU with ⟨j, hjS, hGjQ⟩
    rcases hGj j hjS with (hE | hGQ)
    · exact False.elim (hQE (hGjQ.symm.trans hE))
    · exact huniq_Q j hGQ ▸ hjS
  have hT_sub : S.erase j₀ ⊆ Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = E_pt) :=
    fun j hjT ↦ (hGj j (Finset.mem_of_mem_erase hjT)).elim
      (fun hE ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)
      (fun hGQ ↦ False.elim (Finset.ne_of_mem_erase hjT (huniq_Q j hGQ)))
  exact Finset.mem_image.mpr ⟨(j₀, S.erase j₀), Finset.mem_product.mpr ⟨hj₀_H,
    Finset.mem_powersetCard.mpr ⟨hT_sub, by rw [Finset.card_erase_of_mem hj₀_S, hSc]⟩⟩,
    Finset.insert_erase hj₀_S⟩

private lemma alpha_fundamentalPoint_zero_three_le_mult {x y s : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) (hs : 3 ≤ s) :
    alpha G (fundamentalPoint F 0) s =
      Nat.choose (3 * x + 3 * y) s - Nat.choose (x + 2 * y) s - 2 * Nat.choose y (s - 1) * x := by
  classical
  rcases hG with ⟨G₀, G₁, G₂, G₃, hp, hGmem, hcardF, hcardN⟩
  rcases (isBalancedQuasiArcPartition_def G₀ G₁ G₂ G₃ x).mp hp with
    ⟨hG₀, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, _⟩
  let E₀ : PG 3 F := fundamentalPoint F 0
  let E₁ : PG 3 F := fundamentalPoint F 1
  let E₂ : PG 3 F := fundamentalPoint F 2
  let F₁ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j = E₁)
  let F₂ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j = E₂)
  let N₁ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j ∈ G₁)
  let N₂ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j ∈ G₂)
  let N₃ : Finset (Fin (3 * x + 3 * y)) := Finset.univ.filter (fun j ↦ G j ∈ G₃)
  have hF₁_card : F₁.card = y := by rw [← natCard_fiber_eq_card_filter G E₁, hcardF 1]
  have hF₂_card : F₂.card = y := by rw [← natCard_fiber_eq_card_filter G E₂, hcardF 2]
  obtain ⟨hN₁_card, _⟩ := preimage_nonFund_props hcardN (U := G₁) fun _ h ↦ Or.inl h
  obtain ⟨hN₂_card, _⟩ := preimage_nonFund_props hcardN (U := G₂) fun _ h ↦ Or.inr (Or.inl h)
  obtain ⟨hN₃_card, _⟩ := preimage_nonFund_props hcardN (U := G₃) fun _ h ↦ Or.inr (Or.inr h)
  let L23 : Finset (Fin (3 * x + 3 * y)) := F₁ ∪ F₂ ∪ N₂
  have hdisj_F1_F2 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦
    fundamentalPoint_injective.ne (by decide : (1 : Fin 3) ≠ 2)
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdisj_NF : ∀ {i : Fin 3} {H : Finset (PG 3 F)},
      Disjoint (fundamentalPointSet F 3) (H : Set (PG 3 F)) →
      Disjoint (Finset.univ.filter fun j ↦ G j ∈ H)
        (Finset.univ.filter fun j ↦ G j = fundamentalPoint F i) := fun {i} _ hd ↦
    Finset.disjoint_left.mpr fun j h1 h2 ↦ Set.disjoint_left.mp hd
      (mem_fundamentalPointSet_iff.mpr ((Finset.mem_filter.mp h2).2 ▸
        isFundamentalPoint_fundamentalPoint i)) (Finset.mem_filter.mp h1).2
  have hdisj_NN : ∀ {H₁ H₂ : Finset (PG 3 F)}, Disjoint H₁ H₂ →
      Disjoint (Finset.univ.filter fun j ↦ G j ∈ H₁)
        (Finset.univ.filter fun j ↦ G j ∈ H₂) := fun hd ↦
    Finset.disjoint_left.mpr fun j h1 h2 ↦
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj_F12_N2 : Disjoint (F₁ ∪ F₂) N₂ :=
    Finset.disjoint_union_left.mpr ⟨(hdisj_NF hd₂).symm, (hdisj_NF hd₂).symm⟩
  have hL23_card : L23.card = x + 2 * y := by
    rw [Finset.card_union_of_disjoint hdisj_F12_N2, Finset.card_union_of_disjoint hdisj_F1_F2,
      hF₁_card, hF₂_card, hN₂_card, hc₂]; omega
  have hdisj_N3_F1 : Disjoint N₃ F₁ := hdisj_NF hd₃
  have hdisj_N1_F2 : Disjoint N₁ F₂ := hdisj_NF hd₁
  have hdisj_N3_L23 : Disjoint N₃ L23 := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj_N3_F1, hdisj_NF hd₃⟩, hdisj_NN hd23.symm⟩
  have hdisj_N1_L23 : Disjoint N₁ L23 := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj_NF hd₁, hdisj_N1_F2⟩, hdisj_NN hd12⟩
  have hdisj_N3F1_N1F2 : Disjoint (N₃ ∪ F₁) (N₁ ∪ F₂) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj_NN hd31, hdisj_NF hd₃⟩,
     Finset.disjoint_union_right.mpr ⟨(hdisj_NF hd₁).symm, hdisj_F1_F2⟩⟩
  let Fam1 := L23.powersetCard s
  let Fam2 := (N₃ ×ˢ F₁.powersetCard (s - 1)).image (fun p ↦ insert p.1 p.2)
  let Fam3 := (N₁ ×ˢ F₂.powersetCard (s - 1)).image (fun p ↦ insert p.1 p.2)
  have hnot_inter : ∀ {Q : PG 3 F} {L₁ L₂ : Set (PG 3 F)} {m : Fin 3},
      L₁ ∩ L₂ = {fundamentalPoint F m} → Q ∈ L₁ → Q ∈ L₂ → Q = fundamentalPoint F m :=
    fun hI h1 h2 ↦ Set.mem_singleton_iff.mp (hI.subset ⟨h1, h2⟩)
  have hL23_line : ∀ j ∈ L23, G j ∈ fundamentalLine23 F := fun j hj ↦ by
    simp only [L23, Finset.mem_union] at hj
    rcases hj with ((h1 | h2) | hN2)
    · rw [(Finset.mem_filter.mp h1).2, fundamentalLine23_def]; exact left_mem_projectiveLine _ _
    · rw [(Finset.mem_filter.mp h2).2, fundamentalLine23_def]; exact right_mem_projectiveLine _ _
    · exact hs₂ (Finset.mem_filter.mp hN2).2
  have hmem_L23_of_line : ∀ j, G j ∈ fundamentalLine23 F → j ∈ L23 := fun j hjL ↦ by
    have hm : G j ∈ (G₀ : Set (PG 3 F)) := Finset.mem_coe.mpr (hGmem j)
    rw [hG₀] at hm
    rcases hm with (((hF | h1) | h2) | h3)
    · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hF) with ⟨m, hm'⟩
      fin_cases m
      · exact False.elim (((rep_fundamentalPoint_eq_zero_iff 0 0).mp
          (mem_fundamentalLine23_iff.mp (hm' ▸ hjL))) rfl)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩))
    · exact False.elim (Set.disjoint_left.mp hd₁ (mem_fundamentalPointSet_iff.mpr
        (hnot_inter fundamentalLine12_inter_fundamentalLine23 (hs₁ h1) hjL ▸
          isFundamentalPoint_fundamentalPoint 1)) h1)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · exact False.elim (Set.disjoint_left.mp hd₃ (mem_fundamentalPointSet_iff.mpr
        (hnot_inter fundamentalLine23_inter_fundamentalLine31 hjL (hs₃ h3) ▸
          isFundamentalPoint_fundamentalPoint 2)) h3)
  have hnot_E1_G3 : ∀ Q ∈ G₃, E₀ ∉ projectiveLine E₁ Q := fun Q hQ hmem ↦ by
    have hE1_ne_Q : E₁ ≠ Q := fun hEq ↦ Set.disjoint_left.mp hd₃
      (mem_fundamentalPointSet_iff.mpr (hEq ▸ isFundamentalPoint_fundamentalPoint 1)) hQ
    have hlineEq : projectiveLine E₀ E₁ = projectiveLine E₁ Q :=
      projectiveLine_eq_of_mem (fundamentalPoint_injective.ne (by decide))
        hmem (left_mem_projectiveLine E₁ Q)
    have hQ12 : Q ∈ fundamentalLine12 F := by
      rw [fundamentalLine12_def, hlineEq]; exact right_mem_projectiveLine E₁ Q
    exact Set.disjoint_left.mp hd₃ (mem_fundamentalPointSet_iff.mpr
      (hnot_inter fundamentalLine31_inter_fundamentalLine12 (hs₃ hQ) hQ12 ▸
        isFundamentalPoint_fundamentalPoint 0)) hQ
  have hnot_E2_G1 : ∀ Q ∈ G₁, E₀ ∉ projectiveLine E₂ Q := fun Q hQ hmem ↦ by
    have hE2_ne_Q : E₂ ≠ Q := fun hEq ↦ Set.disjoint_left.mp hd₁
      (mem_fundamentalPointSet_iff.mpr (hEq ▸ isFundamentalPoint_fundamentalPoint 2)) hQ
    have hlineEq : projectiveLine E₀ E₂ = projectiveLine E₂ Q :=
      projectiveLine_eq_of_mem (fundamentalPoint_injective.ne (by decide))
        hmem (left_mem_projectiveLine E₂ Q)
    have hQ31 : Q ∈ fundamentalLine31 F := by
      rw [fundamentalLine31_def, projectiveLine_comm, hlineEq]; exact right_mem_projectiveLine E₂ Q
    exact Set.disjoint_left.mp hd₁ (mem_fundamentalPointSet_iff.mpr
      (hnot_inter fundamentalLine31_inter_fundamentalLine12 hQ31 (hs₁ hQ) ▸
        isFundamentalPoint_fundamentalPoint 0)) hQ
  have hfilt : ((Finset.univ : Finset (Fin (3 * x + 3 * y))).powersetCard s).filter
      (fun S : Finset (Fin (3 * x + 3 * y)) ↦
        E₀ ∉ projectiveSpan (G '' (S : Set (Fin (3 * x + 3 * y))))) =
      Fam1 ∪ Fam2 ∪ Fam3 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_union]
    refine ⟨fun ⟨hSc, hnot⟩ ↦ ?_, ?_⟩
    · let U := S.image G
      have hU_sub : U ⊆ G₀ := fun P hP ↦ by
        rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩; exact hGmem j
      have hU_span : (U : Set (PG 3 F)) = G '' (S : Set (Fin (3 * x + 3 * y))) := by
        simp [U, Finset.coe_image]
      rw [← hU_span] at hnot
      have hU_pos : 0 < U.card := Finset.card_pos.mpr
        (Finset.image_nonempty.mpr (Finset.card_pos.mp (by omega)))
      by_cases hU1 : U.card = 1
      · rcases Finset.card_eq_one.mp hU1 with ⟨P, hPU⟩
        have hS_fib : S ⊆ Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = P) := by
          intro j hjS
          have hmem : G j ∈ U := Finset.mem_image_of_mem G hjS
          rw [hPU, Finset.mem_singleton] at hmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        have hm := Finset.mem_coe.mpr (hU_sub (hPU ▸ Finset.mem_singleton_self P))
        rw [hG₀] at hm
        have hPF : P ∈ fundamentalPointSet F 3 := by
          have hnotN : ¬(P ∈ G₁ ∨ P ∈ G₂ ∨ P ∈ G₃) := fun hPN ↦ by
            have := Finset.card_le_card hS_fib
            rw [← natCard_fiber_eq_card_filter G P, hcardN P hPN, hSc] at this; omega
          rcases hm with (((hF | h1) | h2) | h3)
          · exact hF
          · exact False.elim (hnotN (Or.inl h1))
          · exact False.elim (hnotN (Or.inr (Or.inl h2)))
          · exact False.elim (hnotN (Or.inr (Or.inr h3)))
        rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hPF) with ⟨m, rfl⟩
        fin_cases m
        · exact False.elim (hnot (subset_projectiveSpan _ (Finset.mem_coe.mpr
            (hPU ▸ Finset.mem_singleton_self _))))
        · exact Or.inl (Or.inl (Finset.mem_powersetCard.mpr ⟨fun j hjS ↦
            Finset.mem_union_left _ (Finset.mem_union_left _ (hS_fib hjS)), hSc⟩))
        · exact Or.inl (Or.inl (Finset.mem_powersetCard.mpr ⟨fun j hjS ↦
            Finset.mem_union_left _ (Finset.mem_union_right _ (hS_fib hjS)), hSc⟩))
      · by_cases hU2 : U.card = 2
        · rcases Finset.card_eq_two.mp hU2 with ⟨P, Q, hPQ, hU_eq⟩
          have hP_G0 : P ∈ G₀ := hU_sub (hU_eq ▸ Finset.mem_insert_self _ _)
          have hQ_G0 : Q ∈ G₀ := hU_sub (hU_eq ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))
          have hP_ne0 : P ≠ E₀ := fun h ↦ hnot (subset_projectiveSpan _ (Finset.mem_coe.mpr
            (hU_eq ▸ by simp [h])))
          have hQ_ne0 : Q ≠ E₀ := fun h ↦ hnot (subset_projectiveSpan _ (Finset.mem_coe.mpr
            (hU_eq ▸ by simp [h])))
          have hspanPQ : E₀ ∉ projectiveLine P Q := by
            simpa [projectiveLine_def, hU_eq, Set.image_insert_eq] using hnot
          have hS_sub : S ⊆ Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = P) ∪
              Finset.univ.filter (fun j : Fin (3 * x + 3 * y) ↦ G j = Q) := by
            intro j hjS
            have hmem : G j ∈ U := Finset.mem_image_of_mem G hjS
            rw [hU_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with (h1 | h2)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          have hfund_or : (P = E₁ ∨ P = E₂) ∨ (Q = E₁ ∨ Q = E₂) := by
            by_cases hPF : P ∈ fundamentalPointSet F 3
            · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hPF) with ⟨m, rfl⟩
              fin_cases m
              · exact False.elim (hP_ne0 rfl)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
            · by_cases hQF : Q ∈ fundamentalPointSet F 3
              · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hQF) with ⟨m, rfl⟩
                fin_cases m
                · exact False.elim (hQ_ne0 rfl)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              · have hmemN : ∀ {R : PG 3 F}, R ∈ G₀ → R ∉ fundamentalPointSet F 3 →
                    R ∈ G₁ ∨ R ∈ G₂ ∨ R ∈ G₃ := fun hR0 hRF ↦ by
                  have hm := Finset.mem_coe.mpr hR0; rw [hG₀] at hm
                  rcases hm with (((h | h1) | h2) | h3)
                  exacts [False.elim (hRF h), Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr h3)]
                have hle := (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
                rw [← natCard_fiber_eq_card_filter G P, ← natCard_fiber_eq_card_filter G Q,
                  hcardN P (hmemN hP_G0 hPF), hcardN Q (hmemN hQ_G0 hQF), hSc] at hle
                omega
          have hpair_step : ∀ {A B : PG 3 F}, U = {A, B} → A ≠ B → B ∈ G₀ → B ≠ E₀ →
              E₀ ∉ projectiveLine A B → (A = E₁ ∨ A = E₂) →
              (S ∈ Fam1 ∨ S ∈ Fam2) ∨ S ∈ Fam3 := by
            intro A B hUAB hAB hBG0 hB0 hnotAB hA
            have hGj : ∀ j ∈ S, G j = A ∨ G j = B := fun j hjS ↦ by
              have hm : G j ∈ U := Finset.mem_image_of_mem G hjS
              rwa [hUAB, Finset.mem_insert, Finset.mem_singleton] at hm
            have hBU : B ∈ S.image G := by
              change B ∈ U; rw [hUAB]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
            have hS_L23 : (∀ j ∈ S, G j ∈ fundamentalLine23 F) → (S ∈ Fam1 ∨ S ∈ Fam2) ∨ S ∈ Fam3 :=
              fun hL ↦ Or.inl (Or.inl (Finset.mem_powersetCard.mpr
                ⟨fun j hjS ↦ hmem_L23_of_line j (hL j hjS), hSc⟩))
            have hE1_23 : E₁ ∈ fundamentalLine23 F := by
              rw [fundamentalLine23_def]; exact left_mem_projectiveLine _ _
            have hE2_23 : E₂ ∈ fundamentalLine23 F := by
              rw [fundamentalLine23_def]; exact right_mem_projectiveLine _ _
            have hmB := Finset.mem_coe.mpr hBG0; rw [hG₀] at hmB
            rcases hA with (rfl | rfl)
            · rcases hmB with (((hF | h1) | h2) | h3)
              · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hF) with ⟨m, rfl⟩
                fin_cases m
                · exact False.elim (hB0 rfl)
                · exact False.elim (hAB rfl)
                · exact hS_L23 fun j hjS ↦ (hGj j hjS).elim (· ▸ hE1_23) (· ▸ hE2_23)
              · have hlineEq := projectiveLine_eq_of_isProjectiveLine
                  isProjectiveLine_fundamentalLine12 hAB
                  (by rw [fundamentalLine12_def]; exact right_mem_projectiveLine _ _) (hs₁ h1)
                exact False.elim (hnotAB (hlineEq.symm ▸ by
                  rw [fundamentalLine12_def]; exact left_mem_projectiveLine _ _))
              · exact hS_L23 fun j hjS ↦ (hGj j hjS).elim (· ▸ hE1_23) (· ▸ hs₂ h2)
              · exact Or.inl (Or.inr (fiber_nonFund_insert_erase h3 hAB.symm
                  (hcardN B (Or.inr (Or.inr h3))) hSc hBU hGj))
            · rcases hmB with (((hF | h1) | h2) | h3)
              · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hF) with ⟨m, rfl⟩
                fin_cases m
                · exact False.elim (hB0 rfl)
                · exact hS_L23 fun j hjS ↦ (hGj j hjS).elim (· ▸ hE2_23) (· ▸ hE1_23)
                · exact False.elim (hAB rfl)
              · exact Or.inr (fiber_nonFund_insert_erase h1 hAB.symm
                  (hcardN B (Or.inl h1)) hSc hBU hGj)
              · exact hS_L23 fun j hjS ↦ (hGj j hjS).elim (· ▸ hE2_23) (· ▸ hs₂ h2)
              · have hlineEq := projectiveLine_eq_of_isProjectiveLine
                  isProjectiveLine_fundamentalLine31 hAB
                  (by rw [fundamentalLine31_def]; exact left_mem_projectiveLine _ _) (hs₃ h3)
                exact False.elim (hnotAB (hlineEq.symm ▸ by
                  rw [fundamentalLine31_def]; exact right_mem_projectiveLine _ _))
          rcases hfund_or with (hP_or | hQ_or)
          · exact hpair_step hU_eq hPQ hQ_G0 hQ_ne0 hspanPQ hP_or
          · have hU_swap : U = {Q, P} := hU_eq.trans (Finset.pair_comm P Q)
            have hspanQP : E₀ ∉ projectiveLine Q P := by rwa [projectiveLine_comm]
            exact hpair_step hU_swap hPQ.symm hP_G0 hP_ne0 hspanQP hQ_or
        · have h23 := subset_fundamentalLine23_of_triple_notMem_span hp hU_sub (by omega) hnot
          exact Or.inl (Or.inl (Finset.mem_powersetCard.mpr ⟨fun j hjS ↦
            hmem_L23_of_line j (h23 (G j) (Finset.mem_image_of_mem G hjS)), hSc⟩))
    · have hfam_ok : ∀ {N_pt F_pt : Finset (Fin (3 * x + 3 * y))} {H : Finset (PG 3 F)}
          {E_pt : PG 3 F},
          Disjoint N_pt F_pt → (∀ j ∈ N_pt, G j ∈ H) → (∀ j ∈ F_pt, G j = E_pt) →
          (∀ Q ∈ H, E₀ ∉ projectiveLine E_pt Q) →
          ∀ S : Finset (Fin (3 * x + 3 * y)),
            S ∈ (N_pt ×ˢ F_pt.powersetCard (s - 1)).image (fun p ↦ insert p.1 p.2) →
            S.card = s ∧ E₀ ∉ projectiveSpan (G '' (S : Set (Fin (3 * x + 3 * y)))) := by
        intro N_pt F_pt H E_pt hdisj_NF hN hF hnot_line S hS
        rcases Finset.mem_image.mp hS with ⟨⟨j₀, T⟩, hpair, rfl⟩
        rw [Finset.mem_product, Finset.mem_powersetCard] at hpair
        have hj₀_not_T : j₀ ∉ T := fun h ↦ Finset.disjoint_left.mp hdisj_NF hpair.1 (hpair.2.1 h)
        have hSc : (insert j₀ T).card = s := by
          rw [Finset.card_insert_of_notMem hj₀_not_T, hpair.2.2]; omega
        have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hpair.2.2]; omega)
        have himg : G '' ((insert j₀ T : Finset (Fin (3 * x + 3 * y))) : Set _) = {E_pt, G j₀} := by
          rw [Finset.coe_insert, Set.image_insert_eq, Set.pair_comm]
          congr 1; ext P; simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hF r (hpair.2.1 hr),
            fun h ↦ let ⟨r, hr⟩ := hT_ne; ⟨r, hr, (hF r (hpair.2.1 hr)).trans h.symm⟩⟩
        refine ⟨hSc, fun hmem ↦ ?_⟩
        rw [himg, ← projectiveLine_def] at hmem
        exact hnot_line (G j₀) (hN j₀ hpair.1) hmem
      rintro ((h1 | h2) | h3)
      · rcases Finset.mem_powersetCard.mp h1 with ⟨hsub, hSc⟩
        refine ⟨hSc, fun hmem ↦ ?_⟩
        have hS23 : G '' (S : Set (Fin (3 * x + 3 * y))) ⊆ fundamentalLine23 F := by
          rintro _ ⟨j, hj, rfl⟩; exact hL23_line j (hsub (Finset.mem_coe.mp hj))
        rcases (isProjectiveLine_def (fundamentalLine23 F)).mp isProjectiveLine_fundamentalLine23
          with ⟨W, _, hW⟩
        have hsub_span : projectiveSpan (G '' (S : Set (Fin (3 * x + 3 * y)))) ⊆
            fundamentalLine23 F := by
          rw [hW] at hS23 ⊢
          exact fun P hP ↦ (mem_projectiveSpan_iff.mp hP).trans (iSup₂_le fun Q hQ ↦ hS23 hQ)
        exact ((rep_fundamentalPoint_eq_zero_iff 0 0).mp
          (mem_fundamentalLine23_iff.mp (hsub_span hmem))) rfl
      · exact hfam_ok hdisj_N3_F1 (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun j hj ↦ (Finset.mem_filter.mp hj).2) hnot_E1_G3 S h2
      · exact hfam_ok hdisj_N1_F2 (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (fun j hj ↦ (Finset.mem_filter.mp hj).2) hnot_E2_G1 S h3
  have hd_12 : Disjoint Fam1 Fam2 := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨⟨j₀, _⟩, hpair, rfl⟩
    exact Finset.disjoint_left.mp hdisj_N3_L23 (Finset.mem_product.mp hpair).1
      ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self j₀ _))
  have hd_12_3 : Disjoint (Fam1 ∪ Fam2) Fam3 := Finset.disjoint_left.mpr fun S h12 h3 ↦ by
    rcases Finset.mem_image.mp h3 with ⟨⟨j₀, _⟩, hpair, rfl⟩
    rcases Finset.mem_union.mp h12 with (h1 | h2)
    · exact Finset.disjoint_left.mp hdisj_N1_L23 (Finset.mem_product.mp hpair).1
        ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self j₀ _))
    · rcases Finset.mem_image.mp h2 with ⟨⟨j₁, T₁⟩, hpair₁, hEq⟩
      rw [Finset.mem_product, Finset.mem_powersetCard] at hpair₁
      have hj₀ := Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self j₀ _)
      exact Finset.disjoint_left.mp hdisj_N3F1_N1F2
        (hj₀.elim (fun h ↦ Finset.mem_union_left _ (h ▸ hpair₁.1))
          (fun h ↦ Finset.mem_union_right _ (hpair₁.2.1 h)))
        (Finset.mem_union_left _ (Finset.mem_product.mp hpair).1)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (3 * x + 3 * y))).powersetCard s)
    (fun S : Finset (Fin (3 * x + 3 * y)) ↦
      E₀ ∈ projectiveSpan (G '' (S : Set (Fin (3 * x + 3 * y)))))
  have hmul : x * Nat.choose y (s - 1) + x * Nat.choose y (s - 1) =
      2 * Nat.choose y (s - 1) * x := by ring
  have hFam_card : (Fam1 ∪ Fam2 ∪ Fam3).card =
      Nat.choose (x + 2 * y) s + 2 * Nat.choose y (s - 1) * x := by
    rw [Finset.card_union_of_disjoint hd_12_3, Finset.card_union_of_disjoint hd_12,
      Finset.card_powersetCard, hL23_card, card_image_insert_of_disjoint hdisj_N3_F1,
      card_image_insert_of_disjoint hdisj_N1_F2, hN₃_card, hc₃, hF₁_card, hN₁_card, hc₁,
      hF₂_card]
    omega
  have hle : Nat.choose (x + 2 * y) s + 2 * Nat.choose y (s - 1) * x ≤
      Nat.choose (3 * x + 3 * y) s := by
    have hcard_le : (Fam1 ∪ Fam2 ∪ Fam3).card ≤
        ((Finset.univ : Finset (Fin (3 * x + 3 * y))).powersetCard s).card := by
      rw [← hfilt]; exact Finset.card_le_card (Finset.filter_subset _ _)
    rw [hFam_card, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_le
    exact hcard_le
  dsimp only [E₀] at htot
  rw [← alpha_def, hfilt, hFam_card, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at htot
  omega

private lemma alpha_fundamentalPoint_eq_zero {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) (i : Fin 3) (s : ℕ) :
    ∃ G' : Fin (3 * x + 3 * y) → PG 3 F, IsBalancedQuasiArcMultiset G' ∧
      alpha G (fundamentalPoint F i) s = alpha G' (fundamentalPoint F 0) s := by
  let e := linearEquivOfPermMult (F := F) cycFin3Mult
  let φ := pgEquivOfLinearMult e
  fin_cases i
  · exact ⟨G, hG, rfl⟩
  · have h1 := isBalancedQuasiArcMultiset_cyc hG
    have hs1 := alpha_comp_pgEquivOfLinearMult e G (fundamentalPoint F 1) s
    have hs2 := alpha_comp_pgEquivOfLinearMult e (fun j ↦ φ (G j)) (fundamentalPoint F 2) s
    rw [pgEquivOfLinearMult_perm_fundamentalPoint, show cycFin3Mult 1 = 2 from rfl] at hs1
    rw [pgEquivOfLinearMult_perm_fundamentalPoint, show cycFin3Mult 2 = 0 from rfl] at hs2
    exact ⟨_, isBalancedQuasiArcMultiset_cyc h1, hs1.symm.trans hs2.symm⟩
  · have hs := alpha_comp_pgEquivOfLinearMult e G (fundamentalPoint F 2) s
    rw [pgEquivOfLinearMult_perm_fundamentalPoint, show cycFin3Mult 2 = 0 from rfl] at hs
    exact ⟨_, isBalancedQuasiArcMultiset_cyc hG, hs.symm⟩

/-- For a balanced quasi-arc multiset $\mathcal{G}_{x, y}$ and any fundamental point $E$,
$\alpha_E(\mathcal{G}_{x, y}, 1) = y$. -/
theorem alpha_eq_of_isBalancedQuasiArcMultiset_one {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) {E : PG 3 F}
    (hE : IsFundamentalPoint E) : alpha G E 1 = y := by
  rcases isFundamentalPoint_iff.mp hE with ⟨i, rfl⟩
  rcases alpha_fundamentalPoint_eq_zero hG i 1 with ⟨G', hG', hEq⟩
  exact hEq.trans (alpha_fundamentalPoint_zero_one_mult hG')

/-- For a balanced quasi-arc multiset $\mathcal{G}_{x, y}$ and any fundamental point $E$,
$\alpha_E(\mathcal{G}_{x, y}, 2) = 2(xy + \binom{x}{2}) + y(3x + 2y) + y(y - 1) / 2$. -/
theorem alpha_eq_of_isBalancedQuasiArcMultiset_two {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) {E : PG 3 F}
    (hE : IsFundamentalPoint E) :
    alpha G E 2 = 2 * (x * y + Nat.choose x 2) + y * (3 * x + 2 * y) + y * (y - 1) / 2 := by
  rcases isFundamentalPoint_iff.mp hE with ⟨i, rfl⟩
  rcases alpha_fundamentalPoint_eq_zero hG i 2 with ⟨G', hG', hEq⟩
  exact hEq.trans (alpha_fundamentalPoint_zero_two_mult hG')

/-- For a balanced quasi-arc multiset $\mathcal{G}_{x, y}$, any fundamental point $E$, and any
$s \ge 3$, $\alpha_E(\mathcal{G}_{x, y}, s) = \binom{3x + 3y}{s} - \binom{x + 2y}{s} -
2 \binom{y}{s - 1} x$. -/
theorem alpha_eq_of_isBalancedQuasiArcMultiset_three_le {x y s : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) {E : PG 3 F}
    (hE : IsFundamentalPoint E) (hs : 3 ≤ s) :
    alpha G E s =
      Nat.choose (3 * x + 3 * y) s - Nat.choose (x + 2 * y) s - 2 * Nat.choose y (s - 1) * x := by
  rcases isFundamentalPoint_iff.mp hE with ⟨i, rfl⟩
  rcases alpha_fundamentalPoint_eq_zero hG i s with ⟨G', hG', hEq⟩
  exact hEq.trans (alpha_fundamentalPoint_zero_three_le_mult hG' hs)

/-- For a balanced quasi-arc multiset $\mathcal{G}_{x, y}$ ($y \ge 1$), any fundamental point
$E$, and $3 \le s \le x + 2y$, $\alpha_E(\mathcal{G}_{x, y}, s) = \binom{3x + 3y}{s} -
\binom{x + 2y}{s} - 2 \binom{y}{s - 1} x$. -/
theorem alpha_eq_of_isBalancedQuasiArcMultiset_sub {x y s : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G)
    {E : PG 3 F} (hE : IsFundamentalPoint E) (hs : s ∈ Finset.Icc 3 (x + 2 * y)) :
    alpha G E s =
      Nat.choose (3 * x + 3 * y) s - Nat.choose (x + 2 * y) s - 2 * Nat.choose y (s - 1) * x :=
  alpha_eq_of_isBalancedQuasiArcMultiset_three_le hG hE (Finset.mem_Icc.mp hs).1

/-- For a balanced quasi-arc multiset $\mathcal{G}_{x, y}$, any fundamental point $E$, and
$x + 2y < s \le 3x + 3y - 1$, $\alpha_E(\mathcal{G}_{x, y}, s) = \binom{3x + 3y}{s}$. -/
theorem alpha_eq_of_isBalancedQuasiArcMultiset_choose {x y s : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hy : 1 ≤ y) (hG : IsBalancedQuasiArcMultiset G)
    {E : PG 3 F} (hE : IsFundamentalPoint E)
    (hs : s ∈ Finset.Icc (x + 2 * y + 1) (3 * x + 3 * y - 1)) :
    alpha G E s = Nat.choose (3 * x + 3 * y) s := by
  have hs' := Finset.mem_Icc.mp hs
  rw [alpha_eq_of_isBalancedQuasiArcMultiset_three_le hG hE (by omega),
    Nat.choose_eq_zero_of_lt (by omega : x + 2 * y < s),
    Nat.choose_eq_zero_of_lt (by omega : y < s - 1)]
  simp

/-- Every balanced quasi-arc multiset $\mathcal{G}_{x, y}$ is balanced within the set of
fundamental points. -/
theorem isFundamentalBalanced_of_isBalancedQuasiArcMultiset {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) :
    IsFundamentalBalanced G := by
  rw [isFundamentalBalanced_def]
  intro E E' hE hE' s hs
  rw [Finset.mem_Ico] at hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs2
  · rw [alpha_eq_of_isBalancedQuasiArcMultiset_one hG hE,
      alpha_eq_of_isBalancedQuasiArcMultiset_one hG hE']
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs2) with rfl | hs3
    · rw [alpha_eq_of_isBalancedQuasiArcMultiset_two hG hE,
        alpha_eq_of_isBalancedQuasiArcMultiset_two hG hE']
    · have hs3' : 3 ≤ s := Nat.succ_le_of_lt hs3
      rw [alpha_eq_of_isBalancedQuasiArcMultiset_three_le hG hE hs3',
        alpha_eq_of_isBalancedQuasiArcMultiset_three_le hG hE' hs3']

end Proposition46

section Corollary47

variable {F : Type*} [Field F]

/-- Closed-form random access expectation $\mathbb{E}[\tau_E(\mathcal{G}_{x, y})]$ at any
fundamental point $E$ of a balanced quasi-arc multiset $\mathcal{G}_{x, y}$ ($y \ge 1$). -/
theorem randomAccessExpectation_of_isBalancedQuasiArcMultiset {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hy : 1 ≤ y) (hG : IsBalancedQuasiArcMultiset G)
    {E : PG 3 F} (hE : IsFundamentalPoint E) :
    randomAccessExpectation G E = multQuasiArcExpectationFormula x y := by
  rw [randomAccessExpectation_eq_harmonic_sub_sum (hG.hasFullProjectiveRank hy) E]
  exact multQuasiArcExpectationFormula_eq_harmonic_sub_sum x y hy (alpha G E)
    (alpha_eq_of_isBalancedQuasiArcMultiset_one hG hE)
    (alpha_eq_of_isBalancedQuasiArcMultiset_two hG hE)
    fun s hs ↦ alpha_eq_of_isBalancedQuasiArcMultiset_three_le hG hE (Finset.mem_Icc.mp hs).1

/-- Closed-form worst-case fundamental expectation $\max_{E \in \mathcal{F}}
\mathbb{E}[\tau_E(\mathcal{G}_{x, y})]$ for a balanced quasi-arc multiset $\mathcal{G}_{x, y}$
($y \ge 1$). -/
theorem maxFundamentalExpectation_of_isBalancedQuasiArcMultiset {x y : ℕ}
    {G : Fin (3 * x + 3 * y) → PG 3 F} (hy : 1 ≤ y) (hG : IsBalancedQuasiArcMultiset G) :
    maxFundamentalExpectation G = multQuasiArcExpectationFormula x y := by
  have ⟨_, _, _, _, _, _, hcardF, _⟩ := hG
  have hpos : 0 < Nat.card {j : Fin (3 * x + 3 * y) // G j = fundamentalPoint F 0} := by
    rw [hcardF 0]; omega
  rcases Nat.card_pos_iff.mp hpos with ⟨⟨j₀, hj₀⟩⟩
  exact maxFundamentalExpectation_eq_of_forall_eq G _
    ⟨j₀, hj₀ ▸ isFundamentalPoint_fundamentalPoint 0⟩
    fun j hj ↦ randomAccessExpectation_of_isBalancedQuasiArcMultiset hy hG hj

end Corollary47

section Theorem48

/-- Finite-$x$ upper bound on fundamental random access expectation for equal multiplicity
$y = x \ge 1$. -/
theorem randomAccessExpectation_le_equalMultQuasiArcUpperBound {F : Type*} [Field F] {x : ℕ}
    (hx : 1 ≤ x) {G : Fin (3 * x + 3 * x) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G)
    {E : PG 3 F} (hE : IsFundamentalPoint E) :
    randomAccessExpectation G E ≤ equalMultQuasiArcUpperBound x :=
  (randomAccessExpectation_of_isBalancedQuasiArcMultiset hx hG hE).le.trans
    (multQuasiArcExpectationFormula_self_le_upperBound x hx)

/-- Finite-$x$ upper bound on worst-case fundamental expectation for equal multiplicity
$y = x \ge 1$. -/
theorem maxFundamentalExpectation_le_equalMultQuasiArcUpperBound {F : Type*} [Field F] {x : ℕ}
    (hx : 1 ≤ x) {G : Fin (3 * x + 3 * x) → PG 3 F} (hG : IsBalancedQuasiArcMultiset G) :
    maxFundamentalExpectation G ≤ equalMultQuasiArcUpperBound x :=
  (maxFundamentalExpectation_of_isBalancedQuasiArcMultiset hx hG).le.trans
    (multQuasiArcExpectationFormula_self_le_upperBound x hx)

/-- Exact limit $3 - 53 / 150$ of fundamental random access expectation for any sequence of
equal-multiplicity balanced quasi-arc multisets $\mathcal{G}_{x, x}$ as $x \to \infty$. -/
theorem tendsto_randomAccessExpectation_of_isBalancedQuasiArcMultiset
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Fin (3 * x + 3 * x) → PG 3 (F x))
    (hG : ∀ x, 1 ≤ x → IsBalancedQuasiArcMultiset (G x))
    (E : ∀ x, PG 3 (F x)) (hE : ∀ x, 1 ≤ x → IsFundamentalPoint (E x)) :
    Filter.Tendsto (fun x ↦ randomAccessExpectation (G x) (E x))
      Filter.atTop (nhds (3 - 53 / 150 : ℝ)) := by
  refine tendsto_multQuasiArcExpectationFormula_self.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  exact (randomAccessExpectation_of_isBalancedQuasiArcMultiset hx (hG x hx) (hE x hx)).symm

/-- Asymptotic upper bound $\limsup_{x \to \infty} \mathbb{E}[\tau_E(\mathcal{G}_{x, x})]
\le 3 - 53 / 150$ for equal multiplicity $y = x$. -/
theorem limsup_randomAccessExpectation_le_of_isBalancedQuasiArcMultiset
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Fin (3 * x + 3 * x) → PG 3 (F x))
    (hG : ∀ x, 1 ≤ x → IsBalancedQuasiArcMultiset (G x))
    (E : ∀ x, PG 3 (F x)) (hE : ∀ x, 1 ≤ x → IsFundamentalPoint (E x)) :
    Filter.limsup (fun x ↦ randomAccessExpectation (G x) (E x)) Filter.atTop ≤ 3 - 53 / 150 :=
  (tendsto_randomAccessExpectation_of_isBalancedQuasiArcMultiset G hG E hE).limsup_eq.le

/-- Normalized asymptotic upper bound $\limsup_{x \to \infty}
\mathbb{E}[\tau_E(\mathcal{G}_{x, x})] / 3 \le 397 / 450$ for equal multiplicity $y = x$. -/
theorem limsup_randomAccessExpectation_div_three_le_of_isBalancedQuasiArcMultiset
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Fin (3 * x + 3 * x) → PG 3 (F x))
    (hG : ∀ x, 1 ≤ x → IsBalancedQuasiArcMultiset (G x))
    (E : ∀ x, PG 3 (F x)) (hE : ∀ x, 1 ≤ x → IsFundamentalPoint (E x)) :
    Filter.limsup (fun x ↦ randomAccessExpectation (G x) (E x) / 3) Filter.atTop ≤
      (397 : ℝ) / 450 :=
  ((tendsto_randomAccessExpectation_of_isBalancedQuasiArcMultiset G hG E hE).div_const
    3).limsup_eq.le.trans_eq (by norm_num)

/-- Exact limit $3 - 53 / 150$ of worst-case fundamental expectation for any sequence of
equal-multiplicity balanced quasi-arc multisets $\mathcal{G}_{x, x}$ as $x \to \infty$. -/
theorem tendsto_maxFundamentalExpectation_of_isBalancedQuasiArcMultiset
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Fin (3 * x + 3 * x) → PG 3 (F x))
    (hG : ∀ x, 1 ≤ x → IsBalancedQuasiArcMultiset (G x)) :
    Filter.Tendsto (fun x ↦ maxFundamentalExpectation (G x))
      Filter.atTop (nhds (3 - 53 / 150 : ℝ)) := by
  refine tendsto_multQuasiArcExpectationFormula_self.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  exact (maxFundamentalExpectation_of_isBalancedQuasiArcMultiset hx (hG x hx)).symm

/-- Asymptotic upper bound $\limsup_{x \to \infty} \max_{E}
\mathbb{E}[\tau_E(\mathcal{G}_{x, x})] \le 3 - 53 / 150$ for equal multiplicity $y = x$. -/
theorem limsup_maxFundamentalExpectation_le_of_isBalancedQuasiArcMultiset
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Fin (3 * x + 3 * x) → PG 3 (F x))
    (hG : ∀ x, 1 ≤ x → IsBalancedQuasiArcMultiset (G x)) :
    Filter.limsup (fun x ↦ maxFundamentalExpectation (G x)) Filter.atTop ≤ 3 - 53 / 150 :=
  (tendsto_maxFundamentalExpectation_of_isBalancedQuasiArcMultiset G hG).limsup_eq.le

/-- Normalized asymptotic upper bound $\limsup_{x \to \infty} \max_{E}
\mathbb{E}[\tau_E(\mathcal{G}_{x, x})] / 3 \le 397 / 450$ for equal multiplicity $y = x$. -/
theorem limsup_maxFundamentalExpectation_div_three_le_of_isBalancedQuasiArcMultiset
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Fin (3 * x + 3 * x) → PG 3 (F x))
    (hG : ∀ x, 1 ≤ x → IsBalancedQuasiArcMultiset (G x)) :
    Filter.limsup (fun x ↦ maxFundamentalExpectation (G x) / 3) Filter.atTop ≤
      (397 : ℝ) / 450 :=
  ((tendsto_maxFundamentalExpectation_of_isBalancedQuasiArcMultiset G hG).div_const
    3).limsup_eq.le.trans_eq (by norm_num)

/-- Unconditional convergence of worst-case fundamental expectation for the canonical
equal-multiplicity prime-field family `canonicalBalancedQuasiArcMult x x` to $3 - 53 / 150$. -/
theorem canonicalBalancedQuasiArcMult_expectation_tendsto :
    Filter.Tendsto (fun x ↦ maxFundamentalExpectation (canonicalBalancedQuasiArcMult x x))
      Filter.atTop (nhds (3 - 53 / 150 : ℝ)) :=
  tendsto_maxFundamentalExpectation_of_isBalancedQuasiArcMultiset
    (fun x ↦ canonicalBalancedQuasiArcMult x x)
    (fun x _ ↦ isBalancedQuasiArcMultiset_canonicalBalancedQuasiArcMult x x)

/-- Unconditional asymptotic upper bound $\limsup_{x \to \infty} \max_E
\mathbb{E}[\tau_E(\mathrm{canonicalBalancedQuasiArcMult}(x, x))] \le 3 - 53 / 150$. -/
theorem canonicalBalancedQuasiArcMult_expectation_limsup_le :
    Filter.limsup (fun x ↦ maxFundamentalExpectation (canonicalBalancedQuasiArcMult x x))
      Filter.atTop ≤ 3 - 53 / 150 :=
  limsup_maxFundamentalExpectation_le_of_isBalancedQuasiArcMultiset
    (fun x ↦ canonicalBalancedQuasiArcMult x x)
    (fun x _ ↦ isBalancedQuasiArcMultiset_canonicalBalancedQuasiArcMult x x)

/-- Unconditional normalized asymptotic upper bound $\limsup_{x \to \infty} \max_E
\mathbb{E}[\tau_E(\mathrm{canonicalBalancedQuasiArcMult}(x, x))] / 3 \le 397 / 450$. -/
theorem canonicalBalancedQuasiArcMult_expectation_div_three_limsup_le :
    Filter.limsup (fun x ↦ maxFundamentalExpectation (canonicalBalancedQuasiArcMult x x) / 3)
      Filter.atTop ≤ (397 : ℝ) / 450 :=
  limsup_maxFundamentalExpectation_div_three_le_of_isBalancedQuasiArcMultiset
    (fun x ↦ canonicalBalancedQuasiArcMult x x)
    (fun x _ ↦ isBalancedQuasiArcMultiset_canonicalBalancedQuasiArcMult x x)

end Theorem48

end Papers.arxiv_2411_08924

end
