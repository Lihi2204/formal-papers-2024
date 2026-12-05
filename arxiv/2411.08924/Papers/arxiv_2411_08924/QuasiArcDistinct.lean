module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v1),
   https://arxiv.org/abs/2411.08924v1. Original paper copyright (c) 2025 the author(s), licensed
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
# Recovery Counts and Expectations for Balanced Quasi-Arcs with Distinct Points

Exact fundamental recovery counts, closed-form random access expectations, worked finite-field
evaluations, and asymptotic upper bounds for balanced quasi-arcs with distinct fundamental points
in $\mathrm{PG}(2, F)$ from Section 4.1 (`\label{subsec:dp}`, `main.tex:440-539`) of Anina Gruica,
Maria Montanucci, and Ferdinando Zullo, *The Geometry of Codes for Random Access in DNA Storage*
(`arXiv:2411.08924v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08924.alphaSet_eq_one_of_isBalancedQuasiArc`,
  `Papers.arxiv_2411_08924.alphaSet_eq_two_of_isBalancedQuasiArc`,
  `Papers.arxiv_2411_08924.alphaSet_eq_sub_of_isBalancedQuasiArc`,
  `Papers.arxiv_2411_08924.alphaSet_eq_choose_of_isBalancedQuasiArc`,
  `Papers.arxiv_2411_08924.isFundamentalBalancedSet_of_isBalancedQuasiArc`: exact recovery counts
  $\alpha_F(\mathcal{G}_x, s)$ and fundamental balancedness for balanced quasi-arcs.
* `Papers.arxiv_2411_08924.randomAccessExpectationSet_of_isBalancedQuasiArc`,
  `Papers.arxiv_2411_08924.maxFundamentalExpectationSet_of_isBalancedQuasiArc`: closed-form
  random access expectation $\mathbb{E}[\tau_F(\mathcal{G}_x)]$.
* `Papers.arxiv_2411_08924.randomAccessExpectationSet_exampleQuasiArcQ5`,
  `Papers.arxiv_2411_08924.randomAccessExpectationSet_exampleQuasiArcQ4`: explicit expectation
  evaluations $201 / 70 \approx 2.87$ over $\mathbb{F}_5$ and $29 / 10 = 2.9$ over $\mathbb{F}_4$.
* `Papers.arxiv_2411_08924.tendsto_randomAccessExpectationSet_of_isBalancedQuasiArc`,
  `Papers.arxiv_2411_08924.limsup_randomAccessExpectationSet_le_of_isBalancedQuasiArc`,
  `Papers.arxiv_2411_08924.canonicalBalancedQuasiArc_expectation_tendsto`: finite-$x$ upper
  bound and asymptotic limit $3 - 1 / 6$ as $x \to \infty$.

## Source correspondence

* Section 4.1: Proposition 4.2 (`\label{prop:alphasimple}`,
  `main.tex:444-465`), Corollary 4.3 (`\label{cor:expconstr}`, `main.tex:469-500`), Example 4.4
  (`main.tex:504-509`), Theorem 4.5 (`main.tex:513-539`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08924

section CyclicSymmetry

private def cycFin3 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def linearEquivOfPerm {F : Type*} [Field F] (σ : Fin 3 ≃ Fin 3) :
    (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) where
  toFun v j := v (σ.symm j)
  invFun v j := v (σ j)
  left_inv v := funext fun j ↦ by simp
  right_inv v := funext fun j ↦ by simp
  map_add' u v := funext fun j ↦ rfl
  map_smul' a v := funext fun j ↦ rfl

private lemma map_symm_map_pg {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (P : PG 3 F) :
    Projectivization.map e.symm.toLinearMap e.symm.injective
      (Projectivization.map e.toLinearMap e.injective P) = P := by
  conv_lhs => rw [← P.mk_rep]
  rw [Projectivization.map_mk, Projectivization.map_mk]
  conv_rhs => rw [← P.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨1, by simp⟩

private noncomputable def pgEquivOfLinear {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) : PG 3 F ≃ PG 3 F where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv := map_symm_map_pg e
  right_inv := map_symm_map_pg e.symm

private lemma coe_pgEquivOfLinear {F : Type*} [Field F] (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    ⇑(pgEquivOfLinear e) = Projectivization.map e.toLinearMap e.injective := rfl

private lemma pgEquivOfLinear_apply {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (P : PG 3 F) :
    pgEquivOfLinear e P = Projectivization.map e.toLinearMap e.injective P := rfl

private lemma pgEquivOfLinear_symm_apply {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (P : PG 3 F) :
    (pgEquivOfLinear e).symm P = Projectivization.map e.symm.toLinearMap e.symm.injective P := rfl

private lemma pgEquivOfLinear_perm_fundamentalPoint {F : Type*} [Field F] (σ : Fin 3 ≃ Fin 3)
    (i : Fin 3) :
    pgEquivOfLinear (linearEquivOfPerm (F := F) σ) (fundamentalPoint F i) =
      fundamentalPoint F (σ i) := by
  rw [pgEquivOfLinear_apply, fundamentalPoint_def, fundamentalPoint_def, Projectivization.map_mk,
    Projectivization.mk_eq_mk_iff']
  refine ⟨1, funext fun j ↦ ?_⟩
  simp only [linearEquivOfPerm, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
  by_cases hj : j = σ i
  · subst hj; simp
  · have hne : σ.symm j ≠ i := fun h ↦ hj (by rw [← h, σ.apply_symm_apply])
    simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]

private lemma image_pgEquivOfLinear_projectiveSpan {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (A : Set (PG 3 F)) :
    pgEquivOfLinear e '' projectiveSpan A = projectiveSpan (pgEquivOfLinear e '' A) := by
  rw [coe_pgEquivOfLinear, image_projectivizationMap_projectiveSpan]

private lemma image_pgEquivOfLinear_projectiveLine {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (P₁ P₂ : PG 3 F) :
    pgEquivOfLinear e '' projectiveLine P₁ P₂ =
      projectiveLine (pgEquivOfLinear e P₁) (pgEquivOfLinear e P₂) := by
  rw [coe_pgEquivOfLinear, image_projectivizationMap_projectiveLine]

private lemma alphaSet_map_pgEquivOfLinear {F : Type*} [Field F]
    (e : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (G : Finset (PG 3 F)) (P : PG 3 F) (s : ℕ) :
    alphaSet (G.map (pgEquivOfLinear e).toEmbedding) (pgEquivOfLinear e P) s = alphaSet G P s := by
  classical
  let φ := pgEquivOfLinear e
  rw [alphaSet_def, alphaSet_def]
  refine Finset.card_bij (fun S _ ↦ S.map φ.symm.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨fun Q hQ ↦ ?_, by simp [hS.1.2]⟩, ?_⟩
    · rcases Finset.mem_map.mp hQ with ⟨R, hR, rfl⟩
      rcases Finset.mem_map.mp (hS.1.1 hR) with ⟨T, hT, rfl⟩
      simpa [φ] using hT
    · have himg := image_pgEquivOfLinear_projectiveSpan e (S.map φ.symm.toEmbedding : Set _)
      have hset : pgEquivOfLinear e '' (S.map φ.symm.toEmbedding : Set (PG 3 F)) =
          (S : Set (PG 3 F)) := by
        ext Q
        simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
        exact ⟨by rintro ⟨_, ⟨R, hR, rfl⟩, rfl⟩; simpa [φ] using hR,
          fun hQ ↦ ⟨φ.symm Q, ⟨Q, hQ, rfl⟩, φ.apply_symm_apply Q⟩⟩
      rw [hset] at himg
      have hmem : φ P ∈ pgEquivOfLinear e ''
          projectiveSpan (S.map φ.symm.toEmbedding : Set (PG 3 F)) := himg.symm ▸ hS.2
      rcases hmem with ⟨Q, hQ, hQP⟩
      exact φ.injective hQP ▸ hQ
  · intro S₁ _ S₂ _ hEq
    ext Q
    have hmem := congr_arg (φ.symm Q ∈ ·) hEq
    simpa [Finset.mem_map] using hmem
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.map φ.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.map_subset_map.mpr hT.1.1, by simp [hT.1.2]⟩, ?_⟩
      have himg := image_pgEquivOfLinear_projectiveSpan e (T : Set (PG 3 F))
      rw [Finset.coe_map, Equiv.coe_toEmbedding]
      exact himg ▸ Set.mem_image_of_mem _ hT.2
    · ext Q
      simp

private lemma isBalancedQuasiArc_cyc {F : Type*} [Field F] {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) :
    IsBalancedQuasiArc (G.map (pgEquivOfLinear (linearEquivOfPerm cycFin3)).toEmbedding) x := by
  classical
  let e := linearEquivOfPerm (F := F) cycFin3
  let φ := pgEquivOfLinear e
  rcases (isBalancedQuasiArc_def G x).mp hG with ⟨G₁, G₂, G₃, hp⟩
  rcases isBalancedQuasiArcPartition_iff_span_eq_univ.mp hp with
    ⟨hGeq, hd₁, hd₂, hd₃, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hspan⟩
  have hφ0 : φ (fundamentalPoint F 0) = fundamentalPoint F 1 :=
    pgEquivOfLinear_perm_fundamentalPoint cycFin3 0
  have hφ1 : φ (fundamentalPoint F 1) = fundamentalPoint F 2 :=
    pgEquivOfLinear_perm_fundamentalPoint cycFin3 1
  have hφ2 : φ (fundamentalPoint F 2) = fundamentalPoint F 0 :=
    pgEquivOfLinear_perm_fundamentalPoint cycFin3 2
  have hFimg : φ '' fundamentalPointSet F 3 = fundamentalPointSet F 3 := by
    ext P
    simp only [Set.mem_image, mem_fundamentalPointSet_iff, isFundamentalPoint_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨cycFin3 i, pgEquivOfLinear_perm_fundamentalPoint cycFin3 i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fundamentalPoint F (cycFin3.symm i), ⟨cycFin3.symm i, rfl⟩,
        by rw [pgEquivOfLinear_perm_fundamentalPoint, cycFin3.apply_symm_apply]⟩
  have hL12 : φ '' fundamentalLine12 F = fundamentalLine23 F := by
    rw [fundamentalLine12_def, fundamentalLine23_def, image_pgEquivOfLinear_projectiveLine,
      hφ0, hφ1]
  have hL23 : φ '' fundamentalLine23 F = fundamentalLine31 F := by
    rw [fundamentalLine23_def, fundamentalLine31_def, image_pgEquivOfLinear_projectiveLine,
      hφ1, hφ2]
  have hL31 : φ '' fundamentalLine31 F = fundamentalLine12 F := by
    rw [fundamentalLine31_def, fundamentalLine12_def, image_pgEquivOfLinear_projectiveLine,
      hφ2, hφ0]
  refine (isBalancedQuasiArc_def _ x).mpr
    ⟨G₃.map φ.toEmbedding, G₁.map φ.toEmbedding, G₂.map φ.toEmbedding,
      isBalancedQuasiArcPartition_iff_span_eq_univ.mpr
        ⟨?_, ?_, ?_, ?_, by simpa, by simpa, by simpa, ?_, ?_, ?_, ?_⟩⟩
  · have himg : (G.map φ.toEmbedding : Set (PG 3 F)) = φ '' (G : Set (PG 3 F)) := by
      simp [Finset.coe_map]
    rw [himg, hGeq, Set.image_union, Set.image_union, Set.image_union, hFimg]
    simp only [Finset.coe_map, Equiv.coe_toEmbedding]
    ac_rfl
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, ← hFimg]
    exact Set.disjoint_image_of_injective φ.injective hd₃
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, ← hFimg]
    exact Set.disjoint_image_of_injective φ.injective hd₁
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, ← hFimg]
    exact Set.disjoint_image_of_injective φ.injective hd₂
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, ← hL31]
    exact Set.image_mono hs₃
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, ← hL12]
    exact Set.image_mono hs₁
  · rw [Finset.coe_map, Equiv.coe_toEmbedding, ← hL23]
    exact Set.image_mono hs₂
  · intro Q₁ hQ₁ Q₂ hQ₂ Q₃ hQ₃
    rcases Finset.mem_map.mp hQ₁ with ⟨P₃, hP₃, rfl⟩
    rcases Finset.mem_map.mp hQ₂ with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_map.mp hQ₃ with ⟨P₂, hP₂, rfl⟩
    have hsp := hspan P₁ hP₁ P₂ hP₂ P₃ hP₃
    have himg := image_pgEquivOfLinear_projectiveSpan e ({P₁, P₂, P₃} : Set (PG 3 F))
    rw [hsp, Set.image_univ_of_surjective φ.surjective, Set.image_insert_eq,
      Set.image_insert_eq, Set.image_singleton] at himg
    have hset : ({φ P₃, φ P₁, φ P₂} : Set (PG 3 F)) = {φ P₁, φ P₂, φ P₃} := by
      ext R; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    simp only [Equiv.coe_toEmbedding]
    rw [hset, ← himg]

end CyclicSymmetry

section Proposition42

variable {F : Type*} [Field F]

private lemma fundamentalPoint_mem_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) (i : Fin 3) : fundamentalPoint F i ∈ G := by
  rcases (isBalancedQuasiArc_def G x).mp hG with ⟨G₁, G₂, G₃, hp⟩
  rcases (isBalancedQuasiArcPartition_def G G₁ G₂ G₃ x).mp hp with ⟨hGeq, _⟩
  rw [← Finset.mem_coe, hGeq]
  exact Or.inl (Or.inl (Or.inl (mem_fundamentalPointSet_iff.mpr
    (isFundamentalPoint_fundamentalPoint i))))

private lemma alphaSet_fundamentalPoint_zero_one {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) : alphaSet G (fundamentalPoint F 0) 1 = 1 := by
  classical
  have hE0 : fundamentalPoint F 0 ∈ G := fundamentalPoint_mem_of_isBalancedQuasiArc hG 0
  rw [alphaSet_def]
  have hfilt : (G.powersetCard 1).filter
      (fun S : Finset (PG 3 F) ↦ fundamentalPoint F 0 ∈ projectiveSpan (S : Set (PG 3 F))) =
      {({fundamentalPoint F 0} : Finset (PG 3 F))} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hSG, hSc⟩, hspan⟩ ↦ ?_, fun hS ↦ ?_⟩
    · rcases Finset.card_eq_one.mp hSc with ⟨P, rfl⟩
      rw [Finset.coe_singleton, projectiveSpan_singleton, Set.mem_singleton_iff] at hspan
      rw [hspan]
    · subst hS
      exact ⟨⟨Finset.singleton_subset_iff.mpr hE0, Finset.card_singleton _⟩,
        subset_projectiveSpan _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _))⟩
  rw [hfilt, Finset.card_singleton]

private lemma alphaSet_fundamentalPoint_zero_two {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) :
    alphaSet G (fundamentalPoint F 0) 2 = 2 * Nat.choose (x + 2) 2 + x := by
  classical
  rcases (isBalancedQuasiArc_def G x).mp hG with ⟨G₁, G₂, G₃, hp⟩
  rcases (isBalancedQuasiArcPartition_def G G₁ G₂ G₃ x).mp hp with
    ⟨hGeq, hd₁, hd₂, hd₃, hd12, hd23, hd31, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃, hline⟩
  let E₀ : PG 3 F := fundamentalPoint F 0
  let L₁₂ : Finset (PG 3 F) := G.filter (· ∈ fundamentalLine12 F)
  let L₃₁ : Finset (PG 3 F) := G.filter (· ∈ fundamentalLine31 F)
  let F₁₂ : Finset (Finset (PG 3 F)) := L₁₂.powersetCard 2
  let F₃₁ : Finset (Finset (PG 3 F)) := L₃₁.powersetCard 2
  let F₂ : Finset (Finset (PG 3 F)) := G₂.image (fun Q ↦ ({E₀, Q} : Finset (PG 3 F)))
  have hE0_mem : E₀ ∈ G := fundamentalPoint_mem_of_isBalancedQuasiArc hG 0
  have hE0_L12 : E₀ ∈ fundamentalLine12 F := by
    rw [fundamentalLine12_def]; exact left_mem_projectiveLine _ _
  have hE0_L31 : E₀ ∈ fundamentalLine31 F := by
    rw [fundamentalLine31_def]; exact right_mem_projectiveLine _ _
  have hG2_sub : G₂ ⊆ G := fun Q hQ ↦ by
    rw [← Finset.mem_coe, hGeq]; exact Or.inl (Or.inr hQ)
  have hG2_ne_E0 : ∀ Q ∈ G₂, Q ≠ E₀ := fun Q hQ hEq ↦
    Set.disjoint_left.mp hd₂ (mem_fundamentalPointSet_iff.mpr
      (hEq ▸ isFundamentalPoint_fundamentalPoint 0)) hQ
  have hG2_not_L12 : ∀ Q ∈ G₂, Q ∉ fundamentalLine12 F := fun Q hQ hL ↦
    hG2_ne_E0 Q hQ (by
      have h1 : Q = fundamentalPoint F 1 := Set.mem_singleton_iff.mp
        (fundamentalLine12_inter_fundamentalLine23 (F := F) ▸ ⟨hL, hs₂ hQ⟩)
      exact False.elim (Set.disjoint_left.mp hd₂ (mem_fundamentalPointSet_iff.mpr
        (h1 ▸ isFundamentalPoint_fundamentalPoint 1)) hQ))
  have hG2_not_L31 : ∀ Q ∈ G₂, Q ∉ fundamentalLine31 F := fun Q hQ hL ↦
    hG2_ne_E0 Q hQ (by
      have h2 : Q = fundamentalPoint F 2 := Set.mem_singleton_iff.mp
        (fundamentalLine23_inter_fundamentalLine31 (F := F) ▸ ⟨hs₂ hQ, hL⟩)
      exact False.elim (Set.disjoint_left.mp hd₂ (mem_fundamentalPointSet_iff.mpr
        (h2 ▸ isFundamentalPoint_fundamentalPoint 2)) hQ))
  have hfilt : (G.powersetCard 2).filter
      (fun S : Finset (PG 3 F) ↦ E₀ ∈ projectiveSpan (S : Set (PG 3 F))) =
      F₁₂ ∪ F₃₁ ∪ F₂ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union]
    refine ⟨fun ⟨⟨hSG, hSc⟩, hspan⟩ ↦ ?_, ?_⟩
    · by_cases h12 : S ⊆ L₁₂
      · exact Or.inl (Or.inl (Finset.mem_powersetCard.mpr ⟨h12, hSc⟩))
      · by_cases h31 : S ⊆ L₃₁
        · exact Or.inl (Or.inr (Finset.mem_powersetCard.mpr ⟨h31, hSc⟩))
        · refine Or.inr ?_
          rcases Finset.card_eq_two.mp hSc with ⟨A, B, hAB, rfl⟩
          have hA : A ∈ G := hSG (Finset.mem_insert_self A {B})
          have hB : B ∈ G := hSG (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
          have hE0_in : E₀ ∈ ({A, B} : Finset (PG 3 F)) := by
            by_contra hnotE
            rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotE
            let ℓ := projectiveLine A B
            have hℓ : IsProjectiveLine ℓ := isProjectiveLine_projectiveLine hAB
            have hfund : IsFundamentalLine F ℓ := by
              by_contra hnf
              let T : Finset (PG 3 F) := {E₀, A, B}
              have hTG : T ⊆ G := by
                intro R hR
                simp only [T, Finset.mem_insert, Finset.mem_singleton] at hR
                rcases hR with (rfl | rfl | rfl) <;> assumption
              have hTℓ : (T : Set (PG 3 F)) ⊆ ℓ := by
                intro R hR
                simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at hR
                rcases hR with (hR | hR | hR)
                · rw [hR]; simpa [ℓ, projectiveLine_def] using hspan
                · rw [hR]; exact left_mem_projectiveLine A B
                · rw [hR]; exact right_mem_projectiveLine A B
              have hTc : T.card = 3 := by
                rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hnotE.1, hnotE.2⟩),
                  Finset.card_pair hAB]
              have := hline ℓ hℓ hnf T hTG hTℓ
              omega
            rcases isFundamentalLine_iff.mp hfund with (hEq | hEq | hEq)
            · apply h12
              intro R hR
              rw [Finset.mem_insert, Finset.mem_singleton] at hR
              refine Finset.mem_filter.mpr ⟨hSG (by simpa using hR), ?_⟩
              rcases hR with (hR | hR)
              · rw [hR, ← hEq]; exact left_mem_projectiveLine A B
              · rw [hR, ← hEq]; exact right_mem_projectiveLine A B
            · have h0 : E₀.rep 0 = 0 := (mem_fundamentalLine23_iff.mp (hEq ▸ by
                simpa [ℓ, projectiveLine_def] using hspan))
              exact ((rep_fundamentalPoint_eq_zero_iff 0 0).mp h0) rfl
            · apply h31
              intro R hR
              rw [Finset.mem_insert, Finset.mem_singleton] at hR
              refine Finset.mem_filter.mpr ⟨hSG (by simpa using hR), ?_⟩
              rcases hR with (hR | hR)
              · rw [hR, ← hEq]; exact left_mem_projectiveLine A B
              · rw [hR, ← hEq]; exact right_mem_projectiveLine A B
          have hpair : ∃ Q ∈ G, Q ≠ E₀ ∧ ({A, B} : Finset (PG 3 F)) = {E₀, Q} := by
            rw [Finset.mem_insert, Finset.mem_singleton] at hE0_in
            rcases hE0_in with (rfl | rfl)
            · exact ⟨B, hB, hAB.symm, rfl⟩
            · exact ⟨A, hA, hAB, Finset.pair_comm A E₀⟩
          rcases hpair with ⟨Q, hQG, hQE0, hpairEq⟩
          have hQnot12 : Q ∉ fundamentalLine12 F := fun hQL ↦ h12 fun R hR ↦ by
            rw [hpairEq, Finset.mem_insert, Finset.mem_singleton] at hR
            rcases hR with (rfl | rfl)
            · exact Finset.mem_filter.mpr ⟨hE0_mem, hE0_L12⟩
            · exact Finset.mem_filter.mpr ⟨hQG, hQL⟩
          have hQnot31 : Q ∉ fundamentalLine31 F := fun hQL ↦ h31 fun R hR ↦ by
            rw [hpairEq, Finset.mem_insert, Finset.mem_singleton] at hR
            rcases hR with (rfl | rfl)
            · exact Finset.mem_filter.mpr ⟨hE0_mem, hE0_L31⟩
            · exact Finset.mem_filter.mpr ⟨hQG, hQL⟩
          have hQG2 : Q ∈ G₂ := by
            have hmem : Q ∈ (G : Set (PG 3 F)) := Finset.mem_coe.mpr hQG
            rw [hGeq] at hmem
            rcases hmem with (((hF | h1) | h2) | h3)
            · rcases isFundamentalPoint_iff.mp (mem_fundamentalPointSet_iff.mp hF) with ⟨m, rfl⟩
              fin_cases m
              · exact False.elim (hQE0 rfl)
              · exact False.elim (hQnot12 (by
                  rw [fundamentalLine12_def]; exact right_mem_projectiveLine _ _))
              · exact False.elim (hQnot31 (by
                  rw [fundamentalLine31_def]; exact left_mem_projectiveLine _ _))
            · exact False.elim (hQnot12 (hs₁ h1))
            · exact h2
            · exact False.elim (hQnot31 (hs₃ h3))
          exact Finset.mem_image.mpr ⟨Q, hQG2, hpairEq.symm⟩
    · rintro ((hS12 | hS31) | hS2)
      · rcases Finset.mem_powersetCard.mp hS12 with ⟨hsub, hSc⟩
        refine ⟨⟨hsub.trans (Finset.filter_subset _ _), hSc⟩, ?_⟩
        rcases Finset.card_eq_two.mp hSc with ⟨A, B, hAB, rfl⟩
        have hA : A ∈ fundamentalLine12 F := (Finset.mem_filter.mp (hsub (by simp))).2
        have hB : B ∈ fundamentalLine12 F := (Finset.mem_filter.mp (hsub (by simp))).2
        have hlineEq : projectiveLine A B = fundamentalLine12 F :=
          projectiveLine_eq_of_isProjectiveLine isProjectiveLine_fundamentalLine12 hAB hA hB
        rw [Finset.coe_pair, ← projectiveLine_def]
        exact hlineEq.symm ▸ hE0_L12
      · rcases Finset.mem_powersetCard.mp hS31 with ⟨hsub, hSc⟩
        refine ⟨⟨hsub.trans (Finset.filter_subset _ _), hSc⟩, ?_⟩
        rcases Finset.card_eq_two.mp hSc with ⟨A, B, hAB, rfl⟩
        have hA : A ∈ fundamentalLine31 F := (Finset.mem_filter.mp (hsub (by simp))).2
        have hB : B ∈ fundamentalLine31 F := (Finset.mem_filter.mp (hsub (by simp))).2
        have hlineEq : projectiveLine A B = fundamentalLine31 F :=
          projectiveLine_eq_of_isProjectiveLine isProjectiveLine_fundamentalLine31 hAB hA hB
        rw [Finset.coe_pair, ← projectiveLine_def]
        exact hlineEq.symm ▸ hE0_L31
      · rcases Finset.mem_image.mp hS2 with ⟨Q, hQG2, rfl⟩
        refine ⟨⟨fun R hR ↦ ?_, Finset.card_pair (hG2_ne_E0 Q hQG2).symm⟩, ?_⟩
        · rw [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with (rfl | rfl)
          · exact hE0_mem
          · exact hG2_sub hQG2
        · exact subset_projectiveSpan _ (by simp)
  have hdisj12_31 : Disjoint F₁₂ F₃₁ := Finset.disjoint_left.mpr fun S h12 h31 ↦ by
    rcases Finset.mem_powersetCard.mp h12 with ⟨hs12, hSc⟩
    rcases Finset.mem_powersetCard.mp h31 with ⟨hs31, _⟩
    have hsubE0 : S ⊆ {E₀} := fun R hR ↦ Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp
      (fundamentalLine31_inter_fundamentalLine12 (F := F) ▸
        ⟨(Finset.mem_filter.mp (hs31 hR)).2, (Finset.mem_filter.mp (hs12 hR)).2⟩))
    have := Finset.card_le_card hsubE0
    rw [hSc, Finset.card_singleton] at this
    omega
  have hdisj_union_2 : Disjoint (F₁₂ ∪ F₃₁) F₂ := Finset.disjoint_left.mpr fun S hu h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨Q, hQG2, rfl⟩
    rcases Finset.mem_union.mp hu with (h12 | h31)
    · exact hG2_not_L12 Q hQG2
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp h12).1 (by simp))).2
    · exact hG2_not_L31 Q hQG2
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp h31).1 (by simp))).2
  have hinj2 : Set.InjOn (fun Q ↦ ({E₀, Q} : Finset (PG 3 F))) (G₂ : Set (PG 3 F)) := by
    intro Q₁ hQ₁ Q₂ _ hEq
    dsimp only at hEq
    have hmem : Q₁ ∈ ({E₀, Q₂} : Finset (PG 3 F)) := by rw [← hEq]; simp
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (hG2_ne_E0 Q₁ hQ₁)
  rw [alphaSet_def, hfilt, Finset.card_union_of_disjoint hdisj_union_2,
    Finset.card_union_of_disjoint hdisj12_31, Finset.card_powersetCard, Finset.card_powersetCard,
    hp.card_filter_fundamentalLine12, hp.card_filter_fundamentalLine31,
    Finset.card_image_of_injOn hinj2, hc₂]
  ring

private lemma alphaSet_fundamentalPoint_zero_three_le {G : Finset (PG 3 F)} {x s : ℕ}
    (hG : IsBalancedQuasiArc G x) (hs : 3 ≤ s) :
    alphaSet G (fundamentalPoint F 0) s = Nat.choose (3 * x + 3) s - Nat.choose (x + 2) s := by
  classical
  rcases (isBalancedQuasiArc_def G x).mp hG with ⟨G₁, G₂, G₃, hp⟩
  rcases (isBalancedQuasiArcPartition_def G G₁ G₂ G₃ x).mp hp with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hline⟩
  let E₀ : PG 3 F := fundamentalPoint F 0
  let L₂₃ : Finset (PG 3 F) := G.filter (· ∈ fundamentalLine23 F)
  have hL₂₃_sub : L₂₃ ⊆ G := Finset.filter_subset _ _
  have hfilt : (G.powersetCard s).filter
      (fun S : Finset (PG 3 F) ↦ E₀ ∉ projectiveSpan (S : Set (PG 3 F))) =
      L₂₃.powersetCard s := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨hSG, hSc⟩, hnot⟩ ↦ ⟨fun P hPS ↦ ?_, hSc⟩, fun ⟨hSL, hSc⟩ ↦
      ⟨⟨hSL.trans hL₂₃_sub, hSc⟩, fun hmem ↦ ?_⟩⟩
    · obtain ⟨A, hAS, B, hBS, C, hCS, hAB, hAC, hBC⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < S.card)
      have hcol : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X ≠ Y → X ≠ Z → Y ≠ Z →
          ∃ ℓ : Set (PG 3 F), IsProjectiveLine ℓ ∧ ({X, Y, Z} : Set (PG 3 F)) ⊆ ℓ := by
        intro X hXS Y hYS Z hZS hXY hXZ hYZ
        by_contra hno
        have huniv : projectiveSpan ({X, Y, Z} : Set (PG 3 F)) = Set.univ :=
          projectiveSpan_triple_eq_univ_iff.mpr ⟨hXY, hXZ, hYZ, hno⟩
        have hsub : ({X, Y, Z} : Set (PG 3 F)) ⊆ (S : Set (PG 3 F)) := by
          intro R hR
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
          rcases hR with (rfl | rfl | rfl) <;> exact Finset.mem_coe.mpr ‹_›
        exact hnot (projectiveSpan_mono hsub (huniv ▸ Set.mem_univ E₀))
      obtain ⟨ℓ, hℓ, hABC⟩ := hcol A hAS B hBS C hCS hAB hAC hBC
      have hℓ_eq : ℓ = projectiveLine A B :=
        (projectiveLine_eq_of_isProjectiveLine hℓ hAB (hABC (by simp)) (hABC (by simp))).symm
      have hSℓ : (S : Set (PG 3 F)) ⊆ ℓ := by
        intro D hDS
        by_cases hDA : D = A
        · subst hDA; exact hABC (by simp)
        · by_cases hDB : D = B
          · subst hDB; exact hABC (by simp)
          · obtain ⟨ℓ', hℓ', hABD⟩ :=
              hcol A hAS B hBS D hDS hAB (Ne.symm hDA) (Ne.symm hDB)
            have hℓ'_eq : ℓ' = projectiveLine A B :=
              (projectiveLine_eq_of_isProjectiveLine hℓ' hAB (hABD (by simp))
                (hABD (by simp))).symm
            rw [hℓ_eq, ← hℓ'_eq]
            exact hABD (by simp)
      have hfund : IsFundamentalLine F ℓ := by
        by_contra hnf
        have := hline ℓ hℓ hnf S hSG hSℓ
        omega
      have hAB_span : projectiveLine A B ⊆ projectiveSpan (S : Set (PG 3 F)) := by
        rw [projectiveLine_def]
        refine projectiveSpan_mono fun R hR ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
        rcases hR with (rfl | rfl) <;> exact Finset.mem_coe.mpr ‹_›
      rcases isFundamentalLine_iff.mp hfund with (hEq | hEq | hEq)
      · exact False.elim (hnot (hAB_span (hℓ_eq ▸ hEq ▸ (by
          rw [fundamentalLine12_def]; exact left_mem_projectiveLine _ _))))
      · exact Finset.mem_filter.mpr ⟨hSG hPS, hEq ▸ hSℓ (Finset.mem_coe.mpr hPS)⟩
      · exact False.elim (hnot (hAB_span (hℓ_eq ▸ hEq ▸ (by
          rw [fundamentalLine31_def]; exact right_mem_projectiveLine _ _))))
    · have hS23 : (S : Set (PG 3 F)) ⊆ fundamentalLine23 F := fun P hP ↦
        (Finset.mem_filter.mp (hSL (Finset.mem_coe.mp hP))).2
      have hsub : projectiveSpan (S : Set (PG 3 F)) ⊆ fundamentalLine23 F := by
        rcases (isProjectiveLine_def (fundamentalLine23 F)).mp isProjectiveLine_fundamentalLine23
          with ⟨W, _, hW⟩
        rw [hW] at hS23 ⊢
        intro P hP
        exact (mem_projectiveSpan_iff.mp hP).trans (iSup₂_le fun Q hQ ↦ hS23 hQ)
      have h0 : E₀.rep 0 = 0 := mem_fundamentalLine23_iff.mp (hsub hmem)
      exact ((rep_fundamentalPoint_eq_zero_iff 0 0).mp h0) rfl
  have htot := Finset.card_filter_add_card_filter_not
    (s := G.powersetCard s)
    (fun S : Finset (PG 3 F) ↦ E₀ ∈ projectiveSpan (S : Set (PG 3 F)))
  have hle : Nat.choose (x + 2) s ≤ Nat.choose (3 * x + 3) s :=
    Nat.choose_le_choose s (by omega)
  dsimp only [E₀] at htot
  rw [← alphaSet_def, hfilt, Finset.card_powersetCard, Finset.card_powersetCard,
    hp.card_eq, hp.card_filter_fundamentalLine23] at htot
  omega

private lemma alphaSet_fundamentalPoint_eq_zero {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) (i : Fin 3) (s : ℕ) :
    ∃ G' : Finset (PG 3 F), IsBalancedQuasiArc G' x ∧
      alphaSet G (fundamentalPoint F i) s = alphaSet G' (fundamentalPoint F 0) s := by
  let e := linearEquivOfPerm (F := F) cycFin3
  let φ := pgEquivOfLinear e
  fin_cases i
  · exact ⟨G, hG, rfl⟩
  · have h1 := isBalancedQuasiArc_cyc hG
    have h2 := isBalancedQuasiArc_cyc h1
    have hs1 := alphaSet_map_pgEquivOfLinear e G (fundamentalPoint F 1) s
    have hs2 := alphaSet_map_pgEquivOfLinear e (G.map φ.toEmbedding) (fundamentalPoint F 2) s
    rw [pgEquivOfLinear_perm_fundamentalPoint, show cycFin3 1 = 2 from rfl] at hs1
    rw [pgEquivOfLinear_perm_fundamentalPoint, show cycFin3 2 = 0 from rfl] at hs2
    exact ⟨_, h2, hs1.symm.trans hs2.symm⟩
  · have hs := alphaSet_map_pgEquivOfLinear e G (fundamentalPoint F 2) s
    rw [pgEquivOfLinear_perm_fundamentalPoint, show cycFin3 2 = 0 from rfl] at hs
    exact ⟨_, isBalancedQuasiArc_cyc hG, hs.symm⟩

/-- For a balanced quasi-arc $\mathcal{G}_x$ of weight $x$ and any fundamental point $E$,
$\alpha_E(\mathcal{G}_x, 1) = 1$. -/
theorem alphaSet_eq_one_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) {E : PG 3 F} (hE : IsFundamentalPoint E) :
    alphaSet G E 1 = 1 := by
  rcases isFundamentalPoint_iff.mp hE with ⟨i, rfl⟩
  rcases alphaSet_fundamentalPoint_eq_zero hG i 1 with ⟨G', hG', hEq⟩
  exact hEq.trans (alphaSet_fundamentalPoint_zero_one hG')

/-- For a balanced quasi-arc $\mathcal{G}_x$ of weight $x$ and any fundamental point $E$,
$\alpha_E(\mathcal{G}_x, 2) = 2 \binom{x + 2}{2} + x$. -/
theorem alphaSet_eq_two_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) {E : PG 3 F} (hE : IsFundamentalPoint E) :
    alphaSet G E 2 = 2 * Nat.choose (x + 2) 2 + x := by
  rcases isFundamentalPoint_iff.mp hE with ⟨i, rfl⟩
  rcases alphaSet_fundamentalPoint_eq_zero hG i 2 with ⟨G', hG', hEq⟩
  exact hEq.trans (alphaSet_fundamentalPoint_zero_two hG')

/-- For a balanced quasi-arc $\mathcal{G}_x$ of weight $x$, any fundamental point $E$, and any
$s \ge 3$, $\alpha_E(\mathcal{G}_x, s) = \binom{3x + 3}{s} - \binom{x + 2}{s}$. -/
theorem alphaSet_eq_sub_of_three_le_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x s : ℕ}
    (hG : IsBalancedQuasiArc G x) {E : PG 3 F} (hE : IsFundamentalPoint E) (hs : 3 ≤ s) :
    alphaSet G E s = Nat.choose (3 * x + 3) s - Nat.choose (x + 2) s := by
  rcases isFundamentalPoint_iff.mp hE with ⟨i, rfl⟩
  rcases alphaSet_fundamentalPoint_eq_zero hG i s with ⟨G', hG', hEq⟩
  exact hEq.trans (alphaSet_fundamentalPoint_zero_three_le hG' hs)

/-- For a balanced quasi-arc $\mathcal{G}_x$ of weight $x$, any fundamental point $E$, and
$3 \le s \le x + 2$, $\alpha_E(\mathcal{G}_x, s) = \binom{3x + 3}{s} - \binom{x + 2}{s}$. -/
theorem alphaSet_eq_sub_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x s : ℕ}
    (hG : IsBalancedQuasiArc G x) {E : PG 3 F} (hE : IsFundamentalPoint E)
    (hs : s ∈ Finset.Icc 3 (x + 2)) :
    alphaSet G E s = Nat.choose (3 * x + 3) s - Nat.choose (x + 2) s :=
  alphaSet_eq_sub_of_three_le_of_isBalancedQuasiArc hG hE (Finset.mem_Icc.mp hs).1

/-- For a balanced quasi-arc $\mathcal{G}_x$ of weight $x$, any fundamental point $E$, and
$x + 2 < s \le 3x + 2$, $\alpha_E(\mathcal{G}_x, s) = \binom{3x + 3}{s}$. -/
theorem alphaSet_eq_choose_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x s : ℕ}
    (hG : IsBalancedQuasiArc G x) {E : PG 3 F} (hE : IsFundamentalPoint E)
    (hs : s ∈ Finset.Icc (x + 3) (3 * x + 2)) :
    alphaSet G E s = Nat.choose (3 * x + 3) s := by
  have hs' := Finset.mem_Icc.mp hs
  rw [alphaSet_eq_sub_of_three_le_of_isBalancedQuasiArc hG hE (by omega),
    Nat.choose_eq_zero_of_lt (by omega : x + 2 < s), Nat.sub_zero]

/-- Every balanced quasi-arc $\mathcal{G}_x$ is balanced within the set of fundamental points. -/
theorem isFundamentalBalancedSet_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) : IsFundamentalBalancedSet G := by
  rw [isFundamentalBalancedSet_def]
  intro E E' hE hE' s hs
  rw [Finset.mem_Ico] at hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs2
  · rw [alphaSet_eq_one_of_isBalancedQuasiArc hG hE,
      alphaSet_eq_one_of_isBalancedQuasiArc hG hE']
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs2) with rfl | hs3
    · rw [alphaSet_eq_two_of_isBalancedQuasiArc hG hE,
        alphaSet_eq_two_of_isBalancedQuasiArc hG hE']
    · have hs3' : 3 ≤ s := Nat.succ_le_of_lt hs3
      rw [alphaSet_eq_sub_of_three_le_of_isBalancedQuasiArc hG hE hs3',
        alphaSet_eq_sub_of_three_le_of_isBalancedQuasiArc hG hE' hs3']

private lemma isBalancedQuasiArc_frameMap {E₁ E₂ E₃ : PG 3 F} {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x) :
    let hE := ((isGeneralBalancedQuasiArcWith_def E₁ E₂ E₃ G x).mp hG).1
    IsBalancedQuasiArc (G.map (pgEquivOfLinear (frameLinearEquiv hE)).toEmbedding) x := by
  intro hE
  exact (isGeneralBalancedQuasiArcWith_iff_map hE G x).mp hG

private lemma alphaSet_of_isGeneralBalancedQuasiArcWith_aux {E₁ E₂ E₃ : PG 3 F}
    {G : Finset (PG 3 F)} {x : ℕ} (hG : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x)
    {P : PG 3 F} (hP : P = E₁ ∨ P = E₂ ∨ P = E₃) (s : ℕ) :
    ∃ G' : Finset (PG 3 F), ∃ i : Fin 3,
      IsBalancedQuasiArc G' x ∧ alphaSet G P s = alphaSet G' (fundamentalPoint F i) s := by
  let hE := ((isGeneralBalancedQuasiArcWith_def E₁ E₂ E₃ G x).mp hG).1
  let e := frameLinearEquiv hE
  let G' := G.map (pgEquivOfLinear e).toEmbedding
  have hG' : IsBalancedQuasiArc G' x := isBalancedQuasiArc_frameMap hG
  rcases hP with (rfl | rfl | rfl)
  · refine ⟨G', 0, hG', ?_⟩
    have hmap := alphaSet_map_pgEquivOfLinear e G P s
    have hpt : pgEquivOfLinear e P = fundamentalPoint F 0 :=
      projectivizationMap_frameLinearEquiv_first hE
    exact (hpt ▸ hmap).symm
  · refine ⟨G', 1, hG', ?_⟩
    have hmap := alphaSet_map_pgEquivOfLinear e G P s
    have hpt : pgEquivOfLinear e P = fundamentalPoint F 1 :=
      projectivizationMap_frameLinearEquiv_second hE
    exact (hpt ▸ hmap).symm
  · refine ⟨G', 2, hG', ?_⟩
    have hmap := alphaSet_map_pgEquivOfLinear e G P s
    have hpt : pgEquivOfLinear e P = fundamentalPoint F 2 :=
      projectivizationMap_frameLinearEquiv_third hE
    exact (hpt ▸ hmap).symm

/-- Recovery counts for the reference points $E_1, E_2, E_3$ of a balanced quasi-arc relative to
an arbitrary non-collinear reference triangle. -/
theorem alphaSet_eq_one_of_isGeneralBalancedQuasiArcWith {E₁ E₂ E₃ : PG 3 F}
    {G : Finset (PG 3 F)} {x : ℕ} (hG : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x)
    {P : PG 3 F} (hP : P = E₁ ∨ P = E₂ ∨ P = E₃) : alphaSet G P 1 = 1 := by
  rcases alphaSet_of_isGeneralBalancedQuasiArcWith_aux hG hP 1 with ⟨G', i, hG', heq⟩
  exact heq.trans (alphaSet_eq_one_of_isBalancedQuasiArc hG'
    (isFundamentalPoint_fundamentalPoint i))

/-- Recovery count for $s = 2$ at any reference point $E_1, E_2, E_3$ of a general balanced
quasi-arc. -/
theorem alphaSet_eq_two_of_isGeneralBalancedQuasiArcWith {E₁ E₂ E₃ : PG 3 F}
    {G : Finset (PG 3 F)} {x : ℕ} (hG : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x)
    {P : PG 3 F} (hP : P = E₁ ∨ P = E₂ ∨ P = E₃) :
    alphaSet G P 2 = 2 * Nat.choose (x + 2) 2 + x := by
  rcases alphaSet_of_isGeneralBalancedQuasiArcWith_aux hG hP 2 with ⟨G', i, hG', heq⟩
  exact heq.trans (alphaSet_eq_two_of_isBalancedQuasiArc hG'
    (isFundamentalPoint_fundamentalPoint i))

/-- Recovery count for $3 \le s \le x + 2$ at any reference point $E_1, E_2, E_3$ of a general
balanced quasi-arc. -/
theorem alphaSet_eq_sub_of_isGeneralBalancedQuasiArcWith {E₁ E₂ E₃ : PG 3 F}
    {G : Finset (PG 3 F)} {x s : ℕ} (hG : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x)
    {P : PG 3 F} (hP : P = E₁ ∨ P = E₂ ∨ P = E₃) (hs : s ∈ Finset.Icc 3 (x + 2)) :
    alphaSet G P s = Nat.choose (3 * x + 3) s - Nat.choose (x + 2) s := by
  rcases alphaSet_of_isGeneralBalancedQuasiArcWith_aux hG hP s with ⟨G', i, hG', heq⟩
  exact heq.trans (alphaSet_eq_sub_of_isBalancedQuasiArc hG'
    (isFundamentalPoint_fundamentalPoint i) hs)

/-- Recovery count for $x + 2 < s \le 3x + 2$ at any reference point $E_1, E_2, E_3$ of a general
balanced quasi-arc. -/
theorem alphaSet_eq_choose_of_isGeneralBalancedQuasiArcWith {E₁ E₂ E₃ : PG 3 F}
    {G : Finset (PG 3 F)} {x s : ℕ} (hG : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x)
    {P : PG 3 F} (hP : P = E₁ ∨ P = E₂ ∨ P = E₃) (hs : s ∈ Finset.Icc (x + 3) (3 * x + 2)) :
    alphaSet G P s = Nat.choose (3 * x + 3) s := by
  rcases alphaSet_of_isGeneralBalancedQuasiArcWith_aux hG hP s with ⟨G', i, hG', heq⟩
  exact heq.trans (alphaSet_eq_choose_of_isBalancedQuasiArc hG'
    (isFundamentalPoint_fundamentalPoint i) hs)

end Proposition42

section Corollary43

variable {F : Type*} [Field F]

/-- Closed-form random access expectation $\mathbb{E}[\tau_E(\mathcal{G}_x)]$ at any fundamental
point $E$ of a balanced quasi-arc $\mathcal{G}_x$ of weight $x$. -/
theorem randomAccessExpectationSet_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) {E : PG 3 F} (hE : IsFundamentalPoint E) :
    randomAccessExpectationSet G E = distinctQuasiArcExpectationFormula x := by
  rw [randomAccessExpectationSet_eq_harmonic_sub_sum hG.hasFullProjectiveRankSet E, hG.card_eq]
  exact distinctQuasiArcExpectationFormula_eq_harmonic_sub_sum x (alphaSet G E)
    (alphaSet_eq_one_of_isBalancedQuasiArc hG hE)
    (alphaSet_eq_two_of_isBalancedQuasiArc hG hE)
    fun s hs ↦ alphaSet_eq_sub_of_three_le_of_isBalancedQuasiArc hG hE (Finset.mem_Icc.mp hs).1

/-- Closed-form worst-case fundamental expectation $\max_{E \in \mathcal{F}}
\mathbb{E}[\tau_E(\mathcal{G}_x)]$ for a balanced quasi-arc $\mathcal{G}_x$ of weight $x$. -/
theorem maxFundamentalExpectationSet_of_isBalancedQuasiArc {G : Finset (PG 3 F)} {x : ℕ}
    (hG : IsBalancedQuasiArc G x) :
    maxFundamentalExpectationSet G = distinctQuasiArcExpectationFormula x := by
  refine maxFundamentalExpectationSet_eq_of_forall_eq G _
    ⟨fundamentalPoint F 0, fundamentalPoint_mem_of_isBalancedQuasiArc hG 0,
      isFundamentalPoint_fundamentalPoint 0⟩
    fun E _ hE ↦ randomAccessExpectationSet_of_isBalancedQuasiArc hG hE

/-- Closed-form random access expectation at any reference point $E_1, E_2, E_3$ of a balanced
quasi-arc relative to an arbitrary non-collinear reference triangle. -/
theorem randomAccessExpectationSet_of_isGeneralBalancedQuasiArcWith {E₁ E₂ E₃ : PG 3 F}
    {G : Finset (PG 3 F)} {x : ℕ} (hG : IsGeneralBalancedQuasiArcWith E₁ E₂ E₃ G x)
    {P : PG 3 F} (hP : P = E₁ ∨ P = E₂ ∨ P = E₃) :
    randomAccessExpectationSet G P = distinctQuasiArcExpectationFormula x := by
  let hE := ((isGeneralBalancedQuasiArcWith_def E₁ E₂ E₃ G x).mp hG).1
  let e := frameLinearEquiv hE
  let G' := G.map (pgEquivOfLinear e).toEmbedding
  have hG' : IsBalancedQuasiArc G' x := isBalancedQuasiArc_frameMap hG
  have hG'card : G'.card = G.card := Finset.card_map _
  have hP' : IsFundamentalPoint (pgEquivOfLinear e P) := by
    rcases hP with (rfl | rfl | rfl)
    · rw [pgEquivOfLinear_apply, projectivizationMap_frameLinearEquiv_first hE]
      exact isFundamentalPoint_fundamentalPoint 0
    · rw [pgEquivOfLinear_apply, projectivizationMap_frameLinearEquiv_second hE]
      exact isFundamentalPoint_fundamentalPoint 1
    · rw [pgEquivOfLinear_apply, projectivizationMap_frameLinearEquiv_third hE]
      exact isFundamentalPoint_fundamentalPoint 2
  have hPmem : P ∈ projectiveSpan (G : Set (PG 3 F)) := by
    have hmem' : pgEquivOfLinear e P ∈ projectiveSpan (G' : Set (PG 3 F)) := by
      rw [(hasFullProjectiveRankSet_def G').mp hG'.hasFullProjectiveRankSet]
      exact Set.mem_univ _
    have himg := image_pgEquivOfLinear_projectiveSpan e (G : Set (PG 3 F))
    have hG'set : (G' : Set (PG 3 F)) = pgEquivOfLinear e '' G := by
      simp [G', Finset.coe_map]
    rw [hG'set, ← himg] at hmem'
    rcases hmem' with ⟨Q, hQ, hQP⟩
    exact (pgEquivOfLinear e).injective hQP ▸ hQ
  rw [randomAccessExpectationSet_eq_harmonic_sub_sum_of_mem_span hPmem]
  have heq := randomAccessExpectationSet_of_isBalancedQuasiArc hG' hP'
  rw [randomAccessExpectationSet_eq_harmonic_sub_sum hG'.hasFullProjectiveRankSet _,
    hG'card] at heq
  rw [← heq]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [alphaSet_map_pgEquivOfLinear]

end Corollary43

section Example44

local instance instFactPrimeFiveDistinct : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma distinctQuasiArcExpectationFormula_two :
    distinctQuasiArcExpectationFormula 2 = (201 : ℝ) / 70 := by
  rw [distinctQuasiArcExpectationFormula_def]
  have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num [Finset.prod_range_succ]

private lemma distinctQuasiArcExpectationFormula_one :
    distinctQuasiArcExpectationFormula 1 = (29 : ℝ) / 10 := by
  rw [distinctQuasiArcExpectationFormula_def]
  have hIcc : Finset.Icc 3 3 = {3} := by decide
  rw [hIcc, Finset.sum_singleton]
  norm_num [Finset.prod_range_succ]

/-- For the weight-$2$ balanced quasi-arc over $\mathbb{F}_5$, the random access expectation of
every fundamental point equals $201 / 70$. -/
theorem randomAccessExpectationSet_exampleQuasiArcQ5 {E : PG 3 (ZMod 5)}
    (hE : IsFundamentalPoint E) :
    randomAccessExpectationSet exampleQuasiArcQ5 E = (201 : ℝ) / 70 :=
  (randomAccessExpectationSet_of_isBalancedQuasiArc isBalancedQuasiArc_exampleQuasiArcQ5 hE).trans
    distinctQuasiArcExpectationFormula_two

/-- Worst-case fundamental expectation $201 / 70$ for the weight-$2$ balanced quasi-arc over
$\mathbb{F}_5$. -/
theorem maxFundamentalExpectationSet_exampleQuasiArcQ5 :
    maxFundamentalExpectationSet exampleQuasiArcQ5 = (201 : ℝ) / 70 :=
  (maxFundamentalExpectationSet_of_isBalancedQuasiArc isBalancedQuasiArc_exampleQuasiArcQ5).trans
    distinctQuasiArcExpectationFormula_two

/-- Decimal approximation $2.87 < \mathbb{E}[\tau_F(\mathcal{G})] < 2.88$ for the weight-$2$
balanced quasi-arc over $\mathbb{F}_5$. -/
theorem randomAccessExpectationSet_exampleQuasiArcQ5_approx {E : PG 3 (ZMod 5)}
    (hE : IsFundamentalPoint E) :
    (287 : ℝ) / 100 < randomAccessExpectationSet exampleQuasiArcQ5 E ∧
      randomAccessExpectationSet exampleQuasiArcQ5 E < (288 : ℝ) / 100 := by
  rw [randomAccessExpectationSet_exampleQuasiArcQ5 hE]
  constructor <;> norm_num

/-- For the weight-$1$ balanced quasi-arc over $\mathbb{F}_4$, the random access expectation of
every fundamental point equals $29 / 10 = 2.9$. -/
theorem randomAccessExpectationSet_exampleQuasiArcQ4 {E : PG 3 (GaloisField 2 2)}
    (hE : IsFundamentalPoint E) :
    randomAccessExpectationSet exampleQuasiArcQ4 E = (29 : ℝ) / 10 :=
  (randomAccessExpectationSet_of_isBalancedQuasiArc isBalancedQuasiArc_exampleQuasiArcQ4 hE).trans
    distinctQuasiArcExpectationFormula_one

/-- Worst-case fundamental expectation $29 / 10 = 2.9$ for the weight-$1$ balanced quasi-arc over
$\mathbb{F}_4$. -/
theorem maxFundamentalExpectationSet_exampleQuasiArcQ4 :
    maxFundamentalExpectationSet exampleQuasiArcQ4 = (29 : ℝ) / 10 :=
  (maxFundamentalExpectationSet_of_isBalancedQuasiArc isBalancedQuasiArc_exampleQuasiArcQ4).trans
    distinctQuasiArcExpectationFormula_one

end Example44

section Theorem45

/-- Finite-$x$ geometric-series upper bound on fundamental random access expectation for any
balanced quasi-arc of weight $x$. -/
theorem randomAccessExpectationSet_le_distinctQuasiArcUpperBound {F : Type*} [Field F]
    {G : Finset (PG 3 F)} {x : ℕ} (hG : IsBalancedQuasiArc G x) {E : PG 3 F}
    (hE : IsFundamentalPoint E) :
    randomAccessExpectationSet G E ≤ distinctQuasiArcUpperBound x :=
  (randomAccessExpectationSet_of_isBalancedQuasiArc hG hE).le.trans
    (distinctQuasiArcExpectationFormula_le_upperBound x)

/-- Finite-$x$ geometric-series upper bound on worst-case fundamental expectation for any balanced
quasi-arc of weight $x$. -/
theorem maxFundamentalExpectationSet_le_distinctQuasiArcUpperBound {F : Type*} [Field F]
    {G : Finset (PG 3 F)} {x : ℕ} (hG : IsBalancedQuasiArc G x) :
    maxFundamentalExpectationSet G ≤ distinctQuasiArcUpperBound x :=
  (maxFundamentalExpectationSet_of_isBalancedQuasiArc hG).le.trans
    (distinctQuasiArcExpectationFormula_le_upperBound x)

/-- Exact limit $3 - 1 / 6$ of fundamental random access expectation for any sequence of balanced
quasi-arcs of weight $x \to \infty$. -/
theorem tendsto_randomAccessExpectationSet_of_isBalancedQuasiArc
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Finset (PG 3 (F x))) (hG : ∀ x, IsBalancedQuasiArc (G x) x)
    (E : ∀ x, PG 3 (F x)) (hE : ∀ x, IsFundamentalPoint (E x)) :
    Filter.Tendsto (fun x ↦ randomAccessExpectationSet (G x) (E x))
      Filter.atTop (nhds (3 - 1 / 6 : ℝ)) :=
  tendsto_distinctQuasiArcExpectationFormula.congr fun x ↦
    (randomAccessExpectationSet_of_isBalancedQuasiArc (hG x) (hE x)).symm

/-- Asymptotic upper bound $\limsup_{x \to \infty} \mathbb{E}[\tau_E(\mathcal{G}_x)] \le 3 - 1/6$
for any sequence of balanced quasi-arcs of weight $x$. -/
theorem limsup_randomAccessExpectationSet_le_of_isBalancedQuasiArc
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Finset (PG 3 (F x))) (hG : ∀ x, IsBalancedQuasiArc (G x) x)
    (E : ∀ x, PG 3 (F x)) (hE : ∀ x, IsFundamentalPoint (E x)) :
    Filter.limsup (fun x ↦ randomAccessExpectationSet (G x) (E x)) Filter.atTop ≤ 3 - 1 / 6 := by
  have hcongr : (fun x ↦ randomAccessExpectationSet (G x) (E x)) =
      distinctQuasiArcExpectationFormula :=
    funext fun x ↦ randomAccessExpectationSet_of_isBalancedQuasiArc (hG x) (hE x)
  rw [hcongr]
  exact limsup_distinctQuasiArcExpectationFormula_le

/-- Normalized asymptotic upper bound $\limsup_{x \to \infty} \mathbb{E}[\tau_E(\mathcal{G}_x)] / 3
\le 17 / 18$ for any sequence of balanced quasi-arcs of weight $x$. -/
theorem limsup_randomAccessExpectationSet_div_three_le_of_isBalancedQuasiArc
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Finset (PG 3 (F x))) (hG : ∀ x, IsBalancedQuasiArc (G x) x)
    (E : ∀ x, PG 3 (F x)) (hE : ∀ x, IsFundamentalPoint (E x)) :
    Filter.limsup (fun x ↦ randomAccessExpectationSet (G x) (E x) / 3) Filter.atTop ≤
      (17 : ℝ) / 18 := by
  have ht := (tendsto_randomAccessExpectationSet_of_isBalancedQuasiArc G hG E hE).div_const 3
  exact ht.limsup_eq.le.trans_eq (by norm_num)

/-- Exact limit $3 - 1 / 6$ of worst-case fundamental expectation for any sequence of balanced
quasi-arcs of weight $x \to \infty$. -/
theorem tendsto_maxFundamentalExpectationSet_of_isBalancedQuasiArc
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Finset (PG 3 (F x))) (hG : ∀ x, IsBalancedQuasiArc (G x) x) :
    Filter.Tendsto (fun x ↦ maxFundamentalExpectationSet (G x))
      Filter.atTop (nhds (3 - 1 / 6 : ℝ)) :=
  tendsto_distinctQuasiArcExpectationFormula.congr fun x ↦
    (maxFundamentalExpectationSet_of_isBalancedQuasiArc (hG x)).symm

/-- Asymptotic upper bound $\limsup_{x \to \infty} \max_{E} \mathbb{E}[\tau_E(\mathcal{G}_x)]
\le 3 - 1 / 6$ for any sequence of balanced quasi-arcs of weight $x$. -/
theorem limsup_maxFundamentalExpectationSet_le_of_isBalancedQuasiArc
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Finset (PG 3 (F x))) (hG : ∀ x, IsBalancedQuasiArc (G x) x) :
    Filter.limsup (fun x ↦ maxFundamentalExpectationSet (G x)) Filter.atTop ≤ 3 - 1 / 6 := by
  have hcongr : (fun x ↦ maxFundamentalExpectationSet (G x)) =
      distinctQuasiArcExpectationFormula :=
    funext fun x ↦ maxFundamentalExpectationSet_of_isBalancedQuasiArc (hG x)
  rw [hcongr]
  exact limsup_distinctQuasiArcExpectationFormula_le

/-- Normalized asymptotic upper bound $\limsup_{x \to \infty} \max_{E}
\mathbb{E}[\tau_E(\mathcal{G}_x)] / 3 \le 17 / 18$. -/
theorem limsup_maxFundamentalExpectationSet_div_three_le_of_isBalancedQuasiArc
    {F : ℕ → Type*} [∀ x, Field (F x)]
    (G : ∀ x, Finset (PG 3 (F x))) (hG : ∀ x, IsBalancedQuasiArc (G x) x) :
    Filter.limsup (fun x ↦ maxFundamentalExpectationSet (G x) / 3) Filter.atTop ≤
      (17 : ℝ) / 18 := by
  have ht := (tendsto_maxFundamentalExpectationSet_of_isBalancedQuasiArc G hG).div_const 3
  exact ht.limsup_eq.le.trans_eq (by norm_num)

/-- Unconditional convergence of worst-case fundamental expectation for the canonical prime-field
balanced quasi-arc family `canonicalBalancedQuasiArc x` to $3 - 1 / 6$. -/
theorem canonicalBalancedQuasiArc_expectation_tendsto :
    Filter.Tendsto (fun x ↦ maxFundamentalExpectationSet (canonicalBalancedQuasiArc x))
      Filter.atTop (nhds (3 - 1 / 6 : ℝ)) :=
  tendsto_maxFundamentalExpectationSet_of_isBalancedQuasiArc
    canonicalBalancedQuasiArc isBalancedQuasiArc_canonicalBalancedQuasiArc

/-- Unconditional asymptotic upper bound $\limsup_{x \to \infty} \max_E
\mathbb{E}[\tau_E(\mathrm{canonicalBalancedQuasiArc}(x))] \le 3 - 1 / 6$. -/
theorem canonicalBalancedQuasiArc_expectation_limsup_le :
    Filter.limsup (fun x ↦ maxFundamentalExpectationSet (canonicalBalancedQuasiArc x))
      Filter.atTop ≤ 3 - 1 / 6 :=
  limsup_maxFundamentalExpectationSet_le_of_isBalancedQuasiArc
    canonicalBalancedQuasiArc isBalancedQuasiArc_canonicalBalancedQuasiArc

/-- Unconditional normalized asymptotic upper bound $\limsup_{x \to \infty} \max_E
\mathbb{E}[\tau_E(\mathrm{canonicalBalancedQuasiArc}(x))] / 3 \le 17 / 18$. -/
theorem canonicalBalancedQuasiArc_expectation_div_three_limsup_le :
    Filter.limsup (fun x ↦ maxFundamentalExpectationSet (canonicalBalancedQuasiArc x) / 3)
      Filter.atTop ≤ (17 : ℝ) / 18 :=
  limsup_maxFundamentalExpectationSet_div_three_le_of_isBalancedQuasiArc
    canonicalBalancedQuasiArc isBalancedQuasiArc_canonicalBalancedQuasiArc

end Theorem45

end Papers.arxiv_2411_08924

end
