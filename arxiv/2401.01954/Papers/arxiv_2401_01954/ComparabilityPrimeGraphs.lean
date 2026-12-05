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

public import Papers.arxiv_2401_01954.ComparabilityUniqueOrientation

/-!
# Sumner's Prime Vertex-Deletion Lemma

This module proves Sumner's vertex-deletion lemma for finite prime simple graphs: every finite
simple graph $G$ on $|V| \ge 6$ vertices having no nontrivial proper autonomous set (module)
contains a vertex $v$ such that $G - v$ also has no nontrivial proper module.

## Main declarations

- `Papers.arxiv_2401_01954.IsPrimeSet`: predicate asserting that the induced subgraph on a
  subset has no nontrivial proper module.
- `Papers.arxiv_2401_01954.exists_prime_delete_vertex`: existence of a prime single-vertex
  deletion in any finite prime simple graph on at least $6$ vertices.

## Source correspondence

- Supporting order-theoretic ingredient for Section 2 (`paper.tex`,
  line 94) and Section 4.2 (`paper.tex`, line 341): $\mathcal{R}^p(G) = k \iff \dim(P_G) = k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section PrimeDeletion

/-- A subset `S : Set W` is **prime** in `G` if `G.induce S` has no nontrivial proper module. -/
def IsPrimeSet {W : Type*} (G : SimpleGraph W) (S : Set W) : Prop :=
  ∀ M : Set S, IsModule (G.induce S) M → Nontrivial {x : S // x ∈ M} → M = Set.univ

lemma isPrimeSet_of_iso {W : Type*} {G : SimpleGraph W} {S T : Set W}
    (e : (G.induce S) ≃g (G.induce T)) (hS : IsPrimeSet G S) : IsPrimeSet G T := by
  intro M hM hMnt
  let M' : Set S := e ⁻¹' M
  have hM' : IsModule (G.induce S) M' := by
    intro z hz
    rcases hM (e z) hz with hall | hnone
    · left; intro x hx; exact e.map_rel_iff'.mp (hall (e x) hx)
    · right; intro x hx hzx; exact hnone (e x) hx (e.map_rel_iff'.mpr hzx)
  have hM'nt : Nontrivial {x : S // x ∈ M'} := by
    obtain ⟨a, b, hab⟩ := hMnt.exists_pair_ne
    refine ⟨⟨⟨e.symm a.1, by simp [M', a.2]⟩, ⟨e.symm b.1, by simp [M', b.2]⟩, fun h ↦ hab ?_⟩⟩
    exact Subtype.ext (e.symm.injective (Subtype.mk.inj h))
  have huniv' : M' = Set.univ := hS M' hM' hM'nt
  ext y
  simp only [Set.mem_univ, iff_true]
  have hy : e.symm y ∈ M' := huniv' ▸ Set.mem_univ _
  simpa [M'] using hy

lemma isPrimeSet_swap_vertex {W : Type*} {G : SimpleGraph W} {U : Set W}
    (hU : IsPrimeSet G U) {u x : W} (huU : u ∈ U) (hxU : x ∉ U)
    (htwin : ∀ v ∈ U, v ≠ u → (G.Adj x v ↔ G.Adj u v)) :
    IsPrimeSet G ((U \ {u}) ∪ {x}) := by
  classical
  let U' : Set W := (U \ {u}) ∪ {x}
  let toF : U → U' := fun v ↦
    if hvu : v.1 = u then ⟨x, Or.inr rfl⟩
    else ⟨v.1, Or.inl ⟨v.2, hvu⟩⟩
  let invF : U' → U := fun w ↦
    if hwx : w.1 = x then ⟨u, huU⟩
    else ⟨w.1, by
      rcases w.2 with ⟨hwU, _⟩ | hwx'
      · exact hwU
      · exact absurd hwx' hwx⟩
  refine isPrimeSet_of_iso
    { toFun := toF, invFun := invF,
      left_inv := fun v ↦ by
        dsimp [toF, invF]
        by_cases hvu : v.1 = u
        · simp only [hvu, ↓reduceDIte]; exact Subtype.ext hvu.symm
        · have hvx : v.1 ≠ x := fun h ↦ hxU (h ▸ v.2)
          simp only [hvu, hvx, ↓reduceDIte],
      right_inv := fun w ↦ by
        dsimp [toF, invF]
        by_cases hwx : w.1 = x
        · simp only [hwx, ↓reduceDIte]; exact Subtype.ext hwx.symm
        · have hwu : w.1 ≠ u := by
            rcases w.2 with ⟨_, hwu⟩ | hwx'
            · exact hwu
            · exact absurd hwx' hwx
          simp only [hwx, hwu, ↓reduceDIte]; rfl,
      map_rel_iff' := fun {a b} ↦ by
        dsimp [toF]
        by_cases ha : a.1 = u <;> by_cases hb : b.1 = u
        · simp only [ha, hb, ↓reduceDIte]; simp [ha, hb]
        · simp only [ha, hb, ↓reduceDIte]; subst ha; exact htwin b.1 b.2 hb
        · simp only [ha, hb, ↓reduceDIte]; subst hb; simpa [adj_comm] using htwin a.1 a.2 ha
        · simp only [ha, hb, ↓reduceDIte]; rfl } hU

/-- Every induced path $P_4$ on four vertices is prime. -/
lemma isPrimeSet_P4 {W : Type*} {G : SimpleGraph W} {v₁ v₂ v₃ v₄ : W}
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄) :
    IsPrimeSet G {v₁, v₂, v₃, v₄} := by
  let B : Set W := {v₁, v₂, v₃, v₄}
  have h12_ne : v₁ ≠ v₂ := G.ne_of_adj h12
  have h23_ne : v₂ ≠ v₃ := G.ne_of_adj h23
  have h34_ne : v₃ ≠ v₄ := G.ne_of_adj h34
  have h13_ne : v₁ ≠ v₃ := fun h ↦ h14 (h ▸ h34)
  have h14_ne : v₁ ≠ v₄ := fun h ↦ h24 (h ▸ h12).symm
  have h24_ne : v₂ ≠ v₄ := fun h ↦ h14 (h ▸ h12)
  have hv₁B : v₁ ∈ B := Or.inl rfl
  have hv₂B : v₂ ∈ B := Or.inr (Or.inl rfl)
  have hv₃B : v₃ ∈ B := Or.inr (Or.inr (Or.inl rfl))
  have hv₄B : v₄ ∈ B := Or.inr (Or.inr (Or.inr rfl))
  intro M hM hMnt
  by_contra hne_univ
  have hex_out : ∃ z : B, z ∉ M := by
    by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨z, hzM⟩ := hex_out
  obtain ⟨a, b, hab⟩ := hMnt.exists_pair_ne
  have hab_val : a.1.1 ≠ b.1.1 := fun h ↦ hab (Subtype.ext (Subtype.ext h))
  have haz_val : a.1.1 ≠ z.1 := fun h ↦ hzM (Subtype.ext h ▸ a.2)
  have hbz_val : b.1.1 ≠ z.1 := fun h ↦ hzM (Subtype.ext h ▸ b.2)
  have hall_or_none : (∀ x ∈ M, G.Adj z.1 x.1) ∨ (∀ x ∈ M, ¬ G.Adj z.1 x.1) := hM z hzM
  rcases z.2 with hz1 | hz2 | hz3 | hz4
  · rw [hz1] at hall_or_none haz_val hbz_val
    rcases hall_or_none with hall | hnone
    · have ha2 : a.1.1 = v₂ := by
        rcases a.1.2 with h | h | h | h
        · exact absurd h haz_val
        · exact h
        · exact absurd (h ▸ hall a.1 a.2) h13
        · exact absurd (h ▸ hall a.1 a.2) h14
      have hb2 : b.1.1 = v₂ := by
        rcases b.1.2 with h | h | h | h
        · exact absurd h hbz_val
        · exact h
        · exact absurd (h ▸ hall b.1 b.2) h13
        · exact absurd (h ▸ hall b.1 b.2) h14
      exact hab_val (ha2.trans hb2.symm)
    · have hv₂M : (⟨v₂, hv₂B⟩ : B) ∉ M := fun h ↦ hnone ⟨v₂, hv₂B⟩ h h12
      have ha34 : a.1.1 = v₃ ∨ a.1.1 = v₄ := by
        rcases a.1.2 with h | h | h | h
        · exact absurd h haz_val
        · exact absurd ((Subtype.ext h : a.1 = ⟨v₂, hv₂B⟩) ▸ a.2) hv₂M
        · exact Or.inl h
        · exact Or.inr h
      have hb34 : b.1.1 = v₃ ∨ b.1.1 = v₄ := by
        rcases b.1.2 with h | h | h | h
        · exact absurd h hbz_val
        · exact absurd ((Subtype.ext h : b.1 = ⟨v₂, hv₂B⟩) ▸ b.2) hv₂M
        · exact Or.inl h
        · exact Or.inr h
      have hv₃M : (⟨v₃, hv₃B⟩ : B) ∈ M := by
        rcases ha34 with ha | ha <;> rcases hb34 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext ha : a.1 = ⟨v₃, hv₃B⟩) ▸ a.2
        · exact (Subtype.ext hb : b.1 = ⟨v₃, hv₃B⟩) ▸ b.2
        · exact absurd (ha.trans hb.symm) hab_val
      have hv₄M : (⟨v₄, hv₄B⟩ : B) ∈ M := by
        rcases ha34 with ha | ha <;> rcases hb34 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext hb : b.1 = ⟨v₄, hv₄B⟩) ▸ b.2
        · exact (Subtype.ext ha : a.1 = ⟨v₄, hv₄B⟩) ▸ a.2
        · exact absurd (ha.trans hb.symm) hab_val
      rcases hM ⟨v₂, hv₂B⟩ hv₂M with hall2 | hnone2
      · exact h24 (hall2 ⟨v₄, hv₄B⟩ hv₄M)
      · exact hnone2 ⟨v₃, hv₃B⟩ hv₃M h23
  · rw [hz2] at hall_or_none haz_val hbz_val
    rcases hall_or_none with hall | hnone
    · have hv₄M : (⟨v₄, hv₄B⟩ : B) ∉ M := fun h ↦ h24 (hall ⟨v₄, hv₄B⟩ h)
      have ha13 : a.1.1 = v₁ ∨ a.1.1 = v₃ := by
        rcases a.1.2 with h | h | h | h
        · exact Or.inl h
        · exact absurd h haz_val
        · exact Or.inr h
        · rw [Set.mem_singleton_iff] at h
          exact absurd ((Subtype.ext h : a.1 = ⟨v₄, hv₄B⟩) ▸ a.2) hv₄M
      have hb13 : b.1.1 = v₁ ∨ b.1.1 = v₃ := by
        rcases b.1.2 with h | h | h | h
        · exact Or.inl h
        · exact absurd h hbz_val
        · exact Or.inr h
        · rw [Set.mem_singleton_iff] at h
          exact absurd ((Subtype.ext h : b.1 = ⟨v₄, hv₄B⟩) ▸ b.2) hv₄M
      have hv₁M : (⟨v₁, hv₁B⟩ : B) ∈ M := by
        rcases ha13 with ha | ha <;> rcases hb13 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext ha : a.1 = ⟨v₁, hv₁B⟩) ▸ a.2
        · exact (Subtype.ext hb : b.1 = ⟨v₁, hv₁B⟩) ▸ b.2
        · exact absurd (ha.trans hb.symm) hab_val
      have hv₃M : (⟨v₃, hv₃B⟩ : B) ∈ M := by
        rcases ha13 with ha | ha <;> rcases hb13 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext hb : b.1 = ⟨v₃, hv₃B⟩) ▸ b.2
        · exact (Subtype.ext ha : a.1 = ⟨v₃, hv₃B⟩) ▸ a.2
        · exact absurd (ha.trans hb.symm) hab_val
      rcases hM ⟨v₄, hv₄B⟩ hv₄M with hall4 | hnone4
      · exact h14 (hall4 ⟨v₁, hv₁B⟩ hv₁M).symm
      · exact hnone4 ⟨v₃, hv₃B⟩ hv₃M h34.symm
    · have ha4 : a.1.1 = v₄ := by
        rcases a.1.2 with h | h | h | h
        · exact absurd h12.symm (by have h' := hnone a.1 a.2; rwa [h] at h')
        · exact absurd h haz_val
        · exact absurd h23 (by have h' := hnone a.1 a.2; rwa [h] at h')
        · exact h
      have hb4 : b.1.1 = v₄ := by
        rcases b.1.2 with h | h | h | h
        · exact absurd h12.symm (by have h' := hnone b.1 b.2; rwa [h] at h')
        · exact absurd h hbz_val
        · exact absurd h23 (by have h' := hnone b.1 b.2; rwa [h] at h')
        · exact h
      exact hab_val (ha4.trans hb4.symm)
  · rw [hz3] at hall_or_none haz_val hbz_val
    rcases hall_or_none with hall | hnone
    · have hv₁M : (⟨v₁, hv₁B⟩ : B) ∉ M := fun h ↦ h13 (hall ⟨v₁, hv₁B⟩ h).symm
      have ha24 : a.1.1 = v₂ ∨ a.1.1 = v₄ := by
        rcases a.1.2 with h | h | h | h
        · exact absurd ((Subtype.ext h : a.1 = ⟨v₁, hv₁B⟩) ▸ a.2) hv₁M
        · exact Or.inl h
        · exact absurd h haz_val
        · exact Or.inr h
      have hb24 : b.1.1 = v₂ ∨ b.1.1 = v₄ := by
        rcases b.1.2 with h | h | h | h
        · exact absurd ((Subtype.ext h : b.1 = ⟨v₁, hv₁B⟩) ▸ b.2) hv₁M
        · exact Or.inl h
        · exact absurd h hbz_val
        · exact Or.inr h
      have hv₂M : (⟨v₂, hv₂B⟩ : B) ∈ M := by
        rcases ha24 with ha | ha <;> rcases hb24 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext ha : a.1 = ⟨v₂, hv₂B⟩) ▸ a.2
        · exact (Subtype.ext hb : b.1 = ⟨v₂, hv₂B⟩) ▸ b.2
        · exact absurd (ha.trans hb.symm) hab_val
      have hv₄M : (⟨v₄, hv₄B⟩ : B) ∈ M := by
        rcases ha24 with ha | ha <;> rcases hb24 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext hb : b.1 = ⟨v₄, hv₄B⟩) ▸ b.2
        · exact (Subtype.ext ha : a.1 = ⟨v₄, hv₄B⟩) ▸ a.2
        · exact absurd (ha.trans hb.symm) hab_val
      rcases hM ⟨v₁, hv₁B⟩ hv₁M with hall1 | hnone1
      · exact h14 (hall1 ⟨v₄, hv₄B⟩ hv₄M)
      · exact hnone1 ⟨v₂, hv₂B⟩ hv₂M h12
    · have ha1 : a.1.1 = v₁ := by
        rcases a.1.2 with h | h | h | h
        · exact h
        · exact absurd h23.symm (by have h' := hnone a.1 a.2; rwa [h] at h')
        · exact absurd h haz_val
        · exact absurd h34 (by have h' := hnone a.1 a.2; rwa [h] at h')
      have hb1 : b.1.1 = v₁ := by
        rcases b.1.2 with h | h | h | h
        · exact h
        · exact absurd h23.symm (by have h' := hnone b.1 b.2; rwa [h] at h')
        · exact absurd h hbz_val
        · exact absurd h34 (by have h' := hnone b.1 b.2; rwa [h] at h')
      exact hab_val (ha1.trans hb1.symm)
  · rw [Set.mem_singleton_iff] at hz4
    rw [hz4] at hall_or_none haz_val hbz_val
    rcases hall_or_none with hall | hnone
    · have ha3 : a.1.1 = v₃ := by
        rcases a.1.2 with h | h | h | h
        · exact absurd (h ▸ hall a.1 a.2).symm h14
        · exact absurd (h ▸ hall a.1 a.2).symm h24
        · exact h
        · exact absurd h haz_val
      have hb3 : b.1.1 = v₃ := by
        rcases b.1.2 with h | h | h | h
        · exact absurd (h ▸ hall b.1 b.2).symm h14
        · exact absurd (h ▸ hall b.1 b.2).symm h24
        · exact h
        · exact absurd h hbz_val
      exact hab_val (ha3.trans hb3.symm)
    · have hv₃M : (⟨v₃, hv₃B⟩ : B) ∉ M := fun h ↦ hnone ⟨v₃, hv₃B⟩ h h34.symm
      have ha12 : a.1.1 = v₁ ∨ a.1.1 = v₂ := by
        rcases a.1.2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ((Subtype.ext h : a.1 = ⟨v₃, hv₃B⟩) ▸ a.2) hv₃M
        · exact absurd h haz_val
      have hb12 : b.1.1 = v₁ ∨ b.1.1 = v₂ := by
        rcases b.1.2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ((Subtype.ext h : b.1 = ⟨v₃, hv₃B⟩) ▸ b.2) hv₃M
        · exact absurd h hbz_val
      have hv₁M : (⟨v₁, hv₁B⟩ : B) ∈ M := by
        rcases ha12 with ha | ha <;> rcases hb12 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext ha : a.1 = ⟨v₁, hv₁B⟩) ▸ a.2
        · exact (Subtype.ext hb : b.1 = ⟨v₁, hv₁B⟩) ▸ b.2
        · exact absurd (ha.trans hb.symm) hab_val
      have hv₂M : (⟨v₂, hv₂B⟩ : B) ∈ M := by
        rcases ha12 with ha | ha <;> rcases hb12 with hb | hb
        · exact absurd (ha.trans hb.symm) hab_val
        · exact (Subtype.ext hb : b.1 = ⟨v₂, hv₂B⟩) ▸ b.2
        · exact (Subtype.ext ha : a.1 = ⟨v₂, hv₂B⟩) ▸ a.2
        · exact absurd (ha.trans hb.symm) hab_val
      rcases hM ⟨v₃, hv₃B⟩ hv₃M with hall3 | hnone3
      · exact h13 (hall3 ⟨v₁, hv₁B⟩ hv₁M).symm
      · exact hnone3 ⟨v₂, hv₂B⟩ hv₂M h23.symm

/-- Substituting a module `N` (represented by `n₀ ∈ N`) into a module `M₁` of `G[(W \ N) ∪ {n₀}]`
yields a module of `G`. -/
lemma isModule_expand {W : Type*} {G : SimpleGraph W} {N : Set W}
    (hN : IsModule G N) {n₀ : W} (hn₀ : n₀ ∈ N)
    (M₁ : Set {x : W | x ∉ N ∨ x = n₀})
    (hM₁ : IsModule (G.induce {x : W | x ∉ N ∨ x = n₀}) M₁) :
    IsModule G {x : W | (x ∈ N ∧ ⟨n₀, Or.inr rfl⟩ ∈ M₁) ∨ (∃ hx : x ∉ N, ⟨x, Or.inl hx⟩ ∈ M₁)} := by
  intro z hz
  dsimp [Set.mem_ofPred_eq] at hz
  rw [not_or] at hz
  by_cases hzN : z ∈ N
  · have hn₀_not_M₁ : (⟨n₀, Or.inr rfl⟩ : {x : W | x ∉ N ∨ x = n₀}) ∉ M₁ := fun h ↦ hz.1 ⟨hzN, h⟩
    rcases hM₁ ⟨n₀, Or.inr rfl⟩ hn₀_not_M₁ with hall | hnone
    · left; rintro x (⟨_, hn₀M₁⟩ | ⟨hxN, hxM₁⟩)
      · exact absurd hn₀M₁ hn₀_not_M₁
      · rcases hN x hxN with hallx | hnonex
        · exact (hallx z hzN).symm
        · exact absurd (hall ⟨x, Or.inl hxN⟩ hxM₁).symm (hnonex n₀ hn₀)
    · right; rintro x (⟨_, hn₀M₁⟩ | ⟨hxN, hxM₁⟩) hzx
      · exact hn₀_not_M₁ hn₀M₁
      · rcases hN x hxN with hallx | hnonex
        · exact hnone ⟨x, Or.inl hxN⟩ hxM₁ (hallx n₀ hn₀).symm
        · exact hnonex z hzN hzx.symm
  · have hzp_not_M₁ : (⟨z, Or.inl hzN⟩ : {x : W | x ∉ N ∨ x = n₀}) ∉ M₁ := fun h ↦ hz.2 ⟨hzN, h⟩
    rcases hM₁ ⟨z, Or.inl hzN⟩ hzp_not_M₁ with hall | hnone
    · left; rintro x (⟨hxN, hn₀M₁⟩ | ⟨hxN, hxM₁⟩)
      · rcases hN z hzN with hallz | hnonez
        · exact hallz x hxN
        · exact absurd (hall ⟨n₀, Or.inr rfl⟩ hn₀M₁) (hnonez n₀ hn₀)
      · exact hall ⟨x, Or.inl hxN⟩ hxM₁
    · right; rintro x (⟨hxN, hn₀M₁⟩ | ⟨hxN, hxM₁⟩) hzx
      · rcases hN z hzN with hallz | hnonez
        · exact hnone ⟨n₀, Or.inr rfl⟩ hn₀M₁ (hallz n₀ hn₀)
        · exact hnonez x hxN hzx
      · exact hnone ⟨x, Or.inl hxN⟩ hxM₁ hzx

/-- **Seinsche's lemma**: any finite simple graph on at least `4` vertices containing no induced
path $P_4$ admits a module `S` of cardinality `2 ≤ |S| ≤ |V| - 1`. -/
theorem exists_module_of_not_induced_P4.{u} {V : Type u} [Fintype V] (H : SimpleGraph V)
    (hm : 4 ≤ Fintype.card V)
    (hnoP4 : ∀ v₁ v₂ v₃ v₄ : V,
      H.Adj v₁ v₂ → H.Adj v₂ v₃ → H.Adj v₃ v₄ →
      ¬ H.Adj v₁ v₃ → ¬ H.Adj v₁ v₄ → ¬ H.Adj v₂ v₄ → False) :
    ∃ S : Set V, IsModule H S ∧
      2 ≤ S.ncard ∧
      S.ncard ≤ Fintype.card V - 1 := by
  classical
  have hcard3 : ∀ {W₀ : Type u} [Fintype W₀] (G₀ : SimpleGraph W₀),
      Fintype.card W₀ = 3 → ∃ N : Set W₀, IsModule G₀ N ∧ N.ncard = 2 := by
    intro W₀ _ G₀ hc3
    let e : Fin 3 ≃ W₀ := (Fintype.equivFinOfCardEq hc3).symm
    let a := e 0; let b := e 1; let c := e 2
    have hab : a ≠ b := fun h ↦ by have := e.injective h; omega
    have hac : a ≠ c := fun h ↦ by have := e.injective h; omega
    have hbc : b ≠ c := fun h ↦ by have := e.injective h; omega
    have hall3 : ∀ x : W₀, x = a ∨ x = b ∨ x = c := by
      intro x; have hx := e.apply_symm_apply x
      match h : e.symm x with
      | ⟨0, _⟩ => left; exact hx.symm.trans (congrArg e h)
      | ⟨1, _⟩ => right; left; exact hx.symm.trans (congrArg e h)
      | ⟨2, _⟩ => right; right; exact hx.symm.trans (congrArg e h)
    by_cases h1 : G₀.Adj a b ↔ G₀.Adj a c
    · refine ⟨{b, c}, fun z hz ↦ ?_, Set.ncard_pair hbc⟩
      have hza : z = a := by
        rcases hall3 z with rfl | rfl | rfl
        · rfl
        · exact absurd (Or.inl rfl) hz
        · exact absurd (Or.inr rfl) hz
      subst hza
      by_cases hab_e : G₀.Adj a b
      · left
        rintro x (rfl | rfl)
        · exact hab_e
        · exact h1.mp hab_e
      · right
        rintro x (rfl | rfl)
        · exact hab_e
        · exact fun hac_e ↦ hab_e (h1.mpr hac_e)
    · by_cases h2 : G₀.Adj b a ↔ G₀.Adj b c
      · refine ⟨{a, c}, fun z hz ↦ ?_, Set.ncard_pair hac⟩
        have hzb : z = b := by
          rcases hall3 z with rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hz
          · rfl
          · exact absurd (Or.inr rfl) hz
        subst hzb
        by_cases hba_e : G₀.Adj b a
        · left
          rintro x (rfl | rfl)
          · exact hba_e
          · exact h2.mp hba_e
        · right
          rintro x (rfl | rfl)
          · exact hba_e
          · exact fun hbc_e ↦ hba_e (h2.mpr hbc_e)
      · refine ⟨{a, b}, fun z hz ↦ ?_, Set.ncard_pair hab⟩
        have hzc : z = c := by
          rcases hall3 z with rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hz
          · exact absurd (Or.inr rfl) hz
          · rfl
        subst hzc
        have hcab : G₀.Adj c a ↔ G₀.Adj c b := by
          rw [G₀.adj_comm (u := c) (v := a), G₀.adj_comm (u := c) (v := b)]
          rw [G₀.adj_comm (u := b) (v := a)] at h2
          tauto
        by_cases hca_e : G₀.Adj c a
        · left
          rintro x (rfl | rfl)
          · exact hca_e
          · exact hcab.mp hca_e
        · right
          rintro x (rfl | rfl)
          · exact hca_e
          · exact fun hcb_e ↦ hca_e (hcab.mpr hcb_e)
  -- Key cograph dichotomy: no P₄-free graph on m ≥ 3 vertices has both G and Gᶜ connected
  have hnot_both_conn : ∀ (m : ℕ), 3 ≤ m →
      ∀ {W : Type u} [Fintype W] (G : SimpleGraph W),
        Fintype.card W = m →
        G.Connected → Gᶜ.Connected →
        (∀ v₁ v₂ v₃ v₄ : W,
          G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₄ →
          ¬ G.Adj v₁ v₃ → ¬ G.Adj v₁ v₄ → ¬ G.Adj v₂ v₄ → False) →
        False := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm3 W _ G hcardW hconn hconn_c hnoP4G
      have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hP4_compl : ∀ v₁ v₂ v₃ v₄ : W,
          Gᶜ.Adj v₁ v₂ → Gᶜ.Adj v₂ v₃ → Gᶜ.Adj v₃ v₄ →
          ¬ Gᶜ.Adj v₁ v₃ → ¬ Gᶜ.Adj v₁ v₄ → ¬ Gᶜ.Adj v₂ v₄ → False := by
        intro a b c d hab hbc hcd hac had hbd
        have hda : G.Adj d a := by
          by_contra h
          have had_eq : a = d := by by_contra hne; exact had ⟨hne, fun h' ↦ h h'.symm⟩
          exact hbd (had_eq ▸ hab.symm)
        have hdb : G.Adj d b := by
          by_contra h
          have hbd_eq : b = d := by by_contra hne; exact hbd ⟨hne, fun h' ↦ h h'.symm⟩
          exact had (hbd_eq ▸ hab)
        have hca : G.Adj c a := by
          by_contra h
          have hac_eq : a = c := by by_contra hne; exact hac ⟨hne, fun h' ↦ h h'.symm⟩
          exact had (hac_eq.symm ▸ hcd)
        rw [compl_adj] at hab hbc hcd
        exact hnoP4G b d a c hdb.symm hda hca.symm
          (fun h ↦ hab.2 h.symm) (fun h ↦ hbc.2 h) (fun h ↦ hcd.2 h.symm)
      by_cases hm3eq : m = 3
      · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        let e : Fin 3 ≃ W := (Fintype.equivFinOfCardEq (hcardW.trans hm3eq)).symm
        let a := e 0; let b := e 1; let c := e 2
        have hall3 : ∀ x : W, x = a ∨ x = b ∨ x = c := by
          intro x; have hx := e.apply_symm_apply x
          match h : e.symm x with
          | ⟨0, _⟩ => left; exact hx.symm.trans (congrArg e h)
          | ⟨1, _⟩ => right; left; exact hx.symm.trans (congrArg e h)
          | ⟨2, _⟩ => right; right; exact hx.symm.trans (congrArg e h)
        have hdeg2 : ∀ u : W, (∃ v : W, G.Adj u v) ∧ (∃ w : W, Gᶜ.Adj u w) := by
          intro u; obtain ⟨x, hxu⟩ := exists_ne u
          refine ⟨?_, ?_⟩
          · rcases hconn u x with ⟨p⟩; cases p with
            | nil => exact absurd rfl hxu
            | @cons _ y _ huy _ => exact ⟨y, huy⟩
          · rcases hconn_c u x with ⟨p⟩; cases p with
            | nil => exact absurd rfl hxu
            | @cons _ y _ huy _ => exact ⟨y, huy⟩
        obtain ⟨⟨v_a, hva⟩, ⟨w_a, hwa⟩⟩ := hdeg2 a
        obtain ⟨⟨v_b, hvb⟩, ⟨w_b, hwb⟩⟩ := hdeg2 b
        obtain ⟨⟨v_c, hvc⟩, ⟨w_c, hwc⟩⟩ := hdeg2 c
        rcases hall3 v_a with rfl | rfl | rfl <;> rcases hall3 w_a with rfl | rfl | rfl <;>
        rcases hall3 v_b with rfl | rfl | rfl <;> rcases hall3 w_b with rfl | rfl | rfl <;>
        rcases hall3 v_c with rfl | rfl | rfl <;> rcases hall3 w_c with rfl | rfl | rfl
        all_goals
          first
          | exact G.loopless.irrefl _ hva | exact G.loopless.irrefl _ hvb
          | exact G.loopless.irrefl _ hvc | exact Gᶜ.loopless.irrefl _ hwa
          | exact Gᶜ.loopless.irrefl _ hwb | exact Gᶜ.loopless.irrefl _ hwc
          | exact hwa.2 hva | exact hwa.2 hvb.symm | exact hwa.2 hvc.symm
          | exact hwb.2 hva.symm | exact hwb.2 hvb | exact hwb.2 hvc.symm
          | exact hwc.2 hva.symm | exact hwc.2 hvb.symm
      · -- m ≥ 4: contracting ANY module N with 2 ≤ |N| ≤ m - 1 yields False via ih
        have hntW : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hfalse_of_mod : ∀ N : Set W, IsModule G N →
            2 ≤ N.ncard → N.ncard ≤ Fintype.card W - 1 → False := by
          intro N hN hN2 hNle
          have hNle2 : N.ncard ≤ m - 2 := by
            by_contra hgt
            have hN_eq : N.ncard = m - 1 := by omega
            have hex_out : ∃ z₀ : W, z₀ ∉ N := by
              by_contra hall; push Not at hall
              have hNu : N = Set.univ := Set.eq_univ_iff_forall.mpr hall
              rw [hNu, Set.ncard_univ, Nat.card_eq_fintype_card, hcardW] at hN_eq; omega
            obtain ⟨z₀, hz₀N⟩ := hex_out
            have hN_univ : N = Set.univ \ {z₀} := by
              refine Set.eq_of_subset_of_ncard_le (fun x hx ↦ ?_) ?_
              · simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
                rintro rfl; exact hz₀N hx
              · rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ z₀)),
                  Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton]; omega
            rcases hN z₀ hz₀N with hall | hnone
            · obtain ⟨w, hwz⟩ := @exists_ne W hntW z₀
              rcases hconn_c z₀ w with ⟨p⟩; cases p with
              | nil => exact absurd rfl hwz
              | @cons _ y _ hzy _ =>
                have hyN : y ∈ N := by rw [hN_univ]; simp [hzy.1.symm]
                exact hzy.2 (hall y hyN)
            · obtain ⟨w, hwz⟩ := @exists_ne W hntW z₀
              rcases hconn z₀ w with ⟨p⟩; cases p with
              | nil => exact absurd rfl hwz
              | @cons _ y _ hzy _ =>
                have hyN : y ∈ N := by rw [hN_univ]; simp [G.ne_of_adj hzy.symm]
                exact hnone y hyN hzy
          obtain ⟨n₀, hn₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : N.ncard ≠ 0)
          let W₁ := {x : W | x ∉ N ∨ x = n₀}
          have hW₁_eq : W₁ = insert n₀ (Set.univ \ N) := by ext x; simp [W₁, or_comm]
          have hcardW₁ : Fintype.card W₁ = m - N.ncard + 1 := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hW₁_eq,
              Set.ncard_insert_of_notMem (by simp [hn₀]),
              Set.ncard_sdiff (Set.subset_univ N), Set.ncard_univ, Nat.card_eq_fintype_card, hcardW]
          have hquot_conn : ∀ (G₀ : SimpleGraph W), G₀.Connected → IsModule G₀ N →
              (G₀.induce W₁).Connected := by
            intro G₀ hc₀ hN₀
            let π : W → W₁ := fun x ↦ if hx : x ∈ N then ⟨n₀, Or.inr rfl⟩ else ⟨x, Or.inl hx⟩
            have hπ_self : ∀ a : W₁, π a.1 = a := by
              intro a; simp only [π]
              split_ifs with haN
              · rcases a.2 with haN' | ha_eq
                · exact absurd haN haN'
                · exact Subtype.ext ha_eq.symm
              · rfl
            have hadj_π : ∀ {u v : W}, G₀.Adj u v → (G₀.induce W₁).Reachable (π u) (π v) := by
              intro u v huv
              by_cases huN : u ∈ N <;> by_cases hvN : v ∈ N <;>
                simp only [π, huN, hvN, ↓reduceDIte]
              · exact Reachable.refl _
              · apply Adj.reachable
                change G₀.Adj n₀ v
                rcases hN₀ v hvN with hall | hnone
                · exact (hall n₀ hn₀).symm
                · exact absurd huv.symm (hnone u huN)
              · apply Adj.reachable
                change G₀.Adj u n₀
                rcases hN₀ u huN with hall | hnone
                · exact hall n₀ hn₀
                · exact absurd huv (hnone v hvN)
              · exact Adj.reachable huv
            refine @Connected.mk W₁ (G₀.induce W₁) (fun a b ↦ ?_) ⟨⟨n₀, Or.inr rfl⟩⟩
            rw [← hπ_self a, ← hπ_self b]
            have hwalk : ∀ {u w : W} (p : G₀.Walk u w), (G₀.induce W₁).Reachable (π u) (π w) := by
              intro u w p
              induction p with
              | nil => exact Reachable.refl _
              | @cons _ y _ huy _ ihp => exact (hadj_π huy).trans ihp
            rcases hc₀ a.1 b.1 with ⟨p⟩
            exact hwalk p
          have heq_compl : (G.induce W₁)ᶜ = Gᶜ.induce W₁ := by
            ext a b; simp [SimpleGraph.compl_adj, Subtype.ext_iff]
          exact ih (Fintype.card W₁) (by omega) (by omega) (G.induce W₁) rfl
            (hquot_conn G hconn hN)
            (heq_compl ▸ hquot_conn Gᶜ hconn_c ((isModule_compl_iff G N).mpr hN))
            (fun a b c d hab hbc hcd hac had hbd ↦ hnoP4G a.1 b.1 c.1 d.1 hab hbc hcd hac had hbd)
        -- Pick s₀ : W; by ih (m - 1), G' = G - s₀ cannot have both G' and G'ᶜ connected!
        obtain ⟨s₀⟩ := hneW
        let W' := {x : W | x ≠ s₀}
        let G' := G.induce W'
        have hcardW' : Fintype.card W' = m - 1 := by
          have heq : (Finset.univ.filter (· ∈ W')) = Finset.univ.erase s₀ := by ext x; simp [W']
          rw [show Fintype.card W' = (Finset.univ.filter (· ∈ W')).card by
              rw [Fintype.card_ofFinset],
            heq, Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ]; omega
        have hdecomp : (∃ K' : Finset W', IsModule G' (K' : Set W') ∧ K'.card = m - 2) ∨
            (∃ (K' M_fin : Finset W'), Disjoint K' M_fin ∧ K' ∪ M_fin = Finset.univ ∧
              IsModule G' (K' : Set W') ∧ IsModule G' (M_fin : Set W') ∧
              2 ≤ K'.card ∧ 2 ≤ M_fin.card) := by
          have hfrom_disc : ∀ (G'₀ : SimpleGraph W'), ¬ G'₀.Connected →
              (∀ N : Set W', IsModule G'₀ N → IsModule G' N) →
              (∃ K' : Finset W', IsModule G' (K' : Set W') ∧ K'.card = m - 2) ∨
              (∃ (K' M_fin : Finset W'), Disjoint K' M_fin ∧ K' ∪ M_fin = Finset.univ ∧
                IsModule G' (K' : Set W') ∧ IsModule G' (M_fin : Set W') ∧
                2 ≤ K'.card ∧ 2 ≤ M_fin.card) := by
            intro G'₀ hnc htoG'
            have hneW' : Nonempty W' := Fintype.card_pos_iff.mp (by omega)
            have hex_pair : ∃ v₀ w₀ : W', ¬ G'₀.Reachable v₀ w₀ := by
              by_contra hall; push Not at hall; exact hnc (@Connected.mk W' G'₀ hall hneW')
            obtain ⟨v₀, w₀, hnotreach⟩ := hex_pair
            let C : Finset W' := Finset.univ.filter (fun x : W' ↦ G'₀.Reachable v₀ x)
            let D : Finset W' := Finset.univ \ C
            have hC_mod : IsModule G' (C : Set W') := htoG' C fun z hz ↦
              Or.inr fun x hx hzx ↦ hz (Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans (Adj.reachable hzx.symm)⟩))
            have hD_mod : IsModule G' (D : Set W') := htoG' D fun z hz ↦ by
              have hzC : G'₀.Reachable v₀ z := by
                by_contra hnr
                exact hz (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                  fun hf ↦ hnr (Finset.mem_filter.mp hf).2⟩))
              right; intro x hx hzx
              have hx_notC : ¬ G'₀.Reachable v₀ x := fun hr ↦
                (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
              exact hx_notC (hzC.trans (Adj.reachable hzx))
            have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
            have hw₀D : w₀ ∈ D := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun h ↦ hnotreach (Finset.mem_filter.mp h).2⟩
            have hCD_disj : Disjoint C D := disjoint_sdiff_self_right
            have hCD_univ : C ∪ D = Finset.univ :=
              Finset.union_sdiff_of_subset (Finset.subset_univ _)
            have hCD_card : C.card + D.card = m - 1 := by
              rw [← Finset.card_union_of_disjoint hCD_disj, hCD_univ, Finset.card_univ, hcardW']
            have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩
            have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨w₀, hw₀D⟩
            by_cases hC1 : C.card = 1
            · exact Or.inl ⟨D, hD_mod, by omega⟩
            · by_cases hD1 : D.card = 1
              · exact Or.inl ⟨C, hC_mod, by omega⟩
              · exact Or.inr ⟨C, D, hCD_disj, hCD_univ, hC_mod, hD_mod, by omega, by omega⟩
          by_cases hcG' : G'.Connected
          · by_cases hcG'c : G'ᶜ.Connected
            · exact False.elim (ih (m - 1) (by omega) (by omega) G' hcardW' hcG' hcG'c
                (fun a b c d hab hbc hcd hac had hbd ↦
                  hnoP4G a.1 b.1 c.1 d.1 hab hbc hcd hac had hbd))
            · exact hfrom_disc G'ᶜ hcG'c fun N hN ↦ (isModule_compl_iff G' N).mp hN
          · exact hfrom_disc G' hcG' fun _ hN ↦ hN
        rcases hdecomp with ⟨K', hK'_mod, hK'_eq⟩ |
            ⟨K', M_fin, hKM_disj, hKM_univ, hK'_mod, hM_mod, hK'2, hM2⟩
        · -- Case 1: K' is a module of G' of size m - 2, so W' \ K' = {t'}
          have hdiff_card : (Finset.univ \ K').card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ]
            omega
          rw [Finset.card_eq_one] at hdiff_card
          obtain ⟨t', ht'_eq⟩ := hdiff_card
          have ht'_not_K' : t' ∉ K' := by
            have hmem : t' ∈ Finset.univ \ K' := by rw [ht'_eq]; exact Finset.mem_singleton_self t'
            exact (Finset.mem_sdiff.mp hmem).2
          let S_W : Set W := Subtype.val '' (K' : Set W')
          have hS_W_card : S_W.ncard = m - 2 := by
            rw [Set.ncard_image_of_injective _ Subtype.val_injective,
              Set.ncard_eq_toFinset_card']
            have heq : (K' : Set W').toFinset = K' := by ext x; simp
            rw [heq, hK'_eq]
          by_cases hs₀_unif : (∀ x ∈ S_W, G.Adj s₀ x) ∨ (∀ x ∈ S_W, ¬ G.Adj s₀ x)
          · refine hfalse_of_mod S_W ?_ (by omega) (by omega)
            intro z hz
            by_cases hzs₀ : z = s₀
            · subst hzs₀; exact hs₀_unif
            · have hz'_not_K' : (⟨z, hzs₀⟩ : W') ∉ (K' : Set W') := fun h ↦ hz ⟨⟨z, hzs₀⟩, h, rfl⟩
              rcases hK'_mod ⟨z, hzs₀⟩ hz'_not_K' with hall | hnone
              · left; rintro _ ⟨x, hx, rfl⟩; exact hall x hx
              · right; rintro _ ⟨x, hx, rfl⟩; exact hnone x hx
          · push Not at hs₀_unif
            obtain ⟨⟨b, hbS, hns₀b⟩, ⟨a, haS, hs₀a⟩⟩ := hs₀_unif
            have h_all_case : ∀ (G₀ : SimpleGraph W),
                G₀.Connected → G₀ᶜ.Connected →
                (∀ v₁ v₂ v₃ v₄ : W, G₀.Adj v₁ v₂ → G₀.Adj v₂ v₃ → G₀.Adj v₃ v₄ →
                  ¬ G₀.Adj v₁ v₃ → ¬ G₀.Adj v₁ v₄ → ¬ G₀.Adj v₂ v₄ → False) →
                (∀ x ∈ S_W, G₀.Adj t'.1 x) →
                (∃ a₀ ∈ S_W, G₀.Adj s₀ a₀) → (∃ b₀ ∈ S_W, ¬ G₀.Adj s₀ b₀) →
                ∃ N : Set W, IsModule G₀ N ∧
                  2 ≤ N.ncard ∧
                  N.ncard ≤ Fintype.card W - 1 := by
              intro G₀ hc₀ hcc₀ hnoP4_0 ht'_all ⟨a₀, ha₀S, hs₀a₀⟩ ⟨b₀, hb₀S, hns₀b₀⟩
              have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
              have hnt'_s₀ : ¬ G₀.Adj t'.1 s₀ := by
                intro hts₀
                have ht'_allW : ∀ y : W, y ≠ t'.1 → G₀.Adj t'.1 y := by
                  intro y hyt'
                  by_cases hys₀ : y = s₀
                  · exact hys₀ ▸ hts₀
                  · have hy'_mem : (⟨y, hys₀⟩ : W') ∈ K' := by
                      by_contra hnotK'
                      have hm : (⟨y, hys₀⟩ : W') ∈ Finset.univ \ K' := by simp [hnotK']
                      rw [ht'_eq, Finset.mem_singleton] at hm
                      exact hyt' (congrArg Subtype.val hm)
                    exact ht'_all y ⟨⟨y, hys₀⟩, hy'_mem, rfl⟩
                obtain ⟨z, hzt'⟩ := exists_ne t'.1
                rcases hcc₀ t'.1 z with ⟨p⟩
                cases p with
                | nil => exact absurd rfl hzt'
                | @cons _ y _ hty _ => exact hty.2 (ht'_allW y hty.1.symm)
              let Nr : Set W := {x : W | x ∈ S_W ∧ G₀.Adj s₀ x}
              by_cases hex_nonedge : ∃ x ∈ Nr, ∃ y ∈ S_W, ¬ G₀.Adj s₀ y ∧ ¬ G₀.Adj x y
              · obtain ⟨x, hxNr, y, hyS, hns₀y, hnxy⟩ := hex_nonedge
                exact False.elim (hnoP4_0 s₀ x t'.1 y hxNr.2 (ht'_all x hxNr.1).symm (ht'_all y hyS)
                  (fun h ↦ hnt'_s₀ h.symm) hns₀y hnxy)
              · push Not at hex_nonedge
                have hNr_mod : IsModule G₀ Nr := by
                  intro z hz
                  by_cases hzs₀ : z = s₀
                  · subst hzs₀; left; intro x hx; exact hx.2
                  · by_cases hzt' : z = t'.1
                    · subst hzt'; left; intro x hx; exact ht'_all x hx.1
                    · have hz'_mem : (⟨z, hzs₀⟩ : W') ∈ K' := by
                        by_contra hnotK'
                        have hm : (⟨z, hzs₀⟩ : W') ∈ Finset.univ \ K' := by simp [hnotK']
                        rw [ht'_eq, Finset.mem_singleton] at hm
                        exact hzt' (congrArg Subtype.val hm)
                      have hzS : z ∈ S_W := ⟨⟨z, hzs₀⟩, hz'_mem, rfl⟩
                      have hns₀z : ¬ G₀.Adj s₀ z := fun h ↦ hz ⟨hzS, h⟩
                      left; intro x hx; exact (hex_nonedge x hx z hzS hns₀z).symm
                have hNr_le : Nr.ncard ≤ Fintype.card W - 1 := by
                  have hsub : Nr ⊆ Set.univ \ {s₀} := fun x hx ↦
                    ⟨Set.mem_univ x, fun h ↦ G₀.loopless.irrefl s₀ (h ▸ hx.2)⟩
                  have hle := Set.ncard_le_ncard hsub
                  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ s₀)),
                    Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton] at hle
                  exact hle
                by_cases hNr2 : 2 ≤ Nr.ncard
                · exact ⟨Nr, hNr_mod, hNr2, hNr_le⟩
                · exfalso
                  have ha₀_all : ∀ z : W, z ≠ a₀ → G₀.Adj a₀ z := by
                    intro z hza₀
                    by_cases hzs₀ : z = s₀
                    · exact hzs₀ ▸ hs₀a₀.symm
                    · by_cases hzt' : z = t'.1
                      · exact hzt' ▸ (ht'_all a₀ ha₀S).symm
                      · have hz'_mem : (⟨z, hzs₀⟩ : W') ∈ K' := by
                          by_contra hnotK'
                          have hm : (⟨z, hzs₀⟩ : W') ∈ Finset.univ \ K' := by simp [hnotK']
                          rw [ht'_eq, Finset.mem_singleton] at hm
                          exact hzt' (congrArg Subtype.val hm)
                        have hzS : z ∈ S_W := ⟨⟨z, hzs₀⟩, hz'_mem, rfl⟩
                        have hns₀z : ¬ G₀.Adj s₀ z := by
                          intro hs₀z
                          have hsub2 : ({a₀, z} : Set W) ⊆ Nr := by
                            rintro w (rfl | rfl)
                            · exact ⟨ha₀S, hs₀a₀⟩
                            · exact ⟨hzS, hs₀z⟩
                          have hle2 := Set.ncard_le_ncard hsub2
                          rw [Set.ncard_pair hza₀.symm] at hle2; omega
                        exact hex_nonedge a₀ ⟨ha₀S, hs₀a₀⟩ z hzS hns₀z
                  obtain ⟨z, hza₀⟩ := exists_ne a₀
                  rcases hcc₀ a₀ z with ⟨p⟩
                  cases p with
                  | nil => exact absurd rfl hza₀
                  | @cons _ y _ hay _ => exact hay.2 (ha₀_all y hay.1.symm)
            rcases hK'_mod t' ht'_not_K' with hall_t' | hnone_t'
            · obtain ⟨N, hN_mod, hN2, hNle⟩ := h_all_case G hconn hconn_c hnoP4G
                (by rintro _ ⟨x, hx, rfl⟩; exact hall_t' x hx) ⟨a, haS, hs₀a⟩ ⟨b, hbS, hns₀b⟩
              exact hfalse_of_mod N hN_mod hN2 hNle
            · obtain ⟨N, hNc_mod, hN2, hNle⟩ :=
                h_all_case Gᶜ hconn_c (by simpa using hconn) hP4_compl
                (by rintro _ ⟨x, hx, rfl⟩
                    exact ⟨fun h ↦ ht'_not_K' (Subtype.ext h ▸ hx), hnone_t' x hx⟩)
                ⟨b, hbS, ⟨by rcases hbS with ⟨b', _, rfl⟩; exact b'.2.symm, hns₀b⟩⟩
                ⟨a, haS, fun h ↦ h.2 hs₀a⟩
              exact hfalse_of_mod N ((isModule_compl_iff G N).mp hNc_mod) hN2 hNle
        · -- Case 2: W' = K' ⊔ M_fin (two disjoint modules of G' of size ≥ 2)
          have hKM_card : K'.card + M_fin.card = m - 1 := by
            rw [← Finset.card_union_of_disjoint hKM_disj, hKM_univ, Finset.card_univ, hcardW']
          obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < M_fin.card)
          have hm₀K : m₀ ∉ (K' : Set W') := fun h ↦ (Finset.disjoint_left.mp hKM_disj) h hm₀
          have hcross : (∀ k ∈ K', ∀ m ∈ M_fin, G'.Adj k m) ∨
              (∀ k ∈ K', ∀ m ∈ M_fin, ¬ G'.Adj k m) := by
            rcases hK'_mod m₀ hm₀K with hallK | hnoneK
            · left; intro k hk m hm
              have hkM : k ∉ (M_fin : Set W') := fun h ↦ (Finset.disjoint_left.mp hKM_disj) hk h
              rcases hM_mod k hkM with hallm | hnonem
              · exact hallm m hm
              · exact absurd (hallK k hk).symm (hnonem m₀ hm₀)
            · right; intro k hk m hm
              have hkM : k ∉ (M_fin : Set W') := fun h ↦ (Finset.disjoint_left.mp hKM_disj) hk h
              rcases hM_mod k hkM with hallm | hnonem
              · exact absurd (hallm m₀ hm₀).symm (hnoneK k hk)
              · exact hnonem m hm
          let K_W : Set W := Subtype.val '' (K' : Set W')
          let M_W : Set W := Subtype.val '' (M_fin : Set W')
          have hKW_card : K_W.ncard = K'.card := by
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
            congr 1; ext x; simp
          have hMW_card : M_W.ncard = M_fin.card := by
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
            congr 1; ext x; simp
          by_cases hs₀_K : (∀ x ∈ K_W, G.Adj s₀ x) ∨ (∀ x ∈ K_W, ¬ G.Adj s₀ x)
          · refine hfalse_of_mod K_W ?_ (by omega) (by omega)
            intro z hz
            by_cases hzs₀ : z = s₀
            · subst hzs₀; exact hs₀_K
            · have hz' : (⟨z, hzs₀⟩ : W') ∉ (K' : Set W') := fun h ↦ hz ⟨⟨z, hzs₀⟩, h, rfl⟩
              rcases hK'_mod ⟨z, hzs₀⟩ hz' with hall | hnone
              · left; rintro _ ⟨x, hx, rfl⟩; exact hall x hx
              · right; rintro _ ⟨x, hx, rfl⟩; exact hnone x hx
          · by_cases hs₀_M : (∀ x ∈ M_W, G.Adj s₀ x) ∨ (∀ x ∈ M_W, ¬ G.Adj s₀ x)
            · refine hfalse_of_mod M_W ?_ (by omega) (by omega)
              intro z hz
              by_cases hzs₀ : z = s₀
              · subst hzs₀; exact hs₀_M
              · have hz' : (⟨z, hzs₀⟩ : W') ∉ (M_fin : Set W') := fun h ↦ hz ⟨⟨z, hzs₀⟩, h, rfl⟩
                rcases hM_mod ⟨z, hzs₀⟩ hz' with hall | hnone
                · left; rintro _ ⟨x, hx, rfl⟩; exact hall x hx
                · right; rintro _ ⟨x, hx, rfl⟩; exact hnone x hx
            · push Not at hs₀_K hs₀_M
              obtain ⟨⟨k_b, ⟨k_b', hk_bK', rfl⟩, hns₀_kb⟩,
                ⟨k_a, ⟨k_a', hk_aK', rfl⟩, hs₀_ka⟩⟩ := hs₀_K
              obtain ⟨⟨m_b, ⟨m_b', hm_bM', rfl⟩, hns₀_mb⟩,
                ⟨m_a, ⟨m_a', hm_aM', rfl⟩, hs₀_ma⟩⟩ := hs₀_M
              rcases hcross with hall_cm | hnone_cm
              · -- In G, every neighbor of s₀ in W' is adjacent to every non-neighbor of s₀ in W',
                -- contradicting Gᶜ.Connected!
                let A : Set W := {x : W | ∃ hx : x ≠ s₀, G.Adj s₀ x}
                have hA_sep : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y := by
                  rintro x ⟨hx, hs₀x⟩ y hyA
                  by_cases hys₀ : y = s₀
                  · exact hys₀ ▸ hs₀x.symm
                  · have hns₀y : ¬ G.Adj s₀ y := fun h ↦ hyA ⟨hys₀, h⟩
                    let x' : W' := ⟨x, hx⟩
                    let y' : W' := ⟨y, hys₀⟩
                    have hxu : x' ∈ K' ∪ M_fin := hKM_univ ▸ Finset.mem_univ x'
                    have hyu : y' ∈ K' ∪ M_fin := hKM_univ ▸ Finset.mem_univ y'
                    rw [Finset.mem_union] at hxu hyu
                    rcases hxu with hxK | hxM <;> rcases hyu with hyK | hyM
                    · by_contra hnxy
                      exact hnoP4G y m_b'.1 x s₀
                        (hall_cm y' hyK m_b' hm_bM') (hall_cm x' hxK m_b' hm_bM').symm
                        hs₀x.symm (fun h ↦ hnxy h.symm) (fun h ↦ hns₀y h.symm)
                        (fun h ↦ hns₀_mb h.symm)
                    · exact hall_cm x' hxK y' hyM
                    · exact (hall_cm y' hyK x' hxM).symm
                    · by_contra hnxy
                      exact hnoP4G y k_b'.1 x s₀
                        (hall_cm k_b' hk_bK' y' hyM).symm (hall_cm k_b' hk_bK' x' hxM)
                        hs₀x.symm (fun h ↦ hnxy h.symm) (fun h ↦ hns₀y h.symm)
                        (fun h ↦ hns₀_kb h.symm)
                have hno_reach_c : ¬ Gᶜ.Reachable k_a'.1 s₀ := by
                  rintro ⟨p⟩
                  have hstay : ∀ {u w : W} (q : Gᶜ.Walk u w), u ∈ A → w ∈ A := by
                    intro u w q huA
                    induction q with
                    | nil => exact huA
                    | @cons u₁ u₂ _ hu₁₂ _ ihq =>
                      apply ihq
                      by_contra hu₂A
                      exact hu₁₂.2 (hA_sep u₁ huA u₂ hu₂A)
                  exact (hstay p ⟨k_a'.2, hs₀_ka⟩).1 rfl
                exact hno_reach_c (hconn_c k_a'.1 s₀)
              · let Bad : Set W := {x : W | ∃ hx : x ≠ s₀, (⟨x, hx⟩ : W') ∈ K' ∧ ¬ G.Adj s₀ x}
                have hex_step : ∃ u ∈ Bad, ∃ v ∉ Bad, G.Adj u v := by
                  rcases hconn k_b'.1 s₀ with ⟨p⟩
                  have hwalk : ∀ {a b : W} (q : G.Walk a b), a ∈ Bad → b ∉ Bad →
                      ∃ u ∈ Bad, ∃ v ∉ Bad, G.Adj u v := by
                    intro a b q ha hb
                    induction q with
                    | nil => exact absurd ha hb
                    | @cons u₁ u₂ _ hu₁₂ _ ihq =>
                      by_cases hu₂ : u₂ ∈ Bad
                      · exact ihq hu₂ hb
                      · exact ⟨u₁, ha, u₂, hu₂, hu₁₂⟩
                  exact hwalk p ⟨k_b'.2, hk_bK', hns₀_kb⟩ (fun h ↦ h.1 rfl)
                obtain ⟨u, ⟨hu_ne, huK', hns₀_u⟩, v, hvBad, huv⟩ := hex_step
                have hvs₀ : v ≠ s₀ := fun h ↦ hns₀_u (h ▸ huv.symm)
                let v' : W' := ⟨v, hvs₀⟩
                have hv_univ : v' ∈ K' ∪ M_fin := hKM_univ ▸ Finset.mem_univ v'
                rw [Finset.mem_union] at hv_univ
                have hvK' : v' ∈ K' := hv_univ.resolve_right fun hvM ↦
                  hnone_cm ⟨u, hu_ne⟩ huK' v' hvM huv
                have hs₀_v : G.Adj s₀ v := by
                  by_contra hns₀_v
                  exact hvBad ⟨hvs₀, hvK', hns₀_v⟩
                exact hnoP4G u v s₀ m_a'.1
                  huv hs₀_v.symm hs₀_ma
                  (fun h ↦ hns₀_u h.symm)
                  (hnone_cm ⟨u, hu_ne⟩ huK' m_a' hm_aM')
                  (hnone_cm v' hvK' m_a' hm_aM')
  -- Finally, for any P₄-free H on ≥ 4 vertices, either H or Hᶜ is disconnected!
  have hcomp_step : ∀ (G₀ : SimpleGraph V), ¬ G₀.Connected →
      (∀ v₁ v₂ v₃ v₄ : V, G₀.Adj v₁ v₂ → G₀.Adj v₂ v₃ → G₀.Adj v₃ v₄ →
        ¬ G₀.Adj v₁ v₃ → ¬ G₀.Adj v₁ v₄ → ¬ G₀.Adj v₂ v₄ → False) →
      ∃ N : Set V, IsModule G₀ N ∧
        2 ≤ N.ncard ∧
        N.ncard ≤ Fintype.card V - 1 := by
    intro G₀ hnotconn hnoP4_0
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hex_pair : ∃ v₀ w₀ : V, ¬ G₀.Reachable v₀ w₀ := by
      by_contra hall; push Not at hall; exact hnotconn (@Connected.mk V G₀ hall hneV)
    obtain ⟨v₀, w₀, hnotreach⟩ := hex_pair
    let C : Set V := {x : V | G₀.Reachable v₀ x}
    have hC_mod : IsModule G₀ C := fun z hz ↦
      Or.inr fun x hx hzx ↦ hz (hx.trans (Adj.reachable hzx.symm))
    have hC_le : C.ncard ≤ Fintype.card V - 1 := by
      have hsub : C ⊆ Set.univ \ {w₀} := fun x hx ↦
        ⟨Set.mem_univ x, fun hxw ↦ hnotreach (hxw ▸ hx)⟩
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ w₀)),
        Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton] at hle
      exact hle
    by_cases hC2 : 2 ≤ C.ncard
    · exact ⟨C, hC_mod, hC2, hC_le⟩
    · have hv₀_iso : ∀ x : V, ¬ G₀.Adj v₀ x := by
        intro x hvx
        have hsub2 : ({v₀, x} : Set V) ⊆ C := by
          rintro y (rfl | rfl)
          · exact Reachable.refl _
          · exact Adj.reachable hvx
        have hle2 := Set.ncard_le_ncard hsub2
        rw [Set.ncard_pair (G₀.ne_of_adj hvx)] at hle2; omega
      have hcompl_card : ({x : V | x ≠ v₀} : Set V).ncard = Fintype.card V - 1 := by
        have heq : ({x : V | x ≠ v₀} : Set V) = Set.univ \ {v₀} := by ext x; simp
        rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ v₀)),
          Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton]
      refine ⟨{x : V | x ≠ v₀}, ?_, by omega, by omega⟩
      intro z hz; simp only [Set.mem_ofPred_eq, not_not] at hz; subst hz
      right; intro x _; exact hv₀_iso x
  by_cases hconn : H.Connected
  · by_cases hconn_c : Hᶜ.Connected
    · exact False.elim (hnot_both_conn (Fintype.card V) (by omega) H rfl hconn hconn_c hnoP4)
    · have hP4_H_compl : ∀ v₁ v₂ v₃ v₄ : V,
          Hᶜ.Adj v₁ v₂ → Hᶜ.Adj v₂ v₃ → Hᶜ.Adj v₃ v₄ →
          ¬ Hᶜ.Adj v₁ v₃ → ¬ Hᶜ.Adj v₁ v₄ → ¬ Hᶜ.Adj v₂ v₄ → False := by
        intro a b c d hab hbc hcd hac had hbd
        have hda : H.Adj d a := by
          by_contra h
          have had_eq : a = d := by by_contra hne; exact had ⟨hne, fun h' ↦ h h'.symm⟩
          exact hbd (had_eq ▸ hab.symm)
        have hdb : H.Adj d b := by
          by_contra h
          have hbd_eq : b = d := by by_contra hne; exact hbd ⟨hne, fun h' ↦ h h'.symm⟩
          exact had (hbd_eq ▸ hab)
        have hca : H.Adj c a := by
          by_contra h
          have hac_eq : a = c := by by_contra hne; exact hac ⟨hne, fun h' ↦ h h'.symm⟩
          exact had (hac_eq.symm ▸ hcd)
        rw [compl_adj] at hab hbc hcd
        exact hnoP4 b d a c hdb.symm hda hca.symm
          (fun h ↦ hab.2 h.symm) (fun h ↦ hbc.2 h) (fun h ↦ hcd.2 h.symm)
      obtain ⟨S, hSc, h2, hle⟩ := hcomp_step Hᶜ hconn_c hP4_H_compl
      exact ⟨S, (isModule_compl_iff H S).mp hSc, h2, hle⟩
  · exact hcomp_step H hconn hnoP4

/-- If `U` is a prime set in `G` and `z ∉ U` is such that `insert z U` is not prime, then `z` is
either adjacent to all vertices of `U`, non-adjacent to all vertices of `U`, or a twin in `U` of
some vertex `w ∈ U`. -/
lemma not_isPrimeSet_insert {W : Type*} {G : SimpleGraph W}
    {U : Set W} (hU : IsPrimeSet G U) {z : W} (_hzU : z ∉ U)
    (hnot : ¬ IsPrimeSet G (insert z U)) :
    (∀ x ∈ U, G.Adj z x) ∨ (∀ x ∈ U, ¬ G.Adj z x) ∨
      ∃ w ∈ U, ∀ x ∈ U, x ≠ w → (G.Adj z x ↔ G.Adj w x) := by
  simp only [IsPrimeSet, not_forall] at hnot
  obtain ⟨M, hM_mod, hM_nt, hM_ne⟩ := hnot
  let U' : Set W := insert z U
  let M_U : Set U := {u : U | (⟨u.1, Or.inr u.2⟩ : U') ∈ M}
  have hM_U_mod : IsModule (G.induce U) M_U := by
    intro v hv
    have hv' : (⟨v.1, Or.inr v.2⟩ : U') ∉ M := hv
    rcases hM_mod ⟨v.1, Or.inr v.2⟩ hv' with hall | hnone
    · left; intro x hx
      have hx' : (⟨x.1, Or.inr x.2⟩ : U') ∈ M := hx
      exact hall ⟨x.1, Or.inr x.2⟩ hx'
    · right; intro x hx
      have hx' : (⟨x.1, Or.inr x.2⟩ : U') ∈ M := hx
      exact hnone ⟨x.1, Or.inr x.2⟩ hx'
  let z₀ : U' := ⟨z, Or.inl rfl⟩
  by_cases hM_U_nt : Nontrivial {u : U // u ∈ M_U}
  · have hM_U_univ : M_U = Set.univ := hU M_U hM_U_mod hM_U_nt
    have hnzM : z₀ ∉ M := by
      intro hzM
      apply hM_ne
      ext y
      simp only [Set.mem_univ, iff_true]
      rcases y.2 with hyz | hyU
      · exact (Subtype.ext hyz : y = z₀) ▸ hzM
      · have hmem : (⟨y.1, hyU⟩ : U) ∈ M_U := by rw [hM_U_univ]; trivial
        exact hmem
    rcases hM_mod z₀ hnzM with hall | hnone
    · left; intro x hxU
      have hmem : (⟨x, hxU⟩ : U) ∈ M_U := by rw [hM_U_univ]; trivial
      exact hall ⟨x, Or.inr hxU⟩ hmem
    · right; left; intro x hxU
      have hmem : (⟨x, hxU⟩ : U) ∈ M_U := by rw [hM_U_univ]; trivial
      exact hnone ⟨x, Or.inr hxU⟩ hmem
  · rw [not_nontrivial_iff_subsingleton] at hM_U_nt
    obtain ⟨a, b, hab⟩ := hM_nt.exists_pair_ne
    have hex_w : ∃ w : U, (⟨w.1, Or.inr w.2⟩ : U') ∈ M := by
      by_cases ha_eq : a.1 = z₀
      · have hb_ne : b.1 ≠ z₀ := fun h ↦ hab (Subtype.ext (ha_eq.trans h.symm))
        have hbU : b.1.1 ∈ U := by
          rcases b.1.2 with hbz | hbU
          · exact absurd (Subtype.ext hbz) hb_ne
          · exact hbU
        exact ⟨⟨b.1.1, hbU⟩, b.2⟩
      · have haU : a.1.1 ∈ U := by
          rcases a.1.2 with haz | haU
          · exact absurd (Subtype.ext haz) ha_eq
          · exact haU
        exact ⟨⟨a.1.1, haU⟩, a.2⟩
    obtain ⟨w, hwM⟩ := hex_w
    have hzM : z₀ ∈ M := by
      by_contra hnzM
      have haU : a.1.1 ∈ U := by
        rcases a.1.2 with haz | haU
        · exact absurd ((Subtype.ext haz : a.1 = z₀) ▸ a.2) hnzM
        · exact haU
      have hbU : b.1.1 ∈ U := by
        rcases b.1.2 with hbz | hbU
        · exact absurd ((Subtype.ext hbz : b.1 = z₀) ▸ b.2) hnzM
        · exact hbU
      have hsub := hM_U_nt.elim ⟨⟨a.1.1, haU⟩, a.2⟩ ⟨⟨b.1.1, hbU⟩, b.2⟩
      exact hab (Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.1.1) hsub)))
    right; right
    refine ⟨w.1, w.2, fun x hxU hxw ↦ ?_⟩
    have hx_not_M : (⟨x, Or.inr hxU⟩ : U') ∉ M := by
      intro hxM
      have hsub := hM_U_nt.elim ⟨⟨x, hxU⟩, hxM⟩ ⟨w, hwM⟩
      exact hxw (congrArg (fun t ↦ t.1.1) hsub)
    rcases hM_mod ⟨x, Or.inr hxU⟩ hx_not_M with hall | hnone
    · exact ⟨fun _ ↦ (hall ⟨w.1, Or.inr w.2⟩ hwM).symm, fun _ ↦ (hall z₀ hzM).symm⟩
    · exact ⟨fun h ↦ absurd h.symm (hnone z₀ hzM),
        fun h ↦ absurd h.symm (hnone ⟨w.1, Or.inr w.2⟩ hwM)⟩

/-- In a prime set `U` of cardinality at least `3`, no vertex `u ∈ U` is adjacent to all other
vertices of `U` or non-adjacent to all other vertices of `U`. -/
lemma not_uniform_in_primeSet {W : Type*} {G : SimpleGraph W}
    {U : Set W} (hU3 : 3 ≤ U.ncard) (hU : IsPrimeSet G U) {u : W} (huU : u ∈ U) :
    (∃ a ∈ U, a ≠ u ∧ G.Adj u a) ∧ (∃ b ∈ U, b ≠ u ∧ ¬ G.Adj u b) := by
  classical
  have hU_fin : U.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let u₀ : U := ⟨u, huU⟩
  let S : Set U := {x : U | x ≠ u₀}
  have hS_fin : S.Finite :=
    Set.Finite.subset (Set.finite_univ_iff.mpr hU_fin.to_subtype) (Set.subset_univ _)
  have hS_card : S.ncard = U.ncard - 1 := by
    have h1 : S = Set.univ \ {u₀} := by ext x; simp [S]
    rw [h1, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ u₀), Set.ncard_univ,
      Nat.card_coe_set_eq]
  have hS_nt : Nontrivial {x : U // x ∈ S} := by
    have h1 : 1 < S.ncard := by omega
    rw [Set.one_lt_ncard_iff hS_fin] at h1
    obtain ⟨a, b, ha, hb, hab⟩ := h1
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.mk.inj h)⟩⟩
  have hS_ne : S ≠ Set.univ := by
    intro h
    have : u₀ ∈ S := h ▸ Set.mem_univ u₀
    exact this rfl
  refine ⟨?_, ?_⟩
  · by_contra hall; push Not at hall
    have hS_mod : IsModule (G.induce U) S := by
      intro z hz
      have hzu : z = u₀ := by simp only [S, Set.mem_ofPred_eq, not_not] at hz; exact hz
      subst hzu; right; intro x hx; exact hall x.1 x.2 (fun h ↦ hx (Subtype.ext h))
    exact hS_ne (hU S hS_mod hS_nt)
  · by_contra hall; push Not at hall
    have hS_mod : IsModule (G.induce U) S := by
      intro z hz
      have hzu : z = u₀ := by simp only [S, Set.mem_ofPred_eq, not_not] at hz; exact hz
      subst hzu; left; intro x hx; exact hall x.1 x.2 (fun h ↦ hx (Subtype.ext h))
    exact hS_ne (hU S hS_mod hS_nt)

/-- A prime set `U` of cardinality at least `3` cannot contain distinct twin vertices
`u₁, u₂ ∈ U`. -/
lemma not_twins_in_primeSet {W : Type*} {G : SimpleGraph W}
    {U : Set W} (hU3 : 3 ≤ U.ncard) (hU : IsPrimeSet G U)
    {u₁ u₂ : W} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hne : u₁ ≠ u₂)
    (htwin : ∀ x ∈ U, x ≠ u₁ → x ≠ u₂ → (G.Adj x u₁ ↔ G.Adj x u₂)) : False := by
  classical
  let a : U := ⟨u₁, hu₁⟩
  let b : U := ⟨u₂, hu₂⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
  let S : Set U := {a, b}
  have hS_nt : Nontrivial {x : U // x ∈ S} :=
    ⟨⟨⟨a, Or.inl rfl⟩, ⟨b, Or.inr rfl⟩, fun h ↦ hab (Subtype.mk.inj h)⟩⟩
  have hS_ne : S ≠ Set.univ := by
    intro h
    have hcard : S.ncard = (Set.univ : Set U).ncard := congrArg Set.ncard h
    rw [Set.ncard_pair hab, Set.ncard_univ, Nat.card_coe_set_eq] at hcard
    omega
  have hS_mod : IsModule (G.induce U) S := by
    intro z hz
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    have hzw := htwin z.1 z.2 (fun h ↦ hz.1 (Subtype.ext h)) (fun h ↦ hz.2 (Subtype.ext h))
    by_cases hza : G.Adj z.1 u₁
    · left; intro x hx
      rcases hx with rfl | rfl
      · exact hza
      · exact hzw.mp hza
    · right; intro x hx
      rcases hx with rfl | rfl
      · exact hza
      · exact fun h ↦ hza (hzw.mpr h)
  exact hS_ne (hU S hS_mod hS_nt)

end PrimeDeletion

end Papers.arxiv_2401_01954
