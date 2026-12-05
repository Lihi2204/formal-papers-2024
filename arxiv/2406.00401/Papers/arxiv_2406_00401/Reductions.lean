module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Cooley, Johannes Machata, Matija
   Pasch, "Loose Hamilton paths in the 3-uniform cube hypergraph", arXiv:2406.00401,
   https://arxiv.org/abs/2406.00401v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00401.Types

/-!
# Structural Reductions and Auxiliary Coordinate Selection

This module formalizes the structural implications linking $\mathcal{C}(d)$, $\mathcal{A}(d)$,
and loose Hamilton connectedness of $\mathcal{Q}_d^3$, together with the auxiliary coordinate
selection lemma (`Claim 4.2`) from *Loose Hamilton paths in the 3-uniform cube hypergraph*
(`arXiv:2406.00401`) under standard Lean axioms:

- `Papers.arxiv_2406_00401.isType_of_isPhi`, `Papers.arxiv_2406_00401.observation_A_subset_C`:
  every configuration in $A_d$ belongs to $C_d$ (`Observation 1.4`).
- `Papers.arxiv_2406_00401.cor_C_implies_A`: $\mathcal{C}(d) \implies \mathcal{A}(d)$ for
  all $d \ge 5$ (`Corollary 1.5`).
- `Papers.arxiv_2406_00401.prop_A_implies_lHc`: $\mathcal{A}(d) \implies \mathcal{Q}_d^3$ is
  loose Hamilton connected for all $d \ge 4$ (`Proposition 1.8`).
- `Papers.arxiv_2406_00401.claim_auxiliary_coordinates` (and prefix-generalized variant
  `claim_auxiliary_coordinates_general`): selection of distinct auxiliary vertices
  $v', w' \in V_{d'} \setminus \{\alpha, \beta, \gamma, \delta\}$ for $d' \ge 3$ (`Claim 4.2`).

## Source correspondence

- `main.tex`:
  - `\label{observationteilmenge}` (`main.tex:212-214`, `438`): `isType_of_isPhi`,
    `observation_A_subset_C`.
  - `\label{CausA}` (`main.tex:218-221`): `cor_C_implies_A`.
  - `\label{cube is lHC}` (`main.tex:239-241`, `498-519`): `prop_A_implies_lHc`.
  - `\label{auxiliary coordinates}` (`main.tex:644-671`): `claim_auxiliary_coordinates`,
    `claim_auxiliary_coordinates_general`.

## Formalization Notes

None in these results.
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section SubsetAndImplications

/-- Every configuration of restricted type `IsPhi p c` has an underlying configuration type
`IsType t c` (`t = p` for `p = 0, 2, 3`, and `t ∈ {1, 4}` for `p = 1`). -/
theorem isType_of_isPhi {p : Fin 4} {d : ℕ} {c : Config d} (hp : IsPhi p c) :
    ∃ t : Fin 5, IsType t c := by
  rw [isPhi_iff] at hp
  obtain ⟨c', hsym, hcan⟩ := hp
  rw [isPhiCanon_iff] at hcan
  fin_cases p
  · exact ⟨0, (isType_iff 0 c).mpr ⟨c', hsym, hcan.1⟩⟩
  · rcases hcan.1 with h1 | h4
    · exact ⟨1, (isType_iff 1 c).mpr ⟨c', hsym, h1⟩⟩
    · exact ⟨4, (isType_iff 4 c).mpr ⟨c', hsym, h4⟩⟩
  · exact ⟨2, (isType_iff 2 c).mpr ⟨c', hsym, hcan.1⟩⟩
  · exact ⟨3, (isType_iff 3 c).mpr ⟨c', hsym, hcan.1⟩⟩

/-- Refined correspondence for `IsPhi`:
- `IsPhi 0 c → IsType 0 c`
- `IsPhi 1 c → IsType 1 c ∨ IsType 4 c`
- `IsPhi 2 c → IsType 2 c`
- `IsPhi 3 c → IsType 3 c`. -/
theorem isType_exact_of_isPhi {d : ℕ} {c : Config d} :
    (IsPhi 0 c → IsType 0 c) ∧
      (IsPhi 1 c → IsType 1 c ∨ IsType 4 c) ∧
      (IsPhi 2 c → IsType 2 c) ∧
      (IsPhi 3 c → IsType 3 c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [isPhi_iff] at h; rcases h with ⟨c', hsym, hcan⟩
    rw [isPhiCanon_iff] at hcan; exact (isType_iff 0 c).mpr ⟨c', hsym, hcan.1⟩
  · intro h; rw [isPhi_iff] at h; rcases h with ⟨c', hsym, hcan⟩
    rw [isPhiCanon_iff] at hcan
    rcases hcan.1 with h1 | h4
    · exact Or.inl ((isType_iff 1 c).mpr ⟨c', hsym, h1⟩)
    · exact Or.inr ((isType_iff 4 c).mpr ⟨c', hsym, h4⟩)
  · intro h; rw [isPhi_iff] at h; rcases h with ⟨c', hsym, hcan⟩
    rw [isPhiCanon_iff] at hcan; exact (isType_iff 2 c).mpr ⟨c', hsym, hcan.1⟩
  · intro h; rw [isPhi_iff] at h; rcases h with ⟨c', hsym, hcan⟩
    rw [isPhiCanon_iff] at hcan; exact (isType_iff 3 c).mpr ⟨c', hsym, hcan.1⟩

/-- Observation `\ref{observationteilmenge}`: $A_d \subseteq C_d$ for every $d$ (in particular
for all $d \ge 4$). -/
theorem observation_A_subset_C {d : ℕ} (_hd : 4 ≤ d) :
    {c : Config d | inA c} ⊆ {c : Config d | inC c} := by
  intro c hc
  change inA c at hc; change inC c
  rw [inA_iff] at hc; rw [inC_iff]
  rcases hc with ⟨hnorm, _, hp⟩
  exact ⟨hnorm, isType_of_isPhi hp⟩

/-- Membership form of `observation_A_subset_C`: `inA c → inC c`. -/
theorem inC_of_inA {d : ℕ} {c : Config d} (hc : inA c) : inC c := by
  rw [inA_iff] at hc; rw [inC_iff]
  rcases hc with ⟨hnorm, _, hp⟩
  exact ⟨hnorm, isType_of_isPhi hp⟩

/-- General implication `condC d → condA d`. -/
theorem condA_of_condC {d : ℕ} (hC : condC d) : condA d := by
  rw [condA_iff]; rw [condC_iff] at hC
  intro c hc; exact hC c (inC_of_inA hc)

/-- Corollary `\ref{CausA}`: $\mathcal{C}(d) \implies \mathcal{A}(d)$ for all $d \ge 5$. -/
theorem cor_C_implies_A {d : ℕ} (_hd : 5 ≤ d) (hC : condC d) : condA d :=
  condA_of_condC hC

end SubsetAndImplications

section PropositionCubeIsLHC

private lemma exists_other_two_fin3 (s : Fin 3) :
    ∃ u v : Fin 3, u ≠ s ∧ v ≠ s ∧ u ≠ v := by
  fin_cases s
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma exists_third_fin3 {a b : Fin 3} (hab : a ≠ b) :
    ∃ u : Fin 3, u ≠ a ∧ u ≠ b := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact absurd rfl hab
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact absurd rfl hab

private lemma fin_exists_ne {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : ∃ j : Fin d, j ≠ i := by
  by_cases h0 : i = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, fun h ↦ by
      have := congrArg Fin.val (h.trans h0); simp at this⟩
  · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩

private lemma cubeLineEdge_triple_range {d : ℕ} (i : Fin d) (u₀ u₁ u₂ : Fin d → Fin 3)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hcoord : ∀ j : Fin d, j ≠ i → u₀ j = u₁ j ∧ u₁ j = u₂ j) :
    Set.range ![u₀, u₁, u₂] = cubeLineEdge 3 d i u₀ ∧
      cubeLineEdge 3 d i u₀ ∈ E(Q3 d) ∧
      Function.Injective ![u₀, u₁, u₂] := by
  have hi01 : u₀ i ≠ u₁ i := fun h ↦ h01 (funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact h
    · exact (hcoord j hj).1)
  have hi02 : u₀ i ≠ u₂ i := fun h ↦ h02 (funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact h
    · exact (hcoord j hj).1.trans (hcoord j hj).2)
  have hi12 : u₁ i ≠ u₂ i := fun h ↦ h12 (funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; exact h
    · exact (hcoord j hj).2)
  have hinj : Function.Injective ![u₀, u₁, u₂] := fun s₁ s₂ h ↦ by
    fin_cases s₁ <;> fin_cases s₂
    · rfl
    · exact absurd h h01
    · exact absurd h h02
    · exact absurd h.symm h01
    · rfl
    · exact absurd h h12
    · exact absurd h.symm h02
    · exact absurd h.symm h12
    · rfl
  have hrange : Set.range ![u₀, u₁, u₂] = cubeLineEdge 3 d i u₀ := by
    ext w
    simp only [Set.mem_range, mem_cubeLineEdge_iff]
    constructor
    · rintro ⟨s, rfl⟩ j hj
      fin_cases s
      · rfl
      · exact (hcoord j hj).1.symm
      · exact ((hcoord j hj).1.trans (hcoord j hj).2).symm
    · intro hw
      have htri : ∀ z a₀ a₁ a₂ : Fin 3, a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ →
          z = a₀ ∨ z = a₁ ∨ z = a₂ := by
        intro z a₀ a₁ a₂ h1 h2 h3
        fin_cases z <;> fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | decide
      rcases htri (w i) (u₀ i) (u₁ i) (u₂ i) hi01 hi02 hi12 with h | h | h
      · refine ⟨0, funext fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; exact h.symm
        · exact (hw j hj).symm
      · refine ⟨1, funext fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; exact h.symm
        · exact (hcoord j hj).1.symm.trans (hw j hj).symm
      · refine ⟨2, funext fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; exact h.symm
        · exact ((hcoord j hj).1.trans (hcoord j hj).2).symm.trans (hw j hj).symm
  exact ⟨hrange, mem_edgeSet_Q3_iff.mpr ⟨i, u₀, rfl⟩, hinj⟩

/-- Proposition `\ref{cube is lHC}`: for all $d \ge 4$, $\mathcal{A}(d)$ implies that
$\mathcal{Q}_d^3$ is loose Hamilton connected. -/
theorem prop_A_implies_lHc {d : ℕ} (hd : 4 ≤ d) (hA : condA d) :
    (Q3 d).IsLooseHamiltonConnected 3 := by
  rw [isLooseHamiltonConnected_iff]
  intro a _ b _ hab
  by_cases hagree : ∃ i : Fin d, a i = b i
  · obtain ⟨i, hi⟩ := hagree
    have hneq_j : ∃ j : Fin d, j ≠ i ∧ a j ≠ b j := by
      by_contra hno
      push Not at hno
      apply hab
      funext r
      by_cases hr : r = i
      · subst hr; exact hi
      · exact hno r hr
    obtain ⟨j, hji, hjne⟩ := hneq_j
    obtain ⟨su, sv, hus, hvs, huv⟩ := exists_other_two_fin3 (b i)
    let u : Fin d → Fin 3 := Function.update b i su
    let v : Fin d → Fin 3 := Function.update b i sv
    have hau : a ≠ u := fun h ↦ hjne (by simpa [u, hji] using congrFun h j)
    have hav : a ≠ v := fun h ↦ hjne (by simpa [v, hji] using congrFun h j)
    have hub : u ≠ b := fun h ↦ hus (by simpa [u] using congrFun h i)
    have hvb : v ≠ b := fun h ↦ hvs (by simpa [v] using congrFun h i)
    have huv' : u ≠ v := fun h ↦ huv (by simpa [u, v] using congrFun h i)
    let c' : Config d :=
      { a := a, b := u, x := b, y := v
        a_ne_b := hau, a_ne_x := hab, a_ne_y := hav
        b_ne_x := hub, b_ne_y := huv', x_ne_y := hvb.symm }
    have hphi : IsPhi 0 c' := by
      rw [isPhi_iff_exists_split]
      refine ⟨i, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, c']
      have hui : u i = su := by simp [u]
      have hvi : v i = sv := by simp [v]
      refine ⟨hi, by rw [hui]; exact hi ▸ hus.symm, by rw [hvi]; exact hi ▸ hvs.symm,
        by rw [hui, hvi]; exact huv,
        ⟨j, hji, by simpa [u, hji] using hjne⟩,
        ⟨j, hji, hjne⟩,
        ⟨j, hji, by simpa [v, hji] using hjne⟩,
        ⟨j, hji, Or.inr (Or.inl (by simp [u, hji]))⟩⟩
    have hcov' := (condA_iff_all_phis d).mp hA c' ⟨0, hphi⟩
    rw [covered_def] at hcov'
    obtain ⟨ℓ, P, hPa, hPu, hPcov⟩ := hcov'
    have hPa' : P.startVertex = a := hPa
    have hPu' : P.endVertex = u := hPu
    have hPcov' : P.vertexSet = Set.univ \ {b, v} := hPcov
    have htrip := cubeLineEdge_triple_range i u v b huv' hub hvb
      (fun r hr ↦ by simp [u, v, hr])
    have hjoin : P.endVertex = ![u, v, b] ⟨0, by have := P.two_le_k; omega⟩ := by
      simpa using hPu'
    have hdisj : cubeLineEdge 3 d i u ∩ P.vertexSet ⊆ {P.endVertex} := by
      intro w ⟨hwe, hwP⟩
      rw [hPcov'] at hwP
      rw [← htrip.1] at hwe
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_and, not_or, Set.mem_range] at hwP hwe
      obtain ⟨k, rfl⟩ := hwe
      fin_cases k
      · exact Set.mem_singleton_iff.mpr (by simpa using hPu'.symm)
      · exact absurd rfl hwP.2
      · exact absurd rfl hwP.1
    refine ⟨ℓ + 1, P.snocEdge htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
      (by simpa [Set.inter_comm] using hdisj), ?_, ?_, ?_⟩
    · exact (LoosePath.snocEdge_startVertex P htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
        (by simpa [Set.inter_comm] using hdisj)).trans hPa'
    · exact (LoosePath.snocEdge_endVertex P htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
        (by simpa [Set.inter_comm] using hdisj))
    · rw [LoosePath.snocEdge_vertexSet P htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
        (by simpa [Set.inter_comm] using hdisj), hPcov', ← htrip.1, cubeHypergraph_vertexSet]
      ext w
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
        iff_true]
      by_cases hwb : w = b
      · right; right; right; left; exact hwb.symm
      · by_cases hwv : w = v
        · right; right; left; exact hwv.symm
        · left; exact not_or.mpr ⟨hwb, hwv⟩
  · push Not at hagree
    let i : Fin d := ⟨0, by omega⟩
    obtain ⟨su, husa, husb⟩ := exists_third_fin3 (hagree i)
    let u : Fin d → Fin 3 := Function.update b i su
    let v : Fin d → Fin 3 := Function.update b i (a i)
    obtain ⟨j, hji⟩ := fin_exists_ne (by omega) i
    have hau : a ≠ u := fun h ↦ hagree j (by simpa [u, hji] using congrFun h j)
    have hav : a ≠ v := fun h ↦ hagree j (by simpa [v, hji] using congrFun h j)
    have hub : u ≠ b := fun h ↦ husb (by simpa [u] using congrFun h i)
    have hvb : v ≠ b := fun h ↦ hagree i (by simpa [v] using congrFun h i)
    have huv : u ≠ v := fun h ↦ husa (by simpa [u, v] using congrFun h i)
    let c' : Config d :=
      { a := a, b := u, x := v, y := b
        a_ne_b := hau, a_ne_x := hav, a_ne_y := hab
        b_ne_x := huv, b_ne_y := hub, x_ne_y := hvb }
    have hphi : IsPhi 0 c' := by
      rw [isPhi_iff_exists_split]
      refine ⟨i, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, c']
      have hui : u i = su := by simp [u]
      have hvi : v i = a i := by simp [v]
      refine ⟨hvi.symm, by rw [hui]; exact husa.symm, hagree i,
        by rw [hui]; exact husb,
        ⟨j, hji, by simpa [u, hji] using hagree j⟩,
        ⟨j, hji, by simpa [v, hji] using hagree j⟩,
        ⟨j, hji, hagree j⟩,
        ⟨j, hji, Or.inr (Or.inl (by simp [u, v, hji]))⟩⟩
    have hcov' := (condA_iff_all_phis d).mp hA c' ⟨0, hphi⟩
    rw [covered_def] at hcov'
    obtain ⟨ℓ, P, hPa, hPu, hPcov⟩ := hcov'
    have hPa' : P.startVertex = a := hPa
    have hPu' : P.endVertex = u := hPu
    have hPcov' : P.vertexSet = Set.univ \ {v, b} := hPcov
    have htrip := cubeLineEdge_triple_range i u v b huv hub hvb
      (fun r hr ↦ by simp [u, v, hr])
    have hjoin : P.endVertex = ![u, v, b] ⟨0, by have := P.two_le_k; omega⟩ := by
      simpa using hPu'
    have hdisj : cubeLineEdge 3 d i u ∩ P.vertexSet ⊆ {P.endVertex} := by
      intro w ⟨hwe, hwP⟩
      rw [hPcov'] at hwP
      rw [← htrip.1] at hwe
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_and, not_or, Set.mem_range] at hwP hwe
      obtain ⟨k, rfl⟩ := hwe
      fin_cases k
      · exact Set.mem_singleton_iff.mpr (by simpa using hPu'.symm)
      · exact absurd rfl hwP.1
      · exact absurd rfl hwP.2
    refine ⟨ℓ + 1, P.snocEdge htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
      (by simpa [Set.inter_comm] using hdisj), ?_, ?_, ?_⟩
    · exact (LoosePath.snocEdge_startVertex P htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
        (by simpa [Set.inter_comm] using hdisj)).trans hPa'
    · exact (LoosePath.snocEdge_endVertex P htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
        (by simpa [Set.inter_comm] using hdisj))
    · rw [LoosePath.snocEdge_vertexSet P htrip.2.1 ![u, v, b] htrip.2.2 htrip.1 hjoin
        (by simpa [Set.inter_comm] using hdisj), hPcov', ← htrip.1, cubeHypergraph_vertexSet]
      ext w
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
        iff_true]
      by_cases hwv : w = v
      · right; right; left; exact hwv.symm
      · by_cases hwb : w = b
        · right; right; right; left; exact hwb.symm
        · left; exact not_or.mpr ⟨hwv, hwb⟩

end PropositionCubeIsLHC

section AuxiliaryCoordinates

private lemma exists_fin3_ne_pair (s₁ s₂ : Fin 3) : ∃ z : Fin 3, z ≠ s₁ ∧ z ≠ s₂ := by
  fin_cases s₁ <;> fin_cases s₂ <;> first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

private lemma exists_fin3_ne (s : Fin 3) : ∃ z : Fin 3, z ≠ s := by
  fin_cases s <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

private lemma exists_avoid_five {d' : ℕ} (hd : 3 ≤ d') (α β γ δ v : Fin d' → Fin 3) :
    ∃ w : Fin d' → Fin 3, w ∉ ({α, β, γ, δ, v} : Set (Fin d' → Fin 3)) := by
  have hcard_lt : (({α, β, γ, δ, v} : Set (Fin d' → Fin 3)).ncard) < 3 ^ d' := by
    have hle : ({α, β, γ, δ, v} : Set (Fin d' → Fin 3)).ncard ≤ 5 := by
      have h1 := Set.ncard_insert_le α {β, γ, δ, v}
      have h2 := Set.ncard_insert_le β {γ, δ, v}
      have h3 := Set.ncard_insert_le γ {δ, v}
      have h4 := Set.ncard_insert_le δ {v}
      have h5 : ({v} : Set (Fin d' → Fin 3)).ncard = 1 := Set.ncard_singleton v
      omega
    have hpow : 27 ≤ 3 ^ d' := by
      have : 3 ^ 3 ≤ 3 ^ d' := Nat.pow_le_pow_right (by decide) hd
      omega
    omega
  have huniv : (Set.univ : Set (Fin d' → Fin 3)).ncard = 3 ^ d' := by simp
  by_contra hno
  push Not at hno
  have heq : ({α, β, γ, δ, v} : Set (Fin d' → Fin 3)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr hno
  rw [heq, huniv] at hcard_lt
  exact lt_irrefl _ hcard_lt

/-- Generalization of Claim `\ref{auxiliary coordinates}` without requiring distinctness of
`α, β, γ, δ`, for use when $(d - 2)$-prefixes coincide across distinct layers. -/
theorem claim_auxiliary_coordinates_general {d' : ℕ} (hd : 3 ≤ d')
    (α β γ δ : Fin d' → Fin 3) :
    (∃ v' w' : Fin d' → Fin 3, v' ≠ w' ∧
        v' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        w' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        (∃ i : Fin d', v' i = α i) ∧ (∃ j : Fin d', v' j = β j)) ∧
      (∃ v' w' : Fin d' → Fin 3, v' ≠ w' ∧
        v' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        w' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        (∃ j : Fin d', v' j = α j) ∧
        (∃ i₁ i₂ : Fin d', i₁ ≠ i₂ ∧ v' i₁ = w' i₁ ∧ v' i₂ = w' i₂)) := by
  let c0 : Fin d' := ⟨0, by omega⟩
  let c1 : Fin d' := ⟨1, by omega⟩
  let c2 : Fin d' := ⟨2, by omega⟩
  have h01 : c0 ≠ c1 := fun h ↦ by have := congrArg Fin.val h; simp [c0, c1] at this
  have h02 : c0 ≠ c2 := fun h ↦ by have := congrArg Fin.val h; simp [c0, c2] at this
  have h12 : c1 ≠ c2 := fun h ↦ by have := congrArg Fin.val h; simp [c1, c2] at this
  constructor
  · by_cases hsame : ∃ i : Fin d', α i = β i
    · obtain ⟨i, hi⟩ := hsame
      let j₁ : Fin d' := if i = c0 then c1 else c0
      have hj1 : j₁ ≠ i := by
        dsimp only [j₁]; split_ifs with h
        · exact h ▸ h01.symm
        · exact Ne.symm h
      let j₂ : Fin d' := if c0 ≠ i ∧ c0 ≠ j₁ then c0 else if c1 ≠ i ∧ c1 ≠ j₁ then c1 else c2
      have hj2 : j₂ ≠ i ∧ j₂ ≠ j₁ := by
        dsimp only [j₂]
        split_ifs with h0 h1
        · exact h0
        · exact h1
        · have hj1_val : j₁ = c0 ∨ j₁ = c1 := by dsimp only [j₁]; split_ifs <;> simp
          have hi_lt : i.1 < 2 := by
            by_contra hge
            have hne0 : c0 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [c0] at this; omega
            have hne1 : c1 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [c1] at this; omega
            rcases not_and_or.mp h0 with h0i | h0j
            · exact h0i hne0
            · have hc0j : j₁ = c0 := not_not.mp h0j |>.symm
              rcases not_and_or.mp h1 with h1i | h1j
              · exact h1i hne1
              · have hc1j : j₁ = c1 := not_not.mp h1j |>.symm
                exact h01 (hc0j.symm.trans hc1j)
          have hj1_lt : j₁.1 < 2 := by
            rcases hj1_val with h | h <;> rw [h] <;> simp [c0, c1]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [c2] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; simp [c2] at this; omega⟩
      obtain ⟨j₂i, j₂1⟩ := (⟨hj2.1, hj2.2⟩ : j₂ ≠ i ∧ j₂ ≠ j₁)
      obtain ⟨z₁, hz1α, hz1β⟩ := exists_fin3_ne_pair (α j₁) (β j₁)
      obtain ⟨z₂, hz2γ, hz2δ⟩ := exists_fin3_ne_pair (γ j₂) (δ j₂)
      let v' : Fin d' → Fin 3 := fun r ↦ if r = i then α i else if r = j₁ then z₁ else z₂
      have hv1 : v' j₁ = z₁ := by simp [v', hj1]
      have hv2 : v' j₂ = z₂ := by simp [v', j₂i, j₂1]
      have hv_not : v' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun h ↦ hz1α (hv1 ▸ congrFun h j₁), fun h ↦ hz1β (hv1 ▸ congrFun h j₁),
          fun h ↦ hz2γ (hv2 ▸ congrFun h j₂), fun h ↦ hz2δ (hv2 ▸ congrFun h j₂)⟩
      obtain ⟨w', hw'⟩ := exists_avoid_five hd α β γ δ v'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw'
      refine ⟨v', w', Ne.symm hw'.2.2.2.2, hv_not, ?_, ⟨i, by simp [v']⟩, ⟨i, by simp [v', hi]⟩⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1⟩
    · push Not at hsame
      obtain ⟨z₂, hz2γ, hz2δ⟩ := exists_fin3_ne_pair (γ c2) (δ c2)
      let v' : Fin d' → Fin 3 := fun r ↦ if r = c0 then α c0 else if r = c1 then β c1 else z₂
      have hv0 : v' c0 = α c0 := by simp [v']
      have hv1 : v' c1 = β c1 := by simp [v', h01.symm]
      have hv2 : v' c2 = z₂ := by simp [v', h02.symm, h12.symm]
      have hv_not : v' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun h ↦ hsame c1 (hv1.symm.trans (congrFun h c1)).symm,
          fun h ↦ hsame c0 (hv0.symm.trans (congrFun h c0)),
          fun h ↦ hz2γ (hv2 ▸ congrFun h c2), fun h ↦ hz2δ (hv2 ▸ congrFun h c2)⟩
      obtain ⟨w', hw'⟩ := exists_avoid_five hd α β γ δ v'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw'
      refine ⟨v', w', Ne.symm hw'.2.2.2.2, hv_not, ?_, ⟨c0, hv0⟩, ⟨c1, hv1⟩⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1⟩
  · obtain ⟨w0, hw0⟩ := exists_fin3_ne (α c0)
    obtain ⟨z₁, hz1α, hz1β⟩ := exists_fin3_ne_pair (α c1) (β c1)
    obtain ⟨z₂, hz2γ, hz2δ⟩ := exists_fin3_ne_pair (γ c2) (δ c2)
    let v' : Fin d' → Fin 3 := fun r ↦ if r = c0 then α c0 else if r = c1 then z₁ else z₂
    let w' : Fin d' → Fin 3 := fun r ↦ if r = c0 then w0 else if r = c1 then z₁ else z₂
    have hvw : v' ≠ w' := fun h ↦ by
      have hc : v' c0 = w' c0 := congrFun h c0
      simp only [v', w', ↓reduceIte] at hc
      exact hw0 hc.symm
    have hv_not : v' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ hz1α (by simpa [v', h01.symm] using congrFun h c1),
        fun h ↦ hz1β (by simpa [v', h01.symm] using congrFun h c1),
        fun h ↦ hz2γ (by simpa [v', h02.symm, h12.symm] using congrFun h c2),
        fun h ↦ hz2δ (by simpa [v', h02.symm, h12.symm] using congrFun h c2)⟩
    have hw_not : w' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ hz1α (by simpa [w', h01.symm] using congrFun h c1),
        fun h ↦ hz1β (by simpa [w', h01.symm] using congrFun h c1),
        fun h ↦ hz2γ (by simpa [w', h02.symm, h12.symm] using congrFun h c2),
        fun h ↦ hz2δ (by simpa [w', h02.symm, h12.symm] using congrFun h c2)⟩
    exact ⟨v', w', hvw, hv_not, hw_not, ⟨c0, by simp [v']⟩,
      ⟨c1, c2, h12, by simp [v', w', h01.symm], by simp [v', w', h02.symm, h12.symm]⟩⟩

/-- Claim `\ref{auxiliary coordinates}` (`main.tex:644-671`): for $d' \ge 3$ and any four
distinct vertices $\alpha, \beta, \gamma, \delta \in V_{d'}$, parts `(i)` and `(ii)` hold. -/
theorem claim_auxiliary_coordinates {d' : ℕ} (hd : 3 ≤ d') (α β γ δ : Fin d' → Fin 3)
    (_hαβ : α ≠ β) (_hαγ : α ≠ γ) (_hαδ : α ≠ δ)
    (_hβγ : β ≠ γ) (_hβδ : β ≠ δ) (_hγδ : γ ≠ δ) :
    (∃ v' w' : Fin d' → Fin 3, v' ≠ w' ∧
        v' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        w' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        (∃ i : Fin d', v' i = α i) ∧ (∃ j : Fin d', v' j = β j)) ∧
      (∃ v' w' : Fin d' → Fin 3, v' ≠ w' ∧
        v' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        w' ∉ ({α, β, γ, δ} : Set (Fin d' → Fin 3)) ∧
        (∃ j : Fin d', v' j = α j) ∧
        (∃ i₁ i₂ : Fin d', i₁ ≠ i₂ ∧ v' i₁ = w' i₁ ∧ v' i₂ = w' i₂)) :=
  claim_auxiliary_coordinates_general hd α β γ δ

end AuxiliaryCoordinates

end Papers.arxiv_2406_00401
