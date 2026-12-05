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
import Papers.arxiv_2406_00401.BaseCase
import Papers.arxiv_2406_00401.InductionCaseOne
import Papers.arxiv_2406_00401.InductionCaseTwoThree
import Papers.arxiv_2406_00401.ErrataCounterexamples

/-!
# Inductive Step and Main Loose Hamilton Connectedness Theorem

This module completes the inductive proof and main theorem of *Loose Hamilton paths in the
3-uniform cube hypergraph* (`arXiv:2406.00401`) under standard Lean axioms:

- `Papers.arxiv_2406_00401.covered_of_isTypeCanon_three`,
  `Papers.arxiv_2406_00401.covered_of_isTypeCanon_four`,
  `Papers.arxiv_2406_00401.covered_of_isType_of_condA`: symmetry reduction of canonical
  configuration types $t_4(d' + 2)$ and $t_5(d' + 2)$ to Cases 1 and 2 (`a ↔ b`), establishing
  covering of all five configuration types under $\mathcal{A}(d' + 1)$ for $d' \ge 3$.
- `Papers.arxiv_2406_00401.lem_A_to_C_step`: Lemma `\ref{d-1aufd}` ($\mathcal{A}(d - 1)
  \implies \mathcal{C}(d)$ for $d \ge 5$).
- `Papers.arxiv_2406_00401.prop_C_step`, `Papers.arxiv_2406_00401.prop_C_step_of_ne_two`,
  `Papers.arxiv_2406_00401.condC_step_iff_ne_two`: Proposition `\ref{lem d-1aufd}` under its
  standing induction-step regime `4 ≤ d` and the sharp characterization
  `(condC (d - 1) → condC d) ↔ d ≠ 2`.
- `Papers.arxiv_2406_00401.condA_ge_four`, `Papers.arxiv_2406_00401.condC_ge_five`:
  unconditional inductive proofs of $\mathcal{A}(d)$ (`4 ≤ d`) and $\mathcal{C}(d)$ (`5 ≤ d`).
- `Papers.arxiv_2406_00401.thm_cube_lHc`, `Papers.arxiv_2406_00401.thm_cube_lHp`,
  `Papers.arxiv_2406_00401.Q3_isLooseHamiltonConnected_iff`,
  `Papers.arxiv_2406_00401.Q3_hasLooseHamiltonPath_iff`: Main Theorem `\ref{thm:lHc}` and the
  complete dimension characterization of loose Hamilton paths and connectedness in
  $\mathcal{Q}_d^3$.

## Source correspondence

- `main.tex`:
  - Section 1.1 (`\label{thm:lHc}`, `main.tex:170-174`): `thm_cube_lHc`, `thm_cube_lHp`,
    `Q3_isLooseHamiltonConnected_iff`, `Q3_hasLooseHamiltonPath_iff`.
  - Section 1.2 (`\label{d-1aufd}`, `main.tex:234-236`): `lem_A_to_C_step`.
  - Section 4 (`\label{lem d-1aufd}`, `main.tex:538-544`): `prop_C_step`,
    `prop_C_step_of_ne_two`, `condC_step_iff_ne_two`.

## Formalization Notes

Proposition `\ref{lem d-1aufd}` (`main.tex:538`) omits the lower bound `4 ≤ d` (specifically
`d ≠ 2`, failing at `d = 2` by `not_condC_step_two`); repaired in `prop_C_step` (`4 ≤ d`) and
sharply characterized in `condC_step_iff_ne_two` (`d ≠ 2`).
-/

public section

namespace Papers.arxiv_2406_00401

open Hypergraph

section TypesFourFiveAndLemma

private def lastCoordSwap {d : ℕ} (hd : 0 < d) (s₁ s₂ : Fin 3) : CubeSym d where
  coordPerm := Equiv.refl (Fin d)
  valPerm k := if k = ⟨d - 1, by omega⟩ then Equiv.swap s₁ s₂ else Equiv.refl (Fin 3)

private lemma lastCoord_lastCoordSwap_apply {d : ℕ} (hd : 0 < d) (s₁ s₂ : Fin 3)
    (v : Fin d → Fin 3) :
    lastCoord hd ((lastCoordSwap hd s₁ s₂).apply v) = Equiv.swap s₁ s₂ (lastCoord hd v) := by
  rw [lastCoord_def, lastCoord_def, CubeSym.apply_coord]
  simp [lastCoordSwap]

private lemma initPrefix_lastCoordSwap_apply {d : ℕ} (hd : 0 < d) (s₁ s₂ : Fin 3)
    (v : Fin d → Fin 3) :
    initPrefix ((lastCoordSwap hd s₁ s₂).apply v) = initPrefix v := by
  funext j
  rw [initPrefix_apply, initPrefix_apply, CubeSym.apply_coord]
  have hj : (⟨j.1, by have := j.isLt; omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    have := j.isLt
    omega
  simp [lastCoordSwap, hj]

/-- Case $t_4(d' + 2)$ of the inductive step: reversing `(a, b)` and swapping `0 ↔ 1` in the
last coordinate reduces `IsTypeCanon 3` to `IsTypeCanon 0`. -/
theorem covered_of_isTypeCanon_three {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    {c : Config (d' + 2)} (hc : IsTypeCanon 3 c) : c.Covered := by
  rw [isTypeCanon_iff] at hc
  rcases hc with ⟨hdpos, ha0, hb1, hx1, hy2, hb_pref⟩
  let g := lastCoordSwap hdpos 0 1
  let c' := g.applyConfig c.swapAB
  have ha_last : lastCoord hdpos c'.a = 0 := by
    dsimp only [c', g]
    rw [CubeSym.applyConfig_a, Config.swapAB_a, lastCoord_lastCoordSwap_apply, hb1]
    decide
  have hx_last : lastCoord hdpos c'.x = 0 := by
    dsimp only [c', g]
    rw [CubeSym.applyConfig_x, Config.swapAB_x, lastCoord_lastCoordSwap_apply, hx1]
    decide
  have hb_last : lastCoord hdpos c'.b = 1 := by
    dsimp only [c', g]
    rw [CubeSym.applyConfig_b, Config.swapAB_b, lastCoord_lastCoordSwap_apply, ha0]
    decide
  have hy_last : lastCoord hdpos c'.y = 2 := by
    dsimp only [c', g]
    rw [CubeSym.applyConfig_y, Config.swapAB_y, lastCoord_lastCoordSwap_apply, hy2]
    decide
  have hpref : initPrefix c'.a ∉
      ({initPrefix c'.b, initPrefix c'.x, initPrefix c'.y} : Set _) := by
    dsimp only [c', g]
    simp only [CubeSym.applyConfig_a, CubeSym.applyConfig_b, CubeSym.applyConfig_x,
      CubeSym.applyConfig_y, Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y,
      initPrefix_lastCoordSwap_apply]
    exact hb_pref
  have hc' : IsTypeCanon 0 c' :=
    (isTypeCanon_iff 0 c').mpr ⟨hdpos, ha_last, hx_last, hb_last, hy_last, hpref⟩
  have hcov' : c'.Covered := covered_of_isTypeCanon_zero hd hA hc'
  exact (covered_swapAB_iff c).mp ((covered_applyConfig g c.swapAB).mp hcov')

/-- Case $t_5(d' + 2)$ of the inductive step: reversing `(a, b)` reduces `IsTypeCanon 4` directly
to `IsTypeCanon 1`. -/
theorem covered_of_isTypeCanon_four {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    {c : Config (d' + 2)} (hc : IsTypeCanon 4 c) : c.Covered := by
  rw [isTypeCanon_iff] at hc
  rcases hc with ⟨hdpos, ha0, hb0, hx1, hy2, hb_pref⟩
  have hc' : IsTypeCanon 1 c.swapAB := by
    rw [isTypeCanon_iff]
    simp only [Config.swapAB_a, Config.swapAB_b, Config.swapAB_x, Config.swapAB_y]
    exact ⟨hdpos, hb0, ha0, hx1, hy2, hb_pref⟩
  exact (covered_swapAB_iff c).mp (covered_of_isTypeCanon_one hd hA hc')

/-- Under $\mathcal{A}(d' + 1)$ for $d' \ge 3$, every configuration of any type $t_1, \dots, t_5$
in dimension $d' + 2$ is covered. -/
theorem covered_of_isType_of_condA {d' : ℕ} (hd : 3 ≤ d') (hA : condA (d' + 1))
    {c : Config (d' + 2)} (t : Fin 5) (ht : IsType t c) : c.Covered := by
  rw [isType_iff] at ht
  obtain ⟨c', hsym, hcan⟩ := ht
  rw [symEquiv_iff_covered hsym]
  fin_cases t
  · exact covered_of_isTypeCanon_zero hd hA hcan
  · exact covered_of_isTypeCanon_one hd hA hcan
  · exact covered_of_isTypeCanon_two hd hA hcan
  · exact covered_of_isTypeCanon_three hd hA hcan
  · exact covered_of_isTypeCanon_four hd hA hcan

/-- For all `d ≥ 5`, `condA (d - 1)` implies `condC d`. -/
theorem lem_A_to_C_step {d : ℕ} (hd : 5 ≤ d) (hA : condA (d - 1)) : condC d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hd' : 3 ≤ d' := by omega
  have hA' : condA (d' + 1) := by simpa using hA
  rw [condC_iff_all_types]
  intro c ⟨t, ht⟩
  exact covered_of_isType_of_condA hd' hA' t ht

end TypesFourFiveAndLemma

section PropositionDStepAndInduction

/-- In dimension `d = 0`, `C_0` is empty (`Config 0` has no distinct vertex pairs), so `condC 0`
holds vacuously. -/
theorem condC_zero : condC 0 := by
  rw [condC_iff]
  intro c _
  exact absurd (Subsingleton.elim c.a c.b) c.a_ne_b

/-- In the standing inductive regime `4 ≤ d`, `condC (d - 1)` implies `condC d`. -/
theorem prop_C_step {d : ℕ} (hd : 4 ≤ d) (hC : condC (d - 1)) : condC d := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd5
  · exact absurd hC not_condC_three
  · exact lem_A_to_C_step hd5 (condA_of_condC hC)

/-- Sharp dimension-exact inductive step: `condC (d - 1)` implies `condC d` whenever `d ≠ 2`. -/
theorem prop_C_step_of_ne_two {d : ℕ} (hd : d ≠ 2) (hC : condC (d - 1)) : condC d := by
  rcases Nat.lt_trichotomy d 4 with hlt4 | rfl | hgt4
  · have hd013 : d = 0 ∨ d = 1 ∨ d = 3 := by omega
    rcases hd013 with rfl | rfl | rfl
    · exact condC_zero
    · exact condC_one
    · exact absurd hC not_condC_two
  · exact absurd hC not_condC_three
  · exact lem_A_to_C_step hgt4 (condA_of_condC hC)

/-- Exact characterization of the `condC` inductive step across all dimensions `d : ℕ`. -/
theorem condC_step_iff_ne_two {d : ℕ} : (condC (d - 1) → condC d) ↔ d ≠ 2 :=
  ⟨fun h h2 ↦ not_condC_step_two (h2 ▸ h), fun hd hC ↦ prop_C_step_of_ne_two hd hC⟩

/-- Unconditional truth of $\mathcal{A}(d)$ for every $d \ge 4$. -/
theorem condA_ge_four {d : ℕ} (hd : 4 ≤ d) : condA d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
  induction m with
  | zero => exact prop_dim4
  | succ m ih =>
    have hA : condA ((m + 4 + 1) - 1) := by simpa using ih (by omega)
    exact cor_C_implies_A (by omega) (lem_A_to_C_step (by omega) hA)

/-- Unconditional truth of $\mathcal{C}(d)$ for every $d \ge 5$. -/
theorem condC_ge_five {d : ℕ} (hd : 5 ≤ d) : condC d :=
  lem_A_to_C_step hd (condA_ge_four (by omega))

end PropositionDStepAndInduction

section MainTheoremAndDichotomy

/-- For every `d ≥ 4`, the `3`-uniform cube hypergraph `Q3 d` is loose Hamilton connected. -/
theorem thm_cube_lHc {d : ℕ} (hd : 4 ≤ d) : (Q3 d).IsLooseHamiltonConnected 3 :=
  prop_A_implies_lHc hd (condA_ge_four hd)

/-- For every `d ≥ 4`, `Q3 d` admits a `3`-uniform loose Hamilton path. -/
theorem thm_cube_lHp {d : ℕ} (hd : 4 ≤ d) : (Q3 d).HasLooseHamiltonPath 3 := by
  let a : Fin d → Fin 3 := fun _ ↦ 0
  let b : Fin d → Fin 3 := fun _ ↦ 1
  refine (thm_cube_lHc hd).hasLooseHamiltonPath
    ⟨a, mem_Q3_vertexSet d a, b, mem_Q3_vertexSet d b, fun h ↦ ?_⟩
  have hv := congrArg Fin.val (congrFun h ⟨0, by omega⟩)
  simp [a, b] at hv

private lemma not_isLooseHamiltonConnected_Q3_of_not_lhp {d : ℕ} (hd : 1 ≤ d)
    (hno : ¬ (Q3 d).HasLooseHamiltonPath 3) : ¬ (Q3 d).IsLooseHamiltonConnected 3 := by
  intro hlhc
  let a : Fin d → Fin 3 := fun _ ↦ 0
  let b : Fin d → Fin 3 := fun _ ↦ 1
  apply hno
  refine hlhc.hasLooseHamiltonPath
    ⟨a, mem_Q3_vertexSet d a, b, mem_Q3_vertexSet d b, fun h ↦ ?_⟩
  have hv := congrArg Fin.val (congrFun h ⟨0, by omega⟩)
  simp [a, b] at hv

/-- Complete classification of dimensions `d` for which `Q3 d` is loose Hamilton connected:
precisely `d = 0`, `d = 1`, or `d ≥ 4`. -/
theorem Q3_isLooseHamiltonConnected_iff {d : ℕ} :
    (Q3 d).IsLooseHamiltonConnected 3 ↔ d = 0 ∨ d = 1 ∨ 4 ≤ d := by
  constructor
  · intro hlhc
    by_contra hno
    have h23 : d = 2 ∨ d = 3 := by omega
    rcases h23 with rfl | rfl
    · exact not_isLooseHamiltonConnected_Q3_of_not_lhp (by omega)
        not_hasLooseHamiltonPath_Q3_two hlhc
    · exact not_isLooseHamiltonConnected_Q3_of_not_lhp (by omega)
        not_hasLooseHamiltonPath_Q3_three hlhc
  · rintro (rfl | rfl | hd4)
    · exact isLooseHamiltonConnected_Q3_zero
    · exact isLooseHamiltonConnected_Q3_one
    · exact thm_cube_lHc hd4

/-- Complete classification of dimensions `d` for which `Q3 d` admits a `3`-uniform loose
Hamilton path: precisely `d = 0`, `d = 1`, or `d ≥ 4`. -/
theorem Q3_hasLooseHamiltonPath_iff {d : ℕ} :
    (Q3 d).HasLooseHamiltonPath 3 ↔ d = 0 ∨ d = 1 ∨ 4 ≤ d := by
  constructor
  · intro hlhp
    by_contra hno
    have h23 : d = 2 ∨ d = 3 := by omega
    rcases h23 with rfl | rfl
    · exact not_hasLooseHamiltonPath_Q3_two hlhp
    · exact not_hasLooseHamiltonPath_Q3_three hlhp
  · rintro (rfl | rfl | hd4)
    · exact hasLooseHamiltonPath_Q3_zero
    · exact hasLooseHamiltonPath_Q3_one
    · exact thm_cube_lHp hd4

end MainTheoremAndDichotomy

end Papers.arxiv_2406_00401
