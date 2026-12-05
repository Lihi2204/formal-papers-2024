module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Natal, Oleksiy Al-saadi, "Fast
   Simulation of Cellular Automata by Self-Composition", arXiv:2409.07065,
   https://arxiv.org/abs/2409.07065, DOI: https://doi.org/10.25088/ComplexSystems.34.3.259.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07065.Defs

import Mathlib.Tactic.Ring

/-!
# Self-Composition Evolution Theorems (Lemmas 3 and 5)

This module proves the cellular automaton evolution identities from Section 3 of
*Fast Simulation of Cellular Automata by Self-Composition* (`arXiv:2409.07065`):

- **Lemma 3 (`lem:doubler`)**: `lemma_doubler` — for any CA `H` of radius `r`, there exists a CA
  `G` of radius `2r` (`H.doubler`) with `X_{2n - 1}ᴴ = X_nᴳ` for all `n ≥ 1`.
- **Lemma 5 (`lem:kfoldcomplexity`)**:
  - `lemma_kfold_evolution` (repaired sharp statement): for any `k`-fold composition `F` of `H`
    with `X₁ᶠ = X₁ᴴ`, `F.radius = k * H.radius` and `X_{k(n - 1) + 1}ᴴ = X_nᶠ` for all `n ≥ 1`
    (equivalently `H.evolve (k * t) = F.evolve t` for all `t : ℕ`).
  - `lemma_kfold_literal_counterexample`: public counterexample on Rule 30 with the simple seed
    showing that the literal printed generation index `kn - 1` in `lem:kfoldcomplexity` fails for
    `k ≠ 2` (specifically `k = 3, n = 1` and `k = 3, n = 2`), together with the standing-hypothesis
    non-vacuity witness `rule30CA_standing_hypotheses`.
-/

public section

namespace Papers.arxiv_2409_07065

/-- The `2`-fold self-composition CA `G` constructed in Lemma 3 (`lem:doubler`). -/
@[expose] def CellularAutomaton.doubler (H : CellularAutomaton) : CellularAutomaton :=
  H.kFold 2

theorem CellularAutomaton.doubler_radius (H : CellularAutomaton) :
    H.doubler.radius = 2 * H.radius := rfl

theorem CellularAutomaton.doubler_init (H : CellularAutomaton) :
    H.doubler.init = H.init := rfl

theorem CellularAutomaton.doubler_evolve (H : CellularAutomaton) (t : ℕ) :
    H.evolve (2 * t) = H.doubler.evolve t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h2 : 2 * (t + 1) = 2 * t + 2 := by ring
    rw [h2, CellularAutomaton.evolve_succ, CellularAutomaton.evolve_succ, ih,
        CellularAutomaton.evolve_succ]
    change globalUpdate H.rule (globalUpdate H.rule (H.doubler.evolve t)) =
      globalUpdate (ruleFold H.rule 2) (H.doubler.evolve t)
    rw [globalUpdate_ruleFold]
    rfl

/-- **Lemma 3 (`lem:doubler`)**: Given a CA `H` with local rule `h` and radius `r`, there exists a
CA `G` with local rule `g` and radius `2r` such that `X_{2n - 1}ᴴ = X_nᴳ` for every `n ≥ 1`. -/
theorem lemma_doubler (H : CellularAutomaton) :
    ∃ G : CellularAutomaton,
      G.radius = 2 * H.radius ∧
      G.init = H.init ∧
      ∀ n : ℕ, 1 ≤ n → H.configAt (2 * n - 1) = G.configAt n := by
  refine ⟨H.doubler, rfl, rfl, fun n hn => ?_⟩
  have hsub : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
  rw [CellularAutomaton.configAt_eq_evolve_sub, CellularAutomaton.configAt_eq_evolve_sub,
    hsub, H.doubler_evolve]

/-- Helper: any CA `F` that is a `k`-fold composition of `H` has the same global update as
`H.kFold k`. -/
theorem globalUpdate_eq_of_isKFoldComposition {F H : CellularAutomaton} {k : ℕ}
    (hF : IsKFoldComposition F H k) (X : Config) :
    globalUpdate F.rule X = (globalUpdate H.rule)^[k] X := by
  obtain ⟨hR, hrule⟩ := hF
  rw [← globalUpdate_ruleFold]
  funext i
  rw [globalUpdate_apply, globalUpdate_apply, hrule]
  congr 1
  funext j
  congr 1
  simp [hR]

/-- Zero-indexed evolution identity for any `k`-fold composition `F` of `H`. -/
theorem evolve_eq_of_isKFoldComposition {F H : CellularAutomaton} {k : ℕ}
    (hF : IsKFoldComposition F H k) (hinit : F.init = H.init) (t : ℕ) :
    H.evolve (k * t) = F.evolve t := by
  induction t with
  | zero =>
    rw [Nat.mul_zero, CellularAutomaton.evolve_zero, CellularAutomaton.evolve_zero, hinit]
  | succ t ih =>
    have hmul : k * (t + 1) = k + k * t := by ring
    rw [hmul, CellularAutomaton.evolve_add, ih, CellularAutomaton.evolve_succ,
        globalUpdate_eq_of_isKFoldComposition hF]

/-- **Lemma 5 (`lem:kfoldcomplexity`, repaired sharp form)**: Given a CA `F` that is a `k`-fold
composition of `H` with `X₁ᶠ = X₁ᴴ`, `F` has radius `k * H.radius` and satisfies
`X_{k(n - 1) + 1}ᴴ = X_nᶠ` for every `n ≥ 1`. (When `k = 2`, `k(n - 1) + 1 = 2n - 1`, recovering
Lemma 3; see `lemma_kfold_literal_counterexample` for why the printed index `kn - 1` fails for
`k ≠ 2`.) -/
theorem lemma_kfold_evolution {F H : CellularAutomaton} {k : ℕ}
    (hF : IsKFoldComposition F H k) (hinit : F.init = H.init) :
    F.radius = k * H.radius ∧
      ∀ n : ℕ, 1 ≤ n → H.configAt (k * (n - 1) + 1) = F.configAt n := by
  refine ⟨hF.1, fun n hn => ?_⟩
  rw [CellularAutomaton.configAt_eq_evolve_sub, CellularAutomaton.configAt_eq_evolve_sub]
  have hsub : k * (n - 1) + 1 - 1 = k * (n - 1) := by omega
  rw [hsub, evolve_eq_of_isKFoldComposition hF hinit]

/-- Non-vacuity witness showing that Rule 30 with the simple seed satisfies all standing
hypotheses of Lemma 5 (`0 < r`, `IsKFoldComposition`, `F.init = H.init`) for `k = 3`. -/
theorem rule30CA_standing_hypotheses :
    0 < rule30CA.radius ∧
    rule30CA.init.HasFiniteSupportRadius 0 false ∧
    IsKFoldComposition (rule30CA.kFold 3) rule30CA 3 ∧
    (rule30CA.kFold 3).init = rule30CA.init :=
  ⟨Nat.one_pos, simpleSeed_hasFiniteSupportRadius, rule30CA.isKFoldComposition_kFold 3, rfl⟩

/-- **Formalization Note counterexample (`lem:kfoldcomplexity`, `unformatted.tex:227`)**:
Under all standing hypotheses (Rule 30, `r = 1 > 0`, simple seed, `F = rule30CA.kFold 3`,
`F.init = rule30CA.init`), the literal printed generation index `k * n - 1` fails at `k = 3, n = 1`
(`X₂ᴴ ≠ X₁ᶠ`) and at `k = 3, n = 2` (`X₅ᴴ ≠ X₂ᶠ = X₄ᴴ`). -/
theorem lemma_kfold_literal_counterexample :
    rule30CA.configAt (3 * 1 - 1) ≠ (rule30CA.kFold 3).configAt 1 ∧
    rule30CA.configAt (3 * 2 - 1) ≠ (rule30CA.kFold 3).configAt 2 := by
  constructor
  · intro h
    have hcell := congrFun h (-1)
    have h1 : rule30CA.configAt 2 (-1) = true := by decide
    have h2 : (rule30CA.kFold 3).configAt 1 (-1) = false := by decide
    rw [show 3 * 1 - 1 = 2 by rfl, h1, h2] at hcell
    exact Bool.noConfusion hcell
  · intro h
    have hcell := congrFun h (-4)
    have h1 : rule30CA.configAt 5 (-4) = true := by decide
    have h2 : (rule30CA.kFold 3).configAt 2 (-4) = false := by decide
    rw [show 3 * 2 - 1 = 5 by rfl, h1, h2] at hcell
    exact Bool.noConfusion hcell

end Papers.arxiv_2409_07065
