module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.AntiTraceable

import PaperLib.Combinatorics.Digraph.Grunbaum
import Mathlib.Tactic.FinCases

/-!
# Preliminary Lemmas for $f(4) = 8$ and the $2k$-Anti-Traceability Reduction

This module formalizes the first half of Subsection 2.2 of Bin Chen, Stefanie Gerke, Gregory
Gutin, Hui Lei, Heis Parker-Cox, and Yacong Zhou, *On the $k$-anti-traceability Conjecture*
(`arXiv:2403.19312v1`):

1. Lower bound `8 ≤ antiTraceableThreshold 4` via `paleyTournament (ZMod 7)`.
2. Four-vertex `4`-AT forbidden-configuration observations (`obser_one`, `obser_two`,
   `obser_three`).
3. Endpoint extension obstructions (`obser2_endpoints_not_same_dir`, `obser2_head_triangle`,
   `obser2_last_triangle`) for longest anti-directed paths.
4. Endpoint adjacency (`longest_antiDirectedPath_endpoints_adj`) and even-length parity
   (`longest_antiDirectedPath_even_length`) for non-spanning longest anti-directed paths.
5. Inductive reduction showing every `4`-AT oriented graph is `2k`-AT for `2 ≤ k ≤ |V|/2`
   (`isKAntiTraceable_two_mul_of_isKAntiTraceable_four`).

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_19312.eight_le_antiTraceableThreshold_four`
- `Papers.arxiv_2403_19312.obser_one`
- `Papers.arxiv_2403_19312.obser_two`
- `Papers.arxiv_2403_19312.obser_three`
- `Papers.arxiv_2403_19312.obser2_endpoints_not_same_dir`
- `Papers.arxiv_2403_19312.obser2_head_triangle`
- `Papers.arxiv_2403_19312.obser2_last_triangle`
- `Papers.arxiv_2403_19312.four_le_length_longest_antiDirectedPath`
- `Papers.arxiv_2403_19312.longest_antiDirectedPath_endpoints_adj`
- `Papers.arxiv_2403_19312.longest_antiDirectedPath_even_length`
- `Papers.arxiv_2403_19312.isKAntiTraceable_two_mul_of_isKAntiTraceable_four`

## Source correspondence

- `main.tex:174–179`: `eight_le_antiTraceableThreshold_four`.
- `main.tex:181–189` (`Observation obser`): `obser_one`, `obser_two`, `obser_three`.
- `main.tex:190–203` (`Observation obser2`): `obser2_endpoints_not_same_dir`,
  `obser2_head_triangle`, `obser2_last_triangle`.
- `main.tex:204–217` (`Lemma lem:v1simvs`): `four_le_length_longest_antiDirectedPath`,
  `longest_antiDirectedPath_endpoints_adj`.
- `main.tex:219–226` (`Lemma lem:4at1`): `longest_antiDirectedPath_even_length`.
- `main.tex:227–236` (`Proposition prop:4to2kat`):
  `isKAntiTraceable_two_mul_of_isKAntiTraceable_four`.

## Formalization Notes

- `main.tex:199` (proof note): second sentence repeats `\{w, v_2\} \subseteq N^-(v_1)` where
  `\{w, v_{s-1}\} \subseteq N^-(v_s)` is intended; statement (`main.tex:193`) and Lean theorem
  `obser2_endpoints_not_same_dir` match the intended statement.
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: Lower Bound `f(4) ≥ 8` -/

/-- The anti-traceability threshold `f(4)` is at least `8`, witnessed by the `7`-vertex Paley
tournament `paleyTournament (ZMod 7)`, which is `4`-anti-traceable yet not anti-traceable. -/
theorem eight_le_antiTraceableThreshold_four : (8 : ℕ∞) ≤ antiTraceableThreshold 4 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine le_antiTraceableThreshold fun n _ hN ↦ ?_
  by_contra hlt; push Not at hlt
  let e : ZMod 7 ≃ Fin 7 := Fintype.equivFin (ZMod 7)
  let P7 : Digraph (Fin 7) := (paleyTournament (ZMod 7)).mapEquiv e
  let φ : (paleyTournament (ZMod 7)).Iso P7 := (paleyTournament (ZMod 7)).isoMapEquiv e
  have hO7 : P7.IsOriented :=
    φ.isOriented_iff.mp (isTournament_paleyTournament (ZMod 7) (by decide)).isOriented
  have h47 : P7.IsKAntiTraceable 4 :=
    (φ.isKAntiTraceable_iff 4).mp isKAntiTraceable_paleySeven_four
  exact not_isAntiTraceable_paleySeven
    (φ.isAntiTraceable_iff.mpr (hN (by omega : n ≤ 7) P7 hO7 h47))

/-! ### Section 2: Four-Vertex `4`-AT Forbidden-Configuration Observations -/

private def fin4Pick {V : Type*} (a b c d : V) : Fin 4 → V
  | 0 => a | 1 => b | 2 => c | 3 => d

private def hasAtPath4 (adj : Fin 4 → Fin 4 → Bool) : Bool :=
  (List.finRange 4).any fun v₀ ↦ (List.finRange 4).any fun v₁ ↦
    (List.finRange 4).any fun v₂ ↦ (List.finRange 4).any fun v₃ ↦
      decide (v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) &&
      ((adj v₀ v₁ && adj v₂ v₁ && adj v₂ v₃) || (adj v₁ v₀ && adj v₁ v₂ && adj v₃ v₂))

private lemma not_isKAntiTraceable_four_of_adj_le {V : Type*} [Fintype V] {D : Digraph V}
    (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (adj : Fin 4 → Fin 4 → Bool) (hdec : hasAtPath4 adj = false)
    (hle : ∀ i j : Fin 4, D.Adj (fin4Pick a b c d i) (fin4Pick a b c d j) → adj i j = true) :
    False := by
  classical
  have hf_inj : Function.Injective (fin4Pick a b c d) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [fin4Pick] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij had |
        exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hcd |
        exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm had |
        exact absurd hij.symm hbc | exact absurd hij.symm hbd | exact absurd hij.symm hcd
  let S : Finset V := Finset.univ.image (fin4Pick a b c d)
  have hS : #S = 4 := by rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  obtain ⟨P, hP, hlen⟩ := hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp (h4.2 S hS)
  have hlen4 : P.length = 4 := by simpa [hS] using hlen
  let g : S → Fin 4 := fun x ↦ Classical.choose (mem_image.mp x.2)
  have hg_spec : ∀ x : S, fin4Pick a b c d (g x) = x.1 :=
    fun x ↦ (Classical.choose_spec (mem_image.mp x.2)).2
  have hg_inj : Function.Injective g :=
    fun x y hxy ↦ Subtype.ext (by rw [← hg_spec x, ← hg_spec y, hxy])
  rcases hPeq : P with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | r⟩⟩⟩⟩ <;>
    simp only [hPeq, List.length_nil, List.length_cons, Nat.reduceEqDiff] at hlen4
  rw [hPeq] at hP
  have hQnd : [g x₀, g x₁, g x₂, g x₃].Nodup := by simpa using hP.nodup.map hg_inj
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hQnd
  have hne : g x₀ ≠ g x₁ ∧ g x₀ ≠ g x₂ ∧ g x₀ ≠ g x₃ ∧
      g x₁ ≠ g x₂ ∧ g x₁ ≠ g x₃ ∧ g x₂ ≠ g x₃ :=
    ⟨hQnd.1.1, hQnd.1.2.1, hQnd.1.2.2, hQnd.2.1.1, hQnd.2.1.2, hQnd.2.2.1⟩
  have hmem : ∀ u v : S, (D.induce (S : Set V)).Adj u v → adj (g u) (g v) = true :=
    fun u v huv ↦ hle (g u) (g v) (by simpa [induce_adj, hg_spec] using huv)
  obtain ⟨bt, hbt⟩ := hP.2.2
  have hadj_or : (adj (g x₀) (g x₁) && adj (g x₂) (g x₁) && adj (g x₂) (g x₃)) ||
      (adj (g x₁) (g x₀) && adj (g x₁) (g x₂) && adj (g x₃) (g x₂)) = true := by
    cases bt <;> simp only [isAlternatingDirs_cons_cons, isAlternatingDirs_singleton,
      and_true] at hbt <;> simp [hmem _ _ hbt.1, hmem _ _ hbt.2.1, hmem _ _ hbt.2.2]
  have htrue : hasAtPath4 adj = true := by
    simp only [hasAtPath4, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨g x₀, List.mem_finRange _, g x₁, List.mem_finRange _, g x₂, List.mem_finRange _,
      g x₃, List.mem_finRange _, hne, hadj_or⟩
  rw [hdec] at htrue; exact Bool.false_ne_true htrue

private lemma not_all_three_pairwise_nonadj_of_isKAntiTraceable_four {V : Type*} [Fintype V]
    {D : Digraph V} (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hn_ab : ¬ D.Adj a b ∧ ¬ D.Adj b a) (hn_ac : ¬ D.Adj a c ∧ ¬ D.Adj c a)
    (hn_bc : ¬ D.Adj b c ∧ ¬ D.Adj c b) : False := by
  refine not_isKAntiTraceable_four_of_adj_le h4 hab hac had hbc hbd hcd
    (fun i j ↦ decide (i = 3 ∨ j = 3 ∨ i = j)) (by decide) fun i j hadj ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [fin4Pick] at hadj ⊢ <;>
    first | decide | exact absurd hadj hn_ab.1 | exact absurd hadj hn_ab.2 |
      exact absurd hadj hn_ac.1 | exact absurd hadj hn_ac.2 |
      exact absurd hadj hn_bc.1 | exact absurd hadj hn_bc.2

/-- In a `4`-AT oriented graph, if all arcs among `{a, b, c, d}` outside `{(a, d), (d, a)}` belong
to `{(a, b), (b, c), (c, a), (c, d), (d, b)}`, then `a` and `d` are adjacent. -/
theorem obser_one {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsub : ∀ x y, x ∈ ({a, b, c, d} : Set V) → y ∈ ({a, b, c, d} : Set V) → D.Adj x y →
      (x = a ∧ y = d) ∨ (x = d ∧ y = a) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨
        (x = c ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = b)) :
    D.Adj a d ∨ D.Adj d a := by
  by_contra hnad; rw [not_or] at hnad
  refine not_isKAntiTraceable_four_of_adj_le h4 hab hac had hbc hbd hcd
    (fun i j ↦ decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) (by decide) fun i j hadj ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [fin4Pick] at hadj ⊢ <;>
    first | decide | exact absurd hadj (hO.isLoopless.not_adj_self _) |
      exact absurd hadj hnad.1 | exact absurd hadj hnad.2 |
      (rcases hsub _ _ (by simp) (by simp) hadj with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 hab | exact absurd h1 hac | exact absurd h1 had |
          exact absurd h1 hbc | exact absurd h1 hbd | exact absurd h1 hcd |
          exact absurd h1.symm hab | exact absurd h1.symm hac | exact absurd h1.symm had |
          exact absurd h1.symm hbc | exact absurd h1.symm hbd | exact absurd h1.symm hcd |
          exact absurd h2 hac | exact absurd h2 hbd | exact absurd h2 hcd |
          exact absurd h2.symm hab | exact absurd h2.symm hac | exact absurd h2.symm hbc |
          exact absurd h2.symm hcd)

private lemma obser_two_pos {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htri : ∀ x y, x ∈ ({a, b, c} : Set V) → y ∈ ({a, b, c} : Set V) → D.Adj x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a))
    (hnad : ¬ D.Adj a d ∧ ¬ D.Adj d a) :
    (D.Adj b d ∧ D.Adj c d) ∨ (D.Adj d b ∧ D.Adj d c) := by
  by_contra hcon; rw [not_or, not_and_or, not_and_or] at hcon
  have hcheck (adj : Fin 4 → Fin 4 → Bool) (hdec : hasAtPath4 adj = false)
      (h01 : adj 0 1 = true) (h12 : adj 1 2 = true) (h20 : adj 2 0 = true)
      (h13 : D.Adj b d → adj 1 3 = true) (h23 : D.Adj c d → adj 2 3 = true)
      (h31 : D.Adj d b → adj 3 1 = true) (h32 : D.Adj d c → adj 3 2 = true) : False := by
    refine not_isKAntiTraceable_four_of_adj_le h4 hab hac had hbc hbd hcd adj hdec fun i j hadj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [fin4Pick] at hadj ⊢
    all_goals first | exact h01 | exact h12 | exact h20 |
      exact h13 hadj | exact h23 hadj | exact h31 hadj | exact h32 hadj |
      exact absurd hadj hnad.1 | exact absurd hadj hnad.2 |
      exact absurd hadj (hO.isLoopless.not_adj_self _) |
      (rcases htri _ _ (by simp) (by simp) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 hab | exact absurd h1 hac | exact absurd h1 hbc |
          exact absurd h1.symm hab | exact absurd h1.symm hac | exact absurd h1.symm hbc |
          exact absurd h2 hac | exact absurd h2.symm hab | exact absurd h2.symm hbc)
  rcases hcon.1 with hnbd | hncd <;> rcases hcon.2 with hndb | hndc
  · exact hcheck (fun i j ↦ decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) (by decide) rfl rfl rfl
      (fun h ↦ (hnbd h).elim) (fun _ ↦ rfl) (fun h ↦ (hndb h).elim) (fun _ ↦ rfl)
  · exact hcheck (fun i j ↦ decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) (by decide) rfl rfl rfl
      (fun h ↦ (hnbd h).elim) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ (hndc h).elim)
  · exact hcheck (fun i j ↦ decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) (by decide) rfl rfl rfl
      (fun _ ↦ rfl) (fun h ↦ (hncd h).elim) (fun h ↦ (hndb h).elim) (fun _ ↦ rfl)
  · exact hcheck (fun i j ↦ decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) (by decide) rfl rfl rfl
      (fun _ ↦ rfl) (fun h ↦ (hncd h).elim) (fun _ ↦ rfl) (fun h ↦ (hndc h).elim)

/-- In a `4`-AT oriented graph, if `D[{a, b, c}]` is a subdigraph of a directed triangle and `a`
is not adjacent to `d`, then `b` and `c` are both in-neighbors or both out-neighbors of `d`. -/
theorem obser_two {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htri :
      (∀ x y, x ∈ ({a, b, c} : Set V) → y ∈ ({a, b, c} : Set V) → D.Adj x y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a)) ∨
      (∀ x y, x ∈ ({a, b, c} : Set V) → y ∈ ({a, b, c} : Set V) → D.Adj x y →
        (x = b ∧ y = a) ∨ (x = c ∧ y = b) ∨ (x = a ∧ y = c)))
    (hnad : ¬ D.Adj a d ∧ ¬ D.Adj d a) :
    (D.Adj b d ∧ D.Adj c d) ∨ (D.Adj d b ∧ D.Adj d c) := by
  rcases htri with hpos | hneg
  · exact obser_two_pos hO h4 hab hac had hbc hbd hcd hpos hnad
  · have hposrev : ∀ x y, x ∈ ({a, b, c} : Set V) → y ∈ ({a, b, c} : Set V) → D.reverse.Adj x y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) := fun x y hx hy hxy ↦ by
      rcases hneg y x hy hx hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simpa [reverse_adj, or_comm] using obser_two_pos (isOriented_reverse_iff.mpr hO)
      ((isKAntiTraceable_reverse_iff D 4).mpr h4) hab hac had hbc hbd hcd hposrev ⟨hnad.2, hnad.1⟩

private lemma obser_three_pos_left {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsub : ∀ x y, x ∈ ({a, b, c, d} : Set V) → y ∈ ({a, b, c, d} : Set V) → D.Adj x y →
      (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨ (x = b ∧ y = d) ∨ (x = d ∧ y = b) ∨
      (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = a)) :
    D.Adj a c ∨ D.Adj c a := by
  by_contra hnac; rw [not_or] at hnac
  refine not_isKAntiTraceable_four_of_adj_le h4 hab hac had hbc hbd hcd
    (fun i j ↦ decide ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 0 ∧ j = 1) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0))) (by decide) fun i j hadj ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [fin4Pick] at hadj ⊢ <;>
    first | decide | exact absurd hadj (hO.isLoopless.not_adj_self _) |
      exact absurd hadj hnac.1 | exact absurd hadj hnac.2 |
      (rcases hsub _ _ (by simp) (by simp) hadj with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact absurd h1 hab | exact absurd h1 hac | exact absurd h1 had |
          exact absurd h1 hbc | exact absurd h1 hbd | exact absurd h1 hcd |
          exact absurd h1.symm hab | exact absurd h1.symm hac | exact absurd h1.symm had |
          exact absurd h1.symm hbc | exact absurd h1.symm hbd | exact absurd h1.symm hcd |
          exact absurd h2 hac | exact absurd h2 had | exact absurd h2 hbd |
          exact absurd h2.symm hab | exact absurd h2.symm hac |
          exact absurd h2.symm hbc | exact absurd h2.symm hbd | exact absurd h2.symm hcd)

/-- In a `4`-AT oriented graph, if all arcs among `{a, b, c, d}` outside
`{(a, c), (c, a), (b, d), (d, b)}` form a subdigraph of a directed `4`-cycle, then `a` is adjacent
to `c` and `b` is adjacent to `d`. -/
theorem obser_three {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hsub :
      (∀ x y, x ∈ ({a, b, c, d} : Set V) → y ∈ ({a, b, c, d} : Set V) → D.Adj x y →
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨ (x = b ∧ y = d) ∨ (x = d ∧ y = b) ∨
        (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = a)) ∨
      (∀ x y, x ∈ ({a, b, c, d} : Set V) → y ∈ ({a, b, c, d} : Set V) → D.Adj x y →
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨ (x = b ∧ y = d) ∨ (x = d ∧ y = b) ∨
        (x = b ∧ y = a) ∨ (x = a ∧ y = d) ∨ (x = d ∧ y = c) ∨ (x = c ∧ y = b))) :
    (D.Adj a c ∨ D.Adj c a) ∧ (D.Adj b d ∨ D.Adj d b) := by
  have hshift : ∀ {E : Digraph V}, E.IsOriented → E.IsKAntiTraceable 4 →
      (∀ x y, x ∈ ({a, b, c, d} : Set V) → y ∈ ({a, b, c, d} : Set V) → E.Adj x y →
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨ (x = b ∧ y = d) ∨ (x = d ∧ y = b) ∨
        (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = a)) →
      (E.Adj a c ∨ E.Adj c a) ∧ (E.Adj b d ∨ E.Adj d b) := fun hEO hE4 hpos ↦
    ⟨obser_three_pos_left hEO hE4 hab hac had hbc hbd hcd hpos,
      obser_three_pos_left hEO hE4 hbc hbd hab.symm hcd hac.symm had.symm fun x y hx hy hxy ↦ by
        have hx' : x ∈ ({a, b, c, d} : Set V) := by rcases hx with rfl | rfl | rfl | rfl <;> simp
        have hy' : y ∈ ({a, b, c, d} : Set V) := by rcases hy with rfl | rfl | rfl | rfl <;> simp
        rcases hpos x y hx' hy' hxy with h | h | h | h | h | h | h | h <;> simp [h]⟩
  rcases hsub with hpos | hneg
  · exact hshift hO h4 hpos
  · have hres := hshift (isOriented_reverse_iff.mpr hO)
        ((isKAntiTraceable_reverse_iff D 4).mpr h4) fun x y hx hy hxy ↦ by
      rcases hneg y x hy hx hxy with h | h | h | h | h | h | h | h <;> simp [h]
    simpa [reverse_adj, or_comm] using hres

/-! ### Section 3: Longest Anti-Directed Path Endpoint Observations -/

private lemma getElem_reverse_zero {V : Type*} {P : List V} (h : 0 < P.length) :
    P.reverse[0]'(by simpa using h) = P[P.length - 1]'(Nat.sub_lt h one_pos) := by
  simp only [List.getElem_reverse, show P.length - 1 - 0 = P.length - 1 by omega]

private lemma getElem_reverse_one {V : Type*} {P : List V} (h : 2 ≤ P.length) :
    P.reverse[1]'(by simp; omega) = P[P.length - 2]'(by omega) := by
  simp only [List.getElem_reverse, show P.length - 1 - 1 = P.length - 2 by omega]

private lemma obser2_head_not_both_out {V : Type*} {D : Digraph V} (hO : D.IsOriented)
    {P : List V} (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hlen : 2 ≤ P.length) {w : V} (hw : w ∉ P) :
    ¬ (D.Adj P[0] w ∧ D.Adj P[0] P[1]) := by
  rintro ⟨hw0, h01⟩
  rcases P with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hw0 h01
    obtain ⟨b, hb⟩ := hP.2.2; rw [isAlternatingDirs_cons_cons] at hb
    cases b
    · exact hO h01 hb.1
    · have hQ : D.IsAntiDirectedPath (w :: u :: v :: rest) :=
        ⟨by simp, List.nodup_cons.mpr ⟨hw, hP.nodup⟩, false,
          by simpa [isAlternatingDirs_cons_cons] using ⟨hw0, h01, hb.2⟩⟩
      have hle := hmax _ hQ; simp at hle

/-- For a longest anti-directed path `P` of length at least `2` in an oriented graph and
`w ∉ P`, neither `w` and `P[1]` lie in the same out- or in-neighborhood of `P[0]`, nor do `w` and
`P[P.length - 2]` lie in the same out- or in-neighborhood of `P[P.length - 1]`. -/
theorem obser2_endpoints_not_same_dir {V : Type*} {D : Digraph V} (hO : D.IsOriented)
    {P : List V} (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hlen : 2 ≤ P.length) {w : V} (hw : w ∉ P) :
    ¬ (D.Adj P[0] w ∧ D.Adj P[0] P[1]) ∧
    ¬ (D.Adj w P[0] ∧ D.Adj P[1] P[0]) ∧
    ¬ (D.Adj P[P.length - 1] w ∧ D.Adj P[P.length - 1] P[P.length - 2]) ∧
    ¬ (D.Adj w P[P.length - 1] ∧ D.Adj P[P.length - 2] P[P.length - 1]) := by
  have hOrev := isOriented_reverse_iff.mpr hO
  have hPrev := (isAntiDirectedPath_reverse_digraph_iff D P).mpr hP
  have hmaxrev : ∀ Q, D.reverse.IsAntiDirectedPath Q → Q.length ≤ P.length := fun Q hQ ↦
    hmax Q ((isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ)
  have h3 := obser2_head_not_both_out hO hP.reverse_list
    (fun Q hQ ↦ by rw [List.length_reverse]; exact hmax Q hQ) (by simpa using hlen)
    (by simpa using hw)
  have h4 := obser2_head_not_both_out hOrev
    ((isAntiDirectedPath_reverse_digraph_iff D P.reverse).mpr hP.reverse_list)
    (fun Q hQ ↦ by rw [List.length_reverse]; exact hmaxrev Q hQ) (by simpa using hlen)
    (by simpa using hw)
  rw [getElem_reverse_zero (by omega), getElem_reverse_one hlen] at h3 h4
  exact ⟨obser2_head_not_both_out hO hP hmax hlen hw,
    obser2_head_not_both_out hOrev hPrev hmaxrev hlen hw, h3, h4⟩

private lemma obser2_head_triangle_true {V : Type*} {D : Digraph V} (hO : D.IsOriented)
    {P : List V} (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hlen : 2 ≤ P.length) {w : V} (hw : w ∉ P)
    (h01 : D.Adj P[0] P[1]) (hadj : D.Adj w P[0] ∨ D.Adj P[0] w) :
    ∀ x y, x ∈ ({P[0], P[1], w} : Set V) → y ∈ ({P[0], P[1], w} : Set V) → D.Adj x y →
      (x = P[0] ∧ y = P[1]) ∨ (x = P[1] ∧ y = w) ∨ (x = w ∧ y = P[0]) := by
  have hn0w : ¬ D.Adj P[0] w := fun h ↦
    (obser2_endpoints_not_same_dir hO hP hmax hlen hw).1 ⟨h, h01⟩
  have hw0 : D.Adj w P[0] := hadj.resolve_right hn0w
  have hnw1 : ¬ D.Adj w P[1] := fun hw1 ↦ by
    rcases P with _ | ⟨u, _ | ⟨v, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01 hw0 hw1
      obtain ⟨b, hb⟩ := hP.2.2; rw [isAlternatingDirs_cons_cons] at hb
      cases b
      · exact hO h01 hb.1
      · have hnd : (u :: w :: v :: rest).Nodup := by
          have hndP := hP.nodup
          simp only [List.nodup_cons, List.mem_cons, not_or] at hndP hw ⊢
          exact ⟨⟨Ne.symm hw.1, hndP.1⟩, ⟨hw.2.1, hw.2.2⟩, hndP.2⟩
        have hle := hmax _ ⟨by simp, hnd, false,
          by simpa [isAlternatingDirs_cons_cons] using ⟨hw0, hw1, hb.2⟩⟩
        simp at hle
  have hn10 : ¬ D.Adj P[1] P[0] := hO h01
  intro x y hx hy hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hO.isLoopless.not_adj_self _ hxy).elim | exact .inl ⟨rfl, rfl⟩ |
      exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩) |
      exact (hn0w hxy).elim | exact (hn10 hxy).elim | exact (hnw1 hxy).elim

/-- For a longest anti-directed path `P` of length at least `2` in an oriented graph `D`, if
`w ∉ P` is adjacent to `P[0]`, then `D[{P[0], P[1], w}]` is a subdigraph of a directed triangle. -/
theorem obser2_head_triangle {V : Type*} {D : Digraph V} (hO : D.IsOriented)
    {P : List V} (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hlen : 2 ≤ P.length) {w : V} (hw : w ∉ P)
    (hadj : D.Adj w P[0] ∨ D.Adj P[0] w) :
    (∀ x y, x ∈ ({P[0], P[1], w} : Set V) → y ∈ ({P[0], P[1], w} : Set V) → D.Adj x y →
      (x = P[0] ∧ y = P[1]) ∨ (x = P[1] ∧ y = w) ∨ (x = w ∧ y = P[0])) ∨
    (∀ x y, x ∈ ({P[0], P[1], w} : Set V) → y ∈ ({P[0], P[1], w} : Set V) → D.Adj x y →
      (x = P[1] ∧ y = P[0]) ∨ (x = w ∧ y = P[1]) ∨ (x = P[0] ∧ y = w)) := by
  obtain ⟨b, hb⟩ := hP.2.2
  have hstep := (isAlternatingDirs_iff_forall_getElem.mp hb) 0 (by omega)
  cases b
  · have htri := obser2_head_triangle_true (isOriented_reverse_iff.mpr hO)
      ((isAntiDirectedPath_reverse_digraph_iff D P).mpr hP)
      (fun Q hQ ↦ hmax Q ((isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ)) hlen hw
      (by simpa using hstep) (by simpa [reverse_adj, or_comm] using hadj)
    right; intro x y hx hy hxy
    rcases htri y x hy hx hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · exact .inl (obser2_head_triangle_true hO hP hmax hlen hw (by simpa using hstep) hadj)

/-- For a longest anti-directed path `P` of length at least `2` in an oriented graph `D`, if
`w ∉ P` is adjacent to `P[P.length - 1]`, then `D[{P[P.length - 1], P[P.length - 2], w}]` is a
subdigraph of a directed triangle. -/
theorem obser2_last_triangle {V : Type*} {D : Digraph V} (hO : D.IsOriented)
    {P : List V} (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hlen : 2 ≤ P.length) {w : V} (hw : w ∉ P)
    (hadj : D.Adj w P[P.length - 1] ∨ D.Adj P[P.length - 1] w) :
    (∀ x y, x ∈ ({P[P.length - 1], P[P.length - 2], w} : Set V) →
        y ∈ ({P[P.length - 1], P[P.length - 2], w} : Set V) → D.Adj x y →
      (x = P[P.length - 1] ∧ y = P[P.length - 2]) ∨
        (x = P[P.length - 2] ∧ y = w) ∨ (x = w ∧ y = P[P.length - 1])) ∨
    (∀ x y, x ∈ ({P[P.length - 1], P[P.length - 2], w} : Set V) →
        y ∈ ({P[P.length - 1], P[P.length - 2], w} : Set V) → D.Adj x y →
      (x = P[P.length - 2] ∧ y = P[P.length - 1]) ∨
        (x = w ∧ y = P[P.length - 2]) ∨ (x = P[P.length - 1] ∧ y = w)) := by
  have hrev0 := getElem_reverse_zero (P := P) (by omega)
  have hrev1 := getElem_reverse_one hlen
  have htri := obser2_head_triangle hO hP.reverse_list
    (fun Q hQ ↦ by rw [List.length_reverse]; exact hmax Q hQ) (by simpa using hlen)
    (by simpa using hw) (by rwa [hrev0])
  rwa [hrev0, hrev1] at htri

/-! ### Section 4: Endpoint Adjacency and Even Length of Longest AT Paths -/

/-- Every longest anti-directed path in a `4`-AT digraph has at least `4` vertices. -/
theorem four_le_length_longest_antiDirectedPath {V : Type*} [Fintype V] {D : Digraph V}
    (h4 : D.IsKAntiTraceable 4) {P : List V}
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) : 4 ≤ P.length := by
  classical
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using h4.1)
  obtain ⟨Q₀, hQ₀, hlen⟩ :=
    hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp (h4.2 S hS)
  have hle := hmax (Q₀.map Subtype.val) hQ₀.induce_map
  rw [List.length_map, hlen] at hle; simpa [hS] using hle

private lemma exists_notMem_of_length_lt_card {V : Type*} [Fintype V] {P : List V}
    (hnd : P.Nodup) (hlt : P.length < Fintype.card V) : ∃ w : V, w ∉ P := by
  classical
  by_contra hall; push Not at hall
  have hle := card_le_card (fun x _ ↦ List.mem_toFinset.mpr (hall x) : (univ : Finset V) ⊆ _)
  rw [card_univ, List.toFinset_card_of_nodup hnd] at hle; omega

private lemma head_notMem_drop {V : Type*} {P : List V} (hnd : P.Nodup) (h : 0 < P.length) :
    P[0] ∉ P.drop 1 := by
  rcases P with _ | ⟨u, tl⟩
  · simp at h
  · exact (List.nodup_cons.mp hnd).1

private lemma notMem_take_drop {V : Type*} {P : List V} (hnd : P.Nodup) {k a b : ℕ}
    (hk : k < P.length) (hlo : k < a ∨ a + b ≤ k) : P[k] ∉ (P.drop a).take b := fun hm ↦ by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
  simp only [List.getElem_take, List.getElem_drop,
    List.length_take, List.length_drop] at hi heq
  have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega

private lemma isAlternatingDirs_cons_getElem {V : Type*} {D : Digraph V} {b : Bool}
    {x : V} {L : List V} (hL : L ≠ []) (hL_alt : D.IsAlternatingDirs (!b) L)
    (hx : if b then D.Adj x (L[0]'(List.length_pos_iff.mpr hL))
      else D.Adj (L[0]'(List.length_pos_iff.mpr hL)) x) :
    D.IsAlternatingDirs b (x :: L) := by
  rcases L with _ | ⟨y, ys⟩
  · exact (hL rfl).elim
  · rw [isAlternatingDirs_cons_cons]; exact ⟨hx, hL_alt⟩

private lemma isAlternatingDirs_append_adj {V : Type*} {D : Digraph V} {b : Bool}
    {M : List V} {z : V} (hM_ne : M ≠ []) (hM : D.IsAlternatingDirs b M)
    (hz : if (b ^^ decide ((M.length - 1) % 2 = 1)) then
        D.Adj (M[M.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hM_ne) one_pos)) z
      else
        D.Adj z (M[M.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hM_ne) one_pos))) :
    D.IsAlternatingDirs b (M ++ [z]) := by
  have hsplit := List.dropLast_append_getLast hM_ne
  set x := M.getLast hM_ne
  have hx : x = M[M.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hM_ne) one_pos) :=
    List.getLast_eq_getElem hM_ne
  have hM' : D.IsAlternatingDirs b (M.dropLast ++ [x]) := by rw [hsplit]; exact hM
  by_cases hne : M.dropLast = []
  · have hlen1 : M.length = 1 := by
      have := congrArg List.length hne
      rw [List.length_dropLast, List.length_nil] at this
      have := List.length_pos_iff.mpr hM_ne; omega
    have hMeq : M = [x] := by simpa [hne] using hsplit.symm
    rw [hMeq, List.singleton_append]; rw [← hx, hlen1] at hz
    simpa [isAlternatingDirs_cons_cons] using hz
  · have h2 : D.IsAlternatingDirs (b ^^ decide (M.dropLast.length % 2 = 1)) [x, z] := by
      rw [isAlternatingDirs_cons_cons, isAlternatingDirs_singleton, and_true,
        List.length_dropLast, hx]
      exact hz
    have happ := hM'.append hne h2 rfl
    rwa [← List.singleton_append, ← List.append_assoc, hsplit] at happ

private lemma alt_head_adj {V : Type*} {D : Digraph V} {P : List V} (h : 2 ≤ P.length)
    (hdir : D.IsAlternatingDirs true P) : D.Adj P[0] P[1] := by
  simpa using (isAlternatingDirs_iff_forall_getElem.mp hdir) 0 (by omega)

private lemma alt_last_adj_odd {V : Type*} {D : Digraph V} {P : List V} (h : 2 ≤ P.length)
    (hdir : D.IsAlternatingDirs true P) (ho : P.length % 2 = 1) :
    D.Adj P[P.length - 1] P[P.length - 2] := by
  have hs := (isAlternatingDirs_iff_forall_getElem.mp hdir) (P.length - 2) (by omega)
  have hp : (P.length - 2) % 2 = 1 := by omega
  have hs' : D.Adj P[P.length - 2 + 1] P[P.length - 2] := by simpa [hp] using hs
  convert hs' using 2; omega

private lemma alt_last_adj_even {V : Type*} {D : Digraph V} {P : List V} (h : 2 ≤ P.length)
    (hdir : D.IsAlternatingDirs true P) (he : P.length % 2 = 0) :
    D.Adj P[P.length - 2] P[P.length - 1] := by
  have hs := (isAlternatingDirs_iff_forall_getElem.mp hdir) (P.length - 2) (by omega)
  have hp : (P.length - 2) % 2 = 0 := by omega
  have hs' : D.Adj P[P.length - 2] P[P.length - 2 + 1] := by simpa [hp] using hs
  convert hs' using 2; omega

private lemma endpoints_adj_dir_head {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {P : List V}
    (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (h4P : 4 ≤ P.length) {w : V} (hw : w ∉ P) (hdir : D.IsAlternatingDirs true P)
    (hw0 : D.Adj w P[0] ∨ D.Adj P[0] w) :
    D.Adj P[0] P[P.length - 1] ∨ D.Adj P[P.length - 1] P[0] := by
  by_contra hcon; rw [not_or] at hcon
  let s := P.length; let v₁ := P[0]; let v₂ := P[1]; let vs1 := P[s - 2]; let vs := P[s - 1]
  have hv12 : v₁ ≠ v₂ := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hv1s1 : v₁ ≠ vs1 := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hv1s : v₁ ≠ vs := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hv2s1 : v₂ ≠ vs1 := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hv2s : v₂ ≠ vs := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hvs1s : vs1 ≠ vs := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hw1 : w ≠ v₁ := fun h ↦ hw (h ▸ List.getElem_mem _)
  have hw2 : w ≠ v₂ := fun h ↦ hw (h ▸ List.getElem_mem _)
  have hws1 : w ≠ vs1 := fun h ↦ hw (h ▸ List.getElem_mem _)
  have hws : w ≠ vs := fun h ↦ hw (h ▸ List.getElem_mem _)
  have h12 : D.Adj v₁ v₂ := alt_head_adj (by omega) hdir
  have htri1 : ∀ x y, x ∈ ({v₁, v₂, w} : Set V) → y ∈ ({v₁, v₂, w} : Set V) → D.Adj x y →
      (x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = w) ∨ (x = w ∧ y = v₁) := by
    rcases obser2_head_triangle hO hP hmax (by omega) hw hw0 with h | h
    · exact h
    · exfalso; rcases h v₁ v₂ (by simp [v₁]) (by simp [v₂]) h12 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, he⟩
      · exact hv12 he
      · exact hw1 he.symm
      · exact hw2 he.symm
  have hw0_adj : D.Adj w v₁ :=
    hw0.resolve_right fun h ↦ (obser2_endpoints_not_same_dir hO hP hmax (by omega) hw).1 ⟨h, h12⟩
  rcases obser_two hO h4 hv12 hw1.symm hv1s hw2.symm hv2s hws (.inl htri1) ⟨hcon.1, hcon.2⟩ with
      ⟨h2s, hws_adj⟩ | ⟨hs2, hsw⟩
  · have htri2 : ∀ x y, x ∈ ({vs, vs1, w} : Set V) → y ∈ ({vs, vs1, w} : Set V) → D.Adj x y →
        (x = vs ∧ y = vs1) ∨ (x = vs1 ∧ y = w) ∨ (x = w ∧ y = vs) := by
      rcases obser2_last_triangle hO hP hmax (by omega) hw (.inl hws_adj) with h | h
      · exact h
      · exfalso
        rcases h w vs (by simp) (by simp [vs, s]) hws_adj with ⟨he, _⟩ | ⟨_, he⟩ | ⟨he, _⟩
        · exact hws1 he
        · exact hvs1s he.symm
        · exact hws he
    have hs1_1 : D.Adj vs1 v₁ := by
      rcases obser_two hO h4 hvs1s.symm hws.symm hv1s.symm hws1.symm hv1s1.symm hw1
          (.inl htri2) ⟨hcon.2, hcon.1⟩ with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact (hO hw0_adj h).elim
    have hss1 : D.Adj vs vs1 := by
      rcases Nat.mod_two_eq_zero_or_one s with hs_ev | hs_od
      · exfalso
        rcases htri2 vs1 vs (by simp [vs1, s]) (by simp [vs, s])
            (alt_last_adj_even (by omega) hdir hs_ev) with ⟨he, _⟩ | ⟨_, he⟩ | ⟨he, _⟩
        · exact hvs1s he
        · exact hws he.symm
        · exact hws1 he.symm
      · exact alt_last_adj_odd (by omega) hdir hs_od
    have hobs3 := obser_three hO h4 hv12 hv1s hv1s1 hv2s hv2s1 hvs1s.symm
      (.inl fun x y hx hy hxy ↦ by
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
            exact (hO h12 hxy).elim | exact (hO h2s hxy).elim |
            exact (hO hss1 hxy).elim | exact (hO hs1_1 hxy).elim)
    rcases hobs3.1 with h | h <;> first | exact hcon.1 h | exact hcon.2 h
  · have htri2 : ∀ x y, x ∈ ({vs, vs1, w} : Set V) → y ∈ ({vs, vs1, w} : Set V) → D.Adj x y →
        (x = vs1 ∧ y = vs) ∨ (x = w ∧ y = vs1) ∨ (x = vs ∧ y = w) := by
      rcases obser2_last_triangle hO hP hmax (by omega) hw (.inr hsw) with h | h
      · exfalso
        rcases h vs w (by simp [vs, s]) (by simp) hsw with ⟨_, he⟩ | ⟨he, _⟩ | ⟨he, _⟩
        · exact hws1 he
        · exact hvs1s he.symm
        · exact hws he.symm
      · exact h
    have hs1_1 : D.Adj vs1 v₁ := by
      rcases obser_two hO h4 hvs1s.symm hws.symm hv1s.symm hws1.symm hv1s1.symm hw1
          (.inr htri2) ⟨hcon.2, hcon.1⟩ with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact (hO hw0_adj h).elim
    have hs_even : (s - 2) % 2 = 0 := by
      by_contra hodd
      rcases htri2 vs vs1 (by simp [vs, s]) (by simp [vs1, s])
          (alt_last_adj_odd (by omega) hdir (by omega)) with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, he⟩
      · exact hvs1s he.symm
      · exact hws he.symm
      · exact hws1 he.symm
    let M : List V := (P.drop 1).take (s - 2)
    have hM_len : M.length = s - 2 := by simp only [M, List.length_take, List.length_drop]; omega
    have hMrev_ne : M.reverse ≠ [] := by
      rw [← List.length_pos_iff, List.length_reverse, hM_len]; omega
    have hMrev_alt : D.IsAlternatingDirs true M.reverse := by
      have hr : D.IsAlternatingDirs ((true ^^ decide (1 % 2 = 1)) ^^ decide (M.length % 2 = 0))
          M.reverse := ((hdir.drop 1).take (s - 2)).reverse_list
      simpa [hM_len, hs_even] using hr
    have hMrev_last : M.reverse[M.reverse.length - 1]'(Nat.sub_lt
        (List.length_pos_iff.mpr hMrev_ne) one_pos) = v₂ := by
      rw [List.getElem_reverse]
      simp only [List.length_reverse, hM_len, M, List.getElem_take, List.getElem_drop, v₂]
      congr 1; omega
    have hMrev_app : D.IsAlternatingDirs true (M.reverse ++ [vs]) := by
      refine isAlternatingDirs_append_adj hMrev_ne hMrev_alt ?_
      have hodd : (M.reverse.length - 1) % 2 = 1 := by rw [List.length_reverse, hM_len]; omega
      simp only [hodd, decide_true, Bool.xor_true, hMrev_last]; exact hs2
    have hMrev_head : (M.reverse ++ [vs])[0]'(by simp) = vs1 := by
      rw [List.getElem_append_left (by rw [List.length_reverse, hM_len]; omega),
        List.getElem_reverse]
      simp only [hM_len, M, List.getElem_take, List.getElem_drop, vs1]; congr 1; omega
    have hQ_alt : D.IsAlternatingDirs true (w :: v₁ :: (M.reverse ++ [vs])) :=
      isAlternatingDirs_cons_getElem (by simp)
        (isAlternatingDirs_cons_getElem (by simp) (by simpa using hMrev_app)
          (by simpa [hMrev_head] using hs1_1)) (by simpa using hw0_adj)
    have hv1_not_M : v₁ ∉ M :=
      fun hm ↦ head_notMem_drop hP.nodup (by omega) (List.mem_of_mem_take hm)
    have hvs_not_M : vs ∉ M := notMem_take_drop hP.nodup (by omega) (.inr (by omega))
    have hL_nd : (M.reverse ++ [vs]).Nodup := List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr hP.nodup.drop.take, List.nodup_singleton vs, fun x h1 y h2 heq ↦ by
        simp only [List.mem_singleton] at h2; subst h2; subst heq
        exact hvs_not_M (List.mem_reverse.mp h1)⟩
    have hQ_nd : (w :: v₁ :: (M.reverse ++ [vs])).Nodup := List.nodup_cons.mpr ⟨fun h ↦ by
      simp only [List.mem_cons, List.mem_append, List.mem_reverse,
        List.not_mem_nil, or_false] at h
      rcases h with rfl | hM | rfl
      · exact hw1 rfl
      · exact hw (List.mem_of_mem_drop (List.mem_of_mem_take hM))
      · exact hws rfl, List.nodup_cons.mpr ⟨by simp [hv1_not_M, hv1s], hL_nd⟩⟩
    have hle := hmax _ ⟨by simp, hQ_nd, true, hQ_alt⟩
    simp only [List.length_cons, List.length_append, List.length_reverse, hM_len] at hle; omega

/-- In a `4`-AT oriented graph, if a longest anti-directed path `P` is not spanning
(`P.length < Fintype.card V`), then `4 ≤ P.length` and the two endpoints `P[0]` and
`P[P.length - 1]` are adjacent. -/
theorem longest_antiDirectedPath_endpoints_adj {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {P : List V}
    (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hlt : P.length < Fintype.card V) :
    4 ≤ P.length ∧
      (D.Adj (P[0]'hP.length_pos) (P[P.length - 1]'(Nat.sub_lt hP.length_pos one_pos)) ∨
        D.Adj (P[P.length - 1]'(Nat.sub_lt hP.length_pos one_pos)) (P[0]'hP.length_pos)) := by
  have h4P : 4 ≤ P.length := four_le_length_longest_antiDirectedPath h4 hmax
  refine ⟨h4P, ?_⟩
  obtain ⟨w, hw⟩ := exists_notMem_of_length_lt_card hP.nodup hlt
  by_contra hcon; rw [not_or] at hcon
  have hw0_or_ws : (D.Adj w P[0] ∨ D.Adj P[0] w) ∨
      (D.Adj w P[P.length - 1] ∨ D.Adj P[P.length - 1] w) := by
    by_contra hnw; rw [not_or] at hnw
    have hw0_ne : w ≠ P[0] := fun h ↦ hw (h ▸ List.getElem_mem _)
    have hws_ne : w ≠ P[P.length - 1] := fun h ↦ hw (h ▸ List.getElem_mem _)
    have hw1_ne : w ≠ P[1] := fun h ↦ hw (h ▸ List.getElem_mem _)
    have h0s_ne : P[0] ≠ P[P.length - 1] :=
      (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
    have h01_ne : P[0] ≠ P[1] := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
    have h1s_ne : P[1] ≠ P[P.length - 1] :=
      (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
    exact not_all_three_pairwise_nonadj_of_isKAntiTraceable_four h4 hw0_ne hws_ne hw1_ne
      h0s_ne h01_ne h1s_ne.symm (not_or.mp hnw.1) (not_or.mp hnw.2) hcon
  have hhead : ∀ {E : Digraph V} {Q : List V}, E.IsOriented → E.IsKAntiTraceable 4 →
      E.IsAntiDirectedPath Q → (∀ R, E.IsAntiDirectedPath R → R.length ≤ Q.length) →
      4 ≤ Q.length → (hQ0 : 0 < Q.length) → (hQs : Q.length - 1 < Q.length) →
      w ∉ Q → (E.Adj w (Q[0]'hQ0) ∨ E.Adj (Q[0]'hQ0) w) →
      E.Adj (Q[0]'hQ0) (Q[Q.length - 1]'hQs) ∨ E.Adj (Q[Q.length - 1]'hQs) (Q[0]'hQ0) := by
    intro E Q hEO hE4 hEQ hEQmax hE4Q _ _ hwQ hEw
    obtain ⟨b, hb⟩ := hEQ.2.2
    cases b
    · have hres := endpoints_adj_dir_head (isOriented_reverse_iff.mpr hEO)
        ((isKAntiTraceable_reverse_iff E 4).mpr hE4)
        ((isAntiDirectedPath_reverse_digraph_iff E Q).mpr hEQ)
        (fun R hR ↦ hEQmax R ((isAntiDirectedPath_reverse_digraph_iff E R).mp hR))
        hE4Q hwQ ((isAlternatingDirs_reverse_digraph E true Q).mpr (by simpa using hb))
        (by simpa [reverse_adj, or_comm] using hEw)
      simpa [reverse_adj, or_comm] using hres
    · exact endpoints_adj_dir_head hEO hE4 hEQ hEQmax hE4Q hwQ hb hEw
  rcases hw0_or_ws with hw0 | hws
  · exact absurd (hhead hO h4 hP hmax h4P hP.length_pos (Nat.sub_lt hP.length_pos one_pos) hw hw0)
      (not_or.mpr hcon)
  · have hres := hhead hO h4 hP.reverse_list
      (fun R hR ↦ by rw [List.length_reverse]; exact hmax R hR)
      (by simpa using h4P) (by simp; omega) (by simp; omega) (by simpa using hw)
      (by simpa [List.getElem_reverse] using hws)
    rw [getElem_reverse_zero (by omega), List.getElem_reverse] at hres
    simp only [List.length_reverse, Nat.sub_self] at hres
    exact absurd hres (not_or.mpr ⟨hcon.2, hcon.1⟩)

private lemma even_length_dir_head {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {P : List V}
    (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (h4P : 4 ≤ P.length) (hodd : P.length % 2 = 1) {w : V} (hw : w ∉ P)
    (hdir : D.IsAlternatingDirs true P) (hs1 : D.Adj P[P.length - 1] P[0]) : False := by
  let s := P.length; let v₁ := P[0]; let v₂ := P[1]; let vs1 := P[s - 2]; let vs := P[s - 1]
  have hs5 : 5 ≤ s := by omega
  have hv12 : v₁ ≠ v₂ := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hv1s : v₁ ≠ vs := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hv2s : v₂ ≠ vs := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hw1 : w ≠ v₁ := fun h ↦ hw (h ▸ List.getElem_mem _)
  have hw2 : w ≠ v₂ := fun h ↦ hw (h ▸ List.getElem_mem _)
  have hws : w ≠ vs := fun h ↦ hw (h ▸ List.getElem_mem _)
  have h12 : D.Adj v₁ v₂ := alt_head_adj (by omega) hdir
  have hss1 : D.Adj vs vs1 := alt_last_adj_odd (by omega) hdir hodd
  have hobs2 := obser2_endpoints_not_same_dir hO hP hmax (by omega) hw
  have hn0w : ¬ D.Adj v₁ w := fun h ↦ hobs2.1 ⟨h, h12⟩
  have hnsw : ¬ D.Adj vs w := fun h ↦ hobs2.2.2.1 ⟨h, hss1⟩
  let M : List V := P.drop 1
  have hM_len : M.length = s - 1 := List.length_drop
  have hM_alt : D.IsAlternatingDirs false M := hdir.drop 1
  have hv1_not_M : v₁ ∉ M := head_notMem_drop hP.nodup (by omega)
  have hnw0 : ¬ D.Adj w v₁ := fun hw0 ↦ by
    have hMrev_alt : D.IsAlternatingDirs true M.reverse := by
      have heven : M.length % 2 = 0 := by omega
      simpa [heven] using hM_alt.reverse_list
    have hMrev_ne : M.reverse ≠ [] := by
      rw [← List.length_pos_iff, List.length_reverse, hM_len]; omega
    have hMrev_head : M.reverse[0]'(List.length_pos_iff.mpr hMrev_ne) = vs := by
      rw [List.getElem_reverse]; simp only [hM_len, M, List.getElem_drop, vs]; congr 1; omega
    have hQ_alt : D.IsAlternatingDirs true (w :: v₁ :: M.reverse) :=
      isAlternatingDirs_cons_getElem (by simp)
        (isAlternatingDirs_cons_getElem hMrev_ne (by simpa using hMrev_alt)
          (by simpa [hMrev_head] using hs1)) (by simpa using hw0)
    have hQ_nd : (w :: v₁ :: M.reverse).Nodup := List.nodup_cons.mpr ⟨fun h ↦ by
      simp only [List.mem_cons, List.mem_reverse] at h
      rcases h with rfl | hM
      · exact hw1 rfl
      · exact hw (List.mem_of_mem_drop hM),
      List.nodup_cons.mpr ⟨by simpa using hv1_not_M, List.nodup_reverse.mpr hP.nodup.drop⟩⟩
    have hle := hmax _ ⟨by simp, hQ_nd, true, hQ_alt⟩
    simp only [List.length_cons, List.length_reverse, hM_len] at hle; omega
  have hw2_adj : D.Adj w v₂ := by
    by_contra hnw2
    have hobs3 := obser_three hO h4 hv1s.symm hv2s.symm hws.symm hv12 hw1.symm hw2.symm
      (.inl fun x y hx hy hxy ↦ by
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
            exact (hnsw hxy).elim | exact (hO hs1 hxy).elim |
            exact (hO h12 hxy).elim | exact (hnw2 hxy).elim)
    rcases hobs3.2 with h | h <;> first | exact hn0w h | exact hnw0 h
  have hM_ne : M ≠ [] := by rw [← List.length_pos_iff, hM_len]; omega
  have hM_last : M[M.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hM_ne) one_pos) = vs := by
    simp only [M, List.getElem_drop, hM_len, vs]; congr 1; omega
  have hM_app : D.IsAlternatingDirs false (M ++ [v₁]) := by
    refine isAlternatingDirs_append_adj hM_ne hM_alt ?_
    have hpar : (M.length - 1) % 2 = 1 := by omega
    simpa [hpar, hM_last] using hs1
  have hM_head : (M ++ [v₁])[0]'(by simp) = v₂ := by
    rw [List.getElem_append_left (by rw [hM_len]; omega)]; simp [M, v₂]
  have hQ_alt : D.IsAlternatingDirs true (w :: (M ++ [v₁])) :=
    isAlternatingDirs_cons_getElem (by simp) (by simpa using hM_app)
      (by simpa [hM_head] using hw2_adj)
  have hQ_nd : (w :: (M ++ [v₁])).Nodup := List.nodup_cons.mpr ⟨fun h ↦ by
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with hM | rfl
    · exact hw (List.mem_of_mem_drop hM)
    · exact hw1 rfl,
    List.nodup_append.mpr ⟨hP.nodup.drop, List.nodup_singleton v₁, fun x h1 y h2 heq ↦ by
      simp only [List.mem_singleton] at h2; subst h2; subst heq; exact hv1_not_M h1⟩⟩
  have hle := hmax _ ⟨by simp, hQ_nd, true, hQ_alt⟩
  simp only [List.length_cons, List.length_append, hM_len] at hle; omega

/-- In a `4`-AT oriented graph, every non-spanning longest anti-directed path has even length. -/
theorem longest_antiDirectedPath_even_length {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {P : List V}
    (hP : D.IsAntiDirectedPath P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hlt : P.length < Fintype.card V) : Even P.length := by
  by_contra hne
  have hodd : P.length % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hne (Nat.even_iff.mpr h)
  obtain ⟨h4P, hadj⟩ := longest_antiDirectedPath_endpoints_adj hO h4 hP hmax hlt
  obtain ⟨w, hw⟩ := exists_notMem_of_length_lt_card hP.nodup hlt
  have hmain : ∀ {E : Digraph V}, E.IsOriented → E.IsKAntiTraceable 4 →
      (∀ R, E.IsAntiDirectedPath R → R.length ≤ P.length) → E.IsAlternatingDirs true P →
      (E.Adj (P[0]'hP.length_pos) (P[P.length - 1]'(Nat.sub_lt hP.length_pos one_pos)) ∨
        E.Adj (P[P.length - 1]'(Nat.sub_lt hP.length_pos one_pos)) (P[0]'hP.length_pos)) →
      False := by
    intro E hEO hE4 hEmax hdir he
    have hEP : E.IsAntiDirectedPath P := ⟨hP.ne_nil, hP.nodup, true, hdir⟩
    rcases he with h0s | hs0
    · have hb_revL : E.IsAlternatingDirs true P.reverse := by
        have heq : decide (P.length % 2 = 0) = false := by simp [hodd]
        simpa [heq] using hdir.reverse_list
      exact even_length_dir_head hEO hE4 hEP.reverse_list
        (fun Q hQ ↦ by rw [List.length_reverse]; exact hEmax Q hQ)
        (by simpa using h4P) (by simpa using hodd) (by simpa using hw) hb_revL
        (by simpa [List.getElem_reverse] using h0s)
    · exact even_length_dir_head hEO hE4 hEP hEmax h4P hodd hw hdir hs0
  obtain ⟨b, hb⟩ := hP.2.2
  cases b
  · exact hmain (isOriented_reverse_iff.mpr hO) ((isKAntiTraceable_reverse_iff D 4).mpr h4)
      (fun Q hQ ↦ hmax Q ((isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ))
      ((isAlternatingDirs_reverse_digraph D true P).mpr (by simpa using hb))
      (by simpa [reverse_adj, or_comm] using hadj)
  · exact hmain hO h4 hmax hb hadj

/-! ### Section 5: Inductive Reduction to `2k`-Anti-Traceability -/

private lemma four_at_even_extension_contradiction {W : Type*} [Fintype W] {DS : Digraph W}
    (hDS_O : DS.IsOriented) (hDS_4 : DS.IsKAntiTraceable 4) {k : ℕ} (hk : 2 ≤ k)
    {P : List W} (hP : DS.IsAntiDirectedPath P) (hP_len : P.length = 2 * k)
    (hP_max : ∀ Q : List W, DS.IsAntiDirectedPath Q → Q.length ≤ P.length)
    (hdir : DS.IsAlternatingDirs true P) {u v : W} (huv : u ≠ v)
    (hnuv : ¬ DS.Adj u v ∧ ¬ DS.Adj v u) (huP : u ∉ P) (hvP : v ∉ P) : False := by
  let x := P[P.length - 2]'(by omega); let y := P[P.length - 1]'(by omega)
  have hxy_ne : x ≠ y := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hux_ne : u ≠ x := fun h ↦ huP (h ▸ List.getElem_mem _)
  have huy_ne : u ≠ y := fun h ↦ huP (h ▸ List.getElem_mem _)
  have hvx_ne : v ≠ x := fun h ↦ hvP (h ▸ List.getElem_mem _)
  have hvy_ne : v ≠ y := fun h ↦ hvP (h ▸ List.getElem_mem _)
  have hxy : DS.Adj x y := alt_last_adj_even (by omega) hdir (by omega)
  have huy_or_vy : (DS.Adj u y ∨ DS.Adj y u) ∨ (DS.Adj v y ∨ DS.Adj y v) := by
    by_contra hcon; rw [not_or] at hcon
    exact not_all_three_pairwise_nonadj_of_isKAntiTraceable_four hDS_4 huv huy_ne hux_ne
      hvy_ne hvx_ne hxy_ne.symm hnuv (not_or.mp hcon.1) (not_or.mp hcon.2)
  have hstep : ∀ (a b : W), a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      a ∉ P → b ∉ P → (¬ DS.Adj a b ∧ ¬ DS.Adj b a) → (DS.Adj b y ∨ DS.Adj y b) → False := by
    intro a b hab hax hay hbx hby haP hbP hnab hby_adj
    have htri : ∀ p q, p ∈ ({b, x, y} : Set W) → q ∈ ({b, x, y} : Set W) → DS.Adj p q →
        (p = b ∧ q = x) ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = b) := by
      rcases obser2_last_triangle hDS_O hP hP_max (by omega) hbP hby_adj with h | h
      · exfalso
        rcases h x y (by simp [x]) (by simp [y]) hxy with ⟨heq, _⟩ | ⟨_, heq⟩ | ⟨heq, _⟩ <;>
          first | exact hxy_ne heq | exact hby heq.symm | exact hbx heq.symm
      · intro p q hp hq hpq
        have hp' : p ∈ ({y, x, b} : Set W) := by rcases hp with rfl | rfl | rfl <;> simp
        have hq' : q ∈ ({y, x, b} : Set W) := by rcases hq with rfl | rfl | rfl <;> simp
        rcases h p q hp' hq' hpq with h' | h' | h'
        · exact .inr (.inl h')
        · exact .inl h'
        · exact .inr (.inr h')
    rcases obser_two hDS_O hDS_4 hbx hby hab.symm hxy_ne hax.symm hay.symm (.inl htri)
        ⟨hnab.2, hnab.1⟩ with ⟨hxa, hya⟩ | ⟨_, hay_adj⟩
    · let P₁ : List W := P.take (P.length - 1)
      have hP₁_len : P₁.length = P.length - 1 := by simp [P₁]
      have hP₁_ne : P₁ ≠ [] := by rw [← List.length_pos_iff, hP₁_len]; omega
      have hP₁_last : P₁[P₁.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hP₁_ne) one_pos) =
          x := by simp only [P₁, List.getElem_take, x]; congr 1; rw [hP₁_len]; omega
      have h1 : DS.IsAlternatingDirs true (P₁ ++ [a]) := by
        refine isAlternatingDirs_append_adj hP₁_ne (hdir.take (P.length - 1)) ?_
        have hpar : (P₁.length - 1) % 2 = 0 := by omega
        simpa [hpar, hP₁_last] using hxa
      have hQ₁_alt : DS.IsAlternatingDirs true (P₁ ++ [a, y]) := by
        rw [← List.singleton_append, ← List.append_assoc]
        refine isAlternatingDirs_append_adj (by simp) h1 ?_
        have hpar : P₁.length % 2 = 1 := by omega
        simpa [hpar] using hya
      have hy_not_P₁ : y ∉ P₁ := by
        simpa [P₁, y] using notMem_take_drop hP.nodup (k := P.length - 1) (a := 0)
          (b := P.length - 1) (by omega) (.inr (by omega))
      have hQ₁_nd : (P₁ ++ [a, y]).Nodup := by
        refine List.nodup_append.mpr ⟨hP.nodup.take, by simp [hay], fun z hz1 w' hz2 heq ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2; subst heq
        rcases hz2 with rfl | rfl
        · exact haP (List.mem_of_mem_take hz1)
        · exact hy_not_P₁ hz1
      have hle := hP_max _ ⟨by simp, hQ₁_nd, true, hQ₁_alt⟩
      simp only [List.length_append, hP₁_len, List.length_cons, List.length_nil] at hle; omega
    · have hQ₂_alt : DS.IsAlternatingDirs true (P ++ [a]) := by
        refine isAlternatingDirs_append_adj hP.ne_nil hdir ?_
        have hpar : (P.length - 1) % 2 = 1 := by omega
        simpa [hpar, y] using hay_adj
      have hQ₂_nd : (P ++ [a]).Nodup := List.nodup_append.mpr
        ⟨hP.nodup, List.nodup_singleton a, fun z hz1 w' hz2 heq ↦ by
          simp only [List.mem_singleton] at hz2; subst hz2; subst heq; exact haP hz1⟩
      have hle := hP_max _ ⟨by simp, hQ₂_nd, true, hQ₂_alt⟩; simp at hle
  rcases huy_or_vy with huy | hvy
  · exact hstep v u huv.symm hvx_ne hvy_ne hux_ne huy_ne hvP huP ⟨hnuv.2, hnuv.1⟩ huy
  · exact hstep u v huv hux_ne huy_ne hvx_ne hvy_ne huP hvP hnuv hvy

/-- Every `4`-anti-traceable oriented graph `D` is `2k`-anti-traceable for every integer `k` with
`2 ≤ k` and `2 * k ≤ Fintype.card V`. -/
theorem isKAntiTraceable_two_mul_of_isKAntiTraceable_four {V : Type*} [Fintype V]
    {D : Digraph V} (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {k : ℕ}
    (hk2 : 2 ≤ k) (hkV : 2 * k ≤ Fintype.card V) : D.IsKAntiTraceable (2 * k) := by
  classical
  induction k, hk2 using Nat.le_induction with
  | base => exact h4
  | succ k hk ih =>
    have h2k : D.IsKAntiTraceable (2 * k) := ih (by omega)
    refine ⟨hkV, fun S hS ↦ ?_⟩
    let DS := D.induce (S : Set V)
    have hS_card : Fintype.card ↥(S : Set V) = 2 * (k + 1) := by simpa using hS
    have : Nonempty ↥(S : Set V) := Fintype.card_pos_iff.mp (by omega)
    have hDS_O : DS.IsOriented := hO.induce (S : Set V)
    have hDS_4 : DS.IsKAntiTraceable 4 := h4.induce S (by omega)
    by_cases hT : DS.IsTournament
    · refine (hT.isAntiTraceable_iff_not_iso_grunbaum).mpr ⟨⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩,
          ⟨fun φ ↦ ?_⟩⟩ <;>
        · have hc := Fintype.card_congr φ.toEquiv; rw [hS_card, ZMod.card] at hc; omega
    · rw [isTournament_iff_isLoopless_and_forall_ne] at hT; push Not at hT
      obtain ⟨u, v, huv, hnuv_iff⟩ := hT hDS_O.isLoopless
      have hnuv : ¬ DS.Adj u v ∧ ¬ DS.Adj v u := by
        rcases hnuv_iff with ⟨h1, h2⟩ | h
        · exact absurd h2 (hDS_O h1)
        · exact h
      let T : Finset V := (S.erase u.1).erase v.1
      have hT_sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hT_card : #T = 2 * k := by
        have hv_mem : v.1 ∈ S.erase u.1 := mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h.symm), v.2⟩
        rw [card_erase_of_mem hv_mem, card_erase_of_mem u.2, hS]; omega
      obtain ⟨P₀, hP₀, hP₀_len⟩ :=
        hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp (h2k.2 T hT_card)
      let ι : (D.induce (T : Set V)).Hom DS :=
        ⟨fun x ↦ ⟨x.1, hT_sub x.2⟩, fun h ↦ by simpa [DS, induce_adj] using h⟩
      let P : List ↥(S : Set V) := P₀.map ι
      have hP : DS.IsAntiDirectedPath P :=
        ⟨List.map_eq_nil_iff.not.mpr hP₀.ne_nil,
          hP₀.nodup.map fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : S → V) hab),
          let ⟨b, hb⟩ := hP₀.2.2; ⟨b, hb.map_hom ι⟩⟩
      have hP_len : P.length = 2 * k := by rw [List.length_map, hP₀_len]; simpa using hT_card
      have huP : u ∉ P := fun hu ↦ by
        obtain ⟨x, _, hx⟩ := List.mem_map.mp hu
        have hxu : x.1 ∈ T := x.2
        have h1 : x.1 = u.1 := congrArg (Subtype.val : S → V) hx
        rw [h1] at hxu; exact (mem_erase.mp (mem_erase.mp hxu).2).1 rfl
      have hvP : v ∉ P := fun hv ↦ by
        obtain ⟨x, _, hx⟩ := List.mem_map.mp hv
        have hxv : x.1 ∈ T := x.2
        have h1 : x.1 = v.1 := congrArg (Subtype.val : S → V) hx
        rw [h1] at hxv; exact (mem_erase.mp hxv).1 rfl
      let Lset : Finset ℕ := (Finset.range (Fintype.card ↥(S : Set V) + 1)).filter
        fun m ↦ ∃ Q : List ↥(S : Set V), DS.IsAntiDirectedPath Q ∧ Q.length = m
      obtain ⟨m_max, hm_mem, hm_max⟩ := exists_max_image Lset id
        ⟨P.length, mem_filter.mpr ⟨mem_range.mpr (by omega), P, hP, rfl⟩⟩
      obtain ⟨_, Q, hQ, hQ_len⟩ := mem_filter.mp hm_mem
      have hQ_max : ∀ R : List ↥(S : Set V), DS.IsAntiDirectedPath R → R.length ≤ Q.length :=
        fun R hR ↦ hQ_len ▸ hm_max R.length (mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hR.nodup.length_le_card), R, hR, rfl⟩)
      rcases Nat.lt_or_ge Q.length (Fintype.card ↥(S : Set V)) with hQ_lt | hQ_ge
      · exfalso
        obtain ⟨t, ht⟩ := longest_antiDirectedPath_even_length hDS_O hDS_4 hQ hQ_max hQ_lt
        have hP_le : P.length ≤ Q.length := hQ_max P hP
        have hQ_eq : Q.length = P.length := by omega
        have hP_max : ∀ R : List ↥(S : Set V), DS.IsAntiDirectedPath R → R.length ≤ P.length :=
          fun R hR ↦ (hQ_max R hR).trans hQ_eq.le
        obtain ⟨b, hb⟩ := hP.2.2
        cases b
        · exact four_at_even_extension_contradiction (isOriented_reverse_iff.mpr hDS_O)
            ((isKAntiTraceable_reverse_iff DS 4).mpr hDS_4) hk
            ((isAntiDirectedPath_reverse_digraph_iff DS P).mpr hP) hP_len
            (fun R hR ↦ hP_max R ((isAntiDirectedPath_reverse_digraph_iff DS R).mp hR))
            ((isAlternatingDirs_reverse_digraph DS true P).mpr (by simpa using hb))
            huv ⟨hnuv.2, hnuv.1⟩ huP hvP
        · exact four_at_even_extension_contradiction hDS_O hDS_4 hk hP hP_len hP_max hb huv hnuv
            huP hvP
      · rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
        exact ⟨Q, hQ, le_antisymm hQ.nodup.length_le_card hQ_ge⟩

end Papers.arxiv_2403_19312
