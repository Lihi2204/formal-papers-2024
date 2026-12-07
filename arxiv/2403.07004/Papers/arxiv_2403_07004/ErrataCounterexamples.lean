module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Voracek, Tomas Werner, "Convergence
   of Some Convex Message Passing Algorithms to a Fixed Point", arXiv:2403.07004 (v2),
   https://arxiv.org/abs/2403.07004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07004.MaxSumDiffusion
import Mathlib.Tactic.FinCases

/-!
# Counterexample to the Dart-Indexed Invariant Formula in Lemma `lem:msd_bound`

Constructs a concrete single-edge pairwise MAP instance on `SimpleGraph (Fin 2)` demonstrating
that the dart-indexed sum $\sum_{(i, j, x) \in P} (|L|\theta^\delta_{i, x} + \sum_{y \in L}
\theta^\delta_{ij, xy})$ written in the proof of Lemma `\ref{lem:msd_bound}`
(`main.tex`, line 639) depends on $\delta$ whenever a vertex
has degree $\neq 2$, whereas the vertex-indexed invariant `msdInvariant` is preserved.

## Main declarations

- `Papers.arxiv_2403_07004.dartIndexedPotentialSum`: the dart-indexed sum from line 639.
- `Papers.arxiv_2403_07004.dartIndexedPotentialSum_not_invariant`: concrete counterexample on
  `⊤ : SimpleGraph (Fin 2)` with `L = Fin 1`.

## Source correspondence

- `main.tex` (`arXiv:2403.07004v2`), line 639
  (proof of Lemma `\ref{lem:msd_bound}`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2403_07004

public section

/-- The dart-indexed potential combination written in the proof of Lemma `\ref{lem:msd_bound}`
(`main.tex`, line 639): `∑ p ∈ G.Dart × L, (|L| * θ^δ_{i, x} + ∑ y ∈ L, θ^δ_{ij, xy})`. -/
noncomputable def dartIndexedPotentialSum {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) : ℝ :=
  ∑ p : G.Dart × L,
    ((Fintype.card L : ℝ) * (reparamWeights θ δ).unary p.1.fst p.2 +
      ∑ y : L, (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 y)

/-- Zero pairwise MAP weights on `⊤ : SimpleGraph (Fin 2)` with label set `Fin 1`. -/
def k2ZeroWeights : MAPWeights (⊤ : SimpleGraph (Fin 2)) (Fin 1) where
  unary _ _ := 0
  binary _ _ _ _ := 0
  binary_symm _ _ _ _ := rfl

/-- Message vector assigning `1` to dart `(0, 1)` and `0` to dart `(1, 0)`. -/
def k2TestMessage : (⊤ : SimpleGraph (Fin 2)).Dart × Fin 1 → ℝ :=
  fun p ↦ if p.1.fst = 0 then 1 else 0

/-- On the single-edge graph `⊤ : SimpleGraph (Fin 2)` (`deg(0) = deg(1) = 1 ≠ 2`), the
dart-indexed sum in `main.tex` line 639 changes from `0` at `δ = 0` to `1` at `k2TestMessage`,
whereas `msdInvariant` remains `0`. -/
theorem dartIndexedPotentialSum_not_invariant :
    dartIndexedPotentialSum k2ZeroWeights 0 = 0 ∧
      dartIndexedPotentialSum k2ZeroWeights k2TestMessage = 1 ∧
      msdInvariant k2ZeroWeights k2TestMessage = msdInvariant k2ZeroWeights 0 := by
  classical
  have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hadj10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
  let d01 : (⊤ : SimpleGraph (Fin 2)).Dart := ⟨(0, 1), hadj01⟩
  let d10 : (⊤ : SimpleGraph (Fin 2)).Dart := ⟨(1, 0), hadj10⟩
  have huniv_dart : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 2)).Dart) = {d01, d10} := by
    ext d
    rcases d with ⟨⟨u, v⟩, huv⟩
    fin_cases u <;> fin_cases v
    · exact absurd huv (by decide)
    · simp [d01]
    · simp [d10]
    · exact absurd huv (by decide)
  have hd_ne : d01 ≠ d10 := fun h ↦ by
    have h0 := congrArg (fun d : (⊤ : SimpleGraph (Fin 2)).Dart ↦ d.fst) h
    simp [d01, d10] at h0
  have hu0 : (reparamWeights k2ZeroWeights k2TestMessage).unary 0 0 = -1 := by
    rw [reparamWeights_unary]
    have hsum :
        (∑ d ∈ Finset.univ.filter (fun d : (⊤ : SimpleGraph (Fin 2)).Dart ↦ d.fst = 0),
          k2TestMessage (d, (0 : Fin 1))) = 1 := by
      rw [Finset.sum_eq_single d01]
      · rfl
      · intro d hd hne
        have hd0 : d.fst = 0 := (Finset.mem_filter.mp hd).2
        have hd_mem : d ∈ ({d01, d10} : Finset (⊤ : SimpleGraph (Fin 2)).Dart) :=
          huniv_dart ▸ Finset.mem_univ d
        rcases Finset.mem_insert.mp hd_mem with rfl | hd10
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.mp hd10] at hd0
          dsimp only [d10] at hd0
          exact absurd hd0 (by decide)
      · intro hnot
        simp [d01] at hnot
    simp [k2ZeroWeights, hsum]
  have hu1 : (reparamWeights k2ZeroWeights k2TestMessage).unary 1 0 = 0 := by
    rw [reparamWeights_unary]
    have hsum :
        (∑ d ∈ Finset.univ.filter (fun d : (⊤ : SimpleGraph (Fin 2)).Dart ↦ d.fst = 1),
          k2TestMessage (d, (0 : Fin 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hd1 : d.fst = 1 := (Finset.mem_filter.mp hd).2
      simp [k2TestMessage, hd1]
    simp [k2ZeroWeights, hsum]
  have hb01 : (reparamWeights k2ZeroWeights k2TestMessage).binary 0 1 0 0 = 1 := by
    rw [reparamWeights_binary_of_adj k2ZeroWeights k2TestMessage hadj01]
    simp [k2ZeroWeights, k2TestMessage]
  have hb10 : (reparamWeights k2ZeroWeights k2TestMessage).binary 1 0 0 0 = 1 := by
    rw [reparamWeights_binary_of_adj k2ZeroWeights k2TestMessage hadj10]
    simp [k2ZeroWeights, k2TestMessage]
  refine ⟨?_, ?_, msdInvariant_eq k2ZeroWeights k2TestMessage⟩
  · simp [dartIndexedPotentialSum, reparamWeights_zero, k2ZeroWeights]
  · simp only [dartIndexedPotentialSum, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Fintype.card_unique,
      Nat.cast_one, one_mul]
    rw [huniv_dart, Finset.sum_pair hd_ne]
    dsimp only [d01, d10]
    rw [hu0, hb01, hu1, hb10]
    norm_num

end

end Papers.arxiv_2403_07004
