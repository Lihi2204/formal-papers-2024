module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Grace Wisdom, "Leaky
   forcing and resilience of Cartesian products of $K_n$", arXiv:2411.03178v1,
   https://arxiv.org/abs/2411.03178v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.DirectProduct
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Complete Direct Products $K_n \times K_n$ and Submultiplicativity

Exact $1$-leaky forcing numbers and $1$-resilience of $K_n \times K_n$ for all `3 ≤ n`,
verification of the $K_3 \times K_3$ diagram, sharpness at `n = 2`, strict supermultiplicativity
$Z_{(\ell)}(K_n)^2 < Z_{(\ell)}(K_n \times K_n)$, the $(K_2, H)$ bipartite submultiplicativity
identity for `1 ≤ ℓ` (and universal failure at `ℓ = 0`), and the full affirmative resolution of
the submultiplicativity question for connected graphs outside $(K_2, \text{bipartite})$ using
`SimpleGraph.pawGraph`, formalized under standard Lean axioms from Rebekah Herrman and Grace
Wisdom, *Leaky forcing and resilience of Cartesian products of $K_n$*.

## Main declarations

- **Complete direct products $K_n \times K_n$ (`3 ≤ n`)**:
  `Papers.arxiv_2411_03178.completeTensorCompleteUncoloredFour`,
  `Papers.arxiv_2411_03178.ncard_completeTensorCompleteUncoloredFour`,
  `Papers.arxiv_2411_03178.completeTensorCompleteSetFour`,
  `Papers.arxiv_2411_03178.ncard_completeTensorCompleteSetFour`,
  `Papers.arxiv_2411_03178.isLeakyForcingSet_one_completeTensorCompleteSetFour`,
  `Papers.arxiv_2411_03178.figFiveBlueSet`,
  `Papers.arxiv_2411_03178.ncard_figFiveBlueSet`,
  `Papers.arxiv_2411_03178.isLeakyForcingSet_one_figFiveBlueSet`,
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_tensor_complete`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_tensor_complete`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_tensor_complete_expanded`,
  `Papers.arxiv_2411_03178.isLeakyResilient_one_complete_tensor_complete`,
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_two_tensor_complete_two`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_two_tensor_complete_two`,
  `Papers.arxiv_2411_03178.not_isLeakyResilient_one_complete_two_tensor_complete_two`, and
  `Papers.arxiv_2411_03178.mul_leakyForcingNumber_lt_complete_tensor_complete`.
- **Submultiplicativity $Z_{(\ell)}(G \times H) \le Z_{(\ell)}(G) Z_{(\ell)}(H)$**:
  `Papers.arxiv_2411_03178.leakyForcingNumber_top_fin_two_tensorProd_eq_mul_of_isBipartite`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_top_fin_two_tensorProd_le_mul_of_isBipartite`,
  `Papers.arxiv_2411_03178.mul_zeroForcingNumber_lt_top_fin_two_tensorProd_of_isBipartite`,
  `Papers.arxiv_2411_03178.not_leakyForcingNumber_top_fin_two_tensorProd_path_two_le_mul_zero`,
  `Papers.arxiv_2411_03178.connected_pawGraph`,
  `Papers.arxiv_2411_03178.not_isBipartite_pawGraph`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_pawGraph_one`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_pawGraph_tensor_pawGraph_one_lt`,
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_three_tensor_path_two`,
  `Papers.arxiv_2411_03178.exists_connected_non_k2_bipartite_submultiplicative`, and
  `Papers.arxiv_2411_03178.exists_connected_nonbipartite_submultiplicative`.

## Source correspondence

Corresponds to `LeakyForcing.tex`:
- Complete direct products ($Z_{(1)}(K_n \times K_n) = n^2 - 4$ for $n \ge 3$) and the
  $K_3 \times K_3$ diagram.
- Strict supermultiplicativity on $K_n \times K_n$, the submultiplicativity problem, and the
  $(K_2, H)$ bipartite claim.

## Formalization Notes

1. In the proof of $Z_{(1)}(K_n \times K_n) = n^2 - 4$, the second occurrence of
   `"if only $(2,1)$ is infected in the first application of the color change rule, then $(3,3)$
   has the leak"` repeats `$(2,1)$` where `$(2,3)$` was intended, as confirmed by the immediately
   following sentence `"$(1,1)$ can then infect $(2,3)$"`.
2. The claim that `(K_2, H)` with `H` bipartite satisfies
   $Z_{(\ell)}(G \times H) \le Z_{(\ell)}(G) Z_{(\ell)}(H)$ holds with equality for all `1 ≤ ℓ`
   (`leakyForcingNumber_top_fin_two_tensorProd_eq_mul_of_isBipartite`), whereas at `ℓ = 0` it
   fails for every finite nonempty bipartite graph $H$ because $Z_{(0)}(K_2) = 1$ while
   $Z_{(0)}(K_2 \times H) = 2 Z_{(0)}(H) > Z_{(0)}(H)$
   (`mul_zeroForcingNumber_lt_top_fin_two_tensorProd_of_isBipartite`,
   `not_leakyForcingNumber_top_fin_two_tensorProd_path_two_le_mul_zero`).
-/

public section

namespace Papers.arxiv_2411_03178

open PaperLib.SimpleGraph

/-! ### 1. Shared Finite Sequential Verification and Stalling Helpers -/

section SeqChecker

private def checkForcingSeqAux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : List (V × V) → Bool
  | [] => true
  | (u, v) :: M =>
    decide (u ∈ C ∧ v ∉ C ∧ G.Adj u v ∧
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∉ C) = {v}) &&
    checkForcingSeqAux G (insert v C) M

private lemma isForcingSeq_of_checkForcingSeqAux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (M : List (V × V)) (C : Finset V),
      checkForcingSeqAux G C M = true → G.IsForcingSeq (C : Set V) M
  | [], C, _ => G.isForcingSeq_nil (C : Set V)
  | (u, v) :: M, C, h => by
    simp only [checkForcingSeqAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨huC, hvC, hadj, hfilt⟩, htail⟩
    have ih := isForcingSeq_of_checkForcingSeqAux M (insert v C) htail
    rw [SimpleGraph.isForcingSeq_iff]; intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, SimpleGraph.forcingPrefix_zero]
      refine (G.zeroForces_iff _ _ _).mpr ⟨huC, hvC, hadj, fun w haw hwC ↦ ?_⟩
      have hwmem : w ∈ Finset.univ.filter fun z ↦ G.Adj u z ∧ z ∉ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, haw, hwC⟩
      rw [hfilt, Finset.mem_singleton] at hwmem
      exact hwmem
    | succ j =>
      have hpref : SimpleGraph.forcingPrefix (C : Set V) ((u, v) :: M) (j.1 + 1) =
          SimpleGraph.forcingPrefix (↑(insert v C) : Set V) M j.1 := by
        ext x
        simp only [SimpleGraph.mem_forcingPrefix, List.take_succ_cons, List.map_cons,
          List.mem_cons, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]; tauto
      change G.ZeroForces (SimpleGraph.forcingPrefix (C : Set V) ((u, v) :: M) (j.1 + 1))
        M[j.1].1 M[j.1].2
      rw [hpref]; exact (G.isForcingSeq_iff _ _).mp ih j

private lemma checkForcingSeqAux_isOriginatingForce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) (M : List (V × V))
    (hchk : checkForcingSeqAux G C M = true) {u v : V} (hmem : (u, v) ∈ M) :
    IsOriginatingForce G (C : Set V) u v :=
  ⟨M, isForcingSeq_of_checkForcingSeqAux M C hchk, hmem⟩

private def stepFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L C : Finset V) : Finset V :=
  C ∪ Finset.univ.filter fun v ↦
    ∃ u ∈ C, u ∉ L ∧ v ∉ C ∧ G.Adj u v ∧ ∀ w : V, G.Adj u w → w ∉ C → w = v

private lemma coe_stepFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L C : Finset V) :
    (stepFinset G L C : Set V) = leakyForcingStep G (L : Set V) (C : Set V) := by
  ext v
  simp only [stepFinset, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, mem_leakyForcingStep,
    leakyForces_iff, SimpleGraph.zeroForces_iff]
  tauto

private lemma not_isLeakyForcingSet_of_stepFinset_two_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} {L B : Finset V} (hL : L.card ≤ ℓ)
    (hfix : stepFinset G L ((stepFinset G L)^[2] B) = (stepFinset G L)^[2] B)
    (hne : (stepFinset G L)^[2] B ≠ Finset.univ) :
    ¬ IsLeakyForcingSet G ℓ (B : Set V) := by
  intro hB
  let C := (stepFinset G L)^[2] B
  have hsub : (B : Set V) ⊆ (C : Set V) :=
    Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)
  have hfix' : leakyForcingStep G (L : Set V) (C : Set V) = (C : Set V) := by
    rw [← coe_stepFinset, hfix]
  have hne' : (C : Set V) ≠ Set.univ := fun hu ↦
    hne (Finset.coe_injective (by dsimp [C] at hu; simpa using hu))
  exact hne' (Set.eq_univ_of_univ_subset
    (hB (L : Set V) L.finite_toSet (by simpa [Set.ncard_coe_finset] using hL) ▸
      leakyForcingClosure_le_of_leakyForcingStep_eq hsub hfix'))

end SeqChecker

/-! ### 2. Complete Direct Products $K_n \times K_n$ ($3 \le n$) -/

section CompleteTensorComplete

/-- The four uncolored vertices omitted from the $1$-leaky forcing set of $K_n \times K_n$ for
`4 ≤ n`: $(0, n - 2)$, $(0, n - 1)$, $(n - 1, 0)$, and $(n - 1, 1)$. -/
def completeTensorCompleteUncoloredFour (n : ℕ) (hn : 4 ≤ n) : Set (Fin n × Fin n) :=
  { (⟨0, by omega⟩, ⟨n - 2, by omega⟩), (⟨0, by omega⟩, ⟨n - 1, by omega⟩),
    (⟨n - 1, by omega⟩, ⟨0, by omega⟩), (⟨n - 1, by omega⟩, ⟨1, by omega⟩) }

lemma completeTensorCompleteUncoloredFour_def (n : ℕ) (hn : 4 ≤ n) :
    completeTensorCompleteUncoloredFour n hn =
      { (⟨0, by omega⟩, ⟨n - 2, by omega⟩), (⟨0, by omega⟩, ⟨n - 1, by omega⟩),
        (⟨n - 1, by omega⟩, ⟨0, by omega⟩), (⟨n - 1, by omega⟩, ⟨1, by omega⟩) } := by rfl

@[simp, grind =]
lemma mem_completeTensorCompleteUncoloredFour_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin n × Fin n) :
    p ∈ completeTensorCompleteUncoloredFour n hn ↔
      p = (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ∨ p = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∨
        p = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ∨ p = (⟨n - 1, by omega⟩, ⟨1, by omega⟩) := by
  rfl

/-- The cardinality of `completeTensorCompleteUncoloredFour n hn` is `4`. -/
theorem ncard_completeTensorCompleteUncoloredFour {n : ℕ} (hn : 4 ≤ n) :
    (completeTensorCompleteUncoloredFour n hn).ncard = 4 := by
  have hnmem : ∀ {a b c d e f : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
      (he : e < n) (hf : f < n), a ≠ c ∨ b ≠ d → a ≠ e ∨ b ≠ f →
      (⟨a, ha⟩, ⟨b, hb⟩) ∉ ({(⟨c, hc⟩, ⟨d, hd⟩), (⟨e, he⟩, ⟨f, hf⟩)} : Set (Fin n × Fin n)) := by
    intro a b c d e f _ _ _ _ _ _ h1 h2; simp [Fin.ext_iff]; omega
  rw [completeTensorCompleteUncoloredFour_def,
    Set.ncard_insert_of_notMem (by simp [Fin.ext_iff]; omega) (Set.toFinite _),
    Set.ncard_insert_of_notMem (hnmem _ _ _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega)))
      (Set.toFinite _),
    Set.ncard_insert_of_notMem (by simp [Fin.ext_iff]) (Set.toFinite _),
    Set.ncard_singleton]

/-- Explicit $1$-leaky forcing set of size $n^2 - 4$ in $K_n \times K_n$ for `4 ≤ n`, defined as
the complement of `completeTensorCompleteUncoloredFour n hn`. -/
def completeTensorCompleteSetFour (n : ℕ) (hn : 4 ≤ n) : Set (Fin n × Fin n) :=
  (completeTensorCompleteUncoloredFour n hn)ᶜ

lemma completeTensorCompleteSetFour_def (n : ℕ) (hn : 4 ≤ n) :
    completeTensorCompleteSetFour n hn = (completeTensorCompleteUncoloredFour n hn)ᶜ := by rfl

@[simp, grind =]
lemma mem_completeTensorCompleteSetFour_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin n × Fin n) :
    p ∈ completeTensorCompleteSetFour n hn ↔
      p ∉ completeTensorCompleteUncoloredFour n hn := by rfl

/-- The cardinality of `completeTensorCompleteSetFour n hn` is `n * n - 4`. -/
theorem ncard_completeTensorCompleteSetFour {n : ℕ} (hn : 4 ≤ n) :
    (completeTensorCompleteSetFour n hn).ncard = n * n - 4 := by
  have hsum := Set.ncard_add_ncard_compl (completeTensorCompleteUncoloredFour n hn)
  rw [ncard_completeTensorCompleteUncoloredFour hn, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin] at hsum
  change 4 + (completeTensorCompleteSetFour n hn).ncard = n * n at hsum
  omega

private lemma isOriginatingForce_completeFour_last {n : ℕ}
    {B : Set (Fin n × Fin n)} {q₀ q₁ q₂ q₃ : (Fin n × Fin n) × (Fin n × Fin n)}
    (hq₀ : ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))).ZeroForces B
      q₀.1 q₀.2)
    (hq₁ : ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))).ZeroForces B
      q₁.1 q₁.2)
    (hq₂ : ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))).ZeroForces B
      q₂.1 q₂.2)
    (hdisj₀₁ : q₀.2 ≠ q₁.2) (hdisj₀₂ : q₀.2 ≠ q₂.2) (hdisj₁₂ : q₁.2 ≠ q₂.2)
    (hne₀ : q₃.2 ≠ q₀.2) (hne₁ : q₃.2 ≠ q₁.2) (hne₂ : q₃.2 ≠ q₂.2)
    (hcover : ∀ w : Fin n × Fin n, w ∉ B → w = q₀.2 ∨ w = q₁.2 ∨ w = q₂.2 ∨ w = q₃.2)
    (hq₃B : q₃.1 ∈ B) (hq₃notB : q₃.2 ∉ B)
    (hq₃adj : ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))).Adj q₃.1 q₃.2) :
    IsOriginatingForce ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n)))
      B q₃.1 q₃.2 := by
  let G := (⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))
  let M : List ((Fin n × Fin n) × (Fin n × Fin n)) := [q₀, q₁, q₂, q₃]
  refine ⟨M, (G.isForcingSeq_iff B M).mpr fun i ↦ ?_, by simp [M]⟩
  have hmono : ∀ {C : Set (Fin n × Fin n)} {u v : Fin n × Fin n},
      G.ZeroForces B u v → B ⊆ C → v ∉ C → G.ZeroForces C u v := fun hzf hBC hvC ↦
    (G.zeroForces_iff _ _ _).mpr
      ⟨hBC hzf.1, hvC, hzf.2.2.1, fun w haw hwC ↦ hzf.2.2.2 w haw fun hwB ↦ hwC (hBC hwB)⟩
  have hpref1 : SimpleGraph.forcingPrefix B M 1 = insert q₀.2 B := by
    ext w; simp only [M, SimpleGraph.mem_forcingPrefix, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff]; tauto
  have hpref2 : SimpleGraph.forcingPrefix B M 2 = insert q₁.2 (insert q₀.2 B) := by
    ext w; simp only [M, SimpleGraph.mem_forcingPrefix, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff]; tauto
  have hpref3 : SimpleGraph.forcingPrefix B M 3 = insert q₂.2 (insert q₁.2 (insert q₀.2 B)) := by
    ext w; simp only [M, SimpleGraph.mem_forcingPrefix, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff]; tauto
  fin_cases i
  · change G.ZeroForces (SimpleGraph.forcingPrefix B M 0) q₀.1 q₀.2
    rw [SimpleGraph.forcingPrefix_zero]; exact hq₀
  · change G.ZeroForces (SimpleGraph.forcingPrefix B M 1) q₁.1 q₁.2
    rw [hpref1]; exact hmono hq₁ (Set.subset_insert _ _) fun h ↦
      (Set.mem_insert_iff.mp h).elim hdisj₀₁.symm hq₁.2.1
  · change G.ZeroForces (SimpleGraph.forcingPrefix B M 2) q₂.1 q₂.2
    rw [hpref2]; refine hmono hq₂ (fun _ hx ↦ Or.inr (Or.inr hx)) fun h ↦ ?_
    rcases Set.mem_insert_iff.mp h with h12 | h02
    · exact hdisj₁₂ h12.symm
    · exact (Set.mem_insert_iff.mp h02).elim hdisj₀₂.symm hq₂.2.1
  · change G.ZeroForces (SimpleGraph.forcingPrefix B M 3) q₃.1 q₃.2
    rw [hpref3]
    refine (G.zeroForces_iff _ _ _).mpr ⟨Or.inr (Or.inr (Or.inr hq₃B)), ?_, hq₃adj, fun w _ hw ↦ ?_⟩
    · simp only [Set.mem_insert_iff, not_or]; exact ⟨hne₂, hne₁, hne₀, hq₃notB⟩
    · simp only [Set.mem_insert_iff, not_or] at hw
      rcases hcover w hw.2.2.2 with rfl | rfl | rfl | rfl <;> tauto

private lemma zeroForces_singleton_originating {V : Type*} {G : SimpleGraph V} {B : Set V}
    {u v : V} (h : G.ZeroForces B u v) : IsOriginatingForce G B u v :=
  ⟨[(u, v)], (G.isForcingSeq_iff B [(u, v)]).mpr fun i ↦ by fin_cases i; simpa using h, by simp⟩

/-- For every `4 ≤ n`, `completeTensorCompleteSetFour n hn` is a $1$-leaky forcing set of
$K_n \times K_n$. -/
theorem isLeakyForcingSet_one_completeTensorCompleteSetFour {n : ℕ} (hn : 4 ≤ n) :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))) 1
      (completeTensorCompleteSetFour n hn) := by
  let G := (⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))
  let B := completeTensorCompleteSetFour n hn
  let u₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨n - 2, by omega⟩)
  let u₁ : Fin n × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  let u₂ : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨0, by omega⟩)
  let u₃ : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨1, by omega⟩)
  let f₀ : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
  let f₁ : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  let f₂ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let f₃ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hu_mem : ∀ w : Fin n × Fin n, w ∉ B → w = u₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ := fun w hw ↦ by
    simp only [B, mem_completeTensorCompleteSetFour_iff,
      mem_completeTensorCompleteUncoloredFour_iff, not_not] at hw
    exact hw
  have hzf_step : ∀ (f u : Fin n × Fin n), f.1.val ≠ u.1.val → f.2.val ≠ u.2.val →
      (f.1.val ≠ 0 ∨ (f.2.val ≠ n - 2 ∧ f.2.val ≠ n - 1)) →
      (f.1.val ≠ n - 1 ∨ (f.2.val ≠ 0 ∧ f.2.val ≠ 1)) → u ∉ B →
      (∀ w ∈ ({u₀, u₁, u₂, u₃} : Set (Fin n × Fin n)),
        w ≠ u → f.1.val = w.1.val ∨ f.2.val = w.2.val) → G.ZeroForces B f u := by
    intro f u hfu1 hfu2 hB1 hB2 huB hother
    refine (G.zeroForces_iff B f u).mpr ⟨?_, huB, ?_, fun w haw hwB ↦ ?_⟩
    · simp only [B, mem_completeTensorCompleteSetFour_iff,
        mem_completeTensorCompleteUncoloredFour_iff, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
         have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
         dsimp at h1 h2; omega)
    · simp only [G, SimpleGraph.tensorProd_adj, SimpleGraph.top_adj, ne_eq, Fin.ext_iff]
      exact ⟨hfu1, hfu2⟩
    · rcases hu_mem w hwB with rfl | rfl | rfl | rfl <;> by_contra hwu
      all_goals
        have h := hother _ (by simp) hwu
        simp only [G, SimpleGraph.tensorProd_adj, SimpleGraph.top_adj, ne_eq, Fin.ext_iff] at haw
        omega
  have hzf₀ : G.ZeroForces B f₀ u₀ := hzf_step f₀ u₀ (by simp [f₀, u₀]; omega)
    (by simp [f₀, u₀]; omega) (Or.inl (by simp [f₀]; omega)) (Or.inr (by simp [f₀]; omega))
    (by simp [B, u₀])
    fun w hw hwu ↦ by rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact (hwu rfl).elim | simp [f₀, u₁, u₂, u₃]
  have hzf₁ : G.ZeroForces B f₁ u₁ := hzf_step f₁ u₁ (by simp [f₁, u₁]; omega)
    (by simp [f₁, u₁]; omega) (Or.inl (by simp [f₁]; omega)) (Or.inr (by simp [f₁]; omega))
    (by simp [B, u₁])
    fun w hw hwu ↦ by rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact (hwu rfl).elim | simp [f₁, u₀, u₂, u₃]
  have hzf₂ : G.ZeroForces B f₂ u₂ := hzf_step f₂ u₂ (by simp [f₂, u₂]; omega)
    (by simp [f₂, u₂]) (Or.inr (by simp [f₂]; omega)) (Or.inl (by simp [f₂]; omega))
    (by simp [B, u₂])
    fun w hw hwu ↦ by rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact (hwu rfl).elim | simp [f₂, u₀, u₁, u₃]
  have hzf₃ : G.ZeroForces B f₃ u₃ := hzf_step f₃ u₃ (by simp [f₃, u₃]; omega)
    (by simp [f₃, u₃]) (Or.inr (by simp [f₃]; omega)) (Or.inl (by simp [f₃]; omega))
    (by simp [B, u₃])
    fun w hw hwu ↦ by rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact (hwu rfl).elim | simp [f₃, u₀, u₁, u₂]
  have hne : u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    simp [u₀, u₁, u₂, u₃, Prod.mk.injEq, Fin.ext_iff]; omega
  let gA : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let gB : Fin n × Fin n := (⟨1, by omega⟩, ⟨n - 1, by omega⟩)
  have hgA : gA ∈ B := by simp [B, gA, Fin.ext_iff]; omega
  have hgB : gB ∈ B := by simp [B, gB, Fin.ext_iff]; omega
  have hcov : ∀ w ∉ B, w = u₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ := hu_mem
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hvB ↦ ?_
  rcases hu_mem v hvB with rfl | rfl | rfl | rfl
  · refine ⟨f₀, gA, by simp [f₀, gA, Fin.ext_iff]; omega, zeroForces_singleton_originating hzf₀,
      isOriginatingForce_completeFour_last (q₀ := (f₁, u₁)) (q₁ := (f₂, u₂)) (q₂ := (f₃, u₃))
        (q₃ := (gA, u₀)) hzf₁ hzf₂ hzf₃ hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2 hne.1 hne.2.1
        hne.2.2.1 (fun w hw ↦ by have h := hcov w hw; dsimp; tauto) hgA hvB
        (by simp [SimpleGraph.tensorProd_adj, gA, u₀, Fin.ext_iff]; omega)⟩
  · refine ⟨f₁, gA, by simp [f₁, gA, Fin.ext_iff]; omega, zeroForces_singleton_originating hzf₁,
      isOriginatingForce_completeFour_last (q₀ := (f₀, u₀)) (q₁ := (f₂, u₂)) (q₂ := (f₃, u₃))
        (q₃ := (gA, u₁)) hzf₀ hzf₂ hzf₃ hne.2.1 hne.2.2.1 hne.2.2.2.2.2 hne.1.symm hne.2.2.2.1
        hne.2.2.2.2.1 (fun w hw ↦ by have h := hcov w hw; dsimp; tauto) hgA hvB
        (by simp [SimpleGraph.tensorProd_adj, gA, u₁, Fin.ext_iff]; omega)⟩
  · refine ⟨f₂, gB, by simp [f₂, gB, Fin.ext_iff], zeroForces_singleton_originating hzf₂,
      isOriginatingForce_completeFour_last (q₀ := (f₀, u₀)) (q₁ := (f₁, u₁)) (q₂ := (f₃, u₃))
        (q₃ := (gB, u₂)) hzf₀ hzf₁ hzf₃ hne.1 hne.2.2.1 hne.2.2.2.2.1 hne.2.1.symm
        hne.2.2.2.1.symm hne.2.2.2.2.2 (fun w hw ↦ by have h := hcov w hw; dsimp; tauto) hgB hvB
        (by simp [SimpleGraph.tensorProd_adj, gB, u₂, Fin.ext_iff]; omega)⟩
  · refine ⟨f₃, gB, by simp [f₃, gB, Fin.ext_iff], zeroForces_singleton_originating hzf₃,
      isOriginatingForce_completeFour_last (q₀ := (f₀, u₀)) (q₁ := (f₁, u₁)) (q₂ := (f₂, u₂))
        (q₃ := (gB, u₃)) hzf₀ hzf₁ hzf₂ hne.1 hne.2.1 hne.2.2.2.1 hne.2.2.1.symm
        hne.2.2.2.2.1.symm hne.2.2.2.2.2.symm hcov hgB hvB
        (by simp [SimpleGraph.tensorProd_adj, gB, u₃, Fin.ext_iff]; omega)⟩

/-- Explicit $5$-vertex $1$-leaky forcing set of $K_3 \times K_3$, corresponding to the blue
vertices `(1,1), (1,2), (2,2), (3,2), (3,3)` in 1-based indexing. -/
def figFiveBlueSet : Set (Fin 3 × Fin 3) :=
  ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)} : Set (Fin 3 × Fin 3))

lemma figFiveBlueSet_def :
    figFiveBlueSet = ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)} : Set (Fin 3 × Fin 3)) := by rfl

@[simp, grind =]
lemma mem_figFiveBlueSet_iff (p : Fin 3 × Fin 3) : p ∈ figFiveBlueSet ↔
    p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) ∨ p = (2, 1) ∨ p = (2, 2) := by rfl

/-- The cardinality of `figFiveBlueSet` is `5`. -/
theorem ncard_figFiveBlueSet : figFiveBlueSet.ncard = 5 := by
  let C : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)}
  have hC : (C : Set (Fin 3 × Fin 3)) = figFiveBlueSet := by ext x; simp [C]
  rw [← hC, Set.ncard_coe_finset]; decide

/-- `figFiveBlueSet` is a $1$-leaky forcing set of $K_3 \times K_3$. -/
theorem isLeakyForcingSet_one_figFiveBlueSet :
    IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))) 1
      figFiveBlueSet := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))
  let C : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)}
  have hC : (C : Set (Fin 3 × Fin 3)) = figFiveBlueSet := by ext x; simp [C]
  let M₁ : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
    [((2, 2), (1, 0)), ((1, 0), (0, 2)), ((0, 2), (2, 0)), ((2, 0), (1, 2))]
  let M₂ : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
    [((0, 0), (1, 2)), ((1, 2), (2, 0)), ((2, 0), (0, 2)), ((0, 2), (1, 0))]
  have hM₁ : checkForcingSeqAux G C M₁ = true := by decide
  have hM₂ : checkForcingSeqAux G C M₂ = true := by decide
  rw [← hC]
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun ⟨i, j⟩ hv ↦ ?_
  change (i, j) ∉ C at hv
  let f (M : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))) (h : checkForcingSeqAux G C M = true)
      {u v : Fin 3 × Fin 3} (hm : (u, v) ∈ M) := checkForcingSeqAux_isOriginatingForce C M h hm
  fin_cases i <;> fin_cases j <;> (try exact absurd (by decide) hv)
  · exact ⟨(1, 0), (2, 0), by decide, f M₁ hM₁ (by decide), f M₂ hM₂ (by decide)⟩
  · exact ⟨(2, 2), (0, 2), by decide, f M₁ hM₁ (by decide), f M₂ hM₂ (by decide)⟩
  · exact ⟨(2, 0), (0, 0), by decide, f M₁ hM₁ (by decide), f M₂ hM₂ (by decide)⟩
  · exact ⟨(0, 2), (1, 2), by decide, f M₁ hM₁ (by decide), f M₂ hM₂ (by decide)⟩

private theorem complete_tensor_complete_resilient_and_eq {n : ℕ} (hn : 3 ≤ n) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))) 1 ∧
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd
        (⊤ : SimpleGraph (Fin n))) 1 = n * n - 4 ∧
      ((⊤ : SimpleGraph (Fin n)).tensorProd
        (⊤ : SimpleGraph (Fin n))).zeroForcingNumber = n * n - 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact isLeakyResilient_and_eq_of_isLeakyForcingSet
      isLeakyForcingSet_one_figFiveBlueSet ncard_figFiveBlueSet.le
      (le_zeroForcingNumber_top_tensorProd_top 3)
  · exact isLeakyResilient_and_eq_of_isLeakyForcingSet
      (isLeakyForcingSet_one_completeTensorCompleteSetFour (by omega))
      (ncard_completeTensorCompleteSetFour (by omega)).le
      (le_zeroForcingNumber_top_tensorProd_top n)

/-- For every `3 ≤ n`, $Z_{(0)}(K_n \times K_n) = n^2 - 4$. -/
theorem zeroForcingNumber_complete_tensor_complete {n : ℕ} (hn : 3 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))).zeroForcingNumber =
      n * n - 4 :=
  (complete_tensor_complete_resilient_and_eq hn).2.2

/-- For every `3 ≤ n`, $Z_{(1)}(K_n \times K_n) = n^2 - 4$. -/
theorem leakyForcingNumber_one_complete_tensor_complete {n : ℕ} (hn : 3 ≤ n) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))) 1 =
      n * n - 4 :=
  (complete_tensor_complete_resilient_and_eq hn).2.1

/-- Expanded algebraic form matching $Z_{(1)}(K_n \times K_n) = n(n - 2) + 2(n - 2)$ for all
`3 ≤ n`. -/
theorem leakyForcingNumber_one_complete_tensor_complete_expanded {n : ℕ} (hn : 3 ≤ n) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))) 1 =
      n * (n - 2) + 2 * (n - 2) := by
  rw [leakyForcingNumber_one_complete_tensor_complete hn]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega,
    show (k + 3) * (k + 3) = k * k + 6 * k + 9 by ring,
    show (k + 3) * (k + 1) + 2 * (k + 1) = k * k + 6 * k + 5 by ring]; omega

/-- For every `3 ≤ n`, $K_n \times K_n$ is $1$-resilient. -/
theorem isLeakyResilient_one_complete_tensor_complete {n : ℕ} (hn : 3 ≤ n) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))) 1 :=
  (complete_tensor_complete_resilient_and_eq hn).1

private lemma isBipartite_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk id fun {u v} hadj h ↦ (SimpleGraph.top_adj u v).mp hadj h⟩

/-- Sharpness of the `3 ≤ n` resilience bound: $Z_{(0)}(K_2 \times K_2) = 2$. -/
theorem zeroForcingNumber_complete_two_tensor_complete_two :
    ((⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 2))).zeroForcingNumber = 2 := by
  rw [zeroForcingNumber_top_fin_two_tensorProd_of_isBipartite isBipartite_top_fin_two,
    SimpleGraph.zeroForcingNumber_top, Nat.card_fin]

/-- Sharpness of the `3 ≤ n` resilience bound: $Z_{(1)}(K_2 \times K_2) = 4$. -/
theorem leakyForcingNumber_one_complete_two_tensor_complete_two :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 2))) 1 = 4 := by
  rw [leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite isBipartite_top_fin_two,
    leakyForcingNumber_top_of_card_le_add_one (by simp), Fintype.card_fin]

/-- Sharpness at `n = 2`: $K_2 \times K_2$ is not $1$-resilient. -/
theorem not_isLeakyResilient_one_complete_two_tensor_complete_two :
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 2))) 1 := by
  rw [isLeakyResilient_iff, leakyForcingNumber_one_complete_two_tensor_complete_two,
    zeroForcingNumber_complete_two_tensor_complete_two]; omega

/-- Strict supermultiplicativity of $K_n \times K_n$: for every `3 ≤ n` and `ℓ ≤ 1`,
$Z_{(\ell)}(K_n) \cdot Z_{(\ell)}(K_n) < Z_{(\ell)}(K_n \times K_n)$. -/
theorem mul_leakyForcingNumber_lt_complete_tensor_complete {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ : ℓ ≤ 1) :
    leakyForcingNumber (⊤ : SimpleGraph (Fin n)) ℓ *
        leakyForcingNumber (⊤ : SimpleGraph (Fin n)) ℓ <
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))) ℓ := by
  have htop : leakyForcingNumber (⊤ : SimpleGraph (Fin n)) ℓ = n - 1 := by
    rw [leakyForcingNumber_top_of_add_two_le (by simp; omega), Fintype.card_fin]
  have hprod : leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd
      (⊤ : SimpleGraph (Fin n))) ℓ = n * n - 4 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ with rfl | rfl
    · rw [leakyForcingNumber_zero, zeroForcingNumber_complete_tensor_complete hn]
    · exact leakyForcingNumber_one_complete_tensor_complete hn
  rw [htop, hprod]; obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 1 = k + 2 by omega, show (k + 2) * (k + 2) = k * k + 4 * k + 4 by ring,
    show (k + 3) * (k + 3) = k * k + 6 * k + 9 by ring]; omega

end CompleteTensorComplete

/-! ### 3. Submultiplicativity of $Z_{(\ell)}(G \times H)$ -/

section Submultiplicativity

/-- For every finite bipartite graph `H` and every `1 ≤ ℓ`,
$Z_{(\ell)}(K_2 \times H) = Z_{(\ell)}(K_2) \cdot Z_{(\ell)}(H)$. -/
theorem leakyForcingNumber_top_fin_two_tensorProd_eq_mul_of_isBipartite {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsBipartite) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd H) ℓ =
      leakyForcingNumber (⊤ : SimpleGraph (Fin 2)) ℓ * leakyForcingNumber H ℓ := by
  rw [leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite hH,
    leakyForcingNumber_top_of_card_le_add_one (by simp; omega), Fintype.card_fin]

/-- For every finite bipartite graph `H` and every `1 ≤ ℓ`,
$Z_{(\ell)}(K_2 \times H) \le Z_{(\ell)}(K_2) \cdot Z_{(\ell)}(H)$. -/
theorem leakyForcingNumber_top_fin_two_tensorProd_le_mul_of_isBipartite {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsBipartite) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd H) ℓ ≤
      leakyForcingNumber (⊤ : SimpleGraph (Fin 2)) ℓ * leakyForcingNumber H ℓ :=
  (leakyForcingNumber_top_fin_two_tensorProd_eq_mul_of_isBipartite hH hℓ).le

/-- At `ℓ = 0`, the pair `(K_2, H)` with `H` nonempty finite bipartite strictly violates
submultiplicativity: $Z_{(0)}(K_2) \cdot Z_{(0)}(H) < Z_{(0)}(K_2 \times H)$. -/
theorem mul_zeroForcingNumber_lt_top_fin_two_tensorProd_of_isBipartite {W : Type*} [Finite W]
    [Nonempty W] {H : SimpleGraph W} (hH : H.IsBipartite) :
    (⊤ : SimpleGraph (Fin 2)).zeroForcingNumber * H.zeroForcingNumber <
      ((⊤ : SimpleGraph (Fin 2)).tensorProd H).zeroForcingNumber := by
  rw [zeroForcingNumber_top_fin_two_tensorProd_of_isBipartite hH,
    SimpleGraph.zeroForcingNumber_top, Nat.card_fin]
  have hpos := H.one_le_zeroForcingNumber; omega

/-- Concrete counterexample at `ℓ = 0` for the bipartite $K_2$-product claim: for $H = P_2$,
$Z_{(0)}(K_2 \times P_2) \not\le Z_{(0)}(K_2) \cdot Z_{(0)}(P_2)$. -/
theorem not_leakyForcingNumber_top_fin_two_tensorProd_path_two_le_mul_zero :
    ¬ (leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (SimpleGraph.pathGraph 2)) 0 ≤
        leakyForcingNumber (⊤ : SimpleGraph (Fin 2)) 0 *
          leakyForcingNumber (SimpleGraph.pathGraph 2) 0) := by
  have hbip : (SimpleGraph.pathGraph 2).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ v) fun {u v} hadj h ↦ by
      rw [SimpleGraph.pathGraph_adj] at hadj; fin_cases u <;> fin_cases v <;> simp_all⟩
  have hlt := mul_zeroForcingNumber_lt_top_fin_two_tensorProd_of_isBipartite hbip
  simp only [leakyForcingNumber_zero]; omega

/-- `SimpleGraph.pawGraph` is connected. -/
theorem connected_pawGraph : SimpleGraph.pawGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 4, SimpleGraph.pawGraph.Reachable 0 x := by
    intro x; fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : SimpleGraph.pawGraph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : SimpleGraph.pawGraph.Adj 2 3))
  exact (h0 u).symm.trans (h0 v)

/-- `SimpleGraph.pawGraph` is not bipartite because `{0, 1, 2}` induces a triangle. -/
theorem not_isBipartite_pawGraph : ¬ SimpleGraph.pawGraph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  omega

/-- The $1$-leaky forcing number of `SimpleGraph.pawGraph` equals `3`. -/
theorem leakyForcingNumber_pawGraph_one : leakyForcingNumber SimpleGraph.pawGraph 1 = 3 := by
  refine le_antisymm ?_ (le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_)
  · let C : Finset (Fin 4) := {0, 1, 3}
    have h1 : IsLeakyForcingSet SimpleGraph.pawGraph 1 (C : Set (Fin 4)) := by
      refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hv ↦ ?_
      change v ∉ C at hv; fin_cases v
      · exact absurd (by decide : (0 : Fin 4) ∈ C) hv
      · exact absurd (by decide : (1 : Fin 4) ∈ C) hv
      · exact ⟨0, 3, by decide,
          checkForcingSeqAux_isOriginatingForce C [(0, 2)] (by decide) (by decide),
          checkForcingSeqAux_isOriginatingForce C [(3, 2)] (by decide) (by decide)⟩
      · exact absurd (by decide : (3 : Fin 4) ∈ C) hv
    simpa [C] using leakyForcingNumber_le_of_isLeakyForcingSet h1
  · by_contra hlt; have hle2 : B.ncard ≤ 2 := by omega
    obtain ⟨B', hBB', _, hB'card⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ B) hle2
      (by simp [Nat.card_eq_fintype_card])
    have hB' : IsLeakyForcingSet SimpleGraph.pawGraph 1 B' := hB.mono hBB'
    have h3 : (3 : Fin 4) ∈ B' := hB'.mem_of_degree_le (by decide)
    have hother : ∃ x : Fin 4, x ≠ 3 ∧ B' = {3, x} := by
      have h1 : (B' \ {3}).ncard = 1 := by
        have hs := Set.ncard_sdiff_singleton_add_one h3 (Set.toFinite B'); omega
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
      have hxm : x ∈ B' \ {3} := hx ▸ Set.mem_singleton x
      refine ⟨x, fun h ↦ hxm.2 (Set.mem_singleton_iff.mpr h), by
        ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hyB ↦ ?_, fun hy ↦ hy.elim (fun h ↦ h ▸ h3) fun h ↦ h ▸ hxm.1⟩
        by_cases hy3 : y = 3
        · exact Or.inl hy3
        · exact Or.inr (Set.mem_singleton_iff.mp (hx ▸ ⟨hyB, hy3⟩))⟩
    obtain ⟨x, hx3, hB'eq⟩ := hother
    have hdec : ∀ y : Fin 4, y ≠ 3 →
        ∃ u : Fin 4, stepFinset SimpleGraph.pawGraph {u}
            ((stepFinset SimpleGraph.pawGraph {u})^[2] {3, y}) =
          (stepFinset SimpleGraph.pawGraph {u})^[2] {3, y} ∧
          (stepFinset SimpleGraph.pawGraph {u})^[2] {3, y} ≠ Finset.univ := by decide
    obtain ⟨u, hfix, hne⟩ := hdec x hx3
    have hcoe : (({3, x} : Finset (Fin 4)) : Set (Fin 4)) = B' := by
      rw [hB'eq]; ext z; simp
    exact not_isLeakyForcingSet_of_stepFinset_two_eq (G := SimpleGraph.pawGraph) (ℓ := 1)
      (L := {u}) (B := {3, x}) (by simp) hfix hne (hcoe ▸ hB')

/-- Strict submultiplicativity at `ℓ = 1` on two connected non-bipartite graphs:
$Z_{(1)}(\mathrm{paw} \times \mathrm{paw}) \le 8 < 9 = Z_{(1)}(\mathrm{paw}) \cdot
Z_{(1)}(\mathrm{paw})$. -/
theorem leakyForcingNumber_pawGraph_tensor_pawGraph_one_lt :
    leakyForcingNumber (SimpleGraph.pawGraph.tensorProd SimpleGraph.pawGraph) 1 <
      leakyForcingNumber SimpleGraph.pawGraph 1 * leakyForcingNumber SimpleGraph.pawGraph 1 := by
  let G := SimpleGraph.pawGraph.tensorProd SimpleGraph.pawGraph
  let C : Finset (Fin 4 × Fin 4) :=
    {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 1), (3, 1), (3, 3)}
  let M₀ : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (2, 0)),
      ((1, 2), (2, 3)), ((0, 2), (1, 3)), ((2, 0), (3, 2)), ((2, 1), (3, 0))]
  let M₁ : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    [((3, 3), (2, 2)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (2, 0)),
      ((1, 2), (2, 3)), ((0, 2), (1, 3)), ((2, 0), (3, 2)), ((2, 1), (3, 0))]
  let M₂ : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    [((1, 0), (2, 2)), ((3, 1), (2, 0)), ((0, 1), (1, 2)), ((0, 0), (1, 1)),
      ((1, 2), (2, 3)), ((0, 2), (1, 3)), ((2, 0), (3, 2)), ((2, 1), (3, 0))]
  let M₃ : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 1), (2, 0)), ((1, 2), (2, 3)),
      ((2, 3), (3, 2)), ((2, 0), (1, 1)), ((0, 2), (1, 3)), ((2, 1), (3, 0))]
  let M₄ : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (2, 0)),
      ((2, 0), (3, 2)), ((2, 1), (3, 0)), ((2, 2), (1, 3)), ((0, 2), (2, 3))]
  let M₅ : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (2, 0)),
      ((1, 2), (2, 3)), ((0, 2), (1, 3)), ((2, 0), (3, 2)), ((2, 2), (3, 0))]
  let f (M : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) (h : checkForcingSeqAux G C M = true)
      {u v : Fin 4 × Fin 4} (hm : (u, v) ∈ M) := checkForcingSeqAux_isOriginatingForce C M h hm
  have hM₀ : checkForcingSeqAux G C M₀ = true := by decide
  have hM₁ : checkForcingSeqAux G C M₁ = true := by decide
  have hM₂ : checkForcingSeqAux G C M₂ = true := by decide
  have hM₃ : checkForcingSeqAux G C M₃ = true := by decide
  have hM₄ : checkForcingSeqAux G C M₄ = true := by decide
  have hM₅ : checkForcingSeqAux G C M₅ = true := by decide
  have hzf : IsLeakyForcingSet G 1 (C : Set (Fin 4 × Fin 4)) := by
    refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun ⟨i, j⟩ hv ↦ ?_
    change (i, j) ∉ C at hv; fin_cases i <;> fin_cases j <;> (try exact absurd (by decide) hv)
    · exact ⟨(0, 0), (2, 0), by decide, f M₀ hM₀ (by decide), f M₃ hM₃ (by decide)⟩
    · exact ⟨(0, 3), (0, 1), by decide, f M₀ hM₀ (by decide), f M₂ hM₂ (by decide)⟩
    · exact ⟨(0, 2), (2, 2), by decide, f M₀ hM₀ (by decide), f M₄ hM₄ (by decide)⟩
    · exact ⟨(0, 1), (3, 1), by decide, f M₀ hM₀ (by decide), f M₂ hM₂ (by decide)⟩
    · exact ⟨(1, 0), (3, 3), by decide, f M₀ hM₀ (by decide), f M₁ hM₁ (by decide)⟩
    · exact ⟨(1, 2), (0, 2), by decide, f M₀ hM₀ (by decide), f M₄ hM₄ (by decide)⟩
    · exact ⟨(2, 1), (2, 2), by decide, f M₀ hM₀ (by decide), f M₅ hM₅ (by decide)⟩
    · exact ⟨(2, 0), (2, 3), by decide, f M₀ hM₀ (by decide), f M₃ hM₃ (by decide)⟩
  have hle : leakyForcingNumber G 1 ≤ 8 := by
    have h := leakyForcingNumber_le_of_isLeakyForcingSet hzf
    rw [Set.ncard_coe_finset] at h; exact h.trans_eq (by decide)
  rw [leakyForcingNumber_pawGraph_one]; exact lt_of_le_of_lt hle (by omega)

/-- Exact evaluation $Z_{(0)}(K_3 \times P_2) = 2$, showing $Z_{(0)}(K_3 \times P_2) =
Z_{(0)}(K_3) \cdot Z_{(0)}(P_2)$ at `ℓ = 0` even though $K_3$ is non-bipartite ($K_3 \ne K_2$)
and $K_3 \times P_2 \simeq C_6$ is connected. -/
theorem zeroForcingNumber_complete_three_tensor_path_two :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 2)).zeroForcingNumber = 2 := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd (SimpleGraph.pathGraph 2)
  let C : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 1)}
  let M : List ((Fin 3 × Fin 2) × (Fin 3 × Fin 2)) :=
    [((0, 0), (2, 1)), ((1, 1), (2, 0)), ((2, 1), (1, 0)), ((2, 0), (0, 1))]
  have hM : checkForcingSeqAux G C M = true := by decide
  have hzf : G.IsZeroForcingSet (C : Set (Fin 3 × Fin 2)) := by
    refine SimpleGraph.isZeroForcingSet_of_isForcingSeq
      (isForcingSeq_of_checkForcingSeqAux M C hM) ?_
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [C, M]
  have hle : G.zeroForcingNumber ≤ 2 := by
    have h := G.zeroForcingNumber_le_of_isZeroForcingSet hzf
    rw [Set.ncard_coe_finset] at h; exact h.trans_eq (by decide)
  have hge : 2 ≤ G.zeroForcingNumber := by
    simpa using le_zeroForcingNumber_top_tensorProd 3 (SimpleGraph.pathGraph 2)
  exact le_antisymm hle hge

private lemma connected_top_fin_three : (⊤ : SimpleGraph (Fin 3)).Connected :=
  ⟨fun u v ↦ by
    rcases eq_or_ne u v with rfl | huv
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩⟩

private lemma not_isBipartite_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  omega

private lemma top3_tensor_top3_le_mul {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))) ℓ ≤
      leakyForcingNumber (⊤ : SimpleGraph (Fin 3)) ℓ *
        leakyForcingNumber (⊤ : SimpleGraph (Fin 3)) ℓ := by
  have h3 : leakyForcingNumber (⊤ : SimpleGraph (Fin 3)) ℓ = 3 := by
    rw [leakyForcingNumber_top_of_card_le_add_one (by simp; omega), Fintype.card_fin]
  have hprod : leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)).tensorProd
      (⊤ : SimpleGraph (Fin 3))) ℓ ≤ 9 := by
    simpa using leakyForcingNumber_le_card
      ((⊤ : SimpleGraph (Fin 3)).tensorProd (⊤ : SimpleGraph (Fin 3))) ℓ
  rw [h3]; exact hprod

/-- Affirmative resolution of the submultiplicativity question for every `ℓ : ℕ`: there exist
connected finite graphs `G` and `H`, not of the form $G = K_2$ with `H` bipartite (nor
symmetrically), satisfying $Z_{(\ell)}(G \times H) \le Z_{(\ell)}(G) \cdot Z_{(\ell)}(H)$. -/
theorem exists_connected_non_k2_bipartite_submultiplicative (ℓ : ℕ) :
    ∃ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      G.Connected ∧ H.Connected ∧ ¬ (m = 2 ∧ H.IsBipartite) ∧
        ¬ (n = 2 ∧ G.IsBipartite) ∧
        leakyForcingNumber (G.tensorProd H) ℓ ≤
          leakyForcingNumber G ℓ * leakyForcingNumber H ℓ := by
  rcases Nat.lt_trichotomy ℓ 1 with h0 | rfl | h2
  · obtain rfl : ℓ = 0 := by omega
    refine ⟨3, 2, ⊤, SimpleGraph.pathGraph 2, connected_top_fin_three,
      SimpleGraph.connected_pathGraph.mpr (by omega), by simp,
      fun ⟨_, hb⟩ ↦ not_isBipartite_top_fin_three hb, ?_⟩
    simp only [leakyForcingNumber_zero,
      zeroForcingNumber_complete_three_tensor_path_two,
      SimpleGraph.zeroForcingNumber_top, Nat.card_fin, SimpleGraph.zeroForcingNumber_pathGraph_two]
    omega
  · exact ⟨4, 4, SimpleGraph.pawGraph, SimpleGraph.pawGraph, connected_pawGraph,
      connected_pawGraph, by simp, by simp, leakyForcingNumber_pawGraph_tensor_pawGraph_one_lt.le⟩
  · exact ⟨3, 3, ⊤, ⊤, connected_top_fin_three, connected_top_fin_three, by simp, by simp,
      top3_tensor_top3_le_mul (by omega)⟩

/-- Stronger affirmative resolution for every `1 ≤ ℓ`: there exist connected, non-bipartite
graphs `G` and `H` (so neither is $K_2$ and neither is bipartite) satisfying
$Z_{(\ell)}(G \times H) \le Z_{(\ell)}(G) \cdot Z_{(\ell)}(H)$. -/
theorem exists_connected_nonbipartite_submultiplicative {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      G.Connected ∧ H.Connected ∧ ¬ G.IsBipartite ∧ ¬ H.IsBipartite ∧
        leakyForcingNumber (G.tensorProd H) ℓ ≤
          leakyForcingNumber G ℓ * leakyForcingNumber H ℓ := by
  rcases eq_or_lt_of_le hℓ with rfl | h2
  · exact ⟨4, 4, SimpleGraph.pawGraph, SimpleGraph.pawGraph, connected_pawGraph,
      connected_pawGraph, not_isBipartite_pawGraph, not_isBipartite_pawGraph,
      leakyForcingNumber_pawGraph_tensor_pawGraph_one_lt.le⟩
  · exact ⟨3, 3, ⊤, ⊤, connected_top_fin_three, connected_top_fin_three,
      not_isBipartite_top_fin_three, not_isBipartite_top_fin_three,
      top3_tensor_top3_le_mul (by omega)⟩

end Submultiplicativity

end Papers.arxiv_2411_03178
