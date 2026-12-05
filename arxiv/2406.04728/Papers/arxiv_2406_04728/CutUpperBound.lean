module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TrianglePacking.Fractional
public import PaperLib.MeasureTheory.SetAlgebra.Decompositions
public import Papers.arxiv_2406_04728.CutFunctions
public import Papers.arxiv_2406_04728.CutTriangleFree

import Mathlib.Tactic.IntervalCases

/-!
# Upper Bounds on `‖d_w‖_+`, Complete Graphs, and Triangle-Packing Relaxations

Formalization of Section 7.2 (`\label{sec:triangle}`, lines 1008–1068) of
*Monotonic Decompositions of Submodular Set Functions* (`arXiv:2406.04728`) inside
`namespace Papers.«arxiv-2406.04728»`, under standard Lean axioms (`lem:complete`, `thm:upper`,
the `K₇ - e` gap remark, `cor:nu*`, and the `K₅` comparison).
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset

private lemma graphCut_one_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X : Set V) : 0 ≤ graphCut G (fun _ ↦ 1) X := by
  rw [graphCut_apply]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma supNormOn_graphCut_one_le_sumDecompMin {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (hne : ∃ φ₁ φ₂, IsSumDecompOn Set.univ (graphCut G (fun _ ↦ 1)) φ₁ φ₂) :
    supNormOn Set.univ (graphCut G (fun _ ↦ 1)) ≤
      sumDecompMin Set.univ (graphCut G (fun _ ↦ 1)) := by
  refine le_sumDecompMin_of_forall hne fun φ₁ φ₂ h ↦ supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
  rw [abs_of_nonneg (graphCut_one_nonneg G X)]
  exact (h.le_fst (Set.mem_univ ∅) (Set.mem_univ X)).trans
    (h.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X))

/-! ### 1. Discrete Concavity and Complete Graphs (`lem:complete`, Lemma 7.6) -/

section CompleteGraphs

/-- Any discretely concave `g : ℕ → ℝ` induces a submodular `X ↦ g X.ncard` on finite types. -/
theorem isSubmodularOn_comp_ncard_of_concave {V : Type*} [Finite V] {g : ℕ → ℝ}
    (hg : ∀ k : ℕ, g (k + 2) + g k ≤ 2 * g (k + 1)) :
    IsSubmodularOn Set.univ (fun X : Set V ↦ g X.ncard) := by
  rw [isSubmodularOn_univ_iff_singleton_insert]; intro X u hu v hv huv
  rw [Set.ncard_insert_of_notMem (by simp [huv, hu]), Set.ncard_insert_of_notMem hv,
    Set.ncard_insert_of_notMem hu]; linarith [hg X.ncard]

/-- For a complete graph on `V`, `d_1(X) = |X| * (|V| - |X|)`. -/
theorem graphCut_top_eq_ncard {V : Type*} [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj]
    (X : Set V) : graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1) X =
      (X.ncard : ℝ) * ((Fintype.card V : ℝ) - (X.ncard : ℝ)) := by
  classical
  rw [graphCut_one_eq_between_ncard]
  have hcard : ((⊤ : SimpleGraph V).between X Xᶜ).edgeSet.ncard = X.ncard * Xᶜ.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hbij : #(X.toFinset ×ˢ Xᶜ.toFinset) =
        #(((⊤ : SimpleGraph V).between X Xᶜ).edgeFinset) := by
      refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) ?_ (fun e he ↦ ?_)
      · simp only [Finset.mem_product, Set.mem_toFinset, Set.mem_compl_iff] at hp
        exact SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.between_adj.mpr ⟨fun h ↦ hp.2 (h ▸ hp.1), Or.inl hp⟩)
      · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        simp only [Finset.mem_product, Set.mem_toFinset, Set.mem_compl_iff] at h₁ h₂
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, False.elim (h₂.2 h₁.1)]
      · induction e using Sym2.ind with | _ a b =>
        obtain ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ :=
          SimpleGraph.between_adj.mp (SimpleGraph.mem_edgeFinset.mp he)
        · exact ⟨(a, b), Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr ha,
            Set.mem_toFinset.mpr hb⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr ha,
            Set.mem_toFinset.mpr hb⟩, Sym2.eq_swap⟩
    rw [← hbij, Finset.card_product, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
  have hle : X.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ X)
  rw [hcard, Set.ncard_compl, Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_sub hle]

/-- Increasing submodular component `φ₁` of the `1`-bounded decomposition for `K_n`. -/
noncomputable def topCutFst (V : Type*) [Fintype V] (X : Set V) : ℝ :=
  if X.ncard ≤ Fintype.card V / 2 then (X.ncard : ℝ) * ((Fintype.card V : ℝ) - X.ncard)
  else ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ))

/-- Definitional unfolding of `topCutFst`. -/
theorem topCutFst_def (V : Type*) [Fintype V] : topCutFst V = fun X ↦
    if X.ncard ≤ Fintype.card V / 2 then (X.ncard : ℝ) * ((Fintype.card V : ℝ) - X.ncard)
    else ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ)) := by
  rfl

@[simp, grind =]
theorem topCutFst_apply (V : Type*) [Fintype V] (X : Set V) : topCutFst V X =
    if X.ncard ≤ Fintype.card V / 2 then (X.ncard : ℝ) * ((Fintype.card V : ℝ) - X.ncard)
    else ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ)) := by
  rfl

/-- Decreasing submodular component `φ₂` of the `1`-bounded decomposition for `K_n`. -/
noncomputable def topCutSnd (V : Type*) [Fintype V] (X : Set V) : ℝ :=
  if X.ncard ≤ Fintype.card V / 2 then 0 else (X.ncard : ℝ) * ((Fintype.card V : ℝ) - X.ncard) -
    ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ))

/-- Definitional unfolding of `topCutSnd`. -/
theorem topCutSnd_def (V : Type*) [Fintype V] : topCutSnd V = fun X ↦
    if X.ncard ≤ Fintype.card V / 2 then 0 else (X.ncard : ℝ) * ((Fintype.card V : ℝ) - X.ncard) -
      ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ)) := by rfl

@[simp, grind =]
theorem topCutSnd_apply (V : Type*) [Fintype V] (X : Set V) : topCutSnd V X =
    if X.ncard ≤ Fintype.card V / 2 then 0 else (X.ncard : ℝ) * ((Fintype.card V : ℝ) - X.ncard) -
      ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ)) := by rfl

private def topCutVal (n k : ℕ) : ℝ := (k : ℝ) * ((n : ℝ) - k)
private def topCutMax (n : ℕ) : ℝ := ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - (n / 2 : ℕ))
private def topCutFstProf (n k : ℕ) : ℝ := if k ≤ n / 2 then topCutVal n k else topCutMax n
private def topCutSndProf (n k : ℕ) : ℝ := if k ≤ n / 2 then 0 else topCutVal n k - topCutMax n

private lemma topCutVal_concave (n k : ℕ) :
    topCutVal n (k + 2) + topCutVal n k ≤ 2 * topCutVal n (k + 1) := by
  simp only [topCutVal, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; linarith

private lemma topCutFstProf_monotone (n : ℕ) : Monotone (topCutFstProf n) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_; dsimp only [topCutFstProf]; split_ifs with h0 h1 h1
  · have h2k : 2 * (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
    simp only [topCutVal, Nat.cast_add, Nat.cast_one]; nlinarith
  · simp [show k = n / 2 by omega, topCutMax, topCutVal]
  · omega
  · exact le_rfl

private lemma topCutSndProf_antitone (n : ℕ) : Antitone (topCutSndProf n) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_; dsimp only [topCutSndProf]; split_ifs with h0 h1 h1
  · exact le_rfl
  · omega
  · have h2k : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * k + 1)
    have hmax : topCutMax n = topCutVal n k := by
      simp [topCutMax, topCutVal, show k = n / 2 by omega]
    rw [hmax]; simp only [topCutVal, Nat.cast_add, Nat.cast_one]; nlinarith
  · have h2k : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * k + 1)
    simp only [topCutVal, Nat.cast_add, Nat.cast_one]; nlinarith

private lemma topCutFstProf_concave (n k : ℕ) :
    topCutFstProf n (k + 2) + topCutFstProf n k ≤ 2 * topCutFstProf n (k + 1) := by
  by_cases h2 : k + 2 ≤ n / 2
  · simp only [topCutFstProf, h2, show k + 1 ≤ n / 2 by omega, show k ≤ n / 2 by omega, ↓reduceIte]
    exact topCutVal_concave n k
  · by_cases h1 : k + 1 ≤ n / 2
    · have hle := topCutFstProf_monotone n (Nat.le_succ k)
      simp only [topCutFstProf, h2, h1, show k ≤ n / 2 by omega, ↓reduceIte] at hle ⊢
      have hmax : topCutMax n = topCutVal n (k + 1) := by
        simp [topCutMax, topCutVal, show k + 1 = n / 2 by omega]
      linarith
    · by_cases h0 : k ≤ n / 2
      · have hmax : topCutMax n = topCutVal n k := by
          simp [topCutMax, topCutVal, show k = n / 2 by omega]
        simp only [topCutFstProf, h2, h1, h0, ↓reduceIte]; linarith
      · simp only [topCutFstProf, h2, h1, h0, ↓reduceIte]; linarith

private lemma topCutSndProf_concave (n k : ℕ) :
    topCutSndProf n (k + 2) + topCutSndProf n k ≤ 2 * topCutSndProf n (k + 1) := by
  have hc := topCutVal_concave n k
  by_cases h2 : k + 2 ≤ n / 2
  · simp [topCutSndProf, h2, show k + 1 ≤ n / 2 by omega, show k ≤ n / 2 by omega]
  · by_cases h1 : k + 1 ≤ n / 2
    · have hle := topCutSndProf_antitone n (Nat.le_succ (k + 1))
      simp only [topCutSndProf, h2, h1, show k ≤ n / 2 by omega, ↓reduceIte] at hle ⊢; linarith
    · by_cases h0 : k ≤ n / 2
      · have hmax : topCutMax n = topCutVal n k := by
          simp [topCutMax, topCutVal, show k = n / 2 by omega]
        simp only [topCutSndProf, h2, h1, h0, ↓reduceIte]; linarith
      · simp only [topCutSndProf, h2, h1, h0, ↓reduceIte]; linarith

/-- `⌊n / 2⌋ * (n - ⌊n / 2⌋) = ⌈n / 2⌉ * ⌊n / 2⌋`. -/
theorem topCutMax_eq_nat_mul (n : ℕ) :
    ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - (n / 2 : ℕ)) = (((n + 1) / 2 * (n / 2) : ℕ) : ℝ) := by
  rw [Nat.cast_mul, mul_comm]; congr 1
  have hR : (n : ℝ) = ((n + 1) / 2 : ℕ) + (n / 2 : ℕ) := by
    exact_mod_cast (by omega : n = (n + 1) / 2 + n / 2)
  linarith

/-- Evaluation of `topCutFst V` on `Set.univ`. -/
theorem topCutFst_univ (V : Type*) [Fintype V] : topCutFst V Set.univ =
    ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ)) := by
  rw [topCutFst_apply, Set.ncard_univ, Nat.card_eq_fintype_card]; split_ifs with h
  · simp [show Fintype.card V = 0 by omega]
  · rfl

/-- Explicit monotonic sum-decomposition of `graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1)`. -/
theorem isSumDecompOn_graphCut_top {V : Type*} [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    IsSumDecompOn Set.univ (graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1))
      (topCutFst V) (topCutSnd V) := by
  have hfst : topCutFst V = fun X : Set V ↦ topCutFstProf (Fintype.card V) X.ncard := by
    ext X; simp [topCutFst_apply, topCutFstProf, topCutVal, topCutMax]
  have hsnd : topCutSnd V = fun X : Set V ↦ topCutSndProf (Fintype.card V) X.ncard := by
    ext X; simp [topCutSnd_apply, topCutSndProf, topCutVal, topCutMax]
  refine ⟨?_, ?_, ?_, ?_, by simp [topCutFst_apply], by simp [topCutSnd_apply], fun X _ ↦ ?_⟩
  · rw [hfst]; exact isSubmodularOn_comp_ncard_of_concave (topCutFstProf_concave _)
  · rw [hsnd]; exact isSubmodularOn_comp_ncard_of_concave (topCutSndProf_concave _)
  · intro X _ Y _ hXY; rw [hfst]; exact topCutFstProf_monotone _ (Set.ncard_le_ncard hXY)
  · intro X _ Y _ hXY; rw [hsnd]; exact topCutSndProf_antitone _ (Set.ncard_le_ncard hXY)
  · rw [graphCut_top_eq_ncard, topCutFst_apply, topCutSnd_apply]; split_ifs <;> ring

/-- Exact sup-norm of the unweighted complete-graph cut function (`lem:complete`). -/
theorem supNormOn_graphCut_top {V : Type*} [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    supNormOn Set.univ (graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1)) =
      ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ)) := by
  classical
  let n := Fintype.card V
  refine le_antisymm (supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_) ?_
  · rw [abs_of_nonneg (graphCut_one_nonneg ⊤ X)]
    exact ((isSumDecompOn_graphCut_top.le_fst (Set.mem_univ ∅) (Set.mem_univ X)).trans
      (isSumDecompOn_graphCut_top.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ)
        (Set.subset_univ X))).trans_eq (topCutFst_univ V)
  · obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (show n / 2 ≤ Finset.univ.card by simp [n]; omega)
    have hval : graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1) (S : Set V) =
        ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - (n / 2 : ℕ)) := by
      rw [graphCut_top_eq_ncard, Set.ncard_coe_finset, hSc]
    exact hval ▸ (le_abs_self _).trans
      (abs_le_supNormOn (isBoundedOn_univ_of_finite _) (Set.mem_univ (S : Set V)))

/-- Product form `(((n + 1) / 2 * (n / 2) : ℕ) : ℝ)` for `supNormOn` of a complete graph. -/
theorem supNormOn_graphCut_top_eq_mul {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    supNormOn Set.univ (graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1)) =
      (((Fintype.card V + 1) / 2 * (Fintype.card V / 2) : ℕ) : ℝ) :=
  supNormOn_graphCut_top.trans (topCutMax_eq_nat_mul _)

/-- Lemma 7.6 (`\label{lem:complete}`): `d_{K_n}` admits a `1`-bounded monotonic
sum-decomposition. -/
theorem isCBoundedSumDecompOn_one_graphCut_top {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] : IsCBoundedSumDecompOn Set.univ 1
      (graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1)) (topCutFst V) (topCutSnd V) := by
  have hdec := isSumDecompOn_graphCut_top (V := V)
  have hup : ∀ X : Set V, topCutFst V X ≤ topCutFst V Set.univ := fun X ↦
    hdec.monotoneOn_fst (Set.mem_univ X) (Set.mem_univ Set.univ) (Set.subset_univ X)
  refine ⟨hdec, isBoundedOn_univ_of_finite _, isBoundedOn_univ_of_finite _, ?_, ?_⟩
  · rw [one_mul, supNormOn_graphCut_top, ← topCutFst_univ V]
    refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    rw [abs_of_nonneg (hdec.monotoneOn_fst.nonneg_of_empty_eq_zero (Set.mem_univ ∅) hdec.fst_empty
      (Set.mem_univ X))]; exact hup X
  · rw [one_mul, supNormOn_graphCut_top, ← topCutFst_univ V]
    refine supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_
    rw [abs_of_nonpos (hdec.antitoneOn_snd.nonpos_of_empty_eq_zero (Set.mem_univ ∅) hdec.snd_empty
      (Set.mem_univ X))]
    linarith [hdec.apply (Set.mem_univ X), hup X, graphCut_one_nonneg (⊤ : SimpleGraph V) X]

/-- Exact extremal decomposition norm `‖d_{K_n}‖_+ = ⌊n / 2⌋ * (n - ⌊n / 2⌋)`. -/
theorem sumDecompMin_graphCut_top {V : Type*} [Fintype V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1)) =
      ((Fintype.card V / 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (Fintype.card V / 2 : ℕ)) := by
  have hdec := isSumDecompOn_graphCut_top (V := V)
  have hup := (sumDecompMin_le_of_isSumDecompOn isSetAlgebra_univ hdec).trans_eq (topCutFst_univ V)
  have hlo := supNormOn_graphCut_one_le_sumDecompMin (⊤ : SimpleGraph V) ⟨_, _, hdec⟩
  rw [supNormOn_graphCut_top] at hlo; exact le_antisymm hup hlo

/-- Product form `‖d_{K_n}‖_+ = ⌈n / 2⌉ * ⌊n / 2⌋` for complete graphs. -/
theorem sumDecompMin_graphCut_top_eq_mul {V : Type*} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph V) (fun _ ↦ 1)) =
      (((Fintype.card V + 1) / 2 * (Fintype.card V / 2) : ℕ) : ℝ) :=
  sumDecompMin_graphCut_top.trans (topCutMax_eq_nat_mul _)

end CompleteGraphs

/-! ### 2. Clique-Covering Upper Bound (`thm:upper`, Theorem 7.7) -/

section CliqueCoveringUpperBound

/-- Finset of all nonempty vertex cliques of `G`. -/
def cliqueFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter fun K : Finset V ↦ K.Nonempty ∧ G.IsClique (K : Set V)

/-- Definitional unfolding of `cliqueFinset`. -/
theorem cliqueFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : cliqueFinset G =
      Finset.univ.filter fun K : Finset V ↦ K.Nonempty ∧ G.IsClique (K : Set V) := by rfl

@[simp, grind =]
theorem mem_cliqueFinset_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {K : Finset V} :
    K ∈ cliqueFinset G ↔ K.Nonempty ∧ G.IsClique (K : Set V) := by simp [cliqueFinset_def]

/-- Objective coefficient `⌈|K| / 2⌉ * ⌊|K| / 2⌋` of a clique `K` in Theorem 7.7. -/
def cliqueDecompUpperObj {V : Type*} (K : Finset V) : ℝ :=
  (((K.card + 1) / 2 * (K.card / 2) : ℕ) : ℝ)

/-- Definitional unfolding of `cliqueDecompUpperObj`. -/
theorem cliqueDecompUpperObj_def {V : Type*} (K : Finset V) :
    cliqueDecompUpperObj K = (((K.card + 1) / 2 * (K.card / 2) : ℕ) : ℝ) := by rfl

/-- Equivalent `⌊|K| / 2⌋ * (|K| - ⌊|K| / 2⌋)` form of `cliqueDecompUpperObj`. -/
theorem cliqueDecompUpperObj_eq {V : Type*} (K : Finset V) :
    cliqueDecompUpperObj K = ((K.card / 2 : ℕ) : ℝ) * ((K.card : ℝ) - (K.card / 2 : ℕ)) := by
  rw [cliqueDecompUpperObj_def]; exact (topCutMax_eq_nat_mul K.card).symm

/-- Nonnegativity of `cliqueDecompUpperObj`. -/
theorem cliqueDecompUpperObj_nonneg {V : Type*} (K : Finset V) :
    0 ≤ cliqueDecompUpperObj K := by rw [cliqueDecompUpperObj_def]; exact Nat.cast_nonneg _

private lemma isSumDecompOn_preimage {V W : Type*} (ι : W → V) {g ψ₁ ψ₂ : Set W → ℝ}
    (h : IsSumDecompOn Set.univ g ψ₁ ψ₂) : IsSumDecompOn Set.univ (fun X ↦ g (ι ⁻¹' X))
      (fun X ↦ ψ₁ (ι ⁻¹' X)) (fun X ↦ ψ₂ (ι ⁻¹' X)) :=
  ⟨fun A _ B _ ↦ by simpa only [Set.preimage_union, Set.preimage_inter] using
      h.isSubmodularOn_fst (Set.mem_univ _) (Set.mem_univ _),
   fun A _ B _ ↦ by simpa only [Set.preimage_union, Set.preimage_inter] using
      h.isSubmodularOn_snd (Set.mem_univ _) (Set.mem_univ _),
   fun _ _ _ _ hAB ↦ h.monotoneOn_fst (Set.mem_univ _) (Set.mem_univ _) (Set.preimage_mono hAB),
   fun _ _ _ _ hAB ↦ h.antitoneOn_snd (Set.mem_univ _) (Set.mem_univ _) (Set.preimage_mono hAB),
   by simpa using h.fst_empty, by simpa using h.snd_empty, fun X _ ↦ h.apply (Set.mem_univ _)⟩

private lemma isSumDecompOn_finset_sum {α V : Type*} (S : Finset α)
    (f f₁ f₂ : α → Set V → ℝ) (h : ∀ a ∈ S, IsSumDecompOn Set.univ (f a) (f₁ a) (f₂ a)) :
    IsSumDecompOn Set.univ (∑ a ∈ S, f a) (∑ a ∈ S, f₁ a) (∑ a ∈ S, f₂ a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (⟨isSubmodularOn_const _ 0, isSubmodularOn_const _ 0, monotoneOn_const,
      antitoneOn_const, rfl, rfl, fun _ _ ↦ by simp⟩ : IsSumDecompOn Set.univ (0 : Set V → ℝ) 0 0)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma graphCut_top_subtype_eq {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {K : Finset V} (hK : K ∈ cliqueFinset G) (X : Set V) :
    graphCut (⊤ : SimpleGraph ↥K) (fun _ ↦ 1) ((Subtype.val : ↥K → V) ⁻¹' X) = by classical
      exact ∑ e ∈ G.edgeFinset with e ∈ K.sym2, if isCutEdge X e then (1 : ℝ) else 0 := by
  classical
  have hcl : G.IsClique (K : Set V) := (mem_cliqueFinset_iff.mp hK).2
  let KX : Finset V := K.filter (· ∈ X); let KXc : Finset V := K.filter (· ∉ X)
  have hncard : ((Subtype.val : ↥K → V) ⁻¹' X).ncard = KX.card := by
    rw [Set.ncard_eq_toFinset_card']
    exact Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨u.2, by simpa using hu⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩, by simp [(Finset.mem_filter.mp hv).2], rfl⟩)
  have hbij : #(KX ×ˢ KXc) = #((G.edgeFinset.filter (· ∈ K.sym2)).filter (isCutEdge X)) := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) ?_ (fun e he ↦ ?_)
    · simp only [Finset.mem_product, KX, KXc, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        (hcl hp.1.1 hp.2.1 (fun h ↦ hp.2.2 (h ▸ hp.1.2))),
        Finset.mk_mem_sym2_iff.mpr ⟨hp.1.1, hp.2.1⟩⟩,
        (isCutEdge_mk_iff X p.1 p.2).mpr (Or.inl ⟨hp.1.2, hp.2.2⟩)⟩
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      simp only [Finset.mem_product, KX, KXc, Finset.mem_filter] at h₁ h₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, False.elim (h₂.2.2 h₁.1.2)]
    · induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, isCutEdge_mk_iff] at he
      rcases he.2 with ⟨haX, hbX⟩ | ⟨haX, hbX⟩
      exacts [⟨(a, b), by simp [KX, KXc, he.1.2, haX, hbX], rfl⟩,
        ⟨(b, a), by simp [KX, KXc, he.1.2, haX, hbX], Sym2.eq_swap⟩]
  have hsum : (∑ e ∈ G.edgeFinset with e ∈ K.sym2, if isCutEdge X e then (1 : ℝ) else 0) =
      (#((G.edgeFinset.filter (· ∈ K.sym2)).filter (isCutEdge X)) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_sum : KX.card + KXc.card = K.card :=
    Finset.card_filter_add_card_filter_not (s := K) (· ∈ X)
  have hKXcR : (KXc.card : ℝ) = (K.card : ℝ) - (KX.card : ℝ) := by
    rw [show KXc.card = K.card - KX.card by omega, Nat.cast_sub (by omega)]
  rw [graphCut_top_eq_ncard, hncard, Fintype.card_coe, hsum, ← hbij, Finset.card_product,
    Nat.cast_mul, hKXcR]

/-- Explicit monotonic sum-decomposition realizing the clique-covering bound of Theorem 7.7. -/
theorem exists_isSumDecompOn_graphCut_cliqueDecomp {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℝ} {z : Finset V → ℝ}
    (hz0 : ∀ K ∈ cliqueFinset G, 0 ≤ z K)
    (hze : ∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = w e) :
    ∃ φ₁ φ₂ : Set V → ℝ, IsSumDecompOn Set.univ (graphCut G w) φ₁ φ₂ ∧
      φ₁ Set.univ = ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * z K := by
  classical
  let dK : Finset V → Set V → ℝ := fun K X ↦
    graphCut (⊤ : SimpleGraph ↥K) (fun _ ↦ 1) ((Subtype.val : ↥K → V) ⁻¹' X)
  let f1 : Finset V → Set V → ℝ := fun K X ↦ topCutFst ↥K ((Subtype.val : ↥K → V) ⁻¹' X)
  let f2 : Finset V → Set V → ℝ := fun K X ↦ topCutSnd ↥K ((Subtype.val : ↥K → V) ⁻¹' X)
  have hsum := isSumDecompOn_finset_sum (cliqueFinset G) (fun K ↦ z K • dK K)
    (fun K ↦ z K • f1 K) (fun K ↦ z K • f2 K) fun K hK ↦
    (isSumDecompOn_preimage (Subtype.val : ↥K → V) isSumDecompOn_graphCut_top).smul (hz0 K hK)
  have hd_eq : (∑ K ∈ cliqueFinset G, z K • dK K) = graphCut G w := by
    ext X; rw [Finset.sum_apply, graphCut_apply]; simp_rw [Pi.smul_apply, smul_eq_mul, dK]
    calc
      ∑ K ∈ cliqueFinset G, z K * graphCut (⊤ : SimpleGraph ↥K) (fun _ ↦ 1)
          ((Subtype.val : ↥K → V) ⁻¹' X)
        = ∑ K ∈ cliqueFinset G, ∑ e ∈ G.edgeFinset,
            if e ∈ K.sym2 then (if isCutEdge X e then z K else 0) else 0 :=
          Finset.sum_congr rfl fun K hK ↦ by
            rw [graphCut_top_subtype_eq G hK X, Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      _ = ∑ e ∈ G.edgeFinset, ∑ K ∈ cliqueFinset G,
            if e ∈ K.sym2 then (if isCutEdge X e then z K else 0) else 0 := Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, if isCutEdge X e then w e else 0 :=
          Finset.sum_congr rfl fun e he ↦ by
            by_cases hcut : isCutEdge X e
            · simp only [hcut, ↓reduceIte, ← Finset.sum_filter]; exact hze e he
            · simp [hcut]
  rw [hd_eq] at hsum
  refine ⟨∑ K ∈ cliqueFinset G, z K • f1 K, ∑ K ∈ cliqueFinset G, z K • f2 K, hsum, ?_⟩
  rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun K _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, f1, Set.preimage_univ, topCutFst_univ, Fintype.card_coe]
    rw [cliqueDecompUpperObj_eq, mul_comm]

/-- For any feasible clique covering `z` of edge weights `w`,
`‖d_w‖_+ ≤ ∑ K, ⌈|K| / 2⌉ * ⌊|K| / 2⌋ * z(K)`. -/
theorem sumDecompMin_graphCut_le_cliqueDecomp_of_feasible {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (w : Sym2 V → ℝ) {z : Finset V → ℝ}
    (hz0 : ∀ K ∈ cliqueFinset G, 0 ≤ z K)
    (hze : ∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = w e) :
    sumDecompMin Set.univ (graphCut G w) ≤ ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * z K := by
  obtain ⟨φ₁, φ₂, hdec, huniv⟩ := exists_isSumDecompOn_graphCut_cliqueDecomp G hz0 hze
  exact (sumDecompMin_le_of_isSumDecompOn isSetAlgebra_univ hdec).trans_eq huniv

private noncomputable def edgeLift {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (f : Sym2 V → ℝ) (K : Finset V) : ℝ :=
  if K.card = 2 then ∑ e ∈ G.edgeFinset with e.toFinset = K, f e else 0

private lemma toFinset_mem_cliqueFinset {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e.toFinset ∈ cliqueFinset G ∧ e.toFinset.card = 2 ∧ e ∈ e.toFinset.sym2 := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he; rw [Sym2.toFinset_mk_eq]
  refine ⟨mem_cliqueFinset_iff.mpr ⟨⟨u, Finset.mem_insert_self u {v}⟩, by
      simpa using SimpleGraph.isClique_pair.mpr fun _ ↦ hadj⟩,
    Finset.card_pair hadj.ne, Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_insert_self u {v},
      Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩⟩

private lemma edge_toFinset_eq_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ G.edgeFinset) (h₂ : e₂ ∈ G.edgeFinset) :
    e₁.toFinset = e₂.toFinset ↔ e₁ = e₂ := by
  refine ⟨fun heq ↦ ?_, congrArg Sym2.toFinset⟩
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ u v =>
  have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp h₁).ne; simp only [Sym2.toFinset_mk_eq] at heq
  have ha : a = u ∨ a = v := by
    simpa using (heq ▸ Finset.mem_insert_self a {b} : a ∈ ({u, v} : Finset V))
  have hb : b = u ∨ b = v := by
    simpa using (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b) :
      b ∈ ({u, v} : Finset V))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [(hab rfl).elim, rfl, Sym2.eq_swap, (hab rfl).elim]

private lemma edgeLift_nonneg {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {f : Sym2 V → ℝ} (hf : ∀ e ∈ G.edgeFinset, 0 ≤ f e) (K : Finset V) :
    0 ≤ edgeLift G f K := by
  dsimp only [edgeLift]; split_ifs
  exacts [Finset.sum_nonneg fun e he ↦ hf e (Finset.mem_filter.mp he).1, le_rfl]

private lemma sum_cliqueFinset_edgeLift_mem {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (f : Sym2 V → ℝ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (∑ K ∈ cliqueFinset G with e ∈ K.sym2, edgeLift G f K) = f e := by
  obtain ⟨he_cl, he_c, he_sym⟩ := toFinset_mem_cliqueFinset he
  have huniq : ∀ K ∈ cliqueFinset G, e ∈ K.sym2 → K.card = 2 → K = e.toFinset := by
    intro K _ heK hKc; induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv⟩ := Finset.mk_mem_sym2_iff.mp heK; rw [Sym2.toFinset_mk_eq]
    exact (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hu, hv])
      (by rw [hKc, Finset.card_pair (SimpleGraph.mem_edgeFinset.mp he).ne])).symm
  refine (Finset.sum_eq_single_of_mem e.toFinset (Finset.mem_filter.mpr ⟨he_cl, he_sym⟩)
    fun K hK hne ↦ ?_).trans ?_
  · by_cases h2 : K.card = 2
    · exact absurd (huniq K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2 h2) hne
    · dsimp only [edgeLift]; exact ite_eq_right_iff.mpr fun h ↦ absurd h h2
  · dsimp only [edgeLift]; rw [ite_eq_left_iff.mpr fun h ↦ absurd he_c h]
    exact Finset.sum_eq_single_of_mem e (Finset.mem_filter.mpr ⟨he, rfl⟩) fun e' he' hne ↦
      absurd ((edge_toFinset_eq_iff (Finset.mem_filter.mp he').1 he).mp
        (Finset.mem_filter.mp he').2) hne

private lemma sum_cliqueFinset_card_two_edgeLift {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    (∑ K ∈ cliqueFinset G with K.card = 2, edgeLift G f K) = ∑ e ∈ G.edgeFinset, f e := by
  calc
    ∑ K ∈ cliqueFinset G with K.card = 2, edgeLift G f K
      = ∑ K ∈ (cliqueFinset G).filter (·.card = 2),
          ∑ e ∈ G.edgeFinset, if K = e.toFinset then f e else 0 :=
          Finset.sum_congr rfl fun K hK ↦ by
            dsimp only [edgeLift]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hK).2 h, Finset.sum_filter]
            exact Finset.sum_congr rfl fun e _ ↦ by simp [eq_comm]
    _ = ∑ e ∈ G.edgeFinset, ∑ K ∈ (cliqueFinset G).filter (·.card = 2),
          if K = e.toFinset then f e else 0 := Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset, f e := Finset.sum_congr rfl fun e he ↦ by
          obtain ⟨he_cl, he_c, _⟩ := toFinset_mem_cliqueFinset he
          rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
            absurd (Finset.mem_filter.mpr ⟨he_cl, he_c⟩) h]

/-- Nonemptiness of the Theorem 7.7 feasible clique-covering objective set. -/
theorem cliqueDecompUpperSet_nonempty {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    {v : ℝ | ∃ z : Finset V → ℝ, (∀ K ∈ cliqueFinset G, 0 ≤ z K) ∧
      (∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = w e) ∧
      v = ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * z K}.Nonempty :=
  ⟨_, edgeLift G w, fun K _ ↦ edgeLift_nonneg G hw K,
    fun _ he ↦ sum_cliqueFinset_edgeLift_mem G w he, rfl⟩

/-- Lower boundedness (`0 ≤ v`) of the Theorem 7.7 feasible clique-covering objective set. -/
theorem bddBelow_cliqueDecompUpperSet {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    BddBelow {v : ℝ | ∃ z : Finset V → ℝ, (∀ K ∈ cliqueFinset G, 0 ≤ z K) ∧
      (∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = w e) ∧
      v = ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * z K} :=
  ⟨0, by rintro _ ⟨z, hz0, _, rfl⟩; exact Finset.sum_nonneg fun K hK ↦
    mul_nonneg (cliqueDecompUpperObj_nonneg K) (hz0 K hK)⟩

/-- Theorem 7.7 (`\label{thm:upper}`): `‖d_w‖_+` is bounded above by the infimum of
`∑ K ∈ 𝒦, ⌈|K| / 2⌉ * ⌊|K| / 2⌋ * z(K)` over all nonnegative clique coverings `z` of `w`. -/
theorem sumDecompMin_graphCut_le_sInf_cliqueDecomp {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    sumDecompMin Set.univ (graphCut G w) ≤
      sInf {v : ℝ | ∃ z : Finset V → ℝ, (∀ K ∈ cliqueFinset G, 0 ≤ z K) ∧
        (∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = w e) ∧
        v = ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * z K} := by
  refine le_csInf (cliqueDecompUpperSet_nonempty G hw) ?_
  rintro _ ⟨z, hz0, hze, rfl⟩; exact sumDecompMin_graphCut_le_cliqueDecomp_of_feasible G w hz0 hze

end CliqueCoveringUpperBound

/-! ### 3. Strict Gap on `K₇ - e` (`decomposition.tex:1034`) -/

section K7MinusEdge

/-- The graph `K₇ - e` on `Fin 7`, obtained by deleting edge `s(0, 1)` from `K₇`. -/
def k7MinusEdge : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `k7MinusEdge`. -/
theorem k7MinusEdge_def (u v : Fin 7) :
    k7MinusEdge.Adj u v = (u ≠ v ∧ s(u, v) ≠ s(0, 1)) := by rfl

@[simp, grind =]
theorem k7MinusEdge_adj_iff (u v : Fin 7) :
    k7MinusEdge.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 1) := by rfl

instance instDecidableRelK7MinusEdgeAdj : DecidableRel k7MinusEdge.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ s(u, v) ≠ s(0, 1)) (k7MinusEdge_adj_iff u v).symm

/-- Cut function of `K₇ - e` as `K₇` minus the deleted edge `s(0, 1)`. -/
theorem graphCut_k7MinusEdge_eq (X : Set (Fin 7)) :
    graphCut k7MinusEdge (fun _ ↦ 1) X = graphCut (⊤ : SimpleGraph (Fin 7)) (fun _ ↦ 1) X -
      by classical exact if isCutEdge X s(0, 1) then 1 else 0 := by
  classical
  have hedge : k7MinusEdge.edgeFinset = (⊤ : SimpleGraph (Fin 7)).edgeFinset.erase s(0, 1) := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
  have hmem : s(0, 1) ∈ (⊤ : SimpleGraph (Fin 7)).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; decide
  rw [graphCut_apply, graphCut_apply, hedge]; exact Finset.sum_erase_eq_sub hmem

private def k7CutVal (a b : ℕ) : ℝ :=
  ((a + b : ℕ) : ℝ) * (7 - (a + b : ℕ)) - (if a = 1 then 1 else 0)
private def k7FstVal (a b : ℕ) : ℝ := if a + b ≤ 3 then k7CutVal a b else 12
private def k7SndVal (a b : ℕ) : ℝ := if a + b ≤ 3 then 0 else k7CutVal a b - 12
private noncomputable def k7CutFst (X : Set (Fin 7)) : ℝ :=
  if X.ncard ≤ 3 then graphCut k7MinusEdge (fun _ ↦ 1) X else 12
private noncomputable def k7CutSnd (X : Set (Fin 7)) : ℝ :=
  if X.ncard ≤ 3 then 0 else graphCut k7MinusEdge (fun _ ↦ 1) X - 12

private lemma isCutEdge_pair01_iff (X : Set (Fin 7)) :
    isCutEdge X s(0, 1) ↔ (X ∩ ({0, 1} : Set (Fin 7))).ncard = 1 := by
  rw [isCutEdge_mk_iff]; by_cases h0 : (0 : Fin 7) ∈ X <;> by_cases h1 : (1 : Fin 7) ∈ X
  · have h : X ∩ ({0, 1} : Set (Fin 7)) = (({0, 1} : Finset (Fin 7)) : Set (Fin 7)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx.elim (fun e ↦ e ▸ h0) (fun e ↦ e ▸ h1), hx⟩⟩
    rw [h, Set.ncard_coe_finset, Finset.card_pair (by decide : (0 : Fin 7) ≠ 1)]; simp [h0, h1]
  · have h : X ∩ ({0, 1} : Set (Fin 7)) = {0} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hx01⟩ ↦ hx01.elim id (fun h' ↦ (h1 (h' ▸ hx)).elim),
        fun hx ↦ ⟨hx ▸ h0, Or.inl hx⟩⟩
    rw [h, Set.ncard_singleton]; simp [h0, h1]
  · have h : X ∩ ({0, 1} : Set (Fin 7)) = {1} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hx01⟩ ↦ hx01.elim (fun h' ↦ (h0 (h' ▸ hx)).elim) id,
        fun hx ↦ ⟨hx ▸ h1, Or.inr hx⟩⟩
    rw [h, Set.ncard_singleton]; simp [h0, h1]
  · have h : X ∩ ({0, 1} : Set (Fin 7)) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx (rfl | rfl) <;> [exact h0 hx; exact h1 hx]
    rw [h, Set.ncard_empty]; simp [h0, h1]

private lemma k7_ab_bounds (X : Set (Fin 7)) :
    (X ∩ ({0, 1} : Set (Fin 7))).ncard ≤ 2 ∧ (X \ ({0, 1} : Set (Fin 7))).ncard ≤ 5 ∧
      (X ∩ ({0, 1} : Set (Fin 7))).ncard + (X \ ({0, 1} : Set (Fin 7))).ncard = X.ncard := by
  have h2 : ({0, 1} : Set (Fin 7)).ncard = 2 := by
    rw [show ({0, 1} : Set (Fin 7)) = (({0, 1} : Finset (Fin 7)) : Set (Fin 7)) by simp,
      Set.ncard_coe_finset]; decide
  have hc : ({0, 1} : Set (Fin 7))ᶜ.ncard = 5 := by
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin, h2]
  exact ⟨h2 ▸ Set.ncard_le_ncard Set.inter_subset_right,
    hc ▸ Set.ncard_le_ncard (fun _ hx ↦ Set.mem_compl hx.2),
    Set.ncard_inter_add_ncard_sdiff_eq_ncard X {0, 1}⟩

private lemma graphCut_k7MinusEdge_eq_val (X : Set (Fin 7)) : graphCut k7MinusEdge (fun _ ↦ 1) X =
    k7CutVal (X ∩ ({0, 1} : Set (Fin 7))).ncard (X \ ({0, 1} : Set (Fin 7))).ncard := by
  classical
  rw [graphCut_k7MinusEdge_eq, graphCut_top_eq_ncard, Fintype.card_fin, isCutEdge_pair01_iff,
    ← (k7_ab_bounds X).2.2]; simp [k7CutVal]

private lemma k7CutFst_eq_val (X : Set (Fin 7)) : k7CutFst X =
    k7FstVal (X ∩ ({0, 1} : Set (Fin 7))).ncard (X \ ({0, 1} : Set (Fin 7))).ncard := by
  dsimp [k7CutFst, k7FstVal]; rw [graphCut_k7MinusEdge_eq_val, (k7_ab_bounds X).2.2]

private lemma k7CutSnd_eq_val (X : Set (Fin 7)) : k7CutSnd X =
    k7SndVal (X ∩ ({0, 1} : Set (Fin 7))).ncard (X \ ({0, 1} : Set (Fin 7))).ncard := by
  dsimp [k7CutSnd, k7SndVal]; rw [graphCut_k7MinusEdge_eq_val, (k7_ab_bounds X).2.2]

private lemma k7_insert_ab {X : Set (Fin 7)} {u : Fin 7} (hu : u ∉ X) :
    (insert u X ∩ ({0, 1} : Set (Fin 7))).ncard = (if u ∈ ({0, 1} : Set (Fin 7)) then
      (X ∩ ({0, 1} : Set (Fin 7))).ncard + 1 else (X ∩ ({0, 1} : Set (Fin 7))).ncard) ∧
    (insert u X \ ({0, 1} : Set (Fin 7))).ncard = (if u ∈ ({0, 1} : Set (Fin 7)) then
      (X \ ({0, 1} : Set (Fin 7))).ncard else (X \ ({0, 1} : Set (Fin 7))).ncard + 1) := by
  by_cases h : u ∈ ({0, 1} : Set (Fin 7))
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      Set.insert_inter_of_mem h, Set.insert_sdiff_of_mem _ h]
    exact ⟨Set.ncard_insert_of_notMem (fun hx ↦ hu hx.1) (Set.toFinite _), rfl⟩
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      Set.insert_inter_of_notMem h, Set.insert_sdiff_of_notMem _ h]
    exact ⟨rfl, Set.ncard_insert_of_notMem (fun hx ↦ hu hx.1) (Set.toFinite _)⟩

private lemma k7_submodular_of_val {f : Set (Fin 7) → ℝ} {val : ℕ → ℕ → ℝ}
    (hval : ∀ X : Set (Fin 7),
      f X = val (X ∩ ({0, 1} : Set (Fin 7))).ncard (X \ ({0, 1} : Set (Fin 7))).ncard)
    (haa : ∀ {b}, b ≤ 5 → val 2 b + val 0 b ≤ val 1 b + val 1 b)
    (hab : ∀ {a b}, a ≤ 1 → b ≤ 4 →
      val (a + 1) (b + 1) + val a b ≤ val (a + 1) b + val a (b + 1))
    (hbb : ∀ {a b}, a ≤ 2 → b ≤ 3 →
      val a (b + 2) + val a b ≤ val a (b + 1) + val a (b + 1)) : IsSubmodularOn Set.univ f := by
  rw [isSubmodularOn_univ_iff_singleton_insert]; intro X u hu v hv huv; simp only [hval]
  obtain ⟨ha, hb, _⟩ := k7_ab_bounds X; have hu' : u ∉ insert v X := by simp [huv, hu]
  obtain ⟨hau, hbu⟩ := k7_insert_ab hu; obtain ⟨hav, hbv⟩ := k7_insert_ab hv
  obtain ⟨hauv, hbuv⟩ := k7_insert_ab hu'
  by_cases hu01 : u ∈ ({0, 1} : Set (Fin 7)) <;> by_cases hv01 : v ∈ ({0, 1} : Set (Fin 7)) <;>
    simp only [hu01, hv01, ↓reduceIte] at hau hbu hav hbv hauv hbuv <;>
    rw [hauv, hbuv, hav, hbv, hau, hbu]
  · have ha0 : (X ∩ ({0, 1} : Set (Fin 7))).ncard = 0 := by
      have : X ∩ ({0, 1} : Set (Fin 7)) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; intro hx hx01
        rcases hu01 with rfl | rfl <;> rcases hv01 with rfl | rfl
        · exact huv rfl
        · exact hx01.elim (fun h ↦ hu (h ▸ hx)) (fun h ↦ hv (h ▸ hx))
        · exact hx01.elim (fun h ↦ hv (h ▸ hx)) (fun h ↦ hu (h ▸ hx))
        · exact huv rfl
      rw [this, Set.ncard_empty]
    rw [ha0]; exact haa hb
  · exact hab (by have h' := (k7_ab_bounds (insert u X)).1; rw [hau] at h'; omega)
      (by have h' := (k7_ab_bounds (insert v X)).2.1; rw [hbv] at h'; omega)
  · have ha1 : (X ∩ ({0, 1} : Set (Fin 7))).ncard ≤ 1 := by
      have h' := (k7_ab_bounds (insert v X)).1; rw [hav] at h'; omega
    have hb4 : (X \ ({0, 1} : Set (Fin 7))).ncard ≤ 4 := by
      have h' := (k7_ab_bounds (insert u X)).2.1; rw [hbu] at h'; omega
    linarith [hab ha1 hb4]
  · exact hbb ha (by have h' := (k7_ab_bounds (insert u (insert v X))).2.1; rw [hbuv] at h'; omega)

private lemma k7_monotone_of_val {f : Set (Fin 7) → ℝ} {val : ℕ → ℕ → ℝ}
    (hval : ∀ X : Set (Fin 7),
      f X = val (X ∩ ({0, 1} : Set (Fin 7))).ncard (X \ ({0, 1} : Set (Fin 7))).ncard)
    (ha : ∀ {a b}, a ≤ 1 → b ≤ 5 → val a b ≤ val (a + 1) b)
    (hb : ∀ {a b}, a ≤ 2 → b ≤ 4 → val a b ≤ val a (b + 1)) : MonotoneOn f Set.univ := by
  let v' : ℕ → ℕ → ℝ := fun a b ↦ val (min a 2) (min b 5)
  have hma : ∀ b, Monotone (fun a ↦ v' a b) := fun b ↦ monotone_nat_of_le_succ fun a ↦ by
    dsimp [v']; by_cases h : a + 1 ≤ 2
    · rw [show min a 2 = a by omega, show min (a + 1) 2 = a + 1 by omega]
      exact ha (by omega) (Nat.min_le_right b 5)
    · rw [show min a 2 = 2 by omega, show min (a + 1) 2 = 2 by omega]
  have hmb : ∀ a, Monotone (fun b ↦ v' a b) := fun a ↦ monotone_nat_of_le_succ fun b ↦ by
    dsimp [v']; by_cases h : b + 1 ≤ 5
    · rw [show min b 5 = b by omega, show min (b + 1) 5 = b + 1 by omega]
      exact hb (Nat.min_le_right a 2) (by omega)
    · rw [show min b 5 = 5 by omega, show min (b + 1) 5 = 5 by omega]
  intro X _ Y _ hXY; simp only [hval]
  obtain ⟨haX, hbX, _⟩ := k7_ab_bounds X; obtain ⟨haY, hbY, _⟩ := k7_ab_bounds Y
  have h1 : v' (X ∩ {0, 1}).ncard (X \ {0, 1}).ncard =
      val (X ∩ {0, 1}).ncard (X \ {0, 1}).ncard := by
    simp [v', Nat.min_eq_left haX, Nat.min_eq_left hbX]
  have h2 : v' (Y ∩ {0, 1}).ncard (Y \ {0, 1}).ncard =
      val (Y ∩ {0, 1}).ncard (Y \ {0, 1}).ncard := by
    simp [v', Nat.min_eq_left haY, Nat.min_eq_left hbY]
  rw [← h1, ← h2]
  exact (hma _ (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hXY) (Set.toFinite _))).trans
    (hmb _ (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left hXY) (Set.toFinite _)))

private lemma graphCut_k7MinusEdge_012 :
    graphCut k7MinusEdge (fun _ ↦ 1) ({0, 1, 2} : Set (Fin 7)) = 12 := by
  classical
  rw [graphCut_k7MinusEdge_eq, graphCut_top_eq_ncard, Fintype.card_fin]
  have hc : ({0, 1, 2} : Set (Fin 7)).ncard = 3 := by
    rw [show ({0, 1, 2} : Set (Fin 7)) = (({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7)) by simp,
      Set.ncard_coe_finset]; decide
  have hno : ¬ isCutEdge ({0, 1, 2} : Set (Fin 7)) s(0, 1) := by rw [isCutEdge_mk_iff]; simp
  rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hno]; norm_num

/-- Exact sup-norm `‖d_{K₇ - e}‖ = 12`. -/
theorem supNormOn_graphCut_k7MinusEdge :
    supNormOn Set.univ (graphCut k7MinusEdge (fun _ ↦ 1)) = 12 := by
  classical
  refine le_antisymm (supNormOn_le ⟨∅, Set.mem_univ _⟩ fun X _ ↦ ?_) ?_
  · rw [abs_of_nonneg (graphCut_one_nonneg k7MinusEdge X), graphCut_k7MinusEdge_eq_val]
    obtain ⟨ha, hb, _⟩ := k7_ab_bounds X
    generalize (X ∩ ({0, 1} : Set (Fin 7))).ncard = a at ha
    generalize (X \ ({0, 1} : Set (Fin 7))).ncard = b at hb
    interval_cases a <;> interval_cases b <;> norm_num [k7CutVal]
  · exact graphCut_k7MinusEdge_012 ▸ (le_abs_self _).trans
      (abs_le_supNormOn (isBoundedOn_univ_of_finite _) (Set.mem_univ _))

/-- Exact extremal decomposition norm `‖d_{K₇ - e}‖_+ = 12`. -/
theorem sumDecompMin_graphCut_k7MinusEdge :
    sumDecompMin Set.univ (graphCut k7MinusEdge (fun _ ↦ 1)) = 12 := by
  classical
  have hdec : IsSumDecompOn Set.univ (graphCut k7MinusEdge (fun _ ↦ 1)) k7CutFst k7CutSnd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun X _ ↦ ?_⟩
    · exact k7_submodular_of_val k7CutFst_eq_val
        (fun {b} hb ↦ by interval_cases b <;> norm_num [k7FstVal, k7CutVal])
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7FstVal, k7CutVal])
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7FstVal, k7CutVal])
    · exact k7_submodular_of_val k7CutSnd_eq_val
        (fun {b} hb ↦ by interval_cases b <;> norm_num [k7SndVal, k7CutVal])
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7SndVal, k7CutVal])
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7SndVal, k7CutVal])
    · exact k7_monotone_of_val k7CutFst_eq_val
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7FstVal, k7CutVal])
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7FstVal, k7CutVal])
    · rw [← monotoneOn_neg_iff]
      refine k7_monotone_of_val (val := fun a b ↦ -k7SndVal a b)
        (fun X ↦ by rw [Pi.neg_apply, k7CutSnd_eq_val])
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7SndVal, k7CutVal])
        (fun {a b} _ _ ↦ by interval_cases a <;> interval_cases b <;> norm_num [k7SndVal, k7CutVal])
    · dsimp [k7CutFst]; rw [Set.ncard_empty, ite_eq_left_iff.mpr (by decide), graphCut_empty]
    · dsimp [k7CutSnd]; rw [Set.ncard_empty, ite_eq_left_iff.mpr (by decide)]
    · dsimp [k7CutFst, k7CutSnd]; split_ifs <;> ring
  have huniv : k7CutFst Set.univ = 12 := by
    dsimp [k7CutFst]; rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  have hup := (sumDecompMin_le_of_isSumDecompOn isSetAlgebra_univ hdec).trans_eq huniv
  have hlo := supNormOn_graphCut_one_le_sumDecompMin k7MinusEdge ⟨k7CutFst, k7CutSnd, hdec⟩
  rw [supNormOn_graphCut_k7MinusEdge] at hlo; exact le_antisymm hup hlo

private noncomputable def k7MinusEdgeDualY (e : Sym2 (Fin 7)) : ℝ :=
  if (0 : Fin 7) ∈ e ∨ (1 : Fin 7) ∈ e then 3 / 4 else 1 / 2

private lemma k7MinusEdgeDualY_sum_edges :
    ∑ e ∈ k7MinusEdge.edgeFinset, k7MinusEdgeDualY e = 25 / 2 := by
  have h50 : (∑ e ∈ k7MinusEdge.edgeFinset,
      if (0 : Fin 7) ∈ e ∨ (1 : Fin 7) ∈ e then (3 : ℕ) else 2) = 50 := by decide
  have heq : ∑ e ∈ k7MinusEdge.edgeFinset, k7MinusEdgeDualY e = (1 / 4 : ℝ) *
      ((∑ e ∈ k7MinusEdge.edgeFinset,
        if (0 : Fin 7) ∈ e ∨ (1 : Fin 7) ∈ e then (3 : ℕ) else 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by dsimp [k7MinusEdgeDualY]; split_ifs <;> norm_num
  rw [heq, h50]; norm_num

private lemma card_top_edgeFinset_coe {V : Type*} [DecidableEq V] (K : Finset V) :
    (K.sym2.filter fun e ↦ ¬ e.IsDiag).card = K.card.choose 2 := by
  have hbij : #((⊤ : SimpleGraph ↥K).edgeFinset) = #(K.sym2.filter fun e ↦ ¬ e.IsDiag) := by
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he; induction e using Sym2.ind with | _ a b =>
      simp [Finset.mem_filter, Sym2.map_mk, a.2, b.2,
        Subtype.coe_ne_coe.mpr (SimpleGraph.mem_edgeFinset.mp he)]
    · intro e₁ _ e₂ _ heq; induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff, Subtype.coe_inj] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
    · intro e he; induction e using Sym2.ind with | _ a b =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      exact ⟨s(⟨a, he.1.1⟩, ⟨b, he.1.2⟩),
        SimpleGraph.mem_edgeFinset.mpr (fun h ↦ he.2 (congrArg Subtype.val h)), rfl⟩
  rw [← hbij, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma k7MinusEdge_clique_not_both {K : Finset (Fin 7)} (hK : K ∈ cliqueFinset k7MinusEdge) :
    ¬ ((0 : Fin 7) ∈ K ∧ (1 : Fin 7) ∈ K) :=
  fun ⟨h0, h1⟩ ↦ ((mem_cliqueFinset_iff.mp hK).2 h0 h1 (by decide)).2 rfl

private lemma k7MinusEdgeDualY_clique_le {K : Finset (Fin 7)} (hK : K ∈ cliqueFinset k7MinusEdge) :
    (∑ e ∈ k7MinusEdge.edgeFinset with e ∈ K.sym2, k7MinusEdgeDualY e) ≤
      cliqueDecompUpperObj K := by
  have hnot := k7MinusEdge_clique_not_both hK
  have hS : k7MinusEdge.edgeFinset.filter (· ∈ K.sym2) =
      K.sym2.filter (fun e ↦ ¬ e.IsDiag) := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
    exact ⟨fun ⟨huv, hu, hv⟩ ↦ ⟨⟨hu, hv⟩, huv.ne⟩,
      fun ⟨⟨hu, hv⟩, huv⟩ ↦ ⟨(mem_cliqueFinset_iff.mp hK).2 hu hv huv, hu, hv⟩⟩
  rw [hS]; by_cases h01 : (0 : Fin 7) ∈ K ∨ (1 : Fin 7) ∈ K
  · have hK6 : K.card ≤ 6 := by
      rcases h01 with h0 | h1
      · exact (Finset.card_le_card (Finset.subset_erase.mpr
          ⟨Finset.subset_univ K, fun h ↦ hnot ⟨h0, h⟩⟩)).trans_eq
            (by decide : (Finset.univ.erase (1 : Fin 7)).card = 6)
      · exact (Finset.card_le_card (Finset.subset_erase.mpr
          ⟨Finset.subset_univ K, fun h ↦ hnot ⟨h, h1⟩⟩)).trans_eq
            (by decide : (Finset.univ.erase (0 : Fin 7)).card = 6)
    have hbd : ∀ v₀ ∈ K, (∀ e ∈ K.sym2, (0 : Fin 7) ∈ e ∨ (1 : Fin 7) ∈ e → v₀ ∈ e) →
        ∑ e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), k7MinusEdgeDualY e ≤
          (K.card.choose 2 : ℝ) * (1 / 2) + ((K.card - 1 : ℕ) : ℝ) * (1 / 4) := by
      intro v₀ hv₀ himp
      have hle_sum : ∑ e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), k7MinusEdgeDualY e ≤
          ∑ e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), ((1 / 2 : ℝ) + if v₀ ∈ e then 1 / 4 else 0) :=
        Finset.sum_le_sum fun e he ↦ by
          dsimp [k7MinusEdgeDualY]; split_ifs with h1 h2 h2
          exacts [by norm_num, (h2 (himp e (Finset.mem_filter.mp he).1 h1)).elim, by norm_num,
            by norm_num]
      have hsub : (K.sym2.filter (fun e ↦ ¬ e.IsDiag)).filter (v₀ ∈ ·) ⊆
          (K.erase v₀).image (fun u ↦ s(v₀, u)) := by
        intro e he; induction e using Sym2.ind with | _ a b =>
        simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, Sym2.mem_iff,
          Finset.mem_image, Finset.mem_erase] at he ⊢
        rcases he.2 with rfl | rfl
        exacts [⟨b, ⟨Ne.symm he.1.2, he.1.1.2⟩, rfl⟩, ⟨a, ⟨he.1.2, he.1.1.1⟩, Sym2.eq_swap⟩]
      have hcR : (((K.sym2.filter (fun e ↦ ¬ e.IsDiag)).filter (v₀ ∈ ·)).card : ℝ) ≤
          (K.card - 1 : ℕ) := by
        exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq
          (Finset.card_erase_of_mem hv₀)
      rw [Finset.sum_add_distrib, Finset.sum_const, card_top_edgeFinset_coe, nsmul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hle_sum; linarith
    have hle : ∑ e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), k7MinusEdgeDualY e ≤
        (K.card.choose 2 : ℝ) * (1 / 2) + ((K.card - 1 : ℕ) : ℝ) * (1 / 4) := by
      rcases h01 with h0 | h1
      · exact hbd 0 h0 fun e heK h ↦ h.elim id fun h1e ↦
          (hnot ⟨h0, Finset.mem_sym2_iff.mp heK 1 h1e⟩).elim
      · exact hbd 1 h1 fun e heK h ↦ h.elim (fun h0e ↦
          (hnot ⟨Finset.mem_sym2_iff.mp heK 0 h0e, h1⟩).elim) id
    refine hle.trans ?_; rw [cliqueDecompUpperObj_def]; generalize hk : K.card = k at hK6 ⊢
    interval_cases k <;> norm_num [Nat.choose]
  · have hK5 : K.card ≤ 5 := by
      push Not at h01; exact (Finset.card_le_card (Finset.subset_erase.mpr
        ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ K, h01.1⟩, h01.2⟩)).trans_eq (by decide)
    have hno : ∀ e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), ¬ ((0 : Fin 7) ∈ e ∨ (1 : Fin 7) ∈ e) :=
      fun e he h ↦ h.elim (fun h0e ↦ h01 (Or.inl (Finset.mem_sym2_iff.mp
        (Finset.mem_filter.mp he).1 0 h0e))) (fun h1e ↦ h01 (Or.inr (Finset.mem_sym2_iff.mp
        (Finset.mem_filter.mp he).1 1 h1e)))
    have hs : ∑ e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), k7MinusEdgeDualY e =
        (K.card.choose 2 : ℝ) * (1 / 2) := by
      have heq : ∑ e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), k7MinusEdgeDualY e =
          ∑ _e ∈ K.sym2.filter (fun e ↦ ¬ e.IsDiag), (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by dsimp [k7MinusEdgeDualY]; simp [hno e he]
      rw [heq, Finset.sum_const, card_top_edgeFinset_coe, nsmul_eq_mul]
    rw [hs, cliqueDecompUpperObj_def]; generalize hk : K.card = k at hK5 ⊢
    interval_cases k <;> norm_num [Nat.choose]

/-- Dual lower bound `25 / 2 ≤ ∑ K, cliqueDecompUpperObj K * z K` for every feasible `z` on
`K₇ - e`. -/
theorem k7MinusEdge_upperBound_le {z : Finset (Fin 7) → ℝ}
    (hz0 : ∀ K ∈ cliqueFinset k7MinusEdge, 0 ≤ z K) (hze : ∀ e ∈ k7MinusEdge.edgeFinset,
      (∑ K ∈ cliqueFinset k7MinusEdge with e ∈ K.sym2, z K) = 1) :
    25 / 2 ≤ ∑ K ∈ cliqueFinset k7MinusEdge, cliqueDecompUpperObj K * z K := by
  calc
    (25 / 2 : ℝ) = ∑ e ∈ k7MinusEdge.edgeFinset, k7MinusEdgeDualY e :=
      k7MinusEdgeDualY_sum_edges.symm
    _ = ∑ e ∈ k7MinusEdge.edgeFinset, ∑ K ∈ cliqueFinset k7MinusEdge,
          if e ∈ K.sym2 then k7MinusEdgeDualY e * z K else 0 := Finset.sum_congr rfl fun e he ↦ by
        calc
          k7MinusEdgeDualY e = k7MinusEdgeDualY e *
              (∑ K ∈ cliqueFinset k7MinusEdge with e ∈ K.sym2, z K) := by rw [hze e he, mul_one]
          _ = ∑ K ∈ cliqueFinset k7MinusEdge,
                if e ∈ K.sym2 then k7MinusEdgeDualY e * z K else 0 := by
              rw [Finset.mul_sum, Finset.sum_filter]
    _ = ∑ K ∈ cliqueFinset k7MinusEdge, ∑ e ∈ k7MinusEdge.edgeFinset,
          if e ∈ K.sym2 then k7MinusEdgeDualY e * z K else 0 := Finset.sum_comm
    _ = ∑ K ∈ cliqueFinset k7MinusEdge,
          (∑ e ∈ k7MinusEdge.edgeFinset with e ∈ K.sym2, k7MinusEdgeDualY e) * z K :=
        Finset.sum_congr rfl fun K _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ K ∈ cliqueFinset k7MinusEdge, cliqueDecompUpperObj K * z K :=
        Finset.sum_le_sum fun K hK ↦
          mul_le_mul_of_nonneg_right (k7MinusEdgeDualY_clique_le hK) (hz0 K hK)

private noncomputable def k7MinusEdgeWitness (K : Finset (Fin 7)) : ℝ :=
  if ((0 : Fin 7) ∈ K ∨ (1 : Fin 7) ∈ K) ∧ (K.card = 3 ∨ K.card = 5) then 1 / 8 else 0
private def k7Pows : Finset (Finset (Fin 7)) :=
  (({2, 3, 4, 5, 6} : Finset (Fin 7)).powerset).filter (fun S ↦ S.card = 2 ∨ S.card = 4)
private def k7Supp : Finset (Finset (Fin 7)) := k7Pows.image (insert 0) ∪ k7Pows.image (insert 1)

private lemma k7Supp_eq :
    (cliqueFinset k7MinusEdge).filter
      (fun K ↦ ((0 : Fin 7) ∈ K ∨ (1 : Fin 7) ∈ K) ∧ (K.card = 3 ∨ K.card = 5)) = k7Supp := by
  have hmem_base : ∀ x : Fin 7, x ≠ 0 → x ≠ 1 → x ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by
    decide
  have hnot0 : (0 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
  have hnot1 : (1 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
  ext K; simp only [Finset.mem_filter, mem_cliqueFinset_iff, k7Supp, Finset.mem_union,
    Finset.mem_image, k7Pows, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨_, hcl⟩, h01, hcard⟩
    have hnot : ¬ ((0 : Fin 7) ∈ K ∧ (1 : Fin 7) ∈ K) :=
      fun ⟨h0, h1⟩ ↦ (hcl h0 h1 (by decide)).2 rfl
    have hsub : ∀ {v : Fin 7}, v ∈ K → (∀ x ∈ K.erase v, x ≠ 0 ∧ x ≠ 1) →
        K.erase v ⊆ ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
          ((K.erase v).card = 2 ∨ (K.erase v).card = 4) ∧ insert v (K.erase v) = K := fun hv hne ↦
      ⟨fun x hx ↦ hmem_base x (hne x hx).1 (hne x hx).2,
        by rw [Finset.card_erase_of_mem hv]; omega, Finset.insert_erase hv⟩
    rcases h01 with h0 | h1
    · obtain ⟨hs, hc, heq⟩ := hsub h0 fun x hx ↦
        ⟨(Finset.mem_erase.mp hx).1, fun h1 ↦ hnot ⟨h0, h1 ▸ (Finset.mem_erase.mp hx).2⟩⟩
      exact Or.inl ⟨K.erase 0, ⟨hs, hc⟩, heq⟩
    · obtain ⟨hs, hc, heq⟩ := hsub h1 fun x hx ↦
        ⟨fun h0 ↦ hnot ⟨h0 ▸ (Finset.mem_erase.mp hx).2, h1⟩, (Finset.mem_erase.mp hx).1⟩
      exact Or.inr ⟨K.erase 1, ⟨hs, hc⟩, heq⟩
  · have hok : ∀ {v : Fin 7}, (v = 0 ∨ v = 1) → v ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7)) →
        ∀ S : Finset (Fin 7), S ⊆ {2, 3, 4, 5, 6} → (S.card = 2 ∨ S.card = 4) →
          ((insert v S).Nonempty ∧
            k7MinusEdge.IsClique ((insert v S : Finset (Fin 7)) : Set (Fin 7))) ∧
          ((0 : Fin 7) ∈ insert v S ∨ (1 : Fin 7) ∈ insert v S) ∧
          ((insert v S).card = 3 ∨ (insert v S).card = 5) := by
      intro v hv hvB S hSB hSc
      have hcard : (insert v S).card = S.card + 1 :=
        Finset.card_insert_of_notMem fun h ↦ hvB (hSB h)
      have hnot01 : ¬ ((0 : Fin 7) ∈ insert v S ∧ (1 : Fin 7) ∈ insert v S) := by
        rintro ⟨h0, h1⟩; rcases hv with rfl | rfl
        · exact hnot1 (hSB ((Finset.mem_insert.mp h1).resolve_left (by decide)))
        · exact hnot0 (hSB ((Finset.mem_insert.mp h0).resolve_left (by decide)))
      refine ⟨⟨Finset.insert_nonempty v S, fun x hx y hy hxy ↦ ⟨hxy, fun heq ↦ ?_⟩⟩,
        hv.elim (fun h ↦ Or.inl (h ▸ Finset.mem_insert_self v S))
          (fun h ↦ Or.inr (h ▸ Finset.mem_insert_self v S)), by omega⟩
      have hm : ∀ z ∈ s(x, y), z ∈ insert v S := fun z hz ↦
        (Sym2.mem_iff.mp hz).elim (fun e ↦ e ▸ Finset.mem_coe.mp hx)
          (fun e ↦ e ▸ Finset.mem_coe.mp hy)
      exact hnot01 ⟨hm 0 (heq ▸ by simp), hm 1 (heq ▸ by simp)⟩
    rintro (⟨S, ⟨hSB, hSc⟩, rfl⟩ | ⟨S, ⟨hSB, hSc⟩, rfl⟩)
    exacts [hok (Or.inl rfl) hnot0 S hSB hSc, hok (Or.inr rfl) hnot1 S hSB hSc]

/-- The witness `k7MinusEdgeWitness` is feasible and achieves `25 / 2`. -/
theorem exists_k7MinusEdge_feasible_upperBound_eq :
    ∃ z : Finset (Fin 7) → ℝ, (∀ K ∈ cliqueFinset k7MinusEdge, 0 ≤ z K) ∧
      (∀ e ∈ k7MinusEdge.edgeFinset, (∑ K ∈ cliqueFinset k7MinusEdge with e ∈ K.sym2, z K) = 1) ∧
      (∑ K ∈ cliqueFinset k7MinusEdge, cliqueDecompUpperObj K * z K) = 25 / 2 := by
  have hedge : ∀ e ∈ k7MinusEdge.edgeFinset, (k7Supp.filter (e ∈ ·.sym2)).card = 8 := by decide
  have hobj : (∑ K ∈ k7Supp, (K.card + 1) / 2 * (K.card / 2)) = 100 := by decide
  have hw_eq : ∀ K ∈ k7Supp, k7MinusEdgeWitness K = 1 / 8 := fun K hK ↦ by
    have hp := (Finset.mem_filter.mp (k7Supp_eq ▸ hK)).2; dsimp [k7MinusEdgeWitness]; simp [hp]
  refine ⟨k7MinusEdgeWitness, fun K _ ↦ by dsimp [k7MinusEdgeWitness]; split_ifs <;> norm_num,
    fun e he ↦ ?_, ?_⟩
  · have hfilt : ∑ K ∈ cliqueFinset k7MinusEdge with e ∈ K.sym2, k7MinusEdgeWitness K =
        ∑ K ∈ k7Supp.filter (e ∈ ·.sym2), k7MinusEdgeWitness K := by
      rw [← k7Supp_eq, Finset.filter_comm]; symm; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun K _ ↦ by dsimp [k7MinusEdgeWitness]; split_ifs <;> rfl
    rw [hfilt, Finset.sum_congr rfl fun K hK ↦ hw_eq K (Finset.mem_filter.mp hK).1,
      Finset.sum_const, hedge e he, nsmul_eq_mul]; norm_num
  · have hfilt : ∑ K ∈ cliqueFinset k7MinusEdge,
        cliqueDecompUpperObj K * k7MinusEdgeWitness K =
        ∑ K ∈ k7Supp, cliqueDecompUpperObj K * k7MinusEdgeWitness K := by
      rw [← k7Supp_eq]; symm; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun K _ ↦ by dsimp [k7MinusEdgeWitness]; split_ifs <;> simp
    have hsum : ∑ K ∈ k7Supp, cliqueDecompUpperObj K * k7MinusEdgeWitness K =
        ((∑ K ∈ k7Supp, (K.card + 1) / 2 * (K.card / 2) : ℕ) : ℝ) * (1 / 8) := by
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun K hK ↦ by rw [hw_eq K hK, cliqueDecompUpperObj_def]
    rw [hfilt, hsum, hobj]; norm_num

/-- Exact value `25 / 2` of the Theorem 7.7 linear-program upper bound on `K₇ - e`. -/
theorem k7MinusEdge_upperBound_lp_min :
    sInf {v : ℝ | ∃ z : Finset (Fin 7) → ℝ, (∀ K ∈ cliqueFinset k7MinusEdge, 0 ≤ z K) ∧
      (∀ e ∈ k7MinusEdge.edgeFinset, (∑ K ∈ cliqueFinset k7MinusEdge with e ∈ K.sym2, z K) = 1) ∧
      v = ∑ K ∈ cliqueFinset k7MinusEdge, cliqueDecompUpperObj K * z K} = 25 / 2 := by
  obtain ⟨z, hz0, hze, hval⟩ := exists_k7MinusEdge_feasible_upperBound_eq
  refine le_antisymm
    (csInf_le (bddBelow_cliqueDecompUpperSet k7MinusEdge (fun _ ↦ 1)) ⟨z, hz0, hze, hval.symm⟩)
    (le_csInf ⟨25 / 2, ⟨z, hz0, hze, hval.symm⟩⟩ ?_)
  rintro _ ⟨z', hz0', hze', rfl⟩; exact k7MinusEdge_upperBound_le hz0' hze'

/-- Strict gap on `K₇ - e`: `‖d_{K₇ - e}‖_+ = 12 < 25 / 2` (Theorem 7.7 is not tight). -/
theorem k7MinusEdge_sumDecompMin_lt_lp_min :
    sumDecompMin Set.univ (graphCut k7MinusEdge (fun _ ↦ 1)) <
      sInf {v : ℝ | ∃ z : Finset (Fin 7) → ℝ, (∀ K ∈ cliqueFinset k7MinusEdge, 0 ≤ z K) ∧
        (∀ e ∈ k7MinusEdge.edgeFinset,
          (∑ K ∈ cliqueFinset k7MinusEdge with e ∈ K.sym2, z K) = 1) ∧
        v = ∑ K ∈ cliqueFinset k7MinusEdge, cliqueDecompUpperObj K * z K} := by
  rw [sumDecompMin_graphCut_k7MinusEdge, k7MinusEdge_upperBound_lp_min]; norm_num

end K7MinusEdge

/-! ### 4. Fractional Triangle Packing Bound (`cor:nu*`, Corollary 7.8) and `K₅` Comparison -/

section TrianglePackingBound

/-- Corollary 7.8 (`\label{cor:nu*}`): `‖d_w‖_+ ≤ w(E) - ν*_w(G)` for nonnegative edge weights
`w`. -/
theorem sumDecompMin_graphCut_le_sub_fracTriPackingNum {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    sumDecompMin Set.univ (graphCut G w) ≤ G.totalEdgeWeight w - G.fracTriPackingNum w := by
  classical
  obtain ⟨x, hx, hx_opt⟩ := G.exists_optimal_isFracTriPacking hw
  let rem : Sym2 V → ℝ := fun e ↦ w e - ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T
  let z : Finset V → ℝ := fun K ↦ (if K.card = 3 then x K else 0) + edgeLift G rem K
  have hrem_nn : ∀ e ∈ G.edgeFinset, 0 ≤ rem e := fun e he ↦ sub_nonneg.mpr (hx.sum_le he)
  have hz0 : ∀ K ∈ cliqueFinset G, 0 ≤ z K := fun K hK ↦ add_nonneg (by
      split_ifs with h3
      · exact hx.nonneg (SimpleGraph.mem_cliqueFinset_iff.mpr ⟨(mem_cliqueFinset_iff.mp hK).2, h3⟩)
      · exact le_rfl)
    (edgeLift_nonneg G hrem_nn K)
  have hcl3 : (cliqueFinset G).filter (·.card = 3) = G.cliqueFinset 3 := by
    ext K; simp only [Finset.mem_filter, mem_cliqueFinset_iff, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff]
    exact ⟨fun ⟨⟨_, hcl⟩, hc⟩ ↦ ⟨hcl, hc⟩,
      fun ⟨hcl, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hcl⟩, hc⟩⟩
  have hze : ∀ e ∈ G.edgeFinset, (∑ K ∈ cliqueFinset G with e ∈ K.sym2, z K) = w e := by
    intro e he
    have h1 : (∑ K ∈ cliqueFinset G with e ∈ K.sym2, if K.card = 3 then x K else 0) =
        ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T := by
      rw [← Finset.sum_filter, Finset.filter_comm, hcl3]
    rw [Finset.sum_add_distrib, h1, sum_cliqueFinset_edgeLift_mem G rem he]; dsimp only [rem]; ring
  have hdouble : ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3 with e ∈ T.sym2, x T =
      3 * G.fracTriPackingNum w := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, ← hx_opt,
      SimpleGraph.triPackingTotal_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T hT ↦ by
      rw [← Finset.sum_filter, Finset.sum_const,
        G.card_filter_edgeFinset_mem_sym2_eq_three hT, nsmul_eq_mul]; simp [mul_comm]
  have hobj : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * z K =
      G.totalEdgeWeight w - G.fracTriPackingNum w := by
    simp_rw [z, mul_add, Finset.sum_add_distrib]
    have h3 : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * (if K.card = 3 then x K else 0) =
        2 * G.fracTriPackingNum w := by
      have heq : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * (if K.card = 3 then x K else 0) =
          ∑ K ∈ cliqueFinset G, if K.card = 3 then cliqueDecompUpperObj K * x K else 0 :=
        Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> ring
      rw [heq, ← Finset.sum_filter, hcl3, ← hx_opt, SimpleGraph.triPackingTotal_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun T hT ↦ by
        simp [cliqueDecompUpperObj_def, (SimpleGraph.mem_cliqueFinset_iff.mp hT).2]
    have h2 : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * edgeLift G rem K =
        G.totalEdgeWeight w - 3 * G.fracTriPackingNum w := by
      have heq : ∑ K ∈ cliqueFinset G, cliqueDecompUpperObj K * edgeLift G rem K =
          ∑ K ∈ cliqueFinset G, if K.card = 2 then edgeLift G rem K else 0 :=
        Finset.sum_congr rfl fun K _ ↦ by
          by_cases hc : K.card = 2 <;> simp [hc, cliqueDecompUpperObj_def, edgeLift]
      rw [heq, ← Finset.sum_filter, sum_cliqueFinset_card_two_edgeLift G rem]
      simp_rw [rem, Finset.sum_sub_distrib, hdouble,
        ← SimpleGraph.totalEdgeWeight_eq_sum_edgeFinset]
    rw [h3, h2]; ring
  exact (sumDecompMin_graphCut_le_cliqueDecomp_of_feasible G w hz0 hze).trans_eq hobj

/-- Exact decomposition norm `‖d_{K₅}‖_+ = 6`. -/
theorem top_fin_five_sumDecompMin :
    sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1)) = 6 := by
  rw [sumDecompMin_graphCut_top_eq_mul, Fintype.card_fin]; norm_num

/-- Total unit edge weight `w(E(K₅)) = 10`. -/
theorem top_fin_five_totalEdgeWeight_one :
    (⊤ : SimpleGraph (Fin 5)).totalEdgeWeight (fun _ ↦ 1) = 10 := by
  rw [SimpleGraph.totalEdgeWeight_one, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]
  norm_num [show (5 : ℕ).choose 2 = 10 from by decide]

/-- Fractional triangle packing number `ν*(K₅) = 10 / 3`. -/
theorem top_fin_five_fracTriPackingNum_one :
    (⊤ : SimpleGraph (Fin 5)).fracTriPackingNum (fun _ ↦ 1) = 10 / 3 := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.fracTriPackingNum_le_of_forall _ (fun _ _ ↦ zero_le_one) fun x hx ↦ ?_
    linarith [hx.three_mul_triPackingTotal_le_totalEdgeWeight, top_fin_five_totalEdgeWeight_one]
  · let x : Finset (Fin 5) → ℝ := fun _ ↦ 1 / 3
    have hx : (⊤ : SimpleGraph (Fin 5)).IsFracTriPacking (fun _ ↦ 1) x := by
      refine ⟨fun _ _ ↦ by norm_num, fun e he ↦ ?_⟩
      have hc3 : (((⊤ : SimpleGraph (Fin 5)).cliqueFinset 3).filter (e ∈ ·.sym2)).card = 3 := by
        revert e he; decide
      rw [Finset.sum_const, hc3, nsmul_eq_mul]; norm_num
    have htot : (⊤ : SimpleGraph (Fin 5)).triPackingTotal x = 10 / 3 := by
      have hc10 : ((⊤ : SimpleGraph (Fin 5)).cliqueFinset 3).card = 10 := by decide
      rw [SimpleGraph.triPackingTotal_def, Finset.sum_const, hc10, nsmul_eq_mul]; norm_num
    exact htot ▸ SimpleGraph.triPackingTotal_le_fracTriPackingNum _ hx

/-- Strict improvement on `K₅`: `‖d_{K₅}‖_+ = 6 < w(E) - ν*(K₅) = 20 / 3`. -/
theorem top_fin_five_sumDecompMin_lt_sub_fracTriPackingNum :
    sumDecompMin Set.univ (graphCut (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1)) <
      (⊤ : SimpleGraph (Fin 5)).totalEdgeWeight (fun _ ↦ 1) -
        (⊤ : SimpleGraph (Fin 5)).fracTriPackingNum (fun _ ↦ 1) := by
  rw [top_fin_five_sumDecompMin, top_fin_five_totalEdgeWeight_one,
    top_fin_five_fracTriPackingNum_one]; norm_num

/-- Strict improvement of Theorem 7.7 over Corollary 7.8 on `K₅`. -/
theorem top_fin_five_sInf_cliqueDecomp_lt_sub_fracTriPackingNum :
    sInf {v : ℝ | ∃ z : Finset (Fin 5) → ℝ,
        (∀ K ∈ cliqueFinset (⊤ : SimpleGraph (Fin 5)), 0 ≤ z K) ∧
        (∀ e ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset,
          (∑ K ∈ cliqueFinset (⊤ : SimpleGraph (Fin 5)) with e ∈ K.sym2, z K) = 1) ∧
        v = ∑ K ∈ cliqueFinset (⊤ : SimpleGraph (Fin 5)), cliqueDecompUpperObj K * z K} <
      (⊤ : SimpleGraph (Fin 5)).totalEdgeWeight (fun _ ↦ 1) -
        (⊤ : SimpleGraph (Fin 5)).fracTriPackingNum (fun _ ↦ 1) := by
  let z : Finset (Fin 5) → ℝ := fun K ↦ if K = Finset.univ then 1 else 0
  have huniv_cl : Finset.univ ∈ cliqueFinset (⊤ : SimpleGraph (Fin 5)) :=
    mem_cliqueFinset_iff.mpr ⟨Finset.univ_nonempty, fun _ _ _ _ hab ↦ hab⟩
  have hz0 : ∀ K ∈ cliqueFinset (⊤ : SimpleGraph (Fin 5)), 0 ≤ z K := fun K _ ↦ by
    dsimp [z]; split_ifs <;> norm_num
  have hze : ∀ e ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset,
      (∑ K ∈ cliqueFinset (⊤ : SimpleGraph (Fin 5)) with e ∈ K.sym2, z K) = 1 := fun e _ ↦ by
    have huniv : Finset.univ ∈ (cliqueFinset (⊤ : SimpleGraph (Fin 5))).filter (e ∈ ·.sym2) :=
      Finset.mem_filter.mpr ⟨huniv_cl, by induction e using Sym2.ind with | _ a b => simp⟩
    exact (Finset.sum_eq_single_of_mem Finset.univ huniv fun K _ hne ↦ by simp [z, hne]).trans
      (by simp [z])
  have hobj : ∑ K ∈ cliqueFinset (⊤ : SimpleGraph (Fin 5)), cliqueDecompUpperObj K * z K = 6 :=
    (Finset.sum_eq_single_of_mem Finset.univ huniv_cl fun K _ hne ↦ by simp [z, hne]).trans
      (by simp [z, cliqueDecompUpperObj_def])
  have hsInf_le := csInf_le (bddBelow_cliqueDecompUpperSet (⊤ : SimpleGraph (Fin 5)) (fun _ ↦ 1))
    ⟨z, hz0, hze, hobj.symm⟩
  rw [top_fin_five_totalEdgeWeight_one, top_fin_five_fracTriPackingNum_one]; linarith

end TrianglePackingBound

end Papers.arxiv_2406_04728
