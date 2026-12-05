module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.MaximalUnion

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.StarClique
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Counterexample Forbidden Family, Candidate Graphs, and `FamilyFree` Proofs

Finite forbidden family `counterexampleFamily`, candidate graphs `counterexampleX`,
`counterexampleH`, `counterexampleG` (and their sigma-block models `counterexampleXModel`,
`counterexampleHModel`, `counterexampleGModel`), exact edge counts, and `FamilyFree` proofs for
Section 2.5 (`main2.tex`, lines 499–530) of Byrne, Desai, and Tait (`arXiv:2401.07266`).

## Main declarations

- `Papers.«arxiv-2401.07266».counterexampleFamily`,
  `Papers.«arxiv-2401.07266».counterexampleFamily_finite`,
  `Papers.«arxiv-2401.07266».familyFree_counterexampleFamily_iff`
- `Papers.«arxiv-2401.07266».counterexampleXModel`, `Papers.«arxiv-2401.07266».counterexampleX`,
  `Papers.«arxiv-2401.07266».counterexampleXIso`
- `Papers.«arxiv-2401.07266».counterexampleHModel`, `Papers.«arxiv-2401.07266».counterexampleH`,
  `Papers.«arxiv-2401.07266».counterexampleHIso`,
  `Papers.«arxiv-2401.07266».counterexampleHIsoJoinX`
- `Papers.«arxiv-2401.07266».counterexampleGModel`, `Papers.«arxiv-2401.07266».counterexampleG`,
  `Papers.«arxiv-2401.07266».counterexampleGIso`
- `Papers.«arxiv-2401.07266».card_edgeFinset_sigmaGraph`,
  `Papers.«arxiv-2401.07266».card_edgeFinset_counterexampleX`,
  `Papers.«arxiv-2401.07266».card_edgeFinset_counterexampleX_real_sub_le`,
  `Papers.«arxiv-2401.07266».card_edgeFinset_counterexampleH`
- `Papers.«arxiv-2401.07266».familyFree_counterexampleH`,
  `Papers.«arxiv-2401.07266».familyFree_counterexampleG`

## Source correspondence

Corresponds to `main2.tex`, Section 2.5
(`\label{subsection counterexample}`, lines 499–530).

## Formalization notes

None in this module (the inequality reversal on line 553 is treated in
`CounterexampleSpectral.lean`).
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

private lemma card_edgeFinset_congr_cf {V : Type*} {G : SimpleGraph V}
    (f₁ f₂ : Fintype G.edgeSet) :
    (@edgeFinset V G f₁).card = (@edgeFinset V G f₂).card := by
  have h : f₁ = f₂ := Subsingleton.elim _ _; subst h; rfl

/-! ### 1. Forbidden Family `ℱ` (`main2.tex` lines 501–509) -/

/-- The finite forbidden family `ℱ` of Byrne, Desai, and Tait (`main2.tex` lines 501–509). -/
noncomputable def counterexampleFamily : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  {toFinGraphSigma (sigmaGraph fun _ : Fin 3 ↦ starGraph (0 : Fin 5))} ∪
  {F | ∃ X Y : SimpleGraph (Fin 5), X.Connected ∧ Y.Connected ∧
    F = toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g (X ⊕g Y))} ∪
  {F | ∃ X : SimpleGraph (Fin 5), X.Connected ∧
    F = toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g
      (starGraph (0 : Fin 4) ⊕g X))} ∪
  {F | ∃ X : SimpleGraph (Fin 9), X.Connected ∧
    F = toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X)} ∪
  {F | ∃ X : SimpleGraph (Fin 8), X.Connected ∧ ¬ Nonempty (X ≃g pathGraph 8) ∧
    F = toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X)} ∪
  {F | ∃ X Y Z W : SimpleGraph (Fin 5), X.Connected ∧ Y.Connected ∧ Z.Connected ∧
    W.Connected ∧ F = toFinGraphSigma ((X ⊕g Y) ⊕g (Z ⊕g W))} ∪
  {F | ∃ i j k : ℕ, 3 ≤ i ∧ i ≤ 7 ∧ 3 ≤ j ∧ j ≤ 7 ∧ 3 ≤ k ∧ k ≤ 7 ∧
    F = toFinGraphSigma (cycleGraph i ⊕g (cycleGraph j ⊕g cycleGraph k))}

theorem counterexampleFamily_finite : counterexampleFamily.Finite := by
  classical
  refine ((((((Set.finite_singleton _).union ?_).union ?_).union ?_).union ?_).union ?_).union ?_
  · exact (Set.finite_univ.image fun p : SimpleGraph (Fin 5) × SimpleGraph (Fin 5) ↦
      toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g (p.1 ⊕g p.2))).subset
      fun _ ⟨X, Y, _, _, h⟩ ↦ ⟨(X, Y), trivial, h.symm⟩
  · exact (Set.finite_univ.image fun X : SimpleGraph (Fin 5) ↦ toFinGraphSigma
      (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g (starGraph (0 : Fin 4) ⊕g X))).subset
      fun _ ⟨X, _, h⟩ ↦ ⟨X, trivial, h.symm⟩
  · exact (Set.finite_univ.image fun X : SimpleGraph (Fin 9) ↦
      toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X)).subset
      fun _ ⟨X, _, h⟩ ↦ ⟨X, trivial, h.symm⟩
  · exact (Set.finite_univ.image fun X : SimpleGraph (Fin 8) ↦
      toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X)).subset
      fun _ ⟨X, _, _, h⟩ ↦ ⟨X, trivial, h.symm⟩
  · exact (Set.finite_univ.image fun p : (SimpleGraph (Fin 5) × SimpleGraph (Fin 5)) ×
      (SimpleGraph (Fin 5) × SimpleGraph (Fin 5)) ↦
      toFinGraphSigma ((p.1.1 ⊕g p.1.2) ⊕g (p.2.1 ⊕g p.2.2))).subset
      fun _ ⟨X, Y, Z, W, _, _, _, _, h⟩ ↦ ⟨((X, Y), (Z, W)), trivial, h.symm⟩
  · exact (((Set.finite_Icc 3 7).prod ((Set.finite_Icc 3 7).prod (Set.finite_Icc 3 7))).image
      fun t : ℕ × ℕ × ℕ ↦
        toFinGraphSigma (cycleGraph t.1 ⊕g (cycleGraph t.2.1 ⊕g cycleGraph t.2.2))).subset
      fun _ ⟨i, j, k, hi1, hi2, hj1, hj2, hk1, hk2, h⟩ ↦
        ⟨(i, j, k), ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, ⟨hk1, hk2⟩⟩, h.symm⟩

theorem familyFree_counterexampleFamily_iff {V : Type*} (G : SimpleGraph V) :
    FamilyFree counterexampleFamily G ↔
      (sigmaGraph fun _ : Fin 3 ↦ starGraph (0 : Fin 5)).Free G ∧
      (∀ X Y : SimpleGraph (Fin 5), X.Connected → Y.Connected →
        (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g (X ⊕g Y)).Free G) ∧
      (∀ X : SimpleGraph (Fin 5), X.Connected →
        (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g (starGraph (0 : Fin 4) ⊕g X)).Free G) ∧
      (∀ X : SimpleGraph (Fin 9), X.Connected →
        (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X).Free G) ∧
      (∀ X : SimpleGraph (Fin 8), X.Connected → ¬ Nonempty (X ≃g pathGraph 8) →
        (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g X).Free G) ∧
      (∀ X Y Z W : SimpleGraph (Fin 5), X.Connected → Y.Connected → Z.Connected → W.Connected →
        ((X ⊕g Y) ⊕g (Z ⊕g W)).Free G) ∧
      (∀ i j k : ℕ, 3 ≤ i → i ≤ 7 → 3 ≤ j → j ≤ 7 → 3 ≤ k → k ≤ 7 →
        (cycleGraph i ⊕g (cycleGraph j ⊕g cycleGraph k)).Free G) := by
  rw [counterexampleFamily]
  simp only [familyFree_union, familyFree_singleton_toFinGraphSigma]
  simp only [familyFree_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ ↦ ⟨h1,
    fun X Y hX hY ↦ (free_toFinGraphSigma_iff _ _).mp (h2 _ ⟨X, Y, hX, hY, rfl⟩),
    fun X hX ↦ (free_toFinGraphSigma_iff _ _).mp (h3 _ ⟨X, hX, rfl⟩),
    fun X hX ↦ (free_toFinGraphSigma_iff _ _).mp (h4 _ ⟨X, hX, rfl⟩),
    fun X hX hn ↦ (free_toFinGraphSigma_iff _ _).mp (h5 _ ⟨X, hX, hn, rfl⟩),
    fun X Y Z W h1' h2' h3' h4' ↦
      (free_toFinGraphSigma_iff _ _).mp (h6 _ ⟨X, Y, Z, W, h1', h2', h3', h4', rfl⟩),
    fun i j k h1' h2' h3' h4' h5' h6' ↦
      (free_toFinGraphSigma_iff _ _).mp (h7 _ ⟨i, j, k, h1', h2', h3', h4', h5', h6', rfl⟩)⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨⟨⟨⟨⟨⟨h1,
      fun _ ⟨_, _, hX, hY, h⟩ ↦ h ▸ (free_toFinGraphSigma_iff _ _).mpr (h2 _ _ hX hY)⟩,
      fun _ ⟨_, hX, h⟩ ↦ h ▸ (free_toFinGraphSigma_iff _ _).mpr (h3 _ hX)⟩,
      fun _ ⟨_, hX, h⟩ ↦ h ▸ (free_toFinGraphSigma_iff _ _).mpr (h4 _ hX)⟩,
      fun _ ⟨_, hX, hn, h⟩ ↦ h ▸ (free_toFinGraphSigma_iff _ _).mpr (h5 _ hX hn)⟩,
      fun _ ⟨_, _, _, _, h1', h2', h3', h4', h⟩ ↦
        h ▸ (free_toFinGraphSigma_iff _ _).mpr (h6 _ _ _ _ h1' h2' h3' h4')⟩,
      fun _ ⟨_, _, _, h1', h2', h3', h4', h5', h6', h⟩ ↦
        h ▸ (free_toFinGraphSigma_iff _ _).mpr (h7 _ _ _ h1' h2' h3' h4' h5' h6')⟩⟩

/-! ### 2. Canonical Graphs `counterexampleX`, `counterexampleH`, `counterexampleG` -/

private def finAddMulFourEquiv (a q n : ℕ) (h : a + 4 * q = n) :
    Fin n ≃ Fin a ⊕ (Σ _ : Fin q, Fin 4) :=
  (finCongr h.symm).trans <| finSumFinEquiv.symm.trans <| .sumCongr (.refl _) <|
    (finCongr (Nat.mul_comm 4 q)).trans <| finProdFinEquiv.symm.trans
      (Equiv.sigmaEquivProd (Fin q) (Fin 4)).symm

/-- The right-hand part model `P₈ ∪ q · P₄`. -/
@[expose] def counterexampleXModel (q : ℕ) : SimpleGraph (Fin 8 ⊕ (Σ _ : Fin q, Fin 4)) :=
  pathGraph 8 ⊕g sigmaGraph (fun _ : Fin q ↦ pathGraph 4)

@[simp] theorem counterexampleXModel_adj_inl {q : ℕ} {a b : Fin 8} :
    (counterexampleXModel q).Adj (.inl a) (.inl b) ↔ (pathGraph 8).Adj a b := by rfl

@[simp] theorem counterexampleXModel_adj_inr {q : ℕ} {x y : Σ _ : Fin q, Fin 4} :
    (counterexampleXModel q).Adj (.inr x) (.inr y) ↔
      (sigmaGraph fun _ : Fin q ↦ pathGraph 4).Adj x y := by rfl

@[simp] theorem counterexampleXModel_adj_inl_inr {q : ℕ} (a : Fin 8) (y : Σ _ : Fin q, Fin 4) :
    ¬ (counterexampleXModel q).Adj (.inl a) (.inr y) := by rintro ⟨⟩

@[simp] theorem counterexampleXModel_adj_inr_inl {q : ℕ} (x : Σ _ : Fin q, Fin 4) (b : Fin 8) :
    ¬ (counterexampleXModel q).Adj (.inr x) (.inl b) := by rintro ⟨⟩

/-- Equivalence identifying `Fin (n - 2)` with the vertex set of `P₈ ∪ ((n - 10) / 4) · P₄`. -/
def counterexampleXEquiv (n : ℕ) (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    Fin (n - 2) ≃ Fin 8 ⊕ (Σ _ : Fin ((n - 10) / 4), Fin 4) :=
  finAddMulFourEquiv 8 ((n - 10) / 4) (n - 2) (by omega)

/-- Concrete `P₈ ∪ ((n - 10) / 4) · P₄` on `Fin (n - 2)`. -/
@[expose] def counterexampleX (n : ℕ) : SimpleGraph (Fin (n - 2)) :=
  if h : 10 ≤ n ∧ n % 4 = 2 then
    (counterexampleXModel ((n - 10) / 4)).comap (counterexampleXEquiv n h.1 h.2)
  else ⊥

/-- Graph isomorphism between `counterexampleX n` and `counterexampleXModel ((n - 10) / 4)`. -/
def counterexampleXIso {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    counterexampleX n ≃g counterexampleXModel ((n - 10) / 4) :=
  { counterexampleXEquiv n hn hmod with map_rel_iff' := by simp [counterexampleX, hn, hmod] }

/-- Model graph `K₂ + (P₈ ∪ q · P₄)`. -/
@[expose] def counterexampleHModel (q : ℕ) :
    SimpleGraph (Fin 2 ⊕ (Fin 8 ⊕ (Σ _ : Fin q, Fin 4))) :=
  (⊤ : SimpleGraph (Fin 2)).join (counterexampleXModel q)

@[simp] theorem counterexampleHModel_adj_inl {q : ℕ} {a b : Fin 2} :
    (counterexampleHModel q).Adj (.inl a) (.inl b) ↔ a ≠ b := by rfl

@[simp] theorem counterexampleHModel_adj_inr {q : ℕ}
    {u v : Fin 8 ⊕ (Σ _ : Fin q, Fin 4)} :
    (counterexampleHModel q).Adj (.inr u) (.inr v) ↔ (counterexampleXModel q).Adj u v := by rfl

@[simp] theorem counterexampleHModel_adj_inl_inr {q : ℕ} (a : Fin 2)
    (v : Fin 8 ⊕ (Σ _ : Fin q, Fin 4)) :
    (counterexampleHModel q).Adj (.inl a) (.inr v) := by trivial

@[simp] theorem counterexampleHModel_adj_inr_inl {q : ℕ}
    (u : Fin 8 ⊕ (Σ _ : Fin q, Fin 4)) (b : Fin 2) :
    (counterexampleHModel q).Adj (.inr u) (.inl b) := by trivial

/-- Equivalence identifying `Fin n` with the vertex set of `K₂ + (P₈ ∪ ((n - 10) / 4) · P₄)`. -/
def counterexampleHEquiv (n : ℕ) (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    Fin n ≃ Fin 2 ⊕ (Fin 8 ⊕ (Σ _ : Fin ((n - 10) / 4), Fin 4)) :=
  ((finCongr (by omega : n = 2 + (n - 2))).trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr (Equiv.refl _) (counterexampleXEquiv n hn hmod))

/-- Extremal candidate `K₂ + (P₈ ∪ ((n - 10) / 4) · P₄)` on `Fin n`. -/
@[expose] def counterexampleH (n : ℕ) : SimpleGraph (Fin n) :=
  if h : 10 ≤ n ∧ n % 4 = 2 then
    (counterexampleHModel ((n - 10) / 4)).comap (counterexampleHEquiv n h.1 h.2)
  else ⊥

/-- Graph isomorphism between `counterexampleH n` and `counterexampleHModel ((n - 10) / 4)`. -/
def counterexampleHIso {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    counterexampleH n ≃g counterexampleHModel ((n - 10) / 4) :=
  { counterexampleHEquiv n hn hmod with map_rel_iff' := by simp [counterexampleH, hn, hmod] }

/-- Graph isomorphism between `counterexampleH n` and `K₂ + counterexampleX n`. -/
def counterexampleHIsoJoinX {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    counterexampleH n ≃g (⊤ : SimpleGraph (Fin 2)).join (counterexampleX n) :=
  (counterexampleHIso hn hmod).trans (Iso.joinCongr Iso.refl (counterexampleXIso hn hmod).symm)

/-- Model graph `K₂ + (q · K_{1, 3})`. -/
@[expose] def counterexampleGModel (q : ℕ) : SimpleGraph (Fin 2 ⊕ (Σ _ : Fin q, Fin 4)) :=
  (⊤ : SimpleGraph (Fin 2)).join (sigmaGraph fun _ : Fin q ↦ starGraph (0 : Fin 4))

@[simp] theorem counterexampleGModel_adj_inl {q : ℕ} {a b : Fin 2} :
    (counterexampleGModel q).Adj (.inl a) (.inl b) ↔ a ≠ b := by rfl

@[simp] theorem counterexampleGModel_adj_inr {q : ℕ} {u v : Σ _ : Fin q, Fin 4} :
    (counterexampleGModel q).Adj (.inr u) (.inr v) ↔
      (sigmaGraph fun _ : Fin q ↦ starGraph (0 : Fin 4)).Adj u v := by rfl

@[simp] theorem counterexampleGModel_adj_inl_inr {q : ℕ} (a : Fin 2) (v : Σ _ : Fin q, Fin 4) :
    (counterexampleGModel q).Adj (.inl a) (.inr v) := by trivial

@[simp] theorem counterexampleGModel_adj_inr_inl {q : ℕ} (u : Σ _ : Fin q, Fin 4) (b : Fin 2) :
    (counterexampleGModel q).Adj (.inr u) (.inl b) := by trivial

/-- Equivalence identifying `Fin n` with the vertex set of `K₂ + ((n - 2) / 4) · K_{1, 3}`. -/
def counterexampleGEquiv (n : ℕ) (hn : 2 ≤ n) (hmod : n % 4 = 2) :
    Fin n ≃ Fin 2 ⊕ (Σ _ : Fin ((n - 2) / 4), Fin 4) :=
  finAddMulFourEquiv 2 ((n - 2) / 4) n (by omega)

/-- Spectral competitor `K₂ + ((n - 2) / 4) · K_{1, 3}` on `Fin n`. -/
@[expose] def counterexampleG (n : ℕ) : SimpleGraph (Fin n) :=
  if h : 2 ≤ n ∧ n % 4 = 2 then
    (counterexampleGModel ((n - 2) / 4)).comap (counterexampleGEquiv n h.1 h.2)
  else ⊥

/-- Graph isomorphism between `counterexampleG n` and `counterexampleGModel ((n - 2) / 4)`. -/
def counterexampleGIso {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 2) :
    counterexampleG n ≃g counterexampleGModel ((n - 2) / 4) :=
  { counterexampleGEquiv n hn hmod with map_rel_iff' := by simp [counterexampleG, hn, hmod] }

private lemma card_edgeFinset_pathGraph_ce (m : ℕ) :
    (by classical exact (pathGraph m).edgeFinset.card) = m - 1 := by
  classical cases m with
  | zero => simp [Finset.eq_empty_of_isEmpty]
  | succ m =>
    have ht := (isTree_iff_connected_and_card.mp (isTree_pathGraph_add_one m)).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← edgeFinset_card] at ht
    omega

/-- Total edge count of a disjoint union `sigmaGraph G` indexed by `ι`. -/
theorem card_edgeFinset_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (by classical exact (sigmaGraph G).edgeFinset.card) =
      ∑ i : ι, (by classical exact (G i).edgeFinset.card : ℕ) := by
  classical
  let emb : ∀ i : ι, Sym2 (W i) ↪ Sym2 (Σ j, W j) := fun i ↦
    ⟨Sym2.map (Sigma.mk i), Sym2.map.injective sigma_mk_injective⟩
  have huniv : (sigmaGraph G).edgeFinset =
      Finset.univ.biUnion fun i ↦ (G i).edgeFinset.map (emb i) := by
    ext x; induction x using Sym2.ind with | _ u v =>
    rcases u with ⟨i, a⟩; rcases v with ⟨j, b⟩
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_map, Function.Embedding.coeFn_mk, true_and, emb]
    refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨k, e, he, heq⟩ ↦ ?_⟩
    · dsimp only at h hadj; subst h; exact ⟨i, s(a, b), hadj, rfl⟩
    · induction e using Sym2.ind with | _ a' b' =>
      change s((⟨k, a'⟩ : Σ m, W m), (⟨k, b'⟩ : Σ m, W m)) = s(⟨i, a⟩, ⟨j, b⟩) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, haa⟩ := Sigma.ext_iff.mp h1; obtain ⟨rfl, hbb⟩ := Sigma.ext_iff.mp h2
        obtain rfl := eq_of_heq haa; obtain rfl := eq_of_heq hbb; exact ⟨rfl, he⟩
      · obtain ⟨rfl, haa⟩ := Sigma.ext_iff.mp h1; obtain ⟨rfl, hbb⟩ := Sigma.ext_iff.mp h2
        obtain rfl := eq_of_heq haa; obtain rfl := eq_of_heq hbb; exact ⟨rfl, he.symm⟩
  rw [huniv, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map (emb i)
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    obtain ⟨e1, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨e2, _, heq⟩ := Finset.mem_map.mp h2
    induction e1 using Sym2.ind; induction e2 using Sym2.ind
    dsimp [emb] at heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hij (congrArg Sigma.fst h).symm

theorem card_edgeFinset_counterexampleX {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    (by classical exact (counterexampleX n).edgeFinset.card) = 7 + ((n - 10) / 4) * 3 := by
  classical
  have h1 : (counterexampleX n).edgeFinset.card =
      (pathGraph 8 ⊕g sigmaGraph fun _ : Fin ((n - 10) / 4) ↦ pathGraph 4).edgeFinset.card :=
    ((counterexampleXIso hn hmod).card_edgeFinset_eq).trans (card_edgeFinset_congr_cf _ _)
  have h2 : (pathGraph 8 ⊕g sigmaGraph fun _ : Fin ((n - 10) / 4) ↦ pathGraph 4).edgeFinset.card =
      (pathGraph 8).edgeFinset.card +
        (sigmaGraph fun _ : Fin ((n - 10) / 4) ↦ pathGraph 4).edgeFinset.card :=
    card_edgeFinset_sum
  have h3 : (sigmaGraph fun _ : Fin ((n - 10) / 4) ↦ pathGraph 4).edgeFinset.card =
      ((n - 10) / 4) * (pathGraph 4).edgeFinset.card := by
    rw [card_edgeFinset_congr_cf (fintypeEdgeSet _) _,
      card_edgeFinset_sigmaGraph (fun _ : Fin ((n - 10) / 4) ↦ pathGraph 4),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    exact card_edgeFinset_congr_cf _ (fintypeEdgeSet _)
  rw [card_edgeFinset_congr_cf _ (fintypeEdgeSet _), h1, h2, h3,
    card_edgeFinset_congr_cf (fintypeEdgeSet _) _, card_edgeFinset_pathGraph_ce 8,
    card_edgeFinset_congr_cf (fintypeEdgeSet _) _, card_edgeFinset_pathGraph_ce 4]

theorem card_edgeFinset_counterexampleX_real_sub_le {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    |((by classical exact (counterexampleX n).edgeFinset.card : ℕ) : ℝ) -
      (3 / 4 : ℝ) * (n : ℝ)| ≤ 1 := by
  rw [card_edgeFinset_counterexampleX hn hmod]
  have hq_r : (4 : ℝ) * (((n - 10) / 4 : ℕ) : ℝ) = (n : ℝ) - 10 := by
    exact_mod_cast (by omega : 4 * ((n - 10) / 4) = n - 10)
  push_cast
  rw [show (7 + (((n - 10) / 4 : ℕ) : ℝ) * 3) - (3 / 4 : ℝ) * (n : ℝ) = -(1 / 2 : ℝ) by
    linarith]
  norm_num

theorem card_edgeFinset_counterexampleH {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    (by classical exact (counterexampleH n).edgeFinset.card) =
      2 * (n - 2) + 1 + 7 + ((n - 10) / 4) * 3 := by
  classical
  rw [(counterexampleHIsoJoinX hn hmod).card_edgeFinset_eq,
    card_edgeFinset_congr_cf _ (fintypeEdgeSet _), card_edgeFinset_join_top, Fintype.card_fin,
    card_edgeFinset_congr_cf _ (fintypeEdgeSet _), card_edgeFinset_counterexampleX hn hmod]
  norm_num; omega

/-! ### 3. `FamilyFree` Verification for `counterexampleH` and `counterexampleG` -/

private lemma not_isAcyclic_of_cycleGraph {m : ℕ} (hm : 3 ≤ m) : ¬ (cycleGraph m).IsAcyclic :=
  fun ha ↦ by obtain ⟨_, p, hp, _⟩ := (cycleGraph_isContained_iff hm).mp ⟨Copy.id _⟩; exact ha p hp

private lemma walk_sigma_fst {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)} :
    ∀ {u v : Σ i, W i}, (sigmaGraph G).Walk u v → u.1 = v.1
  | _, _, .nil => rfl | _, _, .cons hadj q => hadj.1.trans (walk_sigma_fst q)

private lemma walk_sum_isLeft {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    ∀ {u v : V₁ ⊕ V₂}, (G₁ ⊕g G₂).Walk u v → u.isLeft = v.isLeft
  | _, _, .nil => rfl
  | u, _, .cons (v := w) hadj q => by
    have h : u.isLeft = w.isLeft := by rcases u with a | b <;> rcases w with c | d <;> simp_all
    exact h.trans (walk_sum_isLeft q)

private lemma walk_sum_sigma_fst_eq {V₁ ι : Type*} {W : ι → Type*} {G₁ : SimpleGraph V₁}
    {G : ∀ i, SimpleGraph (W i)} {u v : V₁ ⊕ Σ i, W i} (p : (G₁ ⊕g sigmaGraph G).Walk u v) :
    ∀ {i j a b}, u = .inr ⟨i, a⟩ → v = .inr ⟨j, b⟩ → i = j := by
  induction p with
  | nil => exact fun hu hv ↦ (Sigma.ext_iff.mp (Sum.inr.inj (hu.symm.trans hv))).1
  | @cons _ w _ hadj _ ih =>
    intro i j a b hu hv; subst hu
    rcases w with x | ⟨k, d⟩
    · simp at hadj
    · obtain ⟨hik, _⟩ := (sigmaGraph_adj_mk G a d).mp (sum_adj_inr.mp hadj)
      exact hik.trans (ih rfl hv)

private lemma isAcyclic_sigmaGraph {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)}
    (h : ∀ i, (G i).IsAcyclic) : (sigmaGraph G).IsAcyclic := fun v c hc ↦ by
  obtain ⟨f⟩ := (cycleGraph_isContained_iff hc.three_le_length).mpr ⟨v, c, hc, rfl⟩
  let h0 : Fin c.length := ⟨0, by have := hc.three_le_length; omega⟩
  let i₀ := (f h0).1
  have hfst : ∀ w, (f w).1 = i₀ := fun w ↦
    (walk_sigma_fst ((preconnected_cycleGraph h0 w).some.map f.toHom)).symm
  let gfun : Fin c.length → W i₀ := fun w ↦ hfst w ▸ (f w).2
  have hg_mk : ∀ w, (⟨i₀, gfun w⟩ : Σ i, W i) = f w := fun w ↦
    Sigma.ext (hfst w).symm (eqRec_heq _ _)
  exact not_isAcyclic_of_cycleGraph hc.three_le_length ((h i₀).comap
    ⟨gfun, fun {a b} hadj ↦ by
      have h' : (sigmaGraph G).Adj (f a) (f b) := f.toHom.map_adj hadj
      rw [← hg_mk a, ← hg_mk b] at h'
      exact (sigmaGraph_adj_mk_mk G (gfun a) (gfun b)).mp h'⟩
    fun a b heq ↦ f.injective ((hg_mk a).symm.trans (congrArg (Sigma.mk i₀) heq) |>.trans
      (hg_mk b)))

private noncomputable def copyRightOfInr {W U : Type*} {F : SimpleGraph W} {Y : SimpleGraph U}
    (f : F.Copy ((⊤ : SimpleGraph (Fin 2)).join Y)) (hr : ∀ w, ∃ u, f w = .inr u) : F.Copy Y :=
  ⟨⟨fun w ↦ (hr w).choose, fun {a b} hab ↦ by
    have ha : ((⊤ : SimpleGraph (Fin 2)).join Y).Adj (f a) (f b) := f.toHom.map_adj hab
    rwa [(hr a).choose_spec, (hr b).choose_spec, join_adj_inr] at ha⟩,
    fun a b heq ↦ f.injective
      ((hr a).choose_spec.trans (congrArg Sum.inr heq) |>.trans (hr b).choose_spec.symm)⟩

private lemma copy_inr_into_connectedComponent {W U : Type*} [Fintype W] [Finite U]
    {C : SimpleGraph W} (hC : C.Connected) {Y : SimpleGraph U}
    (g : C.Copy ((⊤ : SimpleGraph (Fin 2)).join Y)) (hr : ∀ w, ∃ u, g w = .inr u) :
    ∃ c : Y.ConnectedComponent, (∀ w, (hr w).choose ∈ c.supp) ∧
      Fintype.card W ≤ Nat.card ↥c ∧ C ⊑ c.toSimpleGraph := by
  classical
  obtain ⟨w₀⟩ := hC.nonempty; let c := Y.connectedComponentMk (hr w₀).choose
  let g' := copyRightOfInr g hr
  have hmem : ∀ w, (hr w).choose ∈ c.supp := fun w ↦
    (ConnectedComponent.mem_supp_iff _ _).mpr <| ConnectedComponent.eq.mpr
      (((hC w₀ w).some.map g'.toHom).reachable.symm)
  let gfun : W → ↥c := fun w ↦ ⟨(hr w).choose, hmem w⟩
  have ginj : Function.Injective gfun := fun _ _ heq ↦ g'.injective (congrArg Subtype.val heq)
  have := Fintype.ofFinite ↥c
  exact ⟨c, hmem, by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective gfun ginj,
    ⟨⟨⟨gfun, fun hab ↦ g'.toHom.map_adj hab⟩, ginj⟩⟩⟩

private lemma no_two_five_in_right {W₁ W₂ U : Type*} [Fintype W₁] [Fintype W₂] [Finite U]
    {A₁ : SimpleGraph W₁} {A₂ : SimpleGraph W₂} {Y : SimpleGraph U}
    (hcard : ∀ c : Y.ConnectedComponent, Nat.card ↥c ≤ 8)
    (huniq : ∀ c₁ c₂ : Y.ConnectedComponent, 5 ≤ Nat.card ↥c₁ → 5 ≤ Nat.card ↥c₂ → c₁ = c₂)
    (hA₁ : A₁.Connected) (hA₂ : A₂.Connected)
    (h51 : 5 ≤ Fintype.card W₁) (h52 : 5 ≤ Fintype.card W₂)
    (g₁ : A₁.Copy ((⊤ : SimpleGraph (Fin 2)).join Y))
    (g₂ : A₂.Copy ((⊤ : SimpleGraph (Fin 2)).join Y))
    (hdisj : ∀ x y, g₁ x ≠ g₂ y) (hr1 : ∀ x, ∃ u, g₁ x = .inr u)
    (hr2 : ∀ y, ∃ u, g₂ y = .inr u) : False := by
  classical
  obtain ⟨c₁, hm₁, hc₁, _⟩ := copy_inr_into_connectedComponent hA₁ g₁ hr1
  obtain ⟨c₂, hm₂, hc₂, _⟩ := copy_inr_into_connectedComponent hA₂ g₂ hr2
  have hce : c₁ = c₂ := huniq c₁ c₂ (h51.trans hc₁) (h52.trans hc₂); subst hce
  let φ : W₁ ⊕ W₂ → ↥c₁ := Sum.elim (fun x ↦ ⟨(hr1 x).choose, hm₁ x⟩)
    (fun y ↦ ⟨(hr2 y).choose, hm₂ y⟩)
  have hφ : Function.Injective φ := fun a b hab ↦ by
    have hv : (φ a).1 = (φ b).1 := congrArg Subtype.val hab
    rcases a with x | y <;> rcases b with x' | y'
    · exact congrArg Sum.inl (g₁.injective
        ((hr1 x).choose_spec.trans (congrArg Sum.inr hv) |>.trans (hr1 x').choose_spec.symm))
    · exact (hdisj x y'
        ((hr1 x).choose_spec.trans (congrArg Sum.inr hv) |>.trans (hr2 y').choose_spec.symm)).elim
    · exact (hdisj x' y
        ((hr1 x').choose_spec.trans (congrArg Sum.inr hv.symm) |>.trans
          (hr2 y).choose_spec.symm)).elim
    · exact congrArg Sum.inr (g₂.injective
        ((hr2 y).choose_spec.trans (congrArg Sum.inr hv) |>.trans (hr2 y').choose_spec.symm))
  have := Fintype.ofFinite ↥c₁
  have hle := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := ↥c₁)] at hle; have := hcard c₁; omega

private lemma k26_inl_right_of_copy {W U : Type*} [Fintype U]
    {R : SimpleGraph W} {Y : SimpleGraph U} [DecidableRel Y.Adj] (hdeg : ∀ u : U, Y.degree u ≤ 3)
    (f : (completeBipartiteGraph (Fin 2) (Fin 6) ⊕g R).Copy ((⊤ : SimpleGraph (Fin 2)).join Y)) :
    ∀ w : W, ∃ u : U, f (.inr w) = .inr u := by
  classical
  have hinl : ∀ a : Fin 2, ∃ b : Fin 2, f (.inl (.inl a)) = .inl b := fun a ↦ by
    cases hb : f (.inl (.inl a)) with
    | inl b => exact ⟨b, rfl⟩
    | inr u =>
      let g : Fin 6 → ((⊤ : SimpleGraph (Fin 2)).join Y).neighborFinset (.inr u) := fun j ↦
        ⟨f (.inl (.inr j)), (mem_neighborFinset _ _ _).mpr
          (hb ▸ f.toHom.map_adj (sum_adj_inl.mpr (by simp)))⟩
      have hcard := Fintype.card_le_of_injective g fun _ _ h ↦
        Sum.inr.inj (Sum.inl.inj (f.injective (congrArg Subtype.val h)))
      rw [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree, degree_join_inr,
        Fintype.card_fin] at hcard
      have := hdeg u; omega
  obtain ⟨b0, hb0⟩ := hinl 0; obtain ⟨b1, hb1⟩ := hinl 1
  intro w; cases hw : f (.inr w) with
  | inr u => exact ⟨u, rfl⟩
  | inl b => fin_cases b0 <;> fin_cases b1 <;> fin_cases b <;> first
      | exact absurd (f.injective (hb0.trans hb1.symm)) (by simp)
      | exact absurd (f.injective (hw.trans hb0.symm)) (by simp)
      | exact absurd (f.injective (hw.trans hb1.symm)) (by simp)

private lemma exists_good_blocks_of_sigma {ι U : Type*} [Fintype ι]
    {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)} {Y : SimpleGraph U}
    (f : (sigmaGraph G).Copy ((⊤ : SimpleGraph (Fin 2)).join Y)) :
    ∃ s : Finset ι, Fintype.card ι - 2 ≤ s.card ∧ ∀ i ∈ s, ∀ x, ∃ u : U, f ⟨i, x⟩ = .inr u := by
  classical
  let bad := Finset.univ.filter fun i : ι ↦ ¬ ∀ x, ∃ u : U, f ⟨i, x⟩ = Sum.inr u
  have hhit : ∀ i ∈ bad, ∃ x : W i, ∃ a : Fin 2, f ⟨i, x⟩ = .inl a := fun i hi ↦ by
    have := (Finset.mem_filter.mp hi).2; push Not at this
    obtain ⟨x, hx⟩ := this; cases hf : f ⟨i, x⟩ with
    | inl a => exact ⟨x, a, hf⟩
    | inr u => exact (hx u hf).elim
  let φ : bad → Fin 2 := fun i ↦ (hhit i.1 i.2).choose_spec.choose
  have hφ : Function.Injective φ := fun i j heq ↦ Subtype.ext <| by
    have h1 := (hhit i.1 i.2).choose_spec.choose_spec
    have h2 := (hhit j.1 j.2).choose_spec.choose_spec
    exact congrArg Sigma.fst (f.injective (h1.trans ((congrArg Sum.inl heq).trans h2.symm)))
  have hbad : bad.card ≤ 2 := by simpa using Fintype.card_le_of_injective φ hφ
  refine ⟨Finset.univ \ bad, ?_, fun i hi ↦ by
    by_contra hnot
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)⟩
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  rw [Finset.card_univ] at this; omega

private lemma exists_inr_of_sum_three {A B C U : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    {GC : SimpleGraph C} {Y : SimpleGraph U}
    (f : (GA ⊕g (GB ⊕g GC)).Copy ((⊤ : SimpleGraph (Fin 2)).join Y)) :
    (∀ a, ∃ u, f (.inl a) = .inr u) ∨ (∀ b, ∃ u, f (.inr (.inl b)) = .inr u) ∨
      (∀ c, ∃ u, f (.inr (.inr c)) = .inr u) := by
  by_contra! h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  have hhit : ∀ {z}, (∀ u, f z ≠ .inr u) → ∃ i : Fin 2, f z = .inl i := fun {z} hz ↦ by
    cases hf : f z with
    | inl i => exact ⟨i, rfl⟩
    | inr u => exact (hz u hf).elim
  obtain ⟨i1, hi1⟩ := hhit ha; obtain ⟨i2, hi2⟩ := hhit hb; obtain ⟨i3, hi3⟩ := hhit hc
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> first
    | exact absurd (f.injective (hi1.trans hi2.symm)) (by simp)
    | exact absurd (f.injective (hi1.trans hi3.symm)) (by simp)
    | exact absurd (f.injective (hi2.trans hi3.symm)) (by simp)

private lemma two_of_four_inr {A B C D U : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    {GC : SimpleGraph C} {GD : SimpleGraph D} {Y : SimpleGraph U}
    (f : ((GA ⊕g GB) ⊕g (GC ⊕g GD)).Copy ((⊤ : SimpleGraph (Fin 2)).join Y)) :
    let P : Fin 4 → Prop := fun
      | 0 => ∀ a, ∃ u, f (.inl (.inl a)) = .inr u
      | 1 => ∀ b, ∃ u, f (.inl (.inr b)) = .inr u
      | 2 => ∀ c, ∃ u, f (.inr (.inl c)) = .inr u
      | 3 => ∀ d, ∃ u, f (.inr (.inr d)) = .inr u
    ∃ i j : Fin 4, i ≠ j ∧ P i ∧ P j := by
  classical
  intro P
  let tag : Fin 4 → (A ⊕ B) ⊕ (C ⊕ D) → Prop
    | 0, .inl (.inl _) => True | 1, .inl (.inr _) => True
    | 2, .inr (.inl _) => True | 3, .inr (.inr _) => True
    | _, _ => False
  let bad := Finset.univ.filter fun i : Fin 4 ↦ ¬ P i
  have hhit : ∀ i ∈ bad, ∃ z : (A ⊕ B) ⊕ (C ⊕ D), ∃ a : Fin 2, tag i z ∧ f z = .inl a :=
    fun i hi ↦ by
      have hp := (Finset.mem_filter.mp hi).2
      fin_cases i <;> dsimp only [P] at hp <;> push Not at hp
      · obtain ⟨x, hx⟩ := hp; cases hf : f (.inl (.inl x)) with
        | inl a => exact ⟨_, a, trivial, hf⟩ | inr u => exact (hx u hf).elim
      · obtain ⟨x, hx⟩ := hp; cases hf : f (.inl (.inr x)) with
        | inl a => exact ⟨_, a, trivial, hf⟩ | inr u => exact (hx u hf).elim
      · obtain ⟨x, hx⟩ := hp; cases hf : f (.inr (.inl x)) with
        | inl a => exact ⟨_, a, trivial, hf⟩ | inr u => exact (hx u hf).elim
      · obtain ⟨x, hx⟩ := hp; cases hf : f (.inr (.inr x)) with
        | inl a => exact ⟨_, a, trivial, hf⟩ | inr u => exact (hx u hf).elim
  let φ : bad → Fin 2 := fun i ↦ (hhit i.1 i.2).choose_spec.choose
  have htag_eq : ∀ {i j : Fin 4} {z}, tag i z → tag j z → i = j := fun {i j z} hi hj ↦ by
    fin_cases i <;> fin_cases j <;> rcases z with (_ | _) | (_ | _) <;>
      simp only [tag] at hi hj <;> rfl
  have hφ : Function.Injective φ := fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ Subtype.ext <| by
    have ⟨hz1, hf1⟩ := (hhit i hi).choose_spec.choose_spec
    have ⟨hz2, hf2⟩ := (hhit j hj).choose_spec.choose_spec
    have hzeq := f.injective (hf1.trans ((congrArg Sum.inl heq).trans hf2.symm))
    exact htag_eq hz1 (hzeq ▸ hz2)
  have hbad : bad.card ≤ 2 := by simpa using Fintype.card_le_of_injective φ hφ
  have hgood : 2 ≤ (Finset.univ \ bad).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ bad).card)
  exact ⟨i, j, hij, by_contra fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h⟩), by_contra fun h ↦ (Finset.mem_sdiff.mp hj).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

private lemma familyFree_join_top_two_of_forest {U : Type*} [Fintype U] (Y : SimpleGraph U)
    [DecidableRel Y.Adj] (hacyc : Y.IsAcyclic) (hdeg : ∀ u : U, Y.degree u ≤ 3)
    (hcard : ∀ c : Y.ConnectedComponent, Nat.card ↥c ≤ 8)
    (huniq : ∀ c₁ c₂ : Y.ConnectedComponent, 5 ≤ Nat.card ↥c₁ → 5 ≤ Nat.card ↥c₂ → c₁ = c₂)
    (h8 : ∀ c : Y.ConnectedComponent, 5 ≤ Nat.card ↥c →
      (Nat.card ↥c = 8 → Nonempty (c.toSimpleGraph ≃g pathGraph 8)) ∧ ∀ u : U, Y.degree u ≤ 2) :
    FamilyFree counterexampleFamily ((⊤ : SimpleGraph (Fin 2)).join Y) := by
  classical
  rw [familyFree_counterexampleFamily_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f⟩; obtain ⟨s, hs, hgs⟩ := exists_good_blocks_of_sigma f
    rw [Fintype.card_fin] at hs; obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let hs' : (starGraph (0 : Fin 5)).Copy Y := copyRightOfInr
      ⟨⟨fun c ↦ f ⟨i, c⟩, fun h ↦ f.toHom.map_adj ((sigmaGraph_adj_mk_mk _ _ _).mpr h)⟩,
        fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (f.injective h)).2⟩ (hgs i hi)
    have hd := (degree_starGraph_center (V := Fin 5) (r := 0)) ▸ hs'.degree_le 0
    have := hdeg (hs' 0); simp only [Fintype.card_fin] at hd; omega
  · intro X' Y' hX hY ⟨f⟩; have hr := k26_inl_right_of_copy hdeg f
    exact no_two_five_in_right hcard huniq hX hY (by simp) (by simp)
      ⟨⟨fun x ↦ f (.inr (.inl x)), fun h ↦ f.toHom.map_adj (sum_adj_inr.mpr (sum_adj_inl.mpr h))⟩,
        fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (f.injective h))⟩
      ⟨⟨fun y ↦ f (.inr (.inr y)), fun h ↦ f.toHom.map_adj (sum_adj_inr.mpr (sum_adj_inr.mpr h))⟩,
        fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (f.injective h))⟩
      (fun x y h ↦ by cases f.injective h) (fun x ↦ hr (.inl x)) (fun y ↦ hr (.inr y))
  · intro X' hX ⟨f⟩; have hr := k26_inl_right_of_copy hdeg f
    let g : X'.Copy _ := ⟨⟨fun x ↦ f (.inr (.inr x)), fun h ↦ f.toHom.map_adj
      (sum_adj_inr.mpr (sum_adj_inr.mpr h))⟩,
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (f.injective h))⟩
    obtain ⟨c, _, hc, _⟩ := copy_inr_into_connectedComponent hX g (fun x ↦ hr (.inr x))
    have hdeg2 := (h8 c (by simp only [Fintype.card_fin] at hc; omega)).2
    let gs : (starGraph (0 : Fin 4)).Copy Y := copyRightOfInr
      ⟨⟨fun a ↦ f (.inr (.inl a)), fun h ↦ f.toHom.map_adj (sum_adj_inr.mpr (sum_adj_inl.mpr h))⟩,
        fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (f.injective h))⟩ (fun a ↦ hr (.inl a))
    have hd := (degree_starGraph_center (V := Fin 4) (r := 0)) ▸ gs.degree_le 0
    have := hdeg2 (gs 0); simp only [Fintype.card_fin] at hd; omega
  · intro X' hX ⟨f⟩; have hr := k26_inl_right_of_copy hdeg f
    let g : X'.Copy _ := ⟨⟨fun w ↦ f (.inr w), fun hadj ↦ f.toHom.map_adj (sum_adj_inr.mpr hadj)⟩,
      fun _ _ h ↦ Sum.inr.inj (f.injective h)⟩
    obtain ⟨c, _, hc, _⟩ := copy_inr_into_connectedComponent hX g hr
    have := hcard c; simp only [Fintype.card_fin] at hc; omega
  · intro X' hX hne ⟨f⟩; have hr := k26_inl_right_of_copy hdeg f
    let g : X'.Copy _ := ⟨⟨fun w ↦ f (.inr w), fun hadj ↦ f.toHom.map_adj (sum_adj_inr.mpr hadj)⟩,
      fun _ _ h ↦ Sum.inr.inj (f.injective h)⟩
    obtain ⟨c, _, hc, ⟨hsub⟩⟩ := copy_inr_into_connectedComponent hX g hr
    have hc8 : Nat.card ↥c = 8 := by have := hcard c; simp only [Fintype.card_fin] at hc; omega
    obtain ⟨e⟩ := (h8 c (by omega)).1 hc8; let h := e.toCopy.comp hsub
    let eX : Fin 8 ≃ Fin 8 :=
      Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨h.injective, rfl⟩)
    let X₁ : SimpleGraph (Fin 8) := X'.map eX.toEmbedding
    have hle : X₁ ≤ pathGraph 8 := by rintro u v ⟨_, a, b, hab, rfl, rfl⟩; exact h.toHom.map_adj hab
    have hle7 : 7 ≤ X₁.edgeFinset.card := by
      have hc1 := (((Iso.map eX X').connected_iff).mp hX).card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
        ← edgeFinset_card] at hc1
      rw [card_edgeFinset_congr_cf (fintypeEdgeSet _) (fintypeEdgeSet _)] at hc1
      change 8 ≤ X₁.edgeFinset.card + 1 at hc1; omega
    have heq_edges : X₁.edgeFinset = (pathGraph 8).edgeFinset := Finset.eq_of_subset_of_card_le
      (fun s hs ↦ mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp hs)))
      (by rw [card_edgeFinset_congr_cf _ (fintypeEdgeSet _), card_edgeFinset_pathGraph_ce 8]; omega)
    exact hne ⟨(Iso.map eX X').trans ((by ext u v; rw [← mem_edgeSet, ← mem_edgeFinset, heq_edges,
      mem_edgeFinset, mem_edgeSet] : X₁ = pathGraph 8) ▸ Iso.refl)⟩
  · intro X₀ X₁ X₂ X₃ h₀ h₁ h₂ h₃ ⟨f⟩
    obtain ⟨i, j, hij, hi, hj⟩ := two_of_four_inr f
    let Xg : Fin 4 → SimpleGraph (Fin 5) := ![X₀, X₁, X₂, X₃]
    let emb : ∀ k : Fin 4, Fin 5 → (Fin 5 ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 5)
      | 0 => Sum.inl ∘ Sum.inl | 1 => Sum.inl ∘ Sum.inr
      | 2 => Sum.inr ∘ Sum.inl | 3 => Sum.inr ∘ Sum.inr
    have hemb_inj : ∀ k, Function.Injective (emb k) := fun
      | 0 => Sum.inl_injective.comp Sum.inl_injective
      | 1 => Sum.inl_injective.comp Sum.inr_injective
      | 2 => Sum.inr_injective.comp Sum.inl_injective
      | 3 => Sum.inr_injective.comp Sum.inr_injective
    have hemb_disj : ∀ a b : Fin 4, a ≠ b → ∀ x y, emb a x ≠ emb b y := fun a b hab x y h ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | cases h
    have hemb_adj : ∀ k {x y : Fin 5}, (Xg k).Adj x y →
        ((X₀ ⊕g X₁) ⊕g (X₂ ⊕g X₃)).Adj (emb k x) (emb k y) := fun k {x y} hadj ↦ by
      fin_cases k <;>
        simp only [Xg, emb, Function.comp_apply, sum_adj_inl, sum_adj_inr] at hadj ⊢ <;>
        exact hadj
    have hconn : ∀ k, (Xg k).Connected := fun k ↦ by fin_cases k <;> assumption
    have hrin : ∀ k : Fin 4,
        (match k with
        | 0 => ∀ a, ∃ u, f (.inl (.inl a)) = .inr u
        | 1 => ∀ b, ∃ u, f (.inl (.inr b)) = .inr u
        | 2 => ∀ c, ∃ u, f (.inr (.inl c)) = .inr u
        | 3 => ∀ d, ∃ u, f (.inr (.inr d)) = .inr u) →
        ∀ x, ∃ u, f (emb k x) = .inr u := fun k hk ↦ by fin_cases k <;> exact hk
    exact no_two_five_in_right hcard huniq (hconn i) (hconn j) (by simp) (by simp)
      ⟨⟨fun x ↦ f (emb i x), fun h ↦ f.toHom.map_adj (hemb_adj i h)⟩,
        fun _ _ h ↦ hemb_inj i (f.injective h)⟩
      ⟨⟨fun y ↦ f (emb j y), fun h ↦ f.toHom.map_adj (hemb_adj j h)⟩,
        fun _ _ h ↦ hemb_inj j (f.injective h)⟩
      (fun x y h ↦ hemb_disj i j hij x y (f.injective h)) (hrin i hi) (hrin j hj)
  · intro i j k hi1 _ hj1 _ hk1 _ ⟨f⟩
    rcases exists_inr_of_sum_three f with hr | hr | hr
    · let hc := copyRightOfInr
        ⟨⟨fun x ↦ f (.inl x), fun h ↦ f.toHom.map_adj (sum_adj_inl.mpr h)⟩,
          fun _ _ h ↦ Sum.inl.inj (f.injective h)⟩ hr
      exact not_isAcyclic_of_cycleGraph hi1 (hacyc.comap hc.toHom hc.injective)
    · let hc := copyRightOfInr
        ⟨⟨fun x ↦ f (.inr (.inl x)),
          fun h ↦ f.toHom.map_adj (sum_adj_inr.mpr (sum_adj_inl.mpr h))⟩,
          fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (f.injective h))⟩ hr
      exact not_isAcyclic_of_cycleGraph hj1 (hacyc.comap hc.toHom hc.injective)
    · let hc := copyRightOfInr
        ⟨⟨fun x ↦ f (.inr (.inr x)),
          fun h ↦ f.toHom.map_adj (sum_adj_inr.mpr (sum_adj_inr.mpr h))⟩,
          fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (f.injective h))⟩ hr
      exact not_isAcyclic_of_cycleGraph hk1 (hacyc.comap hc.toHom hc.injective)

theorem familyFree_counterexampleH {n : ℕ} (hn : 10 ≤ n) (hmod : n % 4 = 2) :
    FamilyFree counterexampleFamily (counterexampleH n) := by
  classical
  rw [(counterexampleHIso hn hmod).familyFree_iff]
  let q := (n - 10) / 4; let Y := counterexampleXModel q
  have hacyc : Y.IsAcyclic := isAcyclic_sum_iff.mpr
    ⟨(isTree_pathGraph_add_one 7).isAcyclic,
      isAcyclic_sigmaGraph fun _ : Fin q ↦ (isTree_pathGraph_add_one 3).isAcyclic⟩
  have hdeg : ∀ u, Y.degree u ≤ 2 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree]; rcases u with a | ⟨i, a⟩
    · refine (Finset.card_le_card (t := ({.inl ⟨a.val - 1, by omega⟩,
        .inl ⟨min (a.val + 1) 7, by omega⟩} : Finset _)) fun v hv ↦ ?_).trans Finset.card_le_two
      rw [mem_neighborFinset] at hv; rcases v with b | ⟨j, b⟩
      · have hadj : (pathGraph 8).Adj a b := sum_adj_inl.mp hv; rw [pathGraph_adj] at hadj
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp [Y, counterexampleXModel] at hv
    · refine (Finset.card_le_card (t := ({.inr ⟨i, ⟨a.val - 1, by omega⟩⟩,
        .inr ⟨i, ⟨min (a.val + 1) 3, by omega⟩⟩} : Finset _)) fun v hv ↦ ?_).trans
        Finset.card_le_two
      rw [mem_neighborFinset] at hv; rcases v with b | ⟨j, b⟩
      · simp [Y, counterexampleXModel] at hv
      · change (pathGraph 8 ⊕g sigmaGraph fun _ : Fin q ↦ pathGraph 4).Adj (.inr ⟨i, a⟩)
          (.inr ⟨j, b⟩) at hv
        have hv' := sum_adj_inr.mp hv
        change (sigmaGraph fun _ : Fin q ↦ pathGraph 4).Adj ⟨i, a⟩ ⟨j, b⟩ at hv'
        obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk (fun _ : Fin q ↦ pathGraph 4) a b).mp hv'
        dsimp only at hadj'; rw [pathGraph_adj] at hadj'
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sigma.mk.inj_iff,
          Fin.ext_iff, heq_eq_eq, true_and]; omega
  let c0 := Y.connectedComponentMk (.inl 0)
  have hcomp0 : ∀ a : Fin 8, Y.connectedComponentMk (.inl a) = c0 := fun a ↦
    ConnectedComponent.eq.mpr (((connected_pathGraph_add_one 7 a 0).some.map
      ⟨Sum.inl, fun h ↦ sum_adj_inl.mpr h⟩).reachable)
  have hc0_iso : Nonempty (c0.toSimpleGraph ≃g pathGraph 8) := by
    let f : Fin 8 → ↥c0 := fun a ↦ ⟨.inl a, (ConnectedComponent.mem_supp_iff _ _).mpr (hcomp0 a)⟩
    have hbij : Function.Bijective f :=
      ⟨fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦ by
        obtain ⟨p⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp hu)
        rcases u with a | ⟨i, a⟩
        · exact ⟨a, rfl⟩
        · have h := walk_sum_isLeft p; simp at h⟩
    exact ⟨({ toEquiv := Equiv.ofBijective f hbij
              map_rel_iff' := fun {x y} ↦ by
                simp only [Equiv.ofBijective_apply]
                exact (@sum_adj_inl _ _ (pathGraph 8)
                  (sigmaGraph fun _ : Fin q ↦ pathGraph 4) x y).symm } :
      pathGraph 8 ≃g c0.toSimpleGraph).symm⟩
  have hc_card_le :
      ∀ c : Y.ConnectedComponent, (c = c0 ∧ Nat.card ↥c = 8) ∨ Nat.card ↥c ≤ 4 := fun c ↦ by
    obtain ⟨v, rfl⟩ := c.exists_rep; rcases v with a | ⟨i, a⟩
    · refine Or.inl ⟨hcomp0 a, ?_⟩
      change Nat.card ↥(Y.connectedComponentMk (.inl a)) = 8
      rw [hcomp0 a, Nat.card_eq_fintype_card]
      exact (Fintype.card_congr hc0_iso.some.toEquiv).trans (Fintype.card_fin 8)
    · right
      let inj : ↥(Y.connectedComponentMk (.inr ⟨i, a⟩)) → Fin 4 := fun x ↦
        Sum.elim (fun _ ↦ 0) Sigma.snd x.1
      have hinj : Function.Injective inj := fun x y hxy ↦ Subtype.ext <| by
        obtain ⟨px⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp x.2)
        obtain ⟨py⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp y.2)
        dsimp only [Y, counterexampleXModel] at px py
        rcases hx : x.1 with _ | ⟨ix, ax⟩
        · have h := walk_sum_isLeft px; simp [hx] at h
        · rcases hy : y.1 with _ | ⟨iy, ay⟩
          · have h := walk_sum_isLeft py; simp [hy] at h
          · obtain rfl := walk_sum_sigma_fst_eq px hx rfl
            obtain rfl := walk_sum_sigma_fst_eq py hy rfl
            simp only [inj, hx, hy, Sum.elim_inr] at hxy
            simp only [hxy]
      have := Fintype.ofFinite ↥(Y.connectedComponentMk (.inr ⟨i, a⟩))
      change Nat.card ↥(Y.connectedComponentMk (.inr ⟨i, a⟩)) ≤ 4
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_of_injective inj hinj).trans (Fintype.card_fin 4).le
  have hge5 : ∀ c : Y.ConnectedComponent, 5 ≤ Nat.card ↥c → c = c0 := fun c hc5 ↦ by
    rcases hc_card_le c with ⟨h, _⟩ | h4
    · exact h
    · omega
  exact familyFree_join_top_two_of_forest Y hacyc (fun u ↦ (hdeg u).trans (by omega))
    (fun c ↦ by rcases hc_card_le c with ⟨_, h⟩ | h4 <;> omega)
    (fun c₁ c₂ h₁ h₂ ↦ (hge5 c₁ h₁).trans (hge5 c₂ h₂).symm)
    fun c hc5 ↦ ⟨fun _ ↦ (hge5 c hc5) ▸ hc0_iso, hdeg⟩

theorem familyFree_counterexampleG {n : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 2) :
    FamilyFree counterexampleFamily (counterexampleG n) := by
  classical
  rw [(counterexampleGIso hn hmod).familyFree_iff]
  let q := (n - 2) / 4; let Y := sigmaGraph fun _ : Fin q ↦ starGraph (0 : Fin 4)
  have hacyc : Y.IsAcyclic := isAcyclic_sigmaGraph fun _ ↦ (isTree_starGraph (0 : Fin 4)).isAcyclic
  have hdeg : ∀ u, Y.degree u ≤ 3 := fun ⟨i, a⟩ ↦ by
    dsimp only [Y]; rw [degree_sigmaGraph]; dsimp only
    have := (starGraph (0 : Fin 4)).degree_lt_card_verts a
    simp only [Fintype.card_fin] at this; omega
  have hcard : ∀ c : Y.ConnectedComponent, Nat.card ↥c ≤ 4 := fun c ↦ by
    obtain ⟨⟨i, a⟩, rfl⟩ := c.exists_rep
    have hinj : Function.Injective (fun x : ↥(Y.connectedComponentMk ⟨i, a⟩) ↦ x.1.2) :=
      fun x y hxy ↦ Subtype.ext <| by
        obtain ⟨px⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp x.2)
        obtain ⟨py⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp y.2)
        exact Sigma.ext ((walk_sigma_fst px).trans (walk_sigma_fst py).symm) (heq_of_eq hxy)
    have := Fintype.ofFinite ↥(Y.connectedComponentMk ⟨i, a⟩)
    change Nat.card ↥(Y.connectedComponentMk ⟨i, a⟩) ≤ 4
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective _ hinj).trans (Fintype.card_fin 4).le
  exact familyFree_join_top_two_of_forest Y hacyc hdeg (fun c ↦ (hcard c).trans (by omega))
    (fun c₁ _ h₁ ↦ absurd h₁ (by have := hcard c₁; omega))
    fun c hc5 ↦ absurd hc5 (by have := hcard c; omega)

end Papers.arxiv_2401_07266
