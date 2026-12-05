module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asish Mukhopadhyay, Daniel John, Lucas
   Sarweh, "On generating $k$-factorable graphic sequences with connected (resp.no connected)
   $k$-factors", arXiv:2410.18999 (v1), https://arxiv.org/abs/2410.18999. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import PaperLib.Combinatorics.SimpleGraph.EdgeSwitch
public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai

/-!
# Definitions and Core Bridges for $k$-Factorable Graphic Sequences (`arXiv:2410.18999v1`)

This module formalizes the foundational definitions and basic structural bridges of
Mukhopadhyay, John, and Sarweh (`arXiv:2410.18999v1`), stated on the canonical `Mathlib` and
`PaperLib` carriers `SimpleGraph (Fin n)`, `SimpleGraph.IsGraphical`,
`SimpleGraph.IsErdosGallaiPrefix`, `SimpleGraph.IsErdosGallai`, and `SimpleGraph.IsKFactor`:

1. **Graphic degree sequences and realizations (Definition 1)**: `IsRealization`, bridges to
   `SimpleGraph.IsGraphical`, and complementary degree realizations `complementSeq`.
2. **Erdős–Gallai inequalities (Theorem 1 condition)**: `SatisfiesErdosGallai` (defined on the
   canonical `SimpleGraph.IsErdosGallaiPrefix`) and necessity `IsGraphical.satisfiesErdosGallai`.
3. **$k$-factorable sequences (Definition 2) and general $\kappa$-factors**:
   `IsKFactorableSequence`, `IsSeqFactor`, `HasSeqFactorRealization`, and the necessity half of
   Rao–Rao / Kundu's conjecture (`IsKFactorableSequence.le_and_isGraphical_sub`).
4. **The Zverovich–Zverovich class $K(a, b)$ (Equation 1)**: `InClassK` and `zverovichLength`.
5. **Connected $k$-factors, Rao–Rao inequalities (Equation 2), and graph packing (Definition 3)**:
   `HasConnectedKFactor`, `RaoInequalityAt`, `SatisfiesRaoInequalities`, `ArePackable`, and the
   packing-to-factor bridges (including Chen's complement reduction from Section 4).
6. **Section 3 disconnected $k$-factor sequence family**: `disconnectedSeq` and the proof that
   Equation (2) fails at $s < n / 2$ (`not_raoInequalityAt_disconnectedSeq`).
-/

@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

/-! ### 1. Definition 1: Graphic sequences, realizations, and complements -/

/-- **Definition 1 (`arXiv:2410.18999v1`, Section 1)**: A simple graph `G` on `Fin n` is a
*realization* of a degree sequence `d : Fin n → ℕ` if the degree (neighbor-set cardinality) of
each vertex `i` in `G` equals `d i`. -/
def IsRealization {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, (G.neighborSet i).ncard = d i

theorem isRealization_def {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) :
    IsRealization G d = ∀ i : Fin n, (G.neighborSet i).ncard = d i := rfl

@[simp, grind =]
theorem isRealization_iff {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ} :
    IsRealization G d ↔ ∀ i : Fin n, (G.neighborSet i).ncard = d i := Iff.rfl

/-- Characterization of `IsRealization` in terms of `SimpleGraph.degree`. -/
theorem isRealization_iff_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → ℕ) :
    IsRealization G d ↔ ∀ i : Fin n, G.degree i = d i := by
  refine forall_congr' fun i ↦ ?_
  rw [G.ncard_neighborSet i]

/-- A degree sequence `d : Fin n → ℕ` satisfies the canonical predicate `SimpleGraph.IsGraphical d`
if and only if it admits a realization `G : SimpleGraph (Fin n)`. -/
theorem isGraphical_iff_exists_isRealization {n : ℕ} (d : Fin n → ℕ) :
    SimpleGraph.IsGraphical d ↔ ∃ G : SimpleGraph (Fin n), IsRealization G d :=
  Iff.rfl

/-- In any realization `G` of `d : Fin n → ℕ`, every entry satisfies `d i < n`. -/
theorem IsRealization.lt_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) (i : Fin n) : d i < n := by
  classical
  have hdeg : G.degree i = d i := ((isRealization_iff_degree G d).mp hG) i
  have hlt : G.degree i < Fintype.card (Fin n) := G.degree_lt_card_verts i
  rwa [hdeg, Fintype.card_fin] at hlt

/-- In any realization `G` of `d : Fin n → ℕ`, every entry satisfies `d i ≤ n - 1`. -/
theorem IsRealization.le_sub_one {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) (i : Fin n) : d i ≤ n - 1 := by
  have hlt := hG.lt_of_mem i
  omega

/-- The complementary degree sequence `(n - 1 - d₁, ..., n - 1 - dₙ)` used in Section 4. -/
def complementSeq {n : ℕ} (d : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ n - 1 - d i

@[simp, grind =]
theorem complementSeq_apply {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    complementSeq d i = n - 1 - d i := rfl

/-- If `G` realizes `d`, then the complement graph `Gᶜ` realizes `complementSeq d`. -/
theorem IsRealization.compl {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) : IsRealization Gᶜ (complementSeq d) := by
  classical
  rw [isRealization_iff_degree] at hG ⊢
  intro i
  rw [G.degree_compl i, Fintype.card_fin, hG i, complementSeq_apply]

/-- If `d` is graphical, then its complementary sequence `complementSeq d` is graphical. -/
theorem isGraphical_complementSeq {n : ℕ} {d : Fin n → ℕ}
    (hd : SimpleGraph.IsGraphical d) : SimpleGraph.IsGraphical (complementSeq d) := by
  rcases hd with ⟨G, hG⟩
  exact ⟨Gᶜ, IsRealization.compl hG⟩

/-! ### 2. Theorem 1 Condition: Erdős–Gallai inequalities and necessity -/

/-- A sequence `d : Fin n → ℕ` satisfies the **Erdős–Gallai inequalities** (EGI, Theorem 1(b),
`arXiv:2410.18999v1`, Section 1) if the canonical prefix bound `SimpleGraph.IsErdosGallaiPrefix d k`
holds for every integer `k` with `1 ≤ k ≤ n`. -/
def SatisfiesErdosGallai {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → SimpleGraph.IsErdosGallaiPrefix d k

theorem satisfiesErdosGallai_def {n : ℕ} (d : Fin n → ℕ) :
    SatisfiesErdosGallai d = ∀ k : ℕ, 1 ≤ k → k ≤ n → SimpleGraph.IsErdosGallaiPrefix d k := rfl

@[simp, grind =]
theorem satisfiesErdosGallai_iff {n : ℕ} {d : Fin n → ℕ} :
    SatisfiesErdosGallai d ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → SimpleGraph.IsErdosGallaiPrefix d k :=
  Iff.rfl

/-- For `k ≤ n`, the prefix `{i : Fin n | i.val < k}` has cardinality `k`. -/
theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    #(univ.filter (fun i : Fin n ↦ i.val < k)) = k := by
  trans #(Finset.range k)
  · refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ Fin.ext hij)
      (fun a ha ↦ ⟨⟨a, Nat.lt_of_lt_of_le (Finset.mem_range.mp ha) hk⟩,
        mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
  · exact Finset.card_range k

/-- For `s ≤ n`, the suffix `{i : Fin n | n - s ≤ i.val}` has cardinality `s`. -/
theorem card_filter_sub_le_val {n s : ℕ} (hs : s ≤ n) :
    #(univ.filter (fun i : Fin n ↦ n - s ≤ i.val)) = s := by
  trans #(Finset.range s)
  · refine Finset.card_bij (fun i _ ↦ i.val - (n - s))
      (fun i hi ↦ by
        have hi' := (mem_filter.mp hi).2
        rw [Finset.mem_range]
        omega)
      (fun i hi j hj hij ↦ by
        have hi' := (mem_filter.mp hi).2
        have hj' := (mem_filter.mp hj).2
        exact Fin.ext (by omega))
      (fun a ha ↦ by
        have ha' := Finset.mem_range.mp ha
        refine ⟨⟨n - s + a, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
        dsimp
        omega)
  · exact Finset.card_range s

/-- **Necessity direction of Theorem 1**: every graphical sequence `d : Fin n → ℕ` satisfies the
Erdős–Gallai inequalities. -/
theorem IsGraphical.satisfiesErdosGallai {n : ℕ} {d : Fin n → ℕ}
    (hd : SimpleGraph.IsGraphical d) : SatisfiesErdosGallai d :=
  fun k _ _ ↦ SimpleGraph.IsGraphical.isErdosGallaiPrefix hd k

/-! ### 3. Definition 2: $k$-factorable sequences and general $\kappa$-factors -/

/-- **Definition 2 (`arXiv:2410.18999v1`, Section 1)**: A degree sequence `d : Fin n → ℕ` is
*$k$-factorable* if it has a graphic realization `G` that contains a $k$-regular spanning subgraph
(`G.IsKFactor F k`). -/
def IsKFactorableSequence {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ G F : SimpleGraph (Fin n), IsRealization G d ∧ G.IsKFactor F k

theorem isKFactorableSequence_def {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    IsKFactorableSequence d k =
      ∃ G F : SimpleGraph (Fin n), IsRealization G d ∧ G.IsKFactor F k := rfl

@[simp, grind =]
theorem isKFactorableSequence_iff {n : ℕ} {d : Fin n → ℕ} {k : ℕ} :
    IsKFactorableSequence d k ↔
      ∃ G F : SimpleGraph (Fin n), IsRealization G d ∧ G.IsKFactor F k := Iff.rfl

/-- Equivalence of `IsKFactorableSequence` with the existence of a realization `G` and a spanning
subgraph `F ≤ G` satisfying `F.IsRegularOfDegree k`. -/
theorem isKFactorableSequence_iff_isRegularOfDegree {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    IsKFactorableSequence d k ↔
      ∃ G F : SimpleGraph (Fin n),
        ∃ (_ : DecidableRel F.Adj), IsRealization G d ∧ F ≤ G ∧ F.IsRegularOfDegree k := by
  constructor
  · rintro ⟨G, F, hG, hF⟩
    classical
    exact ⟨G, F, inferInstance, hG, (isKFactor_iff_isRegularOfDegree.mp hF).1,
      (isKFactor_iff_isRegularOfDegree.mp hF).2⟩
  · rintro ⟨G, F, _, hG, hFG, hreg⟩
    exact ⟨G, F, hG, isKFactor_iff_isRegularOfDegree.mpr ⟨hFG, hreg⟩⟩

/-- Every $k$-factorable sequence is graphical. -/
theorem IsKFactorableSequence.isGraphical {n : ℕ} {d : Fin n → ℕ} {k : ℕ}
    (h : IsKFactorableSequence d k) : SimpleGraph.IsGraphical d := by
  rcases h with ⟨G, _, hG, _⟩
  exact ⟨G, hG⟩

/-- A spanning subgraph `F ≤ G` is a `κ`-factor of `G` (for a degree profile `κ : Fin n → ℕ`) if
`F` realizes `κ`. -/
def IsSeqFactor {n : ℕ} (G F : SimpleGraph (Fin n)) (κ : Fin n → ℕ) : Prop :=
  F ≤ G ∧ IsRealization F κ

@[simp, grind =]
theorem isSeqFactor_iff {n : ℕ} {G F : SimpleGraph (Fin n)} {κ : Fin n → ℕ} :
    IsSeqFactor G F κ ↔ F ≤ G ∧ IsRealization F κ := Iff.rfl

/-- A degree sequence `d : Fin n → ℕ` admits a realization containing a `(κ₁, ..., κₙ)`-factor
(as in Kundu's Theorem 2, `arXiv:2410.18999v1`, Section 1). -/
def HasSeqFactorRealization {n : ℕ} (d κ : Fin n → ℕ) : Prop :=
  ∃ G F : SimpleGraph (Fin n), IsRealization G d ∧ IsSeqFactor G F κ

@[simp, grind =]
theorem hasSeqFactorRealization_iff {n : ℕ} {d κ : Fin n → ℕ} :
    HasSeqFactorRealization d κ ↔
      ∃ G F : SimpleGraph (Fin n), IsRealization G d ∧ IsSeqFactor G F κ := Iff.rfl

/-- For a constant profile `fun _ ↦ k`, `IsSeqFactor G F (fun _ ↦ k)` coincides with the canonical
`G.IsKFactor F k`. -/
theorem isSeqFactor_const_iff_isKFactor {n : ℕ} (G F : SimpleGraph (Fin n)) (k : ℕ) :
    IsSeqFactor G F (fun _ ↦ k) ↔ G.IsKFactor F k := by
  classical
  rw [IsSeqFactor, isRealization_iff_degree, isKFactor_iff_isRegularOfDegree, IsRegularOfDegree]

/-- For a constant profile `fun _ ↦ k`, `HasSeqFactorRealization d (fun _ ↦ k)` coincides with
`IsKFactorableSequence d k`. -/
theorem hasSeqFactorRealization_const_iff {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    HasSeqFactorRealization d (fun _ ↦ k) ↔ IsKFactorableSequence d k := by
  simp_rw [HasSeqFactorRealization, IsKFactorableSequence, isSeqFactor_const_iff_isKFactor]

/-- If `F ≤ G` where `G` realizes `d` and `F` realizes `κ`, then `κ i ≤ d i` for all `i` and
`G \ F` realizes `fun i ↦ d i - κ i`. -/
theorem IsRealization.sdiff_of_isSeqFactor {n : ℕ} {G F : SimpleGraph (Fin n)} {d κ : Fin n → ℕ}
    (hG : IsRealization G d) (hF : IsSeqFactor G F κ) :
    (∀ i, κ i ≤ d i) ∧ IsRealization (G \ F) (fun i ↦ d i - κ i) := by
  classical
  rcases hF with ⟨hFG, hFdeg⟩
  rw [isRealization_iff_degree] at hG hFdeg ⊢
  have hle : ∀ i, κ i ≤ d i := fun i ↦ by
    rw [← hG i, ← hFdeg i]
    exact degree_le_of_le hFG
  refine ⟨hle, fun i ↦ ?_⟩
  have hunion : (G \ F).neighborFinset i ∪ F.neighborFinset i = G.neighborFinset i := by
    ext j
    simp only [mem_union, mem_neighborFinset, sdiff_adj]
    exact ⟨fun h ↦ h.elim And.left fun h' ↦ hFG h', fun h ↦
      if hFj : F.Adj i j then Or.inr hFj else Or.inl ⟨h, hFj⟩⟩
  have hdisj : Disjoint ((G \ F).neighborFinset i) (F.neighborFinset i) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_neighborFinset, sdiff_adj] at hj1
    rw [mem_neighborFinset] at hj2
    exact hj1.2 hj2
  have hcard := card_union_of_disjoint hdisj
  rw [hunion, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, hG i, hFdeg i] at hcard
  omega

/-- **Necessity half of Conjecture 1 / Kundu's theorem**: if `d` is $k$-factorable, then
`k ≤ d i` for all `i` and `(d₁ - k, ..., dₙ - k)` is graphical. -/
theorem IsKFactorableSequence.le_and_isGraphical_sub {n : ℕ} {d : Fin n → ℕ} {k : ℕ}
    (h : IsKFactorableSequence d k) :
    (∀ i, k ≤ d i) ∧ SimpleGraph.IsGraphical (fun i ↦ d i - k) := by
  rcases (hasSeqFactorRealization_const_iff d k).mpr h with ⟨G, F, hG, hF⟩
  obtain ⟨hle, hsdiff⟩ := hG.sdiff_of_isSeqFactor hF
  exact ⟨hle, ⟨G \ F, hsdiff⟩⟩

/-! ### 4. Zverovich–Zverovich class $K(a, b)$ (Equation 1) -/

/-- **Equation (1) (`arXiv:2410.18999v1`, Section 1)**: A sequence `d : Fin n → ℕ` belongs to
the Zverovich–Zverovich class $K(a, b)$ if $a \ge d_1 \ge d_2 \ge \cdots \ge d_n \ge b > 0$. -/
def InClassK (a b : ℕ) {n : ℕ} (d : Fin n → ℕ) : Prop :=
  0 < b ∧ b ≤ a ∧ Antitone d ∧ ∀ i : Fin n, b ≤ d i ∧ d i ≤ a

@[simp, grind =]
theorem inClassK_iff {a b n : ℕ} {d : Fin n → ℕ} :
    InClassK a b d ↔ 0 < b ∧ b ≤ a ∧ Antitone d ∧ ∀ i : Fin n, b ≤ d i ∧ d i ≤ a := Iff.rfl

/-- The Zverovich–Zverovich length threshold $l = (a + b + 1)^2 / (4b)$ (Section 1, Theorem 3). -/
noncomputable def zverovichLength (a b : ℕ) : ℚ :=
  ((a + b + 1 : ℚ) ^ 2) / (4 * (b : ℚ))

theorem zverovichLength_def (a b : ℕ) :
    zverovichLength a b = ((a + b + 1 : ℚ) ^ 2) / (4 * (b : ℚ)) := rfl

/-- Clearing the denominator of `zverovichLength a b ≤ (n : ℚ)` when `0 < b`. -/
theorem zverovichLength_le_iff {a b n : ℕ} (hb : 0 < b) :
    zverovichLength a b ≤ (n : ℚ) ↔ (a + b + 1) ^ 2 ≤ 4 * b * n := by
  rw [zverovichLength_def, div_le_iff₀ (by positivity)]
  norm_cast
  ring_nf

/-! ### 5. Section 2: Connected $k$-factors, Rao–Rao inequalities, and packing (Definition 3) -/

/-- A degree sequence `d : Fin n → ℕ` has a **connected $k$-factor** if there exist a realization
`G` of `d` and a connected $k$-factor `F` of `G` (`arXiv:2410.18999v1`, Section 2). -/
def HasConnectedKFactor {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ G F : SimpleGraph (Fin n), IsRealization G d ∧ G.IsKFactor F k ∧ F.Connected

@[simp, grind =]
theorem hasConnectedKFactor_iff {n : ℕ} {d : Fin n → ℕ} {k : ℕ} :
    HasConnectedKFactor d k ↔
      ∃ G F : SimpleGraph (Fin n), IsRealization G d ∧ G.IsKFactor F k ∧ F.Connected := Iff.rfl

theorem HasConnectedKFactor.isKFactorableSequence {n : ℕ} {d : Fin n → ℕ} {k : ℕ}
    (h : HasConnectedKFactor d k) : IsKFactorableSequence d k := by
  rcases h with ⟨G, F, hG, hF, _⟩
  exact ⟨G, F, hG, hF⟩

/-- **Equation (2) (`arXiv:2410.18999v1`, Section 2)**: The Rao–Rao
strict inequality at index `s`:
$\sum_{i=1}^s d_i < s(n - s - 1) + \sum_{i=0}^{s-1} d_{n-i}$. -/
def RaoInequalityAt {n : ℕ} (d : Fin n → ℕ) (s : ℕ) : Prop :=
  ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < s), d i <
    s * (n - s - 1) + ∑ i ∈ univ.filter (fun i : Fin n ↦ n - s ≤ i.val), d i

theorem raoInequalityAt_def {n : ℕ} (d : Fin n → ℕ) (s : ℕ) :
    RaoInequalityAt d s =
      (∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < s), d i <
        s * (n - s - 1) + ∑ i ∈ univ.filter (fun i : Fin n ↦ n - s ≤ i.val), d i) := rfl

/-- A sequence `d : Fin n → ℕ` satisfies all **Rao–Rao inequalities** (Equation 2) if
`RaoInequalityAt d s` holds for all `1 ≤ s` with `2 * s < n` (`s < n / 2`). -/
def SatisfiesRaoInequalities {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → 2 * s < n → RaoInequalityAt d s

@[simp, grind =]
theorem satisfiesRaoInequalities_iff {n : ℕ} {d : Fin n → ℕ} :
    SatisfiesRaoInequalities d ↔ ∀ s : ℕ, 1 ≤ s → 2 * s < n → RaoInequalityAt d s := Iff.rfl

/-- **Definition 3 (`arXiv:2410.18999v1`, Subsection 2.1)**: Two degree sequences
`α, β : Fin n → ℕ` *pack* if they admit edge-disjoint realizations `A` and `B` on `Fin n`. -/
def ArePackable {n : ℕ} (α β : Fin n → ℕ) : Prop :=
  ∃ A B : SimpleGraph (Fin n), IsRealization A α ∧ IsRealization B β ∧ Disjoint A B

theorem arePackable_def {n : ℕ} (α β : Fin n → ℕ) :
    ArePackable α β =
      ∃ A B : SimpleGraph (Fin n), IsRealization A α ∧ IsRealization B β ∧ Disjoint A B := rfl

@[simp, grind =]
theorem arePackable_iff {n : ℕ} {α β : Fin n → ℕ} :
    ArePackable α β ↔
      ∃ A B : SimpleGraph (Fin n), IsRealization A α ∧ IsRealization B β ∧ Disjoint A B := Iff.rfl

theorem ArePackable.symm {n : ℕ} {α β : Fin n → ℕ} (h : ArePackable α β) : ArePackable β α := by
  rcases h with ⟨A, B, hA, hB, hdisj⟩
  exact ⟨B, A, hB, hA, hdisj.symm⟩

/-- If `A` realizes `α`, `B` realizes `β`, and `Disjoint A B`, then `A ⊔ B` realizes `α + β` and
contains `B` as a `β`-factor. -/
theorem IsRealization.sup_of_disjoint {n : ℕ} {A B : SimpleGraph (Fin n)} {α β : Fin n → ℕ}
    (hA : IsRealization A α) (hB : IsRealization B β) (hdisj : Disjoint A B) :
    IsRealization (A ⊔ B) (fun i ↦ α i + β i) ∧ IsSeqFactor (A ⊔ B) B β := by
  classical
  rw [isRealization_iff_degree] at hA hB ⊢
  refine ⟨fun i ↦ ?_, le_sup_right, (isRealization_iff_degree B β).mpr hB⟩
  have hunion : (A ⊔ B).neighborFinset i = A.neighborFinset i ∪ B.neighborFinset i := by
    ext j
    simp [mem_neighborFinset]
  have hdisj_nb : Disjoint (A.neighborFinset i) (B.neighborFinset i) :=
    disjoint_neighborFinset_of_disjoint A B i hdisj
  rw [← (A ⊔ B).card_neighborFinset_eq_degree, hunion, card_union_of_disjoint hdisj_nb,
    A.card_neighborFinset_eq_degree, B.card_neighborFinset_eq_degree, hA i, hB i]

/-- **Subsection 2.1 Packing Characterization (line 237)**: When `∀ i, k ≤ d i`, `d` is
$k$-factorable if and only if `(d₁ - k, ..., dₙ - k)` and `(k, ..., k)` pack. -/
theorem isKFactorableSequence_iff_arePackable {n : ℕ} (d : Fin n → ℕ) (k : ℕ)
    (hkd : ∀ i, k ≤ d i) :
    IsKFactorableSequence d k ↔ ArePackable (fun i ↦ d i - k) (fun _ ↦ k) := by
  rw [← hasSeqFactorRealization_const_iff]
  constructor
  · rintro ⟨G, F, hG, hF⟩
    obtain ⟨_, hsdiff⟩ := hG.sdiff_of_isSeqFactor hF
    exact ⟨G \ F, F, hsdiff, hF.2, disjoint_sdiff_self_left⟩
  · rintro ⟨A, B, hA, hB, hdisj⟩
    obtain ⟨hsup, hfac⟩ := hA.sup_of_disjoint hB hdisj
    have heq : (fun i ↦ d i - k + k) = d := by
      ext i
      exact Nat.sub_add_cancel (hkd i)
    rw [heq] at hsup
    exact ⟨A ⊔ B, B, hsup, hfac⟩

/-- **Section 4 Complement-Packing Reduction (lines 490–491)**: If `A` realizes `d - κ`, `B`
realizes `complementSeq d` (`n - 1 - d`), and `Disjoint A B` (with `κ i ≤ d i < n`), then `Bᶜ`
realizes `d` and `Bᶜ \ A` is a `κ`-factor of `Bᶜ`. -/
theorem isRealization_compl_and_isSeqFactor_of_disjoint {n : ℕ}
    {A B : SimpleGraph (Fin n)} {d κ : Fin n → ℕ}
    (hkle : ∀ i, κ i ≤ d i) (hdlt : ∀ i, d i < n)
    (hA : IsRealization A (fun i ↦ d i - κ i))
    (hB : IsRealization B (complementSeq d))
    (hdisj : Disjoint A B) :
    IsRealization Bᶜ d ∧ IsSeqFactor Bᶜ (Bᶜ \ A) κ := by
  classical
  have hAB : A ≤ Bᶜ := by
    intro u v huv
    exact ⟨huv.ne, fun hBuv ↦ hdisj.le_bot ⟨huv, hBuv⟩⟩
  have hBc : IsRealization Bᶜ d := by
    have h1 := hB.compl
    have heq : complementSeq (complementSeq d) = d := by
      ext i
      have := hdlt i
      simp only [complementSeq_apply]
      omega
    rwa [heq] at h1
  have hAfac : IsSeqFactor Bᶜ A (fun i ↦ d i - κ i) := ⟨hAB, hA⟩
  obtain ⟨_, hsdiff⟩ := hBc.sdiff_of_isSeqFactor hAfac
  have heq : (fun i ↦ d i - (d i - κ i)) = κ := by
    ext i
    have := hkle i
    omega
  rw [heq] at hsdiff
  exact ⟨hBc, sdiff_le, hsdiff⟩

/-! ### 6. Section 3: The sequence family $(n-1, \dots, n-1, x, \dots, x, s, \dots, s)$ -/

/-- **Section 3 sequence family (`arXiv:2410.18999v1`, lines 255–257 & Algorithm 3)**:
The sequence of length `n` having a prefix of length `s` equal to `n - 1`, a middle block of length
`n - 2s` equal to `x`, and a suffix of length `s` equal to `s`. -/
def disconnectedSeq (n s x : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.val < s then n - 1 else if i.val < n - s then x else s

theorem disconnectedSeq_of_lt {n s x : ℕ} {i : Fin n} (hi : i.val < s) :
    disconnectedSeq n s x i = n - 1 := by
  simp [disconnectedSeq, hi]

theorem disconnectedSeq_of_mid {n s x : ℕ} {i : Fin n} (h1 : s ≤ i.val) (h2 : i.val < n - s) :
    disconnectedSeq n s x i = x := by
  have hnot : ¬ i.val < s := not_lt.mpr h1
  simp [disconnectedSeq, hnot, h2]

theorem disconnectedSeq_of_ge {n s x : ℕ} (h2s : 2 * s ≤ n) {i : Fin n} (hi : n - s ≤ i.val) :
    disconnectedSeq n s x i = s := by
  have hnot1 : ¬ i.val < s := by omega
  have hnot2 : ¬ i.val < n - s := not_lt.mpr hi
  simp [disconnectedSeq, hnot1, hnot2]

/-- When `s ≤ x` and `x ≤ n - 1`, `disconnectedSeq n s x` is nonincreasing (`Antitone`). -/
theorem antitone_disconnectedSeq {n s x : ℕ} (hsx : s ≤ x) (hxn : x ≤ n - 1) :
    Antitone (disconnectedSeq n s x) := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  dsimp [disconnectedSeq]
  split_ifs <;> omega

/-- **Section 3 equation (lines 258–264)**: For `1 ≤ s` and `2 * s < n`, the prefix sum of the
first `s` entries of `disconnectedSeq n s x` equals `(n - 1) * s`, and the right-hand side of
Equation (2) equals `s * (n - s - 1) + s * s = (n - 1) * s`, so the strict inequality
`(n - 1) * s < s * (n - s - 1) + s * s` (`RaoInequalityAt (disconnectedSeq n s x) s`) is false. -/
theorem not_raoInequalityAt_disconnectedSeq {n s x : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < n) :
    ¬ RaoInequalityAt (disconnectedSeq n s x) s := by
  rw [RaoInequalityAt]
  set A₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < s)
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hcardA₂ : #A₂ = s := card_filter_val_lt (by omega)
  have hcardA₁ : #A₁ = s := card_filter_sub_le_val (by omega)
  have hsumA₂ : ∑ i ∈ A₂, disconnectedSeq n s x i = s * (n - 1) := by
    calc
      ∑ i ∈ A₂, disconnectedSeq n s x i = ∑ _i ∈ A₂, (n - 1) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_filter] at hi
        exact disconnectedSeq_of_lt hi.2
      _ = s * (n - 1) := by rw [sum_const, smul_eq_mul, hcardA₂]
  have hsumA₁ : ∑ i ∈ A₁, disconnectedSeq n s x i = s * s := by
    calc
      ∑ i ∈ A₁, disconnectedSeq n s x i = ∑ _i ∈ A₁, s := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_filter] at hi
        exact disconnectedSeq_of_ge (by omega) hi.2
      _ = s * s := by rw [sum_const, smul_eq_mul, hcardA₁]
  rw [hsumA₂, hsumA₁]
  have hident : s * (n - s - 1) + s * s = s * (n - 1) := by
    have h1 : n - s - 1 + s = n - 1 := by omega
    calc
      s * (n - s - 1) + s * s = s * (n - s - 1 + s) := (Nat.mul_add s _ _).symm
      _ = s * (n - 1) := by rw [h1]
  rw [hident]
  exact lt_irrefl _

/-- For `1 ≤ s` and `2 * s < n`, `disconnectedSeq n s x` does not satisfy the Rao–Rao
inequalities (2). -/
theorem not_satisfiesRaoInequalities_disconnectedSeq {n s x : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < n) :
    ¬ SatisfiesRaoInequalities (disconnectedSeq n s x) :=
  fun h ↦ not_raoInequalityAt_disconnectedSeq hs h2s (h s hs h2s)

end Papers.arxiv_2410_18999
