module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.Defs

/-!
# Quasiclique, Extension Property, and Admissible Tuple Definitions for `arXiv:2403.01563v1`

This module defines the quasiclique and sequential vertex-extension structures for *The
$k$-representation number of the random graph* (`arXiv:2403.01563v1`) under standard Lean axioms:

- $\alpha$-quasicliques (`quasicliqueEdges`, `IsAlphaQuasiclique`, `quasicliques`,
  `quasicliquesContaining`) and $(\alpha, t)$-good graphs (`expectedQuasicliquesContaining`,
  `expectedQuasicliques`, `expectedQuasicliquesEdge`, `expectedQuasicliquesNonEdge`,
  `IsAlphaTGood`).
- Extension neighborhoods $W_S^j$, $W_{S,x}^j$ (`extNeighbors`, `extNeighborsAdj`), expectations
  $\mu_s^j$, $\omega_s^j$ (`muExt`, `omegaExt`), and Property $\mathscr{P}(\alpha, t)$
  (`InExtensionRange`, `SatisfiesExtensionP`).
- Backward degree sequences $\mathcal{J}_\gamma(U)$ (`backwardDegreeSeqs`), admissible tuples
  $\overrightarrow{\mathcal{B}}_\gamma(U; \mathbf{j})$ and $\overrightarrow{\mathcal{B}}_\gamma(U)$
  (`admissibleTuplesFor`, `admissibleTuples`), and ordered quasiclique tuples
  $\overrightarrow{\mathcal{Q}}_\gamma(U)$ (`orderedQuasicliques`).

## Main declarations

- `Papers.«arxiv-2403.01563».quasicliqueEdges`, `Papers.«arxiv-2403.01563».IsAlphaQuasiclique`,
  `Papers.«arxiv-2403.01563».quasicliques`, `Papers.«arxiv-2403.01563».quasicliquesContaining`,
  `Papers.«arxiv-2403.01563».IsAlphaTGood`.
- `Papers.«arxiv-2403.01563».extNeighbors`, `Papers.«arxiv-2403.01563».extNeighborsAdj`,
  `Papers.«arxiv-2403.01563».muExt`, `Papers.«arxiv-2403.01563».omegaExt`,
  `Papers.«arxiv-2403.01563».SatisfiesExtensionP`.
- `Papers.«arxiv-2403.01563».backwardDegreeSeqs`, `Papers.«arxiv-2403.01563».admissibleTuplesFor`,
  `Papers.«arxiv-2403.01563».admissibleTuples`, `Papers.«arxiv-2403.01563».orderedQuasicliques`.

## Source correspondence

- `Section3.tex`: `\label{def: quasicliques}`, `\label{def: Q_G}`,
  `\label{def: alphatgood}`.
- `Section6.tex`: $W_S^j$, $W_{S,x}^j$, $\mu_s^j$, $\omega_s^j$,
  `\label{def: PropertyP}`, `\label{def: gammasequences}`, $\overrightarrow{\mathcal{B}}_\gamma$,
  $\overrightarrow{\mathcal{Q}}_\gamma$.

## Formalization notes

In `\label{def: quasicliques}` and `\label{def: alphatgood}`, the target edge count
$T = \lfloor (\frac{1}{2} + \alpha)\binom{t}{2} \rfloor$ is rounded to a natural number via
`Nat.floor` (`quasicliqueEdges`), agreeing identically whenever
$(\frac{1}{2} + \alpha)\binom{t}{2} \in \mathbb{N}$; see `Papers/arxiv-2403.01563/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2403_01563

open Finset Real SimpleGraph

/-! ### 1. $\alpha$-Quasicliques and $(\alpha, t)$-Good Graphs -/

/-- Target edge count $T = \lfloor (\frac{1}{2} + \alpha)\binom{t}{2} \rfloor$ of an
$\alpha$-quasiclique on $t$ vertices. -/
noncomputable def quasicliqueEdges (α : ℝ) (t : ℕ) : ℕ :=
  ⌊(1 / 2 + α) * (t.choose 2 : ℝ)⌋₊

lemma quasicliqueEdges_def (α : ℝ) (t : ℕ) :
    quasicliqueEdges α t = ⌊(1 / 2 + α) * (t.choose 2 : ℝ)⌋₊ := by rfl

/-- Definition 3.4 (`\label{def: quasicliques}`): `H` is an $\alpha$-quasiclique on $t$ vertices if
it has $t$ vertices, $T = \lfloor (\frac{1}{2} + \alpha)\binom{t}{2} \rfloor$ edges, and every
vertex degree lies in $(\frac{1}{2} + \alpha \pm \frac{3\alpha}{4})t$. -/
def IsAlphaQuasiclique {W : Type*} [Fintype W] (H : SimpleGraph W) (α : ℝ) (t : ℕ) : Prop :=
  Fintype.card W = t ∧
    Nat.card H.edgeSet = quasicliqueEdges α t ∧
    ∀ v : W, InPM (Nat.card (H.neighborSet v) : ℝ) ((1 / 2 + α) * (t : ℝ)) ((3 * α / 4) * (t : ℝ))

lemma isAlphaQuasiclique_def {W : Type*} [Fintype W] (H : SimpleGraph W) (α : ℝ) (t : ℕ) :
    IsAlphaQuasiclique H α t =
      (Fintype.card W = t ∧ Nat.card H.edgeSet = quasicliqueEdges α t ∧
        ∀ v : W, InPM (Nat.card (H.neighborSet v) : ℝ)
          ((1 / 2 + α) * (t : ℝ)) ((3 * α / 4) * (t : ℝ))) := by rfl

@[simp, grind =]
theorem isAlphaQuasiclique_iff {W : Type*} [Fintype W] {H : SimpleGraph W} {α : ℝ} {t : ℕ} :
    IsAlphaQuasiclique H α t ↔
      Fintype.card W = t ∧ Nat.card H.edgeSet = quasicliqueEdges α t ∧
        ∀ v : W, InPM (Nat.card (H.neighborSet v) : ℝ)
          ((1 / 2 + α) * (t : ℝ)) ((3 * α / 4) * (t : ℝ)) := by exact Iff.rfl

/-- Definition 3.5 (`\label{def: Q_G}`): $\mathcal{Q}_G^{\alpha, t}$, the collection of $t$-vertex
subsets of `V` inducing $\alpha$-quasicliques in `G`. -/
noncomputable def quasicliques {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ)
    (t : ℕ) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun Q ↦
    Q.card = t ∧ inducedEdges G Q = quasicliqueEdges α t ∧
      ∀ v ∈ Q, InPM (inducedDeg G Q v : ℝ) ((1 / 2 + α) * (t : ℝ)) ((3 * α / 4) * (t : ℝ))

@[simp, grind =]
theorem mem_quasicliques_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {α : ℝ} {t : ℕ}
    {Q : Finset V} :
    Q ∈ quasicliques G α t ↔
      Q.card = t ∧ inducedEdges G Q = quasicliqueEdges α t ∧
        ∀ v ∈ Q, InPM (inducedDeg G Q v : ℝ) ((1 / 2 + α) * (t : ℝ)) ((3 * α / 4) * (t : ℝ)) := by
  dsimp [quasicliques]
  simp

/-- `Q ∈ quasicliques G α t` is equivalent to `IsAlphaQuasiclique (G.induce (Q : Set V)) α t`. -/
theorem mem_quasicliques_iff_isAlphaQuasiclique {V : Type*} [Fintype V] (G : SimpleGraph V)
    (α : ℝ) (t : ℕ) (Q : Finset V) :
    Q ∈ quasicliques G α t ↔ IsAlphaQuasiclique (G.induce (Q : Set V)) α t := by
  rw [mem_quasicliques_iff, isAlphaQuasiclique_iff, ← inducedEdges_def]
  have hcard : Fintype.card (Q : Set V) = Q.card := Fintype.card_coe Q
  rw [hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h ⟨v, hv⟩
    have hdeg : Nat.card ((G.induce (Q : Set V)).neighborSet ⟨v, hv⟩) = inducedDeg G Q v := by
      rw [inducedDeg_def]
      refine Nat.card_congr
        { toFun := fun ⟨⟨u, hu⟩, hadj⟩ ↦ ⟨u, hu, hadj⟩
          invFun := fun ⟨u, hu, hadj⟩ ↦ ⟨⟨u, hu⟩, hadj⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hdeg]
    exact h v hv
  · intro h v hv
    have hdeg : inducedDeg G Q v = Nat.card ((G.induce (Q : Set V)).neighborSet ⟨v, hv⟩) := by
      rw [inducedDeg_def]
      refine Nat.card_congr
        { toFun := fun ⟨u, hu, hadj⟩ ↦ ⟨⟨u, hu⟩, hadj⟩
          invFun := fun ⟨⟨u, hu⟩, hadj⟩ ↦ ⟨u, hu, hadj⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hdeg]
    exact h ⟨v, hv⟩

/-- Subcollection $\mathcal{Q}_G^{\alpha, t}(U)$ of $\alpha$-quasicliques containing `U`. -/
noncomputable def quasicliquesContaining {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ)
    (t : ℕ) (U : Finset V) : Finset (Finset V) := by
  classical exact (quasicliques G α t).filter fun Q ↦ U ⊆ Q

@[simp, grind =]
theorem mem_quasicliquesContaining_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {α : ℝ}
    {t : ℕ} {U Q : Finset V} :
    Q ∈ quasicliquesContaining G α t U ↔ Q ∈ quasicliques G α t ∧ U ⊆ Q := by
  dsimp [quasicliquesContaining]
  simp

@[simp]
theorem quasicliquesContaining_empty {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ)
    (t : ℕ) : quasicliquesContaining G α t ∅ = quasicliques G α t := by
  ext Q
  simp

/-- Expected quasiclique count $N_0(n, t, T, l, e_U)$ containing a fixed $l$-subset with $e_U$
edges (`Section5.tex:16-20`, `Section6.tex:55`). -/
noncomputable def expectedQuasicliquesContaining (n t T l eU : ℕ) : ℝ :=
  if n < l ∨ t < l ∨ T < eU then 0
  else
    (((n - l).choose (t - l) : ℕ) : ℝ) *
      (((t.choose 2 - l.choose 2).choose (T - eU) : ℕ) : ℝ) *
      (2 : ℝ) ^ ((l.choose 2 : ℝ) - (t.choose 2 : ℝ))

lemma expectedQuasicliquesContaining_def (n t T l eU : ℕ) :
    expectedQuasicliquesContaining n t T l eU =
      if n < l ∨ t < l ∨ T < eU then 0
      else
        (((n - l).choose (t - l) : ℕ) : ℝ) *
          (((t.choose 2 - l.choose 2).choose (T - eU) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((l.choose 2 : ℝ) - (t.choose 2 : ℝ)) := by rfl

/-- $N_0 = \binom{n}{t} \binom{\binom{t}{2}}{T} 2^{-\binom{t}{2}}$. -/
noncomputable abbrev expectedQuasicliques (n t T : ℕ) : ℝ :=
  expectedQuasicliquesContaining n t T 0 0

/-- $N_1 = \binom{n - 2}{t - 2} \binom{\binom{t}{2} - 1}{T - 1} 2^{1 - \binom{t}{2}}$. -/
noncomputable abbrev expectedQuasicliquesEdge (n t T : ℕ) : ℝ :=
  expectedQuasicliquesContaining n t T 2 1

/-- $N_2 = \binom{n - 2}{t - 2} \binom{\binom{t}{2} - 1}{T} 2^{1 - \binom{t}{2}}$. -/
noncomputable abbrev expectedQuasicliquesNonEdge (n t T : ℕ) : ℝ :=
  expectedQuasicliquesContaining n t T 2 0

/-- Definition 3.6 (`\label{def: alphatgood}`): `G` on $n$ vertices is $(\alpha, t)$-good. -/
def IsAlphaTGood {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ) (t : ℕ) : Prop :=
  let n := Fintype.card V
  let T := quasicliqueEdges α t
  let err := (n : ℝ) ^ (-constA * α ^ 2)
  (∀ U : Finset V, U.card = 2 → inducedEdges G U = 1 →
      InPM ((quasicliquesContaining G α t U).card : ℝ)
        (expectedQuasicliquesEdge n t T) (err * expectedQuasicliquesEdge n t T)) ∧
    (∀ U : Finset V, U.card = 2 → inducedEdges G U = 0 →
      InPM ((quasicliquesContaining G α t U).card : ℝ)
        (expectedQuasicliquesNonEdge n t T) (err * expectedQuasicliquesNonEdge n t T)) ∧
    InPM ((quasicliques G α t).card : ℝ)
      (expectedQuasicliques n t T) (err * expectedQuasicliques n t T)

lemma isAlphaTGood_def {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ) (t : ℕ) :
    IsAlphaTGood G α t =
      (let n := Fintype.card V
       let T := quasicliqueEdges α t
       let err := (n : ℝ) ^ (-constA * α ^ 2)
       (∀ U : Finset V, U.card = 2 → inducedEdges G U = 1 →
           InPM ((quasicliquesContaining G α t U).card : ℝ)
             (expectedQuasicliquesEdge n t T) (err * expectedQuasicliquesEdge n t T)) ∧
         (∀ U : Finset V, U.card = 2 → inducedEdges G U = 0 →
           InPM ((quasicliquesContaining G α t U).card : ℝ)
             (expectedQuasicliquesNonEdge n t T) (err * expectedQuasicliquesNonEdge n t T)) ∧
         InPM ((quasicliques G α t).card : ℝ)
           (expectedQuasicliques n t T) (err * expectedQuasicliques n t T)) := by rfl

@[simp, grind =]
theorem isAlphaTGood_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {α : ℝ} {t : ℕ} :
    IsAlphaTGood G α t ↔
      (∀ U : Finset V, U.card = 2 → inducedEdges G U = 1 →
          InPM ((quasicliquesContaining G α t U).card : ℝ)
            (expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t))
            ((Fintype.card V : ℝ) ^ (-constA * α ^ 2) *
              expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t))) ∧
        (∀ U : Finset V, U.card = 2 → inducedEdges G U = 0 →
          InPM ((quasicliquesContaining G α t U).card : ℝ)
            (expectedQuasicliquesNonEdge (Fintype.card V) t (quasicliqueEdges α t))
            ((Fintype.card V : ℝ) ^ (-constA * α ^ 2) *
              expectedQuasicliquesNonEdge (Fintype.card V) t (quasicliqueEdges α t))) ∧
        InPM ((quasicliques G α t).card : ℝ)
          (expectedQuasicliques (Fintype.card V) t (quasicliqueEdges α t))
          ((Fintype.card V : ℝ) ^ (-constA * α ^ 2) *
            expectedQuasicliques (Fintype.card V) t (quasicliqueEdges α t)) := by
  exact Iff.rfl

/-! ### 2. Extension Property $\mathscr{P}(\alpha, t)$ and Admissible Tuples -/

/-- $W_S^j := \{v \in V \setminus S : |N_G(v) \cap S| = j\}$ (`Section6.tex:17`). -/
noncomputable def extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (j : ℕ) : Finset V := by
  classical exact (Finset.univ \ S).filter fun v ↦ inducedDeg G S v = j

@[simp, grind =]
theorem mem_extNeighbors_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {j : ℕ}
    {v : V} : v ∈ extNeighbors G S j ↔ v ∉ S ∧ inducedDeg G S v = j := by
  classical
  dsimp [extNeighbors]
  simp

/-- $W_{S, x}^j := \{v \in W_S^j : x \in N_G(v)\}$ (`Section6.tex:18`). -/
noncomputable def extNeighborsAdj {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (x : V) (j : ℕ) : Finset V := by
  classical exact (extNeighbors G S j).filter fun v ↦ G.Adj v x

@[simp, grind =]
theorem mem_extNeighborsAdj_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {x : V} {j : ℕ} {v : V} :
    v ∈ extNeighborsAdj G S x j ↔ v ∈ extNeighbors G S j ∧ G.Adj v x := by
  dsimp [extNeighborsAdj]
  simp

/-- Expected size $\mu_s^j = (n - s)\binom{s}{j} 2^{-s}$ (`Section6.tex:30`). -/
noncomputable def muExt (n s j : ℕ) : ℝ :=
  if n < s then 0 else (((n - s : ℕ) : ℝ) * (s.choose j : ℝ)) * (2 : ℝ) ^ (-(s : ℝ))

lemma muExt_def (n s j : ℕ) :
    muExt n s j =
      if n < s then 0 else (((n - s : ℕ) : ℝ) * (s.choose j : ℝ)) * (2 : ℝ) ^ (-(s : ℝ)) := by rfl

/-- Expected size $\omega_s^j = (n - s)\binom{s - 1}{j - 1} 2^{-s}$ for $s, j \ge 1$, and $0$ when
$s = 0$ or $j = 0$ (`Section6.tex:28`). -/
noncomputable def omegaExt (n s j : ℕ) : ℝ :=
  if n < s ∨ s = 0 ∨ j = 0 then 0
  else (((n - s : ℕ) : ℝ) * ((s - 1).choose (j - 1) : ℝ)) * (2 : ℝ) ^ (-(s : ℝ))

lemma omegaExt_def (n s j : ℕ) :
    omegaExt n s j =
      if n < s ∨ s = 0 ∨ j = 0 then 0
      else (((n - s : ℕ) : ℝ) * ((s - 1).choose (j - 1) : ℝ)) * (2 : ℝ) ^ (-(s : ℝ)) := by rfl

/-- Admissible index range $(1) \lor (2)$ in Definition 6.1 (`\label{def: PropertyP}`). -/
def InExtensionRange (n t : ℕ) (α : ℝ) (s j : ℕ) : Prop :=
  ((s : ℝ) ≤ constC * Real.log n ∧ j ≤ s) ∨
    (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
      (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ))

lemma inExtensionRange_def (n t : ℕ) (α : ℝ) (s j : ℕ) :
    InExtensionRange n t α s j =
      (((s : ℝ) ≤ constC * Real.log n ∧ j ≤ s) ∨
        (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
          (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ))) := by rfl

@[simp, grind =]
theorem inExtensionRange_iff {n t : ℕ} {α : ℝ} {s j : ℕ} :
    InExtensionRange n t α s j ↔
      ((s : ℝ) ≤ constC * Real.log n ∧ j ≤ s) ∨
        (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
          (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ)) := by exact Iff.rfl

/-- Definition 6.1 (`\label{def: PropertyP}`): Extension Property $\mathscr{P}(\alpha, t)$. -/
def SatisfiesExtensionP {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ) (t : ℕ) : Prop :=
  let n := Fintype.card V
  ∀ s j : ℕ, InExtensionRange n t α s j →
    ∀ S : Finset V, S.card = s →
      InPM ((extNeighbors G S j).card : ℝ) (muExt n s j)
        ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s j) ∧
      ∀ x ∈ S, InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
        ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)

lemma satisfiesExtensionP_def {V : Type*} [Fintype V] (G : SimpleGraph V) (α : ℝ) (t : ℕ) :
    SatisfiesExtensionP G α t =
      (let n := Fintype.card V
       ∀ s j : ℕ, InExtensionRange n t α s j →
         ∀ S : Finset V, S.card = s →
           InPM ((extNeighbors G S j).card : ℝ) (muExt n s j)
             ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s j) ∧
           ∀ x ∈ S, InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
             ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)) := by rfl

@[simp, grind =]
theorem satisfiesExtensionP_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {α : ℝ} {t : ℕ} :
    SatisfiesExtensionP G α t ↔
      ∀ s j : ℕ, InExtensionRange (Fintype.card V) t α s j →
        ∀ S : Finset V, S.card = s →
          InPM ((extNeighbors G S j).card : ℝ) (muExt (Fintype.card V) s j)
            ((Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) * muExt (Fintype.card V) s j) ∧
          ∀ x ∈ S, InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt (Fintype.card V) s j)
            ((Fintype.card V : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt (Fintype.card V) s j) := by
  exact Iff.rfl

/-- Definition 6.4 (`\label{def: gammasequences}`): $\mathcal{J}_\gamma(U)$, represented as
functions `j : Fin t → ℕ` padded with `0` on `0 .. l - 1`. -/
noncomputable def backwardDegreeSeqs (n t T l eU : ℕ) (α γ : ℝ) : Finset (Fin t → ℕ) := by
  classical
  exact (Fintype.piFinset fun i : Fin t ↦
      if i.1 < l then ({0} : Finset ℕ) else Finset.range (i.1 + 1)).filter fun j ↦
    (∀ i : Fin t, l ≤ i.1 → constC * Real.log n ≤ (i.1 : ℝ) →
        InPM (j i : ℝ) ((1 / 2 + α) * (i.1 : ℝ)) (γ * (i.1 : ℝ))) ∧
      T = eU + ∑ i : Fin t, j i

@[simp, grind =]
theorem mem_backwardDegreeSeqs_iff {n t T l eU : ℕ} {α γ : ℝ} {j : Fin t → ℕ} :
    j ∈ backwardDegreeSeqs n t T l eU α γ ↔
      (∀ i : Fin t, i.1 < l → j i = 0) ∧
        (∀ i : Fin t, l ≤ i.1 → j i ≤ i.1) ∧
        (∀ i : Fin t, l ≤ i.1 → constC * Real.log n ≤ (i.1 : ℝ) →
          InPM (j i : ℝ) ((1 / 2 + α) * (i.1 : ℝ)) (γ * (i.1 : ℝ))) ∧
        T = eU + ∑ i : Fin t, j i := by
  classical
  dsimp [backwardDegreeSeqs]
  simp only [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hpi, hmid, hsum⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, hmid, hsum⟩
    · have h := hpi i
      simp only [hi, ↓reduceIte, Finset.mem_singleton] at h
      exact h
    · have h := hpi i
      split_ifs at h with hlt
      · omega
      · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
  · rintro ⟨h0, hle, hmid, hsum⟩
    refine ⟨fun i ↦ ?_, hmid, hsum⟩
    split_ifs with hi
    · exact Finset.mem_singleton.mpr (h0 i hi)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i (not_lt.mp hi)))

/-- Prefix vertex set $\{x_1, \dots, x_s\}$ of a tuple `x : Fin m → V`. -/
noncomputable def tuplePrefix {V : Type*} {m : ℕ} (x : Fin m → V) (s : ℕ) : Finset V := by
  classical exact (Finset.univ.filter fun k : Fin m ↦ k.1 < s).image x

@[simp, grind =]
theorem mem_tuplePrefix_iff {V : Type*} {m : ℕ} {x : Fin m → V} {s : ℕ} {v : V} :
    v ∈ tuplePrefix x s ↔ ∃ k : Fin m, k.1 < s ∧ x k = v := by
  classical
  dsimp [tuplePrefix]
  simp

/-- Underlying vertex `Finset` $\{x_1, \dots, x_m\}$ of a tuple `x : Fin m → V`. -/
noncomputable def tupleFinset {V : Type*} {m : ℕ} (x : Fin m → V) : Finset V := by
  classical exact Finset.univ.image x

@[simp, grind =]
theorem mem_tupleFinset_iff {V : Type*} {m : ℕ} {x : Fin m → V} {v : V} :
    v ∈ tupleFinset x ↔ ∃ k : Fin m, x k = v := by
  classical
  dsimp [tupleFinset]
  simp

/-- Definition 6.5 (`Section6.tex:73-79`): $\overrightarrow{\mathcal{B}}_\gamma(U; \mathbf{j})$,
collection of $t$-tuples extending `u : Fin l → V` with backward degrees `j`. -/
noncomputable def admissibleTuplesFor {V : Type*} [Fintype V] (G : SimpleGraph V) {l t : ℕ}
    (u : Fin l → V) (j : Fin t → ℕ) : Finset (Fin t → V) := by
  classical
  exact Finset.univ.filter fun x ↦
    (∀ i : Fin l, ∀ h : i.1 < t, x ⟨i.1, h⟩ = u i) ∧
      ∀ s : Fin t, l ≤ s.1 → x s ∈ extNeighbors G (tuplePrefix x s.1) (j s)

@[simp, grind =]
theorem mem_admissibleTuplesFor_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {l t : ℕ}
    {u : Fin l → V} {j : Fin t → ℕ} {x : Fin t → V} :
    x ∈ admissibleTuplesFor G u j ↔
      (∀ i : Fin l, ∀ h : i.1 < t, x ⟨i.1, h⟩ = u i) ∧
        ∀ s : Fin t, l ≤ s.1 → x s ∈ extNeighbors G (tuplePrefix x s.1) (j s) := by
  dsimp [admissibleTuplesFor]
  simp

/-- $\overrightarrow{\mathcal{B}}_\gamma(U) = \bigcup_{\mathbf{j} \in \mathcal{J}_\gamma(U)}
\overrightarrow{\mathcal{B}}_\gamma(U; \mathbf{j})$ (`Section6.tex:80-84`). -/
noncomputable def admissibleTuples {V : Type*} [Fintype V] (G : SimpleGraph V) (α γ : ℝ)
    {l : ℕ} (t : ℕ) (u : Fin l → V) : Finset (Fin t → V) := by
  classical
  exact (backwardDegreeSeqs (Fintype.card V) t (quasicliqueEdges α t) l
    (inducedEdges G (tupleFinset u)) α γ).biUnion (admissibleTuplesFor G u)

@[simp, grind =]
theorem mem_admissibleTuples_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {α γ : ℝ}
    {l t : ℕ} {u : Fin l → V} {x : Fin t → V} :
    x ∈ admissibleTuples G α γ t u ↔
      ∃ j ∈ backwardDegreeSeqs (Fintype.card V) t (quasicliqueEdges α t) l
        (inducedEdges G (tupleFinset u)) α γ, x ∈ admissibleTuplesFor G u j := by
  classical
  dsimp [admissibleTuples]
  simp

/-- $\overrightarrow{\mathcal{Q}}_\gamma(U)$: $\gamma$-admissible tuples whose underlying vertex
set is an $\alpha$-quasiclique containing `U` (`Section6.tex:105`). -/
noncomputable def orderedQuasicliques {V : Type*} [Fintype V] (G : SimpleGraph V) (α γ : ℝ)
    {l : ℕ} (t : ℕ) (u : Fin l → V) : Finset (Fin t → V) := by
  classical
  exact (admissibleTuples G α γ t u).filter fun x ↦
    tupleFinset x ∈ quasicliquesContaining G α t (tupleFinset u)

@[simp, grind =]
theorem mem_orderedQuasicliques_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {α γ : ℝ}
    {l t : ℕ} {u : Fin l → V} {x : Fin t → V} :
    x ∈ orderedQuasicliques G α γ t u ↔
      x ∈ admissibleTuples G α γ t u ∧
        tupleFinset x ∈ quasicliquesContaining G α t (tupleFinset u) := by
  dsimp [orderedQuasicliques]
  simp

end Papers.arxiv_2403_01563
