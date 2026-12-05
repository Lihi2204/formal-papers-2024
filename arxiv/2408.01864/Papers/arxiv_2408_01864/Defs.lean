module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RingTheory.Binomial

/-!
# Parabolic-Taxicab Operators, Graph, Distance, and Parity

This module defines the fundamental operators and metric graph on $\mathbb{Z} \times \mathbb{Z}$
from Cristian Cobeli, Aaditya Raghavan, and Alexandru Zaharescu, *On the central ball in a
translation invariant involutive field* (`arXiv:2408.01864`, Sections 1 and 2.2.2):
the translation-invariant involutive parabolic operators $L', L''$, the four unit taxicab shift
operators $M', M'', M''', M^{\mathrm{iv}}$, the parabolic-taxicab simple graph $G$, the
parabolic-taxicab step distance $d_{\mathrm{pc}}$, its metric and bipartiteness properties, and
integer binomial-coefficient helpers. All results are formalized under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».parabolicLeft`,
  `Papers.«arxiv-2408.01864».parabolicRight`,
  `Papers.«arxiv-2408.01864».parabolicLeftEquiv`,
  `Papers.«arxiv-2408.01864».parabolicRightEquiv`,
  `Papers.«arxiv-2408.01864».taxicabEast`,
  `Papers.«arxiv-2408.01864».taxicabWest`,
  `Papers.«arxiv-2408.01864».taxicabNorth`,
  `Papers.«arxiv-2408.01864».taxicabSouth`,
  `Papers.«arxiv-2408.01864».parabolicOps`,
  `Papers.«arxiv-2408.01864».taxicabOps`,
  `Papers.«arxiv-2408.01864».stepOps`: the parabolic involutions, taxicab shifts, and
  operator sets.
- `Papers.«arxiv-2408.01864».parabolicTaxicabGraph`,
  `Papers.«arxiv-2408.01864».parabolicNeighbors`,
  `Papers.«arxiv-2408.01864».gridGraphZ2_le_parabolicTaxicabGraph`,
  `Papers.«arxiv-2408.01864».connected_parabolicTaxicabGraph`,
  `Papers.«arxiv-2408.01864».parabolicTaxicabDist`,
  `Papers.«arxiv-2408.01864».parabolicTaxicabDist_eq_graph_dist`,
  `Papers.«arxiv-2408.01864».parabolicTaxicabDist_modEq_coord_sum`,
  `Papers.«arxiv-2408.01864».parabolicTaxicabDist_adj_dichotomy`: the parabolic-taxicab
  graph, distance, metric properties, and coordinate-sum parity / bipartiteness.
- `Papers.«arxiv-2408.01864».two_mul_choose_two`,
  `Papers.«arxiv-2408.01864».choose_two_eq_div`,
  `Papers.«arxiv-2408.01864».choose_two_add_self`,
  `Papers.«arxiv-2408.01864».choose_two_nonneg`: integer $\binom{n}{2}$ identities.

## Source correspondence
- `arXiv:2408.01864`, Section 1 (operators $L', L'', M', M'', M''', M^{\mathrm{iv}}$, operator
  sets $\mathcal{L}, \mathcal{M}$, and parabolic-taxicab distance $d_{\mathrm{pc}}$) and
  Section 2.2.2 (graph $G$ on $\mathbb{Z}^2$ and coordinate-sum parity).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section Operators

/-- The first translation-invariant involutive parabolic operator
$L'(x, y) = (-x + 2y + 1, y)$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def parabolicLeft (p : ℤ × ℤ) : ℤ × ℤ :=
  (-p.1 + 2 * p.2 + 1, p.2)

/-- Definitional unfolding of `parabolicLeft`. -/
lemma parabolicLeft_def (p : ℤ × ℤ) :
    parabolicLeft p = (-p.1 + 2 * p.2 + 1, p.2) := rfl

@[simp, grind =]
lemma parabolicLeft_apply (x y : ℤ) :
    parabolicLeft (x, y) = (-x + 2 * y + 1, y) := rfl

@[simp]
lemma parabolicLeft_fst (p : ℤ × ℤ) :
    (parabolicLeft p).1 = -p.1 + 2 * p.2 + 1 := rfl

@[simp]
lemma parabolicLeft_snd (p : ℤ × ℤ) :
    (parabolicLeft p).2 = p.2 := rfl

/-- The operator `parabolicLeft` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma involutive_parabolicLeft : Function.Involutive parabolicLeft := by
  intro ⟨x, y⟩
  simp only [parabolicLeft_apply, Prod.mk.injEq, and_true]
  omega

@[simp, grind =]
lemma parabolicLeft_parabolicLeft (p : ℤ × ℤ) :
    parabolicLeft (parabolicLeft p) = p :=
  involutive_parabolicLeft p

/-- The operator `parabolicLeft` has no fixed points in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma parabolicLeft_ne_self (p : ℤ × ℤ) : parabolicLeft p ≠ p := by
  intro h
  have h1 : (parabolicLeft p).1 = p.1 := congrArg Prod.fst h
  rw [parabolicLeft_fst] at h1
  omega

/-- The operator `parabolicLeft` is invariant under diagonal translations
$(x, y) \mapsto (x + t, y + t)$. -/
lemma parabolicLeft_add_diag (p : ℤ × ℤ) (t : ℤ) :
    parabolicLeft (p.1 + t, p.2 + t) = ((parabolicLeft p).1 + t, (parabolicLeft p).2 + t) := by
  simp only [parabolicLeft_apply, parabolicLeft_fst, parabolicLeft_snd, Prod.mk.injEq, and_true]
  omega

/-- The parabolic operator `parabolicLeft` bundled as an involutive permutation of
$\mathbb{Z} \times \mathbb{Z}$. -/
def parabolicLeftEquiv : Equiv.Perm (ℤ × ℤ) :=
  involutive_parabolicLeft.toPerm

/-- Definitional unfolding of `parabolicLeftEquiv`. -/
lemma parabolicLeftEquiv_def :
    parabolicLeftEquiv = involutive_parabolicLeft.toPerm := rfl

@[simp, grind =]
lemma parabolicLeftEquiv_apply (p : ℤ × ℤ) :
    parabolicLeftEquiv p = parabolicLeft p := rfl

@[simp, grind =]
lemma parabolicLeftEquiv_symm :
    parabolicLeftEquiv.symm = parabolicLeftEquiv := rfl

@[simp, grind =]
lemma parabolicLeftEquiv_symm_apply (p : ℤ × ℤ) :
    parabolicLeftEquiv.symm p = parabolicLeft p := rfl

/-- The second translation-invariant involutive parabolic operator
$L''(x, y) = (x, 2x - y + 1)$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def parabolicRight (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, 2 * p.1 - p.2 + 1)

/-- Definitional unfolding of `parabolicRight`. -/
lemma parabolicRight_def (p : ℤ × ℤ) :
    parabolicRight p = (p.1, 2 * p.1 - p.2 + 1) := rfl

@[simp, grind =]
lemma parabolicRight_apply (x y : ℤ) :
    parabolicRight (x, y) = (x, 2 * x - y + 1) := rfl

@[simp]
lemma parabolicRight_fst (p : ℤ × ℤ) :
    (parabolicRight p).1 = p.1 := rfl

@[simp]
lemma parabolicRight_snd (p : ℤ × ℤ) :
    (parabolicRight p).2 = 2 * p.1 - p.2 + 1 := rfl

/-- The operator `parabolicRight` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma involutive_parabolicRight : Function.Involutive parabolicRight := by
  intro ⟨x, y⟩
  simp only [parabolicRight_apply, Prod.mk.injEq, true_and]
  omega

@[simp, grind =]
lemma parabolicRight_parabolicRight (p : ℤ × ℤ) :
    parabolicRight (parabolicRight p) = p :=
  involutive_parabolicRight p

/-- The operator `parabolicRight` has no fixed points in $\mathbb{Z} \times \mathbb{Z}$. -/
lemma parabolicRight_ne_self (p : ℤ × ℤ) : parabolicRight p ≠ p := by
  intro h
  have h2 : (parabolicRight p).2 = p.2 := congrArg Prod.snd h
  rw [parabolicRight_snd] at h2
  omega

/-- The operator `parabolicRight` is invariant under diagonal translations
$(x, y) \mapsto (x+t, y+t)$. -/
lemma parabolicRight_add_diag (p : ℤ × ℤ) (t : ℤ) :
    parabolicRight (p.1 + t, p.2 + t) = ((parabolicRight p).1 + t, (parabolicRight p).2 + t) := by
  simp only [parabolicRight_apply, parabolicRight_fst, parabolicRight_snd, Prod.mk.injEq, true_and]
  omega

/-- The parabolic operator `parabolicRight` bundled as an involutive permutation of
$\mathbb{Z} \times \mathbb{Z}$. -/
def parabolicRightEquiv : Equiv.Perm (ℤ × ℤ) :=
  involutive_parabolicRight.toPerm

/-- Definitional unfolding of `parabolicRightEquiv`. -/
lemma parabolicRightEquiv_def :
    parabolicRightEquiv = involutive_parabolicRight.toPerm := rfl

@[simp, grind =]
lemma parabolicRightEquiv_apply (p : ℤ × ℤ) :
    parabolicRightEquiv p = parabolicRight p := rfl

@[simp, grind =]
lemma parabolicRightEquiv_symm :
    parabolicRightEquiv.symm = parabolicRightEquiv := rfl

@[simp, grind =]
lemma parabolicRightEquiv_symm_apply (p : ℤ × ℤ) :
    parabolicRightEquiv.symm p = parabolicRight p := rfl

/-- The east unit taxicab shift operator $M'(x, y) = (x + 1, y)$. -/
def taxicabEast (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + 1, p.2)

/-- Definitional unfolding of `taxicabEast`. -/
lemma taxicabEast_def (p : ℤ × ℤ) : taxicabEast p = (p.1 + 1, p.2) := rfl

@[simp, grind =]
lemma taxicabEast_apply (x y : ℤ) : taxicabEast (x, y) = (x + 1, y) := rfl

@[simp, grind =]
lemma taxicabEast_fst (p : ℤ × ℤ) : (taxicabEast p).1 = p.1 + 1 := rfl

@[simp, grind =]
lemma taxicabEast_snd (p : ℤ × ℤ) : (taxicabEast p).2 = p.2 := rfl

/-- The west unit taxicab shift operator $M''(x, y) = (x - 1, y)$. -/
def taxicabWest (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 - 1, p.2)

/-- Definitional unfolding of `taxicabWest`. -/
lemma taxicabWest_def (p : ℤ × ℤ) : taxicabWest p = (p.1 - 1, p.2) := rfl

@[simp, grind =]
lemma taxicabWest_apply (x y : ℤ) : taxicabWest (x, y) = (x - 1, y) := rfl

@[simp, grind =]
lemma taxicabWest_fst (p : ℤ × ℤ) : (taxicabWest p).1 = p.1 - 1 := rfl

@[simp, grind =]
lemma taxicabWest_snd (p : ℤ × ℤ) : (taxicabWest p).2 = p.2 := rfl

/-- The north unit taxicab shift operator $M'''(x, y) = (x, y + 1)$. -/
def taxicabNorth (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, p.2 + 1)

/-- Definitional unfolding of `taxicabNorth`. -/
lemma taxicabNorth_def (p : ℤ × ℤ) : taxicabNorth p = (p.1, p.2 + 1) := rfl

@[simp, grind =]
lemma taxicabNorth_apply (x y : ℤ) : taxicabNorth (x, y) = (x, y + 1) := rfl

@[simp, grind =]
lemma taxicabNorth_fst (p : ℤ × ℤ) : (taxicabNorth p).1 = p.1 := rfl

@[simp, grind =]
lemma taxicabNorth_snd (p : ℤ × ℤ) : (taxicabNorth p).2 = p.2 + 1 := rfl

/-- The south unit taxicab shift operator $M^{\mathrm{iv}}(x, y) = (x, y - 1)$. -/
def taxicabSouth (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, p.2 - 1)

/-- Definitional unfolding of `taxicabSouth`. -/
lemma taxicabSouth_def (p : ℤ × ℤ) : taxicabSouth p = (p.1, p.2 - 1) := rfl

@[simp, grind =]
lemma taxicabSouth_apply (x y : ℤ) : taxicabSouth (x, y) = (x, y - 1) := rfl

@[simp, grind =]
lemma taxicabSouth_fst (p : ℤ × ℤ) : (taxicabSouth p).1 = p.1 := rfl

@[simp, grind =]
lemma taxicabSouth_snd (p : ℤ × ℤ) : (taxicabSouth p).2 = p.2 - 1 := rfl

@[simp, grind =]
lemma taxicabEast_taxicabWest (p : ℤ × ℤ) : taxicabEast (taxicabWest p) = p := by
  rcases p with ⟨x, y⟩
  simp only [taxicabWest_apply, taxicabEast_apply, Prod.mk.injEq, and_true]
  omega

@[simp, grind =]
lemma taxicabWest_taxicabEast (p : ℤ × ℤ) : taxicabWest (taxicabEast p) = p := by
  rcases p with ⟨x, y⟩
  simp only [taxicabEast_apply, taxicabWest_apply, Prod.mk.injEq, and_true]
  omega

@[simp, grind =]
lemma taxicabNorth_taxicabSouth (p : ℤ × ℤ) : taxicabNorth (taxicabSouth p) = p := by
  rcases p with ⟨x, y⟩
  simp only [taxicabSouth_apply, taxicabNorth_apply, Prod.mk.injEq, true_and]
  omega

@[simp, grind =]
lemma taxicabSouth_taxicabNorth (p : ℤ × ℤ) : taxicabSouth (taxicabNorth p) = p := by
  rcases p with ⟨x, y⟩
  simp only [taxicabNorth_apply, taxicabSouth_apply, Prod.mk.injEq, true_and]
  omega

/-- The set $\mathcal{L} = \{L', L''\}$ of parabolic operators. -/
def parabolicOps : Set (ℤ × ℤ → ℤ × ℤ) :=
  {parabolicLeft, parabolicRight}

/-- Definitional unfolding of `parabolicOps`. -/
lemma parabolicOps_def : parabolicOps = {parabolicLeft, parabolicRight} := rfl

@[simp, grind =]
lemma mem_parabolicOps_iff {f : ℤ × ℤ → ℤ × ℤ} :
    f ∈ parabolicOps ↔ f = parabolicLeft ∨ f = parabolicRight := Iff.rfl

/-- The set $\mathcal{M} = \{M', M'', M''', M^{\mathrm{iv}}\}$ of unit taxicab operators. -/
def taxicabOps : Set (ℤ × ℤ → ℤ × ℤ) :=
  {taxicabEast, taxicabWest, taxicabNorth, taxicabSouth}

/-- Definitional unfolding of `taxicabOps`. -/
lemma taxicabOps_def :
    taxicabOps = {taxicabEast, taxicabWest, taxicabNorth, taxicabSouth} := rfl

@[simp, grind =]
lemma mem_taxicabOps_iff {f : ℤ × ℤ → ℤ × ℤ} :
    f ∈ taxicabOps ↔
      f = taxicabEast ∨ f = taxicabWest ∨ f = taxicabNorth ∨ f = taxicabSouth := Iff.rfl

/-- The set $\{\mathrm{id}\} \cup \mathcal{L} \cup \mathcal{M}$ of allowed single-step operators
defining the parabolic-taxicab distance. -/
def stepOps : Set (ℤ × ℤ → ℤ × ℤ) :=
  {id} ∪ parabolicOps ∪ taxicabOps

/-- Definitional unfolding of `stepOps`. -/
lemma stepOps_def : stepOps = {id} ∪ parabolicOps ∪ taxicabOps := rfl

@[simp, grind =]
lemma mem_stepOps_iff {f : ℤ × ℤ → ℤ × ℤ} :
    f ∈ stepOps ↔
      f = id ∨ f = parabolicLeft ∨ f = parabolicRight ∨
        f = taxicabEast ∨ f = taxicabWest ∨ f = taxicabNorth ∨ f = taxicabSouth := by
  simp only [stepOps_def, Set.mem_union, Set.mem_singleton_iff, mem_parabolicOps_iff,
    mem_taxicabOps_iff, or_assoc]

end Operators

section GraphAndDistance

/-- The parabolic-taxicab graph on $\mathbb{Z} \times \mathbb{Z}$, where two lattice points are
adjacent if one is obtained from the other by a single application of $L'$, $L''$, $M'$, $M''$,
$M'''$, or $M^{\mathrm{iv}}$. -/
def parabolicTaxicabGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q :=
    q = parabolicLeft p ∨ q = parabolicRight p ∨
      q = taxicabEast p ∨ q = taxicabWest p ∨ q = taxicabNorth p ∨ q = taxicabSouth p
  symm := ⟨by
    intro p q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (parabolicLeft_parabolicLeft p).symm
    · exact Or.inr (Or.inl (parabolicRight_parabolicRight p).symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (taxicabWest_taxicabEast p).symm)))
    · exact Or.inr (Or.inr (Or.inl (taxicabEast_taxicabWest p).symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (taxicabSouth_taxicabNorth p).symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (taxicabNorth_taxicabSouth p).symm))))⟩
  loopless := by
    refine ⟨fun p h ↦ ?_⟩
    rcases h with h | h | h | h | h | h
    · exact parabolicLeft_ne_self p h.symm
    · exact parabolicRight_ne_self p h.symm
    · have h1 := congrArg Prod.fst h; rw [taxicabEast_fst] at h1; omega
    · have h1 := congrArg Prod.fst h; rw [taxicabWest_fst] at h1; omega
    · have h2 := congrArg Prod.snd h; rw [taxicabNorth_snd] at h2; omega
    · have h2 := congrArg Prod.snd h; rw [taxicabSouth_snd] at h2; omega

/-- Definitional unfolding of `parabolicTaxicabGraph`. -/
lemma parabolicTaxicabGraph_def :
    parabolicTaxicabGraph =
      { Adj := fun p q ↦
          q = parabolicLeft p ∨ q = parabolicRight p ∨
            q = taxicabEast p ∨ q = taxicabWest p ∨ q = taxicabNorth p ∨ q = taxicabSouth p
        symm := parabolicTaxicabGraph.symm
        loopless := parabolicTaxicabGraph.loopless } := rfl

@[simp, grind =]
lemma parabolicTaxicabGraph_adj {p q : ℤ × ℤ} :
    parabolicTaxicabGraph.Adj p q ↔
      q = parabolicLeft p ∨ q = parabolicRight p ∨
        q = taxicabEast p ∨ q = taxicabWest p ∨ q = taxicabNorth p ∨ q = taxicabSouth p :=
  Iff.rfl

/-- Two lattice points are adjacent in `parabolicTaxicabGraph` if and only if some operator in
$\mathcal{L} \cup \mathcal{M}$ maps one to the other. -/
lemma parabolicTaxicabGraph_adj_iff_op {p q : ℤ × ℤ} :
    parabolicTaxicabGraph.Adj p q ↔ ∃ f ∈ parabolicOps ∪ taxicabOps, f p = q := by
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨parabolicLeft, by simp, rfl⟩
    · exact ⟨parabolicRight, by simp, rfl⟩
    · exact ⟨taxicabEast, by simp, rfl⟩
    · exact ⟨taxicabWest, by simp, rfl⟩
    · exact ⟨taxicabNorth, by simp, rfl⟩
    · exact ⟨taxicabSouth, by simp, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    simp only [Set.mem_union, mem_parabolicOps_iff, mem_taxicabOps_iff] at hf
    rcases hf with (rfl | rfl) | (rfl | rfl | rfl | rfl) <;> simp

/-- Adjacency in `parabolicTaxicabGraph` is decidable. -/
instance instDecidableRelParabolicTaxicabGraphAdj : DecidableRel parabolicTaxicabGraph.Adj :=
  fun p q ↦
    inferInstanceAs
      (Decidable
        (q = parabolicLeft p ∨ q = parabolicRight p ∨
          q = taxicabEast p ∨ q = taxicabWest p ∨ q = taxicabNorth p ∨ q = taxicabSouth p))

/-- The finite set of neighbors of $p \in \mathbb{Z} \times \mathbb{Z}$ in
`parabolicTaxicabGraph`. -/
def parabolicNeighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {parabolicLeft p, parabolicRight p, taxicabEast p, taxicabWest p, taxicabNorth p, taxicabSouth p}

/-- Definitional unfolding of `parabolicNeighbors`. -/
lemma parabolicNeighbors_def (p : ℤ × ℤ) :
    parabolicNeighbors p =
      {parabolicLeft p, parabolicRight p, taxicabEast p, taxicabWest p, taxicabNorth p,
        taxicabSouth p} := rfl

@[simp, grind =]
lemma mem_parabolicNeighbors_iff {p q : ℤ × ℤ} :
    q ∈ parabolicNeighbors p ↔ parabolicTaxicabGraph.Adj p q := by
  simp only [parabolicNeighbors_def, parabolicTaxicabGraph_adj, Finset.mem_insert,
    Finset.mem_singleton]

/-- The planar unit-step square grid graph `Combinatorics.Grid.gridGraphZ2` is a subgraph of
`parabolicTaxicabGraph`. -/
theorem gridGraphZ2_le_parabolicTaxicabGraph :
    Combinatorics.Grid.gridGraphZ2 ≤ parabolicTaxicabGraph := by
  intro p q h
  rw [Combinatorics.Grid.gridGraphZ2_adj_iff] at h
  rw [parabolicTaxicabGraph_adj]
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  simp only [parabolicLeft_apply, parabolicRight_apply, taxicabEast_apply, taxicabWest_apply,
    taxicabNorth_apply, taxicabSouth_apply, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · right; right; right; right; right; exact ⟨rfl, by omega⟩
  · right; right; right; right; left; exact ⟨rfl, by omega⟩
  · right; right; right; left; exact ⟨by omega, rfl⟩
  · right; right; left; exact ⟨by omega, rfl⟩

private lemma exists_walk_horizontal (x₁ x₂ y : ℤ) :
    ∃ w : parabolicTaxicabGraph.Walk (x₁, y) (x₂, y), w.length = (x₁ - x₂).natAbs := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (x₁ - x₂).natAbs = k := ⟨(x₁ - x₂).natAbs, rfl⟩
  induction k generalizing x₁ with
  | zero =>
    have hx : x₁ = x₂ := by omega
    subst hx
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ k ih =>
    by_cases hlt : x₁ < x₂
    · have hstep : parabolicTaxicabGraph.Adj (x₁, y) (x₁ + 1, y) := by
        rw [parabolicTaxicabGraph_adj]; right; right; left; rfl
      obtain ⟨w, hw⟩ := ih (x₁ + 1) (by omega)
      refine ⟨SimpleGraph.Walk.cons hstep w, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hw]
      omega
    · have hstep : parabolicTaxicabGraph.Adj (x₁, y) (x₁ - 1, y) := by
        rw [parabolicTaxicabGraph_adj]; right; right; right; left; rfl
      obtain ⟨w, hw⟩ := ih (x₁ - 1) (by omega)
      refine ⟨SimpleGraph.Walk.cons hstep w, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hw]
      omega

private lemma exists_walk_vertical (x y₁ y₂ : ℤ) :
    ∃ w : parabolicTaxicabGraph.Walk (x, y₁) (x, y₂), w.length = (y₁ - y₂).natAbs := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (y₁ - y₂).natAbs = k := ⟨(y₁ - y₂).natAbs, rfl⟩
  induction k generalizing y₁ with
  | zero =>
    have hy : y₁ = y₂ := by omega
    subst hy
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ k ih =>
    by_cases hlt : y₁ < y₂
    · have hstep : parabolicTaxicabGraph.Adj (x, y₁) (x, y₁ + 1) := by
        rw [parabolicTaxicabGraph_adj]; right; right; right; right; left; rfl
      obtain ⟨w, hw⟩ := ih (y₁ + 1) (by omega)
      refine ⟨SimpleGraph.Walk.cons hstep w, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hw]
      omega
    · have hstep : parabolicTaxicabGraph.Adj (x, y₁) (x, y₁ - 1) := by
        rw [parabolicTaxicabGraph_adj]; right; right; right; right; right; rfl
      obtain ⟨w, hw⟩ := ih (y₁ - 1) (by omega)
      refine ⟨SimpleGraph.Walk.cons hstep w, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hw]
      omega

private lemma exists_walk_taxicab (p q : ℤ × ℤ) :
    ∃ w : parabolicTaxicabGraph.Walk p q,
      w.length = (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  obtain ⟨w₁, hw₁⟩ := exists_walk_horizontal x₁ x₂ y₁
  obtain ⟨w₂, hw₂⟩ := exists_walk_vertical x₂ y₁ y₂
  refine ⟨w₁.append w₂, ?_⟩
  simp only [SimpleGraph.Walk.length_append, hw₁, hw₂]

/-- The parabolic-taxicab graph `parabolicTaxicabGraph` is connected. -/
theorem connected_parabolicTaxicabGraph : parabolicTaxicabGraph.Connected := by
  refine SimpleGraph.Connected.mk fun p q ↦ ?_
  obtain ⟨w, _⟩ := exists_walk_taxicab p q
  exact ⟨w⟩

/-- The parabolic-taxicab distance $d_{\mathcal{P}}(p, q)$ between lattice points
$p, q \in \mathbb{Z} \times \mathbb{Z}$, defined as the minimum number of operators from
$\{\mathrm{id}\} \cup \mathcal{L} \cup \mathcal{M}$ whose composition sends $p$ to $q$. -/
noncomputable def parabolicTaxicabDist (p q : ℤ × ℤ) : ℕ :=
  sInf
    {n : ℕ | ∃ fs : List (ℤ × ℤ → ℤ × ℤ),
      fs.length = n ∧ (∀ f ∈ fs, f ∈ stepOps) ∧ fs.foldr Function.comp id p = q}

/-- Definitional unfolding of `parabolicTaxicabDist`. -/
lemma parabolicTaxicabDist_def (p q : ℤ × ℤ) :
    parabolicTaxicabDist p q =
      sInf
        {n : ℕ | ∃ fs : List (ℤ × ℤ → ℤ × ℤ),
          fs.length = n ∧ (∀ f ∈ fs, f ∈ stepOps) ∧ fs.foldr Function.comp id p = q} := rfl

private lemma exists_ops_of_walk {p q : ℤ × ℤ} (w : parabolicTaxicabGraph.Walk p q) :
    ∃ fs : List (ℤ × ℤ → ℤ × ℤ),
      fs.length = w.length ∧ (∀ f ∈ fs, f ∈ stepOps) ∧ fs.foldr Function.comp id p = q := by
  induction w with
  | nil =>
    exact ⟨[], rfl, by simp, rfl⟩
  | @cons u v w hadj rest ih =>
    obtain ⟨fs, hlen, hmem, hfold⟩ := ih
    rw [parabolicTaxicabGraph_adj_iff_op] at hadj
    obtain ⟨g, hg, hgu⟩ := hadj
    refine ⟨fs ++ [g], ?_, ?_, ?_⟩
    · simp [hlen]
    · intro f hf
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact hmem f hf
      · simp only [stepOps_def, Set.mem_union] at hg ⊢
        rcases hg with hg | hg
        · exact Or.inl (Or.inr hg)
        · exact Or.inr hg
    · simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, Function.comp_id]
      have hcomp :
          ∀ (ls : List (ℤ × ℤ → ℤ × ℤ)) (h : ℤ × ℤ → ℤ × ℤ) (x : ℤ × ℤ),
            ls.foldr Function.comp h x = ls.foldr Function.comp id (h x) := by
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons a as iha =>
          intro h x
          simp only [List.foldr_cons, Function.comp_apply]
          rw [iha]
      rw [hcomp, hgu, hfold]

private lemma exists_walk_le_of_ops (fs : List (ℤ × ℤ → ℤ × ℤ)) (p : ℤ × ℤ)
    (hmem : ∀ f ∈ fs, f ∈ stepOps) :
    ∃ w : parabolicTaxicabGraph.Walk p (fs.foldr Function.comp id p), w.length ≤ fs.length := by
  induction fs with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | cons f fs ih =>
    have hf : f ∈ stepOps := hmem f (by simp)
    have hfs : ∀ g ∈ fs, g ∈ stepOps := fun g hg ↦ hmem g (by simp [hg])
    obtain ⟨w₀, hw₀⟩ := ih hfs
    simp only [List.foldr_cons, Function.comp_apply]
    rw [mem_stepOps_iff] at hf
    rcases hf with rfl | hf
    · exact ⟨w₀, le_trans hw₀ (Nat.le_succ _)⟩
    · have hadj : parabolicTaxicabGraph.Adj (fs.foldr Function.comp id p)
          (f (fs.foldr Function.comp id p)) := by
        rw [parabolicTaxicabGraph_adj]
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      refine ⟨w₀.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil, List.length_cons]
      omega

/-- The operator-composition distance `parabolicTaxicabDist` coincides with the graph distance
in `parabolicTaxicabGraph`. -/
theorem parabolicTaxicabDist_eq_graph_dist (p q : ℤ × ℤ) :
    parabolicTaxicabDist p q = parabolicTaxicabGraph.dist p q := by
  rw [parabolicTaxicabDist_def, SimpleGraph.dist_eq_sInf]
  set S₁ : Set ℕ :=
    {n : ℕ | ∃ fs : List (ℤ × ℤ → ℤ × ℤ),
      fs.length = n ∧ (∀ f ∈ fs, f ∈ stepOps) ∧ fs.foldr Function.comp id p = q}
  set S₂ : Set ℕ := Set.range (SimpleGraph.Walk.length : parabolicTaxicabGraph.Walk p q → ℕ)
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨w, _⟩ := exists_walk_taxicab p q
    exact ⟨w.length, w, rfl⟩
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨w, _⟩ := exists_walk_taxicab p q
    obtain ⟨fs, hlen, hmem, hfold⟩ := exists_ops_of_walk w
    exact ⟨w.length, fs, hlen, hmem, hfold⟩
  apply le_antisymm
  · have hmem₂ : sInf S₂ ∈ S₂ := Nat.sInf_mem hS₂_ne
    rcases hmem₂ with ⟨w, hw⟩
    obtain ⟨fs, hlen, hmem, hfold⟩ := exists_ops_of_walk w
    rw [← hw]
    exact Nat.sInf_le ⟨fs, hlen, hmem, hfold⟩
  · have hmem₁ : sInf S₁ ∈ S₁ := Nat.sInf_mem hS₁_ne
    rcases hmem₁ with ⟨fs, hlen, hmem, hfold⟩
    obtain ⟨w, hw⟩ := exists_walk_le_of_ops fs p hmem
    have hw' : ∃ w' : parabolicTaxicabGraph.Walk p q, w'.length ≤ fs.length := by
      rw [← hfold]
      exact ⟨w, hw⟩
    rcases hw' with ⟨w', hw'⟩
    exact le_trans (Nat.sInf_le ⟨w', rfl⟩) (hlen ▸ hw')

@[simp, grind =]
lemma parabolicTaxicabDist_self (p : ℤ × ℤ) : parabolicTaxicabDist p p = 0 := by
  rw [parabolicTaxicabDist_eq_graph_dist, SimpleGraph.dist_self]

@[simp, grind =]
lemma parabolicTaxicabDist_eq_zero_iff {p q : ℤ × ℤ} :
    parabolicTaxicabDist p q = 0 ↔ p = q := by
  rw [parabolicTaxicabDist_eq_graph_dist, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  simp [connected_parabolicTaxicabGraph p q]

/-- The parabolic-taxicab distance is symmetric. -/
lemma parabolicTaxicabDist_comm (p q : ℤ × ℤ) :
    parabolicTaxicabDist p q = parabolicTaxicabDist q p := by
  rw [parabolicTaxicabDist_eq_graph_dist, parabolicTaxicabDist_eq_graph_dist,
    SimpleGraph.dist_comm]

/-- The parabolic-taxicab distance satisfies the triangle inequality. -/
lemma parabolicTaxicabDist_triangle (p q r : ℤ × ℤ) :
    parabolicTaxicabDist p r ≤ parabolicTaxicabDist p q + parabolicTaxicabDist q r := by
  rw [parabolicTaxicabDist_eq_graph_dist, parabolicTaxicabDist_eq_graph_dist,
    parabolicTaxicabDist_eq_graph_dist]
  exact SimpleGraph.Connected.dist_triangle connected_parabolicTaxicabGraph

/-- Two lattice points are at parabolic-taxicab distance $1$ if and only if they are adjacent in
`parabolicTaxicabGraph`. -/
lemma parabolicTaxicabDist_eq_one_iff_adj {p q : ℤ × ℤ} :
    parabolicTaxicabDist p q = 1 ↔ parabolicTaxicabGraph.Adj p q := by
  rw [parabolicTaxicabDist_eq_graph_dist, SimpleGraph.dist_eq_one_iff_adj]

/-- The parabolic-taxicab distance is bounded above by the $\ell_1$ (taxicab) distance. -/
lemma parabolicTaxicabDist_le_taxicab (p q : ℤ × ℤ) :
    parabolicTaxicabDist p q ≤ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  rw [parabolicTaxicabDist_eq_graph_dist]
  obtain ⟨w, hw⟩ := exists_walk_taxicab p q
  rw [← hw]
  exact SimpleGraph.dist_le w

/-- The parabolic-taxicab distance from the origin to $(x, y)$ is at most $|x| + |y|$. -/
lemma parabolicTaxicabDist_origin_le (x y : ℤ) :
    (parabolicTaxicabDist (0, 0) (x, y) : ℤ) ≤ |x| + |y| := by
  have h := parabolicTaxicabDist_le_taxicab (0, 0) (x, y)
  have hcast : (parabolicTaxicabDist (0, 0) (x, y) : ℤ) ≤
      (((0 : ℤ) - x).natAbs + ((0 : ℤ) - y).natAbs : ℕ) := by
    exact_mod_cast h
  simp only [Nat.cast_add, zero_sub, Int.natAbs_neg, Int.natCast_natAbs] at hcast
  exact hcast

/-- Every edge of `parabolicTaxicabGraph` flips the parity of the coordinate sum $x + y$. -/
lemma adj_coord_sum_modEq {p q : ℤ × ℤ} (h : parabolicTaxicabGraph.Adj p q) :
    p.1 + p.2 + 1 ≡ q.1 + q.2 [ZMOD 2] := by
  rw [parabolicTaxicabGraph_adj] at h
  rw [Int.modEq_iff_dvd]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨p.2 - p.1, ?_⟩
    simp only [parabolicLeft_fst, parabolicLeft_snd]
    ring
  · refine ⟨p.1 - p.2, ?_⟩
    simp only [parabolicRight_fst, parabolicRight_snd]
    ring
  · refine ⟨0, ?_⟩
    simp only [taxicabEast_fst, taxicabEast_snd]
    ring
  · refine ⟨-1, ?_⟩
    simp only [taxicabWest_fst, taxicabWest_snd]
    ring
  · refine ⟨0, ?_⟩
    simp only [taxicabNorth_fst, taxicabNorth_snd]
    ring
  · refine ⟨-1, ?_⟩
    simp only [taxicabSouth_fst, taxicabSouth_snd]
    ring

/-- Adjacent vertices in `parabolicTaxicabGraph` have coordinate sums of opposite parity. -/
lemma adj_coord_sum_not_modEq {p q : ℤ × ℤ} (h : parabolicTaxicabGraph.Adj p q) :
    ¬ (p.1 + p.2 ≡ q.1 + q.2 [ZMOD 2]) := by
  intro heq
  have h1 := adj_coord_sum_modEq h
  have h2 : p.1 + p.2 + 1 ≡ p.1 + p.2 [ZMOD 2] := h1.trans heq.symm
  rw [Int.modEq_iff_dvd] at h2
  have h3 : (2 : ℤ) ∣ -1 := by
    convert h2 using 1
    ring
  omega

/-- The length of any walk in `parabolicTaxicabGraph` has the same parity as the difference of the
coordinate sums of its endpoints. -/
lemma walk_length_modEq_coord_sum {p q : ℤ × ℤ} (w : parabolicTaxicabGraph.Walk p q) :
    (w.length : ℤ) ≡ (p.1 + p.2) - (q.1 + q.2) [ZMOD 2] := by
  induction w with
  | nil =>
    simp [Int.ModEq.refl]
  | @cons u v z hadj rest ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep := adj_coord_sum_modEq hadj
    have hstep' : (1 : ℤ) ≡ (u.1 + u.2) - (v.1 + v.2) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd] at hstep ⊢
      rcases hstep with ⟨k, hk⟩
      refine ⟨-k - 1, ?_⟩
      linarith
    have hadd := ih.add hstep'
    refine hadd.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨0, ?_⟩
    ring

/-- The parabolic-taxicab distance between two lattice points has the same parity as the
difference of their coordinate sums. -/
theorem parabolicTaxicabDist_modEq_coord_sum (p q : ℤ × ℤ) :
    (parabolicTaxicabDist p q : ℤ) ≡ (p.1 + p.2) - (q.1 + q.2) [ZMOD 2] := by
  rw [parabolicTaxicabDist_eq_graph_dist]
  obtain ⟨w, hw⟩ := (connected_parabolicTaxicabGraph p q).exists_walk_length_eq_dist
  rw [← hw]
  exact walk_length_modEq_coord_sum w

/-- Because `parabolicTaxicabGraph` is bipartite, the distances from any center $c$ to two adjacent
vertices differ by exactly $1$. -/
theorem parabolicTaxicabDist_adj_dichotomy (c : ℤ × ℤ) {p q : ℤ × ℤ}
    (h : parabolicTaxicabGraph.Adj p q) :
    parabolicTaxicabDist c q = parabolicTaxicabDist c p + 1 ∨
      parabolicTaxicabDist c p = parabolicTaxicabDist c q + 1 := by
  have hpq : parabolicTaxicabDist p q = 1 := parabolicTaxicabDist_eq_one_iff_adj.mpr h
  have hqp : parabolicTaxicabDist q p = 1 := by
    rw [parabolicTaxicabDist_comm]; exact hpq
  have hle1 : parabolicTaxicabDist c q ≤ parabolicTaxicabDist c p + 1 := by
    simpa [hpq] using parabolicTaxicabDist_triangle c p q
  have hle2 : parabolicTaxicabDist c p ≤ parabolicTaxicabDist c q + 1 := by
    simpa [hqp] using parabolicTaxicabDist_triangle c q p
  have hne : parabolicTaxicabDist c q ≠ parabolicTaxicabDist c p := by
    intro heq
    have hcp := parabolicTaxicabDist_modEq_coord_sum c p
    have hcq := parabolicTaxicabDist_modEq_coord_sum c q
    rw [heq] at hcq
    have hdiff : (c.1 + c.2) - (p.1 + p.2) ≡ (c.1 + c.2) - (q.1 + q.2) [ZMOD 2] :=
      hcp.symm.trans hcq
    have hsum : p.1 + p.2 ≡ q.1 + q.2 [ZMOD 2] := by
      rw [Int.modEq_iff_dvd] at hdiff ⊢
      rcases hdiff with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
    exact adj_coord_sum_not_modEq h hsum
  omega

end GraphAndDistance

section ChooseTwo

/-- Twice the integer binomial coefficient $\binom{n}{2}$ equals $n(n - 1)$ for all
$n \in \mathbb{Z}$. -/
lemma two_mul_choose_two (n : ℤ) : 2 * Ring.choose n 2 = n * (n - 1) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (R := ℤ) n 2
  have hpoch : (descPochhammer ℤ 2).smeval n = n * (n - 1) := by
    rw [descPochhammer_succ_right, descPochhammer_one, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X]
    simp
  rw [hpoch] at h
  simpa [Nat.factorial] using h.symm

/-- The integer binomial coefficient $\binom{n}{2}$ equals the Euclidean quotient $n(n - 1) / 2$. -/
lemma choose_two_eq_div (n : ℤ) : Ring.choose n 2 = n * (n - 1) / 2 := by
  have h := two_mul_choose_two n
  omega

/-- Pascal-type recurrence $\binom{n}{2} + n = \binom{n + 1}{2}$ for all $n \in \mathbb{Z}$. -/
lemma choose_two_add_self (n : ℤ) : Ring.choose n 2 + n = Ring.choose (n + 1) 2 := by
  have h1 := two_mul_choose_two n
  have h2 := two_mul_choose_two (n + 1)
  linarith

/-- For every non-negative integer $n \ge 0$, the binomial coefficient $\binom{n}{2}$ is
non-negative. -/
lemma choose_two_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 ≤ Ring.choose n 2 := by
  have h := two_mul_choose_two n
  by_cases h0 : n = 0
  · subst h0; omega
  · have h1 : 0 ≤ n - 1 := by omega
    have hprod : 0 ≤ n * (n - 1) := mul_nonneg hn h1
    omega

end ChooseTwo

end Papers.arxiv_2408_01864
