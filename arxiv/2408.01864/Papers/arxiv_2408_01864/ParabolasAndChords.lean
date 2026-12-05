module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2408_01864.Defs
public import Papers.arxiv_2408_01864.BallsAndSymmetry

/-!
# Discrete Parabola Partition, Alternating Stairways, Chords, and Sphere Diameters

This module formalizes the discrete parabola partition of $\mathbb{Z} \times \mathbb{Z}$ induced by
the parabolic involutions $L', L''$, the repetition-free characterization of alternating operator
sequences along parabolic stairways, the bipartiteness of the parabolic-taxicab graph, and the
parity and diameter bounds for chords of parabolic-taxicab spheres from Cristian Cobeli, Aaditya
Raghavan, and Alexandru Zaharescu, *On the central ball in a translation invariant involutive
field* (`arXiv:2408.01864`, Sections 2.2.1 and 2.2.2). All results are formalized in Lean with
standard axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».discreteParabola`,
  `Papers.«arxiv-2408.01864».parabolaIndex`,
  `Papers.«arxiv-2408.01864».mem_discreteParabola_iff_parabolaIndex`,
  `Papers.«arxiv-2408.01864».pairwise_disjoint_discreteParabola`,
  `Papers.«arxiv-2408.01864».iUnion_discreteParabola`,
  `Papers.«arxiv-2408.01864».discreteParabola_eq_diag_translate`: the discrete parabolas
  $x + y + 2m = (x - y)^2$, their index invariant, and the diagonal-translation partition of
  $\mathbb{Z} \times \mathbb{Z}$.
- `Papers.«arxiv-2408.01864».parabolicCompSeq`,
  `Papers.«arxiv-2408.01864».parabolicCompSeq_mem_discreteParabola`,
  `Papers.«arxiv-2408.01864».vertex_mem_discreteParabola`,
  `Papers.«arxiv-2408.01864».le_coords_of_mem_discreteParabola`,
  `Papers.«arxiv-2408.01864».exists_alternating_parabolicCompSeq_eq_vertex`,
  `Papers.«arxiv-2408.01864».triangular_pair_mem_discreteParabola_zero`,
  `Papers.«arxiv-2408.01864».injective_parabolicCompSeq_iff`: iterated parabolic operator
  sequences, vertex minimality, triangular-number points, and the alternating-order injectivity
  characterization.
- `Papers.«arxiv-2408.01864».even_walk_length_self`,
  `Papers.«arxiv-2408.01864».colorable_two_parabolicTaxicabGraph`,
  `Papers.«arxiv-2408.01864».even_parabolicTaxicabDist_triangle_sum`,
  `Papers.«arxiv-2408.01864».even_parabolicTaxicabDist_of_mem_parabolicSphere`,
  `Papers.«arxiv-2408.01864».not_odd_parabolicTaxicabDist_of_mem_parabolicSphere_origin`:
  bipartiteness of `parabolicTaxicabGraph`, triangle-perimeter parity, and evenness of all sphere
  chords.
- `Papers.«arxiv-2408.01864».parabolicSetDiam`,
  `Papers.«arxiv-2408.01864».nonempty_parabolicSphere`,
  `Papers.«arxiv-2408.01864».parabolicSetDiam_parabolicSphere_add_one_le`,
  `Papers.«arxiv-2408.01864».monotone_two_mul_sub_parabolicSetDiam_parabolicSphere`,
  `Papers.«arxiv-2408.01864».parabolicSetDiam_parabolicSphere_origin_one`,
  `Papers.«arxiv-2408.01864».parabolicSetDiam_parabolicSphere_le_two_mul`,
  `Papers.«arxiv-2408.01864».parabolicSetDiam_parabolicSphere_origin_le_two_mul`:
  parabolic-taxicab set diameter, sphere nonemptiness, step-2 monotonicity, and the $2r$ sphere
  diameter upper bound.

## Source correspondence
- `arXiv:2408.01864`, Section 2.2.1 (discrete parabola partition, Figure `FigureParabolas`,
  vertex minimality, triangular-number points, and repetition-free alternating compositions) and
  Section 2.2.2 (chords, bipartiteness, Problem `Problem` parts `Problem2` and `Problem3`, and
  Omer Cantor's arguments).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section DiscreteParabolas

/-- The discrete parabola $x + y + 2m = (x - y)^2$ of index $m \in \mathbb{Z}$ in
$\mathbb{Z} \times \mathbb{Z}$. -/
def discreteParabola (m : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 + p.2 + 2 * m = (p.1 - p.2) ^ 2}

/-- Definitional unfolding of `discreteParabola`. -/
lemma discreteParabola_def (m : ℤ) :
    discreteParabola m = {p : ℤ × ℤ | p.1 + p.2 + 2 * m = (p.1 - p.2) ^ 2} := rfl

@[simp, grind =]
lemma mem_discreteParabola_iff {m : ℤ} {p : ℤ × ℤ} :
    p ∈ discreteParabola m ↔ p.1 + p.2 + 2 * m = (p.1 - p.2) ^ 2 := Iff.rfl

/-- The integer index $m = ((x - y)^2 - (x + y)) / 2$ of the unique discrete parabola containing
$p = (x, y) \in \mathbb{Z} \times \mathbb{Z}$. -/
def parabolaIndex (p : ℤ × ℤ) : ℤ :=
  ((p.1 - p.2) ^ 2 - (p.1 + p.2)) / 2

/-- Definitional unfolding of `parabolaIndex`. -/
lemma parabolaIndex_def (p : ℤ × ℤ) :
    parabolaIndex p = ((p.1 - p.2) ^ 2 - (p.1 + p.2)) / 2 := rfl

/-- For every lattice point $(x, y) \in \mathbb{Z} \times \mathbb{Z}$, the integer
$(x - y)^2 - (x + y)$ is even. -/
lemma even_sq_sub_sub_add (p : ℤ × ℤ) : Even ((p.1 - p.2) ^ 2 - (p.1 + p.2)) := by
  have h : (p.1 - p.2) ^ 2 - (p.1 + p.2) =
      (p.1 - p.2) * (p.1 - p.2 - 1) - 2 * p.2 := by ring
  rw [h]
  have h1 : Even ((p.1 - p.2) * (p.1 - p.2 - 1)) := by
    rcases Int.even_or_odd (p.1 - p.2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (p.1 - p.2 - 1), ?_⟩
      rw [hk]
      ring
    · refine ⟨(p.1 - p.2) * k, ?_⟩
      have hk' : p.1 - p.2 - 1 = 2 * k := by omega
      rw [hk']
      ring
  rcases h1 with ⟨r, hr⟩
  exact ⟨r - p.2, by linarith⟩

/-- Twice the parabola index of $p = (x, y)$ equals $(x - y)^2 - (x + y)$. -/
lemma two_mul_parabolaIndex (p : ℤ × ℤ) :
    2 * parabolaIndex p = (p.1 - p.2) ^ 2 - (p.1 + p.2) := by
  rcases even_sq_sub_sub_add p with ⟨k, hk⟩
  rw [parabolaIndex_def, hk]
  omega

/-- A lattice point $p$ lies on `discreteParabola m` if and only if `parabolaIndex p = m`. -/
lemma mem_discreteParabola_iff_parabolaIndex {p : ℤ × ℤ} {m : ℤ} :
    p ∈ discreteParabola m ↔ parabolaIndex p = m := by
  rw [mem_discreteParabola_iff]
  have h := two_mul_parabolaIndex p
  omega

/-- Distinct discrete parabolas are disjoint. -/
theorem pairwise_disjoint_discreteParabola :
    Pairwise fun m₁ m₂ : ℤ ↦ Disjoint (discreteParabola m₁) (discreteParabola m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_discreteParabola_iff_parabolaIndex] at hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

/-- The discrete parabolas cover $\mathbb{Z} \times \mathbb{Z}$. -/
theorem iUnion_discreteParabola : (⋃ m : ℤ, discreteParabola m) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, mem_discreteParabola_iff_parabolaIndex, Set.mem_univ, iff_true]
  exact ⟨parabolaIndex p, rfl⟩

/-- Every discrete parabola `discreteParabola m` is the diagonal translate of `discreteParabola 0`
by $(-m, -m)$. -/
theorem discreteParabola_eq_diag_translate (m : ℤ) :
    discreteParabola m = (fun p : ℤ × ℤ ↦ (p.1 - m, p.2 - m)) '' discreteParabola 0 := by
  ext ⟨x, y⟩
  simp only [mem_discreteParabola_iff, Set.mem_image, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨(x + m, y + m), ?_, by omega, by omega⟩
    dsimp only
    nlinarith
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
    dsimp only at hab ⊢
    nlinarith

@[simp, grind =]
lemma parabolaIndex_parabolicLeft (p : ℤ × ℤ) :
    parabolaIndex (parabolicLeft p) = parabolaIndex p := by
  have h1 := two_mul_parabolaIndex (parabolicLeft p)
  have h2 := two_mul_parabolaIndex p
  rw [parabolicLeft_fst, parabolicLeft_snd] at h1
  have hcalc :
      (-p.1 + 2 * p.2 + 1 - p.2) ^ 2 - (-p.1 + 2 * p.2 + 1 + p.2) =
        (p.1 - p.2) ^ 2 - (p.1 + p.2) := by ring
  omega

@[simp, grind =]
lemma parabolaIndex_parabolicRight (p : ℤ × ℤ) :
    parabolaIndex (parabolicRight p) = parabolaIndex p := by
  have h1 := two_mul_parabolaIndex (parabolicRight p)
  have h2 := two_mul_parabolaIndex p
  rw [parabolicRight_fst, parabolicRight_snd] at h1
  have hcalc :
      (p.1 - (2 * p.1 - p.2 + 1)) ^ 2 - (p.1 + (2 * p.1 - p.2 + 1)) =
        (p.1 - p.2) ^ 2 - (p.1 + p.2) := by ring
  omega

/-- The iterated operator composition sequence $(L_1 \circ \cdots \circ L_n)(p)$ determined by a
sequence of operators `ops` and starting point $p \in \mathbb{Z} \times \mathbb{Z}$. -/
def parabolicCompSeq (ops : ℕ → ℤ × ℤ → ℤ × ℤ) (p : ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  ((List.range n).map fun i ↦ ops (i + 1)).foldr Function.comp id p

/-- Definitional unfolding of `parabolicCompSeq`. -/
lemma parabolicCompSeq_def (ops : ℕ → ℤ × ℤ → ℤ × ℤ) (p : ℤ × ℤ) (n : ℕ) :
    parabolicCompSeq ops p n = ((List.range n).map fun i ↦ ops (i + 1)).foldr Function.comp id p :=
  rfl

@[simp]
lemma parabolicCompSeq_zero (ops : ℕ → ℤ × ℤ → ℤ × ℤ) (p : ℤ × ℤ) :
    parabolicCompSeq ops p 0 = p := rfl

private lemma foldr_comp_apply (fs : List (ℤ × ℤ → ℤ × ℤ)) (h : ℤ × ℤ → ℤ × ℤ) (p : ℤ × ℤ) :
    fs.foldr Function.comp h p = fs.foldr Function.comp id (h p) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.foldr_cons, Function.comp_apply]
    rw [ih]

/-- Recursive expansion of `parabolicCompSeq` at `n + 1`:
$(L_1 \circ \cdots \circ L_{n+1})(p) = (L_1 \circ \cdots \circ L_n)(L_{n+1}(p))$. -/
lemma parabolicCompSeq_succ (ops : ℕ → ℤ × ℤ → ℤ × ℤ) (p : ℤ × ℤ) (n : ℕ) :
    parabolicCompSeq ops p (n + 1) = parabolicCompSeq ops (ops (n + 1) p) n := by
  rw [parabolicCompSeq_def, parabolicCompSeq_def, List.range_succ, List.map_append,
    List.map_singleton, List.foldr_append, List.foldr_cons, List.foldr_nil, Function.comp_id]
  exact foldr_comp_apply _ (ops (n + 1)) p

private lemma parabolaIndex_parabolicCompSeq {ops : ℕ → ℤ × ℤ → ℤ × ℤ}
    (hops : ∀ k, ops (k + 1) ∈ parabolicOps) (p : ℤ × ℤ) (n : ℕ) :
    parabolaIndex (parabolicCompSeq ops p n) = parabolaIndex p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [parabolicCompSeq_succ, ih]
    rcases mem_parabolicOps_iff.mp (hops n) with h | h <;> rw [h] <;> simp

/-- Every term of a parabolic operator composition sequence starting at $p$ lies on the discrete
parabola containing $p$. -/
theorem parabolicCompSeq_mem_discreteParabola {ops : ℕ → ℤ × ℤ → ℤ × ℤ}
    (hops : ∀ k, ops (k + 1) ∈ parabolicOps) (p : ℤ × ℤ) (n : ℕ) :
    parabolicCompSeq ops p n ∈ discreteParabola (parabolaIndex p) := by
  rw [mem_discreteParabola_iff_parabolaIndex]
  exact parabolaIndex_parabolicCompSeq hops p n

/-- The vertex $(-m, -m)$ belongs to `discreteParabola m`. -/
lemma vertex_mem_discreteParabola (m : ℤ) : (-m, -m) ∈ discreteParabola m := by
  rw [mem_discreteParabola_iff]
  ring

/-- Every point $(x, y)$ on `discreteParabola m` has both coordinates at least $-m$. -/
theorem le_coords_of_mem_discreteParabola {m : ℤ} {p : ℤ × ℤ} (hp : p ∈ discreteParabola m) :
    -m ≤ p.1 ∧ -m ≤ p.2 := by
  rw [mem_discreteParabola_iff] at hp
  have h1 : 2 * (p.1 + m) = (p.1 - p.2) * (p.1 - p.2 + 1) := by nlinarith
  have h2 : 2 * (p.2 + m) = (p.2 - p.1) * (p.2 - p.1 + 1) := by nlinarith
  have hprod : ∀ d : ℤ, 0 ≤ d * (d + 1) := by
    intro d
    rcases le_or_gt d (-1) with hd | hd
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hp1 := hprod (p.1 - p.2)
  have hp2 := hprod (p.2 - p.1)
  omega

private def altParabolicOps (startLeft : Bool) : ℕ → ℤ × ℤ → ℤ × ℤ :=
  fun n ↦
    if (n % 2 = 1) = startLeft then parabolicLeft else parabolicRight

private lemma altParabolicOps_mem (startLeft : Bool) (k : ℕ) :
    altParabolicOps startLeft (k + 1) ∈ parabolicOps := by
  unfold altParabolicOps
  split_ifs <;> simp

private lemma parabolicLeft_ne_parabolicRight : parabolicLeft ≠ parabolicRight := by
  intro h
  have h0 : parabolicLeft (0, 0) = parabolicRight (0, 0) := congrFun h (0, 0)
  simp only [parabolicLeft_apply, parabolicRight_apply, Prod.mk.injEq] at h0
  omega

private lemma altParabolicOps_alternating (startLeft : Bool) (k : ℕ) :
    altParabolicOps startLeft (k + 2) ≠ altParabolicOps startLeft (k + 1) := by
  unfold altParabolicOps
  cases startLeft
  · by_cases hk : (k + 1) % 2 = 1
    · have hk2 : (k + 2) % 2 = 0 := by omega
      simp [hk, hk2, parabolicLeft_ne_parabolicRight]
    · have hk2 : (k + 2) % 2 = 1 := by omega
      simp [hk, hk2, parabolicLeft_ne_parabolicRight.symm]
  · by_cases hk : (k + 1) % 2 = 1
    · have hk2 : (k + 2) % 2 = 0 := by omega
      simp [hk, hk2, parabolicLeft_ne_parabolicRight.symm]
    · have hk2 : (k + 2) % 2 = 1 := by omega
      simp [hk, hk2, parabolicLeft_ne_parabolicRight]

private lemma parabolicLeft_sub (p : ℤ × ℤ) :
    (parabolicLeft p).2 - (parabolicLeft p).1 = -(p.2 - p.1) - 1 := by
  rw [parabolicLeft_fst, parabolicLeft_snd]
  ring

private lemma parabolicRight_sub (p : ℤ × ℤ) :
    (parabolicRight p).2 - (parabolicRight p).1 = -(p.2 - p.1) + 1 := by
  rw [parabolicRight_fst, parabolicRight_snd]
  ring

private lemma parabolicCompSeq_alt_even_sub (startLeft : Bool) (p : ℤ × ℤ) (k : ℕ) :
    let q := parabolicCompSeq (altParabolicOps startLeft) p (2 * k)
    q.2 - q.1 = (p.2 - p.1) + if startLeft then (-2 * (k : ℤ)) else (2 * (k : ℤ)) := by
  induction k generalizing p with
  | zero =>
    simp
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    dsimp only
    rw [hstep, parabolicCompSeq_succ, parabolicCompSeq_succ]
    have hmod1 : (2 * k + 1) % 2 = 1 := by omega
    have hmod2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hop1 : altParabolicOps startLeft (2 * k + 1) =
        if startLeft then parabolicLeft else parabolicRight := by
      unfold altParabolicOps
      cases startLeft <;> simp [hmod1]
    have hop2 : altParabolicOps startLeft (2 * k + 1 + 1) =
        if startLeft then parabolicRight else parabolicLeft := by
      unfold altParabolicOps
      cases startLeft <;> simp [hmod2]
    rw [hop1, hop2]
    have hih := ih ((if startLeft then parabolicLeft else parabolicRight)
      ((if startLeft then parabolicRight else parabolicLeft) p))
    dsimp only at hih
    rw [hih]
    cases startLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    · rw [parabolicRight_sub, parabolicLeft_sub]
      ring
    · rw [parabolicLeft_sub, parabolicRight_sub]
      ring

private lemma parabolicCompSeq_alt_odd_sub (startLeft : Bool) (p : ℤ × ℤ) (k : ℕ) :
    let q := parabolicCompSeq (altParabolicOps startLeft) p (2 * k + 1)
    q.2 - q.1 = -(p.2 - p.1) + if startLeft then (-(2 * (k : ℤ) + 1)) else (2 * (k : ℤ) + 1) := by
  dsimp only
  rw [parabolicCompSeq_succ]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hop : altParabolicOps startLeft (2 * k + 1) =
      if startLeft then parabolicLeft else parabolicRight := by
    unfold altParabolicOps
    cases startLeft <;> simp [hmod]
  rw [hop]
  have hev := parabolicCompSeq_alt_even_sub startLeft
    ((if startLeft then parabolicLeft else parabolicRight) p) k
  dsimp only at hev
  rw [hev]
  cases startLeft <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [parabolicRight_sub]
    ring
  · rw [parabolicLeft_sub]
    ring

private lemma eq_vertex_of_sub_eq_zero {p : ℤ × ℤ} (hsub : p.2 - p.1 = 0) :
    p = (-parabolaIndex p, -parabolaIndex p) := by
  have hidx := two_mul_parabolaIndex p
  rcases p with ⟨x, y⟩
  simp only at hsub hidx ⊢
  have hxy : x = y := by omega
  subst hxy
  have hsq : (x - x) ^ 2 = 0 := by ring
  rw [hsq] at hidx
  have hmx : -parabolaIndex (x, x) = x := by omega
  rw [hmx]

/-- From every lattice point $p$, there exists an alternating sequence of parabolic operators in
$\mathcal{L}$ whose iterated composition reaches the parabola vertex $(-m, -m)$ with
$m = \mathrm{parabolaIndex}(p)$. -/
theorem exists_alternating_parabolicCompSeq_eq_vertex (p : ℤ × ℤ) :
    ∃ ops : ℕ → ℤ × ℤ → ℤ × ℤ,
      (∀ k, ops (k + 1) ∈ parabolicOps) ∧
      (∀ k, ops (k + 2) ≠ ops (k + 1)) ∧
      ∃ n, parabolicCompSeq ops p n = (-parabolaIndex p, -parabolaIndex p) := by
  set d : ℤ := p.2 - p.1
  rcases Int.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · by_cases ht0 : 0 ≤ t
    · lift t to ℕ using ht0
      refine ⟨altParabolicOps true, altParabolicOps_mem true, altParabolicOps_alternating true,
        2 * t, ?_⟩
      set q := parabolicCompSeq (altParabolicOps true) p (2 * t)
      have hidx : parabolaIndex q = parabolaIndex p :=
        parabolaIndex_parabolicCompSeq (altParabolicOps_mem true) p (2 * t)
      have hsub : q.2 - q.1 = 0 := by
        have h := parabolicCompSeq_alt_even_sub true p t
        dsimp only at h
        change q.2 - q.1 = (p.2 - p.1) + (-2 * (t : ℤ)) at h
        omega
      rw [← hidx]
      exact eq_vertex_of_sub_eq_zero hsub
    · set s : ℕ := (-t).toNat
      have hs : (s : ℤ) = -t := by omega
      refine ⟨altParabolicOps false, altParabolicOps_mem false, altParabolicOps_alternating false,
        2 * s, ?_⟩
      set q := parabolicCompSeq (altParabolicOps false) p (2 * s)
      have hidx : parabolaIndex q = parabolaIndex p :=
        parabolaIndex_parabolicCompSeq (altParabolicOps_mem false) p (2 * s)
      have hsub : q.2 - q.1 = 0 := by
        have h := parabolicCompSeq_alt_even_sub false p s
        dsimp only at h
        change q.2 - q.1 = (p.2 - p.1) + (2 * (s : ℤ)) at h
        omega
      rw [← hidx]
      exact eq_vertex_of_sub_eq_zero hsub
  · by_cases ht0 : 0 ≤ t
    · lift t to ℕ using ht0
      refine ⟨altParabolicOps false, altParabolicOps_mem false, altParabolicOps_alternating false,
        2 * t + 1, ?_⟩
      set q := parabolicCompSeq (altParabolicOps false) p (2 * t + 1)
      have hidx : parabolaIndex q = parabolaIndex p :=
        parabolaIndex_parabolicCompSeq (altParabolicOps_mem false) p (2 * t + 1)
      have hsub : q.2 - q.1 = 0 := by
        have h := parabolicCompSeq_alt_odd_sub false p t
        dsimp only at h
        change q.2 - q.1 = -(p.2 - p.1) + (2 * (t : ℤ) + 1) at h
        omega
      rw [← hidx]
      exact eq_vertex_of_sub_eq_zero hsub
    · set s : ℕ := (-t - 1).toNat
      have hs : (s : ℤ) = -t - 1 := by omega
      refine ⟨altParabolicOps true, altParabolicOps_mem true, altParabolicOps_alternating true,
        2 * s + 1, ?_⟩
      set q := parabolicCompSeq (altParabolicOps true) p (2 * s + 1)
      have hidx : parabolaIndex q = parabolaIndex p :=
        parabolaIndex_parabolicCompSeq (altParabolicOps_mem true) p (2 * s + 1)
      have hsub : q.2 - q.1 = 0 := by
        have h := parabolicCompSeq_alt_odd_sub true p s
        dsimp only at h
        change q.2 - q.1 = -(p.2 - p.1) + (-(2 * (s : ℤ) + 1)) at h
        omega
      rw [← hidx]
      exact eq_vertex_of_sub_eq_zero hsub

/-- The triangular-number pairs $(T_k, T_{k+1})$ and $(T_{k+1}, T_k)$, where
$T_k = \binom{k + 1}{2}$, both lie on `discreteParabola 0` for every $k \in \mathbb{Z}$. -/
theorem triangular_pair_mem_discreteParabola_zero (k : ℤ) :
    (Ring.choose (k + 1) 2, Ring.choose (k + 2) 2) ∈ discreteParabola 0 ∧
      (Ring.choose (k + 2) 2, Ring.choose (k + 1) 2) ∈ discreteParabola 0 := by
  have h1 := two_mul_choose_two (k + 1)
  have h2 := two_mul_choose_two (k + 2)
  have hdiff : Ring.choose (k + 2) 2 - Ring.choose (k + 1) 2 = k + 1 := by
    have hp := choose_two_add_self (k + 1)
    have hEq : k + 1 + 1 = k + 2 := by ring
    rw [hEq] at hp
    omega
  constructor <;> rw [mem_discreteParabola_iff]
  · have hsub : Ring.choose (k + 1) 2 - Ring.choose (k + 2) 2 = -(k + 1) := by omega
    rw [hsub]
    nlinarith
  · rw [hdiff]
    nlinarith

private lemma parabolicCompSeq_eq_apply_tail (ops : ℕ → ℤ × ℤ → ℤ × ℤ) (p : ℤ × ℤ) (m r : ℕ) :
    parabolicCompSeq ops p (m + r) =
      parabolicCompSeq ops (parabolicCompSeq (fun i ↦ ops (m + i)) p r) m := by
  induction r generalizing p with
  | zero =>
    simp
  | succ r ih =>
    have hadd : m + (r + 1) = (m + r) + 1 := by omega
    rw [hadd, parabolicCompSeq_succ, parabolicCompSeq_succ]
    have hih := ih (ops (m + r + 1) p)
    have harg : m + (r + 1) = m + r + 1 := by omega
    rw [harg]
    exact hih

private lemma parabolicCompSeq_injective_point {ops : ℕ → ℤ × ℤ → ℤ × ℤ}
    (hops : ∀ k, ops (k + 1) ∈ parabolicOps) (n : ℕ) :
    Function.Injective (fun p ↦ parabolicCompSeq ops p n) := by
  induction n with
  | zero =>
    intro p₁ p₂ h
    simpa using h
  | succ n ih =>
    intro p₁ p₂ h
    dsimp only at h
    rw [parabolicCompSeq_succ, parabolicCompSeq_succ] at h
    have h' := ih h
    rcases mem_parabolicOps_iff.mp (hops n) with heq | heq <;> rw [heq] at h'
    · exact involutive_parabolicLeft.injective h'
    · exact involutive_parabolicRight.injective h'

private lemma alt_eq_altParabolicOps {ops : ℕ → ℤ × ℤ → ℤ × ℤ}
    (hops : ∀ k, ops (k + 1) ∈ parabolicOps)
    (halt : ∀ k, ops (k + 2) ≠ ops (k + 1)) :
    ∃ startLeft : Bool, ∀ n ≥ 1, ops n = altParabolicOps startLeft n := by
  rcases mem_parabolicOps_iff.mp (hops 0) with h1 | h1
  · refine ⟨true, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      simpa [altParabolicOps] using h1
    | succ m ih =>
      have hprev := ih (by omega)
      have hne := halt m
      have hmem := hops (m + 1)
      rcases mem_parabolicOps_iff.mp hmem with hL | hR
      · rw [hL] at hne ⊢
        unfold altParabolicOps at hprev ⊢
        by_cases hm : (m + 1) % 2 = 1
        · simp only [hm, ↓reduceIte] at hprev
          exact absurd hprev.symm hne
        · have hm2 : (m + 1 + 1) % 2 = 1 := by omega
          simp [hm2]
      · rw [hR] at hne ⊢
        unfold altParabolicOps at hprev ⊢
        by_cases hm : (m + 1) % 2 = 1
        · have hm2 : (m + 1 + 1) % 2 = 0 := by omega
          simp [hm2]
        · have hm0 : (m + 1) % 2 = 0 := by omega
          simp only [hm0, Nat.zero_ne_one] at hprev
          exact absurd hprev.symm hne
  · refine ⟨false, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      simpa [altParabolicOps] using h1
    | succ m ih =>
      have hprev := ih (by omega)
      have hne := halt m
      have hmem := hops (m + 1)
      rcases mem_parabolicOps_iff.mp hmem with hL | hR
      · rw [hL] at hne ⊢
        unfold altParabolicOps at hprev ⊢
        by_cases hm : (m + 1) % 2 = 1
        · have hm2 : (m + 1 + 1) % 2 = 0 := by omega
          simp [hm2]
        · have hm0 : (m + 1) % 2 = 0 := by omega
          simp only [hm0, Nat.zero_ne_one, Bool.false_eq_true, ↓reduceIte] at hprev
          exact absurd hprev.symm hne
      · rw [hR] at hne ⊢
        unfold altParabolicOps at hprev ⊢
        by_cases hm : (m + 1) % 2 = 1
        · simp only [hm] at hprev
          exact absurd hprev.symm hne
        · have hm2 : (m + 1 + 1) % 2 = 1 := by omega
          simp [hm2]

private lemma parabolicCompSeq_congr {ops₁ ops₂ : ℕ → ℤ × ℤ → ℤ × ℤ}
    (h : ∀ n ≥ 1, ops₁ n = ops₂ n) (p : ℤ × ℤ) (r : ℕ) :
    parabolicCompSeq ops₁ p r = parabolicCompSeq ops₂ p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [parabolicCompSeq_succ, parabolicCompSeq_succ, h (r + 1) (by omega), ih]

private lemma parabolicCompSeq_coord_sum_modEq {ops : ℕ → ℤ × ℤ → ℤ × ℤ}
    (hops : ∀ k, ops (k + 1) ∈ parabolicOps) (p : ℤ × ℤ) (r : ℕ) :
    (parabolicCompSeq ops p r).1 + (parabolicCompSeq ops p r).2 ≡ p.1 + p.2 + r [ZMOD 2] := by
  induction r generalizing p with
  | zero =>
    simp [Int.ModEq.refl]
  | succ r ih =>
    rw [parabolicCompSeq_succ]
    have hstep : (ops (r + 1) p).1 + (ops (r + 1) p).2 ≡ p.1 + p.2 + 1 [ZMOD 2] := by
      rcases mem_parabolicOps_iff.mp (hops r) with heq | heq <;> rw [heq]
      · rw [parabolicLeft_fst, parabolicLeft_snd, Int.modEq_iff_dvd]
        exact ⟨p.1 - p.2, by ring⟩
      · rw [parabolicRight_fst, parabolicRight_snd, Int.modEq_iff_dvd]
        exact ⟨p.2 - p.1, by ring⟩
    have hih := ih (ops (r + 1) p)
    refine hih.trans ?_
    have hadd := hstep.add_right (r : ℤ)
    refine hadd.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨0, by push_cast; ring⟩

/-- A parabolic operator composition sequence starting at $p$ is repetition-free (injective) if and
only if consecutive operators in the sequence alternate between $L'$ and $L''$. -/
theorem injective_parabolicCompSeq_iff {ops : ℕ → ℤ × ℤ → ℤ × ℤ}
    (hops : ∀ k, ops (k + 1) ∈ parabolicOps) (p : ℤ × ℤ) :
    Function.Injective (parabolicCompSeq ops p) ↔ ∀ k, ops (k + 2) ≠ ops (k + 1) := by
  constructor
  · intro hinj k heq
    have hsame : parabolicCompSeq ops p (k + 2) = parabolicCompSeq ops p k := by
      rw [parabolicCompSeq_succ, parabolicCompSeq_succ, heq]
      rcases mem_parabolicOps_iff.mp (hops k) with hOp | hOp <;> rw [hOp] <;> simp
    have hne : k + 2 ≠ k := by omega
    exact hne (hinj hsame)
  · intro halt m n hmn
    wlog hle : m ≤ n generalizing m n
    · exact (this hmn.symm (by omega)).symm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    by_cases hr : r = 0
    · omega
    · exfalso
      set ops' : ℕ → ℤ × ℤ → ℤ × ℤ := fun i ↦ ops (m + i)
      have heq : parabolicCompSeq ops' p r = p := by
        have h1 := parabolicCompSeq_eq_apply_tail ops p m r
        rw [h1] at hmn
        exact parabolicCompSeq_injective_point hops m hmn.symm
      have hops' : ∀ k, ops' (k + 1) ∈ parabolicOps := fun k ↦ by
        change ops (m + (k + 1)) ∈ parabolicOps
        have hidx : m + (k + 1) = (m + k) + 1 := by omega
        rw [hidx]
        exact hops (m + k)
      have halt' : ∀ k, ops' (k + 2) ≠ ops' (k + 1) := fun k ↦ by
        change ops (m + (k + 2)) ≠ ops (m + (k + 1))
        have h1 : m + (k + 2) = (m + k) + 2 := by omega
        have h2 : m + (k + 1) = (m + k) + 1 := by omega
        rw [h1, h2]
        exact halt (m + k)
      rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
      · have htpos : 0 < t := by omega
        obtain ⟨startLeft, hstart⟩ := alt_eq_altParabolicOps hops' halt'
        have hcongr := parabolicCompSeq_congr hstart p r
        rw [heq] at hcongr
        have hr2 : r = 2 * t := by omega
        rw [hr2] at hcongr
        have hsub := parabolicCompSeq_alt_even_sub startLeft p t
        dsimp only at hsub
        rw [← hcongr] at hsub
        cases startLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsub <;> omega
      · have hmod := parabolicCompSeq_coord_sum_modEq hops' p r
        rw [heq, Int.modEq_iff_dvd] at hmod
        have hdvd : (2 : ℤ) ∣ (r : ℤ) := by
          rcases hmod with ⟨k, hk⟩
          exact ⟨k, by linarith⟩
        omega

end DiscreteParabolas

section ChordsAndDiameter

/-- Every closed walk in `parabolicTaxicabGraph` has even length. -/
theorem even_walk_length_self {p : ℤ × ℤ} (w : parabolicTaxicabGraph.Walk p p) : Even w.length := by
  have h := walk_length_modEq_coord_sum w
  rw [sub_self, Int.modEq_zero_iff_dvd] at h
  rcases h with ⟨k, hk⟩
  refine ⟨k.toNat, ?_⟩
  omega

/-- The parabolic-taxicab graph `parabolicTaxicabGraph` is 2-colorable (bipartite). -/
theorem colorable_two_parabolicTaxicabGraph : parabolicTaxicabGraph.Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun p : ℤ × ℤ ↦ ⟨((p.1 + p.2).emod 2).toNat, ?_⟩) ?_⟩
  · have hlt : (p.1 + p.2).emod 2 < 2 := Int.emod_lt_of_pos (p.1 + p.2) (by omega)
    have hge : 0 ≤ (p.1 + p.2).emod 2 := Int.emod_nonneg (p.1 + p.2) (by omega)
    omega
  · intro p q hadj hcol
    have hval : ((p.1 + p.2).emod 2).toNat = ((q.1 + q.2).emod 2).toNat :=
      congrArg Fin.val hcol
    have hge1 : 0 ≤ (p.1 + p.2).emod 2 := Int.emod_nonneg (p.1 + p.2) (by omega)
    have hge2 : 0 ≤ (q.1 + q.2).emod 2 := Int.emod_nonneg (q.1 + q.2) (by omega)
    have hmod : (p.1 + p.2).emod 2 = (q.1 + q.2).emod 2 := by omega
    have hmodeq : p.1 + p.2 ≡ q.1 + q.2 [ZMOD 2] := hmod
    exact adj_coord_sum_not_modEq hadj hmodeq

/-- For any three lattice points $a, b, c \in \mathbb{Z} \times \mathbb{Z}$, the perimeter
$d_{\mathcal{P}}(a, b) + d_{\mathcal{P}}(b, c) + d_{\mathcal{P}}(a, c)$ is even. -/
theorem even_parabolicTaxicabDist_triangle_sum (a b c : ℤ × ℤ) :
    Even (parabolicTaxicabDist a b + parabolicTaxicabDist b c + parabolicTaxicabDist a c) := by
  have hab := parabolicTaxicabDist_modEq_coord_sum a b
  have hbc := parabolicTaxicabDist_modEq_coord_sum b c
  have hca := parabolicTaxicabDist_modEq_coord_sum c a
  rw [parabolicTaxicabDist_comm c a] at hca
  have hsum := (hab.add hbc).add hca
  have hzero :
      ((a.1 + a.2) - (b.1 + b.2)) + ((b.1 + b.2) - (c.1 + c.2)) + ((c.1 + c.2) - (a.1 + a.2)) =
        0 := by ring
  rw [hzero, Int.modEq_zero_iff_dvd] at hsum
  rcases hsum with ⟨k, hk⟩
  refine ⟨k.toNat, ?_⟩
  omega

/-- Any two points on the same parabolic-taxicab sphere `parabolicSphere c r` are at even
parabolic-taxicab distance from each other. -/
theorem even_parabolicTaxicabDist_of_mem_parabolicSphere {c a b : ℤ × ℤ} {r : ℤ}
    (ha : a ∈ parabolicSphere c r) (hb : b ∈ parabolicSphere c r) :
    Even (parabolicTaxicabDist a b) := by
  rw [mem_parabolicSphere_iff] at ha hb
  have htri := even_parabolicTaxicabDist_triangle_sum a b c
  rw [parabolicTaxicabDist_comm b c, parabolicTaxicabDist_comm a c] at htri
  have heq : parabolicTaxicabDist c a = parabolicTaxicabDist c b := by omega
  rcases htri with ⟨k, hk⟩
  refine ⟨k - parabolicTaxicabDist c b, ?_⟩
  omega

/-- There are no chords of odd parabolic-taxicab length on any origin-centered sphere
`parabolicSphere (0, 0) r`. -/
theorem not_odd_parabolicTaxicabDist_of_mem_parabolicSphere_origin {r : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ parabolicSphere (0, 0) r) (hq : q ∈ parabolicSphere (0, 0) r) :
    ¬ Odd (parabolicTaxicabDist p q) :=
  Nat.not_odd_iff_even.mpr (even_parabolicTaxicabDist_of_mem_parabolicSphere hp hq)

/-- The parabolic-taxicab diameter of a set $s \subseteq \mathbb{Z} \times \mathbb{Z}$, defined as
the supremum of $d_{\mathcal{P}}(p, q)$ over all pairs $(p, q) \in s \times s$. -/
noncomputable def parabolicSetDiam (s : Set (ℤ × ℤ)) : ℕ :=
  sSup ((fun pq : (ℤ × ℤ) × (ℤ × ℤ) ↦ parabolicTaxicabDist pq.1 pq.2) '' (s ×ˢ s))

/-- Definitional unfolding of `parabolicSetDiam`. -/
lemma parabolicSetDiam_def (s : Set (ℤ × ℤ)) :
    parabolicSetDiam s =
      sSup ((fun pq : (ℤ × ℤ) × (ℤ × ℤ) ↦ parabolicTaxicabDist pq.1 pq.2) '' (s ×ˢ s)) := rfl

/-- The set of pairwise parabolic-taxicab distances on a finite set is bounded above. -/
lemma bddAbove_image_parabolicTaxicabDist {s : Set (ℤ × ℤ)} (hs : s.Finite) :
    BddAbove ((fun pq : (ℤ × ℤ) × (ℤ × ℤ) ↦ parabolicTaxicabDist pq.1 pq.2) '' (s ×ˢ s)) :=
  ((hs.prod hs).image _).bddAbove

/-- For a finite set $s$, the parabolic-taxicab distance between any two points of $s$ is at most
`parabolicSetDiam s`. -/
lemma parabolicTaxicabDist_le_parabolicSetDiam {s : Set (ℤ × ℤ)} (hs : s.Finite)
    {p q : ℤ × ℤ} (hp : p ∈ s) (hq : q ∈ s) :
    parabolicTaxicabDist p q ≤ parabolicSetDiam s := by
  rw [parabolicSetDiam_def]
  exact le_csSup (bddAbove_image_parabolicTaxicabDist hs) ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- For a finite nonempty set $s$, `parabolicSetDiam s ≤ B` if and only if every pair of points
in $s$ has parabolic-taxicab distance at most $B$. -/
lemma parabolicSetDiam_le_iff {s : Set (ℤ × ℤ)} (hs : s.Finite) (hne : s.Nonempty) {B : ℕ} :
    parabolicSetDiam s ≤ B ↔ ∀ p ∈ s, ∀ q ∈ s, parabolicTaxicabDist p q ≤ B := by
  constructor
  · intro h p hp q hq
    exact le_trans (parabolicTaxicabDist_le_parabolicSetDiam hs hp hq) h
  · intro h
    rw [parabolicSetDiam_def]
    rcases hne with ⟨x, hx⟩
    refine csSup_le ⟨parabolicTaxicabDist x x, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact h p hp q hq

/-- Every parabolic-taxicab sphere of non-negative radius $r \ge 0$ centered at any lattice point
$v \in \mathbb{Z} \times \mathbb{Z}$ is nonempty. -/
theorem nonempty_parabolicSphere (v : ℤ × ℤ) {r : ℤ} (hr : 0 ≤ r) :
    (parabolicSphere v r).Nonempty := by
  lift r to ℕ using hr
  have hinf : (Set.univ : Set (ℤ × ℤ)).Infinite := Set.infinite_univ
  have hfin : (parabolicBall v r).Finite := finite_parabolicBall v r
  have hne : ((Set.univ : Set (ℤ × ℤ)) \ parabolicBall v r).Nonempty := (hinf.sdiff hfin).nonempty
  rcases hne with ⟨z, -, hz⟩
  simp only [mem_parabolicBall_iff, not_le] at hz
  have hlt : r < parabolicTaxicabDist v z := by omega
  obtain ⟨w, hw⟩ := (connected_parabolicTaxicabGraph v z).exists_walk_length_eq_dist
  rw [← parabolicTaxicabDist_eq_graph_dist] at hw
  have hwr : r ≤ w.length := by omega
  refine ⟨w.getVert r, ?_⟩
  rw [mem_parabolicSphere_iff]
  have hle : parabolicTaxicabDist v (w.getVert r) ≤ r := by
    rw [parabolicTaxicabDist_eq_graph_dist]
    have htake := SimpleGraph.dist_le (w.take r)
    rw [SimpleGraph.Walk.take_length] at htake
    omega
  have hdrop : parabolicTaxicabDist (w.getVert r) z ≤ w.length - r := by
    rw [parabolicTaxicabDist_eq_graph_dist]
    have hd := SimpleGraph.dist_le (w.drop r)
    rw [SimpleGraph.Walk.drop_length] at hd
    exact hd
  have htri := parabolicTaxicabDist_triangle v (w.getVert r) z
  omega

/-- Passing from radius $r \ge 0$ to radius $r + 1$ increases the parabolic-taxicab diameter of a
sphere by at most $2$. -/
theorem parabolicSetDiam_parabolicSphere_add_one_le (v : ℤ × ℤ) {r : ℤ} (hr : 0 ≤ r) :
    parabolicSetDiam (parabolicSphere v (r + 1)) ≤ parabolicSetDiam (parabolicSphere v r) + 2 := by
  have hfin1 := finite_parabolicSphere v (r + 1)
  have hfin0 := finite_parabolicSphere v r
  have hne1 := nonempty_parabolicSphere v (by omega : 0 ≤ r + 1)
  rw [parabolicSetDiam_le_iff hfin1 hne1]
  intro p hp q hq
  obtain ⟨p', hp', hadjp⟩ := exists_mem_parabolicSphere_adj_of_mem_add_one hr hp
  obtain ⟨q', hq', hadjq⟩ := exists_mem_parabolicSphere_adj_of_mem_add_one hr hq
  have hp1 : parabolicTaxicabDist p p' = 1 :=
    parabolicTaxicabDist_eq_one_iff_adj.mpr hadjp.symm
  have hq1 : parabolicTaxicabDist q' q = 1 :=
    parabolicTaxicabDist_eq_one_iff_adj.mpr hadjq
  have htri1 := parabolicTaxicabDist_triangle p p' q
  have htri2 := parabolicTaxicabDist_triangle p' q' q
  have hdiam := parabolicTaxicabDist_le_parabolicSetDiam hfin0 hp' hq'
  omega

/-- For every center $v \in \mathbb{Z} \times \mathbb{Z}$, the function
$r \mapsto 2r - \mathrm{diam}(\partial\mathcal{B}_{\mathcal{P}}(v, r))$ is monotone
(non-decreasing) in $r \in \mathbb{N}$. -/
theorem monotone_two_mul_sub_parabolicSetDiam_parabolicSphere (v : ℤ × ℤ) :
    Monotone fun r : ℕ ↦ (2 * r : ℤ) - parabolicSetDiam (parabolicSphere v r) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  have hstep := parabolicSetDiam_parabolicSphere_add_one_le v (Int.natCast_nonneg r)
  have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
  rw [hcast]
  omega

/-- The parabolic-taxicab diameter of the unit sphere $\partial\mathcal{B}_{\mathcal{P}}(O, 1)$
equals $2$. -/
theorem parabolicSetDiam_parabolicSphere_origin_one :
    parabolicSetDiam (parabolicSphere (0, 0) 1) = 2 := by
  apply le_antisymm
  · have hfin := finite_parabolicSphere (0, 0) 1
    have hne := nonempty_parabolicSphere (0, 0) (by omega : (0 : ℤ) ≤ 1)
    rw [parabolicSetDiam_le_iff hfin hne]
    intro p hp q hq
    rw [mem_parabolicSphere_iff] at hp hq
    have htri := parabolicTaxicabDist_triangle p (0, 0) q
    rw [parabolicTaxicabDist_comm p (0, 0)] at htri
    omega
  · have hp : (1, 0) ∈ parabolicSphere (0, 0) 1 := by
      rw [parabolicSphere_origin_one]
      simp
    have hq : (-1, 0) ∈ parabolicSphere (0, 0) 1 := by
      rw [parabolicSphere_origin_one]
      simp
    have hle := parabolicTaxicabDist_le_parabolicSetDiam (finite_parabolicSphere (0, 0) 1) hp hq
    have heven := even_parabolicTaxicabDist_of_mem_parabolicSphere hp hq
    have hne : parabolicTaxicabDist (1, 0) (-1, 0) ≠ 0 := by
      intro h0
      rw [parabolicTaxicabDist_eq_zero_iff] at h0
      simp at h0
    rcases heven with ⟨k, hk⟩
    omega

/-- For every center $v \in \mathbb{Z} \times \mathbb{Z}$ and every integer radius $r \ge 0$, the
parabolic-taxicab diameter of `parabolicSphere v r` is at most $2r$. -/
theorem parabolicSetDiam_parabolicSphere_le_two_mul (v : ℤ × ℤ) {r : ℤ} (hr : 0 ≤ r) :
    (parabolicSetDiam (parabolicSphere v r) : ℤ) ≤ 2 * r := by
  lift r to ℕ using hr
  have hmono := monotone_two_mul_sub_parabolicSetDiam_parabolicSphere v (Nat.zero_le r)
  have h0 : parabolicSetDiam (parabolicSphere v 0) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hfin := finite_parabolicSphere v 0
    have hne := nonempty_parabolicSphere v le_rfl
    rw [parabolicSetDiam_le_iff hfin hne]
    intro p hp q hq
    rw [parabolicSphere_zero, Set.mem_singleton_iff] at hp hq
    subst hp; subst hq
    simp
  have h0' : ((0 : ℕ) : ℤ) = 0 := rfl
  simp only [h0', h0, mul_zero, sub_zero] at hmono
  omega

/-- For every integer radius $r \ge 0$, the parabolic-taxicab diameter of the central sphere
`parabolicSphere (0, 0) r` is at most $2r$. -/
theorem parabolicSetDiam_parabolicSphere_origin_le_two_mul {r : ℤ} (hr : 0 ≤ r) :
    (parabolicSetDiam (parabolicSphere (0, 0) r) : ℤ) ≤ 2 * r :=
  parabolicSetDiam_parabolicSphere_le_two_mul (0, 0) hr

end ChordsAndDiameter

end Papers.arxiv_2408_01864
