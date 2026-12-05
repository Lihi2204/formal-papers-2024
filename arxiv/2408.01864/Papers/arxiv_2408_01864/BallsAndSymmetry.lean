module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_01864.Defs

/-!
# Parabolic-Taxicab Balls, Spheres, Diagonal Slices, and Mirror Symmetry

This module formalizes closed parabolic-taxicab balls $\mathscr{B}_{\mathrm{pc}}(C, r)$ and
spheres $\partial\mathscr{B}_{\mathrm{pc}}(C, r)$, their finite enumerations, the four quadrants
$\mathcal{Q}_{\mathrm{I}}, \dots, \mathcal{Q}_{\mathrm{IV}}$, diagonal lines $\mathscr{L}(c)$,
frontier slices $\mathcal{F}(r, c)$ and first-coordinate projections $\mathcal{S}(r, c)$,
$\mathcal{S}_-(r, c)$, and the diagonal mirror symmetry $\sim$ from Cristian Cobeli, Aaditya
Raghavan, and Alexandru Zaharescu, *On the central ball in a translation invariant involutive
field* (`arXiv:2408.01864`, Sections 1, 2.1, and 2.2.4). All results are formalized in Lean with
standard axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».parabolicBall`,
  `Papers.«arxiv-2408.01864».parabolicSphere`,
  `Papers.«arxiv-2408.01864».parabolicBallFinset`,
  `Papers.«arxiv-2408.01864».parabolicSphereFinset`,
  `Papers.«arxiv-2408.01864».coe_parabolicBallFinset`,
  `Papers.«arxiv-2408.01864».coe_parabolicSphereFinset`,
  `Papers.«arxiv-2408.01864».finite_parabolicBall`,
  `Papers.«arxiv-2408.01864».finite_parabolicSphere`,
  `Papers.«arxiv-2408.01864».parabolicSphere_origin_one`,
  `Papers.«arxiv-2408.01864».parabolicSphere_origin_two`: closed balls, spheres, computable
  finset balls/spheres, and small-radius evaluations.
- `Papers.«arxiv-2408.01864».quadrantI`,
  `Papers.«arxiv-2408.01864».quadrantII`,
  `Papers.«arxiv-2408.01864».quadrantIII`,
  `Papers.«arxiv-2408.01864».quadrantIV`,
  `Papers.«arxiv-2408.01864».diagLine`,
  `Papers.«arxiv-2408.01864».frontierSlice`,
  `Papers.«arxiv-2408.01864».frontierProj`,
  `Papers.«arxiv-2408.01864».frontierProjNeg`,
  `Papers.«arxiv-2408.01864».frontierProjNonQI`,
  `Papers.«arxiv-2408.01864».frontierProjNeg_eq_frontierProjNonQI_of_abs_lt`,
  `Papers.«arxiv-2408.01864».ncard_frontierSlice_eq_ncard_frontierProj`: quadrants, diagonal
  lines, frontier slices, and first-coordinate projections.
- `Papers.«arxiv-2408.01864».mirrorOp`,
  `Papers.«arxiv-2408.01864».foldr_mirrorOp_swap`,
  `Papers.«arxiv-2408.01864».midpoint_coords_eq_of_foldr_mirrorOp_swap`,
  `Papers.«arxiv-2408.01864».midpoint_coords_eq_of_foldr_mirrorOp_diag`,
  `Papers.«arxiv-2408.01864».midpoint_coords_ne_at_same_off_diag_point`,
  `Papers.«arxiv-2408.01864».parabolicSwapIso`,
  `Papers.«arxiv-2408.01864».parabolicSetBall`,
  `Papers.«arxiv-2408.01864».swap_image_parabolicSetBall`,
  `Papers.«arxiv-2408.01864».mem_frontierProj_neg_iff`,
  `Papers.«arxiv-2408.01864».mem_frontierProjNonQI_neg_iff`: diagonal mirror conjugation,
  set-centered balls, and slice reflection equivalences.

## Source correspondence
- `arXiv:2408.01864`, Section 1 (balls $\mathscr{B}_{\mathrm{pc}}(C, r)$ and boundaries
  $\partial\mathscr{B}_{\mathrm{pc}}(C, r)$), Section 2.1 (quadrants
  $\mathcal{Q}_{\mathrm{I}}, \dots, \mathcal{Q}_{\mathrm{IV}}$, lines $\mathscr{L}(c)$, slices
  $\mathcal{F}(r, c)$, projections $\mathcal{S}(r, c)$ and $\mathcal{S}_-(r, c)$), and
  Section 2.2.4 (mirror operator $\sim$, symmetry of $\mathscr{B}_{\mathrm{pc}}(O, r)$, and
  symmetry of set-centered balls).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section BallsAndSlices

/-- The closed parabolic-taxicab ball $\mathscr{B}_{\mathrm{pc}}(c, r)$ of center $c$ and integer
radius $r$. -/
def parabolicBall (c : ℤ × ℤ) (r : ℤ) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | (parabolicTaxicabDist c x : ℤ) ≤ r}

/-- Definitional unfolding of `parabolicBall`. -/
lemma parabolicBall_def (c : ℤ × ℤ) (r : ℤ) :
    parabolicBall c r = {x : ℤ × ℤ | (parabolicTaxicabDist c x : ℤ) ≤ r} := rfl

@[simp, grind =]
lemma mem_parabolicBall_iff {c x : ℤ × ℤ} {r : ℤ} :
    x ∈ parabolicBall c r ↔ (parabolicTaxicabDist c x : ℤ) ≤ r := Iff.rfl

/-- The parabolic-taxicab sphere (boundary) $\partial\mathscr{B}_{\mathrm{pc}}(c, r)$ of center
$c$ and integer radius $r$. -/
def parabolicSphere (c : ℤ × ℤ) (r : ℤ) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | (parabolicTaxicabDist c x : ℤ) = r}

/-- Definitional unfolding of `parabolicSphere`. -/
lemma parabolicSphere_def (c : ℤ × ℤ) (r : ℤ) :
    parabolicSphere c r = {x : ℤ × ℤ | (parabolicTaxicabDist c x : ℤ) = r} := rfl

@[simp, grind =]
lemma mem_parabolicSphere_iff {c x : ℤ × ℤ} {r : ℤ} :
    x ∈ parabolicSphere c r ↔ (parabolicTaxicabDist c x : ℤ) = r := Iff.rfl

/-- Computable `Finset` enumeration of the closed parabolic-taxicab ball of center $c$ and natural
radius $r$, built recursively by expanding with `parabolicNeighbors`. -/
def parabolicBallFinset (c : ℤ × ℤ) : ℕ → Finset (ℤ × ℤ)
  | 0 => {c}
  | n + 1 =>
    let s := parabolicBallFinset c n
    s ∪ s.biUnion parabolicNeighbors

/-- Definitional unfolding of `parabolicBallFinset` at radius `0`. -/
@[simp, grind =]
lemma parabolicBallFinset_zero (c : ℤ × ℤ) :
    parabolicBallFinset c 0 = {c} := rfl

/-- Definitional unfolding of `parabolicBallFinset` at successor radius `n + 1`. -/
lemma parabolicBallFinset_succ (c : ℤ × ℤ) (n : ℕ) :
    parabolicBallFinset c (n + 1) =
      parabolicBallFinset c n ∪ (parabolicBallFinset c n).biUnion parabolicNeighbors := rfl

/-- Computable `Finset` enumeration of the parabolic-taxicab sphere of center $c$ and natural
radius $r$. -/
def parabolicSphereFinset (c : ℤ × ℤ) : ℕ → Finset (ℤ × ℤ)
  | 0 => {c}
  | n + 1 => parabolicBallFinset c (n + 1) \ parabolicBallFinset c n

/-- Definitional unfolding of `parabolicSphereFinset` at radius `0`. -/
@[simp, grind =]
lemma parabolicSphereFinset_zero (c : ℤ × ℤ) :
    parabolicSphereFinset c 0 = {c} := rfl

/-- Definitional unfolding of `parabolicSphereFinset` at successor radius `n + 1`. -/
lemma parabolicSphereFinset_succ (c : ℤ × ℤ) (n : ℕ) :
    parabolicSphereFinset c (n + 1) =
      parabolicBallFinset c (n + 1) \ parabolicBallFinset c n := rfl

/-- Every point at parabolic-taxicab distance $n + 1$ from $c$ is adjacent to a point at distance
$n$ from $c$. -/
private lemma exists_dist_eq_of_dist_eq_succ {c q : ℤ × ℤ} {n : ℕ}
    (hq : parabolicTaxicabDist c q = n + 1) :
    ∃ p : ℤ × ℤ, parabolicTaxicabDist c p = n ∧ parabolicTaxicabGraph.Adj p q := by
  rw [parabolicTaxicabDist_eq_graph_dist] at hq
  obtain ⟨w, hw⟩ := (connected_parabolicTaxicabGraph c q).exists_walk_length_eq_dist
  rw [hq] at hw
  have hrev_len : w.reverse.length = n + 1 := by
    simpa [SimpleGraph.Walk.length_reverse] using hw
  cases hrev : w.reverse with
  | nil =>
    rw [hrev] at hrev_len
    simp at hrev_len
  | @cons _ p _ hadj rest =>
    rw [hrev] at hrev_len
    simp only [SimpleGraph.Walk.length_cons] at hrev_len
    have hlen : rest.length = n := by omega
    have hle : parabolicTaxicabDist c p ≤ n := by
      rw [parabolicTaxicabDist_eq_graph_dist, ← hlen]
      simpa [SimpleGraph.Walk.length_reverse] using SimpleGraph.dist_le rest.reverse
    have hadj' : parabolicTaxicabGraph.Adj p q := hadj.symm
    have htri : parabolicTaxicabDist c q ≤ parabolicTaxicabDist c p + 1 := by
      have h1 : parabolicTaxicabDist p q = 1 := parabolicTaxicabDist_eq_one_iff_adj.mpr hadj'
      simpa [h1] using parabolicTaxicabDist_triangle c p q
    rw [parabolicTaxicabDist_eq_graph_dist, hq] at htri
    exact ⟨p, by omega, hadj'⟩

/-- The `Finset` ball `parabolicBallFinset c r` coerces to the set `parabolicBall c r`. -/
theorem coe_parabolicBallFinset (c : ℤ × ℤ) (r : ℕ) :
    (parabolicBallFinset c r : Set (ℤ × ℤ)) = parabolicBall c r := by
  induction r with
  | zero =>
    ext x
    simp only [parabolicBallFinset_zero, Finset.coe_singleton, Set.mem_singleton_iff,
      CharP.cast_eq_zero, mem_parabolicBall_iff, Int.natCast_nonpos_iff,
      parabolicTaxicabDist_eq_zero_iff]
    exact eq_comm
  | succ n ih =>
    ext x
    simp only [parabolicBallFinset_succ, Finset.coe_union, Finset.coe_biUnion, Set.mem_union,
      Set.mem_iUnion, Finset.mem_coe, mem_parabolicNeighbors_iff, mem_parabolicBall_iff]
    have ih_mem : ∀ y, y ∈ parabolicBallFinset c n ↔ (parabolicTaxicabDist c y : ℤ) ≤ n := by
      intro y
      have h := Set.ext_iff.mp ih y
      simpa using h
    simp only [ih_mem]
    constructor
    · rintro (hx | ⟨y, hy, hadj⟩)
      · exact le_trans hx (by omega)
      · have htri : parabolicTaxicabDist c x ≤ parabolicTaxicabDist c y + 1 := by
          have h1 : parabolicTaxicabDist y x = 1 := parabolicTaxicabDist_eq_one_iff_adj.mpr hadj
          simpa [h1] using parabolicTaxicabDist_triangle c y x
        omega
    · intro hx
      by_cases hle : (parabolicTaxicabDist c x : ℤ) ≤ n
      · exact Or.inl hle
      · right
        have heq : parabolicTaxicabDist c x = n + 1 := by omega
        obtain ⟨p, hp, hadj⟩ := exists_dist_eq_of_dist_eq_succ heq
        exact ⟨p, by omega, hadj⟩

/-- The `Finset` sphere `parabolicSphereFinset c r` coerces to the set `parabolicSphere c r`. -/
theorem coe_parabolicSphereFinset (c : ℤ × ℤ) (r : ℕ) :
    (parabolicSphereFinset c r : Set (ℤ × ℤ)) = parabolicSphere c r := by
  cases r with
  | zero =>
    ext x
    simp only [parabolicSphereFinset_zero, Finset.coe_singleton, Set.mem_singleton_iff,
      CharP.cast_eq_zero, mem_parabolicSphere_iff, Int.natCast_eq_zero,
      parabolicTaxicabDist_eq_zero_iff]
    exact eq_comm
  | succ n =>
    ext x
    rw [parabolicSphereFinset_succ, Finset.coe_sdiff, coe_parabolicBallFinset,
      coe_parabolicBallFinset]
    simp only [Set.mem_sdiff, mem_parabolicBall_iff, mem_parabolicSphere_iff, Nat.cast_add,
      Nat.cast_one]
    omega

/-- Every closed parabolic-taxicab ball is finite. -/
theorem finite_parabolicBall (c : ℤ × ℤ) (r : ℤ) : (parabolicBall c r).Finite := by
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    rw [← coe_parabolicBallFinset]
    exact (parabolicBallFinset c r).finite_toSet
  · have hemp : parabolicBall c r = ∅ := by
      ext x
      simp only [mem_parabolicBall_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hemp]
    exact Set.finite_empty

/-- Every parabolic-taxicab sphere is finite. -/
theorem finite_parabolicSphere (c : ℤ × ℤ) (r : ℤ) : (parabolicSphere c r).Finite := by
  refine (finite_parabolicBall c r).subset ?_
  intro x hx
  simp only [mem_parabolicSphere_iff] at hx
  simp [hx]

/-- The parabolic-taxicab sphere of negative radius is empty. -/
lemma parabolicSphere_of_neg {c : ℤ × ℤ} {r : ℤ} (hr : r < 0) :
    parabolicSphere c r = ∅ := by
  ext x
  simp only [mem_parabolicSphere_iff, Set.mem_empty_iff_false, iff_false]
  omega

/-- The closed parabolic-taxicab ball of negative radius is empty. -/
lemma parabolicBall_of_neg {c : ℤ × ℤ} {r : ℤ} (hr : r < 0) :
    parabolicBall c r = ∅ := by
  ext x
  simp only [mem_parabolicBall_iff, Set.mem_empty_iff_false, iff_false]
  omega

@[simp, grind =]
lemma parabolicSphere_zero (c : ℤ × ℤ) : parabolicSphere c 0 = {c} := by
  ext x
  simp only [mem_parabolicSphere_iff, Int.natCast_eq_zero, parabolicTaxicabDist_eq_zero_iff,
    Set.mem_singleton_iff]
  exact eq_comm

@[simp, grind =]
lemma parabolicBall_zero (c : ℤ × ℤ) : parabolicBall c 0 = {c} := by
  ext x
  simp only [mem_parabolicBall_iff, Int.natCast_nonpos_iff, parabolicTaxicabDist_eq_zero_iff,
    Set.mem_singleton_iff]
  exact eq_comm

/-- The parabolic-taxicab sphere of radius $1$ centered at the origin consists of the four axial
neighbors of $(0, 0)$. -/
theorem parabolicSphere_origin_one :
    parabolicSphere (0, 0) 1 = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, ← coe_parabolicSphereFinset]
  have hfin : parabolicSphereFinset (0, 0) 1 = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
    decide
  rw [hfin]
  simp

/-- The parabolic-taxicab sphere of radius $2$ centered at the origin consists of $10$ explicit
lattice points. -/
theorem parabolicSphere_origin_two :
    parabolicSphere (0, 0) 2 =
      {(2, 0), (-2, 0), (0, 2), (0, -2), (1, 1), (-1, 1), (1, -1), (-1, -1), (1, 3), (3, 1)} := by
  have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  rw [h2, ← coe_parabolicSphereFinset]
  have hfin :
      parabolicSphereFinset (0, 0) 2 =
        {(2, 0), (-2, 0), (0, 2), (0, -2), (1, 1), (-1, 1), (1, -1), (-1, -1), (1, 3), (3, 1)} := by
    decide
  rw [hfin]
  simp

/-- Any neighbor of a point on the sphere of radius $r \ge 0$ that does not lie on the sphere of
radius $r - 1$ lies on the sphere of radius $r + 1$. -/
lemma mem_parabolicSphere_add_one_of_adj {c p q : ℤ × ℤ} {r : ℤ} (hr : 0 ≤ r)
    (hp : p ∈ parabolicSphere c r) (hadj : parabolicTaxicabGraph.Adj p q)
    (hnot : q ∉ parabolicSphere c (r - 1)) :
    q ∈ parabolicSphere c (r + 1) := by
  lift r to ℕ using hr
  simp only [mem_parabolicSphere_iff] at hp hnot ⊢
  rcases parabolicTaxicabDist_adj_dichotomy c hadj with h | h <;> omega

/-- Every point on the sphere of radius $r + 1$ ($r \ge 0$) is adjacent to at least one point on
the sphere of radius $r$. -/
lemma exists_mem_parabolicSphere_adj_of_mem_add_one {c q : ℤ × ℤ} {r : ℤ} (hr : 0 ≤ r)
    (hq : q ∈ parabolicSphere c (r + 1)) :
    ∃ p ∈ parabolicSphere c r, parabolicTaxicabGraph.Adj p q := by
  lift r to ℕ using hr
  simp only [mem_parabolicSphere_iff] at hq
  have hq' : parabolicTaxicabDist c q = r + 1 := by omega
  obtain ⟨p, hp, hadj⟩ := exists_dist_eq_of_dist_eq_succ hq'
  exact ⟨p, by simp [hp], hadj⟩

/-- The first quadrant $\mathcal{Q}_{\mathrm{I}} = \{(x, y) \in \mathbb{Z}^2 : x \ge 0,\ y \ge 0\}$.
-/
def quadrantI : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- Definitional unfolding of `quadrantI`. -/
lemma quadrantI_def : quadrantI = {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2} := rfl

@[simp, grind =]
lemma mem_quadrantI_iff {p : ℤ × ℤ} : p ∈ quadrantI ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- The second quadrant
$\mathcal{Q}_{\mathrm{II}} = \{(x, y) \in \mathbb{Z}^2 : x \le 0,\ y \ge 0\}$. -/
def quadrantII : Set (ℤ × ℤ) :=
  {p | p.1 ≤ 0 ∧ 0 ≤ p.2}

/-- Definitional unfolding of `quadrantII`. -/
lemma quadrantII_def : quadrantII = {p : ℤ × ℤ | p.1 ≤ 0 ∧ 0 ≤ p.2} := rfl

@[simp, grind =]
lemma mem_quadrantII_iff {p : ℤ × ℤ} : p ∈ quadrantII ↔ p.1 ≤ 0 ∧ 0 ≤ p.2 := Iff.rfl

/-- The third quadrant
$\mathcal{Q}_{\mathrm{III}} = \{(x, y) \in \mathbb{Z}^2 : x \le 0,\ y \le 0\}$. -/
def quadrantIII : Set (ℤ × ℤ) :=
  {p | p.1 ≤ 0 ∧ p.2 ≤ 0}

/-- Definitional unfolding of `quadrantIII`. -/
lemma quadrantIII_def : quadrantIII = {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 ≤ 0} := rfl

@[simp, grind =]
lemma mem_quadrantIII_iff {p : ℤ × ℤ} : p ∈ quadrantIII ↔ p.1 ≤ 0 ∧ p.2 ≤ 0 := Iff.rfl

/-- The fourth quadrant
$\mathcal{Q}_{\mathrm{IV}} = \{(x, y) \in \mathbb{Z}^2 : x \ge 0,\ y \le 0\}$. -/
def quadrantIV : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.1 ∧ p.2 ≤ 0}

/-- Definitional unfolding of `quadrantIV`. -/
lemma quadrantIV_def : quadrantIV = {p : ℤ × ℤ | 0 ≤ p.1 ∧ p.2 ≤ 0} := rfl

@[simp, grind =]
lemma mem_quadrantIV_iff {p : ℤ × ℤ} : p ∈ quadrantIV ↔ 0 ≤ p.1 ∧ p.2 ≤ 0 := Iff.rfl

/-- The diagonal line $\mathscr{L}(c) = \{(x, y) \in \mathbb{Z}^2 : y = x + c\}$. -/
def diagLine (c : ℤ) : Set (ℤ × ℤ) :=
  {p | p.2 = p.1 + c}

/-- Definitional unfolding of `diagLine`. -/
lemma diagLine_def (c : ℤ) : diagLine c = {p : ℤ × ℤ | p.2 = p.1 + c} := rfl

@[simp, grind =]
lemma mem_diagLine_iff {c : ℤ} {p : ℤ × ℤ} : p ∈ diagLine c ↔ p.2 = p.1 + c := Iff.rfl

/-- The frontier slice $\mathcal{F}(r, c) = \partial\mathscr{B}_{\mathrm{pc}}(O, r) \cap
\mathscr{L}(c)$ of the central sphere of radius $r$ along the line $y = x + c$. -/
def frontierSlice (r c : ℤ) : Set (ℤ × ℤ) :=
  parabolicSphere (0, 0) r ∩ diagLine c

/-- Definitional unfolding of `frontierSlice`. -/
lemma frontierSlice_def (r c : ℤ) :
    frontierSlice r c = parabolicSphere (0, 0) r ∩ diagLine c := rfl

@[simp, grind =]
lemma mem_frontierSlice_iff {r c : ℤ} {p : ℤ × ℤ} :
    p ∈ frontierSlice r c ↔ (parabolicTaxicabDist (0, 0) p : ℤ) = r ∧ p.2 = p.1 + c := Iff.rfl

/-- The first-coordinate projection $\mathcal{S}(r, c)$ of the frontier slice $\mathcal{F}(r, c)$
onto the $x$-axis, defined as $\{x \in \mathbb{Z} : (x, x + c) \in \mathcal{F}(r, c)\}$. -/
def frontierProj (r c : ℤ) : Set ℤ :=
  {x : ℤ | (x, x + c) ∈ frontierSlice r c}

/-- Definitional unfolding of `frontierProj`. -/
lemma frontierProj_def (r c : ℤ) :
    frontierProj r c = {x : ℤ | (x, x + c) ∈ frontierSlice r c} := rfl

@[simp, grind =]
lemma mem_frontierProj_iff {r c x : ℤ} :
    x ∈ frontierProj r c ↔ (parabolicTaxicabDist (0, 0) (x, x + c) : ℤ) = r := by
  simp [frontierProj_def]

/-- The strictly negative part $\mathcal{S}_-(r, c) = \mathcal{S}(r, c) \cap \mathbb{Z}_{< 0}$ of
the frontier projection. -/
def frontierProjNeg (r c : ℤ) : Set ℤ :=
  frontierProj r c ∩ {x : ℤ | x < 0}

/-- Definitional unfolding of `frontierProjNeg`. -/
lemma frontierProjNeg_def (r c : ℤ) :
    frontierProjNeg r c = frontierProj r c ∩ {x : ℤ | x < 0} := rfl

@[simp, grind =]
lemma mem_frontierProjNeg_iff {r c x : ℤ} :
    x ∈ frontierProjNeg r c ↔ x ∈ frontierProj r c ∧ x < 0 := Iff.rfl

/-- The first-coordinate projection of the part of the frontier slice outside the first quadrant:
$\{x \in \mathbb{Z} : (x, x + c) \in \mathcal{F}(r, c) \setminus \mathcal{Q}_{\mathrm{I}}\}$. -/
def frontierProjNonQI (r c : ℤ) : Set ℤ :=
  {x : ℤ | (x, x + c) ∈ frontierSlice r c \ quadrantI}

/-- Definitional unfolding of `frontierProjNonQI`. -/
lemma frontierProjNonQI_def (r c : ℤ) :
    frontierProjNonQI r c = {x : ℤ | (x, x + c) ∈ frontierSlice r c \ quadrantI} := rfl

@[simp, grind =]
lemma mem_frontierProjNonQI_iff {r c x : ℤ} :
    x ∈ frontierProjNonQI r c ↔ x ∈ frontierProj r c ∧ (x < 0 ∨ x + c < 0) := by
  simp only [frontierProjNonQI_def, Set.mem_ofPred_eq, Set.mem_sdiff, mem_frontierSlice_iff,
    mem_quadrantI_iff, mem_frontierProj_iff, and_true, not_and_or, not_le]

/-- The set `frontierProjNeg r c` equals `frontierProj r c \ {x : ℤ | 0 ≤ x}`. -/
lemma frontierProjNeg_eq_sdiff (r c : ℤ) :
    frontierProjNeg r c = frontierProj r c \ {x : ℤ | 0 ≤ x} := by
  ext x
  simp only [mem_frontierProjNeg_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]

/-- Whenever $|c| < r$, every point $(x, x + c) \in \mathcal{F}(r, c)$ outside the first quadrant
must satisfy $x < 0$, so `frontierProjNeg r c = frontierProjNonQI r c`. -/
theorem frontierProjNeg_eq_frontierProjNonQI_of_abs_lt {r c : ℤ} (hc : |c| < r) :
    frontierProjNeg r c = frontierProjNonQI r c := by
  ext x
  simp only [mem_frontierProjNeg_iff, mem_frontierProjNonQI_iff]
  constructor
  · rintro ⟨hx, hlt⟩
    exact ⟨hx, Or.inl hlt⟩
  · rintro ⟨hx, hlt | hlt⟩
    · exact ⟨hx, hlt⟩
    · refine ⟨hx, ?_⟩
      by_contra hge
      push Not at hge
      have hdist : (parabolicTaxicabDist (0, 0) (x, x + c) : ℤ) = r :=
        mem_frontierProj_iff.mp hx
      have hle := parabolicTaxicabDist_origin_le x (x + c)
      rw [hdist] at hle
      have habs : |x| + |x + c| = -c := by
        rw [abs_of_nonneg hge, abs_of_neg hlt]
        ring
      rw [habs] at hle
      have hnegc : -c ≤ |c| := neg_le_abs c
      omega

/-- Every frontier slice `frontierSlice r c` is finite. -/
lemma finite_frontierSlice (r c : ℤ) : (frontierSlice r c).Finite :=
  (finite_parabolicSphere (0, 0) r).subset Set.inter_subset_left

/-- Every frontier projection `frontierProj r c` is finite. -/
lemma finite_frontierProj (r c : ℤ) : (frontierProj r c).Finite := by
  have hsub : frontierProj r c ⊆ Prod.fst '' frontierSlice r c := by
    intro x hx
    exact ⟨(x, x + c), hx, rfl⟩
  exact ((finite_frontierSlice r c).image Prod.fst).subset hsub

/-- Every negative frontier projection `frontierProjNeg r c` is finite. -/
lemma finite_frontierProjNeg (r c : ℤ) : (frontierProjNeg r c).Finite :=
  (finite_frontierProj r c).subset Set.inter_subset_left

/-- Every non-first-quadrant frontier projection `frontierProjNonQI r c` is finite. -/
lemma finite_frontierProjNonQI (r c : ℤ) : (frontierProjNonQI r c).Finite := by
  refine (finite_frontierProj r c).subset ?_
  intro x hx
  exact (mem_frontierProjNonQI_iff.mp hx).1

/-- The frontier slice `frontierSlice r c` has the same cardinality as its first-coordinate
projection `frontierProj r c`. -/
lemma ncard_frontierSlice_eq_ncard_frontierProj (r c : ℤ) :
    (frontierSlice r c).ncard = (frontierProj r c).ncard := by
  have himg : (fun x : ℤ ↦ (x, x + c)) '' frontierProj r c = frontierSlice r c := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, mem_frontierProj_iff, mem_frontierSlice_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨x', hx', rfl, rfl⟩
      exact ⟨hx', rfl⟩
    · rintro ⟨hdist, rfl⟩
      exact ⟨x, hdist, rfl, rfl⟩
  have hinj : Function.Injective (fun x : ℤ ↦ (x, x + c)) := by
    intro x₁ x₂ h
    exact (Prod.mk.inj h).1
  rw [← himg, Set.ncard_image_of_injective _ hinj]

end BallsAndSlices

section DiagonalSymmetry

/-- The diagonal mirror conjugation $\widetilde{f} = \mathrm{swap} \circ f \circ \mathrm{swap}$
acting on operators $f : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$. -/
def mirrorOp (f : ℤ × ℤ → ℤ × ℤ) : ℤ × ℤ → ℤ × ℤ :=
  Prod.swap ∘ f ∘ Prod.swap

/-- Definitional unfolding of `mirrorOp`. -/
lemma mirrorOp_def (f : ℤ × ℤ → ℤ × ℤ) :
    mirrorOp f = Prod.swap ∘ f ∘ Prod.swap := rfl

@[simp, grind =]
lemma mirrorOp_apply (f : ℤ × ℤ → ℤ × ℤ) (p : ℤ × ℤ) :
    mirrorOp f p = (f p.swap).swap := rfl

@[simp]
lemma mirrorOp_mirrorOp (f : ℤ × ℤ → ℤ × ℤ) :
    mirrorOp (mirrorOp f) = f := by
  funext ⟨x, y⟩
  rfl

@[simp]
lemma mirrorOp_id : mirrorOp id = id := by
  funext ⟨x, y⟩
  rfl

@[simp]
lemma mirrorOp_parabolicLeft : mirrorOp parabolicLeft = parabolicRight := by
  funext ⟨x, y⟩
  simp only [mirrorOp_apply, Prod.swap_prod_mk, parabolicLeft_apply, parabolicRight_apply,
    Prod.mk.injEq, true_and]
  omega

@[simp]
lemma mirrorOp_parabolicRight : mirrorOp parabolicRight = parabolicLeft := by
  funext ⟨x, y⟩
  simp only [mirrorOp_apply, Prod.swap_prod_mk, parabolicRight_apply, parabolicLeft_apply,
    Prod.mk.injEq, and_true]
  omega

@[simp]
lemma mirrorOp_taxicabEast : mirrorOp taxicabEast = taxicabNorth := by
  funext ⟨x, y⟩
  rfl

@[simp]
lemma mirrorOp_taxicabNorth : mirrorOp taxicabNorth = taxicabEast := by
  funext ⟨x, y⟩
  rfl

@[simp]
lemma mirrorOp_taxicabWest : mirrorOp taxicabWest = taxicabSouth := by
  funext ⟨x, y⟩
  rfl

@[simp]
lemma mirrorOp_taxicabSouth : mirrorOp taxicabSouth = taxicabWest := by
  funext ⟨x, y⟩
  rfl

/-- Applying the mirrored operator list to `p.swap` yields the coordinate swap of applying the
original operator list to `p`. -/
theorem foldr_mirrorOp_swap (fs : List (ℤ × ℤ → ℤ × ℤ)) (p : ℤ × ℤ) :
    (fs.map mirrorOp).foldr Function.comp id p.swap = (fs.foldr Function.comp id p).swap := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply, ih, mirrorOp_apply,
      Prod.swap_swap]

/-- For any operator sequence $F_1, \dots, F_n$ and any lattice point $(a, b)$, the midpoint of
$F_1 \circ \dots \circ F_n(a, b)$ and
$\widetilde{F_1} \circ \dots \circ \widetilde{F_n}(b, a)$ lies on the diagonal $y = x$. -/
theorem midpoint_coords_eq_of_foldr_mirrorOp_swap (fs : List (ℤ × ℤ → ℤ × ℤ)) (a b : ℤ) :
    ((fs.foldr Function.comp id (a, b)).1 +
        ((fs.map mirrorOp).foldr Function.comp id (b, a)).1 : ℚ) / 2 =
      ((fs.foldr Function.comp id (a, b)).2 +
        ((fs.map mirrorOp).foldr Function.comp id (b, a)).2 : ℚ) / 2 := by
  have h := foldr_mirrorOp_swap fs (a, b)
  simp only [Prod.swap_prod_mk] at h
  rw [h, Prod.fst_swap, Prod.snd_swap, add_comm]

/-- Specialization of `midpoint_coords_eq_of_foldr_mirrorOp_swap` to a starting point $(a, a)$ on
the diagonal $y = x$. -/
theorem midpoint_coords_eq_of_foldr_mirrorOp_diag (fs : List (ℤ × ℤ → ℤ × ℤ)) (a : ℤ) :
    ((fs.foldr Function.comp id (a, a)).1 +
        ((fs.map mirrorOp).foldr Function.comp id (a, a)).1 : ℚ) / 2 =
      ((fs.foldr Function.comp id (a, a)).2 +
        ((fs.map mirrorOp).foldr Function.comp id (a, a)).2 : ℚ) / 2 :=
  midpoint_coords_eq_of_foldr_mirrorOp_swap fs a a

/-- Counterexample showing that evaluating both the original and mirrored operator compositions at
the same off-diagonal point $(1, 0)$ need not yield a midpoint on the diagonal $y = x$. -/
theorem midpoint_coords_ne_at_same_off_diag_point :
    taxicabEast ∈ parabolicOps ∪ taxicabOps ∧
      let p₁ := ([taxicabEast].foldr Function.comp id (1, 0))
      let p₂ := (([taxicabEast].map mirrorOp).foldr Function.comp id (1, 0))
      (p₁.1 + p₂.1 : ℚ) / 2 ≠ (p₁.2 + p₂.2 : ℚ) / 2 := by
  refine ⟨by simp, ?_⟩
  simp only [List.map_cons, List.map_nil, mirrorOp_taxicabEast, List.foldr_cons, List.foldr_nil,
    Function.comp_id, taxicabEast_apply, taxicabNorth_apply]
  norm_num

/-- Coordinate swap $(x, y) \mapsto (y, x)$ preserves adjacency in `parabolicTaxicabGraph`. -/
@[grind =]
lemma parabolicTaxicabGraph_adj_swap {p q : ℤ × ℤ} :
    parabolicTaxicabGraph.Adj p.swap q.swap ↔ parabolicTaxicabGraph.Adj p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [Prod.swap_prod_mk, parabolicTaxicabGraph_adj, parabolicLeft_apply,
    parabolicRight_apply, taxicabEast_apply, taxicabWest_apply, taxicabNorth_apply,
    taxicabSouth_apply, Prod.mk.injEq]
  omega

/-- Coordinate swap $(x, y) \mapsto (y, x)$ as a graph automorphism of `parabolicTaxicabGraph`. -/
def parabolicSwapIso : parabolicTaxicabGraph ≃g parabolicTaxicabGraph where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_rel_iff' := parabolicTaxicabGraph_adj_swap

/-- Definitional unfolding of `parabolicSwapIso`. -/
lemma parabolicSwapIso_def :
    parabolicSwapIso =
      { toEquiv := Equiv.prodComm ℤ ℤ
        map_rel_iff' := parabolicTaxicabGraph_adj_swap } := rfl

@[simp, grind =]
lemma parabolicSwapIso_apply (p : ℤ × ℤ) : parabolicSwapIso p = p.swap := rfl

@[simp, grind =]
lemma parabolicSwapIso_symm_apply (p : ℤ × ℤ) : parabolicSwapIso.symm p = p.swap := rfl

@[simp, grind =]
lemma parabolicTaxicabDist_swap (p q : ℤ × ℤ) :
    parabolicTaxicabDist p.swap q.swap = parabolicTaxicabDist p q := by
  rw [parabolicTaxicabDist_eq_graph_dist, parabolicTaxicabDist_eq_graph_dist]
  exact SimpleGraph.Iso.dist_eq parabolicSwapIso p q

/-- The closed ball centered at the origin is invariant under coordinate swap. -/
@[grind =]
lemma swap_mem_parabolicBall_origin_iff {p : ℤ × ℤ} {r : ℤ} :
    p.swap ∈ parabolicBall (0, 0) r ↔ p ∈ parabolicBall (0, 0) r := by
  have h0 : ((0 : ℤ), (0 : ℤ)).swap = (0, 0) := rfl
  simp only [mem_parabolicBall_iff]
  conv_lhs => rw [← h0]
  rw [parabolicTaxicabDist_swap]

/-- The sphere centered at the origin is invariant under coordinate swap. -/
@[grind =]
lemma swap_mem_parabolicSphere_origin_iff {p : ℤ × ℤ} {r : ℤ} :
    p.swap ∈ parabolicSphere (0, 0) r ↔ p ∈ parabolicSphere (0, 0) r := by
  have h0 : ((0 : ℤ), (0 : ℤ)).swap = (0, 0) := rfl
  simp only [mem_parabolicSphere_iff]
  conv_lhs => rw [← h0]
  rw [parabolicTaxicabDist_swap]

/-- The closed parabolic-taxicab ball of radius $r$ centered at a set $s \subseteq \mathbb{Z}^2$,
consisting of all lattice points within distance $r$ of at least one point in $s$. -/
def parabolicSetBall (s : Set (ℤ × ℤ)) (r : ℤ) : Set (ℤ × ℤ) :=
  {x | ∃ c ∈ s, (parabolicTaxicabDist c x : ℤ) ≤ r}

/-- Definitional unfolding of `parabolicSetBall`. -/
lemma parabolicSetBall_def (s : Set (ℤ × ℤ)) (r : ℤ) :
    parabolicSetBall s r = {x | ∃ c ∈ s, (parabolicTaxicabDist c x : ℤ) ≤ r} := rfl

@[simp, grind =]
lemma mem_parabolicSetBall_iff {s : Set (ℤ × ℤ)} {r : ℤ} {x : ℤ × ℤ} :
    x ∈ parabolicSetBall s r ↔ ∃ c ∈ s, (parabolicTaxicabDist c x : ℤ) ≤ r := Iff.rfl

/-- If a center set $s \subseteq \mathbb{Z}^2$ is symmetric across the diagonal $y = x$, then
every closed parabolic-taxicab ball centered at $s$ is also symmetric across $y = x$. -/
theorem swap_image_parabolicSetBall {s : Set (ℤ × ℤ)} (hs : Prod.swap '' s = s) (r : ℤ) :
    Prod.swap '' parabolicSetBall s r = parabolicSetBall s r := by
  ext x
  constructor
  · rintro ⟨y, ⟨c, hc, hdist⟩, rfl⟩
    refine ⟨c.swap, ?_, ?_⟩
    · rw [← hs]
      exact ⟨c, hc, rfl⟩
    · simpa [parabolicTaxicabDist_swap] using hdist
  · rintro ⟨c, hc, hdist⟩
    refine ⟨x.swap, ?_, Prod.swap_swap x⟩
    refine ⟨c.swap, ?_, ?_⟩
    · rw [← hs]
      exact ⟨c, hc, rfl⟩
    · simpa [parabolicTaxicabDist_swap] using hdist

/-- Reflecting across the diagonal $y = x$ maps `frontierSlice r c` to `frontierSlice r (-c)`. -/
lemma swap_mem_frontierSlice_iff {p : ℤ × ℤ} {r c : ℤ} :
    p.swap ∈ frontierSlice r (-c) ↔ p ∈ frontierSlice r c := by
  rcases p with ⟨x, y⟩
  have h0 : ((0 : ℤ), (0 : ℤ)).swap = (0, 0) := rfl
  simp only [Prod.swap_prod_mk, mem_frontierSlice_iff]
  have hdist : parabolicTaxicabDist (0, 0) (y, x) = parabolicTaxicabDist (0, 0) (x, y) := by
    simpa [h0] using parabolicTaxicabDist_swap (0, 0) (x, y)
  rw [hdist]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)

/-- Projection reflection identity: $x \in \mathcal{S}(r, -c)$ if and only if
$x - c \in \mathcal{S}(r, c)$. -/
lemma mem_frontierProj_neg_iff {x r c : ℤ} :
    x ∈ frontierProj r (-c) ↔ x - c ∈ frontierProj r c := by
  have h := swap_mem_frontierSlice_iff (p := (x - c, x)) (r := r) (c := c)
  simp only [Prod.swap_prod_mk, mem_frontierSlice_iff, mem_frontierProj_iff] at h ⊢
  have h1 : x + -c = x - c := by omega
  have h2 : x - c + c = x := by omega
  rw [h1, h2]
  constructor
  · intro hx
    exact (h.mp ⟨hx, h1.symm⟩).1
  · intro hx
    exact (h.mpr ⟨hx, h2.symm⟩).1

/-- Non-first-quadrant projection reflection identity:
$x \in \mathcal{S}_{\notin \mathcal{Q}_{\mathrm{I}}}(r, -c)$ iff
$x - c \in \mathcal{S}_{\notin \mathcal{Q}_{\mathrm{I}}}(r, c)$. -/
lemma mem_frontierProjNonQI_neg_iff {x r c : ℤ} :
    x ∈ frontierProjNonQI r (-c) ↔ x - c ∈ frontierProjNonQI r c := by
  simp only [mem_frontierProjNonQI_iff, mem_frontierProj_neg_iff]
  have h1 : x + -c = x - c := by omega
  have h2 : x - c + c = x := by omega
  rw [h1, h2, or_comm]

end DiagonalSymmetry

end Papers.arxiv_2408_01864
