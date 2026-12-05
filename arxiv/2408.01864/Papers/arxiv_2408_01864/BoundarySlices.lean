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
public import Papers.arxiv_2408_01864.BallsAndSymmetry

/-!
# Vanishing, Extreme Diagonal, and Nonnegative Frontier Slices

This module formalizes Sections 3 and 4 of Cristian Cobeli, Aaditya Raghavan, and Alexandru
Zaharescu, *On the central ball in a translation invariant involutive field*
(`arXiv:2408.01864`):
- Vanishing of frontier slices $\mathcal{F}(r, c)$ for $|c| > r$
  (`frontierSlice_eq_empty_of_abs_gt`) and for $|c| < r$ with $c \not\equiv r \pmod{2}$
  (`frontierSlice_eq_empty_of_not_modEq`), yielding Part I of the main characterization
  (`frontierProj_eq_empty_of_not_modEq_or_abs_gt`).
- Exact characterization of the extreme diagonal slices $\mathcal{F}(r, \pm r)$ outside and
  inside the first quadrant (`frontierSlice_diag_sdiff_quadrantI`,
  `frontierSlice_antiDiag_sdiff_quadrantI`, `sSup_frontierProj_diag`,
  `sSup_frontierProj_antiDiag`), establishing Part II(d) (`frontierProj_diag`,
  `frontierProj_antiDiag`).
- Exact closed-form interval description of the nonnegative frontier projections
  $\mathcal{S}(r, c) \cap \mathbb{Z}_{\ge 0}$ for $|c| < r$ and $c \equiv r \pmod{2}$
  (`frontierProj_inter_nonneg`), establishing Part II(a).

All results are formalized under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».abs_sub_coords_le_parabolicTaxicabDist`,
  `Papers.«arxiv-2408.01864».frontierSlice_eq_empty_of_abs_gt`,
  `Papers.«arxiv-2408.01864».frontierSlice_eq_empty_of_not_modEq`,
  `Papers.«arxiv-2408.01864».frontierProj_eq_empty_of_not_modEq_or_abs_gt`: strip bound, parity
  vanishing, and Part I of Theorem 1.
- `Papers.«arxiv-2408.01864».frontierProjNonQI_diag`,
  `Papers.«arxiv-2408.01864».frontierProjNonQI_antiDiag`,
  `Papers.«arxiv-2408.01864».frontierSlice_diag_sdiff_quadrantI`,
  `Papers.«arxiv-2408.01864».frontierSlice_antiDiag_sdiff_quadrantI`,
  `Papers.«arxiv-2408.01864».sSup_frontierProj_diag`,
  `Papers.«arxiv-2408.01864».sSup_frontierProj_antiDiag`,
  `Papers.«arxiv-2408.01864».frontierProj_diag`,
  `Papers.«arxiv-2408.01864».frontierProj_antiDiag`: extreme diagonal slices and Part II(d).
- `Papers.«arxiv-2408.01864».frontierProj_inter_nonneg_of_nonneg`,
  `Papers.«arxiv-2408.01864».frontierProj_inter_nonneg_of_neg`,
  `Papers.«arxiv-2408.01864».frontierProj_inter_nonneg`: nonnegative slice projections and
  Part II(a).

## Source correspondence
- `arXiv:2408.01864`, Section 3 (`\label{lemma1}`, `\label{lemma2}`, `\label{Theorem0:I}`,
  `\label{lemma3}`, `\label{lemma4}`, `\label{Theorem0:IId}`) and Section 4 (`\label{Theorem0:IIa}`,
  `\label{eqChar0}`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section VanishingAndPartI

private lemma abs_add_one_le (z : ℤ) : |z + 1| ≤ |z| + 1 := by
  simpa using abs_add_le z 1

private lemma abs_sub_one_le (z : ℤ) : |z - 1| ≤ |z| + 1 := by
  simpa using abs_sub_le z 0 1

private lemma abs_sub_coords_step {u v : ℤ × ℤ} (h : parabolicTaxicabGraph.Adj u v) :
    |v.2 - v.1| ≤ |u.2 - u.1| + 1 := by
  rw [parabolicTaxicabGraph_adj] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : (parabolicLeft u).2 - (parabolicLeft u).1 = -(u.2 - u.1) - 1 := by
      simp only [parabolicLeft_fst, parabolicLeft_snd]
      ring
    rw [heq]
    have h1 := abs_sub_one_le (-(u.2 - u.1))
    rwa [abs_neg] at h1
  · have heq : (parabolicRight u).2 - (parabolicRight u).1 = -(u.2 - u.1) + 1 := by
      simp only [parabolicRight_fst, parabolicRight_snd]
      ring
    rw [heq]
    have h1 := abs_add_one_le (-(u.2 - u.1))
    rwa [abs_neg] at h1
  · have heq : (taxicabEast u).2 - (taxicabEast u).1 = (u.2 - u.1) - 1 := by
      simp only [taxicabEast_fst, taxicabEast_snd]
      ring
    rw [heq]
    exact abs_sub_one_le (u.2 - u.1)
  · have heq : (taxicabWest u).2 - (taxicabWest u).1 = (u.2 - u.1) + 1 := by
      simp only [taxicabWest_fst, taxicabWest_snd]
      ring
    rw [heq]
    exact abs_add_one_le (u.2 - u.1)
  · have heq : (taxicabNorth u).2 - (taxicabNorth u).1 = (u.2 - u.1) + 1 := by
      simp only [taxicabNorth_fst, taxicabNorth_snd]
      ring
    rw [heq]
    exact abs_add_one_le (u.2 - u.1)
  · have heq : (taxicabSouth u).2 - (taxicabSouth u).1 = (u.2 - u.1) - 1 := by
      simp only [taxicabSouth_fst, taxicabSouth_snd]
      ring
    rw [heq]
    exact abs_sub_one_le (u.2 - u.1)

private lemma abs_sub_coords_le_walk_length {u v : ℤ × ℤ}
    (w : parabolicTaxicabGraph.Walk u v) :
    |v.2 - v.1| ≤ |u.2 - u.1| + (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have hstep := abs_sub_coords_step hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- Every lattice point $(x, y) \in \mathbb{Z}^2$ satisfies
$|y - x| \le d_{\mathrm{pc}}(O, (x, y))$. -/
theorem abs_sub_coords_le_parabolicTaxicabDist (p : ℤ × ℤ) :
    |p.2 - p.1| ≤ (parabolicTaxicabDist (0, 0) p : ℤ) := by
  rw [parabolicTaxicabDist_eq_graph_dist]
  obtain ⟨w, hw⟩ := (connected_parabolicTaxicabGraph (0, 0) p).exists_walk_length_eq_dist
  have h := abs_sub_coords_le_walk_length w
  have hw' : (w.length : ℤ) = (parabolicTaxicabGraph.dist (0, 0) p : ℤ) := by exact_mod_cast hw
  rw [hw'] at h
  simp only [sub_zero, abs_zero, zero_add] at h
  exact h

/-- For every integer $r \ge 0$, if $|c| > r$ then $\mathcal{F}(r, c) = \emptyset$. -/
theorem frontierSlice_eq_empty_of_abs_gt {r c : ℤ} (hr : 0 ≤ r) (hc : r < |c|) :
    frontierSlice r c = ∅ := by
  have hc_pos : 0 < |c| := lt_of_le_of_lt hr hc
  ext ⟨x, y⟩
  simp only [mem_frontierSlice_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hdist, rfl⟩
  have habs := abs_sub_coords_le_parabolicTaxicabDist (x, x + c)
  have hsub : x + c - x = c := by ring
  rw [hdist, hsub] at habs
  omega

/-- For every integer $r \ge 0$, if $|c| > r$ then $\mathcal{S}(r, c) = \emptyset$. -/
lemma frontierProj_eq_empty_of_abs_gt {r c : ℤ} (hr : 0 ≤ r) (hc : r < |c|) :
    frontierProj r c = ∅ := by
  ext x
  simp only [frontierProj_def, Set.mem_ofPred_eq, frontierSlice_eq_empty_of_abs_gt hr hc,
    Set.mem_empty_iff_false]

/-- For every integer $r \ge 0$, if $|c| < r$ and $c \not\equiv r \pmod{2}$, then
$\mathcal{F}(r, c) = \emptyset$. -/
theorem frontierSlice_eq_empty_of_not_modEq {r c : ℤ} (hr : 0 ≤ r) (hc : |c| < r)
    (hpar : ¬ (c ≡ r [ZMOD 2])) : frontierSlice r c = ∅ := by
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg c) hc
  lift r to ℕ using hr
  ext ⟨x, y⟩
  simp only [mem_frontierSlice_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hdist, rfl⟩
  have hmod := parabolicTaxicabDist_modEq_coord_sum (0, 0) (x, x + c)
  rw [hdist, Int.modEq_iff_dvd] at hmod
  simp only at hmod
  apply hpar
  rw [Int.modEq_iff_dvd]
  rcases hmod with ⟨k, hk⟩
  refine ⟨k + x + (r : ℤ), ?_⟩
  ring_nf at hk
  ring_nf
  linarith [hr_pos]

/-- For every integer $r \ge 0$, if $|c| < r$ and $c \not\equiv r \pmod{2}$, then
$\mathcal{S}(r, c) = \emptyset$. -/
lemma frontierProj_eq_empty_of_not_modEq {r c : ℤ} (hr : 0 ≤ r) (hc : |c| < r)
    (hpar : ¬ (c ≡ r [ZMOD 2])) : frontierProj r c = ∅ := by
  ext x
  simp only [frontierProj_def, Set.mem_ofPred_eq, frontierSlice_eq_empty_of_not_modEq hr hc hpar,
    Set.mem_empty_iff_false]

/-- Part I: For every integer $r \ge 0$, if $c \not\equiv r \pmod{2}$ or $|c| > r$, then
$\mathcal{S}(r, c) = \emptyset$. -/
theorem frontierProj_eq_empty_of_not_modEq_or_abs_gt {r c : ℤ} (hr : 0 ≤ r)
    (h : ¬ (c ≡ r [ZMOD 2]) ∨ r < |c|) : frontierProj r c = ∅ := by
  rcases h with hpar | hgt
  · by_cases habs : r < |c|
    · exact frontierProj_eq_empty_of_abs_gt hr habs
    · by_cases heq : |c| = r
      · exfalso
        apply hpar
        rw [Int.modEq_iff_dvd]
        rcases abs_cases c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · rw [hc1] at heq
          exact ⟨0, by omega⟩
        · rw [hc1] at heq
          refine ⟨-c, ?_⟩
          calc r - c = (-c) - c := by rw [← heq]
            _ = 2 * (-c) := by ring
      · exact frontierProj_eq_empty_of_not_modEq hr (by omega) hpar
  · exact frontierProj_eq_empty_of_abs_gt hr hgt

/-- Predecessor case analysis for `x ∈ frontierProj (r + 1) c` ($r \ge 0$): one of the six
neighbors of $(x, x + c)$ under $L', L'', M', M'', M''', M^{\mathrm{iv}}$ lies on the sphere of
radius $r$. -/
lemma mem_frontierProj_add_one_cases {r c x : ℤ} (hr : 0 ≤ r)
    (hx : x ∈ frontierProj (r + 1) c) :
    x + 2 * c + 1 ∈ frontierProj r (-(c + 1)) ∨
      x ∈ frontierProj r (-(c - 1)) ∨
      x - 1 ∈ frontierProj r (c + 1) ∨
      x + 1 ∈ frontierProj r (c - 1) ∨
      x ∈ frontierProj r (c - 1) ∨
      x ∈ frontierProj r (c + 1) := by
  rw [mem_frontierProj_iff] at hx
  obtain ⟨p, hp, hadj⟩ := exists_mem_parabolicSphere_adj_of_mem_add_one hr hx
  rw [mem_parabolicSphere_iff] at hp
  rw [parabolicTaxicabGraph_adj] at hadj
  rcases hadj with h | h | h | h | h | h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [parabolicLeft_fst, parabolicLeft_snd] at h1 h2
    have hp_eq : p = (x + 2 * c + 1, x + 2 * c + 1 + -(c + 1)) := Prod.ext (by omega) (by omega)
    rw [hp_eq] at hp
    exact Or.inl (mem_frontierProj_iff.mpr hp)
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [parabolicRight_fst, parabolicRight_snd] at h1 h2
    have hp_eq : p = (x, x + -(c - 1)) := Prod.ext (by omega) (by omega)
    rw [hp_eq] at hp
    exact Or.inr (Or.inl (mem_frontierProj_iff.mpr hp))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [taxicabEast_fst, taxicabEast_snd] at h1 h2
    have hp_eq : p = (x - 1, x - 1 + (c + 1)) := Prod.ext (by omega) (by omega)
    rw [hp_eq] at hp
    exact Or.inr (Or.inr (Or.inl (mem_frontierProj_iff.mpr hp)))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [taxicabWest_fst, taxicabWest_snd] at h1 h2
    have hp_eq : p = (x + 1, x + 1 + (c - 1)) := Prod.ext (by omega) (by omega)
    rw [hp_eq] at hp
    exact Or.inr (Or.inr (Or.inr (Or.inl (mem_frontierProj_iff.mpr hp))))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [taxicabNorth_fst, taxicabNorth_snd] at h1 h2
    have hp_eq : p = (x, x + (c - 1)) := Prod.ext (by omega) (by omega)
    rw [hp_eq] at hp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_frontierProj_iff.mpr hp)))))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [taxicabSouth_fst, taxicabSouth_snd] at h1 h2
    have hp_eq : p = (x, x + (c + 1)) := Prod.ext (by omega) (by omega)
    rw [hp_eq] at hp
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_frontierProj_iff.mpr hp)))))

end VanishingAndPartI

section ExtremeDiagonalsAndPartIId

private lemma mem_frontierProj_diag_zero {r : ℤ} (hr : 0 ≤ r) : 0 ∈ frontierProj r r := by
  rw [mem_frontierProj_iff, zero_add]
  apply le_antisymm
  · have hle := parabolicTaxicabDist_origin_le 0 r
    simp only [abs_zero, zero_add, abs_of_nonneg hr] at hle
    exact hle
  · have habs := abs_sub_coords_le_parabolicTaxicabDist (0, r)
    simp only [sub_zero, abs_of_nonneg hr] at habs
    exact habs

/-- First-coordinate projection of $\mathcal{F}(r, r) \setminus \mathcal{Q}_{\mathrm{I}}$:
$\mathcal{S}_{\notin \mathcal{Q}_{\mathrm{I}}}(r, r) = [-r, -1] \cap \mathbb{Z}$ for $r \ge 0$.
-/
theorem frontierProjNonQI_diag {r : ℤ} (hr : 0 ≤ r) :
    frontierProjNonQI r r = Set.Icc (-r) (-1) := by
  lift r to ℕ using hr
  induction r with
  | zero =>
    ext x
    simp only [CharP.cast_eq_zero, mem_frontierProjNonQI_iff, mem_frontierProj_iff, add_zero,
      Int.natCast_eq_zero, parabolicTaxicabDist_eq_zero_iff, Prod.mk.injEq, and_self,
      Set.mem_Icc, neg_zero]
    omega
  | succ n ih =>
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    ext a
    simp only [Nat.cast_add, Nat.cast_one, Set.mem_Icc]
    constructor
    · intro ha
      rw [mem_frontierProjNonQI_iff] at ha
      rcases ha with ⟨hx, hnonQI⟩
      have halt : a < 0 := by omega
      refine ⟨?_, by omega⟩
      by_contra hlt
      push Not at hlt
      rcases mem_frontierProj_add_one_cases hn hx with h | h | h | h | h | h
      · have hemp := frontierProj_eq_empty_of_abs_gt hn (c := -((n : ℤ) + 1 + 1)) (by
          rw [abs_of_neg (by omega)]; omega)
        rw [hemp] at h; exact h
      · have hsub : -((n : ℤ) + 1 - 1) = -(n : ℤ) := by ring
        rw [hsub] at h
        have hmem : a ∈ frontierProjNonQI (n : ℤ) (-(n : ℤ)) :=
          mem_frontierProjNonQI_iff.mpr ⟨h, Or.inl halt⟩
        have hmem' := mem_frontierProjNonQI_neg_iff.mp hmem
        rw [ih, Set.mem_Icc] at hmem'
        omega
      · have hemp := frontierProj_eq_empty_of_abs_gt hn (c := (n : ℤ) + 1 + 1) (by
          rw [abs_of_pos (by omega)]; omega)
        rw [hemp] at h; exact h
      · have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
        rw [hsub] at h
        have hmem : a + 1 ∈ frontierProjNonQI (n : ℤ) (n : ℤ) :=
          mem_frontierProjNonQI_iff.mpr ⟨h, Or.inl (by omega)⟩
        rw [ih, Set.mem_Icc] at hmem
        omega
      · have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
        rw [hsub] at h
        have hmem : a ∈ frontierProjNonQI (n : ℤ) (n : ℤ) :=
          mem_frontierProjNonQI_iff.mpr ⟨h, Or.inl halt⟩
        rw [ih, Set.mem_Icc] at hmem
        omega
      · have hemp := frontierProj_eq_empty_of_abs_gt hn (c := (n : ℤ) + 1 + 1) (by
          rw [abs_of_pos (by omega)]; omega)
        rw [hemp] at h; exact h
    · rintro ⟨hlo, hhi⟩
      rw [mem_frontierProjNonQI_iff]
      refine ⟨?_, Or.inl (by omega)⟩
      rw [mem_frontierProj_iff]
      have hprev : (a + 1, a + 1 + (n : ℤ)) ∈ parabolicSphere (0, 0) (n : ℤ) := by
        by_cases ha1 : a + 1 = 0
        · have ha' : a = -1 := by omega
          subst ha'
          simpa [mem_frontierProj_iff] using mem_frontierProj_diag_zero hn
        · have hmem : a + 1 ∈ frontierProjNonQI (n : ℤ) (n : ℤ) := by
            rw [ih, Set.mem_Icc]
            omega
          exact mem_frontierProj_iff.mp (mem_frontierProjNonQI_iff.mp hmem).1
      have hadj : parabolicTaxicabGraph.Adj (a + 1, a + 1 + (n : ℤ)) (a, a + ((n : ℤ) + 1)) := by
        rw [parabolicTaxicabGraph_adj]
        right; right; right; left
        simp only [taxicabWest_apply, Prod.mk.injEq]
        omega
      have hnot : (a, a + ((n : ℤ) + 1)) ∉ parabolicSphere (0, 0) ((n : ℤ) - 1) := by
        intro hmem
        by_cases hn0 : n = 0
        · subst hn0
          rw [parabolicSphere_of_neg (by omega)] at hmem
          exact hmem
        · have hslice : (a, a + ((n : ℤ) + 1)) ∈ frontierSlice ((n : ℤ) - 1) ((n : ℤ) + 1) :=
            ⟨hmem, by simp⟩
          have habs_gt : (n : ℤ) - 1 < |(n : ℤ) + 1| := by
            rw [abs_of_pos (by omega)]; omega
          have hemp := frontierSlice_eq_empty_of_abs_gt (r := (n : ℤ) - 1) (c := (n : ℤ) + 1)
            (by omega) habs_gt
          rw [hemp] at hslice
          exact hslice
      exact mem_parabolicSphere_add_one_of_adj hn hprev hadj hnot

/-- First-coordinate projection of $\mathcal{F}(r, -r) \setminus \mathcal{Q}_{\mathrm{I}}$:
for every $r \ge 0$,
$\mathcal{S}_{\notin \mathcal{Q}_{\mathrm{I}}}(r, -r) = [0, r - 1] \cap \mathbb{Z}$. -/
theorem frontierProjNonQI_antiDiag {r : ℤ} (hr : 0 ≤ r) :
    frontierProjNonQI r (-r) = Set.Icc 0 (r - 1) := by
  ext x
  rw [mem_frontierProjNonQI_neg_iff, frontierProjNonQI_diag hr, Set.mem_Icc, Set.mem_Icc]
  omega

/-- Outside the first quadrant, $\mathcal{F}(r, r) \setminus \mathcal{Q}_{\mathrm{I}} =
(\mathscr{L}(r) \cap \mathcal{Q}_{\mathrm{II}}) \setminus \{(0, r)\}$ for every $r \ge 0$. -/
theorem frontierSlice_diag_sdiff_quadrantI {r : ℤ} (hr : 0 ≤ r) :
    frontierSlice r r \ quadrantI = (diagLine r ∩ quadrantII) \ {(0, r)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, mem_frontierSlice_iff, mem_quadrantI_iff, Set.mem_inter_iff,
    mem_diagLine_iff, mem_quadrantII_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hdist, rfl⟩, hnot⟩
    have hx : x ∈ frontierProjNonQI r r := by
      rw [mem_frontierProjNonQI_iff, mem_frontierProj_iff]
      exact ⟨hdist, by omega⟩
    rw [frontierProjNonQI_diag hr, Set.mem_Icc] at hx
    omega
  · rintro ⟨⟨rfl, hx0, hy0⟩, hne⟩
    have hx : x ∈ frontierProjNonQI r r := by
      rw [frontierProjNonQI_diag hr, Set.mem_Icc]
      omega
    rw [mem_frontierProjNonQI_iff, mem_frontierProj_iff] at hx
    exact ⟨⟨hx.1, rfl⟩, by omega⟩

/-- Outside the first quadrant, $\mathcal{F}(r, -r) \setminus \mathcal{Q}_{\mathrm{I}} =
(\mathscr{L}(-r) \cap \mathcal{Q}_{\mathrm{IV}}) \setminus \{(r, 0)\}$ for every $r \ge 0$. -/
theorem frontierSlice_antiDiag_sdiff_quadrantI {r : ℤ} (hr : 0 ≤ r) :
    frontierSlice r (-r) \ quadrantI = (diagLine (-r) ∩ quadrantIV) \ {(r, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, mem_frontierSlice_iff, mem_quadrantI_iff, Set.mem_inter_iff,
    mem_diagLine_iff, mem_quadrantIV_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hdist, rfl⟩, hnot⟩
    have hx : x ∈ frontierProjNonQI r (-r) := by
      rw [mem_frontierProjNonQI_iff, mem_frontierProj_iff]
      refine ⟨hdist, ?_⟩
      by_cases hx0 : x < 0
      · exact Or.inl hx0
      · exact Or.inr (by omega)
    rw [frontierProjNonQI_antiDiag hr, Set.mem_Icc] at hx
    omega
  · rintro ⟨⟨rfl, hx0, hy0⟩, hne⟩
    have hx : x ∈ frontierProjNonQI r (-r) := by
      rw [frontierProjNonQI_antiDiag hr, Set.mem_Icc]
      omega
    rw [mem_frontierProjNonQI_iff, mem_frontierProj_iff] at hx
    exact ⟨⟨hx.1, rfl⟩, by omega⟩

/-- Exact interval description of $\mathcal{S}(r, r) = [-r, \binom{r}{2}] \cap \mathbb{Z}$ and
$\mathcal{S}(r, -r) = [0, \binom{r+1}{2}] \cap \mathbb{Z}$ for all $r \ge 0$. -/
theorem frontierProj_diag_and_antiDiag {r : ℤ} (hr : 0 ≤ r) :
    frontierProj r r = Set.Icc (-r) (Ring.choose r 2) ∧
      frontierProj r (-r) = Set.Icc 0 (Ring.choose (r + 1) 2) := by
  lift r to ℕ using hr
  induction r with
  | zero =>
    have hc0 : Ring.choose (0 : ℤ) 2 = 0 := by have h := two_mul_choose_two 0; omega
    have hc1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
    simp only [CharP.cast_eq_zero, neg_zero, hc0, zero_add, hc1]
    constructor
    · ext x
      simp only [mem_frontierProj_iff, add_zero, Int.natCast_eq_zero,
        parabolicTaxicabDist_eq_zero_iff, Prod.mk.injEq, and_self, Set.mem_Icc]
      omega
    · ext x
      simp only [mem_frontierProj_iff, add_zero, Int.natCast_eq_zero,
        parabolicTaxicabDist_eq_zero_iff, Prod.mk.injEq, and_self, Set.mem_Icc]
      omega
  | succ n ih =>
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    obtain ⟨ih_diag, ih_anti⟩ := ih
    have hdiag : frontierProj ((n : ℤ) + 1) ((n : ℤ) + 1) =
        Set.Icc (-((n : ℤ) + 1)) (Ring.choose ((n : ℤ) + 1) 2) := by
      ext x
      simp only [Set.mem_Icc]
      constructor
      · intro hx
        by_cases hx0 : x < 0
        · have hnonQI : x ∈ frontierProjNonQI ((n : ℤ) + 1) ((n : ℤ) + 1) := by
            rw [mem_frontierProjNonQI_iff]
            exact ⟨hx, Or.inl hx0⟩
          rw [frontierProjNonQI_diag (by omega), Set.mem_Icc] at hnonQI
          have hch : 0 ≤ Ring.choose ((n : ℤ) + 1) 2 := choose_two_nonneg (by omega)
          omega
        · refine ⟨by omega, ?_⟩
          by_contra hgt
          push Not at hgt
          rcases mem_frontierProj_add_one_cases hn hx with h | h | h | h | h | h
          · have hemp := frontierProj_eq_empty_of_abs_gt hn (c := -((n : ℤ) + 1 + 1)) (by
              rw [abs_of_neg (by omega)]; omega)
            rw [hemp] at h; exact h
          · have hsub : -((n : ℤ) + 1 - 1) = -(n : ℤ) := by ring
            rw [hsub, ih_anti, Set.mem_Icc] at h
            omega
          · have hemp := frontierProj_eq_empty_of_abs_gt hn (c := (n : ℤ) + 1 + 1) (by
              rw [abs_of_pos (by omega)]; omega)
            rw [hemp] at h; exact h
          · have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
            rw [hsub, ih_diag, Set.mem_Icc] at h
            have hrec := choose_two_add_self (n : ℤ)
            omega
          · have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
            rw [hsub, ih_diag, Set.mem_Icc] at h
            have hrec := choose_two_add_self (n : ℤ)
            omega
          · have hemp := frontierProj_eq_empty_of_abs_gt hn (c := (n : ℤ) + 1 + 1) (by
              rw [abs_of_pos (by omega)]; omega)
            rw [hemp] at h; exact h
      · rintro ⟨hlo, hhi⟩
        by_cases hx0 : x < 0
        · have hnonQI : x ∈ frontierProjNonQI ((n : ℤ) + 1) ((n : ℤ) + 1) := by
            rw [frontierProjNonQI_diag (by omega), Set.mem_Icc]
            omega
          exact (mem_frontierProjNonQI_iff.mp hnonQI).1
        · rw [mem_frontierProj_iff]
          have hprev : x ∈ frontierProj (n : ℤ) (-(n : ℤ)) := by
            rw [ih_anti, Set.mem_Icc]
            omega
          rw [mem_frontierProj_iff] at hprev
          have hadj : parabolicTaxicabGraph.Adj (x, x + -(n : ℤ)) (x, x + ((n : ℤ) + 1)) := by
            rw [parabolicTaxicabGraph_adj]
            right; left
            simp only [parabolicRight_apply, Prod.mk.injEq, true_and]
            omega
          have hnot : (x, x + ((n : ℤ) + 1)) ∉ parabolicSphere (0, 0) ((n : ℤ) - 1) := by
            intro hmem
            by_cases hn0 : n = 0
            · subst hn0
              rw [parabolicSphere_of_neg (by omega)] at hmem
              exact hmem
            · have hslice : (x, x + ((n : ℤ) + 1)) ∈ frontierSlice ((n : ℤ) - 1) ((n : ℤ) + 1) :=
                ⟨hmem, by simp⟩
              have habs_gt : (n : ℤ) - 1 < |(n : ℤ) + 1| := by
                rw [abs_of_pos (by omega)]; omega
              have hemp := frontierSlice_eq_empty_of_abs_gt (r := (n : ℤ) - 1) (c := (n : ℤ) + 1)
                (by omega) habs_gt
              rw [hemp] at hslice
              exact hslice
          exact mem_parabolicSphere_add_one_of_adj hn hprev hadj hnot
    have hdiag' : frontierProj (↑(n + 1)) (↑(n + 1)) =
        Set.Icc (-(↑(n + 1) : ℤ)) (Ring.choose (↑(n + 1)) 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using hdiag
    refine ⟨hdiag', ?_⟩
    ext x
    rw [mem_frontierProj_neg_iff, hdiag', Set.mem_Icc, Set.mem_Icc]
    have hrec := choose_two_add_self (↑(n + 1) : ℤ)
    omega

/-- Part II(d), first identity: $\mathcal{S}(r, r) = [-r, \binom{r}{2}] \cap \mathbb{Z}$ for all
$r \ge 0$. -/
theorem frontierProj_diag {r : ℤ} (hr : 0 ≤ r) :
    frontierProj r r = Set.Icc (-r) (Ring.choose r 2) :=
  (frontierProj_diag_and_antiDiag hr).1

/-- Part II(d), second identity: $\mathcal{S}(r, -r) = [0, \binom{r+1}{2}] \cap \mathbb{Z}$ for
all $r \ge 0$. -/
theorem frontierProj_antiDiag {r : ℤ} (hr : 0 ≤ r) :
    frontierProj r (-r) = Set.Icc 0 (Ring.choose (r + 1) 2) :=
  (frontierProj_diag_and_antiDiag hr).2

/-- For every $r \ge 0$, $\max \mathcal{S}(r, r) = \binom{r}{2}$. -/
theorem sSup_frontierProj_diag {r : ℤ} (hr : 0 ≤ r) :
    sSup (frontierProj r r) = Ring.choose r 2 := by
  rw [frontierProj_diag hr]
  have hle : -r ≤ Ring.choose r 2 := by
    have hch := choose_two_nonneg hr
    omega
  exact csSup_Icc hle

/-- For every $r \ge 0$, $\max \mathcal{S}(r, -r) = \binom{r+1}{2}$. -/
theorem sSup_frontierProj_antiDiag {r : ℤ} (hr : 0 ≤ r) :
    sSup (frontierProj r (-r)) = Ring.choose (r + 1) 2 := by
  rw [frontierProj_antiDiag hr]
  have hle : (0 : ℤ) ≤ Ring.choose (r + 1) 2 := choose_two_nonneg (by omega)
  exact csSup_Icc hle

/-- Every point $(x, x + r) \in \mathscr{L}(r) \cap \mathcal{Q}_{\mathrm{I}}$ with
$x \le \binom{r}{2}$ lies in $\mathcal{F}(r, r)$. -/
theorem mem_frontierSlice_diag_of_le {r x : ℤ} (hr : 0 ≤ r)
    (hp : (x, x + r) ∈ diagLine r ∩ quadrantI) (hx : x ≤ Ring.choose r 2) :
    (x, x + r) ∈ frontierSlice r r := by
  have hx0 : 0 ≤ x := (mem_quadrantI_iff.mp hp.2).1
  have hmem : x ∈ frontierProj r r := by
    rw [frontierProj_diag hr, Set.mem_Icc]
    omega
  exact hmem

/-- Every point $(x, x - r) \in \mathscr{L}(-r) \cap \mathcal{Q}_{\mathrm{I}}$ with
$x \le \binom{r+1}{2}$ lies in $\mathcal{F}(r, -r)$. -/
theorem mem_frontierSlice_antiDiag_of_le {r x : ℤ} (hr : 0 ≤ r)
    (hp : (x, x - r) ∈ diagLine (-r) ∩ quadrantI) (hx : x ≤ Ring.choose (r + 1) 2) :
    (x, x - r) ∈ frontierSlice r (-r) := by
  have hx0 : 0 ≤ x := (mem_quadrantI_iff.mp hp.2).1
  have hmem : x ∈ frontierProj r (-r) := by
    rw [frontierProj_antiDiag hr, Set.mem_Icc]
    have hsub : x + -r = x - r := by ring
    omega
  have hsub : (x, x + -r) = (x, x - r) := by
    simp only [Prod.mk.injEq, true_and]
    ring
  rw [← hsub]
  exact hmem

end ExtremeDiagonalsAndPartIId

section NonnegativeSlicesAndPartIIa

private lemma choose_two_pos_of_two_le {m : ℤ} (hm : 2 ≤ m) : 0 < Ring.choose m 2 := by
  have h := two_mul_choose_two m
  have hprod : 2 ≤ m * (m - 1) := by nlinarith
  omega

/-- Part II(a), nonnegative $c$ case: for $0 \le c \le r - 2$ with $c = r - 2k$,
$\mathcal{S}(r, c) \cap \mathbb{Z}_{\ge 0} =
[\binom{r - 1 - k}{2} + k, \binom{r - k}{2} + k] \cap \mathbb{Z}$. -/
theorem frontierProj_inter_nonneg_of_nonneg {r c k : ℤ} (hr : 0 ≤ r) (hc0 : 0 ≤ c)
    (hcr : c ≤ r - 2) (hck : c = r - 2 * k) :
    frontierProj r c ∩ {x : ℤ | 0 ≤ x} =
      Set.Icc (Ring.choose (r - 1 - k) 2 + k) (Ring.choose (r - k) 2 + k) := by
  lift r to ℕ using hr
  induction r using Nat.strong_induction_on generalizing c k with
  | _ N ih =>
  rcases N with _ | R
  · omega
  have hR : (0 : ℤ) ≤ R := Int.natCast_nonneg R
  have hR1 : (↑(R + 1) : ℤ) = (R : ℤ) + 1 := by push_cast; ring
  rw [hR1] at hcr hck ⊢
  by_cases htop : c = (R : ℤ) - 1
  · have hk1 : k = 1 := by omega
    subst htop hk1
    have hsub1 : (R : ℤ) + 1 - 1 - 1 = (R : ℤ) - 1 := by ring
    have hsub2 : (R : ℤ) + 1 - 1 = (R : ℤ) := by ring
    rw [hsub1, hsub2]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx, hx0⟩
      have hch_lo : 0 ≤ Ring.choose ((R : ℤ) - 1) 2 := choose_two_nonneg (by omega)
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hmem : x ∈ frontierProj ((R : ℤ) - 1) ((R : ℤ) - 1) := by
          rw [frontierProj_diag (by omega), Set.mem_Icc]
          omega
        rw [mem_frontierProj_iff] at hx hmem
        omega
      · by_contra hgt
        push Not at hgt
        rw [mem_frontierProj_iff] at hx
        obtain ⟨p, hp, hadj⟩ := exists_mem_parabolicSphere_adj_of_mem_add_one hR hx
        rw [mem_parabolicSphere_iff] at hp
        rw [parabolicTaxicabGraph_adj] at hadj
        rcases hadj with h | h | h | h | h | h
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [parabolicLeft_fst, parabolicLeft_snd] at h1 h2
          have hp_eq : p = (x + 2 * ((R : ℤ) - 1) + 1,
              x + 2 * ((R : ℤ) - 1) + 1 + -(R : ℤ)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x + 2 * ((R : ℤ) - 1) + 1 ∈ frontierProj (R : ℤ) (-(R : ℤ)) :=
            mem_frontierProj_iff.mpr hp
          rw [frontierProj_antiDiag hR, Set.mem_Icc] at hmem
          have hrec := choose_two_add_self (R : ℤ)
          omega
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [parabolicRight_fst, parabolicRight_snd] at h1 h2
          have hp_eq : p = (x, x + -((R : ℤ) - 2)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x ∈ frontierProj (R : ℤ) (-((R : ℤ) - 2)) := mem_frontierProj_iff.mpr hp
          by_cases hR1_eq : (R : ℤ) = 1
          · have hR_eq : R = 1 := by exact_mod_cast hR1_eq
            subst hR_eq
            have hch1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
            simp only [Nat.cast_one, hch1] at hgt
            have hsp2 : (x, x + 0) ∈ parabolicSphere (0, 0) 2 := by
              simpa [mem_parabolicSphere_iff] using hx
            rw [parabolicSphere_origin_two] at hsp2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hsp2
            omega
          · by_cases hR2 : (R : ℤ) = 2
            · have hR_eq : R = 2 := by exact_mod_cast hR2
              subst hR_eq
              have hch2 : Ring.choose (2 : ℤ) 2 = 1 := by have h := two_mul_choose_two 2; omega
              have hch1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
              have hc0 : Ring.choose (0 : ℤ) 2 = 0 := by have h := two_mul_choose_two 0; omega
              simp only [Nat.cast_ofNat, sub_self, neg_zero, hch2] at hmem hgt
              have hih0 := ih 2 (by omega) (c := 0) (k := 1) (by omega) (by omega) (by omega)
              simp only [Nat.cast_ofNat] at hih0
              have hsub0 : (2 : ℤ) - 1 - 1 = 0 := by norm_num
              have hsub0' : (2 : ℤ) - 1 = 1 := by norm_num
              rw [hsub0, hsub0', hc0, hch1] at hih0
              have hmem' : x ∈ frontierProj 2 0 ∩ {y : ℤ | 0 ≤ y} := ⟨hmem, hx0⟩
              rw [hih0, Set.mem_Icc] at hmem'
              omega
            · have hR3 : 3 ≤ (R : ℤ) := by omega
              have hih_pos := ih R (by omega) (c := (R : ℤ) - 2) (k := 1)
                (by omega) le_rfl (by ring)
              have hs0 : (R : ℤ) - 1 - 1 = (R : ℤ) - 2 := by ring
              rw [hs0] at hih_pos
              have hch_lo2 : 0 ≤ Ring.choose ((R : ℤ) - 2) 2 := choose_two_nonneg (by omega)
              have hrec1 := choose_two_add_self ((R : ℤ) - 2)
              have hrec2 := choose_two_add_self ((R : ℤ) - 1)
              have hs1 : (R : ℤ) - 2 + 1 = (R : ℤ) - 1 := by ring
              have hs2 : (R : ℤ) - 1 + 1 = (R : ℤ) := by ring
              rw [hs1] at hrec1
              rw [hs2] at hrec2
              by_cases hy_shift : 0 ≤ x - ((R : ℤ) - 2)
              · have hrefl := mem_frontierProj_neg_iff.mp hmem
                have hpos_mem : x - ((R : ℤ) - 2) ∈
                    frontierProj (R : ℤ) ((R : ℤ) - 2) ∩ {z : ℤ | 0 ≤ z} := ⟨hrefl, hy_shift⟩
                rw [hih_pos, Set.mem_Icc] at hpos_mem
                linarith
              · have hnonQI : x ∈ frontierProjNonQI (R : ℤ) (-((R : ℤ) - 2)) := by
                  rw [mem_frontierProjNonQI_iff]
                  exact ⟨hmem, Or.inr (by omega)⟩
                have hrefl := mem_frontierProjNonQI_neg_iff.mp hnonQI
                have habs_lt : |(R : ℤ) - 2| < (R : ℤ) := by
                  rw [abs_of_pos (by omega)]; omega
                have hneg_mem : x - ((R : ℤ) - 2) ∈ frontierProjNeg (R : ℤ) ((R : ℤ) - 2) := by
                  rw [frontierProjNeg_eq_frontierProjNonQI_of_abs_lt habs_lt]
                  exact hrefl
                have hdist_r := mem_frontierProj_iff.mp (mem_frontierProjNeg_iff.mp hneg_mem).1
                have hle_orig := parabolicTaxicabDist_origin_le (x - ((R : ℤ) - 2))
                  (x - ((R : ℤ) - 2) + ((R : ℤ) - 2))
                rw [hdist_r] at hle_orig
                have hy_neg : x - ((R : ℤ) - 2) < 0 := by omega
                have hyc_nonneg : 0 ≤ x - ((R : ℤ) - 2) + ((R : ℤ) - 2) := by omega
                rw [abs_of_neg hy_neg, abs_of_nonneg hyc_nonneg] at hle_orig
                omega
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabEast_fst, taxicabEast_snd] at h1 h2
          have hp_eq : p = (x - 1, x - 1 + (R : ℤ)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x - 1 ∈ frontierProj (R : ℤ) (R : ℤ) := mem_frontierProj_iff.mpr hp
          rw [frontierProj_diag hR, Set.mem_Icc] at hmem
          omega
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabWest_fst, taxicabWest_snd] at h1 h2
          have hp_eq : p = (x + 1, x + 1 + ((R : ℤ) - 2)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x + 1 ∈ frontierProj (R : ℤ) ((R : ℤ) - 2) := mem_frontierProj_iff.mpr hp
          by_cases hR1_eq : (R : ℤ) = 1
          · have hR_eq : R = 1 := by exact_mod_cast hR1_eq
            subst hR_eq
            have hch1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
            simp only [Nat.cast_one, hch1] at hgt hmem
            have h01 : (1 : ℤ) - 2 = -1 := by ring
            rw [h01, frontierProj_antiDiag (by omega), Set.mem_Icc] at hmem
            have hc1 : Ring.choose ((1 : ℤ) + 1) 2 = 1 := by
              have h := two_mul_choose_two ((1 : ℤ) + 1); linarith
            rw [hc1] at hmem
            linarith
          · by_cases hR2 : (R : ℤ) = 2
            · have hR_eq : R = 2 := by exact_mod_cast hR2
              subst hR_eq
              have hch2 : Ring.choose (2 : ℤ) 2 = 1 := by have h := two_mul_choose_two 2; omega
              have hch1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
              have hc0 : Ring.choose (0 : ℤ) 2 = 0 := by have h := two_mul_choose_two 0; omega
              simp only [Nat.cast_ofNat, hch2] at hgt
              have hih0 := ih 2 (by omega) (c := 0) (k := 1) (by omega) (by omega) (by omega)
              simp only [Nat.cast_ofNat] at hih0
              have hsub0 : (2 : ℤ) - 1 - 1 = 0 := by norm_num
              have hsub0' : (2 : ℤ) - 1 = 1 := by norm_num
              rw [hsub0, hsub0', hc0, hch1] at hih0
              have hmem' : x + 1 ∈ frontierProj 2 0 ∩ {y : ℤ | 0 ≤ y} :=
                ⟨by simpa using hmem, add_nonneg hx0 zero_le_one⟩
              rw [hih0, Set.mem_Icc] at hmem'
              omega
            · have hR3 : 3 ≤ (R : ℤ) := by omega
              have hih_pos := ih R (by omega) (c := (R : ℤ) - 2) (k := 1)
                (by omega) le_rfl (by ring)
              have hs0 : (R : ℤ) - 1 - 1 = (R : ℤ) - 2 := by ring
              rw [hs0] at hih_pos
              have hch_lo2 : 0 ≤ Ring.choose ((R : ℤ) - 2) 2 := choose_two_nonneg (by omega)
              have hrec1 := choose_two_add_self ((R : ℤ) - 2)
              have hrec2 := choose_two_add_self ((R : ℤ) - 1)
              have hs1 : (R : ℤ) - 2 + 1 = (R : ℤ) - 1 := by ring
              have hs2 : (R : ℤ) - 1 + 1 = (R : ℤ) := by ring
              rw [hs1] at hrec1
              rw [hs2] at hrec2
              have hmem' : x + 1 ∈ frontierProj (R : ℤ) ((R : ℤ) - 2) ∩ {y : ℤ | 0 ≤ y} :=
                ⟨hmem, add_nonneg hx0 zero_le_one⟩
              rw [hih_pos, Set.mem_Icc] at hmem'
              linarith
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabNorth_fst, taxicabNorth_snd] at h1 h2
          have hp_eq : p = (x, x + ((R : ℤ) - 2)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x ∈ frontierProj (R : ℤ) ((R : ℤ) - 2) := mem_frontierProj_iff.mpr hp
          by_cases hR1_eq : (R : ℤ) = 1
          · have hR_eq : R = 1 := by exact_mod_cast hR1_eq
            subst hR_eq
            have hch1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
            simp only [Nat.cast_one, hch1] at hgt hmem
            have h01 : (1 : ℤ) - 2 = -1 := by ring
            rw [h01, frontierProj_antiDiag (by omega), Set.mem_Icc] at hmem
            have hc1 : Ring.choose ((1 : ℤ) + 1) 2 = 1 := by
              have h := two_mul_choose_two ((1 : ℤ) + 1); linarith
            rw [hc1] at hmem
            linarith
          · by_cases hR2 : (R : ℤ) = 2
            · have hR_eq : R = 2 := by exact_mod_cast hR2
              subst hR_eq
              have hch2 : Ring.choose (2 : ℤ) 2 = 1 := by have h := two_mul_choose_two 2; omega
              have hch1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
              have hc0 : Ring.choose (0 : ℤ) 2 = 0 := by have h := two_mul_choose_two 0; omega
              simp only [Nat.cast_ofNat, hch2] at hgt
              have hih0 := ih 2 (by omega) (c := 0) (k := 1) (by omega) (by omega) (by omega)
              simp only [Nat.cast_ofNat] at hih0
              have hsub0 : (2 : ℤ) - 1 - 1 = 0 := by norm_num
              have hsub0' : (2 : ℤ) - 1 = 1 := by norm_num
              rw [hsub0, hsub0', hc0, hch1] at hih0
              have hmem' : x ∈ frontierProj 2 0 ∩ {y : ℤ | 0 ≤ y} := ⟨by simpa using hmem, hx0⟩
              rw [hih0, Set.mem_Icc] at hmem'
              omega
            · have hR3 : 3 ≤ (R : ℤ) := by omega
              have hih_pos := ih R (by omega) (c := (R : ℤ) - 2) (k := 1)
                (by omega) le_rfl (by ring)
              have hs0 : (R : ℤ) - 1 - 1 = (R : ℤ) - 2 := by ring
              rw [hs0] at hih_pos
              have hch_lo2 : 0 ≤ Ring.choose ((R : ℤ) - 2) 2 := choose_two_nonneg (by omega)
              have hrec1 := choose_two_add_self ((R : ℤ) - 2)
              have hrec2 := choose_two_add_self ((R : ℤ) - 1)
              have hs1 : (R : ℤ) - 2 + 1 = (R : ℤ) - 1 := by ring
              have hs2 : (R : ℤ) - 1 + 1 = (R : ℤ) := by ring
              rw [hs1] at hrec1
              rw [hs2] at hrec2
              have hmem' : x ∈ frontierProj (R : ℤ) ((R : ℤ) - 2) ∩ {y : ℤ | 0 ≤ y} := ⟨hmem, hx0⟩
              rw [hih_pos, Set.mem_Icc] at hmem'
              linarith
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabSouth_fst, taxicabSouth_snd] at h1 h2
          have hp_eq : p = (x, x + (R : ℤ)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x ∈ frontierProj (R : ℤ) (R : ℤ) := mem_frontierProj_iff.mpr hp
          rw [frontierProj_diag hR, Set.mem_Icc] at hmem
          omega
    · rintro ⟨hlo, hhi⟩
      have hch_lo : 0 ≤ Ring.choose ((R : ℤ) - 1) 2 := choose_two_nonneg (by omega)
      refine ⟨?_, by omega⟩
      rw [mem_frontierProj_iff]
      have hprev : x - 1 ∈ frontierProj (R : ℤ) (R : ℤ) := by
        rw [frontierProj_diag hR, Set.mem_Icc]
        omega
      rw [mem_frontierProj_iff] at hprev
      have hadj : parabolicTaxicabGraph.Adj (x - 1, x - 1 + (R : ℤ)) (x, x + ((R : ℤ) - 1)) := by
        rw [parabolicTaxicabGraph_adj]
        right; right; left
        simp only [taxicabEast_apply, Prod.mk.injEq]
        omega
      have hnot : (x, x + ((R : ℤ) - 1)) ∉ parabolicSphere (0, 0) ((R : ℤ) - 1) := by
        intro hmem
        have hx_prev : x ∈ frontierProj ((R : ℤ) - 1) ((R : ℤ) - 1) :=
          mem_frontierProj_iff.mpr hmem
        rw [frontierProj_diag (by omega), Set.mem_Icc] at hx_prev
        omega
      exact mem_parabolicSphere_add_one_of_adj hR hprev hadj hnot
  · -- General case: `0 ≤ c < R - 1` (`k ≥ 2`)
    have hk2 : 2 ≤ k := by omega
    have hR_ge3 : 3 ≤ (R : ℤ) := by omega
    obtain ⟨R', rfl⟩ : ∃ R' : ℕ, R = R' + 1 := ⟨R - 1, by omega⟩
    have hR'_cast : (↑(R' + 1) : ℤ) = (R' : ℤ) + 1 := by push_cast; ring
    rw [hR'_cast] at hR hcr hck ⊢
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    have hsub1 : (R' : ℤ) + 1 + 1 - 1 - k = (R' : ℤ) + 1 - k := by ring
    have hsub2 : (R' : ℤ) + 1 + 1 - k = (R' : ℤ) + 1 - k + 1 := by ring
    rw [hsub1, hsub2]
    have hih_prev := ih R' (by omega) (c := c) (k := k - 1) hc0 (by omega) (by omega)
    have hih_up := ih (R' + 1) (by omega) (c := c + 1) (k := k - 1)
      (by omega) (by omega) (by omega)
    rw [hR'_cast] at hih_up
    have hs_prev1 : (R' : ℤ) - 1 - (k - 1) = (R' : ℤ) + 1 - k - 1 := by ring
    have hs_prev2 : (R' : ℤ) - (k - 1) = (R' : ℤ) + 1 - k := by ring
    have hs_up1 : (R' : ℤ) + 1 - 1 - (k - 1) = (R' : ℤ) + 1 - k := by ring
    have hs_up2 : (R' : ℤ) + 1 - (k - 1) = (R' : ℤ) + 1 - k + 1 := by ring
    rw [hs_prev1, hs_prev2] at hih_prev
    rw [hs_up1, hs_up2] at hih_up
    constructor
    · rintro ⟨hx, hx0⟩
      have hch_lo : 0 ≤ Ring.choose ((R' : ℤ) + 1 - k) 2 := choose_two_nonneg (by omega)
      have hch_lo2 : 0 ≤ Ring.choose ((R' : ℤ) + 1 - k + 1) 2 := choose_two_nonneg (by omega)
      have hrec := choose_two_add_self ((R' : ℤ) + 1 - k)
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        set M : ℕ := (k - 1).toNat
        have hM : (M : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        have hdesc : ∀ t : ℕ, t ≤ M →
            x < Ring.choose ((R' : ℤ) + 1 - k - ((M - t : ℕ) : ℤ)) 2 +
              (k - ((M - t : ℕ) : ℤ)) →
            ∃ r' : ℤ, r' < (R' : ℤ) + 2 ∧ (x, x + c) ∈ parabolicSphere (0, 0) r' := by
          intro t
          induction t with
          | zero =>
            intro _ hlt0
            simp only [Nat.sub_zero, hM] at hlt0
            have hc_eq1 : (R' : ℤ) + 1 - k - (k - 1) = c := by omega
            have hc_eq2 : k - (k - 1) = 1 := by ring
            rw [hc_eq1, hc_eq2] at hlt0
            refine ⟨c, by omega, ?_⟩
            have hmem_c : x ∈ frontierProj c c := by
              rw [frontierProj_diag hc0, Set.mem_Icc]
              omega
            exact mem_frontierProj_iff.mp hmem_c
          | succ t iht =>
            intro ht_le hlt_t
            set d : ℕ := M - (t + 1)
            have hd_succ : M - t = d + 1 := by omega
            have hd_le : (d : ℤ) ≤ k - 2 := by omega
            by_cases hlow :
                Ring.choose ((R' : ℤ) + 1 - k - ((d : ℤ) + 1)) 2 + (k - ((d : ℤ) + 1)) ≤ x
            · refine ⟨(R' : ℤ) - 2 * (d : ℤ), by omega, ?_⟩
              have hih_d := ih (R' - 2 * d) (by omega) (c := c) (k := k - 1 - (d : ℤ))
                hc0 (by omega) (by omega)
              have hr_cast : (↑(R' - 2 * d) : ℤ) = (R' : ℤ) - 2 * (d : ℤ) := by
                push_cast [show 2 * d ≤ R' by omega]; ring
              rw [hr_cast] at hih_d
              have hs_d1 : (R' : ℤ) - 2 * (d : ℤ) - 1 - (k - 1 - (d : ℤ)) =
                  (R' : ℤ) + 1 - k - ((d : ℤ) + 1) := by ring
              have hs_d2 : (R' : ℤ) - 2 * (d : ℤ) - (k - 1 - (d : ℤ)) =
                  (R' : ℤ) + 1 - k - (d : ℤ) := by ring
              rw [hs_d1, hs_d2] at hih_d
              have hmem' : x ∈ frontierProj ((R' : ℤ) - 2 * (d : ℤ)) c ∩ {y : ℤ | 0 ≤ y} := by
                rw [hih_d, Set.mem_Icc]
                omega
              exact mem_frontierProj_iff.mp hmem'.1
            · apply iht (by omega)
              rw [hd_succ]
              push_cast
              omega
        obtain ⟨r', hr'_lt, hmem_r'⟩ := hdesc M (le_refl M) (by
          simp only [Nat.sub_self, Nat.cast_zero, sub_zero]
          exact hlt)
        rw [mem_parabolicSphere_iff] at hmem_r'
        rw [mem_frontierProj_iff] at hx
        omega
      · by_contra hgt
        push Not at hgt
        rw [mem_frontierProj_iff] at hx
        obtain ⟨p, hp, hadj⟩ := exists_mem_parabolicSphere_adj_of_mem_add_one hR hx
        rw [mem_parabolicSphere_iff] at hp
        rw [parabolicTaxicabGraph_adj] at hadj
        rcases hadj with h | h | h | h | h | h
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [parabolicLeft_fst, parabolicLeft_snd] at h1 h2
          have hp_eq : p = (x + 2 * c + 1, x + 2 * c + 1 + -(c + 1)) :=
            Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x + 2 * c + 1 ∈ frontierProj ((R' : ℤ) + 1) (-(c + 1)) :=
            mem_frontierProj_iff.mpr hp
          have hrefl := mem_frontierProj_neg_iff.mp hmem
          have hxc : x + 2 * c + 1 - (c + 1) = x + c := by ring
          have hmem' : x + c ∈
              frontierProj ((R' : ℤ) + 1) (c + 1) ∩ {y : ℤ | 0 ≤ y} :=
            ⟨hxc ▸ hrefl, add_nonneg hx0 hc0⟩
          rw [hih_up, Set.mem_Icc] at hmem'
          omega
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [parabolicRight_fst, parabolicRight_snd] at h1 h2
          have hp_eq : p = (x, x + -(c - 1)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x ∈ frontierProj ((R' : ℤ) + 1) (-(c - 1)) :=
            mem_frontierProj_iff.mpr hp
          by_cases hc1 : 1 ≤ c
          · have hrefl := mem_frontierProj_neg_iff.mp hmem
            have hih_cm1 := ih (R' + 1) (by omega) (c := c - 1) (k := k)
              (by omega) (by omega) (by omega)
            rw [hR'_cast] at hih_cm1
            have hsm1 : (R' : ℤ) + 1 - 1 - k = (R' : ℤ) + 1 - k - 1 := by ring
            rw [hsm1] at hih_cm1
            have hch_cm1 : 0 ≤ Ring.choose ((R' : ℤ) + 1 - k - 1) 2 := choose_two_nonneg (by omega)
            have hrec_cm1 := choose_two_add_self ((R' : ℤ) + 1 - k - 1)
            have hs_cm1 : (R' : ℤ) + 1 - k - 1 + 1 = (R' : ℤ) + 1 - k := by ring
            rw [hs_cm1] at hrec_cm1
            by_cases hshift0 : 0 ≤ x - (c - 1)
            · have hmem' : x - (c - 1) ∈
                  frontierProj ((R' : ℤ) + 1) (c - 1) ∩ {y : ℤ | 0 ≤ y} := ⟨hrefl, hshift0⟩
              rw [hih_cm1, Set.mem_Icc] at hmem'
              omega
            · have hch_pos := choose_two_pos_of_two_le (m := (R' : ℤ) + 1 - k + 1) (by omega)
              omega
          · have hc_zero : c = 0 := by omega
            subst hc_zero
            have hneg_zero : -((0 : ℤ) - 1) = 1 := by ring
            rw [hneg_zero] at hmem
            have hmem' : x ∈ frontierProj ((R' : ℤ) + 1) (0 + 1) ∩ {y : ℤ | 0 ≤ y} :=
              ⟨hmem, hx0⟩
            rw [hih_up, Set.mem_Icc] at hmem'
            omega
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabEast_fst, taxicabEast_snd] at h1 h2
          have hp_eq : p = (x - 1, x - 1 + (c + 1)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x - 1 ∈ frontierProj ((R' : ℤ) + 1) (c + 1) :=
            mem_frontierProj_iff.mpr hp
          have hx1 : 1 ≤ x := by linarith
          have hmem' : x - 1 ∈ frontierProj ((R' : ℤ) + 1) (c + 1) ∩ {y : ℤ | 0 ≤ y} :=
            ⟨hmem, show 0 ≤ x - 1 by linarith⟩
          rw [hih_up, Set.mem_Icc] at hmem'
          linarith
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabWest_fst, taxicabWest_snd] at h1 h2
          have hp_eq : p = (x + 1, x + 1 + (c - 1)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x + 1 ∈ frontierProj ((R' : ℤ) + 1) (c - 1) :=
            mem_frontierProj_iff.mpr hp
          by_cases hc1 : 1 ≤ c
          · have hih_cm1 := ih (R' + 1) (by omega) (c := c - 1) (k := k)
              (by omega) (by omega) (by omega)
            rw [hR'_cast] at hih_cm1
            have hsm1 : (R' : ℤ) + 1 - 1 - k = (R' : ℤ) + 1 - k - 1 := by ring
            rw [hsm1] at hih_cm1
            have hch_cm1 : 0 ≤ Ring.choose ((R' : ℤ) + 1 - k - 1) 2 := choose_two_nonneg (by omega)
            have hrec_cm1 := choose_two_add_self ((R' : ℤ) + 1 - k - 1)
            have hs_cm1 : (R' : ℤ) + 1 - k - 1 + 1 = (R' : ℤ) + 1 - k := by ring
            rw [hs_cm1] at hrec_cm1
            have hmem' : x + 1 ∈ frontierProj ((R' : ℤ) + 1) (c - 1) ∩ {y : ℤ | 0 ≤ y} :=
              ⟨hmem, add_nonneg hx0 zero_le_one⟩
            rw [hih_cm1, Set.mem_Icc] at hmem'
            linarith
          · have hc_zero : c = 0 := by omega
            subst hc_zero
            have h01 : (0 : ℤ) - 1 = -1 := by ring
            rw [h01] at hmem
            have hrefl :=
              (mem_frontierProj_neg_iff (x := x + 1) (r := (R' : ℤ) + 1) (c := 1)).mp hmem
            have hx1 : x + 1 - 1 = x := by ring
            have hmem' : x ∈ frontierProj ((R' : ℤ) + 1) (0 + 1) ∩ {y : ℤ | 0 ≤ y} :=
              ⟨hx1 ▸ hrefl, hx0⟩
            rw [hih_up, Set.mem_Icc] at hmem'
            linarith
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabNorth_fst, taxicabNorth_snd] at h1 h2
          have hp_eq : p = (x, x + (c - 1)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x ∈ frontierProj ((R' : ℤ) + 1) (c - 1) :=
            mem_frontierProj_iff.mpr hp
          by_cases hc1 : 1 ≤ c
          · have hih_cm1 := ih (R' + 1) (by omega) (c := c - 1) (k := k)
              (by omega) (by omega) (by omega)
            rw [hR'_cast] at hih_cm1
            have hsm1 : (R' : ℤ) + 1 - 1 - k = (R' : ℤ) + 1 - k - 1 := by ring
            rw [hsm1] at hih_cm1
            have hch_cm1 : 0 ≤ Ring.choose ((R' : ℤ) + 1 - k - 1) 2 := choose_two_nonneg (by omega)
            have hrec_cm1 := choose_two_add_self ((R' : ℤ) + 1 - k - 1)
            have hs_cm1 : (R' : ℤ) + 1 - k - 1 + 1 = (R' : ℤ) + 1 - k := by ring
            rw [hs_cm1] at hrec_cm1
            have hmem' : x ∈ frontierProj ((R' : ℤ) + 1) (c - 1) ∩ {y : ℤ | 0 ≤ y} :=
              ⟨hmem, hx0⟩
            rw [hih_cm1, Set.mem_Icc] at hmem'
            linarith
          · have hc_zero : c = 0 := by omega
            subst hc_zero
            have h01 : (0 : ℤ) - 1 = -1 := by ring
            rw [h01] at hmem
            have hrefl := (mem_frontierProj_neg_iff (x := x) (r := (R' : ℤ) + 1) (c := 1)).mp hmem
            have hx1 : 1 ≤ x := by linarith
            have hmem' : x - 1 ∈ frontierProj ((R' : ℤ) + 1) (0 + 1) ∩ {y : ℤ | 0 ≤ y} :=
              ⟨hrefl, show 0 ≤ x - 1 by linarith⟩
            rw [hih_up, Set.mem_Icc] at hmem'
            linarith
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only [taxicabSouth_fst, taxicabSouth_snd] at h1 h2
          have hp_eq : p = (x, x + (c + 1)) := Prod.ext (by omega) (by omega)
          rw [hp_eq] at hp
          have hmem : x ∈ frontierProj ((R' : ℤ) + 1) (c + 1) :=
            mem_frontierProj_iff.mpr hp
          have hmem' : x ∈ frontierProj ((R' : ℤ) + 1) (c + 1) ∩ {y : ℤ | 0 ≤ y} :=
            ⟨hmem, hx0⟩
          rw [hih_up, Set.mem_Icc] at hmem'
          linarith
    · rintro ⟨hlo, hhi⟩
      have hch_lo : 0 ≤ Ring.choose ((R' : ℤ) + 1 - k) 2 := choose_two_nonneg (by omega)
      have hrec := choose_two_add_self ((R' : ℤ) + 1 - k)
      refine ⟨?_, by omega⟩
      rw [mem_frontierProj_iff]
      have hprev : x - 1 ∈ frontierProj ((R' : ℤ) + 1) (c + 1) := by
        have hmem' : x - 1 ∈ frontierProj ((R' : ℤ) + 1) (c + 1) ∩ {y : ℤ | 0 ≤ y} := by
          rw [hih_up, Set.mem_Icc]
          omega
        exact hmem'.1
      rw [mem_frontierProj_iff] at hprev
      have hadj : parabolicTaxicabGraph.Adj (x - 1, x - 1 + (c + 1)) (x, x + c) := by
        rw [parabolicTaxicabGraph_adj]
        right; right; left
        simp only [taxicabEast_apply, Prod.mk.injEq]
        omega
      have hnot : (x, x + c) ∉ parabolicSphere (0, 0) ((R' : ℤ) + 1 - 1) := by
        intro hmem
        have hdist : (parabolicTaxicabDist (0, 0) (x, x + c) : ℤ) = (R' : ℤ) := by
          rw [mem_parabolicSphere_iff] at hmem
          omega
        have hmem' : x ∈ frontierProj (R' : ℤ) c ∩ {y : ℤ | 0 ≤ y} :=
          ⟨mem_frontierProj_iff.mpr hdist, show 0 ≤ x by linarith⟩
        rw [hih_prev, Set.mem_Icc] at hmem'
        linarith
      exact mem_parabolicSphere_add_one_of_adj hR hprev hadj hnot

/-- Part II(a), negative $c$ case: for $-(r - 2) \le c < 0$ with $-c = r - 2k$,
$\mathcal{S}(r, c) \cap \mathbb{Z}_{\ge 0} =
[\binom{r - k}{2} + 1, \binom{r - k + 1}{2}] \cap \mathbb{Z}$. -/
theorem frontierProj_inter_nonneg_of_neg {r c k : ℤ} (hr : 0 ≤ r) (hcr : -(r - 2) ≤ c)
    (hc0 : c < 0) (hck : -c = r - 2 * k) :
    frontierProj r c ∩ {x : ℤ | 0 ≤ x} =
      Set.Icc (Ring.choose (r - k) 2 + 1) (Ring.choose (r - k + 1) 2) := by
  have hpos := frontierProj_inter_nonneg_of_nonneg hr (c := -c) (k := k) (by omega) (by omega) hck
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  have hrefl : x ∈ frontierProj r c ↔ x - (-c) ∈ frontierProj r (-c) := by
    have h := mem_frontierProj_neg_iff (x := x) (r := r) (c := -c)
    simpa using h
  have hrec1 := choose_two_add_self (r - 1 - k)
  have hrec2 := choose_two_add_self (r - k)
  have hs1 : r - 1 - k + 1 = r - k := by ring
  rw [hs1] at hrec1
  have hch_lo : 0 ≤ Ring.choose (r - k) 2 := choose_two_nonneg (by omega)
  constructor
  · rintro ⟨hx, hx0⟩
    by_cases hshift : 0 ≤ x - (-c)
    · have hmem' : x - (-c) ∈ frontierProj r (-c) ∩ {y : ℤ | 0 ≤ y} :=
        ⟨hrefl.mp hx, hshift⟩
      rw [hpos, Set.mem_Icc] at hmem'
      omega
    · exfalso
      have hnonQI : x ∈ frontierProjNonQI r c := by
        rw [mem_frontierProjNonQI_iff]
        exact ⟨hx, Or.inr (by omega)⟩
      have hneg_mem : x ∈ frontierProjNeg r c := by
        rw [frontierProjNeg_eq_frontierProjNonQI_of_abs_lt]
        · exact hnonQI
        · rcases abs_cases c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> omega
      exact not_lt.mpr hx0 (mem_frontierProjNeg_iff.mp hneg_mem).2
  · rintro ⟨hlo, hhi⟩
    have hx0 : 0 ≤ x := by omega
    refine ⟨hrefl.mpr ?_, hx0⟩
    have hmem' : x - (-c) ∈ frontierProj r (-c) ∩ {y : ℤ | 0 ≤ y} := by
      rw [hpos, Set.mem_Icc]
      omega
    exact hmem'.1

/-- Part II(a): for $|c| < r$ and $c \equiv r \pmod{2}$ with $|c| = r - 2k$, explicit interval
characterization of $\mathcal{S}(r, c) \cap \mathbb{Z}_{\ge 0}$. -/
theorem frontierProj_inter_nonneg {r c k : ℤ} (hr : 0 ≤ r) (habs : |c| < r)
    (hpar : c ≡ r [ZMOD 2]) (hck : |c| = r - 2 * k) :
    frontierProj r c ∩ {x : ℤ | 0 ≤ x} =
      if 0 ≤ c then
        Set.Icc (Ring.choose (r - 1 - k) 2 + k) (Ring.choose (r - k) 2 + k)
      else
        Set.Icc (Ring.choose (r - k) 2 + 1) (Ring.choose (r - k + 1) 2) := by
  have hsub2 : |c| ≤ r - 2 := by
    rw [Int.modEq_iff_dvd] at hpar
    rcases hpar with ⟨m, hm⟩
    rcases abs_cases c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> omega
  by_cases hc0 : 0 ≤ c
  · rw [ite_eq_left hc0]
    have habs_eq : |c| = c := abs_of_nonneg hc0
    exact frontierProj_inter_nonneg_of_nonneg hr hc0 (by omega) (habs_eq ▸ hck)
  · rw [ite_eq_right hc0]
    have hlt : c < 0 := not_le.mp hc0
    have habs_eq : |c| = -c := abs_of_neg hlt
    exact frontierProj_inter_nonneg_of_neg hr (by omega) hlt (habs_eq ▸ hck)

end NonnegativeSlicesAndPartIIa

end Papers.arxiv_2408_01864
