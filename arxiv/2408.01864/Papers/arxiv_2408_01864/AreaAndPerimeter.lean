module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2408_01864.Defs
public import Papers.arxiv_2408_01864.BallsAndSymmetry
public import Papers.arxiv_2408_01864.BoundarySlices
public import Papers.arxiv_2408_01864.NegativeSlices
public import Papers.arxiv_2408_01864.SignedCounter

/-!
# Perimeter and Area Formulas for Origin-Centered Parabolic-Taxicab Balls

This module formalizes Theorem 2 (`\label{Theorem1}`, equations `\eqref{eqTheorem1a}` and
`\eqref{eqTheorem1b}`) and Section 6 (`Proof of Theorem~\ref{Theorem1}`) of Cristian Cobeli,
Aaditya Raghavan, and Alexandru Zaharescu, *On the central ball in a translation invariant
involutive field* (`arXiv:2408.01864`), together with the diagonal intersection parity remark
and small-radius ball and sphere cardinality evaluations from Section 1.

All results are formalized under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt`,
  `Papers.«arxiv-2408.01864».ncard_frontierSlice_diag`,
  `Papers.«arxiv-2408.01864».ncard_frontierSlice_antiDiag`,
  `Papers.«arxiv-2408.01864».ncard_frontierSlice_of_abs_lt`: cardinalities of the diagonal
  frontier slices $\mathcal{F}(r, c)$ for all $r \ge 0$ and $c \in \mathbb{Z}$.
- `Papers.«arxiv-2408.01864».ncard_parabolicSphere_origin_eq_sum_Icc`,
  `Papers.«arxiv-2408.01864».ncard_parabolicSphere_origin_zero`,
  `Papers.«arxiv-2408.01864».ncard_parabolicSphere_origin_of_even`,
  `Papers.«arxiv-2408.01864».ncard_parabolicSphere_origin_of_odd`,
  `Papers.«arxiv-2408.01864».ncard_parabolicSphere_origin`: exact perimeter formula
  $\#\partial\mathscr{B}_{\mathrm{pc}}(O, r) = \frac{1}{2}(5r^2 - r) -
  \lceil\frac{r-1}{2}\rceil + \lceil\frac{r}{r+1}\rceil + 1$ for every $r \ge 0$.
- `Papers.«arxiv-2408.01864».ncard_parabolicBall_origin_eq_sum_Icc`,
  `Papers.«arxiv-2408.01864».ncard_parabolicBall_origin`: exact area formula
  $\#\mathscr{B}_{\mathrm{pc}}(O, R) = \frac{1}{12}(10R^3 + 9R^2 + 23R) +
  \frac{1}{2}\lceil\frac{R}{2}\rceil + 1$ for every $R \ge 0$.
- `Papers.«arxiv-2408.01864».nonempty_parabolicSphere_origin_inter_diag_iff`,
  `Papers.«arxiv-2408.01864».frontierSlice_abs_sub_one_eq_empty`,
  `Papers.«arxiv-2408.01864».parabolicSphere_origin_card_thirteen_neighbors`,
  `Papers.«arxiv-2408.01864».parabolicBall_origin_card_thirteen`: Section 1 diagonal parity
  characterization and small-ball enumerations (including $\#\mathscr{B}_{\mathrm{pc}}(O, 13) =
  1987$, $\#\partial\mathscr{B}_{\mathrm{pc}}(O, 6) = 86$, and
  $\#\partial\mathscr{B}_{\mathrm{pc}}(O, r) \in \{242, 294, 350\}$ for $r \in \{10, 11, 12\}$).

## Source correspondence
- `arXiv:2408.01864`, Section 1 (small ball and perimeter sequences, diagonal parity remark,
  Figure `FigureBallAndBorders`), Theorem 2 (`\label{Theorem1}`, `\eqref{eqTheorem1a}`,
  `\eqref{eqTheorem1b}`), and Section 6 (`Proof of Theorem~\ref{Theorem1}`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section SliceCardinalities

private lemma ncard_Icc_int (a b : ℤ) :
    (Set.Icc a b).ncard = (b + 1 - a).toNat := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]

private lemma ncard_image_add_Icc_int (a b t : ℤ) :
    ((· + t) '' Set.Icc a b).ncard = (b + 1 - a).toNat := by
  rw [image_add_right_Icc, ncard_Icc_int]
  congr 1
  omega

/-- For $r \ge 0$, if $c \not\equiv r \pmod{2}$ or $|c| > r$, then
$\#\mathcal{F}(r, c) = 0$. -/
theorem ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt {r c : ℤ} (hr : 0 ≤ r)
    (h : ¬ (c ≡ r [ZMOD 2]) ∨ r < |c|) : (frontierSlice r c).ncard = 0 := by
  rw [ncard_frontierSlice_eq_ncard_frontierProj,
    frontierProj_eq_empty_of_not_modEq_or_abs_gt hr h, Set.ncard_empty]

/-- For every $r \ge 0$, the main-diagonal frontier slice $\mathcal{F}(r, r)$ has cardinality
$\binom{r + 1}{2} + 1$. -/
theorem ncard_frontierSlice_diag {r : ℤ} (hr : 0 ≤ r) :
    ((frontierSlice r r).ncard : ℤ) = Ring.choose (r + 1) 2 + 1 := by
  rw [ncard_frontierSlice_eq_ncard_frontierProj, frontierProj_diag hr, ncard_Icc_int]
  have hch : 0 ≤ Ring.choose r 2 := choose_two_nonneg hr
  have hrec := choose_two_add_self r
  have hnn : 0 ≤ Ring.choose r 2 + 1 - -r := by omega
  rw [Int.toNat_of_nonneg hnn]
  omega

/-- For every $r \ge 0$, the anti-diagonal frontier slice $\mathcal{F}(r, -r)$ has cardinality
$\binom{r + 1}{2} + 1$. -/
theorem ncard_frontierSlice_antiDiag {r : ℤ} (hr : 0 ≤ r) :
    ((frontierSlice r (-r)).ncard : ℤ) = Ring.choose (r + 1) 2 + 1 := by
  rw [ncard_frontierSlice_eq_ncard_frontierProj, frontierProj_antiDiag hr, ncard_Icc_int]
  have hch : 0 ≤ Ring.choose (r + 1) 2 := choose_two_nonneg (by omega)
  have hnn : 0 ≤ Ring.choose (r + 1) 2 + 1 - 0 := by omega
  rw [Int.toNat_of_nonneg hnn]
  omega

private lemma ncard_frontierProjNeg_of_abs_lt {r c k : ℤ} (hr : 0 ≤ r) (habs : |c| < r)
    (hpar : c ≡ r [ZMOD 2]) (hck : |c| = r - 2 * k) :
    ((frontierProjNeg r c).ncard : ℤ) = r - k := by
  have hsub2 : |c| ≤ r - 2 := by
    rcases Int.modEq_iff_dvd.mp hpar with ⟨m, hm⟩
    rcases abs_cases c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> omega
  have hk1 : 1 ≤ k := by omega
  have hnonneg : 0 ≤ |c| := abs_nonneg c
  have hrk : 0 ≤ r - k := by omega
  by_cases hc0 : c ≤ 0
  · rw [abs_of_nonpos hc0] at hsub2
    rw [frontierProjNeg_of_nonpos hr (by linarith) hc0 hpar hck]
    by_cases hodd : k % 2 = 1
    · rw [ite_eq_left hodd, ncard_image_add_Icc_int, Int.toNat_of_nonneg (by omega)]
      omega
    · rw [ite_eq_right hodd, ncard_image_add_Icc_int, Int.toNat_of_nonneg (by omega)]
      omega
  · have hc_pos : 0 < c := not_le.mp hc0
    rw [abs_of_pos hc_pos] at hsub2
    rw [frontierProjNeg_of_pos hr hc_pos (by linarith) hpar hck]
    by_cases hodd : k % 2 = 1
    · rw [ite_eq_left hodd, ncard_image_add_Icc_int, Int.toNat_of_nonneg (by omega)]
      omega
    · rw [ite_eq_right hodd, ncard_image_add_Icc_int, Int.toNat_of_nonneg (by omega)]
      omega

private lemma ncard_frontierProj_inter_nonneg_of_abs_lt {r c k : ℤ} (hr : 0 ≤ r) (habs : |c| < r)
    (hpar : c ≡ r [ZMOD 2]) (hck : |c| = r - 2 * k) :
    ((frontierProj r c ∩ {x : ℤ | 0 ≤ x}).ncard : ℤ) = r - k := by
  have hsub2 : |c| ≤ r - 2 := by
    rcases Int.modEq_iff_dvd.mp hpar with ⟨m, hm⟩
    rcases abs_cases c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> omega
  have hk1 : 1 ≤ k := by omega
  have hnonneg : 0 ≤ |c| := abs_nonneg c
  have hrk : 0 ≤ r - k := by omega
  rw [frontierProj_inter_nonneg hr habs hpar hck]
  by_cases hc0 : 0 ≤ c
  · rw [ite_eq_left hc0, ncard_Icc_int]
    have hrec := choose_two_add_self (r - 1 - k)
    have hs1 : r - 1 - k + 1 = r - k := by ring
    rw [hs1] at hrec
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · rw [ite_eq_right hc0, ncard_Icc_int]
    have hrec := choose_two_add_self (r - k)
    rw [Int.toNat_of_nonneg (by omega)]
    omega

/-- For $r \ge 0$, $|c| < r$, and $c \equiv r \pmod{2}$ with $|c| = r - 2k$, the frontier slice
$\mathcal{F}(r, c)$ has cardinality $2r - 2k$. -/
theorem ncard_frontierSlice_of_abs_lt {r c k : ℤ} (hr : 0 ≤ r) (habs : |c| < r)
    (hpar : c ≡ r [ZMOD 2]) (hck : |c| = r - 2 * k) :
    ((frontierSlice r c).ncard : ℤ) = 2 * r - 2 * k := by
  rw [ncard_frontierSlice_eq_ncard_frontierProj]
  have hsplit : frontierProj r c = frontierProjNeg r c ∪ (frontierProj r c ∩ {x : ℤ | 0 ≤ x}) := by
    ext x
    simp only [Set.mem_union, mem_frontierProjNeg_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hx0 : x < 0
    · simp [hx0]
    · have hge : 0 ≤ x := not_lt.mp hx0
      simp [hx0, hge]
  have hdisj : Disjoint (frontierProjNeg r c) (frontierProj r c ∩ {x : ℤ | 0 ≤ x}) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hx_lt : x < 0 := (mem_frontierProjNeg_iff.mp hx1).2
    have hx_ge : 0 ≤ x := hx2.2
    omega
  have hfin1 : (frontierProjNeg r c).Finite := finite_frontierProjNeg r c
  have hfin2 : (frontierProj r c ∩ {x : ℤ | 0 ≤ x}).Finite :=
    (finite_frontierProj r c).subset Set.inter_subset_left
  rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, Nat.cast_add,
    ncard_frontierProjNeg_of_abs_lt hr habs hpar hck,
    ncard_frontierProj_inter_nonneg_of_abs_lt hr habs hpar hck]
  ring

end SliceCardinalities

section PerimeterFormula

/-- For every integer $r \ge 0$, the cardinality of the sphere
$\partial\mathscr{B}_{\mathrm{pc}}(O, r)$ equals the sum of the cardinalities of its diagonal slices
$\mathcal{F}(r, c)$ for $-r \le c \le r$. -/
theorem ncard_parabolicSphere_origin_eq_sum_Icc {r : ℤ} (hr : 0 ≤ r) :
    (parabolicSphere (0, 0) r).ncard =
      ∑ c ∈ Finset.Icc (-r) r, (frontierSlice r c).ncard := by
  classical
  set s : ℤ → Finset (ℤ × ℤ) := fun c ↦ (finite_frontierSlice r c).toFinset
  have hdisj : (↑(Finset.Icc (-r) r) : Set ℤ).PairwiseDisjoint s := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun, s]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Set.Finite.mem_toFinset, mem_frontierSlice_iff] at hp1 hp2
    exact hne (by omega)
  have hunion : (finite_parabolicSphere (0, 0) r).toFinset = (Finset.Icc (-r) r).biUnion s := by
    ext ⟨x, y⟩
    dsimp only [s]
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_Icc, mem_frontierSlice_iff,
      mem_parabolicSphere_iff]
    constructor
    · intro hdist
      refine ⟨y - x, ⟨?_, ?_⟩, hdist, by ring⟩
      · have habs := abs_sub_coords_le_parabolicTaxicabDist (x, y)
        dsimp only at habs
        rw [hdist] at habs
        rcases abs_cases (y - x) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have habs := abs_sub_coords_le_parabolicTaxicabDist (x, y)
        dsimp only at habs
        rw [hdist] at habs
        rcases abs_cases (y - x) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rintro ⟨c, _, hdist, _⟩
      exact hdist
  have hcard1 : ((finite_parabolicSphere (0, 0) r).toFinset).card =
      (parabolicSphere (0, 0) r).ncard :=
    (Set.ncard_eq_toFinset_card _ (finite_parabolicSphere (0, 0) r)).symm
  rw [← hcard1, hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact (Set.ncard_eq_toFinset_card _ (finite_frontierSlice r c)).symm

/-- The sphere $\partial\mathscr{B}_{\mathrm{pc}}(O, 0)$ has cardinality $1$. -/
theorem ncard_parabolicSphere_origin_zero :
    (parabolicSphere (0, 0) 0).ncard = 1 := by
  rw [parabolicSphere_zero, Set.ncard_singleton]

private lemma sum_Icc_four_mul_sub_two_mul (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 (m - 1), (4 * (m : ℤ) - 2 * (k : ℤ)) =
      3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · set M : ℕ := m + 1
      have hih := ih (Nat.succ_pos m)
      have hsub : M + 1 - 1 = M := Nat.add_sub_cancel M 1
      rw [hsub]
      have hins : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp; omega)]
      have hshift :
          ∑ k ∈ Finset.Icc 1 (M - 1), (4 * ((M + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) =
            ∑ k ∈ Finset.Icc 1 (M - 1), ((4 * (M : ℤ) - 2 * (k : ℤ)) + 4) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [hshift, Finset.sum_add_distrib, hih, Finset.sum_const, Nat.card_Icc]
      have hcard : ((M - 1 + 1 - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
      rw [nsmul_eq_mul, hcard]
      push_cast
      ring

private lemma sum_Icc_four_mul_add_two_sub_two_mul (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (4 * (m : ℤ) + 2 - 2 * (k : ℤ)) =
      3 * (m : ℤ) ^ 2 + (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp)]
    have hshift :
        ∑ k ∈ Finset.Icc 1 m, (4 * ((m + 1 : ℕ) : ℤ) + 2 - 2 * (k : ℤ)) =
          ∑ k ∈ Finset.Icc 1 m, ((4 * (m : ℤ) + 2 - 2 * (k : ℤ)) + 4) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hshift, Finset.sum_add_distrib, ih, Finset.sum_const, Nat.card_Icc]
    have hcard : ((m + 1 - 1 : ℕ) : ℤ) = (m : ℤ) := by omega
    rw [nsmul_eq_mul, hcard]
    push_cast
    ring

private lemma sum_Icc_even_radius_slices (m : ℕ) (hm : 1 ≤ m) :
    ∑ c ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)),
      ((frontierSlice (2 * (m : ℤ)) c).ncard : ℤ) =
        10 * (m : ℤ) ^ 2 - 2 * (m : ℤ) + 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [Nat.zero_add, Nat.cast_one, mul_one]
      have hdec : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
      rw [hdec,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      have hm2 : ((frontierSlice 2 (-2)).ncard : ℤ) = Ring.choose 3 2 + 1 := by
        simpa using ncard_frontierSlice_antiDiag (r := 2) (by norm_num)
      have hp2 : ((frontierSlice 2 2).ncard : ℤ) = Ring.choose 3 2 + 1 := by
        simpa using ncard_frontierSlice_diag (r := 2) (by norm_num)
      have h0 : ((frontierSlice 2 0).ncard : ℤ) = 2 * 2 - 2 * 1 :=
        ncard_frontierSlice_of_abs_lt (k := 1) (by norm_num) (by norm_num)
          (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩) (by norm_num)
      have hm1 : ((frontierSlice 2 (-1)).ncard : ℤ) = 0 := by
        exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt (by norm_num)
          (Or.inl fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega)
      have hp1 : ((frontierSlice 2 1).ncard : ℤ) = 0 := by
        exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt (by norm_num)
          (Or.inl fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega)
      have hch3 : Ring.choose (3 : ℤ) 2 = 3 := by
        have h := two_mul_choose_two 3; omega
      rw [hm2, hm1, h0, hp1, hp2, hch3]
      norm_num
    · set M : ℕ := m + 1
      have hih := ih (Nat.succ_pos m)
      have hcast : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have hdec :
          Finset.Icc (-(2 * ((M : ℤ) + 1))) (2 * ((M : ℤ) + 1)) =
            insert (-(2 * ((M : ℤ) + 1)))
              (insert (-(2 * ((M : ℤ) + 1)) + 1)
                (insert (2 * ((M : ℤ) + 1))
                  (insert (2 * ((M : ℤ) + 1) - 1)
                    (Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)))))) := by
        ext c
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hr_nn : 0 ≤ 2 * ((M : ℤ) + 1) := by positivity
      rw [hdec,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        ncard_frontierSlice_antiDiag hr_nn, ncard_frontierSlice_diag hr_nn]
      have hodd1 :
          ((frontierSlice (2 * ((M : ℤ) + 1)) (-(2 * ((M : ℤ) + 1)) + 1)).ncard : ℤ) = 0 := by
        exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt hr_nn
          (Or.inl fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; ring_nf at hq; omega)
      have hodd2 : ((frontierSlice (2 * ((M : ℤ) + 1)) (2 * ((M : ℤ) + 1) - 1)).ncard : ℤ) = 0 := by
        exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt hr_nn
          (Or.inl fun h ↦ by
            have h1 : (2 * ((M : ℤ) + 1) - 1) % 2 ≠ (2 * ((M : ℤ) + 1)) % 2 := by omega
            exact h1 (Int.ModEq.eq h))
      have hinner :
          ∑ c ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)),
            ((frontierSlice (2 * ((M : ℤ) + 1)) c).ncard : ℤ) =
              ∑ c ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)),
                (((frontierSlice (2 * (M : ℤ)) c).ncard : ℤ) +
                  if c ≡ 2 * (M : ℤ) [ZMOD 2] then 2 else 0) -
                (2 * (Ring.choose (2 * (M : ℤ) + 1) 2 + 3) -
                  2 * (2 * (2 * ((M : ℤ) + 1)) - 2 * 1)) := by
        have hsplit :
            Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)) =
              insert (-(2 * (M : ℤ)))
                (insert (2 * (M : ℤ))
                  (Finset.Icc (-(2 * (M : ℤ) - 1)) (2 * (M : ℤ) - 1))) := by
          ext c
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          ncard_frontierSlice_antiDiag (by omega), ncard_frontierSlice_diag (by omega)]
        have hp_neg : -(2 * (M : ℤ)) ≡ 2 * (M : ℤ) [ZMOD 2] :=
          Int.modEq_iff_dvd.mpr ⟨2 * (M : ℤ), by ring⟩
        have hp_pos : 2 * (M : ℤ) ≡ 2 * (M : ℤ) [ZMOD 2] := Int.ModEq.refl _
        rw [ite_eq_left hp_neg, ite_eq_left hp_pos]
        have hneg_new :
            ((frontierSlice (2 * ((M : ℤ) + 1)) (-(2 * (M : ℤ)))).ncard : ℤ) =
              2 * (2 * ((M : ℤ) + 1)) - 2 * 1 :=
          ncard_frontierSlice_of_abs_lt (k := 1) (by omega)
            (by rw [abs_of_neg (by omega)]; omega)
            (Int.modEq_iff_dvd.mpr ⟨2 * (M : ℤ) + 1, by ring⟩)
            (by rw [abs_of_neg (by omega)]; ring)
        have hpos_new :
            ((frontierSlice (2 * ((M : ℤ) + 1)) (2 * (M : ℤ))).ncard : ℤ) =
              2 * (2 * ((M : ℤ) + 1)) - 2 * 1 :=
          ncard_frontierSlice_of_abs_lt (k := 1) (by omega)
            (by rw [abs_of_pos (by omega)]; omega)
            (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
            (by rw [abs_of_pos (by omega)]; ring)
        have hmid :
            ∑ c ∈ Finset.Icc (-(2 * (M : ℤ) - 1)) (2 * (M : ℤ) - 1),
              ((frontierSlice (2 * ((M : ℤ) + 1)) c).ncard : ℤ) =
                ∑ c ∈ Finset.Icc (-(2 * (M : ℤ) - 1)) (2 * (M : ℤ) - 1),
                  (((frontierSlice (2 * (M : ℤ)) c).ncard : ℤ) +
                    if c ≡ 2 * (M : ℤ) [ZMOD 2] then 2 else 0) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.mem_Icc] at hc
          by_cases hpar : c ≡ 2 * (M : ℤ) [ZMOD 2]
          · rw [ite_eq_left hpar]
            have hpar_next : c ≡ 2 * ((M : ℤ) + 1) [ZMOD 2] :=
              hpar.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
            rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
            by_cases hc0 : 0 ≤ c
            · set k : ℤ := (2 * (M : ℤ) - c) / 2
              have hk : 2 * k = 2 * (M : ℤ) - c := by omega
              have h1 := ncard_frontierSlice_of_abs_lt (r := 2 * ((M : ℤ) + 1)) (c := c)
                (k := k + 1) (by omega) (by rw [abs_of_nonneg hc0]; omega) hpar_next
                (by rw [abs_of_nonneg hc0]; omega)
              have h2 := ncard_frontierSlice_of_abs_lt (r := 2 * (M : ℤ)) (c := c)
                (k := k) (by omega) (by rw [abs_of_nonneg hc0]; omega) hpar
                (by rw [abs_of_nonneg hc0]; omega)
              omega
            · have hc_neg : c < 0 := not_le.mp hc0
              set k : ℤ := (2 * (M : ℤ) + c) / 2
              have hk : 2 * k = 2 * (M : ℤ) + c := by omega
              have h1 := ncard_frontierSlice_of_abs_lt (r := 2 * ((M : ℤ) + 1)) (c := c)
                (k := k + 1) (by omega) (by rw [abs_of_neg hc_neg]; omega) hpar_next
                (by rw [abs_of_neg hc_neg]; omega)
              have h2 := ncard_frontierSlice_of_abs_lt (r := 2 * (M : ℤ)) (c := c)
                (k := k) (by omega) (by rw [abs_of_neg hc_neg]; omega) hpar
                (by rw [abs_of_neg hc_neg]; omega)
              omega
          · rw [ite_eq_right hpar]
            have h1 : ((frontierSlice (2 * ((M : ℤ) + 1)) c).ncard : ℤ) = 0 := by
              exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt (by omega)
                (Or.inl fun h ↦ hpar (h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩)))
            have h2 : ((frontierSlice (2 * (M : ℤ)) c).ncard : ℤ) = 0 := by
              exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt (by omega)
                (Or.inl hpar)
            omega
        rw [hneg_new, hpos_new, hmid]
        ring
      have heven_cnt :
          ∑ c ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)),
            (if c ≡ 2 * (M : ℤ) [ZMOD 2] then (2 : ℤ) else 0) =
              4 * (M : ℤ) + 2 := by
        clear hinner hih hodd1 hodd2 hdec hcast
        induction M with
        | zero => simp
        | succ K ihK =>
          have hcastK : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by push_cast; ring
          rw [hcastK]
          have hdec2 :
              Finset.Icc (-(2 * ((K : ℤ) + 1))) (2 * ((K : ℤ) + 1)) =
                insert (-(2 * ((K : ℤ) + 1)))
                  (insert (-(2 * ((K : ℤ) + 1)) + 1)
                    (insert (2 * ((K : ℤ) + 1))
                      (insert (2 * ((K : ℤ) + 1) - 1)
                        (Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ)))))) := by
            ext c
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hdec2,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hp1 : -(2 * ((K : ℤ) + 1)) ≡ 2 * ((K : ℤ) + 1) [ZMOD 2] :=
            Int.modEq_iff_dvd.mpr ⟨2 * (K : ℤ) + 2, by ring⟩
          have hp2 : ¬ (-(2 * ((K : ℤ) + 1)) + 1 ≡ 2 * ((K : ℤ) + 1) [ZMOD 2]) :=
            fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega
          have hp3 : 2 * ((K : ℤ) + 1) ≡ 2 * ((K : ℤ) + 1) [ZMOD 2] := Int.ModEq.refl _
          have hp4 : ¬ (2 * ((K : ℤ) + 1) - 1 ≡ 2 * ((K : ℤ) + 1) [ZMOD 2]) :=
            fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega
          rw [ite_eq_left hp1, ite_eq_right hp2, ite_eq_left hp3, ite_eq_right hp4]
          have hcongr :
              ∑ c ∈ Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ)),
                (if c ≡ 2 * ((K : ℤ) + 1) [ZMOD 2] then (2 : ℤ) else 0) =
                  ∑ c ∈ Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ)),
                    (if c ≡ 2 * (K : ℤ) [ZMOD 2] then (2 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases hp : c ≡ 2 * (K : ℤ) [ZMOD 2]
            · rw [ite_eq_left (hp.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)), ite_eq_left hp]
            · rw [ite_eq_right (fun h ↦ hp (h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩))),
                ite_eq_right hp]
          rw [hcongr, ihK]
          ring
      have hch1 : 2 * Ring.choose (2 * (M : ℤ) + 1) 2 = 4 * (M : ℤ) ^ 2 + 2 * (M : ℤ) := by
        have h := two_mul_choose_two (2 * (M : ℤ) + 1); linarith [show
          (2 * (M : ℤ) + 1) * (2 * (M : ℤ) + 1 - 1) = 4 * (M : ℤ) ^ 2 + 2 * (M : ℤ) by ring]
      have hch2 : 2 * Ring.choose (2 * ((M : ℤ) + 1) + 1) 2 =
          4 * (M : ℤ) ^ 2 + 10 * (M : ℤ) + 6 := by
        have h := two_mul_choose_two (2 * ((M : ℤ) + 1) + 1); linarith [show
          (2 * ((M : ℤ) + 1) + 1) * (2 * ((M : ℤ) + 1) + 1 - 1) =
            4 * (M : ℤ) ^ 2 + 10 * (M : ℤ) + 6 by ring]
      rw [hodd1, hodd2, hinner, Finset.sum_add_distrib, hih, heven_cnt]
      linarith

private lemma sum_Icc_odd_radius_slices (m : ℕ) :
    ∑ c ∈ Finset.Icc (-(2 * (m : ℤ) + 1)) (2 * (m : ℤ) + 1),
      ((frontierSlice (2 * (m : ℤ) + 1) c).ncard : ℤ) =
        10 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 4 := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have hdec : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hdec, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hm1 : ((frontierSlice 1 (-1)).ncard : ℤ) = Ring.choose 2 2 + 1 := by
      simpa using ncard_frontierSlice_antiDiag (r := 1) (by norm_num)
    have hp1 : ((frontierSlice 1 1).ncard : ℤ) = Ring.choose 2 2 + 1 := by
      simpa using ncard_frontierSlice_diag (r := 1) (by norm_num)
    have h0 : ((frontierSlice 1 0).ncard : ℤ) = 0 := by
      exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt (by norm_num)
        (Or.inl fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega)
    have hch2 : Ring.choose (2 : ℤ) 2 = 1 := by
      have h := two_mul_choose_two 2; omega
    rw [hm1, h0, hp1, hch2]
    norm_num
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    have hdec :
        Finset.Icc (-(2 * ((m : ℤ) + 1) + 1)) (2 * ((m : ℤ) + 1) + 1) =
          insert (-(2 * ((m : ℤ) + 1) + 1))
            (insert (-(2 * ((m : ℤ) + 1) + 1) + 1)
              (insert (2 * ((m : ℤ) + 1) + 1)
                (insert (2 * ((m : ℤ) + 1) + 1 - 1)
                  (Finset.Icc (-(2 * (m : ℤ) + 1)) (2 * (m : ℤ) + 1))))) := by
      ext c
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hr_nn : 0 ≤ 2 * ((m : ℤ) + 1) + 1 := by positivity
    rw [hdec,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ncard_frontierSlice_antiDiag hr_nn, ncard_frontierSlice_diag hr_nn]
    have hodd1 :
        ((frontierSlice (2 * ((m : ℤ) + 1) + 1) (-(2 * ((m : ℤ) + 1) + 1) + 1)).ncard : ℤ) = 0 := by
      exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt hr_nn
        (Or.inl fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; ring_nf at hq; omega)
    have hodd2 :
        ((frontierSlice (2 * ((m : ℤ) + 1) + 1) (2 * ((m : ℤ) + 1) + 1 - 1)).ncard : ℤ) = 0 := by
      exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt hr_nn
        (Or.inl fun h ↦ by
          have h1 : (2 * ((m : ℤ) + 1) + 1 - 1) % 2 ≠ (2 * ((m : ℤ) + 1) + 1) % 2 := by omega
          exact h1 (Int.ModEq.eq h))
    have hinner :
        ∑ c ∈ Finset.Icc (-(2 * (m : ℤ) + 1)) (2 * (m : ℤ) + 1),
          ((frontierSlice (2 * ((m : ℤ) + 1) + 1) c).ncard : ℤ) =
            ∑ c ∈ Finset.Icc (-(2 * (m : ℤ) + 1)) (2 * (m : ℤ) + 1),
              (((frontierSlice (2 * (m : ℤ) + 1) c).ncard : ℤ) +
                if c ≡ 2 * (m : ℤ) + 1 [ZMOD 2] then 2 else 0) -
              (2 * (Ring.choose (2 * (m : ℤ) + 2) 2 + 3) -
                2 * (2 * (2 * ((m : ℤ) + 1) + 1) - 2 * 1)) := by
      have hsplit :
          Finset.Icc (-(2 * (m : ℤ) + 1)) (2 * (m : ℤ) + 1) =
            insert (-(2 * (m : ℤ) + 1))
              (insert (2 * (m : ℤ) + 1)
                (Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)))) := by
        ext c
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        ncard_frontierSlice_antiDiag (by omega), ncard_frontierSlice_diag (by omega)]
      have hp_neg : -(2 * (m : ℤ) + 1) ≡ 2 * (m : ℤ) + 1 [ZMOD 2] :=
        Int.modEq_iff_dvd.mpr ⟨2 * (m : ℤ) + 1, by ring⟩
      have hp_pos : 2 * (m : ℤ) + 1 ≡ 2 * (m : ℤ) + 1 [ZMOD 2] := Int.ModEq.refl _
      rw [ite_eq_left hp_neg, ite_eq_left hp_pos]
      have hneg_new :
          ((frontierSlice (2 * ((m : ℤ) + 1) + 1) (-(2 * (m : ℤ) + 1))).ncard : ℤ) =
            2 * (2 * ((m : ℤ) + 1) + 1) - 2 * 1 :=
        ncard_frontierSlice_of_abs_lt (k := 1) (by omega)
          (by rw [abs_of_neg (by omega)]; omega)
          (Int.modEq_iff_dvd.mpr ⟨2 * (m : ℤ) + 2, by ring⟩)
          (by rw [abs_of_neg (by omega)]; ring)
      have hpos_new :
          ((frontierSlice (2 * ((m : ℤ) + 1) + 1) (2 * (m : ℤ) + 1)).ncard : ℤ) =
            2 * (2 * ((m : ℤ) + 1) + 1) - 2 * 1 :=
        ncard_frontierSlice_of_abs_lt (k := 1) (by omega)
          (by rw [abs_of_pos (by omega)]; omega)
          (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
          (by rw [abs_of_pos (by omega)]; ring)
      have hmid :
          ∑ c ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)),
            ((frontierSlice (2 * ((m : ℤ) + 1) + 1) c).ncard : ℤ) =
              ∑ c ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)),
                (((frontierSlice (2 * (m : ℤ) + 1) c).ncard : ℤ) +
                  if c ≡ 2 * (m : ℤ) + 1 [ZMOD 2] then 2 else 0) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_Icc] at hc
        by_cases hpar : c ≡ 2 * (m : ℤ) + 1 [ZMOD 2]
        · rw [ite_eq_left hpar]
          have hpar_next : c ≡ 2 * ((m : ℤ) + 1) + 1 [ZMOD 2] :=
            hpar.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
          rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
          by_cases hc0 : 0 ≤ c
          · set k : ℤ := (2 * (m : ℤ) + 1 - c) / 2
            have hk : 2 * k = 2 * (m : ℤ) + 1 - c := by omega
            have h1 := ncard_frontierSlice_of_abs_lt (r := 2 * ((m : ℤ) + 1) + 1) (c := c)
              (k := k + 1) (by omega) (by rw [abs_of_nonneg hc0]; omega) hpar_next
              (by rw [abs_of_nonneg hc0]; omega)
            have h2 := ncard_frontierSlice_of_abs_lt (r := 2 * (m : ℤ) + 1) (c := c)
              (k := k) (by omega) (by rw [abs_of_nonneg hc0]; omega) hpar
              (by rw [abs_of_nonneg hc0]; omega)
            omega
          · have hc_neg : c < 0 := not_le.mp hc0
            set k : ℤ := (2 * (m : ℤ) + 1 + c) / 2
            have hk : 2 * k = 2 * (m : ℤ) + 1 + c := by omega
            have h1 := ncard_frontierSlice_of_abs_lt (r := 2 * ((m : ℤ) + 1) + 1) (c := c)
              (k := k + 1) (by omega) (by rw [abs_of_neg hc_neg]; omega) hpar_next
              (by rw [abs_of_neg hc_neg]; omega)
            have h2 := ncard_frontierSlice_of_abs_lt (r := 2 * (m : ℤ) + 1) (c := c)
              (k := k) (by omega) (by rw [abs_of_neg hc_neg]; omega) hpar
              (by rw [abs_of_neg hc_neg]; omega)
            omega
        · rw [ite_eq_right hpar]
          have h1 : ((frontierSlice (2 * ((m : ℤ) + 1) + 1) c).ncard : ℤ) = 0 := by
            exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt (by omega)
              (Or.inl fun h ↦ hpar (h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩)))
          have h2 : ((frontierSlice (2 * (m : ℤ) + 1) c).ncard : ℤ) = 0 := by
            exact_mod_cast ncard_frontierSlice_eq_zero_of_not_modEq_or_abs_gt (by omega)
              (Or.inl hpar)
          omega
      rw [hneg_new, hpos_new, hmid]
      have h2m2 : 2 * (m : ℤ) + 1 + 1 = 2 * (m : ℤ) + 2 := by ring
      rw [h2m2]
      ring
    have hodd_cnt :
        ∑ c ∈ Finset.Icc (-(2 * (m : ℤ) + 1)) (2 * (m : ℤ) + 1),
          (if c ≡ 2 * (m : ℤ) + 1 [ZMOD 2] then (2 : ℤ) else 0) =
            4 * (m : ℤ) + 4 := by
      clear hr_nn hinner ih hodd1 hodd2 hdec hcast
      induction m with
      | zero =>
        norm_num
        have hdec0 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
        rw [hdec0]
        simp [Int.ModEq]
      | succ K ihK =>
        have hcastK : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by push_cast; ring
        rw [hcastK]
        have hdec2 :
            Finset.Icc (-(2 * ((K : ℤ) + 1) + 1)) (2 * ((K : ℤ) + 1) + 1) =
              insert (-(2 * ((K : ℤ) + 1) + 1))
                (insert (-(2 * ((K : ℤ) + 1) + 1) + 1)
                  (insert (2 * ((K : ℤ) + 1) + 1)
                    (insert (2 * ((K : ℤ) + 1) + 1 - 1)
                      (Finset.Icc (-(2 * (K : ℤ) + 1)) (2 * (K : ℤ) + 1))))) := by
          ext c
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hdec2,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hp1 : -(2 * ((K : ℤ) + 1) + 1) ≡ 2 * ((K : ℤ) + 1) + 1 [ZMOD 2] :=
          Int.modEq_iff_dvd.mpr ⟨2 * (K : ℤ) + 3, by ring⟩
        have hp2 : ¬ (-(2 * ((K : ℤ) + 1) + 1) + 1 ≡ 2 * ((K : ℤ) + 1) + 1 [ZMOD 2]) :=
          fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega
        have hp3 : 2 * ((K : ℤ) + 1) + 1 ≡ 2 * ((K : ℤ) + 1) + 1 [ZMOD 2] := Int.ModEq.refl _
        have hp4 : ¬ (2 * ((K : ℤ) + 1) + 1 - 1 ≡ 2 * ((K : ℤ) + 1) + 1 [ZMOD 2]) :=
          fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega
        rw [ite_eq_left hp1, ite_eq_right hp2, ite_eq_left hp3, ite_eq_right hp4]
        have hcongr :
            ∑ c ∈ Finset.Icc (-(2 * (K : ℤ) + 1)) (2 * (K : ℤ) + 1),
              (if c ≡ 2 * ((K : ℤ) + 1) + 1 [ZMOD 2] then (2 : ℤ) else 0) =
                ∑ c ∈ Finset.Icc (-(2 * (K : ℤ) + 1)) (2 * (K : ℤ) + 1),
                  (if c ≡ 2 * (K : ℤ) + 1 [ZMOD 2] then (2 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hp : c ≡ 2 * (K : ℤ) + 1 [ZMOD 2]
          · rw [ite_eq_left (hp.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)), ite_eq_left hp]
          · rw [ite_eq_right (fun h ↦ hp (h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩))),
                ite_eq_right hp]
        rw [hcongr, ihK]
        ring
    have hch1 : 2 * Ring.choose (2 * (m : ℤ) + 2) 2 = 4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 2 := by
      have h := two_mul_choose_two (2 * (m : ℤ) + 2); linarith [show
        (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 2 - 1) = 4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 2 by ring]
    have hch2 : 2 * Ring.choose (2 * ((m : ℤ) + 1) + 2) 2 =
        4 * (m : ℤ) ^ 2 + 14 * (m : ℤ) + 12 := by
      have h := two_mul_choose_two (2 * ((m : ℤ) + 1) + 2); linarith [show
        (2 * ((m : ℤ) + 1) + 2) * (2 * ((m : ℤ) + 1) + 2 - 1) =
          4 * (m : ℤ) ^ 2 + 14 * (m : ℤ) + 12 by ring]
    rw [hodd1, hodd2, hinner, Finset.sum_add_distrib, ih, hodd_cnt]
    ring_nf at *
    linarith

/-- For every even integer $r > 0$,
$\#\partial\mathscr{B}_{\mathrm{pc}}(O, r) = \frac{5r^2}{2} - r + 2$. -/
theorem ncard_parabolicSphere_origin_of_even {r : ℤ} (hr : 0 < r) (heven : Even r) :
    ((parabolicSphere (0, 0) r).ncard : ℚ) = (5 * (r : ℚ) ^ 2) / 2 - (r : ℚ) + 2 := by
  rcases heven with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  lift m to ℕ using le_of_lt hm
  have hm1 : 1 ≤ m := by omega
  have hsum : ((parabolicSphere (0, 0) (2 * (m : ℤ))).ncard : ℤ) =
      ∑ c ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)),
        ((frontierSlice (2 * (m : ℤ)) c).ncard : ℤ) := by
    exact_mod_cast ncard_parabolicSphere_origin_eq_sum_Icc (r := 2 * (m : ℤ)) (by omega)
  rw [sum_Icc_even_radius_slices m hm1] at hsum
  have hint : ((parabolicSphere (0, 0) ((m : ℤ) + (m : ℤ))).ncard : ℤ) =
      10 * (m : ℤ) ^ 2 - 2 * (m : ℤ) + 2 := by
    have h2m : (m : ℤ) + (m : ℤ) = 2 * (m : ℤ) := by ring
    rw [h2m, hsum]
  have hrat : (((parabolicSphere (0, 0) ((m : ℤ) + (m : ℤ))).ncard : ℤ) : ℚ) =
      ((10 * (m : ℤ) ^ 2 - 2 * (m : ℤ) + 2 : ℤ) : ℚ) := by
    exact_mod_cast hint
  push_cast at hrat ⊢
  linarith

/-- For every odd integer $r \ge 0$,
$\#\partial\mathscr{B}_{\mathrm{pc}}(O, r) = \frac{5r^2}{2} - r + \frac{5}{2}$. -/
theorem ncard_parabolicSphere_origin_of_odd {r : ℤ} (hr : 0 ≤ r) (hodd : Odd r) :
    ((parabolicSphere (0, 0) r).ncard : ℚ) = (5 * (r : ℚ) ^ 2) / 2 - (r : ℚ) + 5 / 2 := by
  rcases hodd with ⟨m, rfl⟩
  lift m to ℕ using (by omega)
  have hsum : ((parabolicSphere (0, 0) (2 * (m : ℤ) + 1)).ncard : ℤ) =
      ∑ c ∈ Finset.Icc (-(2 * (m : ℤ) + 1)) (2 * (m : ℤ) + 1),
        ((frontierSlice (2 * (m : ℤ) + 1) c).ncard : ℤ) := by
    exact_mod_cast ncard_parabolicSphere_origin_eq_sum_Icc (r := 2 * (m : ℤ) + 1) (by omega)
  rw [sum_Icc_odd_radius_slices m] at hsum
  have hrat : (((parabolicSphere (0, 0) (2 * (m : ℤ) + 1)).ncard : ℤ) : ℚ) =
      ((10 * (m : ℤ) ^ 2 + 8 * (m : ℤ) + 4 : ℤ) : ℚ) := by
    exact_mod_cast hsum
  push_cast at hrat ⊢
  linarith

/-- Theorem 2, perimeter formula (`\eqref{eqTheorem1a}`): for every integer $r \ge 0$,
$$\#\partial\mathscr{B}_{\mathrm{pc}}(O, r) =
  \frac{1}{2}(5r^2 - r) - \left\lceil\frac{r - 1}{2}\right\rceil +
  \left\lceil\frac{r}{r + 1}\right\rceil + 1.$$ -/
theorem ncard_parabolicSphere_origin {r : ℤ} (hr : 0 ≤ r) :
    ((parabolicSphere (0, 0) r).ncard : ℚ) =
      (1 / 2 : ℚ) * (5 * (r : ℚ) ^ 2 - (r : ℚ)) -
        (⌈((r : ℚ) - 1) / 2⌉ : ℤ) + (⌈(r : ℚ) / ((r : ℚ) + 1)⌉ : ℤ) + 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hceil1 : (⌈(((0 : ℤ) : ℚ) - 1) / 2⌉ : ℤ) = 0 := by
      rw [Int.ceil_eq_iff]; norm_num
    have hceil2 : (⌈((0 : ℤ) : ℚ) / (((0 : ℤ) : ℚ) + 1)⌉ : ℤ) = 0 := by
      rw [Int.ceil_eq_iff]; norm_num
    rw [ncard_parabolicSphere_origin_zero, hceil1, hceil2]
    norm_num
  · have hceil_pos : (⌈(r : ℚ) / ((r : ℚ) + 1)⌉ : ℤ) = 1 := by
      rw [Int.ceil_eq_iff]
      have hrq : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_pos
      constructor
      · rw [Int.cast_one, sub_self, div_pos_iff_of_pos_left (by linarith)]
        linarith
      · rw [Int.cast_one, div_le_one (by linarith)]
        linarith
    rcases Int.even_or_odd r with heven | hodd
    · rw [ncard_parabolicSphere_origin_of_even hr_pos heven, hceil_pos]
      rcases heven with ⟨m, rfl⟩
      have hceil_m : (⌈(((m + m : ℤ) : ℚ) - 1) / 2⌉ : ℤ) = m := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hceil_m]
      push_cast
      ring
    · rw [ncard_parabolicSphere_origin_of_odd hr hodd, hceil_pos]
      rcases hodd with ⟨m, rfl⟩
      have hceil_m : (⌈(((2 * m + 1 : ℤ) : ℚ) - 1) / 2⌉ : ℤ) = m := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hceil_m]
      push_cast
      ring

end PerimeterFormula

section AreaFormula

/-- For every integer $R \ge 0$, the cardinality of the closed ball
$\mathscr{B}_{\mathrm{pc}}(O, R)$ equals the sum of the cardinalities of the spheres
$\partial\mathscr{B}_{\mathrm{pc}}(O, r)$ for $0 \le r \le R$. -/
theorem ncard_parabolicBall_origin_eq_sum_Icc {R : ℤ} (_hR : 0 ≤ R) :
    (parabolicBall (0, 0) R).ncard =
      ∑ r ∈ Finset.Icc 0 R, (parabolicSphere (0, 0) r).ncard := by
  classical
  set s : ℤ → Finset (ℤ × ℤ) := fun r ↦ (finite_parabolicSphere (0, 0) r).toFinset
  have hdisj : (↑(Finset.Icc 0 R) : Set ℤ).PairwiseDisjoint s := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun, s]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Set.Finite.mem_toFinset, mem_parabolicSphere_iff] at hp1 hp2
    exact hne (hp1.symm.trans hp2)
  have hunion : (finite_parabolicBall (0, 0) R).toFinset = (Finset.Icc 0 R).biUnion s := by
    ext p
    dsimp only [s]
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_Icc, mem_parabolicSphere_iff,
      mem_parabolicBall_iff]
    constructor
    · intro hle
      exact ⟨(parabolicTaxicabDist (0, 0) p : ℤ), ⟨Int.natCast_nonneg _, hle⟩, rfl⟩
    · rintro ⟨r, ⟨_, hrR⟩, hdist⟩
      exact hdist ▸ hrR
  have hcard1 : ((finite_parabolicBall (0, 0) R).toFinset).card =
      (parabolicBall (0, 0) R).ncard :=
    (Set.ncard_eq_toFinset_card _ (finite_parabolicBall (0, 0) R)).symm
  rw [← hcard1, hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (Set.ncard_eq_toFinset_card _ (finite_parabolicSphere (0, 0) r)).symm

/-- Theorem 2, area formula (`\eqref{eqTheorem1b}`): for every integer $R \ge 0$,
$$\#\mathscr{B}_{\mathrm{pc}}(O, R) =
  \frac{1}{12}(10R^3 + 9R^2 + 23R) + \frac{1}{2}\left\lceil\frac{R}{2}\right\rceil + 1.$$ -/
theorem ncard_parabolicBall_origin {R : ℤ} (hR : 0 ≤ R) :
    ((parabolicBall (0, 0) R).ncard : ℚ) =
      (1 / 12 : ℚ) * (10 * (R : ℚ) ^ 3 + 9 * (R : ℚ) ^ 2 + 23 * (R : ℚ)) +
        (1 / 2 : ℚ) * (⌈(R : ℚ) / 2⌉ : ℤ) + 1 := by
  have hsum : ((parabolicBall (0, 0) R).ncard : ℚ) =
      ∑ r ∈ Finset.Icc 0 R, ((parabolicSphere (0, 0) r).ncard : ℚ) := by
    exact_mod_cast ncard_parabolicBall_origin_eq_sum_Icc hR
  rw [hsum]
  clear hsum
  lift R to ℕ using hR
  induction R with
  | zero =>
    have hceil0 : (⌈((0 : ℤ) : ℚ) / 2⌉ : ℤ) = 0 := by rw [Int.ceil_eq_iff]; norm_num
    simp only [Nat.cast_zero, Finset.Icc_self, Finset.sum_singleton,
      ncard_parabolicSphere_origin_zero, Nat.cast_one]
    rw [hceil0]
    norm_num
  | succ n ih =>
    have hinsert : Finset.Icc (0 : ℤ) ↑(n + 1) =
        insert ↑(n + 1) (Finset.Icc (0 : ℤ) ↑n) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hinsert, Finset.sum_insert (by simp), ih]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hcast1 : ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
      have hcast2 : ((m + m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
      rw [hcast1, hcast2,
        ncard_parabolicSphere_origin_of_odd (by omega) ⟨(m : ℤ), rfl⟩]
      have hceil1 : (⌈((2 * (m : ℤ) + 1 : ℤ) : ℚ) / 2⌉ : ℤ) = (m : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hceil2 : (⌈((2 * (m : ℤ) : ℤ) : ℚ) / 2⌉ : ℤ) = (m : ℤ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [hceil1, hceil2]
      push_cast
      ring
    · have hcast1 : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
      have hcast2 : ((2 * m + 1 + 1 : ℕ) : ℤ) = 2 * ((m : ℤ) + 1) := by push_cast; ring
      rw [hcast1, hcast2,
        ncard_parabolicSphere_origin_of_even (by omega) ⟨(m : ℤ) + 1, by ring⟩]
      have hceil1 : (⌈((2 * ((m : ℤ) + 1) : ℤ) : ℚ) / 2⌉ : ℤ) = (m : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hceil2 : (⌈((2 * (m : ℤ) + 1 : ℤ) : ℚ) / 2⌉ : ℤ) = (m : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [hceil1, hceil2]
      push_cast
      ring

end AreaFormula

section IntroductionRemarksAndSmallCases

/-- Section 1 diagonal parity remark: for every integer $r \ge 0$, the sphere
$\partial\mathscr{B}_{\mathrm{pc}}(O, r)$ intersects the main diagonal $y = x$ if and only if
$r$ is even. -/
theorem nonempty_parabolicSphere_origin_inter_diag_iff {r : ℤ} (hr : 0 ≤ r) :
    (parabolicSphere (0, 0) r ∩ diagLine 0).Nonempty ↔ Even r := by
  constructor
  · rintro ⟨⟨x, y⟩, hsp, hdiag⟩
    rw [mem_parabolicSphere_iff] at hsp
    simp only [mem_diagLine_iff, add_zero] at hdiag
    rw [hdiag] at hsp
    have hmod := parabolicTaxicabDist_modEq_coord_sum (0, 0) (x, x)
    rw [hsp, Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨k, hk⟩
    exact ⟨-k - x, by linarith⟩
  · rintro ⟨m, rfl⟩
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · omega
    · refine ⟨(0, 0), ?_, by simp⟩
      change (0, 0) ∈ parabolicSphere (0, 0) 0
      rw [parabolicSphere_zero, Set.mem_singleton_iff]
    · have hk : 1 ≤ m := by omega
      set x₀ : ℤ := Ring.choose m 2 + m
      have hmem : x₀ ∈ frontierProj (m + m) 0 ∩ {x : ℤ | 0 ≤ x} := by
        rw [frontierProj_inter_nonneg (k := m) (by omega) (by simp; omega)
          (Int.modEq_iff_dvd.mpr ⟨m, by ring⟩) (by simp; ring), ite_eq_left le_rfl, Set.mem_Icc]
        have hrec := choose_two_add_self (m - 1)
        have hs1 : m - 1 + 1 = m := by omega
        rw [hs1] at hrec
        have hlo : m + m - 1 - m = m - 1 := by omega
        have hhi : m + m - m = m := by omega
        rw [hlo, hhi]
        dsimp only [x₀]
        omega
      refine ⟨(x₀, x₀), ?_, by simp⟩
      simpa [mem_parabolicSphere_iff] using mem_frontierProj_iff.mp hmem.1

/-- Section 1 off-diagonal vanishing remark: for every integer $r \ge 0$, the sphere
$\partial\mathscr{B}_{\mathrm{pc}}(O, r)$ contains no points on the line $y = x + |r - 1|$. -/
theorem frontierSlice_abs_sub_one_eq_empty {r : ℤ} (hr : 0 ≤ r) :
    frontierSlice r |r - 1| = ∅ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact frontierSlice_eq_empty_of_abs_gt le_rfl (by norm_num)
  · have habs : |r - 1| = r - 1 := abs_of_nonneg (by omega)
    rw [habs]
    exact frontierSlice_eq_empty_of_not_modEq hr (by rw [abs_of_nonneg (by omega)]; omega)
      (fun h ↦ by rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩; omega)

/-- Section 1 and Figure 1 small-perimeter values:
$\#\partial\mathscr{B}_{\mathrm{pc}}(O, 6) = 86$,
$\#\partial\mathscr{B}_{\mathrm{pc}}(O, 10) = 242$,
$\#\partial\mathscr{B}_{\mathrm{pc}}(O, 11) = 294$, and
$\#\partial\mathscr{B}_{\mathrm{pc}}(O, 12) = 350$. -/
theorem parabolicSphere_origin_card_small_examples :
    (parabolicSphere (0, 0) 6).ncard = 86 ∧
      (parabolicSphere (0, 0) 10).ncard = 242 ∧
      (parabolicSphere (0, 0) 11).ncard = 294 ∧
      (parabolicSphere (0, 0) 12).ncard = 350 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ncard_parabolicSphere_origin_of_even (r := 6) (by norm_num) ⟨3, rfl⟩
    norm_num at h
    exact_mod_cast h
  · have h := ncard_parabolicSphere_origin_of_even (r := 10) (by norm_num) ⟨5, rfl⟩
    norm_num at h
    exact_mod_cast h
  · have h := ncard_parabolicSphere_origin_of_odd (r := 11) (by norm_num) ⟨5, rfl⟩
    norm_num at h
    exact_mod_cast h
  · have h := ncard_parabolicSphere_origin_of_even (r := 12) (by norm_num) ⟨6, rfl⟩
    norm_num at h
    exact_mod_cast h

/-- Section 1 and Figure 1 small-ball cardinality:
$\#\mathscr{B}_{\mathrm{pc}}(O, 13) = 1987$. -/
theorem parabolicBall_origin_card_thirteen :
    (parabolicBall (0, 0) 13).ncard = 1987 := by
  have h := ncard_parabolicBall_origin (R := 13) (by norm_num)
  have hceil : (⌈((13 : ℤ) : ℚ) / 2⌉ : ℤ) = 7 := by rw [Int.ceil_eq_iff]; norm_num
  rw [hceil] at h
  norm_num at h
  exact_mod_cast h

end IntroductionRemarksAndSmallCases

end Papers.arxiv_2408_01864
