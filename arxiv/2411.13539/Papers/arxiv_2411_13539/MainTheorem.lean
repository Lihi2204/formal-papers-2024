module

public import Papers.arxiv_2411_13539.Preliminaries

/-!
# Finiteness of Gromov–Hausdorff Distance Between $\mathbb{R}^n$ and Its Subsets

This module formalizes Section 3 (*The main theorem*, lines 244–306) and the
Abstract $\varepsilon$-net characterization (lines 106–110) of I. N. Mikhailov and A. A. Tuzhilin,
*When the Gromov–Hausdorff distance between finite-dimensional space and its subset is finite?*
(`main.tex`, `arXiv:2411.13539v1`).

Given an arbitrary subset $A \subseteq \mathbb{R}^n$, we define the extended supremum radius
`emptyBallSupRadius A` in `EReal` of closed balls contained in $\mathbb{R}^n \setminus A$, prove
its equivalence with the metric net predicate `Metric.IsNet A` across all dimensions
$n \in \mathbb{N}$ and all subsets $A$ (including $n = 0$, $A = \emptyset$, and
$A = \mathbb{R}^n$), establish the quantitative $(t + 1)$-thickening Gromov–Hausdorff upper bound
for the sufficiency direction, formalize the Euclidean ball-cone geometry and Mémoli
correspondence-rigidity argument for the necessity direction, and conclude that
$\mathrm{d}_{GH}(\mathbb{R}^n, A) < \infty$ holds if and only if $t < \infty$, equivalently if and
only if $A$ is an $\varepsilon$-net in $\mathbb{R}^n$ for some $\varepsilon > 0$. Two concrete
subsets of $\mathbb{R}^2$—the integer lattice $\mathbb{Z}^2$ and the horizontal coordinate axis—
illustrate both regimes of the theorem.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2411_13539`:

- **Empty-ball supremum radius and metric-net bridge**:
  - `emptyBallSupRadius`, `emptyBallSupRadius_def`, `emptyBallSupRadius_ne_bot`,
    `emptyBallSupRadius_nonneg`, `emptyBallSupRadius_lt_top_iff_bddAbove`,
    `emptyBallSupRadius_lt_top_iff_isNet`, `thicken_toReal_emptyBallSupRadius_add_one_eq_univ`:
    supremum radius $t = \sup \{r \in \mathbb{R} : \exists x \in \mathbb{R}^n,\, B_r(x) \subseteq
    \mathbb{R}^n \setminus A\}$ in `EReal` and its equivalence with `Metric.IsNet A`.
- **Sufficiency via Hausdorff thickenings**:
  - `ghEDist_euclideanSpace_le_of_thicken_eq_univ`,
    `ghEDist_euclideanSpace_le_of_emptyBallSupRadius_lt_top`,
    `ghEDist_euclideanSpace_lt_top_of_isNet`: upper bounds
    $\mathrm{d}_{GH}(\mathbb{R}^n, A) \le \mathrm{d}_H(\mathbb{R}^n, A) \le t + 1 < \infty$ when
    $A$ covers $\mathbb{R}^n$ by a closed thickening.
- **Euclidean ball-cones and necessity via Mémoli's inequality**:
  - `ballCone`, `ballCone_def`, `mem_ballCone_iff`: Euclidean cone
    $a + \bigcup_{t \ge 0} t B_{N/2}(N u)$ with vertex $a$ and unit axis direction $u$.
  - `ballCone_inter_annulus_subset_ball`, `ballCone_inter_annulus_subset_closedBall`,
    `ballCone_inter_closedBall_sdiff_subset_closedBall`: inclusion of the cone-annulus slice
    $T_D \cap (B_{N+c}(a) \setminus B_{N-c}(a))$ into large balls $B_r(x)$ along the cone axis.
  - `exists_mem_ballCone_annulus_of_ghEDist_lt_top`, `isNet_of_ghEDist_euclideanSpace_lt_top`:
    uniform cone-annulus witness property and metric-net deduction when
    $\mathrm{d}_{GH}(\mathbb{R}^n, A) < \infty$.
- **Headline equivalences and planar benchmarks**:
  - `ghEDist_euclideanSpace_lt_top_iff_emptyBallSupRadius_lt_top`,
    `ghEDist_euclideanSpace_lt_top_iff_isNet`: main characterizations of finite Gromov–Hausdorff
    distance between $\mathbb{R}^n$ and $A \subseteq \mathbb{R}^n$.
  - `planarIntLattice`, `planarIntLattice_def`, `mem_planarIntLattice_iff`,
    `isNet_planarIntLattice`, `emptyBallSupRadius_planarIntLattice_lt_top`,
    `ghEDist_planarIntLattice_lt_top`: positive planar benchmark $\mathbb{Z}^2 \subseteq
    \mathbb{R}^2$.
  - `planarFirstAxisLine`, `planarFirstAxisLine_def`, `mem_planarFirstAxisLine_iff`,
    `not_isNet_planarFirstAxisLine`, `emptyBallSupRadius_planarFirstAxisLine_eq_top`,
    `ghEDist_planarFirstAxisLine_eq_top`: negative planar benchmark $\mathbb{R} \times \{0\}
    \subseteq \mathbb{R}^2$.

## Source correspondence

Coverage of the Abstract and Section 3 (`main.tex`, lines 106–110
and 244–306, inside `namespace Papers.arxiv_2411_13539`):
- Abstract (`lines 106–110`):
  `ghEDist_euclideanSpace_lt_top_iff_isNet`.
- Main Theorem (`\label{thm:main}`, `lines 249–251`):
  `emptyBallSupRadius`, `emptyBallSupRadius_def`, `emptyBallSupRadius_ne_bot`,
  `emptyBallSupRadius_nonneg`, `emptyBallSupRadius_lt_top_iff_bddAbove`,
  `emptyBallSupRadius_lt_top_iff_isNet`,
  `ghEDist_euclideanSpace_lt_top_iff_emptyBallSupRadius_lt_top`.
- Proof of sufficiency (`lines 254–257`):
  `thicken_toReal_emptyBallSupRadius_add_one_eq_univ`,
  `ghEDist_euclideanSpace_le_of_thicken_eq_univ`,
  `ghEDist_euclideanSpace_le_of_emptyBallSupRadius_lt_top`,
  `ghEDist_euclideanSpace_lt_top_of_isNet`.
- Proof of necessity: Euclidean ball-cones, correspondence rigidity, and empty-ball contradiction
  (`lines 259–306`):
  `ballCone`, `ballCone_def`, `mem_ballCone_iff`, `ballCone_inter_annulus_subset_ball`,
  `ballCone_inter_annulus_subset_closedBall`, `ballCone_inter_closedBall_sdiff_subset_closedBall`,
  `exists_mem_ballCone_annulus_of_ghEDist_lt_top`, `isNet_of_ghEDist_euclideanSpace_lt_top`.
- Concrete two-dimensional benchmarks in $\mathbb{R}^2$:
  `planarIntLattice`, `planarIntLattice_def`, `mem_planarIntLattice_iff`,
  `isNet_planarIntLattice`, `emptyBallSupRadius_planarIntLattice_lt_top`,
  `ghEDist_planarIntLattice_lt_top`, `planarFirstAxisLine`, `planarFirstAxisLine_def`,
  `mem_planarFirstAxisLine_iff`, `not_isNet_planarFirstAxisLine`,
  `emptyBallSupRadius_planarFirstAxisLine_eq_top`, `ghEDist_planarFirstAxisLine_eq_top`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_13539

open Set Metric EuclideanGeometry
open scoped ENNReal InnerProductSpace NNReal

/-! ### Empty-Ball Supremum Radius and Metric-Net Characterization -/

section EmptyBallSupRadius

/-- Supremum in `EReal` of real radii $r \in \mathbb{R}$ for which some closed ball $B_r(x)$ in
$\mathbb{R}^n$ is disjoint from $A$, i.e., $B_r(x) \subseteq A^c$. -/
noncomputable def emptyBallSupRadius {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) ''
    {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), Metric.closedBall x r ⊆ Aᶜ})

/-- Equational unfolding of `emptyBallSupRadius`. -/
theorem emptyBallSupRadius_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    emptyBallSupRadius A =
      sSup ((fun r : ℝ ↦ (r : EReal)) ''
        {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), Metric.closedBall x r ⊆ Aᶜ}) :=
  rfl

private lemma neg_mem_emptyBallRadii {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ}
    (hr : r < 0) :
    r ∈ {s : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), Metric.closedBall x s ⊆ Aᶜ} :=
  ⟨0, by rw [Metric.closedBall_eq_empty.mpr hr]; exact empty_subset _⟩

/-- `emptyBallSupRadius A` is never `⊥` because closed balls of negative radius are empty and
hence contained in $A^c$. -/
theorem emptyBallSupRadius_ne_bot {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    emptyBallSupRadius A ≠ ⊥ := by
  have hle : ((-1 : ℝ) : EReal) ≤ emptyBallSupRadius A := by
    rw [emptyBallSupRadius_def]
    exact le_sSup ⟨-1, neg_mem_emptyBallRadii A (by norm_num), rfl⟩
  exact ne_of_gt ((EReal.bot_lt_coe (-1)).trans_le hle)

/-- `emptyBallSupRadius A` is nonnegative for every subset $A \subseteq \mathbb{R}^n$, since every
negative real radius $r < 0$ satisfies $B_r(0) = \emptyset \subseteq A^c$. -/
theorem emptyBallSupRadius_nonneg {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ emptyBallSupRadius A := by
  by_contra hlt
  rw [not_le] at hlt
  have htop : emptyBallSupRadius A ≠ ⊤ := (hlt.trans (EReal.coe_lt_top 0)).ne
  lift emptyBallSupRadius A to ℝ using ⟨htop, emptyBallSupRadius_ne_bot A⟩ with c hc
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
  have hhalf : ((c / 2 : ℝ) : EReal) ≤ (c : EReal) := by
    rw [hc, emptyBallSupRadius_def]
    exact le_sSup ⟨c / 2, neg_mem_emptyBallRadii A (by linarith), rfl⟩
  rw [EReal.coe_le_coe_iff] at hhalf
  linarith

/-- `emptyBallSupRadius A` is strictly less than `⊤` if and only if the set of empty-ball radii in
$\mathbb{R}$ is bounded above. -/
theorem emptyBallSupRadius_lt_top_iff_bddAbove {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    emptyBallSupRadius A < ⊤ ↔
      BddAbove {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), Metric.closedBall x r ⊆ Aᶜ} := by
  constructor
  · intro hlt
    lift emptyBallSupRadius A to ℝ using ⟨hlt.ne, emptyBallSupRadius_ne_bot A⟩ with c hc
    refine ⟨c, fun r hr ↦ ?_⟩
    have hle : (r : EReal) ≤ (c : EReal) := by
      rw [hc, emptyBallSupRadius_def]
      exact le_sSup ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mp hle
  · rintro ⟨M, hM⟩
    have hle : emptyBallSupRadius A ≤ (M : EReal) := by
      rw [emptyBallSupRadius_def]
      refine sSup_le ?_
      rintro _ ⟨r, hr, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hM hr)
    exact hle.trans_lt (EReal.coe_lt_top M)

/-- When `emptyBallSupRadius A < ⊤`, $A$ is a $((emptyBallSupRadius A).toReal + 1)$-net in
$\mathbb{R}^n$: the closed thickening of radius $t + 1$ covers $\mathbb{R}^n$. -/
theorem thicken_toReal_emptyBallSupRadius_add_one_eq_univ {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (h : emptyBallSupRadius A < ⊤) :
    Metric.thicken ((emptyBallSupRadius A).toReal + 1) A = Set.univ := by
  have hcoe : ((emptyBallSupRadius A).toReal : EReal) = emptyBallSupRadius A :=
    EReal.coe_toReal h.ne (emptyBallSupRadius_ne_bot A)
  refine eq_univ_of_forall fun x ↦ ?_
  by_contra hx
  rw [Metric.mem_thicken, not_exists] at hx
  have hball : Metric.closedBall x ((emptyBallSupRadius A).toReal + 1) ⊆ Aᶜ := by
    intro y hy hyA
    have hdist : dist x y ≤ (emptyBallSupRadius A).toReal + 1 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hy
    exact hx y ⟨hyA, hdist⟩
  have hle : (((emptyBallSupRadius A).toReal + 1 : ℝ) : EReal) ≤
      ((emptyBallSupRadius A).toReal : EReal) := by
    rw [hcoe, emptyBallSupRadius_def]
    exact le_sSup ⟨(emptyBallSupRadius A).toReal + 1, ⟨x, hball⟩, rfl⟩
  rw [EReal.coe_le_coe_iff] at hle
  linarith

/-- For every dimension $n \in \mathbb{N}$ and every subset $A \subseteq \mathbb{R}^n$,
`emptyBallSupRadius A < ⊤` holds if and only if $A$ is a metric net in $\mathbb{R}^n$. -/
theorem emptyBallSupRadius_lt_top_iff_isNet {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} :
    emptyBallSupRadius A < ⊤ ↔ Metric.IsNet A := by
  constructor
  · intro h
    have ht_nonneg : 0 ≤ (emptyBallSupRadius A).toReal :=
      EReal.toReal_nonneg (emptyBallSupRadius_nonneg A)
    exact Metric.isNet_iff.mpr ⟨(emptyBallSupRadius A).toReal + 1, by linarith,
      thicken_toReal_emptyBallSupRadius_add_one_eq_univ h⟩
  · intro hnet
    rcases Metric.isNet_iff.mp hnet with ⟨r, _, hcov⟩
    refine emptyBallSupRadius_lt_top_iff_bddAbove.mpr ⟨r, fun s ⟨x, hball⟩ ↦ ?_⟩
    rcases Metric.mem_thicken.mp (hcov.symm.subset (mem_univ x)) with ⟨a, haA, hxa⟩
    by_contra! hrs
    have ha_mem : a ∈ Metric.closedBall x s := by
      rw [Metric.mem_closedBall, dist_comm]
      exact hxa.trans hrs.le
    exact hball ha_mem haA

end EmptyBallSupRadius

/-! ### Sufficiency: Finite Gromov–Hausdorff Distance from Thickening Covers -/

section Sufficiency

private def isometryEquivUniv (X : Type*) [MetricSpace X] : X ≃ᵢ (Set.univ : Set X) where
  toEquiv := (Equiv.Set.univ X).symm
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- If the closed $r$-thickening of $A \subseteq \mathbb{R}^n$ covers $\mathbb{R}^n$, then
`Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A ≤ ENNReal.ofReal r`. -/
theorem ghEDist_euclideanSpace_le_of_thicken_eq_univ {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (h : Metric.thicken r A = Set.univ) :
    Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A ≤ ENNReal.ofReal r := by
  let E := EuclideanSpace ℝ (Fin n)
  have hr : 0 ≤ r := by
    rcases Metric.mem_thicken.mp (h.symm.subset (mem_univ (0 : E))) with ⟨a, -, h0a⟩
    exact dist_nonneg.trans h0a
  have hcongr : Metric.realizationEGHDist E A = Metric.realizationEGHDist (Set.univ : Set E) A :=
    Metric.realizationEGHDist_congr (isometryEquivUniv E) (IsometryEquiv.refl A)
  have hH : Metric.hausdorffEDist (Set.univ : Set E) A ≤ ENNReal.ofReal r :=
    hausdorffEDist_le_of_subset_thicken h.symm.subset
      ((Metric.thicken_univ (X := E) hr).symm ▸ subset_univ A)
  exact hcongr.le.trans
    ((Metric.realizationEGHDist_le_hausdorffEDist_subset (Set.univ : Set E) A).trans hH)

/-- Quantitative sufficiency bound: if $t = \mathrm{emptyBallSupRadius}(A) < \infty$, then
$\mathrm{d}_{GH}(\mathbb{R}^n, A) \le t + 1$. -/
theorem ghEDist_euclideanSpace_le_of_emptyBallSupRadius_lt_top {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (h : emptyBallSupRadius A < ⊤) :
    Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A ≤
      ENNReal.ofReal ((emptyBallSupRadius A).toReal + 1) :=
  ghEDist_euclideanSpace_le_of_thicken_eq_univ
    (thicken_toReal_emptyBallSupRadius_add_one_eq_univ h)

/-- Every metric net $A \subseteq \mathbb{R}^n$ lies at finite extended Gromov–Hausdorff distance
from $\mathbb{R}^n$. -/
theorem ghEDist_euclideanSpace_lt_top_of_isNet {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (h : Metric.IsNet A) :
    Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A < ⊤ := by
  rcases Metric.isNet_iff.mp h with ⟨r, _, hcov⟩
  exact (ghEDist_euclideanSpace_le_of_thicken_eq_univ hcov).trans_lt ENNReal.ofReal_lt_top

end Sufficiency

/-! ### Euclidean Ball-Cones and Necessity via Mémoli's Inequality -/

section Necessity

/-- The Euclidean ball-cone $a + \bigcup_{t \ge 0} t B_{N/2}(N u) \subseteq \mathbb{R}^n$ with
vertex $a$, axis direction $u$, and reference scale $N$. -/
def ballCone {n : ℕ} (a u : EuclideanSpace ℝ (Fin n)) (N : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ ‖(z - a) - t • (N • u)‖ ≤ t * (N / 2)}

/-- Equational unfolding of `ballCone`. -/
theorem ballCone_def {n : ℕ} (a u : EuclideanSpace ℝ (Fin n)) (N : ℝ) :
    ballCone a u N =
      {z : EuclideanSpace ℝ (Fin n) |
        ∃ t : ℝ, 0 ≤ t ∧ ‖(z - a) - t • (N • u)‖ ≤ t * (N / 2)} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.ballCone`. -/
@[simp, grind =]
theorem mem_ballCone_iff {n : ℕ} {a u z : EuclideanSpace ℝ (Fin n)} {N : ℝ} :
    z ∈ ballCone a u N ↔ ∃ t : ℝ, 0 ≤ t ∧ ‖(z - a) - t • (N • u)‖ ≤ t * (N / 2) :=
  Iff.rfl

/-- Strict open-ball inclusion for a Euclidean ball-cone intersected with a spherical shell: if
$0 < c < N$, $\|u\| = 1$, $x - a = r u$, and $4 (N + c)^2 / (N - c) < r$, then every point
$z \in \mathrm{ballCone}(a, u, N)$ with $N - c \le \|z - a\| \le N + c$ satisfies
$z \in \mathrm{ball}(x, r)$. -/
theorem ballCone_inter_annulus_subset_ball {n : ℕ} {a u x : EuclideanSpace ℝ (Fin n)}
    {N c r : ℝ} (hc : 0 < c) (hcN : c < N) (hu : ‖u‖ = 1) (hx : x - a = r • u)
    (hr : 4 * (N + c) ^ 2 / (N - c) < r) :
    {z ∈ ballCone a u N | N - c ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ N + c} ⊆ Metric.ball x r := by
  rintro z ⟨hz_cone, hlo, hhi⟩
  rcases mem_ballCone_iff.mp hz_cone with ⟨t, ht, hcone_norm⟩
  have hNc_pos : 0 < N - c := sub_pos.mpr hcN
  have hN_pos : 0 < N := by linarith
  have hr_pos : 0 < r := lt_trans (by positivity) hr
  have hr_mul : 4 * (N + c) ^ 2 < r * (N - c) := (div_lt_iff₀ hNc_pos).mp hr
  set v : EuclideanSpace ℝ (Fin n) := z - a
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hNc_pos hlo
  have hcone_sq : ‖v - (t * N) • u‖ ^ 2 ≤ (t * (N / 2)) ^ 2 := by
    rw [mul_smul]
    exact pow_le_pow_left₀ (norm_nonneg _) hcone_norm 2
  have hsub_tN : ‖v - (t * N) • u‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * (t * N) * ⟪v, u⟫_ℝ + (t * N) ^ 2 := by
    have hns := norm_sub_sq_real v ((t * N) • u)
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs] at hns
    linarith
  have htN_pos : 0 < t * N := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exfalso
      simp only [zero_smul, sub_zero, zero_mul] at hcone_norm
      linarith
    · exact mul_pos ht_pos hN_pos
  have hinner_ge : (1 / 2 : ℝ) * ‖v‖ ≤ ⟪v, u⟫_ℝ := by
    have hamgm : ‖v‖ * (t * N) ≤ ‖v‖ ^ 2 + (3 / 4 : ℝ) * (t * N) ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ - (t * N) / 2), sq_nonneg (t * N)]
    have h2 : ‖v‖ * (t * N) ≤ 2 * (t * N) * ⟪v, u⟫_ℝ := by
      nlinarith [hcone_sq, hsub_tN, hamgm]
    nlinarith
  have hzx_eq : z - x = v - r • u := by
    rw [← sub_sub_sub_cancel_right z x a, hx]
  have hdist_sq : dist z x ^ 2 < r ^ 2 := by
    rw [dist_eq_norm, hzx_eq]
    have hns := norm_sub_sq_real v (r • u)
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs] at hns
    have hv_sq_le : ‖v‖ ^ 2 ≤ (N + c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
    have hrv_ge : (1 / 2 : ℝ) * (N - c) ≤ ⟪v, u⟫_ℝ := by linarith
    nlinarith [sq_nonneg (N + c)]
  rw [Metric.mem_ball]
  nlinarith [dist_nonneg (x := z) (y := x)]

/-- Closed-ball inclusion for a Euclidean ball-cone intersected with a spherical shell: for
$0 < c < N$, $\|u\| = 1$, $x - a = r u$, and $4 (N + c)^2 / (N - c) < r$, every point of
$\mathrm{ballCone}(a, u, N)$ satisfying $N - c \le \|z - a\| \le N + c$ lies in
$\mathrm{closedBall}(x, r)$. -/
theorem ballCone_inter_annulus_subset_closedBall {n : ℕ} {a u x : EuclideanSpace ℝ (Fin n)}
    {N c r : ℝ} (hc : 0 < c) (hcN : c < N) (hu : ‖u‖ = 1) (hx : x - a = r • u)
    (hr : 4 * (N + c) ^ 2 / (N - c) < r) :
    {z ∈ ballCone a u N | N - c ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ N + c} ⊆ Metric.closedBall x r :=
  (ballCone_inter_annulus_subset_ball hc hcN hu hx hr).trans Metric.ball_subset_closedBall

/-- Closed-ball difference formulation of the cone-annulus inclusion: for $0 < c < N$, $\|u\| = 1$,
$x - a = r u$, and $4 (N + c)^2 / (N - c) < r$,
$\mathrm{ballCone}(a, u, N) \cap (B_{N+c}(a) \setminus B_{N-c}(a)) \subseteq B_r(x)$. -/
theorem ballCone_inter_closedBall_sdiff_subset_closedBall {n : ℕ}
    {a u x : EuclideanSpace ℝ (Fin n)} {N c r : ℝ} (hc : 0 < c) (hcN : c < N)
    (hu : ‖u‖ = 1) (hx : x - a = r • u) (hr : 4 * (N + c) ^ 2 / (N - c) < r) :
    ballCone a u N ∩ (Metric.closedBall a (N + c) \ Metric.closedBall a (N - c)) ⊆
      Metric.closedBall x r := by
  rintro z ⟨hz_cone, hz_hi, hz_lo⟩
  refine ballCone_inter_annulus_subset_closedBall hc hcN hu hx hr ⟨hz_cone, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz_lo
    exact hz_lo.le
  · rwa [Metric.mem_closedBall, dist_eq_norm] at hz_hi

private lemma nonempty_of_ghEDist_lt_top {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] (h : Metric.realizationEGHDist X Y < ⊤) :
    Nonempty Y := by
  obtain ⟨R, hR, -⟩ :=
    (ghEDist_lt_top_iff_exists_isCorrespondence_edistortion_lt_top X Y).mp h
  exact hR.nonempty_iff.mp ‹_›

private def centeredIsom {E : Type*} [NormedAddCommGroup E] (f : E ≃ᵢ E) (a₀ v : E) : E :=
  f (a₀ + v) - f a₀

private lemma centeredIsom_sub_norm {E : Type*} [NormedAddCommGroup E] (f : E ≃ᵢ E)
    (a₀ v w : E) :
    ‖centeredIsom f a₀ v - centeredIsom f a₀ w‖ = ‖v - w‖ := by
  calc
    ‖centeredIsom f a₀ v - centeredIsom f a₀ w‖
      = ‖f (a₀ + v) - f (a₀ + w)‖ := by
        dsimp only [centeredIsom]
        congr 1
        abel
    _ = dist (f (a₀ + v)) (f (a₀ + w)) := (dist_eq_norm _ _).symm
    _ = dist (a₀ + v) (a₀ + w) := f.isometry.dist_eq _ _
    _ = ‖v - w‖ := by
        rw [dist_eq_norm]
        congr 1
        abel

private lemma centeredIsom_norm {E : Type*} [NormedAddCommGroup E] (f : E ≃ᵢ E) (a₀ v : E) :
    ‖centeredIsom f a₀ v‖ = ‖v‖ := by
  have hz : centeredIsom f a₀ 0 = 0 := by simp [centeredIsom]
  simpa only [hz, sub_zero] using centeredIsom_sub_norm f a₀ v 0

private lemma centeredIsom_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E ≃ᵢ E) (a₀ v w : E) :
    ⟪centeredIsom f a₀ v, centeredIsom f a₀ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  have h1 := norm_sub_sq_real (centeredIsom f a₀ v) (centeredIsom f a₀ w)
  have h2 := norm_sub_sq_real v w
  rw [centeredIsom_sub_norm, centeredIsom_norm, centeredIsom_norm] at h1
  linarith

private lemma centeredIsom_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E ≃ᵢ E) (a₀ : E) (r : ℝ) (v : E) :
    centeredIsom f a₀ (r • v) = r • centeredIsom f a₀ v := by
  have hsq : ‖centeredIsom f a₀ (r • v) - r • centeredIsom f a₀ v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, centeredIsom_norm, inner_smul_right, centeredIsom_inner,
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_smul, norm_smul,
      Real.norm_eq_abs, centeredIsom_norm, mul_pow, sq_abs]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma exists_scale_nat {c c_n : ℝ} (hc : 0 < c) (hcn : 0 < c_n) :
    ∃ N : ℕ,
      0 < (N : ℝ) ∧
      3 * (Real.sqrt (3 * c) * c_n) * Real.sqrt N < (N : ℝ) / 2 ∧
      c < (N : ℝ) ∧
      c < (Real.sqrt (3 * c) * c_n) * Real.sqrt N := by
  set T : ℝ := Real.sqrt (3 * c) * c_n
  have hT : 0 < T := mul_pos (Real.sqrt_pos.mpr (by positivity)) hcn
  let B : ℝ := max 1 (max c (max ((6 * T) ^ 2) ((c / T) ^ 2)))
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have h1N : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN_pos : 0 < (N : ℝ) := zero_lt_one.trans h1N
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hcN : c < (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have h6T_sq : (6 * T) ^ 2 < (Real.sqrt N) ^ 2 := by
    rw [Real.sq_sqrt hN_pos.le]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN
  have h6T : 6 * T < Real.sqrt N := by nlinarith
  have h3T : 3 * T * Real.sqrt N < (N : ℝ) / 2 := by
    have hmul : (6 * T) * Real.sqrt N < Real.sqrt N * Real.sqrt N :=
      mul_lt_mul_of_pos_right h6T hsqrtN_pos
    rw [Real.mul_self_sqrt hN_pos.le] at hmul
    linarith
  have hcT_sq : (c / T) ^ 2 < (Real.sqrt N) ^ 2 := by
    rw [Real.sq_sqrt hN_pos.le]
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN
  have hcT_div : c / T < Real.sqrt N := by
    have hpos : 0 < c / T := div_pos hc hT
    nlinarith
  have hcT : c < T * Real.sqrt N := by
    have hmul := (div_lt_iff₀ hT).mp hcT_div
    linarith
  exact ⟨N, hN_pos, h3T, hcN, hcT⟩

private lemma isBounded_and_diam_insert_sphere {n : ℕ} (hn : 1 ≤ n)
    (p : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded (insert p (Metric.sphere p r)) ∧
      Metric.diam (insert p (Metric.sphere p r)) = 2 * r := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := insert p (Metric.sphere p r)
  have hsub : S ⊆ Metric.closedBall p r := by
    rintro x (rfl | hx)
    · exact Metric.mem_closedBall_self hr.le
    · exact Metric.sphere_subset_closedBall hx
  have hbS : Bornology.IsBounded S := Metric.isBounded_closedBall.subset hsub
  refine ⟨hbS, le_antisymm ?_ ?_⟩
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    have hxp : dist x p ≤ r := Metric.mem_closedBall.mp (hsub hx)
    have hyp : dist y p ≤ r := Metric.mem_closedBall.mp (hsub hy)
    linarith [dist_triangle x p y, dist_comm p y]
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    let x₁ : EuclideanSpace ℝ (Fin n) := p + r • e₀
    let x₂ : EuclideanSpace ℝ (Fin n) := p - r • e₀
    have hx₁ : x₁ ∈ S := by
      refine mem_insert_of_mem p (Metric.mem_sphere.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, he₀,
        mul_one]
    have hx₂ : x₂ ∈ S := by
      refine mem_insert_of_mem p (Metric.mem_sphere.mpr ?_)
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, he₀, mul_one]
    have hdist : dist x₁ x₂ = 2 * r := by
      rw [dist_eq_norm, show x₁ - x₂ = (2 * r) • e₀ by dsimp [x₁, x₂]; rw [two_mul, add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one]
    exact hdist ▸ Metric.dist_le_diam_of_mem hbS hx₁ hx₂

private lemma eq_center_of_mem_correspondence_insert_sphere {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {p : Z} {r : ℝ} (hr : 0 < r) {X' : Set Z}
    (hX' : X' = insert p (Metric.sphere p r)) {Q : Set (X' × X')}
    (hQ : Metric.IsCorrespondence Q) (hfin : Metric.edistortion Q ≠ ⊤)
    (hdis : Metric.distortion Q < r) {hp : p ∈ X'} {q : X'}
    (hpq : (⟨p, hp⟩, q) ∈ Q) :
    (q : Z) = p := by
  subst hX'
  by_contra hne
  have hqS : dist (q : Z) p = r := by
    rcases q.2 with hqp | hq_mem
    · exact (hne hqp).elim
    · exact Metric.mem_sphere.mp hq_mem
  let x' : Z := p - ((q : Z) - p)
  have hx'S : x' ∈ Metric.sphere p r := by
    rw [Metric.mem_sphere, dist_eq_norm, show x' - p = -((q : Z) - p) by dsimp [x']; abel,
      norm_neg, ← dist_eq_norm]
    exact hqS
  have hx' : x' ∈ insert p (Metric.sphere p r) := mem_insert_of_mem p hx'S
  obtain ⟨z, hzx'⟩ := hQ.exists_left ⟨x', hx'⟩
  have hzp : dist p (z : Z) ≤ r := by
    rcases z.2 with hzeq | hzS
    · rw [hzeq, dist_self]
      exact hr.le
    · rw [dist_comm, Metric.mem_sphere.mp hzS]
  have hqx' : dist (q : Z) x' = 2 * r := by
    rw [dist_eq_norm, show (q : Z) - x' = (2 : ℝ) • ((q : Z) - p) by
      dsimp [x']; rw [two_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, ← dist_eq_norm, hqS]
  have habs := Metric.abs_dist_sub_le_distortion hfin hpq hzx'
  rw [Subtype.dist_eq, Subtype.dist_eq, hqx'] at habs
  linarith [abs_sub_le_iff.mp habs]

private lemma exists_restricted_correspondence {Z : Type*} [MetricSpace Z] {A : Set Z}
    {R : Set (Z × A)} (hR : Metric.IsCorrespondence R) (hR_fin : Metric.edistortion R ≠ ⊤)
    {p a₀ : Z} (ha₀ : a₀ ∈ A) (hpa₀ : (p, ⟨a₀, ha₀⟩) ∈ R) {X Y X' Y' : Set Z}
    (hY : Y = {y : Z | ∃ hy : y ∈ A, ∃ x ∈ X, (x, ⟨y, hy⟩) ∈ R})
    (hX' : X' = insert p X) (hY' : Y' = insert a₀ Y)
    (hpX' : p ∈ X') (ha₀Y' : a₀ ∈ Y') :
    ∃ R' : Set (X' × Y'),
      (⟨p, hpX'⟩, ⟨a₀, ha₀Y'⟩) ∈ R' ∧
      Metric.IsCorrespondence R' ∧
      Metric.edistortion R' ≠ ⊤ ∧
      Metric.distortion R' ≤ Metric.distortion R := by
  subst hY hX' hY'
  have hY'A : insert a₀ {y : Z | ∃ hy : y ∈ A, ∃ x ∈ X, (x, ⟨y, hy⟩) ∈ R} ⊆ A := by
    rintro y (rfl | ⟨hyA, -⟩)
    · exact ha₀
    · exact hyA
  let φ : ↥(insert p X) × ↥(insert a₀ {y : Z | ∃ hy : y ∈ A, ∃ x ∈ X, (x, ⟨y, hy⟩) ∈ R}) →
      Z × A := fun q ↦ ((q.1 : Z), ⟨(q.2 : Z), hY'A q.2.2⟩)
  let R' : Set (↥(insert p X) ×
      ↥(insert a₀ {y : Z | ∃ hy : y ∈ A, ∃ x ∈ X, (x, ⟨y, hy⟩) ∈ R})) :=
    {q | ((q.1 : Z) = p ∧ (q.2 : Z) = a₀) ∨
      ((q.1 : Z) ∈ X ∧ ∃ hy : (q.2 : Z) ∈ A, ((q.1 : Z), ⟨(q.2 : Z), hy⟩) ∈ R)}
  have hR'_sub : ∀ q ∈ R', φ q ∈ R := by
    rintro q (⟨hq1, hq2⟩ | ⟨-, _, hqR⟩)
    · have heq : φ q = (p, ⟨a₀, ha₀⟩) := Prod.ext hq1 (Subtype.ext hq2)
      exact heq ▸ hpa₀
    · exact hqR
  have hR'_corr : Metric.IsCorrespondence R' := by
    refine Metric.isCorrespondence_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rcases x.2 with hxp | hxX
      · exact ⟨⟨a₀, ha₀Y'⟩, Or.inl ⟨hxp, rfl⟩⟩
      · obtain ⟨yA, hxyA⟩ := hR.exists_right (x : Z)
        exact ⟨⟨(yA : Z), mem_insert_of_mem a₀ ⟨yA.2, x, hxX, hxyA⟩⟩,
          Or.inr ⟨hxX, yA.2, hxyA⟩⟩
    · rcases y.2 with hya | ⟨hyA, x, hxX, hxy⟩
      · exact ⟨⟨p, hpX'⟩, Or.inl ⟨rfl, hya⟩⟩
      · exact ⟨⟨x, mem_insert_of_mem p hxX⟩, Or.inr ⟨hxX, hyA, hxy⟩⟩
  have hR'_edist : Metric.edistortion R' ≤ Metric.edistortion R := by
    rw [Metric.edistortion_le_iff]
    intro q₁ hq₁ q₂ hq₂
    exact Metric.edist_dist_le_edistortion (hR'_sub q₁ hq₁) (hR'_sub q₂ hq₂)
  have hR'_fin : Metric.edistortion R' ≠ ⊤ := ne_top_of_le_ne_top hR_fin hR'_edist
  have hR'_dis : Metric.distortion R' ≤ Metric.distortion R := by
    rw [Metric.distortion_def, Metric.distortion_def]
    exact ENNReal.toReal_mono hR_fin hR'_edist
  exact ⟨R', Or.inl ⟨rfl, rfl⟩, hR'_corr, hR'_fin, hR'_dis⟩

private lemma exists_pullback_closePairs_correspondence {Z : Type*} [PseudoMetricSpace Z]
    {X' Y' : Set Z} {f : Z ≃ᵢ Z} {c : ℝ}
    (hH : Metric.hausdorffEDist X' (f '' Y') < ENNReal.ofReal c) :
    ∃ U : Set (Y' × X'),
      (∀ (y : Y') (x : X'), (y, x) ∈ U ↔ dist (f (y : Z)) (x : Z) < c) ∧
      Metric.IsCorrespondence U ∧
      Metric.edistortion U ≠ ⊤ ∧
      Metric.distortion U ≤ 2 * c := by
  have hc : 0 < c := ENNReal.ofReal_pos.mp (bot_le.trans_lt hH)
  have hfH_comm : Metric.hausdorffEDist (f '' Y') X' < ENNReal.ofReal c := by
    rwa [Metric.hausdorffEDist_comm]
  obtain ⟨hU₀_corr, hU₀_edist, -⟩ :=
    isCorrespondence_and_distortion_closePairs_le hfH_comm
  let ψ : Y' × X' → (f '' Y') × X' :=
    fun q ↦ (⟨f q.1, mem_image_of_mem f q.1.2⟩, q.2)
  let U : Set (Y' × X') := {q : Y' × X' | ψ q ∈ Metric.closePairs (f '' Y') X' c}
  have hU_mem : ∀ (y : Y') (x : X'), (y, x) ∈ U ↔ dist (f (y : Z)) (x : Z) < c :=
    fun _ _ ↦ Metric.mem_closePairs_iff
  have hU_corr : Metric.IsCorrespondence U := by
    refine Metric.isCorrespondence_iff.mpr ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hU₀_corr.exists_right ⟨f y, mem_image_of_mem f y.2⟩
      exact ⟨x, hx⟩
    · obtain ⟨⟨_, ⟨y, hyY', rfl⟩⟩, hyx⟩ := hU₀_corr.exists_left x
      exact ⟨⟨y, hyY'⟩, hyx⟩
  have hU_edist : Metric.edistortion U ≤ ENNReal.ofReal (2 * c) := by
    refine (Metric.edistortion_le_iff.mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_).trans hU₀_edist
    have hd : edist (dist q₁.1 q₂.1) (dist q₁.2 q₂.2) =
        edist (dist (ψ q₁).1 (ψ q₂).1) (dist (ψ q₁).2 (ψ q₂).2) := by
      simp only [ψ, Subtype.dist_eq, f.isometry.dist_eq]
    rw [hd]
    exact Metric.edist_dist_le_edistortion hq₁ hq₂
  have hU_fin : Metric.edistortion U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU_edist
  have hU_dis : Metric.distortion U ≤ 2 * c := by
    rw [Metric.distortion_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hU_edist
  exact ⟨U, hU_mem, hU_corr, hU_fin, hU_dis⟩

/-- Uniform ball-cone and spherical-shell witness theorem for subsets of $\mathbb{R}^n$ ($n \ge 1$)
at finite Gromov–Hausdorff distance from $\mathbb{R}^n$: there exist $N \in \mathbb{N}$ and $c > 0$
with $c < N$ such that for every vertex $a \in A$ and every unit direction $u \in \mathbb{R}^n$,
$A$ contains a point in $\mathrm{ballCone}(a, u, N) \cap (B_{N+c}(a) \setminus B_{N-c}(a))$. -/
theorem exists_mem_ballCone_annulus_of_ghEDist_lt_top {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (hgh : Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A < ⊤) :
    ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ c < (N : ℝ) ∧
      ∀ a ∈ A, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
        ∃ y ∈ A, y ∈ ballCone a u (N : ℝ) ∧
          y ∈ Metric.closedBall a ((N : ℝ) + c) \ Metric.closedBall a ((N : ℝ) - c) ∧
          |dist y a - (N : ℝ)| ≤ c := by
  obtain ⟨R, hR, hR_lt⟩ :=
    (ghEDist_lt_top_iff_exists_isCorrespondence_edistortion_lt_top
      (EuclideanSpace ℝ (Fin n)) A).mp hgh
  have hR_fin : Metric.edistortion R ≠ ⊤ := hR_lt.ne
  let c : ℝ := Metric.distortion R + 1
  have hc_pos : 0 < c := by linarith [Metric.distortion_nonneg R]
  let c_n : ℝ := memoliConst n
  have hcn_pos : 0 < c_n := memoliConst_pos n
  let T : ℝ := Real.sqrt (3 * c) * c_n
  obtain ⟨N, hN_pos, h3T, hcN, hcT⟩ := exists_scale_nat hc_pos hcn_pos
  refine ⟨N, c, hc_pos, hcN, fun a₀ ha₀ u hu ↦ ?_⟩
  obtain ⟨p, hpa₀⟩ := hR.exists_left ⟨a₀, ha₀⟩
  let X : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere p (N : ℝ)
  let Y : Set (EuclideanSpace ℝ (Fin n)) :=
    {y : EuclideanSpace ℝ (Fin n) | ∃ hy : y ∈ A, ∃ x ∈ X, (x, ⟨y, hy⟩) ∈ R}
  let X' : Set (EuclideanSpace ℝ (Fin n)) := insert p X
  let Y' : Set (EuclideanSpace ℝ (Fin n)) := insert a₀ Y
  have hpX' : p ∈ X' := mem_insert p X
  have ha₀Y' : a₀ ∈ Y' := mem_insert a₀ Y
  obtain ⟨R', hpR', hR'_corr, hR'_fin, hR'_dis_R⟩ :=
    exists_restricted_correspondence hR hR_fin ha₀ hpa₀ rfl rfl rfl hpX' ha₀Y'
  have hR'_dis : Metric.distortion R' ≤ c := by linarith
  obtain ⟨hghX'Y'_lt, h2gh_le⟩ :=
    ghEDist_lt_top_and_two_mul_toReal_le_distortion hR'_corr hR'_fin
  obtain ⟨hbX', hdiamX'⟩ := isBounded_and_diam_insert_sphere hn p hN_pos
  obtain ⟨hbY', hdiam_diff⟩ :=
    isBounded_and_abs_diam_sub_le_two_mul_ghEDist hbX' hghX'Y'_lt
  have hmax_diam : max (Metric.diam X') (Metric.diam Y') ≤ 2 * (N : ℝ) + c := by
    have hdY' : Metric.diam Y' ≤ 2 * (N : ℝ) + c := by
      have hsub := (abs_sub_le_iff.mp hdiam_diff).2
      linarith [hdiamX', h2gh_le, hR'_dis]
    exact max_le (by linarith [hdiamX']) hdY'
  have hgh_le_c : (Metric.realizationEGHDist X' Y').toReal ≤ c := by
    linarith [ENNReal.toReal_nonneg (a := Metric.realizationEGHDist X' Y'), h2gh_le, hR'_dis]
  have hmemoli := (ghEDist_le_euclideanHausdorff_and_memoli_of_isBounded
    ⟨p, hpX'⟩ ⟨a₀, ha₀Y'⟩ hbX' hbY').2
  have heh_lt : euclideanHausdorffDist X' Y' < T * Real.sqrt N := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hmemoli
    have hle1 : c_n * Real.sqrt (max (Metric.diam X') (Metric.diam Y')) *
        Real.sqrt (Metric.realizationEGHDist X' Y').toReal ≤
        c_n * Real.sqrt (2 * (N : ℝ) + c) * Real.sqrt c := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmax_diam) hcn_pos.le)
        (Real.sqrt_le_sqrt hgh_le_c) (Real.sqrt_nonneg _) ?_
      exact mul_nonneg hcn_pos.le (Real.sqrt_nonneg _)
    have hlt2 : c_n * Real.sqrt (2 * (N : ℝ) + c) * Real.sqrt c <
        c_n * Real.sqrt (3 * (N : ℝ)) * Real.sqrt c := by
      have hsq_lt : Real.sqrt (2 * (N : ℝ) + c) < Real.sqrt (3 * (N : ℝ)) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lt hcn_pos)
        (Real.sqrt_pos.mpr hc_pos)
    have heqT : c_n * Real.sqrt (3 * (N : ℝ)) * Real.sqrt c = T * Real.sqrt N := by
      dsimp only [T]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
      ring
    exact (hmemoli.trans hle1).trans_lt (hlt2.trans_eq heqT)
  obtain ⟨f, hfH⟩ :=
    exists_isometry_hausdorffEDist_lt_of_dist_lt ⟨p, hpX'⟩ ⟨a₀, ha₀Y'⟩ hbX' hbY' heh_lt
  obtain ⟨U, hU_mem, hU_corr, hU_fin, hU_dis⟩ :=
    exists_pullback_closePairs_correspondence hfH
  obtain ⟨hQ_corr, hQ_fin, hQ_dis_le⟩ :=
    isCorrespondence_and_distortion_comp_le hR'_corr hU_corr hR'_fin hU_fin
  have hQ_dis_lt : Metric.distortion (SetRel.comp R' U) < (N : ℝ) := by linarith
  have hU_a₀ : ∀ x : X', (⟨a₀, ha₀Y'⟩, x) ∈ U → (x : EuclideanSpace ℝ (Fin n)) = p :=
    fun x hxU ↦ eq_center_of_mem_correspondence_insert_sphere hN_pos rfl hQ_corr hQ_fin hQ_dis_lt
      (hp := hpX') (SetRel.mem_comp.mpr ⟨⟨a₀, ha₀Y'⟩, hpR', hxU⟩)
  have hfa₀_p : dist (f a₀) p < T * Real.sqrt N := by
    obtain ⟨x₀, hx₀U⟩ := hU_corr.exists_right ⟨a₀, ha₀Y'⟩
    have hx₀p : x₀ = ⟨p, hpX'⟩ := Subtype.ext (hU_a₀ x₀ hx₀U)
    rw [hx₀p] at hx₀U
    exact (hU_mem ⟨a₀, ha₀Y'⟩ ⟨p, hpX'⟩).mp hx₀U
  let u' : EuclideanSpace ℝ (Fin n) := centeredIsom f a₀ u
  have hu' : ‖u'‖ = 1 := by rw [centeredIsom_norm, hu]
  let w : EuclideanSpace ℝ (Fin n) := p + (N : ℝ) • u'
  have hwX : w ∈ X := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hN_pos, hu', mul_one]
  have hwX' : w ∈ X' := mem_insert_of_mem p hwX
  obtain ⟨y_sub, hywU⟩ := hU_corr.exists_left ⟨w, hwX'⟩
  have hfw : dist (f y_sub) w < T * Real.sqrt N := (hU_mem y_sub ⟨w, hwX'⟩).mp hywU
  have hy_ne_a₀ : (y_sub : EuclideanSpace ℝ (Fin n)) ≠ a₀ := by
    intro hya
    have hy_eq : y_sub = ⟨a₀, ha₀Y'⟩ := Subtype.ext hya
    rw [hy_eq] at hywU
    have hwp : w = p := hU_a₀ ⟨w, hwX'⟩ hywU
    have hdist0 : dist w p = 0 := by rw [hwp, dist_self]
    linarith [Metric.mem_sphere.mp hwX]
  have hyY : (y_sub : EuclideanSpace ℝ (Fin n)) ∈ Y := by
    rcases y_sub.2 with hya | hyY
    · exact (hy_ne_a₀ hya).elim
    · exact hyY
  obtain ⟨hyA, x_pre, hx_preX, hx_preR⟩ := hyY
  have habs_lt : |dist (y_sub : EuclideanSpace ℝ (Fin n)) a₀ - (N : ℝ)| < c := by
    have hdisR := Metric.abs_dist_sub_le_distortion hR_fin hx_preR hpa₀
    have hxp : dist x_pre p = (N : ℝ) := Metric.mem_sphere.mp hx_preX
    have hy_dist : dist (⟨(y_sub : EuclideanSpace ℝ (Fin n)), hyA⟩ : A) ⟨a₀, ha₀⟩ =
        dist (y_sub : EuclideanSpace ℝ (Fin n)) a₀ := rfl
    rw [hxp, hy_dist, abs_sub_comm] at hdisR
    linarith
  have hcone_mem : (y_sub : EuclideanSpace ℝ (Fin n)) ∈ ballCone a₀ u (N : ℝ) := by
    refine mem_ballCone_iff.mpr ⟨1, zero_le_one, ?_⟩
    rw [one_smul, one_mul,
      ← centeredIsom_sub_norm f a₀ ((y_sub : EuclideanSpace ℝ (Fin n)) - a₀) ((N : ℝ) • u)]
    have hg1 : centeredIsom f a₀ ((y_sub : EuclideanSpace ℝ (Fin n)) - a₀) = f y_sub - f a₀ := by
      simp only [centeredIsom, add_sub_cancel]
    have hg2 : centeredIsom f a₀ ((N : ℝ) • u) = w - p := by
      rw [centeredIsom_smul]
      dsimp only [w, u']
      abel
    rw [hg1, hg2, show (f y_sub - f a₀) - (w - p) = (f y_sub - w) - (f a₀ - p) by abel]
    have htri : ‖(f y_sub - w) - (f a₀ - p)‖ ≤ dist (f y_sub) w + dist (f a₀) p := by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_sub_le _ _
    linarith
  refine ⟨(y_sub : EuclideanSpace ℝ (Fin n)), hyA, hcone_mem, ⟨?_, ?_⟩, habs_lt.le⟩
  · rw [Metric.mem_closedBall]
    linarith [(abs_sub_lt_iff.mp habs_lt).1]
  · rw [Metric.mem_closedBall, not_le]
    linarith [(abs_sub_lt_iff.mp habs_lt).2]

/-- Necessity of the metric-net property: if $A \subseteq \mathbb{R}^n$ satisfies
`Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A < ⊤`, then $A$ is a metric net in
$\mathbb{R}^n$. -/
theorem isNet_of_ghEDist_euclideanSpace_lt_top {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (hgh : Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A < ⊤) :
    Metric.IsNet A := by
  have hAne : A.Nonempty := Set.nonempty_coe_sort.mp (nonempty_of_ghEDist_lt_top hgh)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨a₀, ha₀⟩ := hAne
    have huniv : A = Set.univ := eq_univ_of_forall fun x ↦ by
      convert ha₀
      ext i
      exact Fin.elim0 i
    rw [huniv]
    exact Metric.isNet_univ
  · let B : Set (EuclideanSpace ℝ (Fin n)) := closure A
    have hBne : B.Nonempty := hAne.closure
    have hghB : Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) B < ⊤ := by
      have htri := Metric.realizationEGHDist_triangle (EuclideanSpace ℝ (Fin n)) A B
      rw [Metric.realizationEGHDist_self_closure A, add_zero] at htri
      exact htri.trans_lt hgh
    obtain ⟨N, c, hc, hcN, hcone⟩ := exists_mem_ballCone_annulus_of_ghEDist_lt_top hn hghB
    have hnetB : Metric.IsNet B := by
      by_contra hnotB
      have hNc_pos : 0 < (N : ℝ) - c := sub_pos.mpr hcN
      let r₀ : ℝ := 4 * ((N : ℝ) + c) ^ 2 / ((N : ℝ) - c) + 1
      have hr₀_pos : 0 < r₀ := by positivity
      have hne_univ : Metric.thicken r₀ B ≠ Set.univ := fun hcov ↦
        hnotB (Metric.isNet_iff.mpr ⟨r₀, hr₀_pos, hcov⟩)
      obtain ⟨x, hx_not⟩ : ∃ x : EuclideanSpace ℝ (Fin n), x ∉ Metric.thicken r₀ B := by
        by_contra! hall
        exact hne_univ (eq_univ_of_forall hall)
      let r : ℝ := Metric.infDist x B
      have hr₀_le_r : r₀ ≤ r := (Metric.le_infDist hBne).mpr fun b hb ↦ by
        by_contra hlt
        exact hx_not (Metric.mem_thicken.mpr ⟨b, hb, (not_le.mp hlt).le⟩)
      have hr_gt : 4 * ((N : ℝ) + c) ^ 2 / ((N : ℝ) - c) < r := by
        dsimp only [r₀] at hr₀_le_r
        linarith
      have hr_pos : 0 < r := hr₀_pos.trans_le hr₀_le_r
      obtain ⟨a, haB, ha_dist⟩ := IsClosed.exists_infDist_eq_dist isClosed_closure hBne x
      have hxa_norm : ‖x - a‖ = r := by
        rw [← dist_eq_norm, ← ha_dist]
      let u : EuclideanSpace ℝ (Fin n) := r⁻¹ • (x - a)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, hxa_norm,
          inv_mul_cancel₀ hr_pos.ne']
      have hx_eq : x - a = r • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      obtain ⟨y, hyB, hy_cone, -, hy_abs⟩ := hcone a haB u hu
      have hy_lo : (N : ℝ) - c ≤ ‖y - a‖ := by
        rw [← dist_eq_norm]
        linarith [(abs_sub_le_iff.mp hy_abs).2]
      have hy_hi : ‖y - a‖ ≤ (N : ℝ) + c := by
        rw [← dist_eq_norm]
        linarith [(abs_sub_le_iff.mp hy_abs).1]
      have hy_ball : y ∈ Metric.ball x r :=
        ballCone_inter_annulus_subset_ball hc hcN hu hx_eq hr_gt ⟨hy_cone, hy_lo, hy_hi⟩
      have hlt_r : dist x y < r := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hy_ball
      have hge_r : r ≤ dist x y := Metric.infDist_le_dist_of_mem hyB
      linarith
    rcases Metric.isNet_iff.mp hnetB with ⟨r, hr, hcovB⟩
    refine Metric.isNet_iff.mpr ⟨r + 1, by linarith, eq_univ_of_forall fun x ↦ ?_⟩
    rcases Metric.mem_thicken.mp (hcovB.symm.subset (mem_univ x)) with ⟨b, hbB, hxb⟩
    obtain ⟨a, haA, hba⟩ := Metric.mem_closure_iff.mp hbB 1 zero_lt_one
    exact Metric.mem_thicken.mpr ⟨a, haA, (dist_triangle x b a).trans (by linarith)⟩

end Necessity

/-! ### Headline Equivalences and Two-Dimensional Benchmarks -/

section MainTheoremAndBenchmarks

/-- **Main Theorem**: for any $n \in \mathbb{N}$ and any subset $A \subseteq \mathbb{R}^n$, the
extended Gromov–Hausdorff distance between $\mathbb{R}^n$ and $A$ is finite if and only if the
supremum radius `emptyBallSupRadius A` of closed balls in $\mathbb{R}^n \setminus A$ is finite. -/
theorem ghEDist_euclideanSpace_lt_top_iff_emptyBallSupRadius_lt_top (n : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A < ⊤ ↔ emptyBallSupRadius A < ⊤ := by
  rw [emptyBallSupRadius_lt_top_iff_isNet]
  exact ⟨isNet_of_ghEDist_euclideanSpace_lt_top, ghEDist_euclideanSpace_lt_top_of_isNet⟩

/-- **Metric-net characterization**: for any $n \in \mathbb{N}$ and any subset
$A \subseteq \mathbb{R}^n$, the extended Gromov–Hausdorff distance between $\mathbb{R}^n$ and $A$
is finite if and only if $A$ is an $\varepsilon$-net (`Metric.IsNet A`) in $\mathbb{R}^n$ for some
$\varepsilon > 0$. -/
theorem ghEDist_euclideanSpace_lt_top_iff_isNet (n : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.realizationEGHDist (EuclideanSpace ℝ (Fin n)) A < ⊤ ↔ Metric.IsNet A :=
  ⟨isNet_of_ghEDist_euclideanSpace_lt_top, ghEDist_euclideanSpace_lt_top_of_isNet⟩

/-- The integer lattice $\mathbb{Z}^2 = \{(m, k) \in \mathbb{R}^2 : m, k \in \mathbb{Z}\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarIntLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ m k : ℤ, x 0 = m ∧ x 1 = k}

/-- Equational unfolding of `planarIntLattice`. -/
theorem planarIntLattice_def :
    planarIntLattice = {x : EuclideanSpace ℝ (Fin 2) | ∃ m k : ℤ, x 0 = m ∧ x 1 = k} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.planarIntLattice`. -/
@[simp, grind =]
theorem mem_planarIntLattice_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarIntLattice ↔ ∃ m k : ℤ, x 0 = m ∧ x 1 = k :=
  Iff.rfl

/-- The planar integer lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$ is a metric net in
$\mathbb{R}^2$. -/
theorem isNet_planarIntLattice : Metric.IsNet planarIntLattice := by
  refine Metric.isNet_iff.mpr ⟨1, zero_lt_one, eq_univ_of_forall fun x ↦ ?_⟩
  let m : ℤ := round (x 0)
  let k : ℤ := round (x 1)
  let z : EuclideanSpace ℝ (Fin 2) := !₂[(m : ℝ), (k : ℝ)]
  have hz : z ∈ planarIntLattice := mem_planarIntLattice_iff.mpr ⟨m, k, rfl, rfl⟩
  refine Metric.mem_thicken.mpr ⟨z, hz, ?_⟩
  have hm : |x 0 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (x 0)
  have hk : |x 1 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (x 1)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h0 : dist (x 0) (z 0) = |x 0 - (m : ℝ)| := Real.dist_eq _ _
  have h1 : dist (x 1) (z 1) = |x 1 - (k : ℝ)| := Real.dist_eq _ _
  rw [h0, h1]
  have hsq : |x 0 - (m : ℝ)| ^ 2 + |x 1 - (k : ℝ)| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (x 0 - (m : ℝ)), abs_nonneg (x 1 - (k : ℝ))]
  exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one

/-- The planar integer lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$ has finite empty-ball
supremum radius. -/
theorem emptyBallSupRadius_planarIntLattice_lt_top :
    emptyBallSupRadius planarIntLattice < ⊤ :=
  emptyBallSupRadius_lt_top_iff_isNet.mpr isNet_planarIntLattice

/-- The planar integer lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$ has finite extended
Gromov–Hausdorff distance from $\mathbb{R}^2$. -/
theorem ghEDist_planarIntLattice_lt_top :
    Metric.realizationEGHDist (EuclideanSpace ℝ (Fin 2)) planarIntLattice < ⊤ :=
  (ghEDist_euclideanSpace_lt_top_iff_isNet 2 planarIntLattice).mpr isNet_planarIntLattice

/-- The horizontal coordinate axis $\{(x_0, x_1) \in \mathbb{R}^2 : x_1 = 0\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarFirstAxisLine : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 1 = 0}

/-- Equational unfolding of `planarFirstAxisLine`. -/
theorem planarFirstAxisLine_def :
    planarFirstAxisLine = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.planarFirstAxisLine`. -/
@[simp, grind =]
theorem mem_planarFirstAxisLine_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarFirstAxisLine ↔ x 1 = 0 :=
  Iff.rfl

/-- The horizontal coordinate axis in $\mathbb{R}^2$ is not a metric net. -/
theorem not_isNet_planarFirstAxisLine : ¬ Metric.IsNet planarFirstAxisLine := by
  intro hnet
  rcases Metric.isNet_iff.mp hnet with ⟨r, hr, hcov⟩
  let p : EuclideanSpace ℝ (Fin 2) := !₂[0, r + 1]
  rcases Metric.mem_thicken.mp (hcov.symm.subset (mem_univ p)) with ⟨y, hy, hdist⟩
  have hy1 : y 1 = 0 := mem_planarFirstAxisLine_iff.mp hy
  have hge : r + 1 ≤ dist p y := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hp1 : dist (p 1) (y 1) = r + 1 := by
      change dist (r + 1) (y 1) = r + 1
      rw [hy1, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    rw [hp1]
    have hsq : (r + 1) ^ 2 ≤ dist (p 0) (y 0) ^ 2 + (r + 1) ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    exact (Real.sqrt_sq (by linarith : 0 ≤ r + 1)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  linarith

/-- The horizontal coordinate axis in $\mathbb{R}^2$ admits arbitrarily large empty closed balls in
its complement (`emptyBallSupRadius planarFirstAxisLine = ⊤`). -/
theorem emptyBallSupRadius_planarFirstAxisLine_eq_top :
    emptyBallSupRadius planarFirstAxisLine = ⊤ := by
  by_contra hne
  exact not_isNet_planarFirstAxisLine
    (emptyBallSupRadius_lt_top_iff_isNet.mp (lt_top_iff_ne_top.mpr hne))

/-- Contrast with the infinite-dimensional $\ell^2$ hyperplane: in $\mathbb{R}^2$, the horizontal
coordinate axis lies at infinite extended Gromov–Hausdorff distance from $\mathbb{R}^2$. -/
theorem ghEDist_planarFirstAxisLine_eq_top :
    Metric.realizationEGHDist (EuclideanSpace ℝ (Fin 2)) planarFirstAxisLine = ⊤ := by
  by_contra hne
  exact not_isNet_planarFirstAxisLine
    ((ghEDist_euclideanSpace_lt_top_iff_isNet 2 planarFirstAxisLine).mp
      (lt_top_iff_ne_top.mpr hne))

end MainTheoremAndBenchmarks

end Papers.arxiv_2411_13539
