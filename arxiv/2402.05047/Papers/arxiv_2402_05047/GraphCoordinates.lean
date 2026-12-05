module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Yu, "On the log-hyperconvexity
   index of pseudoconvex Hölder domains in C^n", arXiv:2402.05047,
   https://arxiv.org/abs/2402.05047. Original paper copyright (c) 2025 Tianlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied. See
   Papers/arxiv_2402_05047/README.md. -/

public import PaperLib.Analysis.SeveralComplexVariables.Hyperconvexity.OkaBoundaryDistance

/-!
# Local Hölder Graph Coordinates and Shifted Pseudoconvex Graph Domains

This module develops the real-hyperplane coordinate splitting and shifted local Hölder graph
domains $\Omega_t$ from Section 2 of Tianlong Yu, *On the
log-hyperconvexity index of pseudoconvex Hölder domains in $\mathbb{C}^n$* (`arXiv:2402.05047`):

1. **Real-hyperplane splitting**: for $n \ge 1$, decomposes `EuclideanSpace ℂ (Fin n)` orthogonally
   over $\mathbb{R}$ into the real hyperplane `{w | imLast hn w = 0}` (`realHyperplaneProj`) and
   the imaginary normal axis spanned by `imagNormal`.
2. **Shifted local graph domains**: defines the base ball `holderBaseBall` and the shifted graph
   domains `holderGraphDomain` ($\Omega_t$), proves openness, characterizes the interior frontier
   inside $B(0, 10 r)$, and establishes pseudoconvexity and Oka boundary-distance
   plurisubharmonicity across shifts $|t| \le 10 r$.

## Main declarations

* `Papers.arxiv_2402_05047.imLast`, `Papers.arxiv_2402_05047.imagNormal`,
  `Papers.arxiv_2402_05047.realHyperplaneProj`,
  `Papers.arxiv_2402_05047.norm_sq_eq_realHyperplaneProj_add_imLast_sq`: orthogonal
  real-hyperplane splitting in `EuclideanSpace ℂ (Fin n)` ($1 \le n$).
* `Papers.arxiv_2402_05047.holderBaseBall`, `Papers.arxiv_2402_05047.holderGraphDomain`,
  `Papers.arxiv_2402_05047.isOpen_holderGraphDomain`,
  `Papers.arxiv_2402_05047.frontier_holderGraphDomain_inter_ball`: local base balls and shifted
  graph domains.
* `Papers.arxiv_2402_05047.isPseudoconvex_holderGraphDomain`,
  `Papers.arxiv_2402_05047.isPlurisubharmonicOn_neg_log_infDist_holderGraphDomain`:
  pseudoconvexity and boundary-distance plurisubharmonicity of shifted graph domains.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`), Section 2:
  - lines 85–93: `holderBaseBall`, `holderGraphDomain`,
    `isPseudoconvex_holderGraphDomain`.

## Formalization Notes

None.
-/

public section

open Complex Filter InnerProductSpace Metric Set
open scoped Topology

namespace Papers.arxiv_2402_05047

section GraphCoordinates

/-- Imaginary part of the last complex coordinate $z_{n - 1}$ of $z \in \mathbb{C}^n$ ($1 \le n$),
serving as the graph height coordinate $\mathrm{Im}\, z_n$. -/
def imLast {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (z.ofLp ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).im

/-- Explicit unfolding of `imLast`. -/
theorem imLast_def {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    imLast hn z = (z.ofLp ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).im := by
  rw [imLast]

@[simp, grind =]
theorem imLast_zero {n : ℕ} (hn : 1 ≤ n) :
    imLast hn (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  simp [imLast_def]

@[simp, grind =]
theorem imLast_add {n : ℕ} (hn : 1 ≤ n) (z w : EuclideanSpace ℂ (Fin n)) :
    imLast hn (z + w) = imLast hn z + imLast hn w := by
  simp [imLast_def]

@[simp, grind =]
theorem imLast_sub {n : ℕ} (hn : 1 ≤ n) (z w : EuclideanSpace ℂ (Fin n)) :
    imLast hn (z - w) = imLast hn z - imLast hn w := by
  simp [imLast_def]

@[simp, grind =]
theorem imLast_neg {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    imLast hn (-z) = -imLast hn z := by
  simp [imLast_def]

@[grind =]
theorem imLast_smul_ofReal {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    imLast hn ((c : ℂ) • z) = c * imLast hn z := by
  simp [imLast_def]

/-- Unit imaginary normal vector $(0, \dots, 0, i) \in \mathbb{C}^n$ ($1 \le n$). -/
noncomputable def imagNormal {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℂ (Fin n) :=
  Complex.I • EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℂ)

/-- Explicit unfolding of `imagNormal`. -/
theorem imagNormal_def {n : ℕ} (hn : 1 ≤ n) :
    imagNormal hn =
      Complex.I • EuclideanSpace.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (1 : ℂ) := by
  rw [imagNormal]

@[simp, grind =]
theorem norm_imagNormal {n : ℕ} (hn : 1 ≤ n) : ‖imagNormal hn‖ = 1 := by
  have hsq : ‖imagNormal hn‖ ^ 2 = 1 := by
    rw [imagNormal_def, EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  nlinarith [norm_nonneg (imagNormal hn)]

@[simp, grind =]
theorem imLast_imagNormal {n : ℕ} (hn : 1 ≤ n) : imLast hn (imagNormal hn) = 1 := by
  simp [imLast_def, imagNormal_def]

@[grind =]
theorem imLast_add_imagNormal {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    imLast hn (z + (t : ℂ) • imagNormal hn) = imLast hn z + t := by
  rw [imLast_add, imLast_smul_ofReal, imLast_imagNormal, mul_one]

/-- Orthogonal $\mathbb{R}$-linear projection of $z \in \mathbb{C}^n$ ($1 \le n$) onto the real
hyperplane $\{w \in \mathbb{C}^n \mid \mathrm{Im}\, w_{n - 1} = 0\} \cong \mathbb{C}^{n - 1} \times
\mathbb{R}$, zeroing out $\mathrm{Im}\, z_{n - 1}$. -/
noncomputable def realHyperplaneProj {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  z - (Complex.ofReal (imLast hn z)) • imagNormal hn

/-- Explicit unfolding of `realHyperplaneProj`. -/
theorem realHyperplaneProj_def {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    realHyperplaneProj hn z = z - (Complex.ofReal (imLast hn z)) • imagNormal hn := by
  rw [realHyperplaneProj]

@[simp, grind =]
theorem realHyperplaneProj_zero {n : ℕ} (hn : 1 ≤ n) :
    realHyperplaneProj hn (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  rw [realHyperplaneProj_def, imLast_zero, Complex.ofReal_zero, zero_smul, sub_zero]

@[simp, grind =]
theorem imLast_realHyperplaneProj {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    imLast hn (realHyperplaneProj hn z) = 0 := by
  rw [realHyperplaneProj_def, imLast_sub, imLast_smul_ofReal, imLast_imagNormal, mul_one, sub_self]

@[simp, grind =]
theorem realHyperplaneProj_imagNormal {n : ℕ} (hn : 1 ≤ n) :
    realHyperplaneProj hn (imagNormal hn) = 0 := by
  rw [realHyperplaneProj_def, imLast_imagNormal, Complex.ofReal_one, one_smul, sub_self]

theorem realHyperplaneProj_add {n : ℕ} (hn : 1 ≤ n) (z w : EuclideanSpace ℂ (Fin n)) :
    realHyperplaneProj hn (z + w) = realHyperplaneProj hn z + realHyperplaneProj hn w := by
  rw [realHyperplaneProj_def, realHyperplaneProj_def, realHyperplaneProj_def, imLast_add,
    Complex.ofReal_add, add_smul]
  abel

theorem realHyperplaneProj_sub {n : ℕ} (hn : 1 ≤ n) (z w : EuclideanSpace ℂ (Fin n)) :
    realHyperplaneProj hn (z - w) = realHyperplaneProj hn z - realHyperplaneProj hn w := by
  rw [realHyperplaneProj_def, realHyperplaneProj_def, realHyperplaneProj_def, imLast_sub,
    Complex.ofReal_sub, sub_smul]
  abel

theorem realHyperplaneProj_smul_ofReal {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    realHyperplaneProj hn ((c : ℂ) • z) = (c : ℂ) • realHyperplaneProj hn z := by
  rw [realHyperplaneProj_def, realHyperplaneProj_def, imLast_smul_ofReal, Complex.ofReal_mul,
    smul_sub, mul_smul]

@[grind =]
theorem realHyperplaneProj_add_imagNormal {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n))
    (t : ℝ) :
    realHyperplaneProj hn (z + (t : ℂ) • imagNormal hn) = realHyperplaneProj hn z := by
  rw [realHyperplaneProj_add, realHyperplaneProj_smul_ofReal, realHyperplaneProj_imagNormal,
    smul_zero, add_zero]

theorem realHyperplaneProj_eq_self_of_imLast_eq_zero {n : ℕ} {hn : 1 ≤ n}
    {z : EuclideanSpace ℂ (Fin n)} (hz : imLast hn z = 0) :
    realHyperplaneProj hn z = z := by
  rw [realHyperplaneProj_def, hz, Complex.ofReal_zero, zero_smul, sub_zero]

@[simp, grind =]
theorem realHyperplaneProj_idem {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    realHyperplaneProj hn (realHyperplaneProj hn z) = realHyperplaneProj hn z :=
  realHyperplaneProj_eq_self_of_imLast_eq_zero (imLast_realHyperplaneProj hn z)

/-- Orthogonal Pythagorean decomposition
$\|z\|^2 = \|\mathrm{realHyperplaneProj}(z)\|^2 + (\mathrm{Im}\, z_{n - 1})^2$ on $\mathbb{C}^n$. -/
theorem norm_sq_eq_realHyperplaneProj_add_imLast_sq {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ‖realHyperplaneProj hn z‖ ^ 2 + imLast hn z ^ 2 := by
  let k : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hrest : ∑ i ∈ Finset.univ.erase k, ‖(realHyperplaneProj hn z).ofLp i‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase k, ‖z.ofLp i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Finset.ne_of_mem_erase hi
    have hcoord_i : (realHyperplaneProj hn z).ofLp i = z.ofLp i := by
      simp [realHyperplaneProj_def, imagNormal_def, hik]
    rw [hcoord_i]
  have hk : ‖(realHyperplaneProj hn z).ofLp k‖ ^ 2 + imLast hn z ^ 2 = ‖z.ofLp k‖ ^ 2 := by
    have hcoord : (realHyperplaneProj hn z).ofLp k = ((z.ofLp k).re : ℂ) := by
      simp only [realHyperplaneProj_def, imLast_def, imagNormal_def, k]
      apply Complex.ext <;> simp
    rw [hcoord, imLast_def, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq, k]
  linarith

theorem norm_realHyperplaneProj_le {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    ‖realHyperplaneProj hn z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_eq_realHyperplaneProj_add_imLast_sq hn z
  nlinarith [norm_nonneg z, norm_nonneg (realHyperplaneProj hn z), sq_nonneg (imLast hn z)]

theorem abs_imLast_le_norm {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    |imLast hn z| ≤ ‖z‖ := by
  have hsq := norm_sq_eq_realHyperplaneProj_add_imLast_sq hn z
  have habs : |imLast hn z| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg ‖realHyperplaneProj hn z‖]
  nlinarith [abs_nonneg (imLast hn z), norm_nonneg z]

theorem dist_realHyperplaneProj_le {n : ℕ} (hn : 1 ≤ n) (z w : EuclideanSpace ℂ (Fin n)) :
    dist (realHyperplaneProj hn z) (realHyperplaneProj hn w) ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← realHyperplaneProj_sub]
  exact norm_realHyperplaneProj_le hn (z - w)

theorem abs_imLast_sub_le_dist {n : ℕ} (hn : 1 ≤ n) (z w : EuclideanSpace ℂ (Fin n)) :
    |imLast hn z - imLast hn w| ≤ dist z w := by
  rw [dist_eq_norm, ← imLast_sub]
  exact abs_imLast_le_norm hn (z - w)

theorem continuous_imLast {n : ℕ} (hn : 1 ≤ n) : Continuous (imLast hn) :=
  (LipschitzWith.mk_one (abs_imLast_sub_le_dist hn)).continuous

theorem continuous_realHyperplaneProj {n : ℕ} (hn : 1 ≤ n) :
    Continuous (realHyperplaneProj hn) :=
  (LipschitzWith.mk_one (dist_realHyperplaneProj_le hn)).continuous

/-- Open Euclidean ball of radius $R$ inside the real hyperplane
$\{w \in \mathbb{C}^n \mid \mathrm{Im}\, w_{n - 1} = 0\}$, representing
$\{(z', x_n) \in \mathbb{C}^{n - 1} \times \mathbb{R} \mid |z'|^2 + x_n^2 < R^2\}$. -/
def holderBaseBall {n : ℕ} (hn : 1 ≤ n) (R : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {w ∈ Metric.ball 0 R | imLast hn w = 0}

/-- Explicit unfolding of `holderBaseBall`. -/
theorem holderBaseBall_def {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    holderBaseBall hn R = {w ∈ Metric.ball 0 R | imLast hn w = 0} := by
  rw [holderBaseBall]

@[simp, grind =]
theorem mem_holderBaseBall_iff {n : ℕ} {hn : 1 ≤ n} {R : ℝ} {w : EuclideanSpace ℂ (Fin n)} :
    w ∈ holderBaseBall hn R ↔ w ∈ Metric.ball 0 R ∧ imLast hn w = 0 := by
  rw [holderBaseBall]
  rfl

theorem realHyperplaneProj_mem_holderBaseBall {n : ℕ} {hn : 1 ≤ n} {R : ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 R) :
    realHyperplaneProj hn z ∈ holderBaseBall hn R :=
  mem_holderBaseBall_iff.mpr
    ⟨mem_ball_zero_iff.mpr ((norm_realHyperplaneProj_le hn z).trans_lt (mem_ball_zero_iff.mp hz)),
      imLast_realHyperplaneProj hn z⟩

/-- Shifted local graph domain
$\Omega_t = \{z \in B(0, 10 r) \mid \mathrm{Im}\, z_{n - 1} < g(\mathrm{realHyperplaneProj}(z)) +
t\}$ in $\mathbb{C}^n$ ($1 \le n$). -/
def holderGraphDomain {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (g : EuclideanSpace ℂ (Fin n) → ℝ)
    (t : ℝ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z ∈ Metric.ball 0 (10 * r) | imLast hn z < g (realHyperplaneProj hn z) + t}

/-- Explicit unfolding of `holderGraphDomain`. -/
theorem holderGraphDomain_def {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (g : EuclideanSpace ℂ (Fin n) → ℝ)
    (t : ℝ) :
    holderGraphDomain hn r g t =
      {z ∈ Metric.ball 0 (10 * r) | imLast hn z < g (realHyperplaneProj hn z) + t} := by
  rw [holderGraphDomain]

@[simp, grind =]
theorem mem_holderGraphDomain_iff {n : ℕ} {hn : 1 ≤ n} {r : ℝ}
    {g : EuclideanSpace ℂ (Fin n) → ℝ} {t : ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ holderGraphDomain hn r g t ↔
      z ∈ Metric.ball 0 (10 * r) ∧ imLast hn z < g (realHyperplaneProj hn z) + t := by
  rw [holderGraphDomain]
  rfl

theorem holderGraphDomain_subset_ball {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin n) → ℝ) (t : ℝ) :
    holderGraphDomain hn r g t ⊆ Metric.ball 0 (10 * r) :=
  fun _ hz ↦ (mem_holderGraphDomain_iff.mp hz).1

theorem holderGraphDomain_mono_shift {n : ℕ} {hn : 1 ≤ n} {r : ℝ}
    {g : EuclideanSpace ℂ (Fin n) → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    holderGraphDomain hn r g t₁ ⊆ holderGraphDomain hn r g t₂ := fun _ hz ↦ by
  obtain ⟨hb, hlt⟩ := mem_holderGraphDomain_iff.mp hz
  exact mem_holderGraphDomain_iff.mpr ⟨hb, by linarith⟩

/-- If $g$ is continuous on `holderBaseBall hn (10 * r)`, then `holderGraphDomain hn r g t` is open
for every shift $t \in \mathbb{R}$. -/
theorem isOpen_holderGraphDomain {n : ℕ} {hn : 1 ≤ n} {r : ℝ}
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (holderBaseBall hn (10 * r)))
    (t : ℝ) :
    IsOpen (holderGraphDomain hn r g t) := by
  have hcont : ContinuousOn (fun z ↦ imLast hn z - (g (realHyperplaneProj hn z) + t))
      (Metric.ball 0 (10 * r)) :=
    (continuous_imLast hn).continuousOn.sub
      ((hg.comp (continuous_realHyperplaneProj hn).continuousOn
        fun _ hz ↦ realHyperplaneProj_mem_holderBaseBall hz).add continuousOn_const)
  have heq : holderGraphDomain hn r g t =
      Metric.ball 0 (10 * r) ∩
        (fun z ↦ imLast hn z - (g (realHyperplaneProj hn z) + t)) ⁻¹' Set.Iio 0 := by
    ext z
    simp [holderGraphDomain_def]
  rw [heq]
  exact hcont.isOpen_inter_preimage isOpen_ball isOpen_Iio

/-- Inside the ambient ball $B(0, 10 r)$, the frontier of `holderGraphDomain hn r g t` coincides
with the shifted graph
$\{z \in B(0, 10 r) \mid \mathrm{Im}\, z_{n - 1} = g(\mathrm{realHyperplaneProj}(z)) + t\}$. -/
theorem frontier_holderGraphDomain_inter_ball {n : ℕ} {hn : 1 ≤ n} {r : ℝ}
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (holderBaseBall hn (10 * r)))
    (t : ℝ) :
    frontier (holderGraphDomain hn r g t) ∩ Metric.ball 0 (10 * r) =
      {z ∈ Metric.ball 0 (10 * r) | imLast hn z = g (realHyperplaneProj hn z) + t} := by
  have hopen := isOpen_holderGraphDomain hg t
  have hg_ball : ContinuousOn (fun w ↦ g (realHyperplaneProj hn w) + t)
      (Metric.ball 0 (10 * r)) :=
    (hg.comp (continuous_realHyperplaneProj hn).continuousOn
      fun _ hz ↦ realHyperplaneProj_mem_holderBaseBall hz).add continuousOn_const
  ext z
  simp only [mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz_fr, hz_b⟩
    rw [hopen.frontier_eq] at hz_fr
    obtain ⟨hz_cl, hz_not⟩ := hz_fr
    have hge : g (realHyperplaneProj hn z) + t ≤ imLast hn z := by
      by_contra! hlt
      exact hz_not (mem_holderGraphDomain_iff.mpr ⟨hz_b, hlt⟩)
    have hne : (𝓝[holderGraphDomain hn r g t] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have hcont_at : ContinuousAt (fun w ↦ imLast hn w - (g (realHyperplaneProj hn w) + t)) z :=
      (continuous_imLast hn).continuousAt.sub (hg_ball.continuousAt (isOpen_ball.mem_nhds hz_b))
    have hle_zero : imLast hn z - (g (realHyperplaneProj hn z) + t) ≤ 0 :=
      le_of_tendsto (hcont_at.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun w (hw : w ∈ holderGraphDomain hn r g t) ↦
          sub_nonpos.mpr (mem_holderGraphDomain_iff.mp hw).2.le)
    exact ⟨hz_b, le_antisymm (sub_nonpos.mp hle_zero) hge⟩
  · rintro ⟨hz_b, hz_eq⟩
    refine ⟨?_, hz_b⟩
    rw [hopen.frontier_eq]
    refine ⟨mem_closure_iff_nhds.mpr fun W hW ↦ ?_,
      fun hz_mem ↦ ((mem_holderGraphDomain_iff.mp hz_mem).2.ne hz_eq).elim⟩
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
    have hz_norm : ‖z‖ < 10 * r := mem_ball_zero_iff.mp hz_b
    let δ : ℝ := min (ε / 2) ((10 * r - ‖z‖) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hz_norm))
    let w : EuclideanSpace ℂ (Fin n) := z + ((-δ : ℝ) : ℂ) • imagNormal hn
    have hw_dist : dist w z < ε := by
      have hsub : w - z = ((-δ : ℝ) : ℂ) • imagNormal hn := add_sub_cancel_left _ _
      rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos hδ_pos, norm_imagNormal, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hw_ball : w ∈ Metric.ball 0 (10 * r) := by
      rw [mem_ball_zero_iff]
      have htri : ‖w‖ ≤ ‖z‖ + ‖((-δ : ℝ) : ℂ) • imagNormal hn‖ := norm_add_le _ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos,
        norm_imagNormal, mul_one] at htri
      linarith [min_le_right (ε / 2) ((10 * r - ‖z‖) / 2)]
    refine ⟨w, hεW hw_dist, mem_holderGraphDomain_iff.mpr ⟨hw_ball, ?_⟩⟩
    dsimp only [w]
    rw [imLast_add_imagNormal, realHyperplaneProj_add_imagNormal, hz_eq]
    linarith

/-- When $0 < r$, $g(0) = 0$, and $0 \le t$, `holderGraphDomain hn r g t` is nonempty. -/
theorem nonempty_holderGraphDomain {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (holderGraphDomain hn r g t).Nonempty := by
  refine ⟨((-r : ℝ) : ℂ) • imagNormal hn, mem_holderGraphDomain_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos hr, norm_imagNormal, mul_one]
    linarith
  · rw [imLast_smul_ofReal, imLast_imagNormal, mul_one, realHyperplaneProj_smul_ofReal,
      realHyperplaneProj_imagNormal, smul_zero, hg0]
    linarith

/-- Every local graph domain `holderGraphDomain hn r g t` in $\mathbb{C}^n$ ($1 \le n$) is a proper
subset of `Set.univ`. -/
theorem holderGraphDomain_ne_univ {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (g : EuclideanSpace ℂ (Fin n) → ℝ) (t : ℝ) :
    holderGraphDomain hn r g t ≠ Set.univ := by
  let R : ℝ := max 1 (10 * r + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  intro huniv
  have hmem : (R : ℂ) • imagNormal hn ∈ holderGraphDomain hn r g t := huniv ▸ mem_univ _
  have hlt : ‖(R : ℂ) • imagNormal hn‖ < 10 * r :=
    mem_ball_zero_iff.mp (mem_holderGraphDomain_iff.mp hmem).1
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, norm_imagNormal,
    mul_one] at hlt
  linarith [le_max_right 1 (10 * r + 1)]

/-- **Pseudoconvexity of shifted local graph domains.** If the unshifted graph domain on the
doubled ball `holderGraphDomain hn (2 * r) g 0` is pseudoconvex ($r > 0$), then for every shift
$t$ with $|t| \le 10 r$, `holderGraphDomain hn r g t` is pseudoconvex. -/
theorem isPseudoconvex_holderGraphDomain {n : ℕ} {hn : 1 ≤ n} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hpsc : IsPseudoconvex (holderGraphDomain hn (2 * r) g 0))
    {t : ℝ} (ht : |t| ≤ 10 * r) :
    IsPseudoconvex (holderGraphDomain hn r g t) := by
  let c : EuclideanSpace ℂ (Fin n) := (t : ℂ) • imagNormal hn
  let T : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ z + c
  let S : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ z - c
  let Ω₂ : Set (EuclideanSpace ℂ (Fin n)) := holderGraphDomain hn (2 * r) g 0
  have hST : ∀ w, S (T w) = w := fun w ↦ add_sub_cancel_right w c
  have hTS : ∀ z, T (S z) = z := fun z ↦ sub_add_cancel z c
  have hT_bihol : IsBiholomorphicOn T Ω₂ (T '' Ω₂) :=
    IsBiholomorphicOn.of_inv
      ((differentiableOn_id (𝕜 := ℂ)).add (differentiableOn_const c))
      ((differentiableOn_id (𝕜 := ℂ)).sub (differentiableOn_const c))
      (mapsTo_image T Ω₂)
      (by rintro _ ⟨w, hw, rfl⟩; change S (T w) ∈ Ω₂; rw [hST w]; exact hw)
      (fun w _ ↦ hST w)
      (fun z _ ↦ hTS z)
  have hT_open : IsOpen (T '' Ω₂) := by
    have hpre : T '' Ω₂ = S ⁻¹' Ω₂ := by
      ext z
      simp only [mem_image, mem_preimage]
      exact ⟨by rintro ⟨w, hw, rfl⟩; rw [hST w]; exact hw, fun hz ↦ ⟨S z, hz, hTS z⟩⟩
    rw [hpre]
    exact hpsc.isOpen.preimage (continuous_id.sub continuous_const)
  have hT_psc : IsPseudoconvex (T '' Ω₂) :=
    (hT_bihol.isPseudoconvex_iff hpsc.isOpen hT_open).mp hpsc
  have hball_psc : IsPseudoconvex (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (10 * r)) :=
    isPseudoconvex_ball_euclideanSpace 0 (by positivity)
  have heq : holderGraphDomain hn r g t = Metric.ball 0 (10 * r) ∩ T '' Ω₂ := by
    ext z
    simp only [mem_holderGraphDomain_iff, mem_inter_iff, mem_image, Ω₂, T]
    constructor
    · rintro ⟨hz_b, hz_lt⟩
      refine ⟨hz_b, z - c, ?_, sub_add_cancel z c⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff] at hz_b ⊢
        have htri : ‖z - c‖ ≤ ‖z‖ + ‖c‖ := norm_sub_le z c
        have hcnorm : ‖c‖ = |t| := by
          dsimp only [c]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_imagNormal, mul_one]
        linarith
      · have hsub_eq : z - c = z + ((-t : ℝ) : ℂ) • imagNormal hn := by
          dsimp only [c]
          rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
        rw [hsub_eq, imLast_add_imagNormal, realHyperplaneProj_add_imagNormal]
        linarith
    · rintro ⟨hz_b, w, hw_mem, rfl⟩
      obtain ⟨_, hw_lt⟩ := mem_holderGraphDomain_iff.mp hw_mem
      refine ⟨hz_b, ?_⟩
      dsimp only [c]
      rw [imLast_add_imagNormal, realHyperplaneProj_add_imagNormal]
      linarith
  rw [heq]
  exact hball_psc.inter hT_psc

/-- **Oka boundary-distance plurisubharmonicity on shifted local graph domains.** When $0 < r$,
$g(0) = 0$, $0 \le t \le 10 r$, and `holderGraphDomain hn (2 * r) g 0` is pseudoconvex, the
negative log-distance `z ↦ -Real.log (Metric.infDist z (frontier (holderGraphDomain hn r g t)))` is
continuous and plurisubharmonic on `holderGraphDomain hn r g t`. -/
theorem isPlurisubharmonicOn_neg_log_infDist_holderGraphDomain {n : ℕ} {hn : 1 ≤ n} {r : ℝ}
    (hr : 0 < r) {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg0 : g 0 = 0)
    (hpsc : IsPseudoconvex (holderGraphDomain hn (2 * r) g 0))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 10 * r) :
    ContinuousOn
      (fun z ↦ -Real.log (Metric.infDist z (frontier (holderGraphDomain hn r g t))))
      (holderGraphDomain hn r g t) ∧
    IsPlurisubharmonicOn
      (fun z ↦
        ((-Real.log (Metric.infDist z (frontier (holderGraphDomain hn r g t))) : ℝ) : EReal))
      (holderGraphDomain hn r g t) :=
  (isPseudoconvex_holderGraphDomain hr hpsc (by rw [abs_of_nonneg ht0]; exact ht))
    |>.isPlurisubharmonicOn_neg_log_infDist_frontier
      (nonempty_holderGraphDomain hr hg0 ht0) (holderGraphDomain_ne_univ hn r g t)

end GraphCoordinates

end Papers.arxiv_2402_05047
