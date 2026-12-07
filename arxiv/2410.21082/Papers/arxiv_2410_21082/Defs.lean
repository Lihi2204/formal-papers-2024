module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, E. A. Sánchez Pérez, S. Sanjuan,
   "Eccentric $p-$summing Lipschitz operators and integral inequalities on metric spaces and
   graphs", arXiv:2410.21082, https://arxiv.org/abs/2410.21082. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Eccentric Pseudometrics, Sequence Proximities, and Eccentric $p$-Summing Operators

Core definitions and foundational properties for the formalization of
R. Arnau, E. A. Sánchez Pérez, and S. Sanjuan,
*Eccentric $p$-summing Lipschitz operators and integral inequalities on metric spaces and graphs*,
`arXiv:2410.21082v1`.

## Main declarations

* `Papers.arxiv_2410_21082.eccentricDist`: the eccentric pseudodistance
  $\widehat{d}_S(x_1, x_2) = \sup_{y \in S} \lvert d(x_1, y) - d(x_2, y) \rvert$ relative to
  $S \subseteq M$.
* `Papers.arxiv_2410_21082.eccentricPseudoMetricSpace`: the `PseudoMetricSpace` structure
  induced by $\widehat{d}_S$ on a pseudometric space $M$ for any nonempty subset $S \subseteq M$.
* `Papers.arxiv_2410_21082.distDiffFunc`: the pointed distance-difference functional
  $f_y(x) = d(x, y) - d(y, z)$ in the unit ball of $\mathrm{Lip}_0(M)$.
* `Papers.arxiv_2410_21082.seqAbsClose`, `Papers.arxiv_2410_21082.seqWeakClose`,
  `Papers.arxiv_2410_21082.seqEccClose`: finite-sequence proximity functionals $D_{p,ac}$,
  $D_{p,wc}$, and $D^S_{p,cc}$.
* `Papers.arxiv_2410_21082.infSeqAbsClose`, `Papers.arxiv_2410_21082.infSeqWeakClose`,
  `Papers.arxiv_2410_21082.infSeqEccClose`: extended-nonnegative-real proximity functionals for
  infinite sequences.
* `Papers.arxiv_2410_21082.IsEccentricPSummingOn`,
  `Papers.arxiv_2410_21082.IsEccentricallyPApproximatingOn`, and their Lipschitz consequences.

## Source correspondence

* Section 1 (`arXiv:2410.21082v1`, lines 116–218): definitions of $\widehat{d}_S$,
  Remark 1.1 ($f_y \in B_{M^\#}$), $D_{p,ac}$, $D_{p,wc}$, $D^S_{p,cc}$, eccentric $p$-summing
  operators, and eccentrically $p$-approximating operators.
* Section 3 (`arXiv:2410.21082v1`, lines 308–310): remark that eccentric $p$-summing and
  eccentrically $p$-approximating operators are Lipschitz.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2410_21082

section EccentricDist

variable {M : Type*} [PseudoMetricSpace M]

/-- The eccentric pseudodistance $\widehat{d}_S(x_1, x_2) = \sup_{y \in S} |d(x_1, y) - d(x_2, y)|$
associated to a subset $S \subseteq M$ of a pseudometric space. -/
@[expose]
noncomputable def eccentricDist (S : Set M) (x₁ x₂ : M) : ℝ :=
  sSup (Set.range fun y : S ↦ |dist x₁ y.1 - dist x₂ y.1|)

lemma eccentricDist_def (S : Set M) (x₁ x₂ : M) :
    eccentricDist S x₁ x₂ = sSup (Set.range fun y : S ↦ |dist x₁ y.1 - dist x₂ y.1|) := rfl

lemma bddAbove_range_abs_dist_sub (S : Set M) (x₁ x₂ : M) :
    BddAbove (Set.range fun y : S ↦ |dist x₁ y.1 - dist x₂ y.1|) :=
  ⟨dist x₁ x₂, by
    rintro _ ⟨y, rfl⟩
    exact abs_dist_sub_le x₁ x₂ y.1⟩

lemma eccentricDist_le_dist {S : Set M} (hS : S.Nonempty) (x₁ x₂ : M) :
    eccentricDist S x₁ x₂ ≤ dist x₁ x₂ := by
  have : Nonempty S := hS.to_subtype
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact abs_dist_sub_le x₁ x₂ y.1

lemma abs_dist_sub_le_eccentricDist {S : Set M} {y : M} (hy : y ∈ S) (x₁ x₂ : M) :
    |dist x₁ y - dist x₂ y| ≤ eccentricDist S x₁ x₂ :=
  le_csSup (bddAbove_range_abs_dist_sub S x₁ x₂) ⟨⟨y, hy⟩, rfl⟩

lemma eccentricDist_nonneg {S : Set M} (hS : S.Nonempty) (x₁ x₂ : M) :
    0 ≤ eccentricDist S x₁ x₂ := by
  obtain ⟨y, hy⟩ := hS
  exact (abs_nonneg _).trans (abs_dist_sub_le_eccentricDist hy x₁ x₂)

@[simp]
lemma eccentricDist_self (S : Set M) (x : M) : eccentricDist S x x = 0 := by
  by_cases hS : S.Nonempty
  · have : Nonempty S := hS.to_subtype
    simp [eccentricDist_def]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    have hempty : (Set.range fun y : (∅ : Set M) ↦ |dist x y.1 - dist x y.1|) = ∅ :=
      Set.range_eq_empty _
    rw [eccentricDist_def, hempty, Real.sSup_empty]

lemma eccentricDist_comm (S : Set M) (x₁ x₂ : M) :
    eccentricDist S x₁ x₂ = eccentricDist S x₂ x₁ := by
  simp only [eccentricDist_def, abs_sub_comm]

lemma eccentricDist_triangle {S : Set M} (hS : S.Nonempty) (x₁ x₂ x₃ : M) :
    eccentricDist S x₁ x₃ ≤ eccentricDist S x₁ x₂ + eccentricDist S x₂ x₃ := by
  have : Nonempty S := hS.to_subtype
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  calc
    |dist x₁ y.1 - dist x₃ y.1|
        ≤ |dist x₁ y.1 - dist x₂ y.1| + |dist x₂ y.1 - dist x₃ y.1| := abs_sub_le _ _ _
    _ ≤ eccentricDist S x₁ x₂ + eccentricDist S x₂ x₃ :=
        add_le_add (abs_dist_sub_le_eccentricDist y.2 x₁ x₂)
          (abs_dist_sub_le_eccentricDist y.2 x₂ x₃)

lemma eccentricDist_mono {S T : Set M} (hS : S.Nonempty) (hST : S ⊆ T) (x₁ x₂ : M) :
    eccentricDist S x₁ x₂ ≤ eccentricDist T x₁ x₂ := by
  have : Nonempty S := hS.to_subtype
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact abs_dist_sub_le_eccentricDist (hST y.2) x₁ x₂

/-- When $S = M$, the eccentric pseudodistance $\widehat{d}_M$ coincides with $d$. -/
@[simp]
theorem eccentricDist_univ (x₁ x₂ : M) : eccentricDist (Set.univ : Set M) x₁ x₂ = dist x₁ x₂ := by
  apply le_antisymm
  · exact eccentricDist_le_dist ⟨x₁, Set.mem_univ x₁⟩ x₁ x₂
  · calc
      dist x₁ x₂ = |dist x₁ x₂ - dist x₂ x₂| := by simp [abs_of_nonneg dist_nonneg]
      _ ≤ eccentricDist Set.univ x₁ x₂ := abs_dist_sub_le_eccentricDist (Set.mem_univ x₂) x₁ x₂

/-- The `PseudoMetricSpace` structure on $M$ induced by $\widehat{d}_S$ for any nonempty
subset $S \subseteq M$. -/
@[expose, instance_reducible]
noncomputable def eccentricPseudoMetricSpace (S : Set M) (hS : S.Nonempty) :
    PseudoMetricSpace M where
  dist := eccentricDist S
  dist_self := eccentricDist_self S
  dist_comm := eccentricDist_comm S
  dist_triangle := eccentricDist_triangle hS
  edist_dist x y := by
    simp only [ENNReal.ofReal_eq_coe_nnreal (eccentricDist_nonneg hS x y)]

/-- Section 1 example: on $\mathbb{R}$ with $S = \{0\}$, $\widehat{d}_{\{0\}}(1/2, -1/2) = 0$
even though $1/2 \ne -1/2$, showing that $\widehat{d}_S$ need not be a metric. -/
theorem eccentricDist_singleton_zero_half :
    eccentricDist ({0} : Set ℝ) (1 / 2 : ℝ) (-1 / 2 : ℝ) = 0 := by
  have hrange :
      (Set.range fun y : ({0} : Set ℝ) ↦ |dist (1 / 2 : ℝ) y.1 - dist (-1 / 2 : ℝ) y.1|) =
        {0} := by
    ext r
    simp only [Set.mem_range, Subtype.exists, Set.mem_singleton_iff, exists_prop,
      exists_eq_left, Real.dist_eq, sub_zero]
    norm_num [eq_comm]
  rw [eccentricDist_def, hrange, csSup_singleton]

/-- The pointed distance-difference functional $f_y(x) = d(x, y) - d(y, z)$ associated to a
point $y \in M$ and basepoint $z \in M$ (Remark 1.1). -/
@[expose]
def distDiffFunc (z y x : M) : ℝ :=
  dist x y - dist y z

lemma distDiffFunc_def (z y x : M) : distDiffFunc z y x = dist x y - dist y z := rfl

@[simp]
lemma distDiffFunc_base (z y : M) : distDiffFunc z y z = 0 := by
  simp [distDiffFunc, dist_comm]

lemma lipschitzWith_distDiffFunc (z y : M) : LipschitzWith 1 (distDiffFunc z y) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, distDiffFunc, sub_sub_sub_cancel_right]
  exact abs_dist_sub_le x₁ x₂ y

end EccentricDist

section SequenceProximity

variable {M : Type*} [PseudoMetricSpace M]

/-- The $p$-absolutely close functional
$D_{p,ac}((x^1_i)_{i=1}^n, (x^2_i)_{i=1}^n) = (\sum_{i=1}^n d(x^1_i, x^2_i)^p)^{1/p}$. -/
@[expose]
noncomputable def seqAbsClose (p : ℝ) {n : ℕ} (x₁ x₂ : Fin n → M) : ℝ :=
  (∑ i, dist (x₁ i) (x₂ i) ^ p) ^ (1 / p)

lemma seqAbsClose_def (p : ℝ) {n : ℕ} (x₁ x₂ : Fin n → M) :
    seqAbsClose p x₁ x₂ = (∑ i, dist (x₁ i) (x₂ i) ^ p) ^ (1 / p) := rfl

lemma seqAbsClose_nonneg (p : ℝ) {n : ℕ} (x₁ x₂ : Fin n → M) : 0 ≤ seqAbsClose p x₁ x₂ :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) _

/-- The $p$-weakly close functional
$D_{p,wc}((x^1_i)_{i=1}^n, (x^2_i)_{i=1}^n) =
\sup_{f \in B_{M^\#}} (\sum_{i=1}^n |f(x^1_i) - f(x^2_i)|^p)^{1/p}$.
Since $f(x^1_i) - f(x^2_i)$ is invariant under additive constants, the supremum over $B_{M^\#}$
coincides with the supremum over all $1$-Lipschitz real functions on $M$. -/
@[expose]
noncomputable def seqWeakClose (p : ℝ) {n : ℕ} (x₁ x₂ : Fin n → M) : ℝ :=
  sSup (Set.range fun f : {f : M → ℝ // LipschitzWith 1 f} ↦
    (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p))

lemma seqWeakClose_def (p : ℝ) {n : ℕ} (x₁ x₂ : Fin n → M) :
    seqWeakClose p x₁ x₂ = sSup (Set.range fun f : {f : M → ℝ // LipschitzWith 1 f} ↦
      (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p)) := rfl

/-- The $S$-relative $p$-eccentrically close functional
$D^S_{p,cc}((x^1_i)_{i=1}^n, (x^2_i)_{i=1}^n) =
\sup_{y \in S} (\sum_{i=1}^n |d(x^1_i, y) - d(x^2_i, y)|^p)^{1/p}$. -/
@[expose]
noncomputable def seqEccClose (p : ℝ) (S : Set M) {n : ℕ} (x₁ x₂ : Fin n → M) : ℝ :=
  sSup (Set.range fun y : S ↦ (∑ i, |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p))

lemma seqEccClose_def (p : ℝ) (S : Set M) {n : ℕ} (x₁ x₂ : Fin n → M) :
    seqEccClose p S x₁ x₂ =
      sSup (Set.range fun y : S ↦ (∑ i, |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p)) := rfl

lemma bddAbove_seqWeakClose {p : ℝ} (hp : 0 < p) {n : ℕ} (x₁ x₂ : Fin n → M) :
    BddAbove (Set.range fun f : {f : M → ℝ // LipschitzWith 1 f} ↦
      (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p)) := by
  refine ⟨seqAbsClose p x₁ x₂, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hf := lipschitzWith_iff_dist_le_mul.mp f.2
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_
    (one_div_nonneg.mpr hp.le)
  refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
  simpa [Real.dist_eq] using hf (x₁ i) (x₂ i)

lemma bddAbove_seqEccClose {p : ℝ} (hp : 0 < p) (S : Set M) {n : ℕ} (x₁ x₂ : Fin n → M) :
    BddAbove (Set.range fun y : S ↦
      (∑ i, |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p)) := by
  refine ⟨seqAbsClose p x₁ x₂, ?_⟩
  rintro _ ⟨y, rfl⟩
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_
    (one_div_nonneg.mpr hp.le)
  refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
  exact abs_dist_sub_le (x₁ i) (x₂ i) y.1

lemma seqWeakClose_nonneg {p : ℝ} (hp : 0 < p) {n : ℕ} (x₁ x₂ : Fin n → M) :
    0 ≤ seqWeakClose p x₁ x₂ := by
  let f₀ : {f : M → ℝ // LipschitzWith 1 f} :=
    ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one⟩
  calc
    (0 : ℝ) ≤ (∑ i : Fin n, |f₀.1 (x₁ i) - f₀.1 (x₂ i)| ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    _ ≤ seqWeakClose p x₁ x₂ := le_csSup (bddAbove_seqWeakClose hp x₁ x₂) ⟨f₀, rfl⟩

lemma seqEccClose_nonneg {p : ℝ} (hp : 0 < p) {S : Set M} (hS : S.Nonempty)
    {n : ℕ} (x₁ x₂ : Fin n → M) :
    0 ≤ seqEccClose p S x₁ x₂ := by
  obtain ⟨y, hy⟩ := hS
  calc
    (0 : ℝ) ≤ (∑ i : Fin n, |dist (x₁ i) y - dist (x₂ i) y| ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    _ ≤ seqEccClose p S x₁ x₂ := le_csSup (bddAbove_seqEccClose hp S x₁ x₂) ⟨⟨y, hy⟩, rfl⟩

/-- The infinite-sequence $p$-absolutely close quantity
$D_{p,ac}((x^1_i)_{i=1}^\infty, (x^2_i)_{i=1}^\infty) = (\sum_{i=0}^\infty d(x^1_i, x^2_i)^p)^{1/p}$
valued in $\mathbb{R}_{\ge 0}^\infty$. -/
@[expose]
noncomputable def infSeqAbsClose (p : ℝ) (x₁ x₂ : ℕ → M) : ℝ≥0∞ :=
  (∑' i : ℕ, ENNReal.ofReal (dist (x₁ i) (x₂ i)) ^ p) ^ (1 / p)

lemma infSeqAbsClose_def (p : ℝ) (x₁ x₂ : ℕ → M) :
    infSeqAbsClose p x₁ x₂ =
      (∑' i : ℕ, ENNReal.ofReal (dist (x₁ i) (x₂ i)) ^ p) ^ (1 / p) := rfl

/-- The infinite-sequence $p$-weakly close quantity
$D_{p,wc}((x^1_i)_{i=1}^\infty, (x^2_i)_{i=1}^\infty)$ valued in $\mathbb{R}_{\ge 0}^\infty$. -/
@[expose]
noncomputable def infSeqWeakClose (p : ℝ) (x₁ x₂ : ℕ → M) : ℝ≥0∞ :=
  ⨆ f : {f : M → ℝ // LipschitzWith 1 f},
    (∑' i : ℕ, ENNReal.ofReal |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p)

lemma infSeqWeakClose_def (p : ℝ) (x₁ x₂ : ℕ → M) :
    infSeqWeakClose p x₁ x₂ = ⨆ f : {f : M → ℝ // LipschitzWith 1 f},
      (∑' i : ℕ, ENNReal.ofReal |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p) := rfl

/-- The infinite-sequence $S$-relative $p$-eccentrically close quantity
$D^S_{p,cc}((x^1_i)_{i=1}^\infty, (x^2_i)_{i=1}^\infty)$ valued in $\mathbb{R}_{\ge 0}^\infty$. -/
@[expose]
noncomputable def infSeqEccClose (p : ℝ) (S : Set M) (x₁ x₂ : ℕ → M) : ℝ≥0∞ :=
  ⨆ y : S, (∑' i : ℕ, ENNReal.ofReal |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p)

lemma infSeqEccClose_def (p : ℝ) (S : Set M) (x₁ x₂ : ℕ → M) :
    infSeqEccClose p S x₁ x₂ =
      ⨆ y : S, (∑' i : ℕ, ENNReal.ofReal |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p) := rfl

end SequenceProximity

section Operators

variable {M : Type*} {N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]

/-- A map $T : M \to N$ is $S$-eccentric $p$-summing with constant $K$ if
$D_{p,ac}((T(x^1_i))_{i=1}^n, (T(x^2_i))_{i=1}^n) \le
K \, D^S_{p,cc}((x^1_i)_{i=1}^n, (x^2_i)_{i=1}^n)$
for all finite sequences in $M$. -/
@[expose]
def IsEccentricPSummingOn (p : ℝ) (S : Set M) (T : M → N) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (n : ℕ) (x₁ x₂ : Fin n → M),
    seqAbsClose p (T ∘ x₁) (T ∘ x₂) ≤ K * seqEccClose p S x₁ x₂

lemma isEccentricPSummingOn_iff (p : ℝ) (S : Set M) (T : M → N) (K : ℝ) :
    IsEccentricPSummingOn p S T K ↔
      0 ≤ K ∧ ∀ (n : ℕ) (x₁ x₂ : Fin n → M),
        seqAbsClose p (T ∘ x₁) (T ∘ x₂) ≤ K * seqEccClose p S x₁ x₂ := Iff.rfl

/-- Global eccentric $p$-summing property ($S = M$). -/
@[expose]
def IsEccentricPSumming (p : ℝ) (T : M → N) (K : ℝ) : Prop :=
  IsEccentricPSummingOn p Set.univ T K

@[simp]
lemma isEccentricPSumming_iff (p : ℝ) (T : M → N) (K : ℝ) :
    IsEccentricPSumming p T K ↔ IsEccentricPSummingOn p Set.univ T K := Iff.rfl

/-- The $S$-eccentric $p$-summing constant $MLip_p^S(T)$, defined as the infimum of all
admissible constants $K \ge 0$. -/
@[expose]
noncomputable def eccPSummingConstOn (p : ℝ) (S : Set M) (T : M → N) : ℝ :=
  sInf {K : ℝ | IsEccentricPSummingOn p S T K}

/-- A map $T : M \to N$ is $(S, B)$-eccentrically $p$-approximating with constant $K$ if
$D^B_{p,cc}((T(x^1_i))_{i=1}^n, (T(x^2_i))_{i=1}^n) \le
K \, D^S_{p,cc}((x^1_i)_{i=1}^n, (x^2_i)_{i=1}^n)$
for all finite sequences in $M$. -/
@[expose]
def IsEccentricallyPApproximatingOn (p : ℝ) (S : Set M) (B : Set N) (T : M → N) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (n : ℕ) (x₁ x₂ : Fin n → M),
    seqEccClose p B (T ∘ x₁) (T ∘ x₂) ≤ K * seqEccClose p S x₁ x₂

lemma isEccentricallyPApproximatingOn_iff (p : ℝ) (S : Set M) (B : Set N) (T : M → N) (K : ℝ) :
    IsEccentricallyPApproximatingOn p S B T K ↔
      0 ≤ K ∧ ∀ (n : ℕ) (x₁ x₂ : Fin n → M),
        seqEccClose p B (T ∘ x₁) (T ∘ x₂) ≤ K * seqEccClose p S x₁ x₂ := Iff.rfl

/-- The $(S, B)$-eccentrically $p$-approximating constant $ELip_p^{S,B}(T)$. -/
@[expose]
noncomputable def eccPApproxConstOn (p : ℝ) (S : Set M) (B : Set N) (T : M → N) : ℝ :=
  sInf {K : ℝ | IsEccentricallyPApproximatingOn p S B T K}

private lemma seqEccClose_fin1 {p : ℝ} (hp : 0 < p) (S : Set M) (a b : M) :
    seqEccClose p S (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) = eccentricDist S a b := by
  simp only [seqEccClose_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    eccentricDist_def, one_div]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (Real.rpow_rpow_inv (abs_nonneg _) hp.ne').symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, Real.rpow_rpow_inv (abs_nonneg _) hp.ne'⟩

private lemma seqAbsClose_fin1 {p : ℝ} (hp : 0 < p) (a b : M) :
    seqAbsClose p (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) = dist a b := by
  simp only [seqAbsClose_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    one_div]
  exact Real.rpow_rpow_inv dist_nonneg hp.ne'

/-- Section 3 remark: every $S$-eccentric $p$-summing operator with constant $K$ is
$K$-Lipschitz (taking $n = 1$). -/
theorem lipschitzWith_of_isEccentricPSummingOn {p : ℝ} (hp : 0 < p) {S : Set M} (hS : S.Nonempty)
    {T : M → N} {K : ℝ} (hK : 0 ≤ K) (hT : IsEccentricPSummingOn p S T K) :
    LipschitzWith ⟨K, hK⟩ T := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_
  have h1 := hT.2 1 (fun _ ↦ a) (fun _ ↦ b)
  change seqAbsClose p (fun _ : Fin 1 ↦ T a) (fun _ : Fin 1 ↦ T b) ≤
    K * seqEccClose p S (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) at h1
  rw [seqAbsClose_fin1 hp, seqEccClose_fin1 hp] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (eccentricDist_le_dist hS a b) hK)

/-- Section 3 remark: every $(S, N)$-eccentrically $p$-approximating operator with constant $K$
is $K$-Lipschitz (taking $n = 1$ and $B = \mathrm{univ}$). -/
theorem lipschitzWith_of_isEccentricallyPApproximatingOn {p : ℝ} (hp : 0 < p)
    {S : Set M} (hS : S.Nonempty) {T : M → N} {K : ℝ} (hK : 0 ≤ K)
    (hT : IsEccentricallyPApproximatingOn p S Set.univ T K) :
    LipschitzWith ⟨K, hK⟩ T := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ ?_
  have h1 := hT.2 1 (fun _ ↦ a) (fun _ ↦ b)
  change seqEccClose p Set.univ (fun _ : Fin 1 ↦ T a) (fun _ : Fin 1 ↦ T b) ≤
    K * seqEccClose p S (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) at h1
  rw [seqEccClose_fin1 hp, eccentricDist_univ, seqEccClose_fin1 hp] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (eccentricDist_le_dist hS a b) hK)

end Operators

end Papers.arxiv_2410_21082
