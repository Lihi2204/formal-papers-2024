module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Piotr Godlewski, "Some
   remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture",
   arXiv:2404.03534, https://arxiv.org/abs/2404.03534. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The Gram-Schmidt Random Walk Algorithm in Exact Real Arithmetic

Formalization of the Gram-Schmidt Random Walk (GSW) algorithm, its discrete probability measure,
martingale endpoint laws, trajectory-induced coordinate permutation, Gram-Schmidt basis, and
adapted phase decompositions from `arXiv:2404.03534v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03534.matrixCol`, `Papers.arxiv_2404_03534.IsKomlosMatrix`: Euclidean
  column vectors of $M \in \mathbb{R}^{d \times n}$ and the Komlós column-norm condition.
- `Papers.arxiv_2404_03534.GSWOutcome`, `Papers.arxiv_2404_03534.activeSet`,
  `Papers.arxiv_2404_03534.gswDir`, `Papers.arxiv_2404_03534.gswDeltaPlus`,
  `Papers.arxiv_2404_03534.gswDeltaMinus`: GSW step direction and hypercube boundary step bounds.
- `Papers.arxiv_2404_03534.gswState`, `Papers.arxiv_2404_03534.gswOutput`,
  `Papers.arxiv_2404_03534.gswRunningTime`, `Papers.arxiv_2404_03534.gswPMF`,
  `Papers.arxiv_2404_03534.gswMeasure`: GSW trajectory, sign output, and probability measure.
- `Papers.arxiv_2404_03534.gswPerm`, `Papers.arxiv_2404_03534.gswOrthoBasis`,
  `Papers.arxiv_2404_03534.gswPhaseCoords`, `Papers.arxiv_2404_03534.gswActivePhaseCoords`,
  `Papers.arxiv_2404_03534.gswAdaptedCoeff`: trajectory permutation $\sigma$, Gram-Schmidt
  basis, phase coordinate slices, and adapted projection differences.

## Source correspondence

Section 3 (`main.tex` lines 182–286) and Section 4 (`main.tex` lines 340–348, 444–447).

## Formalization Notes

None in this module (steps $0$-indexed by `t < n`; phase index $s = t_p$ for pivot entry and
$s = t + 1$ for step-$t$ frozen non-pivot coordinates).
-/

public section

namespace Papers.arxiv_2404_03534

open MeasureTheory Submodule InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

variable {d n : ℕ}

/-! ### Section 1: Komlós Matrix Domain and Euclidean Column Vectors -/

/-- The $j$-th column of $M \in \mathbb{R}^{d \times n}$ in `EuclideanSpace ℝ (Fin d)`. -/
def matrixCol (M : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ M i j)

/-- Explicit definitional formula for `matrixCol`. -/
lemma matrixCol_def (M : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    matrixCol M j = WithLp.toLp 2 (fun i ↦ M i j) := by rfl

/-- Coordinate evaluation of `matrixCol`. -/
@[simp, grind =] lemma matrixCol_apply (M : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) (i : Fin d) :
    matrixCol M j i = M i j := by rfl

/-- Matrix-vector product embedded in `EuclideanSpace` as a linear combination of `matrixCol`. -/
lemma toLp_mulVec_eq_sum_smul_matrixCol (M : Matrix (Fin d) (Fin n) ℝ) (u : Fin n → ℝ) :
    WithLp.toLp 2 (M.mulVec u) = ∑ j : Fin n, u j • matrixCol M j := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A matrix $M \in \mathbb{R}^{d \times n}$ is Komlós if every column has $\ell_2$-norm $\le 1$. -/
def IsKomlosMatrix (M : Matrix (Fin d) (Fin n) ℝ) : Prop := ∀ j : Fin n, ‖matrixCol M j‖ ≤ 1

/-- Explicit definitional formula for `IsKomlosMatrix`. -/
lemma isKomlosMatrix_def (M : Matrix (Fin d) (Fin n) ℝ) :
    IsKomlosMatrix M = (∀ j : Fin n, ‖matrixCol M j‖ ≤ 1) := by rfl

/-- Pointwise column-norm characterization of `IsKomlosMatrix`. -/
@[simp, grind =] lemma isKomlosMatrix_iff {M : Matrix (Fin d) (Fin n) ℝ} :
    IsKomlosMatrix M ↔ ∀ j : Fin n, ‖matrixCol M j‖ ≤ 1 := by rfl

/-- Characterization of `IsKomlosMatrix` via `Discrepancy.komlosBall` membership of columns. -/
lemma isKomlosMatrix_iff_mem_komlosBall {M : Matrix (Fin d) (Fin n) ℝ} :
    IsKomlosMatrix M ↔ ∀ j : Fin n, (fun i ↦ M i j) ∈ Discrepancy.komlosBall (Fin d) :=
  forall_congr' fun _ ↦ Discrepancy.mem_komlosBall_iff_norm_toLp_le_one.symm

/-- Characterization of `IsKomlosMatrix` via `Discrepancy.IsKomlosSeq` on transposed columns. -/
lemma isKomlosMatrix_iff_isKomlosSeq {M : Matrix (Fin d) (Fin n) ℝ} :
    IsKomlosMatrix M ↔ Discrepancy.IsKomlosSeq (fun j i ↦ M i j) :=
  isKomlosMatrix_iff_mem_komlosBall

/-- Characterization of `IsKomlosMatrix` via column sums of squares. -/
lemma isKomlosMatrix_iff_sum_sq_le_one {M : Matrix (Fin d) (Fin n) ℝ} :
    IsKomlosMatrix M ↔ ∀ j : Fin n, ∑ i : Fin d, (M i j) ^ 2 ≤ 1 :=
  isKomlosMatrix_iff_mem_komlosBall.trans <| forall_congr' fun _ ↦ Discrepancy.mem_komlosBall_iff

/-! ### Section 2: Exact Real-Arithmetic GSW Step Direction and Step Bounds -/

/-- Outcome space of $n$ binary random choices driving the GSW walk. -/
abbrev GSWOutcome (n : ℕ) := Fin n → Bool

/-- Set of active (unfrozen) coordinates $\{j \in \mathrm{Fin}\,n \mid |x_j| < 1\}$. -/
noncomputable def activeSet (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ |x j| < 1)

/-- Membership characterization of `activeSet`. -/
@[simp, grind =] lemma mem_activeSet_iff {x : Fin n → ℝ} {j : Fin n} :
    j ∈ activeSet x ↔ |x j| < 1 := by simp [activeSet]

/-- At $x = 0$, every coordinate is active. -/
@[simp] lemma activeSet_zero (n : ℕ) : activeSet (0 : Fin n → ℝ) = Finset.univ := by ext j; simp

/-- A vector in $[-1, 1]^n$ is a hypercube sign vector when its active set is empty. -/
lemma isSignVector_of_activeSet_eq_empty {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (-1 : Fin n → ℝ) 1) (hA : activeSet x = ∅) : Discrepancy.IsSignVector x := by
  rw [Discrepancy.isSignVector_iff_abs_eq_one]; intro j
  refine le_antisymm (abs_le.mpr ⟨hx.1 j, hx.2 j⟩) (by_contra fun hlt ↦ ?_)
  exact Finset.notMem_empty j (hA ▸ mem_activeSet_iff.mpr (lt_of_not_ge hlt))

/-- Subspace of `EuclideanSpace ℝ (Fin d)` spanned by columns indexed by $S$. -/
def colSpan (M : Matrix (Fin d) (Fin n) ℝ) (S : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (matrixCol M '' (S : Set (Fin n)))

/-- Every vector in `colSpan M S` equals $M w$ for some $w$ vanishing outside $S$. -/
lemma exists_supported_mulVec_eq_of_mem_colSpan (M : Matrix (Fin d) (Fin n) ℝ) (S : Finset (Fin n))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ colSpan M S) :
    ∃ w : Fin n → ℝ, (∀ j ∉ S, w j = 0) ∧ WithLp.toLp 2 (M.mulVec w) = y := by
  have hy' : y ∈ Submodule.span ℝ (Set.range fun j : S ↦ matrixCol M j.1) := by
    rwa [colSpan, show matrixCol M '' (S : Set (Fin n)) =
      Set.range (fun j : S ↦ matrixCol M j.1) by ext; simp] at hy
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy'
  refine ⟨fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0, fun j hj ↦ by simp [hj], ?_⟩
  have hrhs : (c.sum fun (i : S) (a : ℝ) ↦ a • matrixCol M i.1) = ∑ i : S, c i • matrixCol M i.1 :=
    Finsupp.sum_fintype c _ (fun _ ↦ zero_smul _ _)
  rw [toLp_mulVec_eq_sum_smul_matrixCol, hrhs, ← Finset.sum_subset (Finset.subset_univ S),
    ← Finset.sum_attach S]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  · intro j _ hj; simp [hj]
private noncomputable def gswProjPreimage (M : Matrix (Fin d) (Fin n) ℝ) (S : Finset (Fin n))
    (p : Fin n) : Fin n → ℝ :=
  (exists_supported_mulVec_eq_of_mem_colSpan M S
    (Submodule.starProjection_apply_mem (colSpan M S) (matrixCol M p))).choose
private lemma gswProjPreimage_spec (M : Matrix (Fin d) (Fin n) ℝ) (S : Finset (Fin n)) (p : Fin n) :
    (∀ j ∉ S, gswProjPreimage M S p j = 0) ∧
      WithLp.toLp 2 (M.mulVec (gswProjPreimage M S p)) =
        (colSpan M S).starProjection (matrixCol M p) :=
  (exists_supported_mulVec_eq_of_mem_colSpan M S
    (Submodule.starProjection_apply_mem (colSpan M S) (matrixCol M p))).choose_spec

/-- Canonical GSW step direction $u \in \mathbb{R}^n$ for active set $A$ and pivot $p$. -/
noncomputable def gswDir (M : Matrix (Fin d) (Fin n) ℝ) (A : Finset (Fin n)) (p : Fin n) :
    Fin n → ℝ :=
  if p ∈ A then fun j ↦ if j = p then 1 else -gswProjPreimage M (A.erase p) p j else 0

/-- At the pivot $p \in A$, `gswDir M A p p = 1`. -/
@[simp] lemma gswDir_pivot (M : Matrix (Fin d) (Fin n) ℝ) {A : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ A) : gswDir M A p p = 1 := by simp [gswDir, hp]

/-- Outside the active set $A$, `gswDir M A p` vanishes. -/
lemma gswDir_eq_zero_of_notMem (M : Matrix (Fin d) (Fin n) ℝ) {A : Finset (Fin n)} {p j : Fin n}
    (hj : j ∉ A) : gswDir M A p j = 0 := by
  by_cases hp : p ∈ A
  · have hjp : j ≠ p := fun h ↦ hj (h ▸ hp)
    simp [gswDir, hp, hjp, (gswProjPreimage_spec M (A.erase p) p).1 j
      (fun h ↦ hj (Finset.mem_of_mem_erase h))]
  · simp [gswDir, hp]

/-- Orthogonal residual identity $M u = v_p - P_{\mathrm{colSpan}(M, A \setminus \{p\})}(v_p)$. -/
lemma toLp_mulVec_gswDir (M : Matrix (Fin d) (Fin n) ℝ) {A : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ A) : WithLp.toLp 2 (M.mulVec (gswDir M A p)) =
      matrixCol M p - (colSpan M (A.erase p)).starProjection (matrixCol M p) := by
  have hwp := (gswProjPreimage_spec M (A.erase p) p).1 p (Finset.notMem_erase p A)
  have hdir : gswDir M A p = Pi.single p (1 : ℝ) - gswProjPreimage M (A.erase p) p := by
    ext j; rcases eq_or_ne j p with rfl | hjp <;> simp [gswDir, *]
  have hsingle : WithLp.toLp 2 (M.mulVec (Pi.single p (1 : ℝ))) = matrixCol M p := by
    rw [toLp_mulVec_eq_sum_smul_matrixCol, Fintype.sum_eq_single p fun j hjp ↦ by simp [hjp]]; simp
  have hsub : WithLp.toLp 2 (M.mulVec (Pi.single p (1 : ℝ) - gswProjPreimage M (A.erase p) p)) =
      WithLp.toLp 2 (M.mulVec (Pi.single p (1 : ℝ))) -
        WithLp.toLp 2 (M.mulVec (gswProjPreimage M (A.erase p) p)) := by
    ext i; simp [Matrix.mulVec_sub]
  rw [hdir, hsub, hsingle, (gswProjPreimage_spec M (A.erase p) p).2]

/-- Minimum-norm optimality of `gswDir` among $u$ supported in $A$ with $u_p = 1$. -/
theorem norm_toLp_mulVec_gswDir_le (M : Matrix (Fin d) (Fin n) ℝ) {A : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ A) {u : Fin n → ℝ} (hup : u p = 1) (huA : ∀ j ∉ A, u j = 0) :
    ‖WithLp.toLp 2 (M.mulVec (gswDir M A p))‖ ≤ ‖WithLp.toLp 2 (M.mulVec u)‖ := by
  rw [toLp_mulVec_gswDir M hp]; set K := colSpan M (A.erase p); set vp := matrixCol M p
  have hz : ∑ j ∈ A.erase p, (-u j) • matrixCol M j ∈ K :=
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hdecomp : WithLp.toLp 2 (M.mulVec u) = (vp - K.starProjection vp) +
      (K.starProjection vp - ∑ j ∈ A.erase p, (-u j) • matrixCol M j) := by
    rw [sub_add_sub_cancel, toLp_mulVec_eq_sum_smul_matrixCol,
      ← Finset.sum_subset (Finset.subset_univ A)]
    · rw [← Finset.insert_erase hp, Finset.sum_insert (Finset.notMem_erase p A), hup, one_smul]
      simp [vp, sub_eq_add_neg]
    · intro j _ hj; simp [huA j hj]
  have horth := Submodule.starProjection_inner_eq_zero vp _
    (K.sub_mem (Submodule.starProjection_apply_mem K vp) hz)
  have hsq : ‖vp - K.starProjection vp‖ ^ 2 ≤ ‖WithLp.toLp 2 (M.mulVec u)‖ ^ 2 := by
    rw [hdecomp, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth]
    linarith [mul_self_nonneg ‖K.starProjection vp - ∑ j ∈ A.erase p, (-u j) • matrixCol M j‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Maximum nonnegative step $\delta \ge 0$ along $u$ keeping $x + \delta u \in [-1, 1]^n$. -/
noncomputable def maxStepInCube (x u : Fin n → ℝ) : ℝ :=
  let S := (activeSet x).filter (fun j ↦ u j ≠ 0)
  if hS : S.Nonempty then
    S.inf' hS (fun j ↦ if 0 < u j then (1 - x j) / u j else (1 + x j) / (-u j))
  else 0
private lemma maxStepInCube_pos {x u : Fin n → ℝ}
    (hS : ((activeSet x).filter (fun j ↦ u j ≠ 0)).Nonempty) : 0 < maxStepInCube x u := by
  simp only [maxStepInCube, hS, dite_true, Finset.lt_inf'_iff]; intro j hj
  simp only [Finset.mem_filter, mem_activeSet_iff] at hj; have hlt := abs_lt.mp hj.1
  split_ifs with hu
  · exact div_pos (by linarith) hu
  · exact div_pos (by linarith) (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hu) hj.2))
private lemma add_smul_mem_Icc_iff_le_maxStepInCube {x u : Fin n → ℝ}
    (hx : x ∈ Set.Icc (-1 : Fin n → ℝ) 1) (hu_supp : ∀ j ∉ activeSet x, u j = 0)
    (hS : ((activeSet x).filter (fun j ↦ u j ≠ 0)).Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    x + δ • u ∈ Set.Icc (-1 : Fin n → ℝ) 1 ↔ δ ≤ maxStepInCube x u := by
  simp only [maxStepInCube, hS, dite_true, Finset.le_inf'_iff, Set.mem_Icc]
  refine ⟨fun ⟨hlo, hhi⟩ j hj ↦ ?_, fun hbound ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · simp only [Finset.mem_filter] at hj; split_ifs with hu
    · rw [le_div_iff₀ hu]; have := hhi j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at this; linarith
    · rw [le_div_iff₀ (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hu) hj.2))]; have := hlo j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.one_apply] at this
      linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.one_apply]
    by_cases huj : u j = 0; · simpa [huj] using hx.1 j
    have hb := hbound j (Finset.mem_filter.mpr ⟨by_contra fun h ↦ huj (hu_supp j h), huj⟩)
    split_ifs at hb with hu
    · linarith [show -1 ≤ x j from hx.1 j, mul_nonneg hδ hu.le]
    · linarith [(le_div_iff₀ (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hu) huj))).mp hb]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    by_cases huj : u j = 0; · simpa [huj] using hx.2 j
    have hb := hbound j (Finset.mem_filter.mpr ⟨by_contra fun h ↦ huj (hu_supp j h), huj⟩)
    split_ifs at hb with hu
    · linarith [(le_div_iff₀ hu).mp hb]
    · linarith [show x j ≤ 1 from hx.2 j, mul_nonpos_of_nonneg_of_nonpos hδ (le_of_not_gt hu)]
private lemma activeSet_add_smul_subset {x u : Fin n → ℝ} (hu_supp : ∀ j ∉ activeSet x, u j = 0)
    (δ : ℝ) : activeSet (x + δ • u) ⊆ activeSet x := fun j hj ↦
  by_contra fun hjA ↦ hjA <| mem_activeSet_iff.mpr <| by
    rw [mem_activeSet_iff] at hj; simpa [hu_supp j hjA] using hj
private lemma activeSet_add_maxStepInCube_ssubset {x u : Fin n → ℝ}
    (hu_supp : ∀ j ∉ activeSet x, u j = 0)
    (hS : ((activeSet x).filter (fun j ↦ u j ≠ 0)).Nonempty) :
    activeSet (x + maxStepInCube x u • u) ⊂ activeSet x := by
  refine ssubset_of_subset_not_subset (activeSet_add_smul_subset hu_supp _) fun hsub ↦ ?_
  obtain ⟨j₀, hj₀, heq⟩ := Finset.exists_mem_eq_inf' hS
    (fun j ↦ if 0 < u j then (1 - x j) / u j else (1 + x j) / (-u j))
  have huj₀ : u j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
  have hj₀' := mem_activeSet_iff.mp (hsub (Finset.mem_filter.mp hj₀).1)
  have hval : maxStepInCube x u =
      if 0 < u j₀ then (1 - x j₀) / u j₀ else (1 + x j₀) / (-u j₀) := by
    simpa [maxStepInCube, hS] using heq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hval] at hj₀'; split_ifs at hj₀' with hu
  · rw [div_mul_cancel₀ _ hu.ne'] at hj₀'; norm_num at hj₀'
  · have hprod : (1 + x j₀) / (-u j₀) * u j₀ = -(1 + x j₀) := by field_simp [huj₀]
    rw [show x j₀ + (1 + x j₀) / (-u j₀) * u j₀ = -1 by linarith] at hj₀'; norm_num at hj₀'

/-- Step direction at state $x$ when `activeSet x` is nonempty, and $0$ otherwise. -/
noncomputable def gswStateDir (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  if hA : (activeSet x).Nonempty then gswDir M (activeSet x) ((activeSet x).max' hA) else 0
private lemma filter_gswStateDir_nonempty (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hA : (activeSet x).Nonempty) :
    ((activeSet x).filter (fun j ↦ gswStateDir M x j ≠ 0)).Nonempty :=
  ⟨(activeSet x).max' hA, Finset.mem_filter.mpr ⟨Finset.max'_mem _ hA,
    by simp [gswStateDir, hA, gswDir_pivot M (Finset.max'_mem _ hA)]⟩⟩
private lemma gswStateDir_eq_zero_of_notMem (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    {j : Fin n} (hj : j ∉ activeSet x) : gswStateDir M x j = 0 := by
  by_cases hA : (activeSet x).Nonempty <;> simp [gswStateDir, hA, gswDir_eq_zero_of_notMem M hj]

/-- Positive step bound $\delta^+ = \max\{\delta \mid x + \delta u \in [-1, 1]^n\}$. -/
noncomputable def gswDeltaPlus (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  maxStepInCube x (gswStateDir M x)

/-- Negative step magnitude $\delta^- = |\min\{\delta \mid x + \delta u \in [-1, 1]^n\}|$. -/
noncomputable def gswDeltaMinus (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  maxStepInCube x (-gswStateDir M x)

/-- Positivity of `gswDeltaPlus` when `activeSet x` is nonempty. -/
lemma gswDeltaPlus_pos (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hA : (activeSet x).Nonempty) : 0 < gswDeltaPlus M x :=
  maxStepInCube_pos (filter_gswStateDir_nonempty M hA)

/-- Positivity of `gswDeltaMinus` when `activeSet x` is nonempty. -/
lemma gswDeltaMinus_pos (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hA : (activeSet x).Nonempty) : 0 < gswDeltaMinus M x :=
  maxStepInCube_pos (by simpa using filter_gswStateDir_nonempty M hA)

/-- Exact characterization of the feasible step interval $[-\delta^-, \delta^+]$. -/
theorem feasibleSteps_eq_Icc (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (-1 : Fin n → ℝ) 1) (hA : (activeSet x).Nonempty) :
    {δ : ℝ | x + δ • gswDir M (activeSet x) ((activeSet x).max' hA) ∈
      Set.Icc (-1 : Fin n → ℝ) 1} = Set.Icc (-gswDeltaMinus M x) (gswDeltaPlus M x) := by
  have hu : gswDir M (activeSet x) ((activeSet x).max' hA) = gswStateDir M x := by
    simp [gswStateDir, hA]
  have hm := gswDeltaMinus_pos M hA; have hp := gswDeltaPlus_pos M hA
  ext δ; simp only [Set.mem_ofPred_eq, hu]; by_cases hδ : 0 ≤ δ
  · rw [add_smul_mem_Icc_iff_le_maxStepInCube hx (fun _ ↦ gswStateDir_eq_zero_of_notMem M)
      (filter_gswStateDir_nonempty M hA) hδ, Set.mem_Icc, ← gswDeltaPlus]
    exact ⟨fun h ↦ ⟨by linarith, h⟩, fun h ↦ h.2⟩
  · push Not at hδ
    rw [show x + δ • gswStateDir M x = x + (-δ) • (-gswStateDir M x) by simp [neg_smul, smul_neg],
      add_smul_mem_Icc_iff_le_maxStepInCube hx
        (fun j hj ↦ by simp [gswStateDir_eq_zero_of_notMem M hj])
        (by simpa using filter_gswStateDir_nonempty M hA) (by linarith), Set.mem_Icc,
      ← gswDeltaMinus]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩

/-- Forward boundary step stays in $[-1, 1]^n$. -/
lemma add_gswDeltaPlus_mem_Icc (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (-1 : Fin n → ℝ) 1) (hA : (activeSet x).Nonempty) :
    x + gswDeltaPlus M x • gswDir M (activeSet x) ((activeSet x).max' hA) ∈
      Set.Icc (-1 : Fin n → ℝ) 1 := by
  have h : gswDeltaPlus M x ∈ Set.Icc (-gswDeltaMinus M x) (gswDeltaPlus M x) :=
    Set.right_mem_Icc.mpr (by linarith [gswDeltaPlus_pos M hA, gswDeltaMinus_pos M hA])
  rwa [← feasibleSteps_eq_Icc M hx hA] at h

/-- Backward boundary step stays in $[-1, 1]^n$. -/
lemma sub_gswDeltaMinus_mem_Icc (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (-1 : Fin n → ℝ) 1) (hA : (activeSet x).Nonempty) :
    x - gswDeltaMinus M x • gswDir M (activeSet x) ((activeSet x).max' hA) ∈
      Set.Icc (-1 : Fin n → ℝ) 1 := by
  have h : -gswDeltaMinus M x ∈ Set.Icc (-gswDeltaMinus M x) (gswDeltaPlus M x) :=
    Set.left_mem_Icc.mpr (by linarith [gswDeltaPlus_pos M hA, gswDeltaMinus_pos M hA])
  rw [← feasibleSteps_eq_Icc M hx hA] at h; simpa [sub_eq_add_neg, neg_smul] using h

/-- Forward boundary step strictly shrinks `activeSet`. -/
lemma activeSet_add_gswDeltaPlus_ssubset (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hA : (activeSet x).Nonempty) :
    activeSet (x + gswDeltaPlus M x • gswDir M (activeSet x) ((activeSet x).max' hA)) ⊂
      activeSet x := by
  rw [show gswDir M (activeSet x) ((activeSet x).max' hA) = gswStateDir M x by
    simp [gswStateDir, hA]]
  exact activeSet_add_maxStepInCube_ssubset (fun _ ↦ gswStateDir_eq_zero_of_notMem M)
    (filter_gswStateDir_nonempty M hA)

/-- Backward boundary step strictly shrinks `activeSet`. -/
lemma activeSet_sub_gswDeltaMinus_ssubset (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hA : (activeSet x).Nonempty) :
    activeSet (x - gswDeltaMinus M x • gswDir M (activeSet x) ((activeSet x).max' hA)) ⊂
      activeSet x := by
  rw [show gswDir M (activeSet x) ((activeSet x).max' hA) = gswStateDir M x by
      simp [gswStateDir, hA],
    show x - gswDeltaMinus M x • gswStateDir M x =
      x + maxStepInCube x (-gswStateDir M x) • (-gswStateDir M x) by
      simp [gswDeltaMinus, sub_eq_add_neg, smul_neg]]
  exact activeSet_add_maxStepInCube_ssubset
    (fun j hj ↦ by simp [gswStateDir_eq_zero_of_notMem M hj])
    (by simpa using filter_gswStateDir_nonempty M hA)

/-! ### Section 3: GSW Trajectory, Probability Measure, and Martingale Endpoint Law -/

/-- State-level signed step scalar $\delta(x, b)$. -/
noncomputable def stateStepScalar (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) (b : Bool) : ℝ :=
  if (activeSet x).Nonempty then if b then gswDeltaPlus M x else -gswDeltaMinus M x else 0

/-- State-level transition probability $p(x, b)$, equal to $1 / 2$ once frozen. -/
noncomputable def stateStepProb (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) (b : Bool) : ℝ :=
  if (activeSet x).Nonempty then
    if b then gswDeltaMinus M x / (gswDeltaMinus M x + gswDeltaPlus M x)
    else gswDeltaPlus M x / (gswDeltaMinus M x + gswDeltaPlus M x)
  else 1 / 2
private lemma stateStepProb_pos (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) (b : Bool) :
    0 < stateStepProb M x b := by
  by_cases hA : (activeSet x).Nonempty
  · have hp := gswDeltaPlus_pos M hA; have hm := gswDeltaMinus_pos M hA
    cases b <;> simp only [stateStepProb, hA, ↓reduceIte, Bool.false_eq_true] <;> positivity
  · norm_num [stateStepProb, hA]
private lemma stateStepProb_add_bool (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) :
    stateStepProb M x true + stateStepProb M x false = 1 := by
  by_cases hA : (activeSet x).Nonempty
  · have hsum := (add_pos (gswDeltaMinus_pos M hA) (gswDeltaPlus_pos M hA)).ne'
    simp only [stateStepProb, hA, ↓reduceIte, Bool.false_eq_true]; rw [← add_div, div_self hsum]
  · norm_num [stateStepProb, hA]
private lemma stateStepProb_drift_zero (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) :
    stateStepProb M x true * stateStepScalar M x true +
      stateStepProb M x false * stateStepScalar M x false = 0 := by
  by_cases hA : (activeSet x).Nonempty
  · have hsum := (add_pos (gswDeltaMinus_pos M hA) (gswDeltaPlus_pos M hA)).ne'
    simp only [stateStepProb, stateStepScalar, hA, ↓reduceIte, Bool.false_eq_true]
    field_simp [hsum]; ring
  · simp [stateStepProb, stateStepScalar, hA]

/-- Exact real-arithmetic GSW trajectory $X_t \in [-1, 1]^n$ driven by $\omega$. -/
noncomputable def gswState (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : ℕ → (Fin n → ℝ)
  | 0 => 0
  | t + 1 =>
    let x := gswState M ω t
    if ht : t < n then x + stateStepScalar M x (ω ⟨t, ht⟩) • gswStateDir M x else x

/-- Initial state $X_0 = 0$. -/
@[simp, grind =] lemma gswState_zero (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    gswState M ω 0 = 0 := by rfl

/-- Signed step size $\delta_t$ at step $t$. -/
noncomputable def gswStepSize (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ) : ℝ :=
  if ht : t < n then stateStepScalar M (gswState M ω t) (ω ⟨t, ht⟩) else 0

/-- Step direction $u_t$ at step $t$. -/
noncomputable def gswStepDir (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ) :
    Fin n → ℝ := gswStateDir M (gswState M ω t)

/-- Pivot coordinate $p_t = \max \mathcal{A}_t$ at an active step $t$. -/
noncomputable def gswPivot (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ)
    (hA : (activeSet (gswState M ω t)).Nonempty) : Fin n := (activeSet (gswState M ω t)).max' hA

/-- Explicit definitional formula for `gswPivot`. -/
lemma gswPivot_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ)
    (hA : (activeSet (gswState M ω t)).Nonempty) :
    gswPivot M ω t hA = (activeSet (gswState M ω t)).max' hA := by rfl

/-- One-step additive update $X_{t+1} = X_t + \delta_t u_t$. -/
lemma gswState_succ_eq_add_smul (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ) :
    gswState M ω (t + 1) = gswState M ω t + gswStepSize M ω t • gswStepDir M ω t := by
  by_cases ht : t < n <;> simp [gswState, gswStepSize, gswStepDir, ht]

/-- When `activeSet (gswState M ω t)` is empty, the trajectory stays frozen at step $t + 1$. -/
lemma gswState_succ_of_not_nonempty (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {t : ℕ}
    (hA : ¬ (activeSet (gswState M ω t)).Nonempty) : gswState M ω (t + 1) = gswState M ω t := by
  by_cases ht : t < n <;> simp [gswState, stateStepScalar, ht, hA]

/-- Explicit unfolding of an active GSW step $t < n$. -/
lemma gswState_succ_of_nonempty (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {t : ℕ}
    (hA : (activeSet (gswState M ω t)).Nonempty) (ht : t < n) :
    gswState M ω (t + 1) =
      let x := gswState M ω t
      let u := gswDir M (activeSet x) (gswPivot M ω t hA)
      if ω ⟨t, ht⟩ then x + gswDeltaPlus M x • u else x - gswDeltaMinus M x • u := by
  cases hb : ω ⟨t, ht⟩ <;>
    simp [gswState, stateStepScalar, gswStateDir, gswPivot, ht, hA, hb, sub_eq_add_neg, neg_smul]

/-- Every state $X_t$ lies in $[-1, 1]^n$. -/
lemma gswState_mem_Icc (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ) :
    gswState M ω t ∈ Set.Icc (-1 : Fin n → ℝ) 1 := by
  induction t with
  | zero => refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> norm_num
  | succ t ih =>
    by_cases hA : (activeSet (gswState M ω t)).Nonempty
    · by_cases ht : t < n
      · rw [gswState_succ_of_nonempty M ω hA ht]; dsimp only; split_ifs
        · exact add_gswDeltaPlus_mem_Icc M ih hA
        · exact sub_gswDeltaMinus_mem_Icc M ih hA
      · simpa [gswState, ht] using ih
    · rwa [gswState_succ_of_not_nonempty M ω hA]

/-- Active coordinate sets shrink monotonically at each step. -/
lemma activeSet_gswState_subset_succ (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ) :
    activeSet (gswState M ω (t + 1)) ⊆ activeSet (gswState M ω t) := by
  rw [gswState_succ_eq_add_smul]
  exact activeSet_add_smul_subset (fun _ ↦ gswStateDir_eq_zero_of_notMem M) _

/-- The sequence `t ↦ activeSet (gswState M ω t)` is antitone. -/
lemma activeSet_gswState_antitone (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    Antitone (fun t ↦ activeSet (gswState M ω t)) :=
  antitone_nat_of_succ_le (activeSet_gswState_subset_succ M ω)

/-- Any active step $t < n$ strictly shrinks `activeSet`. -/
lemma activeSet_gswState_ssubset_of_nonempty (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {t : ℕ} (hA : (activeSet (gswState M ω t)).Nonempty) (ht : t < n) :
    activeSet (gswState M ω (t + 1)) ⊂ activeSet (gswState M ω t) := by
  rw [gswState_succ_of_nonempty M ω hA ht]; dsimp only; split_ifs
  · exact activeSet_add_gswDeltaPlus_ssubset M hA
  · exact activeSet_sub_gswDeltaMinus_ssubset M hA

/-- Upper bound $|\mathcal{A}_t| \le n - \min(t, n)$ on active coordinates after $t$ steps. -/
theorem card_activeSet_gswState_le (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ) :
    (activeSet (gswState M ω t)).card ≤ n - min t n := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t < n
    · by_cases hA : (activeSet (gswState M ω t)).Nonempty
      · have hlt := Finset.card_lt_card (activeSet_gswState_ssubset_of_nonempty M ω hA ht); omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        have hsub := activeSet_gswState_subset_succ M ω t
        rw [hA, Finset.subset_empty] at hsub; simp [hsub]
    · have hle := Finset.card_le_card (activeSet_gswState_subset_succ M ω t); omega

/-- After $n$ steps, no coordinates remain active. -/
@[simp] theorem activeSet_gswState_eq_empty (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    activeSet (gswState M ω n) = ∅ := by
  have h := card_activeSet_gswState_le M ω n
  simp only [min_self, tsub_self, Nat.le_zero, Finset.card_eq_zero] at h; exact h

/-- For all $t \ge n$, `gswState M ω t = gswState M ω n`. -/
lemma gswState_eq_of_ge (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {t : ℕ} (ht : n ≤ t) :
    gswState M ω t = gswState M ω n := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih => simp [gswState, not_lt.mpr hk, ih]

/-- Terminal output vector $X = X_n \in \{-1, 1\}^n$ of the GSW algorithm. -/
noncomputable def gswOutput (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : Fin n → ℝ :=
  gswState M ω n

/-- Explicit definitional formula for `gswOutput`. -/
lemma gswOutput_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    gswOutput M ω = gswState M ω n := by rfl

/-- Every GSW output is a hypercube sign vector in $\{-1, 1\}^n$. -/
theorem isSignVector_gswOutput (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    Discrepancy.IsSignVector (gswOutput M ω) :=
  isSignVector_of_activeSet_eq_empty (gswState_mem_Icc M ω n) (activeSet_gswState_eq_empty M ω)
private lemma mem_downward_range_iff_lt_card {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ a b, a ≤ b → P b → P a) (hn : ¬ P n) (t : ℕ) :
    P t ↔ t < ((Finset.range n).filter P).card := by
  set S := (Finset.range n).filter P
  have hSdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨Nat.lt_of_le_of_lt hab hb.1, hdown a b hab hb.2⟩
  have hrange : S = Finset.range S.card := by
    ext s; simp only [Finset.mem_range]
    refine ⟨fun hs ↦ ?_, fun hlt ↦ by_contra fun hns ↦ ?_⟩
    · simpa using Finset.card_le_card (show Finset.range (s + 1) ⊆ S from fun a ha ↦
        hSdown a s (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hs)
    · have hcard := Finset.card_le_card (show S ⊆ Finset.range s from fun b hb ↦
        Finset.mem_range.mpr (by_contra fun hge ↦ hns (hSdown s b (not_lt.mp hge) hb)))
      simp only [Finset.card_range] at hcard; omega
  rw [← Finset.mem_range, ← hrange]; simp only [S, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ht ↦ ⟨by_contra fun hge ↦ hn (hdown n t (not_lt.mp hge) ht), ht⟩, fun h ↦ h.2⟩

/-- Running time $T \le n$ of the GSW algorithm: number of active steps $t < n$. -/
noncomputable def gswRunningTime (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : ℕ :=
  ((Finset.range n).filter (fun t ↦ (activeSet (gswState M ω t)).Nonempty)).card

/-- The GSW running time never exceeds $n$. -/
lemma gswRunningTime_le (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    gswRunningTime M ω ≤ n := (Finset.card_filter_le _ _).trans (by simp)

/-- Step $t$ has a nonempty active set iff $t < \mathrm{gswRunningTime}\,M\,\omega$. -/
lemma activeSet_gswState_nonempty_iff_lt_gswRunningTime (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) (t : ℕ) : (activeSet (gswState M ω t)).Nonempty ↔ t < gswRunningTime M ω :=
  mem_downward_range_iff_lt_card
    (fun _ _ hab hb ↦ Finset.Nonempty.mono (activeSet_gswState_antitone M ω hab) hb)
    (Finset.not_nonempty_iff_eq_empty.mpr (activeSet_gswState_eq_empty M ω)) t

/-- Transition probability at step $t \in \mathrm{Fin}\,n$ along outcome $\omega$. -/
noncomputable def gswStepProb (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : Fin n) : ℝ :=
  stateStepProb M (gswState M ω t.1) (ω t)

/-- Path probability weight $\prod_{t < n} p_t(\omega)$ on `GSWOutcome n`. -/
noncomputable def gswWeight (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : ℝ :=
  ∏ t : Fin n, gswStepProb M ω t

/-- Every outcome path has strictly positive GSW weight. -/
lemma gswWeight_pos (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : 0 < gswWeight M ω :=
  Finset.prod_pos fun _ _ ↦ stateStepProb_pos M _ _

/-- Every outcome path has nonnegative GSW weight. -/
lemma gswWeight_nonneg (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : 0 ≤ gswWeight M ω :=
  (gswWeight_pos M ω).le

/-- Prefix projection retaining the first $\min(k, n)$ coins of $\omega$. -/
def prefixProj (k : ℕ) (ω : GSWOutcome n) : Fin (min k n) → Bool :=
  fun i ↦ ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right k n)⟩

/-- Evaluation of `prefixProj`. -/
@[simp, grind =] lemma prefixProj_apply (k : ℕ) (ω : GSWOutcome n) (i : Fin (min k n)) :
    prefixProj k ω i = ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right k n)⟩ := by rfl

/-- Restricting a prefix agreement from $k_2$ down to $k_1 \le k_2$. -/
lemma prefixProj_eq_of_le {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {ω₁ ω₂ : GSWOutcome n}
    (h : prefixProj k₂ ω₁ = prefixProj k₂ ω₂) : prefixProj k₁ ω₁ = prefixProj k₁ ω₂ := by
  ext i; simpa [prefixProj] using congr_fun h ⟨i.1, by have := i.2; omega⟩

/-- `gswState M ω t` for $t \le k$ depends only on `prefixProj k ω`. -/
theorem gswState_eq_of_prefixProj_eq_of_le (M : Matrix (Fin d) (Fin n) ℝ) {k t : ℕ} (htk : t ≤ k)
    {ω₁ ω₂ : GSWOutcome n} (h : prefixProj k ω₁ = prefixProj k ω₂) :
    gswState M ω₁ t = gswState M ω₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (Nat.le_of_succ_le htk); by_cases ht : t < n
    · have hcoin : ω₁ ⟨t, ht⟩ = ω₂ ⟨t, ht⟩ := by
        simpa [prefixProj] using congr_fun h ⟨t, Nat.lt_min.mpr ⟨htk, ht⟩⟩
      simp [gswState, ht, ih', hcoin]
    · simp [gswState, ht, ih']

/-- `gswState M ω k` depends only on `prefixProj k ω`. -/
theorem gswState_eq_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ) {k : ℕ} {ω₁ ω₂ : GSWOutcome n}
    (h : prefixProj k ω₁ = prefixProj k ω₂) : gswState M ω₁ k = gswState M ω₂ k :=
  gswState_eq_of_prefixProj_eq_of_le M le_rfl h

/-- Step size $\delta_t$ for $t < k$ depends only on `prefixProj k ω`. -/
lemma gswStepSize_eq_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ) {k t : ℕ} (htk : t < k)
    {ω₁ ω₂ : GSWOutcome n} (h : prefixProj k ω₁ = prefixProj k ω₂) :
    gswStepSize M ω₁ t = gswStepSize M ω₂ t := by
  by_cases ht : t < n
  · have hcoin : ω₁ ⟨t, ht⟩ = ω₂ ⟨t, ht⟩ := by
      simpa [prefixProj] using congr_fun h ⟨t, Nat.lt_min.mpr ⟨htk, ht⟩⟩
    simp [gswStepSize, ht, gswState_eq_of_prefixProj_eq_of_le M htk.le h, hcoin]
  · simp [gswStepSize, ht]

/-- Step direction $u_t$ for $t \le k$ depends only on `prefixProj k ω`. -/
lemma gswStepDir_eq_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ) {k t : ℕ} (htk : t ≤ k)
    {ω₁ ω₂ : GSWOutcome n} (h : prefixProj k ω₁ = prefixProj k ω₂) :
    gswStepDir M ω₁ t = gswStepDir M ω₂ t := by
  simp [gswStepDir, gswState_eq_of_prefixProj_eq_of_le M htk h]

/-- Partial path weight $\prod_{t < k} p_t(\omega)$ up to step $k$. -/
noncomputable def prefixWeight (M : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) (ω : GSWOutcome n) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < k), gswStepProb M ω t
private def extendPrefix {R : ℕ} (hR : R < n) (π : Fin (min R n) → Bool) (b : Bool) :
    Fin (min (R + 1) n) → Bool :=
  fun i ↦ if hi : i.1 < R then π ⟨i.1, Nat.lt_min.mpr ⟨hi, hi.trans hR⟩⟩ else b
private def padPrefix {R : ℕ} (π : Fin (min R n) → Bool) : GSWOutcome n :=
  fun j ↦ if hj : j.1 < min R n then π ⟨j.1, hj⟩ else false
private lemma prefixWeight_eq_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ) {k : ℕ}
    {ω₁ ω₂ : GSWOutcome n} (h : prefixProj k ω₁ = prefixProj k ω₂) :
    prefixWeight M k ω₁ = prefixWeight M k ω₂ := by
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have htk : t.1 < k := (Finset.mem_filter.mp ht).2
  have hcoin : ω₁ t = ω₂ t := by
    simpa [prefixProj] using congr_fun h ⟨t.1, Nat.lt_min.mpr ⟨htk, t.2⟩⟩
  simp [gswStepProb, gswState_eq_of_prefixProj_eq_of_le M htk.le h, hcoin]
private lemma prefixWeight_succ (M : Matrix (Fin d) (Fin n) ℝ) {R : ℕ} (hR : R < n)
    (ω : GSWOutcome n) : prefixWeight M (R + 1) ω =
      prefixWeight M R ω * stateStepProb M (gswState M ω R) (ω ⟨R, hR⟩) := by
  have hset : Finset.univ.filter (fun t : Fin n ↦ t.1 < R + 1) =
      insert ⟨R, hR⟩ (Finset.univ.filter (fun t : Fin n ↦ t.1 < R)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefixWeight, hset, Finset.prod_insert (by simp), mul_comm]; rfl
private lemma sum_filter_prefixProj_succ {R : ℕ} (hR : R < n) (π : Fin (min R n) → Bool)
    (F : GSWOutcome n → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj R ω = π), F ω =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj (R + 1) ω = extendPrefix hR π true), F ω +
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj (R + 1) ω = extendPrefix hR π false), F ω := by
  have hext : ∀ {ω : GSWOutcome n}, prefixProj R ω = π →
      prefixProj (R + 1) ω = extendPrefix hR π (ω ⟨R, hR⟩) := fun {ω} h ↦ by
    ext i; by_cases hi : i.1 < R
    · simpa [prefixProj, extendPrefix, hi] using congr_fun h ⟨i.1, Nat.lt_min.mpr ⟨hi, hi.trans hR⟩⟩
    · have hfin : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right _ _)⟩ : Fin n) = ⟨R, hR⟩ :=
        Fin.ext (by change i.1 = R; have := i.2; omega)
      simp [prefixProj, extendPrefix, hi, hfin]
  have hunion : Finset.univ.filter (fun ω ↦ prefixProj R ω = π) =
      Finset.univ.filter (fun ω ↦ prefixProj (R + 1) ω = extendPrefix hR π true) ∪
      Finset.univ.filter (fun ω ↦ prefixProj (R + 1) ω = extendPrefix hR π false) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hx := hext h; cases hb : ω ⟨R, hR⟩ <;> [exact Or.inr (hb ▸ hx); exact Or.inl (hb ▸ hx)]
    · rintro (h | h) <;>
      · ext i; have hi : i.1 < R := Nat.lt_of_lt_of_le i.2 (Nat.min_le_left R n)
        simpa [prefixProj, extendPrefix, hi] using
          congr_fun h ⟨i.1, Nat.lt_min.mpr ⟨by omega, hi.trans hR⟩⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun ω ↦ prefixProj (R + 1) ω = extendPrefix hR π true))
      (Finset.univ.filter (fun ω ↦ prefixProj (R + 1) ω = extendPrefix hR π false)) := by
    rw [Finset.disjoint_filter]; intro ω _ ht hf
    have := congr_fun (ht.symm.trans hf) ⟨R, Nat.lt_min.mpr ⟨Nat.lt_succ_self R, hR⟩⟩
    simp [extendPrefix] at this
  rw [hunion, Finset.sum_union hdisj]
private lemma sum_gswWeight_mul_of_martingaleStep (M : Matrix (Fin d) (Fin n) ℝ)
    (g : (Fin n → ℝ) → ℝ) (hg : ∀ x : Fin n → ℝ,
      stateStepProb M x true * g (x + stateStepScalar M x true • gswStateDir M x) +
        stateStepProb M x false * g (x + stateStepScalar M x false • gswStateDir M x) = g x)
    {R : ℕ} (hR : R ≤ n) (π : Fin (min R n) → Bool) {ω₀ : GSWOutcome n}
    (hω₀ : prefixProj R ω₀ = π) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj R ω = π), gswWeight M ω * g (gswOutput M ω) =
      prefixWeight M R ω₀ * g (gswState M ω₀ R) := by
  have hpad : ∀ {k} (σ : Fin (min k n) → Bool), prefixProj k (padPrefix σ) = σ := fun σ ↦ by
    ext i; simp [prefixProj, padPrefix, i.2]
  obtain ⟨m, hm⟩ : ∃ m, n - R = m := ⟨n - R, rfl⟩
  induction m generalizing R ω₀ with
  | zero =>
    have hRn : R = n := by omega
    subst hRn
    have hfilt : Finset.univ.filter (fun ω ↦ prefixProj R ω = π) = {ω₀} := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ hω₀⟩
      simpa [prefixProj] using congr_fun (h.trans hω₀.symm) ⟨j.1, by simp [j.2]⟩
    rw [hfilt, Finset.sum_singleton, gswOutput_def]; simp [prefixWeight, gswWeight, Fin.is_lt]
  | succ m ih =>
    have hRlt : R < n := by omega
    rw [sum_filter_prefixProj_succ hRlt π]
    have hR_eq : ∀ b : Bool, prefixProj R (padPrefix (extendPrefix hRlt π b)) = π := fun b ↦ by
      ext i; have hi : i.1 < R := Nat.lt_of_lt_of_le i.2 (Nat.min_le_left R n)
      simpa [prefixProj, extendPrefix, hi] using
        congr_fun (hpad (extendPrefix hRlt π b)) ⟨i.1, Nat.lt_min.mpr ⟨by omega, hi.trans hRlt⟩⟩
    have hcoin : ∀ b : Bool, padPrefix (extendPrefix hRlt π b) ⟨R, hRlt⟩ = b := fun b ↦ by
      simpa [prefixProj, extendPrefix] using
        congr_fun (hpad (extendPrefix hRlt π b)) ⟨R, Nat.lt_min.mpr ⟨Nat.lt_succ_self R, hRlt⟩⟩
    rw [ih (by omega) _ (hpad (extendPrefix hRlt π true)) (by omega),
      ih (by omega) _ (hpad (extendPrefix hRlt π false)) (by omega),
      prefixWeight_succ M hRlt, prefixWeight_succ M hRlt]
    set x₀ := gswState M ω₀ R
    have hst_eq : ∀ b : Bool, gswState M (padPrefix (extendPrefix hRlt π b)) (R + 1) =
        x₀ + stateStepScalar M x₀ b • gswStateDir M x₀ := fun b ↦ by
      simp [gswState, hRlt, hcoin b, x₀, gswState_eq_of_prefixProj_eq M ((hR_eq b).trans hω₀.symm)]
    rw [prefixWeight_eq_of_prefixProj_eq M ((hR_eq true).trans hω₀.symm),
      prefixWeight_eq_of_prefixProj_eq M ((hR_eq false).trans hω₀.symm),
      hcoin true, hcoin false, hst_eq true, hst_eq false,
      gswState_eq_of_prefixProj_eq M ((hR_eq true).trans hω₀.symm),
      gswState_eq_of_prefixProj_eq M ((hR_eq false).trans hω₀.symm),
      mul_assoc, mul_assoc, ← mul_add, hg]

/-- Sum of `gswWeight` over outcomes matching prefix $\pi$ of length $R \le n$. -/
lemma sum_gswWeight_filter_prefixProj (M : Matrix (Fin d) (Fin n) ℝ) {R : ℕ} (hR : R ≤ n)
    (π : Fin (min R n) → Bool) {ω₀ : GSWOutcome n} (hω₀ : prefixProj R ω₀ = π) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj R ω = π), gswWeight M ω =
      prefixWeight M R ω₀ := by
  simpa using sum_gswWeight_mul_of_martingaleStep M (fun _ ↦ 1)
    (fun x ↦ by simpa using stateStepProb_add_bool M x) hR π hω₀
private lemma filter_prefixProj_zero_eq_univ (ω₀ : GSWOutcome n) :
    Finset.univ.filter (fun ω : GSWOutcome n ↦ prefixProj 0 ω = prefixProj 0 ω₀) = Finset.univ := by
  ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  ext i; exact Fin.elim0 (Fin.cast (by simp) i)

/-- The total path weight over all $2^n$ GSW outcomes equals $1$. -/
@[simp] theorem sum_gswWeight (M : Matrix (Fin d) (Fin n) ℝ) :
    ∑ ω : GSWOutcome n, gswWeight M ω = 1 := by
  let ω₀ : GSWOutcome n := fun _ ↦ false
  have hsum := sum_gswWeight_filter_prefixProj M (Nat.zero_le n) (prefixProj 0 ω₀) rfl
  rw [filter_prefixProj_zero_eq_univ ω₀] at hsum; simpa [prefixWeight] using hsum

/-- Probability mass function on `GSWOutcome n` induced by the GSW walk. -/
noncomputable def gswPMF (M : Matrix (Fin d) (Fin n) ℝ) : PMF (GSWOutcome n) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (gswWeight M ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ gswWeight_nonneg M ω), sum_gswWeight,
      ENNReal.ofReal_one])

/-- Evaluation of `gswPMF`. -/
@[simp, grind =] lemma gswPMF_apply (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    gswPMF M ω = ENNReal.ofReal (gswWeight M ω) := by rfl

/-- Probability measure on `GSWOutcome n` induced by `gswPMF`. -/
noncomputable def gswMeasure (M : Matrix (Fin d) (Fin n) ℝ) : Measure (GSWOutcome n) :=
  (gswPMF M).toMeasure

/-- Explicit definitional formula for `gswMeasure`. -/
lemma gswMeasure_def (M : Matrix (Fin d) (Fin n) ℝ) :
    gswMeasure M = (gswPMF M).toMeasure := by rfl

/-- `gswMeasure M` is a probability measure. -/
instance instIsProbabilityMeasureGSWMeasure (M : Matrix (Fin d) (Fin n) ℝ) :
    IsProbabilityMeasure (gswMeasure M) := PMF.toMeasure.isProbabilityMeasure (gswPMF M)

/-- Expectation under `gswMeasure M` as the `gswWeight`-weighted finite sum over outcomes. -/
theorem integral_gswMeasure_eq_sum (M : Matrix (Fin d) (Fin n) ℝ) (f : GSWOutcome n → ℝ) :
    ∫ ω, f ω ∂(gswMeasure M) = ∑ ω : GSWOutcome n, gswWeight M ω * f ω := by
  rw [gswMeasure_def, PMF.integral_eq_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [gswPMF_apply, ENNReal.toReal_ofReal (gswWeight_nonneg M ω), smul_eq_mul]

/-- Conditional martingale conservation of coordinate $p$ given a prefix of length $R \le n$. -/
lemma sum_gswWeight_mul_gswOutput_filter_prefixProj (M : Matrix (Fin d) (Fin n) ℝ) {R : ℕ}
    (hR : R ≤ n) (p : Fin n) (π : Fin (min R n) → Bool) {ω₀ : GSWOutcome n}
    (hω₀ : prefixProj R ω₀ = π) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj R ω = π), gswWeight M ω * gswOutput M ω p =
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj R ω = π), gswWeight M ω) *
        gswState M ω₀ R p := by
  rw [sum_gswWeight_filter_prefixProj M hR π hω₀]
  refine sum_gswWeight_mul_of_martingaleStep M (fun x ↦ x p) (fun x ↦ ?_) hR π hω₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    stateStepProb M x true * (x p + stateStepScalar M x true * gswStateDir M x p) +
        stateStepProb M x false * (x p + stateStepScalar M x false * gswStateDir M x p)
      = (stateStepProb M x true + stateStepProb M x false) * x p +
          (stateStepProb M x true * stateStepScalar M x true +
            stateStepProb M x false * stateStepScalar M x false) * gswStateDir M x p := by ring
    _ = x p := by rw [stateStepProb_add_bool, stateStepProb_drift_zero]; ring

/-- Conditional two-point Rademacher endpoint law for $X_n(\omega)_p - X_R(\omega)_p$. -/
theorem sum_gswWeight_cond_endpoint_sub (M : Matrix (Fin d) (Fin n) ℝ) {R : ℕ} (hR : R ≤ n)
    (p : Fin n) (π : Fin (min R n) → Bool) {ω₀ : GSWOutcome n} (hω₀ : prefixProj R ω₀ = π)
    (f : ℝ → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj R ω = π),
        gswWeight M ω * f (gswOutput M ω p - gswState M ω R p) =
      (∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj R ω = π), gswWeight M ω) *
        ((1 - gswState M ω₀ R p) / 2 * f (-1 - gswState M ω₀ R p) +
          (1 + gswState M ω₀ R p) / 2 * f (1 - gswState M ω₀ R p)) := by
  set S := Finset.univ.filter (fun ω ↦ prefixProj R ω = π); set z := gswState M ω₀ R p
  have hterm : ∀ ω ∈ S, gswWeight M ω * f (gswOutput M ω p - gswState M ω R p) =
      f (-1 - z) / 2 * (gswWeight M ω - gswWeight M ω * gswOutput M ω p) +
        f (1 - z) / 2 * (gswWeight M ω + gswWeight M ω * gswOutput M ω p) := fun ω hω ↦ by
    have hpref := (Finset.mem_filter.mp hω).2
    have hz := congr_fun (gswState_eq_of_prefixProj_eq M (hpref.trans hω₀.symm)) p
    rw [hz]; rcases isSignVector_gswOutput M ω p with h1 | hneg1 <;> [rw [h1]; rw [hneg1]] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_gswWeight_mul_gswOutput_filter_prefixProj M hR p π hω₀]; ring

/-- Every coordinate of the GSW output has mean $0$ under `gswMeasure M`. -/
lemma integral_gswOutput_eq_zero (M : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    ∫ ω, gswOutput M ω j ∂(gswMeasure M) = 0 := by
  rw [integral_gswMeasure_eq_sum]; let ω₀ : GSWOutcome n := fun _ ↦ false
  have h := sum_gswWeight_mul_gswOutput_filter_prefixProj M (Nat.zero_le n) j (prefixProj 0 ω₀) rfl
  rw [filter_prefixProj_zero_eq_univ ω₀] at h; simpa using h

/-- Martingale zero-expectation of the discrepancy vector: $\mathbb{E}[(M X)_i] = 0$. -/
theorem integral_mulVec_gswOutput_eq_zero (M : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) :
    ∫ ω, M.mulVec (gswOutput M ω) i ∂(gswMeasure M) = 0 := by
  rw [integral_gswMeasure_eq_sum]
  calc
    ∑ ω : GSWOutcome n, gswWeight M ω * M.mulVec (gswOutput M ω) i
      = ∑ ω : GSWOutcome n, ∑ j : Fin n, M i j * (gswWeight M ω * gswOutput M ω j) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin n, M i j * (∑ ω : GSWOutcome n, gswWeight M ω * gswOutput M ω j) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have h0 := integral_gswOutput_eq_zero M j
          rw [integral_gswMeasure_eq_sum] at h0; rw [h0, mul_zero]

/-! ### Section 4: Trajectory Permutation, Gram-Schmidt Basis, and Adapted Phase Slices -/

/-- Active steps $I_p \subseteq \{0, \dots, n - 1\}$ at which coordinate $p$ serves as pivot. -/
noncomputable def gswPivotSteps (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (p : Fin n) :
    Finset ℕ := (Finset.range n).filter fun t ↦
      ∃ hA : (activeSet (gswState M ω t)).Nonempty, gswPivot M ω t hA = p

/-- Membership characterization of `gswPivotSteps`. -/
@[simp, grind =] lemma mem_gswPivotSteps_iff {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n}
    {p : Fin n} {t : ℕ} : t ∈ gswPivotSteps M ω p ↔
      t < n ∧ ∃ hA : (activeSet (gswState M ω t)).Nonempty, gswPivot M ω t hA = p := by
  simp [gswPivotSteps]

/-- Set $\mathcal{P}$ of coordinates that serve as pivot at least once along trajectory $\omega$. -/
noncomputable def gswPivotSet (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : Finset (Fin n) :=
  Finset.univ.filter fun p ↦ (gswPivotSteps M ω p).Nonempty

/-- Membership characterization of `gswPivotSet`. -/
@[simp, grind =] lemma mem_gswPivotSet_iff {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n}
    {p : Fin n} : p ∈ gswPivotSet M ω ↔ (gswPivotSteps M ω p).Nonempty := by simp [gswPivotSet]

/-- First 0-indexed step $t_p$ at which $p$ serves as pivot (or $n$ if $p \notin \mathcal{P}$). -/
noncomputable def gswPivotStart (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (p : Fin n) : ℕ :=
  if h : (gswPivotSteps M ω p).Nonempty then (gswPivotSteps M ω p).min' h else n

/-- For $p \in \mathcal{P}$, `gswPivotStart M ω p ∈ gswPivotSteps M ω p`. -/
lemma gswPivotStart_mem {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n} {p : Fin n}
    (hp : p ∈ gswPivotSet M ω) : gswPivotStart M ω p ∈ gswPivotSteps M ω p := by
  rw [mem_gswPivotSet_iff] at hp; simpa [gswPivotStart, hp] using Finset.min'_mem _ hp

/-- Every step $t \in I_p$ satisfies $t_p \le t$. -/
lemma gswPivotStart_le_of_mem {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n} {p : Fin n}
    {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) : gswPivotStart M ω p ≤ t := by
  have hp : (gswPivotSteps M ω p).Nonempty := ⟨t, ht⟩
  simpa [gswPivotStart, hp] using Finset.min'_le _ t ht

private lemma gswPivot_mem (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ)
    (hA : (activeSet (gswState M ω t)).Nonempty) :
    gswPivot M ω t hA ∈ activeSet (gswState M ω t) := Finset.max'_mem _ hA
private lemma mem_activeSet_of_mem_gswPivotSteps {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n}
    {p : Fin n} {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) : p ∈ activeSet (gswState M ω t) := by
  rcases (mem_gswPivotSteps_iff.mp ht).2 with ⟨hA, hpt⟩
  convert gswPivot_mem M ω t hA using 1; exact hpt.symm
private lemma gswStepDir_of_mem_gswPivotSteps {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n}
    {p : Fin n} {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) :
    gswStepDir M ω t = gswDir M (activeSet (gswState M ω t)) p := by
  rcases (mem_gswPivotSteps_iff.mp ht).2 with ⟨hA, hpt⟩
  simp only [gswStepDir, gswStateDir, hA, ↓reduceDIte]; exact congr_arg _ hpt

/-- Interval property of `gswPivotSteps`: if $t \in I_p$ and $t_p \le u \le t$, then $u \in I_p$. -/
lemma mem_gswPivotSteps_of_Icc {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n} {p : Fin n}
    {t u : ℕ} (ht : t ∈ gswPivotSteps M ω p) (hlo : gswPivotStart M ω p ≤ u) (hhi : u ≤ t) :
    u ∈ gswPivotSteps M ω p := by
  have htp := gswPivotStart_mem (mem_gswPivotSet_iff.mpr ⟨t, ht⟩)
  rcases mem_gswPivotSteps_iff.mp ht with ⟨htn, hAt, _⟩
  rcases (mem_gswPivotSteps_iff.mp htp).2 with ⟨_, hptp⟩
  have hAu : (activeSet (gswState M ω u)).Nonempty :=
    hAt.mono (activeSet_gswState_antitone M ω hhi)
  refine mem_gswPivotSteps_iff.mpr ⟨Nat.lt_of_le_of_lt hhi htn, hAu, le_antisymm ?_ ?_⟩
  · exact (Finset.le_max' _ _ (activeSet_gswState_antitone M ω hlo
      (Finset.max'_mem _ hAu))).trans_eq hptp
  · exact Finset.le_max' _ p (activeSet_gswState_antitone M ω hhi
      (mem_activeSet_of_mem_gswPivotSteps ht))

/-- Once $u \ge t_p$ leaves $I_p$, coordinate $p$ is already frozen ($p \notin \mathcal{A}_u$). -/
lemma notMem_activeSet_of_ge_gswPivotStart_notMem {M : Matrix (Fin d) (Fin n) ℝ} {ω : GSWOutcome n}
    {p : Fin n} (hp : p ∈ gswPivotSet M ω) {u : ℕ} (hlo : gswPivotStart M ω p ≤ u)
    (hnot : u ∉ gswPivotSteps M ω p) : p ∉ activeSet (gswState M ω u) := fun hpAu ↦ by
  have hAu : (activeSet (gswState M ω u)).Nonempty := ⟨p, hpAu⟩
  have hun : u < n := (activeSet_gswState_nonempty_iff_lt_gswRunningTime M ω u).mp hAu |>.trans_le
    (gswRunningTime_le M ω)
  rcases (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hp)).2 with ⟨_, hptp⟩
  exact hnot <| mem_gswPivotSteps_iff.mpr ⟨hun, hAu, le_antisymm
    ((Finset.le_max' _ _ (activeSet_gswState_antitone M ω hlo (Finset.max'_mem _ hAu))).trans_eq
      hptp) (Finset.le_max' _ p hpAu)⟩
private noncomputable def coordActiveTime (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (j : Fin n) : ℕ := ((Finset.range n).filter (fun s ↦ j ∈ activeSet (gswState M ω s))).card
private lemma mem_activeSet_iff_lt_coordActiveTime (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) (j : Fin n) (s : ℕ) :
    j ∈ activeSet (gswState M ω s) ↔ s < coordActiveTime M ω j :=
  mem_downward_range_iff_lt_card (fun _ _ hab hb ↦ activeSet_gswState_antitone M ω hab hb)
    (by simp [activeSet_gswState_eq_empty]) s
private noncomputable def gswStage (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (j : Fin n) : ℕ :=
  if j ∈ gswPivotSet M ω then 2 * (n - gswPivotStart M ω j) + 1
  else 2 * (n + 1 - coordActiveTime M ω j)
private lemma gswStage_le_even_iff (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {t : ℕ}
    (hA : (activeSet (gswState M ω t)).Nonempty) (j : Fin n) :
    gswStage M ω j ≤ 2 * (n - t) ↔ j ∈ (activeSet (gswState M ω t)).erase (gswPivot M ω t hA) := by
  have ht : t < n := (activeSet_gswState_nonempty_iff_lt_gswRunningTime M ω t).mp hA |>.trans_le
    (gswRunningTime_le M ω)
  set pt := gswPivot M ω t hA
  have hpt_mem : t ∈ gswPivotSteps M ω pt := mem_gswPivotSteps_iff.mpr ⟨ht, hA, rfl⟩
  by_cases hj : j ∈ gswPivotSet M ω
  · have htp_mem := gswPivotStart_mem hj
    have htp_lt := (mem_gswPivotSteps_iff.mp htp_mem).1
    have hnum : 2 * (n - gswPivotStart M ω j) + 1 ≤ 2 * (n - t) ↔ t < gswPivotStart M ω j := by
      omega
    simp only [gswStage, hj, ↓reduceIte, hnum, Finset.mem_erase]
    refine ⟨fun hlt ↦ ⟨fun heq ↦ ?_, activeSet_gswState_antitone M ω hlt.le
      (mem_activeSet_of_mem_gswPivotSteps htp_mem)⟩, fun ⟨hne, hjAt⟩ ↦ by_contra fun hge ↦ ?_⟩
    · have := gswPivotStart_le_of_mem (heq ▸ hpt_mem); omega
    · refine notMem_activeSet_of_ge_gswPivotStart_notMem hj (not_lt.mp hge) (fun hmem ↦ ?_) hjAt
      rcases (mem_gswPivotSteps_iff.mp hmem).2 with ⟨_, hpj⟩; exact hne hpj.symm
  · have hpos : 0 < coordActiveTime M ω j :=
      (mem_activeSet_iff_lt_coordActiveTime M ω j 0).mp (by simp)
    have hle : coordActiveTime M ω j ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    have hnum : 2 * (n + 1 - coordActiveTime M ω j) ≤ 2 * (n - t) ↔ t < coordActiveTime M ω j := by
      omega
    have hne : j ≠ pt := fun heq ↦ hj (heq ▸ mem_gswPivotSet_iff.mpr ⟨t, hpt_mem⟩)
    simp only [gswStage, hj, ↓reduceIte, hnum, ← mem_activeSet_iff_lt_coordActiveTime,
      Finset.mem_erase]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩

/-- Trajectory-induced coordinate permutation $\sigma : \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,n)$. -/
noncomputable def gswPerm (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : Equiv.Perm (Fin n) :=
  Tuple.sort (gswStage M ω)
private lemma lt_card_filter_gswStage_iff (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (K : ℕ) (r : Fin n) :
    r.1 < (Finset.univ.filter (fun j : Fin n ↦ gswStage M ω j ≤ K)).card ↔
      gswStage M ω (gswPerm M ω r) ≤ K := by
  have hlt := Tuple.lt_card_le_iff_apply_le_of_monotone (j := r) (a := K)
    (Tuple.monotone_sort (gswStage M ω) : Monotone (gswStage M ω ∘ gswPerm M ω))
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ gswStage M ω (gswPerm M ω i) ≤ K)).card =
      (Finset.univ.filter (fun j : Fin n ↦ gswStage M ω j ≤ K)).card :=
    Finset.card_bij (fun i _ ↦ gswPerm M ω i) (by simp)
      (fun _ _ _ _ h ↦ (gswPerm M ω).injective h)
      (fun j hj ↦ ⟨(gswPerm M ω).symm j, by simpa using hj, by simp⟩)
  change r.1 < (Finset.univ.filter (fun i : Fin n ↦ gswStage M ω (gswPerm M ω i) ≤ K)).card ↔
    gswStage M ω (gswPerm M ω r) ≤ K at hlt
  rwa [hcard] at hlt
attribute [irreducible] gswPerm

/-- Ordering invariant of `gswPerm`: $\sigma(r) \in \mathcal{A}_t \setminus \{p_t\}$ iff
$r < |\mathcal{A}_t| - 1$. -/
theorem gswPerm_mem_erase_iff_lt (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {t : ℕ}
    (hA : (activeSet (gswState M ω t)).Nonempty) (r : Fin n) :
    gswPerm M ω r ∈ (activeSet (gswState M ω t)).erase (gswPivot M ω t hA) ↔
      r.1 < (activeSet (gswState M ω t)).card - 1 := by
  rw [← gswStage_le_even_iff M ω hA, ← lt_card_filter_gswStage_iff,
    show Finset.univ.filter (fun j : Fin n ↦ gswStage M ω j ≤ 2 * (n - t)) =
      (activeSet (gswState M ω t)).erase (gswPivot M ω t hA) by
      ext j; simp [gswStage_le_even_iff M ω hA],
    Finset.card_erase_of_mem (gswPivot_mem M ω t hA)]

/-- Image form: $\{\sigma(r) \mid r < |\mathcal{A}_t| - 1\} = \mathcal{A}_t \setminus \{p_t\}$. -/
theorem image_gswPerm_Iio_eq_erase (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {t : ℕ}
    (hA : (activeSet (gswState M ω t)).Nonempty) :
    gswPerm M ω '' {r : Fin n | r.1 < (activeSet (gswState M ω t)).card - 1} =
      ((activeSet (gswState M ω t)).erase (gswPivot M ω t hA) : Set (Fin n)) := by
  ext j; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact (gswPerm_mem_erase_iff_lt M ω hA r).mpr hr, fun hj ↦
    ⟨(gswPerm M ω).symm j, (gswPerm_mem_erase_iff_lt M ω hA _).mp (by simpa using hj), by simp⟩⟩

/-- At the pivot-entry step $t_p$, $\sigma^{-1}(p) = |\mathcal{A}_{t_p}| - 1$. -/
lemma gswPerm_symm_pivot_val (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {p : Fin n}
    (hp : p ∈ gswPivotSet M ω) :
    ((gswPerm M ω).symm p).1 = (activeSet (gswState M ω (gswPivotStart M ω p))).card - 1 := by
  set tp := gswPivotStart M ω p; have htp := gswPivotStart_mem hp
  rcases (mem_gswPivotSteps_iff.mp htp) with ⟨_, hAtp, hptp⟩
  have hlt1 := lt_card_filter_gswStage_iff M ω (2 * (n - tp) + 1) ((gswPerm M ω).symm p)
  rw [show Finset.univ.filter (fun j : Fin n ↦ gswStage M ω j ≤ 2 * (n - tp) + 1) =
      activeSet (gswState M ω tp) by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hjp : j = p
    · subst hjp; simp [gswStage, hp, tp, mem_activeSet_of_mem_gswPivotSteps htp]
    · have hstage_ne : gswStage M ω j ≠ 2 * (n - tp) + 1 := by
        by_cases hj : j ∈ gswPivotSet M ω
        · simp only [gswStage, hj, ↓reduceIte]; intro heq
          have hjt_lt := (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hj)).1
          have ht_eq : gswPivotStart M ω j = tp := by omega
          rcases (mem_gswPivotSteps_iff.mp (ht_eq ▸ gswPivotStart_mem hj)).2 with ⟨_, hpj⟩
          exact hjp (hpj.symm.trans hptp)
        · simp only [gswStage, hj, ↓reduceIte]; omega
      rw [show (gswStage M ω j ≤ 2 * (n - tp) + 1 ↔ gswStage M ω j ≤ 2 * (n - tp)) by omega,
        gswStage_le_even_iff M ω hAtp, hptp, Finset.mem_erase]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hjp, h⟩⟩] at hlt1
  have hlt_card := hlt1.mpr (by simp [gswStage, hp, tp])
  have hnot_lt : ¬ ((gswPerm M ω).symm p).1 < (activeSet (gswState M ω tp)).card - 1 := by
    rw [← gswPerm_mem_erase_iff_lt M ω hAtp]; simp [hptp]
  omega

/-- Gram-Schmidt orthonormalized column vectors $w_r$ along `gswPerm`. -/
noncomputable def gswOrthoBasis (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  InnerProductSpace.gramSchmidtNormed ℝ (fun r ↦ matrixCol M (gswPerm M ω r))

/-- Explicit definitional formula for `gswOrthoBasis`. -/
lemma gswOrthoBasis_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    gswOrthoBasis M ω =
      InnerProductSpace.gramSchmidtNormed ℝ (fun r ↦ matrixCol M (gswPerm M ω r)) := by rfl

/-- Distinct vectors of `gswOrthoBasis` are pairwise orthogonal. -/
lemma gswOrthoBasis_orthogonal (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {r₁ r₂ : Fin n}
    (hne : r₁ ≠ r₂) : ⟪gswOrthoBasis M ω r₁, gswOrthoBasis M ω r₂⟫_ℝ = 0 := by
  simp [gswOrthoBasis, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
    InnerProductSpace.gramSchmidt_orthogonal ℝ _ hne]

/-- Each vector in `gswOrthoBasis` either has Euclidean norm $1$ or equals $0$. -/
lemma norm_gswOrthoBasis_eq_one_or_eq_zero (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (r : Fin n) : ‖gswOrthoBasis M ω r‖ = 1 ∨ gswOrthoBasis M ω r = 0 :=
  if h : gswOrthoBasis M ω r = 0 then Or.inr h
  else Or.inl (InnerProductSpace.gramSchmidtNormed_unit_length' h)

/-- Every vector in `gswOrthoBasis` has Euclidean norm at most $1$. -/
lemma norm_gswOrthoBasis_le_one (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (r : Fin n) :
    ‖gswOrthoBasis M ω r‖ ≤ 1 := by
  rcases norm_gswOrthoBasis_eq_one_or_eq_zero M ω r with h | h <;> simp [h]

/-- Nonzero vectors of `gswOrthoBasis` form an orthonormal family. -/
lemma orthonormal_gswOrthoBasis_ne_zero (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    Orthonormal ℝ (fun r : {r : Fin n | gswOrthoBasis M ω r ≠ 0} ↦ gswOrthoBasis M ω r.1) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal' _

/-- Every vector of `gswOrthoBasis` lies in the column span of $M$. -/
lemma gswOrthoBasis_mem_colSpan_univ (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (r : Fin n) : gswOrthoBasis M ω r ∈ colSpan M Finset.univ := by
  have hmem : gswOrthoBasis M ω r ∈ Submodule.span ℝ (Set.range (gswOrthoBasis M ω)) :=
    Submodule.subset_span ⟨r, rfl⟩
  rw [gswOrthoBasis_def, InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt] at hmem
  rwa [colSpan, Finset.coe_univ, ← show Set.range (fun r ↦ matrixCol M (gswPerm M ω r)) =
      matrixCol M '' (Set.univ : Set (Fin n)) by
    ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨gswPerm M ω r, hr⟩,
      fun ⟨j, hj⟩ ↦ ⟨(gswPerm M ω).symm j, by simpa using hj⟩⟩]

/-- Orthogonal projection onto the span of the first $m$ permuted columns in `gswOrthoBasis`. -/
lemma starProjection_span_gswPerm_lt (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Submodule.span ℝ ((fun r : Fin n ↦ matrixCol M (gswPerm M ω r)) ''
        {r : Fin n | r.1 < m})).starProjection x =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < m),
        ⟪gswOrthoBasis M ω r, x⟫_ℝ • gswOrthoBasis M ω r := by
  set f : Fin n → EuclideanSpace ℝ (Fin d) := fun r ↦ matrixCol M (gswPerm M ω r)
  set S : Set (Fin n) := {r : Fin n | r.1 < m}
  have hspan : Submodule.span ℝ (f '' S) = Submodule.span ℝ (gswOrthoBasis M ω '' S) := by
    rw [gswOrthoBasis_def, InnerProductSpace.span_gramSchmidtNormed]
    by_cases hm : m = 0
    · subst hm; simp [show S = ∅ by ext r; simp [S]]
    · by_cases hmn : n ≤ m
      · rw [show S = Set.univ by ext r; simp [S, r.2.trans_le hmn], Set.image_univ, Set.image_univ,
          InnerProductSpace.span_gramSchmidt]
      · push Not at hmn; rw [show S = Set.Iio (⟨m, hmn⟩ : Fin n) by ext r; simp [S, Fin.lt_def],
          InnerProductSpace.span_gramSchmidt_Iio]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [hspan]; exact Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ <|
      Submodule.subset_span ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩
  · intro z hz; rw [hspan] at hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz
    rintro _ ⟨r₀, hr₀, rfl⟩; rw [inner_sub_left, sum_inner, show ∑ r ∈ Finset.univ.filter
        (fun r : Fin n ↦ r.1 < m),
        ⟪⟪gswOrthoBasis M ω r, x⟫_ℝ • gswOrthoBasis M ω r, gswOrthoBasis M ω r₀⟫_ℝ =
        ⟪gswOrthoBasis M ω r₀, x⟫_ℝ * ⟪gswOrthoBasis M ω r₀, gswOrthoBasis M ω r₀⟫_ℝ by
      rw [Finset.sum_eq_single r₀]
      · simp [inner_smul_left]
      · intro r _ hne; simp [inner_smul_left, gswOrthoBasis_orthogonal M ω hne]
      · intro hnotMem; exact (hnotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩)).elim]
    rcases norm_gswOrthoBasis_eq_one_or_eq_zero M ω r₀ with h1 | h0
    · rw [real_inner_self_eq_norm_sq, h1, one_pow, mul_one, real_inner_comm, sub_self]
    · simp [h0]

/-- Expansion of column $v_{\sigma(r_0)}$ along `gswOrthoBasis` over indices $r \le r_0$. -/
lemma matrixCol_gswPerm_eq_sum_le (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (r₀ : Fin n) :
    matrixCol M (gswPerm M ω r₀) = ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ r₀.1),
      ⟪gswOrthoBasis M ω r, matrixCol M (gswPerm M ω r₀)⟫_ℝ • gswOrthoBasis M ω r := by
  have hproj := Submodule.starProjection_eq_self_iff.mpr <|
    show matrixCol M (gswPerm M ω r₀) ∈ Submodule.span ℝ
      ((fun r : Fin n ↦ matrixCol M (gswPerm M ω r)) '' {r : Fin n | r.1 < r₀.1 + 1}) from
      Submodule.subset_span ⟨r₀, Nat.lt_succ_self r₀.1, rfl⟩
  rw [starProjection_span_gswPerm_lt M ω (r₀.1 + 1), show Finset.univ.filter
    (fun r : Fin n ↦ r.1 < r₀.1 + 1) = Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ r₀.1) by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]] at hproj
  exact hproj.symm

/-- Equation `(1.1)`: for $t \in I_p$, $M u_t$ expands along `gswOrthoBasis` on
$[|\mathcal{A}_t| - 1, \sigma^{-1}(p)]$. -/
theorem toLp_mulVec_gswStepDir_eq_sum_Icc (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {p : Fin n} {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) :
    WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦
          (activeSet (gswState M ω t)).card - 1 ≤ r.1 ∧ r.1 ≤ ((gswPerm M ω).symm p).1),
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r := by
  rcases (mem_gswPivotSteps_iff.mp ht).2 with ⟨hA, hpt⟩
  rw [gswStepDir_of_mem_gswPivotSteps ht,
    toLp_mulVec_gswDir M (mem_activeSet_of_mem_gswPivotSteps ht),
    show colSpan M ((activeSet (gswState M ω t)).erase p) =
      Submodule.span ℝ ((fun r : Fin n ↦ matrixCol M (gswPerm M ω r)) ''
        {r : Fin n | r.1 < (activeSet (gswState M ω t)).card - 1}) by
      rw [colSpan, ← hpt, ← image_gswPerm_Iio_eq_erase M ω hA, Set.image_image],
    starProjection_span_gswPerm_lt]
  set r₀ := (gswPerm M ω).symm p
  have hvp : matrixCol M p = ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ r₀.1),
      ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r := by
    simpa [r₀] using matrixCol_gswPerm_eq_sum_le M ω r₀
  have hle_r₀ : (activeSet (gswState M ω t)).card - 1 ≤ r₀.1 := by
    rw [gswPerm_symm_pivot_val M ω (mem_gswPivotSet_iff.mpr ⟨t, ht⟩)]
    exact Nat.sub_le_sub_right (Finset.card_le_card
      (activeSet_gswState_antitone M ω (gswPivotStart_le_of_mem ht))) 1
  have hsub_filt : Finset.univ.filter (fun r : Fin n ↦ r.1 < (activeSet (gswState M ω t)).card - 1)
      ⊆ Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ r₀.1) := fun r hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  conv_lhs => enter [1]; rw [hvp]
  rw [← Finset.sum_sdiff_eq_sub hsub_filt, show Finset.univ.filter (fun r : Fin n ↦ r.1 ≤ r₀.1) \
      Finset.univ.filter (fun r : Fin n ↦ r.1 < (activeSet (gswState M ω t)).card - 1) =
      Finset.univ.filter (fun r : Fin n ↦
        (activeSet (gswState M ω t)).card - 1 ≤ r.1 ∧ r.1 ≤ r₀.1) by
    ext r; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega]
private noncomputable def gswPhaseImage (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (s : ℕ) : Finset (Fin n) :=
  if p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p then {p}
  else if 0 < s ∧ s - 1 ∈ gswPivotSteps M ω p then
    (activeSet (gswState M ω (s - 1)) \ activeSet (gswState M ω s)).erase p
  else ∅

/-- Phase coordinate slice $Q^p_s \subseteq \mathrm{Fin}\,n$ in 0-indexed Gram-Schmidt order. -/
noncomputable def gswPhaseCoords (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (p : Fin n)
    (s : ℕ) : Finset (Fin n) := (gswPhaseImage M ω p s).image (gswPerm M ω).symm

/-- Active phase coordinate slice $\tilde{Q}^p_s \subseteq Q^p_s$. -/
noncomputable def gswActivePhaseCoords (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (s : ℕ) : Finset (Fin n) :=
  if (p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p) ∨ p ∈ activeSet (gswState M ω s) then
    gswPhaseCoords M ω p s else ∅

/-- Explicit definitional formula for `gswActivePhaseCoords`. -/
lemma gswActivePhaseCoords_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (p : Fin n)
    (s : ℕ) : gswActivePhaseCoords M ω p s =
      if (p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p) ∨ p ∈ activeSet (gswState M ω s) then
        gswPhaseCoords M ω p s else ∅ := by rfl

/-- At $s = t_p$ ($p \in \mathcal{P}$), `gswPhaseCoords` equals $\{\sigma^{-1}(p)\}$. -/
lemma gswPhaseCoords_pivotStart (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {p : Fin n}
    (hp : p ∈ gswPivotSet M ω) :
    gswPhaseCoords M ω p (gswPivotStart M ω p) = {(gswPerm M ω).symm p} := by
  simp [gswPhaseCoords, gswPhaseImage, hp]

/-- At $s = t_p$ ($p \in \mathcal{P}$), `gswActivePhaseCoords` equals $\{\sigma^{-1}(p)\}$. -/
lemma gswActivePhaseCoords_pivotStart (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {p : Fin n}
    (hp : p ∈ gswPivotSet M ω) :
    gswActivePhaseCoords M ω p (gswPivotStart M ω p) = {(gswPerm M ω).symm p} := by
  simp [gswActivePhaseCoords, hp, gswPhaseCoords_pivotStart]

/-- Formula for `gswPhaseCoords` at $s = t + 1$ for $t \in I_p$. -/
lemma gswPhaseCoords_succ (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {p : Fin n} {t : ℕ}
    (ht : t ∈ gswPivotSteps M ω p) : gswPhaseCoords M ω p (t + 1) =
      ((activeSet (gswState M ω t) \ activeSet (gswState M ω (t + 1))).erase p).image
        (gswPerm M ω).symm := by
  have hne : t + 1 ≠ gswPivotStart M ω p := by linarith [gswPivotStart_le_of_mem ht]
  simp [gswPhaseCoords, gswPhaseImage, hne, ht]

/-- `gswActivePhaseCoords` is always a subset of `gswPhaseCoords`. -/
lemma gswActivePhaseCoords_subset_gswPhaseCoords (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (s : ℕ) : gswActivePhaseCoords M ω p s ⊆ gswPhaseCoords M ω p s := by
  dsimp [gswActivePhaseCoords]; split_ifs <;> simp

/-- For $t \in I_p$ and $s \le t$, `gswActivePhaseCoords` coincides with `gswPhaseCoords`. -/
lemma gswActivePhaseCoords_eq_gswPhaseCoords_of_le (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) {p : Fin n} {t s : ℕ} (ht : t ∈ gswPivotSteps M ω p) (hhi : s ≤ t) :
    gswActivePhaseCoords M ω p s = gswPhaseCoords M ω p s := by
  simp [gswActivePhaseCoords,
    activeSet_gswState_antitone M ω hhi (mem_activeSet_of_mem_gswPivotSteps ht)]
private lemma pivot_notMem_frozen_erase (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {j p : Fin n} {s : ℕ} (hj_piv : j ∈ gswPivotSet M ω) (hs_pos : 0 < s)
    (hs_mem : s - 1 ∈ gswPivotSteps M ω p) :
    j ∉ (activeSet (gswState M ω (s - 1)) \ activeSet (gswState M ω s)).erase p := by
  simp only [Finset.mem_erase, Finset.mem_sdiff]; rintro ⟨hjp, hj_in, hj_out⟩
  have hp_in_tp := mem_activeSet_of_mem_gswPivotSteps (gswPivotStart_mem hj_piv)
  rcases (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hj_piv)).2 with ⟨_, hptp⟩
  by_cases hcmp : gswPivotStart M ω j ≤ s - 1
  · rcases (mem_gswPivotSteps_iff.mp hs_mem) with ⟨_, hAs, hps⟩
    exact hjp <| (le_antisymm ((Finset.le_max' _ _ (activeSet_gswState_antitone M ω hcmp
      (Finset.max'_mem _ hAs))).trans_eq hptp) (Finset.le_max' _ j hj_in)).symm.trans hps
  · exact hj_out (activeSet_gswState_antitone M ω (show s ≤ gswPivotStart M ω j by omega) hp_in_tp)

/-- Pairwise disjointness of `gswPhaseCoords M ω p s` across all pairs $(p, s)$. -/
theorem pairwiseDisjoint_gswPhaseCoords (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    (Set.univ : Set (Fin n × ℕ)).PairwiseDisjoint (fun ps ↦ gswPhaseCoords M ω ps.1 ps.2) := by
  rintro ⟨p₁, s₁⟩ _ ⟨p₂, s₂⟩ _ hne
  change Disjoint (gswPhaseCoords M ω p₁ s₁) (gswPhaseCoords M ω p₂ s₂); rw [Finset.disjoint_left]
  intro r hr1 hr2
  rcases Finset.mem_image.mp hr1 with ⟨j, hj1, h1⟩
  rcases Finset.mem_image.mp hr2 with ⟨j', hj2, h2⟩
  have hjj' : j = j' := (gswPerm M ω).symm.injective (h1.trans h2.symm); subst hjj'
  dsimp [gswPhaseImage] at hj1 hj2; split_ifs at hj1 with hc1 hd1 <;> split_ifs at hj2 with hc2 hd2
  · simp only [Finset.mem_singleton] at hj1 hj2; subst hj1; subst hj2
    exact hne (Prod.ext rfl (hc1.2.trans hc2.2.symm))
  · simp only [Finset.mem_singleton] at hj1; subst hj1
    exact pivot_notMem_frozen_erase M ω hc1.1 hd2.1 hd2.2 hj2
  · exact Finset.notMem_empty _ hj2
  · simp only [Finset.mem_singleton] at hj2; subst hj2
    exact pivot_notMem_frozen_erase M ω hc2.1 hd1.1 hd1.2 hj1
  · simp only [Finset.mem_erase, Finset.mem_sdiff] at hj1 hj2
    have hs_eq : s₁ = s₂ := by_contra fun hs_ne ↦ by
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · exact hj1.2.2 (activeSet_gswState_antitone M ω (by omega) hj2.2.1)
      · exact hj2.2.2 (activeSet_gswState_antitone M ω (by omega) hj1.2.1)
    subst hs_eq
    rcases (mem_gswPivotSteps_iff.mp hd1.2).2 with ⟨_, hp1⟩
    rcases (mem_gswPivotSteps_iff.mp hd2.2).2 with ⟨_, hp2⟩
    exact hne (Prod.ext (hp1.symm.trans hp2) rfl)
  all_goals exact Finset.notMem_empty _ (by assumption)

/-- Pairwise disjointness of `gswActivePhaseCoords M ω p s` across all pairs $(p, s)$. -/
theorem pairwiseDisjoint_gswActivePhaseCoords (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    (Set.univ : Set (Fin n × ℕ)).PairwiseDisjoint
      (fun ps ↦ gswActivePhaseCoords M ω ps.1 ps.2) :=
  fun x hx y hy hxy ↦ (pairwiseDisjoint_gswPhaseCoords M ω hx hy hxy).mono
    (gswActivePhaseCoords_subset_gswPhaseCoords M ω x.1 x.2)
    (gswActivePhaseCoords_subset_gswPhaseCoords M ω y.1 y.2)
private lemma biUnion_gswPhaseCoords_Icc (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {p : Fin n} {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) :
    (Finset.Icc (gswPivotStart M ω p) t).biUnion (gswPhaseCoords M ω p) =
      Finset.univ.filter (fun r : Fin n ↦
        (activeSet (gswState M ω t)).card - 1 ≤ r.1 ∧ r.1 ≤ ((gswPerm M ω).symm p).1) := by
  have hp : p ∈ gswPivotSet M ω := mem_gswPivotSet_iff.mpr ⟨t, ht⟩
  have hle_tp := gswPivotStart_le_of_mem ht
  obtain ⟨k, hk⟩ : ∃ k, t - gswPivotStart M ω p = k := ⟨_, rfl⟩
  induction k generalizing t with
  | zero =>
    obtain rfl : t = gswPivotStart M ω p := by omega
    simp only [Finset.Icc_self, Finset.singleton_biUnion, gswPhaseCoords_pivotStart M ω hp]
    have hval := gswPerm_symm_pivot_val M ω hp; ext r
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  | succ k ih =>
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hu_ge : gswPivotStart M ω p ≤ u := by omega
    have hu : u ∈ gswPivotSteps M ω p := mem_gswPivotSteps_of_Icc ht hu_ge (Nat.le_succ u)
    rw [show Finset.Icc (gswPivotStart M ω p) (u + 1) =
        insert (u + 1) (Finset.Icc (gswPivotStart M ω p) u) by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.biUnion_insert, ih hu hu_ge (by omega), gswPhaseCoords_succ M ω hu]
    rcases (mem_gswPivotSteps_iff.mp hu).2 with ⟨hAu, hpu⟩
    rcases (mem_gswPivotSteps_iff.mp ht).2 with ⟨hAt, hpt⟩
    ext r; rw [Finset.mem_union, show r ∈
        ((activeSet (gswState M ω u) \ activeSet (gswState M ω (u + 1))).erase p).image
          (gswPerm M ω).symm ↔ gswPerm M ω r ∈
            (activeSet (gswState M ω u) \ activeSet (gswState M ω (u + 1))).erase p by
      rw [Finset.mem_image]; exact ⟨by rintro ⟨j, hj, heq⟩; rw [← heq]; simpa using hj,
        fun hj ↦ ⟨gswPerm M ω r, hj, by simp⟩⟩]
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hrAu := hpu ▸ gswPerm_mem_erase_iff_lt M ω hAu r
    have hrAt := hpt ▸ gswPerm_mem_erase_iff_lt M ω hAt r
    have hcard_le :=
      Nat.sub_le_sub_right (Finset.card_le_card (activeSet_gswState_subset_succ M ω u)) 1
    have hval_le : (activeSet (gswState M ω u)).card - 1 ≤ ((gswPerm M ω).symm p).1 := by
      rw [gswPerm_symm_pivot_val M ω hp]
      exact Nat.sub_le_sub_right (Finset.card_le_card (activeSet_gswState_antitone M ω hu_ge)) 1
    refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · rintro (⟨hjp, hjAu, hjAt⟩ | ⟨hlo, hhi⟩)
      · have := hrAu.mp (Finset.mem_erase.mpr ⟨hjp, hjAu⟩)
        have : ¬ r.1 < (activeSet (gswState M ω (u + 1))).card - 1 := fun h ↦
          hjAt (Finset.mem_of_mem_erase (hrAt.mpr h))
        omega
      · omega
    · by_cases hlt : r.1 < (activeSet (gswState M ω u)).card - 1
      · rcases Finset.mem_erase.mp (hrAu.mpr hlt) with ⟨h1, h2⟩
        exact Or.inl ⟨h1, h2, fun h ↦ (not_lt.mpr hlo) (hrAt.mp (Finset.mem_erase.mpr ⟨h1, h⟩))⟩
      · exact Or.inr ⟨by omega, hhi⟩

/-- Equation `(1.5)` for `gswPhaseCoords`: for $t \in I_p$, $M u_t$ decomposes over $Q^p_s$. -/
theorem toLp_mulVec_gswStepDir_eq_sum_gswPhaseCoords (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) {p : Fin n} {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) :
    WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)) =
      ∑ s ∈ Finset.Icc (gswPivotStart M ω p) t, ∑ r ∈ gswPhaseCoords M ω p s,
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r := by
  rw [toLp_mulVec_gswStepDir_eq_sum_Icc M ω ht, ← biUnion_gswPhaseCoords_Icc M ω ht,
    Finset.sum_biUnion]
  exact fun s₁ _ s₂ _ hne ↦ pairwiseDisjoint_gswPhaseCoords M ω (Set.mem_univ (p, s₁))
    (Set.mem_univ (p, s₂)) (fun h ↦ hne (Prod.mk.inj h).2)

/-- Equation `(1.5)` for `gswActivePhaseCoords`: $M u_t$ decomposes over $\tilde{Q}^p_s$. -/
theorem toLp_mulVec_gswStepDir_eq_sum_gswActivePhaseCoords (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) {p : Fin n} {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) :
    WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)) =
      ∑ s ∈ Finset.Icc (gswPivotStart M ω p) t, ∑ r ∈ gswActivePhaseCoords M ω p s,
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r := by
  rw [toLp_mulVec_gswStepDir_eq_sum_gswPhaseCoords M ω ht]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [gswActivePhaseCoords_eq_gswPhaseCoords_of_le M ω ht (Finset.mem_Icc.mp hs).2]

/-- Equation `(1.6)` for `gswPhaseCoords`: discrepancy change during pivot $p$'s phase. -/
theorem sum_gswPivotSteps_inner_mulVec_eq_phase_sum (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ t ∈ gswPivotSteps M ω p,
        gswStepSize M ω t * ⟪WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)), v⟫_ℝ =
      ∑ t ∈ gswPivotSteps M ω p, gswStepSize M ω t *
        ∑ s ∈ Finset.Icc (gswPivotStart M ω p) t, ∑ r ∈ gswPhaseCoords M ω p s,
          ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [toLp_mulVec_gswStepDir_eq_sum_gswPhaseCoords M ω ht, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_left _ _ _

/-- Equation `(1.6)` for `gswActivePhaseCoords`: discrepancy change during pivot $p$'s phase. -/
theorem sum_gswPivotSteps_inner_mulVec_eq_activePhase_sum (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ t ∈ gswPivotSteps M ω p,
        gswStepSize M ω t * ⟪WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)), v⟫_ℝ =
      ∑ t ∈ gswPivotSteps M ω p, gswStepSize M ω t *
        ∑ s ∈ Finset.Icc (gswPivotStart M ω p) t, ∑ r ∈ gswActivePhaseCoords M ω p s,
          ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ := by
  rw [sum_gswPivotSteps_inner_mulVec_eq_phase_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun s hs ↦ by
    rw [gswActivePhaseCoords_eq_gswPhaseCoords_of_le M ω ht (Finset.mem_Icc.mp hs).2]

/-- At any step $t \in I_p$, the coordinate increment $X_{t+1}(p) - X_t(p)$ equals $\delta_t$. -/
lemma gswState_succ_sub_of_mem_gswPivotSteps (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {p : Fin n} {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) :
    gswState M ω (t + 1) p - gswState M ω t p = gswStepSize M ω t := by
  rw [gswState_succ_eq_add_smul, gswStepDir_of_mem_gswPivotSteps ht]
  simp [gswDir_pivot M (mem_activeSet_of_mem_gswPivotSteps ht)]

/-- For $t \ge t_p$ outside $I_p$ ($p \in \mathcal{P}$), $X_{t+1}(p) - X_t(p) = 0$. -/
lemma gswState_succ_sub_of_ge_notMem_gswPivotSteps (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) {p : Fin n} (hp : p ∈ gswPivotSet M ω) {t : ℕ}
    (hlo : gswPivotStart M ω p ≤ t) (hnot : t ∉ gswPivotSteps M ω p) :
    gswState M ω (t + 1) p - gswState M ω t p = 0 := by
  rw [gswState_succ_eq_add_smul]
  simp [gswStepDir, gswStateDir_eq_zero_of_notMem M
    (notMem_activeSet_of_ge_gswPivotStart_notMem hp hlo hnot)]

/-- Total discrepancy vector $M X$ decomposes across pivots $p \in \mathcal{P}$ and $t \in I_p$. -/
theorem toLp_mulVec_gswOutput_eq_sum_pivots (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    WithLp.toLp 2 (M.mulVec (gswOutput M ω)) =
      ∑ p ∈ gswPivotSet M ω, ∑ t ∈ gswPivotSteps M ω p,
        gswStepSize M ω t • WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)) := by
  have htele : ∀ k : ℕ, WithLp.toLp 2 (M.mulVec (gswState M ω k)) =
      ∑ t ∈ Finset.range k, gswStepSize M ω t • WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)) := by
    intro k; induction k with
    | zero => simp [Matrix.mulVec_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, gswState_succ_eq_add_smul, Matrix.mulVec_add,
        Matrix.mulVec_smul]; ext i; simp
  rw [gswOutput_def, htele n, ← Finset.sum_subset (Finset.filter_subset
    (fun t ↦ (activeSet (gswState M ω t)).Nonempty) (Finset.range n))]
  · rw [show (Finset.range n).filter (fun t ↦ (activeSet (gswState M ω t)).Nonempty) =
        (gswPivotSet M ω).biUnion (gswPivotSteps M ω) by
      ext t; simp only [Finset.mem_biUnion, mem_gswPivotSet_iff, mem_gswPivotSteps_iff,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨ht, hA⟩ ↦ ⟨gswPivot M ω t hA, ⟨t, mem_gswPivotSteps_iff.mpr ⟨ht, hA, rfl⟩⟩,
        ht, hA, rfl⟩, by rintro ⟨_, _, ht, hA, _⟩; exact ⟨ht, hA⟩⟩, Finset.sum_biUnion]
    intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro t ht1 ht2
    rcases (mem_gswPivotSteps_iff.mp ht1).2 with ⟨_, hp1⟩
    rcases (mem_gswPivotSteps_iff.mp ht2).2 with ⟨_, hp2⟩
    exact hne (hp1.symm.trans hp2)
  · intro t ht hnot; simp only [Finset.mem_filter] at hnot
    have hnotA : ¬ (activeSet (gswState M ω t)).Nonempty := fun hA ↦ hnot ⟨ht, hA⟩
    have hzero : gswStepSize M ω t = 0 := by
      simp [gswStepSize, Finset.mem_range.mp ht, stateStepScalar, hnotA]
    simp [hzero]

/-- Adapted phase coefficient over $\tilde{Q}^p_s$. -/
noncomputable def gswAdaptedCoeff (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (p : Fin n)
    (s : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ r ∈ gswActivePhaseCoords M ω p s,
    ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ

/-- Explicit definitional formula for `gswAdaptedCoeff`. -/
lemma gswAdaptedCoeff_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (p : Fin n) (s : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) : gswAdaptedCoeff M ω p s v =
      ∑ r ∈ gswActivePhaseCoords M ω p s,
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ := by rfl

/-- At $s = t_p$ ($p \in \mathcal{P}$), `gswAdaptedCoeff` equals the residual inner product. -/
theorem gswAdaptedCoeff_pivotStart (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {p : Fin n}
    (hp : p ∈ gswPivotSet M ω) (v : EuclideanSpace ℝ (Fin d)) :
    gswAdaptedCoeff M ω p (gswPivotStart M ω p) v =
      ⟪matrixCol M p -
        (colSpan M ((activeSet (gswState M ω (gswPivotStart M ω p))).erase p)).starProjection
          (matrixCol M p), v⟫_ℝ := by
  have htp := gswPivotStart_mem hp
  have h11 := toLp_mulVec_gswStepDir_eq_sum_Icc M ω htp
  have hval := gswPerm_symm_pivot_val M ω hp
  rw [show Finset.univ.filter (fun r : Fin n ↦
      (activeSet (gswState M ω (gswPivotStart M ω p))).card - 1 ≤ r.1 ∧
        r.1 ≤ ((gswPerm M ω).symm p).1) = {(gswPerm M ω).symm p} by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega, Finset.sum_singleton, gswStepDir_of_mem_gswPivotSteps htp,
    toLp_mulVec_gswDir M (mem_activeSet_of_mem_gswPivotSteps htp)] at h11
  rw [gswAdaptedCoeff_def, gswActivePhaseCoords_pivotStart M ω hp, Finset.sum_singleton,
    ← real_inner_smul_left, ← h11]

/-- At $s = t + 1$ ($t \in I_p, p \in \mathcal{A}_{t+1}$), `gswAdaptedCoeff` is the projection
difference inner product. -/
theorem gswAdaptedCoeff_succ_of_mem (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) {p : Fin n}
    {t : ℕ} (ht : t ∈ gswPivotSteps M ω p) (hp_next : p ∈ activeSet (gswState M ω (t + 1)))
    (v : EuclideanSpace ℝ (Fin d)) :
    gswAdaptedCoeff M ω p (t + 1) v =
      ⟪(colSpan M ((activeSet (gswState M ω t)).erase p)).starProjection (matrixCol M p) -
        (colSpan M ((activeSet (gswState M ω (t + 1))).erase p)).starProjection (matrixCol M p),
        v⟫_ℝ := by
  have hA1 : (activeSet (gswState M ω (t + 1))).Nonempty := ⟨p, hp_next⟩
  have ht1_lt := (activeSet_gswState_nonempty_iff_lt_gswRunningTime M ω (t + 1)).mp hA1 |>.trans_le
    (gswRunningTime_le M ω)
  rcases (mem_gswPivotSteps_iff.mp ht).2 with ⟨_, hpt⟩
  have ht1 : t + 1 ∈ gswPivotSteps M ω p := mem_gswPivotSteps_iff.mpr ⟨ht1_lt, hA1, le_antisymm
    ((Finset.le_max' _ _ (activeSet_gswState_subset_succ M ω t (Finset.max'_mem _ hA1))).trans_eq
      hpt) (Finset.le_max' _ p hp_next)⟩
  have heq_t := toLp_mulVec_gswStepDir_eq_sum_gswActivePhaseCoords M ω ht
  have heq_t1 := toLp_mulVec_gswStepDir_eq_sum_gswActivePhaseCoords M ω ht1
  have hle_tp := gswPivotStart_le_of_mem ht
  rw [show Finset.Icc (gswPivotStart M ω p) (t + 1) =
      insert (t + 1) (Finset.Icc (gswPivotStart M ω p) t) by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)] at heq_t1
  rw [gswAdaptedCoeff_def, ← Finset.sum_congr rfl fun r _ ↦ real_inner_smul_left _ _ _, ← sum_inner,
    show ∑ r ∈ gswActivePhaseCoords M ω p (t + 1),
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r =
        WithLp.toLp 2 (M.mulVec (gswStepDir M ω (t + 1))) -
          WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)) by rw [heq_t1, heq_t, add_sub_cancel_right],
    gswStepDir_of_mem_gswPivotSteps ht1, toLp_mulVec_gswDir M hp_next,
    gswStepDir_of_mem_gswPivotSteps ht,
    toLp_mulVec_gswDir M (mem_activeSet_of_mem_gswPivotSteps ht), sub_sub_sub_cancel_left]

/-- Outside the two active phase cases, `gswAdaptedCoeff` vanishes. -/
lemma gswAdaptedCoeff_eq_zero_otherwise (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {p : Fin n} {s : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (h1 : ¬ (p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p))
    (h2 : ¬ (0 < s ∧ s - 1 ∈ gswPivotSteps M ω p ∧ p ∈ activeSet (gswState M ω s))) :
    gswAdaptedCoeff M ω p s v = 0 := by
  rw [gswAdaptedCoeff_def]; by_cases hp_in : p ∈ activeSet (gswState M ω s)
  · have h3 : ¬ (0 < s ∧ s - 1 ∈ gswPivotSteps M ω p) := fun h ↦ h2 ⟨h.1, h.2, hp_in⟩
    simp only [gswActivePhaseCoords, gswPhaseCoords, gswPhaseImage, h1, h3, hp_in, or_true,
      ↓reduceIte, Finset.image_empty, Finset.sum_empty]
  · simp only [gswActivePhaseCoords, h1, hp_in, or_self, ↓reduceIte, Finset.sum_empty]

/-- Prefix measurability of `gswAdaptedCoeff` for $s \le R$. -/
theorem gswAdaptedCoeff_eq_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ) {R s : ℕ} (hs : s ≤ R)
    (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : GSWOutcome n}
    (h : prefixProj R ω₁ = prefixProj R ω₂) :
    gswAdaptedCoeff M ω₁ p s v = gswAdaptedCoeff M ω₂ p s v := by
  have hpiv_iff : ∀ u ≤ R, (u ∈ gswPivotSteps M ω₁ p ↔ u ∈ gswPivotSteps M ω₂ p) := fun u hu ↦ by
    have hst := gswState_eq_of_prefixProj_eq_of_le M hu h
    simp only [mem_gswPivotSteps_iff, gswPivot]; simp_rw [hst]
  have hstart_iff : (p ∈ gswPivotSet M ω₁ ∧ s = gswPivotStart M ω₁ p) ↔
      (p ∈ gswPivotSet M ω₂ ∧ s = gswPivotStart M ω₂ p) := by
    have hchar : ∀ ω : GSWOutcome n, (p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p) ↔
        s ∈ gswPivotSteps M ω p ∧ ∀ u < s, u ∉ gswPivotSteps M ω p := fun ω ↦
      ⟨by rintro ⟨hp, rfl⟩; exact ⟨gswPivotStart_mem hp,
            fun u hu hmem ↦ not_le.mpr hu (gswPivotStart_le_of_mem hmem)⟩,
        fun ⟨hsmem, hmin⟩ ↦ ⟨mem_gswPivotSet_iff.mpr ⟨s, hsmem⟩,
          le_antisymm (by_contra fun hlt ↦ hmin _ (not_le.mp hlt)
            (gswPivotStart_mem (mem_gswPivotSet_iff.mpr ⟨s, hsmem⟩)))
            (gswPivotStart_le_of_mem hsmem)⟩⟩
    rw [hchar ω₁, hchar ω₂]; exact and_congr (hpiv_iff s hs)
      (forall_congr' fun u ↦ imp_congr_right fun hu ↦ not_congr (hpiv_iff u (hu.le.trans hs)))
  by_cases hc1 : p ∈ gswPivotSet M ω₁ ∧ s = gswPivotStart M ω₁ p
  · rcases hc1 with ⟨hp1, hs1⟩; rcases hstart_iff.mp ⟨hp1, hs1⟩ with ⟨hp2, hs2⟩
    have h1 := gswAdaptedCoeff_pivotStart M ω₁ hp1 v
    have h2 := gswAdaptedCoeff_pivotStart M ω₂ hp2 v
    rw [← hs1] at h1; rw [← hs2] at h2; rw [h1, h2, gswState_eq_of_prefixProj_eq_of_le M hs h]
  · have hsucc_iff : (0 < s ∧ s - 1 ∈ gswPivotSteps M ω₁ p ∧ p ∈ activeSet (gswState M ω₁ s)) ↔
        (0 < s ∧ s - 1 ∈ gswPivotSteps M ω₂ p ∧ p ∈ activeSet (gswState M ω₂ s)) :=
      and_congr_right fun _ ↦ and_congr (hpiv_iff (s - 1) (by omega))
        (by rw [gswState_eq_of_prefixProj_eq_of_le M hs h])
    by_cases hd1 : 0 < s ∧ s - 1 ∈ gswPivotSteps M ω₁ p ∧ p ∈ activeSet (gswState M ω₁ s)
    · have hd2 := hsucc_iff.mp hd1; obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hd1 hd2
      rw [gswAdaptedCoeff_succ_of_mem M ω₁ hd1.2.1 hd1.2.2 v,
        gswAdaptedCoeff_succ_of_mem M ω₂ hd2.2.1 hd2.2.2 v,
        gswState_eq_of_prefixProj_eq_of_le M (Nat.le_of_succ_le hs) h,
        gswState_eq_of_prefixProj_eq_of_le M hs h]
    · rw [gswAdaptedCoeff_eq_zero_otherwise M ω₁ v hc1 hd1,
        gswAdaptedCoeff_eq_zero_otherwise M ω₂ v (mt hstart_iff.mpr hc1) (mt hsucc_iff.mpr hd1)]

end Papers.arxiv_2404_03534
