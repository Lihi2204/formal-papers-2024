module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.HilbertSpaces

/-!
# Upper-Triangular Operators and Eigenbases on Locally Finite Lower-Set Posets

Well-founded construction and uniqueness of the unitriangular eigenbasis of an upper-triangular
operator on a poset with finite principal lower sets, lower-set span identities, iterate coordinate
expansions, and relative orthogonal-complement lemmas in `DualMeasureL2` and real inner product
spaces, from Sections 3.5, 3.6, 3.7, and 3.8.3 of Nikita Lvov, *A Random Walk on the Category of
Finite Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_06492.icFinsetOfFinite`, `wellFounded_lt_of_icFinset`.
* `Papers.arxiv_2408_06492.triangularEigenbasis`, `map_triangularEigenbasis`,
  `eq_triangularEigenbasis_of_eigenvec`, `linearIndependent_triangularEigenbasis`,
  `span_triangularEigenbasis_ic_eq`, `span_triangularEigenbasis_io_eq`,
  `span_range_triangularEigenbasis`, `triangularBasis`,
  `exists_finsupp_pow_eq_sum_triangularEigenbasis`.
* `Papers.arxiv_2408_06492.linearIndependent_dualMeasureL2_of_triangular`,
  `span_dualMeasureL2_ic_eq_unitPointMeasure`, `span_dualMeasureL2_io_eq_unitPointMeasure`,
  `span_range_dualMeasureL2_eq_unitPointMeasure`,
  `topologicalClosure_span_range_dualMeasureL2_of_triangular`,
  `unitPointMeasure_mem_span_ic_of_triangular`, `inner_unitPointMeasure_eq_zero_of_mem_span_io`,
  `mem_span_singleton_of_mem_span_ic_of_ortho_io`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`: `\label{lem:explicitdel}`, and Section 3.8.3 lower-set
orthogonality.
-/

public section

namespace Papers.arxiv_2408_06492

open scoped InnerProduct InnerProductSpace Topology

section TriangularOperators

/-- Build a principal-lower-set finset family `I → Finset I` from set-finiteness of lower sets
`{j : I | j ≤ i}`. -/
noncomputable def icFinsetOfFinite {I : Type*} [PartialOrder I]
    (hfin : ∀ i : I, Set.Finite {j : I | j ≤ i}) (i : I) : Finset I :=
  (hfin i).toFinset

@[simp, grind =]
theorem mem_icFinsetOfFinite {I : Type*} [PartialOrder I]
    (hfin : ∀ i : I, Set.Finite {j : I | j ≤ i}) (i j : I) :
    j ∈ icFinsetOfFinite hfin i ↔ j ≤ i :=
  (hfin i).mem_toFinset

/-- On any partially ordered set with finite principal lower sets, the strict order `(<)` is
well-founded via the cardinality of `{k : I | k ≤ i}`. -/
theorem wellFounded_lt_of_icFinset {I : Type*} [PartialOrder I] (icFinset : I → Finset I)
    (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i) :
    WellFounded ((· < ·) : I → I → Prop) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun i ↦ (icFinset i).card))
    (fun {j i} hji ↦ Finset.card_lt_card ?_) (InvImage.wf _ Nat.lt_wfRel.wf)
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨fun k hk ↦ (hic i k).mpr (((hic j k).mp hk).trans hji.le),
    fun heq ↦ hji.not_ge ((hic j i).mp (heq ▸ (hic i i).mpr le_rfl))⟩

private abbrev upperRel {I : Type*} [PartialOrder I] (icFinset : I → Finset I) (i j k : I) : Prop :=
  j ∈ icFinset i ∧ k < j

private lemma wf_upperRel {I : Type*} [PartialOrder I] (icFinset : I → Finset I) (i : I) :
    WellFounded (upperRel icFinset i) := by
  classical
  refine Subrelation.wf
    (r := InvImage (· < ·) (fun x ↦ ((icFinset i).filter (fun m ↦ x < m)).card))
    (fun {j k} ⟨hj, hkj⟩ ↦ Finset.card_lt_card ?_) (InvImage.wf _ Nat.lt_wfRel.wf)
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun m hm ↦ ?_, fun heq ↦ ?_⟩
  · rcases Finset.mem_filter.mp hm with ⟨hmi, hjm⟩
    exact Finset.mem_filter.mpr ⟨hmi, hkj.trans hjm⟩
  · have hj_mem : j ∈ (icFinset i).filter (fun m ↦ k < m) := Finset.mem_filter.mpr ⟨hj, hkj⟩
    rw [← heq] at hj_mem
    exact lt_irrefl j (Finset.mem_filter.mp hj_mem).2

private lemma finsupp_sum_apply {I α : Type*} (s : Finset α) (f : α → I →₀ ℝ) (k : I) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k :=
  map_sum (Finsupp.lapply (R := ℝ) k) f s

private noncomputable def triangularCoeff {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i : I) : I → ℝ :=
  let _ : DecidableRel (· = · : I → I → Prop) := fun a b ↦ Classical.propDecidable (a = b)
  let _ : DecidableRel (· < · : I → I → Prop) := fun a b ↦ Classical.propDecidable (a < b)
  (wf_upperRel icFinset i).fix fun k rec ↦
    if k = i then 1
    else if k < i then
      (d i - d k)⁻¹ * ∑ j ∈ ((icFinset i).filter (fun j ↦ k < j)).attach,
        rec j.1 ⟨(Finset.mem_filter.mp j.2).1, (Finset.mem_filter.mp j.2).2⟩ *
          T (Finsupp.single j.1 1) k
    else 0

private lemma triangularCoeff_eq {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i k : I)
    [Decidable (k = i)] [DecidablePred (fun j : I ↦ k < j)] :
    triangularCoeff icFinset T d i k =
      if k = i then 1
      else if k < i then
        (d i - d k)⁻¹ * ∑ j ∈ (icFinset i).filter (fun j ↦ k < j),
          triangularCoeff icFinset T d i j * T (Finsupp.single j 1) k
      else 0 := by
  let _ : DecidableRel (· = · : I → I → Prop) := fun a b ↦ Classical.propDecidable (a = b)
  let _ : DecidableRel (· < · : I → I → Prop) := fun a b ↦ Classical.propDecidable (a < b)
  have hfix := (wf_upperRel icFinset i).fix_eq (fun k rec ↦
    if k = i then (1 : ℝ)
    else if k < i then
      (d i - d k)⁻¹ * ∑ j ∈ ((icFinset i).filter (fun j ↦ k < j)).attach,
        rec j.1 ⟨(Finset.mem_filter.mp j.2).1, (Finset.mem_filter.mp j.2).2⟩ *
          T (Finsupp.single j.1 1) k
    else 0) k
  change triangularCoeff icFinset T d i k = _ at hfix
  rw [hfix]
  by_cases hki : k = i
  · simp [hki]
  · by_cases hklt : k < i
    · simp only [hki, ↓reduceIte, hklt]
      congr 1
      exact (Finset.sum_attach _
        (fun j ↦ triangularCoeff icFinset T d i j * T (Finsupp.single j 1) k)).trans
        (Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl)
    · simp [hki, hklt]

/-- The canonical unitriangular eigenbasis $e : I \to (I \to_0 \mathbb{R})$ of an upper-triangular
operator $T$ with diagonal $d$, normalized by $e_i(i) = 1$ and supported on $\{j \mid j \le i\}$. -/
noncomputable def triangularEigenbasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (_hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i : I) : I →₀ ℝ :=
  ∑ j ∈ icFinset i, triangularCoeff icFinset T d i j • Finsupp.single j 1

private lemma triangularEigenbasis_apply {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i k : I) :
    triangularEigenbasis icFinset hic T d i k = triangularCoeff icFinset T d i k := by
  classical
  rw [triangularEigenbasis, finsupp_sum_apply]
  by_cases hk : k ∈ icFinset i
  · rw [Finset.sum_eq_single k
      (fun j _ hjk ↦ by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hjk.symm, smul_zero])
      (fun hnot ↦ absurd hk hnot)]
    simp
  · have hnot_le : ¬ k ≤ i := fun hle ↦ hk ((hic i k).mpr hle)
    have hzero_sum : ∑ j ∈ icFinset i,
        (triangularCoeff icFinset T d i j • Finsupp.single j (1 : ℝ)) k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hkj, smul_zero]
    rw [hzero_sum, triangularCoeff_eq]
    simp [show k ≠ i from fun h ↦ hnot_le h.le, show ¬ k < i from fun h ↦ hnot_le h.le]

/-- Each vector `triangularEigenbasis icFinset hic T d i` has unit diagonal entry $e_i(i) = 1$. -/
@[simp, grind =]
theorem triangularEigenbasis_apply_self {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i : I) :
    triangularEigenbasis icFinset hic T d i i = 1 := by
  classical rw [triangularEigenbasis_apply, triangularCoeff_eq]; simp

/-- `triangularEigenbasis icFinset hic T d i` vanishes outside the principal lower set
$\{j \mid j \le i\}$. -/
theorem triangularEigenbasis_apply_eq_zero_of_not_le {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) {i j : I} (h : ¬ j ≤ i) :
    triangularEigenbasis icFinset hic T d i j = 0 := by
  classical
  rw [triangularEigenbasis_apply, triangularCoeff_eq]
  simp [show j ≠ i from fun heq ↦ h heq.le, show ¬ j < i from fun hlt ↦ h hlt.le]

/-- Every nonzero coordinate of `triangularEigenbasis icFinset hic T d i` satisfies $j \le i$. -/
theorem le_of_triangularEigenbasis_apply_ne_zero {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) {i j : I}
    (hne : triangularEigenbasis icFinset hic T d i j ≠ 0) : j ≤ i := by
  by_contra hnot; exact hne (triangularEigenbasis_apply_eq_zero_of_not_le icFinset hic T d hnot)

/-- Unitriangular expansion $e_i = 1_i + \sum_{j < i} e_i(j) 1_j$. -/
theorem triangularEigenbasis_eq_single_add_sum_erase {I : Type*} [PartialOrder I] [DecidableEq I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i : I) :
    triangularEigenbasis icFinset hic T d i =
      Finsupp.single i 1 +
        ∑ j ∈ (icFinset i).erase i,
          (triangularEigenbasis icFinset hic T d i j) • Finsupp.single j 1 := by
  ext k; rw [Finsupp.add_apply, finsupp_sum_apply]
  by_cases hki : k = i
  · subst hki
    rw [triangularEigenbasis_apply_self, Finsupp.single_eq_same,
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm,
          smul_zero], add_zero]
  · rw [Finsupp.single_eq_of_ne hki, zero_add]
    by_cases hk : k ∈ icFinset i
    · have hke : k ∈ (icFinset i).erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hjk.symm, smul_zero])
        (fun hnot ↦ absurd hke hnot)]
      simp
    · rw [triangularEigenbasis_apply_eq_zero_of_not_le icFinset hic T d
        (fun hle ↦ hk ((hic i k).mpr hle))]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hjk : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_of_mem_erase hj)
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hjk, smul_zero]).symm

/-- **Eigenfunction property**: if $T$ is upper-triangular with diagonal $d$ and strictly distinct
diagonal entries on comparable elements, then $T(e_i) = d(i) e_i$ for every $i \in I$. -/
theorem map_triangularEigenbasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ)
    (hT_tri : ∀ i j : I, T (Finsupp.single i 1) j ≠ 0 → j ≤ i)
    (hT_diag : ∀ i : I, T (Finsupp.single i 1) i = d i)
    (hd : ∀ ⦃i j : I⦄, j < i → d j ≠ d i) (i : I) :
    T (triangularEigenbasis icFinset hic T d i) =
      d i • triangularEigenbasis icFinset hic T d i := by
  classical
  ext k
  have hlhs : T (triangularEigenbasis icFinset hic T d i) k =
      ∑ j ∈ (icFinset i).filter (fun j ↦ k ≤ j),
        triangularCoeff icFinset T d i j * T (Finsupp.single j 1) k := by
    rw [triangularEigenbasis, map_sum, finsupp_sum_apply]
    refine (Finset.sum_subset (s₁ := (icFinset i).filter (fun j ↦ k ≤ j)) (s₂ := icFinset i)
      (Finset.filter_subset _ _) fun j hji hjnot ↦ ?_).symm.trans ?_
    · have hnot_le : ¬ k ≤ j := fun hkj ↦ hjnot (Finset.mem_filter.mpr ⟨hji, hkj⟩)
      have hTz : T (Finsupp.single j 1) k = 0 := by by_contra hne; exact hnot_le (hT_tri j k hne)
      rw [LinearMap.map_smul, Finsupp.smul_apply, smul_eq_mul, hTz, mul_zero]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [LinearMap.map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hlhs, Finsupp.smul_apply, smul_eq_mul, triangularEigenbasis_apply]
  by_cases hki : k ≤ i
  · rcases eq_or_lt_of_le hki with rfl | hklt
    · have hfilt : (icFinset k).filter (fun j ↦ k ≤ j) = {k} := by
        ext j; simp only [Finset.mem_filter, hic, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
      have hself : triangularCoeff icFinset T d k k = 1 := by rw [triangularCoeff_eq]; simp
      rw [hfilt, Finset.sum_singleton, hT_diag k, hself, one_mul, mul_one]
    · have hfilt : (icFinset i).filter (fun j ↦ k ≤ j) =
          insert k ((icFinset i).filter (fun j ↦ k < j)) := by
        ext j; simp only [Finset.mem_filter, hic, Finset.mem_insert]
        exact ⟨fun ⟨hji, hkj⟩ ↦ (eq_or_lt_of_le hkj).elim (Or.inl ∘ Eq.symm)
          (fun hlt ↦ Or.inr ⟨hji, hlt⟩),
          fun h ↦ h.elim (fun hjk ↦ ⟨hjk ▸ hki, hjk.ge⟩) (fun ⟨hji, hlt⟩ ↦ ⟨hji, hlt.le⟩)⟩
      have hnotMem : k ∉ (icFinset i).filter (fun j ↦ k < j) := fun hm ↦
        lt_irrefl k (Finset.mem_filter.mp hm).2
      have hrec : triangularCoeff icFinset T d i k =
          (d i - d k)⁻¹ * ∑ j ∈ (icFinset i).filter (fun j ↦ k < j),
            triangularCoeff icFinset T d i j * T (Finsupp.single j 1) k := by
        rw [triangularCoeff_eq]; simp [hklt.ne, hklt]
      have hd_ne : d i - d k ≠ 0 := sub_ne_zero.mpr (hd hklt).symm
      have hsum_lt : ∑ j ∈ (icFinset i).filter (fun j ↦ k < j),
          triangularCoeff icFinset T d i j * T (Finsupp.single j 1) k =
            (d i - d k) * triangularCoeff icFinset T d i k := by
        rw [hrec, mul_inv_cancel_left₀ hd_ne]
      rw [hfilt, Finset.sum_insert hnotMem, hT_diag k, hsum_lt]; ring
  · have hfilt : (icFinset i).filter (fun j ↦ k ≤ j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j hji hkj ↦ hki (hkj.trans ((hic i j).mp hji))
    rw [hfilt, Finset.sum_empty, triangularCoeff_eq]
    simp [show k ≠ i from fun h ↦ hki h.le, show ¬ k < i from fun h ↦ hki h.le]

/-- Powers $T^N$ act on each eigenbasis element $e_i$ by scalar multiplication by $d(i)^N$. -/
theorem pow_map_triangularEigenbasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ)
    (hT_tri : ∀ i j : I, T (Finsupp.single i 1) j ≠ 0 → j ≤ i)
    (hT_diag : ∀ i : I, T (Finsupp.single i 1) i = d i)
    (hd : ∀ ⦃i j : I⦄, j < i → d j ≠ d i) (i : I) (N : ℕ) :
    (T ^ N) (triangularEigenbasis icFinset hic T d i) =
      (d i ^ N) • triangularEigenbasis icFinset hic T d i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : (T ^ (N + 1)) (triangularEigenbasis icFinset hic T d i) =
        T ((T ^ N) (triangularEigenbasis icFinset hic T d i)) := by rw [pow_succ']; rfl
    rw [hstep, ih, LinearMap.map_smul,
      map_triangularEigenbasis icFinset hic T d hT_tri hT_diag hd i, smul_smul, pow_succ]

/-- **Uniqueness of the unitriangular eigenbasis**: any eigenvector $v$ of $T$ with eigenvalue
$d(i)$, normalized by $v(i) = 1$ and supported on $\{j \mid j \le i\}$, equals
`triangularEigenbasis icFinset hic T d i`. -/
theorem eq_triangularEigenbasis_of_eigenvec {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ)
    (hT_tri : ∀ i j : I, T (Finsupp.single i 1) j ≠ 0 → j ≤ i)
    (hT_diag : ∀ i : I, T (Finsupp.single i 1) i = d i)
    (hd : ∀ ⦃i j : I⦄, j < i → d j ≠ d i) {i : I} {v : I →₀ ℝ}
    (hv_eig : T v = d i • v) (hvi : v i = 1) (hv_tri : ∀ j : I, v j ≠ 0 → j ≤ i) :
    v = triangularEigenbasis icFinset hic T d i := by
  classical
  have hv_exp : v = ∑ j ∈ icFinset i, v j • Finsupp.single j 1 := by
    ext k; rw [finsupp_sum_apply]
    by_cases hk : k ∈ icFinset i
    · rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hjk.symm, smul_zero])
        (fun hnot ↦ absurd hk hnot)]
      simp
    · have hvk : v k = 0 := by by_contra hne; exact hk ((hic i k).mpr (hv_tri k hne))
      rw [hvk]
      refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
      have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hjk, smul_zero]
  ext k; rw [triangularEigenbasis_apply]
  refine (wf_upperRel icFinset i).induction (C := fun k ↦ v k = triangularCoeff icFinset T d i k)
    k fun k ih ↦ ?_
  rw [triangularCoeff_eq]
  split_ifs with h1 h2
  · subst h1; exact hvi
  · have hTk : T v k = d i * v k := by rw [hv_eig, Finsupp.smul_apply, smul_eq_mul]
    have hTk_sum : T v k =
        ∑ j ∈ (icFinset i).filter (fun j ↦ k ≤ j), v j * T (Finsupp.single j 1) k := by
      conv_lhs => rw [hv_exp]
      rw [map_sum, finsupp_sum_apply]
      refine (Finset.sum_subset (s₁ := (icFinset i).filter (fun j ↦ k ≤ j)) (s₂ := icFinset i)
        (Finset.filter_subset _ _) fun j hji hjnot ↦ ?_).symm.trans ?_
      · have hnot_le : ¬ k ≤ j := fun hkj ↦ hjnot (Finset.mem_filter.mpr ⟨hji, hkj⟩)
        have hTz : T (Finsupp.single j 1) k = 0 := by by_contra hne; exact hnot_le (hT_tri j k hne)
        rw [LinearMap.map_smul, Finsupp.smul_apply, smul_eq_mul, hTz, mul_zero]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [LinearMap.map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hfilt : (icFinset i).filter (fun j ↦ k ≤ j) =
        insert k ((icFinset i).filter (fun j ↦ k < j)) := by
      ext j; simp only [Finset.mem_filter, hic, Finset.mem_insert]
      exact ⟨fun ⟨hji, hkj⟩ ↦ (eq_or_lt_of_le hkj).elim (Or.inl ∘ Eq.symm)
        (fun hlt ↦ Or.inr ⟨hji, hlt⟩),
        fun h ↦ h.elim (fun hjk ↦ ⟨hjk ▸ h2.le, hjk.ge⟩) (fun ⟨hji, hlt⟩ ↦ ⟨hji, hlt.le⟩)⟩
    have hnotMem : k ∉ (icFinset i).filter (fun j ↦ k < j) := fun hm ↦
      lt_irrefl k (Finset.mem_filter.mp hm).2
    rw [hfilt, Finset.sum_insert hnotMem, hT_diag k] at hTk_sum
    have hdiff : (d i - d k) * v k =
        ∑ j ∈ (icFinset i).filter (fun j ↦ k < j), v j * T (Finsupp.single j 1) k := by linarith
    have hd_ne : d i - d k ≠ 0 := sub_ne_zero.mpr (hd h2).symm
    rw [← inv_mul_cancel_left₀ hd_ne (v k), hdiff]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rcases Finset.mem_filter.mp hj with ⟨hji, hkj⟩; rw [ih j ⟨hji, hkj⟩]
  · have hnot_le : ¬ k ≤ i := fun hle ↦ (eq_or_lt_of_le hle).elim h1 h2
    by_contra hne; exact hnot_le (hv_tri k hne)

private lemma linearIndependent_of_eval_triangular {I M : Type*} [PartialOrder I]
    [AddCommGroup M] [Module ℝ M] (eval : I → (M →ₗ[ℝ] ℝ)) {ψ : I → M}
    (h_tri : ∀ i j : I, eval j (ψ i) ≠ 0 → j ≤ i)
    (h_diag : ∀ i : I, eval i (ψ i) ≠ 0) :
    LinearIndependent ℝ ψ := by
  rw [linearIndependent_iff]; intro l hl; by_contra hl_ne
  obtain ⟨m, hm_max⟩ := l.support.exists_maximal (Finsupp.support_nonempty_iff.mpr hl_ne)
  have heval : eval m ((Finsupp.linearCombination ℝ ψ) l) = 0 := by rw [hl, map_zero]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at heval
  have hsingle : ∑ i ∈ l.support, eval m (l i • ψ i) = l m * eval m (ψ m) := by
    rw [Finset.sum_eq_single m]
    · exact LinearMap.map_smul (eval m) (l m) (ψ m)
    · intro i hi him; rw [LinearMap.map_smul, smul_eq_mul]
      have hz : eval m (ψ i) = 0 := by
        by_contra hne; have hmi : m ≤ i := h_tri i m hne
        exact him (le_antisymm (hm_max.2 hi hmi) hmi)
      rw [hz, mul_zero]
    · intro hnot; exact absurd hm_max.1 hnot
  rw [hsingle, mul_eq_zero] at heval
  exact (Finsupp.mem_support_iff.mp hm_max.1) (heval.resolve_right (h_diag m))

private lemma mem_span_ic_of_triangular_sub {I M : Type*} [PartialOrder I]
    [AddCommGroup M] [Module ℝ M] (hwf : WellFounded ((· < ·) : I → I → Prop))
    {b ψ : I → M} {c : I → ℝ} (hc : ∀ i : I, c i ≠ 0)
    (hsub : ∀ i : I, ψ i - c i • b i ∈ Submodule.span ℝ (b '' {j | j < i})) (i : I) :
    b i ∈ Submodule.span ℝ (ψ '' {j | j ≤ i}) := by
  refine hwf.induction (C := fun i ↦ b i ∈ Submodule.span ℝ (ψ '' {j | j ≤ i})) i fun i ih ↦ ?_
  have hle : Submodule.span ℝ (b '' {j | j < i}) ≤ Submodule.span ℝ (ψ '' {j | j ≤ i}) := by
    rw [Submodule.span_le]; rintro _ ⟨j, hjlt, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (s := {k : I | k ≤ j}) (t := {k : I | k ≤ i})
        fun _ hkj ↦ hkj.trans (le_of_lt hjlt)) (ih j hjlt)
  have hψ_mem : ψ i ∈ Submodule.span ℝ (ψ '' {j | j ≤ i}) :=
    Submodule.subset_span ⟨i, le_rfl, rfl⟩
  have hcb_mem : c i • b i ∈ Submodule.span ℝ (ψ '' {j | j ≤ i}) := by
    have hdiff := Submodule.sub_mem _ hψ_mem (hle (hsub i))
    rwa [sub_sub_cancel] at hdiff
  simpa [smul_smul, inv_mul_cancel₀ (hc i)] using
    Submodule.smul_mem (Submodule.span ℝ (ψ '' {j | j ≤ i})) (c i)⁻¹ hcb_mem

private lemma span_ic_eq_of_triangular_sub {I M : Type*} [PartialOrder I]
    [AddCommGroup M] [Module ℝ M] (hwf : WellFounded ((· < ·) : I → I → Prop))
    {b ψ : I → M} {c : I → ℝ} (hc : ∀ i : I, c i ≠ 0)
    (hsub : ∀ i : I, ψ i - c i • b i ∈ Submodule.span ℝ (b '' {j | j < i})) (i : I) :
    Submodule.span ℝ (ψ '' {j | j ≤ i}) = Submodule.span ℝ (b '' {j | j ≤ i}) := by
  have hψ_in : ∀ k : I, ψ k ∈ Submodule.span ℝ (b '' {m | m ≤ k}) := fun k ↦ by
    have h1 : ψ k - c k • b k ∈ Submodule.span ℝ (b '' {m | m ≤ k}) :=
      Submodule.span_mono
        (Set.image_mono (s := {m : I | m < k}) (t := {m : I | m ≤ k}) fun _ hm ↦ le_of_lt hm)
        (hsub k)
    have h2 : c k • b k ∈ Submodule.span ℝ (b '' {m | m ≤ k}) :=
      Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, le_rfl, rfl⟩)
    simpa using Submodule.add_mem _ h1 h2
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, hji, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (s := {m : I | m ≤ j}) (t := {m : I | m ≤ i}) fun _ hmj ↦ hmj.trans hji)
      (hψ_in j)
  · rintro _ ⟨j, hji, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (s := {m : I | m ≤ j}) (t := {m : I | m ≤ i}) fun _ hmj ↦ hmj.trans hji)
      (mem_span_ic_of_triangular_sub hwf hc hsub j)

private lemma span_io_eq_of_triangular_sub {I M : Type*} [PartialOrder I]
    [AddCommGroup M] [Module ℝ M] (hwf : WellFounded ((· < ·) : I → I → Prop))
    {b ψ : I → M} {c : I → ℝ} (hc : ∀ i : I, c i ≠ 0)
    (hsub : ∀ i : I, ψ i - c i • b i ∈ Submodule.span ℝ (b '' {j | j < i})) (i : I) :
    Submodule.span ℝ (ψ '' {j | j < i}) = Submodule.span ℝ (b '' {j | j < i}) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, hji, rfl⟩
    have hψj : ψ j ∈ Submodule.span ℝ (b '' {m | m ≤ j}) := by
      rw [← span_ic_eq_of_triangular_sub hwf hc hsub j]
      exact Submodule.subset_span ⟨j, le_rfl, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (s := {m : I | m ≤ j}) (t := {m : I | m < i}) fun _ hmj ↦ hmj.trans_lt hji)
      hψj
  · rintro _ ⟨j, hji, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (s := {m : I | m ≤ j}) (t := {m : I | m < i}) fun _ hmj ↦ hmj.trans_lt hji)
      (mem_span_ic_of_triangular_sub hwf hc hsub j)

private lemma span_range_eq_of_triangular_sub {I M : Type*} [PartialOrder I]
    [AddCommGroup M] [Module ℝ M] (hwf : WellFounded ((· < ·) : I → I → Prop))
    {b ψ : I → M} {c : I → ℝ} (hc : ∀ i : I, c i ≠ 0)
    (hsub : ∀ i : I, ψ i - c i • b i ∈ Submodule.span ℝ (b '' {j | j < i})) :
    Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range b) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    have hψi : ψ i ∈ Submodule.span ℝ (b '' {m | m ≤ i}) := by
      rw [← span_ic_eq_of_triangular_sub hwf hc hsub i]
      exact Submodule.subset_span ⟨i, le_rfl, rfl⟩
    exact Submodule.span_mono (Set.image_subset_range b _) hψi
  · rintro _ ⟨i, rfl⟩
    exact Submodule.span_mono (Set.image_subset_range ψ _)
      (mem_span_ic_of_triangular_sub hwf hc hsub i)

/-- Any upper-triangular family $\psi : I \to (I \to_0 \mathbb{R})$ with nonvanishing diagonal
entries is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_finsupp_of_triangular {I : Type*} [PartialOrder I] {ψ : I → (I →₀ ℝ)}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (hψ_diag : ∀ i : I, ψ i i ≠ 0) :
    LinearIndependent ℝ ψ :=
  linearIndependent_of_eval_triangular (fun j ↦ Finsupp.lapply (R := ℝ) j) hψ_tri hψ_diag

/-- `triangularEigenbasis icFinset hic T d` is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_triangularEigenbasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) :
    LinearIndependent ℝ (triangularEigenbasis icFinset hic T d) :=
  linearIndependent_finsupp_of_triangular
    (fun _ _ ↦ le_of_triangularEigenbasis_apply_ne_zero icFinset hic T d)
    (fun i ↦ by rw [triangularEigenbasis_apply_self]; exact one_ne_zero)

private lemma triangularEigenbasis_sub_single_mem_span_io {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i : I) :
    triangularEigenbasis icFinset hic T d i - (1 : ℝ) • Finsupp.single i 1 ∈
      Submodule.span ℝ ((fun j : I ↦ Finsupp.single j (1 : ℝ)) '' {j | j < i}) := by
  classical
  rw [one_smul, triangularEigenbasis_eq_single_add_sum_erase, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rcases Finset.mem_erase.mp hj with ⟨hji, hjic⟩
  exact ⟨j, lt_of_le_of_ne ((hic i j).mp hjic) hji, rfl⟩

/-- Lower-set span identity on `{j | j ≤ i}` for `triangularEigenbasis`. -/
theorem span_triangularEigenbasis_ic_eq {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i : I) :
    Submodule.span ℝ (triangularEigenbasis icFinset hic T d '' {j | j ≤ i}) =
      Submodule.span ℝ ((fun j : I ↦ Finsupp.single j (1 : ℝ)) '' {j | j ≤ i}) :=
  span_ic_eq_of_triangular_sub (wellFounded_lt_of_icFinset icFinset hic) (fun _ ↦ one_ne_zero)
    (triangularEigenbasis_sub_single_mem_span_io icFinset hic T d) i

/-- Strict-lower-set span identity on `{j | j < i}` for `triangularEigenbasis`. -/
theorem span_triangularEigenbasis_io_eq {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (i : I) :
    Submodule.span ℝ (triangularEigenbasis icFinset hic T d '' {j | j < i}) =
      Submodule.span ℝ ((fun j : I ↦ Finsupp.single j (1 : ℝ)) '' {j | j < i}) :=
  span_io_eq_of_triangular_sub (wellFounded_lt_of_icFinset icFinset hic) (fun _ ↦ one_ne_zero)
    (triangularEigenbasis_sub_single_mem_span_io icFinset hic T d) i

/-- Image under any linear map $M : (I \to_0 \mathbb{R}) \to_l E$ preserves the principal lower-set
span identity of `triangularEigenbasis`. -/
theorem span_map_triangularEigenbasis_ic_eq {I E : Type*} [PartialOrder I]
    [AddCommGroup E] [Module ℝ E]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (M : (I →₀ ℝ) →ₗ[ℝ] E) (i : I) :
    Submodule.span ℝ ((fun j ↦ M (triangularEigenbasis icFinset hic T d j)) '' {j | j ≤ i}) =
      Submodule.span ℝ ((fun j ↦ M (Finsupp.single j 1)) '' {j | j ≤ i}) := by
  change Submodule.span ℝ ((M ∘ triangularEigenbasis icFinset hic T d) '' {j | j ≤ i}) =
    Submodule.span ℝ ((M ∘ fun j : I ↦ Finsupp.single j (1 : ℝ)) '' {j | j ≤ i})
  rw [Set.image_comp, Set.image_comp, ← LinearMap.map_span, ← LinearMap.map_span,
    span_triangularEigenbasis_ic_eq icFinset hic T d i]

/-- Image under any linear map $M : (I \to_0 \mathbb{R}) \to_l E$ preserves the strict lower-set
span identity of `triangularEigenbasis`. -/
theorem span_map_triangularEigenbasis_io_eq {I E : Type*} [PartialOrder I]
    [AddCommGroup E] [Module ℝ E]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) (M : (I →₀ ℝ) →ₗ[ℝ] E) (i : I) :
    Submodule.span ℝ ((fun j ↦ M (triangularEigenbasis icFinset hic T d j)) '' {j | j < i}) =
      Submodule.span ℝ ((fun j ↦ M (Finsupp.single j 1)) '' {j | j < i}) := by
  change Submodule.span ℝ ((M ∘ triangularEigenbasis icFinset hic T d) '' {j | j < i}) =
    Submodule.span ℝ ((M ∘ fun j : I ↦ Finsupp.single j (1 : ℝ)) '' {j | j < i})
  rw [Set.image_comp, Set.image_comp, ← LinearMap.map_span, ← LinearMap.map_span,
    span_triangularEigenbasis_io_eq icFinset hic T d i]

/-- `triangularEigenbasis icFinset hic T d` spans the entire finitely supported space `I →₀ ℝ`. -/
theorem span_range_triangularEigenbasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) :
    Submodule.span ℝ (Set.range (triangularEigenbasis icFinset hic T d)) = ⊤ := by
  rw [span_range_eq_of_triangular_sub (wellFounded_lt_of_icFinset icFinset hic)
    (fun _ ↦ one_ne_zero) (triangularEigenbasis_sub_single_mem_span_io icFinset hic T d),
    eq_top_iff]
  intro ν _
  have hν : ν = ∑ i ∈ ν.support, ν i • Finsupp.single i 1 := by
    simpa [Finsupp.sum] using (Finsupp.sum_single ν).symm
  rw [hν]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical `Module.Basis` of `I →₀ ℝ` formed by `triangularEigenbasis icFinset hic T d`. -/
noncomputable def triangularBasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) :
    Module.Basis I ℝ (I →₀ ℝ) :=
  Module.Basis.mk (linearIndependent_triangularEigenbasis icFinset hic T d)
    (span_range_triangularEigenbasis icFinset hic T d).ge

@[simp, grind =]
theorem coe_triangularBasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ) :
    ⇑(triangularBasis icFinset hic T d) = triangularEigenbasis icFinset hic T d := by
  exact Module.Basis.coe_mk _ _

/-- Explicit coordinate expansion of all iterates $(T^N)\nu$ along `triangularBasis`. -/
theorem pow_apply_eq_sum_triangularBasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ)
    (hT_tri : ∀ i j : I, T (Finsupp.single i 1) j ≠ 0 → j ≤ i)
    (hT_diag : ∀ i : I, T (Finsupp.single i 1) i = d i)
    (hd : ∀ ⦃i j : I⦄, j < i → d j ≠ d i) (ν : I →₀ ℝ) (N : ℕ) :
    (T ^ N) ν =
      ∑ i ∈ ((triangularBasis icFinset hic T d).repr ν).support,
        (((triangularBasis icFinset hic T d).repr ν) i * d i ^ N) •
          triangularEigenbasis icFinset hic T d i := by
  let b := triangularBasis icFinset hic T d
  let a := b.repr ν
  have hν : ν = ∑ i ∈ a.support, a i • triangularEigenbasis icFinset hic T d i := by
    have hlc := b.linearCombination_repr ν
    rw [Finsupp.linearCombination_apply, Finsupp.sum, coe_triangularBasis] at hlc
    exact hlc.symm
  conv_lhs => rw [hν]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, pow_map_triangularEigenbasis icFinset hic T d hT_tri hT_diag hd i N,
    smul_smul]

/-- **Iterate expansion over `triangularEigenbasis`**: for every $\nu \in I \to_0 \mathbb{R}$,
there exist finitely supported coordinates $a \in I \to_0 \mathbb{R}$ such that
$(T^N)\nu = \sum_{i \in \mathrm{supp}(a)} (a_i d(i)^N) e_i$ for all $N \in \mathbb{N}$. -/
theorem exists_finsupp_pow_eq_sum_triangularEigenbasis {I : Type*} [PartialOrder I]
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    (T : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ)) (d : I → ℝ)
    (hT_tri : ∀ i j : I, T (Finsupp.single i 1) j ≠ 0 → j ≤ i)
    (hT_diag : ∀ i : I, T (Finsupp.single i 1) i = d i)
    (hd : ∀ ⦃i j : I⦄, j < i → d j ≠ d i) (ν : I →₀ ℝ) :
    ∃ a : I →₀ ℝ, ∀ N : ℕ,
      (T ^ N) ν =
        ∑ i ∈ a.support, (a i * d i ^ N) • triangularEigenbasis icFinset hic T d i :=
  ⟨(triangularBasis icFinset hic T d).repr ν,
    pow_apply_eq_sum_triangularBasis icFinset hic T d hT_tri hT_diag hd ν⟩

/-- Any upper-triangular family $\psi : I \to \mathrm{DualMeasureL2}(\mu, h\mu)$ with nonvanishing
diagonal entries is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_dualMeasureL2_of_triangular {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i} {ψ : I → DualMeasureL2 μ hμ}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (hψ_diag : ∀ i : I, ψ i i ≠ 0) :
    LinearIndependent ℝ ψ :=
  linearIndependent_of_eval_triangular
    (fun j ↦ { toFun := fun ν ↦ ν j
               map_add' := fun x y ↦ SimpleGraph.weightedL2_apply_add x y j
               map_smul' := fun c x ↦ SimpleGraph.weightedL2_apply_smul c x j }) hψ_tri hψ_diag

private lemma dualMeasureL2_sub_unitPointMeasure_mem_span_io {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i}
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    {ψ : I → DualMeasureL2 μ hμ} (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (i : I) :
    ψ i - (ψ i i / Real.sqrt (μ i)) • unitPointMeasure μ hμ i ∈
      Submodule.span ℝ (unitPointMeasure μ hμ '' {j | j < i}) := by
  classical
  let evalL : I → (DualMeasureL2 μ hμ →ₗ[ℝ] ℝ) := fun k ↦
    { toFun := fun ν ↦ ν k
      map_add' := fun x y ↦ SimpleGraph.weightedL2_apply_add x y k
      map_smul' := fun c x ↦ SimpleGraph.weightedL2_apply_smul c x k }
  have hexp : ψ i = ∑ j ∈ icFinset i, (ψ i j / Real.sqrt (μ j)) • unitPointMeasure μ hμ j := by
    ext k
    have hrhs : (∑ j ∈ icFinset i, (ψ i j / Real.sqrt (μ j)) • unitPointMeasure μ hμ j) k =
        ∑ j ∈ icFinset i, (ψ i j / Real.sqrt (μ j)) * unitPointMeasure μ hμ j k := by
      change evalL k (∑ j ∈ icFinset i, (ψ i j / Real.sqrt (μ j)) • unitPointMeasure μ hμ j) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ SimpleGraph.weightedL2_apply_smul _ _ k
    rw [hrhs]
    by_cases hk : k ∈ icFinset i
    · rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [unitPointMeasure_apply_of_ne μ hμ hjk.symm, mul_zero])
        (fun hnot ↦ absurd hk hnot),
        unitPointMeasure_apply_self, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hμ k)).ne']
    · have hψk : ψ i k = 0 := by by_contra hne; exact hk ((hic i k).mpr (hψ_tri i k hne))
      rw [hψk]; refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
      have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [unitPointMeasure_apply_of_ne μ hμ hjk, mul_zero]
  have hi : i ∈ icFinset i := (hic i i).mpr le_rfl
  have hsplit : ψ i - (ψ i i / Real.sqrt (μ i)) • unitPointMeasure μ hμ i =
      ∑ j ∈ (icFinset i).erase i, (ψ i j / Real.sqrt (μ j)) • unitPointMeasure μ hμ j :=
    sub_eq_iff_eq_add'.mpr <| hexp.trans
      (Finset.add_sum_erase (icFinset i)
        (fun j ↦ (ψ i j / Real.sqrt (μ j)) • unitPointMeasure μ hμ j) hi).symm
  rw [hsplit]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rcases Finset.mem_erase.mp hj with ⟨hji, hjic⟩
  exact ⟨j, lt_of_le_of_ne ((hic i j).mp hjic) hji, rfl⟩

/-- **Lower-set span identity in `DualMeasureL2 μ hμ`**: if $\psi : I \to L^2(I, \mu)^*$ is
upper-triangular with nonvanishing diagonal entries, then $\{\psi_j \mid j \le i\}$ and
$\{1_j \mid j \le i\}$ have the same linear span for every $i \in I$. -/
theorem span_dualMeasureL2_ic_eq_unitPointMeasure {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i}
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    {ψ : I → DualMeasureL2 μ hμ}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (hψ_diag : ∀ i : I, ψ i i ≠ 0) (i : I) :
    Submodule.span ℝ (ψ '' {j | j ≤ i}) =
      Submodule.span ℝ (unitPointMeasure μ hμ '' {j | j ≤ i}) :=
  span_ic_eq_of_triangular_sub (wellFounded_lt_of_icFinset icFinset hic)
    (fun k ↦ div_ne_zero (hψ_diag k) (Real.sqrt_pos.mpr (hμ k)).ne')
    (dualMeasureL2_sub_unitPointMeasure_mem_span_io icFinset hic hψ_tri) i

/-- **Strict-lower-set span identity in `DualMeasureL2 μ hμ`**: $\{\psi_j \mid j < i\}$ and
$\{1_j \mid j < i\}$ have the same linear span for every $i \in I$. -/
theorem span_dualMeasureL2_io_eq_unitPointMeasure {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i}
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    {ψ : I → DualMeasureL2 μ hμ}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (hψ_diag : ∀ i : I, ψ i i ≠ 0) (i : I) :
    Submodule.span ℝ (ψ '' {j | j < i}) =
      Submodule.span ℝ (unitPointMeasure μ hμ '' {j | j < i}) :=
  span_io_eq_of_triangular_sub (wellFounded_lt_of_icFinset icFinset hic)
    (fun k ↦ div_ne_zero (hψ_diag k) (Real.sqrt_pos.mpr (hμ k)).ne')
    (dualMeasureL2_sub_unitPointMeasure_mem_span_io icFinset hic hψ_tri) i

/-- Full-range span identity in `DualMeasureL2 μ hμ` between an upper-triangular family $\psi$ and
`unitPointMeasure μ hμ`. -/
theorem span_range_dualMeasureL2_eq_unitPointMeasure {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i}
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    {ψ : I → DualMeasureL2 μ hμ}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (hψ_diag : ∀ i : I, ψ i i ≠ 0) :
    Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range (unitPointMeasure μ hμ)) :=
  span_range_eq_of_triangular_sub (wellFounded_lt_of_icFinset icFinset hic)
    (fun k ↦ div_ne_zero (hψ_diag k) (Real.sqrt_pos.mpr (hμ k)).ne')
    (dualMeasureL2_sub_unitPointMeasure_mem_span_io icFinset hic hψ_tri)

/-- The linear span of any upper-triangular nonvanishing-diagonal family in `DualMeasureL2 μ hμ`
is dense in `DualMeasureL2 μ hμ`. -/
theorem topologicalClosure_span_range_dualMeasureL2_of_triangular {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i}
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    {ψ : I → DualMeasureL2 μ hμ}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (hψ_diag : ∀ i : I, ψ i i ≠ 0) :
    (Submodule.span ℝ (Set.range ψ)).topologicalClosure = ⊤ := by
  rw [span_range_dualMeasureL2_eq_unitPointMeasure icFinset hic hψ_tri hψ_diag,
    ← coe_unitPointMeasureBasis μ hμ]
  exact (unitPointMeasureBasis μ hμ).dense_span

/-- Every unit point-mass measure $1_i$ lies in $\mathrm{span}\{\psi_j \mid j \le i\}$. -/
theorem unitPointMeasure_mem_span_ic_of_triangular {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i}
    (icFinset : I → Finset I) (hic : ∀ i j : I, j ∈ icFinset i ↔ j ≤ i)
    {ψ : I → DualMeasureL2 μ hμ}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (hψ_diag : ∀ i : I, ψ i i ≠ 0) (i : I) :
    unitPointMeasure μ hμ i ∈ Submodule.span ℝ (ψ '' {j | j ≤ i}) := by
  rw [span_dualMeasureL2_ic_eq_unitPointMeasure icFinset hic hψ_tri hψ_diag i]
  exact Submodule.subset_span ⟨i, le_rfl, rfl⟩

/-- **Orthogonality of $1_i$ to strict-lower-set spans**: if $\psi : I \to L^2(I, \mu)^*$ is
upper-triangular, then $1_i$ is orthogonal to every $w \in \mathrm{span}\{\psi_j \mid j < i\}$. -/
theorem inner_unitPointMeasure_eq_zero_of_mem_span_io {I : Type*} [PartialOrder I]
    {μ : I → ℝ} {hμ : ∀ i, 0 < μ i} {ψ : I → DualMeasureL2 μ hμ}
    (hψ_tri : ∀ i j : I, ψ i j ≠ 0 → j ≤ i) (i : I)
    {w : DualMeasureL2 μ hμ} (hw : w ∈ Submodule.span ℝ (ψ '' {j | j < i})) :
    ⟪unitPointMeasure μ hμ i, w⟫_ℝ = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hw
  rintro _ ⟨j, hjlt, rfl⟩
  rw [inner_unitPointMeasure_left]
  have hψji : ψ j i = 0 := by
    by_contra hne
    exact hjlt.not_ge (hψ_tri j i hne)
  rw [hψji, zero_div]

/-- **One-dimensional relative orthogonal complement generator**: in any real inner product space
$H$, if $E : I \to H$ satisfies $E_i \perp \mathrm{span}\{E_j \mid j < i\}$, then a vector
$u \in \mathrm{span}\{E_j \mid j \le i\}$ is orthogonal to $\mathrm{span}\{E_j \mid j < i\}$ if
and only if $u$ lies in the one-dimensional span $\mathbb{R} \cdot E_i$. -/
theorem mem_span_singleton_of_mem_span_ic_of_ortho_io {I H : Type*} [PartialOrder I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {E : I → H} {i : I}
    (hE_ortho : ∀ w ∈ Submodule.span ℝ (E '' {j | j < i}), ⟪E i, w⟫_ℝ = 0)
    {u : H} (hu : u ∈ Submodule.span ℝ (E '' {j | j ≤ i})) :
    (∀ w ∈ Submodule.span ℝ (E '' {j | j < i}), ⟪u, w⟫_ℝ = 0) ↔
      u ∈ Submodule.span ℝ ({E i} : Set H) := by
  refine ⟨fun hu_ortho ↦ ?_, fun hu_span w hw ↦ ?_⟩
  · have hset : {j : I | j ≤ i} = insert i {j : I | j < i} :=
      Set.ext fun _ ↦ ⟨fun hle ↦ (eq_or_lt_of_le hle).elim Or.inl Or.inr,
        fun h ↦ h.elim le_of_eq le_of_lt⟩
    rw [hset, Set.image_insert_eq, Submodule.span_insert] at hu
    obtain ⟨y, hy, w₀, hw₀, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hw₀_self : ⟪w₀, w₀⟫_ℝ = 0 := by
      have h1 := hu_ortho w₀ hw₀
      rw [inner_add_left, real_inner_smul_left, hE_ortho w₀ hw₀, mul_zero, zero_add] at h1
      exact h1
    rw [inner_self_eq_zero.mp hw₀_self, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_span
    rw [real_inner_smul_left, hE_ortho w hw, mul_zero]

end TriangularOperators

end Papers.arxiv_2408_06492
