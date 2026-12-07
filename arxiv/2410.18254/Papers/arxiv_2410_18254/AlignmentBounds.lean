module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v3),
   https://arxiv.org/abs/2410.18254v3, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Papers.arxiv_2410_18254.DiagonalTightness
public import Papers.arxiv_2410_18254.LinearProgram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Total Unimodularity, Alignment Bounds, and Simultaneously Diagonalizable Tightness

Formalization of Sections 3.1, 3.2, and 3.3 of Mohammad A. Alhejji, "Refining Ky Fan's
majorization relation with linear programming", `arXiv:2410.18254v3` (2025), under standard Lean
axioms.

## Main declarations

- `HasConsecutiveOnes`, `isTotallyUnimodular_of_hasConsecutiveOnes`, `mirrorSumEquiv`,
  `mirror_prefixInd_eq`, `extremePoints_int_alignmentPolyhedron_subset_zeroOne`,
  `int_alignmentPolyhedron_subset_convexHull_zeroOne`,
  `extremePoints_alignedPolyhedron_subset_zeroOne_of_int`,
  `alignedPolyhedron_subset_convexHull_zeroOne_of_int`: consecutive-ones (interval) matrices,
  total unimodularity, the mirror basis permutation, and `{0, 1}` extreme-point and convex-hull
  structure of integer-bounded alignment polyhedra.
- `tightness_for_diagonal_operators_diag`, `tightness_for_diagonal_operators`: unconditional
  equality `u_k(D₁, D₂) = s_k(D₁ + D₂)` for diagonal and simultaneously unitarily diagonalizable
  Hermitian matrices with arbitrary spectral flags.
- `alignmentTermVal_le_min_add_min`, `alignmentTermVal_eq_min_add_min_of_isPerfectlyAligned`,
  `min_add_min_le_alignmentTermVal`, `nat_min_add_min_le_alignmentTermVal`,
  `alignmentTermVal_eq_add_of_add_le`, `slackness_implies_lt_add_and_nonneg`: upper and lower
  bounds on alignment terms and exactness when `ℓ₁ + ℓ₂ ≤ k`.
- `staggeredVec`, `inequality_for_sk_based_on_ell`, `validStaggeredVec`,
  `inequality_for_sk_based_on_ell_unconditional`, `exists_prop33_out_of_bounds`,
  `exists_prop33_lp_strict_lt`: staggered eigenvalue bounds from a single slack alignment
  constraint together with genuine-carrier counterexamples for the unguarded index range and
  single-constraint LP equality claim.

## Source correspondence

Corresponds to `main.tex` Sections 3.1–3.3 (`arXiv:2410.18254v3`):
- `subsec: TU` (L362-372): mirror permutation action (L365-367), consecutive-ones total
  unimodularity, and `{0, 1}` extreme points of integer-RHS alignment polyhedra.
- `subsec: alignment terms` (L376-448): `eq: upper bound for alpha` (L380-383),
  `eq: lower bound for alpha` (L385-388), `prop: inequality for s_k based on ell_1, ell_2`
  (L400-447), `def: staggered vec` (L404-406), `def: lin prog for stagg` (L414-419).
- `subsec: tightness` (L521-530): `thm: tightness for diagonal operators`.

## Formalization Notes

In `arXiv:2410.18254v3`, `prop: inequality for s_k based on ell_1, ell_2` (`main.tex:400-447`):
1. The staggered tuple `μ` in `def: staggered vec` (`main.tex:404-406`) evaluates `λ_{i - m + ℓ₂}`
   and `λ_{i - m + ℓ₁}` for `i = m + 1, ..., k`, which requires `k - m + ℓ₁ ≤ d` and
   `k - m + ℓ₂ ≤ d` to remain within `{1, ..., d}`. Under the standing assumptions and slackness
   hypothesis `m < min(ℓ₁, k) + min(ℓ₂, k) - k`, `k - m + ℓ₂` can exceed `d`
   (`exists_prop33_out_of_bounds` on `Fin 4` with `k = 3, ℓ₁ = 2, ℓ₂ = 3, m = 1`, where
   `k - m + ℓ₂ = 5 > 4`). Restricting `μ` to in-range staggered pairs removes this requirement
   unconditionally (`inequality_for_sk_based_on_ell_unconditional`), and when
   `k - m + ℓ₁ ≤ d` and `k - m + ℓ₂ ≤ d` hold, the stated inequality holds verbatim
   (`inequality_for_sk_based_on_ell`).
2. In the proof (`main.tex:412-419, 447`), the optimal value of the single-constraint linear
   program `def: lin prog for stagg` is bounded above by `s_m(A₁) + s_m(A₂) + s_{k - m}(μ)` (which
   suffices for the proposition's `≤` conclusion), but need not equal it even when
   `k - m + ℓ₁ ≤ d` and `k - m + ℓ₂ ≤ d`, because `r₁ = |S₁ ∩ [ℓ₁]|` is constrained by `r₁ ≤ ℓ₁`
   whereas `μ` ranges up to `i = k` (`exists_prop33_lp_strict_lt` on `Fin 9`, where the LP optimum
   is `700` while `s_m(A₁) + s_m(A₂) + s_{k - m}(μ) = 800`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Total Unimodularity of Consecutive-Ones and Alignment Constraints -/

section TotalUnimodularity

/-- An integer matrix `M : Matrix m (Fin N) ℤ` has the *consecutive ones property* if each row is
the `{0, 1}` indicator of an index interval `[a, b)` with `a ≤ b ≤ N`. -/
def HasConsecutiveOnes {m : Type*} {N : ℕ} (M : Matrix m (Fin N) ℤ) : Prop :=
  ∀ i : m, ∃ a b : ℕ, a ≤ b ∧ b ≤ N ∧
    ∀ j : Fin N, M i j = if a ≤ (j : ℕ) ∧ (j : ℕ) < b then 1 else 0

/-- Definitional unfolding of `HasConsecutiveOnes`. -/
theorem hasConsecutiveOnes_def {m : Type*} {N : ℕ} (M : Matrix m (Fin N) ℤ) :
    HasConsecutiveOnes M =
      (∀ i : m, ∃ a b : ℕ, a ≤ b ∧ b ≤ N ∧
        ∀ j : Fin N, M i j = if a ≤ (j : ℕ) ∧ (j : ℕ) < b then 1 else 0) := by
  rfl

@[simp]
theorem hasConsecutiveOnes_iff {m : Type*} {N : ℕ} {M : Matrix m (Fin N) ℤ} :
    HasConsecutiveOnes M ↔
      ∀ i : m, ∃ a b : ℕ, a ≤ b ∧ b ≤ N ∧
        ∀ j : Fin N, M i j = if a ≤ (j : ℕ) ∧ (j : ℕ) < b then 1 else 0 := by
  rfl

private lemma card_filter_lt_fin_eq {k r : ℕ} (hr : r ≤ k) :
    (Finset.univ.filter fun q : Fin k ↦ (q : ℕ) < r).card = r := by
  have hbij :
      (Finset.univ.filter fun q : Fin k ↦ (q : ℕ) < r).card = Fintype.card (Fin r) :=
    Finset.card_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨Fin.castLE hr i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
  simpa using hbij

private lemma strictMono_lt_iff_lt_card {k N : ℕ} {g : Fin k → Fin N} (hg : StrictMono g)
    (t : ℕ) (q : Fin k) :
    (g q : ℕ) < t ↔ (q : ℕ) < (Finset.univ.filter fun r : Fin k ↦ (g r : ℕ) < t).card := by
  have hdown : ∀ a b : Fin k, (g b : ℕ) < t → a ≤ b → (g a : ℕ) < t := fun a b hb hab ↦
    lt_of_le_of_lt (Nat.cast_le.mpr (hg.monotone hab) |>.trans_eq rfl) hb
  refine ⟨fun hq ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge
    have hsub : (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < (q : ℕ) + 1) ⊆
        Finset.univ.filter (fun r : Fin k ↦ (g r : ℕ) < t) := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hdown a q hq (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2)⟩
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_fin_eq (Nat.succ_le_of_lt q.2)] at hcard; omega
  · by_contra hq
    have hsub : (Finset.univ.filter fun r : Fin k ↦ (g r : ℕ) < t) ⊆
        Finset.univ.filter (fun a : Fin k ↦ (a : ℕ) < (q : ℕ)) := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hge
        exact hq (hdown q a (Finset.mem_filter.mp ha).2 (Nat.le_of_not_lt hge))⟩
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_fin_eq (le_of_lt q.2)] at hcard; omega

/-- Every integer matrix with the consecutive ones property is totally unimodular. -/
theorem isTotallyUnimodular_of_hasConsecutiveOnes {m : Type*} {N : ℕ}
    {M : Matrix m (Fin N) ℤ} (hM : HasConsecutiveOnes M) :
    M.IsTotallyUnimodular := by
  intro k f g _ hg
  let π : Equiv.Perm (Fin k) := Tuple.sort g; let g' : Fin k → Fin N := g ∘ π
  have hg' : StrictMono g' := (Tuple.monotone_sort g).strictMono_of_injective (hg.comp π.injective)
  choose a b hab _ hrow using fun p : Fin k ↦ hM (f p)
  let cnt : ℕ → ℕ := fun t ↦ (Finset.univ.filter fun r : Fin k ↦ (g' r : ℕ) < t).card
  have hcnt_le : ∀ t, cnt t ≤ k := fun t ↦ by
    simpa [cnt] using Finset.card_le_univ (Finset.univ.filter fun r : Fin k ↦ (g' r : ℕ) < t)
  have hcnt_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → cnt t₁ ≤ cnt t₂ := fun h12 ↦
    Finset.card_le_card fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 h12⟩
  let pos : Fin k → Option (Fin k) := fun p ↦
    if h : 0 < cnt (b p) then some ⟨cnt (b p) - 1, by have := hcnt_le (b p); omega⟩ else none
  let neg : Fin k → Option (Fin k) := fun p ↦
    if h : 0 < cnt (a p) then some ⟨cnt (a p) - 1, by have := hcnt_le (a p); omega⟩ else none
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun p r ↦
    Matrix.optionSingle (pos p) (1 : ℤ) r - Matrix.optionSingle (neg p) (1 : ℤ) r
  let L : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r q ↦ if q ≤ r then 1 else 0
  have hopt_mul : ∀ (m₀ : ℕ) (hm₀ : m₀ ≤ k) (q : Fin k),
      (∑ r : Fin k,
        Matrix.optionSingle (if h : 0 < m₀ then some ⟨m₀ - 1, by omega⟩ else none) (1 : ℤ) r *
          L r q) = if (q : ℕ) < m₀ then 1 else 0 := by
    intro m₀ hm₀ q
    by_cases hm : 0 < m₀
    · simp only [hm, ↓reduceDIte, Matrix.optionSingle_some, L, Matrix.of_apply]
      rw [Fintype.sum_eq_single ⟨m₀ - 1, by omega⟩
        (fun r hr ↦ by simp [Pi.single_eq_of_ne hr]), Pi.single_eq_same, one_mul]
      have hiff : (q ≤ (⟨m₀ - 1, by omega⟩ : Fin k)) ↔ (q : ℕ) < m₀ := by
        simp only [Fin.le_def]; omega
      by_cases hlt : (q : ℕ) < m₀ <;> simp [hiff, hlt]
    · obtain rfl : m₀ = 0 := by omega
      simp
  have hsub_eq : M.submatrix f g' = D * L := by
    ext p q
    rw [Matrix.submatrix_apply, hrow p (g' q), Matrix.mul_apply]
    simp only [D, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, pos, neg]
    rw [hopt_mul (cnt (b p)) (hcnt_le (b p)) q, hopt_mul (cnt (a p)) (hcnt_le (a p)) q]
    have ha_iff := strictMono_lt_iff_lt_card hg' (a p) q
    have hb_iff := strictMono_lt_iff_lt_card hg' (b p) q
    have hab' : cnt (a p) ≤ cnt (b p) := hcnt_mono (hab p)
    have hcond : (a p ≤ (g' q : ℕ) ∧ (g' q : ℕ) < b p) ↔
        cnt (a p) ≤ (q : ℕ) ∧ (q : ℕ) < cnt (b p) := by
      rw [← not_lt (a := (g' q : ℕ)), ← not_lt (a := (q : ℕ)), ha_iff, hb_iff]
    rw [if_congr hcond rfl rfl]
    by_cases hqa : (q : ℕ) < cnt (a p)
    · have hqb : (q : ℕ) < cnt (b p) := lt_of_lt_of_le hqa hab'
      have hna : ¬ cnt (a p) ≤ (q : ℕ) := not_le_of_gt hqa
      simp [hqa, hqb, hna]
    · have haq : cnt (a p) ≤ (q : ℕ) := Nat.le_of_not_lt hqa
      by_cases hqb : (q : ℕ) < cnt (b p) <;> simp [hqa, haq, hqb]
  have hL_det : L.det = 1 := by
    have htri : L.IsLowerTriangular := fun r q hrq ↦ by
      simp only [L, Matrix.of_apply, ite_eq_right_iff, one_ne_zero]; exact not_le_of_gt hrq
    rw [Matrix.det_of_isLowerTriangular L htri, Finset.prod_eq_one fun i _ ↦ by simp [L]]
  have hD_tu : D.IsTotallyUnimodular := Matrix.isTotallyUnimodular_of_optionSingle_sub pos neg
  obtain ⟨sD, hsD⟩ := (Matrix.isTotallyUnimodular_iff_fintype D).mp hD_tu (Fin k) id id
  rw [Matrix.submatrix_id_id] at hsD
  have hperm_eq : M.submatrix f g = (M.submatrix f g').submatrix id π.symm := by
    ext p q; simp [g']
  rw [hperm_eq, ← Matrix.det_transpose, Matrix.transpose_submatrix,
    Matrix.det_permute π.symm (M.submatrix f g')ᵀ, Matrix.det_transpose, hsub_eq, Matrix.det_mul,
    hL_det, mul_one, ← hsD]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with h1 | hm1
  · exact ⟨sD, by rw [h1]; simp⟩
  · exact ⟨-sD, by rw [hm1]; simp⟩

/-- Mirror basis equivalence `(Fin d ⊕ Fin d) ≃ Fin (2 * d)` reversing the first `d` coordinates
(`i ↦ d - 1 - i`) and placing the second `d` coordinates at `d, ..., 2 * d - 1`. -/
def mirrorSumEquiv (d : ℕ) : (Fin d ⊕ Fin d) ≃ Fin (2 * d) where
  toFun
    | Sum.inl i => ⟨d - 1 - (i : ℕ), by omega⟩
    | Sum.inr j => ⟨d + (j : ℕ), by omega⟩
  invFun t :=
    if ht : (t : ℕ) < d then Sum.inl ⟨d - 1 - (t : ℕ), by omega⟩
    else Sum.inr ⟨(t : ℕ) - d, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show d - 1 - (i : ℕ) < d by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬ d + (j : ℕ) < d by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv t := by by_cases ht : (t : ℕ) < d <;> (simp only [ht, ↓reduceDIte]; ext; dsimp; omega)

/-- Definitional unfolding of `mirrorSumEquiv` on `Sum.inl`. -/
@[simp] theorem mirrorSumEquiv_inl {d : ℕ} (i : Fin d) :
    (mirrorSumEquiv d (Sum.inl i) : ℕ) = d - 1 - (i : ℕ) := by rfl

/-- Definitional unfolding of `mirrorSumEquiv` on `Sum.inr`. -/
@[simp] theorem mirrorSumEquiv_inr {d : ℕ} (j : Fin d) :
    (mirrorSumEquiv d (Sum.inr j) : ℕ) = d + (j : ℕ) := by rfl

/-- Inverse of `mirrorSumEquiv` on `[0, d)`. -/
theorem mirrorSumEquiv_symm_of_lt {d : ℕ} (t : Fin (2 * d)) (ht : (t : ℕ) < d) :
    (mirrorSumEquiv d).symm t = Sum.inl ⟨d - 1 - (t : ℕ), by omega⟩ := by
  simp [mirrorSumEquiv, ht]

/-- Inverse of `mirrorSumEquiv` on `[d, 2 * d)`. -/
theorem mirrorSumEquiv_symm_of_ge {d : ℕ} (t : Fin (2 * d)) (ht : d ≤ (t : ℕ)) :
    (mirrorSumEquiv d).symm t = Sum.inr ⟨(t : ℕ) - d, by omega⟩ := by
  simp [mirrorSumEquiv, not_lt_of_ge ht]

/-- Under `mirrorSumEquiv d`, `1_{[ℓ₁]} ⊕ 1_{[ℓ₂]}` becomes the consecutive-ones indicator of the
interval `[d - ℓ₁, d + ℓ₂)` whenever `ℓ₁ ≤ d`. -/
theorem mirror_prefixInd_eq {d ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁ ≤ d) (t : Fin (2 * d)) :
    Sum.elim (prefixInd (d := d) ℓ₁) (prefixInd (d := d) ℓ₂) ((mirrorSumEquiv d).symm t) =
      if d - ℓ₁ ≤ (t : ℕ) ∧ (t : ℕ) < d + ℓ₂ then 1 else 0 := by
  by_cases ht : (t : ℕ) < d
  · rw [mirrorSumEquiv_symm_of_lt t ht, Sum.elim_inl, prefixInd_apply]
    exact if_congr (by simp only; omega) rfl rfl
  · rw [mirrorSumEquiv_symm_of_ge t (Nat.le_of_not_lt ht), Sum.elim_inr, prefixInd_apply]
    exact if_congr (by simp only; omega) rfl rfl

private lemma int_alignment_eq_box_inter {ι : Type*} (d k : ℕ) (L : ι → ℕ × ℕ)
    (hL : ∀ s : ι, (L s).1 ≤ d ∧ (L s).2 ≤ d) (b : ι → ℤ) :
    ∃ (A : Matrix (Fin 2 ⊕ ι) (Fin d ⊕ Fin d) ℤ)
      (ℓ u : Fin d ⊕ Fin d → ℤ) (b₁ b₂ : Fin 2 ⊕ ι → ℤ),
      A.IsTotallyUnimodular ∧
      {x ∈ basicPolyhedron d k |
        ∀ s : ι, (∑ i : Fin d, prefixInd (L s).1 i * x (Sum.inl i)) +
          (∑ j : Fin d, prefixInd (L s).2 j * x (Sum.inr j)) ≤ (b s : ℝ)} =
        {x : Fin d ⊕ Fin d → ℝ | (fun z ↦ (ℓ z : ℝ)) ≤ x ∧ x ≤ (fun z ↦ (u z : ℝ)) ∧
          (fun r ↦ (b₁ r : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
          A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun r ↦ (b₂ r : ℝ))} := by
  let M : Matrix (Fin 2 ⊕ ι) (Fin (2 * d)) ℤ := Matrix.of fun r t ↦
    match r with
    | Sum.inl 0 => if 0 ≤ (t : ℕ) ∧ (t : ℕ) < d then 1 else 0
    | Sum.inl 1 => if d ≤ (t : ℕ) ∧ (t : ℕ) < 2 * d then 1 else 0
    | Sum.inr s => if d - (L s).1 ≤ (t : ℕ) ∧ (t : ℕ) < d + (L s).2 then 1 else 0
  have hM_co : HasConsecutiveOnes M := by
    rintro (i | s)
    · fin_cases i
      · exact ⟨0, d, Nat.zero_le d, by omega, fun _ ↦ rfl⟩
      · exact ⟨d, 2 * d, by omega, le_rfl, fun _ ↦ rfl⟩
    · exact ⟨d - (L s).1, d + (L s).2, by omega, by have := (hL s).2; omega, fun _ ↦ rfl⟩
  let A : Matrix (Fin 2 ⊕ ι) (Fin d ⊕ Fin d) ℤ := M.submatrix id (mirrorSumEquiv d)
  have hA_tu : A.IsTotallyUnimodular :=
    (isTotallyUnimodular_of_hasConsecutiveOnes hM_co).submatrix id (mirrorSumEquiv d)
  have hA_inl0 : ∀ z : Fin d ⊕ Fin d,
      ((A (Sum.inl 0) z : ℤ) : ℝ) = Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) z := fun z ↦ by
    cases z with
    | inl i => simp [A, M, show d - 1 - (i : ℕ) < d by omega]
    | inr j => simp [A, M, show ¬ d + (j : ℕ) < d by omega]
  have hA_inl1 : ∀ z : Fin d ⊕ Fin d,
      ((A (Sum.inl 1) z : ℤ) : ℝ) = Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) z := fun z ↦ by
    cases z with
    | inl i => simp [A, M, show ¬ d ≤ d - 1 - (i : ℕ) by omega]
    | inr j => simp [A, M, show d ≤ d + (j : ℕ) by omega]
  have hA_inr : ∀ (s : ι) (z : Fin d ⊕ Fin d),
      ((A (Sum.inr s) z : ℤ) : ℝ) = Sum.elim (prefixInd (L s).1) (prefixInd (L s).2) z :=
    fun s z ↦ by
      have hmir := mirror_prefixInd_eq (ℓ₂ := (L s).2) (hL s).1 (mirrorSumEquiv d z)
      rw [Equiv.symm_apply_apply] at hmir; rw [hmir]
      change ((M (Sum.inr s) (mirrorSumEquiv d z) : ℤ) : ℝ) = _
      dsimp only [M, Matrix.of_apply]; split_ifs <;> simp
  let b₁ : Fin 2 ⊕ ι → ℤ := Sum.elim (fun _ ↦ (k : ℤ)) (fun _ ↦ 0)
  let b₂ : Fin 2 ⊕ ι → ℤ := Sum.elim (fun _ ↦ (k : ℤ)) b
  refine ⟨A, fun _ ↦ 0, fun _ ↦ 1, b₁, b₂, hA_tu, ?_⟩; ext x
  have hmul0 : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inl 0) = ∑ i : Fin d, x (Sum.inl i) := by
    simp [Matrix.mulVec, dotProduct, hA_inl0]
  have hmul1 : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inl 1) = ∑ j : Fin d, x (Sum.inr j) := by
    simp [Matrix.mulVec, dotProduct, hA_inl1]
  have hmuls : ∀ s : ι, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inr s) =
      (∑ i : Fin d, prefixInd (L s).1 i * x (Sum.inl i)) +
        (∑ j : Fin d, prefixInd (L s).2 j * x (Sum.inr j)) := fun s ↦ by
    simp [Matrix.mulVec, dotProduct, hA_inr s]
  rw [Set.mem_sep_iff, mem_basicPolyhedron_iff, Set.mem_ofPred_eq]
  simp only [Pi.le_def, Int.cast_zero, Int.cast_one]
  constructor
  · rintro ⟨⟨hbox, hk1, hk2⟩, hcons⟩
    refine ⟨fun z ↦ (hbox z).1, fun z ↦ (hbox z).2, ?_, ?_⟩
    · rintro (i | s)
      · fin_cases i <;> [simpa [b₁, hmul0] using hk1.ge; simpa [b₁, hmul1] using hk2.ge]
      · rw [hmuls s]; simp only [b₁, Sum.elim_inr, Int.cast_zero]
        refine add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hbox (Sum.inl i)).1)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hbox (Sum.inr j)).1) <;>
          (rw [prefixInd_apply]; split_ifs <;> norm_num)
    · rintro (i | s)
      · fin_cases i <;> [simpa [b₂, hmul0] using hk1.le; simpa [b₂, hmul1] using hk2.le]
      · simpa [b₂, hmuls s] using hcons s
  · rintro ⟨h0, h1, hlo, hhi⟩
    have hk1a : (k : ℝ) ≤ ∑ i : Fin d, x (Sum.inl i) := by simpa [b₁, hmul0] using hlo (Sum.inl 0)
    have hk1b : ∑ i : Fin d, x (Sum.inl i) ≤ (k : ℝ) := by simpa [b₂, hmul0] using hhi (Sum.inl 0)
    have hk2a : (k : ℝ) ≤ ∑ j : Fin d, x (Sum.inr j) := by simpa [b₁, hmul1] using hlo (Sum.inl 1)
    have hk2b : ∑ j : Fin d, x (Sum.inr j) ≤ (k : ℝ) := by simpa [b₂, hmul1] using hhi (Sum.inl 1)
    refine ⟨⟨fun z ↦ ⟨h0 z, h1 z⟩, le_antisymm hk1b hk1a, le_antisymm hk2b hk2a⟩, fun s ↦ ?_⟩
    simpa [b₂, hmuls s] using hhi (Sum.inr s)

private lemma zero_or_one_of_mem_intPoints_Icc {n : Type*} {x : n → ℝ}
    (hx : x ∈ intPoints n) (h0 : ∀ z, 0 ≤ x z ∧ x z ≤ 1) (z : n) : x z = 0 ∨ x z = 1 := by
  obtain ⟨m, hm⟩ := mem_intPoints_iff.mp hx z
  have hge0 : (0 : ℤ) ≤ m := by exact_mod_cast (hm.trans_ge (h0 z).1)
  have hle1 : m ≤ 1 := Int.cast_le.mp (by simpa [hm] using (h0 z).2 : (m : ℝ) ≤ ((1 : ℤ) : ℝ))
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · left; exact hm.symm.trans Int.cast_zero
  · right; exact hm.symm.trans Int.cast_one

/-- Every extreme point of a subset-alignment polyhedron in `basicPolyhedron d k` with integer
right-hand sides has `{0, 1}` coordinates. -/
theorem extremePoints_int_alignmentPolyhedron_subset_zeroOne {ι : Type*} [Finite ι]
    (d k : ℕ) (L : ι → ℕ × ℕ) (hL : ∀ s : ι, (L s).1 ≤ d ∧ (L s).2 ≤ d) (b : ι → ℤ) :
    let P := {x ∈ basicPolyhedron d k |
      ∀ s : ι, (∑ i : Fin d, prefixInd (L s).1 i * x (Sum.inl i)) +
        (∑ j : Fin d, prefixInd (L s).2 j * x (Sum.inr j)) ≤ (b s : ℝ)}
    Set.extremePoints ℝ P ⊆ {x ∈ P | ∀ z, x z = 0 ∨ x z = 1} := by
  intro P x hx; have hxP : x ∈ P := extremePoints_subset hx
  obtain ⟨A, ℓ, u, b₁, b₂, hA_tu, hP_eq⟩ := int_alignment_eq_box_inter d k L hL b
  have hx_int : x ∈ intPoints (Fin d ⊕ Fin d) := by
    dsimp only [P] at hx; rw [hP_eq] at hx
    exact hA_tu.extremePoints_box_inter_subset_intPoints ℓ u b₁ b₂ hx
  exact ⟨hxP, zero_or_one_of_mem_intPoints_Icc hx_int (mem_basicPolyhedron_iff.mp hxP.1).1⟩

/-- Every subset-alignment polyhedron in `basicPolyhedron d k` with integer right-hand sides lies
in the convex hull of its `{0, 1}`-valued feasible points. -/
theorem int_alignmentPolyhedron_subset_convexHull_zeroOne {ι : Type*} [Finite ι]
    (d k : ℕ) (L : ι → ℕ × ℕ) (hL : ∀ s : ι, (L s).1 ≤ d ∧ (L s).2 ≤ d) (b : ι → ℤ) :
    let P := {x ∈ basicPolyhedron d k |
      ∀ s : ι, (∑ i : Fin d, prefixInd (L s).1 i * x (Sum.inl i)) +
        (∑ j : Fin d, prefixInd (L s).2 j * x (Sum.inr j)) ≤ (b s : ℝ)}
    P ⊆ convexHull ℝ {x ∈ P | ∀ z, x z = 0 ∨ x z = 1} := by
  intro P x hx
  obtain ⟨A, ℓ, u, b₁, b₂, hA_tu, hP_eq⟩ := int_alignment_eq_box_inter d k L hL b
  have hhull : integerHull P = P := by
    dsimp only [P]; rw [hP_eq]; exact hA_tu.integerHull_box_inter_eq ℓ u b₁ b₂
  have hx_hull : x ∈ convexHull ℝ (P ∩ intPoints (Fin d ⊕ Fin d)) := by
    rw [← integerHull_def, hhull]; exact hx
  refine convexHull_mono (fun y hy ↦ ?_) hx_hull
  exact ⟨hy.1, zero_or_one_of_mem_intPoints_Icc hy.2 (mem_basicPolyhedron_iff.mp hy.1.1).1⟩

private lemma alignedPolyhedron_eq_int_subset {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hint : ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
      ∃ z : ℤ, (z : ℝ) = alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂) :
    ∃ (L : Fin d × Fin d → ℕ × ℕ) (b : Fin d × Fin d → ℤ),
      (∀ s, (L s).1 ≤ d ∧ (L s).2 ≤ d) ∧
      alignedPolyhedron V₁ V₂ k =
        {x ∈ basicPolyhedron d k |
          ∀ s : Fin d × Fin d, (∑ i : Fin d, prefixInd (L s).1 i * x (Sum.inl i)) +
            (∑ j : Fin d, prefixInd (L s).2 j * x (Sum.inr j)) ≤ (b s : ℝ)} := by
  let L : Fin d × Fin d → ℕ × ℕ := fun s ↦ ((s.1 : ℕ) + 1, (s.2 : ℕ) + 1)
  have hL : ∀ s : Fin d × Fin d, (L s).1 ≤ d ∧ (L s).2 ≤ d :=
    fun s ↦ ⟨Nat.succ_le_of_lt s.1.2, Nat.succ_le_of_lt s.2.2⟩
  choose b hb using fun s : Fin d × Fin d ↦
    hint (L s).1 (L s).2 (Nat.succ_pos _) (hL s).1 (Nat.succ_pos _) (hL s).2
  refine ⟨L, b, hL, ?_⟩; ext x; rw [mem_alignedPolyhedron_iff]
  refine ⟨fun ⟨hxb, hxa⟩ ↦ ⟨hxb, fun s ↦ ?_⟩,
    fun ⟨hxb, hxs⟩ ↦ ⟨hxb, fun ℓ₁ ℓ₂ h1 h1d h2 h2d ↦ ?_⟩⟩
  · rw [hb s]; exact hxa (L s).1 (L s).2 (Nat.succ_pos _) (hL s).1 (Nat.succ_pos _) (hL s).2
  · let s : Fin d × Fin d := (⟨ℓ₁ - 1, by omega⟩, ⟨ℓ₂ - 1, by omega⟩)
    have hs := hxs s; rw [hb s, show (L s).1 = ℓ₁ by dsimp [L, s]; omega,
      show (L s).2 = ℓ₂ by dsimp [L, s]; omega] at hs; exact hs

/-- When all alignment terms of `(V₁, V₂)` at level `k` are integers, every extreme point of
`alignedPolyhedron V₁ V₂ k` has `{0, 1}` coordinates. -/
theorem extremePoints_alignedPolyhedron_subset_zeroOne_of_int {d k : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hint : ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
      ∃ z : ℤ, (z : ℝ) = alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂) :
    Set.extremePoints ℝ (alignedPolyhedron V₁ V₂ k) ⊆
      {x ∈ alignedPolyhedron V₁ V₂ k | ∀ z, x z = 0 ∨ x z = 1} := by
  obtain ⟨L, b, hL, heq⟩ := alignedPolyhedron_eq_int_subset V₁ V₂ hint; rw [heq]
  exact extremePoints_int_alignmentPolyhedron_subset_zeroOne d k L hL b

/-- When all alignment terms of `(V₁, V₂)` at level `k` are integers, `alignedPolyhedron V₁ V₂ k`
is contained in the convex hull of its `{0, 1}`-valued points. -/
theorem alignedPolyhedron_subset_convexHull_zeroOne_of_int {d k : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hint : ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
      ∃ z : ℤ, (z : ℝ) = alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂) :
    alignedPolyhedron V₁ V₂ k ⊆
      convexHull ℝ {x ∈ alignedPolyhedron V₁ V₂ k | ∀ z, x z = 0 ∨ x z = 1} := by
  obtain ⟨L, b, hL, heq⟩ := alignedPolyhedron_eq_int_subset V₁ V₂ hint; rw [heq]
  exact int_alignmentPolyhedron_subset_convexHull_zeroOne d k L hL b

end TotalUnimodularity

/-! ### 2. Unconditional Tightness for Simultaneously Diagonalizable Operators -/

section SimultaneouslyDiagonalizable

/-- Unconditional tightness of the LP bound for diagonal Hermitian matrices and arbitrary spectral
flags: `u_k(D₁, D₂) = s_k(D₁ + D₂)` for `k ≤ d`. -/
theorem tightness_for_diagonal_operators_diag {d k : ℕ} (hk : k ≤ d)
    (μ₁ μ₂ : Fin d → ℝ)
    (V₁ : SpectralFlag (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁))
    (V₂ : SpectralFlag (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) :
    lpBound V₁ V₂ k =
      opKyFanSum k
        ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
          (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) := by
  let σ₁ : Equiv.Perm (Fin d) := Tuple.sortDesc μ₁
  let σ₂ : Equiv.Perm (Fin d) := Tuple.sortDesc μ₂
  have h₁ : Antitone (μ₁ ∘ σ₁) := by
    rw [← TauCeti.decSort_eq_comp_sortDesc]; exact TauCeti.decSort_antitone μ₁
  have h₂ : Antitone (μ₂ ∘ σ₂) := by
    rw [← TauCeti.decSort_eq_comp_sortDesc]; exact TauCeti.decSort_antitone μ₂
  let W₁ := diagSpectralFlag μ₁ σ₁ h₁; let W₂ := diagSpectralFlag μ₂ σ₂ h₂
  rw [lpBound_eq_of_spectralFlag V₁ W₁ V₂ W₂ hk]
  refine lpBound_diag_eq_of_subset_convexHull_zeroOne hk h₁ h₂ ?_
  refine alignedPolyhedron_subset_convexHull_zeroOne_of_int W₁ W₂ fun ℓ₁ ℓ₂ _ _ _ _ ↦ ?_
  refine ⟨(min k (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card +
      min k (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card : ℕ), ?_⟩
  rw [explicit_form_for_alignment_terms h₁ h₂ k ℓ₁ ℓ₂]; push_cast; rfl

private def unitaryConjSpectralFlag {d : ℕ} {M D U : Matrix (Fin d) (Fin d) ℂ}
    {hM : M.IsHermitian} (hD : D.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hD_eq : D = U * M * Uᴴ) (W : SpectralFlag hM) : SpectralFlag hD where
  vec i := WithLp.toLp 2 (U *ᵥ (W.vec i).ofLp)
  orthonormal := by
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hinner : ∀ x y : EuclideanSpace ℂ (Fin d),
        ⟪WithLp.toLp 2 (U *ᵥ x.ofLp), WithLp.toLp 2 (U *ᵥ y.ofLp)⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
      have hadj : ⟪WithLp.toLp 2 (U *ᵥ x.ofLp), WithLp.toLp 2 (U *ᵥ y.ofLp)⟫_ℂ =
          ⟪x, WithLp.toLp 2 ((Uᴴ * U) *ᵥ y.ofLp)⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply']
        change (star (U *ᵥ x.ofLp)) ⬝ᵥ (U *ᵥ y.ofLp) = (star x.ofLp) ⬝ᵥ ((Uᴴ * U) *ᵥ y.ofLp)
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      rw [hadj, hU', Matrix.one_mulVec]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsq := hinner (W.vec i) (W.vec i)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, W.orthonormal.1 i] at hsq
      norm_cast at hsq; norm_num at hsq
      change ‖WithLp.toLp 2 (U *ᵥ (W.vec i).ofLp)‖ = 1
      rcases hsq with h1 | hm1
      · exact h1
      · linarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ (W.vec i).ofLp))]
    · change ⟪WithLp.toLp 2 (U *ᵥ (W.vec i).ofLp), WithLp.toLp 2 (U *ᵥ (W.vec j).ofLp)⟫_ℂ = 0
      rw [hinner, W.orthonormal.2 hij]
  mulVec_eq i := by
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have heig_eq : sortedEigenvalues hD = sortedEigenvalues hM := by
      rw [← sortedEigenvalues_unitary_conj hM hU]; ext r
      rw [sortedEigenvalues_apply, sortedEigenvalues_apply]
      exact congrFun (Matrix.IsHermitian.eigenvalues₀_congr hD_eq hD _) _
    have hmat : U * M * Uᴴ * U = U * M := by
      rw [Matrix.mul_assoc (U * M) Uᴴ U, hU', Matrix.mul_one]
    change D *ᵥ (U *ᵥ (W.vec i).ofLp) = (sortedEigenvalues hD i : ℂ) • (U *ᵥ (W.vec i).ofLp)
    rw [heig_eq, hD_eq, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, W.mulVec_eq i,
      Matrix.mulVec_smul]

private lemma topEigProj_unitaryConjSpectralFlag {d : ℕ} {M D U : Matrix (Fin d) (Fin d) ℂ}
    {hM : M.IsHermitian} (hD : D.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hD_eq : D = U * M * Uᴴ) (W : SpectralFlag hM) (ℓ : ℕ) :
    topEigProj (unitaryConjSpectralFlag hD hU hD_eq W) ℓ = U * topEigProj W ℓ * Uᴴ := by
  have hrank : ∀ i : Fin d,
      rankOneProj (unitaryConjSpectralFlag hD hU hD_eq W) i =
        U * rankOneProj W i * Uᴴ := fun i ↦ by
    have hva : (unitaryConjSpectralFlag hD hU hD_eq W).vec i =
        WithLp.toLp 2 (U *ᵥ (W.vec i).ofLp) := rfl
    rw [rankOneProj_def, rankOneProj_def, hva, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.star_mulVec]
  rw [topEigProj_def, topEigProj_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ hrank i

/-- Tightness of the LP bound for any simultaneously unitarily diagonalizable Hermitian matrices
`D₁, D₂` and arbitrary spectral flags `V₁, V₂`: `u_k(D₁, D₂) = s_k(D₁ + D₂)` for `k ≤ d`. -/
theorem tightness_for_diagonal_operators {d k : ℕ} {D₁ D₂ : Matrix (Fin d) (Fin d) ℂ}
    (hD₁ : D₁.IsHermitian) (hD₂ : D₂.IsHermitian)
    (hsim : ∃ (U : Matrix (Fin d) (Fin d) ℂ) (μ₁ μ₂ : Fin d → ℝ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      D₁ = U * Matrix.diagonal (fun i ↦ (μ₁ i : ℂ)) * Uᴴ ∧
      D₂ = U * Matrix.diagonal (fun i ↦ (μ₂ i : ℂ)) * Uᴴ)
    (V₁ : SpectralFlag hD₁) (V₂ : SpectralFlag hD₂) (hk : k ≤ d) :
    lpBound V₁ V₂ k = opKyFanSum k (hD₁.add hD₂) := by
  rcases hsim with ⟨U, μ₁, μ₂, hU, hD₁_eq, hD₂_eq⟩
  let hM₁ := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁
  let hM₂ := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂
  let W₁ := SpectralFlag.canonical hM₁; let W₂ := SpectralFlag.canonical hM₂
  let W₁_U := unitaryConjSpectralFlag hD₁ hU hD₁_eq W₁
  let W₂_U := unitaryConjSpectralFlag hD₂ hU hD₂_eq W₂
  have heig₁ : sortedEigenvalues hD₁ = sortedEigenvalues hM₁ := by
    rw [← sortedEigenvalues_unitary_conj hM₁ hU]; ext r
    rw [sortedEigenvalues_apply, sortedEigenvalues_apply]
    exact congrFun (Matrix.IsHermitian.eigenvalues₀_congr hD₁_eq hD₁ _) _
  have heig₂ : sortedEigenvalues hD₂ = sortedEigenvalues hM₂ := by
    rw [← sortedEigenvalues_unitary_conj hM₂ hU]; ext r
    rw [sortedEigenvalues_apply, sortedEigenvalues_apply]
    exact congrFun (Matrix.IsHermitian.eigenvalues₀_congr hD₂_eq hD₂ _) _
  have hal_eq : ∀ ℓ₁ ℓ₂ : ℕ,
      alignmentTermVal W₁_U W₂_U k ℓ₁ ℓ₂ = alignmentTermVal W₁ W₂ k ℓ₁ ℓ₂ := fun ℓ₁ ℓ₂ ↦ by
    have hH := (isHermitian_topEigProj W₁ ℓ₁).add (isHermitian_topEigProj W₂ ℓ₂)
    have hHU := (isHermitian_topEigProj W₁_U ℓ₁).add (isHermitian_topEigProj W₂_U ℓ₂)
    rw [alignmentTermVal_eq W₁_U W₂_U k ℓ₁ ℓ₂ hHU, alignmentTermVal_eq W₁ W₂ k ℓ₁ ℓ₂ hH,
      ← opKyFanSum_unitary_conj k hH hU, opKyFanSum_def, opKyFanSum_def]
    have hconj : topEigProj W₁_U ℓ₁ + topEigProj W₂_U ℓ₂ =
        U * (topEigProj W₁ ℓ₁ + topEigProj W₂ ℓ₂) * Uᴴ := by
      rw [topEigProj_unitaryConjSpectralFlag, topEigProj_unitaryConjSpectralFlag,
        Matrix.mul_add, Matrix.add_mul]
    exact Finset.sum_congr rfl fun r _ ↦
      congrFun (Matrix.IsHermitian.eigenvalues₀_congr hconj hHU _) r
  have hpoly_eq : alignedPolyhedron W₁_U W₂_U k = alignedPolyhedron W₁ W₂ k := by
    ext x; simp [mem_alignedPolyhedron_iff, hal_eq]
  have hobj_eq : lpObjective hD₁ hD₂ = lpObjective hM₁ hM₂ := by
    ext x; rw [lpObjective_apply, lpObjective_apply, heig₁, heig₂]
  have hsum_eq : opKyFanSum k (hD₁.add hD₂) = opKyFanSum k (hM₁.add hM₂) := by
    rw [← opKyFanSum_unitary_conj k (hM₁.add hM₂) hU, opKyFanSum_def, opKyFanSum_def]
    have hadd_conj : D₁ + D₂ =
        U * (Matrix.diagonal (fun i ↦ (μ₁ i : ℂ)) +
          Matrix.diagonal (fun i ↦ (μ₂ i : ℂ))) * Uᴴ := by
      rw [hD₁_eq, hD₂_eq, Matrix.mul_add, Matrix.add_mul]
    exact Finset.sum_congr rfl fun r _ ↦
      congrFun (Matrix.IsHermitian.eigenvalues₀_congr hadd_conj (hD₁.add hD₂) _) r
  rw [lpBound_eq_of_spectralFlag V₁ W₁_U V₂ W₂_U hk, lpBound_def, hpoly_eq, hobj_eq,
    ← lpBound_def, tightness_for_diagonal_operators_diag hk μ₁ μ₂ W₁ W₂, hsum_eq]

end SimultaneouslyDiagonalizable

/-! ### 3. Bounds on Alignment Terms and Staggered Eigenvalue Inequalities -/

section AlignmentTermBounds

/-- Upper bound on alignment terms from Ky Fan's maximum principle:
`α_{(ℓ₁, ℓ₂)}^{(k)} ≤ min(ℓ₁, k) + min(ℓ₂, k)` for `ℓ₁ ≤ d` and `ℓ₂ ≤ d`. -/
theorem alignmentTermVal_le_min_add_min {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d) :
    alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ ≤ ((min ℓ₁ k : ℕ) : ℝ) + ((min ℓ₂ k : ℕ) : ℝ) := by
  have h₁ := isHermitian_topEigProj V₁ ℓ₁; have h₂ := isHermitian_topEigProj V₂ ℓ₂
  rw [alignmentTermVal_eq V₁ V₂ k ℓ₁ ℓ₂ (h₁.add h₂), Nat.cast_min, Nat.cast_min,
    ← opKyFanSum_topEigProj V₁ hℓ₁ k, ← opKyFanSum_topEigProj V₂ hℓ₂ k]
  exact opKyFanSum_add_le k h₁ h₂

/-- When the spectral projectors `P_{↓ℓ₁}(A₁)` and `P_{↓ℓ₂}(A₂)` are perfectly aligned, the upper
bound `α_{(ℓ₁, ℓ₂)}^{(k)} = min(ℓ₁, k) + min(ℓ₂, k)` holds with equality. -/
theorem alignmentTermVal_eq_min_add_min_of_isPerfectlyAligned {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d)
    (halign : IsPerfectlyAligned ![topEigProj V₁ ℓ₁, topEigProj V₂ ℓ₂]) :
    alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ = ((min ℓ₁ k : ℕ) : ℝ) + ((min ℓ₂ k : ℕ) : ℝ) := by
  have h₁ := isHermitian_topEigProj V₁ ℓ₁; have h₂ := isHermitian_topEigProj V₂ ℓ₂
  have hse := (sortedEigenvalues_add_eq_iff_isPerfectlyAligned h₁ h₂).mpr halign
  rw [alignmentTermVal_eq V₁ V₂ k ℓ₁ ℓ₂ (h₁.add h₂), Nat.cast_min, Nat.cast_min,
    ← opKyFanSum_topEigProj V₁ hℓ₁ k, ← opKyFanSum_topEigProj V₂ hℓ₂ k,
    opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum,
    kyFanSum_def, kyFanSum_def, kyFanSum_def,
    decSort_sortedEigenvalues, decSort_sortedEigenvalues, decSort_sortedEigenvalues, hse]
  exact Finset.sum_add_distrib

private lemma downward_mem_iff_lt_card {d : ℕ} {P : Fin d → Prop} [DecidablePred P]
    (hdown : ∀ a b : Fin d, P b → a ≤ b → P a) (i : Fin d) :
    P i ↔ (i : ℕ) < (Finset.univ.filter P).card := by
  refine ⟨fun hi ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge
    have hsub : (Finset.univ.filter fun a : Fin d ↦ (a : ℕ) < (i : ℕ) + 1) ⊆
        Finset.univ.filter P := fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hdown a i hi (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2)⟩
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_fin_eq (Nat.succ_le_of_lt i.2)] at hcard; omega
  · by_contra hi
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun a : Fin d ↦ (a : ℕ) < (i : ℕ)) :=
      fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hge; exact hi (hdown i a (Finset.mem_filter.mp ha).2 (Nat.le_of_not_lt hge))⟩
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_fin_eq (le_of_lt i.2)] at hcard; omega

private lemma isStarProjection_add_kyFan_bound {d : ℕ} {P₁ P₂ : Matrix (Fin d) (Fin d) ℂ}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂) :
    let hS := hP₁.isHermitian.add hP₂.isHermitian
    let lam := sortedEigenvalues hS
    let n₂ := (Finset.univ.filter fun i : Fin d ↦ lam i = 2).card
    let n_pos := (Finset.univ.filter fun i : Fin d ↦ 0 < lam i).card
    (∀ i : Fin d, 0 ≤ lam i ∧ lam i ≤ 2) ∧
    (∀ i : Fin d, lam i = 2 ↔ (i : ℕ) < n₂) ∧
    (∀ i : Fin d, 0 < lam i ↔ (i : ℕ) < n_pos) ∧
    (∀ m : ℕ, n₂ ≤ m → m ≤ n_pos → (m : ℝ) + (n₂ : ℝ) ≤ opKyFanSum m hS) ∧
    opKyFanSum n_pos hS = RCLike.re (P₁ + P₂).trace := by
  intro hS lam n₂ n_pos
  let S := P₁ + P₂; let D := P₁ - P₂
  have hD : D.IsHermitian := hP₁.isHermitian.sub hP₂.isHermitian
  have hDD : D * D = (2 : ℂ) • S - S * S := by
    simp only [S, D, sub_mul, mul_sub, add_mul, mul_add, hP₁.isIdempotentElem.eq,
      hP₂.isIdempotentElem.eq, two_smul]; abel
  have hSD : S * D = (2 : ℂ) • D - D * S := by
    simp only [S, D, sub_mul, mul_sub, add_mul, mul_add, hP₁.isIdempotentElem.eq,
      hP₂.isIdempotentElem.eq, two_smul]; abel
  let W := SpectralFlag.canonical hS
  have hS_eig : ∀ i : Fin d, S.toEuclideanLin (W.vec i) = (lam i : ℂ) • W.vec i :=
    fun i ↦ WithLp.ofLp_injective 2 (W.mulVec_eq i)
  have hDD_eig : ∀ i : Fin d,
      (D * D).toEuclideanLin (W.vec i) = ((lam i * (2 - lam i) : ℝ) : ℂ) • W.vec i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    change (D * D) *ᵥ (W.vec i).ofLp = ((lam i * (2 - lam i) : ℝ) : ℂ) • (W.vec i).ofLp
    rw [hDD, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, W.mulVec_eq i,
      Matrix.mulVec_smul, W.mulVec_eq i, smul_smul, smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hSD_eig : ∀ i : Fin d, S.toEuclideanLin (D.toEuclideanLin (W.vec i)) =
      ((2 - lam i : ℝ) : ℂ) • D.toEuclideanLin (W.vec i) := fun i ↦ by
    apply WithLp.ofLp_injective 2
    change S *ᵥ (D *ᵥ (W.vec i).ofLp) = ((2 - lam i : ℝ) : ℂ) • (D *ᵥ (W.vec i).ofLp)
    rw [Matrix.mulVec_mulVec, hSD, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      W.mulVec_eq i, Matrix.mulVec_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hD_inner : ∀ i j : Fin d,
      ⟪D.toEuclideanLin (W.vec i), D.toEuclideanLin (W.vec j)⟫_ℂ =
        ((lam j * (2 - lam j) : ℝ) : ℂ) * ⟪W.vec i, W.vec j⟫_ℂ := fun i j ↦ by
    have hmul : D.toEuclideanLin (D.toEuclideanLin (W.vec j)) =
        (D * D).toEuclideanLin (W.vec j) :=
      WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
    rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hD, hmul, hDD_eig j, inner_smul_right]
  have hD_norm : ∀ i : Fin d, ‖D.toEuclideanLin (W.vec i)‖ ^ 2 = lam i * (2 - lam i) := fun i ↦ by
    have hre := congrArg Complex.re (hD_inner i i)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, W.orthonormal.1 i] at hre
    simp [sq] at hre; linarith
  have hlam_bounds : ∀ i : Fin d, 0 ≤ lam i ∧ lam i ≤ 2 := fun i ↦ by
    have hnn : 0 ≤ lam i * (2 - lam i) := (hD_norm i).symm.trans_ge (sq_nonneg _)
    exact ⟨by by_contra hlt; push Not at hlt; nlinarith,
      by by_contra hgt; push Not at hgt; nlinarith⟩
  have hlam_anti : Antitone lam := sortedEigenvalues_antitone hS
  have hn₂_iff : ∀ i : Fin d, lam i = 2 ↔ (i : ℕ) < n₂ :=
    downward_mem_iff_lt_card fun a b hb hab ↦ by linarith [hlam_anti hab, (hlam_bounds a).2]
  have hnpos_iff : ∀ i : Fin d, 0 < lam i ↔ (i : ℕ) < n_pos :=
    downward_mem_iff_lt_card fun a b hb hab ↦ lt_of_lt_of_le hb (hlam_anti hab)
  have hnpos_le : n_pos ≤ d := by
    simpa [n_pos] using Finset.card_le_univ (Finset.univ.filter fun i : Fin d ↦ 0 < lam i)
  refine ⟨hlam_bounds, hn₂_iff, hnpos_iff, fun m hmn₂ hmpos ↦ ?_, ?_⟩
  · have hmd : m ≤ d := le_trans hmpos hnpos_le
    let idx : Fin m → Fin d := Fin.castLE hmd
    let v : Fin m → EuclideanSpace ℂ (Fin d) := fun r ↦
      if (r : ℕ) < n₂ then W.vec (idx r)
      else (((Real.sqrt (lam (idx r) * (2 - lam (idx r))))⁻¹ : ℝ) : ℂ) •
        D.toEuclideanLin (W.vec (idx r))
    have hv_mid_pos : ∀ r : Fin m, ¬ (r : ℕ) < n₂ →
        0 < lam (idx r) * (2 - lam (idx r)) := fun r hr ↦
      mul_pos ((hnpos_iff (idx r)).mpr (lt_of_lt_of_le r.2 hmpos))
        (sub_pos.mpr (lt_of_le_of_ne (hlam_bounds (idx r)).2 fun h2 ↦ hr ((hn₂_iff _).mp h2)))
    have horth_two_mid : ∀ i j : Fin d, lam i = 2 → 0 < lam j →
        ⟪W.vec i, D.toEuclideanLin (W.vec j)⟫_ℂ = 0 := fun i j hi hj ↦ by
      have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS (W.vec i)
        (D.toEuclideanLin (W.vec j))
      rw [hS_eig i, hi, hSD_eig j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
      have hne_c : ((2 : ℝ) : ℂ) - ((2 - lam j : ℝ) : ℂ) ≠ 0 := fun hc ↦ by
        have hc' : (2 : ℝ) - (2 - lam j) = 0 := by exact_mod_cast hc
        linarith
      exact (mul_eq_zero.mp (by linear_combination hsym :
        (((2 : ℝ) : ℂ) - ((2 - lam j : ℝ) : ℂ)) *
          ⟪W.vec i, D.toEuclideanLin (W.vec j)⟫_ℂ = 0)).resolve_left hne_c
    have hv_orth : Orthonormal ℂ v := by
      refine ⟨fun r ↦ ?_, fun r₁ r₂ hne ↦ ?_⟩
      · dsimp only [v]; split_ifs with hr
        · exact W.orthonormal.1 (idx r)
        · have hp := hv_mid_pos r hr
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp)),
            show ‖D.toEuclideanLin (W.vec (idx r))‖ =
              Real.sqrt (lam (idx r) * (2 - lam (idx r))) by
              rw [← Real.sqrt_sq (norm_nonneg _), hD_norm],
            inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hp))]
      · have hidx_ne : idx r₁ ≠ idx r₂ := fun h ↦ hne (Fin.ext (Fin.mk.inj h))
        dsimp only [v]; split_ifs with hr₁ hr₂ hr₂
        · exact W.orthonormal.2 hidx_ne
        · rw [inner_smul_right, horth_two_mid _ _ ((hn₂_iff _).mpr hr₁)
            ((hnpos_iff _).mpr (lt_of_lt_of_le r₂.2 hmpos)), mul_zero]
        · rw [inner_smul_left, ← inner_conj_symm (D.toEuclideanLin (W.vec (idx r₁))),
            horth_two_mid _ _ ((hn₂_iff _).mpr hr₂)
              ((hnpos_iff _).mpr (lt_of_lt_of_le r₁.2 hmpos)), map_zero, mul_zero]
        · rw [inner_smul_left, inner_smul_right, hD_inner, W.orthonormal.2 hidx_ne]; simp
    have hv_eig : ∀ r : Fin m, RCLike.re ⟪S.toEuclideanLin (v r), v r⟫_ℂ =
        if (r : ℕ) < n₂ then 2 else 2 - lam (idx r) := fun r ↦ by
      have hv_apply : S.toEuclideanLin (v r) =
          ((if (r : ℕ) < n₂ then (2 : ℝ) else 2 - lam (idx r) : ℝ) : ℂ) • v r := by
        dsimp only [v]; split_ifs with hr
        · rw [hS_eig, (hn₂_iff (idx r)).mpr hr]
        · rw [LinearMap.map_smul, hSD_eig, smul_comm]
      rw [hv_apply, inner_smul_left, inner_self_eq_norm_sq_to_K, hv_orth.1 r]; simp
    have hky : ∑ r : Fin m, RCLike.re ⟪S.toEuclideanLin (v r), v r⟫_ℂ ≤ opKyFanSum m hS :=
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).sum_re_inner_apply_self_le_sum_eigenvalues
        (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) hv_orth).trans_eq (by
          rw [opKyFanSum_def]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl)
    simp_rw [hv_eig] at hky
    have hop_sum : opKyFanSum m hS = ∑ r : Fin m, lam (idx r) := by
      simpa [idx, lam] using opKyFanSum_eq_sum_fin hmd hS
    have hadd_sum : (∑ r : Fin m, (if (r : ℕ) < n₂ then (2 : ℝ) else 2 - lam (idx r))) +
        ∑ r : Fin m, lam (idx r) = 2 * (m : ℝ) + 2 * (n₂ : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ r : Fin m,
          (if (r : ℕ) < n₂ then (2 : ℝ) else 2 - lam (idx r)) + lam (idx r) =
            2 + if (r : ℕ) < n₂ then 2 else 0 := fun r ↦ by
        split_ifs with hr <;> [rw [(hn₂_iff (idx r)).mpr hr]; ring]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, card_filter_lt_fin_eq hmn₂,
        nsmul_eq_mul]; ring
    linarith [hky, hop_sum, hadd_sum]
  · rw [opKyFanSum_eq_kyFanSum, kyFanSum_def, decSort_sortedEigenvalues,
      ← sum_sortedEigenvalues_eq_re_trace hS]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hnot : ¬ 0 < lam i := fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (hnpos_iff i).mp hp⟩)
    linarith [(hlam_bounds i).1]

/-- Natural-number lower bound on alignment terms from Lidskii / Jordan-angle symmetry:
`min(k, ℓ₁ + ℓ₂ - d) + min(k, ℓ₁ + ℓ₂) ≤ α_{(ℓ₁, ℓ₂)}^{(k)}` for `k ≤ d`, `ℓ₁ ≤ d`, `ℓ₂ ≤ d`. -/
theorem nat_min_add_min_le_alignmentTermVal {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk : k ≤ d) (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d) :
    ((min k (ℓ₁ + ℓ₂ - d) : ℕ) : ℝ) + ((min k (ℓ₁ + ℓ₂) : ℕ) : ℝ) ≤
      alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ := by
  let P₁ := topEigProj V₁ ℓ₁; let P₂ := topEigProj V₂ ℓ₂
  have hP₁ := isStarProjection_topEigProj V₁ ℓ₁
  have hP₂ := isStarProjection_topEigProj V₂ ℓ₂
  have hS := hP₁.isHermitian.add hP₂.isHermitian
  rw [alignmentTermVal_eq V₁ V₂ k ℓ₁ ℓ₂ hS]
  obtain ⟨hbounds, hn₂_iff, hnpos_iff, hmid_ge, htr_S⟩ := isStarProjection_add_kyFan_bound hP₁ hP₂
  let lam := sortedEigenvalues hS
  let n₂ := (Finset.univ.filter fun i : Fin d ↦ lam i = 2).card
  let n_pos := (Finset.univ.filter fun i : Fin d ↦ 0 < lam i).card
  have hn₂_le_npos : n₂ ≤ n_pos := Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [(Finset.mem_filter.mp hi).2]; norm_num⟩
  have hnpos_le_d : n_pos ≤ d := by
    simpa [n_pos] using Finset.card_le_univ (Finset.univ.filter fun i : Fin d ↦ 0 < lam i)
  have htr_val : RCLike.re (P₁ + P₂).trace = (ℓ₁ : ℝ) + (ℓ₂ : ℝ) := by
    rw [Matrix.trace_add, map_add, re_trace_topEigProj V₁ hℓ₁, re_trace_topEigProj V₂ hℓ₂]
  have hQ₁ := isStarProjection_one_sub hP₁; have hQ₂ := isStarProjection_one_sub hP₂
  have hS' := hQ₁.isHermitian.add hQ₂.isHermitian
  obtain ⟨_, _, _, hmid_ge', htr_S'⟩ := isStarProjection_add_kyFan_bound hQ₁ hQ₂
  let rev : Equiv.Perm (Fin d) :=
    { toFun := fun i ↦ ⟨d - 1 - (i : ℕ), by omega⟩
      invFun := fun i ↦ ⟨d - 1 - (i : ℕ), by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  have hS'_eig : sortedEigenvalues hS' = fun i : Fin d ↦ 2 - lam (rev i) := by
    let W := SpectralFlag.canonical hS
    refine sortedEigenvalues_eq_of_orthonormal_mulVec hS'
      (W.orthonormal.comp rev rev.injective) (fun i j hij ↦ by
        have hrev : rev j ≤ rev i := by simp only [rev, Equiv.coe_fn_mk, Fin.le_def]; omega
        linarith [sortedEigenvalues_antitone hS hrev]) fun i ↦ ?_
    have hadd_eq :
        (1 - P₁) + (1 - P₂) = (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (P₁ + P₂) := by
      rw [two_smul]; abel
    simp only [Function.comp_apply]
    change ((1 - P₁) + (1 - P₂)) *ᵥ (W.vec (rev i)).ofLp =
      ((2 - lam (rev i) : ℝ) : ℂ) • (W.vec (rev i)).ofLp
    rw [hadd_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, W.mulVec_eq (rev i),
      ← sub_smul]; congr 1; push_cast; ring
  have hn₂' : (Finset.univ.filter fun i : Fin d ↦ sortedEigenvalues hS' i = 2).card =
      d - n_pos := by
    have hcard_compl : n_pos + (Finset.univ.filter fun j : Fin d ↦ ¬ 0 < lam j).card = d := by
      simpa [n_pos] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin d ↦ 0 < lam j)
    have hbij : (Finset.univ.filter fun i : Fin d ↦ sortedEigenvalues hS' i = 2).card =
        (Finset.univ.filter fun j : Fin d ↦ ¬ 0 < lam j).card :=
      Finset.card_equiv rev fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS'_eig]
        exact ⟨fun h ↦ by linarith [(hbounds (rev i)).1],
          fun h ↦ by linarith [(hbounds (rev i)).1]⟩
    omega
  have hnpos' : (Finset.univ.filter fun i : Fin d ↦ 0 < sortedEigenvalues hS' i).card =
      d - n₂ := by
    have hcard_compl : n₂ + (Finset.univ.filter fun j : Fin d ↦ ¬ lam j = 2).card = d := by
      simpa [n₂] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin d ↦ lam j = 2)
    have hbij : (Finset.univ.filter fun i : Fin d ↦ 0 < sortedEigenvalues hS' i).card =
        (Finset.univ.filter fun j : Fin d ↦ ¬ lam j = 2).card :=
      Finset.card_equiv rev fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS'_eig]
        have hb := (hbounds (rev i)).2
        exact ⟨fun h ↦ by linarith, fun h ↦ lt_of_le_of_ne (by linarith) fun he ↦ h (by linarith)⟩
    omega
  have hsum_le1 : (n_pos : ℝ) + (n₂ : ℝ) ≤ (ℓ₁ : ℝ) + (ℓ₂ : ℝ) := by
    have h1 := hmid_ge n_pos hn₂_le_npos le_rfl; rwa [htr_S, htr_val] at h1
  have hsum_le2 : ((d - n₂ : ℕ) : ℝ) + ((d - n_pos : ℕ) : ℝ) ≤
      2 * (d : ℝ) - ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) := by
    have hle' : (Finset.univ.filter fun i : Fin d ↦ sortedEigenvalues hS' i = 2).card ≤
        (Finset.univ.filter fun i : Fin d ↦ 0 < sortedEigenvalues hS' i).card := by
      rw [hn₂', hnpos']; omega
    have h2 := hmid_ge' _ hle' le_rfl
    have htr_val' : RCLike.re ((1 - P₁) + (1 - P₂)).trace =
        2 * (d : ℝ) - ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) := by
      have htr1 : RCLike.re (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℝ) := by simp
      rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, map_add, map_sub, map_sub, htr1,
        re_trace_topEigProj V₁ hℓ₁, re_trace_topEigProj V₂ hℓ₂]; ring
    rw [htr_S', htr_val', hn₂', hnpos'] at h2; linarith
  have hsum_nat : n_pos + n₂ = ℓ₁ + ℓ₂ := by
    have hd1 : ((d - n₂ : ℕ) : ℝ) = (d : ℝ) - (n₂ : ℝ) :=
      Nat.cast_sub (le_trans hn₂_le_npos hnpos_le_d)
    have hd2 : ((d - n_pos : ℕ) : ℝ) = (d : ℝ) - (n_pos : ℝ) := Nat.cast_sub hnpos_le_d
    exact_mod_cast (by linarith : (n_pos : ℝ) + (n₂ : ℝ) = (ℓ₁ : ℝ) + (ℓ₂ : ℝ))
  have hky_ge : ((min k n₂ + min k n_pos : ℕ) : ℝ) ≤ opKyFanSum k hS := by
    by_cases hkn₂ : k ≤ n₂
    · have hop2 : opKyFanSum k hS = 2 * (k : ℝ) := by
        rw [opKyFanSum_eq_sum_fin hk hS]
        rw [Finset.sum_congr rfl fun r _ ↦ (hn₂_iff (Fin.castLE hk r)).mpr
          (lt_of_lt_of_le r.2 hkn₂)]; simp [mul_comm]
      rw [hop2]; exact_mod_cast (by omega : min k n₂ + min k n_pos ≤ 2 * k)
    · by_cases hkpos : k ≤ n_pos
      · have hge := hmid_ge k (Nat.le_of_not_le hkn₂) hkpos
        have hmin_eq : min k n₂ + min k n_pos = k + n₂ := by
          have := Nat.le_of_not_le hkn₂; omega
        rw [hmin_eq, Nat.cast_add]; exact hge
      · have hle_k : n_pos ≤ k := Nat.le_of_not_le hkpos
        have hop_eq : opKyFanSum k hS = opKyFanSum n_pos hS := by
          rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_def, kyFanSum_def,
            decSort_sortedEigenvalues]; symm
          refine Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hle_k⟩) fun j _ hj ↦ ?_
          have hnot : ¬ 0 < lam j := fun hp ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (hnpos_iff j).mp hp⟩)
          linarith [(hbounds j).1]
        have hmin_eq : min k n₂ + min k n_pos = ℓ₁ + ℓ₂ := by
          have := Nat.le_of_not_le hkn₂; omega
        rw [hop_eq, htr_S, htr_val, hmin_eq, Nat.cast_add]
  have hmono_nat : min k (ℓ₁ + ℓ₂ - d) + min k (ℓ₁ + ℓ₂) ≤ min k n₂ + min k n_pos := by omega
  exact (by exact_mod_cast hmono_nat :
    ((min k (ℓ₁ + ℓ₂ - d) : ℕ) : ℝ) + ((min k (ℓ₁ + ℓ₂) : ℕ) : ℝ) ≤
      ((min k n₂ + min k n_pos : ℕ) : ℝ)).trans hky_ge

/-- Integer-form lower bound on alignment terms:
`min(k, max(0, ℓ₁ + ℓ₂ - d)) + min(k, ℓ₁ + ℓ₂) ≤ α_{(ℓ₁, ℓ₂)}^{(k)}` for `k ≤ d`, `ℓ₁ ≤ d`,
`ℓ₂ ≤ d`. -/
theorem min_add_min_le_alignmentTermVal {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk : k ≤ d) (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d) :
    ((min (k : ℤ) (max 0 ((ℓ₁ : ℤ) + ℓ₂ - d)) + min (k : ℤ) ((ℓ₁ : ℤ) + ℓ₂) : ℤ) : ℝ) ≤
      alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ := by
  have heq : (min (k : ℤ) (max 0 ((ℓ₁ : ℤ) + ℓ₂ - d)) + min (k : ℤ) ((ℓ₁ : ℤ) + ℓ₂) : ℤ) =
      ((min k (ℓ₁ + ℓ₂ - d) + min k (ℓ₁ + ℓ₂) : ℕ) : ℤ) := by omega
  rw [heq, Int.cast_natCast, Nat.cast_add]
  exact nat_min_add_min_le_alignmentTermVal V₁ V₂ hk hℓ₁ hℓ₂

/-- When `ℓ₁ + ℓ₂ ≤ k` (with `ℓ₁ ≤ d` and `ℓ₂ ≤ d`), the alignment term equals `ℓ₁ + ℓ₂`
independently of `A₁` and `A₂`. -/
theorem alignmentTermVal_eq_add_of_add_le {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d) (hadd : ℓ₁ + ℓ₂ ≤ k) :
    alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ = ((ℓ₁ + ℓ₂ : ℕ) : ℝ) := by
  by_cases hk : k ≤ d
  · have hup := alignmentTermVal_le_min_add_min V₁ V₂ hℓ₁ hℓ₂ (k := k)
    have hlo := nat_min_add_min_le_alignmentTermVal V₁ V₂ hk hℓ₁ hℓ₂
    rw [min_eq_left (by omega : ℓ₁ ≤ k), min_eq_left (by omega : ℓ₂ ≤ k)] at hup
    rw [min_eq_right hadd] at hlo
    have hnn : (0 : ℝ) ≤ ((min k (ℓ₁ + ℓ₂ - d) : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_add] at hlo ⊢; linarith
  · have hle : d ≤ k := Nat.le_of_not_le hk
    have hS := (isHermitian_topEigProj V₁ ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
    rw [alignmentTermVal_eq V₁ V₂ k ℓ₁ ℓ₂ hS, opKyFanSum_eq_re_trace hle,
      Matrix.trace_add, map_add, re_trace_topEigProj V₁ hℓ₁, re_trace_topEigProj V₂ hℓ₂,
      Nat.cast_add]

/-- Slackness `⌈α_{(ℓ₁, ℓ₂)}^{(k)}⌉ < min(ℓ₁, k) + min(ℓ₂, k)` implies `k < ℓ₁ + ℓ₂` and
`0 ≤ ⌈α_{(ℓ₁, ℓ₂)}^{(k)}⌉ - k`. -/
theorem slackness_implies_lt_add_and_nonneg {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk : k ≤ d) (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d)
    (hslack : ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ < ((min ℓ₁ k : ℕ) : ℤ) + ((min ℓ₂ k : ℕ) : ℤ)) :
    k < ℓ₁ + ℓ₂ ∧ 0 ≤ ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ) := by
  have hk_lt : k < ℓ₁ + ℓ₂ := by
    by_contra hge
    have hle : ℓ₁ + ℓ₂ ≤ k := Nat.le_of_not_lt hge
    have hceil : ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ = ((ℓ₁ + ℓ₂ : ℕ) : ℤ) := by
      rw [alignmentTermVal_eq_add_of_add_le V₁ V₂ hℓ₁ hℓ₂ hle]; exact Int.ceil_natCast _
    rw [hceil, min_eq_left (by omega : ℓ₁ ≤ k), min_eq_left (by omega : ℓ₂ ≤ k)] at hslack; omega
  refine ⟨hk_lt, ?_⟩
  have hlo := nat_min_add_min_le_alignmentTermVal V₁ V₂ hk hℓ₁ hℓ₂
  rw [min_eq_left (le_of_lt hk_lt)] at hlo
  have hnn : (0 : ℝ) ≤ ((min k (ℓ₁ + ℓ₂ - d) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk_le_ceil : (k : ℤ) ≤ ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ :=
    Int.le_ceil_iff.mpr (by push_cast; linarith)
  omega

/-- Tuple of `2 * (k - m)` staggered eigenvalue sums
`(λ_i(A₁) + λ_{i - m + ℓ₂}(A₂))_{i = m + 1}^k ⊕ (λ_{i - m + ℓ₁}(A₁) + λ_i(A₂))_{i = m + 1}^k`
for `k ≤ d`, `k - m + ℓ₁ ≤ d`, and `k - m + ℓ₂ ≤ d`. -/
def staggeredVec {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (m k ℓ₁ ℓ₂ : ℕ)
    (hk : k ≤ d) (hidx₁ : k - m + ℓ₁ ≤ d) (hidx₂ : k - m + ℓ₂ ≤ d) :
    Fin (2 * (k - m)) → ℝ :=
  fun j ↦
    if hj : (j : ℕ) < k - m then
      sortedEigenvalues hA₁ ⟨m + (j : ℕ), by omega⟩ +
        sortedEigenvalues hA₂ ⟨(j : ℕ) + ℓ₂, by omega⟩
    else
      sortedEigenvalues hA₁ ⟨(j : ℕ) - (k - m) + ℓ₁, by omega⟩ +
        sortedEigenvalues hA₂ ⟨m + ((j : ℕ) - (k - m)), by omega⟩

/-- Definitional unfolding of `staggeredVec`. -/
theorem staggeredVec_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (m k ℓ₁ ℓ₂ : ℕ)
    (hk : k ≤ d) (hidx₁ : k - m + ℓ₁ ≤ d) (hidx₂ : k - m + ℓ₂ ≤ d) :
    staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂ = fun j : Fin (2 * (k - m)) ↦
      if hj : (j : ℕ) < k - m then
        sortedEigenvalues hA₁ ⟨m + (j : ℕ), by omega⟩ +
          sortedEigenvalues hA₂ ⟨(j : ℕ) + ℓ₂, by omega⟩
      else
        sortedEigenvalues hA₁ ⟨(j : ℕ) - (k - m) + ℓ₁, by omega⟩ +
          sortedEigenvalues hA₂ ⟨m + ((j : ℕ) - (k - m)), by omega⟩ := by
  rfl

@[simp]
theorem staggeredVec_apply_lt {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (m k ℓ₁ ℓ₂ : ℕ)
    (hk : k ≤ d) (hidx₁ : k - m + ℓ₁ ≤ d) (hidx₂ : k - m + ℓ₂ ≤ d)
    (j : Fin (2 * (k - m))) (hj : (j : ℕ) < k - m) :
    staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂ j =
      sortedEigenvalues hA₁ ⟨m + (j : ℕ), by omega⟩ +
        sortedEigenvalues hA₂ ⟨(j : ℕ) + ℓ₂, by omega⟩ := by
  simp [staggeredVec, hj]

@[simp]
theorem staggeredVec_apply_ge {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (m k ℓ₁ ℓ₂ : ℕ)
    (hk : k ≤ d) (hidx₁ : k - m + ℓ₁ ≤ d) (hidx₂ : k - m + ℓ₂ ≤ d)
    (j : Fin (2 * (k - m))) (hj : k - m ≤ (j : ℕ)) :
    staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂ j =
      sortedEigenvalues hA₁ ⟨(j : ℕ) - (k - m) + ℓ₁, by omega⟩ +
        sortedEigenvalues hA₂ ⟨m + ((j : ℕ) - (k - m)), by omega⟩ := by
  simp [staggeredVec, not_lt_of_ge hj]

/-- Always-in-bounds tuple of valid staggered eigenvalue sums indexed by
`Fin (min (k - m) (min (ℓ₁ - m) (d - ℓ₂)) + min (k - m) (min (ℓ₂ - m) (d - ℓ₁)))`, requiring
only `ℓ₁ ≤ d` and `ℓ₂ ≤ d`. -/
def validStaggeredVec {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (m k ℓ₁ ℓ₂ : ℕ)
    (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d) :
    Fin (min (k - m) (min (ℓ₁ - m) (d - ℓ₂)) + min (k - m) (min (ℓ₂ - m) (d - ℓ₁))) → ℝ :=
  fun u ↦
    if hu : (u : ℕ) < min (k - m) (min (ℓ₁ - m) (d - ℓ₂)) then
      sortedEigenvalues hA₁ ⟨m + (u : ℕ), by omega⟩ +
        sortedEigenvalues hA₂ ⟨(u : ℕ) + ℓ₂, by omega⟩
    else
      sortedEigenvalues hA₁
        ⟨(u : ℕ) - min (k - m) (min (ℓ₁ - m) (d - ℓ₂)) + ℓ₁, by omega⟩ +
        sortedEigenvalues hA₂
          ⟨m + ((u : ℕ) - min (k - m) (min (ℓ₁ - m) (d - ℓ₂))), by omega⟩

/-- Definitional unfolding of `validStaggeredVec`. -/
theorem validStaggeredVec_def {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (m k ℓ₁ ℓ₂ : ℕ)
    (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d) :
    validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂ =
      fun u : Fin (min (k - m) (min (ℓ₁ - m) (d - ℓ₂)) +
          min (k - m) (min (ℓ₂ - m) (d - ℓ₁))) ↦
        if hu : (u : ℕ) < min (k - m) (min (ℓ₁ - m) (d - ℓ₂)) then
          sortedEigenvalues hA₁ ⟨m + (u : ℕ), by omega⟩ +
            sortedEigenvalues hA₂ ⟨(u : ℕ) + ℓ₂, by omega⟩
        else
          sortedEigenvalues hA₁
            ⟨(u : ℕ) - min (k - m) (min (ℓ₁ - m) (d - ℓ₂)) + ℓ₁, by omega⟩ +
            sortedEigenvalues hA₂
              ⟨m + ((u : ℕ) - min (k - m) (min (ℓ₁ - m) (d - ℓ₂))), by omega⟩ := by
  rfl

private lemma sum_le_kyFanSum_fin {N r : ℕ} (μ : Fin N → ℝ) {S : Finset (Fin N)}
    (hS : S.card = r) : ∑ i ∈ S, μ i ≤ kyFanSum r μ := by
  rw [kyFanSum_eq_prefixSum, ← hS]; exact TauCeti.sum_le_prefixSum_decSort μ S

private lemma exists_card_eq_sum_eq_kyFanSum_fin {N r : ℕ} (hr : r ≤ N) (μ : Fin N → ℝ) :
    ∃ S : Finset (Fin N), S.card = r ∧ ∑ i ∈ S, μ i = kyFanSum r μ := by
  let I : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < r
  refine ⟨I.image (Tuple.sortDesc μ), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Tuple.sortDesc μ).injective]
    exact card_filter_lt_fin_eq hr
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Tuple.sortDesc μ).injective h), kyFanSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

private lemma sum_antitone_ge_le_range {d : ℕ} {lam : Fin d → ℝ} (hlam : Antitone lam) :
    ∀ (s a : ℕ) (S : Finset (Fin d)), S.card = s → a ≤ d → (∀ i ∈ S, a ≤ (i : ℕ)) →
      a + s ≤ d ∧ ∑ i ∈ S, lam i ≤
        ∑ t ∈ Finset.range s, (if ht : a + t < d then lam ⟨a + t, ht⟩ else 0) := by
  intro s; induction s with
  | zero => intro a S hcard ha _; rw [Finset.card_eq_zero.mp hcard]; simp [ha]
  | succ s ih =>
    intro a S hcard ha hge
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m₀ : Fin d := S.min' hne
    have hm₀ : m₀ ∈ S := Finset.min'_mem S hne
    have ham₀ : a ≤ (m₀ : ℕ) := hge m₀ hm₀
    have ha_lt : a < d := lt_of_le_of_lt ham₀ m₀.2
    have hge' : ∀ i ∈ S.erase m₀, a + 1 ≤ (i : ℕ) := fun i hi ↦ by
      have h1 : (m₀ : ℕ) ≤ (i : ℕ) := Finset.min'_le S i (Finset.mem_of_mem_erase hi)
      have h2 : (m₀ : ℕ) ≠ (i : ℕ) := fun h ↦ (Finset.ne_of_mem_erase hi).symm (Fin.ext h)
      omega
    obtain ⟨has', hsum'⟩ := ih (a + 1) (S.erase m₀)
      (by rw [Finset.card_erase_of_mem hm₀, hcard]; rfl) (Nat.succ_le_of_lt ha_lt) hge'
    refine ⟨by omega, ?_⟩
    rw [← Finset.add_sum_erase S lam hm₀, Finset.sum_range_succ']
    have h0 : (if ht : a + 0 < d then lam ⟨a + 0, ht⟩ else 0) = lam ⟨a, ha_lt⟩ := by
      simp [ha_lt]
    have hhead : lam m₀ ≤ (if ht : a + 0 < d then lam ⟨a + 0, ht⟩ else 0) :=
      h0.symm ▸ hlam ham₀
    have htail : (∑ k ∈ Finset.range s,
          if ht : a + (k + 1) < d then lam ⟨a + (k + 1), ht⟩ else 0) =
        ∑ t ∈ Finset.range s, if ht : a + 1 + t < d then lam ⟨a + 1 + t, ht⟩ else 0 :=
      Finset.sum_congr rfl fun t _ ↦ by simp only [Nat.add_comm t 1, ← Nat.add_assoc]
    linarith

private lemma split_range_sum_mono {d : ℕ} {lam : Fin d → ℝ} (hlam : Antitone lam)
    (k ℓ : ℕ) {r r' : ℕ} (hrr' : r ≤ r') (hr' : r' ≤ min ℓ k) (hd : ℓ + (k - r) ≤ d) :
    let f : ℕ → ℝ := fun n ↦ if hn : n < d then lam ⟨n, hn⟩ else 0
    (∑ i ∈ Finset.range r, f i) + (∑ t ∈ Finset.range (k - r), f (ℓ + t)) ≤
      (∑ i ∈ Finset.range r', f i) + (∑ t ∈ Finset.range (k - r'), f (ℓ + t)) := by
  intro f; induction r' generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hrr' with rfl | hlt
    · exact le_rfl
    · have hstep1 := ih (Nat.le_of_lt_succ hlt) (by omega) hd
      have hbd : b < d := by omega
      have hlast : ℓ + (k - (b + 1)) < d := by omega
      have hsum1 := Finset.sum_range_succ f b
      have hsum2 : ∑ t ∈ Finset.range (k - b), f (ℓ + t) =
          (∑ t ∈ Finset.range (k - (b + 1)), f (ℓ + t)) + f (ℓ + (k - (b + 1))) := by
        rw [show k - b = (k - (b + 1)) + 1 by omega, Finset.sum_range_succ]
      have hcmp : f (ℓ + (k - (b + 1))) ≤ f b := by
        simp only [f, hbd, hlast, ↓reduceDIte]; exact hlam (by simp only [Fin.le_def]; omega)
      linarith

private lemma zeroOne_part_bound {d k ℓ : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hℓ : ℓ ≤ d) {y : Fin d → ℝ}
    (hy01 : ∀ i, y i = 0 ∨ y i = 1) (hysum : ∑ i : Fin d, y i = (k : ℝ)) :
    ∃ r' : ℕ, r' ≤ min ℓ k ∧ ℓ + (k - r') ≤ d ∧
      (∑ i : Fin d, prefixInd ℓ i * y i) = (r' : ℝ) ∧
      ∑ i : Fin d, sortedEigenvalues hA i * y i ≤
        (∑ i ∈ Finset.range r', if hn : i < d then sortedEigenvalues hA ⟨i, hn⟩ else 0) +
        ∑ t ∈ Finset.range (k - r'),
          if hn : ℓ + t < d then sortedEigenvalues hA ⟨ℓ + t, hn⟩ else 0 := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ y i = 1
  have hy : ∀ i : Fin d, y i = if i ∈ S then 1 else 0 := fun i ↦ by
    rcases hy01 i with h0 | h1 <;> [simp [S, h0]; simp [S, h1]]
  have hScard : S.card = k := by
    have hs := hysum; simp_rw [hy] at hs
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
    exact_mod_cast hs
  let Sin := S.filter fun i : Fin d ↦ (i : ℕ) < ℓ
  let Sout := S.filter fun i : Fin d ↦ ¬ (i : ℕ) < ℓ
  have hBcard : Sout.card = k - Sin.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun i : Fin d ↦ (i : ℕ) < ℓ)
    dsimp only [Sin, Sout]; omega
  obtain ⟨_, hA_in⟩ := sum_antitone_ge_le_range (sortedEigenvalues_antitone hA)
    Sin.card 0 Sin rfl (Nat.zero_le d) (fun _ _ ↦ Nat.zero_le _)
  obtain ⟨hd_out, hA_out⟩ := sum_antitone_ge_le_range (sortedEigenvalues_antitone hA)
    (k - Sin.card) ℓ Sout hBcard hℓ fun i hi ↦ Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
  simp only [Nat.zero_add] at hA_in
  refine ⟨Sin.card, ?_, hd_out, ?_, ?_⟩
  · have h1 : Sin.card ≤ ℓ := (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩).trans_eq (card_filter_lt_fin_eq hℓ)
    have h2 : Sin.card ≤ k := (Finset.card_filter_le _ _).trans_eq hScard; omega
  · simp_rw [prefixInd_apply, hy]
    have hpt : ∀ i : Fin d, (if (i : ℕ) < ℓ then (1 : ℝ) else 0) *
        (if i ∈ S then 1 else 0) = if i ∈ Sin then 1 else 0 := fun i ↦ by
      by_cases h1 : (i : ℕ) < ℓ <;> by_cases h2 : i ∈ S <;> simp [Sin, h1, h2]
    simp_rw [hpt]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · have hsplit : ∑ i : Fin d, sortedEigenvalues hA i * y i =
        (∑ i ∈ Sin, sortedEigenvalues hA i) + ∑ i ∈ Sout, sortedEigenvalues hA i := by
      simp_rw [hy, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (Finset.sum_filter_add_sum_filter_not S (fun i : Fin d ↦ (i : ℕ) < ℓ) _).symm
    linarith

private lemma stagg_range_le_kyFanSum {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (m k ℓ₁ ℓ₂ r₁ r₂ : ℕ)
    (hℓ₁ : ℓ₁ ≤ d) (hℓ₂ : ℓ₂ ≤ d) (hmd : m ≤ d)
    (hr₁_min : r₁ ≤ min ℓ₁ k) (hr₂_min : r₂ ≤ min ℓ₂ k)
    (hr₁_d : ℓ₁ + (k - r₁) ≤ d) (hr₂_d : ℓ₂ + (k - r₂) ≤ d)
    (hsum_mk : r₁ + r₂ = m + k) :
    let f₁ : ℕ → ℝ := fun n ↦ if hn : n < d then sortedEigenvalues hA₁ ⟨n, hn⟩ else 0
    let f₂ : ℕ → ℝ := fun n ↦ if hn : n < d then sortedEigenvalues hA₂ ⟨n, hn⟩ else 0
    ((∑ i ∈ Finset.range r₁, f₁ i) + ∑ t ∈ Finset.range (k - r₁), f₁ (ℓ₁ + t)) +
      ((∑ j ∈ Finset.range r₂, f₂ j) + ∑ u ∈ Finset.range (k - r₂), f₂ (ℓ₂ + u)) ≤
      opKyFanSum m hA₁ + opKyFanSum m hA₂ +
        kyFanSum (k - m) (validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂) := by
  intro f₁ f₂
  have hop_m1 : ∑ i ∈ Finset.range m, f₁ i = opKyFanSum m hA₁ := by
    rw [opKyFanSum_eq_sum_fin hmd hA₁, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [f₁, lt_of_lt_of_le i.2 hmd, ↓reduceDIte]; rfl
  have hop_m2 : ∑ j ∈ Finset.range m, f₂ j = opKyFanSum m hA₂ := by
    rw [opKyFanSum_eq_sum_fin hmd hA₂, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [f₂, lt_of_lt_of_le j.2 hmd, ↓reduceDIte]; rfl
  have h1 : ∑ i ∈ Finset.range r₁, f₁ i =
      opKyFanSum m hA₁ + ∑ u ∈ Finset.range (r₁ - m), f₁ (m + u) := by
    conv_lhs => rw [show r₁ = m + (r₁ - m) by omega, Finset.sum_range_add]
    rw [hop_m1]
  have h2 : ∑ j ∈ Finset.range r₂, f₂ j =
      opKyFanSum m hA₂ + ∑ t ∈ Finset.range (k - r₁), f₂ (m + t) := by
    conv_lhs => rw [show r₂ = m + (k - r₁) by omega, Finset.sum_range_add]
    rw [hop_m2]
  have hkr₂ : k - r₂ = r₁ - m := by omega
  let L₁ := min (k - m) (min (ℓ₁ - m) (d - ℓ₂)); let L₂ := min (k - m) (min (ℓ₂ - m) (d - ℓ₁))
  have hL₁_ge : r₁ - m ≤ L₁ := by dsimp only [L₁]; omega
  have hL₂_ge : k - r₁ ≤ L₂ := by dsimp only [L₂]; omega
  let e₁ : Fin (r₁ - m) ↪ Fin (L₁ + L₂) :=
    ⟨fun u ↦ ⟨u.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let e₂ : Fin (k - r₁) ↪ Fin (L₁ + L₂) :=
    ⟨fun t ↦ ⟨L₁ + t.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  let U₁ : Finset (Fin (L₁ + L₂)) := Finset.univ.map e₁
  let U₂ : Finset (Fin (L₁ + L₂)) := Finset.univ.map e₂
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    rcases Finset.mem_map.mp hz1 with ⟨u, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨t, _, heq⟩
    have := Fin.mk.inj heq; omega
  have hU_card : (U₁ ∪ U₂).card = k - m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
  have hU₁ : ∑ z ∈ U₁, validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂ z =
      ∑ u ∈ Finset.range (r₁ - m), (f₁ (m + u) + f₂ (ℓ₂ + u)) := by
    rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have he₁ : (e₁ u : ℕ) = u.1 := rfl
    have huL₁ : (e₁ u : ℕ) < L₁ := he₁ ▸ lt_of_lt_of_le u.2 hL₁_ge
    have hd1 : m + u.1 < d := by omega
    have hd2 : ℓ₂ + u.1 < d := by omega
    simp only [validStaggeredVec, L₁, ↓reduceDIte, he₁, f₁, f₂, hd1, hd2]
    split_ifs with hlt
    · congr 1; exact congrArg (sortedEigenvalues hA₂) (Fin.ext (by dsimp; omega))
    · exfalso; exact hlt huL₁
  have hU₂ : ∑ z ∈ U₂, validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂ z =
      ∑ t ∈ Finset.range (k - r₁), (f₁ (ℓ₁ + t) + f₂ (m + t)) := by
    rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he₂ : (e₂ t : ℕ) = L₁ + t.1 := rfl
    have htL₁ : ¬ (e₂ t : ℕ) < L₁ := he₂ ▸ Nat.not_lt.mpr (Nat.le_add_right L₁ t.1)
    have hd1 : ℓ₁ + t.1 < d := by omega
    have hd2 : m + t.1 < d := by omega
    simp only [validStaggeredVec, L₁, ↓reduceDIte, he₂, f₁, f₂, hd1, hd2]
    split_ifs with hlt
    · exfalso; exact htL₁ hlt
    · congr 1
      · exact congrArg (sortedEigenvalues hA₁) (Fin.ext (by dsimp; omega))
      · exact congrArg (sortedEigenvalues hA₂) (Fin.ext (by dsimp; omega))
  have hstagg :
      (∑ u ∈ Finset.range (r₁ - m), (f₁ (m + u) + f₂ (ℓ₂ + u))) +
        (∑ t ∈ Finset.range (k - r₁), (f₁ (ℓ₁ + t) + f₂ (m + t))) ≤
        kyFanSum (k - m) (validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂) := by
    rw [← hU₁, ← hU₂, ← Finset.sum_union hdisj]; exact sum_le_kyFanSum_fin _ hU_card
  simp_rw [Finset.sum_add_distrib] at hstagg
  rw [h1, h2, hkr₂]; linarith

/-- Unconditional staggered eigenvalue upper bound on `s_k(A₁ + A₂)` from a single slack
alignment constraint `⌈α_{(ℓ₁, ℓ₂)}^{(k)}⌉ < min(ℓ₁, k) + min(ℓ₂, k)`, valid for all
`1 ≤ k ≤ d`, `1 ≤ ℓ₁ ≤ d`, and `1 ≤ ℓ₂ ≤ d` without out-of-range eigenvalue indices. -/
theorem inequality_for_sk_based_on_ell_unconditional {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (_hk1 : 1 ≤ k) (hk : k ≤ d) (h1₁ : 1 ≤ ℓ₁) (hℓ₁ : ℓ₁ ≤ d) (h1₂ : 1 ≤ ℓ₂) (hℓ₂ : ℓ₂ ≤ d)
    (hslack : ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ < ((min ℓ₁ k : ℕ) : ℤ) + ((min ℓ₂ k : ℕ) : ℤ)) :
    let m := (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat
    opKyFanSum k (hA₁.add hA₂) ≤
      opKyFanSum m hA₁ + opKyFanSum m hA₂ +
        kyFanSum (k - m) (validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂) := by
  intro m₀
  obtain ⟨_, hceil_sub_nn⟩ := slackness_implies_lt_add_and_nonneg V₁ V₂ hk hℓ₁ hℓ₂ hslack
  have hceil_eq0 : ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ = ((m₀ + k : ℕ) : ℤ) := by
    dsimp only [m₀]; omega
  dsimp only [m₀] at hceil_eq0 ⊢
  generalize (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat = m at hceil_eq0 ⊢
  have hmk_lt_min : m + k < min ℓ₁ k + min ℓ₂ k := by omega
  have hmd : m ≤ d := by omega
  let P_stagg : Set (Fin d ⊕ Fin d → ℝ) :=
    {x ∈ basicPolyhedron d k |
      ∀ _ : Unit, (∑ i : Fin d, prefixInd ℓ₁ i * x (Sum.inl i)) +
        (∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j)) ≤ (((m + k : ℕ) : ℤ) : ℝ)}
  have hsub_align : alignedPolyhedron V₁ V₂ k ⊆ P_stagg := fun x hx ↦ by
    rw [mem_alignedPolyhedron_iff] at hx
    exact ⟨hx.1, fun _ ↦ (hx.2 ℓ₁ ℓ₂ h1₁ hℓ₁ h1₂ hℓ₂).trans (hceil_eq0 ▸ Int.le_ceil _)⟩
  let RHS : ℝ := opKyFanSum m hA₁ + opKyFanSum m hA₂ +
    kyFanSum (k - m) (validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂)
  have hzero_one_le : {y ∈ P_stagg | ∀ z, y z = 0 ∨ y z = 1} ⊆
      {x : Fin d ⊕ Fin d → ℝ | lpObjective hA₁ hA₂ x ≤ RHS} := by
    rintro x ⟨⟨hxb, hx_al⟩, hx01⟩
    have hx_al' := hx_al (); rw [Int.cast_natCast] at hx_al'
    rw [mem_basicPolyhedron_iff] at hxb
    obtain ⟨r₁', hr₁'_min, hr₁'_d, hp1, hsum1⟩ :=
      zeroOne_part_bound hA₁ hℓ₁ (fun i ↦ hx01 (Sum.inl i)) hxb.2.1
    obtain ⟨r₂', hr₂'_min, hr₂'_d, hp2, hsum2⟩ :=
      zeroOne_part_bound hA₂ hℓ₂ (fun j ↦ hx01 (Sum.inr j)) hxb.2.2
    have hr'_sum : r₁' + r₂' ≤ m + k := by rw [hp1, hp2] at hx_al'; exact_mod_cast hx_al'
    let r₁ := min (min ℓ₁ k) (m + k - r₂'); let r₂ := m + k - r₁
    have hr_props : r₁' ≤ r₁ ∧ r₁ ≤ min ℓ₁ k ∧ ℓ₁ + (k - r₁) ≤ d ∧
        r₂' ≤ r₂ ∧ r₂ ≤ min ℓ₂ k ∧ ℓ₂ + (k - r₂) ≤ d ∧ r₁ + r₂ = m + k := by
      dsimp only [r₁, r₂]; omega
    have hmono1 := split_range_sum_mono (sortedEigenvalues_antitone hA₁) k ℓ₁
      hr_props.1 hr_props.2.1 hr₁'_d
    have hmono2 := split_range_sum_mono (sortedEigenvalues_antitone hA₂) k ℓ₂
      hr_props.2.2.2.1 hr_props.2.2.2.2.1 hr₂'_d
    have hstagg := stagg_range_le_kyFanSum hA₁ hA₂ m k ℓ₁ ℓ₂ r₁ r₂ hℓ₁ hℓ₂ hmd
      hr_props.2.1 hr_props.2.2.2.2.1 hr_props.2.2.1 hr_props.2.2.2.2.2.1 hr_props.2.2.2.2.2.2
    dsimp only at hmono1 hmono2 hstagg
    simp only [Set.mem_ofPred_eq, lpObjective_apply]; dsimp only [RHS]; linarith
  have hconv_le : Convex ℝ {x : Fin d ⊕ Fin d → ℝ | lpObjective hA₁ hA₂ x ≤ RHS} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, lpObjective_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib] at hx hy ⊢
    have hL : ∀ (c u : Fin d → ℝ) (t : ℝ),
        ∑ i : Fin d, c i * (t * u i) = t * ∑ i : Fin d, c i * u i := fun c u t ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hL, hL, hL, hL]
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      show (a + b) * RHS = RHS by rw [hab, one_mul]]
  have hP_le : ∀ x ∈ P_stagg, lpObjective hA₁ hA₂ x ≤ RHS := fun x hx ↦
    convexHull_min hzero_one_le hconv_le
      (int_alignmentPolyhedron_subset_convexHull_zeroOne d k (fun _ : Unit ↦ (ℓ₁, ℓ₂))
        (fun _ ↦ ⟨hℓ₁, hℓ₂⟩) (fun _ ↦ ((m + k : ℕ) : ℤ)) hx)
  have hchain := lpBound_le_of_alignedPolyhedron_subset V₁ V₂ hk hsub_align (fun _ hx ↦ hx.1)
  exact hchain.1.trans (hchain.2.1.trans
    (csSup_le (((alignedPolyhedron_nonempty V₁ V₂ hk).mono hsub_align).image _)
      fun _ ⟨x, hx, h⟩ ↦ h ▸ hP_le x hx))

/-- Staggered eigenvalue upper bound on `s_k(A₁ + A₂)` from a single slack alignment constraint
`⌈α_{(ℓ₁, ℓ₂)}^{(k)}⌉ < min(ℓ₁, k) + min(ℓ₂, k)` when the staggered index ranges
`k - m + ℓ₁ ≤ d` and `k - m + ℓ₂ ≤ d` hold. -/
theorem inequality_for_sk_based_on_ell {d k ℓ₁ ℓ₂ : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk1 : 1 ≤ k) (hk : k ≤ d) (h1₁ : 1 ≤ ℓ₁) (hℓ₁ : ℓ₁ ≤ d) (h1₂ : 1 ≤ ℓ₂) (hℓ₂ : ℓ₂ ≤ d)
    (hslack : ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ < ((min ℓ₁ k : ℕ) : ℤ) + ((min ℓ₂ k : ℕ) : ℤ))
    (hidx₁ : k - (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat + ℓ₁ ≤ d)
    (hidx₂ : k - (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat + ℓ₂ ≤ d) :
    let m := (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat
    opKyFanSum k (hA₁.add hA₂) ≤
      opKyFanSum m hA₁ + opKyFanSum m hA₂ +
        kyFanSum (k - m) (staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂) := by
  intro m₀
  have huncond := inequality_for_sk_based_on_ell_unconditional V₁ V₂ hk1 hk h1₁ hℓ₁ h1₂ hℓ₂ hslack
  obtain ⟨hk_lt, hceil_sub_nn⟩ := slackness_implies_lt_add_and_nonneg V₁ V₂ hk hℓ₁ hℓ₂ hslack
  have hceil_eq : ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ = ((m₀ + k : ℕ) : ℤ) := by
    dsimp only [m₀]; omega
  have hlo := nat_min_add_min_le_alignmentTermVal V₁ V₂ hk hℓ₁ hℓ₂
  rw [min_eq_left (le_of_lt hk_lt)] at hlo
  have hlo_ceil : ((min k (ℓ₁ + ℓ₂ - d) + k : ℕ) : ℝ) ≤ ((m₀ + k : ℕ) : ℝ) := by
    have hle_c : alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ ≤ ((m₀ + k : ℕ) : ℝ) := by
      have := Int.le_ceil (alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂)
      rw [hceil_eq, Int.cast_natCast] at this; exact this
    rw [Nat.cast_add]; linarith
  have hmin_le_m : min k (ℓ₁ + ℓ₂ - d) ≤ m₀ := by
    have : min k (ℓ₁ + ℓ₂ - d) + k ≤ m₀ + k := by exact_mod_cast hlo_ceil
    omega
  have hmk_lt_min : m₀ + k < min ℓ₁ k + min ℓ₂ k := by omega
  dsimp only [m₀] at huncond hmin_le_m hmk_lt_min ⊢
  revert hidx₁ hidx₂ huncond hmin_le_m hmk_lt_min
  generalize (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat = m
  intro hidx₁ hidx₂ huncond hmin_le_m hmk_lt_min
  let L₁ := min (k - m) (min (ℓ₁ - m) (d - ℓ₂)); let L₂ := min (k - m) (min (ℓ₂ - m) (d - ℓ₁))
  have hkm_le : k - m ≤ L₁ + L₂ := by dsimp only [L₁, L₂]; omega
  obtain ⟨S, hScard, hSsum⟩ := exists_card_eq_sum_eq_kyFanSum_fin hkm_le
    (validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂)
  let emb : Fin (L₁ + L₂) → Fin (2 * (k - m)) := fun u ↦
    if hu : (u : ℕ) < L₁ then ⟨(u : ℕ), by dsimp only [L₁] at hu; omega⟩
    else ⟨(k - m) + ((u : ℕ) - L₁), by dsimp only [L₁, L₂] at *; omega⟩
  have hemb_inj : Function.Injective emb := fun u₁ u₂ heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only [emb] at hv
    by_cases h1 : (u₁ : ℕ) < L₁ <;> by_cases h2 : (u₂ : ℕ) < L₁ <;>
      simp only [h1, h2, ↓reduceDIte] at hv
    · exact Fin.ext hv
    · exfalso; dsimp only [L₁] at h1; omega
    · exfalso; dsimp only [L₁] at h2; omega
    · exact Fin.ext (by omega)
  have hemb_eq : ∀ u : Fin (L₁ + L₂),
      validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂ u =
        staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂ (emb u) := fun u ↦ by
    by_cases hu : (u : ℕ) < L₁
    · have hu_km : (emb u : ℕ) < k - m := by
        simp only [emb, hu, ↓reduceDIte]; dsimp only [L₁] at hu; omega
      rw [staggeredVec_apply_lt _ _ _ _ _ _ _ _ _ (emb u) hu_km]
      simp only [validStaggeredVec, L₁, hu, ↓reduceDIte, emb]
    · have hu_ge : k - m ≤ (emb u : ℕ) := by simp only [emb, hu, ↓reduceDIte]; omega
      rw [staggeredVec_apply_ge _ _ _ _ _ _ _ _ _ (emb u) hu_ge]
      simp only [validStaggeredVec, L₁, hu, ↓reduceDIte, emb]
      congr 1
      · exact congrArg (sortedEigenvalues hA₁) (Fin.ext (by dsimp; omega))
      · exact congrArg (sortedEigenvalues hA₂) (Fin.ext (by dsimp; omega))
  have hky_le : kyFanSum (k - m) (validStaggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hℓ₁ hℓ₂) ≤
      kyFanSum (k - m) (staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂) := by
    rw [← hSsum, Finset.sum_congr rfl fun u _ ↦ hemb_eq u,
      ← Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    exact sum_le_kyFanSum_fin _ (by rw [Finset.card_image_of_injective _ hemb_inj, hScard])
  linarith

/-- Genuine-carrier counterexample on `Fin 4` showing that under the standing assumptions and
slackness hypothesis `⌈α_{(ℓ₁, ℓ₂)}^{(k)}⌉ < min(ℓ₁, k) + min(ℓ₂, k)`, the staggered index
`k - m + ℓ₂` can exceed `d`. -/
theorem exists_prop33_out_of_bounds :
    ∃ (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ) (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
      (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k ℓ₁ ℓ₂ : ℕ),
      1 ≤ k ∧ k ≤ 4 ∧ 1 ≤ ℓ₁ ∧ ℓ₁ ≤ 4 ∧ 1 ≤ ℓ₂ ∧ ℓ₂ ≤ 4 ∧
      ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ < ((min ℓ₁ k : ℕ) : ℤ) + ((min ℓ₂ k : ℕ) : ℤ) ∧
      4 < k - (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat + ℓ₂ := by
  let μ₁ : Fin 4 → ℝ := fun i ↦ (3 - (i : ℕ) : ℝ); let μ₂ : Fin 4 → ℝ := fun i ↦ (i : ℝ)
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.refl _
  let σ₂ : Equiv.Perm (Fin 4) :=
    { toFun := fun i ↦ ⟨3 - (i : ℕ), by omega⟩, invFun := fun i ↦ ⟨3 - (i : ℕ), by omega⟩,
      left_inv := fun i ↦ by ext; dsimp; omega, right_inv := fun i ↦ by ext; dsimp; omega }
  have h₁ : Antitone (μ₁ ∘ σ₁) := fun i j hij ↦ by
    simp only [Function.comp_apply, σ₁, Equiv.refl_apply, μ₁]
    have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij); linarith
  have h₂ : Antitone (μ₂ ∘ σ₂) := fun i j hij ↦ by
    simp only [Function.comp_apply, σ₂, Equiv.coe_fn_mk, μ₂]
    exact Nat.cast_le.mpr (by have := Fin.le_def.mp hij; omega)
  let hA₁ := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁
  let hA₂ := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂
  let V₁ := diagSpectralFlag μ₁ σ₁ h₁; let V₂ := diagSpectralFlag μ₂ σ₂ h₂
  have hΩ₁ : diagTopIdx σ₁ 2 = {0, 1} := by ext i; fin_cases i <;> simp [σ₁]
  have hΩ₂ : diagTopIdx σ₂ 3 = {1, 2, 3} := by ext i; fin_cases i <;> simp [σ₂]
  have hal : alignmentTermVal V₁ V₂ 3 2 3 = 4 := by
    rw [explicit_form_for_alignment_terms h₁ h₂ 3 2 3, hΩ₁, hΩ₂,
      show (({0, 1} : Finset (Fin 4)) ∩ {1, 2, 3}).card = 1 by decide,
      show (({0, 1} : Finset (Fin 4)) ∪ {1, 2, 3}).card = 4 by decide]
    norm_num
  have hceil : ⌈alignmentTermVal V₁ V₂ 3 2 3⌉ = 4 := by rw [hal]; norm_num
  refine ⟨_, _, hA₁, hA₂, V₁, V₂, 3, 2, 3, by omega, by omega, by omega, by omega,
    by omega, by omega, by rw [hceil]; decide, by rw [hceil]; decide⟩

private lemma antitone_step_hundred {d c : ℕ} :
    Antitone (fun i : Fin d ↦ if (i : ℕ) < c then (100 : ℝ) else 0) := fun i j hij ↦ by
  have hij' := Fin.le_def.mp hij; dsimp only; split_ifs <;> first | omega | norm_num

/-- Genuine-carrier counterexample on `Fin 9` showing that even when all hypotheses of
`inequality_for_sk_based_on_ell` and the index bounds `k - m + ℓ₁ ≤ d` and `k - m + ℓ₂ ≤ d` hold,
the optimal value of the single-constraint linear program (`700`) can be strictly less than
`s_m(A₁) + s_m(A₂) + s_{k - m}(μ)` (`800`). -/
theorem exists_prop33_lp_strict_lt :
    ∃ (A₁ A₂ : Matrix (Fin 9) (Fin 9) ℂ) (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
      (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (k ℓ₁ ℓ₂ : ℕ) (hk : k ≤ 9)
      (hidx₁ : k - (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat + ℓ₁ ≤ 9)
      (hidx₂ : k - (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat + ℓ₂ ≤ 9),
      1 ≤ k ∧ 1 ≤ ℓ₁ ∧ ℓ₁ ≤ 9 ∧ 1 ≤ ℓ₂ ∧ ℓ₂ ≤ 9 ∧
      ⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ < ((min ℓ₁ k : ℕ) : ℤ) + ((min ℓ₂ k : ℕ) : ℤ) ∧
      let m := (⌈alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂⌉ - (k : ℤ)).toNat
      let P_stagg := {x ∈ basicPolyhedron 9 k |
        (∑ i : Fin 9, prefixInd ℓ₁ i * x (Sum.inl i)) +
          (∑ j : Fin 9, prefixInd ℓ₂ j * x (Sum.inr j)) ≤ ((m + k : ℕ) : ℝ)}
      sSup (lpObjective hA₁ hA₂ '' P_stagg) = 700 ∧
      opKyFanSum m hA₁ + opKyFanSum m hA₂ +
        kyFanSum (k - m) (staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂) = 800 ∧
      sSup (lpObjective hA₁ hA₂ '' P_stagg) <
        opKyFanSum m hA₁ + opKyFanSum m hA₂ +
          kyFanSum (k - m) (staggeredVec hA₁ hA₂ m k ℓ₁ ℓ₂ hk hidx₁ hidx₂) := by
  let μ₁ : Fin 9 → ℝ := fun i ↦ if (i : ℕ) < 4 then 100 else 0
  let μ₂ : Fin 9 → ℝ := fun i ↦ if (i : ℕ) < 3 then 100 else 0
  let σ₁ : Equiv.Perm (Fin 9) := Equiv.swap 1 3; let σ₂ : Equiv.Perm (Fin 9) := Equiv.swap 3 5
  have hcomp₁ : μ₁ ∘ σ₁ = μ₁ := by ext i; fin_cases i <;> simp [μ₁, σ₁, Equiv.swap_apply_def]
  have hcomp₂ : μ₂ ∘ σ₂ = μ₂ := by ext i; fin_cases i <;> simp [μ₂, σ₂, Equiv.swap_apply_def]
  have h₁ : Antitone (μ₁ ∘ σ₁) := hcomp₁.symm ▸ antitone_step_hundred
  have h₂ : Antitone (μ₂ ∘ σ₂) := hcomp₂.symm ▸ antitone_step_hundred
  let hA₁ := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁
  let hA₂ := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂
  let V₁ := diagSpectralFlag μ₁ σ₁ h₁; let V₂ := diagSpectralFlag μ₂ σ₂ h₂
  have hse₁ : sortedEigenvalues hA₁ = μ₁ :=
    (sortedEigenvalues_diagonal_of_antitone h₁).trans hcomp₁
  have hse₂ : sortedEigenvalues hA₂ = μ₂ :=
    (sortedEigenvalues_diagonal_of_antitone h₂).trans hcomp₂
  have hΩ₁ : diagTopIdx σ₁ 2 = {0, 3} := by ext i; fin_cases i <;> simp [σ₁, Equiv.swap_apply_def]
  have hΩ₂ : diagTopIdx σ₂ 5 = {0, 1, 2, 4, 5} := by
    ext i; fin_cases i <;> simp [σ₂, Equiv.swap_apply_def]
  have hal : alignmentTermVal V₁ V₂ 5 2 5 = 6 := by
    rw [explicit_form_for_alignment_terms h₁ h₂ 5 2 5, hΩ₁, hΩ₂,
      show (({0, 3} : Finset (Fin 9)) ∩ {0, 1, 2, 4, 5}).card = 1 by decide,
      show (({0, 3} : Finset (Fin 9)) ∪ {0, 1, 2, 4, 5}).card = 6 by decide]
    norm_num
  have hceil : ⌈alignmentTermVal V₁ V₂ 5 2 5⌉ = 6 := by rw [hal]; norm_num
  have hm_eq : (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat = 1 := by rw [hceil]; decide
  have hk9 : 5 ≤ 9 := by omega
  have hidx₁ : 5 - (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat + 2 ≤ 9 := by rw [hm_eq]; omega
  have hidx₂ : 5 - (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat + 5 ≤ 9 := by rw [hm_eq]
  refine ⟨_, _, hA₁, hA₂, V₁, V₂, 5, 2, 5, hk9, hidx₁, hidx₂,
    by omega, by omega, by omega, by omega, by omega, by rw [hceil]; decide, ?_⟩
  dsimp only
  let P_stagg : Set (Fin 9 ⊕ Fin 9 → ℝ) := {x ∈ basicPolyhedron 9 5 |
    (∑ i : Fin 9, prefixInd 2 i * x (Sum.inl i)) +
      (∑ j : Fin 9, prefixInd 5 j * x (Sum.inr j)) ≤
      (((⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat + 5 : ℕ) : ℝ)}
  have hsub_align : alignedPolyhedron V₁ V₂ 5 ⊆ P_stagg := fun x hx ↦ by
    rw [mem_alignedPolyhedron_iff] at hx
    exact ⟨hx.1, (hx.2 2 5 (by omega) (by omega) (by omega) (by omega)).trans
      (by rw [hm_eq, hal]; norm_num)⟩
  have hop5_1 : opKyFanSum 5 hA₁ = 400 := by
    rw [opKyFanSum_eq_sum_fin hk9 hA₁, hse₁]; norm_num [Fin.sum_univ_five, μ₁]
  have hop5_2 : opKyFanSum 5 hA₂ = 300 := by
    rw [opKyFanSum_eq_sum_fin hk9 hA₂, hse₂]; norm_num [Fin.sum_univ_five, μ₂]
  have hsup_le : sSup (lpObjective hA₁ hA₂ '' P_stagg) ≤ 700 := by
    have hle := (lpBound_le_of_alignedPolyhedron_subset V₁ V₂ hk9 hsub_align (fun _ hx ↦ hx.1)).2.2
    linarith [hop5_1, hop5_2]
  let S₁ : Finset (Fin 9) := {0, 1, 2, 3, 4}; let S₂ : Finset (Fin 9) := {0, 1, 2, 3, 5}
  let x₀ : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (setInd S₁) (setInd S₂)
  have hx₀_mem : x₀ ∈ P_stagg := by
    refine ⟨mem_basicPolyhedron_iff.mpr ⟨fun z ↦ ?_, ?_, ?_⟩, ?_⟩
    · cases z <;> simp only [x₀, Sum.elim_inl, Sum.elim_inr, setInd_apply] <;>
        split_ifs <;> norm_num
    · rw [Finset.sum_fin_eq_sum_range]; simp only [x₀, Sum.elim_inl, setInd_apply,
        Finset.sum_range_succ, Finset.sum_range_zero, S₁]; norm_num
    · rw [Finset.sum_fin_eq_sum_range]; simp only [x₀, Sum.elim_inr, setInd_apply,
        Finset.sum_range_succ, Finset.sum_range_zero, S₂]; norm_num
    · rw [hm_eq, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
      simp only [x₀, Sum.elim_inl, Sum.elim_inr, prefixInd_apply, setInd_apply,
        Finset.sum_range_succ, Finset.sum_range_zero, S₁, S₂]; norm_num
  have hx₀_obj : lpObjective hA₁ hA₂ x₀ = 700 := by
    rw [lpObjective_apply, hse₁, hse₂, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
    simp only [x₀, Sum.elim_inl, Sum.elim_inr, setInd_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, S₁, S₂, μ₁, μ₂]; norm_num
  have hsup_eq : sSup (lpObjective hA₁ hA₂ '' P_stagg) = 700 := le_antisymm hsup_le <|
    hx₀_obj ▸ le_csSup (bddAbove_lpObjective_image_of_subset hA₁ hA₂ (fun _ hx ↦ hx.1))
      ⟨x₀, hx₀_mem, rfl⟩
  have hrhs_eq :
      opKyFanSum (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat hA₁ +
        opKyFanSum (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat hA₂ +
        kyFanSum (5 - (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat)
          (staggeredVec hA₁ hA₂ (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat
            5 2 5 hk9 hidx₁ hidx₂) = 800 := by
    have hidx₁' : 5 - 1 + 2 ≤ 9 := by omega
    have hidx₂' : 5 - 1 + 5 ≤ 9 := by omega
    have hcongr :
        kyFanSum (5 - (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat)
          (staggeredVec hA₁ hA₂ (⌈alignmentTermVal V₁ V₂ 5 2 5⌉ - (5 : ℤ)).toNat
            5 2 5 hk9 hidx₁ hidx₂) =
        kyFanSum 4 (staggeredVec hA₁ hA₂ 1 5 2 5 hk9 hidx₁' hidx₂') := by
      revert hidx₁ hidx₂; rw [hm_eq]; intro _ _; rfl
    rw [hcongr, hm_eq]
    have hop1_1 : opKyFanSum 1 hA₁ = 100 := by
      rw [opKyFanSum_eq_sum_fin (by omega) hA₁, hse₁]; norm_num [μ₁]
    have hop1_2 : opKyFanSum 1 hA₂ = 100 := by
      rw [opKyFanSum_eq_sum_fin (by omega) hA₂, hse₂]; norm_num [μ₂]
    let π : Equiv.Perm (Fin 8) := Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 3 5
    let v_sorted : Fin 8 → ℝ :=
      fun r ↦ if (r : ℕ) < 2 then 200 else if (r : ℕ) < 5 then 100 else 0
    have hv_anti : Antitone v_sorted := fun a b hab ↦ by
      have hab' := Fin.le_def.mp hab; dsimp only [v_sorted]; split_ifs <;> first | omega | norm_num
    have hstagg_perm : (staggeredVec hA₁ hA₂ 1 5 2 5 hk9 hidx₁' hidx₂') ∘ π = v_sorted := by
      ext r; simp only [Function.comp_apply, staggeredVec_def, hse₁, hse₂]
      fin_cases r <;> simp [π, Equiv.swap_apply_def, v_sorted, μ₁, μ₂] <;> norm_num
    have hky4 : kyFanSum 4 (staggeredVec hA₁ hA₂ 1 5 2 5 hk9 hidx₁' hidx₂') = 600 := by
      rw [← kyFanSum_comp_perm 4 _ π, hstagg_perm, kyFanSum_eq_sum_fin (by omega),
        TauCeti.decSort_eq_self_of_antitone hv_anti]
      norm_num [Fin.sum_univ_four, v_sorted]
    linarith [hop1_1, hop1_2, hky4]
  refine ⟨hsup_eq, hrhs_eq, ?_⟩
  change sSup (lpObjective hA₁ hA₂ '' P_stagg) < _
  rw [hsup_eq]; have hlt : (700 : ℝ) < 800 := by norm_num
  simpa only [Nat.cast_ofNat, ← hrhs_eq] using hlt

end AlignmentTermBounds

end Papers.arxiv_2410_18254
