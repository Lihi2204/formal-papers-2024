module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Hoang Trinh, Nhat-Minh Le-Phan,
   Hyo-Sung Ahn, "The networked input-output economic problem", arXiv:2412.13564 (v2),
   https://arxiv.org/abs/2412.13564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Column-Stochastic Perron–Frobenius Theory and Rooted Digraph Limits

Formalizes Section I-A of Minh Hoang Trinh, Nhat-Minh Le-Phan, and Hyo-Sung Ahn,
*The networked input-output economic problem* (`arXiv:2412.13564v2`):

1. **Column-stochastic and sub-column-stochastic matrices**: `IsColSubstochastic`,
   `IsStrictlyColSubstochastic`, transposition duality with `Matrix.IsRowSubstochastic` and
   `Matrix.rowStochastic`, and finite power-sum irreducibility.
2. **Perron–Frobenius theorem for column-stochastic matrices**: spectral radius `1`, simple unit
   eigenvalue (algebraic multiplicity `1` in `charpoly` and 1-dimensional left/right unit
   eigenspaces), unique strictly positive normalized right eigenvector `γ`
   (`A *ᵥ γ = γ`, `∑ i, γ i = 1`), and primitive power convergence `A ^ k → vecMulVec γ 1` with
   strictly sub-unit modulus for all eigenvalues `μ ≠ 1`.
3. **In-roots, out-roots, aperiodicity, and reducible column-stochastic limits**: `IsInRoot`,
   `IsOutRoot`, `inRoots`, `outRoots`, `IsAperiodic`, and power convergence
   `W ^ k → vecMulVec γ 1` for column-stochastic matrices whose support digraph possesses an
   in-root with strongly connected, aperiodic in-root induced subgraph (together with the dual
   row-stochastic out-root limit `W ^ k → vecMulVec 1 γ`).

## Main declarations

* `Papers.arxiv_2412_13564.IsColSubstochastic`,
  `Papers.arxiv_2412_13564.IsStrictlyColSubstochastic`
* `Papers.arxiv_2412_13564.perronFrobenius_irreducible`,
  `Papers.arxiv_2412_13564.perronFrobenius_colStochastic_irreducible`,
  `Papers.arxiv_2412_13564.perronFrobenius_colStochastic_primitive`
* `Papers.arxiv_2412_13564.IsInRoot`, `Papers.arxiv_2412_13564.IsOutRoot`,
  `Papers.arxiv_2412_13564.inRoots`, `Papers.arxiv_2412_13564.outRoots`,
  `Papers.arxiv_2412_13564.IsAperiodic`
* `Papers.arxiv_2412_13564.tendsto_pow_rowStochastic_inRoot`,
  `Papers.arxiv_2412_13564.tendsto_pow_colStochastic_outRoot`

## Source correspondence

* `draft.tex` (`arXiv:2412.13564v2`):
  * Section I-A, Lemma 1 (`lem:c15_Perron-Frobenius`):
    `IsColSubstochastic`, `IsStrictlyColSubstochastic`, `perronFrobenius_irreducible`,
    `perronFrobenius_colStochastic_irreducible`, `perronFrobenius_colStochastic_primitive`,
    `IsInRoot`, `IsOutRoot`, `inRoots`, `outRoots`, `IsAperiodic`,
    `tendsto_pow_rowStochastic_inRoot`, `tendsto_pow_colStochastic_outRoot`.
-/

public section

namespace Papers.arxiv_2412_13564

open Filter Matrix
open scoped Topology

/-! ### 1. Column-stochastic and sub-column-stochastic matrices -/

section ColSubstochastic

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **column-substochastic** if all entries are
nonnegative and every column sum is at most `1`. -/
@[nolint defsWithUnderscore]
def IsColSubstochastic (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j ≤ 1

/-- Unapplied propositional unfolding of `IsColSubstochastic`. -/
theorem isColSubstochastic_def (A : Matrix ι ι ℝ) :
    IsColSubstochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j ≤ 1 := Iff.rfl

/-- `A` is column-substochastic iff `A ≥ 0` and all column sums are at most `1`. -/
@[simp, grind =]
theorem isColSubstochastic_iff {A : Matrix ι ι ℝ} :
    IsColSubstochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j ≤ 1 := Iff.rfl

/-- `A` is column-substochastic if and only if `Aᵀ` is row-substochastic. -/
@[simp]
theorem transpose_isRowSubstochastic_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsRowSubstochastic ↔ IsColSubstochastic A := by
  simp only [Matrix.isRowSubstochastic_iff, isColSubstochastic_iff, transpose_apply,
    and_congr_left_iff]
  exact fun _ ↦ forall_comm

/-- Every column-stochastic matrix is column-substochastic. -/
theorem IsColSubstochastic.of_mem_colStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ colStochastic ℝ ι) : IsColSubstochastic A :=
  ⟨fun _ _ ↦ nonneg_of_mem_colStochastic hA, fun j ↦ (sum_col_of_mem_colStochastic hA j).le⟩

/-- A real square matrix `A : Matrix ι ι ℝ` is **strictly column-substochastic** if it is
column-substochastic and at least one column sum is strictly less than `1`. -/
@[nolint defsWithUnderscore]
def IsStrictlyColSubstochastic (A : Matrix ι ι ℝ) : Prop :=
  IsColSubstochastic A ∧ ∃ j, ∑ i, A i j < 1

/-- Unapplied propositional unfolding of `IsStrictlyColSubstochastic`. -/
theorem isStrictlyColSubstochastic_def (A : Matrix ι ι ℝ) :
    IsStrictlyColSubstochastic A ↔ IsColSubstochastic A ∧ ∃ j, ∑ i, A i j < 1 := Iff.rfl

/-- `A` is strictly column-substochastic iff it is column-substochastic with a column sum `< 1`. -/
@[simp, grind =]
theorem isStrictlyColSubstochastic_iff {A : Matrix ι ι ℝ} :
    IsStrictlyColSubstochastic A ↔ IsColSubstochastic A ∧ ∃ j, ∑ i, A i j < 1 := Iff.rfl

/-- `A` is strictly column-substochastic if and only if `Aᵀ` is strictly row-substochastic. -/
@[simp]
theorem transpose_isStrictlyRowSubstochastic_iff {A : Matrix ι ι ℝ} :
    Aᵀ.IsStrictlyRowSubstochastic ↔ IsStrictlyColSubstochastic A := by
  simp [Matrix.isStrictlyRowSubstochastic_iff, isStrictlyColSubstochastic_iff]

/-- Shortest-walk bound on a finite digraph: if `i` reaches `j` in `D` (`Fintype V`), there is a
walk of length strictly less than `Fintype.card V`. -/
private lemma exists_walk_length_lt_card {V : Type*} [Fintype V] {D : Digraph V} {i j : V}
    (h : Relation.ReflTransGen D.Adj i j) :
    ∃ k < Fintype.card V, ∀ (A : Matrix V V ℝ) [DecidableEq V],
      (∀ u v, 0 ≤ A u v) → (∀ u v, D.Adj u v → 0 < A u v) → 0 < (A ^ k) i j := by
  classical
  have hmin : ∃ k : ℕ, ∀ (A : Matrix V V ℝ) [DecidableEq V],
      (∀ u v, 0 ≤ A u v) → (∀ u v, D.Adj u v → 0 < A u v) → 0 < (A ^ k) i j := by
    induction h with
    | refl => exact ⟨0, fun A _ _ _ ↦ by simp⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, fun A _ hAnn hApos ↦ ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (pow_apply_nonneg hAnn k i m) (hAnn m _))
        ⟨_, Finset.mem_univ _, mul_pos (hk A hAnn hApos) (hApos _ _ hbc)⟩
  let P : ℕ → Prop := fun k ↦ ∀ (A : Matrix V V ℝ) [DecidableEq V],
    (∀ u v, 0 ≤ A u v) → (∀ u v, D.Adj u v → 0 < A u v) → 0 < (A ^ k) i j
  let k₀ := Nat.find hmin
  have hk₀ : P k₀ := Nat.find_spec hmin
  refine ⟨k₀, ?_, hk₀⟩
  by_contra hge; push Not at hge
  let B : Matrix V V ℝ := fun u v ↦ if D.Adj u v then 1 else 0
  have hBnn : ∀ u v, 0 ≤ B u v := fun u v ↦ by dsimp [B]; split_ifs <;> norm_num
  have hBpos : ∀ u v, D.Adj u v → 0 < B u v := fun u v huv ↦ by simp [B, huv]
  have hBk₀ : 0 < (B ^ k₀) i j := hk₀ B hBnn hBpos
  have hwalk : ∀ m (u v : V), 0 < (B ^ m) u v →
      ∃ f : Fin (m + 1) → V, f 0 = u ∧ f (Fin.last m) = v ∧
        ∀ t : Fin m, D.Adj (f t.castSucc) (f t.succ) := by
    intro m
    induction m with
    | zero =>
      intro u v huv
      by_cases heq : u = v
      · subst heq; exact ⟨fun _ ↦ u, rfl, rfl, fun t ↦ Fin.elim0 t⟩
      · simp [heq] at huv
    | succ m ih =>
      intro u v huv
      rw [pow_succ, Matrix.mul_apply] at huv
      obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦
        mul_nonneg (pow_apply_nonneg hBnn m u x) (hBnn x v)).mp huv
      have h1 : 0 < (B ^ m) u w := lt_of_le_of_ne (pow_apply_nonneg hBnn m u w)
        fun h0 ↦ by simp [← h0] at hw
      have h2 : 0 < B w v := lt_of_le_of_ne (hBnn w v) fun h0 ↦ by simp [← h0] at hw
      have hwv : D.Adj w v := by by_contra hna; simp [B, hna] at h2
      obtain ⟨f, hf0, hflast, hfadj⟩ := ih u w h1
      refine ⟨Fin.snoc f v, by simp [hf0], by simp, fun t ↦ ?_⟩
      refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · simp [Fin.snoc_castSucc, hflast, hwv]
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hfadj s
  obtain ⟨f, hf0, hflast, hfadj⟩ := hwalk k₀ i j hBk₀
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨a, b, hfab, hab_ne⟩ := hnotinj
  have hcut : ∀ {p q : Fin (k₀ + 1)}, f p = f q → p < q →
      ∃ k < k₀, ∀ (A : Matrix V V ℝ) [DecidableEq V],
        (∀ u v, 0 ≤ A u v) → (∀ u v, D.Adj u v → 0 < A u v) → 0 < (A ^ k) i j := by
    intro p q hfpq hpq
    let d := (q : ℕ) - (p : ℕ)
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ k₀ := by omega
    refine ⟨k₀ - d, by omega, fun A _ hAnn hApos ↦ ?_⟩
    have hseg : ∀ (r : ℕ) (u v : Fin (k₀ + 1)), u ≤ v → (v : ℕ) - (u : ℕ) = r →
        0 < (A ^ r) (f u) (f v) := by
      intro r
      induction r with
      | zero =>
        intro u v huv hsub
        have huv_eq : u = v := Fin.ext (by omega)
        subst huv_eq; simp
      | succ r ihr =>
        intro u v huv hsub
        have hv_val : (v : ℕ) = (u : ℕ) + r + 1 := by omega
        have hv_lt : (u : ℕ) + r + 1 < k₀ + 1 := hv_val ▸ v.2
        let v' : Fin (k₀ + 1) := ⟨(u : ℕ) + r, by omega⟩
        have hv'_le : u ≤ v' := Nat.le_add_right _ _
        have hv'_sub : (v' : ℕ) - (u : ℕ) = r := by dsimp [v']; omega
        have hv_eq : v = ⟨(v' : ℕ) + 1, hv_lt⟩ := Fin.ext hv_val
        have hadj : D.Adj (f v') (f v) := by
          rw [hv_eq]
          exact hfadj ⟨(v' : ℕ), by dsimp [v']; omega⟩
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos'
          (fun m _ ↦ mul_nonneg (pow_apply_nonneg hAnn r (f u) m) (hAnn m (f v)))
          ⟨f v', Finset.mem_univ _, mul_pos (ihr u v' hv'_le hv'_sub) (hApos _ _ hadj)⟩
    have h1 := hseg (p : ℕ) 0 p (Fin.zero_le p) (by simp)
    have h2 := hseg (k₀ - (q : ℕ)) q (Fin.last k₀) (Fin.le_last q) (by simp)
    simp only [hf0, hflast, hfpq] at h1 h2
    have hsum_eq : (p : ℕ) + (k₀ - (q : ℕ)) = k₀ - d := by omega
    rw [← hsum_eq, pow_add, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun m _ ↦ mul_nonneg (pow_apply_nonneg hAnn (p : ℕ) i m)
        (pow_apply_nonneg hAnn (k₀ - (q : ℕ)) m j))
      ⟨f q, Finset.mem_univ _, mul_pos h1 h2⟩
  rcases lt_trichotomy a b with hlt | heq | hgt
  · obtain ⟨k, hlt_k, hk⟩ := hcut hfab hlt
    exact Nat.find_min hmin hlt_k hk
  · exact hab_ne heq
  · obtain ⟨k, hlt_k, hk⟩ := hcut hfab.symm hgt
    exact Nat.find_min hmin hlt_k hk

/-- On a nontrivial finite index type (`N ≥ 2`), irreducibility of a nonnegative matrix `A` is
equivalent to strict entrywise positivity of `∑ k ∈ Finset.range (Fintype.card ι), A ^ k`. -/
theorem isIrreducible_iff_sum_range_card_pos [Nontrivial ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, 0 < ∑ k ∈ Finset.range (Fintype.card ι), (A ^ k) i j := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hA]
  refine ⟨fun hsc i j ↦ ?_, fun hsum i j ↦ ?_⟩
  · obtain ⟨k, hk_lt, hk_pos⟩ := exists_walk_length_lt_card (hsc i j)
    exact Finset.sum_pos' (fun m _ ↦ pow_apply_nonneg hA m i j)
      ⟨k, Finset.mem_range.mpr hk_lt, hk_pos A hA fun _ _ huv ↦ huv⟩
  · by_cases hij : i = j
    · subst hij; exact .refl
    · obtain ⟨k, _, hk_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun m _ ↦
        pow_apply_nonneg hA m i j).mp (hsum i j)
      exact (Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos hA i j).mpr ⟨k, hk_pos⟩

end ColSubstochastic

/-! ### 2. Perron–Frobenius theorem for column-stochastic matrices (Lemma 1(i)–(ii)) -/

section PerronFrobeniusColStochastic

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Lemma 1 (i) (`lem:c15_Perron-Frobenius`)**: for any nonnegative irreducible matrix
`W : Matrix ι ι ℝ` on a nonempty finite index type (`Nontrivial ι` iff `W.supportDigraph` is
strongly connected):
1. `r := Matrix.perronRoot W > 0` is a simple root of `W.charpoly`, and every complex eigenvalue
   `μ` satisfies `‖μ‖ ≤ r`;
2. `W` admits strictly positive left and right `r`-eigenvectors `p` and `γ`, each unique up to a
   scalar multiple. -/
theorem perronFrobenius_irreducible {W : Matrix ι ι ℝ} (hirr : W.IsIrreducible) :
    0 < Matrix.perronRoot W ∧
      W.charpoly.rootMultiplicity (Matrix.perronRoot W) = 1 ∧
      (∀ μ ∈ spectrum ℂ (W.map Complex.ofReal), ‖μ‖ ≤ Matrix.perronRoot W) ∧
      (∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ p ᵥ* W = Matrix.perronRoot W • p ∧
        ∀ p' : ι → ℝ, p' ᵥ* W = Matrix.perronRoot W • p' → ∃ c : ℝ, p' = c • p) ∧
      (∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ W *ᵥ γ = Matrix.perronRoot W • γ ∧
        ∀ γ' : ι → ℝ, W *ᵥ γ' = Matrix.perronRoot W • γ' → ∃ c : ℝ, γ' = c • γ) := by
  obtain ⟨r, hr_pos, hr_eq, v, w, hv_pos, hw_pos, hWv, hWw, _⟩ :=
    hirr.exists_normalized_perron_eigenvectors
  subst hr_eq
  have hmult : W.charpoly.rootMultiplicity (Matrix.perronRoot W) = 1 :=
    hirr.rootMultiplicity_charpoly_eq_one hv_pos hWv
  have hspec : ∀ μ ∈ spectrum ℂ (W.map Complex.ofReal), ‖μ‖ ≤ Matrix.perronRoot W := by
    intro μ hμ
    have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (W.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le μ hμ le_rfl
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot W,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg W)).mp hle
  have hleft : w ᵥ* W = Matrix.perronRoot W • w := by
    rw [← Matrix.mulVec_transpose]; exact hWw
  refine ⟨hr_pos, hmult, hspec,
    ⟨w, hw_pos, hleft, fun p' hp' ↦ ?_⟩,
    ⟨v, hv_pos, hWv, fun γ' hγ' ↦ ?_⟩⟩
  · have hp'T : Wᵀ *ᵥ p' = Matrix.perronRoot W • p' := by
      rw [Matrix.mulVec_transpose]; exact hp'
    exact hirr.transpose.exists_eq_smul_of_mulVec_eq_smul hw_pos hWw hp'T
  · exact hirr.exists_eq_smul_of_mulVec_eq_smul hv_pos hWv hγ'

/-- **Lemma 1 (i)–(ii) (`lem:c15_Perron-Frobenius`)**: for an irreducible column-stochastic
matrix `A : Matrix ι ι ℝ` on a nonempty finite index type:
1. `1` is a simple root of `A.charpoly`, and every complex eigenvalue `μ` satisfies `‖μ‖ ≤ 1`;
2. `1` is the unique normalized left `1`-eigenvector (`1 ᵥ* A = 1`), and there exists a unique
   normalized right `1`-eigenvector `γ` (`A *ᵥ γ = γ`, `∑ i, γ i = 1`), which is strictly positive,
   with every right `1`-eigenvector being a scalar multiple of `γ`. -/
theorem perronFrobenius_colStochastic_irreducible {A : Matrix ι ι ℝ}
    (hsto : A ∈ colStochastic ℝ ι) (hirr : A.IsIrreducible) :
    A.charpoly.rootMultiplicity 1 = 1 ∧
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ ≤ 1) ∧
      1 ᵥ* A = 1 ∧
      (∀ w : ι → ℝ, w ᵥ* A = w → ∃ c : ℝ, w = c • (1 : ι → ℝ)) ∧
      ∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ (∑ i, γ i = 1) ∧ A *ᵥ γ = γ ∧
        (∀ γ' : ι → ℝ, (∑ i, γ' i = 1) → A *ᵥ γ' = γ' → γ' = γ) ∧
        (∀ v : ι → ℝ, A *ᵥ v = v → ∃ c : ℝ, v = c • γ) := by
  have hT_row : Aᵀ ∈ rowStochastic ℝ ι :=
    transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hsto
  have hT_irr : Aᵀ.IsIrreducible := hirr.transpose
  have hT_one : Aᵀ *ᵥ (1 : ι → ℝ) = (1 : ℝ) • (1 : ι → ℝ) := by
    rw [one_smul]; exact one_vecMul_of_mem_rowStochastic hT_row
  have hT_root : Matrix.perronRoot Aᵀ = 1 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hT_irr zero_le_one (fun _ ↦ zero_lt_one) hT_one
  have hA_root : Matrix.perronRoot A = 1 := by
    rw [← Matrix.perronRoot_transpose, hT_root]
  have hmult : A.charpoly.rootMultiplicity 1 = 1 := by
    rw [← Matrix.charpoly_transpose]
    exact hT_irr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hT_one
  have hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ ≤ 1 := by
    intro μ hμ
    have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le μ hμ le_rfl
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A, hA_root,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  have hleft_uniq : ∀ w : ι → ℝ, w ᵥ* A = w → ∃ c : ℝ, w = c • (1 : ι → ℝ) := by
    intro w hw
    have hwT : Aᵀ *ᵥ w = (1 : ℝ) • w := by rw [Matrix.mulVec_transpose, one_smul]; exact hw
    exact hT_irr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one) hT_one hwT
  obtain ⟨γ, ⟨hγ_pos, hγ_sum, hγT⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hT_row hT_irr
  have hAγ : A *ᵥ γ = γ := by
    rw [← Matrix.transpose_transpose A, Matrix.mulVec_transpose]; exact hγT
  have hscale : ∀ v : ι → ℝ, A *ᵥ v = v → ∃ c : ℝ, v = c • γ := fun v hv ↦
    hirr.exists_eq_smul_of_mulVec_eq_smul hγ_pos (by rwa [one_smul]) (by rwa [one_smul])
  refine ⟨hmult, hspec, one_vecMul_of_mem_colStochastic hsto, hleft_uniq,
    γ, hγ_pos, hγ_sum, hAγ, fun γ' hγ'_sum hγ'A ↦ ?_, hscale⟩
  obtain ⟨c, hc⟩ := hscale γ' hγ'A
  have hc1 : c = 1 := by
    have hs := congrArg (Finset.sum Finset.univ) hc
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hγ'_sum, hγ_sum, mul_one] at hs
    exact hs.symm
  rw [hc, hc1, one_smul]

/-- **Lemma 1 (ii) (`lem:c15_Perron-Frobenius`)**: if in addition `A` is primitive, then
every complex eigenvalue `μ ≠ 1` satisfies `‖μ‖ < 1`, and `A ^ k → vecMulVec γ 1` as `k → ∞`,
where `γ` is the unique normalized right `1`-eigenvector of `A`. -/
theorem perronFrobenius_colStochastic_primitive {A : Matrix ι ι ℝ}
    (hsto : A ∈ colStochastic ℝ ι) (hprim : A.IsPrimitive) :
    (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1) ∧
      ∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ (∑ i, γ i = 1) ∧ A *ᵥ γ = γ ∧
        (∀ γ' : ι → ℝ, (∑ i, γ' i = 1) → A *ᵥ γ' = γ' → γ' = γ) ∧
        Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 (Matrix.vecMulVec γ 1)) := by
  have hT_row : Aᵀ ∈ rowStochastic ℝ ι :=
    transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hsto
  have hT_prim : Aᵀ.IsPrimitive := hprim.transpose
  have hT_irr : Aᵀ.IsIrreducible := hT_prim.isIrreducible
  have hT_per : Matrix.matrixPeriod Aᵀ = 1 :=
    (Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hT_prim).2
  obtain ⟨_, _, _, _, γ, hγ_pos, hγ_sum, hAγ, hγ_uniq, _⟩ :=
    perronFrobenius_colStochastic_irreducible hsto hprim.isIrreducible
  have hγT : γ ᵥ* Aᵀ = γ := by
    calc γ ᵥ* Aᵀ = Aᵀᵀ *ᵥ γ := (Matrix.mulVec_transpose Aᵀ γ).symm
      _ = A *ᵥ γ := by rw [Matrix.transpose_transpose]
      _ = γ := hAγ
  have hlimT : Tendsto (fun k : ℕ ↦ Aᵀ ^ k) atTop (𝓝 (Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) γ)) :=
    Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
      hT_row hT_irr hT_per hγ_pos hγ_sum hγT
  have hlim : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 (Matrix.vecMulVec γ 1)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hsub := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlimT j)) i
    simp only [← transpose_pow, transpose_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      one_mul, mul_one] at hsub ⊢
    exact hsub
  refine ⟨fun μ hμ hμ1 ↦ ?_, γ, hγ_pos, hγ_sum, hAγ, hγ_uniq, hlim⟩
  simpa using hprim.norm_lt_of_mem_spectrum hγ_pos (by rwa [one_smul]) hμ (by simpa using hμ1)

end PerronFrobeniusColStochastic

/-! ### 3. In-roots, out-roots, aperiodicity, and reducible stochastic limits (Lemma 1(iii)) -/

section RootedDigraphLimits

/-- Vertex `r` is an **in-root** of digraph `D` if every vertex `v` reaches `r` by a directed
walk in `D`. -/
@[nolint defsWithUnderscore]
def IsInRoot {V : Type*} (D : Digraph V) (r : V) : Prop :=
  ∀ v : V, Relation.ReflTransGen D.Adj v r

/-- Unapplied propositional unfolding of `IsInRoot`. -/
theorem isInRoot_def {V : Type*} (D : Digraph V) (r : V) :
    IsInRoot D r ↔ ∀ v : V, Relation.ReflTransGen D.Adj v r := Iff.rfl

/-- Vertex `r` is an **out-root** of digraph `D` if `r` reaches every vertex `v` by a directed
walk in `D`. -/
@[nolint defsWithUnderscore]
def IsOutRoot {V : Type*} (D : Digraph V) (r : V) : Prop :=
  ∀ v : V, Relation.ReflTransGen D.Adj r v

/-- Unapplied propositional unfolding of `IsOutRoot`. -/
theorem isOutRoot_def {V : Type*} (D : Digraph V) (r : V) :
    IsOutRoot D r ↔ ∀ v : V, Relation.ReflTransGen D.Adj r v := Iff.rfl

/-- The set of all in-roots of digraph `D`. -/
@[nolint defsWithUnderscore]
def inRoots {V : Type*} (D : Digraph V) : Set V :=
  {r : V | IsInRoot D r}

/-- The set of all out-roots of digraph `D`. -/
@[nolint defsWithUnderscore]
def outRoots {V : Type*} (D : Digraph V) : Set V :=
  {r : V | IsOutRoot D r}

/-- Membership in `inRoots D` iff every vertex reaches `r` by a directed walk. -/
@[simp, grind =]
theorem mem_inRoots_iff {V : Type*} {D : Digraph V} {r : V} :
    r ∈ inRoots D ↔ ∀ v : V, Relation.ReflTransGen D.Adj v r := Iff.rfl

/-- Membership in `outRoots D` iff `r` reaches every vertex by a directed walk. -/
@[simp, grind =]
theorem mem_outRoots_iff {V : Type*} {D : Digraph V} {r : V} :
    r ∈ outRoots D ↔ ∀ v : V, Relation.ReflTransGen D.Adj r v := Iff.rfl

/-- Out-roots of `D` coincide with in-roots of `D.reverse`. -/
@[simp]
theorem inRoots_reverse {V : Type*} (D : Digraph V) : inRoots D.reverse = outRoots D := by
  ext r
  simp only [mem_inRoots_iff, mem_outRoots_iff, Digraph.reflTransGen_reverse_iff]

/-- In-roots of `D` coincide with out-roots of `D.reverse`. -/
@[simp]
theorem outRoots_reverse {V : Type*} (D : Digraph V) : outRoots D.reverse = inRoots D := by
  rw [← inRoots_reverse, Digraph.reverse_reverse]

/-- If `s ∈ inRoots D` and `D.Adj s u`, then `u ∈ inRoots D`. -/
theorem mem_inRoots_of_adj {V : Type*} {D : Digraph V} {s u : V}
    (hs : s ∈ inRoots D) (hsu : D.Adj s u) : u ∈ inRoots D :=
  fun v ↦ (hs v).tail hsu

/-- If `s ∈ outRoots D` and `D.Adj u s`, then `u ∈ outRoots D`. -/
theorem mem_outRoots_of_adj {V : Type*} {D : Digraph V} {u s : V}
    (hs : s ∈ outRoots D) (hus : D.Adj u s) : u ∈ outRoots D :=
  fun v ↦ Relation.ReflTransGen.head hus (hs v)

/-- A nonnegative square matrix `A` on a finite index type is **aperiodic** if it is irreducible
with matrix period `1` (equivalently, on a nonempty index type, primitive). -/
@[nolint defsWithUnderscore]
def IsAperiodic {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  A.IsIrreducible ∧ Matrix.matrixPeriod A = 1

/-- Unapplied propositional unfolding of `IsAperiodic`. -/
theorem isAperiodic_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsAperiodic A ↔ A.IsIrreducible ∧ Matrix.matrixPeriod A = 1 := Iff.rfl

/-- On a nonempty finite index type, `IsAperiodic A` is equivalent to `A.IsPrimitive`. -/
theorem isAperiodic_iff_isPrimitive {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} : IsAperiodic A ↔ A.IsPrimitive :=
  Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.symm

private lemma tendsto_finset_sum_seq {α : Type*} (s : Finset α)
    (f : α → ℕ → ℝ) (l : α → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Lemma 1(iii) (row-stochastic in-root dual)**: if `W : Matrix V V ℝ` is
row-stochastic, `W.supportDigraph` has an in-root, and the principal submatrix of `W` on
`S := inRoots W.supportDigraph` is aperiodic, then:
1. There exists a unique nonnegative normalized left `1`-eigenvector `γ : V → ℝ`
   (`γ ᵥ* W = γ`, `∑ v, γ v = 1`), with `0 < γ v ↔ v ∈ S`;
2. `W ^ k → Matrix.vecMulVec 1 γ` (`1_n γᵀ`) as `k → ∞`. -/
theorem tendsto_pow_rowStochastic_inRoot {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hsto : W ∈ rowStochastic ℝ V)
    [Fintype (inRoots W.supportDigraph)]
    (hne : (inRoots W.supportDigraph).Nonempty)
    (haper : IsAperiodic (Matrix.submatrixClass W (inRoots W.supportDigraph))) :
    ∃ γ : V → ℝ, (∀ v, 0 ≤ γ v) ∧ (∑ v, γ v = 1) ∧ γ ᵥ* W = γ ∧
      (∀ γ' : V → ℝ, (∑ v, γ' v = 1) → γ' ᵥ* W = γ' → γ' = γ) ∧
      (∀ v, 0 < γ v ↔ v ∈ inRoots W.supportDigraph) ∧
      Tendsto (fun k : ℕ ↦ W ^ k) atTop (𝓝 (Matrix.vecMulVec 1 γ)) := by
  let : DecidablePred (fun v : V ↦ v ∈ inRoots W.supportDigraph) := Classical.decPred _
  set S : Set V := inRoots W.supportDigraph
  have hsum_split : ∀ f : V → ℝ,
      ∑ v : V, f v = (∑ s : S, f s.1) + ∑ u : (Sᶜ : Set V), f u.1 := by
    intro f
    convert (Fintype.sum_subtype_add_sum_subtype (fun v ↦ v ∈ S) f).symm
  have hWnn : ∀ u v, 0 ≤ W u v := fun u v ↦ nonneg_of_mem_rowStochastic hsto
  -- No edge leaves `S`: if `s ∈ S` and `0 < W s u`, then `u ∈ S`.
  have hS_closed : ∀ s ∈ S, ∀ u ∉ S, W s u = 0 := by
    intro s hs u hu
    by_contra hne0
    have hpos : 0 < W s u := lt_of_le_of_ne (hWnn s u) (Ne.symm hne0)
    exact hu (mem_inRoots_of_adj hs (show W.supportDigraph.Adj s u from hpos))
  -- Hence `WS := submatrixClass W S` is row-stochastic
  let WS : Matrix S S ℝ := Matrix.submatrixClass W S
  have hWS_sto : WS ∈ rowStochastic ℝ S := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ hWnn i.1 j.1, fun i ↦ ?_⟩
    have hsum_all : ∑ v : V, W i.1 v = 1 := sum_row_of_mem_rowStochastic hsto i.1
    rw [hsum_split] at hsum_all
    have hcompl0 : ∑ u : (Sᶜ : Set V), W i.1 u.1 = 0 :=
      Finset.sum_eq_zero fun u _ ↦ hS_closed i.1 i.2 u.1 u.2
    simpa [WS, Matrix.submatrixClass_apply, hcompl0] using hsum_all
  -- `WS` is primitive on nonempty `S`
  have hneS : Nonempty S := hne.to_subtype
  have hWS_prim : WS.IsPrimitive := by
    have haper' : IsAperiodic WS := by
      convert haper
    exact isAperiodic_iff_isPrimitive.mp haper'
  obtain ⟨γS, ⟨hγS_pos, hγS_sum, hγS_WS⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hWS_sto hWS_prim.isIrreducible
  have hWS_per : Matrix.matrixPeriod WS = 1 :=
    (Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hWS_prim).2
  have hWS_lim : Tendsto (fun k : ℕ ↦ WS ^ k) atTop (𝓝 (Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) γS)) :=
    Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
      hWS_sto hWS_prim.isIrreducible hWS_per hγS_pos hγS_sum hγS_WS
  -- Complementary submatrix `WSc := submatrixClass W (Sᶜ : Set V)` has Perron root `< 1`
  let WSc : Matrix (Sᶜ : Set V) (Sᶜ : Set V) ℝ := Matrix.submatrixClass W (Sᶜ : Set V)
  have hWSc_root : Matrix.perronRoot WSc < 1 := by
    have hW_sub : W.IsRowSubstochastic := Matrix.IsRowSubstochastic.of_mem_rowStochastic hsto
    refine Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hW_sub (Sᶜ : Set V)
      fun u _ ↦ ?_
    obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨s₀, fun hs₀c ↦ hs₀c hs₀, hs₀ u⟩
  have hWSc_lim : Tendsto (fun k : ℕ ↦ WSc ^ k) atTop (𝓝 0) :=
    Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hWSc_root
  -- Block triangular power identities for `W ^ k`
  have hpow_SSc : ∀ (k : ℕ) (s : S) (u : (Sᶜ : Set V)), (W ^ k) s.1 u.1 = 0 := by
    intro k
    induction k with
    | zero =>
      intro s u
      have hne_su : s.1 ≠ u.1 := fun h ↦ u.2 (h ▸ s.2)
      simp [hne_su]
    | succ k ih =>
      intro s u
      rw [pow_succ, Matrix.mul_apply, hsum_split]
      have h1 : ∑ s' : S, (W ^ k) s.1 s'.1 * W s'.1 u.1 = 0 :=
        Finset.sum_eq_zero fun s' _ ↦ by rw [hS_closed s'.1 s'.2 u.1 u.2, mul_zero]
      have h2 : ∑ u' : (Sᶜ : Set V), (W ^ k) s.1 u'.1 * W u'.1 u.1 = 0 :=
        Finset.sum_eq_zero fun u' _ ↦ by rw [ih s u', zero_mul]
      rw [h1, h2, add_zero]
  have hpow_SS : ∀ (k : ℕ) (i j : S), (W ^ k) i.1 j.1 = (WS ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [hij, hij']
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, hsum_split]
      have h0 : ∑ u : (Sᶜ : Set V), (W ^ k) i.1 u.1 * W u.1 j.1 = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by rw [hpow_SSc k i u, zero_mul]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [ih i m]; rfl
  have hpow_ScSc : ∀ (k : ℕ) (i j : (Sᶜ : Set V)), (W ^ k) i.1 j.1 = (WSc ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [hij, hij']
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, hsum_split]
      have h0 : ∑ s : S, (W ^ k) i.1 s.1 * W s.1 j.1 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hS_closed s.1 s.2 j.1 j.2, mul_zero]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [ih i m]; rfl
  -- Convergence of `(W ^ k) u s` for `u ∉ S, s ∈ S` to `γS s`:
  have hW_Stoch_pow : ∀ (n : ℕ) (v : V), ∑ w : V, (W ^ n) v w = 1 := by
    intro n
    induction n with
    | zero =>
      intro v
      simp [Matrix.one_apply]
    | succ n ih =>
      intro v
      calc ∑ w : V, (W ^ (n + 1)) v w
          = ∑ w : V, ∑ u : V, (W ^ n) v u * W u w := by
            simp only [pow_succ, Matrix.mul_apply]
        _ = ∑ u : V, (W ^ n) v u * ∑ w : V, W u w := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 1 := by
            simp_rw [sum_row_of_mem_rowStochastic hsto, mul_one]
            exact ih v
  have hpow_ScS : ∀ (u : (Sᶜ : Set V)) (s : S),
      Tendsto (fun k : ℕ ↦ (W ^ k) u.1 s.1) atTop (𝓝 (γS s)) := by
    intro u s
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hWS_all : ∀ s' : S, ∃ N : ℕ, ∀ n ≥ N, |(WS ^ n) s' s - γS s| < ε / 3 := by
      intro s'
      have hlim_s' := Metric.tendsto_atTop.mp
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWS_lim s')) s) (ε / 3) hε3
      simpa [Real.dist_eq, Matrix.vecMulVec_apply] using hlim_s'
    choose Ns hNs using hWS_all
    let n₀ : ℕ := Finset.univ.sup Ns
    have hn₀ : ∀ s' : S, |(WS ^ n₀) s' s - γS s| < ε / 3 := fun s' ↦
      hNs s' n₀ (Finset.le_sup (Finset.mem_univ s'))
    have hSc_sum_lim : Tendsto (fun m : ℕ ↦ ∑ u' : (Sᶜ : Set V), (WSc ^ m) u u') atTop (𝓝 0) := by
      simpa using tendsto_finset_sum_seq Finset.univ (fun u' m ↦ (WSc ^ m) u u') (fun _ ↦ 0)
        fun u' _ ↦ by simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWSc_lim u)) u'
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hSc_sum_lim (ε / 3) hε3
    refine ⟨m₀ + n₀, fun k hk ↦ ?_⟩
    set m := k - n₀
    have hm : m₀ ≤ m := by omega
    have hk_eq : k = m + n₀ := by omega
    rw [Real.dist_eq, hk_eq, pow_add, Matrix.mul_apply, hsum_split]
    have hrow_m : (∑ s' : S, (W ^ m) u.1 s'.1) + ∑ u' : (Sᶜ : Set V), (WSc ^ m) u u' = 1 := by
      have h1 := hW_Stoch_pow m u.1
      rw [hsum_split] at h1
      simpa [hpow_ScSc] using h1
    have hSc_nonneg : 0 ≤ ∑ u' : (Sᶜ : Set V), (WSc ^ m) u u' :=
      Finset.sum_nonneg fun u' _ ↦ pow_apply_nonneg (A := WSc) (fun a b ↦ hWnn a.1 b.1) m u u'
    have hSc_lt : ∑ u' : (Sᶜ : Set V), (WSc ^ m) u u' < ε / 3 := by
      have hdist := hm₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hSc_nonneg] at hdist
      exact hdist
    have hS_sum_nn : 0 ≤ ∑ s' : S, (W ^ m) u.1 s'.1 :=
      Finset.sum_nonneg fun s' _ ↦ pow_apply_nonneg hWnn m u.1 s'.1
    have hS_sum_le : ∑ s' : S, (W ^ m) u.1 s'.1 ≤ 1 := by linarith
    have hterm1_bound :
        |∑ s' : S, (W ^ m) u.1 s'.1 * (W ^ n₀) s'.1 s.1 -
          (∑ s' : S, (W ^ m) u.1 s'.1) * γS s| ≤ ε / 3 := by
      have hdiff : ∑ s' : S, (W ^ m) u.1 s'.1 * (W ^ n₀) s'.1 s.1 -
          (∑ s' : S, (W ^ m) u.1 s'.1) * γS s =
          ∑ s' : S, (W ^ m) u.1 s'.1 * ((WS ^ n₀) s' s - γS s) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s' _ ↦ by rw [hpow_SS n₀ s' s, mul_sub]
      rw [hdiff]
      calc |∑ s' : S, (W ^ m) u.1 s'.1 * ((WS ^ n₀) s' s - γS s)|
          ≤ ∑ s' : S, |(W ^ m) u.1 s'.1 * ((WS ^ n₀) s' s - γS s)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s' : S, (W ^ m) u.1 s'.1 * |(WS ^ n₀) s' s - γS s| := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_apply_nonneg hWnn m u.1 s'.1)]
        _ ≤ ∑ s' : S, (W ^ m) u.1 s'.1 * (ε / 3) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hn₀ s').le (pow_apply_nonneg hWnn m u.1 s'.1)
        _ = (∑ s' : S, (W ^ m) u.1 s'.1) * (ε / 3) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (ε / 3) := mul_le_mul_of_nonneg_right hS_sum_le hε3.le
        _ = ε / 3 := one_mul _
    have hterm2_nn : 0 ≤ ∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1 :=
      Finset.sum_nonneg fun u' _ ↦
        mul_nonneg (pow_apply_nonneg hWnn m u.1 u'.1) (pow_apply_nonneg hWnn n₀ u'.1 s.1)
    have hterm2_lt : ∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1 < ε / 3 := by
      calc ∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1
          ≤ ∑ u' : (Sᶜ : Set V), (WSc ^ m) u u' * 1 := by
            refine Finset.sum_le_sum fun u' _ ↦ ?_
            rw [hpow_ScSc]
            have hle1 : (W ^ n₀) u'.1 s.1 ≤ 1 := by
              rw [← hW_Stoch_pow n₀ u'.1]
              exact Finset.single_le_sum (fun w _ ↦ pow_apply_nonneg hWnn n₀ u'.1 w)
                (Finset.mem_univ s.1)
            exact mul_le_mul_of_nonneg_left hle1
              (pow_apply_nonneg (A := WSc) (fun a b ↦ hWnn a.1 b.1) m u u')
        _ = ∑ u' : (Sᶜ : Set V), (WSc ^ m) u u' := by simp
        _ < ε / 3 := hSc_lt
    have hγS_le1 : γS s ≤ 1 := by
      rw [← hγS_sum]
      exact Finset.single_le_sum (fun s' _ ↦ (hγS_pos s').le) (Finset.mem_univ s)
    have hγ_tail : |((∑ s' : S, (W ^ m) u.1 s'.1) - 1) * γS s| < ε / 3 := by
      rw [abs_mul, abs_of_nonneg (hγS_pos s).le]
      have habs_eq : |(∑ s' : S, (W ^ m) u.1 s'.1) - 1| =
          ∑ u' : (Sᶜ : Set V), (WSc ^ m) u u' := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [habs_eq]
      calc (∑ u' : (Sᶜ : Set V), (WSc ^ m) u u') * γS s
          ≤ (∑ u' : (Sᶜ : Set V), (WSc ^ m) u u') * 1 :=
            mul_le_mul_of_nonneg_left hγS_le1 hSc_nonneg
        _ < ε / 3 := by simpa using hSc_lt
    have hsplit_err :
        (∑ s' : S, (W ^ m) u.1 s'.1 * (W ^ n₀) s'.1 s.1) +
          (∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1) - γS s =
        (∑ s' : S, (W ^ m) u.1 s'.1 * (W ^ n₀) s'.1 s.1 - (∑ s' : S, (W ^ m) u.1 s'.1) * γS s) +
          (∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1) +
          ((∑ s' : S, (W ^ m) u.1 s'.1) - 1) * γS s := by ring
    rw [hsplit_err]
    calc |(∑ s' : S, (W ^ m) u.1 s'.1 * (W ^ n₀) s'.1 s.1 - (∑ s' : S, (W ^ m) u.1 s'.1) * γS s) +
            (∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1) +
            ((∑ s' : S, (W ^ m) u.1 s'.1) - 1) * γS s|
        ≤ |(∑ s' : S, (W ^ m) u.1 s'.1 * (W ^ n₀) s'.1 s.1 - (∑ s' : S, (W ^ m) u.1 s'.1) * γS s) +
            (∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1)| +
            |((∑ s' : S, (W ^ m) u.1 s'.1) - 1) * γS s| := abs_add_le _ _
      _ ≤ |∑ s' : S, (W ^ m) u.1 s'.1 * (W ^ n₀) s'.1 s.1 - (∑ s' : S, (W ^ m) u.1 s'.1) * γS s| +
            |∑ u' : (Sᶜ : Set V), (W ^ m) u.1 u'.1 * (W ^ n₀) u'.1 s.1| +
            |((∑ s' : S, (W ^ m) u.1 s'.1) - 1) * γS s| := by
            gcongr; exact abs_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
            rw [abs_of_nonneg hterm2_nn]
            linarith
      _ = ε := by ring
  -- Define the global stationary vector `γ : V → ℝ`
  let γ : V → ℝ := fun v ↦ if hv : v ∈ S then γS ⟨v, hv⟩ else 0
  have hγ_nn : ∀ v, 0 ≤ γ v := fun v ↦ by
    dsimp [γ]; split_ifs with hv
    · exact (hγS_pos ⟨v, hv⟩).le
    · exact le_rfl
  have hγ_sum : ∑ v : V, γ v = 1 := by
    rw [hsum_split]
    have h1 : ∑ s : S, γ s.1 = 1 := by
      convert hγS_sum using 1
      exact Finset.sum_congr rfl fun s _ ↦ dite_eq_left s.2
    have h2 : ∑ u : (Sᶜ : Set V), γ u.1 = 0 :=
      Finset.sum_eq_zero fun u _ ↦ dite_eq_right u.2
    linarith
  have hγW : γ ᵥ* W = γ := by
    ext v
    simp only [vecMul, dotProduct, hsum_split]
    by_cases hv : v ∈ S
    · have h1 : ∑ s : S, γ s.1 * W s.1 v = γS ⟨v, hv⟩ := by
        have hcol := congrFun hγS_WS ⟨v, hv⟩
        simp only [vecMul, dotProduct] at hcol
        convert hcol using 1
        exact Finset.sum_congr rfl fun s _ ↦ by
          dsimp [γ]; rw [dite_eq_left s.2]; rfl
      have h2 : ∑ u : (Sᶜ : Set V), γ u.1 * W u.1 v = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          dsimp [γ]; rw [dite_eq_right u.2, zero_mul]
      dsimp [γ]; rw [dite_eq_left hv, h1, h2, add_zero]
    · have h1 : ∑ s : S, γ s.1 * W s.1 v = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hS_closed s.1 s.2 v hv, mul_zero]
      have h2 : ∑ u : (Sᶜ : Set V), γ u.1 * W u.1 v = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          dsimp [γ]; rw [dite_eq_right u.2, zero_mul]
      dsimp [γ]; rw [dite_eq_right hv, h1, h2, add_zero]
  have hγ_supp : ∀ v, 0 < γ v ↔ v ∈ S := fun v ↦ by
    dsimp [γ]; split_ifs with hv
    · exact iff_of_true (hγS_pos ⟨v, hv⟩) hv
    · exact iff_of_false (lt_irrefl 0) hv
  have hW_lim : Tendsto (fun k : ℕ ↦ W ^ k) atTop (𝓝 (Matrix.vecMulVec 1 γ)) := by
    refine tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ ?_
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have hsub := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWS_lim ⟨u, hu⟩)) ⟨v, hv⟩
      simp_rw [fun k ↦ hpow_SS k ⟨u, hu⟩ ⟨v, hv⟩]
      simpa only [Matrix.vecMulVec_apply, Pi.one_apply, one_mul, γ, dite_eq_left hv] using hsub
    · have h0 : (fun k : ℕ ↦ (W ^ k) u v) = fun _ ↦ 0 :=
        funext fun k ↦ hpow_SSc k ⟨u, hu⟩ ⟨v, hv⟩
      simp only [h0, Matrix.vecMulVec_apply, Pi.one_apply, one_mul, γ, dite_eq_right hv]
      exact tendsto_const_nhds
    · have hsub := hpow_ScS ⟨u, hu⟩ ⟨v, hv⟩
      simp only [Matrix.vecMulVec_apply, Pi.one_apply, one_mul, γ, dite_eq_left hv]
      exact hsub
    · have hsub := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWSc_lim ⟨u, hu⟩)) ⟨v, hv⟩
      simp_rw [fun k ↦ hpow_ScSc k ⟨u, hu⟩ ⟨v, hv⟩]
      simpa only [Matrix.vecMulVec_apply, Pi.one_apply, one_mul, γ, dite_eq_right hv,
        Matrix.zero_apply] using hsub
  refine ⟨γ, hγ_nn, hγ_sum, hγW, fun γ' hγ'_sum hγ'W ↦ ?_, hγ_supp, hW_lim⟩
  -- Uniqueness of normalized left `1`-eigenvector `γ'`
  have hpow_eq : ∀ k : ℕ, γ' ᵥ* (W ^ k) = γ' := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, hγ'W]
  ext u
  have hlim_u : Tendsto (fun k : ℕ ↦ (γ' ᵥ* (W ^ k)) u) atTop (𝓝 (γ' u)) := by
    simp [hpow_eq]
  have hlim_u' : Tendsto (fun k : ℕ ↦ (γ' ᵥ* (W ^ k)) u) atTop
      (𝓝 ((γ' ᵥ* Matrix.vecMulVec 1 γ) u)) := by
    simp only [vecMul, dotProduct]
    exact tendsto_finset_sum_seq Finset.univ (fun v k ↦ γ' v * (W ^ k) v u)
      (fun v ↦ γ' v * Matrix.vecMulVec 1 γ v u) fun v _ ↦
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW_lim v)) u).const_mul (γ' v)
  have heq := tendsto_nhds_unique hlim_u hlim_u'
  simpa [vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, ← Finset.sum_mul,
    hγ'_sum] using heq

/-- **Lemma 1(iii) (`lem:c15_Perron-Frobenius`, column-stochastic out-root limit)**: if `W :
Matrix V V ℝ` is
column-stochastic, `W.supportDigraph` has an out-root, and the principal submatrix of `W` on
`S := outRoots W.supportDigraph` is aperiodic, then there exists a unique normalized right
`1`-eigenvector `γ : V → ℝ` (`W *ᵥ γ = γ`, `∑ v, γ v = 1`), which is nonnegative with
`0 < γ v ↔ v ∈ S`, and `W ^ k → Matrix.vecMulVec γ 1` (`γ 1_nᵀ`) as `k → ∞`. -/
theorem tendsto_pow_colStochastic_outRoot {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hsto : W ∈ colStochastic ℝ V)
    [Fintype (outRoots W.supportDigraph)]
    (hne : (outRoots W.supportDigraph).Nonempty)
    (haper : IsAperiodic (Matrix.submatrixClass W (outRoots W.supportDigraph))) :
    ∃ γ : V → ℝ, (∀ v, 0 ≤ γ v) ∧ (∑ v, γ v = 1) ∧ W *ᵥ γ = γ ∧
      (∀ γ' : V → ℝ, (∑ v, γ' v = 1) → W *ᵥ γ' = γ' → γ' = γ) ∧
      (∀ v, 0 < γ v ↔ v ∈ outRoots W.supportDigraph) ∧
      Tendsto (fun k : ℕ ↦ W ^ k) atTop (𝓝 (Matrix.vecMulVec γ 1)) := by
  have hT_row : Wᵀ ∈ rowStochastic ℝ V :=
    transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hsto
  have hT_roots : inRoots (Wᵀ).supportDigraph = outRoots W.supportDigraph := by
    rw [Matrix.supportDigraph_transpose, inRoots_reverse]
  have hT_hne : (inRoots (Wᵀ).supportDigraph).Nonempty := hT_roots ▸ hne
  let e : inRoots (Wᵀ).supportDigraph ≃ outRoots W.supportDigraph :=
    { toFun := fun x ↦ ⟨x.1, hT_roots ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hT_roots.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : Fintype (inRoots (Wᵀ).supportDigraph) := Fintype.ofEquiv _ e.symm
  let B₁ : Matrix (inRoots (Wᵀ).supportDigraph) (inRoots (Wᵀ).supportDigraph) ℝ :=
    Matrix.submatrixClass Wᵀ (inRoots (Wᵀ).supportDigraph)
  let B₂ : Matrix (outRoots W.supportDigraph) (outRoots W.supportDigraph) ℝ :=
    Matrix.submatrixClass W (outRoots W.supportDigraph)
  have hB₁_entry : ∀ i j, B₁ i j = B₂ᵀ (e i) (e j) := fun _ _ ↦ rfl
  have hB₁_pow : ∀ (k : ℕ) i j, (B₁ ^ k) i j = ((B₂ᵀ) ^ k) (e i) (e j) := by
    intro k
    induction k with
    | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij; rw [pow_zero, pow_zero, Matrix.one_apply_eq, Matrix.one_apply_eq]
      · have heij : e i ≠ e j := e.injective.ne hij
        rw [pow_zero, pow_zero, Matrix.one_apply_ne hij, Matrix.one_apply_ne heij]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [ih i m, hB₁_entry m j]
  have hB₁_nn : ∀ i j, 0 ≤ B₁ i j := fun i j ↦ nonneg_of_mem_rowStochastic hT_row
  have hB₁_irr : B₁.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hB₁_nn]
    intro i j
    obtain ⟨m, hm1, hm⟩ := haper.1.transpose.hasAccess (e i) (e j)
    exact ⟨m, hm1, by rw [hB₁_pow]; exact hm⟩
  have hB₁_per : Matrix.matrixPeriod B₁ = 1 := by
    have hene : Nonempty (inRoots (Wᵀ).supportDigraph) := hT_hne.to_subtype
    obtain ⟨i₀⟩ := hene
    rw [Matrix.matrixPeriod_eq_statePeriod hB₁_irr i₀]
    refine Nat.dvd_antisymm ?_ (one_dvd _)
    rw [← haper.2, Matrix.matrixPeriod_eq_statePeriod haper.1 (e i₀), Matrix.dvd_statePeriod_iff]
    intro k hk1 hk
    have hT_pos : 0 < ((B₂ᵀ) ^ k) (e i₀) (e i₀) := by
      simpa only [← transpose_pow, transpose_apply] using hk
    rw [← hB₁_pow] at hT_pos
    exact Matrix.statePeriod_dvd_of_pow_pos hk1 hT_pos
  have hT_aper : IsAperiodic (Matrix.submatrixClass Wᵀ (inRoots (Wᵀ).supportDigraph)) :=
    ⟨hB₁_irr, hB₁_per⟩
  obtain ⟨γ, hγ_nn, hγ_sum, hγT, hγ_uniq, hγ_supp, hT_lim⟩ :=
    tendsto_pow_rowStochastic_inRoot hT_row hT_hne hT_aper
  have hWγ : W *ᵥ γ = γ := by
    rw [← Matrix.transpose_transpose W, Matrix.mulVec_transpose]; exact hγT
  have hW_lim : Tendsto (fun k : ℕ ↦ W ^ k) atTop (𝓝 (Matrix.vecMulVec γ 1)) := by
    refine tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ ?_
    have hsub := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT_lim v)) u
    simp only [← transpose_pow, transpose_apply, Matrix.vecMulVec_apply, Pi.one_apply,
      one_mul, mul_one] at hsub ⊢
    exact hsub
  refine ⟨γ, hγ_nn, hγ_sum, hWγ, fun γ' hγ'_sum hγ'W ↦ ?_,
    fun v ↦ (hγ_supp v).trans (by rw [hT_roots]), hW_lim⟩
  exact hγ_uniq γ' hγ'_sum <| by
    calc γ' ᵥ* Wᵀ = Wᵀᵀ *ᵥ γ' := (Matrix.mulVec_transpose Wᵀ γ').symm
      _ = W *ᵥ γ' := by rw [Matrix.transpose_transpose]
      _ = γ' := hγ'W

end RootedDigraphLimits

end Papers.arxiv_2412_13564
