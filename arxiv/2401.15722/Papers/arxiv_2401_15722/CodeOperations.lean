module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2401_15722.RecoveryBalancedSymmetry
public import TauCeti.InformationTheory.Coding.DirectSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_15722.GeneralFormulas
import Papers.arxiv_2401_15722.RecoveryBalancedFamilies

/-!
# Code Operations, Dual Balance Conjecture, and Recovery-Balance Counterexamples

Formalization of `\subsection{New codes from old}` (`L1309–1411`) and the Claim `\ref{claim:dual}`
counterexample (`L506–509`) of Gruica, Bar-Lev, Ravagnani, and Yaakobi (`arXiv:2401.15722`).

## Main declarations

- `isRecoveryBalanced_and_euclideanDual_of_isTransitivePermutationAut` (`\ref{prop:dualll}`):
  recovery balance of a transitive code and its Euclidean dual.
- `RecoveryBalanceDualConjecture`, `not_isRecoveryBalanced_inf_euclideanDual_of_sup`:
  open dual-balance conjecture and conditional intersection remark.
- `cartesianCode`, `expTauTilde_cartesianCode`, `isRecoveryBalanced_cartesianCode`,
  `isRecoveryBalanced_directSum` (`\ref{prop:cart}`): Cartesian products and direct sums.
- `exSummiGen`, `exSummiCode`, `exSummiRS`, `exSummiSumGen`, `generatedBy_exSummiSumGen`,
  `not_isRecoveryBalanced_exSummiCode_sup_exSummiRS`,
  `not_isRecoveryBalanced_euclideanDual_exSummiCode_inf_exSummiRS` (`\ref{ex:summi}`):
  `[9, 4]_13` sum counterexample.
- `claimDualCounterexampleGen`, `claimDualCounterexampleWord`,
  `not_isMinimalRecoverySet_claimDualCounterexampleGen`,
  `card_eq_one_of_isMinimalRecoverySet_claimDualCounterexampleGen`: `[4, 2]_2` counterexample to
  the unqualified minimal-set converse in Claim `\ref{claim:dual}`.

## Source correspondence

- `main.tex` (`arXiv:2401.15722`):
  -  (L1315–1317):
    `isRecoveryBalanced_and_euclideanDual_of_isTransitivePermutationAut`.
  -  & dual remark (L1321–1323, L1382–1383):
    `RecoveryBalanceDualConjecture`, `not_isRecoveryBalanced_inf_euclideanDual_of_sup`.
  -  (L1335–1366): `cartesianCode`, `expTauTilde_cartesianCode`,
    `isRecoveryBalanced_cartesianCode`, `isRecoveryBalanced_directSum`.
  -  (L1386–1411): `exSummiCode`, `exSummiRS`,
    `not_isRecoveryBalanced_exSummiCode_sup_exSummiRS`.
  -  counterexample (L506–509): `claimDualCounterexampleGen`,
    `not_isMinimalRecoverySet_claimDualCounterexampleGen`.

## Formalization Notes

See `README.md#formalization-notes` for Claim  (counterexample showing
the unqualified minimal-recovery-set converse fails for `G = (I_2 | I_2)` and `x = (1,1,1,1)`).
-/

public section

namespace Papers.arxiv_2401_15722

open scoped Matrix

section TransitiveDualAndConjecture

/-- Proposition `\ref{prop:dualll}`: a linear code with a transitive permutation automorphism group
is recovery balanced together with its Euclidean dual. -/
theorem isRecoveryBalanced_and_euclideanDual_of_isTransitivePermutationAut
    {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι] {C : TauCeti.LinearCode F ι}
    (hC : IsTransitivePermutationAut C) :
    IsRecoveryBalanced C ∧ IsRecoveryBalanced C.euclideanDual :=
  ⟨isRecoveryBalanced_of_isTransitivePermutationAut hC,
    isRecoveryBalanced_of_isTransitivePermutationAut
      ((isTransitivePermutationAut_euclideanDual_iff C).mpr hC)⟩

/-- Conjecture `\ref{conjecture}`: a finite-length linear code over a finite field is recovery
balanced if and only if its Euclidean dual is recovery balanced. -/
def RecoveryBalanceDualConjecture.{u, v} : Prop :=
  ∀ {F : Type u} {ι : Type v} [Field F] [Finite F] [Fintype ι] [Nonempty ι]
    (C : TauCeti.LinearCode F ι), IsRecoveryBalanced C ↔ IsRecoveryBalanced C.euclideanDual

/-- Definitional expansion of `RecoveryBalanceDualConjecture`. -/
theorem recoveryBalanceDualConjecture_def.{u, v} :
    RecoveryBalanceDualConjecture.{u, v} ↔
      ∀ {F : Type u} {ι : Type v} [Field F] [Finite F] [Fintype ι] [Nonempty ι]
        (C : TauCeti.LinearCode F ι),
        IsRecoveryBalanced C ↔ IsRecoveryBalanced C.euclideanDual := by
  rw [RecoveryBalanceDualConjecture]

/-- Conditional intersection remark (`L1382–1383`): under `RecoveryBalanceDualConjecture`, if two
recovery-balanced codes have non-balanced `C ⊔ C'`, their duals are balanced while `⊓` is not. -/
theorem not_isRecoveryBalanced_inf_euclideanDual_of_sup.{u, v}
    {F : Type u} {ι : Type v} [Field F] [Finite F] [Fintype ι] [Nonempty ι]
    (hconj : RecoveryBalanceDualConjecture.{u, v}) {C C' : TauCeti.LinearCode F ι}
    (hC : IsRecoveryBalanced C) (hC' : IsRecoveryBalanced C')
    (hsup : ¬ IsRecoveryBalanced (C ⊔ C')) :
    IsRecoveryBalanced C.euclideanDual ∧ IsRecoveryBalanced C'.euclideanDual ∧
      ¬ IsRecoveryBalanced (C.euclideanDual ⊓ C'.euclideanDual) := by
  refine ⟨(hconj C).mp hC, (hconj C').mp hC', ?_⟩
  rw [← Submodule.euclideanDual_sup]; exact mt (hconj (C ⊔ C')).mpr hsup

end TransitiveDualAndConjecture

section CartesianProduct

/-- The Cartesian product `C_1 × ... × C_t` of an indexed family of linear codes on `Σ j, ι j`. -/
def cartesianCode {F τ : Type*} {ι : τ → Type*} [Semiring F]
    (C : ∀ j : τ, TauCeti.LinearCode F (ι j)) : TauCeti.LinearCode F (Σ j : τ, ι j) :=
  (Submodule.pi Set.univ fun j ↦ C j).comap (LinearEquiv.piCurry F (fun _ _ ↦ F)).toLinearMap

/-- Definitional expansion of `cartesianCode`. -/
theorem cartesianCode_def {F τ : Type*} {ι : τ → Type*} [Semiring F]
    (C : ∀ j : τ, TauCeti.LinearCode F (ι j)) : cartesianCode C = (Submodule.pi Set.univ fun j ↦
      C j).comap (LinearEquiv.piCurry F (fun _ _ ↦ F)).toLinearMap := by rw [cartesianCode]

/-- A word belongs to `cartesianCode C` iff its restriction to each block `j` belongs to `C j`. -/
@[simp] theorem mem_cartesianCode_iff {F τ : Type*} {ι : τ → Type*} [Semiring F]
    (C : ∀ j : τ, TauCeti.LinearCode F (ι j)) (w : (Σ j : τ, ι j) → F) :
    w ∈ cartesianCode C ↔ ∀ j : τ, (fun i ↦ w ⟨j, i⟩) ∈ C j := by
  simp only [cartesianCode_def, Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_pi,
    Set.mem_univ, true_implies]; rfl

/-- Block-diagonal generator matrix `diag(G_j)` for a Cartesian product of codes. -/
def cartesianGeneratorMatrix {F τ : Type*} {κ ι : τ → Type*} [Zero F] [DecidableEq τ]
    (G : ∀ j : τ, Matrix (κ j) (ι j) F) : Matrix (Σ j : τ, κ j) (Σ j : τ, ι j) F :=
  Matrix.blockDiagonal' G

/-- Definitional expansion of `cartesianGeneratorMatrix`. -/
theorem cartesianGeneratorMatrix_def {F τ : Type*} {κ ι : τ → Type*} [Zero F] [DecidableEq τ]
    (G : ∀ j : τ, Matrix (κ j) (ι j) F) :
    cartesianGeneratorMatrix G = Matrix.blockDiagonal' G := by rw [cartesianGeneratorMatrix]

private lemma vecMul_cartesianGeneratorMatrix_apply {F τ : Type*} {κ ι : τ → Type*} [Field F]
    [Fintype τ] [DecidableEq τ] [∀ j, Fintype (κ j)] (G : ∀ j : τ, Matrix (κ j) (ι j) F)
    (a : (Σ j : τ, κ j) → F) (j : τ) (i : ι j) :
    (a ᵥ* cartesianGeneratorMatrix G) ⟨j, i⟩ = ((fun r ↦ a ⟨j, r⟩) ᵥ* G j) i := by
  simp only [cartesianGeneratorMatrix_def, Matrix.vecMul_apply, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]) fun h ↦ absurd (Finset.mem_univ j) h]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply_eq]

/-- Block-diagonal `cartesianGeneratorMatrix G` generates `cartesianCode C` when each `G j` does. -/
theorem isGeneratorMatrix_cartesianGeneratorMatrix {F τ : Type*} {κ ι : τ → Type*} [Field F]
    [Fintype τ] [DecidableEq τ] [∀ j, Fintype (κ j)]
    {C : ∀ j : τ, TauCeti.LinearCode F (ι j)} {G : ∀ j : τ, Matrix (κ j) (ι j) F}
    (hG : ∀ j : τ, (C j).IsGeneratorMatrix (G j)) :
    (cartesianCode C).IsGeneratorMatrix (cartesianGeneratorMatrix G) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  refine ⟨fun w hw ↦ ?_, fun a ↦ (mem_cartesianCode_iff C _).mpr fun j ↦
    (funext (vecMul_cartesianGeneratorMatrix_apply G a j)).symm ▸
      (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp (hG j)).2 _⟩
  choose a ha using fun j ↦ (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp (hG j)).1 _
    ((mem_cartesianCode_iff C w).mp hw j)
  exact ⟨fun p ↦ a p.1 p.2, funext fun ⟨j, i⟩ ↦ by rw [vecMul_cartesianGeneratorMatrix_apply, ha]⟩

/-- The dimension of `cartesianCode C` equals the sum of the dimensions `finrank F (C j)`. -/
theorem finrank_cartesianCode {F τ : Type*} {ι : τ → Type*} [Field F] [Fintype τ]
    [∀ j, Finite (ι j)] (C : ∀ j : τ, TauCeti.LinearCode F (ι j)) :
    Module.finrank F (cartesianCode C) = ∑ j : τ, Module.finrank F (C j) := by
  let e : cartesianCode C ≃ₗ[F] (∀ j : τ, C j) := ⟨⟨⟨fun x j ↦ ⟨fun i ↦ x.1 ⟨j, i⟩,
    (mem_cartesianCode_iff C x.1).mp x.2 j⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun f ↦
    ⟨fun p ↦ (f p.1).1 p.2, (mem_cartesianCode_iff C _).mpr fun j ↦ (f j).2⟩,
    fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]

private lemma sum_range_choose_add (m z : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k + z).choose z = (m + z + 1).choose (z + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.add_right_comm m 1 z,
      Nat.choose_succ_succ (m + z + 1) z, Nat.add_comm]

/-- Negative-binomial power series identity: for `z : ℕ` and `0 ≤ x < 1`, the series
`∑' m, ((m + z).choose z : ℝ) * x ^ m` is summable and equals `(1 - x)⁻¹ ^ (z + 1)`. -/
theorem tsum_choose_add_mul_pow_eq (z : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun m : ℕ ↦ ((m + z).choose z : ℝ) * x ^ m) ∧
      ∑' m : ℕ, ((m + z).choose z : ℝ) * x ^ m = (1 - x)⁻¹ ^ (z + 1) := by
  induction z with
  | zero => exact ⟨by simpa using summable_geometric_of_lt_one hx0 hx1,
      by simpa using tsum_geometric_of_lt_one hx0 hx1⟩
  | succ z ih =>
    let f : ℕ → ℝ := fun m ↦ ((m + z).choose z : ℝ) * x ^ m
    have hg := summable_geometric_of_lt_one hx0 hx1
    have hfg : Summable fun p : ℕ × ℕ ↦ f p.1 * x ^ p.2 := ih.1.mul_of_nonneg hg
      (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m)) fun m ↦ pow_nonneg hx0 m
    have hterm (m : ℕ) : (∑ k ∈ Finset.range (m + 1), f k * x ^ (m - k)) =
        ((m + (z + 1)).choose (z + 1) : ℝ) * x ^ m := by
      rw [Finset.sum_congr rfl fun k hk ↦ (by dsimp [f]; rw [mul_assoc, ← pow_add,
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))] :
        f k * x ^ (m - k) = ((k + z).choose z : ℝ) * x ^ m), ← Finset.sum_mul,
        ← Nat.cast_sum, sum_range_choose_add, Nat.add_assoc]
    have hc := ih.1.tsum_mul_tsum_eq_tsum_sum_range hg hfg
    change (∑' m, f m) * (∑' m, x ^ m) = ∑' m, ∑ k ∈ Finset.range (m + 1), f k * x ^ (m - k) at hc
    simp_rw [hterm] at hc; exact ⟨by simpa only [hterm] using
      summable_sum_mul_range_of_summable_mul hfg,
      by rw [← hc, ih.2, tsum_geometric_of_lt_one hx0 hx1, ← pow_succ]⟩

/-- Corollary matching `\eqref{eq:binomsums}`: for `z : ℕ` and `0 ≤ x < 1`,
`∑' m, ((m + z).choose z : ℝ) * x ^ m * (1 - x) ^ z = 1 / (1 - x)`. -/
theorem tsum_choose_add_mul_pow_mul_one_sub_eq (z : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' m : ℕ, ((m + z).choose z : ℝ) * x ^ m * (1 - x) ^ z = 1 / (1 - x) := by
  rw [tsum_mul_right, (tsum_choose_add_mul_pow_eq z hx0 hx1).2, pow_succ', inv_pow, one_div]
  field_simp [sub_ne_zero.mpr hx1.ne']

private lemma cartesianGeneratorMatrix_col_mem_spanCols_iff {F τ : Type*} {κ ι : τ → Type*}
    [Field F] [DecidableEq τ] (G : ∀ t : τ, Matrix (κ t) (ι t) F) (j : τ) (i : ι j)
    (S : Set (Σ t : τ, ι t)) :
    (cartesianGeneratorMatrix G).col ⟨j, i⟩ ∈ spanCols (cartesianGeneratorMatrix G) S ↔
      (G j).col i ∈ spanCols (G j) {a : ι j | (⟨j, a⟩ : Σ t : τ, ι t) ∈ S} := by
  let proj : ((Σ t, κ t) → F) →ₗ[F] (κ j → F) := ⟨⟨fun w r ↦ w ⟨j, r⟩, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩
  let inj : (κ j → F) →ₗ[F] ((Σ t, κ t) → F) := ⟨⟨fun v p ↦ if h : p.1 = j then v (h ▸ p.2)
    else 0, fun _ _ ↦ funext fun p ↦ by by_cases h : p.1 = j <;> simp [h]⟩,
    fun _ _ ↦ funext fun p ↦ by by_cases h : p.1 = j <;> simp [h]⟩
  have hpeq a : proj ((cartesianGeneratorMatrix G).col ⟨j, a⟩) = (G j).col a := by
    ext r; simp [proj, cartesianGeneratorMatrix_def, Matrix.blockDiagonal'_apply_eq]
  have hinj a : inj ((G j).col a) = (cartesianGeneratorMatrix G).col ⟨j, a⟩ := by
    ext ⟨t, r⟩; by_cases h : t = j
    · subst h; simp [inj, cartesianGeneratorMatrix_def, Matrix.blockDiagonal'_apply_eq]
    · simp [inj, h, cartesianGeneratorMatrix_def, Matrix.blockDiagonal'_apply_ne]
  have h1 : spanCols (cartesianGeneratorMatrix G) S ≤
      (spanCols (G j) {a : ι j | (⟨j, a⟩ : Σ t : τ, ι t) ∈ S}).comap proj := by
    rw [spanCols_def, Submodule.span_le]; rintro _ ⟨p, hp, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]; by_cases h : p.1 = j
    · have hpa : p = ⟨j, h ▸ p.2⟩ := by cases p; subst h; rfl
      rw [hpa, hpeq]; exact col_mem_spanCols (G j) (by simpa [← hpa] using hp)
    · rw [(by ext r; simp [proj, cartesianGeneratorMatrix_def,
        Matrix.blockDiagonal'_apply_ne G _ _ (Ne.symm h)] :
        proj ((cartesianGeneratorMatrix G).col p) = 0)]; exact Submodule.zero_mem _
  have h2 : spanCols (G j) {a : ι j | (⟨j, a⟩ : Σ t : τ, ι t) ∈ S} ≤
      (spanCols (cartesianGeneratorMatrix G) S).comap inj := by
    rw [spanCols_def, Submodule.span_le]; rintro _ ⟨a, ha, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, hinj]; exact col_mem_spanCols _ ha
  exact ⟨fun hm ↦ hpeq i ▸ Submodule.mem_comap.mp (h1 hm),
    fun hm ↦ hinj i ▸ Submodule.mem_comap.mp (h2 hm)⟩

private lemma card_fin_succ_range {α : Type*} [Fintype α] (n : ℕ) (P : Set α → Prop)
    [DecidablePred fun f : Fin (n + 1) → α ↦ P (Set.range f)]
    [∀ a : α, DecidablePred fun g : Fin n → α ↦ P (insert a (Set.range g))] :
    Fintype.card {f : Fin (n + 1) → α // P (Set.range f)} =
      ∑ a : α, Fintype.card {g : Fin n → α // P (insert a (Set.range g))} := by
  have hrg a (g : Fin n → α) : Set.range (Fin.cons a g) = insert a (Set.range g) := by
    ext y; simp only [Set.mem_range, Set.mem_insert_iff]; exact ⟨fun ⟨k, hk⟩ ↦ Fin.cases
      (fun h ↦ Or.inl h.symm) (fun m h ↦ Or.inr ⟨m, h⟩) k hk,
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) fun ⟨m, hm⟩ ↦ ⟨m.succ, hm⟩⟩
  have hc (f : Fin (n + 1) → α) : Fin.cons (f 0) (Fin.tail f) = f :=
    funext (Fin.cases rfl fun _ ↦ rfl)
  rw [← Fintype.card_sigma]; exact Fintype.card_congr ⟨fun f ↦ ⟨f.1 0, ⟨Fin.tail f.1,
    by rw [← hrg, hc]; exact f.2⟩⟩, fun p ↦ ⟨Fin.cons p.1 p.2.1, by simpa [hrg] using p.2.2⟩,
    fun f ↦ Subtype.ext (hc f.1), fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩

private lemma card_cartesian_prefix_miss {F τ : Type*} {κ ι : τ → Type*} [Field F] [Fintype τ]
    [DecidableEq τ] [∀ t, Fintype (ι t)] (G : ∀ t : τ, Matrix (κ t) (ι t) F) (j : τ) (i : ι j)
    (r : ℕ) :
    (Nat.card {f : Fin r → Σ t : τ, ι t // (cartesianGeneratorMatrix G).col ⟨j, i⟩ ∉
        spanCols (cartesianGeneratorMatrix G) (Set.range f)} : ℝ) =
      ∑ z ∈ Finset.range (r + 1), (r.choose z : ℝ) *
        (Nat.card {g : Fin z → ι j // (G j).col i ∉ spanCols (G j) (Set.range g)} : ℝ) *
        ((Fintype.card (Σ t : τ, ι t) - Fintype.card (ι j) : ℕ) : ℝ) ^ (r - z) := by
  classical
  let N (T : Set (ι j)) (k : ℕ) : ℝ := Fintype.card {f : Fin k → Σ t : τ, ι t //
    (G j).col i ∉ spanCols (G j) (T ∪ {a : ι j | (⟨j, a⟩ : Σ t : τ, ι t) ∈ Set.range f})}
  let M (T : Set (ι j)) (z : ℕ) : ℝ := Fintype.card {g : Fin z → ι j //
    (G j).col i ∉ spanCols (G j) (T ∪ Set.range g)}
  let b : ℝ := ((Fintype.card (Σ t : τ, ι t) - Fintype.card (ι j) : ℕ) : ℝ)
  have hmain : ∀ k (T : Set (ι j)), N T k =
      ∑ z ∈ Finset.range (k + 1), (k.choose z : ℝ) * M T z * b ^ (k - z) := by
    intro k; induction k with
    | zero =>
      intro T; dsimp only [N, M]; rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      norm_cast; exact Fintype.card_congr ⟨fun f ↦ ⟨Fin.elim0, by simpa [Set.range_eq_empty] using
        f.2⟩, fun g ↦ ⟨Fin.elim0, by simpa [Set.range_eq_empty] using g.2⟩, fun _ ↦ Subtype.ext
        (funext fun k ↦ Fin.elim0 k), fun _ ↦ Subtype.ext (funext fun k ↦ Fin.elim0 k)⟩
    | succ k ih =>
      intro T; let ins (x : Σ t : τ, ι t) : ℝ := Fintype.card {f : Fin k → Σ t : τ, ι t //
        (G j).col i ∉ spanCols (G j) (T ∪ {c | (⟨j, c⟩ : Σ t, ι t) ∈ insert x (Set.range f)})}
      have hU a (U : Set (ι j)) : T ∪ insert a U = insert a T ∪ U := by
        ext x; simp [Set.mem_insert_iff]; tauto
      have hsplit : N T (k + 1) = ∑ t : τ, ∑ a : ι t, ins ⟨t, a⟩ := by
        dsimp only [N, ins]; rw [card_fin_succ_range k fun S ↦
          (G j).col i ∉ spanCols (G j) (T ∪ {a | (⟨j, a⟩ : Σ t, ι t) ∈ S}),
          Nat.cast_sum, Fintype.sum_sigma]
      have hneq {t : τ} (ht : t ≠ j) (a : ι t) : ins ⟨t, a⟩ = N T k := by
        dsimp only [N, ins]; norm_cast
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [ht.symm])
      have htj (a : ι j) : ins ⟨j, a⟩ = N (insert a T) k := by
        dsimp only [N, ins]; norm_cast
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
        have hs : {c | (⟨j, c⟩ : Σ t, ι t) ∈ insert ⟨j, a⟩ (Set.range f)} =
            insert a {c | (⟨j, c⟩ : Σ t, ι t) ∈ Set.range f} := by ext c; simp
        rw [hs, hU]
      have hb_sum : ∑ t ∈ Finset.univ.erase j, ((Fintype.card (ι t) : ℕ) : ℝ) = b := by
        dsimp only [b]; rw [Fintype.card_sigma]; exact_mod_cast Nat.eq_sub_of_add_eq'
          (Finset.add_sum_erase Finset.univ (fun t ↦ Fintype.card (ι t)) (Finset.mem_univ j))
      have hMsucc (z : ℕ) : ∑ a : ι j, M (insert a T) z = M T (z + 1) := by
        dsimp only [M]; norm_cast; symm
        rw [card_fin_succ_range z fun S ↦ (G j).col i ∉ spanCols (G j) (T ∪ S)]
        exact Finset.sum_congr rfl fun a _ ↦
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [hU])
      rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp_rw [htj, ih, Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun a _ ↦
        hneq (Finset.ne_of_mem_erase ht) a, ih T]; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hMsucc, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.sum_mul, hb_sum, Finset.mul_sum]
      have hsh : ∑ z ∈ Finset.range (k + 1), b * ((k.choose z : ℝ) * M T z * b ^ (k - z)) =
          ∑ z ∈ Finset.range (k + 1), (k.choose z : ℝ) * M T z * b ^ (k + 1 - z) :=
        Finset.sum_congr rfl fun z hz ↦ by
          rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)), pow_succ]; ring
      rw [hsh, Finset.sum_range_succ, Finset.sum_range_succ' _ k, Finset.sum_range_succ (fun z ↦
        ((k + 1).choose z : ℝ) * M T z * b ^ (k + 1 - z)), Finset.sum_range_succ' _ k]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        pow_zero, mul_one, Nat.sub_zero]
      have hmid : ∑ m ∈ Finset.range k, ((k.choose (m + 1) : ℝ) * M T (m + 1) *
          b ^ (k + 1 - (m + 1)) + (k.choose m : ℝ) * M T (m + 1) * b ^ (k - m)) =
          ∑ m ∈ Finset.range k, ((k + 1).choose (m + 1) : ℝ) * M T (m + 1) *
            b ^ (k + 1 - (m + 1)) := Finset.sum_congr rfl fun m _ ↦ by
        rw [Nat.add_sub_add_right k 1 m, Nat.choose_succ_succ k m, Nat.cast_add]; ring
      rw [Finset.sum_add_distrib] at hmid; linear_combination hmid
  have h1 : (Nat.card {f : Fin r → Σ t : τ, ι t // (cartesianGeneratorMatrix G).col ⟨j, i⟩ ∉
        spanCols (cartesianGeneratorMatrix G) (Set.range f)} : ℝ) = N ∅ r := by
    dsimp only [N]; norm_cast; exact Nat.card_eq_fintype_card.trans (Fintype.card_congr
      (Equiv.subtypeEquivRight fun _ ↦ by
        rw [cartesianGeneratorMatrix_col_mem_spanCols_iff, Set.empty_union]))
  have h2 (z : ℕ) : (Nat.card {g : Fin z → ι j // (G j).col i ∉ spanCols (G j) (Set.range g)} :
        ℝ) = M ∅ z := by
    dsimp only [M]; norm_cast; exact Nat.card_eq_fintype_card.trans
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by rw [Set.empty_union]))
  simpa only [h1, h2] using hmain r ∅

private lemma probEvent_prefix_miss {F κ ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    (G : Matrix κ ι F) (j : ι) (z : ℕ) :
    probEvent ι {ω | ((z + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G (F ∙ G.col j) ω} =
      (Nat.card {g : Fin z → ι // G.col j ∉ spanCols G (Set.range g)} : ℝ) /
        (Fintype.card ι : ℝ) ^ z := by
  rw [succ_le_recoveryTimeSubspace_eq_prefix_event, probEvent_eq_card_div_pow z
      (fun f : Fin z → ι ↦ ¬ F ∙ G.col j ≤ spanCols G (Set.range f)), Nat.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ not_congr (Submodule.span_singleton_le_iff_mem _ _))]
  nth_rw 2 [Nat.card_eq_fintype_card]

/-- Proposition `\ref{prop:cart}` (`expTauTilde` evaluation): if each `C j` is recovery balanced
with equal code rate `R`, then every encoded strand `⟨j, i⟩` of `cartesianCode C` has expected
recovery time `|Σ t, ι t| * R`. -/
theorem expTauTilde_cartesianCode {F τ : Type*} {ι : τ → Type*} [Field F]
    [Fintype τ] [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
    {C : ∀ j : τ, TauCeti.LinearCode F (ι j)} (hbal : ∀ j : τ, IsRecoveryBalanced (C j))
    {R : ℝ} (hrate : ∀ j : τ, (Module.finrank F (C j) : ℝ) / (Fintype.card (ι j) : ℝ) = R)
    (j : τ) (i : ι j) :
    have _ : Nonempty (Σ t : τ, ι t) := ⟨⟨j, i⟩⟩
    expTauTilde (canonicalGeneratorMatrix (cartesianCode C)) ⟨j, i⟩ =
      (Fintype.card (Σ t : τ, ι t) : ℝ) * R := by
  classical
  let _ : Nonempty (Σ t : τ, ι t) := ⟨⟨j, i⟩⟩
  suffices h : expTauTilde (canonicalGeneratorMatrix (cartesianCode C)) ⟨j, i⟩ =
      (Fintype.card (Σ t : τ, ι t) : ℝ) * R from h
  let G := fun t ↦ canonicalGeneratorMatrix (C t); let Gx := cartesianGeneratorMatrix G
  have hG (t : τ) : (C t).IsGeneratorMatrix (G t) := canonicalGeneratorMatrix_isGeneratorMatrix _
  rw [expTauTilde_eq_of_isGeneratorMatrix (canonicalGeneratorMatrix_isGeneratorMatrix _)
    (isGeneratorMatrix_cartesianGeneratorMatrix hG)]
  let n := Fintype.card (Σ t : τ, ι t); let nj := Fintype.card (ι j)
  have hnj_le : nj ≤ n := by
    dsimp only [n, nj]; rw [Fintype.card_sigma]
    exact Finset.single_le_sum (f := fun t ↦ Fintype.card (ι t)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  have hnj_pos : (0 : ℝ) < nj := by exact_mod_cast (Fintype.card_pos : 0 < nj)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hnj_pos (by exact_mod_cast hnj_le)
  let p : ℝ := (nj : ℝ) / n; let x : ℝ := 1 - p
  have hp_pos : 0 < p := div_pos hnj_pos hn_pos; have hx1 : x < 1 := sub_lt_self 1 hp_pos
  have hx0 : 0 ≤ x := sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hnj_le))
  have hx_eq : x = ((n - nj : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hnj_le]; dsimp [x, p]; field_simp [hn_pos.ne']
  let c : ℕ → ℝ := fun z ↦ probEvent (ι j) {ω | ((z + 1 : ℕ) : ℕ∞) ≤ tauTilde (G j) i ω}
  have hWj : F ∙ (G j).col i ≤ spanCols (G j) Set.univ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (col_mem_spanCols (G j) (Set.mem_univ i))
  have hc_tsum : ∑' z : ℕ, c z = (Module.finrank F (C j) : ℝ) := by
    have h1 := (expRecoveryTimeSubspace_eq_tsum hWj).symm
    rw [← expRecoveryTime_def, ← expTauTilde_def, expTauTilde_eq_finrank_of_isRecoveryBalanced
      (hbal j) (hG j) i] at h1; simpa only [c, tauTilde_def, recoveryTime_def] using h1
  rw [expTauTilde_def, expRecoveryTime_def, expRecoveryTimeSubspace_eq_tsum
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (col_mem_spanCols Gx (Set.mem_univ ⟨j, i⟩)))]
  let Fterm : ℕ → ℕ → ℝ := fun z m ↦ ((m + z).choose z : ℝ) * x ^ m * (p ^ z * c z)
  have hF_row (z : ℕ) : Summable (Fterm z) ∧ ∑' m : ℕ, Fterm z m = c z / p := by
    have hg := tsum_choose_add_mul_pow_eq z hx0 hx1; refine ⟨hg.1.mul_right _, ?_⟩
    rw [tsum_mul_right, hg.2]; dsimp [x]; rw [sub_sub_cancel, pow_succ', inv_pow]
    field_simp [hp_pos.ne']
  have hF_prod : Summable (Function.uncurry Fterm) :=
    (summable_prod_of_nonneg fun ⟨z, m⟩ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hx0 m)) (mul_nonneg (pow_nonneg hp_pos.le z) (probEvent_nonneg _))).mpr
      ⟨fun z ↦ (hF_row z).1, by simpa only [Function.uncurry_apply_pair, fun z ↦ (hF_row z).2, c,
        tauTilde_def, recoveryTime_def] using
        (summable_probEvent_succ_le_recoveryTimeSubspace hWj).div_const p⟩
  have hprob_r (r : ℕ) : probEvent (Σ t : τ, ι t)
      {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace Gx (F ∙ Gx.col ⟨j, i⟩) ω} =
        ∑ z ∈ Finset.range (r + 1), Fterm z (r - z) := by
    rw [probEvent_prefix_miss Gx ⟨j, i⟩ r, card_cartesian_prefix_miss G j i r, Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzr : z ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    have hpow : (n : ℝ) ^ r = (n : ℝ) ^ z * (n : ℝ) ^ (r - z) := by
      rw [← pow_add, Nat.add_sub_cancel' hzr]
    have hcz : c z =
        (Nat.card {g : Fin z → ι j // (G j).col i ∉ spanCols (G j) (Set.range g)} : ℝ) /
          (nj : ℝ) ^ z := by
      simpa only [c, tauTilde_def, recoveryTime_def] using probEvent_prefix_miss (G j) i z
    dsimp only [Fterm, n, nj]
    rw [Nat.sub_add_cancel hzr, hcz, hx_eq, hpow, div_pow, div_pow]
    dsimp only [n, nj]; field_simp [hn_pos.ne', hnj_pos.ne']
  have htsum_diag : (∑' r : ℕ, ∑ kl ∈ Finset.antidiagonal r, Fterm kl.1 kl.2) =
      ∑' p : ℕ × ℕ, Function.uncurry Fterm p := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (Function.uncurry Fterm)]
    conv_lhs => congr; ext r; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_prod).tsum_sigma'
      fun _ ↦ (hasSum_fintype _).summable).symm
  simp_rw [hprob_r, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ Fterm]
  rw [htsum_diag, hF_prod.tsum_prod' fun z ↦ (hF_row z).1]; simp_rw [Function.uncurry_apply_pair,
    fun z ↦ (hF_row z).2, div_eq_mul_inv, tsum_mul_right, hc_tsum, ← hrate j]
  dsimp only [p, n, nj]; field_simp [hn_pos.ne', hnj_pos.ne']

/-- Proposition `\ref{prop:cart}`: the Cartesian product of recovery-balanced codes of equal code
rate is recovery balanced. -/
theorem isRecoveryBalanced_cartesianCode {F τ : Type*} {ι : τ → Type*} [Field F]
    [Finite τ] [Nonempty τ] [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
    {C : ∀ j : τ, TauCeti.LinearCode F (ι j)} (hbal : ∀ j : τ, IsRecoveryBalanced (C j))
    {R : ℝ} (hrate : ∀ j : τ, (Module.finrank F (C j) : ℝ) / (Fintype.card (ι j) : ℝ) = R) :
    have _ : Nonempty (Σ t : τ, ι t) :=
      Nonempty.elim ‹Nonempty τ› fun t ↦ Nonempty.elim (‹∀ j, Nonempty (ι j)› t) fun x ↦ ⟨⟨t, x⟩⟩
    IsRecoveryBalanced (cartesianCode C) := by
  have _ := Fintype.ofFinite τ; have _ : Nonempty (Σ t : τ, ι t) :=
    Nonempty.elim ‹Nonempty τ› fun t ↦ Nonempty.elim (‹∀ j, Nonempty (ι j)› t) fun x ↦ ⟨⟨t, x⟩⟩
  suffices h : IsRecoveryBalanced (cartesianCode C) from h
  rw [isRecoveryBalanced_def]; intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [expTauTilde_cartesianCode hbal hrate j₁ i₁, expTauTilde_cartesianCode hbal hrate j₂ i₂]

private lemma isRecoveryBalanced_reindex {F α β : Type*} [Field F] [Finite α] [Nonempty α]
    [Finite β] [Nonempty β] {D : TauCeti.LinearCode F β} (e : α ≃ β)
    (hD : IsRecoveryBalanced D) : IsRecoveryBalanced (TauCeti.reindex D e) :=
  isRecoveryBalanced_of_monomial_rescale e (fun _ ↦ 1) (fun w ↦ by
    simp only [Units.val_one, inv_one, one_mul, TauCeti.mem_reindex]
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ by convert hx using 1; ext q; simpa using (hxw (e.symm q)).symm,
      fun hw ↦ ⟨fun q ↦ w (e.symm q), hw, fun p ↦ by simp⟩⟩) hD

private abbrev directSumBlock.{u, v} (ι₁ : Type u) (ι₂ : Type v) (b : Bool) : Type (max u v) :=
  cond b (ULift.{u, v} ι₂) (ULift.{v, u} ι₁)
private local instance instFintypeDirectSumBlock.{u, v} (ι₁ : Type u) (ι₂ : Type v)
    [Fintype ι₁] [Fintype ι₂] : ∀ b : Bool, Fintype (directSumBlock ι₁ ι₂ b)
  | false => (inferInstance : Fintype (ULift.{v, u} ι₁))
  | true => (inferInstance : Fintype (ULift.{u, v} ι₂))
private local instance instNonemptyDirectSumBlock.{u, v} (ι₁ : Type u) (ι₂ : Type v)
    [Nonempty ι₁] [Nonempty ι₂] : ∀ b : Bool, Nonempty (directSumBlock ι₁ ι₂ b)
  | false => (inferInstance : Nonempty (ULift.{v, u} ι₁))
  | true => (inferInstance : Nonempty (ULift.{u, v} ι₂))

/-- Direct-sum specialization of Proposition `\ref{prop:cart}`: if `C₁` and `C₂` are recovery
balanced of equal code rate, then `Submodule.directSum C₁ C₂` is recovery balanced. -/
theorem isRecoveryBalanced_directSum.{u, v} {F : Type*} {ι₁ : Type u} {ι₂ : Type v} [Field F]
    [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    {C₁ : TauCeti.LinearCode F ι₁} {C₂ : TauCeti.LinearCode F ι₂}
    (h₁ : IsRecoveryBalanced C₁) (h₂ : IsRecoveryBalanced C₂)
    (hrate : (Module.finrank F C₁ : ℝ) / (Fintype.card ι₁ : ℝ) =
      (Module.finrank F C₂ : ℝ) / (Fintype.card ι₂ : ℝ)) :
    IsRecoveryBalanced (Submodule.directSum C₁ C₂) := by
  have _ : Nonempty (Σ b : Bool, directSumBlock ι₁ ι₂ b) :=
    Nonempty.elim ‹Nonempty ι₁› fun x ↦ ⟨⟨false, ⟨x⟩⟩⟩
  let CB : ∀ b : Bool, TauCeti.LinearCode F (directSumBlock ι₁ ι₂ b)
    | false => TauCeti.reindex C₁ Equiv.ulift.{v, u}
    | true => TauCeti.reindex C₂ Equiv.ulift.{u, v}
  have hrateB (b : Bool) : (Module.finrank F ↥(CB b) : ℝ) / (Fintype.card
      (directSumBlock ι₁ ι₂ b) : ℝ) = (Module.finrank F ↥C₁ : ℝ) / (Fintype.card ι₁ : ℝ) := by
    cases b <;> simp [CB, TauCeti.finrank_reindex, hrate]
  let eSum := (Equiv.sumCongr Equiv.ulift.{v, u}.symm Equiv.ulift.{u, v}.symm).trans
    (Equiv.sumEquivSigmaBool (ULift.{v, u} ι₁) (ULift.{u, v} ι₂))
  refine isRecoveryBalanced_of_monomial_rescale eSum (fun _ ↦ 1) (fun w ↦ ?_)
    (isRecoveryBalanced_cartesianCode (fun b ↦ match b with
      | false => isRecoveryBalanced_reindex _ h₁ | true => isRecoveryBalanced_reindex _ h₂) hrateB)
  rw [Submodule.mem_directSum_iff, mem_cartesianCode_iff]
  refine ⟨fun ⟨h1, h2⟩ b ↦ match b with
    | false => by simpa [CB, TauCeti.mem_reindex, eSum] using ⟨fun i ↦ w (.inl i), h1, fun _ ↦ rfl⟩
    | true => by simpa [CB, TauCeti.mem_reindex, eSum] using ⟨fun j ↦ w (.inr j), h2, fun _ ↦ rfl⟩,
    fun hw ↦ ?_⟩
  obtain ⟨x1, hx1, hw1⟩ := TauCeti.mem_reindex.mp (hw false)
  obtain ⟨x2, hx2, hw2⟩ := TauCeti.mem_reindex.mp (hw true)
  exact ⟨by convert hx1 using 1; ext i; simpa [eSum, Equiv.sumEquivSigmaBool, Equiv.ulift]
      using (hw1 ⟨i⟩).symm,
    by convert hx2 using 1; ext j; simpa [eSum, Equiv.sumEquivSigmaBool, Equiv.ulift]
      using (hw2 ⟨j⟩).symm⟩

end CartesianProduct

section ExampleSummi

local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Generator matrix `G` of the `[9, 4]_13` Tamo–Barg locally recoverable code. -/
def exSummiGen : Matrix (Fin 4) (Fin 9) (ZMod 13) :=
  Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 3, 9, 2, 6, 5, 4, 12, 10],
    ![1, 1, 1, 8, 8, 8, 12, 12, 12], ![1, 3, 9, 3, 9, 1, 9, 1, 3]]

/-- Definitional expansion of `exSummiGen`. -/
theorem exSummiGen_def : exSummiGen = Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 3, 9, 2, 6, 5, 4, 12, 10], ![1, 1, 1, 8, 8, 8, 12, 12, 12],
    ![1, 3, 9, 3, 9, 1, 9, 1, 3]] := by rw [exSummiGen]

/-- Entry evaluation lemma for `exSummiGen`. -/
@[simp]
theorem exSummiGen_apply (r : Fin 4) (j : Fin 9) :
    exSummiGen r j = (![![1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 3, 9, 2, 6, 5, 4, 12, 10],
      ![1, 1, 1, 8, 8, 8, 12, 12, 12], ![1, 3, 9, 3, 9, 1, 9, 1, 3]] :
      Fin 4 → Fin 9 → ZMod 13) r j := by rw [exSummiGen_def, Matrix.of_apply]

/-- The `[9, 4]_13` Tamo–Barg locally recoverable code `exSummiCode` of Example `\ref{ex:summi}`. -/
noncomputable def exSummiCode : TauCeti.LinearCode (ZMod 13) (Fin 9) := exSummiGen.generatedBy

/-- Definitional expansion of `exSummiCode`. -/
theorem exSummiCode_def : exSummiCode = exSummiGen.generatedBy := by rw [exSummiCode]

private def xS : Fin 9 → ZMod 13 := ![1, 3, 9, 2, 6, 5, 4, 12, 10]
private def blkC : Fin 3 → ZMod 13 := ![1, 8, 12]
private def blkIdx (j : Fin 9) : Fin 3 := ⟨j.1 / 3, by omega⟩
private def blkElem (b m : Fin 3) : Fin 9 := ⟨3 * b.1 + m.1, by omega⟩
private def blkSet (b : Fin 3) : Finset (Fin 9) := Finset.univ.filter fun j ↦ blkIdx j = b
private lemma xS_inj : Function.Injective xS := by decide
private lemma blkElem_mod (j : Fin 9) : blkElem (blkIdx j) ⟨j.1 % 3, by omega⟩ = j := by
  ext; simp [blkElem, blkIdx]; omega
private lemma blk_erase_card (i : Fin 9) : ((blkSet (blkIdx i)).erase i).card = 2 := by
  fin_cases i <;> decide
private lemma exSummiGen_eq_pow : ∀ j : Fin 9, exSummiGen 0 j = 1 ∧ exSummiGen 1 j = xS j ∧
    exSummiGen 2 j = blkC (blkIdx j) ∧ xS j ^ 3 = blkC (blkIdx j) ∧
    exSummiGen 3 j = xS j ^ 4 := by rw [exSummiGen_def]; decide

private lemma col_dot_eq (v : Fin 4 → ZMod 13) (j : Fin 9) : exSummiGen.col j ⬝ᵥ v =
    (v 0 + v 2 * blkC (blkIdx j)) + (v 1 + v 3 * blkC (blkIdx j)) * xS j := by
  have h := exSummiGen_eq_pow j; simp only [dotProduct, Fin.sum_univ_four, Matrix.col_apply,
    h.1, h.2.1, h.2.2.1, h.2.2.2.2, ← h.2.2.2.1]; ring

private lemma col_dot_vanish_blk {v : Fin 4 → ZMod 13} {b : Fin 3} {j₁ j₂ : Fin 9}
    (hj₁ : j₁ ∈ blkSet b) (hj₂ : j₂ ∈ blkSet b) (hne : j₁ ≠ j₂)
    (hv₁ : exSummiGen.col j₁ ⬝ᵥ v = 0) (hv₂ : exSummiGen.col j₂ ⬝ᵥ v = 0) :
    ∀ j ∈ blkSet b, exSummiGen.col j ⬝ᵥ v = 0 := by
  rw [col_dot_eq, (Finset.mem_filter.mp hj₁).2] at hv₁
  rw [col_dot_eq, (Finset.mem_filter.mp hj₂).2] at hv₂
  have hB : v 1 + v 3 * blkC b = 0 := (mul_eq_zero.mp
    (by linear_combination hv₁ - hv₂)).resolve_right (sub_ne_zero.mpr (xS_inj.ne hne))
  intro j hj; rw [col_dot_eq, (Finset.mem_filter.mp hj).2,
    (by linear_combination hv₁ - xS j₁ * hB : v 0 + v 2 * blkC b = 0), hB, zero_mul, add_zero]

private lemma col_dot_eq_zero_of_five {v : Fin 4 → ZMod 13} {T : Finset (Fin 9)} (hT : 5 ≤ T.card)
    (hvan : ∀ j ∈ T, exSummiGen.col j ⬝ᵥ v = 0) : v = 0 := by
  let p : Polynomial (ZMod 13) := Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
    Polynomial.C (v 2) * Polynomial.X ^ 3 + Polynomial.C (v 3) * Polynomial.X ^ 4
  have hdeg : p.natDegree ≤ 4 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    have : N ≠ 0 ∧ N ≠ 1 ∧ N ≠ 3 ∧ N ≠ 4 := by omega
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, this.1, this.2.1, this.2.2.1, this.2.2.2, ↓reduceIte, add_zero]
  have hpv (j : Fin 9) : p.eval (xS j) = exSummiGen.col j ⬝ᵥ v := by
    have h := exSummiGen_eq_pow j; simp only [p, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, dotProduct, Fin.sum_univ_four,
      Matrix.col_apply, h.1, h.2.1, h.2.2.1, ← h.2.2.2.1, h.2.2.2.2]; ring
  have hp0 : p = 0 := by_contra fun hp0 ↦ by
    have hle := Finset.card_le_card_of_injOn xS (fun j hj ↦ Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hp0).mpr (by rw [Polynomial.IsRoot, hpv, hvan j hj])))
      fun _ _ _ _ h ↦ xS_inj h
    have := hT.trans (hle.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)))
    omega
  ext r; have hc k := congrArg (fun q : Polynomial (ZMod 13) ↦ q.coeff k) hp0; fin_cases r <;>
    [simpa [p] using hc 0; simpa [p] using hc 1; simpa [p] using hc 3; simpa [p] using hc 4]

private def blkWit (b : Fin 3) (r : Fin 9) : Fin 4 → ZMod 13 :=
  ![blkC b * xS r, -blkC b, -xS r, 1]
private lemma blkWit_spec : ∀ (b : Fin 3) (r i : Fin 9),
    ((blkIdx i = b ∨ i = r) → exSummiGen.col i ⬝ᵥ blkWit b r = 0) ∧
    (b ≠ blkIdx i → r ≠ i → exSummiGen.col i ⬝ᵥ blkWit b r ≠ 0) := by rw [exSummiGen_def]; decide
private def triWit (j₀ j₁ j₂ : Fin 9) : Fin 4 → ZMod 13 :=
  let a := xS j₀; let b := xS j₁; let c := xS j₂
  let s₁ := a + b + c; let s₂ := a * b + b * c + c * a; let s₃ := a * b * c
  ![-s₂ * s₃, s₂ ^ 2 - s₁ * s₃, s₂ - s₁ ^ 2, s₁]
private lemma triWit_spec : ∀ (a b c : Fin 3) (i : Fin 9),
    ((i = blkElem 0 a ∨ i = blkElem 1 b ∨ i = blkElem 2 c) →
      exSummiGen.col i ⬝ᵥ triWit (blkElem 0 a) (blkElem 1 b) (blkElem 2 c) = 0) ∧
    (blkElem 0 a ≠ i → blkElem 1 b ≠ i → blkElem 2 c ≠ i →
      exSummiGen.col i ⬝ᵥ triWit (blkElem 0 a) (blkElem 1 b) (blkElem 2 c) ≠ 0) := by
  rw [exSummiGen_def]; decide
private lemma blk_pick {S : Finset (Fin 9)} {i : Fin 9} (hiS : i ∉ S)
    (h1 : ∀ b : Fin 3, (S ∩ blkSet b).card ≤ 1) (t : Fin 3) :
    ∃ m : Fin 3, blkElem t m ≠ i ∧ ∀ j ∈ S, blkIdx j = t → j = blkElem t m := by
  by_cases hne : ∃ j ∈ S, blkIdx j = t
  · obtain ⟨j, hjS, hjt⟩ := hne
    have hj_eq : blkElem t ⟨j.1 % 3, by omega⟩ = j := hjt ▸ blkElem_mod j
    exact ⟨⟨j.1 % 3, by omega⟩, fun h ↦ hiS ((hj_eq ▸ h) ▸ hjS), fun j' hj' hjt' ↦
      (Finset.card_le_one.mp (h1 t) j' (by simp [blkSet, hj', hjt']) j
        (by simp [blkSet, hjS, hjt])).trans hj_eq.symm⟩
  · by_cases h0 : blkElem t 0 = i
    · exact ⟨1, fun h ↦ by have := h0.trans h.symm; simp [blkElem, Fin.ext_iff] at this,
        fun j hj hjt ↦ absurd ⟨j, hj, hjt⟩ hne⟩
    · exact ⟨0, h0, fun j hj hjt ↦ absurd ⟨j, hj, hjt⟩ hne⟩

private lemma exSummiGen_col_mem_spanCols_iff (i : Fin 9) (S : Finset (Fin 9)) :
    exSummiGen.col i ∈ spanCols exSummiGen (S : Set (Fin 9)) ↔ i ∈ S ∨
      (blkSet (blkIdx i)).erase i ⊆ S ∨ 5 ≤ S.card ∨
        (S.card = 4 ∧ ¬ ∃ b : Fin 3, blkSet b ⊆ S) := by
  classical
  have hdual k : exSummiGen.col k ∈ spanCols exSummiGen (S : Set (Fin 9)) ↔ ∀ v : Fin 4 → ZMod 13,
      (∀ j ∈ S, exSummiGen.col j ⬝ᵥ v = 0) → exSummiGen.col k ⬝ᵥ v = 0 := by
    rw [← Submodule.euclideanDual_euclideanDual (spanCols exSummiGen _),
      Submodule.mem_euclideanDual]
    simp [spanCols_def, Submodule.mem_euclideanDual_span, dotProduct_comm]
  constructor
  · intro hmem; by_contra hfail; push Not at hfail; obtain ⟨hiS, hblk, _, h4⟩ := hfail
    have hblk1 : (S ∩ blkSet (blkIdx i)).card ≤ 1 := by_contra fun hgt ↦ hblk <|
      (Finset.eq_of_subset_of_card_le (fun y hy ↦ Finset.mem_erase.mpr ⟨fun (h : y = i) ↦ hiS
        (h ▸ (Finset.mem_inter.mp hy).1), (Finset.mem_inter.mp hy).2⟩)
        (by have := blk_erase_card i; omega)).symm.trans_subset Finset.inter_subset_left
    by_cases hex2 : ∃ b : Fin 3, 2 ≤ (S ∩ blkSet b).card
    · obtain ⟨b, hb2⟩ := hex2; have hbi : b ≠ blkIdx i := fun h ↦ by rw [h] at hb2; omega
      have hdiff : (S \ blkSet b).card ≤ 1 := by_contra fun h2 ↦ by
        have := Finset.card_sdiff_add_card_inter S (blkSet b); obtain ⟨b', hb'⟩ := h4 (by omega)
        have hb3 : (blkSet b').card = 3 := by fin_cases b' <;> decide
        rcases eq_or_ne b' b with rfl | hbb'
        · have := Finset.card_le_card (Finset.subset_inter hb' Finset.Subset.rfl); omega
        · have := Finset.card_le_card (s := blkSet b') (t := S \ blkSet b) fun x hx ↦
            Finset.mem_sdiff.mpr ⟨hb' hx, fun hxb ↦ hbb' ((Finset.mem_filter.mp hx).2.symm.trans
              (Finset.mem_filter.mp hxb).2)⟩; omega
      obtain ⟨r, hr⟩ := Finset.card_le_one_iff_subset_singleton.mp hdiff
      let r' := if r = i then (if i = 0 then (1 : Fin 9) else 0) else r
      refine (blkWit_spec b r' i).2 hbi (by dsimp [r']; split_ifs <;> omega) ((hdual i).mp hmem
        (blkWit b r') fun j hj ↦ (blkWit_spec b r' j).1 ?_)
      exact if hjb : j ∈ blkSet b then Or.inl (Finset.mem_filter.mp hjb).2 else Or.inr (by
        have hjr := Finset.mem_singleton.mp (hr (Finset.mem_sdiff.mpr ⟨hj, hjb⟩))
        rcases eq_or_ne r i with rfl | hri <;>
          [exact absurd (hjr ▸ hj) hiS; simp [r', hri, hjr]])
    · have h1 t : (S ∩ blkSet t).card ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp (not_exists.mp hex2 t))
      obtain ⟨a, ha, haS⟩ := blk_pick hiS h1 0; obtain ⟨b, hb, hbS⟩ := blk_pick hiS h1 1
      obtain ⟨c, hc, hcS⟩ := blk_pick hiS h1 2
      refine (triWit_spec a b c i).2 ha hb hc ((hdual i).mp hmem _ fun j hj ↦
        (triWit_spec a b c j).1 ?_)
      rcases (by omega : blkIdx j = 0 ∨ blkIdx j = 1 ∨ blkIdx j = 2) with h | h | h <;>
        [exact Or.inl (haS j hj h); exact Or.inr (Or.inl (hbS j hj h));
         exact Or.inr (Or.inr (hcS j hj h))]
  · rintro (hiS | hblk | h5 | ⟨h4, hno⟩)
    · exact col_mem_spanCols exSummiGen hiS
    · rw [hdual]; intro v hv; obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp
        (by have := blk_erase_card i; omega : 1 < ((blkSet (blkIdx i)).erase i).card)
      exact col_dot_vanish_blk (Finset.mem_erase.mp hj₁).2 (Finset.mem_erase.mp hj₂).2 hne
        (hv j₁ (hblk hj₁)) (hv j₂ (hblk hj₂)) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    · rw [hdual]; intro v hv; rw [col_dot_eq_zero_of_five h5 hv]; simp
    · rw [hdual]; intro v hv
      have hle : S.card ≤ ∑ b : Fin 3, (S ∩ blkSet b).card := (Finset.card_le_card fun j hj ↦
        Finset.mem_biUnion.mpr ⟨blkIdx j, Finset.mem_univ _, (Finset.mem_inter.mpr ⟨hj,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ :
          j ∈ S ∩ blkSet (blkIdx j))⟩).trans Finset.card_biUnion_le
      obtain ⟨b, hb2⟩ : ∃ b : Fin 3, 2 ≤ (S ∩ blkSet b).card := by_contra fun h ↦ by
        have hlt b := Nat.lt_succ_iff.mp (not_le.mp (not_exists.mp h b))
        rw [Fin.sum_univ_three] at hle; have := hlt 0; have := hlt 1; have := hlt 2; omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (S ∩ blkSet b).card)
      have hvan := col_dot_vanish_blk (Finset.mem_inter.mp hj₁).2 (Finset.mem_inter.mp hj₂).2 hne
        (hv j₁ (Finset.mem_inter.mp hj₁).1) (hv j₂ (Finset.mem_inter.mp hj₂).1)
      obtain ⟨k, hkb, hkS⟩ := Finset.not_subset.mp fun h ↦ hno ⟨b, h⟩
      rw [col_dot_eq_zero_of_five (by rw [Finset.card_insert_of_notMem hkS, h4]) fun j hj ↦
        (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hvan k hkb) (hv j)]; simp

private def blockEquiv : Fin 9 ≃ Fin 3 × Fin 3 :=
  ⟨fun j ↦ (blkIdx j, ⟨j.1 % 3, by omega⟩), fun p ↦ blkElem p.1 p.2, blkElem_mod, fun ⟨_, _⟩ ↦
    Prod.ext (Fin.ext (by dsimp [blkIdx, blkElem]; omega)) (Fin.ext (by dsimp [blkElem]; omega))⟩
private def swapPerm (i i' : Fin 9) : Equiv.Perm (Fin 9) := blockEquiv.trans
  ((Equiv.prodCongr (Equiv.swap (blkIdx i) (blkIdx i'))
    (Equiv.swap (blockEquiv i).2 (blockEquiv i').2)).trans blockEquiv.symm)

/-- The `[9, 4]_13` Tamo–Barg code `exSummiCode` is recovery balanced. -/
theorem isRecoveryBalanced_exSummiCode : IsRecoveryBalanced exSummiCode := by
  classical
  have hsw : ∀ i i' : Fin 9, swapPerm i i' i = i' ∧
      ∀ j, blkIdx (swapPerm i i' j) = Equiv.swap (blkIdx i) (blkIdx i') (blkIdx j) := by decide
  refine isRecoveryBalanced_of_alphaTilde_const (Matrix.isGeneratorMatrix_generatedBy exSummiGen)
    fun i i' s _ ↦ ?_
  have hle (a b : Fin 9) : alphaTilde exSummiGen a s ≤ alphaTilde exSummiGen b s := by
    let π := swapPerm a b; let τ := Equiv.swap (blkIdx a) (blkIdx b)
    have himg (t : Fin 3) : (blkSet t).image π = blkSet (τ t) := by
      ext x; simp only [Finset.mem_image, blkSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; rw [(hsw a b).2, hy], fun hx ↦
        ⟨π.symm x, τ.injective (by rw [← (hsw a b).2, π.apply_symm_apply, hx]),
          π.apply_symm_apply x⟩⟩
    rw [alphaTilde_eq_card_finset, alphaTilde_eq_card_finset]
    refine Finset.card_le_card_of_injOn (fun S ↦ S.image π) (fun S hS ↦ ?_) fun _ _ _ _ h ↦
      Finset.ext fun x ↦ by simpa [π.injective.mem_finset_image] using congrArg (π x ∈ ·) h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    have hc : (S.image π).card = S.card := Finset.card_image_of_injective S π.injective
    refine ⟨⟨Finset.subset_univ _, hc.trans hS.1.2⟩, ?_⟩
    rw [exSummiGen_col_mem_spanCols_iff] at hS ⊢
    rcases hS.2 with ha | hb | h5 | ⟨hc4, hno⟩
    · exact Or.inl ((hsw a b).1 ▸ Finset.mem_image_of_mem π ha)
    · rw [← Finset.image_subset_image_iff π.injective, Finset.image_erase π.injective, himg,
        Equiv.swap_apply_left, (hsw a b).1] at hb; exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl (hc ▸ h5)))
    · exact Or.inr (Or.inr (Or.inr ⟨hc ▸ hc4, fun ⟨t', ht'⟩ ↦ hno ⟨τ.symm t',
        (Finset.image_subset_image_iff π.injective).mp (by simpa [himg] using ht')⟩⟩))
  exact le_antisymm (hle i i') (hle i' i)

/-- The `[9, 4, 6]_13` Reed–Solomon code `exSummiRS` with evaluation vector `(0, 1, ..., 8)`. -/
noncomputable def exSummiRS : TauCeti.LinearCode (ZMod 13) (Fin 9) :=
  TauCeti.reedSolomonCode (fun j : Fin 9 ↦ (j : ZMod 13)) 4

/-- Definitional expansion of `exSummiRS`. -/
theorem exSummiRS_def :
    exSummiRS = TauCeti.reedSolomonCode (fun j : Fin 9 ↦ (j : ZMod 13)) 4 := by rw [exSummiRS]

/-- The Reed–Solomon code `exSummiRS` is recovery balanced. -/
theorem isRecoveryBalanced_exSummiRS : IsRecoveryBalanced exSummiRS :=
  exSummiRS_def ▸ isRecoveryBalanced_of_isMDS
    (TauCeti.isMDS_reedSolomonCode (by decide) (by decide) (by decide))

/-- Systematic generator matrix (`7 × 9` over `ZMod 13`) of the sum `exSummiCode ⊔ exSummiRS`. -/
def exSummiSumGen : Matrix (Fin 7) (Fin 9) (ZMod 13) := Matrix.of fun r j ↦
  if j.1 < 7 then (if r.1 = j.1 then 1 else 0)
  else if j.1 = 7 then ![12, 7, 1, 10, 1, 12, 10] r else ![6, 9, 1, 3, 3, 2, 3] r

/-- Definitional expansion of `exSummiSumGen`. -/
theorem exSummiSumGen_def : exSummiSumGen = Matrix.of fun r j ↦
    if j.1 < 7 then (if r.1 = j.1 then 1 else 0)
    else if j.1 = 7 then ![12, 7, 1, 10, 1, 12, 10] r else ![6, 9, 1, 3, 3, 2, 3] r := by
  rw [exSummiSumGen]

/-- Entry evaluation lemma for `exSummiSumGen`. -/
@[simp]
theorem exSummiSumGen_apply (r : Fin 7) (j : Fin 9) : exSummiSumGen r j =
    if j.1 < 7 then (if r.1 = j.1 then 1 else 0)
    else if j.1 = 7 then ![12, 7, 1, 10, 1, 12, 10] r else ![6, 9, 1, 3, 3, 2, 3] r := by
  rw [exSummiSumGen_def, Matrix.of_apply]

private def sumA : Matrix (Fin 7) (Fin 2) (ZMod 13) := Matrix.of fun r j ↦
  if j = 0 then ![12, 7, 1, 10, 1, 12, 10] r else ![6, 9, 1, 3, 3, 2, 3] r
private def sumH : Matrix (Fin 2) (Fin 9) (ZMod 13) :=
  Matrix.of ![![1, 6, 12, 3, 12, 1, 3, 1, 0], ![7, 4, 12, 10, 10, 11, 10, 0, 1]]
private def witA : Matrix (Fin 7) (Fin 4) (ZMod 13) := Matrix.of ![![6, 7, 3, 11],
  ![11, 3, 1, 11], ![6, 8, 1, 11], ![0, 6, 4, 3], ![0, 7, 5, 1], ![8, 9, 3, 6], ![9, 12, 9, 9]]
private def witB : Matrix (Fin 7) (Fin 4) (ZMod 13) := Matrix.of ![![0, 5, 10, 0],
  ![0, 7, 9, 9], ![0, 7, 0, 7], ![0, 2, 5, 1], ![0, 3, 12, 8], ![0, 11, 12, 12], ![0, 4, 4, 2]]
private def rsMat : Matrix (Fin 4) (Fin 9) (ZMod 13) := Matrix.of fun r j ↦ (j : ZMod 13) ^ r.1

private lemma generatedBy_exSummiSumGen_eq_checkedBy :
    exSummiSumGen.generatedBy = sumH.checkedBy := by
  have heq : (Matrix.fromCols (1 : Matrix (Fin 7) (Fin 7) (ZMod 13)) sumA).submatrix id
      (finSumFinEquiv (m := 7) (n := 2)).symm = exSummiSumGen := by rw [exSummiSumGen_def]; decide
  have hH : (Matrix.fromCols (-sumAᵀ) (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))).submatrix
      id (finSumFinEquiv (m := 7) (n := 2)).symm = sumH := by decide
  rw [← heq, ← hH]
  exact Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one_submatrix _ _

/-- The `[9, 7]_13` code generated by `exSummiSumGen` equals `exSummiCode ⊔ exSummiRS`. -/
theorem generatedBy_exSummiSumGen : exSummiSumGen.generatedBy = exSummiCode ⊔ exSummiRS := by
  have hrsCode : exSummiRS = rsMat.generatedBy := by
    rw [exSummiRS_def, TauCeti.reedSolomonCode_def, ← TauCeti.generatedBy_grsVandermonde,
      (by ext r j; simp [rsMat] :
        TauCeti.grsVandermonde (fun j : Fin 9 ↦ (j : ZMod 13)) 1 4 = rsMat)]
  have hmul : witA * exSummiGen + witB * rsMat = exSummiSumGen := by
    rw [exSummiGen_def, exSummiSumGen_def]; decide
  have hH : sumH * exSummiGen.transpose = 0 ∧ sumH * rsMat.transpose = 0 := by
    rw [exSummiGen_def]; decide
  refine le_antisymm (Matrix.generatedBy_le_iff.mpr fun r ↦ ?_)
    (generatedBy_exSummiSumGen_eq_checkedBy ▸ sup_le
      (exSummiCode_def ▸ Matrix.generatedBy_le_checkedBy_iff.mpr hH.1)
      (hrsCode ▸ Matrix.generatedBy_le_checkedBy_iff.mpr hH.2))
  have hrow : exSummiSumGen.row r = witA.row r ᵥ* exSummiGen + witB.row r ᵥ* rsMat := by
    ext j; simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct] using
      (congrFun (congrFun hmul r) j).symm
  exact hrow ▸ Submodule.add_mem _ (Submodule.mem_sup_left (exSummiCode_def ▸
    Matrix.mem_generatedBy_iff.mpr ⟨witA.row r, rfl⟩)) (Submodule.mem_sup_right
    (hrsCode ▸ Matrix.mem_generatedBy_iff.mpr ⟨witB.row r, rfl⟩))

private lemma sumH_col_3_eq_6 : sumH.col 3 = sumH.col 6 := by decide
private lemma sumH_det_ne_zero : ∀ l₁ l₂ : Fin 9, l₁ ≠ l₂ → ({l₁, l₂} : Finset (Fin 9)) ≠ {3, 6} →
    sumH 0 l₁ * sumH 1 l₂ - sumH 1 l₁ * sumH 0 l₂ ≠ 0 := by decide
private lemma card_univ_sdiff_erase {S : Finset (Fin 9)} {j : Fin 9} (hj : j ∉ S) :
    ((Finset.univ \ S).erase j).card + S.card = 8 := by
  have hpos : 0 < (Finset.univ \ S).card := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  rw [Finset.card_erase_of_mem (by simp [hj])]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hpos ⊢; omega

private lemma exSummiSumGen_col_mem_dual_iff {j : Fin 9} {S : Finset (Fin 9)} (hjS : j ∉ S) :
    exSummiSumGen.col j ∈ spanCols exSummiSumGen (S : Set (Fin 9)) ↔
      ∃ c : Fin 2 → ZMod 13, c ⬝ᵥ sumH.col j ≠ 0 ∧ ∀ l ≠ j, l ∉ S → c ⬝ᵥ sumH.col l = 0 := by
  have hdual : exSummiSumGen.generatedBy.euclideanDual = sumH.generatedBy := by
    rw [generatedBy_exSummiSumGen_eq_checkedBy, Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Submodule.euclideanDual_euclideanDual]
  have hvm (c : Fin 2 → ZMod 13) (l : Fin 9) : (c ᵥ* sumH) l = c ⬝ᵥ sumH.col l := by
    simp [Matrix.vecMul_apply]
  rw [spanCols_col_mem_iff_of_isGeneratorMatrix (Matrix.isGeneratorMatrix_generatedBy _) j]
  simp only [Finset.mem_coe, hjS, false_or, hdual, Matrix.mem_generatedBy_iff]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, hjx, hs⟩ ↦ ⟨c, by simpa [hvm] using Function.mem_support.mp hjx,
      fun l hlj hlS ↦ by_contra fun h0 ↦ hlS (Finset.mem_coe.mp (hs ⟨by simpa [hvm] using h0,
        hlj⟩))⟩, fun ⟨c, hcj, hcT⟩ ↦ ⟨c ᵥ* sumH, ⟨c, rfl⟩, by simpa [Function.mem_support, hvm]
      using hcj, fun l ⟨hl0, hlj⟩ ↦ by_contra fun hlS ↦ Function.mem_support.mp hl0
        (hvm c l ▸ hcT l hlj (mt Finset.mem_coe.mpr hlS))⟩⟩

private lemma exSummiSumGen_col_three_mem {S : Finset (Fin 9)} (h3 : (3 : Fin 9) ∉ S)
    (hmem : exSummiSumGen.col 3 ∈ spanCols exSummiSumGen (S : Set (Fin 9))) :
    (6 : Fin 9) ∈ S ∧ 7 ≤ S.card := by
  obtain ⟨c, hc3, hcT⟩ := (exSummiSumGen_col_mem_dual_iff h3).mp hmem
  refine ⟨by_contra fun h6S ↦ hc3 (sumH_col_3_eq_6 ▸ hcT 6 (by decide) h6S), by_contra fun hlt ↦ ?_⟩
  have hTcard := card_univ_sdiff_erase h3; obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp
    (by omega : 1 < ((Finset.univ \ S).erase 3).card)
  rcases Finset.mem_erase.mp ha with ⟨ha3, haS⟩; rcases Finset.mem_erase.mp hb with ⟨hb3, hbS⟩
  have hd := sumH_det_ne_zero a b hne fun heq ↦ (Finset.mem_insert.mp (heq ▸ by decide :
    (3 : Fin 9) ∈ ({a, b} : Finset (Fin 9)))).elim (fun h ↦ ha3 h.symm)
    fun h ↦ hb3 (Finset.mem_singleton.mp h).symm
  have h1 := hcT a ha3 (Finset.mem_sdiff.mp haS).2; have h2 := hcT b hb3 (Finset.mem_sdiff.mp hbS).2
  simp only [dotProduct, Fin.sum_univ_two, Matrix.col_apply] at h1 h2 hc3
  have hc0 : c 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination sumH 1 b * h1 - sumH 1 a * h2)).resolve_left hd
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -sumH 0 b * h1 + sumH 0 a * h2)).resolve_left hd
  exact hc3 (by simp [hc0, hc1])

private lemma exSummiSumGen_col_zero_mem_of_seven {T : Finset (Fin 9)} (h7 : 7 ≤ T.card) :
    exSummiSumGen.col 0 ∈ spanCols exSummiSumGen (T : Set (Fin 9)) := by
  by_cases h0 : (0 : Fin 9) ∈ T
  · exact col_mem_spanCols _ h0
  · rw [exSummiSumGen_col_mem_dual_iff h0]; have hTc := card_univ_sdiff_erase h0
    obtain ⟨l₀, hl₀⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (by omega : ((Finset.univ \ T).erase 0).card ≤ 1)
    let l₁ : Fin 9 := if l₀ = 0 then 1 else l₀
    have hl₁0 : l₁ ≠ 0 := by
      dsimp [l₁]; split_ifs with h
      · decide
      · exact h
    refine ⟨![-sumH 1 l₁, sumH 0 l₁], fun h ↦ sumH_det_ne_zero 0 l₁ hl₁0.symm (fun heq ↦
        absurd (heq ▸ by simp : (0 : Fin 9) ∈ ({3, 6} : Finset (Fin 9))) (by decide))
      (by simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.col_apply] at h; linear_combination -h), fun l hl0 hlT ↦ by
      have heq : l = l₀ := Finset.mem_singleton.mp (hl₀ (Finset.mem_erase.mpr
        ⟨hl0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlT⟩⟩))
      subst heq; simp [l₁, hl0, dotProduct, Fin.sum_univ_two]; ring⟩

/-- Coordinate `0` has strictly smaller expected recovery time than coordinate `3` in
`exSummiSumGen`. -/
theorem expTauTilde_exSummiSumGen_zero_lt_three :
    expTauTilde exSummiSumGen 0 < expTauTilde exSummiSumGen 3 := by
  classical
  have hle s : alphaTilde exSummiSumGen 3 s ≤ alphaTilde exSummiSumGen 0 s := by
    rw [alphaTilde_eq_card_finset, alphaTilde_eq_card_finset]
    let π : Equiv.Perm (Fin 9) := Equiv.swap 0 3
    refine Finset.card_le_card_of_injOn (fun S ↦ S.image π) (fun S hS ↦ ?_) fun _ _ _ _ h ↦
      Finset.ext fun x ↦ by simpa [π.injective.mem_finset_image] using congrArg (π x ∈ ·) h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    have hc : (S.image π).card = S.card := Finset.card_image_of_injective S π.injective
    refine ⟨⟨Finset.subset_univ _, hc.trans hS.1.2⟩, ?_⟩
    by_cases h3 : (3 : Fin 9) ∈ S
    · exact col_mem_spanCols _ (Finset.mem_image.mpr ⟨3, h3, by simp [π]⟩)
    · exact exSummiSumGen_col_zero_mem_of_seven (hc ▸ (exSummiSumGen_col_three_mem h3 hS.2).2)
  have hlt : alphaTilde exSummiSumGen 3 7 < alphaTilde exSummiSumGen 0 7 := by
    have h0 : (Finset.univ.powersetCard 7).filter (fun S : Finset (Fin 9) ↦
        exSummiSumGen.col 0 ∈ spanCols exSummiSumGen (S : Set (Fin 9))) =
        Finset.univ.powersetCard 7 := Finset.filter_eq_self.mpr fun S hS ↦
      exSummiSumGen_col_zero_mem_of_seven (Finset.mem_powersetCard.mp hS).2.ge
    rw [alphaTilde_eq_card_finset, alphaTilde_eq_card_finset, h0]
    refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
    have hS0 : (Finset.univ \ {3, 6} : Finset (Fin 9)) ∈ (Finset.univ.powersetCard 7).filter
        (fun S : Finset (Fin 9) ↦ exSummiSumGen.col 3 ∈ spanCols exSummiSumGen (S : Set (Fin 9))) :=
      by rw [heq]; decide
    exact (by decide : (6 : Fin 9) ∉ (Finset.univ \ {3, 6} : Finset (Fin 9)))
      (exSummiSumGen_col_three_mem (by decide) (Finset.mem_filter.mp hS0).2).1
  rw [expTauTilde_eq_harmonic_sub_sum_of_col_ne_zero exSummiSumGen
      (by rw [exSummiSumGen_def]; decide),
    expTauTilde_eq_harmonic_sub_sum_of_col_ne_zero exSummiSumGen
      (by rw [exSummiSumGen_def]; decide), Nat.card_eq_fintype_card, Fintype.card_fin]
  exact sub_lt_sub_left (Finset.sum_lt_sum (fun s _ ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hle s)) (Nat.cast_nonneg _)) ⟨7, by decide,
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (by norm_num [Nat.choose])⟩) _

/-- The sum `exSummiCode ⊔ exSummiRS` of two recovery-balanced codes is not recovery balanced. -/
theorem not_isRecoveryBalanced_exSummiCode_sup_exSummiRS :
    ¬ IsRecoveryBalanced (exSummiCode ⊔ exSummiRS) := fun hbal ↦
  expTauTilde_exSummiSumGen_zero_lt_three.ne ((isRecoveryBalanced_iff_of_isGeneratorMatrix (by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_exSummiSumGen])).mp hbal 0 3)

/-- Conditional dual intersection instance: under `RecoveryBalanceDualConjecture`,
`exSummiCode.euclideanDual` and `exSummiRS.euclideanDual` are recovery balanced while their
intersection is not. -/
theorem not_isRecoveryBalanced_euclideanDual_exSummiCode_inf_exSummiRS
    (hconj : RecoveryBalanceDualConjecture.{0, 0}) :
    IsRecoveryBalanced exSummiCode.euclideanDual ∧ IsRecoveryBalanced exSummiRS.euclideanDual ∧
      ¬ IsRecoveryBalanced (exSummiCode.euclideanDual ⊓ exSummiRS.euclideanDual) :=
  not_isRecoveryBalanced_inf_euclideanDual_of_sup hconj
    isRecoveryBalanced_exSummiCode isRecoveryBalanced_exSummiRS
    not_isRecoveryBalanced_exSummiCode_sup_exSummiRS

end ExampleSummi

section ClaimDualCounterexample

/-- Systematic `[4, 2]_2` generator matrix `[I_2 | I_2]` refuting the unqualified converse of
Claim `\ref{claim:dual}` for minimal recovery sets. -/
def claimDualCounterexampleGen : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 = j.1 % 2 then 1 else 0

/-- Definitional expansion of `claimDualCounterexampleGen`. -/
theorem claimDualCounterexampleGen_def : claimDualCounterexampleGen =
    Matrix.of fun i j ↦ if i.1 = j.1 % 2 then 1 else 0 := by rw [claimDualCounterexampleGen]

/-- Entry evaluation lemma for `claimDualCounterexampleGen`. -/
@[simp] theorem claimDualCounterexampleGen_apply (i : Fin 2) (j : Fin 4) :
    claimDualCounterexampleGen i j = if i.1 = j.1 % 2 then 1 else 0 := by
  rw [claimDualCounterexampleGen_def, Matrix.of_apply]

/-- All-ones dual codeword `![1, 1, 1, 1]` in
`claimDualCounterexampleGen.generatedBy.euclideanDual`. -/
def claimDualCounterexampleWord : Fin 4 → ZMod 2 := ![1, 1, 1, 1]

/-- Definitional expansion of `claimDualCounterexampleWord`. -/
theorem claimDualCounterexampleWord_def : claimDualCounterexampleWord = ![1, 1, 1, 1] := by
  rw [claimDualCounterexampleWord]

private lemma supp_claimDualWord : Function.support claimDualCounterexampleWord = Set.univ := by
  ext j; fin_cases j <;> simp [claimDualCounterexampleWord_def]

/-- `claimDualCounterexampleGen` is systematic on its first two coordinates. -/
theorem isSystematic_claimDualCounterexampleGen : IsSystematic claimDualCounterexampleGen := by
  rw [isSystematic_def]; refine ⟨by decide, ?_⟩
  rw [isSystematicOn_iff_submatrix_eq_one]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The all-ones word belongs to `claimDualCounterexampleGen.generatedBy.euclideanDual`. -/
theorem claimDualCounterexampleWord_mem_euclideanDual :
    claimDualCounterexampleWord ∈ claimDualCounterexampleGen.generatedBy.euclideanDual := by
  rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff,
    claimDualCounterexampleGen_def, claimDualCounterexampleWord_def]; decide

/-- Coordinate `0` lies in the support of `claimDualCounterexampleWord`. -/
theorem zero_mem_support_claimDualCounterexampleWord :
    (0 : Fin 4) ∈ Function.support claimDualCounterexampleWord :=
  supp_claimDualWord ▸ Set.mem_univ _

/-- `support claimDualCounterexampleWord \ {0}` has cardinality `3` (`≥ 2`). -/
theorem ncard_sdiff_support_claimDualCounterexampleWord :
    (Function.support claimDualCounterexampleWord \ {0}).ncard = 3 := by
  rw [supp_claimDualWord, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]

private lemma claimDualCounterexampleGen_col02 {k : Fin 4} (hk : k = 0 ∨ k = 2) :
    claimDualCounterexampleGen.col k = stdBasisVec (Fin 2) (ZMod 2) 0 := by
  ext i; rcases hk with rfl | rfl <;> fin_cases i <;> simp

/-- `support claimDualCounterexampleWord \ {0}` is NOT a minimal recovery set for `e_0`,
refuting the unqualified converse of Claim `\ref{claim:dual}`. -/
theorem not_isMinimalRecoverySet_claimDualCounterexampleGen :
    ¬ IsMinimalRecoverySet claimDualCounterexampleGen (stdBasisVec (Fin 2) (ZMod 2) 0)
      (Function.support claimDualCounterexampleWord \ {0}) := by
  intro hmin; rw [supp_claimDualWord] at hmin
  refine (isMinimalRecoverySet_iff.mp hmin).2 ⟨Set.singleton_subset_iff.mpr ⟨trivial, by decide⟩,
    fun h ↦ absurd (h ⟨trivial, by decide⟩) (by decide : (1 : Fin 4) ∉ ({2} : Set (Fin 4)))⟩ ?_
  rw [isRecoverySet_iff, ← claimDualCounterexampleGen_col02 (Or.inr rfl)]
  exact col_mem_spanCols _ (Set.mem_singleton 2)

/-- Every minimal recovery set for `e_0` in `claimDualCounterexampleGen` has cardinality `1`. -/
theorem card_eq_one_of_isMinimalRecoverySet_claimDualCounterexampleGen (R : Set (Fin 4))
    (hR : IsMinimalRecoverySet claimDualCounterexampleGen (stdBasisVec (Fin 2) (ZMod 2) 0) R) :
    R.ncard = 1 := by
  have h02 : (0 : Fin 4) ∈ R ∨ (2 : Fin 4) ∈ R := by_contra fun hnot ↦ by
    push Not at hnot; obtain ⟨l, hl, hlin⟩ := (mem_spanCols_iff _ _ _).mp
      (isRecoverySet_iff.mp (isMinimalRecoverySet_iff.mp hR).1)
    have h0 := congrFun hlin 0; simp only [stdBasisVec_apply_self, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at h0
    have hz : ∑ j ∈ l.support, l j * claimDualCounterexampleGen 0 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by have := hl hj; fin_cases j <;> simp_all
    exact zero_ne_one (hz ▸ h0)
  have hsing (k : Fin 4) (hk : k = 0 ∨ k = 2) (hkR : k ∈ R) : R.ncard = 1 := by
    have hsub : ({k} : Set (Fin 4)) ⊆ R := Set.singleton_subset_iff.mpr hkR
    rw [Set.Subset.antisymm (by_contra fun hss ↦ (isMinimalRecoverySet_iff.mp hR).2 ⟨hsub, hss⟩
      (isRecoverySet_iff.mpr (claimDualCounterexampleGen_col02 hk ▸
        col_mem_spanCols _ (Set.mem_singleton k)))) hsub, Set.ncard_singleton]
  exact h02.elim (hsing 0 (Or.inl rfl)) (hsing 2 (Or.inr rfl))

end ClaimDualCounterexample

end Papers.arxiv_2401_15722
