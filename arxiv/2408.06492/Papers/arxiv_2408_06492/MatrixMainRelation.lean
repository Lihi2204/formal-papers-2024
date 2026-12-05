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

public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.Extensions
public import Papers.arxiv_2408_06492.MatrixOperators
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.PadicAutHaar
public import Papers.arxiv_2408_06492.RandomMatrices
public import Papers.arxiv_2408_06492.Reversibility
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Composability, Block Matrix Lemma, and the Main Relation

Markov composability $\Delta_0^{\mathbb{Z}_p^k} \circ \Delta_0^{\mathbb{Z}_p^l} =
\Delta_0^{\mathbb{Z}_p^{k+l}}$, Lemma 3.9 (`matrixlemma`), and the main relation
$\Delta_0(d^k(G \times \mathbb{Z}_p^k)) = d^{k+1}(\mathbb{Z}_p^{k+1} \times \delta_0 G)$
(`actionofdelta`) from Sections 2.5 and 3.4 of Nikita Lvov, *A Random Walk on the Category of
Finite Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* **Composability**:
  `Papers.arxiv_2408_06492.probDelta0K_zero`,
  `Papers.arxiv_2408_06492.hasSum_probDelta0K_comp`,
  `Papers.arxiv_2408_06492.probDelta0K_comp`,
  `Papers.arxiv_2408_06492.probDelta0K_succ`.
* **Block matrix lemma and main relation**:
  `Papers.arxiv_2408_06492.haarProb_coker_matrixLemmaBlock_eq_probDk`,
  `Papers.arxiv_2408_06492.probDelta0_comp_probDk_trivial`,
  `Papers.arxiv_2408_06492.summable_probDk_mul_probDelta0`,
  `Papers.arxiv_2408_06492.summable_probSmallDelta0_mul_probDk`,
  `Papers.arxiv_2408_06492.hasSum_probDk_mul_probDelta0`,
  `Papers.arxiv_2408_06492.hasSum_probSmallDelta0_mul_probDk`,
  `Papers.arxiv_2408_06492.probDelta0_comp_probDk_trivial_eq_probDStar`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Section 2.5.
* Section 3.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Continuity, Index, and Measure Helpers -/

section PrivateHelpers

private lemma continuous_matrix_entry {m n R : Type*} [TopologicalSpace R] (i : m) (j : n) :
    Continuous fun A : Matrix m n R ↦ A i j :=
  continuous_apply_apply i j

private lemma continuous_augmentRows {α R : Type*} [TopologicalSpace α] [TopologicalSpace R]
    {m n k : ℕ} {fM : α → Matrix (Fin m) (Fin n) R} {fV : α → Matrix (Fin k) (Fin n) R}
    (hM : Continuous fM) (hV : Continuous fV) :
    Continuous fun a ↦ augmentRows (fM a) (fV a) := by
  refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  induction i using Fin.addCases with
  | left i =>
    simp only [augmentRows_castAdd]
    exact (continuous_matrix_entry i j).comp hM
  | right i =>
    simp only [augmentRows_natAdd]
    exact (continuous_matrix_entry i j).comp hV

private lemma continuous_augmentCols {α R : Type*} [TopologicalSpace α] [TopologicalSpace R]
    {m n k : ℕ} {fM : α → Matrix (Fin m) (Fin n) R} {fW : α → Matrix (Fin m) (Fin k) R}
    (hM : Continuous fM) (hW : Continuous fW) :
    Continuous fun a ↦ augmentCols (fM a) (fW a) := by
  refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  induction j using Fin.addCases with
  | left j =>
    simp only [augmentCols_castAdd]
    exact (continuous_matrix_entry i j).comp hM
  | right j =>
    simp only [augmentCols_natAdd]
    exact (continuous_matrix_entry i j).comp hW

private lemma continuous_augmentBorder {α R : Type*} [TopologicalSpace α] [TopologicalSpace R]
    {m n k l : ℕ}
    {fM : α → Matrix (Fin m) (Fin n) R} {fW : α → Matrix (Fin m) (Fin l) R}
    {fV : α → Matrix (Fin k) (Fin n) R} {fC : α → Matrix (Fin k) (Fin l) R}
    (hM : Continuous fM) (hW : Continuous fW) (hV : Continuous fV) (hC : Continuous fC) :
    Continuous fun a ↦ augmentBorder (fM a) (fW a) (fV a) (fC a) := by
  refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [augmentBorder_castAdd_castAdd]
      exact (continuous_matrix_entry i j).comp hM
    | right j =>
      simp only [augmentBorder_castAdd_natAdd]
      exact (continuous_matrix_entry i j).comp hW
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [augmentBorder_natAdd_castAdd]
      exact (continuous_matrix_entry i j).comp hV
    | right j =>
      simp only [augmentBorder_natAdd_natAdd]
      exact (continuous_matrix_entry i j).comp hC

private lemma continuous_augmentBorder1 {α R : Type*} [TopologicalSpace α] [TopologicalSpace R]
    {m n : ℕ} {fM : α → Matrix (Fin m) (Fin n) R} {fw : α → Fin m → R}
    {fv : α → Fin n → R} {fc : α → R}
    (hM : Continuous fM) (hw : Continuous fw) (hv : Continuous fv) (hc : Continuous fc) :
    Continuous fun a ↦ augmentBorder1 (fM a) (fw a) (fv a) (fc a) := by
  refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  induction i using Fin.lastCases with
  | cast i =>
    induction j using Fin.lastCases with
    | cast j =>
      simp only [augmentBorder1_castSucc_castSucc]
      exact (continuous_matrix_entry i j).comp hM
    | last =>
      simp only [augmentBorder1_castSucc_last]
      exact (continuous_apply i).comp hw
  | last =>
    induction j using Fin.lastCases with
    | cast j =>
      simp only [augmentBorder1_last_castSucc]
      exact (continuous_apply j).comp hv
    | last =>
      simp only [augmentBorder1_last_last]
      exact hc

private lemma continuous_matrixLemmaBlock {α R : Type*} [TopologicalSpace α] [TopologicalSpace R]
    [Zero R] {n k : ℕ} {fM : α → Matrix (Fin n) (Fin n) R}
    {fV : α → Matrix (Fin k) (Fin n) R} {fC : α → Matrix (Fin k) (Fin k) R}
    (hM : Continuous fM) (hV : Continuous fV) (hC : Continuous fC) :
    Continuous fun a ↦ matrixLemmaBlock (fM a) (fV a) (fC a) := by
  simp_rw [matrixLemmaBlock_def]
  exact continuous_augmentBorder hM continuous_const hV hC

private lemma continuous_actionOfDeltaBlock {α R : Type*} [TopologicalSpace α]
    [TopologicalSpace R] [Zero R] {n k : ℕ} {fM : α → Matrix (Fin n) (Fin n) R}
    {fw : α → Fin n → R} {fB : α → Matrix (Fin (k + 1)) (Fin n) R}
    {fC : α → Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (hM : Continuous fM) (hw : Continuous fw) (hB : Continuous fB) (hC : Continuous fC) :
    Continuous fun a ↦ actionOfDeltaBlock (fM a) (fw a) (fB a) (fC a) := by
  simp_rw [actionOfDeltaBlock_def]
  refine continuous_augmentBorder hM ?_ hB hC
  refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hjk : j.val < k
  · simpa only [hjk, ↓reduceIte] using continuous_const
  · simp only [hjk, ↓reduceIte]
    exact (continuous_apply i).comp hw

private lemma nonempty_matrixCoker_reindex_iff {p m₁ m₂ : ℕ} [Fact p.Prime]
    (e : Fin m₁ ≃ Fin m₂) (A : Matrix (Fin m₁) (Fin m₁) ℤ_[p]) (G' : X0 p) :
    Nonempty (matrixCoker (A.reindex e e) ≃+ Group0 G') ↔
      Nonempty (matrixCoker A ≃+ Group0 G') := by
  obtain ⟨er⟩ := matrixCoker_linearEquiv_of_row_reindex e (A.reindex (Equiv.refl _) e)
  have hre : (A.reindex (Equiv.refl _) e).reindex e (Equiv.refl _) = A.reindex e e := by
    ext i j; rfl
  rw [hre] at er
  have hrange : LinearMap.range (A.reindex (Equiv.refl _) e).mulVecLin =
      LinearMap.range A.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ e, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x ∘ e.symm, ?_⟩⟩
    · rw [← hx]; funext i
      change ∑ j : Fin m₁, A i j * x (e j) = ∑ j : Fin m₂, A i (e.symm j) * x j
      simpa using Equiv.sum_comp e fun j ↦ A i (e.symm j) * x j
    · rw [← hx]; funext i
      change ∑ j : Fin m₂, A i (e.symm j) * x (e.symm j) = ∑ j : Fin m₁, A i j * x j
      exact Equiv.sum_comp e.symm fun j ↦ A i j * x j
  let ec : matrixCoker (A.reindex (Equiv.refl _) e) ≃ₗ[ℤ_[p]] matrixCoker A :=
    Submodule.quotEquivOfEq _ _ hrange
  let eTot : matrixCoker (A.reindex e e) ≃+ matrixCoker A := (er.trans ec).toAddEquiv
  exact ⟨fun ⟨a⟩ ↦ ⟨eTot.symm.trans a⟩, fun ⟨a⟩ ↦ ⟨eTot.trans a⟩⟩

private lemma isOpen_matrixCoker_addEquiv_of_eq {p m₁ m₂ : ℕ} [Fact p.Prime]
    (h : m₁ = m₂) (G' : X0 p) :
    IsOpen {A : Matrix (Fin m₁) (Fin m₂) ℤ_[p] | Nonempty (matrixCoker A ≃+ Group0 G')} := by
  subst h
  exact isOpen_matrixCoker_addEquiv G'

private lemma measure_iUnion_compl_eq_zero_of_hasSum_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ] {E : ι → Set Ω}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Disjoint on E))
    {f : ι → ℝ} (hf_nonneg : ∀ i, 0 ≤ f i) (hf_sum : HasSum f 1)
    (hE_eq : ∀ i, μ.real (E i) = f i) : μ (⋃ i, E i)ᶜ = 0 := by
  have hunion : μ (⋃ i, E i) = 1 := by
    rw [measure_iUnion hE_disj hE_meas]
    have hterm : ∀ i, μ (E i) = ENNReal.ofReal (f i) := fun i ↦ by
      rw [← hE_eq i, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum.summable, hf_sum.tsum_eq,
      ENNReal.ofReal_one]
  rw [measure_compl (MeasurableSet.iUnion hE_meas) (measure_ne_top _ _), hunion, measure_univ,
    tsub_self]

private lemma probDelta0K_le_one' {p k : ℕ} [Fact p.Prime] (G G' : X0 p) :
    probDelta0K p k G G' ≤ 1 := by
  have h := (hasSum_probDelta0K_one (p := p) (k := k) G).summable.le_tsum G'
    (fun H _ ↦ probDelta0K_nonneg G H)
  rwa [(hasSum_probDelta0K_one (p := p) (k := k) G).tsum_eq] at h

private lemma finCongr_add_assoc_castAdd_castAdd (n k l : ℕ) (i : Fin n) :
    finCongr (Nat.add_assoc n k l) (Fin.castAdd l (Fin.castAdd k i)) =
      Fin.castAdd (k + l) i := by
  ext; simp

private lemma finCongr_add_assoc_castAdd_natAdd (n k l : ℕ) (i : Fin k) :
    finCongr (Nat.add_assoc n k l) (Fin.castAdd l (Fin.natAdd n i)) =
      Fin.natAdd n (Fin.castAdd l i) := by
  ext; simp

private lemma finCongr_add_assoc_natAdd (n k l : ℕ) (i : Fin l) :
    finCongr (Nat.add_assoc n k l) (Fin.natAdd (n + k) i) =
      Fin.natAdd n (Fin.natAdd k i) := by
  ext; simp [Nat.add_assoc]

private lemma finCongr_add_assoc1_castAdd_castSucc (n k : ℕ) (i : Fin n) :
    finCongr (Nat.add_assoc n k 1) (Fin.castAdd k i).castSucc =
      Fin.castAdd (k + 1) i := by
  ext; simp

private lemma finCongr_add_assoc1_natAdd_castSucc (n k : ℕ) (i : Fin k) :
    finCongr (Nat.add_assoc n k 1) (Fin.natAdd n i).castSucc =
      Fin.natAdd n i.castSucc := by
  ext; simp

private lemma finCongr_add_assoc1_last (n k : ℕ) :
    finCongr (Nat.add_assoc n k 1) (Fin.last (n + k)) = Fin.natAdd n (Fin.last k) := by
  ext; simp

end PrivateHelpers

/-! ### 2. Composability of $\Delta_0^{\mathbb{Z}_p^k}$
(`thm:composability`, `cor:composability`) -/

section Composability

/-- At $k = 0$, $\Delta_0^{\mathbb{Z}_p^0}$ is the identity Markov kernel on `X0 p`. -/
@[simp, grind =]
theorem probDelta0K_zero {p : ℕ} [Fact p.Prime] (G G' : X0 p) :
    probDelta0K p 0 G G' = if G = G' then 1 else 0 := by
  rw [probDelta0K_def]
  have hterm : ∀ H : Xk p 0,
      probDkStar p 0 G H * probDk p 0 H G' =
        if H = ⟨G'⟩ then probDkStar p 0 G ⟨G'⟩ else 0 := fun H ↦ by
    rw [probDk_zero_apply]
    by_cases hHG : H.tors = G'
    · have hH : H = ⟨G'⟩ := by cases H; congr 1
      subst hH; simp
    · have hH : H ≠ ⟨G'⟩ := fun h ↦ hHG (by rw [h])
      simp [hHG, hH]
  simp_rw [hterm, tsum_ite_eq, probDkStar_eq_card_ker_div, pow_zero, div_one]
  have hsub : Subsingleton (Group0 G →ₗ[ℤ_[p]] (Fin 0 → QpModZp p)) :=
    ⟨fun f g ↦ LinearMap.ext fun x ↦ funext fun i ↦ Fin.elim0 i⟩
  by_cases hGG : G = G'
  · subst hGG
    have huniq : Unique {φ : Group0 G →ₗ[ℤ_[p]] (Fin 0 → QpModZp p) //
        Nonempty (↥(LinearMap.ker φ) ≃+ Group0 G)} :=
      { default := ⟨0, ⟨by
          rw [LinearMap.ker_zero]
          exact Submodule.topEquiv.toAddEquiv⟩⟩
        uniq := fun x ↦ Subtype.ext (Subsingleton.elim _ _) }
    simp
  · have hemp : IsEmpty {φ : Group0 G →ₗ[ℤ_[p]] (Fin 0 → QpModZp p) //
        Nonempty (↥(LinearMap.ker φ) ≃+ Group0 G')} :=
      ⟨fun ⟨φ, ⟨e⟩⟩ ↦ by
        have hker : LinearMap.ker φ = ⊤ := by
          ext x; simp [Subsingleton.elim (φ x) 0]
        have he' : Nonempty (Group0 G ≃+ Group0 G') :=
          ⟨((Submodule.topEquiv.symm.trans
            (LinearEquiv.ofEq ⊤ (LinearMap.ker φ) hker.symm)).toAddEquiv).trans e⟩
        exact hGG ((isFiniteAbelianPGroupReps_group0 Fact.out).injective he')⟩
    simp [hGG, Nat.card_of_isEmpty]

private def compBlockEquiv (p n k l : ℕ) [Fact p.Prime] :
    (((Matrix (Fin n) (Fin k) ℤ_[p] × Matrix (Fin k) (Fin n) ℤ_[p]) ×
        Matrix (Fin k) (Fin k) ℤ_[p]) ×
      ((Matrix (Fin (n + k)) (Fin l) ℤ_[p] × Matrix (Fin l) (Fin (n + k)) ℤ_[p]) ×
        Matrix (Fin l) (Fin l) ℤ_[p])) ≃+
    ((Matrix (Fin n) (Fin (k + l)) ℤ_[p] × Matrix (Fin (k + l)) (Fin n) ℤ_[p]) ×
      Matrix (Fin (k + l)) (Fin (k + l)) ℤ_[p]) where
  toFun := fun ⟨x₁, x₂⟩ ↦
    ((augmentCols x₁.1.1 (Matrix.of fun i j ↦ x₂.1.1 (Fin.castAdd k i) j),
      augmentRows x₁.1.2 (Matrix.of fun i j ↦ x₂.1.2 i (Fin.castAdd k j))),
     augmentBorder x₁.2 (Matrix.of fun i j ↦ x₂.1.1 (Fin.natAdd n i) j)
       (Matrix.of fun i j ↦ x₂.1.2 i (Fin.natAdd n j)) x₂.2)
  invFun := fun x₃ ↦
    (((Matrix.of fun i j ↦ x₃.1.1 i (Fin.castAdd l j),
       Matrix.of fun i j ↦ x₃.1.2 (Fin.castAdd l i) j),
      Matrix.of fun i j ↦ x₃.2 (Fin.castAdd l i) (Fin.castAdd l j)),
     ((Matrix.of fun i j ↦ Fin.addCases (fun i' ↦ x₃.1.1 i' (Fin.natAdd k j))
          (fun i' ↦ x₃.2 (Fin.castAdd l i') (Fin.natAdd k j)) i,
       Matrix.of fun i j ↦ Fin.addCases (fun j' ↦ x₃.1.2 (Fin.natAdd k i) j')
          (fun j' ↦ x₃.2 (Fin.natAdd k i) (Fin.castAdd l j')) j),
      Matrix.of fun i j ↦ x₃.2 (Fin.natAdd k i) (Fin.natAdd k j)))
  left_inv := fun ⟨⟨⟨W₁, V₁⟩, U₁⟩, ⟨⟨W₂, V₂⟩, U₂⟩⟩ ↦ by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp
    · ext i j; induction i using Fin.addCases <;> simp
    · ext i j; induction j using Fin.addCases <;> simp
    · ext i j; simp
  right_inv := fun ⟨⟨W, V⟩, U⟩ ↦ by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext i j; induction j using Fin.addCases <;> simp
    · ext i j; induction i using Fin.addCases <;> simp
    · ext i j; induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  map_add' := fun _ _ ↦ by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext i j; induction j using Fin.addCases <;> simp
    · ext i j; induction i using Fin.addCases <;> simp
    · ext i j; induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

private lemma continuous_compBlockEquiv (p n k l : ℕ) [Fact p.Prime] :
    Continuous (compBlockEquiv p n k l) := by
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
  · refine continuous_augmentCols
      (continuous_fst.comp (continuous_fst.comp continuous_fst)) ?_
    refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_matrix_entry (Fin.castAdd k i) j).comp
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
  · refine continuous_augmentRows
      (continuous_snd.comp (continuous_fst.comp continuous_fst)) ?_
    refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_matrix_entry i (Fin.castAdd k j)).comp
      (continuous_snd.comp (continuous_fst.comp continuous_snd))
  · refine continuous_augmentBorder (continuous_snd.comp continuous_fst) ?_ ?_
      (continuous_snd.comp continuous_snd)
    · refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (continuous_matrix_entry (Fin.natAdd n i) j).comp
        (continuous_fst.comp (continuous_fst.comp continuous_snd))
    · refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (continuous_matrix_entry i (Fin.natAdd n j)).comp
        (continuous_snd.comp (continuous_fst.comp continuous_snd))

private lemma augmentBorder_compBlockEquiv {p n k l : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℤ_[p])
    (x₁ : (Matrix (Fin n) (Fin k) ℤ_[p] × Matrix (Fin k) (Fin n) ℤ_[p]) ×
      Matrix (Fin k) (Fin k) ℤ_[p])
    (x₂ : (Matrix (Fin (n + k)) (Fin l) ℤ_[p] × Matrix (Fin l) (Fin (n + k)) ℤ_[p]) ×
      Matrix (Fin l) (Fin l) ℤ_[p]) :
    augmentBorder (augmentBorder M x₁.1.1 x₁.1.2 x₁.2) x₂.1.1 x₂.1.2 x₂.2 =
      (augmentBorder M (compBlockEquiv p n k l (x₁, x₂)).1.1
        (compBlockEquiv p n k l (x₁, x₂)).1.2
        (compBlockEquiv p n k l (x₁, x₂)).2).reindex
        (finCongr (Nat.add_assoc n k l)).symm (finCongr (Nat.add_assoc n k l)).symm := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  dsimp only [Equiv.symm_symm]
  induction i using Fin.addCases with
  | left ik =>
    induction ik using Fin.addCases with
    | left i =>
      rw [finCongr_add_assoc_castAdd_castAdd]
      induction j using Fin.addCases with
      | left jl =>
        induction jl using Fin.addCases with
        | left j =>
          rw [finCongr_add_assoc_castAdd_castAdd]
          simp [compBlockEquiv]
        | right j =>
          rw [finCongr_add_assoc_castAdd_natAdd]
          simp [compBlockEquiv]
      | right j =>
        rw [finCongr_add_assoc_natAdd]
        simp [compBlockEquiv]
    | right i =>
      rw [finCongr_add_assoc_castAdd_natAdd]
      induction j using Fin.addCases with
      | left jl =>
        induction jl using Fin.addCases with
        | left j =>
          rw [finCongr_add_assoc_castAdd_castAdd]
          simp [compBlockEquiv]
        | right j =>
          rw [finCongr_add_assoc_castAdd_natAdd]
          simp [compBlockEquiv]
      | right j =>
        rw [finCongr_add_assoc_natAdd]
        simp [compBlockEquiv]
  | right i =>
    rw [finCongr_add_assoc_natAdd]
    induction j using Fin.addCases with
    | left jl =>
      induction jl using Fin.addCases with
      | left j =>
        rw [finCongr_add_assoc_castAdd_castAdd]
        simp [compBlockEquiv]
      | right j =>
        rw [finCongr_add_assoc_castAdd_natAdd]
        simp [compBlockEquiv]
    | right j =>
      rw [finCongr_add_assoc_natAdd]
      simp [compBlockEquiv]

/-- **Theorem 2.14**: Summability and composition formula
$\sum_{G_1 \in X_0} \Delta_0^{\mathbb{Z}_p^k}(G, G_1) \Delta_0^{\mathbb{Z}_p^l}(G_1, G') =
\Delta_0^{\mathbb{Z}_p^{k+l}}(G, G')$. -/
theorem hasSum_probDelta0K_comp {p : ℕ} [Fact p.Prime] (k l : ℕ) (G G' : X0 p) :
    HasSum (fun G₁ : X0 p ↦ probDelta0K p k G G₁ * probDelta0K p l G₁ G')
      (probDelta0K p (k + l) G G') := by
  obtain ⟨n, M, hM, ⟨eG⟩⟩ := exists_matrixCoker_addEquiv_group0 (p := p) G
  let T₁ := (Matrix (Fin n) (Fin k) ℤ_[p] × Matrix (Fin k) (Fin n) ℤ_[p]) ×
    Matrix (Fin k) (Fin k) ℤ_[p]
  let T₂ := (Matrix (Fin (n + k)) (Fin l) ℤ_[p] × Matrix (Fin l) (Fin (n + k)) ℤ_[p]) ×
    Matrix (Fin l) (Fin l) ℤ_[p]
  let T₃ := (Matrix (Fin n) (Fin (k + l)) ℤ_[p] × Matrix (Fin (k + l)) (Fin n) ℤ_[p]) ×
    Matrix (Fin (k + l)) (Fin (k + l)) ℤ_[p]
  let M₁ : T₁ → Matrix (Fin (n + k)) (Fin (n + k)) ℤ_[p] :=
    fun x₁ ↦ augmentBorder M x₁.1.1 x₁.1.2 x₁.2
  have hM₁_cont : Continuous M₁ :=
    continuous_augmentBorder continuous_const (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd
  let eBlock := compBlockEquiv p n k l
  have he_cont : Continuous eBlock := continuous_compBlockEquiv p n k l
  have hmap := haarProb_map_addEquiv eBlock he_cont
  let S : Set (T₁ × T₂) :=
    {x | Nonempty (matrixCoker (augmentBorder (M₁ x.1) x.2.1.1 x.2.1.2 x.2.2) ≃+ Group0 G')}
  have hS_open : IsOpen S := (isOpen_matrixCoker_addEquiv G').preimage <|
    continuous_augmentBorder (hM₁_cont.comp continuous_fst)
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  let S₃ : Set T₃ := {y | Nonempty (matrixCoker (augmentBorder M y.1.1 y.1.2 y.2) ≃+ Group0 G')}
  have hS₃_open : IsOpen S₃ := (isOpen_matrixCoker_addEquiv G').preimage <|
    continuous_augmentBorder continuous_const (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd
  have hpre : S = eBlock ⁻¹' S₃ := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, S₃]
    rw [augmentBorder_compBlockEquiv M x₁ x₂]
    exact nonempty_matrixCoker_reindex_iff _ _ G'
  have hLHS : ((haarProb T₁).prod (haarProb T₂)).real S = probDelta0K p (k + l) G G' := by
    rw [hpre, Measure.real_def, haarProb_prod,
      ← Measure.map_apply he_cont.measurable hS₃_open.measurableSet, hmap,
      ← Measure.real_def, haarProb_coker_augmentBorder_eq_probDelta0K hM eG G']
  let E : X0 p → Set T₁ := fun G₁ ↦ {x₁ | Nonempty (matrixCoker (M₁ x₁) ≃+ Group0 G₁)}
  have hE_meas : ∀ G₁, MeasurableSet (E G₁) := fun G₁ ↦
    ((isOpen_matrixCoker_addEquiv G₁).preimage hM₁_cont).measurableSet
  have hE_disj : Pairwise (Disjoint on E) := fun G₁ G₂ hne ↦ by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x₁ ⟨e₁⟩ ⟨e₂⟩
    exact hne ((isFiniteAbelianPGroupReps_group0 Fact.out).injective ⟨e₁.symm.trans e₂⟩)
  have hE_full : haarProb T₁ (⋃ G₁ : X0 p, E G₁)ᶜ = 0 :=
    measure_iUnion_compl_eq_zero_of_hasSum_one (haarProb T₁) hE_meas hE_disj
      (fun G₁ ↦ probDelta0K_nonneg G G₁) (hasSum_probDelta0K_one (p := p) (k := k) G)
      (fun G₁ ↦ haarProb_coker_augmentBorder_eq_probDelta0K hM eG G₁)
  have hSlice : ∀ G₁ : X0 p, ∀ x₁ ∈ E G₁,
      (haarProb T₂).real (Prod.mk x₁ ⁻¹' S) = probDelta0K p l G₁ G' := fun G₁ x₁ ⟨e₁⟩ ↦ by
    have hdet : (M₁ x₁).det ≠ 0 :=
      finite_matrixCoker_iff_det_ne_zero.mp (Finite.of_equiv _ e₁.symm.toEquiv)
    exact haarProb_coker_augmentBorder_eq_probDelta0K hdet e₁ G'
  have hRHS := measureReal_prod_eq_tsum_of_partition (haarProb T₁) (haarProb T₂)
    hS_open.measurableSet hE_meas hE_disj hE_full (fun G₁ ↦ probDelta0K_nonneg G₁ G') hSlice
  have hRHS' : ((haarProb T₁).prod (haarProb T₂)).real S =
      ∑' G₁ : X0 p, probDelta0K p k G G₁ * probDelta0K p l G₁ G' := by
    rw [hRHS]
    refine tsum_congr fun G₁ ↦ ?_
    rw [haarProb_coker_augmentBorder_eq_probDelta0K hM eG G₁]
  have heq : (∑' G₁ : X0 p, probDelta0K p k G G₁ * probDelta0K p l G₁ G') =
      probDelta0K p (k + l) G G' := hRHS'.symm.trans hLHS
  have hsumm : Summable fun G₁ : X0 p ↦ probDelta0K p k G G₁ * probDelta0K p l G₁ G' :=
    (hasSum_probDelta0K_one (p := p) (k := k) G).summable.of_nonneg_of_le
      (fun G₁ ↦ mul_nonneg (probDelta0K_nonneg G G₁) (probDelta0K_nonneg G₁ G'))
      (fun G₁ ↦ mul_le_of_le_one_right (probDelta0K_nonneg G G₁) (probDelta0K_le_one' G₁ G'))
  exact heq ▸ hsumm.hasSum

/-- **Theorem 2.14**: For all $k, l \in \mathbb{N}$ and
$G, G' \in X_0$, $\sum_{G_1 \in X_0} \Delta_0^{\mathbb{Z}_p^k}(G, G_1)
\Delta_0^{\mathbb{Z}_p^l}(G_1, G') = \Delta_0^{\mathbb{Z}_p^{k+l}}(G, G')$. -/
theorem probDelta0K_comp {p : ℕ} [Fact p.Prime] (k l : ℕ) (G G' : X0 p) :
    (∑' G₁ : X0 p, probDelta0K p k G G₁ * probDelta0K p l G₁ G') =
      probDelta0K p (k + l) G G' :=
  (hasSum_probDelta0K_comp k l G G').tsum_eq

/-- **Corollary**: Inductive step
$\sum_{G_1 \in X_0} \Delta_0^{\mathbb{Z}_p^k}(G, G_1) \Delta_0(G_1, G') =
\Delta_0^{\mathbb{Z}_p^{k+1}}(G, G')$. -/
theorem probDelta0K_succ {p : ℕ} [Fact p.Prime] (k : ℕ) (G G' : X0 p) :
    (∑' G₁ : X0 p, probDelta0K p k G G₁ * probDelta0 p G₁ G') =
      probDelta0K p (k + 1) G G' := by
  simpa [probDelta0_apply] using probDelta0K_comp k 1 G G'

end Composability

/-! ### 3. Block Matrix Lemma (`matrixlemma`) and Main Relation (`actionofdelta`) -/

section MatrixLemmaAndMainRelation

/-- **Lemma 3.9**: For nonsingular
$M \in M_n(\mathbb{Z}_p)$ with cokernel isomorphic to `Group0 G`, the Haar-random block matrix
`matrixLemmaBlock M V C` has cokernel distributed as $d^k(G \times \mathbb{Z}_p^k)$. -/
theorem haarProb_coker_matrixLemmaBlock_eq_probDk {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {G : X0 p}
    (eG : matrixCoker M ≃+ Group0 G) (G' : X0 p) :
    (haarProb (Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin k) (Fin k) ℤ_[p])).real
        {x | Nonempty (matrixCoker (matrixLemmaBlock M x.1 x.2) ≃+ Group0 G')} =
      probDk p k ⟨G⟩ G' := by
  let M' : Matrix (Fin (n + k)) (Fin n) ℤ_[p] := augmentRows M.transpose 0
  obtain ⟨eMt⟩ := nonempty_matrixCoker_transpose_addEquiv hM
  obtain ⟨eA⟩ := matrixCoker_augmentRows_zero_linearEquiv (p := p) (k := k) M.transpose
  have hPt := isAddPGroup_matrixCoker_of_det_ne_zero (by simpa using hM : M.transpose.det ≠ 0)
  let eG_lin : matrixCoker M.transpose ≃ₗ[ℤ_[p]] Group0 G :=
    (padicLinearEquivEquivAddEquiv hPt).symm (eMt.trans eG)
  let eM' : matrixCoker M' ≃ₗ[ℤ_[p]] GroupK (⟨G⟩ : Xk p k) :=
    eA.trans (eG_lin.prodCongr (LinearEquiv.refl ℤ_[p] (Fin k → ℤ_[p])))
  let eCol : (Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin k) (Fin k) ℤ_[p]) ≃+
      Matrix (Fin (n + k)) (Fin k) ℤ_[p] :=
    { toFun := fun x ↦ augmentRows x.1.transpose x.2.transpose
      invFun := fun W ↦
        ((Matrix.of fun i j ↦ W (Fin.castAdd k i) j).transpose,
         (Matrix.of fun i j ↦ W (Fin.natAdd n i) j).transpose)
      left_inv := fun ⟨V, C⟩ ↦ Prod.ext (by ext i j; simp) (by ext i j; simp)
      right_inv := fun W ↦ by ext i j; induction i using Fin.addCases <;> simp
      map_add' := fun _ _ ↦ by
        ext i j; induction i using Fin.addCases <;> simp }
  have he_cont : Continuous eCol := by
    refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    induction i using Fin.addCases with
    | left i =>
      simp only [augmentRows_castAdd, Matrix.transpose_apply]
      exact (continuous_matrix_entry j i).comp continuous_fst
    | right i =>
      simp only [augmentRows_natAdd, Matrix.transpose_apply]
      exact (continuous_matrix_entry j i).comp continuous_snd
  have hmap := haarProb_map_addEquiv eCol he_cont
  have htrans_eq : ∀ (V : Matrix (Fin k) (Fin n) ℤ_[p]) (C : Matrix (Fin k) (Fin k) ℤ_[p]),
      (matrixLemmaBlock M V C).transpose = augmentCols M' (eCol (V, C)) := fun V C ↦ by
    ext i j
    rw [Matrix.transpose_apply]
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [M', eCol]
  let S : Set (Matrix (Fin (n + k)) (Fin k) ℤ_[p]) :=
    {W | Nonempty (matrixCoker (augmentCols M' W) ≃+ Group0 G')}
  have hS_open : IsOpen S := (isOpen_matrixCoker_addEquiv G').preimage <|
    continuous_augmentCols continuous_const continuous_id
  have hset : {x : Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin k) (Fin k) ℤ_[p] |
        Nonempty (matrixCoker (matrixLemmaBlock M x.1 x.2) ≃+ Group0 G')} =
      eCol ⁻¹' S := by
    ext ⟨V, C⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    rw [nonempty_matrixCoker_transpose_addEquiv_iff, htrans_eq V C]
  rw [hset, Measure.real_def, ← Measure.map_apply he_cont.measurable hS_open.measurableSet, hmap,
    ← Measure.real_def, haarProb_coker_augmentCols_eq_probDk eM' G']

private def actionLhsBlockEquiv (p n k : ℕ) [Fact p.Prime] :
    ((Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin k) (Fin k) ℤ_[p]) ×
      (((Fin (n + k) → ℤ_[p]) × (Fin (n + k) → ℤ_[p])) × ℤ_[p])) ≃+
    ((Fin n → ℤ_[p]) ×
      (Matrix (Fin (k + 1)) (Fin n) ℤ_[p] × Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p])) where
  toFun := fun ⟨⟨V, C₀⟩, ⟨⟨wCol, vRow⟩, c⟩⟩ ↦
    (fun i ↦ wCol (Fin.castAdd k i),
     (Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ ℤ_[p])
        (fun i' : Fin k ↦ V i' j) (vRow (Fin.castAdd k j)) i,
      augmentBorder1 C₀ (fun i ↦ wCol (Fin.natAdd n i)) (fun j ↦ vRow (Fin.natAdd n j)) c))
  invFun := fun ⟨w, ⟨Brows, C⟩⟩ ↦
    ((Matrix.of fun i j ↦ Brows i.castSucc j, Matrix.of fun i j ↦ C i.castSucc j.castSucc),
     ((Fin.addCases w (fun i ↦ C i.castSucc (Fin.last k)),
       Fin.addCases (fun j ↦ Brows (Fin.last k) j) (fun j ↦ C (Fin.last k) j.castSucc)),
      C (Fin.last k) (Fin.last k)))
  left_inv := fun ⟨⟨V, C₀⟩, ⟨⟨wCol, vRow⟩, c⟩⟩ ↦ by
    refine Prod.ext (Prod.ext (by ext i j; simp) (by ext i j; simp))
      (Prod.ext (Prod.ext ?_ ?_) (by simp))
    · funext i; induction i using Fin.addCases <;> simp
    · funext j; induction j using Fin.addCases <;> simp
  right_inv := fun ⟨w, ⟨Brows, C⟩⟩ ↦ by
    refine Prod.ext (by funext i; simp) (Prod.ext ?_ ?_)
    · ext i j; induction i using Fin.lastCases <;> simp
    · ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
  map_add' := fun ⟨⟨V₁, C₁⟩, ⟨⟨w₁, v₁⟩, c₁⟩⟩ ⟨⟨V₂, C₂⟩, ⟨⟨w₂, v₂⟩, c₂⟩⟩ ↦ by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i j; induction i using Fin.lastCases <;> simp
    · ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

private lemma continuous_actionLhsBlockEquiv (p n k : ℕ) [Fact p.Prime] :
    Continuous (actionLhsBlockEquiv p n k) := by
  refine Continuous.prodMk (continuous_pi fun i ↦
    (continuous_apply (Fin.castAdd k i)).comp
      (continuous_fst.comp (continuous_fst.comp continuous_snd)))
    (Continuous.prodMk ?_ ?_)
  · refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    induction i using Fin.lastCases with
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_matrix_entry i j).comp (continuous_fst.comp continuous_fst)
    | last =>
      simp only [Fin.snoc_last]
      exact (continuous_apply (Fin.castAdd k j)).comp
        (continuous_snd.comp (continuous_fst.comp continuous_snd))
  · refine continuous_augmentBorder1 (continuous_snd.comp continuous_fst)
      (continuous_pi fun i ↦ (continuous_apply (Fin.natAdd n i)).comp
        (continuous_fst.comp (continuous_fst.comp continuous_snd)))
      (continuous_pi fun j ↦ (continuous_apply (Fin.natAdd n j)).comp
        (continuous_snd.comp (continuous_fst.comp continuous_snd)))
      (continuous_snd.comp continuous_snd)

private lemma augmentBorder1_matrixLemmaBlock_eq {p n k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℤ_[p])
    (x₁ : Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin k) (Fin k) ℤ_[p])
    (x₂ : ((Fin (n + k) → ℤ_[p]) × (Fin (n + k) → ℤ_[p])) × ℤ_[p]) :
    augmentBorder1 (matrixLemmaBlock M x₁.1 x₁.2) x₂.1.1 x₂.1.2 x₂.2 =
      (actionOfDeltaBlock M (actionLhsBlockEquiv p n k (x₁, x₂)).1
        (actionLhsBlockEquiv p n k (x₁, x₂)).2.1
        (actionLhsBlockEquiv p n k (x₁, x₂)).2.2).reindex
        (finCongr (Nat.add_assoc n k 1)).symm (finCongr (Nat.add_assoc n k 1)).symm := by
  rcases x₁ with ⟨V, C₀⟩
  rcases x₂ with ⟨⟨wCol, vRow⟩, c⟩
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  dsimp only [Equiv.symm_symm]
  induction i using Fin.lastCases with
  | cast ik =>
    induction ik using Fin.addCases with
    | left i =>
      rw [finCongr_add_assoc1_castAdd_castSucc]
      induction j using Fin.lastCases with
      | cast jk =>
        induction jk using Fin.addCases with
        | left j =>
          rw [finCongr_add_assoc1_castAdd_castSucc]
          simp [actionLhsBlockEquiv]
        | right j =>
          rw [augmentBorder1_castSucc_castSucc, matrixLemmaBlock_castAdd_natAdd,
            finCongr_add_assoc1_natAdd_castSucc]
          simp [actionLhsBlockEquiv, j.isLt]
      | last =>
        rw [finCongr_add_assoc1_last]
        simp [-Fin.natAdd_last, actionLhsBlockEquiv]
    | right i =>
      rw [finCongr_add_assoc1_natAdd_castSucc]
      induction j using Fin.lastCases with
      | cast jk =>
        induction jk using Fin.addCases with
        | left j =>
          rw [augmentBorder1_castSucc_castSucc, matrixLemmaBlock_natAdd_castAdd,
            finCongr_add_assoc1_castAdd_castSucc]
          simp [actionLhsBlockEquiv]
        | right j =>
          rw [augmentBorder1_castSucc_castSucc, matrixLemmaBlock_natAdd_natAdd,
            finCongr_add_assoc1_natAdd_castSucc]
          simp [actionLhsBlockEquiv]
      | last =>
        rw [augmentBorder1_castSucc_last, finCongr_add_assoc1_last]
        simp [-Fin.natAdd_last, actionLhsBlockEquiv]
  | last =>
    rw [finCongr_add_assoc1_last]
    induction j using Fin.lastCases with
    | cast jk =>
      induction jk using Fin.addCases with
      | left j =>
        rw [finCongr_add_assoc1_castAdd_castSucc]
        simp [-Fin.natAdd_last, actionLhsBlockEquiv]
      | right j =>
        rw [augmentBorder1_last_castSucc, finCongr_add_assoc1_natAdd_castSucc]
        simp [-Fin.natAdd_last, actionLhsBlockEquiv]
    | last =>
      rw [finCongr_add_assoc1_last]
      simp [-Fin.natAdd_last, actionLhsBlockEquiv]

private lemma haarProb_coker_actionOfDeltaBlock_eq_lhs {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {G : X0 p}
    (eG : matrixCoker M ≃+ Group0 G) (G' : X0 p) :
    (haarProb ((Fin n → ℤ_[p]) ×
        (Matrix (Fin (k + 1)) (Fin n) ℤ_[p] × Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p]))).real
        {x | Nonempty (matrixCoker (actionOfDeltaBlock M x.1 x.2.1 x.2.2) ≃+ Group0 G')} =
      ∑' G₁ : X0 p, probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G' := by
  let T₁ := Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin k) (Fin k) ℤ_[p]
  let T₂ := ((Fin (n + k) → ℤ_[p]) × (Fin (n + k) → ℤ_[p])) × ℤ_[p]
  let T₃ := (Fin n → ℤ_[p]) ×
    (Matrix (Fin (k + 1)) (Fin n) ℤ_[p] × Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p])
  let eBlock := actionLhsBlockEquiv p n k
  have he_cont : Continuous eBlock := continuous_actionLhsBlockEquiv p n k
  have hmap := haarProb_map_addEquiv eBlock he_cont
  have hML_cont : Continuous (fun x₁ : T₁ ↦ matrixLemmaBlock M x₁.1 x₁.2) :=
    continuous_matrixLemmaBlock continuous_const continuous_fst continuous_snd
  let S : Set (T₁ × T₂) :=
    {x | Nonempty (matrixCoker (augmentBorder1 (matrixLemmaBlock M x.1.1 x.1.2)
      x.2.1.1 x.2.1.2 x.2.2) ≃+ Group0 G')}
  have hS_open : IsOpen S := (isOpen_matrixCoker_addEquiv G').preimage <|
    continuous_augmentBorder1 (hML_cont.comp continuous_fst)
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  let S₃ : Set T₃ :=
    {y | Nonempty (matrixCoker (actionOfDeltaBlock M y.1 y.2.1 y.2.2) ≃+ Group0 G')}
  have hS₃_open : IsOpen S₃ := (isOpen_matrixCoker_addEquiv G').preimage <|
    continuous_actionOfDeltaBlock continuous_const continuous_fst
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have hpre : S = eBlock ⁻¹' S₃ := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, S₃]
    rw [augmentBorder1_matrixLemmaBlock_eq M x₁ x₂]
    exact nonempty_matrixCoker_reindex_iff _ _ G'
  let E : X0 p → Set T₁ :=
    fun G₁ ↦ {x₁ | Nonempty (matrixCoker (matrixLemmaBlock M x₁.1 x₁.2) ≃+ Group0 G₁)}
  have hE_meas : ∀ G₁, MeasurableSet (E G₁) := fun G₁ ↦
    ((isOpen_matrixCoker_addEquiv G₁).preimage hML_cont).measurableSet
  have hE_disj : Pairwise (Disjoint on E) := fun G₁ G₂ hne ↦ by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x₁ ⟨e₁⟩ ⟨e₂⟩
    exact hne ((isFiniteAbelianPGroupReps_group0 Fact.out).injective ⟨e₁.symm.trans e₂⟩)
  have hE_full : haarProb T₁ (⋃ G₁ : X0 p, E G₁)ᶜ = 0 :=
    measure_iUnion_compl_eq_zero_of_hasSum_one (haarProb T₁) hE_meas hE_disj
      (fun G₁ ↦ probDk_nonneg ⟨G⟩ G₁) (hasSum_probDk_one (⟨G⟩ : Xk p k))
      (fun G₁ ↦ haarProb_coker_matrixLemmaBlock_eq_probDk hM eG G₁)
  have hSlice : ∀ G₁ : X0 p, ∀ x₁ ∈ E G₁,
      (haarProb T₂).real (Prod.mk x₁ ⁻¹' S) = probDelta0 p G₁ G' := fun G₁ x₁ ⟨e₁⟩ ↦ by
    have hdet : (matrixLemmaBlock M x₁.1 x₁.2).det ≠ 0 :=
      finite_matrixCoker_iff_det_ne_zero.mp (Finite.of_equiv _ e₁.symm.toEquiv)
    exact haarProb_coker_augmentBorder1_eq_probDelta0 hdet e₁ G'
  have hprod := measureReal_prod_eq_tsum_of_partition (haarProb T₁) (haarProb T₂)
    hS_open.measurableSet hE_meas hE_disj hE_full
    (fun G₁ ↦ by rw [probDelta0_apply]; exact probDelta0K_nonneg G₁ G') hSlice
  have hRHS : ((haarProb T₁).prod (haarProb T₂)).real S =
      ∑' G₁ : X0 p, probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G' := by
    rw [hprod]
    refine tsum_congr fun G₁ ↦ ?_
    rw [haarProb_coker_matrixLemmaBlock_eq_probDk hM eG G₁]
  rw [← hRHS, haarProb_prod, hpre, Measure.real_def, Measure.real_def,
    ← Measure.map_apply he_cont.measurable hS₃_open.measurableSet, hmap]

private def actionRhsRowSwap (n k : ℕ) : Fin (n + (k + 1)) ≃ Fin ((n + 1) + k) :=
  ((finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin n))
      (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin 1))))).trans
    (Equiv.sumAssoc (Fin n) (Fin 1) (Fin k)).symm).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))).trans finSumFinEquiv)

private lemma actionRhsRowSwap_castAdd (n k : ℕ) (r : Fin n) :
    actionRhsRowSwap n k (Fin.castAdd (k + 1) r) = Fin.castAdd k r.castSucc := by
  simp [actionRhsRowSwap, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
  rfl

private lemma actionRhsRowSwap_natAdd_castSucc (n k : ℕ) (r : Fin k) :
    actionRhsRowSwap n k (Fin.natAdd n r.castSucc) = Fin.natAdd (n + 1) r := by
  have h : r.castSucc = Fin.castAdd 1 r := rfl
  rw [h]
  simp [actionRhsRowSwap, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_apply_right]

private lemma actionRhsRowSwap_natAdd_last (n k : ℕ) :
    actionRhsRowSwap n k (Fin.natAdd n (Fin.last k)) = Fin.castAdd k (Fin.last n) := by
  have h : Fin.last k = Fin.natAdd k (0 : Fin 1) := by ext; simp
  rw [h]
  ext
  simp [actionRhsRowSwap, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right]

private def actionRhsColsEquiv (p n k : ℕ) [Fact p.Prime] :
    (Matrix (Fin (k + 1)) (Fin n) ℤ_[p] × Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p]) ≃+
    Matrix (Fin ((n + 1) + k)) (Fin (k + 1)) ℤ_[p] where
  toFun := fun ⟨Brows, C⟩ ↦
    (augmentRows Brows.transpose C.transpose).reindex (actionRhsRowSwap n k)
      (Equiv.refl (Fin (k + 1)))
  invFun := fun Z ↦
    let Z' := Z.reindex (actionRhsRowSwap n k).symm (Equiv.refl (Fin (k + 1)))
    ((Matrix.of fun i j ↦ Z' (Fin.castAdd (k + 1) j) i),
     (Matrix.of fun i j ↦ Z' (Fin.natAdd n j) i))
  left_inv := fun ⟨Brows, C⟩ ↦ Prod.ext
    (by ext i j; simp [Matrix.reindex_apply])
    (by ext i j; simp [Matrix.reindex_apply])
  right_inv := fun Z ↦ by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨r, rfl⟩ := (actionRhsRowSwap n k).surjective i
    rw [(actionRhsRowSwap n k).symm_apply_apply]
    induction r using Fin.addCases <;> simp [Matrix.reindex_apply]
  map_add' := fun _ _ ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    generalize (actionRhsRowSwap n k).symm i = r
    induction r using Fin.addCases <;> simp

private lemma continuous_actionRhsColsEquiv (p n k : ℕ) [Fact p.Prime] :
    Continuous (actionRhsColsEquiv p n k) := by
  refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun x : Matrix (Fin (k + 1)) (Fin n) ℤ_[p] ×
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p] ↦
    (augmentRows x.1.transpose x.2.transpose) ((actionRhsRowSwap n k).symm i) j)
  generalize (actionRhsRowSwap n k).symm i = r
  induction r using Fin.addCases with
  | left r =>
    simp only [augmentRows_castAdd, Matrix.transpose_apply]
    exact (continuous_matrix_entry j r).comp continuous_fst
  | right r =>
    simp only [augmentRows_natAdd, Matrix.transpose_apply]
    exact (continuous_matrix_entry j r).comp continuous_snd

private lemma actionOfDeltaBlock_transpose_reindex {p n k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℤ_[p]) (w : Fin n → ℤ_[p])
    (Brows : Matrix (Fin (k + 1)) (Fin n) ℤ_[p])
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p]) :
    (actionOfDeltaBlock M w Brows C).transpose.reindex (actionRhsRowSwap n k) (Equiv.refl _) =
      augmentCols (augmentRows (augmentRow M.transpose w) 0)
        (actionRhsColsEquiv p n k (Brows, C)) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  induction j using Fin.addCases with
  | left j =>
    simp only [augmentCols_castAdd, Equiv.refl_symm, Equiv.refl_apply]
    obtain ⟨r, rfl⟩ := (actionRhsRowSwap n k).surjective i
    rw [(actionRhsRowSwap n k).symm_apply_apply]
    induction r using Fin.addCases with
    | left r =>
      rw [actionRhsRowSwap_castAdd]
      simp
    | right r =>
      induction r using Fin.lastCases with
      | cast r =>
        rw [actionRhsRowSwap_natAdd_castSucc]
        simp [r.isLt]
      | last =>
        rw [actionRhsRowSwap_natAdd_last]
        simp [-Fin.natAdd_last]
  | right j =>
    simp only [augmentCols_natAdd, actionRhsColsEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    generalize (actionRhsRowSwap n k).symm i = r
    induction r using Fin.addCases <;> simp

private lemma haarProb_coker_actionOfDeltaBlock_eq_rhs {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {G : X0 p}
    (eG : matrixCoker M ≃+ Group0 G) (G' : X0 p) :
    (haarProb ((Fin n → ℤ_[p]) ×
        (Matrix (Fin (k + 1)) (Fin n) ℤ_[p] × Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p]))).real
        {x | Nonempty (matrixCoker (actionOfDeltaBlock M x.1 x.2.1 x.2.2) ≃+ Group0 G')} =
      ∑' B : X0 p, probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G' := by
  let eCols := actionRhsColsEquiv p n k
  have heCols_cont : Continuous eCols := continuous_actionRhsColsEquiv p n k
  have hcol_map := haarProb_map_addEquiv eCols heCols_cont
  have hM_t : M.transpose.det ≠ 0 := by simpa using hM
  obtain ⟨eMt⟩ := nonempty_matrixCoker_transpose_addEquiv hM
  let eGt : matrixCoker M.transpose ≃+ Group0 G := eMt.trans eG
  let S : Set ((Fin n → ℤ_[p]) ×
      (Matrix (Fin (k + 1)) (Fin n) ℤ_[p] × Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p])) :=
    {x | Nonempty (matrixCoker (actionOfDeltaBlock M x.1 x.2.1 x.2.2) ≃+ Group0 G')}
  have hS_open : IsOpen S := (isOpen_matrixCoker_addEquiv G').preimage <|
    continuous_actionOfDeltaBlock continuous_const continuous_fst
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  let E : X0 p → Set (Fin n → ℤ_[p]) := fun B ↦
    {w | Nonempty (matrixCoker (augmentRow M.transpose w) ≃ₗ[ℤ_[p]] GroupK (⟨B⟩ : Xk p 1))}
  have hE_meas : ∀ B, MeasurableSet (E B) := fun B ↦ by
    let eRow : (Fin n → ℤ_[p]) ≃+ Matrix (Fin 1) (Fin n) ℤ_[p] :=
      { toFun := fun v ↦ Matrix.of fun _ j ↦ v j
        invFun := fun V j ↦ V 0 j
        left_inv := fun _ ↦ rfl
        right_inv := fun V ↦ by ext i j; fin_cases i; rfl
        map_add' := fun _ _ ↦ rfl }
    have he_cont : Continuous eRow :=
      continuous_matrixOf.mpr <| continuous_pi fun _ ↦ continuous_pi fun j ↦ continuous_apply j
    have hpre : E B = eRow ⁻¹'
        {V | Nonempty (matrixCoker (augmentRows M.transpose V) ≃ₗ[ℤ_[p]]
          GroupK (⟨B⟩ : Xk p 1))} := by
      ext w
      simp only [E, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [augmentRow_eq_augmentRows]
      rfl
    rw [hpre]
    exact ((isOpen_augmentRows_linearEquiv_groupK hM_t ⟨B⟩).preimage he_cont).measurableSet
  have hE_disj : Pairwise (Disjoint on E) := fun B₁ B₂ hne ↦ by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro w ⟨e₁⟩ ⟨e₂⟩
    have hEq := (existsUnique_xk_linearEquiv
      (isFGPadicModuleOfRank_groupK (⟨B₁⟩ : Xk p 1))).unique
      ⟨LinearEquiv.refl _ _⟩ ⟨e₁.symm.trans e₂⟩
    exact hne (congr_arg Xk.tors hEq)
  have hE_full : haarProb (Fin n → ℤ_[p]) (⋃ B : X0 p, E B)ᶜ = 0 := by
    have hcover : (⋃ B : X0 p, E B) = Set.univ := Set.eq_univ_of_forall fun w ↦ by
      have hPt := isAddPGroup_matrixCoker_of_det_ne_zero hM_t
      let eGLin : matrixCoker M.transpose ≃ₗ[ℤ_[p]] Group0 G :=
        (padicLinearEquivEquivAddEquiv hPt).symm eGt
      let S' : ShortExactExt ℤ_[p] (Fin 1 → ℤ_[p])
          (matrixCoker (augmentRows M.transpose (Matrix.of fun _ j ↦ w j))) (Group0 G) :=
        { inj := (augmentRowsShortExact hM_t _).inj
          proj := eGLin.toLinearMap.comp (augmentRowsShortExact hM_t _).proj
          inj_injective := (augmentRowsShortExact hM_t _).inj_injective
          proj_surjective := eGLin.surjective.comp (augmentRowsShortExact hM_t _).proj_surjective
          range_eq_ker := by
            rw [(augmentRowsShortExact hM_t _).range_eq_ker]; ext x; simp }
      let H := midClassK p 1 G S'.extClass
      obtain ⟨eH⟩ := (midClassK_extClass S' H).mp rfl
      refine Set.mem_iUnion.mpr ⟨H.tors, ?_⟩
      change Nonempty (matrixCoker (augmentRow M.transpose w) ≃ₗ[ℤ_[p]]
        GroupK (⟨H.tors⟩ : Xk p 1))
      rw [augmentRow_eq_augmentRows]
      exact ⟨eH⟩
    rw [hcover, Set.compl_univ, measure_empty]
  have hSlice : ∀ B : X0 p, ∀ w ∈ E B,
      (haarProb (Matrix (Fin (k + 1)) (Fin n) ℤ_[p] ×
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ_[p])).real (Prod.mk w ⁻¹' S) =
        probDk p (k + 1) ⟨B⟩ G' := fun B w ⟨ew⟩ ↦ by
    obtain ⟨eZ⟩ := matrixCoker_augmentRows_zero_linearEquiv (p := p) (k := k)
      (augmentRow M.transpose w)
    let eFin : ((Fin 1 → ℤ_[p]) × (Fin k → ℤ_[p])) ≃ₗ[ℤ_[p]] (Fin (k + 1) → ℤ_[p]) :=
      { toFun := fun ⟨a, b⟩ i ↦ Fin.snoc (α := fun _ ↦ ℤ_[p]) b (a 0) i
        invFun := fun u ↦ (fun _ ↦ u (Fin.last k), fun j ↦ u j.castSucc)
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by funext i; fin_cases i; simp) (by funext j; simp)
        right_inv := fun u ↦ by funext i; induction i using Fin.lastCases <;> simp
        map_add' := fun _ _ ↦ by funext i; induction i using Fin.lastCases <;> simp
        map_smul' := fun _ _ ↦ by funext i; induction i using Fin.lastCases <;> simp }
    let eLeft : matrixCoker (augmentRows (augmentRow M.transpose w)
        (0 : Matrix (Fin k) (Fin n) ℤ_[p])) ≃ₗ[ℤ_[p]] GroupK (⟨B⟩ : Xk p (k + 1)) :=
      (eZ.trans (ew.prodCongr (LinearEquiv.refl ℤ_[p] (Fin k → ℤ_[p])))).trans
        ((LinearEquiv.prodAssoc ℤ_[p] (Group0 B) (Fin 1 → ℤ_[p]) (Fin k → ℤ_[p])).trans
          ((LinearEquiv.refl ℤ_[p] (Group0 B)).prodCongr eFin))
    let SW : Set (Matrix (Fin ((n + 1) + k)) (Fin (k + 1)) ℤ_[p]) :=
      {Z | Nonempty (matrixCoker (augmentCols (augmentRows (augmentRow M.transpose w) 0) Z) ≃+
        Group0 G')}
    have hSW_open : IsOpen SW :=
      (isOpen_matrixCoker_addEquiv_of_eq (by omega) G').preimage <|
        continuous_augmentCols
          (continuous_const (y := augmentRows (augmentRow M.transpose w)
            (0 : Matrix (Fin k) (Fin n) ℤ_[p]))) continuous_id
    have hpre : Prod.mk w ⁻¹' S = eCols ⁻¹' SW := by
      ext ⟨Brows, C⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, SW]
      rw [nonempty_matrixCoker_transpose_addEquiv_iff]
      obtain ⟨er⟩ := matrixCoker_linearEquiv_of_row_reindex (actionRhsRowSwap n k)
        (actionOfDeltaBlock M w Brows C).transpose
      rw [actionOfDeltaBlock_transpose_reindex M w Brows C] at er
      exact ⟨fun ⟨a⟩ ↦ ⟨er.toAddEquiv.trans a⟩, fun ⟨a⟩ ↦ ⟨er.symm.toAddEquiv.trans a⟩⟩
    rw [hpre, Measure.real_def, ← Measure.map_apply heCols_cont.measurable hSW_open.measurableSet,
      hcol_map, ← Measure.real_def, haarProb_coker_augmentCols_eq_probDk eLeft G']
  rw [← haarProb_prod, measureReal_prod_eq_tsum_of_partition _ _ hS_open.measurableSet
    hE_meas hE_disj hE_full (fun B ↦ probDk_nonneg ⟨B⟩ G') hSlice]
  refine tsum_congr fun B ↦ ?_
  rw [haarProb_coker_augmentRow_eq_probDStar hM_t eGt ⟨B⟩, probDStar_eq_probSmallDelta0]

/-- **Lemma 3.14 (`\label{actionofdelta}`, first version)**: The main relation
$\Delta_0(d^k(G \times \mathbb{Z}_p^k)) = d^{k+1}(\mathbb{Z}_p^{k+1} \times \delta_0 G)$
at the level of transition probabilities. -/
theorem probDelta0_comp_probDk_trivial {p : ℕ} [Fact p.Prime] (k : ℕ) (G G' : X0 p) :
    (∑' G₁ : X0 p, probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G') =
      ∑' B : X0 p, probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G' := by
  obtain ⟨n, M, hM, ⟨eG⟩⟩ := exists_matrixCoker_addEquiv_group0 (p := p) G
  exact (haarProb_coker_actionOfDeltaBlock_eq_lhs hM eG G').symm.trans
    (haarProb_coker_actionOfDeltaBlock_eq_rhs hM eG G')

/-- Summability of the left-hand side of `probDelta0_comp_probDk_trivial`. -/
theorem summable_probDk_mul_probDelta0 {p : ℕ} [Fact p.Prime] (k : ℕ) (G G' : X0 p) :
    Summable fun G₁ : X0 p ↦ probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G' :=
  (hasSum_probDk_one (⟨G⟩ : Xk p k)).summable.of_nonneg_of_le
    (fun G₁ ↦ mul_nonneg (probDk_nonneg ⟨G⟩ G₁)
      (by rw [probDelta0_apply]; exact probDelta0K_nonneg G₁ G'))
    (fun G₁ ↦ mul_le_of_le_one_right (probDk_nonneg ⟨G⟩ G₁)
      (by rw [probDelta0_apply]; exact probDelta0K_le_one' G₁ G'))

/-- Summability of the right-hand side of `probDelta0_comp_probDk_trivial`. -/
theorem summable_probSmallDelta0_mul_probDk {p : ℕ} [Fact p.Prime] (k : ℕ) (G G' : X0 p) :
    Summable fun B : X0 p ↦ probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G' :=
  (hasSum_probSmallDelta0_one G).summable.of_nonneg_of_le
    (fun B ↦ mul_nonneg (probSmallDelta0_nonneg G B) (probDk_nonneg ⟨B⟩ G'))
    (fun B ↦ mul_le_of_le_one_right (probSmallDelta0_nonneg G B) (probDk_le_one ⟨B⟩ G'))

/-- `HasSum` version of `probDelta0_comp_probDk_trivial` (left-hand side summing to right-hand
side). -/
theorem hasSum_probDk_mul_probDelta0 {p : ℕ} [Fact p.Prime] (k : ℕ) (G G' : X0 p) :
    HasSum (fun G₁ : X0 p ↦ probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G')
      (∑' B : X0 p, probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G') :=
  (probDelta0_comp_probDk_trivial k G G') ▸ (summable_probDk_mul_probDelta0 k G G').hasSum

/-- `HasSum` version of `probDelta0_comp_probDk_trivial` (right-hand side summing to left-hand
side). -/
theorem hasSum_probSmallDelta0_mul_probDk {p : ℕ} [Fact p.Prime] (k : ℕ) (G G' : X0 p) :
    HasSum (fun B : X0 p ↦ probSmallDelta0 p G B * probDk p (k + 1) ⟨B⟩ G')
      (∑' G₁ : X0 p, probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G') :=
  (probDelta0_comp_probDk_trivial k G G').symm ▸
    (summable_probSmallDelta0_mul_probDk k G G').hasSum

/-- **Lemma 3.14 (`\label{actionofdelta}`, second version)**:
$\Delta_0(d^k(G \times \mathbb{Z}_p^k)) = d^{k+1}(\mathbb{Z}_p^k \times d^* G)$ via
`probDStar_eq_probSmallDelta0`. -/
theorem probDelta0_comp_probDk_trivial_eq_probDStar {p : ℕ} [Fact p.Prime] (k : ℕ) (G G' : X0 p) :
    (∑' G₁ : X0 p, probDk p k ⟨G⟩ G₁ * probDelta0 p G₁ G') =
      ∑' B : X0 p, probDStar p G ⟨B⟩ * probDk p (k + 1) ⟨B⟩ G' := by
  simp_rw [probDStar_eq_probSmallDelta0]
  exact probDelta0_comp_probDk_trivial k G G'

end MatrixLemmaAndMainRelation

end Papers.arxiv_2408_06492
