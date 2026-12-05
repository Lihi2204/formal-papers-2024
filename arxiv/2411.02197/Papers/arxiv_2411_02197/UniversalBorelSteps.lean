module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_02197.Coverage
public import Papers.arxiv_2411_02197.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Fractional-Part Borel Coverage Function and Alternating Step Bounds

This module formalizes the Borel fractional-part coverage function $\Phi$, the alternating step
quantities $b_t^I$, Claims 4.7--4.8 (`\label{cl:1}`, `\label{cl:2}`), and Venn atoms from Section
4.4 (`\label{sec:infalt}`) of Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Balázs
Maga, and Tamás Schwarcz, *Matroid Products via Submodular Coupling* (`arXiv:2411.02197v3`).

## Main declarations

* `borelSetAlgebra`, `isSetAlgebra_borel`: Borel $\sigma$-algebra on $\mathbb{R}$.
* `fractImage`, `fractCoverage`, `isNormalized_fractCoverage`, `isSetAlgCoverage_fractCoverage`:
  fractional-part image and explicit Borel coverage function $\Phi(A) = \lambda(\mathrm{fr}(A))$.
* `prefixFinset`, `coverageInterval`, `shiftedInterval`, `bStep`, `vennAtom`: prefix intervals
  $L_i$, shifted intervals $J_i^m$, alternating step quantities $b_t^I$, and Venn atoms.
* `bStep_nonneg`, `bStep_le_parent_sub_sum`: bounds on $b_t^I$ (`\label{cl:1}`, `\label{cl:2}`).

## Source correspondence

In `coupling_aic.tex` (`arXiv:2411.02197v3`):
* Section 4.4 (`\label{sec:infalt}`): measurability and $k$-alternating coverage property of
  $\Phi$, Claim 4.7 (`\label{cl:1}`, `bStep_nonneg`), and Claim 4.8 (`\label{cl:2}`,
  `bStep_le_parent_sub_sum`).
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function MeasureTheory

/-! ### 1. Borel Set Algebra and Fractional-Part Coverage Function -/

section BorelCoverage

/-- The Borel $\sigma$-algebra on $\mathbb{R}$, viewed as a set algebra. -/
def borelSetAlgebra : Set (Set ℝ) :=
  {A : Set ℝ | MeasurableSet A}

lemma borelSetAlgebra_def : borelSetAlgebra = {A : Set ℝ | MeasurableSet A} := by rfl

@[simp, grind =] lemma mem_borelSetAlgebra_iff {A : Set ℝ} :
    A ∈ borelSetAlgebra ↔ MeasurableSet A := by rfl

/-- The Borel subsets of $\mathbb{R}$ form a set algebra. -/
lemma isSetAlgebra_borel : IsSetAlgebra borelSetAlgebra where
  empty_mem := mem_borelSetAlgebra_iff.mpr MeasurableSet.empty
  compl_mem _ hA := mem_borelSetAlgebra_iff.mpr (mem_borelSetAlgebra_iff.mp hA).compl
  union_mem _ _ hA hB := mem_borelSetAlgebra_iff.mpr
    ((mem_borelSetAlgebra_iff.mp hA).union (mem_borelSetAlgebra_iff.mp hB))

/-- The fractional-part image $\{\mathrm{fr}(a) \mid a \in A\}$ of $A \subseteq \mathbb{R}$. -/
noncomputable def fractImage (A : Set ℝ) : Set ℝ :=
  Int.fract '' A

lemma fractImage_def (A : Set ℝ) : fractImage A = Int.fract '' A := by rfl

@[simp, grind =] lemma mem_fractImage_iff {A : Set ℝ} {y : ℝ} :
    y ∈ fractImage A ↔ ∃ a ∈ A, Int.fract a = y := by rfl

@[simp] lemma fractImage_empty : fractImage ∅ = ∅ := by
  simp [fractImage_def]

lemma fractImage_univ : fractImage univ = Ico (0 : ℝ) 1 := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y, trivial, Int.fract_eq_self.mpr hy⟩⟩
  rintro ⟨a, -, rfl⟩
  exact ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩

lemma fractImage_subset_Ico (A : Set ℝ) : fractImage A ⊆ Ico (0 : ℝ) 1 := by
  rintro _ ⟨a, _, rfl⟩
  exact ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩

lemma fractImage_mono {A B : Set ℝ} (h : A ⊆ B) : fractImage A ⊆ fractImage B :=
  image_mono h

lemma fractImage_union (A B : Set ℝ) :
    fractImage (A ∪ B) = fractImage A ∪ fractImage B :=
  image_union Int.fract A B

lemma fractImage_iUnion {ι : Type*} (A : ι → Set ℝ) :
    fractImage (⋃ i, A i) = ⋃ i, fractImage (A i) :=
  image_iUnion

private lemma fractImage_biUnion {ι : Type*} (p : ι → Prop) (A : ι → Set ℝ) :
    fractImage (⋃ (i) (_ : p i), A i) = ⋃ (i) (_ : p i), fractImage (A i) := by
  ext y
  simp only [fractImage_def, mem_image, mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hi, hx⟩, hxy⟩ ↦ ⟨i, hi, x, hx, hxy⟩,
    fun ⟨i, hi, x, hx, hxy⟩ ↦ ⟨x, ⟨i, hi, hx⟩, hxy⟩⟩

private lemma fractImage_eq_self_of_subset_Ico {A : Set ℝ} (hA : A ⊆ Ico (0 : ℝ) 1) :
    fractImage A = A := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y, hy, Int.fract_eq_self.mpr (hA hy)⟩⟩
  rintro ⟨a, ha, rfl⟩
  rwa [Int.fract_eq_self.mpr (hA ha)]

/-- Decomposition of `fractImage A` into shifted unit-interval slices. -/
lemma fractImage_eq_iUnion (A : Set ℝ) :
    fractImage A =
      ⋃ k : ℤ, (fun a : ℝ ↦ a - (k : ℝ)) '' (A ∩ Ico (k : ℝ) ((k : ℝ) + 1)) := by
  ext y
  simp only [mem_fractImage_iff, mem_iUnion, mem_image, mem_inter_iff, mem_Ico]
  refine ⟨fun ⟨a, ha, hay⟩ ↦ ⟨⌊a⌋, a, ⟨ha, Int.floor_le a, Int.lt_floor_add_one a⟩,
    hay ▸ rfl⟩, ?_⟩
  rintro ⟨k, a, ⟨ha, hk0, hk1⟩, rfl⟩
  refine ⟨a, ha, ?_⟩
  have hfl : (⌊a⌋ : ℝ) = k := Int.floor_eq_on_Ico' k a ⟨hk0, hk1⟩
  rw [Int.fract, hfl]

/-- The fractional-part image of a Borel subset of $\mathbb{R}$ is Borel measurable. -/
lemma measurableSet_fractImage {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (fractImage A) :=
  hA.image_fract

/-- The explicit universal coverage function $\Phi(A) = \lambda(\{\mathrm{fr}(a) \mid a \in A\})$
on Borel subsets of $\mathbb{R}$. -/
noncomputable def fractCoverage (A : Set ℝ) : ℝ :=
  volume.real (fractImage A)

lemma fractCoverage_def (A : Set ℝ) :
    fractCoverage A = volume.real (fractImage A) := by rfl

@[simp] lemma fractCoverage_empty : fractCoverage ∅ = 0 := by
  simp [fractCoverage_def]

@[simp] lemma fractCoverage_univ : fractCoverage univ = 1 := by
  rw [fractCoverage_def, fractImage_univ, Real.volume_real_Ico_of_le zero_le_one, sub_zero]

/-- The explicit fractional-part set function $\Phi$ is normalized. -/
theorem isNormalized_fractCoverage : IsNormalized fractCoverage :=
  isNormalized_iff.mpr fractCoverage_univ

private lemma kAltSum_zero_local {S : Type*} (φ : Set S → ℝ) (A₀ : Set S)
    (A : Fin 0 → Set S) : kAltSum φ 0 A₀ A = φ A₀ := by
  rw [kAltSum_def, Fintype.sum_unique]
  simp [show (default : Finset (Fin 0)) = ∅ from Finset.eq_empty_of_isEmpty _]

private lemma kAltSum_succ_local {S : Type*} (φ : Set S → ℝ) (k : ℕ) (A₀ : Set S)
    (A : Fin (k + 1) → Set S) :
    kAltSum φ (k + 1) A₀ A = kAltSum φ k A₀ (A ∘ Fin.castSucc) -
      kAltSum φ k (A₀ ∪ A (Fin.last k)) (A ∘ Fin.castSucc) := by
  rw [kAltSum_def, kAltSum_def, kAltSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun K : Finset (Fin (k + 1)) ↦ Fin.last k ∈ K), add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> symm
  · refine Finset.sum_nbij (·.map Fin.castSuccEmb) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ Finset.map_inj.mp h) (fun K hK ↦ ⟨K.preimage Fin.castSucc
        (Fin.castSucc_injective k).injOn, Finset.mem_univ _, by
        ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
        exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hxK ↦ (Fin.eq_castSucc_or_eq_last x).elim
          (fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ hxK, hi.symm⟩)
          fun hl ↦ absurd (hl ▸ hxK) (Finset.mem_filter.mp hK).2⟩⟩)
      (fun _ _ ↦ by rw [Finset.card_map]; congr 2; ext x; simp)
  · refine Finset.sum_nbij (fun K ↦ insert (Fin.last k) (K.map Fin.castSuccEmb))
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ by
        have he := congrArg (Finset.erase · (Fin.last k)) h
        rw [Finset.erase_insert (by simp), Finset.erase_insert (by simp)] at he
        exact Finset.map_inj.mp he)
      (fun K hK ↦ ⟨(K.erase (Fin.last k)).preimage Fin.castSucc (Fin.castSucc_injective k).injOn,
        Finset.mem_univ _, by
        ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
          Finset.mem_erase, Fin.castSuccEmb_apply]
        exact ⟨fun hx ↦ hx.elim (· ▸ (Finset.mem_filter.mp hK).2) fun ⟨i, hi, hix⟩ ↦ hix ▸ hi.2,
          fun hxK ↦ (Fin.eq_castSucc_or_eq_last x).elim
            (fun ⟨i, hi⟩ ↦ Or.inr ⟨i, ⟨Fin.castSucc_ne_last i, hi ▸ hxK⟩, hi.symm⟩) Or.inl⟩⟩)
      fun K _ ↦ by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, pow_succ, mul_neg_one,
          neg_mul, show A₀ ∪ (⋃ i ∈ insert (Fin.last k) (K.map Fin.castSuccEmb), A i) =
            (A₀ ∪ A (Fin.last k)) ∪ ⋃ i ∈ K, (A ∘ Fin.castSucc) i by ext x; simp [or_assoc]]

private lemma kAltSum_measureReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {k : ℕ} (hk : 0 < k) (B₀ : Set α) (hB₀ : MeasurableSet B₀)
    (B : Fin k → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    kAltSum μ.real k B₀ B = - μ.real ((⋂ i, B i) \ B₀) := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨n, rfl⟩
  clear hk
  induction n generalizing B₀ with
  | zero =>
    rw [kAltSum_succ_local, kAltSum_zero_local, kAltSum_zero_local]
    have hadd := measureReal_add_sdiff hB₀ (μ := μ) (t := B 0)
    have hi : (⋂ i : Fin 1, B i) = B 0 := by ext x; simp [Fin.forall_fin_one]
    rw [hi, show Fin.last 0 = (0 : Fin 1) from rfl]
    linarith
  | succ n ih =>
    rw [kAltSum_succ_local]
    have ih1 := ih B₀ hB₀ (B ∘ Fin.castSucc) (fun i ↦ hB i.castSucc)
    have ih2 := ih (B₀ ∪ B (Fin.last (n + 1))) (hB₀.union (hB _)) (B ∘ Fin.castSucc)
      (fun i ↦ hB i.castSucc)
    simp only [Function.comp_apply] at ih1 ih2
    rw [ih1, ih2]
    let S := (⋂ i : Fin (n + 1), B i.castSucc) \ B₀
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := S) (hB (Fin.last (n + 1)))
    have h1 : S ∩ B (Fin.last (n + 1)) = (⋂ i : Fin (n + 2), B i) \ B₀ := by
      ext x
      simp only [S, mem_inter_iff, mem_sdiff, mem_iInter, Fin.forall_fin_succ']
      tauto
    have h2 : S \ B (Fin.last (n + 1)) =
        (⋂ i : Fin (n + 1), B i.castSucc) \ (B₀ ∪ B (Fin.last (n + 1))) := by
      ext x
      simp only [S, mem_sdiff, mem_iInter, mem_union]
      tauto
    rw [h1, h2] at hsplit
    linarith

/-- The fractional-part set function $\Phi$ is a coverage function on the Borel $\sigma$-algebra
of $\mathbb{R}$. -/
theorem isSetAlgCoverage_fractCoverage : IsSetAlgCoverage borelSetAlgebra fractCoverage := by
  refine isSetAlgCoverage_iff.mpr ⟨fractCoverage_empty, fun k hk ↦ ?_⟩
  rw [satisfiesSetAlgKAlt_iff]
  intro A₀ hA₀ A hA
  rw [mem_borelSetAlgebra_iff] at hA₀
  simp_rw [mem_borelSetAlgebra_iff] at hA
  let μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have hμ : ∀ S : Set ℝ, S ⊆ Ico (0 : ℝ) 1 → volume.real S = μ.real S := fun S hS ↦ by
    rw [measureReal_restrict_apply' measurableSet_Ico, inter_eq_left.mpr hS]
  have hk_eq : kAltSum fractCoverage k A₀ A =
      kAltSum μ.real k (fractImage A₀) (fun i ↦ fractImage (A i)) := by
    rw [kAltSum_def, kAltSum_def]
    refine Finset.sum_congr rfl fun K _ ↦ congrArg _ ?_
    rw [fractCoverage_def, fractImage_union, fractImage_biUnion, hμ]
    exact union_subset (fractImage_subset_Ico A₀)
      (iUnion₂_subset fun i _ ↦ fractImage_subset_Ico (A i))
  rw [hk_eq, kAltSum_measureReal μ hk _ (measurableSet_fractImage hA₀) _
    (fun i ↦ measurableSet_fractImage (hA i))]
  linarith [measureReal_nonneg (μ := μ) (s := (⋂ i, fractImage (A i)) \ fractImage A₀)]

end BorelCoverage

/-! ### 2. Prefix Intervals, Alternating Coefficients $b_t^I$, and Claims on Bounds -/

section StepCoefficients

/-- Prefix finset $\{i \in \mathrm{Fin}\, q \mid i < t\}$. -/
def prefixFinset (q t : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun i : Fin q ↦ i.1 < t

lemma prefixFinset_def (q t : ℕ) :
    prefixFinset q t = Finset.univ.filter (fun i : Fin q ↦ i.1 < t) := by rfl

@[simp, grind =] lemma mem_prefixFinset_iff {q t : ℕ} {i : Fin q} :
    i ∈ prefixFinset q t ↔ i.1 < t := by
  simp [prefixFinset_def]

private lemma prefixFinset_val {q : ℕ} (t : Fin q) :
    prefixFinset q t.1 = Finset.Iio t := by
  ext i; rw [mem_prefixFinset_iff, Finset.mem_Iio]; exact Fin.lt_def.symm

private lemma prefixFinset_val_succ {q : ℕ} (t : Fin q) :
    prefixFinset q (t.1 + 1) = Finset.Iic t := by
  ext i; rw [mem_prefixFinset_iff, Finset.mem_Iic, Fin.le_def]; exact Nat.lt_succ_iff

/-- The subinterval $L_i = [\psi([i-1]), \psi([i]))$ assigned to index $i$. -/
def coverageInterval {q : ℕ} (ψ : Set (Fin q) → ℝ) (i : Fin q) : Set ℝ :=
  Ico (ψ (Finset.Iio i : Set (Fin q))) (ψ (Finset.Iic i : Set (Fin q)))

lemma coverageInterval_def {q : ℕ} (ψ : Set (Fin q) → ℝ) (i : Fin q) :
    coverageInterval ψ i =
      Ico (ψ (Finset.Iio i : Set (Fin q))) (ψ (Finset.Iic i : Set (Fin q))) := by rfl

private lemma measurableSet_coverageInterval {q : ℕ} (ψ : Set (Fin q) → ℝ) (i : Fin q) :
    MeasurableSet (coverageInterval ψ i) :=
  measurableSet_Ico

private lemma coverageInterval_subset_Ico {q : ℕ} {ψ : Set (Fin q) → ℝ} (hmono : Monotone ψ)
    (h0 : ψ ∅ = 0) (h1 : ψ univ = 1) (i : Fin q) :
    coverageInterval ψ i ⊆ Ico (0 : ℝ) 1 := by
  have hlo : (0 : ℝ) ≤ ψ (Finset.Iio i : Set (Fin q)) := h0 ▸ hmono (empty_subset _)
  have hhi : ψ (Finset.Iic i : Set (Fin q)) ≤ 1 := h1 ▸ hmono (subset_univ _)
  exact fun _ hx ↦ ⟨hlo.trans hx.1, hx.2.trans_le hhi⟩

private lemma pairwiseDisjoint_coverageInterval {q : ℕ} {ψ : Set (Fin q) → ℝ}
    (hmono : Monotone ψ) : Pairwise (Disjoint on coverageInterval ψ) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm ((le_of_not_gt hlt).lt_of_ne hij.symm)).symm
  have hsub : (Finset.Iic i : Set (Fin q)) ⊆ (Finset.Iio j : Set (Fin q)) := fun x hx ↦ by
    simp only [Finset.mem_coe, Finset.mem_Iic, Finset.mem_Iio] at hx ⊢
    exact hx.trans_lt hlt
  exact disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr ((hmono hsub).trans hx2.1) hx1.2

private lemma coverageInterval_props {q : ℕ} {ψ : Set (Fin q) → ℝ} (hcov : IsCoverageFn ψ)
    (hnorm : IsNormalized ψ) :
    Monotone ψ ∧ ψ ∅ = 0 ∧ ψ univ = 1 ∧
      (∀ i, coverageInterval ψ i ⊆ Ico (0 : ℝ) 1) ∧
      Pairwise (Disjoint on coverageInterval ψ) := by
  have hmono : Monotone ψ := satisfiesKAlt_one_iff_monotone.mp (hcov.satisfiesKAlt one_pos)
  have h0 : ψ ∅ = 0 := hcov.map_empty
  have h1 : ψ univ = 1 := isNormalized_iff.mp hnorm
  exact ⟨hmono, h0, h1, coverageInterval_subset_Ico hmono h0 h1,
    pairwiseDisjoint_coverageInterval hmono⟩

private lemma iUnion_coverageInterval {q : ℕ} (hq : 0 < q) {ψ : Set (Fin q) → ℝ}
    (hmono : Monotone ψ) (h0 : ψ ∅ = 0) (h1 : ψ univ = 1) :
    (⋃ i : Fin q, coverageInterval ψ i) = Ico (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset fun i ↦ coverageInterval_subset_Ico hmono h0 h1 i)
    fun x hx ↦ ?_
  let S : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ x < ψ (Finset.Iic i : Set (Fin q))
  have hS : S.Nonempty := by
    refine ⟨⟨q - 1, Nat.sub_lt hq zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have huniv : (Finset.Iic (⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ : Fin q) : Set (Fin q)) =
        univ := by
      ext j; simp only [Finset.mem_coe, Finset.mem_Iic, mem_univ, iff_true, Fin.le_def]
      exact Nat.le_sub_one_of_lt j.isLt
    rw [huniv, h1]; exact hx.2
  let i := S.min' hS
  have hi_mem := Finset.mem_filter.mp (S.min'_mem hS)
  refine mem_iUnion.mpr ⟨i, ?_, hi_mem.2⟩
  by_cases hi0 : i.1 = 0
  · have hio : (Finset.Iio i : Set (Fin q)) = ∅ := by
      ext j
      simp only [Finset.mem_coe, Finset.mem_Iio, mem_empty_iff_false, iff_false, Fin.lt_def]
      rw [hi0]; exact Nat.not_lt_zero j.1
    rw [hio, h0]; exact hx.1
  · let j : Fin q := ⟨i.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one).trans i.isLt⟩
    have hj_lt : j < i := Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one
    have hj_not : j ∉ S := fun hjS ↦ not_lt.mpr (S.min'_le j hjS) hj_lt
    have hj_le : ψ (Finset.Iic j : Set (Fin q)) ≤ x := by
      by_contra hlt
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩)
    have hio : (Finset.Iio i : Set (Fin q)) = (Finset.Iic j : Set (Fin q)) := by
      ext k; simp only [Finset.mem_coe, Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, j]
      omega
    rwa [hio]

private lemma volume_real_coverageInterval {q : ℕ} {ψ : Set (Fin q) → ℝ} (hmono : Monotone ψ)
    (i : Fin q) :
    volume.real (coverageInterval ψ i) =
      ψ (Finset.Iic i : Set (Fin q)) - ψ (Finset.Iio i : Set (Fin q)) := by
  have hle : ψ (Finset.Iio i : Set (Fin q)) ≤ ψ (Finset.Iic i : Set (Fin q)) :=
    hmono (Finset.coe_subset.mpr Finset.Iio_subset_Iic_self)
  exact Real.volume_real_Ico_of_le hle

/-- The $m$-th integer-shifted copy $J_i^m$ of $L_i$ inside $[m, m + 1)$. -/
def shiftedInterval {q : ℕ} (ψ : Set (Fin q) → ℝ) (m : ℕ) (i : Fin q) : Set ℝ :=
  (fun x : ℝ ↦ x + (m : ℝ)) '' coverageInterval ψ i

lemma shiftedInterval_def {q : ℕ} (ψ : Set (Fin q) → ℝ) (m : ℕ) (i : Fin q) :
    shiftedInterval ψ m i = (fun x : ℝ ↦ x + (m : ℝ)) '' coverageInterval ψ i := by rfl

/-- Alternating step quantity $b_t^I = \sum_{J \subseteq I \cup \{t\}} (-1)^{|J|+1}
\psi(([t-1] \setminus I) \cup J)$ governing the size of piece $B_t^I$. -/
noncomputable def bStep {q : ℕ} (ψ : Set (Fin q) → ℝ) (t : Fin q)
    (I : Finset (Fin q)) : ℝ :=
  ∑ J ∈ (insert t I).powerset,
    (-1 : ℝ) ^ (J.card + 1) *
      ψ (((Finset.Iio t \ I) ∪ J : Finset (Fin q)) : Set (Fin q))

lemma bStep_def {q : ℕ} (ψ : Set (Fin q) → ℝ) (t : Fin q) (I : Finset (Fin q)) :
    bStep ψ t I = ∑ J ∈ (insert t I).powerset, (-1 : ℝ) ^ (J.card + 1) *
      ψ (((Finset.Iio t \ I) ∪ J : Finset (Fin q)) : Set (Fin q)) := by rfl

lemma bStep_empty {q : ℕ} (ψ : Set (Fin q) → ℝ) (t : Fin q) :
    bStep ψ t ∅ = ψ (Finset.Iic t : Set (Fin q)) - ψ (Finset.Iio t : Set (Fin q)) := by
  classical
  rw [bStep_def, Finset.powerset_insert]
  simp only [Finset.powerset_empty, Finset.image_singleton, Finset.sdiff_empty]
  rw [show (insert t (∅ : Finset (Fin q))) = {t} from rfl,
    Finset.sum_union (Finset.disjoint_singleton.mpr (by simp)),
    Finset.sum_singleton, Finset.sum_singleton, Finset.card_empty, Finset.card_singleton,
    Finset.union_empty]
  have hu : ((Finset.Iio t ∪ {t} : Finset (Fin q)) : Set (Fin q)) =
      (Finset.Iic t : Set (Fin q)) := by
    ext x; simp only [Finset.coe_union, Finset.coe_singleton, mem_union, Finset.mem_coe,
      Finset.mem_Iio, mem_singleton_iff, Finset.mem_Iic]
    exact le_iff_lt_or_eq.symm
  rw [hu]; norm_num; ring

private lemma kAltSum_singleton_eq {q : ℕ} (ψ : Set (Fin q) → ℝ) (A₀ : Set (Fin q))
    (S : Finset (Fin q)) :
    ∑ J ∈ S.powerset, (-1 : ℝ) ^ J.card * ψ (A₀ ∪ (J : Set (Fin q))) =
      kAltSum ψ S.card A₀ (fun k ↦ {(S.equivFin.symm k : Fin q)}) := by
  classical
  let σ : Fin S.card ≃ ↥S := S.equivFin.symm
  let f : Fin S.card ↪ Fin q := ⟨fun k ↦ (σ k : Fin q), fun _ _ h ↦ σ.injective (Subtype.ext h)⟩
  rw [kAltSum_def]
  symm
  refine Finset.sum_nbij (·.map f)
    (fun K _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩; exact (σ k).2)
    (fun _ _ _ _ hm ↦ Finset.map_inj.mp hm)
    (fun L hL ↦ ⟨L.preimage f f.injective.injOn, Finset.mem_univ _, by
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨k, hk, hk'⟩ ↦ hk' ▸ hk, fun hxL ↦ ?_⟩
      have hxS : x ∈ S := Finset.mem_powerset.mp (Finset.mem_coe.mp hL) hxL
      have hfx : f (σ.symm ⟨x, hxS⟩) = x := by
        change (σ (σ.symm ⟨x, hxS⟩) : Fin q) = x; simp
      exact ⟨σ.symm ⟨x, hxS⟩, hfx.symm ▸ hxL, hfx⟩⟩)
    fun K _ ↦ by
      rw [Finset.card_map]
      congr 2
      ext x
      simp only [mem_union, mem_iUnion, mem_singleton_iff, Finset.mem_coe, Finset.mem_map]
      exact or_congr_right
        ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩, fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩⟩

/-- Every alternating step quantity $b_t^I$ is nonnegative when $\psi$ is a coverage function. -/
theorem bStep_nonneg {q : ℕ} {ψ : Set (Fin q) → ℝ} (hψ : IsCoverageFn ψ)
    (t : Fin q) (I : Finset (Fin q)) : 0 ≤ bStep ψ t I := by
  classical
  let S := insert t I
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨t, Finset.mem_insert_self t I⟩
  let A₀ : Set (Fin q) := (Finset.Iio t \ I : Finset (Fin q))
  have hkalt : bStep ψ t I =
      - kAltSum ψ S.card A₀ (fun k ↦ {(S.equivFin.symm k : Fin q)}) := by
    rw [← kAltSum_singleton_eq, bStep_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [pow_succ, mul_neg_one, neg_mul, Finset.coe_union]
  rw [hkalt]
  linarith [satisfiesKAlt_iff.mp (hψ.satisfiesKAlt hSpos) A₀
    (fun k ↦ {(S.equivFin.symm k : Fin q)})]

private lemma sum_Ico_sub_nat (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (F (k + 1) - F k) = F b - F a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]; ring

/-- Upper bound on $b_t^I$ by the parent capacity $b_{\max I}^{I \setminus \{\max I\}}$ minus
intermediate allocations $b_j^I$ for $\max I < j < t$. -/
theorem bStep_le_parent_sub_sum {q : ℕ} {ψ : Set (Fin q) → ℝ} (hψ : IsCoverageFn ψ)
    {t : Fin q} {I : Finset (Fin q)} (hI_sub : I ⊆ Finset.Iio t) (hI_ne : I.Nonempty) :
    bStep ψ t I ≤ bStep ψ (I.max' hI_ne) (I.erase (I.max' hI_ne)) -
      ∑ j ∈ Finset.Ioo (I.max' hI_ne) t, bStep ψ j I := by
  classical
  let m := I.max' hI_ne
  have hm_mem : m ∈ I := Finset.max'_mem I hI_ne
  have hm_lt : m < t := Finset.mem_Iio.mp (hI_sub hm_mem)
  let F : ℕ → ℝ := fun s ↦ ∑ J ∈ I.powerset, (-1 : ℝ) ^ J.card *
    ψ (((prefixFinset q s \ I) ∪ J : Finset (Fin q)) : Set (Fin q))
  have hb_step : ∀ j : Fin q, m < j → bStep ψ j I = F (j.1 + 1) - F j.1 := fun j hj ↦ by
    have hjI : j ∉ I := fun h ↦ not_lt.mpr (Finset.le_max' I j h) hj
    rw [bStep_def, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 : ∑ J ∈ I.powerset, (-1 : ℝ) ^ (J.card + 1) *
          ψ (((Finset.Iio j \ I) ∪ J : Finset (Fin q)) : Set (Fin q)) = - F j.1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [pow_succ, mul_neg_one, neg_mul, prefixFinset_val]
      have h2 : ∑ J ∈ I.powerset, (-1 : ℝ) ^ ((insert j J).card + 1) *
          ψ (((Finset.Iio j \ I) ∪ insert j J : Finset (Fin q)) : Set (Fin q)) =
          F (j.1 + 1) := by
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hjJ : j ∉ J := fun h ↦ hjI (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem hjJ, show J.card + 1 + 1 = J.card + 2 by ring,
          pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
        refine congrArg ((-1 : ℝ) ^ J.card * ψ ·) (ext fun x ↦ ?_)
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Iio,
          Finset.mem_insert, mem_prefixFinset_iff, Nat.lt_succ_iff, Fin.lt_def]
        refine ⟨fun hx ↦ hx.elim (fun h ↦ Or.inl ⟨h.1.le, h.2⟩)
          (fun h ↦ h.elim (fun hxj ↦ Or.inl ⟨hxj ▸ le_rfl, hxj ▸ hjI⟩) Or.inr), ?_⟩
        rintro (⟨hxj, hxI⟩ | hxJ)
        · rcases eq_or_lt_of_le hxj with heq | hlt
          · exact Or.inr (Or.inl (Fin.ext heq))
          · exact Or.inl ⟨hlt, hxI⟩
        · exact Or.inr (Or.inr hxJ)
      rw [h1, h2]; ring
    · intro J₁ hJ₁ J₂ hJ₂ heq
      have h1 : j ∉ J₁ := fun h ↦ hjI (Finset.mem_powerset.mp hJ₁ h)
      have h2 : j ∉ J₂ := fun h ↦ hjI (Finset.mem_powerset.mp hJ₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (Finset.erase · j) heq
    · rw [Finset.disjoint_left]
      rintro J hJ hJimg
      rcases Finset.mem_image.mp hJimg with ⟨K, _, rfl⟩
      exact hjI (Finset.mem_powerset.mp hJ (Finset.mem_insert_self j K))
  have hb_parent : bStep ψ m (I.erase m) = - F (m.1 + 1) := by
    rw [bStep_def, Finset.insert_erase hm_mem, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [pow_succ, mul_neg_one, neg_mul]
    refine congrArg (fun S ↦ - ((-1 : ℝ) ^ J.card * ψ S)) (ext fun x ↦ ?_)
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Iio,
      Finset.mem_erase, mem_prefixFinset_iff, Nat.lt_succ_iff, Fin.lt_def]
    refine ⟨fun hx ↦ hx.elim (fun ⟨hxm, hn⟩ ↦ Or.inl ⟨hxm.le, fun hxI ↦ hn ⟨?_, hxI⟩⟩) Or.inr,
      fun hx ↦ hx.elim (fun ⟨hxm, hxI⟩ ↦ Or.inl ⟨?_, fun ⟨_, h⟩ ↦ hxI h⟩) Or.inr⟩
    · exact ne_of_lt hxm
    · exact lt_of_le_of_ne hxm fun heq ↦ hxI (Fin.ext heq ▸ hm_mem)
  have hsum_ioc : ∑ j ∈ Finset.Ioc m t, bStep ψ j I = F (t.1 + 1) - F (m.1 + 1) := by
    have hbij : ∑ j ∈ Finset.Ioc m t, bStep ψ j I =
        ∑ k ∈ Finset.Ico (m.1 + 1) (t.1 + 1), (F (k + 1) - F k) := by
      refine Finset.sum_nbij Fin.val
        (fun j hj ↦ Finset.mem_Ico.mpr (by
          rcases Finset.mem_Ioc.mp hj with ⟨hmj, hjt⟩
          exact ⟨Fin.lt_def.mp hmj, Nat.lt_succ_of_le hjt⟩))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ by
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          refine ⟨⟨k, (Nat.lt_succ_iff.mp hk2).trans_lt t.isLt⟩, Finset.mem_Ioc.mpr
            ⟨Fin.lt_def.mpr hk1, Fin.le_def.mpr (Nat.lt_succ_iff.mp hk2)⟩, rfl⟩)
        (fun j hj ↦ hb_step j (Finset.mem_Ioc.mp hj).1)
    rw [hbij, sum_Ico_sub_nat F (Nat.succ_le_succ hm_lt.le)]
  have hsplit_ioc : Finset.Ioc m t = insert t (Finset.Ioo m t) := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
    refine ⟨fun ⟨hmj, hjt⟩ ↦ (eq_or_lt_of_le hjt).elim Or.inl fun h ↦ Or.inr ⟨hmj, h⟩, ?_⟩
    rintro (rfl | ⟨hmj, hjt⟩)
    · exact ⟨hm_lt, le_rfl⟩
    · exact ⟨hmj, hjt.le⟩
  have hsum_eq : bStep ψ t I + ∑ j ∈ Finset.Ioo m t, bStep ψ j I =
      F (t.1 + 1) - F (m.1 + 1) := by
    rw [hsplit_ioc, Finset.sum_insert (show t ∉ Finset.Ioo m t by simp)] at hsum_ioc
    exact hsum_ioc
  have hFt : F (t.1 + 1) ≤ 0 := by
    have hF_eq : F (t.1 + 1) =
        kAltSum ψ I.card ((Finset.Iic t \ I : Finset (Fin q)) : Set (Fin q))
          (fun k ↦ {(I.equivFin.symm k : Fin q)}) := by
      rw [← kAltSum_singleton_eq]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [← prefixFinset_val_succ t, Finset.coe_union]
    rw [hF_eq]
    exact satisfiesKAlt_iff.mp (hψ.satisfiesKAlt (Finset.card_pos.mpr hI_ne)) _ _
  linarith

private lemma bStep_sum_powerset {q : ℕ} (ψ : Set (Fin q) → ℝ) (t : Fin q)
    {I : Finset (Fin q)} (hI : I ⊆ Finset.Iio t) :
    ∑ J ∈ I.powerset, bStep ψ t J =
      ψ ((Finset.Iic t \ I : Finset (Fin q)) : Set (Fin q)) -
        ψ ((Finset.Iio t \ I : Finset (Fin q)) : Set (Fin q)) := by
  classical
  have hstep : ∀ J ∈ I.powerset, bStep ψ t J =
      ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
        (ψ ((Finset.Iic t \ (J \ K) : Finset (Fin q)) : Set (Fin q)) -
          ψ ((Finset.Iio t \ (J \ K) : Finset (Fin q)) : Set (Fin q))) := fun J hJ ↦ by
    have hJt : J ⊆ Finset.Iio t := (Finset.mem_powerset.mp hJ).trans hI
    have htJ : t ∉ J := fun h ↦ (Finset.mem_Iio.mp (hJt h)).ne rfl
    rw [bStep_def, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 : ∑ K ∈ J.powerset, (-1 : ℝ) ^ (K.card + 1) *
          ψ (((Finset.Iio t \ J) ∪ K : Finset (Fin q)) : Set (Fin q)) =
          - ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
            ψ ((Finset.Iio t \ (J \ K) : Finset (Fin q)) : Set (Fin q)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        have hKJ : K ⊆ J := Finset.mem_powerset.mp hK
        rw [pow_succ, mul_neg_one, neg_mul]
        refine congrArg (fun S ↦ - ((-1 : ℝ) ^ K.card * ψ S)) (ext fun x ↦ ?_)
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Iio]
        exact ⟨fun hx ↦ hx.elim (fun ⟨hx1, hx2⟩ ↦ ⟨hx1, fun h ↦ hx2 h.1⟩)
            fun hxK ↦ ⟨Finset.mem_Iio.mp (hJt (hKJ hxK)), fun h ↦ h.2 hxK⟩,
          fun ⟨hx1, hx2⟩ ↦ by
            by_cases hxK : x ∈ K
            · exact Or.inr hxK
            · exact Or.inl ⟨hx1, fun hxJ ↦ hx2 ⟨hxJ, hxK⟩⟩⟩
      have h2 : ∑ K ∈ J.powerset, (-1 : ℝ) ^ ((insert t K).card + 1) *
          ψ (((Finset.Iio t \ J) ∪ insert t K : Finset (Fin q)) : Set (Fin q)) =
          ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
            ψ ((Finset.Iic t \ (J \ K) : Finset (Fin q)) : Set (Fin q)) := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        have hKJ : K ⊆ J := Finset.mem_powerset.mp hK
        have htK : t ∉ K := fun h ↦ htJ (hKJ h)
        rw [Finset.card_insert_of_notMem htK, show K.card + 1 + 1 = K.card + 2 by ring,
          pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
        refine congrArg ((-1 : ℝ) ^ K.card * ψ ·) (ext fun x ↦ ?_)
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Iio,
          Finset.mem_insert, Finset.mem_Iic]
        refine ⟨fun hx ↦ hx.elim (fun ⟨hx1, hx2⟩ ↦ ⟨hx1.le, fun h ↦ hx2 h.1⟩)
          (fun hx' ↦ hx'.elim (fun hxt ↦ ⟨hxt ▸ le_rfl, fun h ↦ htJ (hxt ▸ h.1)⟩)
            fun hxK ↦ ⟨(Finset.mem_Iio.mp (hJt (hKJ hxK))).le, fun h ↦ h.2 hxK⟩),
          fun ⟨hx1, hx2⟩ ↦ ?_⟩
        rcases eq_or_lt_of_le hx1 with rfl | hxlt
        · exact Or.inr (Or.inl rfl)
        · by_cases hxK : x ∈ K
          · exact Or.inr (Or.inr hxK)
          · exact Or.inl ⟨hxlt, fun hxJ ↦ hx2 ⟨hxJ, hxK⟩⟩
      rw [h1, h2, add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ by ring
    · intro K₁ hK₁ K₂ hK₂ heq
      have h1 : t ∉ K₁ := fun h ↦ htJ (Finset.mem_powerset.mp hK₁ h)
      have h2 : t ∉ K₂ := fun h ↦ htJ (Finset.mem_powerset.mp hK₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (Finset.erase · t) heq
    · rw [Finset.disjoint_left]
      rintro K hK hKimg
      rcases Finset.mem_image.mp hKimg with ⟨L, _, rfl⟩
      exact htJ (Finset.mem_powerset.mp hK (Finset.mem_insert_self t L))
  rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
  have hbij : ∑ p ∈ I.powerset.sigma (fun J ↦ J.powerset), (-1 : ℝ) ^ p.2.card *
        (ψ ((Finset.Iic t \ (p.1 \ p.2) : Finset (Fin q)) : Set (Fin q)) -
          ψ ((Finset.Iio t \ (p.1 \ p.2) : Finset (Fin q)) : Set (Fin q))) =
      ∑ q' ∈ I.powerset.sigma (fun D ↦ (I \ D).powerset), (-1 : ℝ) ^ q'.2.card *
        (ψ ((Finset.Iic t \ q'.1 : Finset (Fin q)) : Set (Fin q)) -
          ψ ((Finset.Iio t \ q'.1 : Finset (Fin q)) : Set (Fin q))) :=
    Finset.sum_nbij (fun p ↦ ⟨p.1 \ p.2, p.2⟩)
      (fun p hp ↦ by
        rcases Finset.mem_sigma.mp hp with ⟨hJI, hKJ⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
          (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hJI)), Finset.mem_powerset.mpr
          fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hJI
            (Finset.mem_powerset.mp hKJ hx), fun h ↦ (Finset.mem_sdiff.mp h).2 hx⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg Sigma.fst heq
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
        exact Sigma.ext (by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2),
            h1, h2,
            Finset.sdiff_union_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2)])
          (heq_of_eq h2))
      (fun q' hq' ↦ by
        rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hq') with ⟨hDI, hK⟩
        have hs := Finset.mem_powerset.mp hK
        exact ⟨⟨q'.1 ∪ q'.2, q'.2⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hDI)
            (hs.trans Finset.sdiff_subset)),
            Finset.mem_powerset.mpr Finset.subset_union_right⟩),
          Sigma.ext (Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun _ hxD hxK ↦
            (Finset.mem_sdiff.mp (hs hxK)).2 hxD)) HEq.rfl⟩)
      fun _ _ ↦ rfl
  rw [hbij, ← Finset.sum_sigma' I.powerset (fun D ↦ (I \ D).powerset)
    (fun D K ↦ (-1 : ℝ) ^ K.card *
      (ψ ((Finset.Iic t \ D : Finset (Fin q)) : Set (Fin q)) -
        ψ ((Finset.Iio t \ D : Finset (Fin q)) : Set (Fin q))))]
  have hpow : ∀ s : Finset (Fin q), ∑ K ∈ s.powerset, (-1 : ℝ) ^ K.card =
      if s = ∅ then 1 else 0 := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha _ =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · rw [show ∑ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card =
            - ∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hx h), pow_succ,
            mul_neg_one], add_neg_cancel,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a s)]
      · intro x hx y hy hxy
        simpa [Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hx h)),
          Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hy h))] using
          congrArg (Finset.erase · a) hxy
      · rw [Finset.disjoint_left]; rintro K hK1 hK2
        rcases Finset.mem_image.mp hK2 with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self a u))
  rw [Finset.sum_congr rfl fun D hD ↦ show
      ∑ K ∈ (I \ D).powerset, (-1 : ℝ) ^ K.card *
        (ψ ((Finset.Iic t \ D : Finset (Fin q)) : Set (Fin q)) -
          ψ ((Finset.Iio t \ D : Finset (Fin q)) : Set (Fin q))) =
        if D = I then ψ ((Finset.Iic t \ I : Finset (Fin q)) : Set (Fin q)) -
          ψ ((Finset.Iio t \ I : Finset (Fin q)) : Set (Fin q)) else 0 by
    rw [← Finset.sum_mul, hpow]
    have hiff : I \ D = ∅ ↔ D = I := ⟨fun h ↦ Finset.Subset.antisymm (Finset.mem_powerset.mp hD)
      (Finset.sdiff_eq_empty_iff_subset.mp h), fun h ↦ h ▸ Finset.sdiff_self I⟩
    if hDI : D = I then subst hDI; simp
    else rw [ite_eq_right (hDI ∘ hiff.mp), ite_eq_right hDI, zero_mul],
    Finset.sum_ite_eq' I.powerset I]
  simp

end StepCoefficients

/-! ### 3. Venn Atoms of Fractional-Part Images -/

section VennAtoms

/-- The Venn atom of `fractImage (Q i)` over `i ∈ prefixFinset q s` corresponding to `I`. -/
noncomputable def vennAtom {q : ℕ} (Q : Fin q → Set ℝ) (s : ℕ) (I : Finset (Fin q)) : Set ℝ :=
  (⋂ i ∈ I, fractImage (Q i)) ∩
    (⋂ i ∈ prefixFinset q s \ I, Ico (0 : ℝ) 1 \ fractImage (Q i))

lemma vennAtom_def {q : ℕ} (Q : Fin q → Set ℝ) (s : ℕ) (I : Finset (Fin q)) :
    vennAtom Q s I = (⋂ i ∈ I, fractImage (Q i)) ∩
      (⋂ i ∈ prefixFinset q s \ I, Ico (0 : ℝ) 1 \ fractImage (Q i)) := by rfl

private lemma vennAtom_subset_Ico {q : ℕ} (Q : Fin q → Set ℝ) (s : ℕ) {I : Finset (Fin q)}
    (hI : I.Nonempty) : vennAtom Q s I ⊆ Ico (0 : ℝ) 1 := by
  rcases hI with ⟨i₀, hi₀⟩
  intro x hx
  exact fractImage_subset_Ico (Q i₀) (mem_iInter₂.mp hx.1 i₀ hi₀)

private lemma measurableSet_vennAtom {q : ℕ} (Q : Fin q → Set ℝ)
    (hQm : ∀ i, MeasurableSet (Q i)) (s : ℕ) (I : Finset (Fin q)) :
    MeasurableSet (vennAtom Q s I) := by
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter I.countable_toSet fun i _ ↦ measurableSet_fractImage (hQm i)
  · exact MeasurableSet.biInter (prefixFinset q s \ I).countable_toSet fun i _ ↦
      measurableSet_Ico.diff (measurableSet_fractImage (hQm i))

private lemma disjoint_vennAtom {q : ℕ} (Q : Fin q → Set ℝ) (s : ℕ) {I J : Finset (Fin q)}
    (hI : I ⊆ prefixFinset q s) (hJ : J ⊆ prefixFinset q s) (hne : I ≠ J) :
    Disjoint (vennAtom Q s I) (vennAtom Q s J) := by
  rw [disjoint_left]
  intro x hxI hxJ
  have hdiff : (∃ i ∈ I, i ∉ J) ∨ (∃ j ∈ J, j ∉ I) := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm h.1 h.2)
  rcases hdiff with ⟨i, hiI, hiJ⟩ | ⟨j, hjJ, hjI⟩
  · have h1 := mem_iInter₂.mp hxI.1 i hiI
    have h2 := mem_iInter₂.mp hxJ.2 i (Finset.mem_sdiff.mpr ⟨hI hiI, hiJ⟩)
    exact h2.2 h1
  · have h1 := mem_iInter₂.mp hxJ.1 j hjJ
    have h2 := mem_iInter₂.mp hxI.2 j (Finset.mem_sdiff.mpr ⟨hJ hjJ, hjI⟩)
    exact h2.2 h1

private lemma vennAtom_subset_coverageInterval_min' {q : ℕ} {ψ : Set (Fin q) → ℝ}
    (hmono : Monotone ψ) (h0 : ψ ∅ = 0) (h1 : ψ univ = 1) (Q : Fin q → Set ℝ) (s : ℕ)
    (hQL : ∀ i, coverageInterval ψ i ⊆ Q i)
    (hQsupp : ∀ i : Fin q, i.1 < s → fractImage (Q i) ⊆ ⋃ j ≤ i, coverageInterval ψ j)
    {I : Finset (Fin q)} (hI_sub : I ⊆ prefixFinset q s) (hI_ne : I.Nonempty) :
    vennAtom Q s I ⊆ coverageInterval ψ (I.min' hI_ne) := by
  let i₀ := I.min' hI_ne
  intro x hx
  have hi₀_mem : i₀ ∈ I := Finset.min'_mem I hI_ne
  have hi₀_lt : i₀.1 < s := mem_prefixFinset_iff.mp (hI_sub hi₀_mem)
  have hx_supp := hQsupp i₀ hi₀_lt (mem_iInter₂.mp hx.1 i₀ hi₀_mem)
  rcases mem_iUnion₂.mp hx_supp with ⟨j, hjle, hxj⟩
  rcases eq_or_lt_of_le hjle with rfl | hjlt
  · exact hxj
  · have hj_not : j ∉ I := fun hjI ↦ not_lt.mpr (Finset.min'_le I j hjI) hjlt
    have hj_s : j ∈ prefixFinset q s := mem_prefixFinset_iff.mpr (lt_trans hjlt hi₀_lt)
    have hxj_not := (mem_iInter₂.mp hx.2 j (Finset.mem_sdiff.mpr ⟨hj_s, hj_not⟩)).2
    have hxj_img : x ∈ fractImage (Q j) := by
      have hL : coverageInterval ψ j ⊆ Ico (0 : ℝ) 1 := coverageInterval_subset_Ico hmono h0 h1 j
      rw [← fractImage_eq_self_of_subset_Ico hL] at hxj
      exact fractImage_mono (hQL j) hxj
    exact absurd hxj_img hxj_not

private lemma volume_ne_top_of_subset_Ico {S : Set ℝ} (hS : S ⊆ Ico (0 : ℝ) 1) :
    volume S ≠ ⊤ :=
  ne_of_lt ((measure_mono hS).trans_lt (by simp [Real.volume_Ico]))


end VennAtoms

end Papers.arxiv_2411_02197
