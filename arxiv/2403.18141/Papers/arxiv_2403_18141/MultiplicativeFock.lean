module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2403_18141.FermionWedge
public import Papers.arxiv_2403_18141.FredholmTau
public import Papers.arxiv_2403_18141.SchurSpecialization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Multiplicative Statistics, Diagonal Fock Operators, and Casimir Commutation

This module formalizes the convergent infinite-product multiplicative functionals on Maya states
and shifted Young-diagram configurations, their finite-window inclusion–exclusion expansions, the
bounded diagonal operator $A_\sigma$ on the semi-infinite wedge Hilbert space `WedgeHilbert`, its
strong convergence from finite-window fermionic occupation products
$\prod_{k \in W} (1 - \sigma(k) \psi_k \psi_k^*)$, and the Casimir tensor commutation identity
$(A_\sigma \otimes A_\sigma) \Psi = \Psi (A_\sigma \otimes A_\sigma)$ from Pierre Lazag's *The 2D
Toda lattice hierarchy for multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`,
Sections 1.1 and 5).

## Main declarations

* `Papers.«arxiv-2403.18141».summable_weight_on_mayaState`,
  `Papers.«arxiv-2403.18141».summable_weight_on_shiftedSchurConfig`: summability of $\sigma$ along
  occupied sites of any Maya state and along shifted Young-diagram configurations under
  `IsSummableNegWeight σ`.
* `Papers.«arxiv-2403.18141».multipliable_of_mem_Icc_zero_one`,
  `Papers.«arxiv-2403.18141».mayaMultWeight`, `Papers.«arxiv-2403.18141».schurMultStat`,
  `Papers.«arxiv-2403.18141».mayaMultWeight_shiftMaya`,
  `Papers.«arxiv-2403.18141».mayaMultWeight_shiftMaya_mayaOfYoungDiagram`,
  `Papers.«arxiv-2403.18141».mayaMultWeight_posIndicator`,
  `Papers.«arxiv-2403.18141».schurMultStat_posIndicator`,
  `Papers.«arxiv-2403.18141».mayaMultWeight_insertSite`: convergent `[0, 1]`-valued infinite
  products on Maya states and Young diagrams, shift covariance, gap-probability indicator
  specializations, and single-site insert/erase factorization.
* `Papers.«arxiv-2403.18141».halfIntWindow`,
  `Papers.«arxiv-2403.18141».tendsto_prod_window_mayaMultWeight`,
  `Papers.«arxiv-2403.18141».tendsto_subset_sum_schurMultStat`,
  `Papers.«arxiv-2403.18141».tendsto_subset_sum_finset_schurMultStat`: finite-window product and
  inclusion–exclusion subset-sum convergence to `mayaMultWeight` and `schurMultStat`.
* `Papers.«arxiv-2403.18141».diagWeight`, `Papers.«arxiv-2403.18141».diagMultCLM`,
  `Papers.«arxiv-2403.18141».diagMultWindowCLM`,
  `Papers.«arxiv-2403.18141».shiftEquiv_symm_diagMultCLM`,
  `Papers.«arxiv-2403.18141».tendsto_diagMultWindowCLM`,
  `Papers.«arxiv-2403.18141».diagMultCLM_tensor_comm_psi`,
  `Papers.«arxiv-2403.18141».fockPairing_diagMultCLM_tensor_comm_psi`: bounded diagonal Fock
  operator $A_\sigma$, shift covariance, strong convergence of finite-window occupation products,
  and Casimir commutation with $\Psi = \sum_{k \in \mathbb{Z}'} \psi_k \otimes \psi_k^*$.

## Source correspondence

* Section 1.1, Proposition 1.2 (`prop:prop2`, `2D_Toda_mult._schur._main_1_.tex` lines 161--166):
  `schurMultStat`, `hasProd_schurMultStat`, `schurMultStat_mem_Icc`.
* Section 5, Lemmas 5.1--5.2 (`lem:commutation`, `lem:expansion`,
  `eq:Asigma1`--`eq:fredholmsigma`, `2D_Toda_mult._schur._main_1_.tex` lines 590--650):
  `mayaMultWeight`, `diagMultCLM`, `diagMultWindowCLM`, `shiftEquiv_symm_diagMultCLM`,
  `tendsto_subset_sum_schurMultStat`, `tendsto_diagMultWindowCLM`,
  `diagMultCLM_tensor_comm_psi`, `fockPairing_diagMultCLM_tensor_comm_psi`.

## Source notes

* Section 5 (`arXiv:2403.18141v3`, `2D_Toda_mult._schur._main_1_.tex:592`) defines
  $A_\sigma := \prod_{k \in \mathbb{Z}'} (I - \sigma(k)\psi_k\psi_k^*)$ directly; only the
  proof of Lemma 5.2 (`eq:fredholmsigma`, `2D_Toda_mult._schur._main_1_.tex:638`) retains the
  residual parenthesization $(1 - \sigma(k-n))\psi_{k-n}\psi_{k-n}^*$, where line 639 uses the
  intended expansion of $I - \sigma(k-n)\psi_{k-n}\psi_{k-n}^*$ (matching `diagMultCLM` and
  `tendsto_diagMultWindowCLM`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Convergent multiplicative functional on Maya states and shifted configurations -/

/-- Under `IsSummableNegWeight σ`, the weight `σ` is summable over the occupied half-integers of
any Maya state `S`. -/
theorem summable_weight_on_mayaState {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (S : LaurentSeries.MayaState) :
    Summable (fun x : {k : HalfInt // mayaMem S k = true} ↦ σ x.1) := by
  let f : HalfInt → ℝ := fun k ↦ if mayaMem S k = true then σ k else 0
  have hf : Summable f := by
    rw [HalfInt.summable_iff_nat]
    refine ⟨?_, ?_⟩
    · let P : Finset ℕ := (mayaPosFinset S).image fun k ↦ k.toInt.toNat
      refine summable_of_ne_finset_zero (s := P) fun n hn ↦ ?_
      dsimp only [f]
      refine ite_eq_right_iff.mpr fun hmem ↦ False.elim (hn ?_)
      refine Finset.mem_image.mpr ⟨⟨(n : ℤ)⟩, ?_, Int.toNat_natCast n⟩
      rw [mem_mayaPosFinset_iff]
      exact ⟨by rw [HalfInt.isPos_iff]; exact Int.natCast_nonneg n, hmem⟩
    · refine hσ.summable_neg.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      · dsimp only [f]; split_ifs <;> [exact hσ.nonneg _; exact le_rfl]
      · dsimp only [f]; split_ifs <;> [exact le_rfl; exact hσ.nonneg _]
  exact (hf.comp_injective Subtype.val_injective).congr fun x ↦ by
    dsimp only [Function.comp_apply, f]; have hx := x.2; split_ifs; rfl

/-- Compatibility between `mayaMem` on `mayaOfYoungDiagram μ` and `shiftedSchurConfig 0 μ`. -/
theorem mayaMem_mayaOfYoungDiagram_eq_true_iff (μ : YoungDiagram) (x : HalfInt) :
    mayaMem (LaurentSeries.mayaOfYoungDiagram μ) x = true ↔ x ∈ shiftedSchurConfig 0 μ := by
  rw [mem_shiftedSchurConfig_zero_iff_occ, mayaMem_def, halfIntToSite_apply, HalfInt.neg_toInt]

/-- Constructive decidability of membership in `shiftedSchurConfig 0 μ` via `mayaMem`. -/
instance instDecidableMemShiftedSchurConfigZero (μ : YoungDiagram) :
    DecidablePred (· ∈ shiftedSchurConfig 0 μ) :=
  fun x ↦ decidable_of_iff (mayaMem (LaurentSeries.mayaOfYoungDiagram μ) x = true)
    (mayaMem_mayaOfYoungDiagram_eq_true_iff μ x)

private def shiftedSchurConfigZeroEquiv (μ : YoungDiagram) :
    shiftedSchurConfig 0 μ ≃
      {k : HalfInt // mayaMem (LaurentSeries.mayaOfYoungDiagram μ) k = true} where
  toFun x := ⟨x.1, (mayaMem_mayaOfYoungDiagram_eq_true_iff μ x.1).mpr x.2⟩
  invFun x := ⟨x.1, (mayaMem_mayaOfYoungDiagram_eq_true_iff μ x.1).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under `IsSummableNegWeight σ`, the shifted weight `x ↦ σ (x - n)` is summable over
`shiftedSchurConfig 0 μ` for every `n : ℤ` and `μ : YoungDiagram`. -/
theorem summable_weight_on_shiftedSchurConfig {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (n : ℤ) (μ : YoungDiagram) :
    Summable (fun x : shiftedSchurConfig 0 μ ↦ σ (x.1.addInt (-n))) :=
  (shiftedSchurConfigZeroEquiv μ).summable_iff.mpr
    (summable_weight_on_mayaState (hσ.shift (-n)) (LaurentSeries.mayaOfYoungDiagram μ))

private lemma prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, g i ∈ Set.Icc (0 : ℝ) 1) : ∏ i ∈ s, g i ≤ 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons]
    have ha1 := (hg a (Finset.mem_cons_self a t)).1
    have ha2 := (hg a (Finset.mem_cons_self a t)).2
    have hp1 : 0 ≤ ∏ i ∈ t, g i :=
      Finset.prod_nonneg fun i hi ↦ (hg i (Finset.mem_cons_of_mem hi)).1
    have hp2 : ∏ i ∈ t, g i ≤ 1 := ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    nlinarith

private lemma hasProd_ciInf_of_mem_Icc_zero_one {ι : Type*} {g : ι → ℝ}
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    HasProd g (⨅ F : Finset ι, ∏ i ∈ F, g i) := by
  classical
  have hanti : Antitone (fun F : Finset ι ↦ ∏ i ∈ F, g i) := fun F₁ F₂ hle ↦ by
    dsimp only; rw [← Finset.prod_sdiff hle]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ (hg i).1)
      (prod_le_one_of_mem_Icc _ fun i _ ↦ hg i)
  have hbdd : BddBelow (Set.range fun F : Finset ι ↦ ∏ i ∈ F, g i) :=
    ⟨0, by rintro _ ⟨F, rfl⟩; exact Finset.prod_nonneg fun i _ ↦ (hg i).1⟩
  exact tendsto_atTop_ciInf hanti hbdd

/-- Any family of real numbers `g : ι → ℝ` taking values in `[0, 1]` is unconditionally
multipliable in `ℝ`. -/
theorem multipliable_of_mem_Icc_zero_one {ι : Type*} {g : ι → ℝ}
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) : Multipliable g :=
  (hasProd_ciInf_of_mem_Icc_zero_one hg).multipliable

/-- The unconditional infinite product of any family `g : ι → ℝ` valued in `[0, 1]` lies in
`[0, 1]`. -/
theorem tprod_mem_Icc_zero_one {ι : Type*} {g : ι → ℝ}
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) : (∏' i, g i) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasProd_ciInf_of_mem_Icc_zero_one hg).tprod_eq]
  have hbdd : BddBelow (Set.range fun F : Finset ι ↦ ∏ i ∈ F, g i) :=
    ⟨0, by rintro _ ⟨F, rfl⟩; exact Finset.prod_nonneg fun i _ ↦ (hg i).1⟩
  exact ⟨le_ciInf fun F ↦ Finset.prod_nonneg fun i _ ↦ (hg i).1,
    (ciInf_le hbdd (∅ : Finset ι)).trans_eq Finset.prod_empty⟩

private lemma tprod_le_prod_of_mem_Icc_zero_one {ι : Type*} {g : ι → ℝ}
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (F : Finset ι) :
    (∏' i, g i) ≤ ∏ i ∈ F, g i := by
  rw [(hasProd_ciInf_of_mem_Icc_zero_one hg).tprod_eq]
  exact ciInf_le ⟨0, by rintro _ ⟨G, rfl⟩; exact Finset.prod_nonneg fun i _ ↦ (hg i).1⟩ F

/-- Infinite-product multiplicative weight $\prod_{k \in S} (1 - \sigma(k))$ of a Maya state `S`.
-/
noncomputable def mayaMultWeight (σ : HalfInt → ℝ) (S : LaurentSeries.MayaState) : ℝ :=
  ∏' x : {k : HalfInt // mayaMem S k = true}, (1 - σ x.1)

/-- Definitional expansion of `mayaMultWeight`. -/
theorem mayaMultWeight_def (σ : HalfInt → ℝ) (S : LaurentSeries.MayaState) :
    mayaMultWeight σ S = ∏' x : {k : HalfInt // mayaMem S k = true}, (1 - σ x.1) := by rfl

/-- Shifted multiplicative statistic $\prod_{x \in \mathfrak{S}_0(\mu)} (1 - \sigma(x - n))$ of a
Young diagram `μ` at charge shift `n`. -/
noncomputable def schurMultStat (σ : HalfInt → ℝ) (n : ℤ) (μ : YoungDiagram) : ℝ :=
  ∏' x : shiftedSchurConfig 0 μ, (1 - σ (x.1.addInt (-n)))

/-- Definitional expansion of `schurMultStat`. -/
theorem schurMultStat_def (σ : HalfInt → ℝ) (n : ℤ) (μ : YoungDiagram) :
    schurMultStat σ n μ = ∏' x : shiftedSchurConfig 0 μ, (1 - σ (x.1.addInt (-n))) := by rfl

private lemma one_sub_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩

private lemma mayaMultWeight_mem_Icc_of_mem_Icc {σ : HalfInt → ℝ}
    (hσ : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1) (S : LaurentSeries.MayaState) :
    mayaMultWeight σ S ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mayaMultWeight_def]
  exact tprod_mem_Icc_zero_one fun x ↦ one_sub_mem_Icc (hσ x.1)

/-- Unconditional product convergence for `mayaMultWeight σ S` under `IsSummableNegWeight σ`. -/
theorem hasProd_mayaMultWeight {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (S : LaurentSeries.MayaState) :
    HasProd (fun x : {k : HalfInt // mayaMem S k = true} ↦ 1 - σ x.1) (mayaMultWeight σ S) := by
  rw [mayaMultWeight_def]
  exact (multipliable_of_mem_Icc_zero_one fun x ↦
    one_sub_mem_Icc ⟨hσ.nonneg _, hσ.le_one _⟩).hasProd

/-- Unconditional product convergence for `schurMultStat σ n μ` under `IsSummableNegWeight σ`. -/
theorem hasProd_schurMultStat {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (n : ℤ) (μ : YoungDiagram) :
    HasProd (fun x : shiftedSchurConfig 0 μ ↦ 1 - σ (x.1.addInt (-n))) (schurMultStat σ n μ) := by
  rw [schurMultStat_def]
  exact (multipliable_of_mem_Icc_zero_one fun x ↦
    one_sub_mem_Icc ⟨hσ.nonneg _, hσ.le_one _⟩).hasProd

/-- Every `mayaMultWeight σ S` lies in `[0, 1]` when `IsSummableNegWeight σ`. -/
theorem mayaMultWeight_mem_Icc {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (S : LaurentSeries.MayaState) : mayaMultWeight σ S ∈ Set.Icc (0 : ℝ) 1 :=
  mayaMultWeight_mem_Icc_of_mem_Icc (fun k ↦ ⟨hσ.nonneg k, hσ.le_one k⟩) S

/-- Every `schurMultStat σ n μ` lies in `[0, 1]` when `IsSummableNegWeight σ`. -/
theorem schurMultStat_mem_Icc {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (n : ℤ) (μ : YoungDiagram) : schurMultStat σ n μ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [schurMultStat_def]
  exact tprod_mem_Icc_zero_one fun x ↦ one_sub_mem_Icc ⟨hσ.nonneg _, hσ.le_one _⟩

/-- At `σ = 0`, `mayaMultWeight 0 S` equals `1`. -/
@[simp, grind =]
theorem mayaMultWeight_zero (S : LaurentSeries.MayaState) : mayaMultWeight 0 S = 1 := by
  simp [mayaMultWeight_def]

/-- At `σ = 0`, `schurMultStat 0 n μ` equals `1`. -/
@[simp, grind =]
theorem schurMultStat_zero (n : ℤ) (μ : YoungDiagram) : schurMultStat 0 n μ = 1 := by
  simp [schurMultStat_def]

private def mayaShiftSubtypeEquiv (n : ℤ) (S : LaurentSeries.MayaState) :
    {k : HalfInt // mayaMem S k = true} ≃
      {k : HalfInt // mayaMem (shiftMaya n S) k = true} where
  toFun x := ⟨x.1.addInt n, by
    rw [mayaMem_shiftMaya, HalfInt.addInt_add, add_neg_cancel, HalfInt.addInt_zero]; exact x.2⟩
  invFun y := ⟨y.1.addInt (-n), by rw [← mayaMem_shiftMaya]; exact y.2⟩
  left_inv x := Subtype.ext (by
    dsimp only; rw [HalfInt.addInt_add, add_neg_cancel, HalfInt.addInt_zero])
  right_inv y := Subtype.ext (by
    dsimp only; rw [HalfInt.addInt_add, neg_add_cancel, HalfInt.addInt_zero])

/-- Shift covariance of `mayaMultWeight`: shifting a Maya state by `n` shifts the weight argument
by `+n`. -/
theorem mayaMultWeight_shiftMaya (σ : HalfInt → ℝ) (n : ℤ) (S : LaurentSeries.MayaState) :
    mayaMultWeight σ (shiftMaya n S) = mayaMultWeight (fun k ↦ σ (k.addInt n)) S := by
  rw [mayaMultWeight_def, mayaMultWeight_def, ← (mayaShiftSubtypeEquiv n S).tprod_eq]
  rfl

/-- Compatibility between `mayaMultWeight` on a shifted Young-diagram Maya state and
`schurMultStat`. -/
theorem mayaMultWeight_shiftMaya_mayaOfYoungDiagram (σ : HalfInt → ℝ) (n : ℤ)
    (μ : YoungDiagram) :
    mayaMultWeight σ (shiftMaya (-n) (LaurentSeries.mayaOfYoungDiagram μ)) =
      schurMultStat σ n μ := by
  rw [mayaMultWeight_shiftMaya, mayaMultWeight_def, schurMultStat_def,
    ← (shiftedSchurConfigZeroEquiv μ).tprod_eq]
  rfl

/-- At shift `0`, `mayaMultWeight` on `mayaOfYoungDiagram μ` equals `schurMultStat σ 0 μ`. -/
theorem mayaMultWeight_mayaOfYoungDiagram (σ : HalfInt → ℝ) (μ : YoungDiagram) :
    mayaMultWeight σ (LaurentSeries.mayaOfYoungDiagram μ) = schurMultStat σ 0 μ := by
  simpa using mayaMultWeight_shiftMaya_mayaOfYoungDiagram σ 0 μ

/-- Specializing `mayaMultWeight` to `HalfInt.posIndicator` gives the indicator of having no
occupied positive half-integers. -/
theorem mayaMultWeight_posIndicator (S : LaurentSeries.MayaState) :
    mayaMultWeight HalfInt.posIndicator S = if mayaPosFinset S = ∅ then 1 else 0 := by
  split_ifs with hemp
  · rw [mayaMultWeight_def]
    have h1 : (fun x : {k : HalfInt // mayaMem S k = true} ↦ 1 - HalfInt.posIndicator x.1) =
        fun _ ↦ (1 : ℝ) := by
      ext x
      have hnp : ¬0 ≤ x.1.toInt := fun hp ↦ by
        have hmem : x.1 ∈ mayaPosFinset S :=
          (mem_mayaPosFinset_iff S x.1).mpr ⟨(HalfInt.isPos_iff x.1).mpr hp, x.2⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      rw [HalfInt.posIndicator_apply]; split_ifs; norm_num
    rw [h1, tprod_one]
  · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨hpos, hmem⟩ := (mem_mayaPosFinset_iff S k₀).mp hk₀
    have hnn : 0 ≤ mayaMultWeight HalfInt.posIndicator S :=
      (mayaMultWeight_mem_Icc isSummableNegWeight_posIndicator S).1
    have hle : mayaMultWeight HalfInt.posIndicator S ≤ 0 := by
      rw [mayaMultWeight_def]
      refine (tprod_le_prod_of_mem_Icc_zero_one
        (fun x ↦ one_sub_mem_Icc (HalfInt.posIndicator_mem_Icc x.1))
        ({⟨k₀, hmem⟩} : Finset {k : HalfInt // mayaMem S k = true})).trans ?_
      rw [Finset.prod_singleton, HalfInt.posIndicator_apply]
      rw [HalfInt.isPos_iff] at hpos
      dsimp only
      split_ifs; norm_num
    linarith

/-- Specializing `schurMultStat` to `HalfInt.posIndicator` gives the gap indicator of
`∀ x ∈ shiftedSchurConfig 0 μ, x.toInt < n`. -/
theorem schurMultStat_posIndicator (n : ℤ) (μ : YoungDiagram) :
    schurMultStat HalfInt.posIndicator n μ =
      {μ' : YoungDiagram | ∀ x ∈ shiftedSchurConfig 0 μ', x.toInt < n}.indicator
        (fun _ ↦ (1 : ℝ)) μ := by
  rw [← mayaMultWeight_shiftMaya_mayaOfYoungDiagram, mayaMultWeight_posIndicator]
  have hiff : mayaPosFinset (shiftMaya (-n) (LaurentSeries.mayaOfYoungDiagram μ)) = ∅ ↔
      ∀ x ∈ shiftedSchurConfig 0 μ, x.toInt < n := by
    rw [Finset.eq_empty_iff_forall_notMem]
    refine ⟨fun h x hx ↦ ?_, fun h k hk ↦ ?_⟩
    · by_contra hge
      refine h (x.addInt (-n)) ((mem_mayaPosFinset_iff _ _).mpr ⟨?_, ?_⟩)
      · rw [HalfInt.isPos_iff, HalfInt.addInt_toInt]; omega
      · rw [mayaMem_shiftMaya, neg_neg, HalfInt.addInt_add, neg_add_cancel, HalfInt.addInt_zero]
        exact (mayaMem_mayaOfYoungDiagram_eq_true_iff μ x).mpr hx
    · obtain ⟨hkpos, hkmem⟩ := (mem_mayaPosFinset_iff _ _).mp hk
      rw [mayaMem_shiftMaya, neg_neg, mayaMem_mayaOfYoungDiagram_eq_true_iff] at hkmem
      have hlt := h (k.addInt n) hkmem
      rw [HalfInt.isPos_iff] at hkpos
      rw [HalfInt.addInt_toInt] at hlt
      omega
  by_cases hemp : mayaPosFinset (shiftMaya (-n) (LaurentSeries.mayaOfYoungDiagram μ)) = ∅
  · rw [ite_eq_left hemp, Set.indicator_of_mem (hiff.mp hemp)]
  · rw [ite_eq_right hemp, Set.indicator_of_notMem (hiff.not.mp hemp)]

private def insertSiteSubtypeEquiv {S : LaurentSeries.MayaState} {k : HalfInt}
    (hk : mayaMem S k = false) :
    Option {x : HalfInt // mayaMem S x = true} ≃
      {x : HalfInt // mayaMem (S.insertSite (halfIntToSite k)) x = true} where
  toFun o := match o with
    | none => ⟨k, by rw [mayaMem_def]; exact S.occ_insertSite_self (halfIntToSite k)⟩
    | some x => ⟨x.1, by
        rw [mayaMem_def, LaurentSeries.MayaState.occ_insertSite]
        split_ifs with h
        · rfl
        · exact mayaMem_def S x.1 ▸ x.2⟩
  invFun y :=
    if hyk : y.1 = k then none
    else some ⟨y.1, by
      have hocc := y.2
      rw [mayaMem_def, LaurentSeries.MayaState.occ_insertSite,
        ite_eq_right_iff.mpr fun hm ↦ absurd (halfIntToSite.injective hm) hyk] at hocc
      rwa [mayaMem_def]⟩
  left_inv o := by
    cases o with
    | none => simp
    | some x =>
      have hne : x.1 ≠ k := fun heq ↦ by have := heq ▸ x.2; simp [hk] at this
      simp [hne]
  right_inv y := by
    by_cases hyk : y.1 = k
    · simp only [hyk, ↓reduceDIte]; exact Subtype.ext hyk.symm
    · simp only [hyk, ↓reduceDIte]

private lemma hasProd_option {α : Type*} (f : Option α → ℝ) {a : ℝ}
    (h : HasProd (fun x : α ↦ f (some x)) a) :
    HasProd f (f none * a) := by
  classical
  rw [HasProd]
  have htop : ∀ᶠ s : Finset (Option α) in atTop, none ∈ s :=
    Filter.eventually_atTop.mpr ⟨{none}, fun s hs ↦ hs (Finset.mem_singleton_self none)⟩
  let g : Finset (Option α) → Finset α := fun s ↦
    s.preimage some (Option.some_injective α).injOn
  have hg_atTop : Tendsto g atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun F ↦
      ⟨F.map Function.Embedding.some, fun s hs x hx ↦ by
        simp only [g, Finset.mem_preimage]
        exact hs (Finset.mem_map.mpr ⟨x, hx, rfl⟩)⟩
  refine ((h.const_mul (f none)).comp hg_atTop).congr' ?_
  filter_upwards [htop] with s hns
  dsimp only [Function.comp_apply]
  have hs_eq : s = insert none ((g s).map Function.Embedding.some) := by
    ext o
    cases o with
    | none => simp [hns]
    | some a => simp [g]
  conv_rhs => rw [hs_eq]
  rw [Finset.prod_insert (by simp), Finset.prod_map]; rfl

/-- Single-site insertion factorization: inserting an unoccupied site `k` into `S` multiplies
`mayaMultWeight σ S` by `1 - σ k`. -/
theorem mayaMultWeight_insertSite {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    {S : LaurentSeries.MayaState} {k : HalfInt} (hk : mayaMem S k = false) :
    mayaMultWeight σ (S.insertSite (halfIntToSite k)) = (1 - σ k) * mayaMultWeight σ S := by
  let f : Option {x : HalfInt // mayaMem S x = true} → ℝ :=
    fun o ↦ 1 - σ ((insertSiteSubtypeEquiv hk o).1)
  have hopt : HasProd f ((1 - σ k) * mayaMultWeight σ S) :=
    hasProd_option f (hasProd_mayaMultWeight hσ S)
  exact (hasProd_mayaMultWeight hσ (S.insertSite (halfIntToSite k))).unique
    ((insertSiteSubtypeEquiv hk).hasProd_iff.mp hopt)

/-- Single-site erasure factorization: for an occupied site `k` of `S`, `mayaMultWeight σ S`
equals `(1 - σ k) * mayaMultWeight σ (S.eraseSite (halfIntToSite k))`. -/
theorem mayaMultWeight_eraseSite {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    {S : LaurentSeries.MayaState} {k : HalfInt} (hk : mayaMem S k = true) :
    mayaMultWeight σ S = (1 - σ k) * mayaMultWeight σ (S.eraseSite (halfIntToSite k)) := by
  have her : mayaMem (S.eraseSite (halfIntToSite k)) k = false := by
    rw [mayaMem_def]; exact S.occ_eraseSite_self (halfIntToSite k)
  have hins : (S.eraseSite (halfIntToSite k)).insertSite (halfIntToSite k) = S :=
    S.insertSite_eraseSite_of_occ (mayaMem_def S k ▸ hk)
  simpa only [hins] using (mayaMultWeight_insertSite hσ her)

/-! ### 2. Finite-window subset inclusion–exclusion limit -/

/-- Symmetric half-integer window `{-N - 1/2, ..., N + 1/2}` corresponding to
`toInt ∈ [-(N : ℤ) - 1, N]`. -/
def halfIntWindow (N : ℕ) : Finset HalfInt :=
  (Finset.Icc (-(N : ℤ) - 1) (N : ℤ)).map ⟨HalfInt.equivInt.symm, HalfInt.equivInt.symm.injective⟩

/-- Definitional expansion of `halfIntWindow`. -/
theorem halfIntWindow_def (N : ℕ) :
    halfIntWindow N = (Finset.Icc (-(N : ℤ) - 1) (N : ℤ)).map
      ⟨HalfInt.equivInt.symm, HalfInt.equivInt.symm.injective⟩ := by rfl

/-- Membership characterization for `halfIntWindow N`. -/
@[grind =]
theorem mem_halfIntWindow_iff (N : ℕ) (k : HalfInt) :
    k ∈ halfIntWindow N ↔ -(N : ℤ) - 1 ≤ k.toInt ∧ k.toInt ≤ (N : ℤ) := by
  rw [halfIntWindow_def, Finset.mem_map]
  refine ⟨fun ⟨m, hm, hmk⟩ ↦ ?_, fun hk ↦ ⟨k.toInt, Finset.mem_Icc.mpr hk, by ext; rfl⟩⟩
  rw [Finset.mem_Icc] at hm
  have hkm : m = k.toInt := congrArg HalfInt.toInt hmk
  rwa [← hkm]

/-- The symmetric windows `halfIntWindow N` exhaust `Finset HalfInt` along `Filter.atTop`. -/
theorem tendsto_halfIntWindow_atTop : Tendsto halfIntWindow atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun W ↦ ?_
  refine ⟨W.sup fun k ↦ k.toInt.natAbs, fun N hN k hk ↦ ?_⟩
  have hle : k.toInt.natAbs ≤ N :=
    (Finset.le_sup (f := fun x : HalfInt ↦ x.toInt.natAbs) hk).trans hN
  rw [mem_halfIntWindow_iff]
  omega

private lemma tendsto_finset_subtype_atTop {α : Type*} (p : α → Prop) [DecidablePred p] :
    Tendsto (fun W : Finset α ↦ W.subtype p) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun F ↦
    ⟨F.map (Function.Embedding.subtype p), fun _ hW x hx ↦
      Finset.mem_subtype.mpr (hW (Finset.mem_map.mpr ⟨x, hx, rfl⟩))⟩

private lemma prod_subtype_finset {α : Type*} (W : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (∏ b ∈ W.subtype p, f b.1) = ∏ k ∈ W.filter p, f k :=
  Finset.prod_bij (fun b _ ↦ b.1)
    (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hb, b.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
      Finset.mem_subtype.mpr (Finset.mem_filter.mp hk).1, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Finite-set filtered products of `1 - σ k` over `k ∈ W` with `mayaMem S k = true` converge
along `Filter.atTop` on `Finset HalfInt` to `mayaMultWeight σ S`. -/
theorem tendsto_prod_finset_mayaMultWeight {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (S : LaurentSeries.MayaState) :
    Tendsto (fun W : Finset HalfInt ↦
      ∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k))
      atTop (𝓝 (mayaMultWeight σ S)) := by
  refine ((hasProd_mayaMultWeight hσ S).comp
    (tendsto_finset_subtype_atTop (fun k : HalfInt ↦ mayaMem S k = true))).congr fun W ↦ ?_
  exact prod_subtype_finset W (fun k ↦ mayaMem S k = true) (fun k ↦ 1 - σ k)

/-- Symmetric-window products of `1 - σ k` over `halfIntWindow N` converge as `N → ∞` to
`mayaMultWeight σ S`. -/
theorem tendsto_prod_window_mayaMultWeight {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (S : LaurentSeries.MayaState) :
    Tendsto (fun N : ℕ ↦
      ∏ k ∈ (halfIntWindow N).filter (fun k ↦ mayaMem S k = true), (1 - σ k))
      atTop (𝓝 (mayaMultWeight σ S)) :=
  (tendsto_prod_finset_mayaMultWeight hσ S).comp tendsto_halfIntWindow_atTop

/-- Exact finite-window inclusion–exclusion identity: summing `(-1)^|X| (∏_{x ∈ X} a x)` over
subsets `X ⊆ W` satisfying `∀ x ∈ X, p x` equals `∏_{x ∈ W, p x} (1 - a x)`. -/
theorem sum_powerset_subset_eq_prod_filter (W : Finset HalfInt) (a : HalfInt → ℝ)
    (p : HalfInt → Prop) [DecidablePred p] :
    (∑ X ∈ W.powerset,
      (-1 : ℝ) ^ X.card * (∏ x ∈ X, a x) * (if ∀ x ∈ X, p x then 1 else 0)) =
      ∏ x ∈ W.filter p, (1 - a x) := by
  have hpow : ∀ X : Finset HalfInt,
      X ∈ (W.filter p).powerset ↔ X ∈ W.powerset ∧ ∀ x ∈ X, p x := fun X ↦ by
    simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨fun x hx ↦ (h hx).1, fun x hx ↦ (h hx).2⟩,
      fun ⟨hW, hp⟩ x hx ↦ ⟨hW hx, hp x hx⟩⟩
  have hsum : (∑ X ∈ W.powerset,
      (-1 : ℝ) ^ X.card * (∏ x ∈ X, a x) * (if ∀ x ∈ X, p x then 1 else 0)) =
      ∑ X ∈ (W.filter p).powerset, ∏ x ∈ X, (-a x) := by
    simp_rw [mul_boole]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun X ↦ ?_) fun X _ ↦ ?_
    · rw [Finset.mem_filter, hpow]
    · simp_rw [show ∀ x : HalfInt, -a x = (-1 : ℝ) * a x from fun _ ↦ by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hsum, ← Finset.prod_one_add]
  exact Finset.prod_congr rfl fun x _ ↦ by ring

/-- Inclusion–exclusion subset sums over `W.powerset` converge along `Filter.atTop` on
`Finset HalfInt` to `schurMultStat σ n μ`. -/
theorem tendsto_subset_sum_finset_schurMultStat {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (n : ℤ) (μ : YoungDiagram) :
    Tendsto (fun W : Finset HalfInt ↦
      ∑ X ∈ W.powerset, (-1 : ℝ) ^ X.card * (∏ x ∈ X, σ (x.addInt (-n))) *
        (if ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ then 1 else 0))
      atTop (𝓝 (schurMultStat σ n μ)) := by
  have hprod : Tendsto (fun W : Finset HalfInt ↦
      ∏ x ∈ W.filter (· ∈ shiftedSchurConfig 0 μ), (1 - σ (x.addInt (-n))))
      atTop (𝓝 (schurMultStat σ n μ)) := by
    refine ((hasProd_schurMultStat hσ n μ).comp
      (tendsto_finset_subtype_atTop (· ∈ shiftedSchurConfig 0 μ))).congr fun W ↦ ?_
    exact prod_subtype_finset W (· ∈ shiftedSchurConfig 0 μ) (fun x ↦ 1 - σ (x.addInt (-n)))
  exact hprod.congr fun W ↦
    (sum_powerset_subset_eq_prod_filter W (fun x ↦ σ (x.addInt (-n)))
      (· ∈ shiftedSchurConfig 0 μ)).symm

/-- Inclusion–exclusion subset sums over `(halfIntWindow N).powerset` converge as `N → ∞` to
`schurMultStat σ n μ`. -/
theorem tendsto_subset_sum_schurMultStat {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (n : ℤ) (μ : YoungDiagram) :
    Tendsto (fun N : ℕ ↦
      ∑ X ∈ (halfIntWindow N).powerset, (-1 : ℝ) ^ X.card * (∏ x ∈ X, σ (x.addInt (-n))) *
        (if ∀ x ∈ X, x ∈ shiftedSchurConfig 0 μ then 1 else 0))
      atTop (𝓝 (schurMultStat σ n μ)) :=
  (tendsto_subset_sum_finset_schurMultStat hσ n μ).comp tendsto_halfIntWindow_atTop

/-! ### 3. Bounded diagonal Fock operator $A_\sigma$ and Casimir commutation -/

/-- Bounded diagonal weight of `A_σ` at Maya state `S`, totalized to `0` outside `[0, 1]`-valued
weights so its norm is bounded by `1` for every `σ : HalfInt → ℝ`. -/
noncomputable def diagWeight (σ : HalfInt → ℝ) (S : LaurentSeries.MayaState) : ℂ :=
  {σ' : HalfInt → ℝ | ∀ k, σ' k ∈ Set.Icc (0 : ℝ) 1}.indicator
    (fun σ' ↦ (mayaMultWeight σ' S : ℂ)) σ

/-- Definitional expansion of `diagWeight`. -/
theorem diagWeight_def (σ : HalfInt → ℝ) (S : LaurentSeries.MayaState) :
    diagWeight σ S = {σ' : HalfInt → ℝ | ∀ k, σ' k ∈ Set.Icc (0 : ℝ) 1}.indicator
      (fun σ' ↦ (mayaMultWeight σ' S : ℂ)) σ := by rfl

/-- When `σ` takes values in `[0, 1]`, `diagWeight σ S` equals `(mayaMultWeight σ S : ℂ)`. -/
theorem diagWeight_of_mem_Icc {σ : HalfInt → ℝ} (h : ∀ k, σ k ∈ Set.Icc (0 : ℝ) 1)
    (S : LaurentSeries.MayaState) : diagWeight σ S = (mayaMultWeight σ S : ℂ) := by
  rw [diagWeight_def, Set.indicator_of_mem h]

/-- Under `IsSummableNegWeight σ`, `diagWeight σ S` equals `(mayaMultWeight σ S : ℂ)`. -/
theorem diagWeight_of_isSummableNegWeight {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (S : LaurentSeries.MayaState) : diagWeight σ S = (mayaMultWeight σ S : ℂ) :=
  diagWeight_of_mem_Icc (fun k ↦ ⟨hσ.nonneg k, hσ.le_one k⟩) S

/-- Every `diagWeight σ S` has complex norm at most `1`. -/
theorem norm_diagWeight_le_one (σ : HalfInt → ℝ) (S : LaurentSeries.MayaState) :
    ‖diagWeight σ S‖ ≤ 1 := by
  rw [diagWeight_def]
  by_cases h : σ ∈ {σ' : HalfInt → ℝ | ∀ k, σ' k ∈ Set.Icc (0 : ℝ) 1}
  · rw [Set.indicator_of_mem h]
    have hmem := mayaMultWeight_mem_Icc_of_mem_Icc h S
    rw [Complex.norm_of_nonneg hmem.1]
    exact hmem.2
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact zero_le_one

private lemma memℓp_diagMul (σ : HalfInt → ℝ) (u : WedgeHilbert) :
    Memℓp (fun S : LaurentSeries.MayaState ↦ diagWeight σ S * u S) 2 ∧
      ∀ hf : Memℓp (fun S ↦ diagWeight σ S * u S) 2,
        ‖(⟨fun S ↦ diagWeight σ S * u S, hf⟩ : WedgeHilbert)‖ ≤ 1 * ‖u‖ := by
  have hmem_u : Summable (fun S : LaurentSeries.MayaState ↦ ‖u S‖ ^ (2 : ℝ)) :=
    (lp.memℓp u).summable (by norm_num)
  have hpt (S : LaurentSeries.MayaState) :
      ‖diagWeight σ S * u S‖ ^ (2 : ℝ) ≤ ‖u S‖ ^ (2 : ℝ) := by
    rw [norm_mul]
    have hle : ‖diagWeight σ S‖ * ‖u S‖ ≤ ‖u S‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (norm_diagWeight_le_one σ S)
    exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have hsum : Summable (fun S : LaurentSeries.MayaState ↦ ‖diagWeight σ S * u S‖ ^ (2 : ℝ)) :=
    hmem_u.of_nonneg_of_le (fun _ ↦ by positivity) hpt
  refine ⟨(memℓp_gen_iff (by norm_num)).mpr hsum, fun hf ↦ ?_⟩
  rw [one_mul]
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg u) ?_
  have hnorm_u := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  simp only [ENNReal.toReal_ofNat] at hnorm_u ⊢
  rw [hnorm_u]
  exact hsum.tsum_le_tsum hpt hmem_u

/-- Bounded diagonal Fock operator $A_\sigma : \Lambda^{\frac{\infty}{2}}(\mathbb{Z}') \to
\Lambda^{\frac{\infty}{2}}(\mathbb{Z}')$ acting on `WedgeHilbert` by
`(diagMultCLM σ u) S = diagWeight σ S * u S`. -/
noncomputable def diagMultCLM (σ : HalfInt → ℝ) : WedgeHilbert →L[ℂ] WedgeHilbert :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun S ↦ diagWeight σ S * u S, (memℓp_diagMul σ u).1⟩
      map_add' := fun u v ↦ by ext S; exact mul_add (diagWeight σ S) (u S) (v S)
      map_smul' := fun c u ↦ by
        ext S; exact mul_left_comm (diagWeight σ S) c (u S) }
    1 fun u ↦ (memℓp_diagMul σ u).2 _

/-- Pointwise coordinate evaluation of `diagMultCLM σ` via `diagWeight`. -/
@[grind =]
theorem diagMultCLM_apply (σ : HalfInt → ℝ) (u : WedgeHilbert) (S : LaurentSeries.MayaState) :
    diagMultCLM σ u S = diagWeight σ S * u S := by
  simp only [diagMultCLM, LinearMap.mkContinuous_apply]; rfl

/-- Under `IsSummableNegWeight σ`, `diagMultCLM σ` multiplies coordinate `S` by
`(mayaMultWeight σ S : ℂ)`. -/
theorem diagMultCLM_apply_eval {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (u : WedgeHilbert) (S : LaurentSeries.MayaState) :
    diagMultCLM σ u S = (mayaMultWeight σ S : ℂ) * u S := by
  rw [diagMultCLM_apply, diagWeight_of_isSummableNegWeight hσ]

/-- Eigenvalue action of `diagMultCLM σ` on basis vectors `wedgeBasis S` under
`IsSummableNegWeight σ`. -/
theorem diagMultCLM_wedgeBasis {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (S : LaurentSeries.MayaState) :
    diagMultCLM σ (wedgeBasis S) = (mayaMultWeight σ S : ℂ) • wedgeBasis S := by
  ext S'
  rw [diagMultCLM_apply_eval hσ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, wedgeBasis_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Operator-norm bound `‖diagMultCLM σ‖ ≤ 1`. -/
theorem norm_diagMultCLM_le (σ : HalfInt → ℝ) : ‖diagMultCLM σ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun u ↦ (memℓp_diagMul σ u).2 _

/-- At `σ = 0`, `diagMultCLM 0` is the identity operator on `WedgeHilbert`. -/
@[simp, grind =]
theorem diagMultCLM_zero : diagMultCLM 0 = ContinuousLinearMap.id ℂ WedgeHilbert := by
  ext u S
  have h0 : ∀ k : HalfInt, (0 : HalfInt → ℝ) k ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  rw [diagMultCLM_apply, diagWeight_of_mem_Icc h0, mayaMultWeight_zero, Complex.ofReal_one,
    one_mul, ContinuousLinearMap.id_apply]

/-- Symmetry of `diagMultCLM σ` with respect to the $\mathbb{C}$-bilinear pairing `fockPairing`. -/
theorem fockPairing_diagMultCLM_left (σ : HalfInt → ℝ) (u v : WedgeHilbert) :
    fockPairing (diagMultCLM σ u) v = fockPairing u (diagMultCLM σ v) := by
  rw [fockPairing_def, fockPairing_def]
  refine tsum_congr fun S ↦ ?_
  rw [diagMultCLM_apply, diagMultCLM_apply]; ring

/-- Self-adjointness of `diagMultCLM σ` on `WedgeHilbert`. -/
@[simp, grind =]
theorem diagMultCLM_adjoint (σ : HalfInt → ℝ) : (diagMultCLM σ).adjoint = diagMultCLM σ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun S ↦ ?_
  have hstar : star (diagWeight σ S) = diagWeight σ S := by
    rw [diagWeight_def]
    by_cases h : σ ∈ {σ' : HalfInt → ℝ | ∀ k, σ' k ∈ Set.Icc (0 : ℝ) 1}
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  change inner ℂ (diagMultCLM σ u S) (v S) = inner ℂ (u S) (diagMultCLM σ v S)
  rw [diagMultCLM_apply, diagMultCLM_apply, RCLike.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, starRingEnd_apply, star_mul, hstar]
  ring

/-- Shift covariance of `diagMultCLM`: conjugating `diagMultCLM σ` by `shiftEquiv n` shifts the
weight argument by `+n`. -/
theorem shiftEquiv_symm_diagMultCLM {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (n : ℤ) (u : WedgeHilbert) :
    shiftEquiv (-n) (diagMultCLM σ (shiftEquiv n u)) =
      diagMultCLM (fun k ↦ σ (k.addInt n)) u := by
  ext S
  rw [shiftEquiv_apply_eval, neg_neg, diagMultCLM_apply_eval hσ, shiftEquiv_apply_eval,
    ← shiftMaya_add, neg_add_cancel, shiftMaya_zero, mayaMultWeight_shiftMaya,
    diagMultCLM_apply_eval (hσ.shift n)]

/-- Finite-window occupation product $\prod_{k \in W} (1 - \sigma(k) \psi_k \psi_k^*)$ on
`WedgeHilbert`, ordered along `HalfInt`. -/
noncomputable def diagMultWindowCLM (σ : HalfInt → ℝ) (W : Finset HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  ((W.sort (· ≤ ·)).map fun k ↦
    (1 : WedgeHilbert →L[ℂ] WedgeHilbert) - (σ k : ℂ) • (psiCLM k * psiStarCLM k)).prod

/-- Definitional expansion of `diagMultWindowCLM`. -/
theorem diagMultWindowCLM_def (σ : HalfInt → ℝ) (W : Finset HalfInt) :
    diagMultWindowCLM σ W = ((W.sort (· ≤ ·)).map fun k ↦
      (1 : WedgeHilbert →L[ℂ] WedgeHilbert) - (σ k : ℂ) • (psiCLM k * psiStarCLM k)).prod := by rfl

private lemma psiCLM_comp_psiStarCLM_apply_eval (k : HalfInt) (u : WedgeHilbert)
    (S : LaurentSeries.MayaState) :
    psiCLM k (psiStarCLM k u) S = if mayaMem S k = true then u S else 0 := by
  let m := halfIntToSite k
  rw [psiCLM_apply_eval]
  split_ifs with h
  · have her : mayaMem (S.eraseSite m) k = false := by
      rw [mayaMem_def]; exact S.occ_eraseSite_self m
    have hins : (S.eraseSite m).insertSite m = S :=
      S.insertSite_eraseSite_of_occ (mayaMem_def S k ▸ h)
    have hcnt : ((S.eraseSite m).insertSite m).countLt m = (S.eraseSite m).countLt m := by
      rw [hins]; exact (S.countLt_eraseSite_of_le le_rfl).symm
    rw [psiStarCLM_apply_eval]
    split_ifs with her'
    · rw [show halfIntToSite k = m from rfl, hcnt, hins, ← mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_mul]
    · exact absurd her her'
  · rfl

private lemma list_prod_one_sub_psi_apply_eval (σ : HalfInt → ℝ) (L : List HalfInt)
    (u : WedgeHilbert) (S : LaurentSeries.MayaState) :
    (((L.map fun k ↦ (1 : WedgeHilbert →L[ℂ] WedgeHilbert) -
        (σ k : ℂ) • (psiCLM k * psiStarCLM k)).prod) u) S =
      ((L.map fun k ↦ if mayaMem S k = true then (1 - (σ k : ℂ)) else 1).prod) * u S := by
  induction L with
  | nil => simp [one_apply_eq_self]
  | cons k tl ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      smul_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      psiCLM_comp_psiStarCLM_apply_eval]
    rw [ih]
    split_ifs <;> ring

private lemma list_prod_psi_mul_psiStar_apply_eval (L : List HalfInt)
    (u : WedgeHilbert) (S : LaurentSeries.MayaState) :
    (((L.map fun k ↦ psiCLM k * psiStarCLM k).prod) u) S =
      (if ∀ k ∈ L, mayaMem S k = true then (1 : ℂ) else 0) * u S := by
  induction L with
  | nil => simp [one_apply_eq_self]
  | cons k tl ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      psiCLM_comp_psiStarCLM_apply_eval, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases hk : mayaMem S k = true
    · by_cases htl : ∀ a ∈ tl, mayaMem S a = true
      · rw [ite_eq_left hk, ite_eq_left htl, ite_eq_left ⟨hk, htl⟩, one_mul]
      · rw [ite_eq_left hk, ite_eq_right htl, ite_eq_right (fun h ↦ htl h.2), zero_mul]
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk h.1), zero_mul]

/-- Coordinate evaluation of `diagMultWindowCLM σ W`: on Maya state `S`, it multiplies `u S` by
the finite filtered product `∏ k ∈ W.filter (mayaMem S · = true), (1 - σ k)`. -/
theorem diagMultWindowCLM_apply_eval (σ : HalfInt → ℝ) (W : Finset HalfInt)
    (u : WedgeHilbert) (S : LaurentSeries.MayaState) :
    diagMultWindowCLM σ W u S =
      ((∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k) : ℝ) : ℂ) * u S := by
  rw [diagMultWindowCLM_def, list_prod_one_sub_psi_apply_eval]
  congr 1
  let f : HalfInt → ℂ := fun k ↦ if mayaMem S k = true then (1 - (σ k : ℂ)) else 1
  have hsort : ((W.sort (· ≤ ·)).map f).prod = ∏ k ∈ W, f k := by
    rw [Finset.prod_eq_multiset_prod, ← W.sort_eq (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]
  rw [hsort]
  dsimp only [f]
  rw [← Finset.prod_filter (p := fun k ↦ mayaMem S k = true)
    (f := fun k ↦ (1 : ℂ) - (σ k : ℂ)), Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl

/-- Exact inclusion–exclusion operator expansion of `diagMultWindowCLM σ W` over `W.powerset`. -/
theorem diagMultWindowCLM_eq_sum_powerset (σ : HalfInt → ℝ) (W : Finset HalfInt) :
    diagMultWindowCLM σ W = ∑ X ∈ W.powerset,
      ((-1 : ℂ) ^ X.card * ∏ x ∈ X, (σ x : ℂ)) •
        (((X.sort (· ≤ ·)).map fun x ↦ psiCLM x * psiStarCLM x).prod) := by
  ext u S
  rw [diagMultWindowCLM_apply_eval]
  have hrhs : ((∑ X ∈ W.powerset,
      ((-1 : ℂ) ^ X.card * ∏ x ∈ X, (σ x : ℂ)) •
        (((X.sort (· ≤ ·)).map fun x ↦ psiCLM x * psiStarCLM x).prod)) u) S =
      ∑ X ∈ W.powerset, ((-1 : ℂ) ^ X.card * ∏ x ∈ X, (σ x : ℂ)) *
        ((if ∀ k ∈ X.sort (· ≤ ·), mayaMem S k = true then (1 : ℂ) else 0) * u S) := by
    induction W.powerset using Finset.cons_induction with
    | empty => simp
    | cons X s hX ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, lp.coeFn_add, Pi.add_apply, ih,
        smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        list_prod_psi_mul_psiStar_apply_eval]
  rw [hrhs]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have hreal := sum_powerset_subset_eq_prod_filter W σ (fun k ↦ mayaMem S k = true)
  rw [← hreal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hcond : (∀ k ∈ X.sort (· ≤ ·), mayaMem S k = true) ↔ ∀ k ∈ X, mayaMem S k = true := by
    simp [Finset.mem_sort]
  by_cases hc : ∀ k ∈ X, mayaMem S k = true
  · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]; push_cast; ring
  · rw [ite_eq_right hc, ite_eq_right (hcond.not.mpr hc)]; simp

/-- Strong operator convergence along `Filter.atTop` on `Finset HalfInt`: for every
`u : WedgeHilbert`, `diagMultWindowCLM σ W u → diagMultCLM σ u` in `WedgeHilbert`. -/
theorem tendsto_diagMultWindowCLM_atTop {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (u : WedgeHilbert) :
    Tendsto (fun W : Finset HalfInt ↦ diagMultWindowCLM σ W u) atTop (𝓝 (diagMultCLM σ u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hsum_u : Summable (fun S : LaurentSeries.MayaState ↦ ‖u S‖ ^ (2 : ℝ)) :=
    (lp.memℓp u).summable (by norm_num)
  have hhasSum : Tendsto (fun s : Finset LaurentSeries.MayaState ↦ ∑ S ∈ s, ‖u S‖ ^ (2 : ℝ))
      atTop (𝓝 (∑' S : LaurentSeries.MayaState, ‖u S‖ ^ (2 : ℝ))) := hsum_u.hasSum
  rw [Metric.tendsto_atTop] at hhasSum
  obtain ⟨F, hF⟩ := hhasSum (ε ^ 2 / 4) (by positivity)
  have htail : ∀ H : Finset LaurentSeries.MayaState,
      ∑ S ∈ H \ F, ‖u S‖ ^ (2 : ℝ) ≤ ε ^ 2 / 4 := fun H ↦ by
    have h1 := hF F le_rfl
    have h2 := hF (F ∪ H) Finset.subset_union_left
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hunion : F ∪ H = F ∪ (H \ F) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint F (H \ F) := Finset.disjoint_sdiff
    rw [hunion, Finset.sum_union hdisj] at h2
    have hle_tsum : ∑ S ∈ F ∪ (H \ F), ‖u S‖ ^ (2 : ℝ) ≤ ∑' S, ‖u S‖ ^ (2 : ℝ) :=
      hsum_u.sum_le_tsum _ fun _ _ ↦ by positivity
    rw [Finset.sum_union hdisj] at hle_tsum
    linarith
  have hpt_all : ∀ S : LaurentSeries.MayaState, Tendsto (fun W : Finset HalfInt ↦
      ‖(diagMultWindowCLM σ W u - diagMultCLM σ u) S‖ ^ (2 : ℝ)) atTop (𝓝 0) := fun S ↦ by
    have hd : Tendsto (fun W : Finset HalfInt ↦
        (∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k)) - mayaMultWeight σ S)
        atTop (𝓝 0) := by
      simpa using (tendsto_prod_finset_mayaMultWeight hσ S).sub_const (mayaMultWeight σ S)
    have hpt : Tendsto (fun W : Finset HalfInt ↦
        (((∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k)) -
          mayaMultWeight σ S) ^ 2) * (‖u S‖ ^ (2 : ℝ))) atTop (𝓝 0) := by
      simpa using (hd.pow 2).mul_const (‖u S‖ ^ (2 : ℝ))
    refine hpt.congr fun W ↦ ?_
    have hsub : (diagMultWindowCLM σ W u - diagMultCLM σ u) S =
        (((∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k)) -
          mayaMultWeight σ S : ℝ) : ℂ) * u S := by
      rw [lp.coeFn_sub, Pi.sub_apply, diagMultWindowCLM_apply_eval, diagMultCLM_apply_eval hσ,
        Complex.ofReal_sub, sub_mul]
    have hnorm : ‖(diagMultWindowCLM σ W u - diagMultCLM σ u) S‖ =
        |(∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k)) - mayaMultWeight σ S| *
          ‖u S‖ := by
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, Real.mul_rpow (abs_nonneg _) (norm_nonneg _), Real.rpow_two (|_|), sq_abs]
  have hfin_all : ∀ G : Finset LaurentSeries.MayaState, Tendsto (fun W : Finset HalfInt ↦
      ∑ S ∈ G, ‖(diagMultWindowCLM σ W u - diagMultCLM σ u) S‖ ^ (2 : ℝ)) atTop (𝓝 0) := fun G ↦ by
    induction G using Finset.cons_induction with
    | empty => simp
    | cons S₀ s _ ih =>
      simp_rw [Finset.sum_cons]
      simpa using (hpt_all S₀).add ih
  have hfin_tendsto := hfin_all F
  rw [Metric.tendsto_atTop] at hfin_tendsto
  obtain ⟨W₀, hW₀⟩ := hfin_tendsto (ε ^ 2 / 4) (by positivity)
  refine ⟨W₀, fun W hW ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle_half : ‖diagMultWindowCLM σ W u - diagMultCLM σ u‖ ≤ ε / Real.sqrt 2 := by
    refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
    simp only [ENNReal.toReal_ofNat]
    have hsq : (ε / Real.sqrt 2) ^ (2 : ℝ) = ε ^ 2 / 2 := by
      rw [Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    have hd_sum : Summable (fun S : LaurentSeries.MayaState ↦
        ‖(diagMultWindowCLM σ W u - diagMultCLM σ u) S‖ ^ (2 : ℝ)) :=
      (lp.memℓp (diagMultWindowCLM σ W u - diagMultCLM σ u)).summable (by norm_num)
    refine hd_sum.tsum_le_of_sum_le fun H ↦ ?_
    have hsplit : H = (H ∩ F) ∪ (H \ F) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj_HF : Disjoint (H ∩ F) (H \ F) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    rw [hsplit, Finset.sum_union hdisj_HF]
    have h1 : ∑ S ∈ H ∩ F, ‖(diagMultWindowCLM σ W u - diagMultCLM σ u) S‖ ^ (2 : ℝ) ≤
        ε ^ 2 / 4 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : H ∩ F ⊆ F)
        fun S _ _ ↦ (by positivity :
          0 ≤ ‖(diagMultWindowCLM σ W u - diagMultCLM σ u) S‖ ^ (2 : ℝ))
      have hw := hW₀ W hW
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hw
      linarith
    have h2 : ∑ S ∈ H \ F, ‖(diagMultWindowCLM σ W u - diagMultCLM σ u) S‖ ^ (2 : ℝ) ≤
        ε ^ 2 / 4 := by
      refine (Finset.sum_le_sum fun S _ ↦ ?_).trans (htail H)
      rw [lp.coeFn_sub, Pi.sub_apply, diagMultWindowCLM_apply_eval, diagMultCLM_apply_eval hσ,
        ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hp_mem : (∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k)) ∈
          Set.Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hσ.le_one k),
          prod_le_one_of_mem_Icc _ fun k _ ↦
            ⟨sub_nonneg.mpr (hσ.le_one k), sub_le_self 1 (hσ.nonneg k)⟩⟩
      have hm_mem := mayaMultWeight_mem_Icc hσ S
      have habs : |(∏ k ∈ W.filter (fun k ↦ mayaMem S k = true), (1 - σ k)) -
          mayaMultWeight σ S| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hp_mem.1, hm_mem.2], by linarith [hp_mem.2, hm_mem.1]⟩
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) habs) (by norm_num)
    linarith
  have hlt : ε / Real.sqrt 2 < ε :=
    div_lt_self hε (by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  exact hle_half.trans_lt hlt

/-- Strong operator convergence of the symmetric finite-window products
$\prod_{k \in \mathrm{halfIntWindow}(N)} (1 - \sigma(k) \psi_k \psi_k^*)$ to `diagMultCLM σ` on
every `u : WedgeHilbert` as `N → ∞`. -/
theorem tendsto_diagMultWindowCLM {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (u : WedgeHilbert) :
    Tendsto (fun N : ℕ ↦ diagMultWindowCLM σ (halfIntWindow N) u)
      atTop (𝓝 (diagMultCLM σ u)) :=
  (tendsto_diagMultWindowCLM_atTop hσ u).comp tendsto_halfIntWindow_atTop

/-- Coordinate-level Casimir commutation: for every half-integer `k` and vectors `u, v`,
$(A_\sigma \otimes A_\sigma)(\psi_k \otimes \psi_k^*)(u \otimes v) =
(\psi_k \otimes \psi_k^*)(A_\sigma \otimes A_\sigma)(u \otimes v)$ at every pair `(S₁, S₂)`. -/
theorem diagMultCLM_tensor_comm_psi {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (k : HalfInt) (u v : WedgeHilbert) (S₁ S₂ : LaurentSeries.MayaState) :
    (diagMultCLM σ (psiCLM k u)) S₁ * (diagMultCLM σ (psiStarCLM k v)) S₂ =
      (psiCLM k (diagMultCLM σ u)) S₁ * (psiStarCLM k (diagMultCLM σ v)) S₂ := by
  rw [diagMultCLM_apply_eval hσ, diagMultCLM_apply_eval hσ, psiCLM_apply_eval, psiCLM_apply_eval,
    psiStarCLM_apply_eval, psiStarCLM_apply_eval]
  split_ifs with h₁ h₂
  · rw [diagMultCLM_apply_eval hσ, diagMultCLM_apply_eval hσ,
      mayaMultWeight_eraseSite hσ h₁, mayaMultWeight_insertSite hσ h₂]
    push_cast; ring
  · simp
  · simp
  · simp

/-- Bilinear-form Casimir commutation: for every `k : HalfInt` and `u₁, u₂, w₁, w₂ : WedgeHilbert`,
pairing $(A_\sigma \psi_k u_1, w_1) (A_\sigma \psi_k^* u_2, w_2)$ equals
$(\psi_k A_\sigma u_1, w_1) (\psi_k^* A_\sigma u_2, w_2)$. -/
theorem fockPairing_diagMultCLM_tensor_comm_psi {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ)
    (k : HalfInt) (u₁ u₂ w₁ w₂ : WedgeHilbert) :
    fockPairing (diagMultCLM σ (psiCLM k u₁)) w₁ *
        fockPairing (diagMultCLM σ (psiStarCLM k u₂)) w₂ =
      fockPairing (psiCLM k (diagMultCLM σ u₁)) w₁ *
        fockPairing (psiStarCLM k (diagMultCLM σ u₂)) w₂ := by
  have hmul (a₁ b₁ a₂ b₂ : WedgeHilbert) :
      fockPairing a₁ b₁ * fockPairing a₂ b₂ =
        ∑' p : LaurentSeries.MayaState × LaurentSeries.MayaState,
          (a₁ p.1 * b₁ p.1) * (a₂ p.2 * b₂ p.2) := by
    rw [fockPairing_def, fockPairing_def]
    exact tsum_mul_tsum_of_summable_norm
      (summable_norm_mul_of_wedgeHilbert a₁ b₁)
      (summable_norm_mul_of_wedgeHilbert a₂ b₂)
  rw [hmul, hmul]
  refine tsum_congr fun p ↦ ?_
  have hcomm := diagMultCLM_tensor_comm_psi hσ k u₁ u₂ p.1 p.2
  linear_combination hcomm * (w₁ p.1 * w₂ p.2)

end Papers.arxiv_2403_18141
