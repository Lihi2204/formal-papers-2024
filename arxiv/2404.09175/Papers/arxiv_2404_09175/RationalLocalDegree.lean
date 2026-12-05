module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09175.LaurentEmbedding

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Local Degrees and Residue Bases for Completions of Global Function Fields

Formalization of the local degree equality `[K_v : F_q((π))] = e * f` and lower bound
`[K_v : F_q((π))] ≤ [K : F_q(π)]` from Section 2 of `arXiv:2404.09175v1`.

## Main declarations

* `Papers.«arxiv-2404.09175».Place.CompletionModPi`: the quotient `A_v / π A_v` as a `k`-module.
* `Papers.«arxiv-2404.09175».Place.IntegersModPi`: the quotient `A / π A` as a `k`-module.
* `Papers.«arxiv-2404.09175».Place.finrank_laurentSubfield`: `[K_v : F_q((π))] = e * f`.
* `Papers.«arxiv-2404.09175».Place.finrank_laurentSubfield_le_finrank_adjoin`:
  `[K_v : F_q((π))] ≤ [K : F_q(π)]` when `π ∈ K` with `0 < ord π`.

## Source correspondence

* `arXiv:2404.09175v1`, Section 2, opening paragraph (`[K_v : F_q((π))] = ef ≤ [K : F_q(π)]`).

## Formalization notes

None.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero IntermediateField

namespace Papers.arxiv_2404_09175

namespace Place

open TauCeti (Place IsFunctionField)

section BasisAndLocalDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- The quotient `A_v / π A_v` as a `k`-module. -/
abbrev CompletionModPi (π : P.Completion) :=
  ↥(P.completionPlace.filtration 0) ⧸
    (P.completionPlace.filtration (P.completionPlace.ord π)).submoduleOf
      (P.completionPlace.filtration 0)

/-- The quotient `A / π A` for `π₀ ∈ F` as a `k`-module. -/
abbrev IntegersModPi (π₀ : F) :=
  ↥(P.filtration 0) ⧸ (P.filtration (P.ord π₀)).submoduleOf (P.filtration 0)

/-- Reduction modulo `π A_v` on `P.completionPlace.integers`. -/
noncomputable def residueMkCompletion (π : P.Completion)
    (u : P.completionPlace.integers) : CompletionModPi P π :=
  Submodule.Quotient.mk ⟨u.1, P.completionPlace.mem_filtration_zero_iff.mpr u.2⟩

/-- Reduction modulo `π₀ A` on `P.integers`. -/
noncomputable def residueMkIntegers (π₀ : F) (u : P.integers) : IntegersModPi P π₀ :=
  Submodule.Quotient.mk ⟨u.1, P.mem_filtration_zero_iff.mpr u.2⟩

lemma residueMkIntegers_apply (π₀ : F) (u : P.integers) :
    residueMkIntegers P π₀ u = Submodule.Quotient.mk ⟨u.1, P.mem_filtration_zero_iff.mpr u.2⟩ := by
  rfl

variable {P}

lemma residueMkCompletion_sum {ι : Type*} (s : Finset ι) (π : P.Completion)
    (c : ι → k) (α : ι → P.completionPlace.integers) :
    ∑ i ∈ s, c i • residueMkCompletion P π (α i) =
      residueMkCompletion P π
        (∑ i ∈ s, ⟨algebraMap k P.Completion (c i),
          P.completionPlace.algebraMap_mem_integers _⟩ * α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueMkCompletion]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, Finset.sum_insert hi]
    rfl

lemma residueMkIntegers_sum {ι : Type*} (s : Finset ι) (π₀ : F)
    (c : ι → k) (α₀ : ι → P.integers) :
    ∑ i ∈ s, c i • residueMkIntegers P π₀ (α₀ i) =
      residueMkIntegers P π₀
        (∑ i ∈ s, ⟨algebraMap k F (c i), P.algebraMap_mem_integers _⟩ * α₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueMkIntegers]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, Finset.sum_insert hi]
    simp only [residueMkIntegers]
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    have hzero : (⟨(⟨algebraMap k F (c i), P.algebraMap_mem_integers _⟩ * α₀ i +
          ∑ j ∈ s, ⟨algebraMap k F (c j), P.algebraMap_mem_integers _⟩ * α₀ j :
          P.integers).1, P.mem_filtration_zero_iff.mpr (⟨algebraMap k F (c i),
            P.algebraMap_mem_integers _⟩ * α₀ i +
            ∑ j ∈ s, ⟨algebraMap k F (c j), P.algebraMap_mem_integers _⟩ * α₀ j :
            P.integers).2⟩ : P.filtration 0) -
        (c i • ⟨(α₀ i).1, P.mem_filtration_zero_iff.mpr (α₀ i).2⟩ +
          ⟨(∑ j ∈ s, ⟨algebraMap k F (c j), P.algebraMap_mem_integers _⟩ * α₀ j :
            P.integers).1, P.mem_filtration_zero_iff.mpr (∑ j ∈ s, ⟨algebraMap k F (c j),
              P.algebraMap_mem_integers _⟩ * α₀ j : P.integers).2⟩) = 0 := by
      apply Subtype.ext
      simp [Algebra.smul_def]
    rw [sub_eq_zero.mp hzero, sub_self]
    exact Submodule.zero_mem _

@[simp] lemma residueMkCompletion_zero (π : P.Completion) :
    residueMkCompletion P π 0 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.zero_mem _)

lemma residueMkCompletion_sub (π : P.Completion) (x y : P.completionPlace.integers) :
    residueMkCompletion P π (x - y) =
      residueMkCompletion P π x - residueMkCompletion P π y := by
  have h : (⟨(x - y).1, P.completionPlace.mem_filtration_zero_iff.mpr (x - y).2⟩ :
      P.completionPlace.filtration 0) =
      ⟨x.1, P.completionPlace.mem_filtration_zero_iff.mpr x.2⟩ -
        ⟨y.1, P.completionPlace.mem_filtration_zero_iff.mpr y.2⟩ :=
    Subtype.ext rfl
  simp only [residueMkCompletion, h]
  exact Submodule.Quotient.mk_sub _

@[simp] lemma residueMkIntegers_zero (π₀ : F) :
    residueMkIntegers P π₀ 0 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.zero_mem _)

lemma residueMkCompletion_surjective (π : P.Completion) :
    Function.Surjective (residueMkCompletion P π) := fun q ↦
  let ⟨⟨u, hu⟩, hq⟩ := Submodule.Quotient.mk_surjective _ q
  ⟨⟨u, P.completionPlace.mem_filtration_zero_iff.mp hu⟩, hq⟩

lemma residueMkIntegers_surjective (π₀ : F) :
    Function.Surjective (residueMkIntegers P π₀) := fun q ↦
  let ⟨⟨u, hu⟩, hq⟩ := Submodule.Quotient.mk_surjective _ q
  ⟨⟨u, P.mem_filtration_zero_iff.mp hu⟩, hq⟩

lemma sub_mem_filtration_of_quotientEquiv_residueMkIntegers {π₀ : F}
    {s₀ : P.integers} {u : P.completionPlace.integers}
    (h : P.completionFiltrationQuotientEquiv 0 (P.ord π₀) (residueMkIntegers P π₀ s₀) =
      Submodule.Quotient.mk ⟨u.1, P.completionPlace.mem_filtration_zero_iff.mpr u.2⟩) :
    P.completionEmbedding (s₀ : F) - (u : P.Completion) ∈
      P.completionPlace.filtration (P.ord π₀) := by
  have h1 : (Submodule.Quotient.mk
      (P.completionFiltrationMap 0 ⟨s₀.1, P.mem_filtration_zero_iff.mpr s₀.2⟩) :
      ↥(P.completionPlace.filtration 0) ⧸
        (P.completionPlace.filtration (P.ord π₀)).submoduleOf
          (P.completionPlace.filtration 0)) =
      Submodule.Quotient.mk ⟨u.1, P.completionPlace.mem_filtration_zero_iff.mpr u.2⟩ := by
    simpa only [residueMkIntegers, P.completionFiltrationQuotientEquiv_apply_mk] using h
  have h2 := (Submodule.Quotient.eq
    ((P.completionPlace.filtration (P.ord π₀)).submoduleOf
      (P.completionPlace.filtration 0))).mp h1
  have h3 : (P.completionFiltrationMap 0 ⟨s₀.1, P.mem_filtration_zero_iff.mpr s₀.2⟩ :
      P.Completion) - (u : P.Completion) ∈ P.completionPlace.filtration (P.ord π₀) := h2
  simpa only [P.completionFiltrationMap_apply] using h3

private lemma term_mem_filtration_local {π c : P.Completion}
    (hc : c ∈ P.completionPlace.integers) (j : ℤ) :
    c * π ^ j ∈ P.completionPlace.filtration (j * P.completionPlace.ord π) := by
  have h2 := P.completionPlace.mem_filtration_ord (π ^ j)
  rw [P.completionPlace.ord_zpow] at h2
  simpa only [zero_add] using
    P.completionPlace.mul_mem_filtration (P.completionPlace.mem_filtration_zero_iff.mpr hc) h2

private lemma eq_zero_of_forall_mem_filtration_local {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) {z : P.Completion}
    (hz : ∀ N : ℕ, z ∈ P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π)) :
    z = 0 := by
  by_contra hz0
  let N : ℕ := (P.completionPlace.ord z).toNat + 1
  have hle := (P.completionPlace.mem_filtration_iff_le_ord hz0).mp (hz N)
  have hN : P.completionPlace.ord z < (N : ℤ) := by dsimp [N]; omega
  have h1 : (N : ℤ) ≤ (N : ℤ) * P.completionPlace.ord π :=
    le_mul_of_one_le_right (Nat.cast_nonneg N) (by omega)
  omega

private lemma powerSeriesPiEmbedding_sub_sum_mem {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (f : PowerSeries k) (N : ℕ) :
    powerSeriesPiEmbedding P hπ f -
      ∑ n ∈ Finset.range N, algebraMap k P.Completion (PowerSeries.coeff n f) * π ^ n ∈
        P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
  let r : PowerSeries k := PowerSeries.mk fun n ↦ PowerSeries.coeff (N + n) f
  have hf_split : f = (f.trunc N : PowerSeries k) + PowerSeries.X ^ N * r := by
    ext n
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul']
    by_cases hn : n < N
    · simp [hn]
    · have hle : N ≤ n := not_lt.mp hn
      simp [hn, hle, r, Nat.add_sub_cancel' hle]
  have htrunc_sum : powerSeriesPiEmbedding P hπ (f.trunc N : PowerSeries k) =
      ∑ n ∈ Finset.range N, algebraMap k P.Completion (PowerSeries.coeff n f) * π ^ n := by
    rw [powerSeriesPiEmbedding_coe_polynomial, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def]
    have hsub : (f.trunc N).support ⊆ Finset.range N := fun n hn ↦ by
      rw [Finset.mem_range]
      by_contra hge
      rw [Polynomial.mem_support_iff, PowerSeries.coeff_trunc,
        ite_eq_right (not_lt.mpr (not_lt.mp hge))] at hn
      exact hn rfl
    rw [Finset.sum_subset hsub (fun n _ hns ↦ by
      simp [Polynomial.notMem_support_iff.mp hns])]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.mp hn)]
  have h1 : powerSeriesPiEmbedding P hπ f =
      powerSeriesPiEmbedding P hπ (f.trunc N : PowerSeries k) +
        π ^ N * powerSeriesPiEmbedding P hπ r := by
    conv_lhs => rw [hf_split, map_add, map_mul, map_pow, powerSeriesPiEmbedding_X]
  have hdiff : powerSeriesPiEmbedding P hπ f -
      ∑ n ∈ Finset.range N, algebraMap k P.Completion (PowerSeries.coeff n f) * π ^ n =
      π ^ N * powerSeriesPiEmbedding P hπ r := by
    rw [h1, htrunc_sum]; ring
  rw [hdiff]
  have hmul := P.completionPlace.mul_mem_filtration
    (P.completionPlace.mem_filtration_ord (π ^ N))
    (P.completionPlace.mem_filtration_zero_iff.mpr (powerSeriesPiEmbedding_mem_integers P hπ r))
  rwa [P.completionPlace.ord_pow, add_zero] at hmul

variable (P)

/-- Characterization of zero modulo `π A_v` by divisibility in `P.completionPlace.integers`. -/
lemma residueMkCompletion_eq_zero_iff {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    (u : P.completionPlace.integers) :
    residueMkCompletion P π u = 0 ↔
      ∃ v ∈ P.completionPlace.integers, (u : P.Completion) = π * v := by
  rw [residueMkCompletion, Submodule.Quotient.mk_eq_zero]
  exact (exists_mem_integers_mul_eq_iff_mem_filtration hπ).symm

private lemma residueMkIntegers_eq_zero_iff {π₀ : F} (hπ₀ : 0 < P.ord π₀) (u : P.integers) :
    residueMkIntegers P π₀ u = 0 ↔ ∃ v ∈ P.integers, (u : F) = π₀ * v := by
  rw [residueMkIntegers, Submodule.Quotient.mk_eq_zero]
  have hπ0 : π₀ ≠ 0 := fun h ↦ by simp [h] at hπ₀
  constructor
  · intro hy
    refine ⟨(u : F) / π₀, ?_, (mul_div_cancel₀ (u : F) hπ0).symm⟩
    rcases eq_or_ne (u : F) 0 with hu0 | hu0
    · simp [hu0]
    · rw [P.mem_integers_iff_ord_nonneg, P.ord_div hu0 hπ0]
      have hle := (P.mem_filtration_iff_le_ord hu0).mp hy
      omega
  · rintro ⟨v, hv, huv⟩
    have h1 := P.mul_mem_filtration (P.mem_filtration_ord π₀) (P.mem_filtration_zero_iff.mpr hv)
    rw [add_zero, ← huv] at h1
    exact h1

/-- The `k`-dimension of `A_v / π A_v` equals `ord π * deg P`. -/
lemma finrank_completionModPi (hF : IsFunctionField k F)
    {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    Module.finrank k (CompletionModPi P π) = (P.completionPlace.ord π).toNat * P.degree := by
  have := P.finiteDimensional_residueField hF
  have := P.residueFieldEquivCompletion.toLinearEquiv.finiteDimensional
  have h0 : P.completionPlace.ord π = 0 + ((P.completionPlace.ord π).toNat : ℤ) := by omega
  have h1 := P.completionPlace.finrank_quotient_filtration_add 0 (P.completionPlace.ord π).toNat
  rw [← h0, P.degree_completionPlace] at h1
  exact h1

/-- The `k`-dimension of `A / π₀ A` equals `ord π₀ * deg P`. -/
lemma finrank_integersModPi (hF : IsFunctionField k F)
    {π₀ : F} (hπ₀ : 0 < P.ord π₀) :
    Module.finrank k (IntegersModPi P π₀) = (P.ord π₀).toNat * P.degree := by
  have := P.finiteDimensional_residueField hF
  have h0 : P.ord π₀ = 0 + ((P.ord π₀).toNat : ℤ) := by omega
  have h1 := P.finrank_quotient_filtration_add 0 (P.ord π₀).toNat
  rw [← h0] at h1
  exact h1

private lemma linearIndependent_powerSeriesPiEmbedding {ι : Type*}
    {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {α : ι → P.completionPlace.integers}
    (hli : LinearIndependent k fun i ↦ residueMkCompletion P π (α i))
    {f : ι →₀ PowerSeries k}
    (hsum : ∑ i ∈ f.support, powerSeriesPiEmbedding P hπ (f i) * (α i : P.Completion) = 0) :
    f = 0 := by
  by_contra hf0
  have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf0
  let ordSet : Finset ℕ := f.support.image fun i ↦ (f i).order.toNat
  have hordSet : ordSet.Nonempty := hsupp.image _
  let m : ℕ := ordSet.min' hordSet
  have hm_le : ∀ i ∈ f.support, m ≤ (f i).order.toNat := fun i hi ↦
    Finset.min'_le ordSet _ (Finset.mem_image_of_mem _ hi)
  obtain ⟨i₀, hi₀_supp, hi₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ordSet hordSet)
  have hfi₀_ne : f i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_supp
  let g : ι → PowerSeries k := fun i ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (m + n) (f i)
  have hfg : ∀ i ∈ f.support, f i = PowerSeries.X ^ m * g i := fun i hi ↦ by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hmn
    · simp [g, Nat.add_sub_cancel' hmn]
    · exact PowerSeries.coeff_of_lt_order n (by
        have hne : f i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hord : (f i).order = ((f i).order.toNat : ℕ∞) :=
          (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hne)).symm
        rw [hord]
        exact Nat.cast_lt.mpr (lt_of_lt_of_le (not_le.mp hmn) (hm_le i hi)))
  have hgi₀_c0 : PowerSeries.constantCoeff (g i₀) ≠ 0 := by
    simp only [g, PowerSeries.constantCoeff_mk, add_zero]
    have hord0 : (f i₀).order.toNat = m := hi₀_eq
    rw [← hord0]
    exact PowerSeries.coeff_order hfi₀_ne
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have hsum_g : ∑ i ∈ f.support, powerSeriesPiEmbedding P hπ (g i) * (α i : P.Completion) = 0 := by
    have hmul : π ^ m * ∑ i ∈ f.support, powerSeriesPiEmbedding P hπ (g i) * (α i : P.Completion) =
        0 := by
      rw [Finset.mul_sum, ← hsum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hfg i hi, map_mul, map_pow, powerSeriesPiEmbedding_X]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hπ0)
  let g_tail : ι → PowerSeries k := fun i ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (g i)
  have hg_split : ∀ i : ι, powerSeriesPiEmbedding P hπ (g i) =
      algebraMap k P.Completion (PowerSeries.constantCoeff (g i)) +
        π * powerSeriesPiEmbedding P hπ (g_tail i) := fun i ↦ by
    have heq : g i =
        PowerSeries.C (PowerSeries.constantCoeff (g i)) + PowerSeries.X * g_tail i := by
      ext n
      cases n <;> simp [g_tail]
    conv_lhs => rw [heq, map_add, map_mul, ← PowerSeries.algebraMap_eq, AlgHom.commutes,
      powerSeriesPiEmbedding_X]
  let rem : P.completionPlace.integers :=
    ∑ i ∈ f.support, ⟨powerSeriesPiEmbedding P hπ (g_tail i),
      powerSeriesPiEmbedding_mem_integers P hπ _⟩ * α i
  have hcomb : ∑ i : f.support,
      PowerSeries.constantCoeff (g i.1) • residueMkCompletion P π (α i.1) = 0 := by
    rw [Finset.sum_coe_sort f.support fun i ↦
      PowerSeries.constantCoeff (g i) • residueMkCompletion P π (α i),
      residueMkCompletion_sum, residueMkCompletion_eq_zero_iff P hπ]
    refine ⟨-(rem : P.Completion), neg_mem rem.2, ?_⟩
    have hsplit_sum : ∑ i ∈ f.support,
        algebraMap k P.Completion (PowerSeries.constantCoeff (g i)) * (α i : P.Completion) +
          π * (rem : P.Completion) = 0 := by
      have hr : π * (rem : P.Completion) = ∑ i ∈ f.support,
          π * powerSeriesPiEmbedding P hπ (g_tail i) * (α i : P.Completion) := by
        have hrem_coe : (rem : P.Completion) = ∑ i ∈ f.support,
            powerSeriesPiEmbedding P hπ (g_tail i) * (α i : P.Completion) := by
          simp [rem]
        rw [hrem_coe, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hr, ← Finset.sum_add_distrib, ← hsum_g]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hg_split i]; ring
    have hcoe : ((∑ i ∈ f.support, ⟨algebraMap k P.Completion (PowerSeries.constantCoeff (g i)),
        P.completionPlace.algebraMap_mem_integers _⟩ * α i : P.completionPlace.integers) :
        P.Completion) = ∑ i ∈ f.support,
        algebraMap k P.Completion (PowerSeries.constantCoeff (g i)) * (α i : P.Completion) := by
      simp
    rw [hcoe, mul_neg]
    exact eq_neg_of_add_eq_zero_left hsplit_sum
  have hzero := Fintype.linearIndependent_iff.mp (hli.comp _ Subtype.val_injective)
    (fun i : f.support ↦ PowerSeries.constantCoeff (g i.1)) hcomb ⟨i₀, hi₀_supp⟩
  exact hgi₀_c0 hzero

lemma linearIndependent_laurentPiEmbedding {ι : Type*}
    {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {α : ι → P.completionPlace.integers}
    (hli : LinearIndependent k fun i ↦ residueMkCompletion P π (α i)) :
    LinearIndependent (laurentSubfield P hπ) fun i ↦ (α i : P.Completion) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl0
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
  choose g hg using fun i : l.support ↦ (mem_laurentSubfield_iff P hπ).mp (l i.1).2
  have hg_ne : ∀ i : l.support, g i ≠ 0 := fun i hg0 ↦ by
    have hli0 : (l i.1 : P.Completion) = 0 := by rw [← hg i, hg0, map_zero]
    exact Finsupp.mem_support_iff.mp i.2 (Subtype.ext hli0)
  let m₀ : ℤ := l.support.attach.inf' hsupp.attach fun i ↦ (g i).order
  have hm₀_le : ∀ i : l.support, m₀ ≤ (g i).order := fun i ↦
    Finset.inf'_le _ (Finset.mem_attach _ i)
  let h : l.support → PowerSeries k := fun i ↦ PowerSeries.mk fun n : ℕ ↦ (g i).coeff (m₀ + n)
  have hgh : ∀ i : l.support,
      g i = HahnSeries.single m₀ (1 : k) * (h i : LaurentSeries k) := fun i ↦ by
    ext z
    rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
    split_ifs with hz
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (sub_lt_zero.mp hz) (hm₀_le i))
    · have hnn : 0 ≤ z - m₀ := not_lt.mp hz
      rw [PowerSeries.coeff_mk,
        Int.natAbs_eq_iff.mpr (Or.inl (Int.ofNat_natAbs_of_nonneg hnn).symm)]
      congr 1
      rw [Int.ofNat_natAbs_of_nonneg hnn]
      ring
  let f : ι →₀ PowerSeries k :=
    Finsupp.onFinset l.support (fun i ↦ if hi : i ∈ l.support then h ⟨i, hi⟩ else 0)
      (fun i hi ↦ by by_contra hns; rw [dite_eq_right hns] at hi; exact hi rfl)
  have hf_at : ∀ i : l.support, f i.1 = h i := fun i ↦ by
    dsimp only [f]
    rw [Finsupp.onFinset_apply, dite_eq_left i.2]
  have hf_sum : ∑ i ∈ f.support, powerSeriesPiEmbedding P hπ (f i) * (α i : P.Completion) = 0 := by
    have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
    have hsub : f.support ⊆ l.support := Finsupp.support_onFinset_subset
    rw [Finset.sum_subset hsub (fun i _ hni ↦ by
      have : f i = 0 := Finsupp.notMem_support_iff.mp hni
      simp [this])]
    have hhl : ∑ i ∈ l.support, (l i : P.Completion) * (α i : P.Completion) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hl
    have hmul : π ^ (-m₀) * ∑ i ∈ l.support, (l i : P.Completion) * (α i : P.Completion) = 0 := by
      rw [hhl, mul_zero]
    rw [Finset.mul_sum] at hmul
    rw [← hmul, ← Finset.sum_attach l.support
      (fun i ↦ powerSeriesPiEmbedding P hπ (f i) * (α i : P.Completion)),
      ← Finset.sum_attach l.support
        (fun i ↦ π ^ (-m₀) * ((l i : P.Completion) * (α i : P.Completion)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf_at i, ← laurentPiEmbedding_coe_powerSeries P hπ, ← hg i, hgh i, map_mul,
      laurentPiEmbedding_single, map_one, one_mul, laurentPiEmbedding_coe_powerSeries,
      ← mul_assoc, ← mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, one_mul]
  have hf0 := linearIndependent_powerSeriesPiEmbedding P hπ hli hf_sum
  obtain ⟨i₀, _, hi₀_ord⟩ := Finset.exists_mem_eq_inf' hsupp.attach (fun i ↦ (g i).order)
  have hfi₀_zero : f i₀.1 = 0 := by rw [hf0]; rfl
  have hhi₀_zero : h i₀ = 0 := (hf_at i₀).symm.trans hfi₀_zero
  have hc0 : (g i₀).coeff (g i₀).order = 0 := by
    have hc := congrArg (PowerSeries.coeff 0) hhi₀_zero
    simp only [h, PowerSeries.coeff_mk, Nat.cast_zero, add_zero, map_zero] at hc
    dsimp only [m₀] at hc
    rw [hi₀_ord] at hc
    exact hc
  exact HahnSeries.coeff_order_eq_zero.not.mpr (hg_ne i₀) hc0

private noncomputable def spanIterStep (P : Place k F) {ι : Type*}
    (stepData : P.completionPlace.integers → (ι → k) × P.completionPlace.integers)
    (y : P.completionPlace.integers) : ℕ → P.completionPlace.integers
  | 0 => y
  | n + 1 => (stepData (spanIterStep P stepData y n)).2

lemma exists_powerSeries_coeffs_of_span_top {ι : Type*} [Fintype ι]
    {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {α : ι → P.completionPlace.integers}
    (hsp : Submodule.span k (Set.range fun i ↦ residueMkCompletion P π (α i)) = ⊤)
    (y : P.completionPlace.integers) :
    ∃ f : ι → PowerSeries k,
      (y : P.Completion) = ∑ i : ι, powerSeriesPiEmbedding P hπ (f i) * (α i : P.Completion) := by
  classical
  have hstep : ∀ u : P.completionPlace.integers,
      ∃ (c : ι → k) (u' : P.completionPlace.integers),
        (u : P.Completion) - ∑ i : ι, algebraMap k P.Completion (c i) * (α i : P.Completion) =
          π * (u' : P.Completion) := by
    intro u
    have hmem : residueMkCompletion P π u ∈
        Submodule.span k (Set.range fun i ↦ residueMkCompletion P π (α i)) :=
      hsp ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
    have hdiff_eq : residueMkCompletion P π
        (u - ∑ i : ι, ⟨algebraMap k P.Completion (c i),
          P.completionPlace.algebraMap_mem_integers _⟩ * α i) = 0 := by
      have hlin : residueMkCompletion P π
          (∑ i : ι, ⟨algebraMap k P.Completion (c i),
            P.completionPlace.algebraMap_mem_integers _⟩ * α i) =
          ∑ i : ι, c i • residueMkCompletion P π (α i) :=
        (residueMkCompletion_sum Finset.univ π c α).symm
      have hsub_eq : residueMkCompletion P π
          (u - ∑ i : ι, ⟨algebraMap k P.Completion (c i),
            P.completionPlace.algebraMap_mem_integers _⟩ * α i) =
          residueMkCompletion P π u -
            residueMkCompletion P π (∑ i : ι, ⟨algebraMap k P.Completion (c i),
              P.completionPlace.algebraMap_mem_integers _⟩ * α i) := rfl
      rw [hsub_eq, hlin, hc, sub_self]
    obtain ⟨v, hv, hdiff⟩ := (residueMkCompletion_eq_zero_iff P hπ _).mp hdiff_eq
    refine ⟨c, ⟨v, hv⟩, ?_⟩
    simpa [Submodule.coe_sum] using hdiff
  let stepData : P.completionPlace.integers → (ι → k) × P.completionPlace.integers :=
    fun u ↦ ⟨(hstep u).choose, (hstep u).choose_spec.choose⟩
  have hstepData : ∀ u : P.completionPlace.integers,
      (u : P.Completion) -
        ∑ i : ι, algebraMap k P.Completion ((stepData u).1 i) * (α i : P.Completion) =
          π * ((stepData u).2 : P.Completion) := fun u ↦
    (hstep u).choose_spec.choose_spec
  let rem : ℕ → P.completionPlace.integers := spanIterStep P stepData y
  let coeff : ℕ → ι → k := fun n i ↦ (stepData (rem n)).1 i
  let f : ι → PowerSeries k := fun i ↦ PowerSeries.mk fun n ↦ coeff n i
  refine ⟨f, sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_local hπ fun N ↦ ?_)⟩
  have hremN : (y : P.Completion) - ∑ n ∈ Finset.range N,
      (∑ i : ι, algebraMap k P.Completion (coeff n i) * (α i : P.Completion)) * π ^ n =
        π ^ N * (rem N : P.Completion) := by
    induction N with
    | zero => simp [rem, spanIterStep]
    | succ N ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, mul_comm _ (π ^ N), ← mul_sub,
        hstepData (rem N), ← mul_assoc, ← pow_succ]
      rfl
  have htruncN : ∑ i : ι, powerSeriesPiEmbedding P hπ (f i) * (α i : P.Completion) -
      ∑ n ∈ Finset.range N,
        (∑ i : ι, algebraMap k P.Completion (coeff n i) * (α i : P.Completion)) * π ^ n ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
    have hswap : ∑ n ∈ Finset.range N,
        (∑ i : ι, algebraMap k P.Completion (coeff n i) * (α i : P.Completion)) * π ^ n =
        ∑ i : ι, (∑ n ∈ Finset.range N,
          algebraMap k P.Completion (coeff n i) * π ^ n) * (α i : P.Completion) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← sub_mul]
    have hsp_i : powerSeriesPiEmbedding P hπ (f i) -
        ∑ n ∈ Finset.range N, algebraMap k P.Completion (coeff n i) * π ^ n ∈
          P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
      simpa [f] using powerSeriesPiEmbedding_sub_sum_mem hπ (f i) N
    have hmul := P.completionPlace.mul_mem_filtration hsp_i
      (P.completionPlace.mem_filtration_zero_iff.mpr (α i).2)
    rwa [add_zero] at hmul
  have hrem_mem : π ^ N * (rem N : P.Completion) ∈
      P.completionPlace.filtration ((N : ℤ) * P.completionPlace.ord π) := by
    have htm := term_mem_filtration_local (π := π) (rem N).2 N
    simpa only [zpow_natCast, mul_comm (rem N : P.Completion)] using htm
  have hdiff_eq : (y : P.Completion) -
      ∑ i : ι, powerSeriesPiEmbedding P hπ (f i) * (α i : P.Completion) =
      π ^ N * (rem N : P.Completion) - (∑ i : ι, powerSeriesPiEmbedding P hπ (f i) *
        (α i : P.Completion) - ∑ n ∈ Finset.range N,
        (∑ i : ι, algebraMap k P.Completion (coeff n i) * (α i : P.Completion)) * π ^ n) := by
    rw [← hremN]
    ring
  rw [hdiff_eq]
  exact (P.completionPlace.filtration _).sub_mem hrem_mem htruncN

lemma span_laurentPiEmbedding_eq_top {ι : Type*} [Finite ι]
    {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {α : ι → P.completionPlace.integers}
    (hsp : Submodule.span k (Set.range fun i ↦ residueMkCompletion P π (α i)) = ⊤) :
    Submodule.span (laurentSubfield P hπ) (Set.range fun i ↦ (α i : P.Completion)) = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]
  intro x _
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  let m : ℤ := P.completionPlace.ord x / P.completionPlace.ord π
  have hm_mul : m * P.completionPlace.ord π ≤ P.completionPlace.ord x :=
    Int.ediv_mul_le (P.completionPlace.ord x) hπ.ne'
  have hx_int : π ^ (-m) * x ∈ P.completionPlace.integers := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [P.completionPlace.mem_integers_iff_ord_nonneg,
        P.completionPlace.ord_mul (zpow_ne_zero _ hπ0) hx0, P.completionPlace.ord_zpow, neg_mul]
      omega
  obtain ⟨f, hf⟩ := exists_powerSeries_coeffs_of_span_top P hπ hsp ⟨π ^ (-m) * x, hx_int⟩
  have hx_eq : x = ∑ i : ι,
      (laurentPiEmbedding P hπ (HahnSeries.single m 1 * (f i : LaurentSeries k))) *
        (α i : P.Completion) := by
    have hmul := congrArg (π ^ m * ·) hf
    have hleft : π ^ m *
        ((⟨π ^ (-m) * x, hx_int⟩ : P.completionPlace.integers) : P.Completion) = x := by
      change π ^ m * (π ^ (-m) * x) = x
      rw [← mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, one_mul]
    rw [hleft, Finset.mul_sum] at hmul
    conv_lhs => rw [hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, laurentPiEmbedding_single, map_one, one_mul, laurentPiEmbedding_coe_powerSeries]
    ring
  rw [hx_eq]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  let c : laurentSubfield P hπ := ⟨laurentPiEmbedding P hπ
    (HahnSeries.single m 1 * (f i : LaurentSeries k)),
    (mem_laurentSubfield_iff P hπ).mpr ⟨_, rfl⟩⟩
  have hsmul : c • (α i : P.Completion) =
      (laurentPiEmbedding P hπ (HahnSeries.single m 1 * (f i : LaurentSeries k))) *
        (α i : P.Completion) := by
    rw [Algebra.smul_def]
    rfl
  rw [← hsmul]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

/-- The local degree `[K_v : k((π))]` equals `ord π * deg P`. -/
theorem finrank_laurentSubfield (hF : IsFunctionField k F)
    {π : P.Completion} (hπ : 0 < P.completionPlace.ord π) :
    Module.finrank (laurentSubfield P hπ) P.Completion =
      (P.completionPlace.ord π).toNat * P.degree := by
  have := P.finiteDimensional_residueField hF
  have := P.residueFieldEquivCompletion.toLinearEquiv.finiteDimensional
  have : FiniteDimensional k (CompletionModPi P π) :=
    P.completionPlace.finiteDimensional_quotient_filtration 0 (P.completionPlace.ord π)
  let bQ := Module.finBasis k (CompletionModPi P π)
  have hsurj : Function.Surjective (residueMkCompletion P π) :=
    fun q ↦ let ⟨⟨u, hu⟩, hq⟩ := Submodule.Quotient.mk_surjective _ q
      ⟨⟨u, P.completionPlace.mem_filtration_zero_iff.mp hu⟩, hq⟩
  choose α hα using fun i ↦ hsurj (bQ i)
  have hli : LinearIndependent k fun i ↦ residueMkCompletion P π (α i) := by
    simpa [hα] using bQ.linearIndependent
  have hsp : Submodule.span k (Set.range fun i ↦ residueMkCompletion P π (α i)) = ⊤ := by
    have hr : (Set.range fun i ↦ residueMkCompletion P π (α i)) = Set.range bQ := by
      ext y; simp [hα]
    rw [hr]
    exact bQ.span_eq
  let bL : Module.Basis (Fin (Module.finrank k (CompletionModPi P π)))
      (laurentSubfield P hπ) P.Completion :=
    Module.Basis.mk (linearIndependent_laurentPiEmbedding P hπ hli)
      (span_laurentPiEmbedding_eq_top P hπ hsp).ge
  rw [Module.finrank_eq_card_basis bL, Fintype.card_fin, finrank_completionModPi P hF hπ]

/-- Elements of `A` whose reductions modulo `π₀ A` are `k`-linearly independent remain
`k`-linearly independent modulo `π₀ A_v`. -/
lemma linearIndependent_residueMkCompletion_of_integers {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    {ι : Type*} {α₀ : ι → P.integers}
    (hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i)) :
    LinearIndependent k fun i ↦
      residueMkCompletion P (P.completionEmbedding π₀) (P.completionIntegersEmbedding (α₀ i)) := by
  rw [linearIndependent_iff]
  intro l hl
  have hsum_c : residueMkCompletion P (P.completionEmbedding π₀)
      (∑ i ∈ l.support, ⟨algebraMap k P.Completion (l i),
        P.completionPlace.algebraMap_mem_integers _⟩ *
        P.completionIntegersEmbedding (α₀ i)) = 0 := by
    rw [← residueMkCompletion_sum]
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    exact hl
  obtain ⟨v, hv, hdiff⟩ := (residueMkCompletion_eq_zero_iff P
    (by rwa [P.ord_completionEmbedding]) _).mp hsum_c
  let s₀ : P.integers :=
    ∑ i ∈ l.support, ⟨algebraMap k F (l i), P.algebraMap_mem_integers _⟩ * α₀ i
  have hs₀_mem : (s₀ : F) ∈ P.filtration (P.ord π₀) := by
    rcases eq_or_ne (s₀ : F) 0 with hs0 | hsne
    · rw [hs0]; exact Submodule.zero_mem _
    · have hmap : P.completionEmbedding (s₀ : F) = P.completionEmbedding π₀ * v := by
        have hcoe : (P.completionEmbedding (s₀ : F)) =
            ((∑ i ∈ l.support, ⟨algebraMap k P.Completion (l i),
              P.completionPlace.algebraMap_mem_integers _⟩ *
              P.completionIntegersEmbedding (α₀ i) : P.completionPlace.integers) :
              P.Completion) := by
          simp [s₀, map_sum, map_mul, P.completionEmbedding.commutes]
        rw [hcoe, hdiff]
      have hv_ne : v ≠ 0 := fun hv0 ↦ hsne (P.completionEmbedding.injective (by
        change P.completionEmbedding (s₀ : F) = P.completionEmbedding 0
        rw [hmap, hv0, mul_zero, map_zero]))
      have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ by simp [h0] at hπ₀
      have hπ₀_c_ne : P.completionEmbedding π₀ ≠ 0 := fun h0 ↦ hπ₀_ne
        (P.completionEmbedding.injective (by
          change P.completionEmbedding π₀ = P.completionEmbedding 0; rw [h0, map_zero]))
      have hord_eq : P.completionPlace.ord (P.completionEmbedding (s₀ : F)) =
          P.completionPlace.ord (P.completionEmbedding π₀) + P.completionPlace.ord v := by
        rw [hmap, P.completionPlace.ord_mul hπ₀_c_ne hv_ne]
      rw [P.mem_filtration_iff_le_ord hsne, ← P.ord_completionEmbedding,
        ← P.ord_completionEmbedding, hord_eq]
      have hv_ord := P.completionPlace.mem_integers_iff_ord_nonneg.mp hv
      omega
  have hres0 : ∑ i ∈ l.support, l i • residueMkIntegers P π₀ (α₀ i) = 0 := by
    rw [residueMkIntegers_sum, residueMkIntegers, Submodule.Quotient.mk_eq_zero]
    exact hs₀_mem
  exact linearIndependent_iff.mp hli₀ l (by rwa [Finsupp.linearCombination_apply, Finsupp.sum])

/-- Elements of `A` whose reductions modulo `π₀ A` are `k`-linearly independent are linearly
independent over `k(π₀)` inside `F`. -/
lemma linearIndependent_adjoin_of_residue {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    {ι : Type*} {α₀ : ι → P.integers}
    (hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i)) :
    LinearIndependent k⟮π₀⟯ fun i ↦ (α₀ i : F) := by
  have hπ : 0 < P.completionPlace.ord (P.completionEmbedding π₀) := by
    rwa [P.ord_completionEmbedding]
  let α : ι → P.completionPlace.integers := fun i ↦ P.completionIntegersEmbedding (α₀ i)
  have hli_L := linearIndependent_laurentPiEmbedding P hπ
    (linearIndependent_residueMkCompletion_of_integers P hπ₀ hli₀)
  let φ : k⟮π₀⟯ →+* laurentSubfield P hπ :=
    { toFun := fun s ↦ ⟨P.completionEmbedding s.1, by
        let M : IntermediateField k F :=
          ((laurentSubfield P hπ).toSubfield.comap P.completionEmbedding.toRingHom
            ).toIntermediateField fun c ↦ by
              change P.completionEmbedding (algebraMap k F c) ∈ laurentSubfield P hπ
              rw [P.completionEmbedding.commutes]
              exact (laurentSubfield P hπ).algebraMap_mem c
        have hπ₀M : π₀ ∈ M := adjoin_le_laurentSubfield P hπ
          (IntermediateField.subset_adjoin k ({P.completionEmbedding π₀} : Set P.Completion)
            (Set.mem_singleton _))
        exact (IntermediateField.adjoin_simple_le_iff.mpr hπ₀M) s.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  rw [linearIndependent_iff]
  intro l hl
  ext i
  dsimp only [Finsupp.coe_zero, Pi.zero_apply]
  have hsum_F : ∑ j ∈ l.support, (l j : F) * (α₀ j : F) = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hl
  have hc' : ∑ j ∈ l.support, φ (l j) • (α j : P.Completion) = 0 := by
    have hmap := congrArg P.completionEmbedding hsum_F
    rw [map_sum, map_zero] at hmap
    convert hmap using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [φ, α, Algebra.smul_def, map_mul]
  have h0 := congrArg (fun m : ι →₀ laurentSubfield P hπ ↦ m i)
    (linearIndependent_iff.mp hli_L (l.mapRange φ (map_zero φ)) (by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      exact hc'))
  have hφ0 : φ (l i) = 0 := by simpa using h0
  have hval : P.completionEmbedding (l i).1 = P.completionEmbedding 0 :=
    (congrArg Subtype.val hφ0).trans (map_zero P.completionEmbedding).symm
  exact P.completionEmbedding.injective hval

/-- For any `π₀ : F` with `0 < ord π₀`, `[K_v : k((π₀))] ≤ [K : k(π₀)]`. -/
theorem finrank_laurentSubfield_le_finrank_adjoin (hF : IsFunctionField k F)
    {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    (hπ : 0 < P.completionPlace.ord (P.completionEmbedding π₀)) :
    Module.finrank (laurentSubfield P hπ) P.Completion ≤ Module.finrank k⟮π₀⟯ F := by
  have := P.finiteDimensional_residueField hF
  have : FiniteDimensional k (IntegersModPi P π₀) :=
    P.finiteDimensional_quotient_filtration 0 (P.ord π₀)
  let bQ := Module.finBasis k (IntegersModPi P π₀)
  have hsurj : Function.Surjective (residueMkIntegers P π₀) :=
    fun q ↦ let ⟨⟨u, hu⟩, hq⟩ := Submodule.Quotient.mk_surjective _ q
      ⟨⟨u, P.mem_filtration_zero_iff.mp hu⟩, hq⟩
  choose α₀ hα₀ using fun i ↦ hsurj (bQ i)
  have hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i) := by
    simpa [hα₀] using bQ.linearIndependent
  have hli_F := linearIndependent_adjoin_of_residue P hπ₀ hli₀
  have htr : Transcendental k π₀ := P.transcendental_of_ord_ne_zero hπ₀.ne'
  have : FiniteDimensional k⟮π₀⟯ F := hF.finiteDimensional_adjoin htr
  rw [finrank_laurentSubfield P hF hπ, P.ord_completionEmbedding,
    ← finrank_integersModPi P hF hπ₀]
  simpa using hli_F.fintype_card_le_finrank

end BasisAndLocalDegree

end Place

end Papers.arxiv_2404_09175
