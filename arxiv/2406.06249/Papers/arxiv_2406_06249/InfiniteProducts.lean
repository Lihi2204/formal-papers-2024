module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v2, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Infinite Products in `ℝ≥0∞` and Cylinder Measurability Helpers

Auxiliary `ℝ≥0∞` / `ℝ≥0` infinite-product identities, dominated convergence for `∏' (1 + u_n)`,
and finite-inclusion cylinder $\pi$-system / measurability lemmas on `Set α` used across the
hierarchical cube formalization.

## Main declarations

* `Papers.arxiv_2406_06249.ennreal_tprod_eq_iSup_prod`,
  `Papers.arxiv_2406_06249.ennreal_prod_le_tprod`,
  `Papers.arxiv_2406_06249.ennreal_tprod_inv_of_one_le`,
  `Papers.arxiv_2406_06249.ennreal_tprod_inv_of_le_one`,
  `Papers.arxiv_2406_06249.ennreal_tprod_union_of_disjoint_of_one_le`,
  `Papers.arxiv_2406_06249.ennreal_tprod_biUnion_of_one_le`,
  `Papers.arxiv_2406_06249.one_add_tsum_le_tprod_one_add`,
  `Papers.arxiv_2406_06249.tprod_one_add_sub_one_le`,
  `Papers.arxiv_2406_06249.ennreal_tprod_one_add_coe_lt_top_iff_summable`,
  `Papers.arxiv_2406_06249.tendsto_tprod_one_add_of_summable`.
* `Papers.arxiv_2406_06249.nnreal_multipliable_of_le_one`,
  `Papers.arxiv_2406_06249.ennreal_coe_tprod_of_le_one`,
  `Papers.arxiv_2406_06249.ennreal_tprod_union_of_disjoint`.
* `Papers.arxiv_2406_06249.measure_ext_of_subset_finset`,
  `Papers.arxiv_2406_06249.measurableSet_disjoint_of_countable`,
  `Papers.arxiv_2406_06249.measurable_uncurry_iff_forall`.

## Source correspondence

Internal analytic and measure-theoretic helper infrastructure for Jansen and Neumann,
*Hierarchical cubes: Gibbs measures and decay of correlations* (`arXiv:2406.06249`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section ENNRealInfiniteProducts

variable {α β γ : Type*}

private lemma ennreal_hasProd_mul {l : SummationFilter α} {f g : α → ℝ≥0∞} {a b : ℝ≥0∞}
    (hf : HasProd f a l) (hg : HasProd g b l) (ha : a ≠ 0 ∨ b ≠ ⊤) (hb : b ≠ 0 ∨ a ≠ ⊤) :
    HasProd (fun x ↦ f x * g x) (a * b) l := by
  dsimp only [HasProd] at hf hg ⊢
  simpa only [Finset.prod_mul_distrib] using ENNReal.Tendsto.mul hf ha hg hb

/-- An `ℝ≥0∞`-valued family with factors `≥ 1` converges to the supremum of finite products. -/
theorem ennreal_hasProd_iSup_prod {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i) :
    HasProd f (⨆ s : Finset α, ∏ i ∈ s, f i) :=
  hasProd_of_isLUB_of_one_le _ h₁ (by simpa only [Set.range] using isLUB_iSup)

/-- Any `ℝ≥0∞`-valued family with factors at least `1` is multipliable. -/
theorem ennreal_multipliable_of_one_le {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i) : Multipliable f :=
  ⟨⨆ s : Finset α, ∏ i ∈ s, f i, ennreal_hasProd_iSup_prod h₁⟩

/-- The infinite product of factors `≥ 1` in `ℝ≥0∞` equals the supremum of finite products. -/
theorem ennreal_tprod_eq_iSup_prod {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i) :
    ∏' i, f i = ⨆ s : Finset α, ∏ i ∈ s, f i := (ennreal_hasProd_iSup_prod h₁).tprod_eq

/-- Any finite subproduct is bounded above by the infinite product for factors `≥ 1`. -/
theorem ennreal_prod_le_tprod {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i) (s : Finset α) :
    ∏ i ∈ s, f i ≤ ∏' i, f i := by
  rw [ennreal_tprod_eq_iSup_prod h₁]; exact le_iSup (fun t : Finset α ↦ ∏ i ∈ t, f i) s

/-- Monotonicity of infinite products in `ℝ≥0∞` for factors `≥ 1` or `≤ 1`. -/
theorem ennreal_tprod_le_tprod {f g : α → ℝ≥0∞} (hfg : ∀ i, f i ≤ g i)
    (hbound : (∀ i, 1 ≤ f i) ∨ (∀ i, g i ≤ 1)) : ∏' i, f i ≤ ∏' i, g i := by
  rcases hbound with h₁ | h₀
  · exact (ennreal_multipliable_of_one_le h₁).tprod_le_tprod hfg
      (ennreal_multipliable_of_one_le fun i ↦ (h₁ i).trans (hfg i))
  · exact (ENNReal.multipliable_of_le_one fun i ↦ (hfg i).trans (h₀ i)).tprod_le_tprod hfg
      (ENNReal.multipliable_of_le_one h₀)

private lemma ennreal_finset_prod_inv_of_ne_zero {f : α → ℝ≥0∞} (s : Finset α)
    (h₀ : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.mul_inv (Or.inl (h₀ a (Finset.mem_insert_self a s)))
        (Or.inr (Finset.prod_ne_zero_iff.2 fun i hi ↦ h₀ i (Finset.mem_insert_of_mem hi))),
      ih fun i hi ↦ h₀ i (Finset.mem_insert_of_mem hi)]

/-- Inversion commutes with infinite products in `ℝ≥0∞` when all factors are at least `1`. -/
theorem ennreal_tprod_inv_of_one_le {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i) :
    (∏' i, f i)⁻¹ = ∏' i, (f i)⁻¹ := by
  have h₀ : ∀ i, (f i)⁻¹ ≤ 1 := fun i ↦ ENNReal.inv_le_one.2 (h₁ i)
  rw [ennreal_tprod_eq_iSup_prod h₁, ENNReal.tprod_eq_iInf_prod h₀, ENNReal.inv_iSup]
  exact iInf_congr fun s ↦ ennreal_finset_prod_inv_of_ne_zero s
    fun i _ ↦ (zero_lt_one.trans_le (h₁ i)).ne'

/-- Inversion commutes with infinite products in `ℝ≥0∞` when all factors are at most `1`. -/
theorem ennreal_tprod_inv_of_le_one {f : α → ℝ≥0∞} (h₀ : ∀ i, f i ≤ 1) :
    (∏' i, f i)⁻¹ = ∏' i, (f i)⁻¹ := by
  have h := congrArg Inv.inv (ennreal_tprod_inv_of_one_le fun i ↦ ENNReal.one_le_inv.2 (h₀ i))
  simpa only [inv_inv] using h.symm

private lemma ennreal_hasProd_union_of_disjoint {f : α → ℝ≥0∞} {s t : Set α}
    (hd : Disjoint s t) {a b : ℝ≥0∞}
    (hs : HasProd (f ∘ (↑) : s → ℝ≥0∞) a) (ht : HasProd (f ∘ (↑) : t → ℝ≥0∞) b)
    (ha : a ≠ 0 ∨ b ≠ ⊤) (hb : b ≠ 0 ∨ a ≠ ⊤) :
    HasProd (f ∘ (↑) : ↑(s ∪ t) → ℝ≥0∞) (a * b) := by
  rw [hasProd_subtype_iff_mulIndicator] at hs ht ⊢
  rw [Set.mulIndicator_union_of_disjoint hd]
  exact ennreal_hasProd_mul hs ht ha hb

/-- Disjoint union splitting of `ℝ≥0∞` infinite products for factors at least `1`. -/
theorem ennreal_tprod_union_of_disjoint_of_one_le {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i)
    {s t : Set α} (hd : Disjoint s t) :
    ∏' x : ↑(s ∪ t), f x = (∏' x : s, f x) * ∏' x : t, f x := by
  have hs := (ennreal_multipliable_of_one_le fun x : s ↦ h₁ x.1).hasProd
  have ht := (ennreal_multipliable_of_one_le fun x : t ↦ h₁ x.1).hasProd
  exact (ennreal_hasProd_union_of_disjoint hd hs ht
    (Or.inl (zero_lt_one.trans_le (hs.one_le fun x : s ↦ h₁ x.1)).ne')
    (Or.inl (zero_lt_one.trans_le (ht.one_le fun x : t ↦ h₁ x.1)).ne')).tprod_eq

/-- Disjoint union splitting of `ℝ≥0∞` infinite products for factors at most `1`. -/
theorem ennreal_tprod_union_of_disjoint_of_le_one {f : α → ℝ≥0∞} (h₀ : ∀ i, f i ≤ 1)
    {s t : Set α} (hd : Disjoint s t) :
    ∏' x : ↑(s ∪ t), f x = (∏' x : s, f x) * ∏' x : t, f x := by
  have hs := (ENNReal.multipliable_of_le_one fun x : s ↦ h₀ x.1).hasProd
  have ht := (ENNReal.multipliable_of_le_one fun x : t ↦ h₀ x.1).hasProd
  exact (ennreal_hasProd_union_of_disjoint hd hs ht
    (Or.inr ((ht.le_one fun x : t ↦ h₀ x.1).trans_lt ENNReal.one_lt_top).ne)
    (Or.inr ((hs.le_one fun x : s ↦ h₀ x.1).trans_lt ENNReal.one_lt_top).ne)).tprod_eq

/-- Splitting an `ℝ≥0∞` infinite product over a subset and its complement for factors `≥ 1`. -/
theorem ennreal_tprod_mul_tprod_compl_of_one_le {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i) (s : Set α) :
    (∏' x : s, f x) * ∏' x : ↑sᶜ, f x = ∏' x, f x := by
  rw [← ennreal_tprod_union_of_disjoint_of_one_le h₁ disjoint_compl_right,
    Set.union_compl_self, tprod_univ]

/-- Splitting an `ℝ≥0∞` infinite product over a subset and its complement for factors `≤ 1`. -/
theorem ennreal_tprod_mul_tprod_compl_of_le_one {f : α → ℝ≥0∞} (h₀ : ∀ i, f i ≤ 1) (s : Set α) :
    (∏' x : s, f x) * ∏' x : ↑sᶜ, f x = ∏' x, f x := by
  rw [← ennreal_tprod_union_of_disjoint_of_le_one h₀ disjoint_compl_right,
    Set.union_compl_self, tprod_univ]

private lemma ennreal_tprod_finset_biUnion_aux {ι : Type*} {f : α → ℝ≥0∞}
    (hunion : ∀ {s t : Set α}, Disjoint s t →
      ∏' x : ↑(s ∪ t), f x = (∏' x : s, f x) * ∏' x : t, f x)
    (s : Finset ι) (t : ι → Set α) (hd : (s : Set ι).PairwiseDisjoint t) :
    ∏' x : ⋃ i ∈ s, t i, f x = ∏ i ∈ s, ∏' x : t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (t a) (⋃ i ∈ s, t i) := Set.disjoint_iUnion₂_right.2 fun i hi ↦
      hd (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    rw [tprod_congr_set_coe f (Finset.set_biUnion_insert a s t), hunion hdisj,
      ih (hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s))), Finset.prod_insert ha]

/-- Finite pairwise-disjoint `biUnion` splitting of `ℝ≥0∞` infinite products for factors `≥ 1`. -/
theorem ennreal_tprod_finset_biUnion_of_one_le {ι : Type*} {f : α → ℝ≥0∞}
    (h₁ : ∀ i, 1 ≤ f i) (s : Finset ι) (t : ι → Set α) (hd : (s : Set ι).PairwiseDisjoint t) :
    ∏' x : ⋃ i ∈ s, t i, f x = ∏ i ∈ s, ∏' x : t i, f x :=
  ennreal_tprod_finset_biUnion_aux (ennreal_tprod_union_of_disjoint_of_one_le h₁) s t hd

/-- Finite pairwise-disjoint `biUnion` splitting of `ℝ≥0∞` infinite products for factors `≤ 1`. -/
theorem ennreal_tprod_finset_biUnion_of_le_one {ι : Type*} {f : α → ℝ≥0∞}
    (h₀ : ∀ i, f i ≤ 1) (s : Finset ι) (t : ι → Set α) (hd : (s : Set ι).PairwiseDisjoint t) :
    ∏' x : ⋃ i ∈ s, t i, f x = ∏ i ∈ s, ∏' x : t i, f x :=
  ennreal_tprod_finset_biUnion_aux (ennreal_tprod_union_of_disjoint_of_le_one h₀) s t hd

private lemma ennreal_tprod_sigma_of_one_le {ι : Type*} {κ : ι → Type*}
    {g : (Σ i, κ i) → ℝ≥0∞} (h₁ : ∀ p, 1 ≤ g p) :
    ∏' p : Σ i, κ i, g p = ∏' i : ι, ∏' j : κ i, g ⟨i, j⟩ := by
  classical
  have hg_i : ∀ i, 1 ≤ ∏' j : κ i, g ⟨i, j⟩ := fun i ↦ one_le_tprod fun j ↦ h₁ ⟨i, j⟩
  refine le_antisymm ?_ ?_
  · rw [ennreal_tprod_eq_iSup_prod h₁]; refine iSup_le fun F ↦ ?_
    let I : Finset ι := F.image Sigma.fst
    let J (i : ι) : Finset (κ i) := F.preimage (Sigma.mk i) sigma_mk_injective.injOn
    have hF : F = I.sigma J := by
      ext ⟨i, j⟩
      simp only [Finset.mem_sigma, Finset.mem_image, Finset.mem_preimage, I, J, Sigma.exists]
      exact ⟨fun h ↦ ⟨⟨i, j, h, rfl⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
    rw [hF, Finset.prod_sigma]
    exact (Finset.prod_le_prod fun i _ ↦ ennreal_prod_le_tprod (fun j ↦ h₁ ⟨i, j⟩) (J i)).trans
      (ennreal_prod_le_tprod hg_i I)
  · rw [ennreal_tprod_eq_iSup_prod hg_i]; refine iSup_le fun I ↦ ?_
    let t (i : ι) : Set (Σ a, κ a) := {p | p.1 = i}
    have hdisj : (I : Set ι).PairwiseDisjoint t := fun i _ j _ hij ↦
      Set.disjoint_left.2 fun p (hpi : p.1 = i) (hpj : p.1 = j) ↦ hij (hpi.symm.trans hpj)
    have h_eq : ∀ i, ∏' j : κ i, g ⟨i, j⟩ = ∏' p : t i, g p.1 := fun i ↦
      (⟨fun j ↦ ⟨⟨i, j⟩, rfl⟩, fun p ↦ p.2 ▸ p.1.2, fun _ ↦ rfl, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩ :
        κ i ≃ t i).tprod_eq fun p : t i ↦ g p.1
    calc ∏ i ∈ I, ∏' j : κ i, g ⟨i, j⟩ = ∏ i ∈ I, ∏' p : t i, g p.1 :=
          Finset.prod_congr rfl fun i _ ↦ h_eq i
      _ = ∏' p : ⋃ i ∈ I, t i, g p.1 := (ennreal_tprod_finset_biUnion_of_one_le h₁ I t hdisj).symm
      _ ≤ ∏' p : Σ a, κ a, g p :=
          (ennreal_multipliable_of_one_le fun p : ⋃ i ∈ I, t i ↦ h₁ p.1).tprod_le_tprod_of_inj
            (↑) Subtype.val_injective (fun p _ ↦ h₁ p) (fun _ ↦ le_rfl)
            (ennreal_multipliable_of_one_le h₁)

/-- Pairwise-disjoint `biUnion` splitting of `ℝ≥0∞` infinite products for factors at least `1`. -/
theorem ennreal_tprod_biUnion_of_one_le {ι : Type*} {f : α → ℝ≥0∞} (h₁ : ∀ i, 1 ≤ f i)
    {S : Set ι} {t : ι → Set α} (hd : S.PairwiseDisjoint t) :
    ∏' x : ⋃ i ∈ S, t i, f x = ∏' i : S, ∏' x : t i, f x := by
  have h1 : ∏' x : ⋃ i ∈ S, t i, f x = ∏' p : Σ i : S, t i.1, f p.2.1 :=
    ((Set.biUnionEqSigmaOfDisjoint hd).symm.tprod_eq fun x : ↑(⋃ i ∈ S, t i) ↦ f x.1).symm
  rw [h1]; exact ennreal_tprod_sigma_of_one_le fun p ↦ h₁ p.2.1

/-- Additive lower bound `1 + ∑' a ≤ ∏' (1 + a)` in `ℝ≥0∞`. -/
theorem one_add_tsum_le_tprod_one_add (f : α → ℝ≥0∞) : 1 + ∑' a, f a ≤ ∏' a, (1 + f a) := by
  have h₁ : ∀ a, 1 ≤ 1 + f a := fun _ ↦ le_self_add
  have hfin : ∀ s : Finset α, 1 + ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 + f a) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      calc 1 + (f a + ∑ b ∈ s, f b) = (1 + ∑ b ∈ s, f b) + f a := by abel
        _ ≤ ∏ b ∈ s, (1 + f b) + f a * ∏ b ∈ s, (1 + f b) := by
          gcongr; exact le_mul_of_one_le_right' (Finset.one_le_prod fun _ _ ↦ le_self_add)
        _ = (1 + f a) * ∏ b ∈ s, (1 + f b) := by rw [add_mul, one_mul]
  have htsum : ∑' a, f a ≤ (∏' a, (1 + f a)) - 1 := by
    rw [tsum_eq_iSup_sum]; exact iSup_le fun s ↦
      ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top ((hfin s).trans (ennreal_prod_le_tprod h₁ s))
  calc 1 + ∑' a, f a ≤ 1 + ((∏' a, (1 + f a)) - 1) := add_le_add_right htsum 1
    _ = ∏' a, (1 + f a) := add_tsub_cancel_of_le (one_le_tprod h₁)

/-- Submultiplicative tail bound `(∏' (1 + a)) - 1 ≤ (∏' (1 + a)) * ∑' a` in `ℝ≥0∞`. -/
theorem tprod_one_add_sub_one_le (f : α → ℝ≥0∞) :
    (∏' a, (1 + f a)) - 1 ≤ (∏' a, (1 + f a)) * ∑' a, f a := by
  classical
  have h₁ : ∀ a, 1 ≤ 1 + f a := fun _ ↦ le_self_add
  have hfin : ∀ s : Finset α, (∏ a ∈ s, (1 + f a)) - 1 ≤ (∏ a ∈ s, (1 + f a)) * ∑ a ∈ s, f a := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      set P := ∏ b ∈ s, (1 + f b); set S := ∑ b ∈ s, f b
      have hP_eq : (1 + f a) * P = 1 + ((P - 1) + f a * P) := by
        rw [add_mul, one_mul, ← add_assoc,
          add_tsub_cancel_of_le (Finset.one_le_prod fun _ _ ↦ le_self_add)]
      conv_lhs => rw [hP_eq, ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
      calc (P - 1) + f a * P ≤ P * S + P * f a := by rw [mul_comm (f a) P]; gcongr
        _ ≤ (1 + f a) * P * S + (1 + f a) * P * f a := by
          gcongr <;> exact le_mul_of_one_le_left' le_self_add
        _ = (1 + f a) * P * (f a + S) := by ring
  refine tsub_le_iff_left.2 ?_
  conv_lhs => rw [ennreal_tprod_eq_iSup_prod h₁]
  refine iSup_le fun s ↦ ?_
  calc ∏ a ∈ s, (1 + f a) = 1 + ((∏ a ∈ s, (1 + f a)) - 1) :=
        (add_tsub_cancel_of_le (Finset.one_le_prod fun _ _ ↦ le_self_add)).symm
    _ ≤ 1 + (∏ a ∈ s, (1 + f a)) * ∑ a ∈ s, f a := add_le_add_right (hfin s) 1
    _ ≤ 1 + (∏' a, (1 + f a)) * ∑' a, f a := by
        gcongr
        · exact ennreal_prod_le_tprod h₁ s
        · exact sum_le_tsum s

/-- An `ℝ≥0`-valued family `f` is summable iff `∏' a, (1 + (f a : ℝ≥0∞)) < ⊤`. -/
theorem ennreal_tprod_one_add_coe_lt_top_iff_summable (f : α → ℝ≥0) :
    (∏' a, (1 + (f a : ℝ≥0∞))) < ⊤ ↔ Summable f := by
  constructor
  · intro hlt
    rw [← ENNReal.tsum_coe_ne_top_iff_summable, ← lt_top_iff_ne_top]
    exact le_add_self.trans_lt ((one_add_tsum_le_tprod_one_add fun a ↦ (f a : ℝ≥0∞)).trans_lt hlt)
  · intro hf
    have hbound (s : Finset α) :
        ∏ a ∈ s, (1 + (f a : ℝ≥0∞)) ≤ ENNReal.ofReal (Real.exp (∑' a, (f a : ℝ))) := by
      have hprod : ∏ a ∈ s, (1 + (f a : ℝ≥0∞)) = ENNReal.ofReal (∏ a ∈ s, (1 + (f a : ℝ))) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun a _ ↦ by positivity]
        exact Finset.prod_congr rfl fun a _ ↦ by
          rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal]; rfl
      rw [hprod]
      exact ENNReal.ofReal_le_ofReal <|
        (Real.prod_one_add_le_exp_sum s fun a ↦ NNReal.coe_nonneg (f a)).trans
          (Real.exp_le_exp.2 ((NNReal.summable_coe.2 hf).sum_le_tsum s fun _ _ ↦
            NNReal.coe_nonneg _))
    rw [ennreal_tprod_eq_iSup_prod fun _ ↦ le_self_add]
    exact (iSup_le hbound).trans_lt ENNReal.ofReal_lt_top

private lemma tprod_one_add_finset_approx {v g : α → ℝ≥0} (hv : ∀ a, v a ≤ g a) (F : Finset α) :
    (∏' a, (1 + (v a : ℝ≥0∞))) - ∏ a ∈ F, (1 + (v a : ℝ≥0∞)) ≤
      (∏' a, (1 + (g a : ℝ≥0∞))) ^ 2 * ∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞) := by
  classical
  have hsplit : ∏' a, (1 + (v a : ℝ≥0∞)) =
      (∏ a ∈ F, (1 + (v a : ℝ≥0∞))) * ∏' b : {x // x ∉ F}, (1 + (v b.1 : ℝ≥0∞)) := by
    rw [← ennreal_tprod_mul_tprod_compl_of_one_le (f := fun a ↦ (1 + (v a : ℝ≥0∞)))
      (fun _ ↦ le_self_add) (F : Set α), Finset.tprod_subtype' F fun a ↦ (1 + (v a : ℝ≥0∞))]
    rfl
  have hTv_ge : 1 ≤ ∏' b : {x // x ∉ F}, (1 + (v b.1 : ℝ≥0∞)) := one_le_tprod fun _ ↦ le_self_add
  have hTg_le : ∏' b : {x // x ∉ F}, (1 + (g b.1 : ℝ≥0∞)) ≤ ∏' a, (1 + (g a : ℝ≥0∞)) :=
    (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod_of_inj
      (↑) Subtype.val_injective (fun _ _ ↦ le_self_add) (fun _ ↦ le_rfl)
      (ennreal_multipliable_of_one_le fun _ ↦ le_self_add)
  have hsub : (∏' b : {x // x ∉ F}, (1 + (v b.1 : ℝ≥0∞))) - 1 ≤
      (∏' a, (1 + (g a : ℝ≥0∞))) * ∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞) :=
    (tsub_le_tsub_right (ennreal_tprod_le_tprod (fun b ↦ by gcongr; exact hv b.1)
      (Or.inl fun _ ↦ le_self_add)) 1).trans
      ((tprod_one_add_sub_one_le fun b : {x // x ∉ F} ↦ (g b.1 : ℝ≥0∞)).trans
        (mul_le_mul_of_nonneg_right hTg_le zero_le))
  have hPFv_le : ∏ a ∈ F, (1 + (v a : ℝ≥0∞)) ≤ ∏' a, (1 + (g a : ℝ≥0∞)) :=
    (Finset.prod_le_prod fun a _ ↦ by gcongr; exact hv a).trans
      (ennreal_prod_le_tprod (fun _ ↦ le_self_add) F)
  rw [hsplit]; nth_rw 1 [(add_tsub_cancel_of_le hTv_ge).symm]
  rw [mul_add, mul_one, add_comm, ENNReal.add_sub_cancel_right (ENNReal.prod_ne_top fun _ _ ↦
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)]
  calc (∏ a ∈ F, (1 + (v a : ℝ≥0∞))) * ((∏' b : {x // x ∉ F}, (1 + (v b.1 : ℝ≥0∞))) - 1)
      ≤ (∏' a, (1 + (g a : ℝ≥0∞))) *
          ((∏' a, (1 + (g a : ℝ≥0∞))) * ∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞)) :=
        mul_le_mul' hPFv_le hsub
    _ = (∏' a, (1 + (g a : ℝ≥0∞))) ^ 2 * ∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞) := by
      rw [sq, mul_assoc]

private lemma tprod_one_add_finset_toReal_dist_le {v g : α → ℝ≥0} (hv : ∀ a, v a ≤ g a)
    (hg : Summable g) (F : Finset α) :
    |(∏' a, (1 + (v a : ℝ≥0∞))).toReal - (∏ a ∈ F, (1 + (v a : ℝ≥0∞))).toReal| ≤
      (∏' a, (1 + (g a : ℝ≥0∞))).toReal ^ 2 * (∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞)).toReal := by
  have hPg_lt := (ennreal_tprod_one_add_coe_lt_top_iff_summable g).2 hg
  have hPv_ne : (∏' a, (1 + (v a : ℝ≥0∞))) ≠ ⊤ :=
    ((ennreal_tprod_le_tprod (fun a ↦ by gcongr; exact hv a)
      (Or.inl fun _ ↦ le_self_add)).trans_lt hPg_lt).ne
  have hle_prod := ennreal_prod_le_tprod (f := fun a ↦ (1 + (v a : ℝ≥0∞))) (fun _ ↦ le_self_add) F
  rw [abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hPv_ne hle_prod)),
    ← ENNReal.toReal_sub_of_le hle_prod hPv_ne]
  have hr_ne : (∏' a, (1 + (g a : ℝ≥0∞))) ^ 2 * ∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hPg_lt.ne)
      ((tsum_comp_le_tsum_of_injective Subtype.val_injective (fun a ↦ (g a : ℝ≥0∞))).trans_lt
        (lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 hg))).ne
  have hle := ENNReal.toReal_mono hr_ne (tprod_one_add_finset_approx hv F)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow] at hle

private lemma tendsto_finset_prod_one_add_toReal {u : ℕ → α → ℝ≥0} {uLim : α → ℝ≥0}
    (hu : ∀ a, Tendsto (fun n ↦ u n a) atTop (𝓝 (uLim a))) (F : Finset α) :
    Tendsto (fun n ↦ (∏ a ∈ F, (1 + (u n a : ℝ≥0∞))).toReal)
      atTop (𝓝 (∏ a ∈ F, (1 + (uLim a : ℝ≥0∞))).toReal) := by
  classical
  have heq (s : Finset α) (v : α → ℝ≥0) :
      (∏ a ∈ s, (1 + (v a : ℝ≥0∞))).toReal = ∏ a ∈ s, (1 + (v a : ℝ)) := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_toReal]; rfl
  simp_rw [heq]; induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (tendsto_const_nhds.add (NNReal.continuous_coe.continuousAt.tendsto.comp (hu a))).mul ih

/-- Dominated convergence for infinite products `∏' a, (1 + (u n a : ℝ≥0∞))`. -/
theorem tendsto_tprod_one_add_of_summable {u : ℕ → α → ℝ≥0} {uLim g : α → ℝ≥0}
    (hu : ∀ a, Tendsto (fun n ↦ u n a) atTop (𝓝 (uLim a)))
    (hle : ∀ n a, u n a ≤ g a) (hg : Summable g) :
    Tendsto (fun n ↦ ∏' a, (1 + (u n a : ℝ≥0∞))) atTop (𝓝 (∏' a, (1 + (uLim a : ℝ≥0∞)))) := by
  have hleLim : ∀ a, uLim a ≤ g a := fun a ↦
    le_of_tendsto (hu a) (Eventually.of_forall fun n ↦ hle n a)
  have hPg_lt := (ennreal_tprod_one_add_coe_lt_top_iff_summable g).2 hg
  have hP_ne (v : α → ℝ≥0) (hv : ∀ a, v a ≤ g a) : (∏' a, (1 + (v a : ℝ≥0∞))) ≠ ⊤ :=
    ((ennreal_tprod_le_tprod (fun a ↦ add_le_add le_rfl (ENNReal.coe_le_coe.2 (hv a)))
      (Or.inl fun _ ↦ le_self_add)).trans_lt hPg_lt).ne
  rw [← ENNReal.tendsto_toReal_iff (fun n ↦ hP_ne (u n) (hle n)) (hP_ne uLim hleLim),
    Metric.tendsto_atTop]
  intro ε hε; set A : ℝ := (∏' a, (1 + (g a : ℝ≥0∞))).toReal ^ 2
  have hδ : 0 < ε / (3 * (A + 1)) := div_pos hε (mul_pos (by norm_num) (by positivity))
  obtain ⟨F, hF⟩ := ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero
    (ENNReal.tsum_coe_ne_top_iff_summable.2 hg))).2 _ (ENNReal.ofReal_pos.2 hδ)).exists
  have htail : A * (∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞)).toReal < ε / 3 := by
    have hA_ne : (A + 1 : ℝ) ≠ 0 := by positivity
    calc A * (∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞)).toReal
        ≤ (A + 1) * (∑' b : {x // x ∉ F}, (g b.1 : ℝ≥0∞)).toReal :=
          mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
      _ < (A + 1) * (ε / (3 * (A + 1))) :=
          mul_lt_mul_of_pos_left (ENNReal.toReal_lt_of_lt_ofReal hF) (by positivity)
      _ = ε / 3 := by field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_finset_prod_one_add_toReal hu F)
    (ε / 3) (div_pos hε (by norm_num))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := (tprod_one_add_finset_toReal_dist_le (hle n) hg F).trans_lt htail
  have h2 : |(∏ a ∈ F, (1 + (u n a : ℝ≥0∞))).toReal -
      (∏ a ∈ F, (1 + (uLim a : ℝ≥0∞))).toReal| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have h3 := (tprod_one_add_finset_toReal_dist_le hleLim hg F).trans_lt htail
  rw [Real.dist_eq]
  linarith [abs_sub_le (∏' a, (1 + (u n a : ℝ≥0∞))).toReal
    (∏ a ∈ F, (1 + (u n a : ℝ≥0∞))).toReal (∏ a ∈ F, (1 + (uLim a : ℝ≥0∞))).toReal,
    abs_sub_le (∏' a, (1 + (u n a : ℝ≥0∞))).toReal
      (∏ a ∈ F, (1 + (uLim a : ℝ≥0∞))).toReal (∏' a, (1 + (uLim a : ℝ≥0∞))).toReal,
    abs_sub_comm (∏' a, (1 + (uLim a : ℝ≥0∞))).toReal
      (∏ a ∈ F, (1 + (uLim a : ℝ≥0∞))).toReal]

/-- Every `ℝ≥0`-valued family bounded by `1` is multipliable. -/
theorem nnreal_multipliable_of_le_one {ι : Type*} {f : ι → ℝ≥0} (h : ∀ i, f i ≤ 1) :
    Multipliable f :=
  ⟨sInf (Set.range fun s : Finset ι ↦ ∏ i ∈ s, f i), hasProd_of_isGLB_of_le_one _ h
    ⟨fun _ hx ↦ csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hx, fun _ hy ↦ le_csInf (Set.range_nonempty _) hy⟩⟩

/-- Coercion `ℝ≥0 → ℝ≥0∞` commutes with `∏'` when all factors are at most `1`. -/
theorem ennreal_coe_tprod_of_le_one {ι : Type*} {f : ι → ℝ≥0} (h : ∀ i, f i ≤ 1) :
    ((∏' i, f i : ℝ≥0) : ℝ≥0∞) = ∏' i, (f i : ℝ≥0∞) :=
  ((nnreal_multipliable_of_le_one h).hasProd.map
    ({ toFun := (↑), map_one' := ENNReal.coe_one, map_mul' := ENNReal.coe_mul } : ℝ≥0 →* ℝ≥0∞)
    ENNReal.continuous_coe).tprod_eq.symm

/-- Disjoint union splitting of `ℝ≥0∞` infinite products for factors bounded by `1`. -/
theorem ennreal_tprod_union_of_disjoint {φ : α → ℝ≥0∞}
    (hφ : ∀ a, φ a ≤ 1) {s t : Set α} (hd : Disjoint s t) :
    ∏' a : ↑(s ∪ t), φ a.1 = (∏' a : s, φ a.1) * ∏' a : t, φ a.1 := by
  let g : α → ℝ≥0 := fun a ↦ (φ a).toNNReal
  have hg1 : ∀ a, g a ≤ 1 := fun a ↦
    (ENNReal.toNNReal_mono ENNReal.one_ne_top (hφ a)).trans_eq ENNReal.toNNReal_one
  have hcoe : ∀ a, (g a : ℝ≥0∞) = φ a := fun a ↦
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ a))
  have hs : Multipliable (g ∘ Subtype.val : s → ℝ≥0) :=
    nnreal_multipliable_of_le_one fun a ↦ hg1 a.1
  have ht : Multipliable (g ∘ Subtype.val : t → ℝ≥0) :=
    nnreal_multipliable_of_le_one fun a ↦ hg1 a.1
  have hcoe_mul := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hs.tprod_union_of_disjoint hd ht)
  rw [ENNReal.coe_mul, ennreal_coe_tprod_of_le_one (fun a : ↑(s ∪ t) ↦ hg1 a.1),
    ennreal_coe_tprod_of_le_one (fun a : s ↦ hg1 a.1),
    ennreal_coe_tprod_of_le_one (fun a : t ↦ hg1 a.1)] at hcoe_mul
  simpa only [hcoe] using hcoe_mul

end ENNRealInfiniteProducts

section CylinderMeasurability

/-- Finite-inclusion cylinders `{S : Set α | ↑B ⊆ S}` are measurable. -/
theorem measurableSet_subset_finset {α : Type*} (B : Finset α) :
    MeasurableSet {S : Set α | (B : Set α) ⊆ S} := by
  rw [show {S : Set α | (B : Set α) ⊆ S} = ⋂ a ∈ B, {S : Set α | a ∈ S} by
    ext S; simp [Set.subset_def]]
  exact B.measurableSet_biInter fun a _ ↦ measurableSet_mem a

/-- The collection of finite-inclusion cylinders `{S : Set α | ↑B ⊆ S}` is a $\pi$-system. -/
theorem isPiSystem_subset_finset (α : Type*) :
    IsPiSystem (Set.range fun B : Finset α ↦ {S : Set α | (B : Set α) ⊆ S}) := by
  classical
  rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩ _
  exact ⟨B₁ ∪ B₂, by ext S; simp [Set.union_subset_iff]⟩

/-- The measurable space on `Set α` is generated by finite-inclusion cylinders. -/
theorem measurableSpace_set_eq_generateFrom_subset_finset (α : Type*) :
    (inferInstance : MeasurableSpace (Set α)) =
      MeasurableSpace.generateFrom
        (Set.range fun B : Finset α ↦ {S : Set α | (B : Set α) ⊆ S}) := by
  let m := MeasurableSpace.generateFrom
    (Set.range fun B : Finset α ↦ {S : Set α | (B : Set α) ⊆ S})
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine Measurable.comap_le (@measurable_pi_iff _ _ _ m _ _ |>.2 fun a U _ ↦ ?_)
    have hmem : MeasurableSet[m] {S : Set α | a ∈ S} :=
      MeasurableSpace.measurableSet_generateFrom ⟨{a}, by ext S; simp⟩
    classical
    by_cases hT : True ∈ U <;> by_cases hF : False ∈ U
    · exact (show (fun S : Set α ↦ a ∈ S) ⁻¹' U = Set.univ by
        ext S; by_cases ha : a ∈ S <;> simp [ha, hT, hF]).symm ▸ @MeasurableSet.univ (Set α) m
    · exact (show (fun S : Set α ↦ a ∈ S) ⁻¹' U = {S : Set α | a ∈ S} by
        ext S; by_cases ha : a ∈ S <;> simp [ha, hT, hF]).symm ▸ hmem
    · exact (show (fun S : Set α ↦ a ∈ S) ⁻¹' U = {S : Set α | a ∈ S}ᶜ by
        ext S; by_cases ha : a ∈ S <;> simp [ha, hT, hF]).symm ▸ hmem.compl
    · exact (show (fun S : Set α ↦ a ∈ S) ⁻¹' U = ∅ by
        ext S; by_cases ha : a ∈ S <;> simp [ha, hT, hF]).symm ▸ @MeasurableSet.empty (Set α) m
  · rintro _ ⟨B, rfl⟩; exact measurableSet_subset_finset B

/-- Two measures on `Set α` (with the first finite) coincide if they agree on all
finite-inclusion cylinders `{S : Set α | ↑B ⊆ S}`. -/
theorem measure_ext_of_subset_finset {α : Type*} {P Q : Measure (Set α)} [IsFiniteMeasure P]
    (h : ∀ B : Finset α, P {S : Set α | (B : Set α) ⊆ S} = Q {S : Set α | (B : Set α) ⊆ S}) :
    P = Q := by
  refine Measure.ext_of_generateFrom_of_iUnion
    (Set.range fun B : Finset α ↦ {S : Set α | (B : Set α) ⊆ S})
    (fun _ ↦ Set.univ) (measurableSpace_set_eq_generateFrom_subset_finset α)
    (isPiSystem_subset_finset α) (Set.iUnion_const _)
    (fun _ ↦ ⟨∅, by ext S; simp⟩) (fun _ ↦ measure_ne_top P Set.univ) ?_
  rintro _ ⟨B, rfl⟩; exact h B

/-- Disjointness from a fixed countable set `T` is a measurable event on `Set α`. -/
theorem measurableSet_disjoint_of_countable {α : Type*} (T : Set α) (hT : T.Countable) :
    MeasurableSet {S : Set α | Disjoint S T} := by
  rw [show {S : Set α | Disjoint S T} = ⋂ x ∈ T, {S : Set α | x ∉ S} by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.disjoint_left]
    exact ⟨fun h x hx hS ↦ h hS hx, fun h x hS hx ↦ h x hx hS⟩]
  exact MeasurableSet.biInter hT fun x _ ↦ measurableSet_notMem x

/-- A curried map `F : ι → β → γ` on a countable discrete domain is measurable iff each section
`F i` is measurable. -/
theorem measurable_uncurry_iff_forall {ι β γ : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace β] [MeasurableSpace γ] (F : ι → β → γ) :
    Measurable (Function.uncurry F) ↔ ∀ i, Measurable (F i) := by
  refine ⟨fun hF i ↦ hF.comp (measurable_const.prodMk measurable_id), fun hF s hs ↦ ?_⟩
  rw [show Function.uncurry F ⁻¹' s = ⋃ i : ι, ({i} : Set ι) ×ˢ (F i ⁻¹' s) by ext ⟨i, b⟩; simp]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hF i hs)

end CylinderMeasurability

end Papers.arxiv_2406_06249
