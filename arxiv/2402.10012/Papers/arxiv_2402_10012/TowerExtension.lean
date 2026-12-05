/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty, Arijit Ghosh, Soumi
   Nandi, "A geometric proof of the infinite $(p, q)$-theorem for hyperplane piercing",
   arXiv:2402.10012, https://arxiv.org/abs/2402.10012, DOI:
   https://doi.org/10.1556/012.2026.04357. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FlatTransversal

/-!
# Inductive Sequence-Extraction Towers (`arXiv:2402.10012`)

Diagonal tower construction extracting strictly increasing `(d - 1)`-independent sequences of sets
from finite-tuple hyperplane-avoidance step lemmas, both unconditionally and with apex avoidance
through the convergence point `p`.

## Main declarations

- `isKIndependentSeq_tail_extend`: extracts a strictly increasing `(d - 1)`-independent
  subsequence from a finite-tuple hyperplane-avoidance extension property.
- `isKIndependentSeq_tail_extend_with_apex`: extracts a strictly increasing `(d - 1)`-independent
  subsequence additionally avoiding hyperplanes through `p` piercing `d` terms.

## Source correspondence

- `hyperplane_proof.tex`
  (`\label{thm:infinite_pq_hyperplane_bdd}` and `\label{thm:infinite_pq_hyperplane_unbdd}`,
  lines 125–251): diagonal sequence extraction used in `BoundedAndUnbounded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_10012

open EuclideanGeometry

section TowerExtension

private lemma finset_card_filter_castSucc_erase_last {m : ℕ} (K : Finset (Fin (m + 1)))
    (hlast : Fin.last m ∈ K) :
    (Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K.erase (Fin.last m)).card = K.card - 1 := by
  classical
  let K' := K.erase (Fin.last m)
  let K₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K'
  have hbij : (K₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) = K' := by
    ext i
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, K₀, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hi
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hi).1
      exact ⟨j, hj.symm ▸ hi, hj⟩
  rw [← Finset.card_map ⟨Fin.castSucc, Fin.castSucc_injective m⟩, hbij,
    Finset.card_erase_of_mem hlast]

private lemma finset_card_filter_castSucc_not_mem {m : ℕ} (K : Finset (Fin (m + 1)))
    (hlast : Fin.last m ∉ K) :
    (Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K).card = K.card := by
  classical
  let K₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K
  have hbij : (K₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) = K := by
    ext i
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, K₀, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hi
      have hne : i ≠ Fin.last m := fun h ↦ hlast (h ▸ hi)
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
      exact ⟨j, hj.symm ▸ hi, hj⟩
  rw [← Finset.card_map ⟨Fin.castSucc, Fin.castSucc_injective m⟩, hbij]

private lemma strictMono_snoc_of_strictMono {m : ℕ} {st : Fin m → ℕ}
    (hst : ∀ i j : Fin m, i < j → st i < st j) {nNext : ℕ}
    (hlt : ∀ i : Fin m, st i < nNext) :
    ∀ i j : Fin (m + 1), i < j →
      (Fin.snoc st nNext : Fin (m + 1) → ℕ) i < (Fin.snoc st nNext : Fin (m + 1) → ℕ) j := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (lt_irrefl _)
    | cast i' =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hlt i'
  | cast j' =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_gt (Fin.castSucc_lt_last j'))
    | cast i' =>
      simp only [Fin.snoc_castSucc]
      exact hst i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma injective_of_strictMono_fin {m : ℕ} {st : Fin m → ℕ}
    (hst : ∀ i j : Fin m, i < j → st i < st j) : Function.Injective st := fun a b hab ↦ by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd hab (hst a b hlt).ne
  · exact heq
  · exact absurd hab.symm (hst b a hgt).ne

private lemma finset_card_filter_val {M : ℕ} (I : Finset ℕ) (hlt : ∀ k ∈ I, k < M) :
    (Finset.univ.filter fun i : Fin M ↦ i.1 ∈ I).card = I.card := by
  classical
  let K : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 ∈ I
  have hbij : K.map ⟨Fin.val, Fin.val_injective⟩ = I := by
    ext k
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, K, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hk ↦ ⟨⟨k, hlt k hk⟩, hk, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hbij]

private lemma fin_pred_card_lt_absurd {k : ℕ} (hk : 1 ≤ k) (K : Finset (Fin 0))
    (hK : K.card = k) : False := by
  have hle : K.card ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_univ K
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma snoc_step_extend_avoid {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B' : ℕ → Set E}
    {m k : ℕ} (st : Fin m → ℕ)
    (hinj : Function.Injective st)
    (hpast : ∀ K : Finset (Fin m), K.card = k →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
        ¬ ∀ i ∈ K, (B' (st i) ∩ (H : Set E)).Nonempty)
    {nNext : ℕ}
    (hnew : ∀ J ⊆ (Finset.univ : Finset (Fin m)).image st, J.card = k - 1 →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
        (B' nNext ∩ (H : Set E)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set E)).Nonempty) :
    ∀ K : Finset (Fin (m + 1)), K.card = k →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
        ¬ ∀ i ∈ K, (B' ((Fin.snoc st nNext : Fin (m + 1) → ℕ) i) ∩ (H : Set E)).Nonempty := by
  classical
  intro K hK H hH hpierce
  by_cases hlast : Fin.last m ∈ K
  · let K₀ : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K.erase (Fin.last m)
    have hK₀_card : K₀.card = k - 1 := by
      rw [finset_card_filter_castSucc_erase_last K hlast, hK]
    let J : Finset ℕ := K₀.image st
    have hJ_card : J.card = k - 1 := by
      rw [Finset.card_image_of_injective K₀ hinj, hK₀_card]
    have hJ_sub : J ⊆ (Finset.univ : Finset (Fin m)).image st :=
      Finset.image_subset_image (Finset.subset_univ K₀)
    have hlast_p : (B' nNext ∩ (H : Set E)).Nonempty := by
      simpa using hpierce (Fin.last m) hlast
    have hJ_p : ∀ j ∈ J, (B' j ∩ (H : Set E)).Nonempty := fun j hj ↦ by
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hj
      have hi₀_K : i₀.castSucc ∈ K :=
        Finset.mem_of_mem_erase (Finset.mem_filter.mp hi₀).2
      simpa using hpierce i₀.castSucc hi₀_K
    exact hnew J hJ_sub hJ_card H hH hlast_p hJ_p
  · let K₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K
    have hK₀_card : K₀.card = k := by
      rw [finset_card_filter_castSucc_not_mem K hlast, hK]
    refine hpast K₀ hK₀_card H hH fun i hi ↦ ?_
    have hiK : i.castSucc ∈ K := (Finset.mem_filter.mp hi).2
    simpa using hpierce i.castSucc hiK

private lemma snoc_step_extend_avoid_with_point {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B' : ℕ → Set E}
    (p : E) {m k : ℕ} (st : Fin m → ℕ)
    (hinj : Function.Injective st)
    (hpast : ∀ K : Finset (Fin m), K.card = k →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane → p ∈ (H : Set E) →
        ¬ ∀ i ∈ K, (B' (st i) ∩ (H : Set E)).Nonempty)
    {nNext : ℕ}
    (hnew : ∀ J ⊆ (Finset.univ : Finset (Fin m)).image st, J.card = k - 1 →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane → p ∈ (H : Set E) →
        (B' nNext ∩ (H : Set E)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set E)).Nonempty) :
    ∀ K : Finset (Fin (m + 1)), K.card = k →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane → p ∈ (H : Set E) →
        ¬ ∀ i ∈ K, (B' ((Fin.snoc st nNext : Fin (m + 1) → ℕ) i) ∩ (H : Set E)).Nonempty := by
  classical
  intro K hK H hH hpH hpierce
  by_cases hlast : Fin.last m ∈ K
  · let K₀ : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K.erase (Fin.last m)
    have hK₀_card : K₀.card = k - 1 := by
      rw [finset_card_filter_castSucc_erase_last K hlast, hK]
    let J : Finset ℕ := K₀.image st
    have hJ_card : J.card = k - 1 := by
      rw [Finset.card_image_of_injective K₀ hinj, hK₀_card]
    have hJ_sub : J ⊆ (Finset.univ : Finset (Fin m)).image st :=
      Finset.image_subset_image (Finset.subset_univ K₀)
    have hlast_p : (B' nNext ∩ (H : Set E)).Nonempty := by
      simpa using hpierce (Fin.last m) hlast
    have hJ_p : ∀ j ∈ J, (B' j ∩ (H : Set E)).Nonempty := fun j hj ↦ by
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hj
      have hi₀_K : i₀.castSucc ∈ K :=
        Finset.mem_of_mem_erase (Finset.mem_filter.mp hi₀).2
      simpa using hpierce i₀.castSucc hi₀_K
    exact hnew J hJ_sub hJ_card H hH hpH hlast_p hJ_p
  · let K₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ K
    have hK₀_card : K₀.card = k := by
      rw [finset_card_filter_castSucc_not_mem K hlast, hK]
    refine hpast K₀ hK₀_card H hH hpH fun i hi ↦ ?_
    have hiK : i.castSucc ∈ K := (Finset.mem_filter.mp hi).2
    simpa using hpierce i.castSucc hiK

private lemma seq_diag_of_tower_compat {α : Type*} (step_fn : ∀ m : ℕ, Fin m → α)
    (hcompat : ∀ m : ℕ, ∀ i : Fin m, step_fn (m + 1) i.castSucc = step_fn m i) :
    ∀ m₁ m₂ : ℕ, ∀ (hle : m₁ ≤ m₂) (i : Fin m₁),
      step_fn m₂ (Fin.castLE hle i) = step_fn m₁ i := by
  intro m₁ m₂ hle
  induction hle with
  | refl => intro i; rfl
  | @step k hle ih =>
    intro i
    exact (hcompat k (Fin.castLE hle i)).trans (ih i)

private lemma finset_avoid_from_tower {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B' : ℕ → Set E}
    (step_fn : ∀ m : ℕ, Fin m → ℕ)
    (hcompat : ∀ m : ℕ, ∀ i : Fin m, step_fn (m + 1) i.castSucc = step_fn m i)
    {k : ℕ}
    (havoid : ∀ m : ℕ, ∀ K : Finset (Fin m), K.card = k →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
        ¬ ∀ i ∈ K, (B' (step_fn m i) ∩ (H : Set E)).Nonempty) :
    ∀ I : Finset ℕ, I.card = k →
      ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
        ¬ ∀ n ∈ I, (B' (step_fn (n + 1) ⟨n, Nat.lt_succ_self n⟩) ∩ (H : Set E)).Nonempty := by
  classical
  intro I hI H hH hpierce
  let M : ℕ := I.sup id + 1
  have hlt_M : ∀ n ∈ I, n < M := fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let K : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 ∈ I
  have hK_card : K.card = k := (finset_card_filter_val I hlt_M).trans hI
  refine havoid M K hK_card H hH fun i hi ↦ ?_
  have hiI : i.1 ∈ I := (Finset.mem_filter.mp hi).2
  have hcompat_i : step_fn M i = step_fn (i.1 + 1) ⟨i.1, Nat.lt_succ_self i.1⟩ := by
    have h1 : i.1 + 1 ≤ M := i.2
    have hcast : Fin.castLE h1 ⟨i.1, Nat.lt_succ_self i.1⟩ = i := Fin.ext rfl
    rw [← hcast]
    exact seq_diag_of_tower_compat step_fn hcompat (i.1 + 1) M h1 ⟨i.1, Nat.lt_succ_self i.1⟩
  rw [hcompat_i]
  exact hpierce i.1 hiI

/-- Diagonal tower extraction: given a step condition showing that for every finite index set `I`,
all sufficiently large indices `n` avoid forming a hyperplane-pierced `(d + 1)`-tuple with any
`d`-element subset `J ⊆ I`, extracts a strictly increasing subsequence `f` such that
`fun k ↦ B' (f k)` is `(d - 1)`-independent. -/
theorem isKIndependentSeq_tail_extend {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (hd_fr : Module.finrank ℝ E = d)
    (h1d : 1 ≤ d) {B' : ℕ → Set E}
    (hstep : ∀ (I : Finset ℕ), ∃ N : ℕ, ∀ n ≥ N,
      ∀ J ⊆ I, J.card = d → ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
        (B' n ∩ (H : Set E)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set E)).Nonempty) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ IsKIndependentSeq (d - 1) (fun k ↦ B' (f k)) := by
  classical
  let StepState (m : ℕ) :=
    {st : Fin m → ℕ //
      (∀ i j : Fin m, i < j → st i < st j) ∧
      ∀ K : Finset (Fin m), K.card = d + 1 →
        ∀ H : AffineSubspace ℝ E, H.IsAffineHyperplane →
          ¬ ∀ i ∈ K, (B' (st i) ∩ (H : Set E)).Nonempty}
  let step : ∀ m : ℕ, StepState m → StepState (m + 1) := fun m st ↦
    let I : Finset ℕ := (Finset.univ : Finset (Fin m)).image st.1
    let nNext : ℕ := max (I.sup id + 1) (hstep I).choose
    ⟨Fin.snoc st.1 nNext,
      strictMono_snoc_of_strictMono st.2.1 fun i' ↦ by
        have hle : st.1 i' ≤ I.sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem st.1 (Finset.mem_univ i'))
        omega,
      snoc_step_extend_avoid st.1 (injective_of_strictMono_fin st.2.1) st.2.2
        ((hstep I).choose_spec nNext (le_max_right _ _))⟩
  let init : StepState 0 :=
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i,
      fun K hK ↦ False.elim (fin_pred_card_lt_absurd (by omega) K hK)⟩
  let tower : ∀ m : ℕ, StepState m := Nat.rec init step
  have hcompat : ∀ m : ℕ, ∀ i : Fin m, (tower (m + 1)).1 i.castSucc = (tower m).1 i :=
    fun m i ↦ by
      have hst : (tower (m + 1)).1 =
          Fin.snoc (tower m).1
            (max (((Finset.univ : Finset (Fin m)).image (tower m).1).sup id + 1)
              (hstep ((Finset.univ : Finset (Fin m)).image (tower m).1)).choose) := rfl
      rw [hst]
      exact Fin.snoc_castSucc _ _ i
  let f : ℕ → ℕ := fun k ↦ (tower (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  refine ⟨f, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hc := hcompat (k + 1) ⟨k, Nat.lt_succ_self k⟩
    change (tower (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ <
      (tower (k + 2)).1 ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    rw [← hc]
    exact (tower (k + 2)).2.1 _ _ (Nat.lt_succ_self k)
  · have hd_fr_pos : 0 < Module.finrank ℝ E := hd_fr.symm ▸ h1d
    rw [← hd_fr, isKIndependentSeq_iff_hyperplane hd_fr_pos, hd_fr]
    exact finset_avoid_from_tower (fun m ↦ (tower m).1) hcompat (fun m ↦ (tower m).2.2)

/-- Diagonal tower extraction with apex avoidance: simultaneously maintains that no hyperplane
through `p` pierces `d` terms of the extracted subsequence `fun k ↦ B' (f k)` and that
`fun k ↦ B' (f k)` is `(d - 1)`-independent. -/
theorem isKIndependentSeq_tail_extend_with_apex {d : ℕ} (hd : 0 < d)
    (p : EuclideanSpace ℝ (Fin d)) {B' : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hstep_p : ∀ (I : Finset ℕ), ∃ N : ℕ, ∀ n ≥ N,
      ∀ J ⊆ I, J.card = d - 1 → ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        H.IsAffineHyperplane → p ∈ (H : Set _) →
        (B' n ∩ (H : Set _)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty)
    (hstep_h : ∀ (I : Finset ℕ),
      (∀ J ⊆ I, J.card = d → ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        H.IsAffineHyperplane → p ∈ (H : Set _) → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty) →
      ∃ N : ℕ, ∀ n ≥ N,
        ∀ J ⊆ I, J.card = d → ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          H.IsAffineHyperplane →
          (B' n ∩ (H : Set _)).Nonempty → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ I : Finset ℕ, I.card = d →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          p ∈ (H : Set _) → ¬ ∀ i ∈ I, (B' (f i) ∩ (H : Set _)).Nonempty) ∧
      IsKIndependentSeq (d - 1) (fun k ↦ B' (f k)) := by
  classical
  have hd_fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let StepState (m : ℕ) :=
    {st : Fin m → ℕ //
      (∀ i j : Fin m, i < j → st i < st j) ∧
      (∀ K : Finset (Fin m), K.card = d →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          p ∈ (H : Set _) → ¬ ∀ i ∈ K, (B' (st i) ∩ (H : Set _)).Nonempty) ∧
      (∀ K : Finset (Fin m), K.card = d + 1 →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          ¬ ∀ i ∈ K, (B' (st i) ∩ (H : Set _)).Nonempty)}
  let step : ∀ m : ℕ, StepState m → StepState (m + 1) := fun m st ↦
    let I : Finset ℕ := (Finset.univ : Finset (Fin m)).image st.1
    let hinj : Function.Injective st.1 := injective_of_strictMono_fin st.2.1
    let hI_apex : ∀ J ⊆ I, J.card = d →
        ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
          p ∈ (H : Set _) → ¬ ∀ j ∈ J, (B' j ∩ (H : Set _)).Nonempty :=
      fun J hJI hJc H hH hpH hpierceJ ↦ by
        let K : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ st.1 i ∈ J
        have hK_img : K.image st.1 = J := by
          ext j
          simp only [Finset.mem_image, K, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hj
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hJI hj)
            exact ⟨i, hi.symm ▸ hj, hi⟩
        have hK_card : K.card = d := by
          rw [← Finset.card_image_of_injective K hinj, hK_img, hJc]
        exact st.2.2.1 K hK_card H hH hpH fun i hi ↦ hpierceJ (st.1 i) (Finset.mem_filter.mp hi).2
    let N₁ : ℕ := (hstep_p I).choose
    let N₂ : ℕ := (hstep_h I hI_apex).choose
    let nNext : ℕ := max (I.sup id + 1) (max N₁ N₂)
    ⟨Fin.snoc st.1 nNext,
      strictMono_snoc_of_strictMono st.2.1 fun i' ↦ by
        have hle : st.1 i' ≤ I.sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem st.1 (Finset.mem_univ i'))
        omega,
      snoc_step_extend_avoid_with_point p st.1 hinj st.2.2.1
        ((hstep_p I).choose_spec nNext (le_trans (le_max_left N₁ N₂) (le_max_right _ _))),
      snoc_step_extend_avoid st.1 hinj st.2.2.2
        ((hstep_h I hI_apex).choose_spec nNext
          (le_trans (le_max_right N₁ N₂) (le_max_right _ _)))⟩
  let init : StepState 0 :=
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i,
      fun K hK ↦ False.elim (fin_pred_card_lt_absurd hd K hK),
      fun K hK ↦ False.elim (fin_pred_card_lt_absurd (by omega) K hK)⟩
  let tower : ∀ m : ℕ, StepState m := Nat.rec init step
  have hcompat : ∀ m : ℕ, ∀ i : Fin m, (tower (m + 1)).1 i.castSucc = (tower m).1 i :=
    fun m i ↦ by
      have hst : (tower (m + 1)).1 =
          Fin.snoc (tower m).1 _ := rfl
      rw [hst]
      exact Fin.snoc_castSucc _ _ i
  let f : ℕ → ℕ := fun k ↦ (tower (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hc := hcompat (k + 1) ⟨k, Nat.lt_succ_self k⟩
    change (tower (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ <
      (tower (k + 2)).1 ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    rw [← hc]
    exact (tower (k + 2)).2.1 _ _ (Nat.lt_succ_self k)
  · intro I hI H hH hpH hpierce
    let M : ℕ := I.sup id + 1
    have hlt_M : ∀ k ∈ I, k < M := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    let K : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 ∈ I
    have hK_card : K.card = d := (finset_card_filter_val I hlt_M).trans hI
    refine (tower M).2.2.1 K hK_card H hH hpH fun i hi ↦ ?_
    have hiI : i.1 ∈ I := (Finset.mem_filter.mp hi).2
    have hcompat_i : (tower M).1 i = f i.1 := by
      have h1 : i.1 + 1 ≤ M := i.2
      have hcast : Fin.castLE h1 ⟨i.1, Nat.lt_succ_self i.1⟩ = i := Fin.ext rfl
      rw [← hcast]
      exact seq_diag_of_tower_compat (fun m ↦ (tower m).1) hcompat (i.1 + 1) M h1
        ⟨i.1, Nat.lt_succ_self i.1⟩
    rw [hcompat_i]
    exact hpierce i.1 hiI
  · have hd_fr_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hd_fr.symm ▸ hd
    have hind : IsKIndependentSeq (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
        (fun k ↦ B' (f k)) :=
      (isKIndependentSeq_iff_hyperplane hd_fr_pos).mpr fun I hI H hH ↦
        finset_avoid_from_tower (fun m ↦ (tower m).1) hcompat (fun m ↦ (tower m).2.2.2)
          I (hI.trans (congrArg (· + 1) hd_fr)) H hH
    rwa [hd_fr] at hind

end TowerExtension

end Papers.arxiv_2402_10012
