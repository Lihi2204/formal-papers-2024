module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "More Heffter
   Spaces via finite fields", arXiv:2408.12412, https://arxiv.org/abs/2408.12412. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Buratti and Anita Pasotti,
"More Heffter Spaces via finite fields", arXiv:2408.12412 (v1),
https://arxiv.org/abs/2408.12412. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_12412/README.md.
-/

public import Papers.arxiv_2408_12412.CyclotomicHalfSets
public import Papers.arxiv_2408_12412.CharacterBound
public import Papers.arxiv_2408_12412.CycleSystems

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# Asymptotic Existence of Simple Heffter Spaces and Mutually Orthogonal Cycle Systems

Main existence theorems from Section 1, Section 3, and Section 4 (`\section{Connections with
orthogonal cycle systems}`) of
Marco Buratti and Anita Pasotti, *More Heffter Spaces via finite fields* (`arXiv:2408.12412v1`),
proved under standard Lean axioms.

## Main declarations

- **Inductive row extension and prime-power threshold**:
  `neg_add_notMem_cyclotomicClass_sub_one`, `exists_simpleHeffterDiffMatrix_of_paperQ_lt`,
  `exists_simple_heffterSpace_field_of_paperQ_lt`, `exists_simple_heffterSpace_of_paperQ_lt`,
  `exists_simple_heffterSpace_zmod_of_paperQ_lt`.
- **Polynomial threshold and `r = 1` coset-sign construction**:
  `exists_simple_heffterSpace_one_of_two_mul_pow_four_lt`,
  `exists_simple_heffterSpace_field_of_eight_mul_lt`,
  `exists_simple_heffterSpace_of_eight_mul_lt`.
- **Infinitely many Heffter space orders**:
  `infinite_heffterSpace_orders`, `infinite_nonempty_heffterSpace`.
- **Mutually orthogonal cycle systems of prime-power order**:
  `existsMutuallyOrthogonalCycleSystems_of_primePow_div_four`,
  `existsMutuallyOrthogonalCycleSystems_of_primePow`, `counterexample_line610_q331`.

## Source correspondence and errata

- Lines 156–158, 508–578, and 604–613 of
  `main.tex` (`arXiv:2408.12412v1`).
- On line 536, `x + s ∈ C^{2k}_{k-1}` yields `-x - s ∉ C^{2k}_{k-1}`
  (`neg_add_notMem_cyclotomicClass_sub_one`); the shifted coset is `x + s ∈ C^{2k}_{2k-1}`.
- On line 610, `8 * k ^ 4 * ⌊n / k ^ 3⌋ < q` fails at `(q, k, n) = (331, 3, 55)`
  (`counterexample_line610_q331`); `n / (4 * k ^ 3)` holds unconditionally and `n / k ^ 3` holds
  whenever `n < 2 * k ^ 3 ∨ 33 * k ^ 3 ≤ n`.
-/

public section

namespace Papers.arxiv_2408_12412

open HalfSet IncidenceConfig

/-! ### 1. Inductive Row Extension and Existence under `paperQ k r < |F|` -/

section InductiveRowExtension

/-- When `g` generates `Fˣ`, `3 ≤ k`, and `Fintype.card F ≡ 2 * k + 1 [MOD 4 * k]`, any `x, s : F`
with `x + s ∈ cyclotomicClass g (2 * k) (k - 1)` satisfy
`-x - s ∉ cyclotomicClass g (2 * k) (k - 1)`. -/
theorem neg_add_notMem_cyclotomicClass_sub_one {F : Type*} [Field F] [Fintype F]
    {g : Fˣ} (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) {k : ℕ} (hk : 3 ≤ k)
    (hq : Fintype.card F ≡ 2 * k + 1 [MOD 4 * k]) {x s : F}
    (hxs : x + s ∈ cyclotomicClass g (2 * k) (k - 1)) :
    -x - s ∉ cyclotomicClass g (2 * k) (k - 1) := by
  intro hneg
  have hneg' : -(x + s) ∈ cyclotomicClass g (2 * k) (k - 1) := by
    simpa only [neg_add_rev, add_comm, sub_eq_add_neg] using hneg
  have hshift : x + s ∈ cyclotomicClass g (2 * k) ((k - 1) + k) :=
    (neg_mem_cyclotomicClass_iff hg (by omega) hq).mp hneg'
  have hdvd : 2 * k ∣ Fintype.card F - 1 := two_mul_dvd_card_sub_one_of_modEq (by omega) hq
  exact Finset.disjoint_left.mp (cyclotomicClass_disjoint hg hdvd
    (by omega : k - 1 < (k - 1) + k) (by omega : (k - 1) + k < 2 * k)) hxs hshift

private lemma mem_cyclotomicClass_iff_exists_pow {F : Type*} [Field F] [Fintype F]
    (g : Fˣ) (m a : ℕ) (x : F) :
    x ∈ cyclotomicClass g m a ↔ ∃ w : Fˣ, ((g ^ a * w ^ m : Fˣ) : F) = x := by
  rw [mem_cyclotomicClass_iff]
  exact ⟨fun ⟨u, hu, hx⟩ ↦ let ⟨w, hw⟩ := mem_cyclotomicSubgroup_iff.mp hu; ⟨w, hw ▸ hx⟩,
    fun ⟨w, hx⟩ ↦ ⟨w ^ m, mem_cyclotomicSubgroup_iff.mpr ⟨w, rfl⟩, hx⟩⟩

private lemma exists_mem_notMem_of_card_lt {α : Type*} {S T : Finset α}
    (hlt : T.card < S.card) : ∃ x ∈ S, x ∉ T := by
  by_contra! hsub; exact absurd (Finset.card_le_card hsub) hlt.not_ge

private lemma sum_Icc_castSucc_eq {F : Type*} [AddCommMonoid F] {m : ℕ}
    (b₀ : Fin m → F) (y : F) (i₀ j₀ : Fin m) :
    ∑ t ∈ Finset.Icc i₀.castSucc j₀.castSucc, Fin.lastCases y b₀ t =
      ∑ t ∈ Finset.Icc i₀ j₀, b₀ t := by
  have hmap : Finset.Icc i₀.castSucc j₀.castSucc = (Finset.Icc i₀ j₀).map Fin.castSuccEmb := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨hi, hj⟩ ↦ ⟨⟨t.1, lt_of_le_of_lt hj j₀.2⟩, ⟨hi, hj⟩, Fin.ext rfl⟩,
      fun ⟨_, h, hu⟩ ↦ hu ▸ h⟩
  rw [hmap, Finset.sum_map]; exact Finset.sum_congr rfl fun t _ ↦ Fin.lastCases_castSucc t

private lemma sum_Icc_castSucc_last_eq {F : Type*} [AddCommMonoid F] {m : ℕ}
    (b₀ : Fin m → F) (y : F) (i₀ : Fin m) :
    ∑ t ∈ Finset.Icc i₀.castSucc (Fin.last m), Fin.lastCases y b₀ t =
      y + ∑ t ∈ Finset.Ici i₀, b₀ t := by
  classical
  have hmap : Finset.Icc i₀.castSucc (Fin.last m) =
      insert (Fin.last m) ((Finset.Ici i₀).map Fin.castSuccEmb) := by
    ext t; simp only [Finset.mem_Icc, Fin.le_last, and_true, Finset.mem_insert, Finset.mem_map,
      Finset.mem_Ici, Fin.castSuccEmb_apply]
    exact ⟨fun hi ↦ (eq_or_lt_of_le (Fin.le_last t)).elim Or.inl
        fun hlt ↦ Or.inr ⟨⟨t.1, hlt⟩, hi, Fin.ext rfl⟩,
      fun h ↦ h.elim (fun h ↦ h ▸ (Fin.castSucc_lt_last i₀).le)
        fun ⟨_, hu, h⟩ ↦ h ▸ Fin.castSucc_le_castSucc_iff.mpr hu⟩
  have hnotMem : Fin.last m ∉ (Finset.Ici i₀).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun u _ heq ↦ (Fin.castSucc_lt_last u).ne heq
  rw [hmap, Finset.sum_insert hnotMem, Fin.lastCases_last, Finset.sum_map]
  exact congrArg (y + ·) (Finset.sum_congr rfl fun t _ ↦ Fin.lastCases_castSucc t)

private lemma exists_prefix_tuple_aux {F : Type*} [Field F] [Fintype F]
    {g : Fˣ} {k r' : ℕ} (hk : 3 ≤ k) (hdvd : 2 * k ∣ Fintype.card F - 1)
    (A : Matrix (Fin r') (Fin k) F)
    (hcard_gt : (r' + 1) * (k - 3) < (Fintype.card F - 1) / (2 * k)) :
    ∀ m : ℕ, (hm : m ≤ k - 2) → ∃ b : Fin m → F,
      (∀ j : Fin m, b j ∈ cyclotomicClass g (2 * k) j.1) ∧
      (∀ (h : Fin r') (i j : Fin m), i < j →
        b j ≠ b i * (A h ⟨j.1, by omega⟩ / A h ⟨i.1, by omega⟩)) ∧
      (∀ i j : Fin m, i ≤ j → ∑ t ∈ Finset.Icc i j, b t ≠ 0)
  | 0, _ => ⟨Fin.elim0, fun j ↦ j.elim0, fun _ i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, hm1 => by
    classical
    obtain ⟨b₀, hb_mem, hb_ratio, hb_sum⟩ := exists_prefix_tuple_aux hk hdvd A hcard_gt m (by omega)
    let Y : Finset F := (Finset.univ : Finset (Fin r' × Fin m)).image fun p ↦
      b₀ p.2 * (A p.1 ⟨m, by omega⟩ / A p.1 ⟨p.2.1, by omega⟩)
    let Y' : Finset F := (Finset.univ : Finset (Fin m)).image fun i ↦ - ∑ t ∈ Finset.Ici i, b₀ t
    have hunion_lt : (Y ∪ Y').card < (cyclotomicClass g (2 * k) m).card := by
      rw [card_cyclotomicClass g (by omega : 0 < 2 * k) hdvd m]
      have hY : Y.card ≤ r' * m := Finset.card_image_le.trans (by simp [Fintype.card_prod])
      have hY' : Y'.card ≤ m := Finset.card_image_le.trans (by simp)
      have hmul : (r' + 1) * m ≤ (r' + 1) * (k - 3) := Nat.mul_le_mul_left _ (by omega)
      have hU := (Finset.card_union_le Y Y').trans (Nat.add_le_add hY hY')
      have hrm : r' * m + m = (r' + 1) * m := by ring
      omega
    obtain ⟨y, hy_mem, hy_notMem⟩ := exists_mem_notMem_of_card_lt hunion_lt
    let b : Fin (m + 1) → F := Fin.lastCases y b₀
    refine ⟨b, Fin.lastCases (by simpa [b] using hy_mem) (by simpa [b] using hb_mem), ?_, ?_⟩
    · intro h i j; induction j using Fin.lastCases with
      | last => induction i using Fin.lastCases with
        | last => exact fun hij ↦ absurd hij (lt_irrefl _)
        | cast i₀ =>
          intro _ heq
          simp only [b, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last,
            Fin.val_castSucc] at heq
          exact hy_notMem (Finset.mem_union_left Y'
            (Finset.mem_image.mpr ⟨(h, i₀), Finset.mem_univ _, heq.symm⟩))
      | cast j₀ => induction i using Fin.lastCases with
        | last => exact fun hij ↦ absurd hij (not_lt_of_gt (Fin.castSucc_lt_last j₀))
        | cast i₀ =>
          intro hij; dsimp only [b]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          exact hb_ratio h i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i j; induction j using Fin.lastCases with
      | last => induction i using Fin.lastCases with
        | last =>
          intro _; rw [Finset.Icc_self, Finset.sum_singleton]
          simpa only [b, Fin.lastCases_last] using ne_zero_of_mem_cyclotomicClass hy_mem
        | cast i₀ =>
          intro _ hsum; rw [show b = Fin.lastCases y b₀ from rfl, sum_Icc_castSucc_last_eq] at hsum
          exact hy_notMem (Finset.mem_union_right Y
            (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left hsum).symm⟩))
      | cast j₀ => induction i using Fin.lastCases with
        | last => exact fun hij ↦ absurd hij (not_le_of_gt (Fin.castSucc_lt_last j₀))
        | cast i₀ =>
          intro hij; rw [show b = Fin.lastCases y b₀ from rfl, sum_Icc_castSucc_eq]
          exact hb_sum i₀ j₀ (Fin.castSucc_le_castSucc_iff.mp hij)

private def extRow {F : Type*} [AddCommGroup F] {k : ℕ} (b : Fin (k - 2) → F)
    (s x : F) (i : Fin k) : F :=
  if hi : i.1 < k - 2 then b ⟨i.1, hi⟩ else if i.1 = k - 2 then x else -x - s

private lemma sum_Iic_extRow_eq_sub {F : Type*} [AddCommGroup F] {k : ℕ} (hk : 3 ≤ k)
    (b : Fin (k - 2) → F) (s x : F) (j : Fin k) :
    ∑ i ∈ Finset.Iic j, extRow b s x i =
      if hj : j.1 < k - 2 then ∑ t ∈ Finset.Iic (⟨j.1, hj⟩ : Fin (k - 2)), b t
      else if j.1 = k - 2 then x + ∑ t : Fin (k - 2), b t
      else (∑ t : Fin (k - 2), b t) - s := by
  classical
  have hpre (m : ℕ) (hm : m < k - 2) :
      ∑ i ∈ Finset.Iic (⟨m, by omega⟩ : Fin k), extRow b s x i =
        ∑ t ∈ Finset.Iic (⟨m, hm⟩ : Fin (k - 2)), b t := by
    let emb : Fin (k - 2) ↪ Fin k := ⟨fun t ↦ ⟨t.1, by omega⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : Finset.Iic (⟨m, by omega⟩ : Fin k) =
        (Finset.Iic (⟨m, hm⟩ : Fin (k - 2))).map emb := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_map, emb, Fin.le_iff_val_le_val]
      exact ⟨fun hi ↦ ⟨⟨i.1, by omega⟩, hi, Fin.ext rfl⟩, fun ⟨_, ht, hti⟩ ↦ hti ▸ ht⟩
    rw [hmap, Finset.sum_map]
    exact Finset.sum_congr rfl fun t _ ↦ by
      change extRow b s x ⟨t.1, by omega⟩ = b t; simp only [extRow, t.2, ↓reduceDIte]
  split_ifs with hj hj2
  · simpa only [Fin.eta] using hpre j.1 hj
  all_goals
    let idx₂ : Fin k := ⟨k - 2, by omega⟩
    have h₂ : ∑ i ∈ Finset.Iic idx₂, extRow b s x i = x + ∑ t : Fin (k - 2), b t := by
      have hIic : Finset.Iic idx₂ = insert idx₂ (Finset.Iic ⟨k - 3, by omega⟩) := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
          idx₂]; omega
      have hnot : idx₂ ∉ Finset.Iic (⟨k - 3, by omega⟩ : Fin k) := by
        simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, idx₂]; omega
      rw [hIic, Finset.sum_insert hnot, hpre (k - 3) (by omega),
        show extRow b s x idx₂ = x by simp only [extRow, idx₂, lt_irrefl, ↓reduceDIte, ↓reduceIte],
        show Finset.Iic (⟨k - 3, by omega⟩ : Fin (k - 2)) = Finset.univ from
          Finset.eq_univ_iff_forall.mpr fun t ↦ Finset.mem_Iic.mpr
            (Fin.le_iff_val_le_val.mpr (by dsimp; have := t.2; omega))]
  · rw [show j = idx₂ from Fin.ext hj2, h₂]
  · have hj1 : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
    have hIic : Finset.Iic (⟨k - 1, by omega⟩ : Fin k) =
        insert ⟨k - 1, by omega⟩ (Finset.Iic idx₂) := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
        idx₂]; have := i.2; omega
    have hnot : (⟨k - 1, by omega⟩ : Fin k) ∉ Finset.Iic idx₂ := by
      simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, idx₂]; omega
    rw [hj1, hIic, Finset.sum_insert hnot, h₂, show extRow b s x ⟨k - 1, by omega⟩ = -x - s by
      simp only [extRow, show ¬ (k - 1 < k - 2) by omega, show k - 1 ≠ k - 2 by omega,
        ↓reduceDIte, ↓reduceIte]]; abel

private lemma injective_partialSums_extRow {F : Type*} [AddCommGroup F] {k : ℕ} (hk : 3 ≤ k)
    {b : Fin (k - 2) → F} (hb_sum : ∀ i j : Fin (k - 2), i ≤ j → ∑ t ∈ Finset.Icc i j, b t ≠ 0)
    {x : F} (hx0 : x ≠ 0) (hxs0 : x + ∑ t : Fin (k - 2), b t ≠ 0)
    (hZ₄ : ∀ i : Fin (k - 2), x ≠ - ∑ j ∈ Finset.Ici i, b j) :
    Function.Injective fun j : Fin k ↦
      ∑ i ∈ Finset.Iic j, extRow b (∑ t : Fin (k - 2), b t) x i := by
  classical
  set s := ∑ t : Fin (k - 2), b t
  suffices hlt_ne : ∀ ⦃j₁ j₂ : Fin k⦄, j₁ < j₂ →
      ∑ i ∈ Finset.Iic j₁, extRow b s x i ≠ ∑ i ∈ Finset.Iic j₂, extRow b s x i from
    fun j₁ j₂ heq ↦ by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim (hlt_ne · heq) (hlt_ne · heq.symm)
  intro j₁ j₂ hj; have hj₁_lt_j₂ : j₁.1 < j₂.1 := hj
  rw [sum_Iic_extRow_eq_sub hk, sum_Iic_extRow_eq_sub hk]
  split_ifs with hj₁_pre hj₂_pre hj₂_eq2 hj₂_pre' hj₂_eq2' hj₁_eq2 hj₂_pre'' hj₂_eq2''
  · have hdisj : Disjoint (Finset.Iic (⟨j₁.1, hj₁_pre⟩ : Fin (k - 2)))
        (Finset.Icc ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1, hj₂_pre⟩) :=
      Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
        simp only [Finset.mem_Iic, Finset.mem_Icc, Fin.le_iff_val_le_val] at ht₁ ht₂; omega
    have hunion : Finset.Iic (⟨j₂.1, hj₂_pre⟩ : Fin (k - 2)) =
        Finset.Iic ⟨j₁.1, hj₁_pre⟩ ∪ Finset.Icc ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1, hj₂_pre⟩ := by
      ext t; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Icc, Fin.le_iff_val_le_val]
      omega
    rw [hunion, Finset.sum_union hdisj]; intro heq
    exact hb_sum ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1, hj₂_pre⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      (add_left_cancel (heq.symm.trans (add_zero _).symm))
  · by_cases hu_last : j₁.1 = k - 3
    · rw [show Finset.Iic (⟨j₁.1, hj₁_pre⟩ : Fin (k - 2)) = Finset.univ from
        Finset.eq_univ_iff_forall.mpr fun t ↦ Finset.mem_Iic.mpr
          (Fin.le_iff_val_le_val.mpr (by dsimp; have := t.2; omega))]
      exact fun heq ↦ hx0 (add_right_cancel ((zero_add _).trans heq)).symm
    · have hdisj : Disjoint (Finset.Iic (⟨j₁.1, hj₁_pre⟩ : Fin (k - 2)))
          (Finset.Ici ⟨j₁.1 + 1, by omega⟩) := Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
        simp only [Finset.mem_Iic, Finset.mem_Ici, Fin.le_iff_val_le_val] at ht₁ ht₂; omega
      have hunion : (Finset.univ : Finset (Fin (k - 2))) =
          Finset.Iic ⟨j₁.1, hj₁_pre⟩ ∪ Finset.Ici ⟨j₁.1 + 1, by omega⟩ := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ici,
          Fin.le_iff_val_le_val, true_iff]; omega
      intro heq; rw [hunion, Finset.sum_union hdisj] at heq
      have hx_sum : x + ∑ t ∈ Finset.Ici ⟨j₁.1 + 1, by omega⟩, b t = 0 := by
        apply add_left_cancel (a := ∑ t ∈ Finset.Iic ⟨j₁.1, hj₁_pre⟩, b t)
        rw [add_zero]; convert heq.symm using 1; abel
      exact hZ₄ ⟨j₁.1 + 1, by omega⟩ (eq_neg_of_add_eq_zero_left hx_sum)
  · rw [sub_self, show Finset.Iic (⟨j₁.1, hj₁_pre⟩ : Fin (k - 2)) =
        Finset.Icc ⟨0, by omega⟩ ⟨j₁.1, hj₁_pre⟩ from by
      ext t; simp only [Finset.mem_Iic, Finset.mem_Icc, Fin.le_iff_val_le_val, Nat.zero_le,
        true_and]]
    exact hb_sum ⟨0, by omega⟩ ⟨j₁.1, hj₁_pre⟩ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  all_goals first | omega | (rw [sub_self]; exact hxs0)

/-- For any finite field `F` of cardinality `|F| ≡ 2 * k + 1 [MOD 4 * k]` with `3 ≤ k`, cyclic
generator `g` of `Fˣ`, and `paperQ k r < |F|`, there exists a simple `(V, k, r)` Heffter difference
matrix on the standard cyclotomic half-set `V = standardCyclotomicHalfSet g k`. -/
theorem exists_simpleHeffterDiffMatrix_of_paperQ_lt {F : Type*} [Field F] [Fintype F]
    {g : Fˣ} (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) {k : ℕ} (hk : 3 ≤ k)
    (r : ℕ) (hq_mod : Fintype.card F ≡ 2 * k + 1 [MOD 4 * k])
    (hq_gt : paperQ k r < (Fintype.card F : ℝ)) :
    ∃ B : Matrix (Fin r) (Fin k) F, IsSimpleHeffterDiffMatrix g k r (fun _ ↦ false) B := by
  induction r with
  | zero => exact ⟨0, isSimpleHeffterDiffMatrix_zero_rows g k (fun _ ↦ false) 0⟩
  | succ r' ih =>
    classical
    obtain ⟨A, hA⟩ := ih (lt_of_le_of_lt (paperQ_mono_right (by omega) (Nat.le_succ r')) hq_gt)
    have hdvd : 2 * k ∣ Fintype.card F - 1 := two_mul_dvd_card_sub_one_of_modEq (by omega) hq_mod
    obtain ⟨b, hb_mem, hb_ratio, hb_sum⟩ :=
      exists_prefix_tuple_aux hk hdvd A (mul_sub_three_lt_div_of_paperQ_lt hk hq_gt) (k - 2) le_rfl
    set s : F := ∑ j : Fin (k - 2), b j
    have hs : s ≠ 0 := by
      dsimp only [s]
      rw [show (Finset.univ : Finset (Fin (k - 2))) = Finset.Icc ⟨0, by omega⟩ ⟨k - 3, by omega⟩
          from (Finset.eq_univ_iff_forall.mpr fun t ↦
            Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (Nat.zero_le _),
              Fin.le_iff_val_le_val.mpr (by dsimp; have := t.2; omega)⟩).symm]
      exact hb_sum ⟨0, by omega⟩ ⟨k - 3, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    let idx₂ : Fin k := ⟨k - 2, by omega⟩; let idx₁ : Fin k := ⟨k - 1, by omega⟩
    let X : Finset F := (cyclotomicClass g (2 * k) (k - 2)).filter fun x ↦
      x + s ∈ cyclotomicClass g (2 * k) (2 * k - 1)
    have hX_gt : paperN k (r' + 1) < (X.card : ℤ) :=
      card_filter_shift_mem_gt_paperN (g := g) (by omega) hdvd (r' + 1)
        (mem_cyclotomicClass_iff_exists_pow g (2 * k) (k - 2))
        (mem_cyclotomicClass_iff_exists_pow g (2 * k) (2 * k - 1)) hs hq_gt
    let Z₁ : Finset F := (Finset.univ : Finset (Fin r' × Fin (k - 2))).image fun p ↦
      b p.2 * (A p.1 idx₂ / A p.1 ⟨p.2.1, by omega⟩)
    let Z₂ : Finset F := (Finset.univ : Finset (Fin r' × Fin (k - 2))).image fun p ↦
      -s - b p.2 * (A p.1 idx₁ / A p.1 ⟨p.2.1, by omega⟩)
    let Z₃ : Finset F := (Finset.univ : Finset (Fin r')).image fun h ↦
      -s * (A h idx₂ / (A h idx₂ + A h idx₁))
    let Z₄ : Finset F := (Finset.univ : Finset (Fin (k - 2))).image fun i ↦
      - ∑ j ∈ Finset.Ici i, b j
    let Z : Finset F := Z₁ ∪ Z₂ ∪ Z₃ ∪ Z₄
    have hZ_le_N : (Z.card : ℤ) ≤ paperN k (r' + 1) := by
      have h1 : Z₁.card ≤ r' * (k - 2) := Finset.card_image_le.trans (by simp [Fintype.card_prod])
      have h2 : Z₂.card ≤ r' * (k - 2) := Finset.card_image_le.trans (by simp [Fintype.card_prod])
      have h3 : Z₃.card ≤ r' := Finset.card_image_le.trans (by simp)
      have h4 : Z₄.card ≤ k - 2 := Finset.card_image_le.trans (by simp)
      have hU : Z.card ≤ 2 * r' * (k - 2) + r' + (k - 2) := by
        have := (Finset.card_union_le _ Z₄).trans (Nat.add_le_add ((Finset.card_union_le _ Z₃).trans
          (Nat.add_le_add ((Finset.card_union_le Z₁ Z₂).trans (Nat.add_le_add h1 h2)) h3)) h4)
        linarith
      simpa only [Nat.add_sub_cancel] using (Int.ofNat_le.mpr hU).trans
        (le_of_eq (paperN_nat_sum_eq (k := k) (r := r' + 1) (by omega) (by omega)))
    obtain ⟨x, hxX, hx_notZ⟩ :=
      exists_mem_notMem_of_card_lt (Int.ofNat_lt.mp (lt_of_le_of_lt hZ_le_N hX_gt))
    have ⟨hx_mem, hxs_mem⟩ := Finset.mem_filter.mp hxX
    let row : Fin k → F := extRow b s x
    have hrow_mem : ∀ i : Fin k, row i ∈ cyclotomicHalfSetPart g k (fun _ ↦ false) i := by
      intro i; rw [cyclotomicHalfSetPart_false rfl]
      by_cases hi : i.1 < k - 2
      · simpa only [row, extRow, hi, ↓reduceDIte] using hb_mem ⟨i.1, hi⟩
      · by_cases hi2 : i.1 = k - 2
        · rw [show i = idx₂ from Fin.ext hi2]
          simpa only [row, extRow, idx₂, lt_irrefl, ↓reduceDIte, ↓reduceIte] using hx_mem
        · rw [show i = idx₁ from Fin.ext (by dsimp [idx₁]; have := i.2; omega)]
          simpa only [row, extRow, idx₁, show ¬ (k - 1 < k - 2) by omega, ↓reduceDIte,
            show k - 1 ≠ k - 2 by omega, ↓reduceIte, show -x - s = -(x + s) by ring,
            neg_mem_cyclotomicClass_iff hg (by omega) hq_mod, show k - 1 + k = 2 * k - 1 by omega]
            using hxs_mem
    let B : Matrix (Fin (r' + 1)) (Fin k) F :=
      Matrix.of fun h i ↦ Fin.lastCases (row i) (fun h₀ ↦ A h₀ i) h
    have hA_add_ne : ∀ h : Fin r', A h idx₂ + A h idx₁ ≠ 0 := fun h ↦
      (isHalfSet_cyclotomicHalfSet hg (by omega) hq_mod (fun _ ↦ false)).add_ne_zero_of_mem
        (hA.1.entry_mem_halfSet h idx₂) (hA.1.entry_mem_halfSet h idx₁)
    have eq_div {a c w y : F} (ha : a ≠ 0) (hmul : a * y = w * c) : y = w * (c / a) := by
      apply mul_left_cancel₀ ha
      rw [hmul, ← mul_assoc, mul_comm a w, mul_assoc, mul_div_cancel₀ _ ha]
    have hcross : ∀ (h : Fin r') {i j : Fin k}, i < j → A h i / A h j ≠ row i / row j := by
      intro h i j hij heq
      have hAi0 : A h i ≠ 0 := hA.1.entry_ne_zero h i
      have hmul : A h i * row j = row i * A h j := (div_eq_div_iff (hA.1.entry_ne_zero h j)
        (ne_zero_of_mem_cyclotomicHalfSetPart (hrow_mem j))).mp heq
      have hj_val : i.1 < j.1 := hij
      by_cases hj_pre : j.1 < k - 2
      · have hi_pre : i.1 < k - 2 := lt_trans hj_val hj_pre
        have hri : row i = b ⟨i.1, hi_pre⟩ := by simp only [row, extRow, hi_pre, ↓reduceDIte]
        have hrj : row j = b ⟨j.1, hj_pre⟩ := by simp only [row, extRow, hj_pre, ↓reduceDIte]
        rw [hri, hrj] at hmul
        exact hb_ratio h ⟨i.1, hi_pre⟩ ⟨j.1, hj_pre⟩ hj_val (eq_div hAi0 hmul)
      · by_cases hj_eq2 : j.1 = k - 2
        · have hj_fin : j = idx₂ := Fin.ext hj_eq2; have hi_pre : i.1 < k - 2 := by omega
          have hri : row i = b ⟨i.1, hi_pre⟩ := by simp only [row, extRow, hi_pre, ↓reduceDIte]
          have hrj : row j = x := by
            rw [hj_fin]; simp only [row, extRow, idx₂, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          rw [hri, hrj, hj_fin] at hmul
          exact hx_notZ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr
              ⟨(h, ⟨i.1, hi_pre⟩), Finset.mem_univ _, (eq_div hAi0 hmul).symm⟩))))
        · have hj_fin : j = idx₁ := Fin.ext (by dsimp [idx₁]; have := j.2; omega)
          have hrj : row j = -x - s := by
            rw [hj_fin]; simp only [row, extRow, idx₁, show ¬ (k - 1 < k - 2) by omega, ↓reduceDIte,
              show k - 1 ≠ k - 2 by omega, ↓reduceIte]
          by_cases hi_pre : i.1 < k - 2
          · have hri : row i = b ⟨i.1, hi_pre⟩ := by simp only [row, extRow, hi_pre, ↓reduceDIte]
            rw [hri, hrj, hj_fin] at hmul
            have hxeq : x = -s - b ⟨i.1, hi_pre⟩ * (A h idx₁ / A h i) := by
              linear_combination -(eq_div hAi0 hmul)
            exact hx_notZ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(h, ⟨i.1, hi_pre⟩), Finset.mem_univ _, hxeq.symm⟩))))
          · have hi_fin : i = idx₂ := Fin.ext (by dsimp [idx₂]; omega)
            have hri : row i = x := by
              rw [hi_fin]; simp only [row, extRow, idx₂, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            rw [hri, hrj, hi_fin, hj_fin] at hmul
            have hlin : x * (A h idx₂ + A h idx₁) = -s * A h idx₂ := by linear_combination -hmul
            have hxeq : x = -s * (A h idx₂ / (A h idx₂ + A h idx₁)) := by
              apply mul_right_cancel₀ (hA_add_ne h)
              rw [hlin, mul_assoc, div_mul_cancel₀ _ (hA_add_ne h)]
            exact hx_notZ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, hxeq.symm⟩)))
    refine ⟨B, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · refine Fin.lastCases ?_ fun h₀ ↦ ?_
      · simp only [B, Matrix.of_apply, Fin.lastCases_last]
        rw [show (Finset.univ : Finset (Fin k)) = Finset.Iic idx₁ from
          (Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_Iic.mpr
            (Fin.le_iff_val_le_val.mpr (by dsimp [idx₁]; have := i.2; omega))).symm,
          sum_Iic_extRow_eq_sub hk,
          dite_eq_right (show ¬ (k - 1 < k - 2) by omega),
          ite_eq_right (show k - 1 ≠ k - 2 by omega), sub_self]
      · simp only [B, Matrix.of_apply, Fin.lastCases_castSucc]; exact hA.1.row_sum_eq_zero h₀
    · refine Fin.lastCases (fun i ↦ ?_) (fun h₀ i ↦ ?_)
      · simp only [B, Matrix.of_apply, Fin.lastCases_last]; exact hrow_mem i
      · simp only [B, Matrix.of_apply, Fin.lastCases_castSucc]; exact hA.1.entry_mem_part h₀ i
    · intro i j hij h₁ h₂
      induction h₁ using Fin.lastCases with
      | last => induction h₂ using Fin.lastCases with
        | last => exact fun _ ↦ rfl
        | cast h₂₀ =>
          intro heq
          simp only [B, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc] at heq
          exact absurd heq.symm (hcross h₂₀ hij)
      | cast h₁₀ => induction h₂ using Fin.lastCases with
        | last =>
          intro heq
          simp only [B, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc] at heq
          exact absurd heq (hcross h₁₀ hij)
        | cast h₂₀ =>
          intro heq; simp only [B, Matrix.of_apply, Fin.lastCases_castSucc] at heq
          exact congrArg Fin.castSucc (hA.1.2.2 hij heq)
    · refine Fin.lastCases ?_ fun h₀ ↦ ?_
      · simp only [B, Matrix.of_apply, Fin.lastCases_last]
        exact injective_partialSums_extRow hk hb_sum (ne_zero_of_mem_cyclotomicClass hx_mem)
          (ne_zero_of_mem_cyclotomicClass hxs_mem) fun i hxi ↦ hx_notZ
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hxi.symm⟩))
      · simp only [B, Matrix.of_apply, Fin.lastCases_castSucc]; exact hA.2 h₀

/-- Over any finite field `F` with `3 ≤ k`, `Fintype.card F ≡ 2 * k + 1 [MOD 4 * k]`, and
`paperQ k r < Fintype.card F`, there exists a simple `((Fintype.card F - 1) / 2, k; r)` Heffter
space over `F` admitting a point-semiregular automorphism subgroup of order
`(Fintype.card F - 1) / (2 * k)` that fixes every parallel class. -/
theorem exists_simple_heffterSpace_field_of_paperQ_lt {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : 3 ≤ k) (r : ℕ) (hq_mod : Fintype.card F ≡ 2 * k + 1 [MOD 4 * k])
    (hq_gt : paperQ k r < (Fintype.card F : ℝ)) :
    ∃ (H : HeffterSpace F ((Fintype.card F - 1) / 2) k r)
      (K : Subgroup (Equiv.Perm ↥H.points)), H.IsSimple ∧
      K ≤ IncidenceConfig.resolvableAutSubgroup H.points H.resolution ∧
      Nat.card K = (Fintype.card F - 1) / (2 * k) ∧ IncidenceConfig.IsPointSemiregular K ∧
      ∀ σ ∈ K, ∀ C ∈ H.resolution, IncidenceConfig.permClass H.points σ C = C := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨B, hB⟩ := exists_simpleHeffterDiffMatrix_of_paperQ_lt hg hk r hq_mod hq_gt
  obtain ⟨H, K, -, hSimple, hK_le, -, hK_card, hK_semi, hK_fix⟩ :=
    exists_heffterSpace_of_heffterDiffMatrix hg (by omega) hq_mod hB.1
  exact ⟨H, K, hSimple hB, hK_le, hK_card, hK_semi, hK_fix⟩

/-- For every prime power `q ≡ 2 * k + 1 [MOD 4 * k]` with `3 ≤ k` and `paperQ k r < q`, there
exists a finite field `F` of order `q` and a simple `((q - 1) / 2, k; r)` Heffter space over `F`. -/
theorem exists_simple_heffterSpace_of_paperQ_lt {q k : ℕ} (hp : IsPrimePow q) (hk : 3 ≤ k)
    (r : ℕ) (hq_mod : q ≡ 2 * k + 1 [MOD 4 * k]) (hq_gt : paperQ k r < (q : ℝ)) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (H : HeffterSpace F ((q - 1) / 2) k r),
      Fintype.card F = q ∧ H.IsSimple := by
  obtain ⟨F, instField, instFin, hcard⟩ := exists_finiteField_of_card_eq hp; subst hcard
  obtain ⟨H, -, hSimple, -⟩ :=
    @exists_simple_heffterSpace_field_of_paperQ_lt F instField instFin k hk r hq_mod hq_gt
  exact ⟨F, instField, instFin, H, rfl, hSimple⟩

/-- Prime specialization over `ZMod q`: for every prime `q ≡ 2 * k + 1 [MOD 4 * k]` with `3 ≤ k`
and `paperQ k r < q`, there exists a simple `((q - 1) / 2, k; r)` Heffter space over `ZMod q`. -/
theorem exists_simple_heffterSpace_zmod_of_paperQ_lt {q k : ℕ} (hp : q.Prime) (hk : 3 ≤ k)
    (r : ℕ) (hq_mod : q ≡ 2 * k + 1 [MOD 4 * k]) (hq_gt : paperQ k r < (q : ℝ)) :
    ∃ H : HeffterSpace (ZMod q) ((q - 1) / 2) k r, H.IsSimple := by
  have : Fact q.Prime := ⟨hp⟩; have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  obtain ⟨H, -, hSimple, -⟩ := exists_simple_heffterSpace_field_of_paperQ_lt (F := ZMod q) hk r
    (by rwa [hcard]) (by rwa [hcard])
  exact ⟨{ H with card_points := H.card_points.trans (by rw [hcard]) },
    HeffterSpace.isSimple_iff.mpr (HeffterSpace.isSimple_iff.mp hSimple)⟩

end InductiveRowExtension

/-! ### 2. Polynomial Bound `8 * k ^ 4 * r < q` and `r = 1` Coset-Sign Construction -/

section PolynomialThreshold

private lemma mul_sub_two_lt_of_two_mul_pow_four_lt {k q : ℕ} (hk : 3 ≤ k)
    (hq : 2 * k ^ 4 < q) :
    (k : ℝ) ^ 2 * (((k : ℤ) - 2 : ℤ) : ℝ) <
      (q : ℝ) - ((k : ℝ) - 1) ^ 2 * Real.sqrt q - 2 * (k : ℝ) := by
  push_cast
  set x : ℝ := (q : ℝ); set C : ℝ := (k : ℝ) ^ 2 * ((k : ℝ) - 2) + 2 * (k : ℝ)
  set y : ℝ := x - 2 * (k : ℝ) ^ 4
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : 0 < y := by
    dsimp [y]; linarith [show 2 * (k : ℝ) ^ 4 < x by simpa using (Nat.cast_lt (α := ℝ)).mpr hq]
  have hx_pos : 0 < x := by linarith [show (0 : ℝ) < k ^ 4 by positivity]
  have hC_lt : C < (k : ℝ) ^ 3 := by dsimp [C]; nlinarith
  have hsq1 : (((k : ℝ) - 1) ^ 2 * Real.sqrt x) ^ 2 < (k : ℝ) ^ 4 * x := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    exact mul_lt_mul_of_pos_right (by nlinarith [show (0 : ℝ) < (k - 1) ^ 2 by nlinarith,
      show ((k : ℝ) - 1) ^ 2 < k ^ 2 by nlinarith]) hx_pos
  have hsq2 : (k : ℝ) ^ 4 * x < (x - (k : ℝ) ^ 3) ^ 2 := by
    have hid : (x - (k : ℝ) ^ 3) ^ 2 - (k : ℝ) ^ 4 * x = (k : ℝ) ^ 6 * (2 * k * (k - 2) + 1) +
        (k : ℝ) ^ 3 * (3 * k - 2) * y + y ^ 2 := by dsimp [y]; ring
    have : 0 < (k : ℝ) - 2 := by linarith
    have : 0 < 3 * (k : ℝ) - 2 := by linarith
    linarith [show 0 < (k : ℝ) ^ 6 * (2 * k * (k - 2) + 1) +
      (k : ℝ) ^ 3 * (3 * k - 2) * y + y ^ 2 by positivity]
  have hx_sub : 0 < x - (k : ℝ) ^ 3 := by dsimp [y] at hy; nlinarith [sq_nonneg (k : ℝ)]
  have hprod : ((k : ℝ) - 1) ^ 2 * Real.sqrt x < x - C := by
    have hlt : (((k : ℝ) - 1) ^ 2 * Real.sqrt x) ^ 2 < (x - C) ^ 2 :=
      hsq1.trans (hsq2.trans (by nlinarith))
    nlinarith [show 0 ≤ ((k : ℝ) - 1) ^ 2 * Real.sqrt x by positivity]
  dsimp [C] at hprod; linarith

private lemma mem_cyclotomicClass_or_add_of_pow_mul {F : Type*} [Field F] [Fintype F]
    {g : Fˣ} (hg : ∀ v : Fˣ, v ∈ Subgroup.zpowers g) {k : ℕ}
    (hdvd_k : k ∣ Fintype.card F - 1) (a : ℕ) {z : F}
    (hz : ∃ w : Fˣ, ((g ^ a * w ^ k : Fˣ) : F) = z) :
    z ∈ cyclotomicClass g (2 * k) a ∨ z ∈ cyclotomicClass g (2 * k) (a + k) := by
  obtain ⟨t, -, ht⟩ := (exists_unit_mul_pow_eq_iff_pow_range hg hdvd_k a z).mp hz
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · refine Or.inl (mem_cyclotomicClass_iff.mpr
      ⟨(g ^ u) ^ (2 * k), mem_cyclotomicSubgroup_iff.mpr ⟨g ^ u, rfl⟩, ?_⟩)
    rw [← ht]; congr 2; rw [← pow_mul, ← pow_mul]; congr 1; ring
  · refine Or.inr (mem_cyclotomicClass_iff.mpr
      ⟨(g ^ u) ^ (2 * k), mem_cyclotomicSubgroup_iff.mpr ⟨g ^ u, rfl⟩, ?_⟩)
    rw [← ht]; congr 1; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

/-- Over any finite field `F` with `3 ≤ k`, `Fintype.card F ≡ 2 * k + 1 [MOD 4 * k]`, and
`2 * k ^ 4 < Fintype.card F`, there exists a simple `((Fintype.card F - 1) / 2, k; 1)` Heffter
space over `F` admitting a point-semiregular automorphism subgroup of order
`(Fintype.card F - 1) / (2 * k)` that fixes its parallel class. -/
theorem exists_simple_heffterSpace_one_of_two_mul_pow_four_lt {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : 3 ≤ k) (hq_mod : Fintype.card F ≡ 2 * k + 1 [MOD 4 * k])
    (hq_gt : 2 * k ^ 4 < Fintype.card F) :
    ∃ (H : HeffterSpace F ((Fintype.card F - 1) / 2) k 1)
      (K : Subgroup (Equiv.Perm ↥H.points)), H.IsSimple ∧
      K ≤ IncidenceConfig.resolvableAutSubgroup H.points H.resolution ∧
      Nat.card K = (Fintype.card F - 1) / (2 * k) ∧ IncidenceConfig.IsPointSemiregular K ∧
      ∀ σ ∈ K, ∀ C ∈ H.resolution, IncidenceConfig.permClass H.points σ C = C := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hdvd_2k : 2 * k ∣ Fintype.card F - 1 := two_mul_dvd_card_sub_one_of_modEq (by omega) hq_mod
  have hdvd_k : k ∣ Fintype.card F - 1 := dvd_trans (dvd_mul_left k 2) hdvd_2k
  have hpre_bound : (0 + 1) * (k - 3) < (Fintype.card F - 1) / (2 * k) := by
    have hsq : 9 ≤ k * k := Nat.mul_le_mul hk hk
    have hk2 : (k - 2) * (2 * k) < 2 * k ^ 4 := by
      nlinarith [show k ^ 4 = (k * k) * (k * k) by ring, Nat.sub_le k 2]
    have hle : k - 2 ≤ (Fintype.card F - 1) / (2 * k) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)
    omega
  obtain ⟨b, hb_mem, -, hb_sum⟩ := exists_prefix_tuple_aux (g := g) hk hdvd_2k
    (0 : Matrix (Fin 0) (Fin k) F) hpre_bound (k - 2) le_rfl
  set s : F := ∑ j : Fin (k - 2), b j
  have hs : s ≠ 0 := by
    dsimp only [s]
    rw [show (Finset.univ : Finset (Fin (k - 2))) = Finset.Icc ⟨0, by omega⟩ ⟨k - 3, by omega⟩ from
      (Finset.eq_univ_iff_forall.mpr fun t ↦ Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (Nat.zero_le _),
        Fin.le_iff_val_le_val.mpr (by dsimp; have := t.2; omega)⟩).symm]
    exact hb_sum ⟨0, by omega⟩ ⟨k - 3, by omega⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
  let X₁ : Finset F := cosetShiftInter (g ^ (k - 2)) (g ^ (k - 1)) k s
  have hX₁_gt : ((k : ℤ) - 2) < (X₁.card : ℤ) :=
    card_cosetShiftInter_gt (by omega) hdvd_k (g ^ (k - 2)) (g ^ (k - 1)) hs
      (mul_sub_two_lt_of_two_mul_pow_four_lt hk hq_gt)
  let Z₄ : Finset F := (Finset.univ : Finset (Fin (k - 2))).image fun i ↦ - ∑ j ∈ Finset.Ici i, b j
  have hZ₄_lt_X₁ : Z₄.card < X₁.card := by
    have h1 : (Z₄.card : ℤ) ≤ ((k - 2 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Finset.card_image_le.trans (by simp))
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at h1
    exact Int.ofNat_lt.mp (lt_of_le_of_lt h1 hX₁_gt)
  obtain ⟨x, hxX₁, hx_notZ₄⟩ := exists_mem_notMem_of_card_lt hZ₄_lt_X₁
  obtain ⟨hx_coset, hxs_coset⟩ := mem_cosetShiftInter.mp hxX₁
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂ : Bool, if β₂ then -x ∈ cyclotomicClass g (2 * k) (k - 2)
      else x ∈ cyclotomicClass g (2 * k) (k - 2) :=
    (mem_cyclotomicClass_or_add_of_pow_mul hg hdvd_k (k - 2) hx_coset).elim
      (fun hp ↦ ⟨false, by simpa using hp⟩)
      fun hn ↦ ⟨true, by simpa using (neg_mem_cyclotomicClass_iff hg (by omega) hq_mod).mpr hn⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : Bool, if β₁ then -(-x - s) ∈ cyclotomicClass g (2 * k) (k - 1)
      else -x - s ∈ cyclotomicClass g (2 * k) (k - 1) :=
    (mem_cyclotomicClass_or_add_of_pow_mul hg hdvd_k (k - 1) hxs_coset).elim
      (fun hp ↦ ⟨true, by simpa [show -(-x - s) = x + s by ring] using hp⟩)
      fun hn ↦ ⟨false, by simpa [show -x - s = -(x + s) by ring] using
        (neg_mem_cyclotomicClass_iff hg (by omega) hq_mod).mpr hn⟩
  let α : Fin k → Bool := fun i ↦ if i.1 < k - 2 then false else if i.1 = k - 2 then β₂ else β₁
  let B : Matrix (Fin 1) (Fin k) F := Matrix.of fun _ ↦ extRow b s x
  have hx0 : x ≠ 0 := by obtain ⟨w, rfl⟩ := hx_coset; exact (g ^ (k - 2) * w ^ k).ne_zero
  have hxs0 : x + s ≠ 0 := by obtain ⟨w, hw⟩ := hxs_coset; exact hw ▸ (g ^ (k - 1) * w ^ k).ne_zero
  have hB : IsHeffterDiffMatrix g k 1 α B := by
    refine ⟨fun _ ↦ ?_, fun _ i ↦ ?_, fun _ _ _ h₁ h₂ _ ↦ Subsingleton.elim h₁ h₂⟩
    · dsimp only [B, Matrix.of_apply]
      rw [show (Finset.univ : Finset (Fin k)) = Finset.Iic ⟨k - 1, by omega⟩ from
        (Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_Iic.mpr
          (Fin.le_iff_val_le_val.mpr (by dsimp; have := i.2; omega))).symm,
        sum_Iic_extRow_eq_sub hk,
        dite_eq_right (show ¬ (k - 1 < k - 2) by omega),
        ite_eq_right (show k - 1 ≠ k - 2 by omega), sub_self]
    · rw [mem_cyclotomicHalfSetPart_iff]
      by_cases hi : i.1 < k - 2
      · simpa only [α, hi, ↓reduceIte, Bool.false_eq_true, B, Matrix.of_apply, extRow, ↓reduceDIte]
          using hb_mem ⟨i.1, hi⟩
      · by_cases hi2 : i.1 = k - 2
        · rw [show i = ⟨k - 2, by omega⟩ from Fin.ext hi2]
          simpa only [α, lt_irrefl, ↓reduceIte, B, Matrix.of_apply, extRow, ↓reduceDIte] using hβ₂
        · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; have hi2' : i.1 < k := i.2; omega)]
          simpa only [α, show ¬ (k - 1 < k - 2) by omega, show k - 1 ≠ k - 2 by omega,
            ↓reduceIte, B, Matrix.of_apply, extRow, ↓reduceDIte] using hβ₁
  have hSimpleB : IsSimpleHeffterDiffMatrix g k 1 α B :=
    ⟨hB, fun _ ↦ injective_partialSums_extRow hk hb_sum hx0 hxs0 fun i hxi ↦ hx_notZ₄
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hxi.symm⟩)⟩
  obtain ⟨H, K, -, hSimple, hK_le, -, hK_card, hK_semi, hK_fix⟩ :=
    exists_heffterSpace_of_heffterDiffMatrix hg (by omega) hq_mod hB
  exact ⟨H, K, hSimple hSimpleB, hK_le, hK_card, hK_semi, hK_fix⟩

/-- Over any finite field `F` with `3 ≤ k`, arbitrary `r : ℕ`,
`Fintype.card F ≡ 2 * k + 1 [MOD 4 * k]`, and `8 * k ^ 4 * r < Fintype.card F`, there exists a
simple `((Fintype.card F - 1) / 2, k; r)` Heffter space over `F` admitting a point-semiregular
automorphism subgroup of order `(Fintype.card F - 1) / (2 * k)` that fixes every parallel class. -/
theorem exists_simple_heffterSpace_field_of_eight_mul_lt {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : 3 ≤ k) (r : ℕ) (hq_mod : Fintype.card F ≡ 2 * k + 1 [MOD 4 * k])
    (hq_gt : 8 * k ^ 4 * r < Fintype.card F) :
    ∃ (H : HeffterSpace F ((Fintype.card F - 1) / 2) k r)
      (K : Subgroup (Equiv.Perm ↥H.points)), H.IsSimple ∧
      K ≤ IncidenceConfig.resolvableAutSubgroup H.points H.resolution ∧
      Nat.card K = (Fintype.card F - 1) / (2 * k) ∧ IncidenceConfig.IsPointSemiregular K ∧
      ∀ σ ∈ K, ∀ C ∈ H.resolution, IncidenceConfig.permClass H.points σ C = C := by
  rcases r with _ | _ | r'
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hB0 := isSimpleHeffterDiffMatrix_zero_rows g k (fun _ ↦ false) 0
    obtain ⟨H, K, -, hSimple, hK_le, -, hK_card, hK_semi, hK_fix⟩ :=
      exists_heffterSpace_of_heffterDiffMatrix hg (by omega) hq_mod hB0.1
    exact ⟨H, K, hSimple hB0, hK_le, hK_card, hK_semi, hK_fix⟩
  · exact exists_simple_heffterSpace_one_of_two_mul_pow_four_lt hk hq_mod (by omega)
  · exact exists_simple_heffterSpace_field_of_paperQ_lt hk (r' + 2) hq_mod
      ((paperQ_lt_eight_mul hk (by omega : 2 ≤ r' + 2)).trans (by exact_mod_cast hq_gt))

/-- Unconditional polynomial-bound existence: for all `3 ≤ k`, all `r : ℕ`, and every prime power
`q ≡ 2 * k + 1 [MOD 4 * k]` with `8 * k ^ 4 * r < q`, there exists a finite field `F` of order `q`
and a simple `((q - 1) / 2, k; r)` Heffter space over `F`. -/
theorem exists_simple_heffterSpace_of_eight_mul_lt {q k : ℕ} (hp : IsPrimePow q) (hk : 3 ≤ k)
    (r : ℕ) (hq_mod : q ≡ 2 * k + 1 [MOD 4 * k]) (hq_gt : 8 * k ^ 4 * r < q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (H : HeffterSpace F ((q - 1) / 2) k r),
      Fintype.card F = q ∧ H.IsSimple := by
  obtain ⟨F, instField, instFin, hcard⟩ := exists_finiteField_of_card_eq hp; subst hcard
  obtain ⟨H, -, hSimple, -⟩ :=
    @exists_simple_heffterSpace_field_of_eight_mul_lt F instField instFin k hk r hq_mod hq_gt
  exact ⟨F, instField, instFin, H, rfl, hSimple⟩

end PolynomialThreshold

/-! ### 3. Infinitely Many Heffter Space Orders via Dirichlet's Theorem -/

section InfiniteExistence

private lemma coprime_two_mul_add_one_four_mul (k : ℕ) : (2 * k + 1).Coprime (4 * k) := by
  have h2 : (2 * k + 1).Coprime 2 := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one <|
    (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_right k)).mp (Nat.gcd_dvd_left _ _)
  have hk : (2 * k + 1).Coprime k := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one <|
    (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_left 2)).mp (Nat.gcd_dvd_left _ _)
  simpa only [show 2 * 2 * k = 4 * k by ring] using (h2.mul_right h2).mul_right hk

/-- For every `3 ≤ k` and every `r : ℕ`, there are infinitely many point counts `v : ℕ` for which
there exists a simple `(v, k; r)` Heffter space. -/
theorem infinite_heffterSpace_orders {k : ℕ} (hk : 3 ≤ k) (r : ℕ) :
    {v : ℕ | ∃ (G : Type) (_ : AddCommGroup G)
      (H : HeffterSpace G v k r), H.IsSimple}.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro a
  obtain ⟨p, hpN, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max (2 * a + 2) ⌈paperQ k r⌉₊) (by omega : 4 * k ≠ 0) (coprime_two_mul_add_one_four_mul k)
  have hp_gt_a : 2 * a + 2 < p := lt_of_le_of_lt (le_max_left _ _) hpN
  have hp_gt_Q : paperQ k r < (p : ℝ) := lt_of_le_of_lt (Nat.le_ceil (paperQ k r))
    (by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hpN)
  obtain ⟨H, hSimple⟩ := exists_simple_heffterSpace_zmod_of_paperQ_lt hp_prime hk r hp_mod hp_gt_Q
  exact ⟨(p - 1) / 2, ⟨ZMod p, inferInstance, H, hSimple⟩, by omega⟩

/-- For every `3 ≤ k` and every `r : ℕ`, there are infinitely many values of `v` for which there
exists a `(v, k; r)` Heffter space. -/
theorem infinite_nonempty_heffterSpace {k : ℕ} (hk : 3 ≤ k) (r : ℕ) :
    {v : ℕ | ∃ (G : Type) (_ : AddCommGroup G), Nonempty (HeffterSpace G v k r)}.Infinite :=
  (infinite_heffterSpace_orders hk r).mono fun _ hv ↦ by
    obtain ⟨G, instG, H, -⟩ := hv; exact ⟨G, instG, ⟨H⟩⟩

end InfiniteExistence

/-! ### 4. Mutually Orthogonal Cycle Systems of Prime-Power Order -/

section OrthogonalCycleSystems

private lemma modEq_of_eq_two_mul_mul_add_one_of_odd {q k n : ℕ}
    (hq : q = 2 * k * n + 1) (hn : Odd n) : q ≡ 2 * k + 1 [MOD 4 * k] := by
  obtain ⟨m, rfl⟩ := hn
  rw [Nat.ModEq, show q = 2 * k + 1 + 4 * k * m by rw [hq]; ring, Nat.add_mul_mod_self_left]

private lemma two_mul_div_two_add_one_of_eq {q k n : ℕ} (hq : q = 2 * k * n + 1) :
    2 * ((q - 1) / 2) + 1 = q := by
  rw [hq, Nat.add_sub_cancel, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma cycleSystems_of_field {F : Type*} [Field F] {v k r : ℕ}
    {H : HeffterSpace F v k r} (hS : H.IsSimple) :
    ExistsMutuallyOrthogonalCycleSystems k (2 * v + 1) r :=
  hS.existsMutuallyOrthogonalCycleSystems

/-- For every prime power `q = 2 * k * n + 1` with `3 ≤ k` and `Odd n`, there exist at least
`n / (4 * k ^ 3)` mutually orthogonal `k`-cycle systems of the complete graph of order `q`. -/
theorem existsMutuallyOrthogonalCycleSystems_of_primePow_div_four {q k n : ℕ}
    (hq : q = 2 * k * n + 1) (hp : IsPrimePow q) (hk : 3 ≤ k) (hn : Odd n) :
    ExistsMutuallyOrthogonalCycleSystems k q (n / (4 * k ^ 3)) := by
  have h8_lt : 8 * k ^ 4 * (n / (4 * k ^ 3)) < q := by
    have hmul := Nat.mul_le_mul_left (2 * k) (Nat.mul_div_le n (4 * k ^ 3))
    calc 8 * k ^ 4 * (n / (4 * k ^ 3)) = 2 * k * (4 * k ^ 3 * (n / (4 * k ^ 3))) := by ring
      _ < 2 * k * n + 1 := lt_of_le_of_lt hmul (Nat.lt_succ_self _)
      _ = q := hq.symm
  obtain ⟨F, instField, -, H, -, hSimple⟩ := exists_simple_heffterSpace_of_eight_mul_lt hp hk
    (n / (4 * k ^ 3)) (modEq_of_eq_two_mul_mul_add_one_of_odd hq hn) h8_lt
  exact (two_mul_div_two_add_one_of_eq hq) ▸ @cycleSystems_of_field F instField _ _ _ H hSimple

/-- For every prime power `q = 2 * k * n + 1` with `3 ≤ k`, `Odd n`, and either `n < 2 * k ^ 3`
or `33 * k ^ 3 ≤ n`, there exist at least `n / k ^ 3` mutually orthogonal `k`-cycle systems of
the complete graph of order `q`. -/
theorem existsMutuallyOrthogonalCycleSystems_of_primePow {q k n : ℕ}
    (hq : q = 2 * k * n + 1) (hp : IsPrimePow q) (hk : 3 ≤ k) (hn : Odd n)
    (hrange : n < 2 * k ^ 3 ∨ 33 * k ^ 3 ≤ n) :
    ExistsMutuallyOrthogonalCycleSystems k q (n / k ^ 3) := by
  have hq_mod := modEq_of_eq_two_mul_mul_add_one_of_odd hq hn
  have h2v := two_mul_div_two_add_one_of_eq hq; have hk3_pos : 0 < k ^ 3 := by positivity
  rcases hrange with hn_lt | hn_ge
  · by_cases hn_k3 : n < k ^ 3
    · rw [Nat.div_eq_of_lt hn_k3]
      exact existsMutuallyOrthogonalCycleSystems_of_fintype (V := Fin q) (Fintype.card_fin q)
        (ℱ := ∅) (Nat.zero_le _) (fun _ h ↦ absurd h (Finset.notMem_empty _)) (by simp)
    · have hge1 : 1 ≤ n / k ^ 3 :=
        (Nat.le_div_iff_mul_le hk3_pos).mpr (by simpa using not_lt.mp hn_k3)
      have hlt2 : n / k ^ 3 < 2 :=
        (Nat.div_lt_iff_lt_mul hk3_pos).mpr (by ring_nf at hn_lt ⊢; omega)
      rw [show n / k ^ 3 = 1 by omega]
      have hq_gt : 2 * k ^ 4 < q :=
        calc 2 * k ^ 4 = 2 * k * k ^ 3 := by ring
          _ ≤ 2 * k * n := Nat.mul_le_mul_left (2 * k) (le_of_not_gt hn_k3)
          _ < 2 * k * n + 1 := Nat.lt_succ_self _
          _ = q := hq.symm
      obtain ⟨F, instField, instFin, hcard⟩ := exists_finiteField_of_card_eq hp
      obtain ⟨H, -, hSimple, -⟩ :=
        @exists_simple_heffterSpace_one_of_two_mul_pow_four_lt F instField instFin k hk
          (hcard.symm ▸ hq_mod) (hcard.symm ▸ hq_gt)
      have h2v' : 2 * ((@Fintype.card F instFin - 1) / 2) + 1 = q := by rwa [hcard]
      exact h2v' ▸ @cycleSystems_of_field F instField _ _ _ H hSimple
  · set r := n / k ^ 3
    have hmul_le : 2 * k ^ 4 * r + 1 ≤ q :=
      calc 2 * k ^ 4 * r + 1 = 2 * k * (k ^ 3 * r) + 1 := by ring
        _ ≤ 2 * k * n + 1 := Nat.add_le_add_right
            (Nat.mul_le_mul_left (2 * k) (Nat.mul_div_le n (k ^ 3))) 1
        _ = q := hq.symm
    have hQ_lt : paperQ k r < (q : ℝ) := (paperQ_lt_two_mul_add_one hk
      ((Nat.le_div_iff_mul_le hk3_pos).mpr hn_ge)).trans_le (by exact_mod_cast hmul_le)
    obtain ⟨F, instField, -, H, -, hSimple⟩ :=
      exists_simple_heffterSpace_of_paperQ_lt hp hk r hq_mod hQ_lt
    exact h2v ▸ @cycleSystems_of_field F instField _ _ _ H hSimple

/-- Genuine prime-power counterexample `(q, k, n) = (331, 3, 55)` satisfying `331 = 2 * 3 * 55 + 1`,
`IsPrimePow 331`, `3 ≤ 3`, and `Odd 55`, while refuting both `8 * 3 ^ 4 * (55 / 3 ^ 3) < 331` and
`paperQ 3 (55 / 3 ^ 3) < 331`. -/
theorem counterexample_line610_q331 :
    331 = 2 * 3 * 55 + 1 ∧ IsPrimePow 331 ∧ 3 ≤ 3 ∧ Odd 55 ∧
      ¬ (8 * 3 ^ 4 * (55 / 3 ^ 3) < 331) ∧ ¬ (paperQ 3 (55 / 3 ^ 3) < (331 : ℝ)) := by
  refine ⟨rfl, (by norm_num : Nat.Prime 331).isPrimePow, le_rfl, ⟨27, rfl⟩, by norm_num, ?_⟩
  rw [show 55 / 3 ^ 3 = 2 by norm_num]
  have h1 : 8 * (3 : ℝ) ^ 4 < paperQ 3 1 := eight_mul_lt_paperQ_one le_rfl
  have h2 : paperQ 3 1 ≤ paperQ 3 2 := paperQ_mono_right (by decide) (by decide)
  have h3 : (331 : ℝ) < 8 * (3 : ℝ) ^ 4 := by norm_num
  linarith

end OrthogonalCycleSystems

end Papers.arxiv_2408_12412

end
