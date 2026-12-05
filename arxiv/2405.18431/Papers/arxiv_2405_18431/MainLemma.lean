module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Inamdar, "A Ramsey theorem for the
   reals", arXiv:2405.18431, https://arxiv.org/abs/2405.18431. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18431.DecisivePair
public import Papers.arxiv_2405_18431.IdealRank
public import Papers.arxiv_2405_18431.LeftSeparation
public import Papers.arxiv_2405_18431.MetricColorings
public import Papers.arxiv_2405_18431.RaghavanTodorcevic
public import Papers.arxiv_2405_18431.Saturation
public import Papers.arxiv_2405_18431.StartOfProof

/-!
# The Main Winning-Pair Lemma and Theorem D

This module establishes the existence of a winning pair over a fine normal ideal and derives the
general topological Ramsey theorem (`Theorem D`), all under standard Lean axioms:

- `exists_memC1_isWinningPair`: given the stationary elementary-submodel choice setup over
  $H(\Omega)$ and a finite pair coloring $c : [X]^2 \to \mathrm{Fin}\,K$, Shelah's hybrid-rank
  tree argument on a decisive saturation pair yields $(A, \mathcal{I})$ in $\mathcal{C}_1$ that is
  a winning pair for $c$.
- `exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated` and
  `exists_homeomorph_rat_encard_le_two_of_t2_regular_not_isLeftSeparated`: every regular Hausdorff
  space that is not left-separated and admits a point-countable basis contains a subspace
  homeomorphic to $\mathbb{Q}$ on which any finite pair coloring takes at most two colors.

## Source correspondence

- `main.tex` (`arXiv:2405.18431`, `\label{subsectiongeneral}` and
  `\label{sectionmainlemma}`):
  - `\label{Shelahidea}` (`main.tex:909-1004`): `exists_memC1_isWinningPair`.
  - Theorem D (`main.tex:225`) and `\label{maincorollary}` (`main.tex:1007-1010`):
    `exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated`,
    `exists_homeomorph_rat_encard_le_two_of_t2_regular_not_isLeftSeparated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18431

open Order Set
open scoped Cardinal ZFSet

universe u

/-! ### Winning-pair tree and hybrid-rank argument -/

section TreeAndRank

private def InT {H X : Type*} {K : ℕ}
    (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (ℬ : Set (Set X))
    (B : Set (Set.CountableSubset H)) (i j : Fin K)
    (σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))) : Prop :=
  (∀ k : Fin σ.length, (σ.get k).1 ∉ I ∧ (σ.get k).2 ∉ I ∧
    (σ.get k).1 ⊆ B ∧ (σ.get k).2 ⊆ B) ∧
  (∀ k : Fin σ.length, IsSaturated I F c (σ.get k).1 (σ.get k).2 i j) ∧
  (∀ (k : ℕ) (hk : k + 1 < σ.length),
    (σ.get ⟨k + 1, hk⟩).1 ⊆ (σ.get ⟨k, Nat.lt_of_succ_lt hk⟩).1 ∧
    (σ.get ⟨k + 1, hk⟩).2 ⊆ (σ.get ⟨k, Nat.lt_of_succ_lt hk⟩).1) ∧
  (∀ k : Fin σ.length, ∃ V ∈ ℬ,
    ∀ M ∈ (σ.get k).1 ∪ (σ.get k).2, U (F M) k.1 = V) ∧
  (∀ k : Fin σ.length, ∀ M ∈ (σ.get k).1,
    ExistsIdeal I (σ.get k).2 fun N ↦ colorAt c (F M) (F N) i)

private lemma inT_nil {H X : Type*} {K : ℕ}
    (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (ℬ : Set (Set X))
    (B : Set (Set.CountableSubset H)) (i j : Fin K) :
    InT I F c U ℬ B i j [] :=
  ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
    fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
    fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩

private lemma inT_of_isPrefix {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    {σ σ' : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hp : σ <+: σ') (hσ' : InT I F c U ℬ B i j σ') :
    InT I F c U ℬ B i j σ := by
  have hget : ∀ (k : ℕ) (hk : k < σ.length),
      σ.get ⟨k, hk⟩ = σ'.get ⟨k, hk.trans_le hp.length_le⟩ := fun k hk ↦ by
    simpa only [List.get_eq_getElem] using hp.getElem hk
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa only [hget k.1 k.2] using hσ'.1 ⟨k.1, k.2.trans_le hp.length_le⟩
  · simpa only [hget k.1 k.2] using hσ'.2.1 ⟨k.1, k.2.trans_le hp.length_le⟩
  · have hk' : k + 1 < σ'.length := hk.trans_le hp.length_le
    simpa only [hget (k + 1) hk, hget k (Nat.lt_of_succ_lt hk)] using hσ'.2.2.1 k hk'
  · simpa only [hget k.1 k.2] using hσ'.2.2.2.1 ⟨k.1, k.2.trans_le hp.length_le⟩
  · simpa only [hget k.1 k.2] using hσ'.2.2.2.2 ⟨k.1, k.2.trans_le hp.length_le⟩

private lemma inT_get_fst_subset_of_le {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    {σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hσ : InT I F c U ℬ B i j σ) :
    ∀ {k l : ℕ} (hkl : k ≤ l) (hl : l < σ.length),
      (σ.get ⟨l, hl⟩).1 ⊆ (σ.get ⟨k, hkl.trans_lt hl⟩).1 := by
  intro k l hkl
  induction hkl with
  | refl =>
    intro _
    exact Subset.rfl
  | @step m hm ih =>
    intro hm1
    exact (hσ.2.2.1 m hm1).1.trans (ih (Nat.lt_of_succ_lt hm1))

private lemma inT_get_snd_subset_fst_of_lt {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    {σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hσ : InT I F c U ℬ B i j σ) {k l : ℕ} (hkl : k < l) (hl : l < σ.length) :
    (σ.get ⟨l, hl⟩).2 ⊆ (σ.get ⟨k, hkl.trans hl⟩).1 := by
  cases l with
  | zero => exact absurd hkl (Nat.not_lt_zero k)
  | succ m =>
    have hkm : k ≤ m := Nat.lt_succ_iff.mp hkl
    exact (hσ.2.2.1 m hl).2.trans (inT_get_fst_subset_of_le hσ hkm (Nat.lt_of_succ_lt hl))

private def lastOr {H : Type*} (B : Set (Set.CountableSubset H))
    (σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))) :
    Set (Set.CountableSubset H) :=
  if h : σ = [] then B else (σ.getLast h).1

private lemma lastOr_append_singleton {H : Type*} (B : Set (Set.CountableSubset H))
    (σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H)))
    (p : Set (Set.CountableSubset H) × Set (Set.CountableSubset H)) :
    lastOr B (σ ++ [p]) = p.1 := by
  have hne : σ ++ [p] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (List.cons_ne_nil p [])
  simp [lastOr, hne]

private lemma lastOr_subset {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    {σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hσ : InT I F c U ℬ B i j σ) :
    lastOr B σ ⊆ B := by
  by_cases h : σ = []
  · simp [lastOr, h]
  · simp only [lastOr, h, ↓reduceDIte]
    have hlen : σ.length - 1 < σ.length := Nat.sub_lt (List.length_pos_iff.mpr h) Nat.one_pos
    have hlast : σ.getLast h = σ.get ⟨σ.length - 1, hlen⟩ := by
      simp [List.getLast_eq_getElem, List.get_eq_getElem]
    rw [hlast]
    exact (hσ.1 ⟨σ.length - 1, hlen⟩).2.2.1

private lemma lastOr_notMem {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    (hB : B ∉ I)
    {σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hσ : InT I F c U ℬ B i j σ) :
    lastOr B σ ∉ I := by
  by_cases h : σ = []
  · simpa [lastOr, h] using hB
  · simp only [lastOr, h, ↓reduceDIte]
    have hlen : σ.length - 1 < σ.length := Nat.sub_lt (List.length_pos_iff.mpr h) Nat.one_pos
    have hlast : σ.getLast h = σ.get ⟨σ.length - 1, hlen⟩ := by
      simp [List.getLast_eq_getElem, List.get_eq_getElem]
    rw [hlast]
    exact (hσ.1 ⟨σ.length - 1, hlen⟩).1

private lemma inT_append_singleton {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    {σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hσ : InT I F c U ℬ B i j σ)
    {S T₀ : Set (Set.CountableSubset H)} (hS : S ∉ I) (hT : T₀ ∉ I)
    (hSZ : S ⊆ lastOr B σ) (hTZ : T₀ ⊆ lastOr B σ)
    (hsat : IsSaturated I F c S T₀ i j)
    {V : Set X} (hVℬ : V ∈ ℬ) (hVU : ∀ M ∈ S ∪ T₀, U (F M) σ.length = V)
    (hSex : ∀ M ∈ S, ExistsIdeal I T₀ fun N ↦ colorAt c (F M) (F N) i) :
    InT I F c U ℬ B i j (σ ++ [(S, T₀)]) := by
  have hZsub : lastOr B σ ⊆ B := lastOr_subset hσ
  have hget_lt : ∀ (k : ℕ) (hk : k < σ.length) (hk' : k < (σ ++ [(S, T₀)]).length),
      (σ ++ [(S, T₀)]).get ⟨k, hk'⟩ = σ.get ⟨k, hk⟩ := fun k hk hk' ↦ by
    simp only [List.get_eq_getElem, List.getElem_append_left hk]
  have hget_end : ∀ (k : ℕ) (hk' : k < (σ ++ [(S, T₀)]).length),
      k = σ.length → (σ ++ [(S, T₀)]).get ⟨k, hk'⟩ = (S, T₀) := by
    rintro _ hk' rfl
    simp [List.get_eq_getElem]
  have hlen_lt : ∀ {k : ℕ}, k < (σ ++ [(S, T₀)]).length → k ≤ σ.length := by
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    omega
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases (hlen_lt k.2).lt_or_eq with hk_lt | hk_eq
    · simpa only [hget_lt k.1 hk_lt k.2] using hσ.1 ⟨k.1, hk_lt⟩
    · rw [hget_end k.1 k.2 hk_eq]
      exact ⟨hS, hT, hSZ.trans hZsub, hTZ.trans hZsub⟩
  · rcases (hlen_lt k.2).lt_or_eq with hk_lt | hk_eq
    · simpa only [hget_lt k.1 hk_lt k.2] using hσ.2.1 ⟨k.1, hk_lt⟩
    · rw [hget_end k.1 k.2 hk_eq]
      exact hsat
  · rcases (hlen_lt hk).lt_or_eq with hk_lt | hk_eq
    · have hk0 : k < σ.length := Nat.lt_of_succ_lt hk_lt
      simpa only [hget_lt (k + 1) hk_lt hk, hget_lt k hk0 (Nat.lt_of_succ_lt hk)] using
        hσ.2.2.1 k hk_lt
    · have hne : σ ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hk_eq
        exact Nat.succ_ne_zero k hk_eq
      have hk0 : k < σ.length := hk_eq ▸ Nat.lt_succ_self k
      have hk_last : σ.get ⟨k, hk0⟩ = σ.getLast hne := by
        have hk_sub : k = σ.length - 1 := by omega
        simp [hk_sub, List.getLast_eq_getElem, List.get_eq_getElem]
      rw [hget_end (k + 1) hk hk_eq, hget_lt k hk0 (Nat.lt_of_succ_lt hk), hk_last]
      have hZ_eq : lastOr B σ = (σ.getLast hne).1 := by simp [lastOr, hne]
      exact ⟨hZ_eq ▸ hSZ, hZ_eq ▸ hTZ⟩
  · rcases (hlen_lt k.2).lt_or_eq with hk_lt | hk_eq
    · simpa only [hget_lt k.1 hk_lt k.2] using hσ.2.2.2.1 ⟨k.1, hk_lt⟩
    · rw [hget_end k.1 k.2 hk_eq, hk_eq]
      exact ⟨V, hVℬ, hVU⟩
  · rcases (hlen_lt k.2).lt_or_eq with hk_lt | hk_eq
    · simpa only [hget_lt k.1 hk_lt k.2] using hσ.2.2.2.2 ⟨k.1, hk_lt⟩
    · rw [hget_end k.1 k.2 hk_eq]
      exact hSex

private def TM {H X : Type*} {K : ℕ}
    (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (ℬ : Set (Set X))
    (B : Set (Set.CountableSubset H)) (i j : Fin K)
    (M : Set.CountableSubset H) :
    Set (List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))) :=
  {σ | InT I F c U ℬ B i j σ ∧ ∀ k : Fin σ.length, M ∈ (σ.get k).1}

private lemma mem_TM_of_mem_lastOr {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    {σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hσ : InT I F c U ℬ B i j σ) {M : Set.CountableSubset H} (hM : M ∈ lastOr B σ) :
    σ ∈ TM I F c U ℬ B i j M := by
  refine ⟨hσ, fun k ↦ ?_⟩
  have hne : σ ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt k.2)
  have hZ : lastOr B σ = (σ.getLast hne).1 := by simp [lastOr, hne]
  have hlen : σ.length - 1 < σ.length := Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.one_pos
  have hlast : (σ.getLast hne).1 = (σ.get ⟨σ.length - 1, hlen⟩).1 := by
    simp [List.getLast_eq_getElem, List.get_eq_getElem]
  rw [hZ, hlast] at hM
  have hkle : k.1 ≤ σ.length - 1 := Nat.le_sub_one_of_lt k.2
  exact inT_get_fst_subset_of_le hσ hkle hlen hM

private def RelM {H X : Type*} {K : ℕ}
    (I : Order.Ideal (Set (Set.CountableSubset H)))
    (F : Set.CountableSubset H → X) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K)
    (U : X → ℕ → Set X) (ℬ : Set (Set X))
    (B : Set (Set.CountableSubset H)) (i j : Fin K)
    (M : Set.CountableSubset H)
    (σ' σ : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))) : Prop :=
  σ ∈ TM I F c U ℬ B i j M ∧
    σ' ∈ TM I F c U ℬ B i j M ∧
    σ.length < σ'.length ∧
    σ <+: σ'

private lemma relM_of_isPrefix_ne {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {U : X → ℕ → Set X} {ℬ : Set (Set X)}
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    {M : Set.CountableSubset H}
    {σ σ' : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))}
    (hp : σ <+: σ') (hne : σ ≠ σ') (hσ' : σ' ∈ TM I F c U ℬ B i j M) :
    RelM I F c U ℬ B i j M σ' σ := by
  refine ⟨⟨inT_of_isPrefix hp hσ'.1, fun k ↦ ?_⟩, hσ', ?_, hp⟩
  · have hget : σ.get k = σ'.get ⟨k.1, k.2.trans_le hp.length_le⟩ := by
      simpa only [List.get_eq_getElem] using hp.getElem k.2
    rw [hget]
    exact hσ'.2 ⟨k.1, k.2.trans_le hp.length_le⟩
  · exact Nat.lt_of_le_of_ne hp.length_le fun hlen ↦ hne (hp.eq_of_length hlen)

private lemma wellFounded_relM {H X : Type*} {K : ℕ}
    {I : Order.Ideal (Set (Set.CountableSubset H))}
    {F : Set.CountableSubset H → X} {c : {s : Sym2 X // ¬ s.IsDiag} → Fin K}
    {ℬ : Set (Set X)} {U : X → ℕ → Set X}
    (hU : ∀ x : X, ∀ k : ℕ, U x k ∈ ℬ ∧ x ∈ U x k)
    {B : Set (Set.CountableSubset H)} {i j : Fin K}
    (h_no_winner : ∀ x : X, ¬ IsWinnerBelow I F c U B i j x)
    {M : Set.CountableSubset H} (hMB : M ∈ B) :
    WellFounded (RelM I F c U ℬ B i j M) := by
  refine WellFounded.intro fun σ₀ ↦ by_contra fun hnot ↦ ?_
  have hstep : ∀ σ, ¬ Acc (RelM I F c U ℬ B i j M) σ →
      ∃ σ', RelM I F c U ℬ B i j M σ' σ ∧ ¬ Acc (RelM I F c U ℬ B i j M) σ' := fun σ hσ ↦ by
    by_contra! hall
    exact hσ (Acc.intro σ hall)
  classical
  let step : {σ // ¬ Acc (RelM I F c U ℬ B i j M) σ} →
      {σ // ¬ Acc (RelM I F c U ℬ B i j M) σ} := fun s ↦
    let h := hstep s.1 s.2
    ⟨h.choose, h.choose_spec.2⟩
  let seq : ℕ → {σ // ¬ Acc (RelM I F c U ℬ B i j M) σ} := fun n ↦ step^[n] ⟨σ₀, hnot⟩
  have hrel : ∀ n : ℕ, RelM I F c U ℬ B i j M (seq (n + 1)).1 (seq n).1 := fun n ↦ by
    rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n ⟨σ₀, hnot⟩]
    exact (hstep (seq n).1 (seq n).2).choose_spec.1
  have hlen : ∀ n : ℕ, n ≤ (seq n).1.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact ih.trans_lt (hrel n).2.2.1
  have hpref : ∀ {m n : ℕ}, m ≤ n → (seq m).1 <+: (seq n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hrel _).2.2.2
  let b : ℕ → Set (Set.CountableSubset H) × Set (Set.CountableSubset H) := fun k ↦
    (seq (k + 1)).1.get ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hlen (k + 1))⟩
  let x : X := F M
  let Tseq : ℕ → Set (Set.CountableSubset H) := fun k ↦ {N ∈ (b k).2 | colorAt c x (F N) i}
  apply h_no_winner x
  refine isWinnerBelow_iff.mpr ⟨M, hMB, rfl, Tseq, fun k ↦ ⟨?_, ?_⟩, fun k N hN ↦ hN.2, ?_, ?_⟩
  · have hTM := (hrel k).2.1
    exact (Set.sep_subset _ _).trans (hTM.1.1 ⟨k, _⟩).2.2.2
  · have hTM := (hrel k).2.1
    have hMk : M ∈ (b k).1 := hTM.2 ⟨k, _⟩
    exact existsIdeal_iff.mp (hTM.1.2.2.2.2 ⟨k, _⟩ M hMk)
  · intro k l hkl
    have hTM_k := (hrel k).2.1
    have hTM_l := (hrel l).2.1
    have hp_kl : (seq (k + 1)).1 <+: (seq (l + 1)).1 := hpref (Nat.succ_le_succ hkl.le)
    have hb_k : (seq (l + 1)).1.get ⟨k, hkl.trans (hlen (l + 1))⟩ = b k := by
      simpa only [b, List.get_eq_getElem] using (hp_kl.getElem (hlen (k + 1))).symm
    have hsub_l : (b l).2 ⊆ (b k).1 := by
      have hsub := inT_get_snd_subset_fst_of_lt hTM_l.1 hkl (hlen (l + 1))
      rwa [hb_k] at hsub
    exact (hTM_k.1.2.1 ⟨k, _⟩).mono ((Set.sep_subset _ _).trans hsub_l) (Set.sep_subset _ _)
  · intro k N hN
    have hTM_k := (hrel k).2.1
    obtain ⟨V, _, hV⟩ := hTM_k.1.2.2.2.1 ⟨k, _⟩
    have hMk : M ∈ (b k).1 := hTM_k.2 ⟨k, _⟩
    have hUM : U (F M) k = V := hV M (Or.inl hMk)
    have hUN : U (F N) k = V := hV N (Or.inr hN.1)
    have heq : U (F N) k = U x k := hUN.trans hUM.symm
    exact heq ▸ (hU (F N) k).2

end TreeAndRank

/-! ### Main winning-pair lemma and Theorem D -/

section MainResults

/-- **Main winning-pair lemma**: Under the stationary elementary-submodel choice setup over
$H(\Omega)$, for every finite pair coloring $c : [X]^2 \to \mathrm{Fin}\,K$ ($K > 0$) there
exists a fine normal ideal $\mathcal{I}$ and an $\mathcal{I}$-positive set $A \subseteq \Lambda_1$
such that $(A, \mathcal{I})$ is a winning pair for $c$. -/
theorem exists_memC1_isWinningPair {X : Type u} [TopologicalSpace X]
    {Ω : Cardinal.{u}} (hΩ : Cardinal.aleph0 ≤ Ω) {X_zf : ZFSet.{u}}
    {e : X ↪ ZFSet.{u}} (h_emb : ∀ x : X, e x ∈ X_zf) (hX_H : X_zf ∈ H_ Ω)
    {ℬ : Set (Set X)} (hℬ_open : ∀ V ∈ ℬ, IsOpen V)
    (hℬ_cnt : ∀ x : X, {V ∈ ℬ | x ∈ V}.Countable)
    {U : X → ℕ → Set X} (hU : ∀ x : X, ∀ k : ℕ, U x k ∈ ℬ ∧ x ∈ U x k)
    {Λ₁ : Set (Set.CountableSubset (H_ Ω).toSubstructure)}
    (hΛ₁ : Set.CountableSubset.IsStationary Λ₁)
    (F : Set.CountableSubset (H_ Ω).toSubstructure → X)
    (h_elem : ∀ M ∈ Λ₁,
      ZFSet.IsElementarySubmodel (ZFSet.ofCountableSubset (H_ Ω) M) (H_ Ω))
    (hℬ_mem : ∀ M ∈ Λ₁, familyZF X_zf e ℬ ∈ ZFSet.ofCountableSubset (H_ Ω) M)
    (h_F_cl : ∀ M ∈ Λ₁, F M ∈ closure (traceX e h_emb hX_H M : Set X))
    (h_F_notMem : ∀ M ∈ Λ₁, F M ∉ traceX e h_emb hX_H M)
    {K : ℕ} (hK : 0 < K) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∃ (I : Order.Ideal (Set (Set.CountableSubset (H_ Ω).toSubstructure)))
      (A : Set (Set.CountableSubset (H_ Ω).toSubstructure)),
      MemC1 Λ₁ A I ∧ IsWinningPair I F c U A := by
  classical
  obtain ⟨A, I, i, j, hAI, hdec⟩ :=
    exists_decisive_pair h_emb hX_H hK c hΛ₁ F h_F_notMem
  refine ⟨I, A, hAI, isWinningPair_iff.mpr ⟨i, j, ?_⟩⟩
  by_contra hnot_win
  rw [isWinningPairFor_iff] at hnot_win
  push Not at hnot_win
  obtain ⟨B, hBA, hB_notI, h_no_winner⟩ := hnot_win
  let H := (H_ Ω).toSubstructure
  let inT := InT I F c U ℬ B i j
  let wfM : ∀ M : Set.CountableSubset H, M ∈ B → WellFounded (RelM I F c U ℬ B i j M) :=
    fun M hMB ↦ wellFounded_relM hU h_no_winner hMB
  let rkM : Set.CountableSubset H →
      List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H)) → Ordinal.{u + 1} :=
    fun M σ ↦ if hM : M ∈ B then @WellFounded.rank _ (RelM I F c U ℬ B i j M) (wfM M hM) σ else 0
  have hrkM_lt : ∀ {M : Set.CountableSubset H}
      {σ σ' : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H))},
      M ∈ B → σ <+: σ' → σ ≠ σ' → σ' ∈ TM I F c U ℬ B i j M →
        rkM M σ' < rkM M σ := by
    intro M σ σ' hMB hp hne hσ'
    simp only [rkM, hMB, ↓reduceDIte]
    exact (wfM M hMB).rank_lt_of_rel (relM_of_isPrefix_ne hp hne hσ')
  let f : List (Set (Set.CountableSubset H) × Set (Set.CountableSubset H)) →
      Set.CountableSubset H → Ordinal.{u + 1} := fun σ M ↦ rkM M σ
  let hI_cc : I.IsCountablyComplete := hAI.isFineNormalIdeal.isCountablyComplete
  let hrk : {σ // inT σ} → Ordinal.{u + 2} := fun ⟨σ, hσ⟩ ↦
    idealRank (I.restrict (lastOr B σ)) (hI_cc.restrict (lastOr B σ))
      (Order.Ideal.restrict_ne_top_iff.mpr (lastOr_notMem hB_notI hσ)) (f σ)
  obtain ⟨α_min, ⟨⟨σ, hσ⟩, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    (Set.range hrk) ⟨hrk ⟨[], inT_nil I F c U ℬ B i j⟩, ⟨[], inT_nil I F c U ℬ B i j⟩, rfl⟩
  let Z : Set (Set.CountableSubset H) := lastOr B σ
  have hZ_sub : Z ⊆ B := lastOr_subset hσ
  have hZ_notI : Z ∉ I := lastOr_notMem hB_notI hσ
  have hIZ_norm : Set.CountableSubset.IsFineNormalIdeal (I.restrict Z) :=
    hAI.isFineNormalIdeal.restrict hZ_notI
  let J : Order.Ideal (Set (Set.CountableSubset H)) :=
    jdfIdeal (f σ) (I.restrict Z) hIZ_norm.isFineIdeal
  have hJ_norm : Set.CountableSubset.IsFineNormalIdeal J :=
    jdfIdeal_isFineNormalIdeal (f σ) (I.restrict Z) hIZ_norm
  have hIZ_le_J : I.restrict Z ≤ J := le_jdfIdeal (f σ) (I.restrict Z) hIZ_norm.isFineIdeal
  have hI_le_J : I ≤ J := (I.le_restrict Z).trans hIZ_le_J
  have hZ_notJ : Z ∉ J := by
    have hZ_pos : Z ∉ I.restrict Z := by
      rw [Order.Ideal.mem_restrict_iff, Set.inter_self]
      exact hZ_notI
    rw [show J = jdfIdeal (f σ) (I.restrict Z) hIZ_norm.isFineIdeal from rfl,
      mem_jdfIdeal_iff_of_notMem hZ_pos]
    have hcongr : idealRank ((I.restrict Z).restrict Z)
          (hIZ_norm.isFineIdeal.isCountablyComplete.restrict Z)
          (Order.Ideal.restrict_ne_top_iff.mpr hZ_pos) (f σ) =
        idealRank (I.restrict Z) hIZ_norm.isFineIdeal.isCountablyComplete
          hIZ_norm.isFineIdeal.ne_top (f σ) :=
      idealRank_restrict_restrict_of_subset hI_cc Subset.rfl hZ_notI hZ_pos (f σ)
    rw [hcongr]
    exact lt_irrefl _
  have hZJ_mem : MemC1 Λ₁ Z J :=
    memC1_iff.mpr ⟨hJ_norm, hZ_sub.trans (hBA.trans hAI.subset), hZ_notJ⟩
  obtain ⟨Y, V, hVℬ, hYJ_mem, hle_YJ, hY_U⟩ :=
    exists_subset_const_nbhd_of_memC1 hΩ h_emb hX_H hℬ_open hℬ_cnt hU
      hZJ_mem h_elem hℬ_mem h_F_cl σ.length
  obtain ⟨S', T₀, hS'Y, hT₀Y, hS'J, hT₀J, hS'T₀_sat⟩ :=
    hdec J hJ_norm hI_le_J Y (hle_YJ.subset.trans (hZ_sub.trans hBA)) hYJ_mem.notMem
  have hT₀_notI : T₀ ∉ I := fun hmem ↦ hT₀J (hI_le_J hmem)
  have h_forall : ForallIdeal I S' fun M ↦ ExistsIdeal I T₀ fun N ↦ colorAt c (F M) (F N) i :=
    hS'T₀_sat.forallIdeal_left hT₀_notI
  let S : Set (Set.CountableSubset H) :=
    {M ∈ S' | ExistsIdeal I T₀ fun N ↦ colorAt c (F M) (F N) i}
  have hS'_diff : S' \ S ∈ J := hI_le_J h_forall.sdiff_mem
  have hS_notJ : S ∉ J := by
    intro hSJ
    have hsub : S' ⊆ S ∪ (S' \ S) := fun M hM ↦ by
      by_cases hMS : M ∈ S
      · exact Or.inl hMS
      · exact Or.inr ⟨hM, hMS⟩
    exact hS'J (J.lower hsub (J.sup_mem hSJ hS'_diff))
  have hS_notI : S ∉ I := fun hmem ↦ hS_notJ (hI_le_J hmem)
  have hSY : S ⊆ Y := (Set.sep_subset S' _).trans hS'Y
  have hSZ : S ⊆ Z := hSY.trans hle_YJ.subset
  have hTZ : T₀ ⊆ Z := hT₀Y.trans hle_YJ.subset
  have hST₀_sat : IsSaturated I F c S T₀ i j := hS'T₀_sat.mono_left (Set.sep_subset S' _)
  let σExt := σ ++ [(S, T₀)]
  have hσExt : inT σExt := by
    refine inT_append_singleton hσ hS_notI hT₀_notI hSZ hTZ hST₀_sat hVℬ ?_ (fun M hM ↦ hM.2)
    intro M hM
    rcases hM with hMS | hMT
    · exact hY_U M (hSY hMS)
    · exact hY_U M (hT₀Y hMT)
  have hZExt_eq : lastOr B σExt = S := lastOr_append_singleton B σ (S, T₀)
  have h_eq : idealRank (I.restrict Z) (hI_cc.restrict Z)
        (Order.Ideal.restrict_ne_top_iff.mpr hZ_notI) (f σ) =
      idealRank (I.restrict S) (hI_cc.restrict S)
        (Order.Ideal.restrict_ne_top_iff.mpr hS_notI) (f σ) :=
    idealRank_restrict_eq_of_subset_of_notMem_jdfIdeal hI_cc hZ_notI hIZ_norm.isFineIdeal
      hSZ hS_notJ hS_notI
  have h_lt_ideal : idealLt (I.restrict S) (f σExt) (f σ) := by
    refine idealLt_of_forall_mem_restrict fun M hMS ↦ ?_
    have hMσExt : σExt ∈ TM I F c U ℬ B i j M := mem_TM_of_mem_lastOr hσExt (hZExt_eq ▸ hMS)
    have hp : σ <+: σExt := ⟨[(S, T₀)], rfl⟩
    have hne : σ ≠ σExt := by
      intro heq
      have := congrArg List.length heq
      simp [σExt] at this
    exact hrkM_lt (hZ_sub (hSZ hMS)) hp hne hMσExt
  have h_lt_rk : hrk ⟨σExt, hσExt⟩ < hrk ⟨σ, hσ⟩ := by
    have hcongr_σExt : hrk ⟨σExt, hσExt⟩ =
        idealRank (I.restrict S) (hI_cc.restrict S)
          (Order.Ideal.restrict_ne_top_iff.mpr hS_notI) (f σExt) := by
      dsimp only [hrk]
      exact idealRank_congr_ideal (by rw [hZExt_eq]) _ _ _ _ (f σExt)
    have hlt_S := idealRank_lt_of_idealLt (hI_cc.restrict S)
      (Order.Ideal.restrict_ne_top_iff.mpr hS_notI) h_lt_ideal
    rw [hcongr_σExt]
    exact hlt_S.trans_eq h_eq.symm
  exact hmin (hrk ⟨σExt, hσExt⟩) ⟨⟨σExt, hσExt⟩, rfl⟩ h_lt_rk

/-- **Theorem D**: Every regular Hausdorff topological space $X$ that is not left-separated and
admits a point-countable basis satisfies the partition relation
$X \to (\mathrm{top}\,\mathbb{Q})^2_{K, 2}$: for any positive integer $K$ and coloring
$c : [X]^2 \to \mathrm{Fin}\,K$, there is a subspace $Y \subseteq X$ homeomorphic to $\mathbb{Q}$
on which $c$ takes at most $2$ colors. -/
theorem exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated
    {X : Type u} [TopologicalSpace X] [T3Space X]
    (hnl : ¬ IsLeftSeparated X) (hpcb : HasPointCountableBasis X)
    {K : ℕ} (hK : 0 < K) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∃ Y : Set X, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2 := by
  obtain ⟨Ω, X_zf, ℬ_zf, e, ℬ, U, Λ₁, F, hX_H, h_emb, hΩ_aleph0, _,
      hℬ_basis, hℬ_cnt, _, rfl, _, hU_prop, hΛ₁, hM_spec, hF_spec⟩ :=
    exists_stationary_submodel_choice X hnl hpcb
  obtain ⟨I, A, hAI, hwin⟩ := exists_memC1_isWinningPair hΩ_aleph0.le h_emb hX_H
    (fun V hV ↦ hℬ_basis.isOpen hV) hℬ_cnt (fun x k ↦ (hU_prop x).1 k) hΛ₁ F
    (fun M hM ↦ (hM_spec M hM).1) (fun M hM ↦ (hM_spec M hM).2.2.1)
    (fun M hM ↦ (hF_spec M hM).1) (fun M hM ↦ (hF_spec M hM).2) hK c
  exact exists_homeomorph_rat_encard_le_two_of_isWinningPair hℬ_basis hℬ_cnt
    hAI.isFineNormalIdeal hU_prop hAI.notMem hwin

/-- Variant of `exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated` taking
separate `[T2Space X]` and `[RegularSpace X]` typeclass assumptions. -/
theorem exists_homeomorph_rat_encard_le_two_of_t2_regular_not_isLeftSeparated
    {X : Type u} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    (hnl : ¬ IsLeftSeparated X) (hpcb : HasPointCountableBasis X)
    {K : ℕ} (hK : 0 < K) (c : {s : Sym2 X // ¬ s.IsDiag} → Fin K) :
    ∃ Y : Set X, Nonempty (Y ≃ₜ ℚ) ∧ (pairImage c Y).encard ≤ 2 := by
  have : T3Space X := ⟨⟩
  exact exists_homeomorph_rat_encard_le_two_of_regular_not_isLeftSeparated hnl hpcb hK c

end MainResults

end Papers.arxiv_2405_18431
