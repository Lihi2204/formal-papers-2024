module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Weak multiset
   sequenceability and weak BHR conjecture", arXiv:2403.06781, https://arxiv.org/abs/2403.06781.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06781.GreedyFix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Weak-Sequenceability Extensions and Main Theorems

Formalization of the probabilistic extension proposition and the two main weak-sequenceability
theorems from Simone Costa, *Weak multiset sequenceability and weak BHR conjecture*
(`arXiv:2403.06781`):

1. `prop_fix3`: extending an arbitrary $t$-weak multiset sequencing by an ordering of any
   sufficiently large finite subset `S ⊆ G \ {0}`, proved via elementary double counting over the
   permutations of the reserved final block `R = (S \ T) \ U' ∪ T`.
2. `thm_main1`: asymptotic $t$-weak subset sequenceability for sufficiently large subsets
   `S ⊆ G \ {0}` in an arbitrary additive group `G`.
3. `thm_mainII`: asymptotic $t$-weak multiset sequenceability for zero-free multisets `M` with
   sufficiently large support in a finite additive group `G` whose prime divisors all exceed `t`.

## Main declarations

- `Papers.arxiv_2403_06781.prop_fix3`
- `Papers.arxiv_2403_06781.thm_main1`
- `Papers.arxiv_2403_06781.thm_mainII`

## Source correspondence

- `main.tex`: Section 1 and Section 2
  (`\label{fix3}` and `\label{thm:mainII}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_06781

/-! ### 1. Sequence, Multiset, and Partial-Sum Helpers -/

section Helpers

private lemma list_ofFn_append {α : Type*} {m h : ℕ} (a : Fin m → α) (b : Fin h → α) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_append]
  · intro i hi₁ hi₂
    simp only [List.length_ofFn] at hi₁
    rw [List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
      exact Fin.append_left a b ⟨i, him⟩
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt him), List.getElem_ofFn]
      have hidx : (⟨i, hi₁⟩ : Fin (m + h)) = Fin.natAdd m ⟨i - m, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, Fin.append_right]
      simp

private lemma multiset_ofFn_eq_val_of_inj {G : Type*} {S : Finset G}
    {b : Fin S.card → G} (hinj : Function.Injective b) (hmem : ∀ j, b j ∈ S) :
    Multiset.ofList (List.ofFn b) = S.val := by
  classical
  have hnd : (Multiset.ofList (List.ofFn b)).Nodup := by
    rw [Multiset.coe_nodup, List.nodup_ofFn]
    exact hinj
  have him : Finset.univ.image b = S := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦ hmem j) ?_
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  refine (Multiset.Nodup.ext hnd S.nodup).mpr fun x ↦ ?_
  have hmem_im : x ∈ Finset.univ.image b ↔ x ∈ S := by rw [him]
  rw [Multiset.mem_coe, List.mem_ofFn]
  simpa [Set.mem_range] using hmem_im

private lemma prefixSum_eq_of_eq_lt {G : Type*} [AddMonoid G] {N : ℕ} {a b : Fin N → G}
    {k : ℕ} (hk : k < N + 1) (heq : ∀ r : Fin N, r.1 < k → a r = b r) :
    Sequenceable.prefixSum a ⟨k, hk⟩ = Sequenceable.prefixSum b ⟨k, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < N + 1 := Nat.lt_of_succ_lt hk
    have hlt : k < N := Nat.lt_of_succ_lt_succ hk
    rw [Sequenceable.prefixSum_mk_succ, Sequenceable.prefixSum_mk_succ,
      ih hk' (fun r hr ↦ heq r (Nat.lt_succ_of_lt hr)), heq ⟨k, hlt⟩ (Nat.lt_succ_self k)]

private lemma fun_eq_at_of_sum_eq {G : Type*} [AddGroup G] :
    ∀ {d : ℕ} {f g : Fin d → G} (k₀ : Fin d),
      (∀ k : Fin d, k ≠ k₀ → f k = g k) →
      (List.ofFn f).sum = (List.ofFn g).sum → f k₀ = g k₀
  | 0, _, _, k₀, _, _ => Fin.elim0 k₀
  | _ + 1, f, g, k₀, hagree, hsum => by
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons] at hsum
    revert hagree hsum
    refine Fin.cases ?_ (fun k' ↦ ?_) k₀
    · intro hagree hsum
      have htail : List.ofFn (fun i ↦ f i.succ) = List.ofFn (fun i ↦ g i.succ) := by
        congr 1
        funext i
        exact hagree i.succ (Fin.succ_ne_zero i)
      rw [htail] at hsum
      exact add_right_cancel hsum
    · intro hagree hsum
      have h0 : f 0 = g 0 := hagree 0 (Fin.succ_ne_zero k').symm
      rw [h0] at hsum
      exact fun_eq_at_of_sum_eq k' (fun i hi ↦ hagree i.succ (fun h ↦ hi (Fin.succ_injective _ h)))
        (add_left_cancel hsum)

private lemma hasTWeakPartialSum_cast {G : Type*} [AddMonoid G] {t L₁ L₂ : ℕ}
    {f : Fin L₁ → G} {g : Fin L₂ → G} (hL : L₁ = L₂)
    (hfg : ∀ (k : ℕ) (hk : k < L₁), f ⟨k, hk⟩ = g ⟨k, hL ▸ hk⟩)
    (hg : Sequenceable.HasTWeakPartialSum t g) :
    Sequenceable.HasTWeakPartialSum t f := by
  have hpref : ∀ (k : ℕ) (hk : k < L₁ + 1),
      Sequenceable.prefixSum f ⟨k, hk⟩ = Sequenceable.prefixSum g ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Sequenceable.prefixSum_mk_succ, Sequenceable.prefixSum_mk_succ,
        ih (Nat.lt_of_succ_lt hk), hfg k (Nat.lt_of_succ_lt_succ hk)]
  rw [Sequenceable.hasTWeakPartialSum_iff] at hg ⊢
  intro i j hij hle hEq
  have hi_eq : (⟨i.1, i.2⟩ : Fin (L₁ + 1)) = i := rfl
  have hj_eq : (⟨j.1, j.2⟩ : Fin (L₁ + 1)) = j := rfl
  rw [← hi_eq, ← hj_eq, hpref i.1 i.2, hpref j.1 j.2] at hEq
  exact hg ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij hle hEq

end Helpers

/-! ### 2. Double-Counting Bounds for `prop_fix3` -/

section DoubleCounting

private lemma bad1_card_bound {G : Type*} [AddGroup G] [DecidableEq G]
    {t m₁ : ℕ} {y₁ : Fin m₁ → G} {R T : Finset G} (hRcard : R.card = T.card + (t - 1))
    (i j : Fin (m₁ + R.card + 1)) (hi : i.1 ≤ m₁) (hj : m₁ < j.1) (hle : j.1 - i.1 ≤ t) :
    (Finset.univ.filter fun π : Fin R.card ≃ ↥R ↦
      Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) i =
      Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) j).card * T.card ≤
      Fintype.card (Fin R.card ≃ ↥R) := by
  let bad := Finset.univ.filter fun π : Fin R.card ≃ ↥R ↦
    Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) i =
    Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) j
  let r₀ : Fin R.card := ⟨j.1 - (m₁ + 1), by omega⟩
  let tail : Finset (Fin R.card) := Finset.univ.filter fun s : Fin R.card ↦ r₀.1 ≤ s.1
  have htail_card : T.card ≤ tail.card := by
    have him : tail.image Fin.val = Finset.Ico r₀.1 R.card := by
      ext k
      simp only [tail, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      refine ⟨fun ⟨s, hs, hsk⟩ ↦ hsk ▸ ⟨hs, s.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨k, h2⟩, h1, rfl⟩⟩
    have hcard : tail.card = R.card - r₀.1 := by
      rw [← Finset.card_image_of_injective tail Fin.val_injective, him, Nat.card_Ico]
    have hr₀_le : r₀.1 ≤ t - 1 := by
      change j.1 - (m₁ + 1) ≤ t - 1
      omega
    omega
  let Φ : (Fin R.card ≃ ↥R) × Fin R.card → (Fin R.card ≃ ↥R) :=
    fun p ↦ (Equiv.swap r₀ p.2).trans p.1
  have hΦ_inj : Set.InjOn Φ (bad ×ˢ tail : Finset ((Fin R.card ≃ ↥R) × Fin R.card)) := by
    rintro ⟨π₁, s₁⟩ h₁ ⟨π₂, s₂⟩ h₂ hEq
    have hπ₁ : π₁ ∈ bad := (Finset.mem_product.mp h₁).1
    have hs₁ : s₁ ∈ tail := (Finset.mem_product.mp h₁).2
    have hπ₂ : π₂ ∈ bad := (Finset.mem_product.mp h₂).1
    have hs₂ : s₂ ∈ tail := (Finset.mem_product.mp h₂).2
    have hs₁_ge : r₀.1 ≤ s₁.1 := (Finset.mem_filter.mp hs₁).2
    have hs₂_ge : r₀.1 ≤ s₂.1 := (Finset.mem_filter.mp hs₂).2
    let σ : Fin R.card ≃ ↥R := Φ (π₁, s₁)
    have hlt_eq : ∀ r : Fin R.card, r.1 < r₀.1 → π₁ r = π₂ r := by
      intro r hr
      have hr0 : r ≠ r₀ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hr
      have hrs₁ : r ≠ s₁ := fun h ↦ by subst h; omega
      have hrs₂ : r ≠ s₂ := fun h ↦ by subst h; omega
      have hL : σ r = π₁ r := by
        change π₁ (Equiv.swap r₀ s₁ r) = π₁ r
        rw [Equiv.swap_apply_of_ne_of_ne hr0 hrs₁]
      have hR : σ r = π₂ r := by
        have hσ2 : σ = Φ (π₂, s₂) := hEq
        rw [hσ2]
        change π₂ (Equiv.swap r₀ s₂ r) = π₂ r
        rw [Equiv.swap_apply_of_ne_of_ne hr0 hrs₂]
      exact hL.symm.trans hR
    have hpref_eq :
        Sequenceable.prefixSum (fun r ↦ (π₁ r).1) r₀.castSucc =
        Sequenceable.prefixSum (fun r ↦ (π₂ r).1) r₀.castSucc :=
      prefixSum_eq_of_eq_lt r₀.castSucc.2 fun r hr ↦ congrArg Subtype.val (hlt_eq r hr)
    have heval : ∀ π ∈ bad,
        Sequenceable.prefixSum y₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ =
        Sequenceable.prefixSum y₁ (Fin.last m₁) +
          Sequenceable.prefixSum (fun r ↦ (π r).1) r₀.castSucc + (π r₀).1 := by
      intro π hπ
      have hsum := (Finset.mem_filter.mp hπ).2
      have hiL := Sequenceable.prefixSum_append_left y₁ (fun r ↦ (π r).1)
        ⟨i.1, Nat.lt_succ_of_le hi⟩
      have hi_idx : (⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hi)
          (Nat.add_le_add_right (Nat.le_add_right m₁ R.card) 1)⟩ :
          Fin (m₁ + R.card + 1)) = i := rfl
      rw [hi_idx] at hiL
      have hjR := Sequenceable.prefixSum_append_right y₁ (fun r ↦ (π r).1) r₀.succ
      have hj_idx : (⟨m₁ + r₀.succ.1, by omega⟩ : Fin (m₁ + R.card + 1)) = j := by
        ext; change m₁ + (j.1 - (m₁ + 1) + 1) = j.1; omega
      rw [hj_idx] at hjR
      rw [hiL, hjR, Sequenceable.prefixSum_succ, ← add_assoc] at hsum
      exact hsum
    have hπr₀ : (π₁ r₀).1 = (π₂ r₀).1 := by
      have h1 := heval π₁ hπ₁
      have h2 := heval π₂ hπ₂
      rw [h1, hpref_eq] at h2
      exact add_left_cancel h2
    have hσs : σ s₁ = σ s₂ := by
      have hL : σ s₁ = π₁ r₀ := by
        change π₁ (Equiv.swap r₀ s₁ s₁) = π₁ r₀
        rw [Equiv.swap_apply_right]
      have hR : σ s₂ = π₂ r₀ := by
        have hσ2 : σ = Φ (π₂, s₂) := hEq
        rw [hσ2]
        change π₂ (Equiv.swap r₀ s₂ s₂) = π₂ r₀
        rw [Equiv.swap_apply_right]
      exact hL.trans ((Subtype.ext hπr₀).trans hR.symm)
    have hs_eq : s₁ = s₂ := σ.injective hσs
    subst hs_eq
    have hπ_eq : π₁ = π₂ := by
      ext r
      have h := Equiv.congr_fun hEq (Equiv.swap r₀ s₁ r)
      change π₁ (Equiv.swap r₀ s₁ (Equiv.swap r₀ s₁ r)) =
        π₂ (Equiv.swap r₀ s₁ (Equiv.swap r₀ s₁ r)) at h
      simpa [Equiv.swap_apply_self] using h
    exact Prod.ext hπ_eq rfl
  calc
    bad.card * T.card ≤ bad.card * tail.card := Nat.mul_le_mul_left _ htail_card
    _ = (bad ×ˢ tail).card := (Finset.card_product bad tail).symm
    _ ≤ (Finset.univ : Finset (Fin R.card ≃ ↥R)).card :=
      Finset.card_le_card_of_injOn Φ (fun _ _ ↦ Finset.mem_univ _) hΦ_inj
    _ = Fintype.card (Fin R.card ≃ ↥R) := Finset.card_univ

private lemma bad2_card_bound {G : Type*} [AddGroup G] [DecidableEq G]
    {t m₁ : ℕ} {y₁ : Fin m₁ → G} {R T : Finset G} (hTR : T ⊆ R)
    (hRcard : R.card = T.card + (t - 1))
    (hT : ∀ L : List G, L.Nodup → (∀ x ∈ L, x ∈ T) →
      1 ≤ L.length → L.length ≤ t → L.sum ≠ 0)
    (i j : Fin (m₁ + R.card + 1)) (hi : m₁ < i.1) (hij : i < j)
    (h2 : 2 ≤ j.1 - i.1) (hle : j.1 - i.1 ≤ t) :
    (Finset.univ.filter fun π : Fin R.card ≃ ↥R ↦
      Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) i =
      Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) j).card *
      ((T.card - 1) * (T.card - 2)) ≤
      t * (t - 1) * Fintype.card (Fin R.card ≃ ↥R) := by
  let bad := Finset.univ.filter fun π : Fin R.card ≃ ↥R ↦
    Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) i =
    Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) j
  let a : ℕ := i.1 - m₁
  let b : ℕ := j.1 - m₁
  let d : ℕ := j.1 - i.1
  have hab_lt : a < b := by have : i.1 < j.1 := hij; dsimp [a, b]; omega
  have hb_le : b ≤ R.card := by dsimp [b]; omega
  have hd_eq : b - a = d := by dsimp [a, b, d]; omega
  let slice (π : Fin R.card ≃ ↥R) : Fin d → G := fun r ↦ (π ⟨a + r.1, by omega⟩).1
  have hslice_sum : ∀ π ∈ bad, (List.ofFn (slice π)).sum = 0 := by
    intro π hπ
    have hsum := (Finset.mem_filter.mp hπ).2
    have hiR := Sequenceable.prefixSum_append_right y₁ (fun r ↦ (π r).1) ⟨a, by omega⟩
    have hjR := Sequenceable.prefixSum_append_right y₁ (fun r ↦ (π r).1) ⟨b, by omega⟩
    have hi_idx : (⟨m₁ + a, by omega⟩ : Fin (m₁ + R.card + 1)) = i := by
      ext; change m₁ + (i.1 - m₁) = i.1; omega
    have hj_idx : (⟨m₁ + b, by omega⟩ : Fin (m₁ + R.card + 1)) = j := by
      ext; change m₁ + (j.1 - m₁) = j.1; omega
    rw [hi_idx] at hiR
    rw [hj_idx] at hjR
    rw [hiR, hjR] at hsum
    have hpref : Sequenceable.prefixSum (fun r ↦ (π r).1) ⟨a, by omega⟩ =
        Sequenceable.prefixSum (fun r ↦ (π r).1) ⟨b, by omega⟩ := add_left_cancel hsum
    have hdiff := Sequenceable.prefixSum_neg_add_eq_list_sum (fun r ↦ (π r).1)
      (i := ⟨a, by omega⟩) (j := ⟨b, by omega⟩) (Fin.le_def.mpr hab_lt.le)
    rw [hpref, neg_add_cancel] at hdiff
    have hlist : List.ofFn (fun r : Fin (b - a) ↦ (π ⟨a + r.1, by omega⟩).1) =
        List.ofFn (slice π) := by
      refine List.ext_getElem (by simp [hd_eq]) fun r hr₁ hr₂ ↦ ?_
      simp [slice]
    rw [hlist] at hdiff
    exact hdiff.symm
  have hbad_mem : ∀ π ∈ bad, ∃ k₀ : Fin d, slice π k₀ ∈ R \ T := by
    intro π hπ
    have hnd : (List.ofFn (slice π)).Nodup := by
      rw [List.nodup_ofFn]
      intro r₁ r₂ hr
      have hinj := π.injective (Subtype.ext hr)
      have hval := congrArg Fin.val hinj
      exact Fin.ext (by dsimp at hval; omega)
    by_contra hnone
    push Not at hnone
    have hall : ∀ x ∈ List.ofFn (slice π), x ∈ T := by
      intro x hx
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
      have hmemR : slice π r ∈ R := (π ⟨a + r.1, by omega⟩).2
      have hnot := hnone r
      rw [Finset.mem_sdiff] at hnot
      exact Classical.byContradiction fun hnt ↦ hnot ⟨hmemR, hnt⟩
    exact hT _ hnd hall (by rw [List.length_ofFn]; omega)
      (by rw [List.length_ofFn]; exact hle) (hslice_sum π hπ)
  let badAt (k₀ : Fin d) : Finset (Fin R.card ≃ ↥R) :=
    bad.filter fun π ↦ slice π k₀ ∈ R \ T
  have hcover : bad ⊆ Finset.univ.biUnion badAt := by
    intro π hπ
    obtain ⟨k₀, hk₀⟩ := hbad_mem π hπ
    exact Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ k₀, Finset.mem_filter.mpr ⟨hπ, hk₀⟩⟩
  have hcard_k : ∀ k₀ : Fin d,
      (badAt k₀).card * ((T.card - 1) * (T.card - 2)) ≤
        (t - 1) * Fintype.card (Fin R.card ≃ ↥R) := by
    intro k₀
    let k₁ : Fin d := if k₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk₁_ne : k₁ ≠ k₀ := by
      dsimp [k₁]
      split_ifs with h0
      · intro h; have hv := congrArg Fin.val h; exact absurd hv (by simp [h0])
      · intro h; have hv := congrArg Fin.val h; exact h0 hv.symm
    let p₀ : Fin R.card := ⟨a + k₀.1, by omega⟩
    let p₁ : Fin R.card := ⟨a + k₁.1, by omega⟩
    have hp₀₁ : p₀ ≠ p₁ := fun h ↦ hk₁_ne (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [p₀, p₁] at hv; omega))
    let I : Finset (Fin R.card) := Finset.univ.filter fun r : Fin R.card ↦ a ≤ r.1 ∧ r.1 < b
    have hp₀I : p₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, by dsimp [p₀]; omega⟩
    have hp₁I : p₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, by dsimp [p₁]; omega⟩
    have hI_card : I.card = d := by
      have him : I.image Fin.val = Finset.Ico a b := by
        ext k
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨r, hr, hrk⟩ ↦ hrk ▸ hr, fun ⟨h1, h2⟩ ↦ ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injective I Fin.val_injective, him, Nat.card_Ico, hd_eq]
    let J : Finset (Fin R.card) := Finset.univ \ I
    have hJ_card : T.card - 1 ≤ J.card := by
      have hsdiff : J.card = R.card - I.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      omega
    have hJoff_card : (T.card - 1) * (T.card - 2) ≤ J.offDiag.card := by
      rw [Finset.offDiag_card]
      have hmul_sub : J.card * J.card - J.card = J.card * (J.card - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [hmul_sub]
      exact Nat.mul_le_mul hJ_card (Nat.sub_le_sub_right hJ_card 1)
    let Φ : (Fin R.card ≃ ↥R) × (Fin R.card × Fin R.card) → (Fin R.card ≃ ↥R) :=
      fun z ↦ ((Equiv.swap p₀ z.2.1).trans (Equiv.swap p₁ z.2.2)).trans z.1
    let S : Finset ((Fin R.card ≃ ↥R) × (Fin R.card × Fin R.card)) := badAt k₀ ×ˢ J.offDiag
    have hfiber : ∀ σ : Fin R.card ≃ ↥R,
        (S.filter fun z ↦ Φ z = σ).card ≤ (R \ T).card := by
      intro σ
      let ψ : (Fin R.card ≃ ↥R) × (Fin R.card × Fin R.card) → G := fun z ↦ (σ z.2.1).1
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · rintro ⟨π, s₁, s₂⟩ hz
        obtain ⟨hmemS, hΦ⟩ := Finset.mem_filter.mp hz
        obtain ⟨hπ, hJ⟩ := Finset.mem_product.mp hmemS
        obtain ⟨hs₁J, hs₂J, _⟩ := Finset.mem_offDiag.mp hJ
        have hs₁I : s₁ ∉ I := (Finset.mem_sdiff.mp hs₁J).2
        have hs₂I : s₂ ∉ I := (Finset.mem_sdiff.mp hs₂J).2
        have hs₁p₀ : s₁ ≠ p₀ := fun h ↦ hs₁I (h ▸ hp₀I)
        have hp₀s₂ : p₀ ≠ s₂ := fun h ↦ hs₂I (h ▸ hp₀I)
        have hσs₁ : σ s₁ = π p₀ := by
          rw [← hΦ]
          change π (Equiv.swap p₁ s₂ (Equiv.swap p₀ s₁ s₁)) = π p₀
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp₀₁ hp₀s₂]
        have hπmem := (Finset.mem_filter.mp hπ).2
        change (σ s₁).1 ∈ R \ T
        rw [hσs₁]
        exact hπmem
      · rintro ⟨π, s₁, s₂⟩ hz ⟨π', s₁', s₂'⟩ hz' hψ
        obtain ⟨hmemS, hΦ⟩ := Finset.mem_filter.mp hz
        obtain ⟨hπ, hJ⟩ := Finset.mem_product.mp hmemS
        obtain ⟨hs₁J, hs₂J, hs₁₂⟩ := Finset.mem_offDiag.mp hJ
        obtain ⟨hmemS', hΦ'⟩ := Finset.mem_filter.mp hz'
        obtain ⟨hπ', hJ'⟩ := Finset.mem_product.mp hmemS'
        obtain ⟨hs₁'J, hs₂'J, hs₁₂'⟩ := Finset.mem_offDiag.mp hJ'
        have hs₁_eq : s₁ = s₁' := σ.injective (Subtype.ext hψ)
        subst hs₁_eq
        have hs₁I : s₁ ∉ I := (Finset.mem_sdiff.mp hs₁J).2
        have hs₂I : s₂ ∉ I := (Finset.mem_sdiff.mp hs₂J).2
        have hs₂'I : s₂' ∉ I := (Finset.mem_sdiff.mp hs₂'J).2
        have hs₁p₀ : s₁ ≠ p₀ := fun h ↦ hs₁I (h ▸ hp₀I)
        have hp₀s₂ : p₀ ≠ s₂ := fun h ↦ hs₂I (h ▸ hp₀I)
        have hp₀s₂' : p₀ ≠ s₂' := fun h ↦ hs₂'I (h ▸ hp₀I)
        have hs₂p₀ : s₂ ≠ p₀ := hp₀s₂.symm
        have hs₂'p₀ : s₂' ≠ p₀ := hp₀s₂'.symm
        have hπp₀ : π p₀ = π' p₀ := by
          have h1 : σ s₁ = π p₀ := by
            rw [← hΦ]
            change π (Equiv.swap p₁ s₂ (Equiv.swap p₀ s₁ s₁)) = π p₀
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp₀₁ hp₀s₂]
          have h2 : σ s₁ = π' p₀ := by
            rw [← hΦ']
            change π' (Equiv.swap p₁ s₂' (Equiv.swap p₀ s₁ s₁)) = π' p₀
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp₀₁ hp₀s₂']
          exact h1.symm.trans h2
        have hagree : ∀ r : Fin d, r ≠ k₁ → slice π r = slice π' r := by
          intro r hr
          let idx : Fin R.card := ⟨a + r.1, by omega⟩
          have hidxI : idx ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, by dsimp [idx]; omega⟩
          have hidxp₁ : idx ≠ p₁ := fun h ↦ hr (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [idx, p₁] at hv; omega))
          by_cases hidxp₀ : idx = p₀
          · change (π idx).1 = (π' idx).1
            rw [hidxp₀, hπp₀]
          · have hidxs₁ : idx ≠ s₁ := fun h ↦ hs₁I (h ▸ hidxI)
            have hidxs₂ : idx ≠ s₂ := fun h ↦ hs₂I (h ▸ hidxI)
            have hidxs₂' : idx ≠ s₂' := fun h ↦ hs₂'I (h ▸ hidxI)
            have h1 : σ idx = π idx := by
              rw [← hΦ]
              change π (Equiv.swap p₁ s₂ (Equiv.swap p₀ s₁ idx)) = π idx
              rw [Equiv.swap_apply_of_ne_of_ne hidxp₀ hidxs₁,
                Equiv.swap_apply_of_ne_of_ne hidxp₁ hidxs₂]
            have h2 : σ idx = π' idx := by
              rw [← hΦ']
              change π' (Equiv.swap p₁ s₂' (Equiv.swap p₀ s₁ idx)) = π' idx
              rw [Equiv.swap_apply_of_ne_of_ne hidxp₀ hidxs₁,
                Equiv.swap_apply_of_ne_of_ne hidxp₁ hidxs₂']
            exact congrArg Subtype.val (h1.symm.trans h2)
        have hsum_eq : (List.ofFn (slice π)).sum = (List.ofFn (slice π')).sum :=
          (hslice_sum π (Finset.mem_filter.mp hπ).1).trans
            (hslice_sum π' (Finset.mem_filter.mp hπ').1).symm
        have hslice_k₁ : slice π k₁ = slice π' k₁ := fun_eq_at_of_sum_eq k₁ hagree hsum_eq
        have hπp₁ : π p₁ = π' p₁ := Subtype.ext hslice_k₁
        have hσs₂ : σ s₂ = π p₁ := by
          rw [← hΦ]
          change π (Equiv.swap p₁ s₂ (Equiv.swap p₀ s₁ s₂)) = π p₁
          rw [Equiv.swap_apply_of_ne_of_ne hs₂p₀ hs₁₂.symm, Equiv.swap_apply_right]
        have hσs₂' : σ s₂' = π' p₁ := by
          rw [← hΦ']
          change π' (Equiv.swap p₁ s₂' (Equiv.swap p₀ s₁ s₂')) = π' p₁
          rw [Equiv.swap_apply_of_ne_of_ne hs₂'p₀ hs₁₂'.symm, Equiv.swap_apply_right]
        have hs₂_eq : s₂ = s₂' := σ.injective (hσs₂.trans (hπp₁.trans hσs₂'.symm))
        subst hs₂_eq
        have hπ_eq : π = π' := by
          ext r
          let sw : Equiv.Perm (Fin R.card) := (Equiv.swap p₀ s₁).trans (Equiv.swap p₁ s₂)
          have h := Equiv.congr_fun (hΦ.trans hΦ'.symm) (sw.symm r)
          simpa [Φ, sw] using h
        exact Prod.ext hπ_eq rfl
    have hS_le : S.card ≤ (t - 1) * Fintype.card (Fin R.card ≃ ↥R) := by
      have hfib_sum := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := S)
        (t := (Finset.univ : Finset (Fin R.card ≃ ↥R))) (fun _ _ ↦ Finset.mem_univ _)
      have hRT_card : (R \ T).card = t - 1 := by
        rw [Finset.card_sdiff_of_subset hTR]
        omega
      calc
        S.card = ∑ σ : Fin R.card ≃ ↥R, (S.filter fun z ↦ Φ z = σ).card := hfib_sum
        _ ≤ ∑ _σ : Fin R.card ≃ ↥R, (R \ T).card := Finset.sum_le_sum fun σ _ ↦ hfiber σ
        _ = Fintype.card (Fin R.card ≃ ↥R) * (R \ T).card := by simp
        _ = (t - 1) * Fintype.card (Fin R.card ≃ ↥R) := by rw [hRT_card, mul_comm]
    calc
      (badAt k₀).card * ((T.card - 1) * (T.card - 2))
          ≤ (badAt k₀).card * J.offDiag.card := Nat.mul_le_mul_left _ hJoff_card
      _ = S.card := (Finset.card_product (badAt k₀) J.offDiag).symm
      _ ≤ (t - 1) * Fintype.card (Fin R.card ≃ ↥R) := hS_le
  have hsum_d : bad.card * ((T.card - 1) * (T.card - 2)) ≤
      d * ((t - 1) * Fintype.card (Fin R.card ≃ ↥R)) := by
    calc
      bad.card * ((T.card - 1) * (T.card - 2))
          ≤ (Finset.univ.biUnion badAt).card * ((T.card - 1) * (T.card - 2)) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
      _ ≤ (∑ k₀ : Fin d, (badAt k₀).card) * ((T.card - 1) * (T.card - 2)) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ k₀ : Fin d, (badAt k₀).card * ((T.card - 1) * (T.card - 2)) := Finset.sum_mul ..
      _ ≤ ∑ _k₀ : Fin d, (t - 1) * Fintype.card (Fin R.card ≃ ↥R) :=
            Finset.sum_le_sum fun k₀ _ ↦ hcard_k k₀
      _ = d * ((t - 1) * Fintype.card (Fin R.card ≃ ↥R)) := by simp
  exact hsum_d.trans ((Nat.mul_le_mul_right _ hle).trans_eq (mul_assoc _ _ _).symm)

private lemma arith_prob_bound {t : ℕ} (ht : 1 ≤ t) :
    let ℓ := 2 * t ^ 4 + 10 * t ^ 2 + 10
    t ^ 2 * ((ℓ - 1) * (ℓ - 2)) + (ℓ + t) * t * (t * (t - 1)) * ℓ <
      ℓ * ((ℓ - 1) * (ℓ - 2)) := by
  intro ℓ
  have h1 : 1 ≤ ℓ := by dsimp [ℓ]; omega
  have h2 : 2 ≤ ℓ := by dsimp [ℓ]; omega
  have hsub1 : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by omega
  have hsub2 : ((ℓ - 2 : ℕ) : ℤ) = (ℓ : ℤ) - 2 := by omega
  have hsubt : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hℓ_def : (ℓ : ℤ) = 2 * (t : ℤ) ^ 4 + 10 * (t : ℤ) ^ 2 + 10 := by dsimp [ℓ]
  have ht1 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hstrict :
      (t : ℤ) ^ 2 * (((ℓ : ℤ) - 1) * ((ℓ : ℤ) - 2)) +
        ((ℓ : ℤ) + t) * t * (t * ((t : ℤ) - 1)) * ℓ <
        (ℓ : ℤ) * (((ℓ : ℤ) - 1) * ((ℓ : ℤ) - 2)) := by
    have hp1 : (0 : ℤ) ≤ (t : ℤ) ^ 4 * ((t : ℤ) - 1) := by positivity
    have hp2 : (0 : ℤ) ≤ (t : ℤ) ^ 3 * ((t : ℤ) - 1) := by positivity
    have hp3 : (0 : ℤ) ≤ (t : ℤ) ^ 5 * ((t : ℤ) - 1) := by positivity
    have hp4 : (0 : ℤ) ≤ (t : ℤ) ^ 7 * ((t : ℤ) - 1) := by positivity
    rw [hℓ_def]
    nlinarith [sq_nonneg ((t : ℤ) ^ 2), sq_nonneg ((t : ℤ) ^ 3), sq_nonneg ((t : ℤ) ^ 4)]
  zify
  rw [hsub1, hsub2, hsubt]
  exact hstrict

private lemma exists_perm_extend_of_zeroSumFree {G : Type*} [AddGroup G]
    {t m₁ : ℕ} (ht : 1 ≤ t) {y₁ : Fin m₁ → G} (hy₁ : Sequenceable.HasTWeakPartialSum t y₁)
    {R T : Finset G} (hR0 : (0 : G) ∉ R) (hTR : T ⊆ R)
    (hTcard : T.card = 2 * t ^ 4 + 10 * t ^ 2 + 10)
    (hRcard : R.card = T.card + (t - 1))
    (hT : ∀ L : List G, L.Nodup → (∀ x ∈ L, x ∈ T) →
      1 ≤ L.length → L.length ≤ t → L.sum ≠ 0) :
    ∃ π : Fin R.card ≃ ↥R,
      Sequenceable.HasTWeakPartialSum t (Fin.append y₁ (fun r ↦ (π r).1)) := by
  classical
  let badAt (i j : Fin (m₁ + R.card + 1)) : Finset (Fin R.card ≃ ↥R) :=
    Finset.univ.filter fun π : Fin R.card ≃ ↥R ↦
      Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) i =
      Sequenceable.prefixSum (Fin.append y₁ (fun r ↦ (π r).1)) j
  let Pairs₁ : Finset (Fin (m₁ + R.card + 1) × Fin (m₁ + R.card + 1)) :=
    Finset.univ.filter fun p ↦ p.1.1 ≤ m₁ ∧ m₁ < p.2.1 ∧ p.2.1 - p.1.1 ≤ t
  let Pairs₂ : Finset (Fin (m₁ + R.card + 1) × Fin (m₁ + R.card + 1)) :=
    Finset.univ.filter fun p ↦
      m₁ < p.1.1 ∧ p.1 < p.2 ∧ 2 ≤ p.2.1 - p.1.1 ∧ p.2.1 - p.1.1 ≤ t
  let Bad₁ : Finset (Fin R.card ≃ ↥R) := Pairs₁.biUnion fun p ↦ badAt p.1 p.2
  let Bad₂ : Finset (Fin R.card ≃ ↥R) := Pairs₂.biUnion fun p ↦ badAt p.1 p.2
  have hPairs₁_card : Pairs₁.card ≤ t ^ 2 := by
    let φ : Fin (m₁ + R.card + 1) × Fin (m₁ + R.card + 1) → ℕ × ℕ :=
      fun p ↦ (m₁ - p.1.1, p.2.1 - (m₁ + 1))
    calc
      Pairs₁.card ≤ (Finset.Ico 0 t ×ˢ Finset.Ico 0 t).card := by
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro p hp
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
          dsimp [φ]
          exact Finset.mem_product.mpr
            ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩,
             Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩⟩
        · intro p hp q hq hEq
          obtain ⟨hp1, hp2, _⟩ := (Finset.mem_filter.mp hp).2
          obtain ⟨hq1, hq2, _⟩ := (Finset.mem_filter.mp hq).2
          have hfst := congrArg Prod.fst hEq
          have hsnd := congrArg Prod.snd hEq
          dsimp [φ] at hfst hsnd
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      _ = t * t := by rw [Finset.card_product, Nat.card_Ico]; simp
      _ = t ^ 2 := (sq t).symm
  have hPairs₂_card : Pairs₂.card ≤ (T.card + t) * t := by
    let φ : Fin (m₁ + R.card + 1) × Fin (m₁ + R.card + 1) → ℕ × ℕ :=
      fun p ↦ (p.1.1 - (m₁ + 1), p.2.1 - p.1.1 - 1)
    have hle_R : Pairs₂.card ≤ (Finset.Ico 0 R.card ×ˢ Finset.Ico 0 t).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro p hp
        obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hp).2
        have hlt : p.1.1 < p.2.1 := h2
        have hp2 := p.2.2
        dsimp [φ]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩,
           Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩⟩
      · intro p hp q hq hEq
        obtain ⟨hp1, hp2, hp3, _⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨hq1, hq2, hq3, _⟩ := (Finset.mem_filter.mp hq).2
        have hltp : p.1.1 < p.2.1 := hp2
        have hltq : q.1.1 < q.2.1 := hq2
        have hfst := congrArg Prod.fst hEq
        have hsnd := congrArg Prod.snd hEq
        dsimp [φ] at hfst hsnd
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hcard_prod : (Finset.Ico 0 R.card ×ˢ Finset.Ico 0 t).card = R.card * t := by
      rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico]; simp
    rw [hcard_prod] at hle_R
    exact hle_R.trans (Nat.mul_le_mul_right t (by omega))
  let Mcard : ℕ := Fintype.card (Fin R.card ≃ ↥R)
  have hBad₁_le : Bad₁.card * T.card ≤ t ^ 2 * Mcard := by
    calc
      Bad₁.card * T.card
          ≤ (∑ p ∈ Pairs₁, (badAt p.1 p.2).card) * T.card :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ Pairs₁, (badAt p.1 p.2).card * T.card := Finset.sum_mul ..
      _ ≤ ∑ _p ∈ Pairs₁, Mcard := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hp).2
            exact bad1_card_bound hRcard p.1 p.2 h1 h2 h3
      _ = Pairs₁.card * Mcard := by simp
      _ ≤ t ^ 2 * Mcard := Nat.mul_le_mul_right _ hPairs₁_card
  have hBad₂_le :
      Bad₂.card * ((T.card - 1) * (T.card - 2)) ≤ (T.card + t) * t * (t * (t - 1)) * Mcard := by
    calc
      Bad₂.card * ((T.card - 1) * (T.card - 2))
          ≤ (∑ p ∈ Pairs₂, (badAt p.1 p.2).card) * ((T.card - 1) * (T.card - 2)) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ Pairs₂, (badAt p.1 p.2).card * ((T.card - 1) * (T.card - 2)) := Finset.sum_mul ..
      _ ≤ ∑ _p ∈ Pairs₂, t * (t - 1) * Mcard := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hp).2
            exact bad2_card_bound hTR hRcard hT p.1 p.2 h1 h2 h3 h4
      _ = Pairs₂.card * (t * (t - 1) * Mcard) := by simp
      _ ≤ (T.card + t) * t * (t * (t - 1) * Mcard) := Nat.mul_le_mul_right _ hPairs₂_card
      _ = (T.card + t) * t * (t * (t - 1)) * Mcard := by ring
  let W : ℕ := (T.card - 1) * (T.card - 2)
  have hW_pos : 0 < T.card * W := by
    have hTge : 22 ≤ T.card := by
      have : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht
      have : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht
      omega
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hM_pos : 0 < Mcard := by
    have : Nonempty (Fin R.card ≃ ↥R) :=
      ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm⟩
    exact Fintype.card_pos
  have harith : t ^ 2 * W + (T.card + t) * t * (t * (t - 1)) * T.card < T.card * W := by
    have h := arith_prob_bound ht
    simpa only [← hTcard] using h
  have hsum_lt : (Bad₁.card + Bad₂.card) * (T.card * W) < Mcard * (T.card * W) := by
    calc
      (Bad₁.card + Bad₂.card) * (T.card * W)
          = (Bad₁.card * T.card) * W + (Bad₂.card * W) * T.card := by ring
      _ ≤ (t ^ 2 * Mcard) * W + ((T.card + t) * t * (t * (t - 1)) * Mcard) * T.card :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hBad₁_le) (Nat.mul_le_mul_right _ hBad₂_le)
      _ = (t ^ 2 * W + (T.card + t) * t * (t * (t - 1)) * T.card) * Mcard := by ring
      _ < (T.card * W) * Mcard := Nat.mul_lt_mul_of_pos_right harith hM_pos
      _ = Mcard * (T.card * W) := mul_comm ..
  have hcard_lt : Bad₁.card + Bad₂.card < Mcard := Nat.lt_of_mul_lt_mul_right hsum_lt
  have hunion_lt : (Bad₁ ∪ Bad₂).card < (Finset.univ : Finset (Fin R.card ≃ ↥R)).card := by
    rw [Finset.card_univ]
    exact (Finset.card_union_le Bad₁ Bad₂).trans_lt hcard_lt
  have hrem_pos : 0 < (Finset.univ \ (Bad₁ ∪ Bad₂) : Finset (Fin R.card ≃ ↥R)).card := by
    have hsub := Finset.card_le_card_sdiff_add_card
      (s := (Finset.univ : Finset (Fin R.card ≃ ↥R))) (t := Bad₁ ∪ Bad₂)
    omega
  obtain ⟨π, hπmem⟩ := Finset.card_pos.mp hrem_pos
  have hπ_not : π ∉ Bad₁ ∪ Bad₂ := (Finset.mem_sdiff.mp hπmem).2
  have hπ₁ : π ∉ Bad₁ := fun h ↦ hπ_not (Finset.mem_union_left Bad₂ h)
  have hπ₂ : π ∉ Bad₂ := fun h ↦ hπ_not (Finset.mem_union_right Bad₁ h)
  refine ⟨π, ?_⟩
  rw [Sequenceable.hasTWeakPartialSum_iff]
  intro i j hij hle hEq
  by_cases hj : j.1 ≤ m₁
  · have hi : i.1 ≤ m₁ := by have : i.1 < j.1 := hij; omega
    let i' : Fin (m₁ + 1) := ⟨i.1, Nat.lt_succ_of_le hi⟩
    let j' : Fin (m₁ + 1) := ⟨j.1, Nat.lt_succ_of_le hj⟩
    have hiL := Sequenceable.prefixSum_append_left y₁ (fun r ↦ (π r).1) i'
    have hjL := Sequenceable.prefixSum_append_left y₁ (fun r ↦ (π r).1) j'
    have hi_idx : (⟨i'.1, Nat.lt_of_lt_of_le i'.2
        (Nat.add_le_add_right (Nat.le_add_right m₁ R.card) 1)⟩ :
        Fin (m₁ + R.card + 1)) = i := rfl
    have hj_idx : (⟨j'.1, Nat.lt_of_lt_of_le j'.2
        (Nat.add_le_add_right (Nat.le_add_right m₁ R.card) 1)⟩ :
        Fin (m₁ + R.card + 1)) = j := rfl
    rw [hi_idx] at hiL
    rw [hj_idx] at hjL
    rw [hiL, hjL] at hEq
    exact (Sequenceable.hasTWeakPartialSum_iff t y₁).mp hy₁ i' j' hij hle hEq
  · have hmj : m₁ < j.1 := Nat.lt_of_not_ge hj
    by_cases hi : i.1 ≤ m₁
    · have hp : (i, j) ∈ Pairs₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hmj, hle⟩
      have hbad : π ∈ badAt i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
      exact hπ₁ (Finset.mem_biUnion.mpr ⟨(i, j), hp, hbad⟩)
    · have hmi : m₁ < i.1 := Nat.lt_of_not_ge hi
      by_cases hdiff : j.1 - i.1 = 1
      · let r : Fin R.card := ⟨i.1 - m₁, by omega⟩
        have hiR := Sequenceable.prefixSum_append_right y₁ (fun r ↦ (π r).1) r.castSucc
        have hjR := Sequenceable.prefixSum_append_right y₁ (fun r ↦ (π r).1) r.succ
        have hi_idx : (⟨m₁ + r.castSucc.1, by omega⟩ : Fin (m₁ + R.card + 1)) = i := by
          ext; change m₁ + (i.1 - m₁) = i.1; omega
        have hj_idx : (⟨m₁ + r.succ.1, by omega⟩ : Fin (m₁ + R.card + 1)) = j := by
          ext; change m₁ + (i.1 - m₁ + 1) = j.1; omega
        rw [hi_idx] at hiR
        rw [hj_idx] at hjR
        rw [hiR, hjR, Sequenceable.prefixSum_succ] at hEq
        have hstep := add_left_cancel hEq
        have hzero : (π r).1 = 0 :=
          (add_left_cancel (a := Sequenceable.prefixSum (fun s ↦ (π s).1) r.castSucc)
            (by simpa using hstep)).symm
        exact hR0 (hzero ▸ (π r).2)
      · have h2 : 2 ≤ j.1 - i.1 := by have : i.1 < j.1 := hij; omega
        have hp : (i, j) ∈ Pairs₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi, hij, h2, hle⟩
        have hbad : π ∈ badAt i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
        exact hπ₂ (Finset.mem_biUnion.mpr ⟨(i, j), hp, hbad⟩)

end DoubleCounting

/-! ### 3. Main Extension Proposition and Asymptotic Theorems -/

section MainResults

/-- Given `t : ℕ`, there exists `K : ℕ` such that any $t$-weak multiset sequencing `y : Fin m → G`
of `M` in an arbitrary additive group `G` can be extended by an ordering `b` of any finite subset
`S ⊆ G \ {0}` with `K ≤ S.card` to obtain a $t$-weak multiset sequencing of `M + S.val`. -/
theorem prop_fix3 (t : ℕ) :
    ∃ K : ℕ, ∀ {G : Type*} [AddGroup G] {M : Multiset G} {m : ℕ} {y : Fin m → G},
      Sequenceable.IsAddTWeakMultisetSequencing t M y →
      ∀ {S : Finset G}, (0 : G) ∉ S → K ≤ S.card →
      ∃ b : Fin S.card → G, Function.Injective b ∧ (∀ j, b j ∈ S) ∧
        Sequenceable.IsAddTWeakMultisetSequencing t (M + S.val) (Fin.append y b) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨0, fun {G} _ {M m y} hy {S} _ _ ↦ ?_⟩
    classical
    let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let b : Fin S.card → G := fun j ↦ (e j).1
    have hbinj : Function.Injective b := Subtype.val_injective.comp e.injective
    have hbmem : ∀ j, b j ∈ S := fun j ↦ (e j).2
    refine ⟨b, hbinj, hbmem, (Sequenceable.isAddTWeakMultisetSequencing_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [list_ofFn_append, ← Multiset.coe_add, hy.multiset_eq,
        multiset_ofFn_eq_val_of_inj hbinj hbmem]
    · exact Sequenceable.hasTWeakPartialSum_zero _
  · let ℓ : ℕ := 2 * t ^ 4 + 10 * t ^ 2 + 10
    let N : ℕ := ℓ + (t - 1)
    obtain ⟨K₀, hK₀⟩ := prop_ramsey t ℓ
    refine ⟨max (K₀ + 1) N, fun {G} _ {M m y} hy {S} hS hK ↦ ?_⟩
    classical
    have hSK₀ : K₀ < S.card := lt_of_lt_of_le (Nat.lt_succ_self K₀) ((le_max_left _ _).trans hK)
    have hSN : N ≤ S.card := (le_max_right _ _).trans hK
    obtain ⟨T₀, hT₀S, hℓT₀, hT₀⟩ := hK₀ S hSK₀
    obtain ⟨T, hTT₀, hTcard⟩ := Finset.exists_subset_card_eq hℓT₀
    have hTS : T ⊆ S := hTT₀.trans hT₀S
    have hT : ∀ L : List G, L.Nodup → (∀ x ∈ L, x ∈ T) →
        1 ≤ L.length → L.length ≤ t → L.sum ≠ 0 :=
      fun L hnd hL h1 ht' ↦ hT₀ L hnd (fun x hx ↦ hTT₀ (hL x hx)) h1 ht'
    let U : Finset G := S \ T
    have hU0 : (0 : G) ∉ U := fun h ↦ hS (Finset.mem_sdiff.mp h).1
    have hUcard : U.card = S.card - ℓ := by
      rw [Finset.card_sdiff_of_subset hTS, hTcard]
    have htU : t - 1 ≤ U.card := by dsimp [N] at hSN; omega
    let h : ℕ := U.card - (t - 1)
    obtain ⟨U', hU'U, hU'card, b₁, hb₁_inj, hb₁_mem, hy₁⟩ :=
      prop_fix2 hy hU0 (by omega : h + (t - 1) ≤ U.card)
    let R : Finset G := S \ U'
    have hU'S : U' ⊆ S := hU'U.trans Finset.sdiff_subset
    have hR0 : (0 : G) ∉ R := fun h ↦ hS (Finset.mem_sdiff.mp h).1
    have hTR : T ⊆ R := fun x hxT ↦
      Finset.mem_sdiff.mpr ⟨hTS hxT, fun hxU' ↦ (Finset.mem_sdiff.mp (hU'U hxU')).2 hxT⟩
    have hRcard : R.card = T.card + (t - 1) := by
      rw [Finset.card_sdiff_of_subset hU'S, hU'card, hTcard]
      omega
    obtain ⟨π, hweak⟩ :=
      exists_perm_extend_of_zeroSumFree ht hy₁.hasTWeakPartialSum hR0 hTR hTcard hRcard hT
    have hScard : S.card = h + R.card := by
      rw [Finset.card_sdiff_of_subset hU'S, hU'card]
      omega
    let b₂ : Fin R.card → G := fun r ↦ (π r).1
    let b : Fin S.card → G := fun k ↦ Fin.append b₁ b₂ ⟨k.1, by omega⟩
    have hbinj : Function.Injective b := by
      intro i₁ i₂ hEq
      dsimp [b] at hEq
      by_cases h1 : i₁.1 < h <;> by_cases h2 : i₂.1 < h
      · have hL : Fin.append b₁ b₂ ⟨i₁.1, by omega⟩ = b₁ ⟨i₁.1, h1⟩ := by
          have : (⟨i₁.1, by omega⟩ : Fin (h + R.card)) = Fin.castAdd R.card ⟨i₁.1, h1⟩ := rfl
          rw [this, Fin.append_left]
        have hR : Fin.append b₁ b₂ ⟨i₂.1, by omega⟩ = b₁ ⟨i₂.1, h2⟩ := by
          have : (⟨i₂.1, by omega⟩ : Fin (h + R.card)) = Fin.castAdd R.card ⟨i₂.1, h2⟩ := rfl
          rw [this, Fin.append_left]
        rw [hL, hR] at hEq
        have hv := congrArg Fin.val (hb₁_inj hEq)
        exact Fin.ext hv
      · exfalso
        have hL : Fin.append b₁ b₂ ⟨i₁.1, by omega⟩ = b₁ ⟨i₁.1, h1⟩ := by
          have : (⟨i₁.1, by omega⟩ : Fin (h + R.card)) = Fin.castAdd R.card ⟨i₁.1, h1⟩ := rfl
          rw [this, Fin.append_left]
        have hR : Fin.append b₁ b₂ ⟨i₂.1, by omega⟩ = b₂ ⟨i₂.1 - h, by omega⟩ := by
          have : (⟨i₂.1, by omega⟩ : Fin (h + R.card)) =
              Fin.natAdd h ⟨i₂.1 - h, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right]
        rw [hL, hR] at hEq
        have hmemU' : b₂ ⟨i₂.1 - h, by omega⟩ ∈ U' := hEq ▸ hb₁_mem ⟨i₁.1, h1⟩
        exact (Finset.mem_sdiff.mp (π ⟨i₂.1 - h, by omega⟩).2).2 hmemU'
      · exfalso
        have hL : Fin.append b₁ b₂ ⟨i₁.1, by omega⟩ = b₂ ⟨i₁.1 - h, by omega⟩ := by
          have : (⟨i₁.1, by omega⟩ : Fin (h + R.card)) =
              Fin.natAdd h ⟨i₁.1 - h, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right]
        have hR : Fin.append b₁ b₂ ⟨i₂.1, by omega⟩ = b₁ ⟨i₂.1, h2⟩ := by
          have : (⟨i₂.1, by omega⟩ : Fin (h + R.card)) = Fin.castAdd R.card ⟨i₂.1, h2⟩ := rfl
          rw [this, Fin.append_left]
        rw [hL, hR] at hEq
        have hmemU' : b₂ ⟨i₁.1 - h, by omega⟩ ∈ U' := hEq.symm ▸ hb₁_mem ⟨i₂.1, h2⟩
        exact (Finset.mem_sdiff.mp (π ⟨i₁.1 - h, by omega⟩).2).2 hmemU'
      · have hL : Fin.append b₁ b₂ ⟨i₁.1, by omega⟩ = b₂ ⟨i₁.1 - h, by omega⟩ := by
          have : (⟨i₁.1, by omega⟩ : Fin (h + R.card)) =
              Fin.natAdd h ⟨i₁.1 - h, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right]
        have hR : Fin.append b₁ b₂ ⟨i₂.1, by omega⟩ = b₂ ⟨i₂.1 - h, by omega⟩ := by
          have : (⟨i₂.1, by omega⟩ : Fin (h + R.card)) =
              Fin.natAdd h ⟨i₂.1 - h, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right]
        rw [hL, hR] at hEq
        have hv := congrArg Fin.val (π.injective (Subtype.ext hEq))
        dsimp at hv
        exact Fin.ext (by omega)
    have hbmem : ∀ j, b j ∈ S := by
      intro j
      dsimp [b]
      by_cases hj : j.1 < h
      · have hL : Fin.append b₁ b₂ ⟨j.1, by omega⟩ = b₁ ⟨j.1, hj⟩ := by
          have : (⟨j.1, by omega⟩ : Fin (h + R.card)) = Fin.castAdd R.card ⟨j.1, hj⟩ := rfl
          rw [this, Fin.append_left]
        rw [hL]
        exact hU'S (hb₁_mem _)
      · have hR : Fin.append b₁ b₂ ⟨j.1, by omega⟩ = b₂ ⟨j.1 - h, by omega⟩ := by
          have : (⟨j.1, by omega⟩ : Fin (h + R.card)) =
              Fin.natAdd h ⟨j.1 - h, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right]
        rw [hR]
        exact (Finset.mem_sdiff.mp (π ⟨j.1 - h, by omega⟩).2).1
    refine ⟨b, hbinj, hbmem, (Sequenceable.isAddTWeakMultisetSequencing_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [list_ofFn_append, ← Multiset.coe_add, hy.multiset_eq,
        multiset_ofFn_eq_val_of_inj hbinj hbmem]
    · refine hasTWeakPartialSum_cast (by omega : m + S.card = m + h + R.card) (fun k hk ↦ ?_) hweak
      by_cases hkm : k < m
      · have h1 : Fin.append y b ⟨k, hk⟩ = y ⟨k, hkm⟩ := by
          have : (⟨k, hk⟩ : Fin (m + S.card)) = Fin.castAdd S.card ⟨k, hkm⟩ := rfl
          rw [this, Fin.append_left]
        have h2 : Fin.append (Fin.append y b₁) b₂ ⟨k, by omega⟩ = y ⟨k, hkm⟩ := by
          have : (⟨k, by omega⟩ : Fin (m + h + R.card)) =
              Fin.castAdd R.card (Fin.castAdd h ⟨k, hkm⟩) := rfl
          rw [this, Fin.append_left, Fin.append_left]
        exact h1.trans h2.symm
      · by_cases hkmh : k < m + h
        · have h1 : Fin.append y b ⟨k, hk⟩ = b₁ ⟨k - m, by omega⟩ := by
            have hk1 : (⟨k, hk⟩ : Fin (m + S.card)) =
                Fin.natAdd m ⟨k - m, by omega⟩ := Fin.ext (by simp; omega)
            have hk2 : (⟨(⟨k - m, by omega⟩ : Fin S.card).1, by omega⟩ : Fin (h + R.card)) =
                Fin.castAdd R.card ⟨k - m, by omega⟩ := rfl
            rw [hk1, Fin.append_right]
            dsimp [b]
            rw [hk2, Fin.append_left]
          have h2 : Fin.append (Fin.append y b₁) b₂ ⟨k, by omega⟩ = b₁ ⟨k - m, by omega⟩ := by
            have hk1 : (⟨k, by omega⟩ : Fin (m + h + R.card)) =
                Fin.castAdd R.card (Fin.natAdd m ⟨k - m, by omega⟩) :=
              Fin.ext (by simp; omega)
            rw [hk1, Fin.append_left, Fin.append_right]
          exact h1.trans h2.symm
        · have h1 : Fin.append y b ⟨k, hk⟩ = b₂ ⟨k - (m + h), by omega⟩ := by
            have hk1 : (⟨k, hk⟩ : Fin (m + S.card)) =
                Fin.natAdd m ⟨k - m, by omega⟩ := Fin.ext (by simp; omega)
            have hk2 : (⟨(⟨k - m, by omega⟩ : Fin S.card).1, by omega⟩ : Fin (h + R.card)) =
                Fin.natAdd h ⟨k - (m + h), by omega⟩ := Fin.ext (by simp; omega)
            rw [hk1, Fin.append_right]
            dsimp [b]
            rw [hk2, Fin.append_right]
          have h2 : Fin.append (Fin.append y b₁) b₂ ⟨k, by omega⟩ =
              b₂ ⟨k - (m + h), by omega⟩ := by
            have hk1 : (⟨k, by omega⟩ : Fin (m + h + R.card)) =
                Fin.natAdd (m + h) ⟨k - (m + h), by omega⟩ := Fin.ext (by simp; omega)
            rw [hk1, Fin.append_right]
          exact h1.trans h2.symm

/-- Every finite subset `S ⊆ G \ {0}` of size at least `K(t)` in an arbitrary additive group `G`
is additively $t$-weakly subset-sequenceable. -/
theorem thm_main1 (t : ℕ) :
    ∃ K : ℕ, ∀ {G : Type*} [AddGroup G] (S : Finset G),
      (0 : G) ∉ S → K ≤ S.card → Sequenceable.IsAddTWeakSubsetSequenceable t (S : Set G) := by
  obtain ⟨K, hK⟩ := prop_fix3 t
  refine ⟨K, fun {G} _ S hS hKS ↦ ?_⟩
  have h0 :
      Sequenceable.IsAddTWeakMultisetSequencing t (0 : Multiset G) (Fin.elim0 : Fin 0 → G) := by
    refine (Sequenceable.isAddTWeakMultisetSequencing_iff _ _ _).mpr ⟨by simp, ?_⟩
    rw [Sequenceable.hasTWeakPartialSum_iff]
    intro i j hij
    have hlt : i.1 < j.1 := hij
    omega
  obtain ⟨b, -, -, hb⟩ := hK h0 hS hKS
  rw [zero_add] at hb
  exact (Sequenceable.isAddTWeakSubsetSequenceable_coe_iff_multiset t S).mpr
    ((Sequenceable.isAddTWeakMultisetSequenceable_iff t S.val).mpr ⟨0 + S.card, _, hb⟩)

/-- Every zero-free multiset `M` in a finite additive group `G` whose prime divisors all exceed
`t` is additively $t$-weakly multiset-sequenceable whenever `M.toFinset.card` is sufficiently large
with respect to `t`. -/
theorem thm_mainII (t : ℕ) :
    ∃ K : ℕ, ∀ {G : Type*} [AddGroup G] [Finite G] [DecidableEq G],
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G → t < p) →
      ∀ (M : Multiset G), (0 : G) ∉ M → K ≤ M.toFinset.card →
        Sequenceable.IsAddTWeakMultisetSequenceable t M := by
  obtain ⟨K₃, hK₃⟩ := prop_fix3 t
  refine ⟨max (2 * t ^ 2 + 1) (K₃ + t ^ 2), fun {G} _ _ _ hp M hM hKM ↦ ?_⟩
  let S : Finset G := M.toFinset
  let M₁ : Multiset G := M - S.val
  have hSle : S.val ≤ M := Multiset.dedup_le M
  have hMsplit : M₁ + S.val = M := tsub_add_cancel_of_le hSle
  have hM₁0 : (0 : G) ∉ M₁ := fun h ↦ hM (Multiset.mem_of_le (Multiset.sub_le_self M S.val) h)
  have hS0 : (0 : G) ∉ S.val := by simpa [S] using hM
  have hScard : 2 * t ^ 2 < S.val.toFinset.card := by
    have hcard_eq : S.val.toFinset.card = S.card := by
      rw [← Finset.card_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr S.nodup,
        Finset.card_val]
    rw [hcard_eq]
    exact lt_of_lt_of_le (by omega) ((le_max_left _ _).trans hKM)
  obtain ⟨M₃, hM₁M₃, hM₃le, hdiff, hseq⟩ := prop_fix1 hp M₁ S.val hM₁0 hS0 hScard
  obtain ⟨m, y, hy⟩ := (Sequenceable.isAddTWeakMultisetSequenceable_iff t M₃).mp hseq
  rw [hMsplit] at hM₃le
  let D : Multiset G := M - M₃
  have hM₃D : M₃ + D = M := add_tsub_cancel_of_le hM₃le
  have hSD : (M₃ - M₁) + D = S.val := by
    have h1 : M₁ + ((M₃ - M₁) + D) = M₁ + S.val := by
      rw [← add_assoc, add_tsub_cancel_of_le hM₁M₃, hM₃D, hMsplit]
    exact add_left_cancel h1
  have hDleS : D ≤ S.val := by
    rw [← hSD]
    exact Multiset.le_add_left D (M₃ - M₁)
  have hDnd : D.Nodup := Multiset.nodup_of_le hDleS S.nodup
  let U : Finset G := ⟨D, hDnd⟩
  have hU0 : (0 : G) ∉ U := fun h ↦ hM (Multiset.mem_of_le (Multiset.sub_le_self M M₃) h)
  have hUcard : K₃ ≤ U.card := by
    have hcard_eq : (M₃ - M₁).card + U.card = S.card := by
      change (M₃ - M₁).card + D.card = S.val.card
      rw [← Multiset.card_add, hSD]
    have hKM' : K₃ + t ^ 2 ≤ S.card := (le_max_right _ _).trans hKM
    omega
  obtain ⟨b, -, -, hb⟩ := hK₃ hy hU0 hUcard
  have hMU : M₃ + U.val = M := hM₃D
  rw [hMU] at hb
  exact (Sequenceable.isAddTWeakMultisetSequenceable_iff t M).mpr ⟨m + U.card, Fin.append y b, hb⟩

end MainResults

end Papers.arxiv_2403_06781
