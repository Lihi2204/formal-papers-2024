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

public import Papers.arxiv_2403_06781.WalkTwoElem
public import Papers.arxiv_2403_06781.ProbabilisticExt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Weak BHR Conjecture for Large Multisets

Formalization of the main Weak Buratti--Horak--Rosa (BHR) theorem and joint non-vacuity
witnesses from Simone Costa, *Weak multiset sequenceability and weak BHR conjecture*
(`arXiv:2403.06781`), under standard Lean axioms:

1. `thm_walk3`: in any finite additive group `G` (not necessarily abelian) whose prime divisors
   all exceed `t * (2 * t + 1)`, every sufficiently large zero-free multiset `M` admits a
   $t$-weak multiset realization `w : Fin (M.card + 1) → G`.
2. `exists_nonabelian_joint_witness`: for every `t, K : ℕ`, there exist a finite non-abelian
   additive group `G` (realized via a finite Heisenberg group of order `p ^ 3`) whose prime
   divisors all exceed `t * (2 * t + 1)` and a zero-free multiset `M : Multiset G` with both
   `K ≤ M.toFinset.card` and `K ≤ M.card`.
3. `concrete_prop_walk2_witness_zmod_seven`: concrete numerical witness at `t = 1` in `ZMod 7`.

## Main declarations

- `Papers.arxiv_2403_06781.thm_walk3`
- `Papers.arxiv_2403_06781.exists_nonabelian_joint_witness`
- `Papers.arxiv_2403_06781.concrete_prop_walk2_witness_zmod_seven`

## Source correspondence

- `main.tex`: Section 3, Theorem `\label{walk3}` (`thm_walk3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_06781

/-! ### 1. Multiset Decomposition and Sequential Walk Gluing -/

section WalkThree

private lemma multiset_eq_sum_replicate {G : Type*} [DecidableEq G] (M : Multiset G) :
    M = ∑ x ∈ M.toFinset, Multiset.replicate (M.count x) x := by
  ext y
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases hy : y ∈ M.toFinset
  · rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      simp [hxy]
    · intro hny
      exact absurd hy hny
  · rw [Finset.sum_eq_zero]
    · exact Multiset.count_eq_zero.mpr (by simpa using hy)
    · intro x hx
      have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
      simp [hxy]

private lemma card_map_replicate_sum {G : Type*} (L : List G) (μ : G → ℕ) :
    (L.map fun x ↦ Multiset.replicate (μ x) x).sum.card = (L.map μ).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

private lemma isTWeakMultisetRealization_cast {G : Type*} [AddGroup G] {t : ℕ} {a₁ : G}
    {M₁ M₂ : Multiset G} {N₁ N₂ : ℕ} (hM : M₁ = M₂) (hN : N₁ = N₂)
    {w : Fin (N₁ + 1) → G} (hw : IsTWeakMultisetRealization t M₁ w)
    (hfirst : ∀ i : Fin N₁, i.1 < t → -(w i.castSucc) + w i.succ = a₁)
    (hlast : ∀ i : Fin N₁, N₁ - t ≤ i.1 → -(w i.castSucc) + w i.succ = a₁)
    (hw0 : w 0 = 0) :
    ∃ w' : Fin (N₂ + 1) → G,
      IsTWeakMultisetRealization t M₂ w' ∧
      (∀ i : Fin N₂, i.1 < t → -(w' i.castSucc) + w' i.succ = a₁) ∧
      (∀ i : Fin N₂, N₂ - t ≤ i.1 → -(w' i.castSucc) + w' i.succ = a₁) ∧
      w' 0 = 0 := by
  subst hM
  subst hN
  exact ⟨w, hw, hfirst, hlast, hw0⟩

private lemma isTWeakMultisetRealization_of_eq {G : Type*} [AddGroup G] {t : ℕ}
    {M₁ M₂ : Multiset G} {N₁ N₂ : ℕ} (hM : M₁ = M₂) (hN : N₁ = N₂)
    {w : Fin (N₁ + 1) → G} (hw : IsTWeakMultisetRealization t M₁ w) :
    ∃ w' : Fin (N₂ + 1) → G, IsTWeakMultisetRealization t M₂ w' := by
  subst hM
  subst hN
  exact ⟨w, hw⟩

private lemma walkGlue_first_steps {G : Type*} [AddGroup G] {t ℓ₁ ℓ₂ : ℕ}
    {w₁ : Fin (ℓ₁ + 1) → G} {w₂ : Fin (ℓ₂ + 1) → G} {a₁ : G}
    (ht₁ : t ≤ ℓ₁)
    (hfirst₁ : ∀ i : Fin ℓ₁, i.1 < t → -(w₁ i.castSucc) + w₁ i.succ = a₁) :
    ∀ i : Fin (ℓ₁ + ℓ₂), i.1 < t →
      -(walkGlue w₁ w₂ i.castSucc) + walkGlue w₁ w₂ i.succ = a₁ := by
  intro i hi
  let j : Fin ℓ₁ := ⟨i.1, lt_of_lt_of_le hi ht₁⟩
  have hL : walkGlue w₁ w₂ i.castSucc = w₁ j.castSucc :=
    (congrArg (walkGlue w₁ w₂) (Fin.ext rfl)).trans (walkGlue_left w₁ w₂ j.castSucc)
  have hR : walkGlue w₁ w₂ i.succ = w₁ j.succ :=
    (congrArg (walkGlue w₁ w₂) (Fin.ext rfl)).trans (walkGlue_left w₁ w₂ j.succ)
  rw [hL, hR]
  exact hfirst₁ j hi

private lemma walkGlue_last_steps {G : Type*} [AddGroup G] {t ℓ₁ ℓ₂ : ℕ}
    {w₁ : Fin (ℓ₁ + 1) → G} {w₂ : Fin (ℓ₂ + 1) → G} {a₁ : G}
    (hw₂0 : w₂ 0 = 0) (ht₂ : t ≤ ℓ₂)
    (hlast₂ : ∀ i : Fin ℓ₂, ℓ₂ - t ≤ i.1 → -(w₂ i.castSucc) + w₂ i.succ = a₁) :
    ∀ i : Fin (ℓ₁ + ℓ₂), ℓ₁ + ℓ₂ - t ≤ i.1 →
      -(walkGlue w₁ w₂ i.castSucc) + walkGlue w₁ w₂ i.succ = a₁ := by
  intro i hi
  have hi_ge : ℓ₁ ≤ i.1 := by omega
  let r : Fin ℓ₂ := ⟨i.1 - ℓ₁, by omega⟩
  have hc : (⟨ℓ₁ + r.castSucc.1, by omega⟩ : Fin (ℓ₁ + ℓ₂ + 1)) = i.castSucc :=
    Fin.ext (by dsimp [r]; omega)
  have hs : (⟨ℓ₁ + r.succ.1, by omega⟩ : Fin (ℓ₁ + ℓ₂ + 1)) = i.succ :=
    Fin.ext (by dsimp [r]; omega)
  have hL : walkGlue w₁ w₂ i.castSucc = w₁ (Fin.last ℓ₁) + w₂ r.castSucc := by
    rw [← hc]
    exact walkGlue_right w₁ w₂ hw₂0 r.castSucc
  have hR : walkGlue w₁ w₂ i.succ = w₁ (Fin.last ℓ₁) + w₂ r.succ := by
    rw [← hs]
    exact walkGlue_right w₁ w₂ hw₂0 r.succ
  rw [hL, hR]
  have hdiff : -(w₁ (Fin.last ℓ₁) + w₂ r.castSucc) + (w₁ (Fin.last ℓ₁) + w₂ r.succ) =
      -(w₂ r.castSucc) + w₂ r.succ := by
    simp [neg_add_rev, add_assoc]
  rw [hdiff]
  exact hlast₂ r (by dsimp [r]; omega)

private lemma glue_list_walk2 {G : Type*} [AddGroup G] [Finite G] {t : ℕ}
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → t * (2 * t + 1) < p)
    {a₁ : G} (ha₁ : a₁ ≠ 0) (μ : G → ℕ) :
    ∀ (L : List G), L ≠ [] → (∀ x ∈ L, x ≠ 0) → ∀ k : ℕ, 2 * t * L.length ≤ k →
      ∃ w : Fin (k + (L.map μ).sum + 1) → G,
        IsTWeakMultisetRealization t
          (Multiset.replicate k a₁ + (L.map fun x ↦ Multiset.replicate (μ x) x).sum) w ∧
        (∀ i : Fin (k + (L.map μ).sum), i.1 < t → -(w i.castSucc) + w i.succ = a₁) ∧
        (∀ i : Fin (k + (L.map μ).sum),
          k + (L.map μ).sum - t ≤ i.1 → -(w i.castSucc) + w i.succ = a₁) ∧
        w 0 = 0 := by
  intro L
  induction L with
  | nil =>
    intro hne
    exact absurd rfl hne
  | cons a₂ L' ih =>
    intro _ hmem k hk
    by_cases hL' : L' = []
    · subst hL'
      have hk' : 2 * t ≤ k := by simpa using hk
      obtain ⟨w, hw, hfirst, hlast, hw0⟩ :=
        prop_walk2_zero (l₂ := μ a₂) ha₁ (hmem a₂ (by simp)) hk' hp
      exact isTWeakMultisetRealization_cast (by simp) (by simp) hw hfirst hlast hw0
    · have hL'_pos : 1 ≤ L'.length := List.length_pos_iff_ne_nil.mpr hL'
      have hlen : (a₂ :: L').length = L'.length + 1 := List.length_cons
      rw [hlen, Nat.mul_succ] at hk
      have hk_rem : 2 * t * L'.length ≤ k - 2 * t := by omega
      obtain ⟨w₁, hw₁, hfirst₁, hlast₁, hw₁0⟩ :=
        prop_walk2_zero ha₁ (hmem a₂ (by simp)) (le_refl (2 * t)) hp
      obtain ⟨w₂, hw₂, hfirst₂, hlast₂, hw₂0⟩ :=
        ih hL' (fun x hx ↦ hmem x (List.mem_cons_of_mem a₂ hx)) (k - 2 * t) hk_rem
      let w := walkGlue w₁ w₂
      have hw₁' := (isTWeakMultisetRealization_iff t _ _).mp hw₁
      have hw₂' := (isTWeakMultisetRealization_iff t _ _).mp hw₂
      have ht₁ : t ≤ 2 * t + μ a₂ := by omega
      have ht₂ : t ≤ k - 2 * t + (L'.map μ).sum := by
        have h1 : 2 * t * 1 ≤ 2 * t * L'.length := Nat.mul_le_mul_left (2 * t) hL'_pos
        omega
      have hord : ∀ m : ℕ, 1 ≤ m → m ≤ t → m • a₁ ≠ 0 :=
        fun m hm1 hm2 ↦ nsmul_ne_zero_of_prime_dvd_gt hp ha₁ hm1
          (le_trans hm2 (Nat.le_mul_of_pos_right t (by omega)))
      have hw_real : IsTWeakMultisetRealization t
          ((Multiset.replicate (2 * t) a₁ + Multiset.replicate (μ a₂) a₂) +
            (Multiset.replicate (k - 2 * t) a₁ +
              (L'.map fun x ↦ Multiset.replicate (μ x) x).sum)) w :=
        (isTWeakMultisetRealization_iff t _ _).mpr
          ⟨IsMultisetRealization.glue hw₁'.1 hw₂'.1 hw₂0,
           HasTWeakWalk.glue hw₁'.2 hw₂'.2 hw₂0 ht₁ ht₂ hlast₁ hfirst₂ hord⟩
      have hM :
          (Multiset.replicate (2 * t) a₁ + Multiset.replicate (μ a₂) a₂) +
            (Multiset.replicate (k - 2 * t) a₁ +
              (L'.map fun x ↦ Multiset.replicate (μ x) x).sum) =
            Multiset.replicate k a₁ +
              ((a₂ :: L').map fun x ↦ Multiset.replicate (μ x) x).sum := by
        have hk_split : 2 * t + (k - 2 * t) = k := by omega
        calc
          (Multiset.replicate (2 * t) a₁ + Multiset.replicate (μ a₂) a₂) +
              (Multiset.replicate (k - 2 * t) a₁ +
                (L'.map fun x ↦ Multiset.replicate (μ x) x).sum)
              = (Multiset.replicate (2 * t) a₁ + Multiset.replicate (k - 2 * t) a₁) +
                (Multiset.replicate (μ a₂) a₂ +
                  (L'.map fun x ↦ Multiset.replicate (μ x) x).sum) := by ac_rfl
          _ = Multiset.replicate k a₁ +
                ((a₂ :: L').map fun x ↦ Multiset.replicate (μ x) x).sum := by
              rw [← Multiset.replicate_add, hk_split]
              simp
      have hN : (2 * t + μ a₂) + (k - 2 * t + (L'.map μ).sum) = k + ((a₂ :: L').map μ).sum := by
        simp only [List.map_cons, List.sum_cons]
        omega
      refine isTWeakMultisetRealization_cast hM hN hw_real
        (walkGlue_first_steps ht₁ hfirst₁)
        (walkGlue_last_steps hw₂0 ht₂ hlast₂)
        ((walkGlue_zero w₁ w₂).trans hw₁0)

/-- Let `M` be a multiset of nonzero elements of a finite additive group `G` (not necessarily
abelian) whose prime divisors all exceed `t * (2 * t + 1)`. Whenever `M.card` is large enough with
respect to `t`, `M` admits a $t$-weak multiset realization `w : Fin (M.card + 1) → G`. -/
theorem thm_walk3 (t : ℕ) :
    ∃ K : ℕ, ∀ {G : Type*} [AddGroup G] [Finite G],
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G → t * (2 * t + 1) < p) →
      ∀ (M : Multiset G), (0 : G) ∉ M → K ≤ M.card →
        ∃ w : Fin (M.card + 1) → G, IsTWeakMultisetRealization t M w := by
  obtain ⟨K₂, hK₂⟩ := thm_mainII t
  refine ⟨max 1 (K₂ * (2 * K₂ * t + 1)), fun {G} _ _ hp M hM hKM ↦ ?_⟩
  classical
  by_cases hsupp : K₂ ≤ M.toFinset.card
  · have hp' : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → t < p := fun p hprime hdvd ↦
      lt_of_le_of_lt (Nat.le_mul_of_pos_right t (by omega)) (hp p hprime hdvd)
    have hseq := hK₂ hp' M hM hsupp
    obtain ⟨a, ha⟩ := (Sequenceable.isAddTWeakMultisetSequenceable_iff_exists_fin_card t M).mp hseq
    exact ⟨Sequenceable.prefixSum a,
      IsTWeakMultisetRealization.of_isAddTWeakMultisetSequencing ha⟩
  · have hlt_K₂ : M.toFinset.card < K₂ := Nat.lt_of_not_ge hsupp
    have hM_ge1 : 1 ≤ M.card := (le_max_left _ _).trans hKM
    have hM_geK : K₂ * (2 * K₂ * t + 1) ≤ M.card := (le_max_right _ _).trans hKM
    have hS_ne : M.toFinset.Nonempty := by
      rcases Finset.eq_empty_or_nonempty M.toFinset with h0 | hne
      · have hMc : M.card = 0 := by
          rw [← Multiset.toFinset_sum_count_eq M, h0, Finset.sum_empty]
        omega
      · exact hne
    have hpig : ∃ a₁ ∈ M.toFinset, 2 * M.toFinset.card * t < M.count a₁ := by
      by_contra hnone
      push Not at hnone
      have hsum_le : M.card ≤ M.toFinset.card * (2 * M.toFinset.card * t) := by
        rw [← Multiset.toFinset_sum_count_eq M]
        simpa [smul_eq_mul] using Finset.sum_le_card_nsmul M.toFinset (fun a ↦ M.count a)
          (2 * M.toFinset.card * t) hnone
      have h1 : M.toFinset.card ≤ K₂ := hlt_K₂.le
      have hK₂_pos : 1 ≤ K₂ := by omega
      have h2 : M.toFinset.card * (2 * M.toFinset.card * t) ≤ K₂ * (2 * K₂ * t) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 h1))
      nlinarith
    obtain ⟨a₁, ha₁_mem, ha₁_cnt⟩ := hpig
    have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ hM (h0 ▸ Multiset.mem_toFinset.mp ha₁_mem)
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hS_ne.card_pos) with hcard1 | hcard2
    · have hall_eq : ∀ b ∈ M, b = a₁ := by
        intro b hb
        have hb_mem : b ∈ M.toFinset := Multiset.mem_toFinset.mpr hb
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1.symm
        rw [hx, Finset.mem_singleton] at ha₁_mem hb_mem
        exact hb_mem.trans ha₁_mem.symm
      have hMrep : M = Multiset.replicate M.card a₁ := Multiset.eq_replicate_card.mpr hall_eq
      let a : Fin M.card → G := fun _ ↦ a₁
      refine ⟨Sequenceable.prefixSum a,
        (isTWeakMultisetRealization_iff t M _).mpr ⟨?_, ?_⟩⟩
      · refine IsMultisetRealization.of_multiset_eq ?_
        have hof : Multiset.ofList (List.ofFn a) = Multiset.replicate M.card a₁ := by
          change Multiset.ofList (List.ofFn fun _ : Fin M.card ↦ a₁) =
            Multiset.replicate M.card a₁
          rw [List.ofFn_const, Multiset.coe_replicate]
        exact hof.trans hMrep.symm
      · rw [hasTWeakWalk_prefixSum_iff, Sequenceable.hasTWeakPartialSum_iff]
        intro i j hij hle hEq
        have hdiff := Sequenceable.prefixSum_neg_add_eq_list_sum a hij.le
        rw [hEq, neg_add_cancel] at hdiff
        have hsum_ns : (List.ofFn fun r : Fin (j.1 - i.1) ↦ a ⟨i.1 + r.1, by omega⟩).sum =
            (j.1 - i.1) • a₁ := by
          simp [a, List.ofFn_const, List.sum_replicate]
        rw [hsum_ns] at hdiff
        have hij_lt : i.1 < j.1 := hij
        exact nsmul_ne_zero_of_prime_dvd_gt hp ha₁_ne (by omega)
          (le_trans hle (Nat.le_mul_of_pos_right t (by omega))) hdiff.symm
    · let S' : Finset G := M.toFinset.erase a₁
      let L : List G := S'.toList
      have hS'card : S'.card = M.toFinset.card - 1 := Finset.card_erase_of_mem ha₁_mem
      have hL_len : L.length = M.toFinset.card - 1 := by
        rw [Finset.length_toList, hS'card]
      have hL_ne : L ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, hL_len]
        omega
      have hL_mem : ∀ x ∈ L, x ≠ 0 := by
        intro x hx h0
        rw [Finset.mem_toList] at hx
        exact hM (h0 ▸ Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hx))
      have hL_bound : 2 * t * L.length ≤ M.count a₁ := by
        have h1 : L.length ≤ M.toFinset.card := by rw [hL_len]; omega
        nlinarith
      have hM_decomp :
          M = Multiset.replicate (M.count a₁) a₁ +
            (L.map fun x ↦ Multiset.replicate (M.count x) x).sum := by
        have hsum_erase := Finset.add_sum_erase M.toFinset
          (fun x ↦ Multiset.replicate (M.count x) x) ha₁_mem
        rw [← multiset_eq_sum_replicate M] at hsum_erase
        have hlist_sum :
            (∑ x ∈ S', Multiset.replicate (M.count x) x) =
              (L.map fun x ↦ Multiset.replicate (M.count x) x).sum := by
          simp [L]
        rw [← hlist_sum]
        exact hsum_erase.symm
      have hcard_eq : M.count a₁ + (L.map (fun x ↦ M.count x)).sum = M.card := by
        have h1 := congrArg Multiset.card hM_decomp
        rw [Multiset.card_add, Multiset.card_replicate, card_map_replicate_sum] at h1
        exact h1.symm
      obtain ⟨w, hw, -, -, -⟩ :=
        glue_list_walk2 hp ha₁_ne (fun x ↦ M.count x) L hL_ne hL_mem (M.count a₁) hL_bound
      exact isTWeakMultisetRealization_of_eq hM_decomp.symm hcard_eq hw

end WalkThree

/-! ### 2. Non-Abelian Heisenberg Witness and Concrete `ZMod 7` Witness -/

section Witnesses

private structure HeisAdd (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  deriving DecidableEq

private def heisAddEquiv (p : ℕ) : HeisAdd p ≃ ZMod p × ZMod p × ZMod p where
  toFun x := (x.a, x.b, x.c)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeHeisAdd (p : ℕ) [NeZero p] : Fintype (HeisAdd p) :=
  Fintype.ofEquiv _ (heisAddEquiv p).symm

private instance instZeroHeisAdd (p : ℕ) : Zero (HeisAdd p) :=
  ⟨⟨0, 0, 0⟩⟩

private instance instAddHeisAdd (p : ℕ) : Add (HeisAdd p) :=
  ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩

private instance instNegHeisAdd (p : ℕ) : Neg (HeisAdd p) :=
  ⟨fun x ↦ ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

private lemma heisAdd_zero (p : ℕ) : (0 : HeisAdd p) = ⟨0, 0, 0⟩ := rfl

private lemma heisAdd_add {p : ℕ} (x y : HeisAdd p) :
    x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

private lemma heisAdd_neg {p : ℕ} (x : HeisAdd p) :
    -x = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

private instance instAddGroupHeisAdd (p : ℕ) : AddGroup (HeisAdd p) where
  add_assoc x y z := by
    cases x; cases y; cases z
    simp only [heisAdd_add, HeisAdd.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  zero_add x := by
    cases x
    simp [heisAdd_zero, heisAdd_add]
  add_zero x := by
    cases x
    simp [heisAdd_zero, heisAdd_add]
  neg_add_cancel x := by
    cases x
    simp only [heisAdd_neg, heisAdd_add, heisAdd_zero, HeisAdd.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

private lemma natCard_heisAdd (p : ℕ) : Nat.card (HeisAdd p) = p ^ 3 := by
  rw [Nat.card_congr (heisAddEquiv p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

private lemma heisAdd_nonabelian {p : ℕ} (hp : 1 < p) :
    ¬ (∀ x y : HeisAdd p, x + y = y + x) := by
  intro hcomm
  have heq := hcomm ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  have h1 := congrArg HeisAdd.c heq
  rw [heisAdd_add, heisAdd_add] at h1
  dsimp only at h1
  have hc : (1 : ZMod p) = 0 := by simpa using h1
  have hval := congrArg ZMod.val hc
  have : NeZero p := ⟨by omega⟩
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
  omega

/-- For any `t, K : ℕ`, there exist a finite non-abelian additive group `G` whose prime divisors
all exceed `t * (2 * t + 1)` and a zero-free multiset `M : Multiset G` with both
`K ≤ M.toFinset.card` and `K ≤ M.card`. -/
theorem exists_nonabelian_joint_witness (t K : ℕ) :
    ∃ G : Type, Exists fun [AddGroup G] ↦
      Finite G ∧
      ¬ (∀ x y : G, x + y = y + x) ∧
      (∀ q : ℕ, q.Prime → q ∣ Nat.card G → t * (2 * t + 1) < q) ∧
      ∃ M : Multiset G, (0 : G) ∉ M ∧ K ≤ M.card ∧
        ∀ [DecidableEq G], K ≤ M.toFinset.card := by
  obtain ⟨p, hge, hp_prime⟩ := Nat.exists_infinite_primes (max K (t * (2 * t + 1)) + 1)
  have hKp : K < p := by omega
  have htp : t * (2 * t + 1) < p := by omega
  have hp1 : 1 < p := hp_prime.one_lt
  have : NeZero p := ⟨by omega⟩
  let S : Finset (HeisAdd p) := Finset.univ.erase 0
  let M : Multiset (HeisAdd p) := S.val
  have hScard : S.card = p ^ 3 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_heisAdd]
  have hp3 : p ≤ p ^ 3 := Nat.le_self_pow (by decide) p
  refine ⟨HeisAdd p, inferInstance, inferInstance, heisAdd_nonabelian hp1,
    ?_, M, Finset.notMem_erase 0 Finset.univ, ?_, ?_⟩
  · intro q hq hdvd
    rw [natCard_heisAdd] at hdvd
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hdvd
    rcases (Nat.dvd_prime hp_prime).mp hqp with rfl | rfl
    · exact absurd hq Nat.not_prime_one
    · exact htp
  · have hMcard : M.card = S.card := rfl
    omega
  · intro instDec
    rw [Subsingleton.elim instDec (inferInstance : DecidableEq (HeisAdd p))]
    have htoF : M.toFinset = S := by
      ext x
      simp [M]
    rw [htoF]
    omega

/-- Concrete witness at `t = 1` in `ZMod 7`: `prop_walk2` produces a `1`-weak multiset
realization of `replicate 2 (1 : ZMod 7) + replicate 1 (2 : ZMod 7)` whose first and last steps
equal `1`. -/
theorem concrete_prop_walk2_witness_zmod_seven :
    ∃ w : Fin 4 → ZMod 7,
      IsTWeakMultisetRealization 1
        (Multiset.replicate 2 (1 : ZMod 7) + Multiset.replicate 1 (2 : ZMod 7)) w ∧
      (∀ i : Fin 3, i.1 < 1 → -(w i.castSucc) + w i.succ = (1 : ZMod 7)) ∧
      (∀ i : Fin 3, 2 ≤ i.1 → -(w i.castSucc) + w i.succ = (1 : ZMod 7)) := by
  have hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card (ZMod 7) → 1 * (2 * 1 + 1) < p := by
    intro p hprime hdvd
    rw [Nat.card_zmod] at hdvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with rfl | rfl
    · exact absurd hprime (by decide)
    · decide
  exact prop_walk2 (G := ZMod 7) (t := 1) (l₁ := 2) (l₂ := 1)
    (a₁ := (1 : ZMod 7)) (a₂ := (2 : ZMod 7)) (by decide) (by decide) (by decide) hp

end Witnesses

end Papers.arxiv_2403_06781
