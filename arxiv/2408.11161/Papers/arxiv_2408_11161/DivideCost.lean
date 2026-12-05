module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11161.DivideRouting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal-Cost Partition and `LR` Left-Budget Validity for `DIVIDE_k`

Exact optimal-cost decomposition across the marked pool `M` and the `k` unmarked block pools
`U ∩ S_b`, together with the causal per-value left-direction budget `divideBudget` and its
`ValidLeftBudget` proof for the marked `LR` subroutine of Algorithm `DIVIDE_k` (`main.tex:231-251`)
in Csaba and Nagy-György, *On the Advice Complexity of Online Matching on the Line*
(`arXiv:2408.11161`).

## Main definitions

- `Papers.arxiv_2408_11161.divideBudget`: per-value left-direction budget computed purely from
  servers `s`, parameters `k, N`, and decoded `DivideAdvice`.

## Main results

- `Papers.arxiv_2408_11161.optimalCost_partition_eq`: exact identity
  `optimalCost s_M r_M + ∑ b, optimalCost s_{U,b} r_{U,b} = optimalCost s r`.
- `Papers.arxiv_2408_11161.validLeftBudget_divideBudget`: `divideBudget` satisfies
  `ValidLeftBudget` on the marked subinstance `(s_M, r_M)`.
-/

public section

namespace Papers.arxiv_2408_11161

/-- Left-direction budget `divideBudget` computed purely from `s, k, N, adv` for online `LR`
execution on the marked subinstance `(s_M, r_M)`. -/
noncomputable def divideBudget {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (adv : DivideAdvice k) (x : ℝ) : ℕ := by
  classical
  exact if x ≤ 0 then 0
    else if (N : ℝ) ≤ x then n
    else
      let b := requestBlock s k hk hkn x
      let c := clampRealNat N x
      if hL : 0 < b.1 then
        if 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c < adv.qL ⟨b.1 - 1, by omega⟩ then n
        else if 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c = adv.qL ⟨b.1 - 1, by omega⟩ then
          if hR : b.1 < k - 1 then
            if 0 < adv.mR ⟨b.1, hR⟩ ∧ adv.qR ⟨b.1, hR⟩ = c then
              adv.eOverlap ⟨b.1 - 1, by omega⟩
            else n
          else n
        else if hR : b.1 < k - 1 then
          if x = boundaryMid s k hk hkn ⟨b.1, hR⟩ then
            if adv.bRightZero ⟨b.1, hR⟩ then n else 0
          else 0
        else 0
      else if hR : b.1 < k - 1 then
        if x = boundaryMid s k hk hkn ⟨b.1, hR⟩ then
          if adv.bRightZero ⟨b.1, hR⟩ then n else 0
        else 0
      else 0

/-! ### Sorted `clampNat` coupling and exact optimal-cost partition -/

/-- If two finite integer arrays `a, b : Fin m → ℤ` have the same `clampNat N` distribution, then
their sorted arrays have identical `clampNat N` values at every rank `t : Fin m`. -/
theorem clampNat_sort_eq_of_card_eq {m N : ℕ} (a b : Fin m → ℤ)
    (hcard : ∀ c : ℕ, (Finset.univ.filter fun i ↦ clampNat N (a i) = c).card =
      (Finset.univ.filter fun i ↦ clampNat N (b i) = c).card) :
    let aR : Fin m → ℝ := fun i ↦ (a i : ℝ)
    let bR : Fin m → ℝ := fun i ↦ (b i : ℝ)
    ∀ t : Fin m, clampNat N (a (Tuple.sort aR t)) = clampNat N (b (Tuple.sort bR t)) := by
  classical
  intro aR bR
  let fa : Fin m → ℕ := fun t ↦ clampNat N (a (Tuple.sort aR t))
  let fb : Fin m → ℕ := fun t ↦ clampNat N (b (Tuple.sort bR t))
  have hma : Monotone fa := fun x y hxy ↦ by
    have hle : (a (Tuple.sort aR x) : ℝ) ≤ (a (Tuple.sort aR y) : ℝ) := Tuple.monotone_sort aR hxy
    exact clampNat_monotone N (by exact_mod_cast hle)
  have hmb : Monotone fb := fun x y hxy ↦ by
    have hle : (b (Tuple.sort bR x) : ℝ) ≤ (b (Tuple.sort bR y) : ℝ) := Tuple.monotone_sort bR hxy
    exact clampNat_monotone N (by exact_mod_cast hle)
  have hle_cnt : ∀ c : ℕ,
      (Finset.univ.filter fun t : Fin m ↦ fa t ≤ c).card =
        (Finset.univ.filter fun t : Fin m ↦ fb t ≤ c).card := by
    intro c
    have hsum : ∀ (g : Fin m → ℤ),
        (Finset.univ.filter fun t : Fin m ↦
            clampNat N (g (Tuple.sort (fun i ↦ (g i : ℝ)) t)) ≤ c).card =
        ∑ v ∈ Finset.range (c + 1),
          (Finset.univ.filter fun i : Fin m ↦ clampNat N (g i) = v).card := by
      intro g
      let gR : Fin m → ℝ := fun i ↦ (g i : ℝ)
      have hperm : (Finset.univ.filter fun t : Fin m ↦
            clampNat N (g (Tuple.sort gR t)) ≤ c).card =
          (Finset.univ.filter fun i : Fin m ↦ clampNat N (g i) ≤ c).card := by
        refine Finset.card_bij (fun t _ ↦ Tuple.sort gR t) ?_ ?_ ?_
        · intro t ht; simpa using ht
        · intro t₁ _ t₂ _ h; exact (Tuple.sort gR).injective h
        · intro i hi
          refine ⟨(Tuple.sort gR)⁻¹ i, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.inv_def,
            Equiv.apply_symm_apply] at hi ⊢
          exact hi
      rw [hperm, ← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        exact ⟨fun hle ↦ ⟨clampNat N (g i), by omega, rfl⟩, fun ⟨_, hv, heq⟩ ↦ by omega⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hsum a, hsum b]
    exact Finset.sum_congr rfl fun v _ ↦ hcard v
  intro t
  by_contra hne
  have hlt_contra : ∀ (f₁ f₂ : Fin m → ℕ), Monotone f₁ → Monotone f₂ →
      (∀ c, (Finset.univ.filter fun u ↦ f₁ u ≤ c).card =
        (Finset.univ.filter fun u ↦ f₂ u ≤ c).card) →
      f₁ t < f₂ t → False := by
    intro f₁ f₂ hm₁ hm₂ hcnt hlt
    let c := f₁ t
    have h1 : t.1 + 1 ≤ (Finset.univ.filter fun u : Fin m ↦ f₁ u ≤ c).card := by
      have hsub : (Finset.univ.filter fun u : Fin m ↦ u.1 ≤ t.1) ⊆
          Finset.univ.filter fun u : Fin m ↦ f₁ u ≤ c := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hm₁ (Fin.mk_le_mk.mpr hu)
      have hle := Finset.card_le_card hsub
      have hcard_le := card_filter_fin_le t.2
      omega
    have h2 : (Finset.univ.filter fun u : Fin m ↦ f₂ u ≤ c).card ≤ t.1 := by
      have hsub : (Finset.univ.filter fun u : Fin m ↦ f₂ u ≤ c) ⊆
          Finset.univ.filter fun u : Fin m ↦ u.1 < t.1 := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        by_contra hge
        push Not at hge
        have : f₂ t ≤ f₂ u := hm₂ (Fin.mk_le_mk.mpr hge)
        omega
      have hle := Finset.card_le_card hsub
      have hcard_lt := card_filter_fin_lt (le_of_lt t.2)
      omega
    have := hcnt c
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_contra fa fb hma hmb hle_cnt hlt
  · exact hlt_contra fb fa hmb hma (fun c ↦ (hle_cnt c).symm) hgt

/-- Exact optimal-cost difference between two integer request arrays `a, b : Fin m → ℤ` with equal
`clampNat N` distribution against monotone servers `s` in `[1, N - 1]`. -/
theorem optimalCost_sub_of_clampNat_eq {m N : ℕ} (hN : 2 ≤ N) {s : Fin m → ℝ} (hs : Monotone s)
    (hs1 : ∀ t : Fin m, 1 ≤ s t) (hsN : ∀ t : Fin m, s t ≤ (N : ℝ) - 1)
    (a b : Fin m → ℤ)
    (hcard : ∀ c : ℕ, (Finset.univ.filter fun i ↦ clampNat N (a i) = c).card =
      (Finset.univ.filter fun i ↦ clampNat N (b i) = c).card) :
    let aR : Fin m → ℝ := fun i ↦ (a i : ℝ)
    let bR : Fin m → ℝ := fun i ↦ (b i : ℝ)
    optimalCost s aR - optimalCost s bR =
      ((∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (b i) = 0, (b i : ℝ)) -
       (∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (a i) = 0, (a i : ℝ))) +
      ((∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (a i) = N, (a i : ℝ)) -
       (∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (b i) = N, (b i : ℝ))) := by
  classical
  intro aR bR
  rw [optimalCost_eq_sum_sort hs (r := aR), optimalCost_eq_sum_sort hs (r := bR),
    ← Finset.sum_sub_distrib]
  have hcl : ∀ t : Fin m, clampNat N (a (Tuple.sort aR t)) = clampNat N (b (Tuple.sort bR t)) :=
    clampNat_sort_eq_of_card_eq a b hcard
  have hterm : ∀ t : Fin m,
      |aR (Tuple.sort aR t) - s t| - |bR (Tuple.sort bR t) - s t| =
        (if clampNat N (a (Tuple.sort aR t)) = 0 then
            (b (Tuple.sort bR t) : ℝ) - (a (Tuple.sort aR t) : ℝ)
          else 0) +
        (if clampNat N (a (Tuple.sort aR t)) = N then
            (a (Tuple.sort aR t) : ℝ) - (b (Tuple.sort bR t) : ℝ)
          else 0) := by
    intro t
    have hct := hcl t
    have h1 := hs1 t
    have h2 := hsN t
    by_cases h0 : clampNat N (a (Tuple.sort aR t)) = 0
    · have h0b : clampNat N (b (Tuple.sort bR t)) = 0 := hct.symm.trans h0
      have ha0 : (a (Tuple.sort aR t) : ℝ) ≤ 0 := by
        exact_mod_cast (clampNat_eq_zero_iff (by omega) _).mp h0
      have hb0 : (b (Tuple.sort bR t) : ℝ) ≤ 0 := by
        exact_mod_cast (clampNat_eq_zero_iff (by omega) _).mp h0b
      have hneN : ¬ (clampNat N (a (Tuple.sort aR t)) = N) := by omega
      rw [ite_eq_left h0, ite_eq_right hneN, add_zero]
      have hA : |aR (Tuple.sort aR t) - s t| = s t - (a (Tuple.sort aR t) : ℝ) := by
        rw [abs_of_neg (by dsimp [aR]; linarith)]; dsimp [aR]; ring
      have hB : |bR (Tuple.sort bR t) - s t| = s t - (b (Tuple.sort bR t) : ℝ) := by
        rw [abs_of_neg (by dsimp [bR]; linarith)]; dsimp [bR]; ring
      rw [hA, hB]; ring
    · by_cases htop : clampNat N (a (Tuple.sort aR t)) = N
      · have htopb : clampNat N (b (Tuple.sort bR t)) = N := hct.symm.trans htop
        have haN : (N : ℝ) ≤ (a (Tuple.sort aR t) : ℝ) := by
          exact_mod_cast (clampNat_eq_N_iff (by omega) _).mp htop
        have hbN : (N : ℝ) ≤ (b (Tuple.sort bR t) : ℝ) := by
          exact_mod_cast (clampNat_eq_N_iff (by omega) _).mp htopb
        rw [ite_eq_right h0, ite_eq_left htop, zero_add]
        have hA : |aR (Tuple.sort aR t) - s t| = (a (Tuple.sort aR t) : ℝ) - s t :=
          abs_of_pos (by dsimp [aR]; linarith)
        have hB : |bR (Tuple.sort bR t) - s t| = (b (Tuple.sort bR t) : ℝ) - s t :=
          abs_of_pos (by dsimp [bR]; linarith)
        rw [hA, hB]; ring
      · rw [ite_eq_right h0, ite_eq_right htop, add_zero]
        have hpos_a : 0 < clampNat N (a (Tuple.sort aR t)) := Nat.pos_of_ne_zero h0
        have hlt_a : clampNat N (a (Tuple.sort aR t)) < N :=
          lt_of_le_of_ne (clampNat_le N _) htop
        have hpos_b : 0 < clampNat N (b (Tuple.sort bR t)) := hct ▸ hpos_a
        have hlt_b : clampNat N (b (Tuple.sort bR t)) < N := hct ▸ hlt_a
        have heq : aR (Tuple.sort aR t) = bR (Tuple.sort bR t) := by
          dsimp [aR, bR]
          rw [← clampNat_cast_eq hpos_a hlt_a, hct, clampNat_cast_eq hpos_b hlt_b]
        rw [heq, sub_self]
  rw [Finset.sum_congr rfl (fun t _ ↦ hterm t), Finset.sum_add_distrib]
  have hsum_sort : ∀ (g : Fin m → ℤ) (c : ℕ),
      (∑ t ∈ Finset.univ.filter fun t ↦ clampNat N (g (Tuple.sort (fun i ↦ (g i : ℝ)) t)) = c,
        (g (Tuple.sort (fun i ↦ (g i : ℝ)) t) : ℝ)) =
      ∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (g i) = c, (g i : ℝ) := by
    intro g c
    let gR : Fin m → ℝ := fun i ↦ (g i : ℝ)
    refine Finset.sum_bij (fun t _ ↦ Tuple.sort gR t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht; simpa using ht
    · intro t₁ _ t₂ _ h; exact (Tuple.sort gR).injective h
    · intro i hi
      refine ⟨(Tuple.sort gR)⁻¹ i, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change clampNat N (g (Tuple.sort gR ((Tuple.sort gR)⁻¹ i))) = c
      simpa using hi
  have h0_part :
      (∑ t : Fin m, if clampNat N (a (Tuple.sort aR t)) = 0 then
          (b (Tuple.sort bR t) : ℝ) - (a (Tuple.sort aR t) : ℝ) else 0) =
      (∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (b i) = 0, (b i : ℝ)) -
      (∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (a i) = 0, (a i : ℝ)) := by
    rw [← Finset.sum_filter, Finset.sum_sub_distrib, hsum_sort a 0]
    congr 1
    have hfeq : (Finset.univ.filter fun t : Fin m ↦ clampNat N (a (Tuple.sort aR t)) = 0) =
        Finset.univ.filter fun t : Fin m ↦ clampNat N (b (Tuple.sort bR t)) = 0 := by
      ext t; simp [hcl t]
    rw [hfeq, hsum_sort b 0]
  have hN_part :
      (∑ t : Fin m, if clampNat N (a (Tuple.sort aR t)) = N then
          (a (Tuple.sort aR t) : ℝ) - (b (Tuple.sort bR t) : ℝ) else 0) =
      (∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (a i) = N, (a i : ℝ)) -
      (∑ i ∈ Finset.univ.filter fun i ↦ clampNat N (b i) = N, (b i : ℝ)) := by
    rw [← Finset.sum_filter, Finset.sum_sub_distrib, hsum_sort a N]
    congr 1
    have hfeq : (Finset.univ.filter fun t : Fin m ↦ clampNat N (a (Tuple.sort aR t)) = N) =
        Finset.univ.filter fun t : Fin m ↦ clampNat N (b (Tuple.sort bR t)) = N := by
      ext t; simp [hcl t]
    rw [hfeq, hsum_sort b N]
  rw [h0_part, hN_part]

/-- Restriction of `monotoneMatching r` to any subset `A` and its image `B = A.image π₀`:
the sorted request array of `r|_A` aligns rank-by-rank with `π₀⁻¹ ∘ e_B`, and
`optimalCost (s|_B) (r|_A) = ∑ i ∈ A, |r i - s (π₀ i)|`. -/
theorem monotone_restriction_eq {n : ℕ} {s r : Fin n → ℝ} (hs : Monotone s)
    (A : Finset (Fin n)) :
    let B := A.image (monotoneMatching r)
    have hcard : B.card = A.card :=
      Finset.card_image_of_injective A (monotoneMatching r).injective
    let eA := A.orderEmbOfFin rfl
    let eB := B.orderEmbOfFin hcard
    (∀ t : Fin A.card, r (eA (Tuple.sort (r ∘ eA) t)) = r ((monotoneMatching r)⁻¹ (eB t))) ∧
    optimalCost (s ∘ eB) (r ∘ eA) = ∑ i ∈ A, |r i - s (monotoneMatching r i)| := by
  classical
  intro B hcard eA eB
  have hmemA : ∀ t : Fin A.card, (monotoneMatching r)⁻¹ (eB t) ∈ A := by
    intro t
    have hmemB : eB t ∈ B := Finset.orderEmbOfFin_mem B hcard t
    rcases Finset.mem_image.mp hmemB with ⟨a, ha, hae⟩
    have : (monotoneMatching r)⁻¹ (eB t) = a := by rw [← hae]; simp
    rw [this]; exact ha
  have hmem_range : ∀ t : Fin A.card, (monotoneMatching r)⁻¹ (eB t) ∈ Set.range eA := by
    intro t; rw [Finset.range_orderEmbOfFin]; exact hmemA t
  let f : Fin A.card → Fin A.card := fun t ↦ Classical.choose (hmem_range t)
  have hf_spec : ∀ t : Fin A.card, eA (f t) = (monotoneMatching r)⁻¹ (eB t) :=
    fun t ↦ Classical.choose_spec (hmem_range t)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have h1 : (monotoneMatching r)⁻¹ (eB t₁) = (monotoneMatching r)⁻¹ (eB t₂) := by
      rw [← hf_spec t₁, ← hf_spec t₂, h]
    exact eB.injective ((monotoneMatching r)⁻¹.injective h1)
  let σ : Equiv.Perm (Fin A.card) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_mono : Monotone ((r ∘ eA) ∘ σ) := by
    intro t₁ t₂ hle
    simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, hf_spec]
    by_contra hgt
    push Not at hgt
    have hlt := monotoneMatching_lt_of_lt hgt
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hlt
    have : eB t₁ ≤ eB t₂ := eB.monotone hle
    exact not_lt_of_ge this hlt
  have hsort_eq : (r ∘ eA) ∘ Tuple.sort (r ∘ eA) = (r ∘ eA) ∘ σ :=
    Tuple.unique_monotone (Tuple.monotone_sort (r ∘ eA)) hσ_mono
  have hpt : ∀ t : Fin A.card,
      r (eA (Tuple.sort (r ∘ eA) t)) = r ((monotoneMatching r)⁻¹ (eB t)) := by
    intro t
    have h := congrFun hsort_eq t
    simpa only [Function.comp_apply, σ, Equiv.ofBijective_apply, hf_spec] using h
  refine ⟨hpt, ?_⟩
  have hsB : Monotone (s ∘ eB) := hs.comp eB.monotone
  rw [optimalCost_eq_sum_sort hsB (r := r ∘ eA)]
  have hsum_eq : ∑ t : Fin A.card, |(r ∘ eA) (Tuple.sort (r ∘ eA) t) - (s ∘ eB) t| =
      ∑ t : Fin A.card, |r ((monotoneMatching r)⁻¹ (eB t)) - s (eB t)| :=
    Finset.sum_congr rfl fun t _ ↦ by simp only [Function.comp_apply, hpt t]
  rw [hsum_eq]
  refine Finset.sum_bij (fun t _ ↦ (monotoneMatching r)⁻¹ (eB t))
    (fun t _ ↦ hmemA t) ?_ ?_ ?_
  · intro t₁ _ t₂ _ h
    exact eB.injective ((monotoneMatching r)⁻¹.injective h)
  · intro a ha
    have haB : monotoneMatching r a ∈ B := Finset.mem_image_of_mem _ ha
    have ha_range : monotoneMatching r a ∈ Set.range eB := by
      rw [Finset.range_orderEmbOfFin]; exact haB
    rcases ha_range with ⟨t, ht⟩
    exact ⟨t, Finset.mem_univ t, by rw [ht]; simp⟩
  · intro t _
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Helper transferring `monotone_restriction_eq` when `B = S` for a given `Finset S`. -/
private theorem monotone_restriction_cast {n : ℕ} {s r : Fin n → ℝ} (hs : Monotone s)
    {A S : Finset (Fin n)} (hS : S = A.image (monotoneMatching r))
    (hcard : A.card = S.card) :
    (∀ t : Fin S.card,
        r (A.orderEmbOfFin hcard (Tuple.sort (r ∘ A.orderEmbOfFin hcard) t)) =
          r ((monotoneMatching r)⁻¹ (S.orderEmbOfFin rfl t))) ∧
    optimalCost (s ∘ S.orderEmbOfFin rfl) (r ∘ A.orderEmbOfFin hcard) =
      ∑ i ∈ A, |r i - s (monotoneMatching r i)| := by
  subst hS
  have hcast : ∀ (m₁ m₂ : ℕ) (hA1 : A.card = m₁)
      (hB1 : (A.image (monotoneMatching r)).card = m₁) (hm : m₁ = m₂)
      (hA2 : A.card = m₂) (hB2 : (A.image (monotoneMatching r)).card = m₂),
      ((∀ t : Fin m₁,
          r (A.orderEmbOfFin hA1 (Tuple.sort (r ∘ A.orderEmbOfFin hA1) t)) =
            r ((monotoneMatching r)⁻¹ ((A.image (monotoneMatching r)).orderEmbOfFin hB1 t))) ∧
        optimalCost (s ∘ (A.image (monotoneMatching r)).orderEmbOfFin hB1)
          (r ∘ A.orderEmbOfFin hA1) = ∑ i ∈ A, |r i - s (monotoneMatching r i)|) →
      (∀ t : Fin m₂,
          r (A.orderEmbOfFin hA2 (Tuple.sort (r ∘ A.orderEmbOfFin hA2) t)) =
            r ((monotoneMatching r)⁻¹ ((A.image (monotoneMatching r)).orderEmbOfFin hB2 t))) ∧
        optimalCost (s ∘ (A.image (monotoneMatching r)).orderEmbOfFin hB2)
          (r ∘ A.orderEmbOfFin hA2) = ∑ i ∈ A, |r i - s (monotoneMatching r i)| := by
    rintro m _ hA1 hB1 rfl hA2 hB2 h
    exact h
  exact hcast A.card (A.image (monotoneMatching r)).card rfl
    (Finset.card_image_of_injective A (monotoneMatching r).injective) hcard hcard rfl
    (monotone_restriction_eq hs (r := r) A)

/-- Exact optimal-cost partition identity for `DIVIDE_k`: the optimal cost on the routed marked
subinstance plus the sum of optimal costs on all `k` routed unmarked block subinstances equals
`optimalCost s r` identically. -/
theorem optimalCost_partition_eq {n k N : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hN : 2 ≤ N)
    {s : Fin n → ℝ} (hs : Monotone s)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ (N : ℝ) - 1)
    (r : Fin n → ℤ) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    let M_srv := markedServers n k adv
    let M_req := routedMarkedReq s k hk hkn N adv rR
    have hM : M_req.card = M_srv.card := card_routedMarked_eq_markedServers hs hk hkn N r
    optimalCost (s ∘ M_srv.orderEmbOfFin rfl) (rR ∘ M_req.orderEmbOfFin hM) +
      ∑ b : Fin k,
        (let U_srv := unmarkedServers n k hk hkn adv b
         let U_req := routedUnmarkedReq s k hk hkn N adv rR b
         have hU : U_req.card = U_srv.card := card_routedUnmarked_eq_unmarkedServers hs hk hkn N r b
         optimalCost (s ∘ U_srv.orderEmbOfFin rfl) (rR ∘ U_req.orderEmbOfFin hU)) =
      optimalCost s rR := by
  classical
  intro rR adv M_srv M_req hM
  have hs_lo : ∀ j : Fin n, 1 ≤ s j := fun j ↦ le_trans hs0 (hs (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hs_hi : ∀ j : Fin n, s j ≤ (N : ℝ) - 1 := fun j ↦
    le_trans (hs (Fin.mk_le_mk.mpr (by omega))) hsN
  have hcard_emb : ∀ (A : Finset (Fin n)) (m : ℕ) (hm : A.card = m) (c : ℕ),
      (Finset.univ.filter fun t : Fin m ↦ clampNat N (r (A.orderEmbOfFin hm t)) = c).card =
      (A.filter fun i ↦ clampNat N (r i) = c).card := by
    intro A m hm c
    refine Finset.card_bij (fun t _ ↦ A.orderEmbOfFin hm t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨Finset.orderEmbOfFin_mem A hm t, ht⟩
    · intro t₁ _ t₂ _ h; exact (A.orderEmbOfFin hm).injective h
    · intro i hi
      simp only [Finset.mem_filter] at hi
      have hir : i ∈ Set.range (A.orderEmbOfFin hm) := by
        rw [Finset.range_orderEmbOfFin]; exact hi.1
      rcases hir with ⟨t, rfl⟩
      exact ⟨t, by simp [hi.2], rfl⟩
  have hsum_emb : ∀ (A : Finset (Fin n)) (m : ℕ) (hm : A.card = m) (c : ℕ),
      (∑ t ∈ Finset.univ.filter fun t : Fin m ↦ clampNat N (r (A.orderEmbOfFin hm t)) = c,
        (r (A.orderEmbOfFin hm t) : ℝ)) =
      ∑ i ∈ A.filter fun i ↦ clampNat N (r i) = c, (r i : ℝ) := by
    intro A m hm c
    refine Finset.sum_bij (fun t _ ↦ A.orderEmbOfFin hm t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨Finset.orderEmbOfFin_mem A hm t, ht⟩
    · intro t₁ _ t₂ _ h; exact (A.orderEmbOfFin hm).injective h
    · intro i hi
      simp only [Finset.mem_filter] at hi
      have hir : i ∈ Set.range (A.orderEmbOfFin hm) := by
        rw [Finset.range_orderEmbOfFin]; exact hi.1
      rcases hir with ⟨t, rfl⟩
      exact ⟨t, by simp [hi.2], rfl⟩
  have hM_srv_eq : M_srv = (outAll s k hk hkn rR).image (monotoneMatching rR) :=
    markedServers_eq_image_outAll hs hk hkn rR
      (buildDivideAdvice_mR s hk hkn N r) (buildDivideAdvice_mL s hk hkn N r)
  have hOut_card : (outAll s k hk hkn rR).card = M_srv.card := by
    rw [hM_srv_eq, Finset.card_image_of_injective _ (monotoneMatching rR).injective]
  have hM_diff : optimalCost (s ∘ M_srv.orderEmbOfFin rfl) (rR ∘ M_req.orderEmbOfFin hM) -
      ∑ i ∈ outAll s k hk hkn rR, |rR i - s (monotoneMatching rR i)| =
      ((∑ i ∈ (outAll s k hk hkn rR).filter fun i ↦ clampNat N (r i) = 0, (r i : ℝ)) -
       (∑ i ∈ M_req.filter fun i ↦ clampNat N (r i) = 0, (r i : ℝ))) +
      ((∑ i ∈ M_req.filter fun i ↦ clampNat N (r i) = N, (r i : ℝ)) -
       (∑ i ∈ (outAll s k hk hkn rR).filter fun i ↦ clampNat N (r i) = N, (r i : ℝ))) := by
    rw [← (monotone_restriction_cast hs hM_srv_eq hOut_card).2]
    have hsub := optimalCost_sub_of_clampNat_eq hN (hs.comp (M_srv.orderEmbOfFin rfl).monotone)
      (fun t ↦ hs_lo _) (fun t ↦ hs_hi _)
      (fun t ↦ r (M_req.orderEmbOfFin hM t))
      (fun t ↦ r ((outAll s k hk hkn rR).orderEmbOfFin hOut_card t))
      (fun c ↦ by
        rw [hcard_emb M_req _ hM c, hcard_emb (outAll s k hk hkn rR) _ hOut_card c]
        exact card_routedMarked_clampNat_eq s hk hkn N r c)
    simpa only [rR, Function.comp_def, hsum_emb M_req _ hM,
      hsum_emb (outAll s k hk hkn rR) _ hOut_card] using hsub
  have hU_diff : ∀ b : Fin k,
      (let U_srv := unmarkedServers n k hk hkn adv b
       let U_req := routedUnmarkedReq s k hk hkn N adv rR b
       have hU : U_req.card = U_srv.card := card_routedUnmarked_eq_unmarkedServers hs hk hkn N r b
       optimalCost (s ∘ U_srv.orderEmbOfFin rfl) (rR ∘ U_req.orderEmbOfFin hU)) -
      ∑ i ∈ insideBlock s k hk hkn rR b, |rR i - s (monotoneMatching rR i)| =
      ((∑ i ∈ (insideBlock s k hk hkn rR b).filter fun i ↦ clampNat N (r i) = 0, (r i : ℝ)) -
       (∑ i ∈ (routedUnmarkedReq s k hk hkn N adv rR b).filter fun i ↦ clampNat N (r i) = 0,
         (r i : ℝ))) +
      ((∑ i ∈ (routedUnmarkedReq s k hk hkn N adv rR b).filter fun i ↦ clampNat N (r i) = N,
         (r i : ℝ)) -
       (∑ i ∈ (insideBlock s k hk hkn rR b).filter fun i ↦ clampNat N (r i) = N, (r i : ℝ))) := by
    intro b
    dsimp only
    let U_srv := unmarkedServers n k hk hkn adv b
    let U_req := routedUnmarkedReq s k hk hkn N adv rR b
    have hU_srv_eq : U_srv = (insideBlock s k hk hkn rR b).image (monotoneMatching rR) :=
      unmarkedServers_eq_image_inside hs hk hkn rR
        (buildDivideAdvice_mR s hk hkn N r) (buildDivideAdvice_mL s hk hkn N r) b
    have hIns_card : (insideBlock s k hk hkn rR b).card = U_srv.card := by
      rw [hU_srv_eq, Finset.card_image_of_injective _ (monotoneMatching rR).injective]
    have hU : U_req.card = U_srv.card := card_routedUnmarked_eq_unmarkedServers hs hk hkn N r b
    rw [← (monotone_restriction_cast hs hU_srv_eq hIns_card).2]
    have hsub := optimalCost_sub_of_clampNat_eq hN (hs.comp (U_srv.orderEmbOfFin rfl).monotone)
      (fun t ↦ hs_lo _) (fun t ↦ hs_hi _)
      (fun t ↦ r (U_req.orderEmbOfFin hU t))
      (fun t ↦ r ((insideBlock s k hk hkn rR b).orderEmbOfFin hIns_card t))
      (fun c ↦ by
        rw [hcard_emb U_req _ hU c, hcard_emb (insideBlock s k hk hkn rR b) _ hIns_card c]
        exact card_routedUnmarked_clampNat_eq s hk hkn N r b c)
    simpa only [rR, Function.comp_def, hsum_emb U_req _ hU,
      hsum_emb (insideBlock s k hk hkn rR b) _ hIns_card] using hsub
  have hpart_routed : ∀ g : Fin n → ℝ,
      (∑ i ∈ M_req, g i) + ∑ b : Fin k, (∑ i ∈ routedUnmarkedReq s k hk hkn N adv rR b, g i) =
      ∑ i : Fin n, g i := by
    intro g
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun b ↦ routedUnmarkedReq s k hk hkn N adv rR b) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [mem_routedUnmarkedReq] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [← Finset.sum_biUnion hdisj]
    have hdisj2 : Disjoint M_req
        (Finset.univ.biUnion fun b : Fin k ↦ routedUnmarkedReq s k hk hkn N adv rR b) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      rw [mem_routedMarkedReq] at h1
      rw [mem_routedUnmarkedReq] at hb
      rw [h1] at hb
      exact Bool.false_ne_true hb.1
    rw [← Finset.sum_union hdisj2]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
      M_req, mem_routedMarkedReq, mem_routedUnmarkedReq]
    cases h : isRoutedUnmarked s k hk hkn N adv rR i
    · exact Or.inl rfl
    · exact Or.inr ⟨requestBlock s k hk hkn (rR i), rfl, rfl⟩
  have hpart_opt : ∀ g : Fin n → ℝ,
      (∑ i ∈ outAll s k hk hkn rR, g i) +
        ∑ b : Fin k, (∑ i ∈ insideBlock s k hk hkn rR b, g i) =
      ∑ i : Fin n, g i := by
    intro g
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun b ↦ insideBlock s k hk hkn rR b) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [mem_insideBlock] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    rw [← Finset.sum_biUnion hdisj]
    have hdisj2 : Disjoint (outAll s k hk hkn rR)
        (Finset.univ.biUnion fun b : Fin k ↦ insideBlock s k hk hkn rR b) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      rw [mem_outAll] at h1
      rw [mem_insideBlock] at hb
      exact h1 (hb.2.trans hb.1.symm)
    rw [← Finset.sum_union hdisj2]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
      mem_outAll, mem_insideBlock]
    by_cases h : serverBlock n k hk hkn (monotoneMatching rR i) = requestBlock s k hk hkn (rR i)
    · exact Or.inr ⟨requestBlock s k hk hkn (rR i), rfl, h⟩
    · exact Or.inl h
  have hsum_U := Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ ↦ hU_diff b)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_U
  have hcancel0 :
      (∑ i ∈ M_req.filter fun i ↦ clampNat N (r i) = 0, (r i : ℝ)) +
      ∑ b : Fin k, (∑ i ∈ (routedUnmarkedReq s k hk hkn N adv rR b).filter
        fun i ↦ clampNat N (r i) = 0, (r i : ℝ)) =
      (∑ i ∈ (outAll s k hk hkn rR).filter fun i ↦ clampNat N (r i) = 0, (r i : ℝ)) +
      ∑ b : Fin k, (∑ i ∈ (insideBlock s k hk hkn rR b).filter
        fun i ↦ clampNat N (r i) = 0, (r i : ℝ)) := by
    have h1 := hpart_routed (fun i ↦ if clampNat N (r i) = 0 then (r i : ℝ) else 0)
    have h2 := hpart_opt (fun i ↦ if clampNat N (r i) = 0 then (r i : ℝ) else 0)
    simp only [← Finset.sum_filter] at h1 h2
    exact h1.trans h2.symm
  have hcancelN :
      (∑ i ∈ M_req.filter fun i ↦ clampNat N (r i) = N, (r i : ℝ)) +
      ∑ b : Fin k, (∑ i ∈ (routedUnmarkedReq s k hk hkn N adv rR b).filter
        fun i ↦ clampNat N (r i) = N, (r i : ℝ)) =
      (∑ i ∈ (outAll s k hk hkn rR).filter fun i ↦ clampNat N (r i) = N, (r i : ℝ)) +
      ∑ b : Fin k, (∑ i ∈ (insideBlock s k hk hkn rR b).filter
        fun i ↦ clampNat N (r i) = N, (r i : ℝ)) := by
    have h1 := hpart_routed (fun i ↦ if clampNat N (r i) = N then (r i : ℝ) else 0)
    have h2 := hpart_opt (fun i ↦ if clampNat N (r i) = N then (r i : ℝ) else 0)
    simp only [← Finset.sum_filter] at h1 h2
    exact h1.trans h2.symm
  have hopt_tot :
      (∑ i ∈ outAll s k hk hkn rR, |rR i - s (monotoneMatching rR i)|) +
      ∑ b : Fin k, (∑ i ∈ insideBlock s k hk hkn rR b, |rR i - s (monotoneMatching rR i)|) =
      optimalCost s rR := by
    rw [hpart_opt (fun i ↦ |rR i - s (monotoneMatching rR i)|),
      ← matchingCost_eq_sum s rR (monotoneMatching rR),
      isOptimalMatching_iff_cost_eq.mp (isOptimalMatching_monotoneMatching hs (r := rR))]
  linarith

/-! ### `ValidLeftBudget` for `divideBudget` on the marked subinstance -/

/-- `divideBudget` satisfies `ValidLeftBudget` on the routed marked subinstance `(s_M, r_M)`. -/
theorem validLeftBudget_divideBudget {n k N : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hN : 2 ≤ N)
    {s : Fin n → ℝ} (hs : Monotone s)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ (N : ℝ) - 1)
    (r : Fin n → ℤ) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    let M_srv := markedServers n k adv
    let M_req := routedMarkedReq s k hk hkn N adv rR
    have hM : M_req.card = M_srv.card := card_routedMarked_eq_markedServers hs hk hkn N r
    ValidLeftBudget (s ∘ M_srv.orderEmbOfFin rfl) (rR ∘ M_req.orderEmbOfFin hM)
      (divideBudget s k hk hkn N adv) := by
  classical
  intro rR adv M_srv M_req hM
  let sM : Fin M_srv.card → ℝ := s ∘ M_srv.orderEmbOfFin rfl
  let rM : Fin M_srv.card → ℝ := rR ∘ M_req.orderEmbOfFin hM
  have hs_lo : ∀ t : Fin M_srv.card, 1 ≤ sM t := fun t ↦
    le_trans hs0 (hs (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hs_hi : ∀ t : Fin M_srv.card, sM t ≤ (N : ℝ) - 1 := fun t ↦
    le_trans (hs (Fin.mk_le_mk.mpr (by omega))) hsN
  have hM_le_n : M_srv.card ≤ n := by
    calc M_srv.card ≤ Finset.univ.card := Finset.card_le_univ M_srv
      _ = n := Fintype.card_fin n
  have hcnt_le : ∀ x : ℝ, lrLeftCount sM rM x + lrEqCount sM rM x ≤ n := fun x ↦
    le_trans (lrLeftCount_add_lrEqCount_le sM rM x) hM_le_n
  have hM_srv_eq : M_srv = (outAll s k hk hkn rR).image (monotoneMatching rR) :=
    markedServers_eq_image_outAll hs hk hkn rR
      (buildDivideAdvice_mR s hk hkn N r) (buildDivideAdvice_mL s hk hkn N r)
  have hOut_card : (outAll s k hk hkn rR).card = M_srv.card := by
    rw [hM_srv_eq, Finset.card_image_of_injective _ (monotoneMatching rR).injective]
  have hcard_emb : ∀ (A : Finset (Fin n)) (m : ℕ) (hm : A.card = m) (c : ℕ),
      (Finset.univ.filter fun t : Fin m ↦ clampNat N (r (A.orderEmbOfFin hm t)) = c).card =
      (A.filter fun i ↦ clampNat N (r i) = c).card := by
    intro A m hm c
    refine Finset.card_bij (fun t _ ↦ A.orderEmbOfFin hm t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨Finset.orderEmbOfFin_mem A hm t, ht⟩
    · intro t₁ _ t₂ _ h; exact (A.orderEmbOfFin hm).injective h
    · intro i hi
      simp only [Finset.mem_filter] at hi
      have hir : i ∈ Set.range (A.orderEmbOfFin hm) := by
        rw [Finset.range_orderEmbOfFin]; exact hi.1
      rcases hir with ⟨t, rfl⟩
      exact ⟨t, by simp [hi.2], rfl⟩
  have hcl_sort : ∀ t : Fin M_srv.card,
      clampNat N (r (M_req.orderEmbOfFin hM (Tuple.sort rM t))) =
        clampNat N (r ((outAll s k hk hkn rR).orderEmbOfFin hOut_card
          (Tuple.sort (rR ∘ (outAll s k hk hkn rR).orderEmbOfFin hOut_card) t))) :=
    clampNat_sort_eq_of_card_eq
      (fun t ↦ r (M_req.orderEmbOfFin hM t))
      (fun t ↦ r ((outAll s k hk hkn rR).orderEmbOfFin hOut_card t))
      (fun c ↦ by
        rw [hcard_emb M_req _ hM c, hcard_emb (outAll s k hk hkn rR) _ hOut_card c]
        exact card_routedMarked_clampNat_eq s hk hkn N r c)
  have hrest_pt := (monotone_restriction_cast hs hM_srv_eq hOut_card).1
  rw [validLeftBudget_iff]
  intro x
  change
    (0 < lrRightCount sM rM x → 0 < lrLeftCount sM rM x →
      divideBudget s k hk hkn N adv x = lrLeftCount sM rM x) ∧
    (lrRightCount sM rM x = 0 →
      lrLeftCount sM rM x + lrEqCount sM rM x ≤ divideBudget s k hk hkn N adv x) ∧
    (lrLeftCount sM rM x = 0 → 0 < lrRightCount sM rM x →
      divideBudget s k hk hkn N adv x = 0)
  by_cases hocc : ∃ t : Fin M_srv.card, rM (Tuple.sort rM t) = x
  swap
  · push Not at hocc
    have hL0 : lrLeftCount sM rM x = 0 := lrLeftCount_eq_zero_of fun t ht ↦ absurd ht (hocc t)
    have hE0 : lrEqCount sM rM x = 0 := lrEqCount_eq_zero_of fun t ht ↦ absurd ht (hocc t)
    have hR0 : lrRightCount sM rM x = 0 := lrRightCount_eq_zero_of fun t ht ↦ absurd ht (hocc t)
    exact ⟨fun h _ ↦ by omega, fun _ ↦ by omega, fun _ h ↦ by omega⟩
  obtain ⟨t₀, ht₀⟩ := hocc
  let z₀ : ℤ := r (M_req.orderEmbOfFin hM (Tuple.sort rM t₀))
  have hx_eq : x = (z₀ : ℝ) := ht₀.symm
  by_cases hx0 : x ≤ 0
  · have hL0 : lrLeftCount sM rM x = 0 := lrLeftCount_eq_zero_of fun t _ ↦ by linarith [hs_lo t]
    have hRpos : 0 < lrRightCount sM rM x := lrRightCount_pos_of ht₀ (by linarith [hs_lo t₀])
    have hbud : divideBudget s k hk hkn N adv x = 0 := by
      unfold divideBudget; rw [ite_eq_left hx0]
    rw [hbud]
    exact ⟨fun _ h ↦ by omega, fun h ↦ by omega, fun _ _ ↦ rfl⟩
  by_cases hxN : (N : ℝ) ≤ x
  · have hR0 : lrRightCount sM rM x = 0 := lrRightCount_eq_zero_of fun t _ ↦ by linarith [hs_hi t]
    have hbud : divideBudget s k hk hkn N adv x = n := by
      unfold divideBudget; rw [ite_eq_right hx0, ite_eq_left hxN]
    rw [hbud]
    exact ⟨fun h _ ↦ by omega, fun _ ↦ hcnt_le x, fun _ h ↦ by omega⟩
  have hcl_x : clampRealNat N x = clampNat N z₀ := by rw [hx_eq, clampRealNat_intCast]
  set c := clampNat N z₀
  have hc_pos : 0 < c := by
    by_contra h0
    have hz0 : z₀ ≤ 0 := (clampNat_eq_zero_iff (N := N) (by omega) z₀).mp (by omega)
    exact hx0 (by rw [hx_eq]; exact_mod_cast hz0)
  have hc_lt : c < N := by
    by_contra hge
    have hcN : c = N := le_antisymm (clampNat_le N z₀) (by omega)
    have hzN : (N : ℤ) ≤ z₀ := (clampNat_eq_N_iff (by omega) z₀).mp hcN
    exact hxN (by rw [hx_eq]; exact_mod_cast hzN)
  have hc_cast : (c : ℝ) = x := by rw [hx_eq]; exact clampNat_cast_eq hc_pos hc_lt
  set b := requestBlock s k hk hkn x
  have hbridge : ∀ t : Fin M_srv.card, rM (Tuple.sort rM t) = x →
      let i_t := (monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t)
      i_t ∈ outAll s k hk hkn rR ∧ rR i_t = x ∧
        monotoneMatching rR i_t = M_srv.orderEmbOfFin rfl t := by
    intro t ht
    have h1 := hcl_sort t
    have hzt : r (M_req.orderEmbOfFin hM (Tuple.sort rM t)) = z₀ := by
      have : ((r (M_req.orderEmbOfFin hM (Tuple.sort rM t)) : ℤ) : ℝ) = (z₀ : ℝ) :=
        ht.trans hx_eq
      exact_mod_cast this
    rw [hzt] at h1
    have hpos_o : 0 < clampNat N (r ((outAll s k hk hkn rR).orderEmbOfFin hOut_card
        (Tuple.sort (rR ∘ (outAll s k hk hkn rR).orderEmbOfFin hOut_card) t))) := h1 ▸ hc_pos
    have hlt_o : clampNat N (r ((outAll s k hk hkn rR).orderEmbOfFin hOut_card
        (Tuple.sort (rR ∘ (outAll s k hk hkn rR).orderEmbOfFin hOut_card) t))) < N := h1 ▸ hc_lt
    have hr_o : rR ((monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t)) = x := by
      rw [← hrest_pt t]
      dsimp [rR]
      rw [← clampNat_cast_eq hpos_o hlt_o, ← h1, hc_cast]
    have hmem_out : (monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t) ∈ outAll s k hk hkn rR := by
      have hmemM : M_srv.orderEmbOfFin rfl t ∈ (outAll s k hk hkn rR).image (monotoneMatching rR) :=
        hM_srv_eq ▸ Finset.orderEmbOfFin_mem M_srv rfl t
      rcases Finset.mem_image.mp hmemM with ⟨a, ha, hae⟩
      have : (monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t) = a := by rw [← hae]; simp
      rw [this]; exact ha
    exact ⟨hmem_out, hr_o, by simp⟩
  have hnoR_imp_R0 :
      (∀ t : Fin M_srv.card, rM (Tuple.sort rM t) = x →
        serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t) < b) →
      lrRightCount sM rM x = 0 := fun hall ↦
    lrRightCount_eq_zero_of fun t ht ↦ by
      have hlt := server_lt_of_serverBlock_lt_requestBlock hs hk hkn (hall t ht)
      change ¬ (x < s (M_srv.orderEmbOfFin rfl t))
      linarith
  have hnoL_imp_L0 :
      (∀ t : Fin M_srv.card, rM (Tuple.sort rM t) = x →
        b < serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t)) →
      lrLeftCount sM rM x = 0 ∧
      ∀ (hR : b.1 < k - 1), x ≠ boundaryMid s k hk hkn ⟨b.1, hR⟩ →
        0 < lrRightCount sM rM x := by
    intro hall
    refine ⟨lrLeftCount_eq_zero_of fun t ht ↦ ?_, fun hR hne ↦ ?_⟩
    · have hle := request_le_boundaryMid_le_server hs hk hkn (hall t ht)
      dsimp only at hle
      change ¬ (s (M_srv.orderEmbOfFin rfl t) < x)
      linarith [hle.1, hle.2]
    · have hle := request_le_boundaryMid_le_server hs hk hkn (hall t₀ ht₀)
      dsimp only at hle
      have hxeq : (⟨(requestBlock s k hk hkn x).1, _⟩ : Fin (k - 1)) = ⟨b.1, hR⟩ := Fin.ext rfl
      rw [hxeq] at hle
      have hlt_x : x < sM t₀ := by
        change x < s (M_srv.orderEmbOfFin rfl t₀)
        have hlt_mid : x < boundaryMid s k hk hkn ⟨b.1, hR⟩ := lt_of_le_of_ne hle.1 hne
        linarith [hle.2]
      exact lrRightCount_pos_of ht₀ hlt_x
  have houtR_info : ∀ t : Fin M_srv.card, rM (Tuple.sort rM t) = x →
      b < serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t) →
      ∃ hR : b.1 < k - 1, 0 < adv.mR ⟨b.1, hR⟩ ∧ adv.qR ⟨b.1, hR⟩ ≤ c := by
    intro t ht hgt
    obtain ⟨_, hri, hπi⟩ := hbridge t ht
    have hR : b.1 < k - 1 := by
      have h1 : b.1 < (serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t)).1 := hgt
      have h2 := (serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t)).2
      omega
    have hmem : (monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t) ∈
        outRightBlock s k hk hkn rR ⟨b.1, hR⟩ := by
      rw [mem_outRightBlock]
      dsimp only
      rw [hri, hπi]
      exact ⟨rfl, hgt⟩
    obtain ⟨hmR, hqR⟩ := buildDivideAdvice_qR_le s hk hkn N r hmem
    have hcl_eq : clampNat N (r ((monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t))) = c := by
      have hz_eq : r ((monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t)) = z₀ := by
        have : ((r ((monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t)) : ℤ) : ℝ) = (z₀ : ℝ) :=
          hri.trans hx_eq
        exact_mod_cast this
      rw [hz_eq]
    rw [hcl_eq] at hqR
    exact ⟨hR, hmR, hqR⟩
  have houtL_info : ∀ t : Fin M_srv.card, rM (Tuple.sort rM t) = x →
      serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t) < b →
      ∃ hL : 0 < b.1, 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c ≤ adv.qL ⟨b.1 - 1, by omega⟩ := by
    intro t ht hlt
    obtain ⟨_, hri, hπi⟩ := hbridge t ht
    have hL : 0 < b.1 := by
      have h1 : (serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t)).1 < b.1 := hlt
      omega
    have hmem : (monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t) ∈
        outLeftBlock s k hk hkn rR ⟨b.1 - 1, by omega⟩ := by
      rw [mem_outLeftBlock]
      dsimp only
      rw [hri, hπi]
      have h1 : (serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t)).1 < b.1 := hlt
      exact ⟨by omega, by omega⟩
    obtain ⟨hmL, hqL⟩ := buildDivideAdvice_le_qL s hk hkn N r hmem
    have hcl_eq : clampNat N (r ((monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t))) = c := by
      have hz_eq : r ((monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t)) = z₀ := by
        have : ((r ((monotoneMatching rR)⁻¹ (M_srv.orderEmbOfFin rfl t)) : ℤ) : ℝ) = (z₀ : ℝ) :=
          hri.trans hx_eq
        exact_mod_cast this
      rw [hz_eq]
    rw [hcl_eq] at hqL
    exact ⟨hL, hmL, hqL⟩
  have hsb_ne : ∀ t : Fin M_srv.card, rM (Tuple.sort rM t) = x →
      serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t) ≠ b := by
    intro t ht
    obtain ⟨hmem, hri, hπi⟩ := hbridge t ht
    rw [mem_outAll, hri, hπi] at hmem
    exact hmem
  -- Handle right-boundary branch cleanly once for both hL and ¬ hL
  have hright_only :
      (∀ t : Fin M_srv.card, rM (Tuple.sort rM t) = x →
        b < serverBlock n k hk hkn (M_srv.orderEmbOfFin rfl t)) →
      let val := if hR : b.1 < k - 1 then
        if x = boundaryMid s k hk hkn ⟨b.1, hR⟩ then
          if adv.bRightZero ⟨b.1, hR⟩ then n else 0
        else 0
      else 0
      (0 < lrRightCount sM rM x → 0 < lrLeftCount sM rM x → val = lrLeftCount sM rM x) ∧
      (lrRightCount sM rM x = 0 → lrLeftCount sM rM x + lrEqCount sM rM x ≤ val) ∧
      (lrLeftCount sM rM x = 0 → 0 < lrRightCount sM rM x → val = 0) := by
    intro hall
    obtain ⟨hL0, hRpos⟩ := hnoL_imp_L0 hall
    dsimp only
    by_cases hR : b.1 < k - 1
    · rw [dite_eq_left hR]
      by_cases hmid : x = boundaryMid s k hk hkn ⟨b.1, hR⟩
      · rw [ite_eq_left hmid]
        have hbR := buildDivideAdvice_bRightZero s hk hkn N r hM ⟨b.1, hR⟩
        dsimp only at hbR
        rw [← hmid] at hbR
        rw [hbR]
        by_cases hR0 : lrRightCount sM rM x = 0
        · rw [decide_eq_true hR0, ite_eq_left rfl]
          exact ⟨fun h _ ↦ by omega, fun _ ↦ hcnt_le x, fun _ h ↦ by omega⟩
        · rw [decide_eq_false hR0, ite_eq_right Bool.false_ne_true]
          exact ⟨fun _ h ↦ by omega, fun h ↦ absurd h hR0, fun _ _ ↦ rfl⟩
      · rw [ite_eq_right hmid]
        have hpos := hRpos hR hmid
        exact ⟨fun _ h ↦ by omega, fun h ↦ by omega, fun _ _ ↦ rfl⟩
    · exfalso
      obtain ⟨hR', _, _⟩ := houtR_info t₀ ht₀ (hall t₀ ht₀)
      exact hR hR'
  -- Now evaluate divideBudget on 0 < x < N
  unfold divideBudget
  rw [ite_eq_right hx0, ite_eq_right hxN]
  dsimp only
  rw [hcl_x]
  change
    (0 < lrRightCount sM rM x → 0 < lrLeftCount sM rM x → _ = lrLeftCount sM rM x) ∧
    (lrRightCount sM rM x = 0 → lrLeftCount sM rM x + lrEqCount sM rM x ≤ _) ∧
    (lrLeftCount sM rM x = 0 → 0 < lrRightCount sM rM x → _ = 0)
  by_cases hL : 0 < b.1
  · rw [dite_eq_left hL]
    by_cases h1 : 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c < adv.qL ⟨b.1 - 1, by omega⟩
    · rw [ite_eq_left h1]
      have hR0 : lrRightCount sM rM x = 0 := hnoR_imp_R0 fun t ht ↦ by
        rcases lt_or_gt_of_ne (hsb_ne t ht) with hlt | hgt
        · exact hlt
        · obtain ⟨hR', hmR', hqR'⟩ := houtR_info t ht hgt
          have hle := qL_le_qR s hk hkn N r hL hR' h1.1 hmR'
          change adv.qL ⟨b.1 - 1, by omega⟩ ≤ adv.qR ⟨b.1, hR'⟩ at hle
          omega
      exact ⟨fun h _ ↦ by omega, fun _ ↦ hcnt_le x, fun _ h ↦ by omega⟩
    · rw [ite_eq_right h1]
      by_cases h2 : 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c = adv.qL ⟨b.1 - 1, by omega⟩
      · rw [ite_eq_left h2]
        by_cases hR : b.1 < k - 1
        · rw [dite_eq_left hR]
          by_cases h3 : 0 < adv.mR ⟨b.1, hR⟩ ∧ adv.qR ⟨b.1, hR⟩ = c
          · rw [ite_eq_left h3]
            have heO := buildDivideAdvice_eOverlap s hk hkn N r hM ⟨b.1 - 1, by omega⟩
            dsimp only at heO
            have hqLx : (adv.qL ⟨b.1 - 1, by omega⟩ : ℝ) = x := by rw [← h2.2, hc_cast]
            rw [hqLx] at heO
            rw [heO]
            by_cases hR0 : lrRightCount sM rM x = 0
            · rw [ite_eq_left hR0]
              exact ⟨fun h _ ↦ by omega, fun _ ↦ hcnt_le x, fun _ h ↦ by omega⟩
            · rw [ite_eq_right hR0]
              exact ⟨fun _ _ ↦ rfl, fun h ↦ absurd h hR0, fun hL0 _ ↦ hL0⟩
          · rw [ite_eq_right h3]
            have hR0 : lrRightCount sM rM x = 0 := hnoR_imp_R0 fun t ht ↦ by
              rcases lt_or_gt_of_ne (hsb_ne t ht) with hlt | hgt
              · exact hlt
              · obtain ⟨_, hmR', hqR'⟩ := houtR_info t ht hgt
                have hle := qL_le_qR s hk hkn N r hL hR h2.1 hmR'
                change adv.qL ⟨b.1 - 1, by omega⟩ ≤ adv.qR ⟨b.1, hR⟩ at hle
                exact absurd ⟨hmR', by omega⟩ h3
            exact ⟨fun h _ ↦ by omega, fun _ ↦ hcnt_le x, fun _ h ↦ by omega⟩
        · rw [dite_eq_right hR]
          have hR0 : lrRightCount sM rM x = 0 := hnoR_imp_R0 fun t ht ↦ by
            rcases lt_or_gt_of_ne (hsb_ne t ht) with hlt | hgt
            · exact hlt
            · obtain ⟨hR', _, _⟩ := houtR_info t ht hgt
              exact absurd hR' hR
          exact ⟨fun h _ ↦ by omega, fun _ ↦ hcnt_le x, fun _ h ↦ by omega⟩
      · rw [ite_eq_right h2]
        exact hright_only fun t ht ↦ by
          rcases lt_or_gt_of_ne (hsb_ne t ht) with hlt | hgt
          · obtain ⟨_, hmL', hqL'⟩ := houtL_info t ht hlt
            rcases lt_or_eq_of_le hqL' with hlt' | heq'
            · exact absurd ⟨hmL', hlt'⟩ h1
            · exact absurd ⟨hmL', heq'⟩ h2
          · exact hgt
  · rw [dite_eq_right hL]
    exact hright_only fun t ht ↦ by
      rcases lt_or_gt_of_ne (hsb_ne t ht) with hlt | hgt
      · obtain ⟨hL', _, _⟩ := houtL_info t ht hlt
        exact absurd hL' hL
      · exact hgt

end Papers.arxiv_2408_11161
