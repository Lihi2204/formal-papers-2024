module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eion Mulrenin, Cosmin Pohoata, Dmitrii
   Zakharov, "Color avoidance for monotone paths", arXiv:2411.19823,
   https://arxiv.org/abs/2411.19823. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19823.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Characterization of Color-Avoiding Monotone-Path Ramsey Numbers

This module formalizes Section 5 of arXiv:2411.19823
(*Color Avoidance for Monotone Paths*, Eion Mulrenin, Cosmin Pohoata, and Dmitrii Zakharov):

1. Explicit `k = 3` and `k = 4` unfoldings of `IsSIncreasing` (`isSIncreasing_three_iff` and
   `isSIncreasing_four_iff`).
2. Canonical equivalence `sSubsetEquivFin` between `s`-element subsets of `Fin r` and
   `Fin (r.choose s)`.
3. The general upper bound `colorAvoidingRamsey_le_sIncreasingMaxLen_succ`,
   $A_k(n; r, s) \le m_k(n; \binom{r}{s}, \binom{r-1}{s-1}) + 1$, via the reverse-recursive
   lifting of longest `S`-colored paths `longestPathEnd`.
4. The matching extremal lower bound `sIncreasingMaxLen_lt_colorAvoidingRamsey` for
   $s \in \{1, r - 1\}$ (and hence exact equality `colorAvoidingRamsey_eq_sIncreasingMaxLen_succ`),
   via top-down selection of distinguished elements in an `S`-increasing sequence.

## Main declarations

- `Papers.arxiv_2411_19823.isSIncreasing_three_iff`
- `Papers.arxiv_2411_19823.isSIncreasing_four_iff`
- `Papers.arxiv_2411_19823.sSubsetEquivFin`
- `Papers.arxiv_2411_19823.colorAvoidingRamsey_le_sIncreasingMaxLen_succ`
- `Papers.arxiv_2411_19823.sIncreasingMaxLen_lt_colorAvoidingRamsey`
- `Papers.arxiv_2411_19823.colorAvoidingRamsey_eq_sIncreasingMaxLen_succ`

## Source correspondence

- `pohoata_2025.tex` (`arXiv:2411.19823`):
  - Lines 480–486 (Example): `isSIncreasing_three_iff`, `isSIncreasing_four_iff`.
  - Lines 491–542 (`\label{characterization}`, upper bound):
    `sSubsetEquivFin`, `colorAvoidingRamsey_le_sIncreasingMaxLen_succ`.
  - Lines 493, 544–574 (`\label{characterization}`, lower bound for `s = 1` and `s = r - 1`):
    `sIncreasingMaxLen_lt_colorAvoidingRamsey`, `colorAvoidingRamsey_eq_sIncreasingMaxLen_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19823

open Finset

/-! ### 1. Examples for `k = 3` and `k = 4` and Subset Equivalence -/

/-- Explicit characterization of `IsSIncreasing 3 n R S m f`: `f i <_{S}^{(3)} f j` means some
element `x' ∈ f j` strictly exceeds every `x ∈ f i` in at least `S` coordinates. -/
theorem isSIncreasing_three_iff {n R S m : ℕ} {f : Fin m → Finset (Fin R → Fin n)} :
    IsSIncreasing 3 n R S m f ↔
      ∀ i j : Fin m, i < j →
        ∃ x' ∈ f j, ∀ x ∈ f i, S ≤ (Finset.univ.filter fun l : Fin R ↦ x l < x' l).card := by
  rw [isSIncreasing_iff]
  simp only [sLess_succ_iff, sLess_zero_iff]

/-- Explicit characterization of `IsSIncreasing 4 n R S m f`: `f i <_{S}^{(4)} f j` means some
family `F' ∈ f j` satisfies `F <_{S}^{(3)} F'` for every `F ∈ f i`. -/
theorem isSIncreasing_four_iff {n R S m : ℕ}
    {f : Fin m → Finset (Finset (Fin R → Fin n))} :
    IsSIncreasing 4 n R S m f ↔
      ∀ i j : Fin m, i < j →
        ∃ F' ∈ f j, ∀ F ∈ f i,
          ∃ x' ∈ F', ∀ x ∈ F, S ≤ (Finset.univ.filter fun l : Fin R ↦ x l < x' l).card := by
  rw [isSIncreasing_iff]
  simp only [sLess_succ_iff, sLess_zero_iff]

/-- Canonical equivalence between `s`-element subsets of `Fin r` and `Fin (r.choose s)`. -/
noncomputable def sSubsetEquivFin (r s : ℕ) :
    {S : Finset (Fin r) // S.card = s} ≃ Fin (r.choose s) :=
  Fintype.equivFinOfCardEq (by simp)

/-! ### 2. Order-Embedding Helpers -/

private def castOrderEmb {a b N : ℕ} (v : Fin a ↪o Fin N) (h : a = b) : Fin b ↪o Fin N :=
  (Fin.castOrderIso h).symm.toOrderEmbedding.trans v

@[simp]
private theorem castOrderEmb_apply {a b N : ℕ} (v : Fin a ↪o Fin N) (h : a = b) (i : Fin b) :
    castOrderEmb v h i = v ⟨i.1, h ▸ i.2⟩ :=
  rfl

private def consEmb {m N : ℕ} (u : Fin N) (v : Fin m ↪o Fin N)
    (hu : ∀ j : Fin m, u < v j) : Fin (m + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (Fin.cons u v) fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ j => exact hu j
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ j =>
        simpa [Fin.cons_succ] using v.strictMono (Fin.succ_lt_succ_iff.mp hab)

@[simp]
private theorem consEmb_zero {m N : ℕ} (u : Fin N) (v : Fin m ↪o Fin N)
    (hu : ∀ j : Fin m, u < v j) : consEmb u v hu 0 = u :=
  rfl

@[simp]
private theorem consEmb_succ {m N : ℕ} (u : Fin N) (v : Fin m ↪o Fin N)
    (hu : ∀ j : Fin m, u < v j) (j : Fin m) : consEmb u v hu j.succ = v j :=
  rfl

private def singletonEmb {N : ℕ} (u : Fin N) : Fin 1 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun _ ↦ u) fun a b hab ↦
    absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _)

@[simp]
private theorem singletonEmb_apply {N : ℕ} (u : Fin N) (i : Fin 1) :
    singletonEmb u i = u :=
  rfl

private def pairEmb {N : ℕ} {u v : Fin N} (huv : u < v) : Fin 2 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i ↦ if i.1 = 0 then u else v) fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all

private theorem orderEmbInit_pairEmb {N : ℕ} {u v : Fin N} (huv : u < v) :
    orderEmbInit (pairEmb huv) = singletonEmb u := by
  apply RelEmbedding.ext
  intro j
  rw [orderEmbInit_apply, singletonEmb_apply, Fin.eq_zero j]
  rfl

private theorem orderEmbTail_pairEmb {N : ℕ} {u v : Fin N} (huv : u < v) :
    orderEmbTail (pairEmb huv) = singletonEmb v := by
  apply RelEmbedding.ext
  intro j
  rw [orderEmbTail_apply, singletonEmb_apply, Fin.eq_zero j]
  rfl

private theorem orderEmbTail_orderEmbInit {m N : ℕ} (τ : Fin (m + 3) ↪o Fin N) :
    orderEmbTail (orderEmbInit τ) = orderEmbInit (orderEmbTail τ) := by
  apply RelEmbedding.ext
  intro j
  rw [orderEmbTail_apply, orderEmbInit_apply, orderEmbInit_apply, orderEmbTail_apply]

/-! ### 3. Upper Bound via Reverse-Recursive Longest-Path Lifting -/

private noncomputable def revMap (k n r s N : ℕ) (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r) :
    (d : ℕ) → d ≤ k - 2 → (Fin (k - 1 - d) ↪o Fin N) →
      IterPowerset (Fin (r.choose s) → Fin n) d
  | 0, _, v =>
    fun i ↦ ⟨longestPathEnd k n N Δ ((sSubsetEquivFin r s).symm i).1 v,
      longestPathEnd_lt hn Δ _ v⟩
  | d + 1, hd, v =>
    Finset.univ.image fun u : {u : Fin N // ∀ j, u < v j} ↦
      revMap k n r s N hn Δ d (Nat.le_of_succ_le hd)
        (castOrderEmb (consEmb u.1 v u.2) (by omega))

private theorem card_containing_color {r s : ℕ} (hs : 1 ≤ s) (c : Fin r) :
    (Finset.univ.filter fun i : Fin (r.choose s) ↦
      c ∈ ((sSubsetEquivFin r s).symm i).1).card = (r - 1).choose (s - 1) := by
  classical
  let e := sSubsetEquivFin r s
  let T : Finset (Fin (r.choose s)) := Finset.univ.filter fun i ↦ c ∈ (e.symm i).1
  let P : Finset (Finset (Fin r)) := (Finset.univ.erase c).powersetCard (s - 1)
  have hbij : P.card = T.card := by
    refine Finset.card_bij
      (fun A hA ↦ e ⟨insert c A, by
        rw [Finset.mem_powersetCard] at hA
        have hcA : c ∉ A := fun hc ↦ (Finset.mem_erase.mp (hA.1 hc)).1 rfl
        rw [Finset.card_insert_of_notMem hcA, hA.2]
        omega⟩)
      (fun A hA ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
        exact Finset.mem_insert_self c A)
      (fun A₁ h1 A₂ h2 heq ↦ by
        have hsub := congrArg Subtype.val (e.injective heq)
        dsimp only at hsub
        rw [Finset.mem_powersetCard] at h1 h2
        have hc1 : c ∉ A₁ := fun hc ↦ (Finset.mem_erase.mp (h1.1 hc)).1 rfl
        have hc2 : c ∉ A₂ := fun hc ↦ (Finset.mem_erase.mp (h2.1 hc)).1 rfl
        have herase := congrArg (fun S ↦ S.erase c) hsub
        simpa [Finset.erase_insert hc1, Finset.erase_insert hc2] using herase)
      (fun i hi ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(e.symm i).1.erase c, ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem hi, (e.symm i).2]
        · apply e.symm.injective
          apply Subtype.ext
          rw [e.symm_apply_apply]
          exact Finset.insert_erase hi)
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, Fintype.card_fin]

private theorem revMap_sLess (k n r s N : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r)
    (havoid : ¬ HasColorAvoidingTightPath k n s N Δ) :
    ∀ (d : ℕ) (hd : d ≤ k - 2) (σ : Fin (k - d) ↪o Fin N),
      SLess n (r.choose s) ((r - 1).choose (s - 1)) d
        (revMap k n r s N hn Δ d hd (castOrderEmb (orderEmbInit σ) (by omega)))
        (revMap k n r s N hn Δ d hd (castOrderEmb (orderEmbTail σ) (by omega))) := by
  intro d
  induction d with
  | zero =>
    intro hd σ
    rw [sLess_zero_iff]
    let w : Fin k ↪o Fin N := castOrderEmb σ (by omega)
    have hw_init : castOrderEmb (orderEmbInit σ) (by omega : k - 0 - 1 = k - 1 - 0) =
        orderEmbInit w := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbInit_apply, orderEmbInit_apply, castOrderEmb_apply]
    have hw_tail : castOrderEmb (orderEmbTail σ) (by omega : k - 0 - 1 = k - 1 - 0) =
        orderEmbTail w := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbTail_apply, orderEmbTail_apply, castOrderEmb_apply]
    rw [hw_init, hw_tail]
    let e := sSubsetEquivFin r s
    let c : Fin r := Δ ⟨Finset.univ.image w, by
      rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]⟩
    let T : Finset (Fin (r.choose s)) := Finset.univ.filter fun i ↦ c ∈ (e.symm i).1
    have hT_card : T.card = (r - 1).choose (s - 1) := card_containing_color hs c
    rw [← hT_card]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    exact longestPathEnd_lt_of_extend hk hn (le_of_eq (e.symm i).2) havoid w hi.2
  | succ d ih =>
    intro hd σ
    rw [sLess_succ_iff]
    let v₀ : Fin (k - 1 - (d + 1)) ↪o Fin N :=
      castOrderEmb (orderEmbInit σ) (by omega : k - (d + 1) - 1 = k - 1 - (d + 1))
    let v₁ : Fin (k - 1 - (d + 1)) ↪o Fin N :=
      castOrderEmb (orderEmbTail σ) (by omega : k - (d + 1) - 1 = k - 1 - (d + 1))
    have hpos_len : 0 < k - 1 - (d + 1) := by omega
    have hpos_σ : 0 < k - (d + 1) := by omega
    let u₀ : Fin N := σ ⟨0, hpos_σ⟩
    have hu₀ : ∀ j : Fin (k - 1 - (d + 1)), u₀ < v₁ j := fun j ↦ by
      rw [castOrderEmb_apply, orderEmbTail_apply]
      exact σ.strictMono (Fin.mk_lt_mk.mpr (by dsimp; omega))
    let F' := revMap k n r s N hn Δ d (Nat.le_of_succ_le hd)
      (castOrderEmb (consEmb u₀ v₁ hu₀) (by omega : k - 1 - (d + 1) + 1 = k - 1 - d))
    refine ⟨F', ?_, fun F hF ↦ ?_⟩
    · simp only [revMap, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨u₀, hu₀⟩, rfl⟩
    · simp only [revMap, Finset.mem_image, Finset.mem_univ, true_and] at hF
      obtain ⟨⟨u, hu⟩, rfl⟩ := hF
      have huσ : ∀ j : Fin (k - (d + 1)), u < σ j := fun j ↦ by
        have hlt0 : u < v₀ ⟨0, hpos_len⟩ := hu ⟨0, hpos_len⟩
        have hv0 : v₀ ⟨0, hpos_len⟩ = σ ⟨0, hpos_σ⟩ := by
          dsimp only [v₀]
          rw [castOrderEmb_apply, orderEmbInit_apply]
        have hle : σ ⟨0, hpos_σ⟩ ≤ σ j := σ.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
        exact lt_of_lt_of_le (hv0 ▸ hlt0) hle
      let τ : Fin (k - d) ↪o Fin N :=
        castOrderEmb (consEmb u σ huσ) (by omega : k - (d + 1) + 1 = k - d)
      have hτ_init : castOrderEmb (orderEmbInit τ) (by omega : k - d - 1 = k - 1 - d) =
          castOrderEmb (consEmb u v₀ hu) (by omega : k - 1 - (d + 1) + 1 = k - 1 - d) := by
        apply RelEmbedding.ext
        intro j
        rw [castOrderEmb_apply, orderEmbInit_apply, castOrderEmb_apply]
        dsimp only [τ]
        rw [castOrderEmb_apply]
        by_cases hj0 : j.1 = 0
        · have h0 : (⟨j.1, by omega⟩ : Fin (k - (d + 1) + 1)) = 0 := Fin.ext hj0
          have h0' : (⟨j.1, by omega⟩ : Fin (k - 1 - (d + 1) + 1)) = 0 := Fin.ext hj0
          rw [h0, h0', consEmb_zero, consEmb_zero]
        · have hj_lt : j.1 < k - 1 - d := j.isLt
          have hs1 : (⟨j.1, by omega⟩ : Fin (k - (d + 1) + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin (k - (d + 1))).succ := Fin.ext (by
            change j.1 = (j.1 - 1) + 1
            omega)
          have hs2 : (⟨j.1, by omega⟩ : Fin (k - 1 - (d + 1) + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin (k - 1 - (d + 1))).succ := Fin.ext (by
            change j.1 = (j.1 - 1) + 1
            omega)
          rw [hs1, hs2, consEmb_succ, consEmb_succ]
          dsimp only [v₀]
          rw [castOrderEmb_apply, orderEmbInit_apply]
      have hτ_tail : castOrderEmb (orderEmbTail τ) (by omega : k - d - 1 = k - 1 - d) =
          castOrderEmb (consEmb u₀ v₁ hu₀) (by omega : k - 1 - (d + 1) + 1 = k - 1 - d) := by
        apply RelEmbedding.ext
        intro j
        rw [castOrderEmb_apply, orderEmbTail_apply, castOrderEmb_apply]
        dsimp only [τ]
        rw [castOrderEmb_apply]
        have hj_lt : j.1 < k - 1 - d := j.isLt
        by_cases hj0 : j.1 = 0
        · have h0' : (⟨j.1, by omega⟩ : Fin (k - 1 - (d + 1) + 1)) = 0 := Fin.ext hj0
          have hs1 : (⟨j.1 + 1, by omega⟩ : Fin (k - (d + 1) + 1)) =
              (⟨0, hpos_σ⟩ : Fin (k - (d + 1))).succ := Fin.ext (by
            change j.1 + 1 = 0 + 1
            omega)
          rw [hs1, h0', consEmb_succ, consEmb_zero]
        · have hs1 : (⟨j.1 + 1, by omega⟩ : Fin (k - (d + 1) + 1)) =
              (⟨j.1, by omega⟩ : Fin (k - (d + 1))).succ := Fin.ext rfl
          have hs2 : (⟨j.1, by omega⟩ : Fin (k - 1 - (d + 1) + 1)) =
              (⟨j.1 - 1, by omega⟩ : Fin (k - 1 - (d + 1))).succ := Fin.ext (by
            change j.1 = (j.1 - 1) + 1
            omega)
          rw [hs1, hs2, consEmb_succ, consEmb_succ]
          dsimp only [v₁]
          rw [castOrderEmb_apply, orderEmbTail_apply]
          exact congrArg σ (Fin.ext (by
            change j.1 = (j.1 - 1) + 1
            omega))
      have hstep := ih (Nat.le_of_succ_le hd) τ
      rwa [hτ_init, hτ_tail] at hstep

/-- Upper bound $A_k(n; r, s) \le m_k(n; \binom{r}{s}, \binom{r-1}{s-1}) + 1$ for all
$n \ge k \ge 2$ and $r > s \ge 1$, proved by lifting longest `S`-colored paths along `revMap`. -/
theorem colorAvoidingRamsey_le_sIncreasingMaxLen_succ {k n r s : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hs : 1 ≤ s) (hsr : s < r) :
    colorAvoidingRamsey k n r s ≤
      sIncreasingMaxLen k n (r.choose s) ((r - 1).choose (s - 1)) + 1 := by
  have hn : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) (hk.trans hkn)
  have hS_pos : 1 ≤ (r - 1).choose (s - 1) := Nat.choose_pos (by omega)
  rw [colorAvoidingRamsey_le_iff hs, isColorAvoidingRamsey_iff]
  set N := sIncreasingMaxLen k n (r.choose s) ((r - 1).choose (s - 1)) + 1
  by_contra hnot
  push Not at hnot
  obtain ⟨Δ, havoid⟩ := hnot
  let f : Fin N → IterPowerset (Fin (r.choose s) → Fin n) (k - 2) := fun v ↦
    revMap k n r s N hn Δ (k - 2) le_rfl
      (castOrderEmb (singletonEmb v) (by omega : 1 = k - 1 - (k - 2)))
  have hf : IsSIncreasing k n (r.choose s) ((r - 1).choose (s - 1)) N f := by
    rw [isSIncreasing_iff]
    intro u v huv
    have hstep := revMap_sLess k n r s N hk hn hs Δ havoid (k - 2) le_rfl
      (castOrderEmb (pairEmb huv) (by omega : 2 = k - (k - 2)))
    have h_init : castOrderEmb (orderEmbInit (castOrderEmb (pairEmb huv)
          (by omega : 2 = k - (k - 2)))) (by omega : k - (k - 2) - 1 = k - 1 - (k - 2)) =
        castOrderEmb (singletonEmb u) (by omega : 1 = k - 1 - (k - 2)) := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbInit_apply, castOrderEmb_apply, castOrderEmb_apply,
        singletonEmb_apply]
      have hj_lt : j.1 < k - 1 - (k - 2) := j.isLt
      have hj0 : (⟨j.1, by omega⟩ : Fin 2) = 0 := Fin.ext (by
        change j.1 = 0
        omega)
      rw [hj0]
      rfl
    have h_tail : castOrderEmb (orderEmbTail (castOrderEmb (pairEmb huv)
          (by omega : 2 = k - (k - 2)))) (by omega : k - (k - 2) - 1 = k - 1 - (k - 2)) =
        castOrderEmb (singletonEmb v) (by omega : 1 = k - 1 - (k - 2)) := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbTail_apply, castOrderEmb_apply, castOrderEmb_apply,
        singletonEmb_apply]
      have hj_lt : j.1 < k - 1 - (k - 2) := j.isLt
      have hj1 : (⟨j.1 + 1, by omega⟩ : Fin 2) = 1 := Fin.ext (by
        change j.1 + 1 = 1
        omega)
      rw [hj1]
      rfl
    rw [h_init, h_tail] at hstep
    exact hstep
  have hle := le_sIncreasingMaxLen hS_pos hf
  omega

/-! ### 4. Lower Bound for `s ∈ {1, r - 1}` via Top-Down Distinguished Selection -/

private theorem exists_stepDown_map {n R S N d m : ℕ}
    (f : (Fin (m + 1) ↪o Fin N) → IterPowerset (Fin R → Fin n) (d + 1))
    (hf : ∀ τ : Fin (m + 2) ↪o Fin N,
      SLess n R S (d + 1) (f (orderEmbInit τ)) (f (orderEmbTail τ))) :
    ∃ g : (Fin (m + 2) ↪o Fin N) → IterPowerset (Fin R → Fin n) d,
      ∀ τ : Fin (m + 3) ↪o Fin N,
        SLess n R S d (g (orderEmbInit τ)) (g (orderEmbTail τ)) := by
  classical
  let g : (Fin (m + 2) ↪o Fin N) → IterPowerset (Fin R → Fin n) d :=
    fun σ ↦ Classical.choose (sLess_succ_iff.mp (hf σ))
  refine ⟨g, fun τ ↦ ?_⟩
  have hmem : g (orderEmbInit τ) ∈ f (orderEmbTail (orderEmbInit τ)) :=
    (Classical.choose_spec (sLess_succ_iff.mp (hf (orderEmbInit τ)))).1
  rw [orderEmbTail_orderEmbInit] at hmem
  exact (Classical.choose_spec (sLess_succ_iff.mp (hf (orderEmbTail τ)))).2 _ hmem

private theorem exists_topDown_map (n R S N : ℕ) :
    ∀ (d m : ℕ) (f : (Fin (m + 1) ↪o Fin N) → IterPowerset (Fin R → Fin n) d),
      (∀ τ : Fin (m + 2) ↪o Fin N, SLess n R S d (f (orderEmbInit τ)) (f (orderEmbTail τ))) →
      ∃ x : (Fin (m + d + 1) ↪o Fin N) → (Fin R → Fin n),
        ∀ τ : Fin (m + d + 2) ↪o Fin N,
          SLess n R S 0 (x (orderEmbInit τ)) (x (orderEmbTail τ)) := by
  intro d
  induction d with
  | zero =>
    intro m f hf
    exact ⟨f, hf⟩
  | succ d ih =>
    intro m f hf
    obtain ⟨g, hg⟩ := exists_stepDown_map f hf
    obtain ⟨x, hx⟩ := ih (m + 1) g hg
    refine ⟨fun σ ↦ x (castOrderEmb σ (by omega : m + (d + 1) + 1 = m + 1 + d + 1)),
      fun τ ↦ ?_⟩
    have hτ := hx (castOrderEmb τ (by omega : m + (d + 1) + 2 = m + 1 + d + 2))
    have h_init : castOrderEmb (orderEmbInit τ)
          (by omega : m + (d + 1) + 1 = m + 1 + d + 1) =
        orderEmbInit (castOrderEmb τ (by omega : m + (d + 1) + 2 = m + 1 + d + 2)) := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbInit_apply, orderEmbInit_apply, castOrderEmb_apply]
    have h_tail : castOrderEmb (orderEmbTail τ)
          (by omega : m + (d + 1) + 1 = m + 1 + d + 1) =
        orderEmbTail (castOrderEmb τ (by omega : m + (d + 1) + 2 = m + 1 + d + 2)) := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbTail_apply, orderEmbTail_apply, castOrderEmb_apply]
    dsimp only
    rw [h_init, h_tail]
    exact hτ

private def edgeEmb (k n : ℕ) {N : ℕ} (v : Fin (n + k - 1) ↪o Fin N) (i : Fin n) :
    Fin k ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun j : Fin k ↦ v ⟨i.1 + j.1, by omega⟩) fun a b hab ↦
    v.strictMono (Fin.mk_lt_mk.mpr (by
      have h : a.1 < b.1 := hab
      omega))

private def segEmb (k n : ℕ) {N : ℕ} (v : Fin (n + k - 1) ↪o Fin N) (i : Fin (n + 1)) :
    Fin (k - 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun j : Fin (k - 1) ↦ v ⟨i.1 + j.1, by omega⟩) fun a b hab ↦
    v.strictMono (Fin.mk_lt_mk.mpr (by
      have h : a.1 < b.1 := hab
      omega))

private theorem orderEmbOfFin_monotoneTightPathEdge (k n : ℕ) {N : ℕ}
    (v : Fin (n + k - 1) ↪o Fin N) (i : Fin n) :
    (monotoneTightPathEdge k n v i).1.orderEmbOfFin (monotoneTightPathEdge k n v i).2 =
      edgeEmb k n v i := by
  symm
  apply RelEmbedding.ext
  intro j
  have hfun := Finset.orderEmbOfFin_unique (monotoneTightPathEdge k n v i).2
    (f := edgeEmb k n v i)
    (fun x ↦ mem_monotoneTightPathEdge_iff.mpr ⟨x, rfl⟩)
    (edgeEmb k n v i).strictMono
  exact congrFun hfun j

private theorem orderEmbInit_edgeEmb (k n : ℕ) {N : ℕ}
    (v : Fin (n + k - 1) ↪o Fin N) (i : Fin n) :
    orderEmbInit (edgeEmb k n v i) = segEmb k n v i.castSucc := by
  apply RelEmbedding.ext
  intro j
  rw [orderEmbInit_apply]
  exact congrArg v (Fin.ext rfl)

private theorem orderEmbTail_edgeEmb (k n : ℕ) {N : ℕ}
    (v : Fin (n + k - 1) ↪o Fin N) (i : Fin n) :
    orderEmbTail (edgeEmb k n v i) = segEmb k n v i.succ := by
  apply RelEmbedding.ext
  intro j
  rw [orderEmbTail_apply]
  exact congrArg v (Fin.ext (Nat.add_right_comm i.1 j.1 1))

private theorem no_strictMono_fin_succ_to_fin {n : ℕ} (g : Fin (n + 1) → Fin n)
    (hg : StrictMono g) : False := by
  have hcard := Fintype.card_le_of_injective g hg.injective
  simp only [Fintype.card_fin] at hcard
  omega

/-- Lower bound $m_k(n; \binom{r}{s}, \binom{r-1}{s-1}) < A_k(n; r, s)$ whenever
$n \ge k \ge 2$, $r > s \ge 1$, and $s \in \{1, r - 1\}$, proved by top-down selection of
distinguished elements in a maximal `S`-increasing sequence. -/
theorem sIncreasingMaxLen_lt_colorAvoidingRamsey {k n r s : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hs : 1 ≤ s) (hsr : s < r) (hs_end : s = 1 ∨ s = r - 1) :
    sIncreasingMaxLen k n (r.choose s) ((r - 1).choose (s - 1)) <
      colorAvoidingRamsey k n r s := by
  classical
  have hn : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) (hk.trans hkn)
  set R := r.choose s
  set S := (r - 1).choose (s - 1)
  have hS_pos : 1 ≤ S := Nat.choose_pos (by omega)
  set N := sIncreasingMaxLen k n R S
  obtain ⟨ℱ, hℱ⟩ := exists_isSIncreasing_eq_sIncreasingMaxLen k n R S hS_pos
  rw [isSIncreasing_iff] at hℱ
  let f₀ : (Fin 1 ↪o Fin N) → IterPowerset (Fin R → Fin n) (k - 2) :=
    fun σ ↦ ℱ (σ 0)
  have hf₀ : ∀ τ : Fin 2 ↪o Fin N,
      SLess n R S (k - 2) (f₀ (orderEmbInit τ)) (f₀ (orderEmbTail τ)) := fun τ ↦ by
    apply hℱ
    have hinit0 : (orderEmbInit τ) 0 = τ ⟨0, by decide⟩ := by
      rw [orderEmbInit_apply]
      exact congrArg τ (Fin.ext rfl)
    have htail0 : (orderEmbTail τ) 0 = τ ⟨1, by decide⟩ := by
      rw [orderEmbTail_apply]
      exact congrArg τ (Fin.ext rfl)
    rw [hinit0, htail0]
    exact τ.strictMono (Fin.mk_lt_mk.mpr (by decide))
  obtain ⟨x', hx'⟩ := exists_topDown_map n R S N (k - 2) 0 f₀ hf₀
  let x : (Fin (k - 1) ↪o Fin N) → (Fin R → Fin n) :=
    fun σ ↦ x' (castOrderEmb σ (by omega : k - 1 = 0 + (k - 2) + 1))
  have hx : ∀ σ : Fin k ↪o Fin N,
      SLess n R S 0 (x (orderEmbInit σ)) (x (orderEmbTail σ)) := fun σ ↦ by
    have hσ := hx' (castOrderEmb σ (by omega : k = 0 + (k - 2) + 2))
    have h_init : castOrderEmb (orderEmbInit σ) (by omega : k - 1 = 0 + (k - 2) + 1) =
        orderEmbInit (castOrderEmb σ (by omega : k = 0 + (k - 2) + 2)) := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbInit_apply, orderEmbInit_apply, castOrderEmb_apply]
    have h_tail : castOrderEmb (orderEmbTail σ) (by omega : k - 1 = 0 + (k - 2) + 1) =
        orderEmbTail (castOrderEmb σ (by omega : k = 0 + (k - 2) + 2)) := by
      apply RelEmbedding.ext
      intro j
      rw [castOrderEmb_apply, orderEmbTail_apply, orderEmbTail_apply, castOrderEmb_apply]
    dsimp only [x]
    rw [h_init, h_tail]
    exact hσ
  rw [lt_colorAvoidingRamsey_iff hs, isColorAvoidingRamsey_iff]
  push Not
  rcases hs_end with rfl | rfl
  · have hR : r = R := (Nat.choose_one_right r).symm
    have hS : S = 1 := by simp [S]
    let goodCoords : Fin k ↪o Fin N → Finset (Fin r) := fun σ ↦
      Finset.univ.filter fun c : Fin r ↦
        x (orderEmbInit σ) (Fin.cast hR c) < x (orderEmbTail σ) (Fin.cast hR c)
    have hgood_ne : ∀ σ : Fin k ↪o Fin N, (goodCoords σ).Nonempty := fun σ ↦ by
      have h0 := sLess_zero_iff.mp (hx σ)
      rw [hS] at h0
      have hpos : 0 < (Finset.univ.filter fun l : Fin R ↦
          x (orderEmbInit σ) l < x (orderEmbTail σ) l).card :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one h0
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hl
      refine ⟨Fin.cast hR.symm l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hl.2
    let Δ : {e : Finset (Fin N) // e.card = k} → Fin r := fun e ↦
      let σ := e.1.orderEmbOfFin e.2
      (goodCoords σ).min' (hgood_ne σ)
    refine ⟨Δ, ?_⟩
    rw [hasColorAvoidingTightPath_one_iff_hasMonoTightPath hn, hasMonoTightPath_iff]
    rintro ⟨v, c, hv⟩
    refine no_strictMono_fin_succ_to_fin (fun i ↦ x (segEmb k n v i) (Fin.cast hR c)) ?_
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hci := hv i
    have hc_mem : Δ (monotoneTightPathEdge k n v i) ∈
        goodCoords ((monotoneTightPathEdge k n v i).1.orderEmbOfFin
          (monotoneTightPathEdge k n v i).2) :=
      Finset.min'_mem _ _
    rw [hci, orderEmbOfFin_monotoneTightPathEdge, Finset.mem_filter] at hc_mem
    simpa [orderEmbInit_edgeEmb, orderEmbTail_edgeEmb] using hc_mem.2
  · have hr2 : 2 ≤ r := by omega
    have hR : r = R := by
      simpa [R, Nat.sub_sub_self (by omega : 1 ≤ r), Nat.choose_one_right] using
        (Nat.choose_symm (by omega : r - 1 ≤ r))
    have hS : S = r - 1 := by
      have hsub : r - 1 - 1 ≤ r - 1 := by omega
      have hsub2 : r - 1 - (r - 1 - 1) = 1 := by omega
      simpa [S, hsub2, Nat.choose_one_right] using (Nat.choose_symm hsub).symm
    let badCoords : Fin k ↪o Fin N → Finset (Fin r) := fun σ ↦
      Finset.univ.filter fun c : Fin r ↦
        ¬ (x (orderEmbInit σ) (Fin.cast hR c) < x (orderEmbTail σ) (Fin.cast hR c))
    have hbad_card : ∀ σ : Fin k ↪o Fin N, (badCoords σ).card ≤ 1 := fun σ ↦ by
      have h0 := sLess_zero_iff.mp (hx σ)
      rw [hS] at h0
      have hgood_card : r - 1 ≤ (Finset.univ.filter fun c : Fin r ↦
          x (orderEmbInit σ) (Fin.cast hR c) < x (orderEmbTail σ) (Fin.cast hR c)).card := by
        have hbij : (Finset.univ.filter fun c : Fin r ↦
            x (orderEmbInit σ) (Fin.cast hR c) < x (orderEmbTail σ) (Fin.cast hR c)).card =
            (Finset.univ.filter fun l : Fin R ↦
              x (orderEmbInit σ) l < x (orderEmbTail σ) l).card := by
          refine Finset.card_bij (fun c _ ↦ Fin.cast hR c)
            (fun c hc ↦ by
              rw [Finset.mem_filter] at hc ⊢
              exact ⟨Finset.mem_univ _, hc.2⟩)
            (fun a _ b _ hab ↦ Fin.cast_injective hR hab)
            (fun l hl ↦ by
              rw [Finset.mem_filter] at hl
              refine ⟨Fin.cast hR.symm l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
                simp [hl.2])
        omega
      have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (p := fun c : Fin r ↦
          x (orderEmbInit σ) (Fin.cast hR c) < x (orderEmbTail σ) (Fin.cast hR c))
      simp only [Finset.card_univ, Fintype.card_fin] at hcompl
      change _ + (badCoords σ).card = r at hcompl
      omega
    let Δ : {e : Finset (Fin N) // e.card = k} → Fin r := fun e ↦
      let σ := e.1.orderEmbOfFin e.2
      if hne : (badCoords σ).Nonempty then (badCoords σ).min' hne else ⟨0, by omega⟩
    refine ⟨Δ, ?_⟩
    rw [hasColorAvoidingTightPath_iff]
    rintro ⟨v, C, hC, hv⟩
    have hC_lt : C.card < (Finset.univ : Finset (Fin r)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c₀, -, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hC_lt
    refine no_strictMono_fin_succ_to_fin (fun i ↦ x (segEmb k n v i) (Fin.cast hR c₀)) ?_
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hc₀_ne : Δ (monotoneTightPathEdge k n v i) ≠ c₀ := fun heq ↦
      hc₀_not (heq ▸ hv i)
    set σ := (monotoneTightPathEdge k n v i).1.orderEmbOfFin (monotoneTightPathEdge k n v i).2
    have hc₀_not_bad : c₀ ∉ badCoords σ := by
      intro hmem
      have hne : (badCoords σ).Nonempty := ⟨c₀, hmem⟩
      have hcard1 : (badCoords σ).card = 1 :=
        le_antisymm (hbad_card σ) (Finset.card_pos.mpr hne)
      obtain ⟨c₁, hc₁⟩ := Finset.card_eq_one.mp hcard1
      have hc₀1 : c₀ = c₁ := by simpa [hc₁] using hmem
      have hΔ : Δ (monotoneTightPathEdge k n v i) = c₁ := by
        dsimp only [Δ]
        rw [dite_eq_left hne]
        have hm : (badCoords σ).min' hne ∈ ({c₁} : Finset (Fin r)) :=
          hc₁ ▸ Finset.min'_mem (badCoords σ) hne
        exact Finset.mem_singleton.mp hm
      exact hc₀_ne (hΔ.trans hc₀1.symm)
    rw [Finset.mem_filter, not_and, not_not] at hc₀_not_bad
    have hlt := hc₀_not_bad (Finset.mem_univ c₀)
    have hσ : σ = edgeEmb k n v i := orderEmbOfFin_monotoneTightPathEdge k n v i
    rw [hσ, orderEmbInit_edgeEmb, orderEmbTail_edgeEmb] at hlt
    exact hlt

/-- Exact equality $A_k(n; r, s) = m_k(n; \binom{r}{s}, \binom{r-1}{s-1}) + 1$ for
$n \ge k \ge 2$, $r > s \ge 1$, and $s \in \{1, r - 1\}$. -/
theorem colorAvoidingRamsey_eq_sIncreasingMaxLen_succ {k n r s : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hs : 1 ≤ s) (hsr : s < r) (hs_end : s = 1 ∨ s = r - 1) :
    colorAvoidingRamsey k n r s =
      sIncreasingMaxLen k n (r.choose s) ((r - 1).choose (s - 1)) + 1 :=
  le_antisymm (colorAvoidingRamsey_le_sIncreasingMaxLen_succ hk hkn hs hsr)
    (sIncreasingMaxLen_lt_colorAvoidingRamsey hk hkn hs hsr hs_end)

end Papers.arxiv_2411_19823
