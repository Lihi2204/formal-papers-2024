module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.Defs
import Mathlib.Data.Fintype.Perm

/-!
# Boolean Maximal Chains and $(k, a)$-Marked Chain Lower Bounds (Lemma 2.9)

This module formalizes the bijection between maximal chains in $2^{[n]}$ and permutations of $[n]$,
the LYM fiber counting formulas, upper-invariant chain-splitting identities, canonical decreasing
chain enumerations, and Lemma 2.9 of
`arXiv:2405.09635v2` (*On the number of $P$-free set systems for tree posets $P$* by József Balogh,
Ramon I. Garcia, and Michael C. Wigal), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.permPrefix`, `Papers.arxiv_2405_09635.permMaxChain`,
  `Papers.arxiv_2405_09635.boolMaxChainEquivPerm`, `Papers.arxiv_2405_09635.boolMaxChains`:
  bijection between maximal chains in $2^{[n]}$ and `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2405_09635.card_boolMaxChains`,
  `Papers.arxiv_2405_09635.card_boolMaxChains_filter_mem`,
  `Papers.arxiv_2405_09635.card_boolMaxChains_filter_mem_of_upper_invariant`: exact counts of
  maximal chains, chains containing a fixed $F$, and upper-invariant fiber counts.
* `Papers.arxiv_2405_09635.chainDescEnum`: strictly decreasing enumeration of a Boolean chain.
* `Papers.arxiv_2405_09635.card_markedChainsIn_ge`: Lemma 2.9, showing
  $|\mathcal{L}| \ge \frac{\varepsilon}{k} n!$
  when $|\mathcal{F}| > ((k - 1)a + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{lem:k_marked_chains_lowerbound}` (lines 276–300): `card_markedChainsIn_ge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset

/-! ### Boolean maximal chains in $2^{[n]}$ -/

private lemma card_finset_fin_le {n : ℕ} (F : Finset (Fin n)) : #F ≤ n := by
  simpa using F.card_le_univ

/-- The $r$-element prefix $\{ \sigma(0), \dots, \sigma(r - 1) \} \subseteq [n]$ of a permutation
$\sigma \in S_n$ for $0 \le r \le n$. -/
def permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n + 1)) : Finset (Fin n) :=
  Finset.map ⟨fun i : Fin r.1 ↦ σ ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp r.2)⟩,
    fun _ _ h ↦ Fin.ext (congrArg (@Fin.val n) (σ.injective h))⟩ Finset.univ

/-- Definitional unfolding of `permPrefix`. -/
theorem permPrefix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n + 1)) :
    permPrefix σ r = Finset.map
      ⟨fun i : Fin r.1 ↦ σ ⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp r.2)⟩,
        fun _ _ h ↦ Fin.ext (congrArg (@Fin.val n) (σ.injective h))⟩ Finset.univ := by rfl

@[simp]
lemma card_permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n + 1)) :
    #(permPrefix σ r) = r.1 := by simp [permPrefix_def]

@[simp]
lemma mem_permPrefix {n : ℕ} {σ : Equiv.Perm (Fin n)} {r : Fin (n + 1)} {x : Fin n} :
    x ∈ permPrefix σ r ↔ (σ.symm x).1 < r.1 := by
  simp only [permPrefix_def, mem_map, mem_univ, true_and]
  refine ⟨?_, fun hx ↦ ⟨⟨(σ.symm x).1, hx⟩, by change σ ⟨(σ.symm x).1, _⟩ = x; simp⟩⟩
  rintro ⟨i, rfl⟩; change (σ.symm (σ ⟨i.1, _⟩)).1 < r.1; simp

private lemma permPrefix_strictMono {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    StrictMono (permPrefix σ) := fun _ _ hlt ↦ Finset.ssubset_iff_subset_ne.mpr
  ⟨fun _ hx ↦ mem_permPrefix.mpr (lt_trans (mem_permPrefix.mp hx) hlt),
    fun heq ↦ hlt.ne (Fin.ext (by simpa [card_permPrefix] using congrArg Finset.card heq))⟩

/-- The maximal chain $\{ \mathrm{permPrefix}\,\sigma\,r : 0 \le r \le n \}$ in $2^{[n]}$
associated to $\sigma \in S_n$. -/
def permMaxChain {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (permPrefix σ)

/-- Definitional unfolding of `permMaxChain`. -/
theorem permMaxChain_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMaxChain σ = Finset.univ.image (permPrefix σ) := by rfl

lemma mem_permMaxChain_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {F : Finset (Fin n)} :
    F ∈ permMaxChain σ ↔
      permPrefix σ ⟨#F, Nat.lt_succ_of_le (card_finset_fin_le F)⟩ = F := by
  rw [permMaxChain_def, mem_image]
  exact ⟨fun ⟨r, _, h⟩ ↦ by subst h; simp,
    fun h ↦ ⟨⟨#F, Nat.lt_succ_of_le (card_finset_fin_le F)⟩, mem_univ _, h⟩⟩

lemma mem_permMaxChain_iff_forall {n : ℕ} {σ : Equiv.Perm (Fin n)} {F : Finset (Fin n)} :
    F ∈ permMaxChain σ ↔ ∀ i : Fin n, i.1 < #F → σ i ∈ F := by
  rw [mem_permMaxChain_iff]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp)⟩
  · rw [← h, mem_permPrefix]; simpa using hi
  · rw [mem_permPrefix] at hx; simpa using h (σ.symm x) hx

/-- Every `permMaxChain σ` is a maximal `(· ⊆ ·)`-chain in `Finset (Fin n)`. -/
theorem isMaxChain_permMaxChain {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsMaxChain (· ⊆ ·) (permMaxChain σ : Set (Finset (Fin n))) := by
  have hchain : IsChain (· ⊆ ·) (permMaxChain σ : Set (Finset (Fin n))) := by
    intro A hA B hB _; rw [mem_coe, permMaxChain_def, mem_image] at hA hB
    obtain ⟨⟨r₁, _, rfl⟩, ⟨r₂, _, rfl⟩⟩ := hA, hB
    exact (le_total r₁ r₂).imp ((permPrefix_strictMono σ).monotone ·)
      ((permPrefix_strictMono σ).monotone ·)
  refine ⟨hchain, fun T hT hsub ↦ Set.Subset.antisymm hsub fun A hA ↦ ?_⟩
  let B := permPrefix σ ⟨#A, Nat.lt_succ_of_le (card_finset_fin_le A)⟩
  have hB_mem : B ∈ (permMaxChain σ : Set (Finset (Fin n))) := by
    rw [mem_coe, permMaxChain_def]; exact mem_image_of_mem _ (mem_univ _)
  have hB_card : #B = #A := card_permPrefix σ _
  by_cases hAB : A = B
  · exact hAB ▸ hB_mem
  · exact (hT hA (hsub hB_mem) hAB).elim
      (fun h1 ↦ (Finset.eq_of_subset_of_card_le h1 hB_card.le) ▸ hB_mem)
      (fun h2 ↦ (Finset.eq_of_subset_of_card_le h2 hB_card.ge).symm ▸ hB_mem)

/-- Injectivity of `permMaxChain : Equiv.Perm (Fin n) → Finset (Finset (Fin n))`. -/
theorem permMaxChain_injective (n : ℕ) : Function.Injective (@permMaxChain n) := by
  intro σ τ hστ
  have hsymm : ∀ x : Fin n, σ.symm x = τ.symm x := fun x ↦ by
    have hprefix : ∀ r : Fin (n + 1), permPrefix σ r = permPrefix τ r := fun r ↦ by
      have hmem : permPrefix σ r ∈ permMaxChain τ := by
        rw [← hστ, permMaxChain_def]; exact mem_image_of_mem _ (mem_univ _)
      simpa [card_permPrefix] using (mem_permMaxChain_iff.mp hmem).symm
    have hlt_iff : ∀ r : Fin (n + 1), (σ.symm x).1 < r.1 ↔ (τ.symm x).1 < r.1 := fun r ↦ by
      simpa only [mem_permPrefix] using Finset.ext_iff.mp (hprefix r) x
    have h1 : (σ.symm x).1 < (τ.symm x).1 + 1 :=
      (hlt_iff ⟨(τ.symm x).1 + 1, Nat.succ_lt_succ (τ.symm x).2⟩).mpr (Nat.lt_succ_self _)
    have h2 : (τ.symm x).1 < (σ.symm x).1 + 1 :=
      (hlt_iff ⟨(σ.symm x).1 + 1, Nat.succ_lt_succ (σ.symm x).2⟩).mp (Nat.lt_succ_self _)
    exact Fin.ext (by omega)
  exact Equiv.ext fun i ↦ τ.symm.injective
    (by rw [τ.symm_apply_apply, ← hsymm (σ i), σ.symm_apply_apply])

private lemma card_injOn_of_isChain {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsChain (· ⊆ ·) (M : Set (Finset (Fin n)))) :
    Set.InjOn Finset.card (M : Set (Finset (Fin n))) := fun _ hA _ hB hcard ↦ by
  by_contra hne
  exact (hM hA hB hne).elim (fun h ↦ hne (Finset.eq_of_subset_of_card_le h hcard.ge))
    (fun h ↦ hne (Finset.eq_of_subset_of_card_le h hcard.le).symm)

private lemma subset_iff_card_le_of_isChain {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsChain (· ⊆ ·) (M : Set (Finset (Fin n)))) {A B : Finset (Fin n)}
    (hA : A ∈ M) (hB : B ∈ M) : A ⊆ B ↔ #A ≤ #B := by
  refine ⟨Finset.card_le_card, fun hle ↦ ?_⟩
  by_cases hne : A = B
  · exact hne ▸ Subset.rfl
  · exact (hM hA hB hne).elim id fun hsub ↦ (Finset.eq_of_subset_of_card_le hsub hle).symm.subset

private lemma exists_mem_card_eq_of_isMaxChain {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n)))) :
    ∀ r : ℕ, r ≤ n → ∃ A ∈ M, #A = r := by
  have hempty : ∅ ∈ M := mem_coe.mp ((hM.2 (hM.1.insert fun B _ _ ↦ Or.inl (empty_subset B))
    (Set.subset_insert _ _)) ▸ Set.mem_insert ∅ _)
  have huniv : Finset.univ ∈ M := mem_coe.mp ((hM.2 (hM.1.insert fun B _ _ ↦
    Or.inr (subset_univ B)) (Set.subset_insert _ _)) ▸ Set.mem_insert Finset.univ _)
  intro r hr; induction r with
  | zero => exact ⟨∅, hempty, card_empty⟩
  | succ r ih =>
    obtain ⟨A, hA, hAcard⟩ := ih (Nat.le_of_succ_le hr)
    by_contra! hno
    have hr_lt : r + 1 < n := (eq_or_lt_of_le hr).elim
      (fun heq ↦ False.elim (hno Finset.univ huniv (by simp [heq]))) id
    obtain ⟨B, hBS, hBmin⟩ := (M.filter fun X ↦ r + 1 < #X).exists_min_image Finset.card
      ⟨Finset.univ, mem_filter.mpr ⟨huniv, by simp [hr_lt]⟩⟩
    obtain ⟨hBM, hBgt⟩ := mem_filter.mp hBS
    have hAB : A ⊆ B := (subset_iff_card_le_of_isChain hM.1 hA hBM).mpr (by omega)
    obtain ⟨x, hxB, hxA⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : #A < #B)
    have hch : IsChain (· ⊆ ·) (insert (insert x A) (M : Set (Finset (Fin n)))) :=
      hM.1.insert fun X hX _ ↦ (lt_or_gt_of_ne (hno X hX)).elim
        (fun hlt ↦ Or.inr (((subset_iff_card_le_of_isChain hM.1 hX hA).mpr (by omega)).trans
          (subset_insert x A)))
        (fun hgt ↦ Or.inl ((insert_subset hxB hAB).trans
          ((subset_iff_card_le_of_isChain hM.1 hBM hX).mpr (hBmin X (mem_filter.mpr ⟨hX, hgt⟩)))))
    exact hno (insert x A) (mem_coe.mp ((hM.2 hch (Set.subset_insert _ _)) ▸ Set.mem_insert _ _))
      (by rw [card_insert_of_notMem hxA, hAcard])

private lemma exists_permMaxChain_eq {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n)))) :
    ∃ σ : Equiv.Perm (Fin n), permMaxChain σ = M := by
  choose A hAM hAcard using fun r : Fin (n + 1) ↦
    exists_mem_card_eq_of_isMaxChain hM r.1 (Nat.lt_succ_iff.mp r.2)
  have hA_sub : ∀ r₁ r₂ : Fin (n + 1), r₁ ≤ r₂ → A r₁ ⊆ A r₂ := fun r₁ r₂ h ↦
    (subset_iff_card_le_of_isChain hM.1 (hAM r₁) (hAM r₂)).mpr (by simp [hAcard, h])
  have hstep : ∀ i : Fin n, ∃ x : Fin n, x ∈ A i.succ \ A i.castSucc := fun i ↦ by
    apply Finset.card_pos.mp
    rw [card_sdiff_of_subset (hA_sub i.castSucc i.succ i.castSucc_le_succ), hAcard, hAcard]; simp
  choose f hf using hstep
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (mem_sdiff.mp (hf j)).2 (hij ▸
        hA_sub i.succ j.castSucc (Fin.succ_le_castSucc_iff.mpr hlt) (mem_sdiff.mp (hf i)).1)
    · exact (mem_sdiff.mp (hf i)).2 (hij.symm ▸
        hA_sub j.succ i.castSucc (Fin.succ_le_castSucc_iff.mpr hlt) (mem_sdiff.mp (hf j)).1)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hpref : ∀ r : Fin (n + 1), permPrefix σ r = A r := fun r ↦ by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hAcard])
    rw [mem_permPrefix] at hx
    exact (σ.apply_symm_apply x) ▸
      hA_sub _ r (show (σ.symm x).1 + 1 ≤ r.1 by omega) (mem_sdiff.mp (hf (σ.symm x))).1
  refine ⟨σ, Finset.ext fun X ↦ ?_⟩; rw [permMaxChain_def, mem_image]
  refine ⟨fun ⟨r, _, h⟩ ↦ h ▸ hpref r ▸ hAM r, fun hX ↦
    ⟨⟨#X, Nat.lt_succ_of_le (card_finset_fin_le X)⟩, mem_univ _, ?_⟩⟩
  rw [hpref]; exact card_injOn_of_isChain hM.1 (hAM _) hX (hAcard _)

/-- Canonical bijection between maximal chains in $2^{[n]}$ (`Finset (Fin n)`) and permutations
`Equiv.Perm (Fin n)`. -/
noncomputable def boolMaxChainEquivPerm (n : ℕ) :
    {M : Finset (Finset (Fin n)) // IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n)))} ≃
      Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (fun σ : Equiv.Perm (Fin n) ↦ ⟨permMaxChain σ, isMaxChain_permMaxChain σ⟩)
    ⟨fun _ _ h ↦ permMaxChain_injective n (congrArg Subtype.val h),
      fun ⟨_, hM⟩ ↦ by obtain ⟨σ, rfl⟩ := exists_permMaxChain_eq hM; exact ⟨σ, rfl⟩⟩).symm

@[simp]
lemma boolMaxChainEquivPerm_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((boolMaxChainEquivPerm n).symm σ).1 = permMaxChain σ := by rfl

@[simp]
lemma permMaxChain_boolMaxChainEquivPerm {n : ℕ}
    (M : {M : Finset (Finset (Fin n)) // IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n)))}) :
    permMaxChain (boolMaxChainEquivPerm n M) = M.1 :=
  congrArg Subtype.val ((boolMaxChainEquivPerm n).symm_apply_apply M)

/-- The finset of all maximal `(· ⊆ ·)`-chains in `Finset (Fin n)`. -/
def boolMaxChains (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image permMaxChain

/-- Definitional unfolding of `boolMaxChains`. -/
theorem boolMaxChains_def (n : ℕ) :
    boolMaxChains n = (Finset.univ : Finset (Equiv.Perm (Fin n))).image permMaxChain := by rfl

@[simp, grind =]
lemma mem_boolMaxChains {n : ℕ} {M : Finset (Finset (Fin n))} :
    M ∈ boolMaxChains n ↔ IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) := by
  rw [boolMaxChains_def, mem_image]
  exact ⟨fun ⟨σ, _, h⟩ ↦ h ▸ isMaxChain_permMaxChain σ,
    fun hM ↦ let ⟨σ, hσ⟩ := exists_permMaxChain_eq hM; ⟨σ, mem_univ _, hσ⟩⟩

/-- The total number of maximal chains in `Finset (Fin n)` is `n!`. -/
@[simp]
theorem card_boolMaxChains (n : ℕ) : #(boolMaxChains n) = n.factorial := by
  rw [boolMaxChains_def, card_image_of_injective _ (permMaxChain_injective n), card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- The subtype of maximal chains in `Finset (Fin n)` has cardinality `n!`. -/
theorem natCard_boolMaxChainSubtype (n : ℕ) :
    Nat.card {M : Finset (Finset (Fin n)) // IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n)))} =
      n.factorial := by
  rw [Nat.card_congr (boolMaxChainEquivPerm n), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

private abbrev LowIdx {n : ℕ} (B : Finset (Fin n)) := {i : Fin n // i.1 < #B}
private abbrev HighIdx {n : ℕ} (B : Finset (Fin n)) := {i : Fin n // #B ≤ i.1}

private def gluePerm {n : ℕ} (B : Finset (Fin n))
    (eLow : LowIdx B ≃ {x : Fin n // x ∈ B})
    (eHigh : HighIdx B ≃ {x : Fin n // x ∉ B}) : Equiv.Perm (Fin n) where
  toFun i := if h : i.1 < #B then (eLow ⟨i, h⟩).1 else (eHigh ⟨i, Nat.not_lt.mp h⟩).1
  invFun x := if hx : x ∈ B then (eLow.symm ⟨x, hx⟩).1 else (eHigh.symm ⟨x, hx⟩).1
  left_inv i := by
    by_cases h : i.1 < #B
    · simp [h, (eLow ⟨i, h⟩).2]
    · simp [h, (eHigh ⟨i, Nat.not_lt.mp h⟩).2]
  right_inv x := by
    by_cases hx : x ∈ B
    · simp [hx, (eLow.symm ⟨x, hx⟩).2]
    · simp [hx, Nat.not_lt.mpr (eHigh.symm ⟨x, hx⟩).2]

private lemma mem_permMaxChain_gluePerm {n : ℕ} (B : Finset (Fin n))
    (eLow : LowIdx B ≃ {x : Fin n // x ∈ B}) (eHigh : HighIdx B ≃ {x : Fin n // x ∉ B}) :
    B ∈ permMaxChain (gluePerm B eLow eHigh) := by
  rw [mem_permMaxChain_iff_forall]; intro i hi; simp [gluePerm, hi]

private def permContainsEquiv {n : ℕ} (B : Finset (Fin n)) :
    {σ : Equiv.Perm (Fin n) // B ∈ permMaxChain σ} ≃
      (LowIdx B ≃ {x : Fin n // x ∈ B}) × (HighIdx B ≃ {x : Fin n // x ∉ B}) where
  toFun := fun ⟨σ, hB⟩ ↦
    have hlow : ∀ i : LowIdx B, σ i.1 ∈ B := fun i ↦ (mem_permMaxChain_iff_forall.mp hB) i.1 i.2
    have hinv : ∀ x : Fin n, x ∈ B → (σ.symm x).1 < #B := fun x hx ↦ by
      have heq := mem_permMaxChain_iff.mp hB; rw [← heq, mem_permPrefix] at hx; exact hx
    have hhigh : ∀ i : HighIdx B, σ i.1 ∉ B := fun i hmem ↦ by
      have hlt := hinv (σ i.1) hmem; simp only [Equiv.symm_apply_apply] at hlt
      exact Nat.not_lt.mpr i.2 hlt
    ({ toFun := fun i ↦ ⟨σ i.1, hlow i⟩, invFun := fun x ↦ ⟨σ.symm x.1, hinv x.1 x.2⟩,
       left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp },
     { toFun := fun i ↦ ⟨σ i.1, hhigh i⟩,
       invFun := fun x ↦ ⟨σ.symm x.1, Nat.le_of_not_lt fun hlt ↦
         x.2 (by simpa using hlow ⟨σ.symm x.1, hlt⟩)⟩,
       left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp })
  invFun := fun p ↦ ⟨gluePerm B p.1 p.2, mem_permMaxChain_gluePerm B p.1 p.2⟩
  left_inv := fun ⟨σ, _⟩ ↦ by ext i; simp [gluePerm]
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext i; simp [gluePerm, i.2])
    (by ext i; simp [gluePerm, Nat.not_lt.mpr i.2])

private lemma card_lowIdx {n : ℕ} (B : Finset (Fin n)) : Fintype.card (LowIdx B) = #B := by
  have hle : #B ≤ n := card_finset_fin_le B
  exact Fintype.card_congr
    { toFun := fun i ↦ ⟨i.1.1, i.2⟩, invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, j.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin #B)

private lemma card_highIdx {n : ℕ} (B : Finset (Fin n)) : Fintype.card (HighIdx B) = n - #B := by
  have hle : #B ≤ n := card_finset_fin_le B
  let e : HighIdx B ≃ Fin (n - #B) :=
    { toFun := fun i ↦ ⟨i.1.1 - #B, by omega⟩
      invFun := fun j ↦ ⟨⟨#B + j.1, by omega⟩, Nat.le_add_right #B j.1⟩
      left_inv := fun i ↦ by
        have hi := i.2
        exact Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin (n - #B))

/-- The number of maximal chains in `Finset (Fin n)` containing `F` is `(#F)! * (n - #F)!`. -/
theorem card_boolMaxChains_filter_mem {n : ℕ} (F : Finset (Fin n)) :
    #((boolMaxChains n).filter fun M ↦ F ∈ M) = (#F).factorial * (n - #F).factorial := by
  have hfilter : (boolMaxChains n).filter (fun M ↦ F ∈ M) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ F ∈ permMaxChain σ).image permMaxChain := by
    ext M; simp only [mem_filter, boolMaxChains_def, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ, rfl⟩, hF⟩; exact ⟨σ, hF, rfl⟩
    · rintro ⟨σ, hF, rfl⟩; exact ⟨⟨σ, rfl⟩, hF⟩
  rw [hfilter, card_image_of_injective _ (permMaxChain_injective n), ← Fintype.card_subtype,
    Fintype.card_congr (permContainsEquiv F), Fintype.card_prod]
  have hc2 : Fintype.card {x : Fin n // x ∉ F} = n - #F := by
    have heq : Fintype.card {x : Fin n // x ∉ F} = #(Fᶜ : Finset (Fin n)) := by
      simp [← Fintype.card_coe]
    rw [heq, card_compl, Fintype.card_fin]
  have e1 : LowIdx F ≃ {x : Fin n // x ∈ F} :=
    Fintype.equivOfCardEq ((card_lowIdx F).trans (Fintype.card_coe F).symm)
  have e2 : HighIdx F ≃ {x : Fin n // x ∉ F} :=
    Fintype.equivOfCardEq ((card_highIdx F).trans hc2.symm)
  rw [Fintype.card_equiv e1, Fintype.card_equiv e2, card_lowIdx, card_highIdx]

/-- Real-valued LYM fiber formula: the number of maximal chains in `Finset (Fin n)` containing
`F` equals `n! / n.choose #F`. -/
theorem card_boolMaxChains_filter_mem_cast {n : ℕ} (F : Finset (Fin n)) :
    (#((boolMaxChains n).filter fun M ↦ F ∈ M) : ℝ) =
      (n.factorial : ℝ) / (n.choose #F : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (n.choose #F : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (card_finset_fin_le F))
  rw [card_boolMaxChains_filter_mem, eq_div_iff hchoose_pos.ne']
  have hid := Nat.choose_mul_factorial_mul_factorial (card_finset_fin_le F)
  calc
    (((#F).factorial * (n - #F).factorial : ℕ) : ℝ) * (n.choose #F : ℝ)
      = ((n.choose #F * (#F).factorial * (n - #F).factorial : ℕ) : ℝ) := by push_cast; ring
    _ = (n.factorial : ℝ) := by exact_mod_cast hid

private lemma card_lowEquiv_filter_mem {n : ℕ} (B F : Finset (Fin n)) (hFB : F ⊆ B) :
    Fintype.card {eLow : LowIdx B ≃ {x : Fin n // x ∈ B} //
        ∀ i : LowIdx B, i.1.1 < #F → (eLow i).1 ∈ F} =
      (#F).factorial * (#B - #F).factorial := by
  classical
  let eIdx : Fin #B ≃ LowIdx B :=
    { toFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 (card_finset_fin_le B)⟩, j.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eVal : {x : Fin n // x ∈ B} ≃ Fin #B := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let F' : Finset (Fin #B) := Finset.univ.filter fun j : Fin #B ↦ (eVal.symm j).1 ∈ F
  have hF'_card : #F' = #F := by
    have hb : F = F'.map ⟨fun j ↦ (eVal.symm j).1,
        fun _ _ h ↦ eVal.symm.injective (Subtype.ext h)⟩ := by
      ext x; simp only [F', mem_map, mem_filter, mem_univ, true_and]
      refine ⟨fun hx ↦ ⟨eVal ⟨x, hFB hx⟩, by simp [hx], ?_⟩, fun ⟨j, hj, hxj⟩ ↦ hxj ▸ hj⟩
      change (eVal.symm (eVal ⟨x, hFB hx⟩)).1 = x; simp
    rw [hb, card_map]
  let tr : {eLow : LowIdx B ≃ {x : Fin n // x ∈ B} //
      ∀ i : LowIdx B, i.1.1 < #F → (eLow i).1 ∈ F} ≃
      {τ : Equiv.Perm (Fin #B) // F' ∈ permMaxChain τ} :=
    { toFun := fun ⟨eLow, h⟩ ↦ ⟨(eIdx.trans eLow).trans eVal, by
        rw [mem_permMaxChain_iff_forall, hF'_card]; intro j hj
        simp only [F', mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.symm_apply_apply]
        exact h (eIdx j) hj⟩
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨(eIdx.symm.trans τ).trans eVal.symm, by
        rw [mem_permMaxChain_iff_forall, hF'_card] at hτ; intro i hi
        simpa [F', eIdx] using hτ (eIdx.symm i) hi⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext; simp }
  rw [Fintype.card_congr tr,
    Fintype.card_of_subtype (Finset.univ.filter fun τ : Equiv.Perm (Fin #B) ↦ F' ∈ permMaxChain τ)
      (by simp)]
  have hfilter : (boolMaxChains #B).filter (fun M ↦ F' ∈ M) =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin #B) ↦ F' ∈ permMaxChain τ).image
        permMaxChain := by
    ext M; simp only [mem_filter, boolMaxChains_def, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨τ, rfl⟩, hF⟩; exact ⟨τ, hF, rfl⟩
    · rintro ⟨τ, hF, rfl⟩; exact ⟨⟨τ, rfl⟩, hF⟩
  have hc := card_boolMaxChains_filter_mem F'
  rw [hfilter, card_image_of_injective _ (permMaxChain_injective #B), hF'_card] at hc
  exact hc

/-- Given $b \subseteq [n]$, an upper-invariant predicate $P$ on maximal chains in $2^{[n]}$, and
$F \subseteq b$, the proportion of maximal chains $M$ satisfying $b \in M \land P(M)$ that also
contain $F$ equals $|F|!(|b| - |F|)!/|b|!$. -/
theorem card_boolMaxChains_filter_mem_of_upper_invariant {n : ℕ}
    (P : Finset (Finset (Fin n)) → Prop) [DecidablePred P]
    {b F : Finset (Fin n)} (hFb : F ⊆ b)
    (hP : ∀ M₁ M₂ : Finset (Finset (Fin n)),
      IsMaxChain (· ⊆ ·) (M₁ : Set (Finset (Fin n))) →
      IsMaxChain (· ⊆ ·) (M₂ : Set (Finset (Fin n))) →
      b ∈ M₁ → b ∈ M₂ →
      (∀ X : Finset (Fin n), #b ≤ #X → (X ∈ M₁ ↔ X ∈ M₂)) →
      (P M₁ ↔ P M₂)) :
    #(((boolMaxChains n).filter fun M ↦ b ∈ M ∧ P M).filter fun M ↦ F ∈ M) * (#b).factorial =
      #((boolMaxChains n).filter fun M ↦ b ∈ M ∧ P M) *
        ((#F).factorial * (#b - #F).factorial) := by
  classical
  let EB := (boolMaxChains n).filter fun M ↦ b ∈ M ∧ P M
  let H := Finset.univ.filter fun eHigh : HighIdx b ≃ {x : Fin n // x ∉ b} ↦
    ∃ eLow : LowIdx b ≃ {x : Fin n // x ∈ b}, P (permMaxChain (gluePerm b eLow eHigh))
  have hglue_congr : ∀ (eLow₁ eLow₂ : LowIdx b ≃ {x : Fin n // x ∈ b})
      (eHigh : HighIdx b ≃ {x : Fin n // x ∉ b}),
      P (permMaxChain (gluePerm b eLow₁ eHigh)) →
        P (permMaxChain (gluePerm b eLow₂ eHigh)) := fun eLow₁ eLow₂ eHigh h1 ↦ by
    refine (hP _ _ (isMaxChain_permMaxChain _) (isMaxChain_permMaxChain _)
      (mem_permMaxChain_gluePerm b eLow₁ eHigh) (mem_permMaxChain_gluePerm b eLow₂ eHigh)
      fun X hX ↦ ?_).mp h1
    simp only [mem_permMaxChain_iff]
    suffices permPrefix (gluePerm b eLow₁ eHigh) ⟨#X, Nat.lt_succ_of_le (card_finset_fin_le X)⟩ =
        permPrefix (gluePerm b eLow₂ eHigh) ⟨#X, Nat.lt_succ_of_le (card_finset_fin_le X)⟩ by
      rw [this]
    ext x; simp only [mem_permPrefix, gluePerm]
    by_cases hx : x ∈ b
    · simp [hx, lt_of_lt_of_le (eLow₁.symm ⟨x, hx⟩).2 hX,
        lt_of_lt_of_le (eLow₂.symm ⟨x, hx⟩).2 hX]
    · simp [hx]
  have hcard : ∀ A : Finset (Fin n), A ⊆ b →
      #(EB.filter fun M ↦ A ∈ M) = #H * ((#A).factorial * (#b - #A).factorial) := fun A hAb ↦ by
    have h1 : EB.filter (fun M ↦ A ∈ M) = (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        b ∈ permMaxChain σ ∧ P (permMaxChain σ) ∧ A ∈ permMaxChain σ).image permMaxChain := by
      ext M; simp only [EB, mem_filter, boolMaxChains_def, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨⟨⟨σ, hσ⟩, hb, hPM⟩, hA⟩ ↦
          ⟨σ, ⟨hσ.symm ▸ hb, hσ.symm ▸ hPM, hσ.symm ▸ hA⟩, hσ⟩,
        fun ⟨σ, ⟨hb, hPM, hA⟩, hσ⟩ ↦ ⟨⟨⟨σ, hσ⟩, hσ ▸ hb, hσ ▸ hPM⟩, hσ ▸ hA⟩⟩
    rw [h1, card_image_of_injective _ (permMaxChain_injective n), ← Fintype.card_subtype]
    have heq_prod : Fintype.card {σ : Equiv.Perm (Fin n) //
          b ∈ permMaxChain σ ∧ P (permMaxChain σ) ∧ A ∈ permMaxChain σ} =
        Fintype.card ({eLow : LowIdx b ≃ {x : Fin n // x ∈ b} //
          ∀ i : LowIdx b, i.1.1 < #A → (eLow i).1 ∈ A} × {eHigh // eHigh ∈ H}) :=
      Fintype.card_congr
        { toFun := fun ⟨σ, hbσ, hPσ, hAσ⟩ ↦
            let p := permContainsEquiv b ⟨σ, hbσ⟩
            (⟨p.1, fun i hi ↦ (mem_permMaxChain_iff_forall.mp hAσ) i.1 hi⟩,
             ⟨p.2, mem_filter.mpr ⟨mem_univ _, p.1, by
              have hgl : gluePerm b p.1 p.2 = σ :=
                congrArg Subtype.val ((permContainsEquiv b).symm_apply_apply ⟨σ, hbσ⟩)
              rwa [hgl]⟩⟩)
          invFun := fun ⟨⟨eLow, heL⟩, ⟨eHigh, heH⟩⟩ ↦
            ⟨gluePerm b eLow eHigh, mem_permMaxChain_gluePerm b eLow eHigh,
              let ⟨_, eLow₀, h₀⟩ := mem_filter.mp heH
              hglue_congr eLow₀ eLow eHigh h₀, by
              rw [mem_permMaxChain_iff_forall]; intro i hi
              have hib : i.1 < #b := lt_of_lt_of_le hi (Finset.card_le_card hAb)
              simpa [gluePerm, hib] using heL ⟨i, hib⟩ hi⟩
          left_inv := fun ⟨_, _, _, _⟩ ↦ by ext; simp [permContainsEquiv, gluePerm]
          right_inv := fun ⟨⟨eLow, _⟩, ⟨eHigh, _⟩⟩ ↦
            let hr := (permContainsEquiv b).apply_symm_apply (eLow, eHigh)
            Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr)) }
    rw [heq_prod, Fintype.card_prod, card_lowEquiv_filter_mem b A hAb,
      Fintype.card_coe H, mul_comm]
  have hEB : #EB = #H * (#b).factorial := by
    have h0 := hcard ∅ (empty_subset b)
    have hfeq : EB.filter (fun M ↦ ∅ ∈ M) = EB := filter_true_of_mem fun M hM ↦ by
      obtain ⟨σ, _, rfl⟩ := mem_image.mp (boolMaxChains_def n ▸ (mem_filter.mp hM).1)
      exact mem_permMaxChain_iff_forall.mpr fun _ hi ↦ by simp at hi
    simpa [hfeq] using h0
  rw [hcard F hFb, hEB]; ring

/-! ### Canonical strictly decreasing chain enumeration and Lemma 2.9 -/

/-- Strictly decreasing enumeration `Fin #Z → Finset (Fin n)` of any `(· ⊆ ·)`-chain finset `Z`. -/
noncomputable def chainDescEnum {n : ℕ} (Z : Finset (Finset (Fin n)))
    (hZ : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n)))) : Fin #Z → Finset (Fin n) :=
  let s := Z.image Finset.card
  have hs : #s = #Z := card_image_of_injOn (card_injOn_of_isChain hZ)
  fun j ↦ Classical.choose (mem_image.mp (orderEmbOfFin_mem s hs ⟨#Z - 1 - j.1, by omega⟩))

private lemma chainDescEnum_mem_and_card {n : ℕ} {Z : Finset (Finset (Fin n))}
    (hZ : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n)))) (j : Fin #Z) :
    chainDescEnum Z hZ j ∈ Z ∧
      #(chainDescEnum Z hZ j) =
        ((Z.image Finset.card).orderEmbOfFin
          (card_image_of_injOn (card_injOn_of_isChain hZ))) ⟨#Z - 1 - j.1, by omega⟩ :=
  Classical.choose_spec
    (mem_image.mp (orderEmbOfFin_mem (Z.image Finset.card)
      (card_image_of_injOn (card_injOn_of_isChain hZ)) ⟨#Z - 1 - j.1, by omega⟩))

/-- Every value of `chainDescEnum Z hZ` lies in `Z`. -/
theorem chainDescEnum_mem {n : ℕ} {Z : Finset (Finset (Fin n))}
    (hZ : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n)))) (j : Fin #Z) :
    chainDescEnum Z hZ j ∈ Z :=
  (chainDescEnum_mem_and_card hZ j).1

/-- `chainDescEnum Z hZ` is strictly antitone under inclusion. -/
theorem chainDescEnum_strictAnti {n : ℕ} {Z : Finset (Finset (Fin n))}
    (hZ : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n)))) :
    StrictAnti (chainDescEnum Z hZ) := by
  intro i j hij
  have hi := chainDescEnum_mem_and_card hZ i
  have hj := chainDescEnum_mem_and_card hZ j
  let emb := (Z.image Finset.card).orderEmbOfFin (card_image_of_injOn (card_injOn_of_isChain hZ))
  have hcard_lt : #(chainDescEnum Z hZ j) < #(chainDescEnum Z hZ i) := by
    rw [hi.2, hj.2]; exact emb.strictMono (by omega : #Z - 1 - j.1 < #Z - 1 - i.1)
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨(subset_iff_card_le_of_isChain hZ hj.1 hi.1).mpr hcard_lt.le,
      fun h ↦ hcard_lt.ne (congrArg Finset.card h)⟩

/-- The range of `chainDescEnum Z hZ` equals `Z`. -/
theorem range_chainDescEnum {n : ℕ} {Z : Finset (Finset (Fin n))}
    (hZ : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n)))) :
    Set.range (chainDescEnum Z hZ) = (Z : Set (Finset (Fin n))) := by
  have himg : Finset.univ.image (chainDescEnum Z hZ) = Z := by
    refine Finset.eq_of_subset_of_card_le (fun X hX ↦ ?_) ?_
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hX; exact chainDescEnum_mem hZ j
    · rw [card_image_of_injective _ (chainDescEnum_strictAnti hZ).injective, card_fin]
  ext X; simpa using Finset.ext_iff.mp himg X

/-- In the range `Z` of a strictly antitone map `F : Fin k → Finset (Fin n)`, the number of sets
strictly containing `F i` is `i`. -/
theorem card_filter_ssubset_of_strictAnti {n k : ℕ} {Z : Finset (Finset (Fin n))}
    {F : Fin k → Finset (Fin n)} (hF : StrictAnti F)
    (hr : Set.range F = (Z : Set (Finset (Fin n)))) (i : Fin k) :
    #(Z.filter fun Y ↦ F i ⊂ Y) = i.1 := by
  have hZ : Z = Finset.univ.image F := by ext X; simpa using (Set.ext_iff.mp hr X).symm
  have hfeq : Z.filter (fun Y ↦ F i ⊂ Y) = (Finset.Iio i).image F := by
    ext Y; rw [hZ]; simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
    refine ⟨fun ⟨⟨j, hY⟩, hss⟩ ↦ ⟨j, ?_, hY⟩, fun ⟨j, hj, hY⟩ ↦ ⟨⟨j, hY⟩, hY ▸ hF hj⟩⟩
    by_contra! hle; exact (hY ▸ hss).not_subset (hF.antitone hle)
  rw [hfeq, card_image_of_injective _ hF.injective, Fin.card_Iio]

/-- Two strictly antitone maps `Fin k → Finset (Fin n)` with the same range are equal. -/
theorem strictAnti_unique_of_range_eq {n k : ℕ} {F₁ F₂ : Fin k → Finset (Fin n)}
    (h₁ : StrictAnti F₁) (h₂ : StrictAnti F₂) (hr : Set.range F₁ = Set.range F₂) :
    F₁ = F₂ := by
  let Z := Finset.univ.image F₂
  have hr₂ : Set.range F₂ = (Z : Set (Finset (Fin n))) := by ext X; simp [Z]
  funext i
  obtain ⟨j, hj⟩ : F₁ i ∈ Set.range F₂ := hr ▸ Set.mem_range_self i
  have hc₁ := card_filter_ssubset_of_strictAnti h₁ (hr.trans hr₂) i
  have hc₂ := card_filter_ssubset_of_strictAnti h₂ hr₂ j
  rw [hj] at hc₂
  exact hj.symm.trans (congrArg F₂ (Fin.ext (hc₂.symm.trans hc₁)))

private lemma card_sdiff_ge_of_strictAnti {n m : ℕ} {G : Fin m → Finset (Fin n)}
    (hG : StrictAnti G) {u v : Fin m} (huv : u ≤ v) :
    v.1 - u.1 ≤ #(G u \ G v) := by
  have hcard_anti : ∀ j : ℕ, (hj : u.1 + j < m) → #(G ⟨u.1 + j, hj⟩) + j ≤ #(G u) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : u.1 + j < m := by omega
      have hlt := Finset.card_lt_card
        (hG (show (⟨u.1 + j, hj'⟩ : Fin m) < ⟨u.1 + (j + 1), hj⟩ by simp))
      have hprev := ih hj'
      omega
  have hle := hcard_anti (v.1 - u.1) (by omega)
  rw [show (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin m) = v from Fin.ext (Nat.add_sub_of_le huv)] at hle
  rw [card_sdiff_of_subset (hG.antitone huv)]
  omega

private lemma choose_le_markedChains_fiber {n k a : ℕ} (ha : 0 < a)
    {ℱ M : Finset (Finset (Fin n))} (hM : IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))))
    (hi : (k - 1) * a + 1 ≤ #(M ∩ ℱ)) :
    (#(M ∩ ℱ) - (k - 1) * (a - 1)).choose k ≤
      #((markedChainsIn n k a ℱ).filter fun p ↦ p.1 = M) := by
  set Z := M ∩ ℱ
  have hZ : IsChain (· ⊆ ·) (Z : Set (Finset (Fin n))) :=
    hM.1.mono fun _ hX ↦ (mem_inter.mp hX).1
  let G := chainDescEnum Z hZ; have hG_anti : StrictAnti G := chainDescEnum_strictAnti hZ
  set m := #Z - (k - 1) * (a - 1)
  have hm_add : m + (k - 1) * (a - 1) = #Z := by
    have := Nat.mul_le_mul_left (k - 1) (Nat.sub_le a 1); omega
  let mkIdx : {T : Finset (Fin m) // #T = k} → Fin k → Fin #Z := fun ⟨T, hT⟩ r ↦
    ⟨((T.orderEmbOfFin hT) r).1 + r.1 * (a - 1), by
      have h1 := ((T.orderEmbOfFin hT) r).2
      have h2 : r.1 * (a - 1) ≤ (k - 1) * (a - 1) := Nat.mul_le_mul_right _ (by omega)
      omega⟩
  let mkPair : {T : Finset (Fin m) // #T = k} →
      Finset (Finset (Fin n)) × Finset (Finset (Fin n)) :=
    fun T ↦ (M, Finset.univ.image (fun r : Fin k ↦ G (mkIdx T r)))
  have hmk_anti : ∀ T, StrictAnti (fun r : Fin k ↦ G (mkIdx T r)) := fun ⟨T, hT⟩ r₁ r₂ hlt ↦ by
    apply hG_anti
    change ((T.orderEmbOfFin hT) r₁).1 + r₁.1 * (a - 1) <
      ((T.orderEmbOfFin hT) r₂).1 + r₂.1 * (a - 1)
    have h1 := (T.orderEmbOfFin hT).strictMono hlt
    have h2 : r₁.1 * (a - 1) ≤ r₂.1 * (a - 1) := Nat.mul_le_mul_right _ hlt.le
    omega
  have hmk_mem : ∀ T, mkPair T ∈ (markedChainsIn n k a ℱ).filter fun p ↦ p.1 = M := fun T ↦ by
    rw [mem_filter, mem_markedChainsIn, isMarkedChain_def]
    refine ⟨⟨⟨hM, ?_, fun r ↦ G (mkIdx T r), hmk_anti T, by ext X; simp [mkPair], fun r ↦ ?_⟩,
      ?_⟩, rfl⟩
    · intro X hX; obtain ⟨r, _, rfl⟩ := mem_image.mp hX
      exact (mem_inter.mp (chainDescEnum_mem hZ _)).1
    · let u := mkIdx T ⟨r.1, by omega⟩; let v := mkIdx T ⟨r.1 + 1, by omega⟩
      have huv_gap : a ≤ v.1 - u.1 := by
        obtain ⟨T', hT'⟩ := T
        have hstep : ((T'.orderEmbOfFin hT') ⟨r.1, by omega⟩).1 + 1 ≤
            ((T'.orderEmbOfFin hT') ⟨r.1 + 1, by omega⟩).1 :=
          (T'.orderEmbOfFin hT').strictMono
            (show (⟨r.1, by omega⟩ : Fin k) < ⟨r.1 + 1, by omega⟩ by simp)
        dsimp [u, v, mkIdx]
        have hmul : (r.1 + 1) * (a - 1) = r.1 * (a - 1) + (a - 1) := Nat.succ_mul _ _
        omega
      exact huv_gap.trans
        (card_sdiff_ge_of_strictAnti hG_anti (show u ≤ v by change u.1 ≤ v.1; omega))
    · intro X hX; obtain ⟨r, _, rfl⟩ := mem_image.mp hX
      exact (mem_inter.mp (chainDescEnum_mem hZ _)).2
  have hmk_inj : Function.Injective mkPair := fun ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq ↦ by
    have himg : Set.range (fun r : Fin k ↦ G (mkIdx ⟨S₁, hS₁⟩ r)) =
        Set.range (fun r : Fin k ↦ G (mkIdx ⟨S₂, hS₂⟩ r)) := by
      ext X; simpa [mkPair] using Finset.ext_iff.mp (congrArg Prod.snd heq) X
    have hfun := strictAnti_unique_of_range_eq (hmk_anti ⟨S₁, hS₁⟩) (hmk_anti ⟨S₂, hS₂⟩) himg
    have hemb_eq : ∀ r : Fin k, S₁.orderEmbOfFin hS₁ r = S₂.orderEmbOfFin hS₂ r := fun r ↦ by
      have hidx := congrArg Fin.val (hG_anti.injective (congrFun hfun r))
      dsimp [mkIdx] at hidx; exact Fin.ext (by omega)
    ext x
    have hreq : Set.range (S₁.orderEmbOfFin hS₁) = Set.range (S₂.orderEmbOfFin hS₂) := by
      rw [show (⇑(S₁.orderEmbOfFin hS₁)) = ⇑(S₂.orderEmbOfFin hS₂) from funext hemb_eq]
    simpa [range_orderEmbOfFin] using Set.ext_iff.mp hreq x
  have hpow : m.choose k = Fintype.card {T : Finset (Fin m) // #T = k} := by
    rw [Fintype.card_of_subtype (Finset.powersetCard k (Finset.univ : Finset (Fin m))) (by simp),
      card_powersetCard, card_univ, Fintype.card_fin]
  rw [hpow, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun T ↦ ⟨mkPair T, hmk_mem T⟩)
    (fun _ _ h ↦ hmk_inj (congrArg Subtype.val h))

/-- If $k, a > 0$, $\varepsilon > 0$, and
$|\mathcal{F}| > ((k - 1)a + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$, then there are at
least $\frac{\varepsilon}{k} n!$ $(k, a)$-marked chains in $2^{[n]}$ whose markers lie in
$\mathcal{F}$. -/
theorem card_markedChainsIn_ge {n k a : ℕ} (hk : 0 < k) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : ((((k - 1) * a : ℕ) : ℝ) + ε) * (n.choose (n / 2) : ℝ) < (#ℱ : ℝ)) :
    (ε / (k : ℝ)) * (n.factorial : ℝ) ≤ (#(markedChainsIn n k a ℱ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_fact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hdouble : (∑ M ∈ boolMaxChains n, (#(M ∩ ℱ) : ℝ)) =
      ∑ F ∈ ℱ, (#((boolMaxChains n).filter fun M ↦ F ∈ M) : ℝ) := by
    simp_rw [← Nat.cast_sum]; congr 1
    calc ∑ M ∈ boolMaxChains n, #(M ∩ ℱ)
        = ∑ M ∈ boolMaxChains n, ∑ F ∈ ℱ, if F ∈ M then 1 else 0 := sum_congr rfl fun M _ ↦ by
            rw [← card_filter]; congr 1; ext F; simp [mem_inter, and_comm]
      _ = ∑ F ∈ ℱ, ∑ M ∈ boolMaxChains n, if F ∈ M then 1 else 0 := sum_comm
      _ = ∑ F ∈ ℱ, #((boolMaxChains n).filter fun M ↦ F ∈ M) :=
            sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
  have hsum_ge : ((((k - 1) * a : ℕ) : ℝ) + ε) * (n.factorial : ℝ) <
      ∑ M ∈ boolMaxChains n, (#(M ∩ ℱ) : ℝ) := by
    rw [hdouble]
    calc ((((k - 1) * a : ℕ) : ℝ) + ε) * (n.factorial : ℝ)
        = ((((k - 1) * a : ℕ) : ℝ) + ε) * (n.choose (n / 2) : ℝ) *
            ((n.factorial : ℝ) / (n.choose (n / 2) : ℝ)) := by field_simp [hmid_pos.ne']
      _ < (#ℱ : ℝ) * ((n.factorial : ℝ) / (n.choose (n / 2) : ℝ)) :=
            mul_lt_mul_of_pos_right hℱ (div_pos hn_fact_pos hmid_pos)
      _ = ∑ _F ∈ ℱ, (n.factorial : ℝ) / (n.choose (n / 2) : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ F ∈ ℱ, (#((boolMaxChains n).filter fun M ↦ F ∈ M) : ℝ) := sum_le_sum fun F _ ↦ by
            rw [card_boolMaxChains_filter_mem_cast]
            exact div_le_div_of_nonneg_left hn_fact_pos.le
              (Nat.cast_pos.mpr (Nat.choose_pos (card_finset_fin_le F)))
              (Nat.cast_le.mpr (Nat.choose_le_middle #F n))
  have hpt : ∀ M ∈ boolMaxChains n,
      ((#(M ∩ ℱ) : ℝ) - (((k - 1) * a : ℕ) : ℝ)) / (k : ℝ) ≤
        (#((markedChainsIn n k a ℱ).filter fun p ↦ p.1 = M) : ℝ) := fun M hM ↦ by
    by_cases hi : (k - 1) * a + 1 ≤ #(M ∩ ℱ)
    · have hfib := choose_le_markedChains_fiber ha (mem_boolMaxChains.mp hM) hi
      set m := #(M ∩ ℱ) - (k - 1) * (a - 1)
      have hm_ge_k : k ≤ m := by
        have : (k - 1) * a = (k - 1) * (a - 1) + (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ha, Nat.mul_add, Nat.mul_one]
        omega
      have hchoose_mul : m ≤ k * m.choose k := by
        have hid := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
        rw [show m - 1 + 1 = m by omega, show k - 1 + 1 = k by omega] at hid
        exact (Nat.mul_one m).symm.le.trans
          ((Nat.mul_le_mul_left m (Nat.choose_pos (by omega))).trans
            (hid.trans (Nat.mul_comm _ _)).le)
      have hsub_le : (#(M ∩ ℱ) : ℝ) - (((k - 1) * a : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hle1 := Nat.mul_le_mul_left (k - 1) (Nat.sub_le a 1)
        have hm_eq : (#(M ∩ ℱ) : ℝ) - (((k - 1) * (a - 1) : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast (Nat.cast_sub (le_trans hle1 (by omega))).symm
        have := Nat.cast_le (α := ℝ).mpr hle1; linarith
      refine (div_le_div_of_nonneg_right hsub_le hk_pos.le).trans
        ((?_ : (m : ℝ) / (k : ℝ) ≤ (m.choose k : ℝ)).trans (Nat.cast_le.mpr hfib))
      rw [div_le_iff₀ hk_pos]
      have : (m : ℝ) ≤ (k : ℝ) * (m.choose k : ℝ) := by exact_mod_cast hchoose_mul
      linarith
    · have hle : (#(M ∩ ℱ) : ℝ) ≤ (((k - 1) * a : ℕ) : ℝ) := by exact_mod_cast (by omega)
      exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hk_pos.le).trans
        (Nat.cast_nonneg _)
  have hpart : ∑ M ∈ boolMaxChains n, (#((markedChainsIn n k a ℱ).filter fun p ↦ p.1 = M) : ℝ) =
      (#(markedChainsIn n k a ℱ) : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [← card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
      hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2))]
    congr 1; ext p; simp only [mem_biUnion, mem_filter, mem_boolMaxChains]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨p.1, (isMarkedChain_def n k a p ▸
      (mem_markedChainsIn.mp hp).1).1, hp, rfl⟩⟩
  calc (ε / (k : ℝ)) * (n.factorial : ℝ) = (ε * (n.factorial : ℝ)) / (k : ℝ) := by ring
    _ ≤ ((∑ M ∈ boolMaxChains n, (#(M ∩ ℱ) : ℝ)) -
          (((k - 1) * a : ℕ) : ℝ) * #(boolMaxChains n)) / (k : ℝ) := by
          rw [card_boolMaxChains]; exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
    _ = ∑ M ∈ boolMaxChains n, ((#(M ∩ ℱ) : ℝ) - (((k - 1) * a : ℕ) : ℝ)) / (k : ℝ) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (#(boolMaxChains n) : ℝ)]
    _ ≤ ∑ M ∈ boolMaxChains n, (#((markedChainsIn n k a ℱ).filter fun p ↦ p.1 = M) : ℝ) :=
          sum_le_sum hpt
    _ = (#(markedChainsIn n k a ℱ) : ℝ) := hpart

end Papers.arxiv_2405_09635
