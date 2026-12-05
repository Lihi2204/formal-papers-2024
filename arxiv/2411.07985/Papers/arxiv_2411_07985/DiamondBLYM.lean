module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Galliano, Ross J. Kang, "Largest
   component in Boolean sublattices", arXiv:2411.07985, https://arxiv.org/abs/2411.07985.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07985.Defs
public import Papers.arxiv_2411_07985.LubellAndSkipless

import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Diamond BLYM Inequality, All-Diamond Bound, and Katona–Tarján ($k = 1$)

Formalization of `Proposition \ref{prop:sharp}` (`exists_family_components_card_eq_two_pow`),
`Theorem \ref{thm:BLYM}` (`blym_inequality`), `Theorem \ref{diamond BLYM}` (`diamond_blym`),
`Theorem \ref{all diamond}` (`card_le_two_pow_mul_choose_of_all_diamond`), and the $k = 1$
Katona–Tarján $\vee$-free theorem (`hasMaxComponentOrder_two_iff_no_vee`,
`katona_tarjan_vee_graph`, `katona_tarjan_of_no_vee`) from `arXiv:2411.07985`
(`condsperner.tex`, lines 137–149, 228–233, 673–753).
-/

public section

namespace Papers.arxiv_2411_07985

open Finset
open scoped FinsetFamily

/-! ### 1. Sharpness Construction and BLYM Inequality -/

section SharpnessAndBLYM

private lemma compGraph_walk_inter_eq {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    {L : Finset (Fin n)} {m : ℕ} (hcard : ∀ F ∈ ℱ, (F ∩ L).card = m)
    {u v : ↥ℱ} (p : (compGraph ℱ).Walk u v) : u.1 ∩ L = v.1 ∩ L := by
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rcases (compGraph_adj_iff.mp hadj).2 with hab | hba
    · exact (eq_of_subset_of_card_le (inter_subset_inter_right hab)
        (by rw [hcard a.1 a.2, hcard b.1 b.2])).trans ih
    · exact (eq_of_subset_of_card_le (inter_subset_inter_right hba)
        (by rw [hcard b.1 b.2, hcard a.1 a.2])).symm.trans ih

/-- Sharpness construction (`Proposition \ref{prop:sharp}`): for all `k ≤ n`, there is a family
`ℱ` of subsets of `Fin n` of cardinality `2 ^ k * (n - k).choose ((n - k) / 2)` whose
comparability graph `compGraph ℱ` has every connected component of order `2 ^ k`. -/
theorem exists_family_components_card_eq_two_pow {k n : ℕ} (hk : k ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      ℱ.card = 2 ^ k * (n - k).choose ((n - k) / 2) ∧
        ∀ C : (compGraph ℱ).ConnectedComponent, Nat.card C.supp = 2 ^ k := by
  classical
  let L : Finset (Fin n) := univ.map (Fin.castLEEmb (Nat.sub_le n k))
  let R : Finset (Fin n) := univ \ L
  have hL_c : L.card = n - k := by rw [card_map, card_univ, Fintype.card_fin]
  have hR_c : R.card = k := by
    rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin, hL_c]; omega
  have hdisj : Disjoint L R := disjoint_sdiff_self_right
  have hunion : L ∪ R = univ := union_sdiff_of_subset (subset_univ L)
  have hinterL : ∀ {A T : Finset (Fin n)}, A ⊆ L → T ⊆ R → (A ∪ T) ∩ L = A := fun hA hT ↦ by
    rw [union_inter_distrib_right, inter_eq_left.mpr hA,
      disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hT), union_empty]
  have hinterR : ∀ {A T : Finset (Fin n)}, A ⊆ L → T ⊆ R → (A ∪ T) ∩ R = T := fun hA hT ↦ by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hA),
      empty_union, inter_eq_left.mpr hT]
  let ℱs := L.powersetCard ((n - k) / 2); let ℱ := (ℱs ×ˢ R.powerset).image fun p ↦ p.1 ∪ p.2
  have hinj_prod : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 ∪ p.2)
      ((ℱs ×ˢ R.powerset : Finset _) : Set _) := fun p₁ h1 p₂ h2 hEq ↦ by
    rcases mem_product.mp (mem_coe.mp h1) with ⟨h1L, h1R⟩
    rcases mem_product.mp (mem_coe.mp h2) with ⟨h2L, h2R⟩
    change p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 at hEq
    exact Prod.ext
      (by rw [← hinterL (mem_powersetCard.mp h1L).1 (mem_powerset.mp h1R),
        ← hinterL (mem_powersetCard.mp h2L).1 (mem_powerset.mp h2R), hEq])
      (by rw [← hinterR (mem_powersetCard.mp h1L).1 (mem_powerset.mp h1R),
        ← hinterR (mem_powersetCard.mp h2L).1 (mem_powerset.mp h2R), hEq])
  have hinterL_mem : ∀ F ∈ ℱ, F ∩ L ∈ ℱs := fun F hF ↦ by
    obtain ⟨⟨Fs, T⟩, hmem, rfl⟩ := mem_image.mp hF
    rcases mem_product.mp hmem with ⟨hFs, hT⟩
    rwa [hinterL (mem_powersetCard.mp hFs).1 (mem_powerset.mp hT)]
  refine ⟨ℱ, ?_, fun C ↦ ?_⟩
  · rw [card_image_of_injOn hinj_prod, card_product, card_powerset, hR_c, card_powersetCard, hL_c,
      mul_comm]
  rw [← card_compFinset_eq_natCard_supp]
  obtain ⟨⟨F₀, hF₀⟩, hC₀⟩ := C.exists_rep; let Fs := F₀ ∩ L
  have hFs := hinterL_mem F₀ hF₀; have hFsL := (mem_powersetCard.mp hFs).1
  have hFs_ℱ : Fs ∈ ℱ := mem_image.mpr ⟨(Fs, ∅), mem_product.mpr ⟨hFs, empty_mem_powerset R⟩,
    union_empty Fs⟩
  have hcomp_eq : compFinset ℱ C = R.powerset.image (Fs ∪ ·) := by
    ext X; rw [mem_compFinset_iff, mem_image (s := R.powerset)]; constructor
    · rintro ⟨_, hXC⟩; obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hC₀.trans hXC.symm)
      have hinter : X ∩ L = Fs := (compGraph_walk_inter_eq
        (fun F hF ↦ (mem_powersetCard.mp (hinterL_mem F hF)).2) p).symm
      exact ⟨X ∩ R, mem_powerset.mpr inter_subset_right,
        by rw [← hinter, ← inter_union_distrib_left, hunion, inter_univ]⟩
    · rintro ⟨T, hT, rfl⟩
      have hXℱ : Fs ∪ T ∈ ℱ := mem_image.mpr ⟨(Fs, T), mem_product.mpr ⟨hFs, hT⟩, rfl⟩
      have hconn : ∀ {Y : Finset (Fin n)} (hY : Y ∈ ℱ), Fs ⊆ Y →
          (compGraph ℱ).connectedComponentMk ⟨Y, hY⟩ =
            (compGraph ℱ).connectedComponentMk ⟨Fs, hFs_ℱ⟩ := fun {Y} hY hsub ↦ by
        by_cases heq : Fs = Y
        · exact congrArg (compGraph ℱ).connectedComponentMk (Subtype.ext heq.symm)
        · exact (SimpleGraph.ConnectedComponent.sound (compGraph_adj_iff.mpr
            ⟨fun h ↦ heq (Subtype.mk.inj h), Or.inl hsub⟩).reachable).symm
      exact ⟨hXℱ, (hconn hXℱ subset_union_left).trans
        ((hconn hF₀ inter_subset_left).symm.trans hC₀)⟩
  have hinjOn : Set.InjOn (Fs ∪ ·) (R.powerset : Set (Finset (Fin n))) := fun T₁ h1 T₂ h2 hEq ↦ by
    change Fs ∪ T₁ = Fs ∪ T₂ at hEq
    rw [← hinterR hFsL (mem_powerset.mp (mem_coe.mp h1)),
      ← hinterR hFsL (mem_powerset.mp (mem_coe.mp h2)), hEq]
  rw [hcomp_eq, card_image_of_injOn hinjOn, card_powerset, hR_c]

/-- Classical BLYM inequality (`Theorem \ref{thm:BLYM}`): for any antichain `ℱ` of subsets of
`Fin n`, `∑ k ∈ range (n + 1), (ℱ # k).card / n.choose k ≤ 1`. -/
theorem blym_inequality (n : ℕ) {ℱ : Finset (Finset (Fin n))}
    (hanti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ∑ k ∈ range (n + 1), ((ℱ # k).card : ℝ) / (n.choose k : ℝ) ≤ 1 := by
  simpa only [Fintype.card_fin] using
    (lubell_yamamoto_meshalkin_inequality_sum_card_div_choose (𝕜 := ℝ) hanti)

end SharpnessAndBLYM

/-! ### 2. Diamond Corners, Intervals, and Meeting Permutations -/

section DiamondIntervals

/-- The bottom corner $\bigcap_{X \in \mathcal{F}'} X$ of a subfamily $\mathcal{F}'$. -/
def diamondBottom {n : ℕ} (ℱ' : Finset (Finset (Fin n))) : Finset (Fin n) :=
  univ.filter fun x ↦ ∀ X ∈ ℱ', x ∈ X

/-- Definitional expansion of `diamondBottom`. -/
theorem diamondBottom_def {n : ℕ} (ℱ' : Finset (Finset (Fin n))) :
    diamondBottom ℱ' = univ.filter fun x ↦ ∀ X ∈ ℱ', x ∈ X := by rw [diamondBottom]

@[simp, grind =] theorem mem_diamondBottom_iff {n : ℕ} {ℱ' : Finset (Finset (Fin n))}
    {x : Fin n} : x ∈ diamondBottom ℱ' ↔ ∀ X ∈ ℱ', x ∈ X := by simp [diamondBottom_def]

/-- The top corner $\bigcup_{X \in \mathcal{F}'} X$ of a subfamily $\mathcal{F}'$. -/
def diamondTop {n : ℕ} (ℱ' : Finset (Finset (Fin n))) : Finset (Fin n) := ℱ'.sup id

/-- Definitional expansion of `diamondTop`. -/
theorem diamondTop_def {n : ℕ} (ℱ' : Finset (Finset (Fin n))) :
    diamondTop ℱ' = ℱ'.sup id := by rw [diamondTop]

@[simp, grind =] theorem mem_diamondTop_iff {n : ℕ} {ℱ' : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ diamondTop ℱ' ↔ ∃ X ∈ ℱ', x ∈ X := by simp [diamondTop_def, mem_sup]

/-- For `A ⊆ B`, `diamondBottom (diamondInterval A B) = A`. -/
theorem diamondBottom_diamondInterval {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    diamondBottom (diamondInterval A B) = A := by
  ext x; rw [mem_diamondBottom_iff]
  exact ⟨fun hx ↦ hx A (mem_diamondInterval_iff.mpr ⟨Subset.rfl, hAB⟩),
    fun hx _ hX ↦ (mem_diamondInterval_iff.mp hX).1 hx⟩

/-- For `A ⊆ B`, `diamondTop (diamondInterval A B) = B`. -/
theorem diamondTop_diamondInterval {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    diamondTop (diamondInterval A B) = B := by
  ext x; rw [mem_diamondTop_iff]
  exact ⟨fun ⟨_, hX, hxX⟩ ↦ (mem_diamondInterval_iff.mp hX).2 hxX,
    fun hx ↦ ⟨B, mem_diamondInterval_iff.mpr ⟨hAB, Subset.rfl⟩, hx⟩⟩

private lemma eq_diamondInterval_corners {n : ℕ} {ℱ' : Finset (Finset (Fin n))}
    (h : IsDiamond ℱ') : ℱ' = diamondInterval (diamondBottom ℱ') (diamondTop ℱ') ∧
      diamondBottom ℱ' ⊆ diamondTop ℱ' := by
  obtain ⟨A, B, hAB, rfl⟩ := isDiamond_iff.mp h
  rw [diamondBottom_diamondInterval hAB, diamondTop_diamondInterval hAB]; exact ⟨rfl, hAB⟩

/-- The finset of connected components of `compGraph ℱ` whose induced subfamily is a diamond. -/
noncomputable def diamondComponents {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    Finset ((compGraph ℱ).ConnectedComponent) :=
  let _ := Classical.decEq (compGraph ℱ).ConnectedComponent
  let _ := Classical.decPred fun C : (compGraph ℱ).ConnectedComponent ↦ IsDiamond (compFinset ℱ C)
  (ℱ.attach.image fun x ↦ (compGraph ℱ).connectedComponentMk x).filter
    fun C ↦ IsDiamond (compFinset ℱ C)

/-- Definitional expansion of `diamondComponents`. -/
theorem diamondComponents_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    diamondComponents ℱ =
      let _ := Classical.decEq (compGraph ℱ).ConnectedComponent
      let _ := Classical.decPred fun C : (compGraph ℱ).ConnectedComponent ↦
        IsDiamond (compFinset ℱ C)
      (ℱ.attach.image fun x ↦ (compGraph ℱ).connectedComponentMk x).filter
        fun C ↦ IsDiamond (compFinset ℱ C) := by rw [diamondComponents]

@[simp, grind =] theorem mem_diamondComponents_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    {C : (compGraph ℱ).ConnectedComponent} :
    C ∈ diamondComponents ℱ ↔ IsDiamond (compFinset ℱ C) := by
  classical
  rw [diamondComponents_def]; dsimp only
  simp only [mem_filter, mem_image, mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ let ⟨⟨F, hF⟩, hC⟩ := C.exists_rep; ⟨⟨F, hF, hC⟩, h⟩⟩

/-- Number $a_{i,j}$ of diamond components of `compGraph ℱ` with bottom corner on layer `i` and
top corner on layer `i + j`. -/
noncomputable def diamondCount {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : ℕ) : ℕ :=
  ((diamondComponents ℱ).filter fun C ↦
    (diamondBottom (compFinset ℱ C)).card = i ∧
      (diamondTop (compFinset ℱ C)).card = i + j).card

/-- Definitional expansion of `diamondCount`. -/
theorem diamondCount_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : ℕ) :
    diamondCount ℱ i j =
      ((diamondComponents ℱ).filter fun C ↦
        (diamondBottom (compFinset ℱ C)).card = i ∧
          (diamondTop (compFinset ℱ C)).card = i + j).card := by rw [diamondCount]

private lemma diamondCount_eq_card_filter {n : ℕ} (ℱ : Finset (Finset (Fin n))) (i j : ℕ)
    [DecidablePred fun C : (compGraph ℱ).ConnectedComponent ↦
      (diamondBottom (compFinset ℱ C)).card = i ∧
        (diamondTop (compFinset ℱ C)).card = i + j] :
    diamondCount ℱ i j = ((diamondComponents ℱ).filter fun C ↦
      (diamondBottom (compFinset ℱ C)).card = i ∧
        (diamondTop (compFinset ℱ C)).card = i + j).card := by
  rw [diamondCount_def]; congr 1; ext C; simp only [mem_filter]

/-- A diamond `[A, B]` with `A ⊆ B` has cardinality `2 ^ (B.card - A.card)`. -/
theorem card_diamondInterval {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    (diamondInterval A B).card = 2 ^ (B.card - A.card) := by
  have hbij : (diamondInterval A B).card = (B \ A).powerset.card :=
    card_bij (fun X _ ↦ X \ A)
      (fun _ hX ↦
        mem_powerset.mpr (sdiff_subset_sdiff (mem_diamondInterval_iff.mp hX).2 Subset.rfl))
      (fun _ hX _ hY hEq ↦ by
        rw [← union_sdiff_of_subset (mem_diamondInterval_iff.mp hX).1,
          ← union_sdiff_of_subset (mem_diamondInterval_iff.mp hY).1, hEq])
      fun T hT ↦ let hTBA := mem_powerset.mp hT; ⟨A ∪ T, mem_diamondInterval_iff.mpr
        ⟨subset_union_left, union_subset hAB (hTBA.trans sdiff_subset)⟩,
        union_sdiff_cancel_left (disjoint_left.mpr fun _ ha ht ↦ (mem_sdiff.mp (hTBA ht)).2 ha)⟩
  rw [hbij, card_powerset, card_sdiff_of_subset hAB]

/-- A permutation `σ` meets `diamondInterval A B` iff every element of `A` precedes every element
outside `B` under `σ`. -/
theorem mem_meetingPerms_diamondInterval_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ meetingPerms (diamondInterval A B) ↔
      ∀ a ∈ A, ∀ b ∉ B, (σ.symm a).val < (σ.symm b).val := by
  rw [mem_meetingPerms_iff]; constructor
  · rintro ⟨X, hX, hXσ⟩ a ha b hb
    rcases mem_diamondInterval_iff.mp hX with ⟨hAX, hXB⟩; rw [mem_permChain_iff] at hXσ
    have ha' : (σ.symm a).val < X.card := mem_permChainSet_iff.mp (hXσ.symm ▸ hAX ha)
    have hb' : X.card ≤ (σ.symm b).val := by
      by_contra hlt; push Not at hlt; exact hb (hXB (hXσ ▸ mem_permChainSet_iff.mpr hlt))
    exact ha'.trans_le hb'
  · intro hord; let k : ℕ := A.sup fun a ↦ (σ.symm a).val + 1
    refine ⟨permChainSet σ k, mem_diamondInterval_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_⟩
    · exact mem_permChainSet_iff.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_sup (f := fun a ↦ (σ.symm a).val + 1) ha))
    · by_contra hbB; have hbk := mem_permChainSet_iff.mp hb
      have hle := Finset.sup_le (s := A) fun a ha ↦ Nat.lt_iff_add_one_le.mp (hord a ha b hbB)
      omega
    · rw [mem_permChain_iff, card_permChainSet σ (Finset.sup_le fun a _ ↦ (σ.symm a).isLt)]

private def extendSubPerm {n : ℕ} (M : Finset (Fin n)) (μ : Equiv.Perm ↥M) :
    Equiv.Perm (Fin n) :=
  (Equiv.sumCompl (· ∈ M)).symm.trans ((μ.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ M)))

private lemma extendSubPerm_apply_mem {n : ℕ} {M : Finset (Fin n)} (μ : Equiv.Perm ↥M)
    {x : Fin n} (hx : x ∈ M) : extendSubPerm M μ x = (μ ⟨x, hx⟩).1 := by
  simp [extendSubPerm, hx]

private lemma split_fin_lt_ge {n : ℕ} {A Bc : Finset (Fin n)} (hdisj : Disjoint A Bc)
    {f : ↥(A ∪ Bc) ≃ Fin (A ∪ Bc).card}
    (hf : ∀ (a : ↥A) (b : ↥Bc), (f ⟨a.1, mem_union_left Bc a.2⟩).val <
        (f ⟨b.1, mem_union_right A b.2⟩).val) :
    (∀ a : ↥A, (f ⟨a.1, mem_union_left Bc a.2⟩).val < A.card) ∧
      (∀ b : ↥Bc, A.card ≤ (f ⟨b.1, mem_union_right A b.2⟩).val) := by
  have hm := (card_union_of_disjoint hdisj).symm
  have hinj : ∀ {S : Finset (Fin n)} (g : ↥S → Fin (A ∪ Bc).card),
      (∀ x y, g x = g y → x = y) → Function.Injective fun x : ↥S ↦ (g x).val :=
    fun g hg _ _ h ↦ hg _ _ (Fin.ext h)
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · have hle : (Bc.attach.image fun b ↦ (f ⟨b.1, mem_union_right A b.2⟩).val).card ≤
        (Ico ((f ⟨a.1, mem_union_left Bc a.2⟩).val + 1) (A ∪ Bc).card).card :=
      card_le_card fun _ hy ↦ by
        obtain ⟨b, _, rfl⟩ := mem_image.mp hy
        exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (hf a b), (f _).isLt⟩
    rw [card_image_of_injective _ (hinj _ fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (f.injective h))),
      card_attach, Nat.card_Ico] at hle
    have := (f ⟨a.1, mem_union_left Bc a.2⟩).isLt; omega
  · have hle : (A.attach.image fun a ↦ (f ⟨a.1, mem_union_left Bc a.2⟩).val).card ≤
        (range (f ⟨b.1, mem_union_right A b.2⟩).val).card :=
      card_le_card fun _ hy ↦ by
        obtain ⟨a, _, rfl⟩ := mem_image.mp hy; exact mem_range.mpr (hf a b)
    rwa [card_image_of_injective _
        (hinj _ fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (f.injective h))),
      card_attach, card_range] at hle

private noncomputable def goodPermEquiv {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    let Bc := univ \ B; let M := A ∪ Bc
    {τ : Equiv.Perm (Fin n) // ∀ a ∈ A, ∀ b ∉ B, (τ a).val < (τ b).val} × Equiv.Perm ↥M ≃
      Equiv.Perm (Fin n) × Equiv.Perm ↥A × Equiv.Perm ↥Bc := by
  classical
  intro Bc M
  let Pgood : Equiv.Perm (Fin n) → Prop := fun τ ↦ ∀ a ∈ A, ∀ b ∉ B, (τ a).val < (τ b).val
  have hdisj : Disjoint A Bc := disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp hb).2 (hAB ha)
  have hm : A.card + Bc.card = M.card := (card_union_of_disjoint hdisj).symm
  let e1 : {τ : Equiv.Perm (Fin n) // Pgood τ} × Equiv.Perm ↥M ≃
      {p : Equiv.Perm (Fin n) × Equiv.Perm ↥M // Pgood (p.1 * extendSubPerm M p.2)} :=
    ⟨fun ⟨⟨τ, hτ⟩, μ⟩ ↦ ⟨⟨τ * (extendSubPerm M μ)⁻¹, μ⟩,
        fun a ha b hb ↦ by simpa [mul_assoc] using hτ a ha b hb⟩,
      fun ⟨⟨τ, μ⟩, h⟩ ↦ ⟨⟨τ * extendSubPerm M μ, h⟩, μ⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp [mul_assoc],
      fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp [mul_assoc]⟩
  let e2 : {p : Equiv.Perm (Fin n) × Equiv.Perm ↥M // Pgood (p.1 * extendSubPerm M p.2)} ≃
      Σ τ : Equiv.Perm (Fin n), {μ : Equiv.Perm ↥M // Pgood (τ * extendSubPerm M μ)} :=
    ⟨fun ⟨⟨τ, μ⟩, h⟩ ↦ ⟨τ, ⟨μ, h⟩⟩, fun ⟨τ, ⟨μ, h⟩⟩ ↦ ⟨⟨τ, μ⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  let e3 : ∀ τ : Equiv.Perm (Fin n), {μ : Equiv.Perm ↥M // Pgood (τ * extendSubPerm M μ)} ≃
      {f : ↥M ≃ Fin M.card // ∀ (a : ↥A) (b : ↥Bc),
        (f ⟨a.1, mem_union_left Bc a.2⟩).val < (f ⟨b.1, mem_union_right A b.2⟩).val} := fun τ ↦
    let iso := (M.image τ).orderIsoOfFin (card_image_of_injective M τ.injective)
    let eτ : ↥M ≃ M.image τ :=
      ⟨fun x ↦ ⟨τ x.1, mem_image_of_mem τ x.2⟩,
        fun y ↦ ⟨τ.symm y.1, let ⟨x, hx, hxy⟩ := mem_image.mp y.2; by simpa [← hxy] using hx⟩,
        fun ⟨_, _⟩ ↦ Subtype.ext (τ.symm_apply_apply _),
        fun ⟨_, _⟩ ↦ Subtype.ext (τ.apply_symm_apply _)⟩
    let eM : ↥M ≃ Fin M.card := eτ.trans iso.symm.toEquiv
    { toFun := fun ⟨μ, hμ⟩ ↦ ⟨μ.trans eM, fun a b ↦ by
        have hlt := hμ a.1 a.2 b.1 (mem_sdiff.mp b.2).2
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          extendSubPerm_apply_mem μ (mem_union_left Bc a.2),
          extendSubPerm_apply_mem μ (mem_union_right A b.2)] at hlt
        exact iso.symm.lt_iff_lt.mpr hlt⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f.trans eM.symm, fun a ha b hb ↦ by
        have hbBc := mem_sdiff.mpr ⟨mem_univ b, hb⟩
        have haM := mem_union_left Bc ha; have hbM := mem_union_right A hbBc
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          extendSubPerm_apply_mem _ haM, extendSubPerm_apply_mem _ hbM]
        change (eτ (eτ.symm (iso (f ⟨a, haM⟩)))).1.val < (eτ (eτ.symm (iso (f ⟨b, hbM⟩)))).1.val
        rw [eτ.apply_symm_apply, eτ.apply_symm_apply]
        exact iso.lt_iff_lt.mpr (hf ⟨a, ha⟩ ⟨b, hbBc⟩)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ eM.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ eM.apply_symm_apply _) }
  let e4 : {f : ↥M ≃ Fin M.card // ∀ (a : ↥A) (b : ↥Bc), (f ⟨a.1, mem_union_left Bc a.2⟩).val
      < (f ⟨b.1, mem_union_right A b.2⟩).val} ≃ (↥A ≃ Fin A.card) × (↥Bc ≃ Fin Bc.card) :=
    { toFun := fun ⟨f, hf⟩ ↦
        have hsp := split_fin_lt_ge hdisj hf
        let gA : ↥A → Fin A.card := fun a ↦ ⟨(f ⟨a.1, mem_union_left Bc a.2⟩).val, hsp.1 a⟩
        let gBc : ↥Bc → Fin Bc.card := fun b ↦ ⟨(f ⟨b.1, mem_union_right A b.2⟩).val - A.card,
          by have := hsp.2 b; have := (f ⟨b.1, mem_union_right A b.2⟩).isLt; omega⟩
        (Equiv.ofBijective gA ((Fintype.bijective_iff_injective_and_card gA).mpr
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (f.injective (Fin.ext
            (show (gA _).val = (gA _).val from congrArg Fin.val h)))), by simp⟩),
         Equiv.ofBijective gBc ((Fintype.bijective_iff_injective_and_card gBc).mpr
          ⟨fun b₁ b₂ h ↦ by
            have := hsp.2 b₁; have := hsp.2 b₂; have hv := congrArg Fin.val h
            change (f ⟨b₁.1, _⟩).val - A.card = (f ⟨b₂.1, _⟩).val - A.card at hv
            exact Subtype.ext (Subtype.mk.inj (f.injective (Fin.ext (by omega)))), by simp⟩))
      invFun := fun ⟨pA, pBc⟩ ↦
        let hmap : ↥M → Fin M.card := fun x ↦
          if hx : x.1 ∈ A then ⟨(pA ⟨x.1, hx⟩).val, by omega⟩
          else ⟨A.card + (pBc ⟨x.1, (mem_union.mp x.2).resolve_left hx⟩).val, by omega⟩
        have hinj : Function.Injective hmap := fun x₁ x₂ h ↦ by
          dsimp [hmap] at h
          by_cases h1 : x₁.1 ∈ A <;> by_cases h2 : x₂.1 ∈ A <;>
            simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at h
          · exact Subtype.ext (Subtype.mk.inj (pA.injective (Fin.ext h)))
          · have := (pA ⟨x₁.1, h1⟩).isLt; omega
          · have := (pA ⟨x₂.1, h2⟩).isLt; omega
          · exact Subtype.ext (Subtype.mk.inj (pBc.injective (Fin.ext (Nat.add_left_cancel h))))
        ⟨Equiv.ofBijective hmap
            ((Fintype.bijective_iff_injective_and_card hmap).mpr ⟨hinj, by simp⟩),
          fun a b ↦ by
            have hbA : b.1 ∉ A := fun h ↦ disjoint_left.mp hdisj h b.2
            dsimp [hmap]; simp only [a.2, hbA, ↓reduceDIte]; have := (pA a).isLt; omega⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ Fin.ext (by
        by_cases hx : x.1 ∈ A
        · simp [hx]
        · have hxBc := (mem_union.mp x.2).resolve_left hx
          have hge := (split_fin_lt_ge hdisj hf).2 ⟨x.1, hxBc⟩
          have hfx : (f ⟨x.1, mem_union_right A hxBc⟩).val = (f x).val :=
            congrArg (fun z ↦ (f z).val) (Subtype.ext rfl)
          simp only [hx, ↓reduceDIte, Equiv.ofBijective_apply]; rw [hfx] at hge ⊢; omega))
      right_inv := fun _ ↦ Prod.ext (Equiv.ext fun _ ↦ Fin.ext (by simp))
        (Equiv.ext fun b ↦ Fin.ext (by
          have hbA : b.1 ∉ A := fun h ↦ disjoint_left.mp hdisj h b.2; simp [hbA])) }
  let e5 := Equiv.prodCongr
    (Equiv.equivCongr (Equiv.refl ↥A) (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm)
    (Equiv.equivCongr (Equiv.refl ↥Bc) (Fintype.equivFinOfCardEq (Fintype.card_coe Bc)).symm)
  exact e1.trans (e2.trans ((Equiv.sigmaCongrRight fun τ ↦ (e3 τ).trans (e4.trans e5)).trans
    (Equiv.sigmaEquivProd _ _)))

/-- Exact factorial identity for the number of permutations meeting a diamond `[A, B]`
(`A ⊆ B`): `(meetingPerms (diamondInterval A B)).card * (n - (B.card - A.card)).factorial =
n.factorial * A.card.factorial * (n - B.card).factorial`. -/
theorem card_meetingPerms_diamondInterval {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    (meetingPerms (diamondInterval A B)).card * (n - (B.card - A.card)).factorial =
      n.factorial * A.card.factorial * (n - B.card).factorial := by
  classical
  let Bc := univ \ B; let M := A ∪ Bc
  let Pgood : Equiv.Perm (Fin n) → Prop := fun τ ↦ ∀ a ∈ A, ∀ b ∉ B, (τ a).val < (τ b).val
  have hdisj : Disjoint A Bc := disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp hb).2 (hAB ha)
  have hBc_c : Bc.card = n - B.card := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
  have hM_c : M.card = n - (B.card - A.card) := by
    rw [card_union_of_disjoint hdisj, hBc_c]
    have := card_le_card hAB; have : B.card ≤ n := by simpa using B.card_le_univ
    omega
  have hsymm : (meetingPerms (diamondInterval A B)).card = (univ.filter Pgood).card :=
    card_bij (fun σ _ ↦ σ.symm)
      (fun _ hσ ↦ mem_filter.mpr ⟨mem_univ _, mem_meetingPerms_diamondInterval_iff.mp hσ⟩)
      (fun _ _ _ _ h ↦ Equiv.symm_bijective.injective h)
      fun τ hτ ↦ ⟨τ.symm, mem_meetingPerms_diamondInterval_iff.mpr fun a ha b hb ↦ by
        simpa using (mem_filter.mp hτ).2 a ha b hb, Equiv.symm_symm τ⟩
  have hcard := Fintype.card_congr (goodPermEquiv hAB)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at hcard
  change (univ.filter Pgood).card * M.card.factorial =
    n.factorial * (A.card.factorial * Bc.card.factorial) at hcard
  rw [← hsymm, hM_c, hBc_c, ← mul_assoc] at hcard; exact hcard

end DiamondIntervals

/-! ### 3. Diamond BLYM Inequality and All-Diamond Component Bound -/

section DiamondBLYM

private lemma sum_diamondComponents_eq {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hdiam : ∀ C : (compGraph ℱ).ConnectedComponent, IsDiamond (compFinset ℱ C))
    {β : Type*} [AddCommMonoid β] (f : ℕ → ℕ → β) :
    (∑ C ∈ diamondComponents ℱ, f (diamondBottom (compFinset ℱ C)).card
      ((diamondTop (compFinset ℱ C)).card - (diamondBottom (compFinset ℱ C)).card)) =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), diamondCount ℱ i j • f i j := by
  classical
  let s := diamondComponents ℱ
  let key : (compGraph ℱ).ConnectedComponent → ℕ × ℕ := fun C ↦
    ((diamondBottom (compFinset ℱ C)).card,
      (diamondTop (compFinset ℱ C)).card - (diamondBottom (compFinset ℱ C)).card)
  have hmaps : ∀ C ∈ s, key C ∈ range (n + 1) ×ˢ range (n + 1) := fun C _ ↦
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using (diamondBottom (compFinset ℱ C)).card_le_univ)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_of_le_add ((by
        simpa using (diamondTop (compFinset ℱ C)).card_le_univ :
          (diamondTop (compFinset ℱ C)).card ≤ n).trans (Nat.le_add_right _ _))))⟩
  symm; rw [← sum_product' (range (n + 1)) (range (n + 1)) (fun i j ↦ diamondCount ℱ i j • f i j),
    ← sum_fiberwise_of_maps_to' hmaps (fun p : ℕ × ℕ ↦ f p.1 p.2)]
  refine sum_congr rfl fun p _ ↦ ?_
  have hfilt : s.filter (fun C ↦ key C = p) = s.filter (fun C ↦
      (diamondBottom (compFinset ℱ C)).card = p.1 ∧
        (diamondTop (compFinset ℱ C)).card = p.1 + p.2) := by
    ext C; simp only [mem_filter, and_congr_right_iff]; intro _
    have hAB := card_le_card (eq_diamondInterval_corners (hdiam C)).2
    simp only [key, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  rw [sum_const, hfilt, ← diamondCount_eq_card_filter]

/-- Diamond BLYM inequality (`Theorem \ref{diamond BLYM}`): if every connected component of
`compGraph ℱ` is a diamond, then
`∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (diamondCount ℱ i j : ℝ) / ((n - j).choose i : ℝ) ≤ 1`.
-/
theorem diamond_blym {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hdiam : ∀ C : (compGraph ℱ).ConnectedComponent, IsDiamond (compFinset ℱ C)) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (diamondCount ℱ i j : ℝ) / ((n - j).choose i : ℝ) ≤ 1 := by
  classical
  let s := diamondComponents ℱ
  let invCh : (compGraph ℱ).ConnectedComponent → ℝ := fun C ↦ (1 : ℝ) /
    (((n - ((diamondTop (compFinset ℱ C)).card - (diamondBottom (compFinset ℱ C)).card)).choose
      (diamondBottom (compFinset ℱ C)).card : ℕ) : ℝ)
  have hcomp_term : ∀ C ∈ s, invCh C =
      ((meetingPerms (compFinset ℱ C)).card : ℝ) / (n.factorial : ℝ) := fun C _ ↦ by
    obtain ⟨heq_int, hAB⟩ := eq_diamondInterval_corners (hdiam C)
    let A := diamondBottom (compFinset ℱ C); let B := diamondTop (compFinset ℱ C)
    have hB_le : B.card ≤ n := by simpa using B.card_le_univ
    have hAB_c : A.card ≤ B.card := card_le_card hAB
    have hi_le : A.card ≤ n - (B.card - A.card) := by omega
    have hmeet := card_meetingPerms_diamondInterval hAB; rw [← heq_int] at hmeet
    have hch := Nat.choose_mul_factorial_mul_factorial hi_le
    rw [show n - (B.card - A.card) - A.card = n - B.card by omega] at hch
    have hnat' : (meetingPerms (compFinset ℱ C)).card *
        (n - (B.card - A.card)).choose A.card = n.factorial :=
      Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) <| by
        rw [mul_assoc, ← mul_assoc ((n - (B.card - A.card)).choose A.card), hch, hmeet, mul_assoc]
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'), one_mul]
    exact_mod_cast hnat'.symm
  have hsum_le : ∑ C ∈ s, (meetingPerms (compFinset ℱ C)).card ≤ n.factorial := by
    rw [← card_biUnion fun _ _ _ _ hne ↦ disjoint_meetingPerms_compFinset ℱ hne]
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_perm, Fintype.card_fin])
  have hgroup := sum_diamondComponents_eq hdiam (fun i j : ℕ ↦ (1 : ℝ) / ((n - j).choose i : ℝ))
  simp_rw [nsmul_eq_mul, mul_one_div] at hgroup
  calc ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (diamondCount ℱ i j : ℝ) / ((n - j).choose i : ℝ)
      = ∑ C ∈ s, invCh C := hgroup.symm
    _ = (∑ C ∈ s, ((meetingPerms (compFinset ℱ C)).card : ℝ)) / (n.factorial : ℝ) := by
        rw [sum_congr rfl hcomp_term]; simp_rw [div_eq_mul_inv, ← sum_mul]
    _ ≤ (n.factorial : ℝ) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsum_le) (Nat.cast_nonneg _)
    _ = 1 := div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')

private lemma choose_half_le_two_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    m.choose (m / 2) ≤ 2 * (m - 1).choose ((m - 1) / 2) := by
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hmul : m * (m - 1).choose (q - 1) = m.choose q * q := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (q - 1)
      rwa [show m - 1 + 1 = m by omega, show q - 1 + 1 = q by omega] at h
    have heq : m.choose q = 2 * (m - 1).choose (q - 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 1 ≤ q) (by rw [← hmul, show m = 2 * q by omega]; ring)
    rw [show m / 2 = q by omega, show (m - 1) / 2 = q - 1 by omega]; exact heq.le
  · have hmul : m * (m - 1).choose q = m.choose (q + 1) * (q + 1) := by
      have h := Nat.add_one_mul_choose_eq (m - 1) q; rwa [show m - 1 + 1 = m by omega] at h
    have hle : m.choose q * (q + 1) ≤ (2 * (m - 1).choose q) * (q + 1) := by
      rw [← Nat.choose_symm (by omega : q ≤ m), show m - q = q + 1 by omega, ← hmul]
      exact (Nat.mul_le_mul_right _ (by omega : m ≤ 2 * (q + 1))).trans_eq (by ring)
    rw [show m / 2 = q by omega, show (m - 1) / 2 = q by omega]
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos q)

/-- Binomial monotonicity across diamond heights: for `j ≤ k ≤ n` and any `i`,
`2 ^ j * (n - j).choose i ≤ 2 ^ k * (n - k).choose ((n - k) / 2)`. -/
theorem two_pow_mul_choose_le {i j k n : ℕ} (hj : j ≤ k) (hk : k ≤ n) :
    2 ^ j * (n - j).choose i ≤ 2 ^ k * (n - k).choose ((n - k) / 2) := by
  suffices h2 : ∀ d : ℕ, j + d ≤ n → 2 ^ j * (n - j).choose ((n - j) / 2) ≤
      2 ^ (j + d) * (n - (j + d)).choose ((n - (j + d)) / 2) by
    have h3 := h2 (k - j) (by omega); rw [show j + (k - j) = k by omega] at h3
    exact (Nat.mul_le_mul_left _ (Nat.choose_le_middle i (n - j))).trans h3
  intro d hd; induction d with
  | zero => simp
  | succ d ih =>
    calc 2 ^ j * (n - j).choose ((n - j) / 2)
        ≤ 2 ^ (j + d) * (n - (j + d)).choose ((n - (j + d)) / 2) := ih (by omega)
      _ ≤ 2 ^ (j + d) * (2 * (n - (j + d) - 1).choose ((n - (j + d) - 1) / 2)) :=
          Nat.mul_le_mul_left _ (choose_half_le_two_mul_pred (by omega))
      _ = 2 ^ (j + (d + 1)) * (n - (j + (d + 1))).choose ((n - (j + (d + 1))) / 2) := by
          rw [show j + (d + 1) = (j + d) + 1 by omega, pow_succ,
            show n - (j + d) - 1 = n - (j + d + 1) by omega]; ring

/-- All-diamond bound (`Theorem \ref{all diamond}`): if `k ≤ n` and every connected component of
`compGraph ℱ` is a diamond of height at most `k`, then
`ℱ.card ≤ 2 ^ k * (n - k).choose ((n - k) / 2)`. -/
theorem card_le_two_pow_mul_choose_of_all_diamond {k n : ℕ} (hk : k ≤ n)
    {ℱ : Finset (Finset (Fin n))}
    (hdiam : ∀ C : (compGraph ℱ).ConnectedComponent,
      ∃ A B : Finset (Fin n), A ⊆ B ∧ B.card - A.card ≤ k ∧
        compFinset ℱ C = diamondInterval A B) :
    ℱ.card ≤ 2 ^ k * (n - k).choose ((n - k) / 2) := by
  classical
  have hdiam' : ∀ C, IsDiamond (compFinset ℱ C) := fun C ↦
    let ⟨A, B, hAB, _, hEq⟩ := hdiam C; isDiamond_iff.mpr ⟨A, B, hAB, hEq⟩
  let s := diamondComponents ℱ
  have hunion : s.biUnion (compFinset ℱ) = ℱ := by
    ext F; simp only [mem_biUnion, mem_diamondComponents_iff, mem_compFinset_iff, s]
    exact ⟨fun ⟨_, _, hF, _⟩ ↦ hF,
      fun hF ↦ ⟨(compGraph ℱ).connectedComponentMk ⟨F, hF⟩, hdiam' _, hF, rfl⟩⟩
  have hgroup := sum_diamondComponents_eq hdiam' (fun _ j : ℕ ↦ 2 ^ j)
  simp_rw [smul_eq_mul, mul_comm (diamondCount ℱ _ _)] at hgroup
  have hfib : ℱ.card = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), 2 ^ j * diamondCount ℱ i j := by
    rw [← hgroup]; conv_lhs => rw [← hunion]
    rw [card_biUnion fun _ _ _ _ hne ↦ compFinset_disjoint ℱ hne]
    refine sum_congr rfl fun C _ ↦ ?_
    obtain ⟨heq_int, hAB⟩ := eq_diamondInterval_corners (hdiam' C)
    conv_lhs => rw [heq_int, card_diamondInterval hAB]
  let M : ℕ := 2 ^ k * (n - k).choose ((n - k) / 2)
  have hterm : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1), ((2 ^ j * diamondCount ℱ i j : ℕ) : ℝ) ≤
      (M : ℝ) * ((diamondCount ℱ i j : ℝ) / ((n - j).choose i : ℝ)) := fun i _ j _ ↦ by
    by_cases h0 : diamondCount ℱ i j = 0
    · simp [h0]
    · obtain ⟨C, hC⟩ :=
        card_pos.mp ((diamondCount_eq_card_filter ℱ i j).symm ▸ Nat.pos_of_ne_zero h0)
      rcases (mem_filter.mp hC).2 with ⟨hiC, hijC⟩
      obtain ⟨A', B', hA'B', hheight, hEq'⟩ := hdiam C
      have hAB_c := card_le_card hA'B'; have hB_le : B'.card ≤ n := by simpa using B'.card_le_univ
      have hA' : diamondBottom (compFinset ℱ C) = A' := hEq' ▸ diamondBottom_diamondInterval hA'B'
      have hB' : diamondTop (compFinset ℱ C) = B' := hEq' ▸ diamondTop_diamondInterval hA'B'
      rw [← hA', hiC] at hheight hAB_c; rw [← hB', hijC] at hheight hAB_c hB_le
      rw [Nat.cast_mul, mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
      have hnat_le : 2 ^ j * diamondCount ℱ i j * (n - j).choose i ≤ M * diamondCount ℱ i j := by
        rw [mul_right_comm]
        exact Nat.mul_le_mul_right _ (two_pow_mul_choose_le (by omega) hk)
      exact_mod_cast hnat_le
  have hreal : (ℱ.card : ℝ) ≤ (M : ℝ) := calc
    (ℱ.card : ℝ) = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        ((2 ^ j * diamondCount ℱ i j : ℕ) : ℝ) := by exact_mod_cast hfib
    _ ≤ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (M : ℝ) * ((diamondCount ℱ i j : ℝ) / ((n - j).choose i : ℝ)) :=
        sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = (M : ℝ) * ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
        (diamondCount ℱ i j : ℝ) / ((n - j).choose i : ℝ) := by simp_rw [mul_sum]
    _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left (diamond_blym hdiam') (Nat.cast_nonneg _)
    _ = (M : ℝ) := mul_one _
  exact_mod_cast hreal

end DiamondBLYM

/-! ### 4. Katona–Tarján Theorem ($k = 1$, $\vee$-Free Case) -/

section KatonaTarjan

private lemma walk_subset_pair {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : ∀ w, G.Adj u w → w = v) (hv : ∀ w, G.Adj v w → w = u)
    {a b : V} (p : G.Walk a b) (ha : a = u ∨ a = v) : b = u ∨ b = v := by
  induction p with
  | nil => exact ha
  | @cons _ y _ hxy _ ih =>
    apply ih; rcases ha with rfl | rfl
    · exact Or.inr (hu y hxy)
    · exact Or.inl (hv y hxy)

/-- A family `ℱ` has all connected components of `compGraph ℱ` of order at most `2` if and
only if `compGraph ℱ` contains no copy of the 3-vertex path $P_3$ ($\vee$-shaped graph). -/
theorem hasMaxComponentOrder_two_iff_no_vee {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    hasMaxComponentOrder ℱ 2 ↔
      ¬ ∃ u v w : ↥ℱ, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
        (compGraph ℱ).Adj u v ∧ (compGraph ℱ).Adj u w := by
  rw [hasMaxComponentOrder_iff_card_compFinset]; constructor
  · rintro hmax ⟨u, v, w, huv, hvw, huw, hadjuv, hadjuw⟩
    let C := (compGraph ℱ).connectedComponentMk u
    have hsub : ({u.1, v.1, w.1} : Finset (Finset (Fin n))) ⊆ compFinset ℱ C := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_compFinset_iff.mpr ⟨u.2, rfl⟩
      · exact mem_compFinset_iff.mpr
          ⟨v.2, (SimpleGraph.ConnectedComponent.sound hadjuv.reachable).symm⟩
      · exact mem_compFinset_iff.mpr
          ⟨w.2, (SimpleGraph.ConnectedComponent.sound hadjuw.reachable).symm⟩
    have hnot : u.1 ∉ ({v.1, w.1} : Finset (Finset (Fin n))) := by
      rw [mem_insert, mem_singleton]
      exact fun h ↦ h.elim (fun e ↦ huv (Subtype.ext e)) (fun e ↦ huw (Subtype.ext e))
    have hcard3 : ({u.1, v.1, w.1} : Finset (Finset (Fin n))).card = 3 := by
      rw [card_insert_of_notMem hnot, card_pair fun e ↦ hvw (Subtype.ext e)]
    have hle := (card_le_card hsub).trans (hmax C); omega
  · intro hnoP3 C; obtain ⟨u, huC⟩ := C.exists_rep
    by_cases hadj : ∃ v : ↥ℱ, (compGraph ℱ).Adj u v
    · obtain ⟨v, huv⟩ := hadj
      have hu_nb : ∀ w, (compGraph ℱ).Adj u w → w = v := fun w huw ↦ by
        by_contra hne; exact hnoP3 ⟨u, v, w, huv.ne, Ne.symm hne, huw.ne, huv, huw⟩
      have hv_nb : ∀ w, (compGraph ℱ).Adj v w → w = u := fun w hvw ↦ by
        by_contra hne; exact hnoP3 ⟨v, u, w, huv.ne', Ne.symm hne, hvw.ne, huv.symm, hvw⟩
      have hsub : compFinset ℱ C ⊆ {u.1, v.1} := fun X hX ↦ by
        obtain ⟨_, hXC⟩ := mem_compFinset_iff.mp hX
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (huC.trans hXC.symm)
        cases walk_subset_pair hu_nb hv_nb p (Or.inl rfl) with
        | inl h => exact mem_insert.mpr (Or.inl (congrArg Subtype.val h))
        | inr h => exact mem_insert_of_mem (mem_singleton.mpr (congrArg Subtype.val h))
      exact (card_le_card hsub).trans card_le_two
    · push Not at hadj
      have hsub : compFinset ℱ C ⊆ {u.1} := fun X hX ↦ by
        obtain ⟨_, hXC⟩ := mem_compFinset_iff.mp hX
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (huC.trans hXC.symm)
        cases p with
        | nil => exact mem_singleton.mpr rfl
        | @cons _ w _ huw _ => exact absurd huw (hadj w)
      exact (card_le_card hsub).trans (by simp)

private lemma adj_of_two_elem_component {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    {C : (compGraph ℱ).ConnectedComponent} {A B : Finset (Fin n)} (hAB : A ≠ B)
    (hC : compFinset ℱ C = {A, B}) {hA : A ∈ ℱ} {hB : B ∈ ℱ} :
    (compGraph ℱ).Adj ⟨A, hA⟩ ⟨B, hB⟩ := by
  have hAC : (compGraph ℱ).connectedComponentMk ⟨A, hA⟩ = C :=
    (mem_compFinset_iff.mp (hC ▸ mem_insert_self A {B})).2
  have hBC : (compGraph ℱ).connectedComponentMk ⟨B, hB⟩ = C :=
    (mem_compFinset_iff.mp (hC ▸ mem_insert_of_mem (mem_singleton_self B))).2
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hAC.trans hBC.symm)
  suffices ∀ {x y : ↥ℱ}, (compGraph ℱ).Walk x y → (compGraph ℱ).connectedComponentMk x = C →
      x.1 = A → x ≠ y → (compGraph ℱ).Adj ⟨A, hA⟩ ⟨B, hB⟩ from
    this p hAC rfl (fun h ↦ hAB (congrArg Subtype.val h))
  intro x y p; induction p with
  | nil => intro _ _ hxy; exact absurd rfl hxy
  | @cons x z y hxz _ ih =>
    intro hx hxA hxy
    have hzC := (SimpleGraph.ConnectedComponent.sound hxz.reachable).symm.trans hx
    rcases mem_insert.mp (hC ▸ mem_compFinset_iff.mpr ⟨z.2, hzC⟩) with hzA | hzB
    · exact ih hzC hzA fun hzy ↦
        hxy (Subtype.ext (hxA.trans (hzA.symm.trans (congrArg Subtype.val hzy))))
    · rw [mem_singleton] at hzB
      rwa [← show x = ⟨A, hA⟩ from Subtype.ext hxA, ← show z = ⟨B, hB⟩ from Subtype.ext hzB]

private lemma skipless_maxComp_two_all_diamond {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hskip : IsSkipless ℱ) (hmax : hasMaxComponentOrder ℱ 2) :
    ∀ C : (compGraph ℱ).ConnectedComponent,
      ∃ A B : Finset (Fin n), A ⊆ B ∧ B.card - A.card ≤ 1 ∧
        compFinset ℱ C = diamondInterval A B := by
  intro C
  have hle := hasMaxComponentOrder_iff_card_compFinset.mp hmax C
  have hpos := (compFinset_nonempty ℱ C).card_pos
  rcases Nat.lt_or_eq_of_le hle with hlt | htwo
  · obtain ⟨A, hA⟩ := card_eq_one.mp (by omega : (compFinset ℱ C).card = 1)
    refine ⟨A, A, Subset.rfl, by simp, ?_⟩
    rw [hA]; ext X; rw [mem_singleton, mem_diamondInterval_iff]
    exact ⟨fun h ↦ h ▸ ⟨Subset.rfl, Subset.rfl⟩, fun ⟨h1, h2⟩ ↦ Subset.antisymm h2 h1⟩
  · obtain ⟨X, Y, hXYne, hCeq⟩ := card_eq_two.mp htwo
    have hXℱ := compFinset_subset ℱ C (hCeq ▸ mem_insert_self X {Y})
    have hYℱ := compFinset_subset ℱ C (hCeq ▸ mem_insert_of_mem (mem_singleton_self Y))
    have hcomp := (compGraph_adj_iff.mp
      (adj_of_two_elem_component hXYne hCeq (hA := hXℱ) (hB := hYℱ))).2
    suffices hord : ∀ {A B : Finset (Fin n)}, A ≠ B → A ⊆ B → A ∈ ℱ → B ∈ ℱ →
        compFinset ℱ C = {A, B} → ∃ A₀ B₀ : Finset (Fin n), A₀ ⊆ B₀ ∧
          B₀.card - A₀.card ≤ 1 ∧ compFinset ℱ C = diamondInterval A₀ B₀ by
      rcases hcomp with hXY | hYX
      · exact hord hXYne hXY hXℱ hYℱ hCeq
      · exact hord hXYne.symm hYX hYℱ hXℱ (by rw [hCeq, pair_comm])
    intro A B hABne hAB hAℱ hBℱ hCAB
    have hlt_card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hABne⟩)
    have hcard_succ : B.card = A.card + 1 := by
      by_contra hne
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_sdiff_of_subset hAB]; omega : 0 < (B \ A).card)
      obtain ⟨hxB, hxA⟩ := mem_sdiff.mp hx; let Z := insert x A
      have hAZ := subset_insert x A; have hZB := insert_subset_iff.mpr ⟨hxB, hAB⟩
      have hZcard : Z.card = A.card + 1 := card_insert_of_notMem hxA
      have hZℱ : Z ∈ ℱ := (isSkipless_def ℱ).mp hskip hAℱ hBℱ hAZ hZB
      have hZA : Z ≠ A := fun h ↦ by rw [h] at hZcard; omega
      have hZBne : Z ≠ B := fun h ↦ by rw [h] at hZcard; omega
      have hZC : Z ∈ compFinset ℱ C := mem_compFinset_iff.mpr ⟨hZℱ,
        (SimpleGraph.ConnectedComponent.sound (compGraph_adj_iff.mpr
          ⟨fun h ↦ hZA (congrArg Subtype.val h).symm, Or.inl hAZ⟩).reachable).symm.trans
          (mem_compFinset_iff.mp (hCAB ▸ mem_insert_self A {B})).2⟩
      rw [hCAB, mem_insert, mem_singleton] at hZC; exact hZC.elim hZA hZBne
    refine ⟨A, B, hAB, by omega, ?_⟩
    rw [hCAB]; ext Z; rw [mem_insert, mem_singleton, mem_diamondInterval_iff]; constructor
    · rintro (rfl | rfl)
      · exact ⟨Subset.rfl, hAB⟩
      · exact ⟨hAB, Subset.rfl⟩
    · rintro ⟨hAZ, hZB⟩; have hle1 := card_le_card hAZ; have hle2 := card_le_card hZB
      rcases Nat.le_or_eq_of_le_succ (hcard_succ ▸ hle2) with hZ | hZ
      · exact Or.inl (eq_of_subset_of_card_le hAZ (by omega)).symm
      · exact Or.inr (eq_of_subset_of_card_le hZB (by omega))

/-- Katona–Tarján theorem (`Theorem (\cite{KaTa83})`): for `n ≥ 1`, any family `ℱ` of subsets of
`Fin n` whose comparability graph has all components of order at most `2` has cardinality at most
`2 * (n - 1).choose ((n - 1) / 2)`. -/
theorem katona_tarjan_vee_graph {n : ℕ} (hn : 1 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hnoV : ∀ C : (compGraph ℱ).ConnectedComponent, Nat.card C.supp ≤ 2) :
    ℱ.card ≤ 2 * (n - 1).choose ((n - 1) / 2) := by
  have hle_la : ℱ.card ≤ la n 2 := card_le_la (hasMaxComponentOrder_iff.mpr hnoV)
  obtain ⟨ℱ', hskip', hmax', hcard'⟩ :=
    exists_isSkipless_hasMaxComponentOrder_card_eq_la (n := n) (t := 2) (by decide)
  have hbound := card_le_two_pow_mul_choose_of_all_diamond hn
    (skipless_maxComp_two_all_diamond hskip' hmax')
  rw [pow_one] at hbound; omega

/-- Katona–Tarján theorem (`Theorem (\cite{KaTa83})`), stated directly in terms of $P_3$-freeness
of `compGraph ℱ`. -/
theorem katona_tarjan_of_no_vee {n : ℕ} (hn : 1 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hnoV : ¬ ∃ u v w : ↥ℱ, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      (compGraph ℱ).Adj u v ∧ (compGraph ℱ).Adj u w) :
    ℱ.card ≤ 2 * (n - 1).choose ((n - 1) / 2) :=
  katona_tarjan_vee_graph hn ((hasMaxComponentOrder_iff.mp
    (hasMaxComponentOrder_two_iff_no_vee.mpr hnoV)))

end KatonaTarjan

end Papers.arxiv_2411_07985
