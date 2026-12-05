module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.CircleDensity

/-!
# Complements of Finite Unions of Circle Intervals

Topological and order-theoretic decomposition of complements of finite disjoint unions of intervals
on $\mathbb{R}$ and on the additive circle $\mathbb{R} / L\mathbb{Z}$ (`AddCircle L`).

## Main declarations

* `compl_isDisjointCircleIntervalUnion`: the complement of a disjoint union of $n \ge 1$ circle
  intervals in $\mathrm{AddCircle}\ L$ is a disjoint union of $m$ circle intervals with
  $1 \le m \le n$.

## Source correspondence

Formalizes the complementation property used in the proof of Lemma 2.4 (`\label{lemma:2}`,
`main.tex`, lines 569–571) and Proposition 3.2 (`\label{prop:32}`,
lines 1042–1047).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open Set AddCircle Function

section RealOrderConnected

/-- Removing an order-connected subset $U \subseteq \mathbb{R}$ from an order-connected subset
$V \subseteq \mathbb{R}$ splits $V \setminus U$ into the left and right order-connected pieces
$\{x \in V \mid \forall u \in U, x < u\}$ and $\{x \in V \mid \forall u \in U, u < x\}$ whenever
$U$ is nonempty. -/
private lemma ordConnected_sdiff_eq_left_union_right (V U : Set ℝ) (hV : V.OrdConnected)
    (hU : U.OrdConnected) (hUne : U.Nonempty) :
    let V₁ := {x ∈ V | ∀ u ∈ U, x < u}
    let V₂ := {x ∈ V | ∀ u ∈ U, u < x}
    V₁.OrdConnected ∧ V₂.OrdConnected ∧
      V₁ ⊆ V ∧ V₂ ⊆ V ∧ Disjoint V₁ V₂ ∧ V \ U = V₁ ∪ V₂ := by
  obtain ⟨u₀, hu₀⟩ := hUne
  let V₁ := {x ∈ V | ∀ u ∈ U, x < u}
  let V₂ := {x ∈ V | ∀ u ∈ U, u < x}
  refine ⟨⟨?_⟩, ⟨?_⟩, fun _ h ↦ h.1, fun _ h ↦ h.1, ?_, ?_⟩
  · rintro x hx y hy z ⟨hxz, hzy⟩
    exact ⟨hV.out hx.1 hy.1 ⟨hxz, hzy⟩, fun u hu ↦ lt_of_le_of_lt hzy (hy.2 u hu)⟩
  · rintro x hx y hy z ⟨hxz, hzy⟩
    exact ⟨hV.out hx.1 hy.1 ⟨hxz, hzy⟩, fun u hu ↦ lt_of_lt_of_le (hx.2 u hu) hxz⟩
  · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      lt_irrefl x ((hx₁.2 u₀ hu₀).trans (hx₂.2 u₀ hu₀))
  · ext x
    simp only [mem_sdiff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hxV, hxU⟩
      rcases lt_or_gt_of_ne (fun h : x = u₀ ↦ hxU (h ▸ hu₀)) with hlt | hgt
      · left
        refine ⟨hxV, fun u hu ↦ ?_⟩
        by_contra hle
        exact hxU (hU.out hu hu₀ ⟨not_lt.mp hle, hlt.le⟩)
      · right
        refine ⟨hxV, fun u hu ↦ ?_⟩
        by_contra hle
        exact hxU (hU.out hu₀ hu ⟨hgt.le, not_lt.mp hle⟩)
    · rintro (⟨hxV, hlt⟩ | ⟨hxV, hgt⟩)
      · exact ⟨hxV, fun hxU ↦ lt_irrefl x (hlt x hxU)⟩
      · exact ⟨hxV, fun hxU ↦ lt_irrefl x (hgt x hxU)⟩

/-- Removing $k$ disjoint order-connected subsets from an order-connected subset
$V \subseteq \mathbb{R}$ leaves a disjoint union of at most $k + 1$ order-connected subsets. -/
private lemma ordConnected_sdiff_iUnion :
    ∀ (k : ℕ) (V : Set ℝ) (U : Fin k → Set ℝ),
      V.OrdConnected →
      (∀ i, (U i).OrdConnected) →
      Pairwise (Disjoint on U) →
      ∃ (m : ℕ) (W : Fin (m + 1) → Set ℝ),
        m ≤ k ∧
        (∀ j, (W j).OrdConnected) ∧
        (∀ j, W j ⊆ V) ∧
        Pairwise (Disjoint on W) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → ∀ x ∈ W j₁, ∀ y ∈ W j₂, x < y → ∃ u ∈ ⋃ i, U i, x < u ∧ u < y) ∧
        (V \ ⋃ i, U i) = ⋃ j, W j
  | 0, V, _, hV, _, _ => by
      refine ⟨0, fun _ ↦ V, le_rfl, fun _ ↦ hV, fun _ ↦ Subset.rfl,
        fun i j hij ↦ (hij (Fin.ext (by omega))).elim,
        fun j₁ j₂ hij ↦ (hij (Fin.ext (by omega))).elim, ?_⟩
      ext x
      exact ⟨fun hx ↦ mem_iUnion.mpr ⟨0, hx.1⟩,
        fun hx ↦ by obtain ⟨_, h⟩ := mem_iUnion.mp hx; exact ⟨h, by simp⟩⟩
  | k + 1, V, U, hV, hU, hdisj => by
      obtain ⟨m, W, hm, hW_ord, hW_sub, hW_disj, hW_sep, hcov⟩ :=
        ordConnected_sdiff_iUnion k V (fun i : Fin k ↦ U i.castSucc) hV (fun i ↦ hU _)
          (hdisj.comp_of_injective (Fin.castSucc_injective (n := k)))
      let Ulast := U (Fin.last k)
      have hUlast_disj_prev : Disjoint Ulast (⋃ i : Fin k, U i.castSucc) := by
        rw [Set.disjoint_iUnion_right]
        intro i
        exact hdisj (Fin.castSucc_ne_last i).symm
      have h_at_most_one : ∀ j₁ j₂ : Fin (m + 1),
          (W j₁ ∩ Ulast).Nonempty → (W j₂ ∩ Ulast).Nonempty → j₁ = j₂ := by
        intro j₁ j₂ ⟨u₁, hu₁W, hu₁U⟩ ⟨u₂, hu₂W, hu₂U⟩
        by_contra hne
        rcases lt_or_gt_of_ne (fun h : u₁ = u₂ ↦
            Set.disjoint_left.mp (hW_disj hne) hu₁W (h ▸ hu₂W)) with hlt | hgt
        · obtain ⟨u, hu_prev, h1, h2⟩ := hW_sep j₁ j₂ hne u₁ hu₁W u₂ hu₂W hlt
          exact Set.disjoint_left.mp hUlast_disj_prev ((hU _).out hu₁U hu₂U ⟨h1.le, h2.le⟩) hu_prev
        · obtain ⟨u, hu_prev, h1, h2⟩ := hW_sep j₂ j₁ (Ne.symm hne) u₂ hu₂W u₁ hu₁W hgt
          exact Set.disjoint_left.mp hUlast_disj_prev ((hU _).out hu₂U hu₁U ⟨h1.le, h2.le⟩) hu_prev
      classical
      by_cases hex : ∃ j₀ : Fin (m + 1), (W j₀ ∩ Ulast).Nonempty
      · obtain ⟨j₀, hj₀⟩ := hex
        obtain ⟨u₀, hu₀W, hu₀U⟩ := hj₀
        let A := {x ∈ W j₀ | ∀ u ∈ Ulast, x < u}
        let B := {x ∈ W j₀ | ∀ u ∈ Ulast, u < x}
        obtain ⟨hA_ord, hB_ord, hA_sub, hB_sub, hAB_disj, hAB_eq⟩ :=
          ordConnected_sdiff_eq_left_union_right (W j₀) Ulast (hW_ord j₀) (hU _) ⟨u₀, hu₀U⟩
        have h_other_unchanged : ∀ j : Fin (m + 1), j ≠ j₀ → W j \ Ulast = W j := by
          intro j hj
          rw [sdiff_eq_left, Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
          intro hne
          exact hj (h_at_most_one j j₀ hne ⟨u₀, hu₀W, hu₀U⟩)
        let W' : Fin (m + 2) → Set ℝ := fun r ↦
          if hr0 : r.val = 0 then A
          else if hr1 : r.val = 1 then B
          else
            let idx : Fin m := ⟨r.val - 2, by omega⟩
            W (j₀.succAbove idx)
        refine ⟨m + 1, W', Nat.add_le_add_right hm 1, ?_, ?_, ?_, ?_, ?_⟩
        · intro r
          dsimp only [W']
          split_ifs
          · exact hA_ord
          · exact hB_ord
          · exact hW_ord _
        · intro r
          dsimp only [W']
          split_ifs
          · exact hA_sub.trans (hW_sub j₀)
          · exact hB_sub.trans (hW_sub j₀)
          · exact hW_sub _
        · intro r₁ r₂ hne
          have hval_ne : r₁.val ≠ r₂.val := Fin.val_ne_of_ne hne
          dsimp only [Function.onFun, W']
          split_ifs with h10 h11 h20 h21 h20' h21'
          · exfalso; omega
          · exact hAB_disj
          · exact (hW_disj (Fin.succAbove_ne j₀ _).symm).mono hA_sub Subset.rfl
          · exact hAB_disj.symm
          · exfalso; omega
          · exact (hW_disj (Fin.succAbove_ne j₀ _).symm).mono hB_sub Subset.rfl
          · exact (hW_disj (Fin.succAbove_ne j₀ _)).mono Subset.rfl hA_sub
          · exact (hW_disj (Fin.succAbove_ne j₀ _)).mono Subset.rfl hB_sub
          · apply hW_disj
            intro heq
            have hidx := Fin.succAbove_right_injective heq
            have hidx_val : r₁.val - 2 = r₂.val - 2 := Fin.val_eq_of_eq hidx
            omega
        · intro r₁ r₂ hne x hx y hy hxy
          simp only [W'] at hx hy
          split_ifs at hx hy with h10 h11 h20 h21 h20' h21'
          · exfalso; exact hne (Fin.ext (by omega))
          · exact ⟨u₀, mem_iUnion.mpr ⟨Fin.last k, hu₀U⟩, hx.2 u₀ hu₀U, hy.2 u₀ hu₀U⟩
          · obtain ⟨u, hu_prev, h1, h2⟩ :=
              hW_sep j₀ _ (Fin.succAbove_ne j₀ _).symm x (hA_sub hx) y hy hxy
            rcases mem_iUnion.mp hu_prev with ⟨i, hui⟩
            exact ⟨u, mem_iUnion.mpr ⟨i.castSucc, hui⟩, h1, h2⟩
          · exact absurd (lt_trans (hy.2 u₀ hu₀U) (hx.2 u₀ hu₀U)) (not_lt_of_gt hxy)
          · exfalso; exact hne (Fin.ext (by omega))
          · obtain ⟨u, hu_prev, h1, h2⟩ :=
              hW_sep j₀ _ (Fin.succAbove_ne j₀ _).symm x (hB_sub hx) y hy hxy
            rcases mem_iUnion.mp hu_prev with ⟨i, hui⟩
            exact ⟨u, mem_iUnion.mpr ⟨i.castSucc, hui⟩, h1, h2⟩
          · obtain ⟨u, hu_prev, h1, h2⟩ :=
              hW_sep _ j₀ (Fin.succAbove_ne j₀ _) x hx y (hA_sub hy) hxy
            rcases mem_iUnion.mp hu_prev with ⟨i, hui⟩
            exact ⟨u, mem_iUnion.mpr ⟨i.castSucc, hui⟩, h1, h2⟩
          · obtain ⟨u, hu_prev, h1, h2⟩ :=
              hW_sep _ j₀ (Fin.succAbove_ne j₀ _) x hx y (hB_sub hy) hxy
            rcases mem_iUnion.mp hu_prev with ⟨i, hui⟩
            exact ⟨u, mem_iUnion.mpr ⟨i.castSucc, hui⟩, h1, h2⟩
          · have hidx_ne : (⟨r₁.val - 2, by omega⟩ : Fin m) ≠ ⟨r₂.val - 2, by omega⟩ := by
              intro heq
              have hval_eq := Fin.val_eq_of_eq heq
              dsimp only at hval_eq
              exact hne (Fin.ext (by omega))
            obtain ⟨u, hu_prev, h1, h2⟩ :=
              hW_sep _ _ ((Fin.succAbove_right_injective).ne hidx_ne) x hx y hy hxy
            rcases mem_iUnion.mp hu_prev with ⟨i, hui⟩
            exact ⟨u, mem_iUnion.mpr ⟨i.castSucc, hui⟩, h1, h2⟩
        · have hsplit_union : (V \ ⋃ i : Fin (k + 1), U i) =
              (V \ ⋃ i : Fin k, U i.castSucc) \ Ulast := by
            ext x
            simp only [mem_sdiff, mem_iUnion, Fin.exists_fin_succ', Ulast]
            tauto
          rw [hsplit_union, hcov, iUnion_sdiff]
          ext x
          simp only [mem_iUnion, W']
          constructor
          · rintro ⟨j, hxj⟩
            by_cases hjj₀ : j = j₀
            · subst hjj₀
              rw [hAB_eq] at hxj
              rcases hxj with hA | hB
              · exact ⟨⟨0, by omega⟩, by simp only [↓reduceDIte]; exact hA⟩
              · exact ⟨⟨1, by omega⟩, by simp only [↓reduceDIte]; exact hB⟩
            · rw [h_other_unchanged j hjj₀] at hxj
              obtain ⟨idx, rfl⟩ := Fin.exists_succAbove_eq hjj₀
              refine ⟨⟨idx.val + 2, by omega⟩, ?_⟩
              have hne0 : idx.val + 2 ≠ 0 := by omega
              have hne1 : idx.val + 2 ≠ 1 := by omega
              have hsub2 : (⟨idx.val + 2 - 2, by omega⟩ : Fin m) = idx :=
                Fin.ext (by dsimp only; omega)
              simp only [hne0, hne1, ↓reduceDIte, hsub2, hxj]
          · rintro ⟨r, hxr⟩
            split_ifs at hxr with hr0 hr1
            · exact ⟨j₀, by rw [hAB_eq]; exact Or.inl hxr⟩
            · exact ⟨j₀, by rw [hAB_eq]; exact Or.inr hxr⟩
            · refine ⟨j₀.succAbove ⟨r.val - 2, by omega⟩, ?_⟩
              rw [h_other_unchanged _ (Fin.succAbove_ne j₀ _)]
              exact hxr
      · push Not at hex
        have h_all_unchanged : ∀ j : Fin (m + 1), W j \ Ulast = W j := fun j ↦ by
          rw [sdiff_eq_left, Set.disjoint_iff_inter_eq_empty]
          exact hex j
        refine ⟨m, W, by omega, hW_ord, hW_sub, hW_disj, ?_, ?_⟩
        · intro j₁ j₂ hne x hx y hy hxy
          obtain ⟨u, hu_prev, h1, h2⟩ := hW_sep j₁ j₂ hne x hx y hy hxy
          rcases mem_iUnion.mp hu_prev with ⟨i, hui⟩
          exact ⟨u, mem_iUnion.mpr ⟨i.castSucc, hui⟩, h1, h2⟩
        · have hsplit_union : (V \ ⋃ i : Fin (k + 1), U i) =
              (V \ ⋃ i : Fin k, U i.castSucc) \ Ulast := by
            ext x
            simp only [mem_sdiff, mem_iUnion, Fin.exists_fin_succ', Ulast]
            tauto
          rw [hsplit_union, hcov, iUnion_sdiff]
          simp only [h_all_unchanged]

end RealOrderConnected

section CircleComplement

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
private lemma coe_add_int_mul_period (L : ℝ) (t : ℝ) (n : ℤ) :
    ((t + (n : ℝ) * L : ℝ) : AddCircle L) = (t : AddCircle L) := by
  have hzero : (((t + (n : ℝ) * L) - t : ℝ) : AddCircle L) = 0 :=
    (AddCircle.coe_eq_zero_iff L).mpr ⟨n, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub L, sub_eq_zero] at hzero
  exact hzero

private lemma exists_coe_eq_of_mem_Ioc (c' : ℝ) (x : AddCircle L) :
    ∃ t ∈ Set.Ioc c' (c' + L), (t : AddCircle L) = x := by
  have hLpos : 0 < L := Fact.out
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  let k : ℤ := ⌊(y - c') / L⌋
  have hk_le : (k : ℝ) * L ≤ y - c' := (le_div_iff₀ hLpos).mp (Int.floor_le _)
  have hk_lt : y - c' < ((k + 1 : ℤ) : ℝ) * L := by
    have h := Int.lt_floor_add_one ((y - c') / L)
    push_cast at h ⊢
    exact (div_lt_iff₀ hLpos).mp h
  rcases eq_or_lt_of_le hk_le with h_eq | h_lt
  · refine ⟨c' + L, ⟨by linarith, le_rfl⟩, ?_⟩
    have hy : y = c' + L + ((k - 1 : ℤ) : ℝ) * L := by push_cast; linarith
    rw [hy]
    exact (coe_add_int_mul_period L (c' + L) (k - 1)).symm
  · refine ⟨y - (k : ℝ) * L, ⟨by linarith, by push_cast at hk_lt; linarith⟩, ?_⟩
    have h := coe_add_int_mul_period L y (-k)
    push_cast at h
    simpa only [sub_eq_add_neg, neg_mul] using h

/-- For any circle interval $I_0$ and point $c' \in \mathbb{R}$ with
$(c' : \mathrm{AddCircle}\ L) \in I_0$, the complement $(c', c' + L) \setminus \pi^{-1}(I_0)$
is order-connected in $\mathbb{R}$. -/
private lemma ioo_sdiff_preimage_circleInterval_ordConnected (c' : ℝ)
    {I₀ : Set (AddCircle L)} (hI₀ : IsCircleInterval I₀) (hc' : (c' : AddCircle L) ∈ I₀) :
    (Set.Ioo c' (c' + L) \ ((↑) : ℝ → AddCircle L) ⁻¹' I₀).OrdConnected := by
  have hLpos : 0 < L := Fact.out
  obtain ⟨J, hJ, hJI⟩ := hI₀
  have hc'_mem : (c' : AddCircle L) ∈ ((↑) : ℝ → AddCircle L) '' J := hJI.symm ▸ hc'
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := hc'_mem
  have hzero : ((y₀ - c' : ℝ) : AddCircle L) = 0 := by
    rw [AddCircle.coe_sub L, hy₀_eq, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff L).mp hzero
  rw [zsmul_eq_mul] at hk
  refine ⟨?_⟩
  intro x hx y hy z ⟨hxz, hzy⟩
  refine ⟨⟨lt_of_lt_of_le hx.1.1 hxz, lt_of_le_of_lt hzy hy.1.2⟩, fun hzI ↦ ?_⟩
  have hz_mem : ((z : ℝ) : AddCircle L) ∈ ((↑) : ℝ → AddCircle L) '' J := hJI.symm ▸ hzI
  obtain ⟨w, hwJ, hwz⟩ := hz_mem
  have hzero_w : ((w - z : ℝ) : AddCircle L) = 0 := by
    rw [AddCircle.coe_sub L, hwz, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff L).mp hzero_w
  rw [zsmul_eq_mul] at hm
  rcases lt_or_ge m k with hmk | hkm
  · have hm1 : (m : ℝ) ≤ (k : ℝ) - 1 := by
      have : m ≤ k - 1 := by omega
      exact_mod_cast this
    have hmL : (m : ℝ) * L ≤ ((k : ℝ) - 1) * L := by nlinarith
    have hk1 : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
    have hy_shift_J : y + ((k - 1 : ℤ) : ℝ) * L ∈ J := by
      refine hJ.out hwJ hy₀ ⟨?_, ?_⟩
      · rw [hk1]; nlinarith [hzy, hk, hm, hmL]
      · rw [hk1]; nlinarith [hy.1.2, hk, hLpos]
    apply hy.2
    rw [mem_preimage, ← hJI]
    exact ⟨y + ((k - 1 : ℤ) : ℝ) * L, hy_shift_J, coe_add_int_mul_period L y (k - 1)⟩
  · have hm1 : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    have hmL : (k : ℝ) * L ≤ (m : ℝ) * L := by nlinarith
    have hx_shift_J : x + (k : ℝ) * L ∈ J := by
      refine hJ.out hy₀ hwJ ⟨?_, ?_⟩
      · nlinarith [hx.1.1, hk]
      · nlinarith [hxz, hk, hm, hmL]
    apply hx.2
    rw [mem_preimage, ← hJI]
    exact ⟨x + (k : ℝ) * L, hx_shift_J, coe_add_int_mul_period L x k⟩

/-- For a circle interval $I_i$ disjoint from $(c' : \mathrm{AddCircle}\ L)$, its preimage
$\pi^{-1}(I_i) \cap (c', c' + L)$ is order-connected in $\mathbb{R}$. -/
theorem preimage_inter_ioo_ordConnected_of_notMem (c' : ℝ)
    {Iᵢ : Set (AddCircle L)} (hIᵢ : IsCircleInterval Iᵢ) (hc' : (c' : AddCircle L) ∉ Iᵢ) :
    (((↑) : ℝ → AddCircle L) ⁻¹' Iᵢ ∩ Set.Ioo c' (c' + L)).OrdConnected := by
  have hLpos : 0 < L := Fact.out
  obtain ⟨J, hJ, hJI⟩ := hIᵢ
  rcases J.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · have hemp : ((↑) : ℝ → AddCircle L) ⁻¹' Iᵢ ∩ Set.Ioo c' (c' + L) = ∅ := by
      ext t; simp [← hJI]
    rw [hemp]; exact Set.ordConnected_empty
  · have hno_mod : ∀ k : ℤ, c' + (k : ℝ) * L ∉ J := by
      intro k hk
      apply hc'
      rw [← hJI]
      exact ⟨c' + (k : ℝ) * L, hk, coe_add_int_mul_period L c' k⟩
    let k : ℤ := ⌊(y₀ - c') / L⌋
    have hk_le : (k : ℝ) * L ≤ y₀ - c' := (le_div_iff₀ hLpos).mp (Int.floor_le _)
    have hk_lt : y₀ - c' < ((k + 1 : ℤ) : ℝ) * L := by
      have h := Int.lt_floor_add_one ((y₀ - c') / L)
      push_cast at h ⊢
      exact (div_lt_iff₀ hLpos).mp h
    have hy₀_lo : c' + (k : ℝ) * L < y₀ :=
      lt_of_le_of_ne (by linarith) fun h ↦ hno_mod k (h ▸ hy₀)
    have hy₀_hi : y₀ < c' + ((k + 1 : ℤ) : ℝ) * L := by
      have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk1] at hk_lt ⊢
      linarith
    have hJ_trap : J ⊆ Set.Ioo (c' + (k : ℝ) * L) (c' + ((k + 1 : ℤ) : ℝ) * L) := by
      intro y hy
      refine ⟨?_, ?_⟩
      · by_contra hle; exact hno_mod k (hJ.out hy hy₀ ⟨not_lt.mp hle, hy₀_lo.le⟩)
      · by_contra hge; exact hno_mod (k + 1) (hJ.out hy₀ hy ⟨hy₀_hi.le, not_lt.mp hge⟩)
    let J' : Set ℝ := (fun t ↦ t - (k : ℝ) * L) '' J
    have hJ'_sub : J' ⊆ Set.Ioo c' (c' + L) := by
      rintro _ ⟨y, hy, rfl⟩
      have h := hJ_trap hy
      push_cast at h
      dsimp only
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hJ'_ord : J'.OrdConnected := by
      refine ⟨?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
      dsimp only at hza hzb
      exact ⟨z + (k : ℝ) * L, hJ.out ha hb ⟨by linarith, by linarith⟩, by ring⟩
    have heq : ((↑) : ℝ → AddCircle L) ⁻¹' Iᵢ ∩ Set.Ioo c' (c' + L) = J' := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨htI, ht1, ht2⟩
        rw [← hJI] at htI
        rcases htI with ⟨y, hy, hyt⟩
        have hy_mem := hJ'_sub ⟨y, hy, rfl⟩
        have hper : ((y - (k : ℝ) * L : ℝ) : AddCircle L) = (t : AddCircle L) := by
          have h := coe_add_int_mul_period L y (-k)
          push_cast at h
          have h' : ((y - (k : ℝ) * L : ℝ) : AddCircle L) = (y : AddCircle L) := by
            simpa only [sub_eq_add_neg, neg_mul] using h
          exact h'.trans hyt
        have heq' : y - (k : ℝ) * L = t :=
          (AddCircle.coe_eq_coe_iff_of_mem_Ioc
            ⟨hy_mem.1, hy_mem.2.le⟩ ⟨ht1, ht2.le⟩).mp hper
        exact heq' ▸ ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, hJ'_sub ⟨y, hy, rfl⟩⟩
        rw [← hJI]
        refine ⟨y, hy, ?_⟩
        have h := coe_add_int_mul_period L y (-k)
        push_cast at h
        simpa only [sub_eq_add_neg, neg_mul] using h.symm
    rw [heq]
    exact hJ'_ord

/-- The complement of a disjoint union of $n \ge 1$ circle intervals in $\mathrm{AddCircle}\ L$ is a
disjoint union of $m$ circle intervals with $1 \le m \le n$. -/
theorem compl_isDisjointCircleIntervalUnion :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (I : Fin n → Set (AddCircle L)),
        (∀ i, IsCircleInterval (I i)) →
        Pairwise (Disjoint on I) →
        ∃ (m : ℕ) (K : Fin m → Set (AddCircle L)),
          1 ≤ m ∧ m ≤ n ∧ (∀ j, IsCircleInterval (K j)) ∧ Pairwise (Disjoint on K) ∧
          (⋃ i, I i)ᶜ = ⋃ j, K j
  | 0, hn, _, _, _ => by omega
  | 1, _, I, hI, _ => by
      have hLpos : 0 < L := Fact.out
      rcases (I 0).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · refine ⟨1, fun _ ↦ Set.univ, le_rfl, le_rfl,
          fun _ ↦ ⟨Set.Ioc 0 L, Set.ordConnected_Ioc,
            by simpa using AddCircle.coe_image_Ioc_eq L 0⟩,
          fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩
        have hall : (⋃ i : Fin 1, I i) = ∅ := by
          ext x; simp [hemp]
        rw [hall, compl_empty]
        ext x; simp
      · obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective x₀
        let π : ℝ → AddCircle L := (↑)
        let V₀ : Set ℝ := Set.Ioo c' (c' + L) \ π ⁻¹' (I 0)
        have hV₀_ord : V₀.OrdConnected :=
          ioo_sdiff_preimage_circleInterval_ordConnected c' (hI 0) hx₀
        refine ⟨1, fun _ ↦ π '' V₀, le_rfl, le_rfl, fun _ ↦ ⟨V₀, hV₀_ord, rfl⟩,
          fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩
        ext x
        obtain ⟨t, ht, rfl⟩ := exists_coe_eq_of_mem_Ioc c' x
        simp only [Fin.isValue, mem_compl_iff, mem_iUnion, mem_image, V₀, mem_sdiff, mem_preimage,
          mem_Ioo]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hper : ((c' + L : ℝ) : AddCircle L) = (c' : AddCircle L) := by
            have hzero : (((c' + L) - c' : ℝ) : AddCircle L) = 0 :=
              (AddCircle.coe_eq_zero_iff L).mpr ⟨1, by simp⟩
            rw [AddCircle.coe_sub L, sub_eq_zero] at hzero
            exact hzero
          constructor
          · intro hnot; exfalso; exact hnot ⟨0, hper.symm ▸ hx₀⟩
          · rintro ⟨_, s, ⟨⟨hs1, hs2⟩, _⟩, hs_eq⟩
            have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨hs1, hs2.le⟩ ht).mp hs_eq
            linarith
        · constructor
          · intro hnot
            exact ⟨0, t, ⟨⟨ht.1, hlt⟩, fun h ↦ hnot ⟨0, h⟩⟩, rfl⟩
          · rintro ⟨_, s, ⟨⟨hs1, hs2⟩, hsI⟩, hs_eq⟩
            have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨hs1, hs2.le⟩ ht).mp hs_eq
            subst heq
            rintro ⟨i, hi⟩
            fin_cases i
            exact hsI hi
  | n + 2, _, I, hI, hdisj => by
      have hLpos : 0 < L := Fact.out
      rcases (I 0).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · obtain ⟨m, K, hm1, hmn, hK, hK_disj, hcompl⟩ :=
          compl_isDisjointCircleIntervalUnion (n + 1) (Nat.succ_pos n)
            (fun i : Fin (n + 1) ↦ I i.succ) (fun i ↦ hI _)
            (hdisj.comp_of_injective (Fin.succ_injective (n := n + 1)))
        refine ⟨m, K, hm1, by omega, hK, hK_disj, ?_⟩
        rw [← hcompl]
        congr 1
        ext x
        simp [Fin.exists_fin_succ, hemp]
      · obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective x₀
        let π : ℝ → AddCircle L := (↑)
        let V₀ : Set ℝ := Set.Ioo c' (c' + L) \ π ⁻¹' (I 0)
        have hV₀_ord : V₀.OrdConnected :=
          ioo_sdiff_preimage_circleInterval_ordConnected c' (hI 0) hx₀
        let U : Fin (n + 1) → Set ℝ := fun i ↦ π ⁻¹' (I i.succ) ∩ Set.Ioo c' (c' + L)
        have hU_ord : ∀ i, (U i).OrdConnected := fun i ↦
          preimage_inter_ioo_ordConnected_of_notMem c' (hI i.succ)
            (Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) hx₀)
        have hU_disj : Pairwise (Disjoint on U) := fun i j hij ↦
          ((hdisj.comp_of_injective (Fin.succ_injective (n := n + 1))) hij).preimage π |>.mono
            inter_subset_left inter_subset_left
        obtain ⟨r, W, hr_le, hW_ord, hW_sub, hW_disj, _, hW_cov⟩ :=
          ordConnected_sdiff_iUnion (n + 1) V₀ U hV₀_ord hU_ord hU_disj
        have hpi_W_disj : Pairwise (Disjoint on fun j ↦ π '' W j) := by
          intro j₁ j₂ hij
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, ht_eq⟩
          have h1 := (hW_sub j₁ ht₁).1
          have h2 := (hW_sub j₂ ht₂).1
          have heq :=
            (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨h1.1, h1.2.le⟩ ⟨h2.1, h2.2.le⟩).mp ht_eq.symm
          exact Set.disjoint_left.mp (hW_disj hij) ht₁ (heq ▸ ht₂)
        refine ⟨r + 1, fun j ↦ π '' W j, Nat.succ_pos r, by omega,
          fun j ↦ ⟨W j, hW_ord j, rfl⟩, hpi_W_disj, ?_⟩
        ext x
        obtain ⟨t, ht, rfl⟩ := exists_coe_eq_of_mem_Ioc c' x
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hper : ((c' + L : ℝ) : AddCircle L) = (c' : AddCircle L) := by
            have hzero : (((c' + L) - c' : ℝ) : AddCircle L) = 0 :=
              (AddCircle.coe_eq_zero_iff L).mpr ⟨1, by simp⟩
            rw [AddCircle.coe_sub L, sub_eq_zero] at hzero
            exact hzero
          simp only [mem_compl_iff, mem_iUnion, mem_image]
          constructor
          · intro hnot; exfalso; exact hnot ⟨0, hper.symm ▸ hx₀⟩
          · rintro ⟨j, s, hsj, hs_eq⟩
            have hs1 := (hW_sub j hsj).1
            have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨hs1.1, hs1.2.le⟩ ht).mp hs_eq
            linarith [hs1.2]
        · have hmem_W : (π t ∈ ⋃ j, π '' W j) ↔ t ∈ ⋃ j, W j := by
            simp only [mem_iUnion, mem_image]
            refine ⟨?_, fun ⟨j, htj⟩ ↦ ⟨j, t, htj, rfl⟩⟩
            rintro ⟨j, s, hsj, hs_eq⟩
            have hs1 := (hW_sub j hsj).1
            have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc ⟨hs1.1, hs1.2.le⟩ ht).mp hs_eq
            exact ⟨j, heq ▸ hsj⟩
          rw [mem_compl_iff, hmem_W, ← hW_cov]
          simp only [V₀, U, mem_sdiff, mem_preimage, mem_Ioo, ht.1, hlt, and_self, true_and,
            mem_iUnion, not_exists]
          exact ⟨fun h ↦ ⟨h 0, fun j htU ↦ h j.succ htU.1⟩,
            fun ⟨h0, hcast⟩ i ↦ Fin.cases h0 (fun j hj ↦ hcast j ⟨hj, ht.1, hlt⟩) i⟩

end CircleComplement

end Papers.arxiv_2410_23868
