module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Tarkeshwar
   Singh, "Some Results on Local Distance Antimagic Chromatic Number of Graphs",
   arXiv:2410.19674, https://arxiv.org/abs/2410.19674. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodBalanced.Families
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import PaperLib.Combinatorics.SimpleGraph.AdditiveColoring

/-!
# Join Theorems (`arXiv:2410.19674`, Section 3.2)

Formalization of the valid, regular-repaired, and reversed-labeling join results from Section 3.2
of Almeida and Singh, *"Some Results on Local Distance Antimagic Chromatic Number of Graphs"*
(`arXiv:2410.19674`, `work1.tex` lines 149–216):

- `jointhm1_of_isRegular` and `joincor_of_isRegular`: sharp regular counterparts to
  `\label{jointhm1}` (`work1.tex:149-179`) and `\label{joincor}` (`work1.tex:181-183`), whose
  unrestricted non-regular statements are literally refuted under all standing and local hypotheses
  by `jointhm1_refuted` and `joincor_refuted` in `ErrataCounterexamples.lean`.
- `joinwithempty1`: `(G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤
  G.localDistanceAntimagicChromaticNumber + 1` whenever `Fintype.card V ≤ m` (`work1.tex:185-187`).
- `joinwithempty2_of_isRegular` and `joinwithempty2_of_reversed_ineq`: regular and non-regular
  reversed-labeling bounds corresponding to `\label{joinwithempty2}` (`work1.tex:188-190`), whose
  unrestricted non-regular statement depends strictly on the refuted `\label{jointhm1}` and is
  omitted (`DOWNSTREAM_OF_REFUTED`; see `README.md#formalization-notes`).
- `friendship_join_empty`: `((friendshipGraph n).join (⊥ : SimpleGraph (Fin m)))` has
  `localDistanceAntimagicChromaticNumber = 2 * n + 2` for all `1 ≤ n` and `1 ≤ m`
  (`work1.tex:200-207`).
- `friendship_join_bistar`: `((friendshipGraph n).join (bistar n n))` has
  `localDistanceAntimagicChromaticNumber = 2 * n + 5` for all `1 ≤ n` (`work1.tex:209-216`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_19674

open SimpleGraph PaperLib.SimpleGraph

private lemma bijOn_Icc_of_injective_aux {V : Type*} [Fintype V] {f : V → ℕ}
    (hbnd : ∀ v : V, 1 ≤ f v ∧ f v ≤ Fintype.card V) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  refine ⟨fun v _ ↦ hbnd v, hinj.injOn, fun c hc ↦ ?_⟩
  have himg : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (hbnd v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]
      omega
  have hmem : c ∈ Finset.univ.image f := himg ▸ Finset.mem_Icc.mpr hc
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, Set.mem_univ v, hv⟩

private lemma two_mul_sum_Icc_one_aux (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), mul_add, ih]
    ring

private lemma two_mul_sum_Icc_shift_aux (a k : ℕ) :
    2 * ∑ i ∈ Finset.Icc (a + 1) (a + k), i = k * (2 * a + k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma two_mul_sum_top_desc_aux (m r : ℕ) (hr : r ≤ m) :
    2 * ∑ i ∈ Finset.Icc (m + 1 - r) m, i + r * (r - 1) = 2 * r * m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have hlo : m + 1 - (r + 1) = m - r := by omega
    have hsplit : Finset.Icc (m - r) m = insert (m - r) (Finset.Icc (m + 1 - r) m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m - r ∉ Finset.Icc (m + 1 - r) m := by
      simp only [Finset.mem_Icc]; omega
    rw [hlo, hsplit, Finset.sum_insert hnot, mul_add]
    have ih' := ih hr'
    have hmul : (r + 1) * (r + 1 - 1) = r * (r - 1) + 2 * r := by
      cases r with
      | zero => simp
      | succ r => simp only [Nat.add_sub_cancel]; ring
    rw [hmul]
    zify [hr, hr'] at ih' ⊢
    linarith

private lemma two_mul_mul_add_pred_mono {d Δ m : ℕ} (hd : d ≤ Δ) (hΔ : Δ ≤ m) :
    2 * d * m + Δ * (Δ - 1) ≤ 2 * Δ * m + d * (d - 1) := by
  rcases d with _ | d
  · rcases Δ with _ | Δ
    · simp
    · simp only [Nat.add_sub_cancel, Nat.zero_mul]
      nlinarith
  · rcases Δ with _ | Δ
    · omega
    · simp only [Nat.add_sub_cancel]
      zify [hd, hΔ]
      nlinarith

private lemma two_mul_neighborSum_le_of_degree_le {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {Δ : ℕ} (hΔ_le : Δ ≤ Fintype.card W)
    {g : W → ℕ} (hg_inj : Function.Injective g)
    (hg_le : ∀ y : W, g y ≤ Fintype.card W) {x : W} (hdeg : H.degree x ≤ Δ) :
    2 * H.neighborSum g x + Δ * (Δ - 1) ≤ 2 * Δ * Fintype.card W := by
  let m := Fintype.card W
  let d := H.degree x
  have hd_le : d ≤ m := hdeg.trans hΔ_le
  let S : Finset ℕ := (H.neighborFinset x).image g
  let T : Finset ℕ := Finset.Icc (m + 1 - d) m
  have hS_sum : ∑ a ∈ S, a = H.neighborSum g x := by
    rw [neighborSum_def, Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injective _ hg_inj, H.card_neighborFinset_eq_degree]
  have hT_card : T.card = d := by
    change (Finset.Icc (m + 1 - d) m).card = d
    rw [Nat.card_Icc]
    omega
  have hcard_eq : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hS_sub : ∑ a ∈ S \ T, a ≤ (S \ T).card * (m - d) := by
    calc ∑ a ∈ S \ T, a
        ≤ ∑ _ ∈ S \ T, (m - d) := Finset.sum_le_sum fun a ha ↦ by
          obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp haS
          have hy : g y ≤ m := hg_le y
          simp only [T, Finset.mem_Icc, not_and, not_le] at haT
          by_cases hlo : m + 1 - d ≤ g y
          · exact absurd hy (not_le.mpr (haT hlo))
          · omega
      _ = (S \ T).card * (m - d) := by rw [Finset.sum_const, smul_eq_mul]
  have hT_sub : (T \ S).card * (m + 1 - d) ≤ ∑ a ∈ T \ S, a := by
    calc (T \ S).card * (m + 1 - d)
        = ∑ _ ∈ T \ S, (m + 1 - d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ T \ S, a := Finset.sum_le_sum fun a ha ↦
          (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).1
  have hle_sum : ∑ a ∈ S, a ≤ ∑ a ∈ T, a := by
    have h1 : ∑ a ∈ S \ T, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ S, a := by
      simpa [Finset.sdiff_inter_self_left] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h2 : ∑ a ∈ T \ S, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ T, a := by
      simpa [Finset.sdiff_inter_self_right] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_right : S ∩ T ⊆ T)
    have hmid : ∑ a ∈ S \ T, a ≤ ∑ a ∈ T \ S, a := by
      have hmul : (S \ T).card * (m - d) ≤ (T \ S).card * (m + 1 - d) := by
        rw [hcard_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      exact hS_sub.trans (hmul.trans hT_sub)
    omega
  have hT_eq := two_mul_sum_top_desc_aux m d hd_le
  change 2 * ∑ i ∈ T, i + d * (d - 1) = 2 * d * m at hT_eq
  have hd_res : 2 * H.neighborSum g x + d * (d - 1) ≤ 2 * d * m := by
    rw [← hS_sum]
    omega
  have hmono := two_mul_mul_add_pred_mono hdeg hΔ_le
  change 2 * d * m + Δ * (Δ - 1) ≤ 2 * Δ * m + d * (d - 1) at hmono
  change 2 * H.neighborSum g x + Δ * (Δ - 1) ≤ 2 * Δ * m
  omega

private lemma two_mul_neighborSum_le_of_isRegular {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {r : ℕ} (hreg : H.IsRegularOfDegree r)
    {g : W → ℕ} (hg_inj : Function.Injective g)
    (hg_le : ∀ y : W, g y ≤ Fintype.card W) (x : W) :
    2 * H.neighborSum g x + r * (r - 1) ≤ 2 * r * Fintype.card W :=
  two_mul_neighborSum_le_of_degree_le
    (by rw [← hreg x, ← H.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _)
    hg_inj hg_le (hreg x).le

private lemma le_two_mul_neighborSum_of_degree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hδ : ∀ v : V, δ ≤ G.degree v)
    {f : V → ℕ} (hf_inj : Function.Injective f) (hf_pos : ∀ u : V, 1 ≤ f u) (v : V) :
    δ * (δ + 1) ≤ 2 * G.neighborSum f v := by
  let S : Finset ℕ := (G.neighborFinset v).image f
  let T : Finset ℕ := Finset.Icc 1 δ
  have hS_sum : ∑ a ∈ S, a = G.neighborSum f v := by
    rw [neighborSum_def, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
  have hS_card : δ ≤ S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, G.card_neighborFinset_eq_degree]
    exact hδ v
  have hT_card : T.card = δ := by
    change (Finset.Icc 1 δ).card = δ
    rw [Nat.card_Icc]
    omega
  have hcard_le : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hT_sub : ∑ a ∈ T \ S, a ≤ (T \ S).card * δ := by
    calc ∑ a ∈ T \ S, a
        ≤ ∑ _ ∈ T \ S, δ := Finset.sum_le_sum fun a ha ↦
          (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).2
      _ = (T \ S).card * δ := by rw [Finset.sum_const, smul_eq_mul]
  have hS_sub : (S \ T).card * (δ + 1) ≤ ∑ a ∈ S \ T, a := by
    calc (S \ T).card * (δ + 1)
        = ∑ _ ∈ S \ T, (δ + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ S \ T, a := Finset.sum_le_sum fun a ha ↦ by
          obtain ⟨haS, haT⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp haS
          have hu : 1 ≤ f u := hf_pos u
          simp only [T, Finset.mem_Icc, not_and, not_le] at haT
          exact haT hu
  have hsum_le : ∑ a ∈ T, a ≤ ∑ a ∈ S, a := by
    have h1 : ∑ a ∈ S \ T, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ S, a := by
      simpa [Finset.sdiff_inter_self_left] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h2 : ∑ a ∈ T \ S, a + ∑ a ∈ S ∩ T, a = ∑ a ∈ T, a := by
      simpa [Finset.sdiff_inter_self_right] using
        Finset.sum_sdiff (f := fun a ↦ a) (Finset.inter_subset_right : S ∩ T ⊆ T)
    have hmid : ∑ a ∈ T \ S, a ≤ ∑ a ∈ S \ T, a := by
      have hmul : (T \ S).card * δ ≤ (S \ T).card * (δ + 1) :=
        Nat.mul_le_mul hcard_le (by omega)
      exact hT_sub.trans (hmul.trans hS_sub)
    omega
  have hT_eq := two_mul_sum_Icc_one_aux δ
  change 2 * ∑ i ∈ T, i = δ * (δ + 1) at hT_eq
  rw [← hS_sum]
  omega

/-- **Sharp regular join bound** (regular repair corresponding to refuted `\label{jointhm1}` /
`\label{equation0}` at `work1.tex:149-179`; the unrestricted non-regular statement is literally
false under all standing and local hypotheses as proved by `jointhm1_refuted` in
`ErrataCounterexamples.lean`): if `Fintype.card V ≤ Fintype.card W`, `H` is `r`-regular, `G` has
minimum degree at least `δ`, and the cleared `1 * n * m` bound
`2 * (r * (m + n)) < 2 * (n * m) + (m - n) * (m + n + 1) + r * (r - 1) + δ * (δ + 1)` holds,
then `(G.join H).localDistanceAntimagicChromaticNumber ≤
G.localDistanceAntimagicChromaticNumber + H.localDistanceAntimagicChromaticNumber`. -/
theorem jointhm1_of_isRegular
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {r δ : ℕ} (hmn : Fintype.card V ≤ Fintype.card W) (hreg : H.IsRegularOfDegree r)
    (hδ : ∀ v : V, δ ≤ G.degree v)
    (hineq : 2 * (r * (Fintype.card W + Fintype.card V)) <
      2 * (Fintype.card V * Fintype.card W) +
        (Fintype.card W - Fintype.card V) * (Fintype.card W + Fintype.card V + 1) +
        r * (r - 1) + δ * (δ + 1)) :
    (G.join H).localDistanceAntimagicChromaticNumber ≤
      G.localDistanceAntimagicChromaticNumber + H.localDistanceAntimagicChromaticNumber := by
  by_cases hG : G.IsLocalDistanceAntimagic
  · by_cases hH : H.IsLocalDistanceAntimagic
    · obtain ⟨f, hf, hfn⟩ := hG.exists_labeling_ncard_eq
      obtain ⟨g, hg, hgn⟩ := hH.exists_labeling_ncard_eq
      let n := Fintype.card V
      let m := Fintype.card W
      let h : V ⊕ W → ℕ := Sum.elim f (fun x ↦ g x + n)
      have hbnd : ∀ z : V ⊕ W, 1 ≤ h z ∧ h z ≤ Fintype.card (V ⊕ W) := fun z ↦ by
        rw [Fintype.card_sum]
        rcases z with v | x
        · exact ⟨hf.one_le v, (hf.le_card v).trans (Nat.le_add_right _ _)⟩
        · have hx1 := hg.one_le x
          have hx2 := hg.le_card x
          dsimp [h]
          omega
      have hinj : Function.Injective h := by
        rintro (v₁ | x₁) (v₂ | x₂) heq
        · exact congrArg Sum.inl (hf.injective heq)
        · have hv := hf.le_card v₁
          have hx := hg.one_le x₂
          dsimp [h] at heq
          omega
        · have hv := hf.le_card v₂
          have hx := hg.one_le x₁
          dsimp [h] at heq
          omega
        · exact congrArg Sum.inr (hg.injective (by dsimp [h] at heq; omega))
      let sG : ℕ := ∑ v : V, f v
      let sH : ℕ := ∑ x : W, (g x + n)
      have hsG : 2 * sG = n * (n + 1) := hf.two_mul_sum_eq
      have hsH : 2 * sH = m * (m + 1) + 2 * n * m := by
        have hsum : sH = (∑ x : W, g x) + m * n := by
          dsimp [sH]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hgsum : 2 * ∑ x : W, g x = m * (m + 1) := hg.two_mul_sum_eq
        nlinarith
      have hw_inl : ∀ v : V, (G.join H).neighborSum h (.inl v) = G.neighborSum f v + sH :=
        fun v ↦ by
          rw [neighborSum_join_inl]
          rfl
      have hw_inr : ∀ x : W,
          (G.join H).neighborSum h (.inr x) = H.neighborSum g x + sG + n * r := fun x ↦ by
        rw [neighborSum_join_inr]
        have hcomp : H.neighborSum (h ∘ Sum.inr) x = H.neighborSum g x + n * r := by
          rw [neighborSum_def, neighborSum_def]
          have hadd : ∑ y ∈ H.neighborFinset x, (g y + n) =
              (∑ y ∈ H.neighborFinset x, g y) + (H.neighborFinset x).card * n := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          change ∑ y ∈ H.neighborFinset x, (g y + n) = (∑ y ∈ H.neighborFinset x, g y) + n * r
          rw [hadd, H.card_neighborFinset_eq_degree, hreg x, mul_comm r n]
        change H.neighborSum (h ∘ Sum.inr) x + sG = H.neighborSum g x + sG + n * r
        rw [hcomp]
        omega
      have hlt_join : ∀ (v : V) (x : W),
          (G.join H).neighborSum h (.inr x) < (G.join H).neighborSum h (.inl v) := fun v x ↦ by
        have hup := two_mul_neighborSum_le_of_isRegular hreg hg.injective hg.le_card x
        have hlo := le_two_mul_neighborSum_of_degree_ge hδ hf.injective hf.one_le v
        change 2 * H.neighborSum g x + r * (r - 1) ≤ 2 * r * m at hup
        have hnm' : n ≤ m := hmn
        have hm_eq : m * (m + 1) = n * (n + 1) + (m - n) * (m + n + 1) := by
          zify [hnm']; ring
        have h1 : 2 * (G.join H).neighborSum h (.inr x) + r * (r - 1) ≤
            2 * (r * (m + n)) + n * (n + 1) := by
          rw [hw_inr x]
          nlinarith
        have h2 : δ * (δ + 1) + n * (n + 1) + (m - n) * (m + n + 1) + 2 * (n * m) ≤
            2 * (G.join H).neighborSum h (.inl v) := by
          rw [hw_inl v]
          nlinarith
        change 2 * (r * (m + n)) < 2 * (n * m) + (m - n) * (m + n + 1) +
          r * (r - 1) + δ * (δ + 1) at hineq
        omega
      have hproper : (G.join H).IsProperNeighborSum h := by
        rintro (v₁ | x₁) (v₂ | x₂) hadj heq
        · have hadjG : G.Adj v₁ v₂ := join_adj_inl.mp hadj
          rw [hw_inl v₁, hw_inl v₂] at heq
          exact hf.neighborSum_ne hadjG (Nat.add_right_cancel heq)
        · exact (hlt_join v₁ x₂).ne' heq
        · exact (hlt_join v₂ x₁).ne heq
        · have hadjH : H.Adj x₁ x₂ := join_adj_inr.mp hadj
          rw [hw_inr x₁, hw_inr x₂] at heq
          exact hg.neighborSum_ne hadjH (by omega)
      have hh : (G.join H).IsLocalDistanceAntimagicLabeling h :=
        isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
      have hw_sub : (G.join H).localDistanceWeightSet h ⊆
          (Set.image (fun w ↦ w + sH) (G.localDistanceWeightSet f)) ∪
            (Set.image (fun w ↦ w + (sG + n * r)) (H.localDistanceWeightSet g)) := by
        intro c hc
        obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
        rcases z with v | x
        · exact Set.mem_union_left _
            ⟨G.neighborSum f v, mem_localDistanceWeightSet_iff.mpr ⟨v, rfl⟩, (hw_inl v).symm⟩
        · refine Set.mem_union_right _
            ⟨H.neighborSum g x, mem_localDistanceWeightSet_iff.mpr ⟨x, rfl⟩, ?_⟩
          dsimp only
          rw [hw_inr x]
          omega
      have hfinG : (G.localDistanceWeightSet f).Finite := by
        rw [localDistanceWeightSet_def]; exact Set.finite_range _
      have hfinH : (H.localDistanceWeightSet g).Finite := by
        rw [localDistanceWeightSet_def]; exact Set.finite_range _
      have hnc_le : ((G.join H).localDistanceWeightSet h).ncard ≤
          (G.localDistanceWeightSet f).ncard + (H.localDistanceWeightSet g).ncard := by
        have h1 := Set.ncard_le_ncard hw_sub
          ((hfinG.image _).union (hfinH.image _))
        have h2 := Set.ncard_union_le
          (Set.image (fun w ↦ w + sH) (G.localDistanceWeightSet f))
          (Set.image (fun w ↦ w + (sG + n * r)) (H.localDistanceWeightSet g))
        have h3 := Set.ncard_image_le (f := fun w ↦ w + sH) hfinG
        have h4 := Set.ncard_image_le (f := fun w ↦ w + (sG + n * r)) hfinH
        omega
      calc (G.join H).localDistanceAntimagicChromaticNumber
          ≤ (((G.join H).localDistanceWeightSet h).ncard : ℕ∞) :=
            localDistanceAntimagicChromaticNumber_le_of_labeling hh
        _ ≤ (((G.localDistanceWeightSet f).ncard + (H.localDistanceWeightSet g).ncard : ℕ) :
              ℕ∞) := Nat.cast_le.mpr hnc_le
        _ = ((G.localDistanceWeightSet f).ncard : ℕ∞) +
              ((H.localDistanceWeightSet g).ncard : ℕ∞) := by push_cast; rfl
        _ = G.localDistanceAntimagicChromaticNumber + H.localDistanceAntimagicChromaticNumber := by
            rw [hfn, hgn]
    · rw [(localDistanceAntimagicChromaticNumber_eq_top_iff _).mpr hH, add_top]
      exact le_top
  · rw [(localDistanceAntimagicChromaticNumber_eq_top_iff _).mpr hG, top_add]
    exact le_top

/-- **Sharp regular join corollary** (regular repair corresponding to refuted `\label{joincor}`
at `work1.tex:181-183`, disproved literally by `joincor_refuted` in
`ErrataCounterexamples.lean`): for an `r`-regular graph `H` with `Fintype.card V ≤ Fintype.card W`
and `2 * r < Fintype.card V ∨ r = 0` (replacing `r ≤ Fintype.card V`, which fails the corrected
`1 * n * m` Eq. `(0)` bound and causes proof-labeling collisions such as `C_4 + K_4`),
`(G.join H).localDistanceAntimagicChromaticNumber ≤
G.localDistanceAntimagicChromaticNumber + H.localDistanceAntimagicChromaticNumber`. -/
theorem joincor_of_isRegular
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {r δ : ℕ} (hr : 2 * r < Fintype.card V ∨ r = 0)
    (hmn : Fintype.card V ≤ Fintype.card W) (hreg : H.IsRegularOfDegree r)
    (hδ : ∀ v : V, δ ≤ G.degree v) :
    (G.join H).localDistanceAntimagicChromaticNumber ≤
      G.localDistanceAntimagicChromaticNumber + H.localDistanceAntimagicChromaticNumber := by
  by_cases hm0 : Fintype.card W = 0
  · have hn0 : Fintype.card V = 0 := Nat.le_zero.mp (hmn.trans_eq hm0)
    have hempV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hempW : IsEmpty W := Fintype.card_eq_zero_iff.mp hm0
    have hempSum : IsEmpty (V ⊕ W) := inferInstance
    rw [(localDistanceAntimagicChromaticNumber_eq_zero_iff _).mpr hempSum]
    exact bot_le
  · have hm_pos : 1 ≤ Fintype.card W := Nat.pos_of_ne_zero hm0
    have hineq : 2 * (r * (Fintype.card W + Fintype.card V)) <
        2 * (Fintype.card V * Fintype.card W) +
          (Fintype.card W - Fintype.card V) * (Fintype.card W + Fintype.card V + 1) +
          r * (r - 1) + δ * (δ + 1) := by
      rcases hr with hr_lt | rfl
      · have hmul : (2 * r + 1) * (Fintype.card W + Fintype.card V) ≤
            Fintype.card V * (Fintype.card W + Fintype.card V) :=
          Nat.mul_le_mul_right _ hr_lt
        have hn2 : Fintype.card V * Fintype.card V ≤ Fintype.card V * Fintype.card W :=
          Nat.mul_le_mul_left _ hmn
        nlinarith
      · by_cases hn0 : Fintype.card V = 0
        · rw [hn0]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.sub_zero, Nat.add_zero]; nlinarith
        · have hn_pos : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn0
          nlinarith
    exact jointhm1_of_isRegular hmn hreg hδ hineq

/-- **Join with an empty graph of at least equal order** (`work1.tex:185-187`): if `Fintype.card
V ≤ m`, then
`(G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤
G.localDistanceAntimagicChromaticNumber + 1`. -/
theorem joinwithempty1 {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (hnm : Fintype.card V ≤ m) :
    (G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤
      G.localDistanceAntimagicChromaticNumber + 1 := by
  classical
  by_cases hm : m = 0
  · subst hm
    have hcard0 : Fintype.card V = 0 := Nat.le_zero.mp hnm
    have hempV : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    have hempSum : IsEmpty (V ⊕ Fin 0) := inferInstance
    rw [(localDistanceAntimagicChromaticNumber_eq_zero_iff _).mpr hempSum]
    exact bot_le
  · have hne : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have hreg : (⊥ : SimpleGraph (Fin m)).IsRegularOfDegree 0 := fun _ ↦ by simp
    have hδ : ∀ v : V, 0 ≤ G.degree v := fun _ ↦ Nat.zero_le _
    have hle := joincor_of_isRegular (Or.inr rfl) (by simpa using hnm) hreg hδ
    rwa [localDistanceAntimagicChromaticNumber_bot_of_nonempty] at hle

private def joinBotZeroIso {V : Type*} (G : SimpleGraph V) :
    G.join (⊥ : SimpleGraph (Fin 0)) ≃g G where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := fun
    | .inl _ => rfl
    | .inr i => i.elim0
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro (u₁ | i₁) (u₂ | i₂)
    · rfl
    · exact i₂.elim0
    · exact i₁.elim0
    · exact i₁.elim0

/-- **Sharp regular join with a smaller empty graph** (regular counterpart of
`\label{joinwithempty2}` at `work1.tex:188-190`; the unrestricted non-regular corollary in
`work1.tex` relies strictly on the refuted `\label{jointhm1}` — see `jointhm1_refuted` and
`README.md#formalization-notes` — and is omitted as `DOWNSTREAM_OF_REFUTED`, while
`joinwithempty2_of_reversed_ineq`
covers general non-regular `G` under the reversed-labeling condition): if `m < Fintype.card V`,
`G` is `r`-regular, and
`2 * (r * (Fintype.card V + m)) < 2 * (m * Fintype.card V) +`
`(Fintype.card V - m) * (Fintype.card V + m + 1) + r * (r - 1)`, then
`(G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤`
`G.localDistanceAntimagicChromaticNumber + 1`. -/
theorem joinwithempty2_of_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r m : ℕ} (hmn : m < Fintype.card V) (hreg : G.IsRegularOfDegree r)
    (hineq : 2 * (r * (Fintype.card V + m)) <
      2 * (m * Fintype.card V) + (Fintype.card V - m) * (Fintype.card V + m + 1) +
        r * (r - 1)) :
    (G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤
      G.localDistanceAntimagicChromaticNumber + 1 := by
  classical
  by_cases hm : m = 0
  · subst hm
    rw [(joinBotZeroIso G).localDistanceAntimagicChromaticNumber_eq]
    exact le_self_add
  · have hne : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have hδ : ∀ i : Fin m, 0 ≤ (⊥ : SimpleGraph (Fin m)).degree i := fun _ ↦ Nat.zero_le _
    have hineq' : 2 * (r * (Fintype.card V + Fintype.card (Fin m))) <
        2 * (Fintype.card (Fin m) * Fintype.card V) +
          (Fintype.card V - Fintype.card (Fin m)) *
            (Fintype.card V + Fintype.card (Fin m) + 1) + r * (r - 1) + 0 * (0 + 1) := by
      simpa [Fintype.card_fin] using hineq
    have hjoin := jointhm1_of_isRegular (by simpa [Fintype.card_fin] using hmn.le)
      hreg hδ hineq'
    rw [Iso.joinComm.localDistanceAntimagicChromaticNumber_eq,
      localDistanceAntimagicChromaticNumber_bot_of_nonempty, add_comm] at hjoin
    exact hjoin

/-- **Non-regular reversed-labeling join with a smaller empty graph** (complementary to
`joinwithempty2_of_isRegular`): without any regularity assumption on `G`, if `m ≤ Fintype.card V`,
`G` has degree bounds `δ ≤ G.degree v ≤ Δ` with `Δ ≤ Fintype.card V`, and the reversed labeling
`Sum.elim f (fun j ↦ Fintype.card V + j.val + 1)` separates `V`-weights from the empty-part
weight `S_G` (either `2 * (Δ * n) + 2 * (n * m) < Δ * (Δ - 1) + (n - m) * (n + m + 1)` so
`w_G(v) + S_K < S_G`, or `n * (n + 1) < 2 * (n * m) + m * (m + 1) + δ * (δ + 1)` so
`S_G < w_G(v) + S_K`), then
`(G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤`
`G.localDistanceAntimagicChromaticNumber + 1`. -/
theorem joinwithempty2_of_reversed_ineq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m Δ δ : ℕ} (hmn : m ≤ Fintype.card V) (hΔ_le : Δ ≤ Fintype.card V)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (hδ : ∀ v : V, δ ≤ G.degree v)
    (hineq : 2 * (Δ * Fintype.card V) + 2 * (Fintype.card V * m) <
        Δ * (Δ - 1) + (Fintype.card V - m) * (Fintype.card V + m + 1) ∨
      Fintype.card V * (Fintype.card V + 1) <
        2 * (Fintype.card V * m) + m * (m + 1) + δ * (δ + 1)) :
    (G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤
      G.localDistanceAntimagicChromaticNumber + 1 := by
  classical
  by_cases hm : m = 0
  · subst hm
    rw [(joinBotZeroIso G).localDistanceAntimagicChromaticNumber_eq]
    exact le_self_add
  · by_cases hG : G.IsLocalDistanceAntimagic
    · obtain ⟨f, hf, hfn⟩ := hG.exists_labeling_ncard_eq
      let n := Fintype.card V
      let h : V ⊕ Fin m → ℕ := Sum.elim f (fun j ↦ n + j.val + 1)
      have hbnd : ∀ z : V ⊕ Fin m, 1 ≤ h z ∧ h z ≤ Fintype.card (V ⊕ Fin m) := by
        rw [Fintype.card_sum, Fintype.card_fin]
        rintro (v | j)
        · exact ⟨hf.one_le v, (hf.le_card v).trans (Nat.le_add_right _ _)⟩
        · have := j.isLt; dsimp [h]; omega
      have hinj : Function.Injective h := by
        rintro (v₁ | j₁) (v₂ | j₂) heq
        · exact congrArg Sum.inl (hf.injective heq)
        · have := hf.le_card v₁; dsimp [h] at heq; omega
        · have := hf.le_card v₂; dsimp [h] at heq; omega
        · exact congrArg Sum.inr (Fin.ext (by dsimp [h] at heq; omega))
      let sG : ℕ := ∑ v : V, f v
      let sK : ℕ := ∑ j : Fin m, (n + j.val + 1)
      have hsG : 2 * sG = n * (n + 1) := hf.two_mul_sum_eq
      have hsK : 2 * sK = 2 * (n * m) + m * (m + 1) := by
        have hsum : sK = (∑ _ : Fin m, n) + ∑ j : Fin m, (j.val + 1) := by
          dsimp [sK]; simp_rw [add_assoc]; exact Finset.sum_add_distrib
        have hconst : ∑ _ : Fin m, n = n * m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        have h2 : 2 * ∑ j : Fin m, (j.val + 1) = m * (m + 1) := by
          have hbij : ∑ j : Fin m, (j.val + 1) = ∑ k ∈ Finset.Icc 1 m, k :=
            Finset.sum_bij (fun j _ ↦ j.val + 1)
              (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
              (fun _ _ _ _ heq ↦ Fin.ext (by omega))
              (fun c hc ↦ ⟨⟨c - 1, by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hc; omega⟩,
                Finset.mem_univ _, by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hc; dsimp; omega⟩)
              (fun _ _ ↦ rfl)
          rw [hbij, two_mul_sum_Icc_one_aux]
        omega
      have hw_inl : ∀ v : V, (G.join (⊥ : SimpleGraph (Fin m))).neighborSum h (.inl v) =
          G.neighborSum f v + sK := fun v ↦ by
        rw [neighborSum_join_inl]; rfl
      have hw_inr : ∀ j : Fin m,
          (G.join (⊥ : SimpleGraph (Fin m))).neighborSum h (.inr j) = sG := fun j ↦ by
        rw [neighborSum_join_inr, neighborSum_bot, zero_add]; rfl
      have hsep : ∀ v : V, G.neighborSum f v + sK ≠ sG := fun v ↦ by
        rcases hineq with hhi | hlo
        · have hup := two_mul_neighborSum_le_of_degree_le hΔ_le hf.injective hf.le_card (hΔ v)
          have hmul : 2 * Δ * Fintype.card V = 2 * (Δ * n) := by change 2 * Δ * n = _; ring
          have hsK' : 2 * sK = 2 * (n * m) + m * (m + 1) := hsK
          have hsG' : 2 * sG = n * (n + 1) := hsG
          have hn_eq : n * (n + 1) = m * (m + 1) + (n - m) * (n + m + 1) := by
            have : m ≤ n := hmn
            zify [this]; ring
          change 2 * (Δ * n) + 2 * (n * m) < Δ * (Δ - 1) + (n - m) * (n + m + 1) at hhi
          omega
        · have hlow := le_two_mul_neighborSum_of_degree_ge hδ hf.injective hf.one_le v
          have hsK' : 2 * sK = 2 * (n * m) + m * (m + 1) := hsK
          have hsG' : 2 * sG = n * (n + 1) := hsG
          change n * (n + 1) < 2 * (n * m) + m * (m + 1) + δ * (δ + 1) at hlo
          omega
      have hproper : (G.join (⊥ : SimpleGraph (Fin m))).IsProperNeighborSum h := by
        rintro (v₁ | j₁) (v₂ | j₂) hadj heq
        · rw [hw_inl v₁, hw_inl v₂] at heq
          exact hf.neighborSum_ne (join_adj_inl.mp hadj) (Nat.add_right_cancel heq)
        · rw [hw_inl v₁, hw_inr j₂] at heq; exact hsep v₁ heq
        · rw [hw_inr j₁, hw_inl v₂] at heq; exact hsep v₂ heq.symm
        · exact absurd (join_adj_inr.mp hadj) (by simp)
      have hh : (G.join (⊥ : SimpleGraph (Fin m))).IsLocalDistanceAntimagicLabeling h :=
        isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
      have hw_sub : (G.join (⊥ : SimpleGraph (Fin m))).localDistanceWeightSet h ⊆
          insert sG (Set.image (fun w ↦ w + sK) (G.localDistanceWeightSet f)) := by
        intro c hc
        obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
        rcases z with v | j
        · exact Set.mem_insert_of_mem _
            ⟨G.neighborSum f v, mem_localDistanceWeightSet_iff.mpr ⟨v, rfl⟩, (hw_inl v).symm⟩
        · rw [hw_inr j]; exact Set.mem_insert _ _
      have hfin : (G.localDistanceWeightSet f).Finite := by
        rw [localDistanceWeightSet_def]; exact Set.finite_range _
      have hnc : ((G.join (⊥ : SimpleGraph (Fin m))).localDistanceWeightSet h).ncard ≤
          (G.localDistanceWeightSet f).ncard + 1 := by
        have h1 := Set.ncard_le_ncard hw_sub ((hfin.image _).insert sG)
        have h2 := Set.ncard_insert_le sG (Set.image (fun w ↦ w + sK) (G.localDistanceWeightSet f))
        have h3 := Set.ncard_image_le (f := fun w ↦ w + sK) hfin
        omega
      calc (G.join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber
          ≤ (((G.join (⊥ : SimpleGraph (Fin m))).localDistanceWeightSet h).ncard : ℕ∞) :=
            localDistanceAntimagicChromaticNumber_le_of_labeling hh
        _ ≤ (((G.localDistanceWeightSet f).ncard + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hnc
        _ = ((G.localDistanceWeightSet f).ncard : ℕ∞) + 1 := by push_cast; rfl
        _ = G.localDistanceAntimagicChromaticNumber + 1 := by rw [hfn]
    · rw [(localDistanceAntimagicChromaticNumber_eq_top_iff _).mpr hG, top_add]
      exact le_top

private lemma neighborSum_friendshipGraph_inr (l : ℕ) (f : (Fin 1 ⊕ Σ _ : Fin l, Fin 2) → ℕ)
    (i : Fin l) (a : Fin 2) :
    (friendshipGraph l).neighborSum f (.inr ⟨i, a⟩) =
      f (.inl 0) + f (.inr ⟨i, 1 - a⟩) := by
  have h1a : 1 - a ≠ a := by fin_cases a <;> decide
  have hN : (friendshipGraph l).neighborFinset (.inr ⟨i, a⟩) =
      {.inl 0, .inr ⟨i, 1 - a⟩} := by
    ext x
    rcases x with u | ⟨j, b⟩
    · simp [Subsingleton.elim u 0]
    · simp only [mem_neighborFinset, friendshipGraph_adj_inr, ne_eq, Sigma.mk.inj_iff,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or]
      constructor
      · rintro ⟨hne, rfl⟩
        have hba : b ≠ a := fun h ↦ hne ⟨rfl, heq_of_eq h.symm⟩
        fin_cases a <;> fin_cases b <;> simp_all
      · rintro heq
        rcases heq with ⟨rfl, h⟩
        have hb : b = 1 - a := eq_of_heq h
        refine ⟨fun h' ↦ h1a ?_, rfl⟩
        rw [← hb]; exact (eq_of_heq h'.2).symm
  rw [neighborSum_def, hN, Finset.sum_pair (by simp)]

private lemma neighborSum_friendshipGraph_inl (l : ℕ) (f : (Fin 1 ⊕ Σ _ : Fin l, Fin 2) → ℕ)
    (u : Fin 1) :
    (friendshipGraph l).neighborSum f (.inl u) = ∑ p : Σ _ : Fin l, Fin 2, f (.inr p) := by
  have hN : (friendshipGraph l).neighborFinset (.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with v | p <;> simp [mem_neighborFinset]
  rw [neighborSum_def, hN, Finset.sum_map]
  rfl

private lemma ncard_range_friendship_join_eq {W : Type*} [Fintype W] (n : ℕ)
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {g : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) ⊕ W → ℕ}
    (hg : ((friendshipGraph n).join H).IsLocalDistanceAntimagicLabeling g) :
    (Set.range fun p : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦
      ((friendshipGraph n).join H).neighborSum g (.inl p)).ncard = 2 * n + 1 := by
  have hinj : Function.Injective (fun p : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦
      ((friendshipGraph n).join H).neighborSum g (.inl p)) := by
    rintro (ux | ⟨ix, bx⟩) (uy | ⟨iy, by_⟩) heq
    · exact congrArg Sum.inl (Subsingleton.elim ux uy)
    · exact absurd heq
        (hg.neighborSum_ne (join_adj_inl.mpr (friendshipGraph_adj_inl_inr ux ⟨iy, by_⟩)))
    · exact absurd heq
        (hg.neighborSum_ne (join_adj_inl.mpr (friendshipGraph_adj_inr_inl ⟨ix, bx⟩ uy)))
    · by_cases hij : ix = iy
      · subst hij
        by_cases hbb : bx = by_
        · subst hbb; rfl
        · have hadj : (friendshipGraph n).Adj (.inr ⟨ix, bx⟩) (.inr ⟨ix, by_⟩) :=
            friendshipGraph_adj_inr.mpr ⟨fun h ↦ hbb (eq_of_heq (Sigma.mk.inj h).2), rfl⟩
          exact absurd heq (hg.neighborSum_ne (join_adj_inl.mpr hadj))
      · dsimp only at heq
        rw [neighborSum_join_inl, neighborSum_join_inl] at heq
        have heqF := Nat.add_right_cancel heq
        change (friendshipGraph n).neighborSum (g ∘ Sum.inl) (.inr ⟨ix, bx⟩) =
          (friendshipGraph n).neighborSum (g ∘ Sum.inl) (.inr ⟨iy, by_⟩) at heqF
        rw [neighborSum_friendshipGraph_inr, neighborSum_friendshipGraph_inr] at heqF
        dsimp only [Function.comp_apply] at heqF
        have hge : g (.inl (.inr ⟨ix, 1 - bx⟩)) = g (.inl (.inr ⟨iy, 1 - by_⟩)) :=
          Nat.add_left_cancel heqF
        exact absurd (congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj (hg.injective hge)))) hij
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_friendshipGraph_verts]

private lemma friendship_join_empty_n_one_m_two :
    ((friendshipGraph 1).join (⊥ : SimpleGraph (Fin 2))).localDistanceAntimagicChromaticNumber ≤
      4 := by
  let G := (friendshipGraph 1).join (⊥ : SimpleGraph (Fin 2))
  let h : (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ⊕ Fin 2 → ℕ := fun
    | .inl (.inl _) => 1
    | .inl (.inr ⟨_, b⟩) => b.val + 2
    | .inr j => j.val + 4
  have hcard : Fintype.card ((Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ⊕ Fin 2) = 5 := by
    rw [Fintype.card_sum, card_friendshipGraph_verts, Fintype.card_fin]
  have hbnd : ∀ z, 1 ≤ h z ∧
      h z ≤ Fintype.card ((Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ⊕ Fin 2) := fun z ↦ by
    rw [hcard]
    rcases z with (_ | ⟨_, b⟩) | j <;>
      dsimp [h] <;> (try have := b.isLt) <;> (try have := j.isLt) <;> omega
  have hinj : Function.Injective h := by
    rintro ((u₁ | ⟨i₁, b₁⟩) | j₁) ((u₂ | ⟨i₂, b₂⟩) | j₂) heq <;>
      first
      | exact congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim u₁ u₂))
      | (obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
         have hb1 := b₁.isLt; have hb2 := b₂.isLt; dsimp [h] at heq
         obtain rfl : b₁ = b₂ := Fin.ext (by omega); rfl)
      | exact congrArg Sum.inr (Fin.ext (by dsimp [h] at heq; omega))
      | ((try have hb1 := b₁.isLt); (try have hb2 := b₂.isLt);
          (try have hj1 := j₁.isLt); (try have hj2 := j₂.isLt);
          dsimp [h] at heq; omega)
  have hsK : ∑ j : Fin 2, h (.inr j) = 9 := by simp [Fin.sum_univ_two, h]
  have hs : ∑ p : Σ _ : Fin 1, Fin 2, h (.inl (.inr p)) = 5 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two]; rfl
  have hsF : ∑ x : Fin 1 ⊕ Σ _ : Fin 1, Fin 2, h (.inl x) = 6 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    change h (.inl (.inl 0)) + ∑ p, h (.inl (.inr p)) = 6
    rw [hs]
  have hw_inr : ∀ j : Fin 2, G.neighborSum h (.inr j) = 6 := fun j ↦ by
    rw [neighborSum_join_inr, neighborSum_bot, zero_add]; exact hsF
  have hw_inl_c : G.neighborSum h (.inl (.inl 0)) = 14 := by
    rw [neighborSum_join_inl]
    change (friendshipGraph 1).neighborSum (h ∘ Sum.inl) (.inl 0) + ∑ j : Fin 2, h (.inr j) = 14
    rw [neighborSum_friendshipGraph_inl, hsK]
    change (∑ p : Σ _ : Fin 1, Fin 2, h (.inl (.inr p))) + 9 = 14
    rw [hs]
  have hw_inl_p : ∀ (i : Fin 1) (b : Fin 2),
      G.neighborSum h (.inl (.inr ⟨i, b⟩)) = 13 - b.val := fun i b ↦ by
    rw [neighborSum_join_inl]
    change (friendshipGraph 1).neighborSum (h ∘ Sum.inl) (.inr ⟨i, b⟩) +
      ∑ j : Fin 2, h (.inr j) = 13 - b.val
    rw [neighborSum_friendshipGraph_inr, hsK]
    fin_cases b <;> rfl
  have hproper : G.IsProperNeighborSum h := by
    rintro ((u₁ | ⟨i₁, b₁⟩) | j₁) ((u₂ | ⟨i₂, b₂⟩) | j₂) hadj heq
    · exact (friendshipGraph_adj_inl.mp (join_adj_inl.mp hadj)).elim
    · rw [Subsingleton.elim u₁ 0, hw_inl_c, hw_inl_p] at heq; omega
    · rw [Subsingleton.elim u₁ 0, hw_inl_c, hw_inr] at heq; omega
    · rw [Subsingleton.elim u₂ 0, hw_inl_p, hw_inl_c] at heq; omega
    · obtain ⟨hne, _⟩ := friendshipGraph_adj_inr.mp (join_adj_inl.mp hadj)
      rw [Subsingleton.elim i₁ i₂] at hne
      rw [hw_inl_p, hw_inl_p] at heq
      exact hne (by congr 1; exact Fin.ext (by have := b₁.isLt; have := b₂.isLt; omega))
    · rw [hw_inl_p, hw_inr] at heq; omega
    · rw [Subsingleton.elim u₂ 0, hw_inr, hw_inl_c] at heq; omega
    · rw [hw_inr, hw_inl_p] at heq; omega
    · exact absurd (join_adj_inr.mp hadj) (by simp)
  have hh : G.IsLocalDistanceAntimagicLabeling h :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
  have hw_sub : G.localDistanceWeightSet h ⊆ ({6, 12, 13, 14} : Finset ℕ) := by
    intro c hc
    obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
    rcases z with (u | ⟨i, b⟩) | j
    · rw [Subsingleton.elim u 0, hw_inl_c]; simp
    · rw [hw_inl_p]; fin_cases b <;> simp
    · rw [hw_inr]; simp
  have hnc : (G.localDistanceWeightSet h).ncard ≤ 4 :=
    (Set.ncard_le_ncard hw_sub (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset]; decide)
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hh).trans (Nat.cast_le.mpr hnc)

private lemma friendship_join_empty_le_of_lt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hmn : m < 2 * n + 1) :
    ((friendshipGraph n).join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber ≤
      ((2 * n + 2 : ℕ) : ℕ∞) := by
  by_cases hn1m2 : n = 1 ∧ m = 2
  · obtain ⟨rfl, rfl⟩ := hn1m2
    exact friendship_join_empty_n_one_m_two
  · let G := (friendshipGraph n).join (⊥ : SimpleGraph (Fin m))
    let fc : ℕ := if m = 2 then 2 * n + 1 else 1
    let h : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) ⊕ Fin m → ℕ := fun
      | .inl (.inl _) => m + fc
      | .inl (.inr ⟨i, b⟩) => m + (if m = 2 then 2 * i.val + b.val + 1 else 2 * i.val + b.val + 2)
      | .inr j => j.val + 1
    have hcard : Fintype.card ((Fin 1 ⊕ Σ _ : Fin n, Fin 2) ⊕ Fin m) = 2 * n + 1 + m := by
      rw [Fintype.card_sum, card_friendshipGraph_verts, Fintype.card_fin]
    have hbnd : ∀ z, 1 ≤ h z ∧
        h z ≤ Fintype.card ((Fin 1 ⊕ Σ _ : Fin n, Fin 2) ⊕ Fin m) := fun z ↦ by
      rw [hcard]
      rcases z with (_ | ⟨i, b⟩) | j
      · dsimp [h, fc]; split_ifs <;> omega
      · have hi := i.isLt; have hb := b.isLt
        dsimp [h]; split_ifs <;> omega
      · have hj := j.isLt; dsimp [h]; omega
    have hinj : Function.Injective h := by
      rintro ((u₁ | ⟨i₁, b₁⟩) | j₁) ((u₂ | ⟨i₂, b₂⟩) | j₂) heq <;>
        first
        | exact congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim u₁ u₂))
        | (have hb1 := b₁.isLt; have hb2 := b₂.isLt; dsimp [h] at heq
           obtain ⟨rfl, rfl⟩ : i₁ = i₂ ∧ b₁ = b₂ :=
             ⟨Fin.ext (by split_ifs at heq <;> omega), Fin.ext (by split_ifs at heq <;> omega)⟩
           rfl)
        | exact congrArg Sum.inr (Fin.ext (by dsimp [h] at heq; omega))
        | ((try have hi1 := i₁.isLt); (try have hi2 := i₂.isLt);
            (try have hb1 := b₁.isLt); (try have hb2 := b₂.isLt);
            (try have hj1 := j₁.isLt); (try have hj2 := j₂.isLt);
            dsimp [h, fc] at heq; split_ifs at heq <;> omega)
    let sK : ℕ := ∑ j : Fin m, h (.inr j)
    let sF : ℕ := ∑ x : Fin 1 ⊕ Σ _ : Fin n, Fin 2, h (.inl x)
    have hsK : 2 * sK = m * (m + 1) := by
      have hsum : sK = ∑ i ∈ Finset.Icc 1 m, i := by
        refine Finset.sum_bij (fun j _ ↦ j.val + 1)
          (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
          (fun _ _ _ _ heq ↦ Fin.ext (by omega))
          (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨hc1, hcm⟩ := Finset.mem_Icc.mp hc
        exact ⟨⟨c - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      rw [hsum, two_mul_sum_Icc_one_aux]
    have hsF : 2 * sF = (2 * n + 1) * (2 * m + 2 * n + 2) := by
      have hsum : sF = ∑ i ∈ Finset.Icc (m + 1) (m + (2 * n + 1)), i := by
        refine Finset.sum_bij (fun x _ ↦ h (.inl x))
          (fun x _ ↦ Finset.mem_Icc.mpr ?_)
          (fun x₁ _ x₂ _ heq ↦ Sum.inl.inj (hinj heq))
          (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
        · rcases x with _ | ⟨i, b⟩
          · dsimp [h, fc]; split_ifs <;> omega
          · have hi := i.isLt; have hb := b.isLt
            dsimp [h]; split_ifs <;> omega
        · obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
          by_cases heqfc : c = m + fc
          · exact ⟨.inl 0, Finset.mem_univ _, heqfc.symm⟩
          · by_cases hm2 : m = 2
            · have hc' : 1 ≤ c - m ∧ c - m ≤ 2 * n := by
                dsimp [fc] at heqfc; simp only [hm2, ↓reduceIte] at heqfc; omega
              let i : Fin n := ⟨(c - m - 1) / 2, by omega⟩
              let b : Fin 2 := ⟨(c - m - 1) % 2, Nat.mod_lt _ (by omega)⟩
              refine ⟨.inr ⟨i, b⟩, Finset.mem_univ _, ?_⟩
              dsimp [h, i, b]
              simp only [hm2, ↓reduceIte]
              omega
            · have hc' : 2 ≤ c - m ∧ c - m ≤ 2 * n + 1 := by
                dsimp [fc] at heqfc; simp only [hm2, ↓reduceIte] at heqfc; omega
              let i : Fin n := ⟨(c - m - 2) / 2, by omega⟩
              let b : Fin 2 := ⟨(c - m - 2) % 2, Nat.mod_lt _ (by omega)⟩
              refine ⟨.inr ⟨i, b⟩, Finset.mem_univ _, ?_⟩
              dsimp [h, i, b]
              simp only [hm2, ↓reduceIte]
              omega
      rw [hsum, two_mul_sum_Icc_shift_aux m (2 * n + 1)]
      ring
    have hw_inr : ∀ j : Fin m, G.neighborSum h (.inr j) = sF := fun j ↦ by
      rw [neighborSum_join_inr, neighborSum_bot, zero_add]
    have hw_inl_c : ∀ u : Fin 1, G.neighborSum h (.inl (.inl u)) + (m + fc) = sF + sK :=
      fun u ↦ by
        rw [neighborSum_join_inl]
        have hF : (friendshipGraph n).neighborSum (h ∘ Sum.inl) (.inl u) + h (.inl (.inl u)) =
            sF := by
          rw [neighborSum_friendshipGraph_inl]
          have hsplit := Fintype.sum_sum_type (fun x : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦ h (.inl x))
          rw [Fin.sum_univ_one] at hsplit
          have hu : u = 0 := Subsingleton.elim u 0
          dsimp only [sF]
          rw [hu, hsplit]
          change (∑ p : Σ _ : Fin n, Fin 2, h (.inl (.inr p))) + h (.inl (.inl 0)) =
            h (.inl (.inl 0)) + ∑ p, h (.inl (.inr p))
          omega
        change ((friendshipGraph n).neighborSum (h ∘ Sum.inl) (.inl u) + ∑ j, h (.inr j)) +
          h (.inl (.inl u)) = sF + sK
        omega
    have hw_inl_p : ∀ (i : Fin n) (b : Fin 2),
        G.neighborSum h (.inl (.inr ⟨i, b⟩)) =
          m + fc + h (.inl (.inr ⟨i, 1 - b⟩)) + sK := fun i b ↦ by
      rw [neighborSum_join_inl]
      change (friendshipGraph n).neighborSum (h ∘ Sum.inl) (.inr ⟨i, b⟩) + sK = _
      rw [neighborSum_friendshipGraph_inr]
      dsimp [h]
    have hp_lt_c : ∀ (u : Fin 1) (i : Fin n) (b : Fin 2),
        G.neighborSum h (.inl (.inr ⟨i, b⟩)) < G.neighborSum h (.inl (.inl u)) := fun u i b ↦ by
      have hc := hw_inl_c u
      have hp := hw_inl_p i b
      have hi := i.isLt
      have hb : (1 - b).val ≤ 1 := Nat.le_of_lt_succ (1 - b).isLt
      by_cases hm2 : m = 2
      · have hn2 : 2 ≤ n := by omega
        have hub : h (.inl (.inr ⟨i, 1 - b⟩)) ≤ 2 + 2 * n := by
          dsimp [h]; simp only [hm2, ↓reduceIte]; omega
        have hfc : fc = 2 * n + 1 := by dsimp [fc]; simp only [hm2, ↓reduceIte]
        nlinarith
      · have hfc : fc = 1 := by dsimp [fc]; simp only [hm2, ↓reduceIte]
        have hub : h (.inl (.inr ⟨i, 1 - b⟩)) ≤ m + 2 * n + 1 := by
          dsimp [h]; simp only [hm2, ↓reduceIte]; omega
        nlinarith
    have hc_ne_inr : ∀ (u : Fin 1) (j : Fin m),
        G.neighborSum h (.inl (.inl u)) ≠ G.neighborSum h (.inr j) := fun u j heq ↦ by
      have hc := hw_inl_c u
      rw [hw_inr j] at heq
      have hsk_eq : sK = m + fc := by omega
      have h2 : m * (m + 1) = 2 * (m + fc) := by omega
      by_cases hm2 : m = 2
      · subst hm2
        have hfc : fc = 2 * n + 1 := by simp [fc]
        omega
      · have hfc : fc = 1 := by dsimp [fc]; simp only [hm2, ↓reduceIte]
        by_cases hm1 : m = 1
        · subst hm1; omega
        · have hm3 : 3 ≤ m := by omega
          rw [hfc] at h2
          nlinarith
    have hp_lt_inr : ∀ (i : Fin n) (b : Fin 2) (j : Fin m),
        G.neighborSum h (.inl (.inr ⟨i, b⟩)) < G.neighborSum h (.inr j) := fun i b j ↦ by
      rw [hw_inr j, hw_inl_p i b]
      have hi := i.isLt
      have hb : (1 - b).val ≤ 1 := Nat.le_of_lt_succ (1 - b).isLt
      by_cases hm2 : m = 2
      · subst hm2
        have hn2 : 2 ≤ n := by omega
        have hfc : fc = 2 * n + 1 := by simp [fc]
        have hub : h (.inl (.inr ⟨i, 1 - b⟩)) ≤ 2 + 2 * n := by
          dsimp [h]; simp; omega
        have hsk3 : sK = 3 := by omega
        nlinarith
      · have hfc : fc = 1 := by dsimp [fc]; simp only [hm2, ↓reduceIte]
        have hub : h (.inl (.inr ⟨i, 1 - b⟩)) ≤ m + 2 * n + 1 := by
          dsimp [h]; simp only [hm2, ↓reduceIte]; omega
        nlinarith
    have hproper : G.IsProperNeighborSum h := by
      rintro ((u₁ | ⟨i₁, b₁⟩) | j₁) ((u₂ | ⟨i₂, b₂⟩) | j₂) hadj heq
      · exact (friendshipGraph_adj_inl.mp (join_adj_inl.mp hadj)).elim
      · exact (hp_lt_c u₁ i₂ b₂).ne' heq
      · exact hc_ne_inr u₁ j₂ heq
      · exact (hp_lt_c u₂ i₁ b₁).ne heq
      · obtain ⟨hne, hfst⟩ := friendshipGraph_adj_inr.mp (join_adj_inl.mp hadj)
        have hi : i₁ = i₂ := hfst
        subst hi
        have hbne : b₁ ≠ b₂ := fun hb ↦ hne (by subst hb; rfl)
        rw [hw_inl_p, hw_inl_p] at heq
        have h1b : h (.inl (.inr ⟨i₁, 1 - b₁⟩)) = h (.inl (.inr ⟨i₁, 1 - b₂⟩)) := by omega
        have hinj_v := @hinj (.inl (.inr ⟨i₁, 1 - b₁⟩)) (.inl (.inr ⟨i₁, 1 - b₂⟩)) h1b
        have hbeq : (1 - b₁ : Fin 2) = 1 - b₂ :=
          eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inl.inj hinj_v))).2
        fin_cases b₁ <;> fin_cases b₂ <;> simp_all
      · exact (hp_lt_inr i₁ b₁ j₂).ne heq
      · exact (hc_ne_inr u₂ j₁).symm heq
      · exact (hp_lt_inr i₂ b₂ j₁).ne' heq
      · exact absurd (join_adj_inr.mp hadj) (by simp)
    have hh : G.IsLocalDistanceAntimagicLabeling h :=
      isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
    have hw_sub : G.localDistanceWeightSet h ⊆
        insert sF (Set.range (fun x : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦ G.neighborSum h (.inl x))) := by
      intro c hc
      obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
      rcases z with x | j
      · exact Set.mem_insert_of_mem _ ⟨x, rfl⟩
      · rw [hw_inr j]; exact Set.mem_insert _ _
    have hnc_range :
        (Set.range (fun x : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦
          G.neighborSum h (.inl x))).ncard ≤ 2 * n + 1 := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_friendshipGraph_verts])
    have hnc : (G.localDistanceWeightSet h).ncard ≤ 2 * n + 2 := by
      have h1 := Set.ncard_le_ncard hw_sub (Set.Finite.insert _ (Set.finite_range _))
      have h2 := Set.ncard_insert_le sF
        (Set.range (fun x : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦ G.neighborSum h (.inl x)))
      omega
    exact (localDistanceAntimagicChromaticNumber_le_of_labeling hh).trans (Nat.cast_le.mpr hnc)

/-- **Join of a friendship graph with an empty graph** (`work1.tex:200-207`): for all positive
integers `n` and `m`,
`((friendshipGraph n).join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber =
2 * n + 2`. -/
theorem friendship_join_empty {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((friendshipGraph n).join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber =
      ((2 * n + 2 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · by_cases hnm : 2 * n + 1 ≤ m
    · have hcard : Fintype.card (Fin 1 ⊕ Σ _ : Fin n, Fin 2) ≤ m := by
        rw [card_friendshipGraph_verts]; exact hnm
      calc
        ((friendshipGraph n).join (⊥ : SimpleGraph (Fin m))).localDistanceAntimagicChromaticNumber
          ≤ (friendshipGraph n).localDistanceAntimagicChromaticNumber + 1 :=
            joinwithempty1 hcard
        _ = ((2 * n + 1 : ℕ) : ℕ∞) + 1 := by
            rw [localDistanceAntimagicChromaticNumber_friendshipGraph]
        _ = ((2 * n + 2 : ℕ) : ℕ∞) := by push_cast; rfl
    · exact friendship_join_empty_le_of_lt hn hm (Nat.lt_of_not_ge hnm)
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro g hg
    let G := (friendshipGraph n).join (⊥ : SimpleGraph (Fin m))
    let w0 : ℕ := G.neighborSum g (.inr ⟨0, hm⟩)
    let R : Set ℕ := Set.range fun p : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦ G.neighborSum g (.inl p)
    have hnot : w0 ∉ R := by
      rintro ⟨p, hp⟩
      exact hg.neighborSum_ne (join_adj_inl_inr p ⟨0, hm⟩) hp
    have hR : R.ncard = 2 * n + 1 := ncard_range_friendship_join_eq n hg
    have hsub : insert w0 R ⊆ G.localDistanceWeightSet g := by
      rintro c (rfl | ⟨p, rfl⟩)
      · exact mem_localDistanceWeightSet_iff.mpr ⟨.inr ⟨0, hm⟩, rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨.inl p, rfl⟩
    have hfin : (G.localDistanceWeightSet g).Finite := by
      rw [localDistanceWeightSet_def]; exact Set.finite_range _
    have hins : (insert w0 R).ncard = 2 * n + 2 := by
      rw [Set.ncard_insert_of_notMem hnot (Set.finite_range _), hR]
    exact Nat.cast_le.mpr (hins.symm.trans_le (Set.ncard_le_ncard hsub hfin))

private lemma neighborSum_bistar_leaf_left_aux (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ)
    (i : Fin m) :
    (bistar m n).neighborSum f (.inr (.inl i)) = f (.inl false) := by
  rw [neighborSum_def, neighborFinset_bistar_leaf_left, Finset.sum_singleton]

private lemma neighborSum_bistar_leaf_right_aux (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ)
    (j : Fin n) :
    (bistar m n).neighborSum f (.inr (.inr j)) = f (.inl true) := by
  rw [neighborSum_def, neighborFinset_bistar_leaf_right, Finset.sum_singleton]

private lemma neighborSum_bistar_center_false_aux (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ) :
    (bistar m n).neighborSum f (.inl false) =
      f (.inl true) + ∑ i : Fin m, f (.inr (.inl i)) := by
  rw [neighborSum_def, neighborFinset_bistar_center_false, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective (Sum.inr_injective h))]

private lemma neighborSum_bistar_center_true_aux (m n : ℕ) (f : Bool ⊕ (Fin m ⊕ Fin n) → ℕ) :
    (bistar m n).neighborSum f (.inl true) =
      f (.inl false) + ∑ j : Fin n, f (.inr (.inr j)) := by
  rw [neighborSum_def, neighborFinset_bistar_center_true, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr_injective (Sum.inr_injective h))]

private lemma friendship_join_bistar_one_le :
    ((friendshipGraph 1).join (bistar 1 1)).localDistanceAntimagicChromaticNumber ≤ 7 := by
  let G := (friendshipGraph 1).join (bistar 1 1)
  let h : (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ⊕ (Bool ⊕ (Fin 1 ⊕ Fin 1)) → ℕ := fun
    | .inl (.inl _) => 1
    | .inl (.inr ⟨_, b⟩) => b.val + 2
    | .inr (.inl false) => 7
    | .inr (.inl true) => 5
    | .inr (.inr (.inl _)) => 4
    | .inr (.inr (.inr _)) => 6
  have hcard : Fintype.card ((Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ⊕ (Bool ⊕ (Fin 1 ⊕ Fin 1))) = 7 := by
    rw [Fintype.card_sum, card_friendshipGraph_verts, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_bool, Fintype.card_fin]
  have hbnd : ∀ z, 1 ≤ h z ∧
      h z ≤ Fintype.card ((Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ⊕ (Bool ⊕ (Fin 1 ⊕ Fin 1))) := fun z ↦ by
    rw [hcard]
    rcases z with (_ | ⟨_, b⟩) | ((_ | _) | (_ | _)) <;>
      dsimp [h] <;> (try have := b.isLt) <;> omega
  have hinj : Function.Injective h := by
    rintro ((u₁ | ⟨i₁, b₁⟩) | (a₁ | (l₁ | r₁))) ((u₂ | ⟨i₂, b₂⟩) | (a₂ | (l₂ | r₂))) heq <;>
      first
      | exact congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim u₁ u₂))
      | (obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
         have hb1 := b₁.isLt; have hb2 := b₂.isLt; dsimp [h] at heq
         obtain rfl : b₁ = b₂ := Fin.ext (by omega); rfl)
      | (cases a₁ <;> cases a₂ <;> simp_all [h])
      | exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inl (Subsingleton.elim l₁ l₂)))
      | exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inr (Subsingleton.elim r₁ r₂)))
      | (try cases a₁) <;> (try cases a₂) <;>
          (try have hb1 := b₁.isLt) <;> (try have hb2 := b₂.isLt) <;> dsimp [h] at heq <;> omega
  have hs : ∑ p : Σ _ : Fin 1, Fin 2, h (.inl (.inr p)) = 5 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two]; rfl
  have hsF : ∑ x : Fin 1 ⊕ Σ _ : Fin 1, Fin 2, h (.inl x) = 6 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    change h (.inl (.inl 0)) + ∑ p, h (.inl (.inr p)) = 6
    rw [hs]
  have hsB : ∑ y : Bool ⊕ (Fin 1 ⊕ Fin 1), h (.inr y) = 22 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  have hw_inl_c : ∀ u : Fin 1, G.neighborSum h (.inl (.inl u)) = 27 := fun u ↦ by
    rw [neighborSum_join_inl]
    change (friendshipGraph 1).neighborSum (h ∘ Sum.inl) (.inl u) + ∑ y, h (.inr y) = 27
    rw [neighborSum_friendshipGraph_inl, hsB]
    change (∑ p : Σ _ : Fin 1, Fin 2, h (.inl (.inr p))) + 22 = 27
    rw [hs]
  have hw_inl_p : ∀ (i : Fin 1) (b : Fin 2),
      G.neighborSum h (.inl (.inr ⟨i, b⟩)) = 26 - b.val := fun i b ↦ by
    rw [neighborSum_join_inl]
    change (friendshipGraph 1).neighborSum (h ∘ Sum.inl) (.inr ⟨i, b⟩) + ∑ y, h (.inr y) =
      26 - b.val
    rw [neighborSum_friendshipGraph_inr, hsB]
    fin_cases b <;> rfl
  have hw_inr_cf : G.neighborSum h (.inr (.inl false)) = 15 := by
    rw [neighborSum_join_inr]
    change (bistar 1 1).neighborSum (h ∘ Sum.inr) (.inl false) + ∑ x, h (.inl x) = 15
    rw [neighborSum_bistar_center_false_aux, hsF, Fin.sum_univ_one]; rfl
  have hw_inr_ct : G.neighborSum h (.inr (.inl true)) = 19 := by
    rw [neighborSum_join_inr]
    change (bistar 1 1).neighborSum (h ∘ Sum.inr) (.inl true) + ∑ x, h (.inl x) = 19
    rw [neighborSum_bistar_center_true_aux, hsF, Fin.sum_univ_one]; rfl
  have hw_inr_ll : ∀ i : Fin 1, G.neighborSum h (.inr (.inr (.inl i))) = 13 := fun i ↦ by
    rw [neighborSum_join_inr]
    change (bistar 1 1).neighborSum (h ∘ Sum.inr) (.inr (.inl i)) + ∑ x, h (.inl x) = 13
    rw [neighborSum_bistar_leaf_left_aux, hsF]; rfl
  have hw_inr_lr : ∀ j : Fin 1, G.neighborSum h (.inr (.inr (.inr j))) = 11 := fun j ↦ by
    rw [neighborSum_join_inr]
    change (bistar 1 1).neighborSum (h ∘ Sum.inr) (.inr (.inr j)) + ∑ x, h (.inl x) = 11
    rw [neighborSum_bistar_leaf_right_aux, hsF]; rfl
  have hproper : G.IsProperNeighborSum h := by
    have hF_ge : ∀ x : Fin 1 ⊕ Σ _ : Fin 1, Fin 2, 25 ≤ G.neighborSum h (.inl x) := by
      rintro (u | ⟨i, b⟩)
      · rw [Subsingleton.elim u 0, hw_inl_c]; omega
      · rw [hw_inl_p]; have := b.isLt; omega
    have hB_le : ∀ y : Bool ⊕ (Fin 1 ⊕ Fin 1), G.neighborSum h (.inr y) ≤ 19 := by
      rintro ((_ | _) | (l | r))
      · rw [hw_inr_cf]; omega
      · rw [hw_inr_ct]
      · rw [hw_inr_ll]; omega
      · rw [hw_inr_lr]; omega
    rintro (x₁ | y₁) (x₂ | y₂) hadj heq
    · rcases x₁ with u₁ | ⟨i₁, b₁⟩ <;> rcases x₂ with u₂ | ⟨i₂, b₂⟩
      · exact (friendshipGraph_adj_inl.mp (join_adj_inl.mp hadj)).elim
      · rw [Subsingleton.elim u₁ 0, hw_inl_c, hw_inl_p] at heq; omega
      · rw [Subsingleton.elim u₂ 0, hw_inl_c, hw_inl_p] at heq; omega
      · obtain ⟨hne, _⟩ := friendshipGraph_adj_inr.mp (join_adj_inl.mp hadj)
        rw [Subsingleton.elim i₁ i₂] at hne
        rw [hw_inl_p, hw_inl_p] at heq
        exact hne (by congr 1; exact Fin.ext (by have := b₁.isLt; have := b₂.isLt; omega))
    · have := hF_ge x₁; have := hB_le y₂; omega
    · have := hF_ge x₂; have := hB_le y₁; omega
    · rcases y₁ with (a₁ | (l₁ | r₁)) <;> rcases y₂ with (a₂ | (l₂ | r₂)) <;>
        first
        | exact ((bistar_adj_inr _ _ _ _).mp (join_adj_inr.mp hadj)).elim
        | ((try cases a₁) <;> (try cases a₂) <;>
            simp only [hw_inr_cf, hw_inr_ct, hw_inr_ll, hw_inr_lr] at heq <;>
            (try omega) <;>
            exact absurd ((bistar_adj_inl _ _ _ _).mp (join_adj_inr.mp hadj)) (by decide))
  have hh : G.IsLocalDistanceAntimagicLabeling h :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
  have hw_sub : G.localDistanceWeightSet h ⊆ ({11, 13, 15, 19, 25, 26, 27} : Finset ℕ) := by
    intro c hc
    obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
    rcases z with (u | ⟨_, b⟩) | ((_ | _) | (i | j))
    · rw [Subsingleton.elim u 0, hw_inl_c]; simp
    · rw [hw_inl_p]; fin_cases b <;> simp
    · rw [hw_inr_cf]; simp
    · rw [hw_inr_ct]; simp
    · rw [hw_inr_ll]; simp
    · rw [hw_inr_lr]; simp
  have hnc : (G.localDistanceWeightSet h).ncard ≤ 7 :=
    (Set.ncard_le_ncard hw_sub (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset]; decide)
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hh).trans (Nat.cast_le.mpr hnc)

private lemma friendship_join_bistar_two_le {n : ℕ} (hn : 2 ≤ n) :
    ((friendshipGraph n).join (bistar n n)).localDistanceAntimagicChromaticNumber ≤
      ((2 * n + 5 : ℕ) : ℕ∞) := by
  let G := (friendshipGraph n).join (bistar n n)
  let h : (Fin 1 ⊕ Σ _ : Fin n, Fin 2) ⊕ (Bool ⊕ (Fin n ⊕ Fin n)) → ℕ := fun
    | .inl (.inl _) => 1
    | .inl (.inr ⟨i, b⟩) => 2 * i.val + b.val + 2
    | .inr (.inl false) => 4 * n + 2
    | .inr (.inl true) => 4 * n + 3
    | .inr (.inr (.inl i)) => 2 * n + 2 + i.val
    | .inr (.inr (.inr j)) => 3 * n + 2 + j.val
  have hcard : Fintype.card ((Fin 1 ⊕ Σ _ : Fin n, Fin 2) ⊕ (Bool ⊕ (Fin n ⊕ Fin n))) =
      4 * n + 3 := by
    rw [Fintype.card_sum, card_friendshipGraph_verts, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_bool, Fintype.card_fin]
    omega
  have hbnd : ∀ z, 1 ≤ h z ∧
      h z ≤ Fintype.card ((Fin 1 ⊕ Σ _ : Fin n, Fin 2) ⊕ (Bool ⊕ (Fin n ⊕ Fin n))) := fun z ↦ by
    rw [hcard]
    rcases z with (_ | ⟨i, b⟩) | ((_ | _) | (i | j))
    · dsimp [h]; omega
    · have := i.isLt; have := b.isLt; dsimp [h]; omega
    · dsimp [h]; omega
    · dsimp [h]; omega
    · have := i.isLt; dsimp [h]; omega
    · have := j.isLt; dsimp [h]; omega
  have hinj : Function.Injective h := by
    rintro ((u₁ | ⟨i₁, b₁⟩) | (a₁ | (l₁ | r₁))) ((u₂ | ⟨i₂, b₂⟩) | (a₂ | (l₂ | r₂))) heq <;>
      first
      | exact congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim u₁ u₂))
      | (have hb1 := b₁.isLt; have hb2 := b₂.isLt; dsimp [h] at heq
         obtain ⟨rfl, rfl⟩ : i₁ = i₂ ∧ b₁ = b₂ := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
         rfl)
      | (cases a₁ <;> cases a₂ <;> simp_all [h])
      | exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inl
          (Fin.ext (by dsimp [h] at heq; omega))))
      | exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inr
          (Fin.ext (by dsimp [h] at heq; omega))))
      | (try cases a₁) <;> (try cases a₂) <;>
          (try have hi1 := i₁.isLt) <;> (try have hi2 := i₂.isLt) <;>
          (try have hb1 := b₁.isLt) <;> (try have hb2 := b₂.isLt) <;>
          (try have hl1 := l₁.isLt) <;> (try have hl2 := l₂.isLt) <;>
          (try have hr1 := r₁.isLt) <;> (try have hr2 := r₂.isLt) <;>
          dsimp [h] at heq <;> omega
  let sF : ℕ := ∑ x : Fin 1 ⊕ Σ _ : Fin n, Fin 2, h (.inl x)
  let sB : ℕ := ∑ y : Bool ⊕ (Fin n ⊕ Fin n), h (.inr y)
  have hsF : sF = (2 * n + 1) * (n + 1) := by
    have hsum : sF = ∑ k ∈ Finset.Icc 1 (2 * n + 1), k := by
      refine Finset.sum_bij (fun x _ ↦ h (.inl x))
        (fun x _ ↦ Finset.mem_Icc.mpr ?_)
        (fun x₁ _ x₂ _ heq ↦ Sum.inl.inj (hinj heq))
        (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
      · rcases x with _ | ⟨i, b⟩
        · dsimp [h]; omega
        · have := i.isLt; have := b.isLt; dsimp [h]; omega
      · obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
        by_cases hc_eq : c = 1
        · exact ⟨.inl 0, Finset.mem_univ _, hc_eq.symm⟩
        · let i : Fin n := ⟨(c - 2) / 2, by omega⟩
          let b : Fin 2 := ⟨(c - 2) % 2, Nat.mod_lt _ (by omega)⟩
          refine ⟨.inr ⟨i, b⟩, Finset.mem_univ _, ?_⟩
          dsimp [h, i, b]; omega
    have h2 := two_mul_sum_Icc_one_aux (2 * n + 1)
    rw [← hsum] at h2
    nlinarith
  have hsB : sB = (n + 1) * (6 * n + 5) := by
    have hsum : sB = ∑ k ∈ Finset.Icc ((2 * n + 1) + 1) ((2 * n + 1) + (2 * n + 2)), k := by
      refine Finset.sum_bij (fun y _ ↦ h (.inr y))
        (fun y _ ↦ Finset.mem_Icc.mpr ?_)
        (fun y₁ _ y₂ _ heq ↦ Sum.inr.inj (hinj heq))
        (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
      · rcases y with (_ | _) | (i | j)
        · dsimp [h]; omega
        · dsimp [h]; omega
        · have := i.isLt; dsimp [h]; omega
        · have := j.isLt; dsimp [h]; omega
      · obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
        by_cases hc_a : c = 4 * n + 2
        · exact ⟨.inl false, Finset.mem_univ _, hc_a.symm⟩
        · by_cases hc_b : c = 4 * n + 3
          · exact ⟨.inl true, Finset.mem_univ _, hc_b.symm⟩
          · by_cases hc_l : c ≤ 3 * n + 1
            · exact ⟨.inr (.inl ⟨c - (2 * n + 2), by omega⟩), Finset.mem_univ _,
                by dsimp [h]; omega⟩
            · exact ⟨.inr (.inr ⟨c - (3 * n + 2), by omega⟩), Finset.mem_univ _,
                by dsimp [h]; omega⟩
    have h2 := two_mul_sum_Icc_shift_aux (2 * n + 1) (2 * n + 2)
    rw [← hsum] at h2
    nlinarith
  have hs_left : 2 * ∑ i : Fin n, h (.inr (.inr (.inl i))) = 5 * n ^ 2 + 3 * n := by
    have hsum : ∑ i : Fin n, h (.inr (.inr (.inl i))) =
        ∑ k ∈ Finset.Icc ((2 * n + 1) + 1) ((2 * n + 1) + n), k := by
      refine Finset.sum_bij (fun i _ ↦ h (.inr (.inr (.inl i))))
        (fun i _ ↦ Finset.mem_Icc.mpr (by have := i.isLt; dsimp [h]; omega))
        (fun i₁ _ i₂ _ heq ↦ Fin.ext (by dsimp [h] at heq; omega))
        (fun c hc ↦ ⟨⟨c - (2 * n + 2), by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hc; omega⟩,
          Finset.mem_univ _, by dsimp [h]; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hc; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, two_mul_sum_Icc_shift_aux (2 * n + 1) n]
    ring
  have hs_right : 2 * ∑ j : Fin n, h (.inr (.inr (.inr j))) = 7 * n ^ 2 + 3 * n := by
    have hsum : ∑ j : Fin n, h (.inr (.inr (.inr j))) =
        ∑ k ∈ Finset.Icc ((3 * n + 1) + 1) ((3 * n + 1) + n), k := by
      refine Finset.sum_bij (fun j _ ↦ h (.inr (.inr (.inr j))))
        (fun j _ ↦ Finset.mem_Icc.mpr (by have := j.isLt; dsimp [h]; omega))
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (by dsimp [h] at heq; omega))
        (fun c hc ↦ ⟨⟨c - (3 * n + 2), by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hc; omega⟩,
          Finset.mem_univ _, by dsimp [h]; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hc; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, two_mul_sum_Icc_shift_aux (3 * n + 1) n]
    ring
  have hw_inl_c : ∀ u : Fin 1, G.neighborSum h (.inl (.inl u)) + 1 = sF + sB := fun u ↦ by
    rw [neighborSum_join_inl]
    have hF : (friendshipGraph n).neighborSum (h ∘ Sum.inl) (.inl u) + 1 = sF := by
      rw [neighborSum_friendshipGraph_inl]
      have hsplit := Fintype.sum_sum_type (fun x : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦ h (.inl x))
      rw [Fin.sum_univ_one] at hsplit
      change (∑ p : Σ _ : Fin n, Fin 2, h (.inl (.inr p))) + h (.inl (.inl 0)) = sF
      omega
    change ((friendshipGraph n).neighborSum (h ∘ Sum.inl) (.inl u) + sB) + 1 = sF + sB
    omega
  have hw_inl_p : ∀ (i : Fin n) (b : Fin 2),
      G.neighborSum h (.inl (.inr ⟨i, b⟩)) = 1 + h (.inl (.inr ⟨i, 1 - b⟩)) + sB := fun i b ↦ by
    rw [neighborSum_join_inl]
    change (friendshipGraph n).neighborSum (h ∘ Sum.inl) (.inr ⟨i, b⟩) + sB = _
    rw [neighborSum_friendshipGraph_inr]
    rfl
  have hw_inr_ll : ∀ i : Fin n, G.neighborSum h (.inr (.inr (.inl i))) = 4 * n + 2 + sF :=
    fun i ↦ by
      rw [neighborSum_join_inr]
      change (bistar n n).neighborSum (h ∘ Sum.inr) (.inr (.inl i)) + sF = _
      rw [neighborSum_bistar_leaf_left_aux]
      rfl
  have hw_inr_lr : ∀ j : Fin n, G.neighborSum h (.inr (.inr (.inr j))) = 4 * n + 3 + sF :=
    fun j ↦ by
      rw [neighborSum_join_inr]
      change (bistar n n).neighborSum (h ∘ Sum.inr) (.inr (.inr j)) + sF = _
      rw [neighborSum_bistar_leaf_right_aux]
      rfl
  have hw_inr_cf : G.neighborSum h (.inr (.inl false)) =
      4 * n + 3 + (∑ i : Fin n, h (.inr (.inr (.inl i)))) + sF := by
    rw [neighborSum_join_inr]
    change (bistar n n).neighborSum (h ∘ Sum.inr) (.inl false) + sF = _
    rw [neighborSum_bistar_center_false_aux]
    dsimp [h]
  have hw_inr_ct : G.neighborSum h (.inr (.inl true)) =
      4 * n + 2 + (∑ j : Fin n, h (.inr (.inr (.inr j)))) + sF := by
    rw [neighborSum_join_inr]
    change (bistar n n).neighborSum (h ∘ Sum.inr) (.inl true) + sF = _
    rw [neighborSum_bistar_center_true_aux]
    dsimp [h]
  have hll_lt_lr : ∀ i j : Fin n,
      G.neighborSum h (.inr (.inr (.inl i))) < G.neighborSum h (.inr (.inr (.inr j))) :=
    fun i j ↦ by rw [hw_inr_ll, hw_inr_lr]; omega
  have hlr_lt_cf : ∀ j : Fin n,
      G.neighborSum h (.inr (.inr (.inr j))) < G.neighborSum h (.inr (.inl false)) := fun j ↦ by
    rw [hw_inr_lr, hw_inr_cf]
    have hge : 1 ≤ ∑ i : Fin n, h (.inr (.inr (.inl i))) := by nlinarith
    omega
  have hcf_lt_ct :
      G.neighborSum h (.inr (.inl false)) < G.neighborSum h (.inr (.inl true)) := by
    rw [hw_inr_cf, hw_inr_ct]
    nlinarith
  have hct_lt_p : ∀ (i : Fin n) (b : Fin 2),
      G.neighborSum h (.inr (.inl true)) < G.neighborSum h (.inl (.inr ⟨i, b⟩)) := fun i b ↦ by
    rw [hw_inr_ct, hw_inl_p]
    have hge : 1 ≤ h (.inl (.inr ⟨i, 1 - b⟩)) := by dsimp [h]; omega
    nlinarith
  have hp_lt_c : ∀ (u : Fin 1) (i : Fin n) (b : Fin 2),
      G.neighborSum h (.inl (.inr ⟨i, b⟩)) < G.neighborSum h (.inl (.inl u)) := fun u i b ↦ by
    have hc := hw_inl_c u
    rw [hw_inl_p]
    have hi := i.isLt
    have hb : (1 - b).val ≤ 1 := Nat.le_of_lt_succ (1 - b).isLt
    have hle : h (.inl (.inr ⟨i, 1 - b⟩)) ≤ 2 * n + 1 := by dsimp [h]; omega
    nlinarith
  have hB_lt_F : ∀ (y : Bool ⊕ (Fin n ⊕ Fin n)) (x : Fin 1 ⊕ Σ _ : Fin n, Fin 2),
      G.neighborSum h (.inr y) < G.neighborSum h (.inl x) := fun y x ↦ by
    have hle_ct : G.neighborSum h (.inr y) ≤ G.neighborSum h (.inr (.inl true)) := by
      rcases y with (_ | _) | (i | j)
      · exact hcf_lt_ct.le
      · exact le_rfl
      · exact ((hll_lt_lr i ⟨0, by omega⟩).trans
          ((hlr_lt_cf ⟨0, by omega⟩).trans hcf_lt_ct)).le
      · exact ((hlr_lt_cf j).trans hcf_lt_ct).le
    rcases x with u | ⟨i, b⟩
    · exact hle_ct.trans_lt ((hct_lt_p ⟨0, by omega⟩ 0).trans (hp_lt_c u ⟨0, by omega⟩ 0))
    · exact hle_ct.trans_lt (hct_lt_p i b)
  have hproper : G.IsProperNeighborSum h := by
    rintro (x₁ | y₁) (x₂ | y₂) hadj heq
    · rcases x₁ with u₁ | ⟨i₁, b₁⟩ <;> rcases x₂ with u₂ | ⟨i₂, b₂⟩
      · exact (friendshipGraph_adj_inl.mp (join_adj_inl.mp hadj)).elim
      · exact (hp_lt_c u₁ i₂ b₂).ne' heq
      · exact (hp_lt_c u₂ i₁ b₁).ne heq
      · obtain ⟨hne, hfst⟩ := friendshipGraph_adj_inr.mp (join_adj_inl.mp hadj)
        have hi : i₁ = i₂ := hfst
        subst hi
        have hbne : b₁ ≠ b₂ := fun hb ↦ hne (by subst hb; rfl)
        rw [hw_inl_p, hw_inl_p] at heq
        have h1b : h (.inl (.inr ⟨i₁, 1 - b₁⟩)) = h (.inl (.inr ⟨i₁, 1 - b₂⟩)) := by omega
        have hbeq : (1 - b₁ : Fin 2) = 1 - b₂ :=
          eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inl.inj (hinj h1b)))).2
        fin_cases b₁ <;> fin_cases b₂ <;> simp_all
    · exact (hB_lt_F y₂ x₁).ne' heq
    · exact (hB_lt_F y₁ x₂).ne heq
    · rcases y₁ with (a₁ | (l₁ | r₁)) <;> rcases y₂ with (a₂ | (l₂ | r₂))
      · have hne : a₁ ≠ a₂ := (bistar_adj_inl _ _ _ _).mp (join_adj_inr.mp hadj)
        cases a₁ <;> cases a₂ <;> first | exact absurd rfl hne | exact hcf_lt_ct.ne heq |
          exact hcf_lt_ct.ne' heq
      · have ha : a₁ = false := (bistar_adj_inl_leafLeft _ _ _ _).mp (join_adj_inr.mp hadj)
        subst ha; exact ((hll_lt_lr l₂ ⟨0, by omega⟩).trans (hlr_lt_cf ⟨0, by omega⟩)).ne' heq
      · have ha : a₁ = true := (bistar_adj_inl_leafRight _ _ _ _).mp (join_adj_inr.mp hadj)
        subst ha; exact ((hlr_lt_cf r₂).trans hcf_lt_ct).ne' heq
      · have ha : a₂ = false := (bistar_adj_leafLeft_inl _ _ _ _).mp (join_adj_inr.mp hadj)
        subst ha; exact ((hll_lt_lr l₁ ⟨0, by omega⟩).trans (hlr_lt_cf ⟨0, by omega⟩)).ne heq
      · exact ((bistar_adj_inr _ _ _ _).mp (join_adj_inr.mp hadj)).elim
      · exact ((bistar_adj_inr _ _ _ _).mp (join_adj_inr.mp hadj)).elim
      · have ha : a₂ = true := (bistar_adj_leafRight_inl _ _ _ _).mp (join_adj_inr.mp hadj)
        subst ha; exact ((hlr_lt_cf r₁).trans hcf_lt_ct).ne heq
      · exact ((bistar_adj_inr _ _ _ _).mp (join_adj_inr.mp hadj)).elim
      · exact ((bistar_adj_inr _ _ _ _).mp (join_adj_inr.mp hadj)).elim
  have hh : G.IsLocalDistanceAntimagicLabeling h :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_injective_aux hbnd hinj, hproper⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let Bset : Set ℕ := {G.neighborSum h (.inr (.inr (.inl i₀))),
    G.neighborSum h (.inr (.inr (.inr i₀))),
    G.neighborSum h (.inr (.inl false)),
    G.neighborSum h (.inr (.inl true))}
  let Fset : Set ℕ := Set.range fun x : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦ G.neighborSum h (.inl x)
  have hw_sub : G.localDistanceWeightSet h ⊆ Bset ∪ Fset := by
    intro c hc
    obtain ⟨z, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
    rcases z with x | y
    · exact Set.mem_union_right _ ⟨x, rfl⟩
    · refine Set.mem_union_left _ ?_
      rcases y with (_ | _) | (i | j)
      · simp [Bset]
      · simp [Bset]
      · rw [hw_inr_ll i, ← hw_inr_ll i₀]; simp [Bset]
      · rw [hw_inr_lr j, ← hw_inr_lr i₀]; simp [Bset]
  have hB_nc : Bset.ncard ≤ 4 :=
    (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))))
  have hF_nc : Fset.ncard ≤ 2 * n + 1 := by
    rw [show Fset = (fun x ↦ G.neighborSum h (.inl x)) '' Set.univ by
      simp [Fset, Set.image_univ]]
    exact (Set.ncard_image_le (Set.toFinite _)).trans
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_friendshipGraph_verts])
  have hfin : (Bset ∪ Fset).Finite :=
    Set.Finite.union (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
      (Set.finite_singleton _)))) (Set.finite_range _)
  have hnc : (G.localDistanceWeightSet h).ncard ≤ 2 * n + 5 :=
    (Set.ncard_le_ncard hw_sub hfin).trans ((Set.ncard_union_le Bset Fset).trans (by omega))
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hh).trans (Nat.cast_le.mpr hnc)

/-- **Join of a friendship graph with a symmetric bistar** (`work1.tex:209-216`): for every
positive integer `n`,
`((friendshipGraph n).join (bistar n n)).localDistanceAntimagicChromaticNumber = 2 * n + 5`. -/
theorem friendship_join_bistar {n : ℕ} (hn : 1 ≤ n) :
    ((friendshipGraph n).join (bistar n n)).localDistanceAntimagicChromaticNumber =
      ((2 * n + 5 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · by_cases hn1 : n = 1
    · subst hn1; exact friendship_join_bistar_one_le
    · exact friendship_join_bistar_two_le (by omega)
  · rw [le_localDistanceAntimagicChromaticNumber_iff]
    intro g hg
    let G := (friendshipGraph n).join (bistar n n)
    let w := G.neighborSum g
    let i₀ : Fin n := ⟨0, hn⟩
    let a₁ : ℕ := w (.inr (.inr (.inl i₀)))
    let a₂ : ℕ := w (.inr (.inr (.inr i₀)))
    let b₁ : ℕ := w (.inr (.inl false))
    let b₂ : ℕ := w (.inr (.inl true))
    let sF : ℕ := ∑ x : Fin 1 ⊕ Σ _ : Fin n, Fin 2, g (.inl x)
    have ha₁_eq : a₁ = g (.inr (.inl false)) + sF := by
      dsimp [a₁, w, G]
      rw [neighborSum_join_inr, neighborSum_bistar_leaf_left_aux]
      rfl
    have ha₂_eq : a₂ = g (.inr (.inl true)) + sF := by
      dsimp [a₂, w, G]
      rw [neighborSum_join_inr, neighborSum_bistar_leaf_right_aux]
      rfl
    have hb₁_eq : b₁ = g (.inr (.inl true)) + (∑ i : Fin n, g (.inr (.inr (.inl i)))) + sF := by
      dsimp [b₁, w, G]
      rw [neighborSum_join_inr, neighborSum_bistar_center_false_aux]
      change g (.inr (.inl true)) + (∑ i : Fin n, g (.inr (.inr (.inl i)))) + sF = _
      rfl
    have hb₂_eq : b₂ = g (.inr (.inl false)) + (∑ j : Fin n, g (.inr (.inr (.inr j)))) + sF := by
      dsimp [b₂, w, G]
      rw [neighborSum_join_inr, neighborSum_bistar_center_true_aux]
      change g (.inr (.inl false)) + (∑ j : Fin n, g (.inr (.inr (.inr j)))) + sF = _
      rfl
    have ha12 : a₁ ≠ a₂ := fun heq ↦ by
      rw [ha₁_eq, ha₂_eq] at heq
      exact Bool.false_ne_true
        (Sum.inl.inj (Sum.inr.inj (hg.injective (Nat.add_right_cancel heq))))
    have ha1b1 : a₁ ≠ b₁ :=
      hg.neighborSum_ne (join_adj_inr.mpr ((bistar_adj_leafLeft_inl _ _ _ _).mpr rfl))
    have ha2b2 : a₂ ≠ b₂ :=
      hg.neighborSum_ne (join_adj_inr.mpr ((bistar_adj_leafRight_inl _ _ _ _).mpr rfl))
    have hb12 : b₁ ≠ b₂ :=
      hg.neighborSum_ne (join_adj_inr.mpr ((bistar_adj_inl _ _ _ _).mpr Bool.false_ne_true))
    have ha1b2 : a₁ ≠ b₂ := by
      have hj : 1 ≤ g (.inr (.inr (.inr i₀))) := hg.one_le _
      have hle : g (.inr (.inr (.inr i₀))) ≤ ∑ j : Fin n, g (.inr (.inr (.inr j))) :=
        Finset.single_le_sum (f := fun j : Fin n ↦ g (.inr (.inr (.inr j))))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    have ha2b1 : a₂ ≠ b₁ := by
      have hi : 1 ≤ g (.inr (.inr (.inl i₀))) := hg.one_le _
      have hle : g (.inr (.inr (.inl i₀))) ≤ ∑ i : Fin n, g (.inr (.inr (.inl i))) :=
        Finset.single_le_sum (f := fun i : Fin n ↦ g (.inr (.inr (.inl i))))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    let Bset : Set ℕ := {a₁, a₂, b₁, b₂}
    let Fset : Set ℕ := Set.range fun x : Fin 1 ⊕ Σ _ : Fin n, Fin 2 ↦ w (.inl x)
    have hB_card : Bset.ncard = 4 := by
      dsimp [Bset]
      rw [Set.ncard_insert_of_notMem (by simp [ha12, ha1b1, ha1b2]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [ha2b2, ha2b1]) (Set.toFinite _),
        Set.ncard_pair hb12]
    have hF_card : Fset.ncard = 2 * n + 1 := ncard_range_friendship_join_eq n hg
    have hdisj : Disjoint Bset Fset := by
      rw [Set.disjoint_left]
      rintro c hcB ⟨x, hx⟩
      dsimp only at hx
      rcases hcB with rfl | rfl | rfl | rfl <;>
        exact hg.neighborSum_ne (join_adj_inr_inl _ x) hx.symm
    have hfinB : Bset.Finite :=
      Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
    have hfinF : Fset.Finite := Set.finite_range _
    have hunion : (Bset ∪ Fset).ncard = 2 * n + 5 := by
      rw [Set.ncard_union_eq hdisj hfinB hfinF, hB_card, hF_card]
      omega
    have hsub : Bset ∪ Fset ⊆ G.localDistanceWeightSet g := by
      rintro c ((rfl | rfl | rfl | rfl) | ⟨x, rfl⟩)
      · exact mem_localDistanceWeightSet_iff.mpr ⟨.inr (.inr (.inl i₀)), rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨.inr (.inr (.inr i₀)), rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨.inr (.inl false), rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨.inr (.inl true), rfl⟩
      · exact mem_localDistanceWeightSet_iff.mpr ⟨.inl x, rfl⟩
    have hfin : (G.localDistanceWeightSet g).Finite := by
      rw [localDistanceWeightSet_def]; exact Set.finite_range _
    exact Nat.cast_le.mpr (hunion.symm.trans_le (Set.ncard_le_ncard hsub hfin))

end Papers.arxiv_2410_19674
