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

public import Papers.arxiv_2405_09635.BottleneckChains
public import Papers.arxiv_2405_09635.TreeDecomposition
public import Papers.arxiv_2405_09635.Blowup

/-!
# Auxiliary Supersaturation via $(k, a)$-Marked Chains (Lemma 2.10)

This module formalizes Lemma 2.10 and the Lemma 2.8 / 2.10
counterexample from Subsection 2.1 of `arXiv:2405.09635v2` (*On the number of $P$-free set
systems for tree posets $P$* by József Balogh, Ramon I. Garcia, and Michael C. Wigal), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.exists_embedding_of_markedChains`: Lemma 2.10, embedding a finite graded
  tree poset $P$ of height $k$ into $\mathcal{F}$ so that each chain of a graded chain cover maps to
  the markers of some
  $(k, a)$-marked chain in $\mathcal{L}$ (generalizing the source statement by dropping the
  redundant hypotheses $1 \le K$, $K \le n$, and $|P| < K^{-k} n^a / c$).
* `Papers.arxiv_2405_09635.fig2DisjointCover`,
  `Papers.arxiv_2405_09635.fig2DisjointCover_counterexample`: counterexample on
  `Fig2PathPoset` (`Order.NPoset`) demonstrating that the verbatim statement of Lemma 2.8 permits
  $C_2 \setminus I_2 = \emptyset$, whereas the proof of Lemma 2.10 requires
  $|C_\ell \setminus I| > 0$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{lem:AuxSupersat1}` (lines 307–379): `exists_embedding_of_markedChains`.

## Formalization notes

* In Lemma 2.8 / Lemma 2.10 (`\label{lem:AuxSupersat1}`, lines
  243–250 and 323), `fig2DisjointCover` on `Fig2PathPoset` (`Order.NPoset`) satisfies conditions
  (i)–(iii) verbatim with $C_2 \setminus I_2 = \emptyset$ (`fig2DisjointCover_counterexample`).
  The repaired predicate `IsGradedChainCover` adds `(C j \ chainIncrement C j).Nonempty`.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset SimpleGraph

/-! ### Order-isomorphism helpers, unique Hasse bridge, and inductive step -/

private def finOrderIsoCast {m n : ℕ} (h : m = n) : Fin m ≃o Fin n where
  toEquiv := finCongr h
  map_rel_iff' := Iff.rfl

private lemma exists_orderIso_fin_of_isChain {P : Type*} [PartialOrder P] [Finite P] {C : Set P}
    (hC : IsChain (· ≤ ·) C) : Nonempty (Fin C.ncard ≃o C) := by
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard C
  let e' : Fin C.ncard ≃ C := (finCongr (Nat.card_coe_set_eq C).symm).trans e
  refine ⟨{ toEquiv := e', map_rel_iff' := fun {i j} ↦ ⟨fun hij ↦ he.le_of_le hij, fun hij ↦ ?_⟩ }⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases hC (e' i).2 (e' j).2 (fun hval ↦ hlt.ne (e'.injective (Subtype.ext hval))) with hle | hle
    · exact hle
    · exact absurd (show j ≤ i from he.le_of_le hle) hlt.not_ge

private lemma covBy_succ_of_isMaxChain {P : Type*} [PartialOrder P] {C : Set P}
    (hC : IsMaxChain (· ≤ ·) C) {m : ℕ} (e : Fin m ≃o C) {r : ℕ} (hr : r + 1 < m) :
    (e ⟨r, by omega⟩).1 ⋖ (e ⟨r + 1, hr⟩).1 := by
  refine ⟨e.strictMono (show (⟨r, by omega⟩ : Fin m) < ⟨r + 1, hr⟩ by simp), fun z hz₁ hz₂ ↦ ?_⟩
  have hch : IsChain (· ≤ ·) (insert z C) := hC.1.insert fun y hy _ ↦ by
    let idx := e.symm ⟨y, hy⟩
    have hy_eq : (e idx).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    by_cases hle : idx.1 ≤ r
    · have h1 : (e idx).1 ≤ (e ⟨r, by omega⟩).1 :=
        e.monotone (show idx ≤ ⟨r, by omega⟩ from hle)
      exact Or.inr ((hy_eq ▸ h1).trans hz₁.le)
    · have h1 : (e ⟨r + 1, hr⟩).1 ≤ (e idx).1 :=
        e.monotone (show r + 1 ≤ idx.1 by omega)
      exact Or.inl (hz₂.le.trans (hy_eq ▸ h1))
  have hzC : z ∈ C := (hC.2 hch (Set.subset_insert z C)) ▸ Set.mem_insert z C
  let iz := e.symm ⟨z, hzC⟩
  have hz_eq : (e iz).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzC⟩)
  have h1 : r < iz.1 := e.lt_iff_lt.mp (show (e ⟨r, _⟩).1 < (e iz).1 by rwa [hz_eq])
  have h2 : iz.1 < r + 1 := e.lt_iff_lt.mp (show (e iz).1 < (e ⟨r + 1, hr⟩).1 by rwa [hz_eq])
  omega

private lemma eq_and_eq_of_isAcyclic_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {A B : Set V} (hdisj : Disjoint A B)
    (hA : (G.induce A).Preconnected) (hB : (G.induce B).Preconnected)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hadj₁ : G.Adj a₁ b₁) (hadj₂ : G.Adj a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  obtain ⟨⟨wA⟩, ⟨wB⟩⟩ := hA ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩, hB ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  obtain ⟨⟨pA, hpA⟩, ⟨pB, hpB⟩⟩ := wA.toPath, wB.toPath
  let inclA : G.induce A →g G := ⟨Subtype.val, fun h ↦ h⟩
  let inclB : G.induce B →g G := ⟨Subtype.val, fun h ↦ h⟩
  have hqA_path : (pA.map inclA).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hpA.support_nodup.map Subtype.val_injective
  have hqB_path : (pB.map inclB).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hpB.support_nodup.map Subtype.val_injective
  have hqA_supp : ∀ v ∈ (pA.map inclA).support, v ∈ A := fun v hv ↦ by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv; exact u.2
  have hqB_supp : ∀ v ∈ (pB.map inclB).support, v ∈ B := fun v hv ↦ by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv; exact u.2
  let path1 : G.Walk a₁ b₂ := SimpleGraph.Walk.cons hadj₁ (pB.map inclB)
  have hpath1 : path1.IsPath :=
    hqB_path.cons fun hmem ↦ Set.disjoint_left.mp hdisj ha₁ (hqB_supp a₁ hmem)
  let path2 : G.Walk a₁ b₂ := (pA.map inclA).concat hadj₂
  have hpath2 : path2.IsPath :=
    hqA_path.concat (fun hmem ↦ Set.disjoint_right.mp hdisj hb₂ (hqA_supp b₂ hmem)) hadj₂
  have heq_walk : path1 = path2 :=
    Subtype.mk.inj ((hG.subsingleton_path a₁ b₂).elim ⟨path1, hpath1⟩ ⟨path2, hpath2⟩)
  have ha_eq : a₁ = a₂ := by
    cases pA with
    | nil => rfl
    | @cons _ u _ _ _ =>
      have hsnd1 : path1.snd = b₁ := by simp [path1]
      have hsnd2 : path2.snd = u.1 := by simp [path2, SimpleGraph.Walk.concat, inclA]; rfl
      rw [heq_walk, hsnd2] at hsnd1
      exact False.elim (Set.disjoint_left.mp hdisj (hsnd1 ▸ u.2) hb₁)
  subst ha_eq; cases SimpleGraph.Walk.isPath_iff_nil.mp hpA
  refine ⟨rfl, ?_⟩
  cases pB with
  | nil => rfl
  | @cons _ _ _ _ _ =>
    have hlen_eq := congrArg SimpleGraph.Walk.length heq_walk
    simp [path1, path2, SimpleGraph.Walk.concat] at hlen_eq

private lemma isGradedChainCover_prefix {P : Type*} [PartialOrder P]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {C : Fin ℓ → Set P} (hC : IsGradedChainCover P C) :
    let P' := chainPrefixUnion C ⟨ℓ - 2, by omega⟩
    let C' : Fin (ℓ - 1) → Set P' := fun i ↦ {x : P' | x.1 ∈ C ⟨i.1, by omega⟩}
    IsGradedChainCover P' C' := by
  intro P' C'
  have hmem_P' : ∀ (i : Fin (ℓ - 1)) {y : P}, y ∈ C ⟨i.1, by omega⟩ → y ∈ P' := fun i {y} hy ↦ by
    have := i.2
    exact mem_chainPrefixUnion.mpr ⟨⟨i.1, by omega⟩, show i.1 ≤ ℓ - 2 by omega, hy⟩
  have hinc_iff : ∀ (j : Fin (ℓ - 1)) (x : P'),
      x ∈ chainIncrement C' j ↔ x.1 ∈ chainIncrement C ⟨j.1, by have := j.2; omega⟩ := by
    intro j x; have := j.2; simp only [mem_chainIncrement, C']
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi hxi ↦ h2 ⟨i.1, by omega⟩ hi hxi⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi hxi ↦ h2 ⟨i.1, by omega⟩ hi hxi⟩⟩
  refine { one_le_len := by omega, isMaxChain := fun i ↦ ?_, prefix_graded_height := fun j ↦ ?_,
           iUnion_eq_univ := ?_, increment_interval_extremal := fun j hj ↦ ?_,
           diff_subset_prev := fun j hj ↦ ?_ }
  · refine ⟨fun x hx y hy hne ↦ (hC.isMaxChain ⟨i.1, by omega⟩).1 hx hy
      (fun hval ↦ hne (Subtype.ext hval)), fun T hT hsub ↦ Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
    have himg_ch : IsChain (· ≤ ·) (Subtype.val '' T) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact hT ha hb fun hab ↦ hne (congrArg Subtype.val hab)
    have hxC : x.1 ∈ C ⟨i.1, by omega⟩ :=
      ((hC.isMaxChain ⟨i.1, by omega⟩).2 himg_ch
        (fun y hy ↦ ⟨⟨y, hmem_P' i hy⟩, hsub hy, rfl⟩)) ▸ ⟨x, hx, rfl⟩
    exact hxC
  · have := j.2; let j' : Fin ℓ := ⟨j.1, by omega⟩
    have e : chainPrefixUnion C' j ≃o chainPrefixUnion C j' :=
      { toFun := fun x ↦ ⟨x.1.1, let ⟨k, hk, hxk⟩ := mem_chainPrefixUnion.mp x.2
          mem_chainPrefixUnion.mpr ⟨⟨k.1, by have : k.1 ≤ j.1 := hk; omega⟩, hk, hxk⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, let ⟨k, hk, hyk⟩ := mem_chainPrefixUnion.mp y.2
          mem_chainPrefixUnion.mpr ⟨k, le_trans hk (show j.1 ≤ ℓ - 2 by omega), hyk⟩⟩,
          let ⟨k, hk, hyk⟩ := mem_chainPrefixUnion.mp y.2
          mem_chainPrefixUnion.mpr ⟨⟨k.1, by have : k.1 ≤ j.1 := hk; omega⟩, hk, hyk⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have hgj := hC.prefix_graded_height j'
    exact ⟨(OrderIso.isGradedPoset_iff e).mpr hgj.1,
      (OrderIso.posetHeight_eq e).trans (hgj.2.trans (hC.prefix_graded_height ⟨ℓ - 2, _⟩).2.symm)⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi, hxi⟩ := mem_chainPrefixUnion.mp x.2
    exact ⟨⟨i.1, by change i.1 ≤ ℓ - 2 at hi; omega⟩, hxi⟩
  · have := j.2; let j' : Fin ℓ := ⟨j.1, by omega⟩
    obtain ⟨⟨w, hw⟩, ⟨a₀, b₀, hIcc⟩, ⟨v, hv, hext⟩⟩ := hC.increment_interval_extremal j' hj
    have hwP' : w ∈ P' := hmem_P' j (mem_chainIncrement.mp hw).1
    have hab : a₀ ≤ b₀ := Set.nonempty_Icc.mp (hIcc ▸ ⟨w, hw⟩)
    have haP' : a₀ ∈ P' := hmem_P' j (mem_chainIncrement.mp (hIcc.symm ▸ ⟨le_rfl, hab⟩)).1
    have hbP' : b₀ ∈ P' := hmem_P' j (mem_chainIncrement.mp (hIcc.symm ▸ ⟨hab, le_rfl⟩)).1
    have hvP' : v ∈ P' := hmem_P' j (mem_chainIncrement.mp hv).1
    exact ⟨⟨⟨w, hwP'⟩, (hinc_iff j ⟨w, hwP'⟩).mpr hw⟩,
      ⟨⟨a₀, haP'⟩, ⟨b₀, hbP'⟩, by ext x; rw [hinc_iff j x, hIcc]; rfl⟩,
      ⟨⟨v, hvP'⟩, (hinc_iff j ⟨v, hvP'⟩).mpr hv,
        hext.imp (fun hmin _ hz ↦ hmin hz) (fun hmax _ hz ↦ hmax hz)⟩⟩
  · have := j.2; let j' : Fin ℓ := ⟨j.1, by omega⟩
    obtain ⟨⟨w, hwC, hwnot⟩, ⟨i, hi, hsub⟩⟩ := hC.diff_subset_prev j' hj
    exact ⟨⟨⟨w, hmem_P' j hwC⟩, hwC, fun h ↦ hwnot ((hinc_iff j _).mp h)⟩,
      ⟨i.1, by omega⟩, show i.1 < j.1 from hi,
      fun x hx ↦ hsub ⟨hx.1, fun h ↦ hx.2 ((hinc_iff j x).mpr h)⟩⟩

private lemma fin_upward_subset_eq {k : ℕ} {T : Finset (Fin k)}
    (hup : ∀ r r' : Fin k, r ∈ T → r ≤ r' → r' ∈ T) :
    ∀ r : Fin k, r ∈ T ↔ k - #T ≤ r.1 := fun r ↦ by
  refine ⟨fun hr ↦ ?_, fun hle ↦ ?_⟩
  · have hsub : Finset.Ici r ⊆ T := fun u hu ↦ hup r u hr (mem_Ici.mp hu)
    have hcard := (Fin.card_Ici r).symm ▸ Finset.card_le_card hsub
    omega
  · by_contra hr
    have hsub : T ⊆ Finset.Ioi r := fun u hu ↦
      mem_Ioi.mpr (lt_of_not_ge fun hle' ↦ hr (hup u r hu hle'))
    have hcard := (Finset.card_le_card hsub).trans (Fin.card_Ioi r).le
    omega

private lemma exists_covBy_bridge {P : Type*} [PartialOrder P] [Finite P]
    {A B : Set P} (hAB : ∀ x : P, x ∈ A ∨ x ∈ B) :
    ∀ {a b : P}, a < b → a ∈ A → b ∈ B → ∃ u ∈ A, ∃ v ∈ B, u ⋖ v ∧ a ≤ u ∧ v ≤ b := by
  suffices ∀ d : ℕ, ∀ {a b : P}, a < b → (Set.Icc a b).ncard ≤ d →
      a ∈ A → b ∈ B → ∃ u ∈ A, ∃ v ∈ B, u ⋖ v ∧ a ≤ u ∧ v ≤ b from
    fun {a b} hab ha hb ↦ this (Set.Icc a b).ncard hab le_rfl ha hb
  intro d; induction d with
  | zero => intro a b hab hd _ _; have := (Set.ncard_pos (Set.toFinite (Set.Icc a b))).mpr
              ⟨a, le_rfl, hab.le⟩; omega
  | succ d ih =>
    intro a b hab hd ha hb
    by_cases hcov : a ⋖ b
    · exact ⟨a, ha, b, hb, hcov, le_rfl, le_rfl⟩
    · rw [covBy_iff_lt_and_eq_or_eq] at hcov; push Not at hcov
      obtain ⟨z, haz, hzb, hza, hzb_ne⟩ := hcov hab
      have haz_lt : a < z := lt_of_le_of_ne haz hza.symm
      have hzb_lt : z < b := lt_of_le_of_ne hzb hzb_ne
      rcases hAB z with hzA | hzB
      · have hnc : (Set.Icc z b).ncard < (Set.Icc a b).ncard := Set.ncard_lt_ncard
          ⟨Set.Icc_subset_Icc_left haz, fun h ↦ haz_lt.not_ge (h ⟨le_rfl, hab.le⟩).1⟩
          (Set.toFinite _)
        obtain ⟨u, hu, v, hv, huv, hzu, hvb⟩ := ih hzb_lt (by omega) hzA hb
        exact ⟨u, hu, v, hv, huv, haz.trans hzu, hvb⟩
      · have hnc : (Set.Icc a z).ncard < (Set.Icc a b).ncard := Set.ncard_lt_ncard
          ⟨Set.Icc_subset_Icc_right hzb, fun h ↦ hzb_lt.not_ge (h ⟨hab.le, le_rfl⟩).2⟩
          (Set.toFinite _)
        obtain ⟨u, hu, v, hv, huv, hau, hvz⟩ := ih haz_lt (by omega) ha hzB
        exact ⟨u, hu, v, hv, huv, hau, hvz.trans hzb⟩

private lemma exists_embedding_step_isMin {α : ℝ} (hα : 0 < α) {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    {P : Type*} [PartialOrder P] [Finite P] (hP : IsTreePoset P) (hgrad : IsGradedPoset P)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {C : Fin ℓ → Set P} (hC : IsGradedChainCover P C)
    {ℱ : Finset (Finset (Fin n))} (hℱ_low : ∀ F ∈ ℱ, α * (n : ℝ) ≤ (#F : ℝ))
    {K : ℕ} (hK_ge : 2 * posetHeight P ≤ K)
    (hK_max : ∀ M : Finset (Finset (Fin n)),
      IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ ℱ) ≤ K)
    {ℒ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))}
    (hℒ_sub : ℒ ⊆ markedChainsIn n (posetHeight P) a ℱ)
    (hℒ_card : ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
      ((K.choose (posetHeight P) : ℝ) ^ 2) *
      (((Nat.card P + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) ≤ (#ℒ : ℝ))
    {v_min : P} (hv_mem : v_min ∈ chainIncrement C ⟨ℓ - 1, by omega⟩) (hv_min : IsMin v_min)
    (ih : ∀ ℒ' ⊆ markedChainsIn n (posetHeight P) a ℱ,
      ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
        ((K.choose (posetHeight P) : ℝ) ^ 2) *
        (((Nat.card (chainPrefixUnion C ⟨ℓ - 2, by omega⟩) + 1).choose 2 : ℕ) : ℝ) *
        (n.factorial : ℝ) ≤ (#ℒ' : ℝ) →
      ∃ π' : chainPrefixUnion C ⟨ℓ - 2, by omega⟩ → Finset (Fin n),
        Function.Injective π' ∧ Monotone π' ∧ (∀ x, π' x ∈ ℱ) ∧
        ∀ i : Fin (ℓ - 1), ∃ p ∈ ℒ', (p.2 : Set (Finset (Fin n))) =
          π' '' {x : chainPrefixUnion C ⟨ℓ - 2, by omega⟩ | x.1 ∈ C ⟨i.1, by omega⟩}) :
    ∃ π : P → Finset (Fin n),
      Function.Injective π ∧ Monotone π ∧ (∀ x : P, π x ∈ ℱ) ∧
      ∀ i : Fin ℓ, ∃ p ∈ ℒ, (p.2 : Set (Finset (Fin n))) = π '' C i := by
  classical
  set k := posetHeight P; let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  set I := chainIncrement C last; set P' := chainPrefixUnion C ⟨ℓ - 2, by omega⟩
  set S_top := C last \ I
  have hP'_I_disj : Disjoint P' I := Set.disjoint_left.mpr fun x hxP' hxI ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_chainPrefixUnion.mp hxP'
    have hi' : i.1 ≤ ℓ - 2 := hi
    exact (mem_chainIncrement.mp hxI).2 i (Fin.lt_def.mpr (by dsimp [last]; omega)) hxi
  have hP'_or_I : ∀ x : P, x ∈ P' ∨ x ∈ I := fun x ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hC.iUnion_eq_univ ▸ Set.mem_univ x)
    by_cases hi : i.1 ≤ ℓ - 2
    · exact Or.inl (mem_chainPrefixUnion.mpr ⟨i, hi, hxi⟩)
    · have hil : i = last := Fin.ext (by dsimp [last]; have := i.2; omega)
      by_cases hprev : ∃ j : Fin ℓ, j < last ∧ x ∈ C j
      · obtain ⟨j, hj, hxj⟩ := hprev; have hj' : j.1 < ℓ - 1 := hj
        exact Or.inl (mem_chainPrefixUnion.mpr ⟨j, show j.1 ≤ ℓ - 2 by omega, hxj⟩)
      · push Not at hprev; exact Or.inr (mem_chainIncrement.mpr ⟨hil ▸ hxi, hprev⟩)
  obtain ⟨⟨w_diff, hw_diff⟩, j₀, hj₀_lt, hdiff_sub⟩ :=
    hC.diff_subset_prev last (by dsimp [last]; omega)
  have hj₀_val : j₀.1 < ℓ - 1 := hj₀_lt
  have hlast_card : (C last).ncard = k :=
    (isGradedPoset_iff_forall_isMaxChain_ncard.mp hgrad) (C last) (hC.isMaxChain last)
  obtain ⟨e₀⟩ := exists_orderIso_fin_of_isChain (hC.isMaxChain last).1
  let e_last : Fin k ≃o C last := (finOrderIsoCast hlast_card.symm).trans e₀
  have hI_lt_Stop : ∀ x ∈ I, ∀ y ∈ S_top, x < y := fun x hx y hy ↦ by
    obtain ⟨_, ⟨a₀, b₀, hI_eq⟩, _⟩ :=
      hC.increment_interval_extremal last (by dsimp [last]; omega)
    have hv_Icc : v_min ∈ Set.Icc a₀ b₀ := hI_eq ▸ hv_mem
    have hx_Icc : x ∈ Set.Icc a₀ b₀ := hI_eq ▸ hx
    have ha₀ : a₀ = v_min := le_antisymm hv_Icc.1 (hv_min hv_Icc.1)
    have hvy : v_min ≤ y := ((hC.isMaxChain last).1 (mem_chainIncrement.mp hv_mem).1 hy.1
      (fun heq ↦ hy.2 (heq ▸ hv_mem))).elim id fun h ↦
        False.elim (hy.2 ((hv_min h).antisymm h ▸ hv_mem))
    rcases (hC.isMaxChain last).1 (mem_chainIncrement.mp hx).1 hy.1
      (fun heq ↦ hy.2 (heq ▸ hx)) with h | h
    · exact lt_of_le_of_ne h fun heq ↦ hy.2 (heq ▸ hx)
    · exact False.elim (hy.2 (show y ∈ I by
        rw [show I = Set.Icc a₀ b₀ from hI_eq]; exact ⟨ha₀ ▸ hvy, h.trans hx_Icc.2⟩))
  let T_idx : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ (e_last r).1 ∈ S_top
  set s := #T_idx
  have hT_up : ∀ r r' : Fin k, r ∈ T_idx → r ≤ r' → r' ∈ T_idx := fun r r' hr hrr' ↦
    mem_filter.mpr ⟨mem_univ _, by
      by_contra hr'I
      exact (hI_lt_Stop _ (by_contra fun hn ↦ hr'I ⟨(e_last r').2, hn⟩) _
        (mem_filter.mp hr).2).not_ge (e_last.monotone hrr')⟩
  have hT_iff : ∀ r : Fin k, (e_last r).1 ∈ S_top ↔ k - s ≤ r.1 := fun r ↦ by
    simpa [T_idx] using fin_upward_subset_eq hT_up r
  have hI_iff : ∀ r : Fin k, (e_last r).1 ∈ I ↔ r.1 < k - s := fun r ↦ by
    have h1 : (e_last r).1 ∈ I ↔ (e_last r).1 ∉ S_top :=
      ⟨fun h hS ↦ hS.2 h, fun hS ↦ by_contra fun hn ↦ hS ⟨(e_last r).2, hn⟩⟩
    rw [h1, hT_iff]; omega
  have hs_pos : 0 < s := by
    obtain ⟨r, hr⟩ := e_last.surjective ⟨w_diff, hw_diff.1⟩
    exact Finset.card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, (congrArg Subtype.val hr) ▸ hw_diff⟩⟩
  have hs_lt : s < k := by
    obtain ⟨r, hr⟩ := e_last.surjective ⟨v_min, (mem_chainIncrement.mp hv_mem).1⟩
    have hlt := (hI_iff r).mp ((congrArg Subtype.val hr).symm ▸ hv_mem); omega
  let u₁ : P := (e_last ⟨k - s - 1, by omega⟩).1
  let b₁ : P := (e_last ⟨k - s, by omega⟩).1
  have hu₁I : u₁ ∈ I := (hI_iff ⟨k - s - 1, by omega⟩).mpr (by dsimp; omega)
  have hb₁S : b₁ ∈ S_top := (hT_iff ⟨k - s, by omega⟩).mpr (by dsimp; omega)
  have hb₁P' : b₁ ∈ P' :=
    mem_chainPrefixUnion.mpr ⟨j₀, show j₀.1 ≤ ℓ - 2 by omega, hdiff_sub hb₁S⟩
  have hu₁b₁ : u₁ ⋖ b₁ := by
    simpa [u₁, b₁, show k - s - 1 + 1 = k - s by omega] using
      covBy_succ_of_isMaxChain (hC.isMaxChain last) e_last (r := k - s - 1) (by omega)
  have hI_pre : ((SimpleGraph.hasse P).induce I).Preconnected := by
    have hstep : ∀ d : ℕ, ∀ r₁ r₂ : Fin k, (hr₁₂ : r₁ ≤ r₂) → (hr₂ : r₂.1 < k - s) →
        r₂.1 - r₁.1 = d →
        ((SimpleGraph.hasse P).induce I).Reachable
          ⟨(e_last r₁).1, (hI_iff r₁).mpr (by have : r₁.1 ≤ r₂.1 := hr₁₂; omega)⟩
          ⟨(e_last r₂).1, (hI_iff r₂).mpr hr₂⟩ := fun d ↦ by
      induction d with
      | zero =>
        intro r₁ r₂ hle hr₂ hd
        have hle' : r₁.1 ≤ r₂.1 := hle
        obtain rfl : r₁ = r₂ := Fin.ext (by omega)
        exact .refl _
      | succ d ih =>
        intro r₁ r₂ hle hr₂ hd
        have hle' : r₁.1 ≤ r₂.1 := hle
        have hr1 : r₁.1 + 1 < k := by omega
        have hadj : ((SimpleGraph.hasse P).induce I).Adj
            ⟨(e_last r₁).1, (hI_iff r₁).mpr (by omega)⟩
            ⟨(e_last ⟨r₁.1 + 1, hr1⟩).1, (hI_iff ⟨r₁.1 + 1, hr1⟩).mpr (by dsimp; omega)⟩ :=
          SimpleGraph.induce_adj.mpr (SimpleGraph.hasse_adj.mpr
            (Or.inl (covBy_succ_of_isMaxChain (hC.isMaxChain last) e_last hr1)))
        exact hadj.reachable.trans (ih ⟨r₁.1 + 1, hr1⟩ r₂ (by change r₁.1 + 1 ≤ r₂.1; omega) hr₂
          (by change r₂.1 - (r₁.1 + 1) = d; omega))
    intro x y
    obtain ⟨rx, hrx⟩ := e_last.surjective ⟨x.1, (mem_chainIncrement.mp x.2).1⟩
    obtain ⟨ry, hry⟩ := e_last.surjective ⟨y.1, (mem_chainIncrement.mp y.2).1⟩
    have hrx_lt : rx.1 < k - s := (hI_iff rx).mp (congrArg Subtype.val hrx ▸ x.2)
    have hry_lt : ry.1 < k - s := (hI_iff ry).mp (congrArg Subtype.val hry ▸ y.2)
    have hx_eq : (⟨(e_last rx).1, (hI_iff rx).mpr hrx_lt⟩ : I) = x :=
      Subtype.ext (congrArg (fun z : C last ↦ z.1) hrx)
    have hy_eq : (⟨(e_last ry).1, (hI_iff ry).mpr hry_lt⟩ : I) = y :=
      Subtype.ext (congrArg (fun z : C last ↦ z.1) hry)
    rw [← hx_eq, ← hy_eq]
    exact (le_total rx ry).elim (fun h ↦ hstep _ rx ry h hry_lt rfl)
      fun h ↦ (hstep _ ry rx h hrx_lt rfl).symm
  have hP'_pre := (hC.isConnected_induce_prefix hP ⟨ℓ - 2, by omega⟩).preconnected
  have hP'_not_le_I : ∀ a ∈ P', ∀ b ∈ I, ¬ a ≤ b := fun x hxP' y hyI hxy ↦ by
    have hlt : x < y :=
      lt_of_le_of_ne hxy fun heq ↦ Set.disjoint_left.mp hP'_I_disj hxP' (heq ▸ hyI)
    obtain ⟨u, huP', v, hvI, huv, _, _⟩ := exists_covBy_bridge hP'_or_I hlt hxP' hyI
    have heq := eq_and_eq_of_isAcyclic_of_adj hP.isAcyclic hP'_I_disj
      hP'_pre hI_pre huP' hb₁P' hvI hu₁I
      (SimpleGraph.hasse_adj.mpr (Or.inl huv)) (SimpleGraph.hasse_adj.mpr (Or.inr hu₁b₁))
    exact huv.lt.not_ge (heq.1 ▸ heq.2 ▸ hu₁b₁.le)
  have hI_le_P'_ge : ∀ x ∈ I, ∀ y ∈ P', x ≤ y → b₁ ≤ y := fun x hxI y hyP' hxy ↦ by
    have hlt : x < y := lt_of_le_of_ne hxy fun heq ↦ by
      rw [heq] at hxI; exact Set.disjoint_left.mp hP'_I_disj hyP' hxI
    obtain ⟨u, huI, v, hvP', huv, _, hvy⟩ :=
      exists_covBy_bridge (fun z ↦ (hP'_or_I z).symm) hlt hxI hyP'
    have heq := eq_and_eq_of_isAcyclic_of_adj hP.isAcyclic hP'_I_disj.symm
      hI_pre hP'_pre huI hu₁I hvP' hb₁P'
      (SimpleGraph.hasse_adj.mpr (Or.inl huv)) (SimpleGraph.hasse_adj.mpr (Or.inl hu₁b₁))
    exact heq.2 ▸ hvy
  have hStop_up_j₀ : ∀ x ∈ S_top, ∀ y ∈ C j₀, x ≤ y → y ∈ S_top := fun x hxS y hyj hxy ↦ by
    have hy_last : y ∈ C last := by
      have hch : IsChain (· ≤ ·) (insert y (C last)) :=
        (hC.isMaxChain last).1.insert fun z hz _ ↦ by
          by_cases hzI : z ∈ I
          · exact Or.inr ((hI_lt_Stop z hzI x hxS).le.trans hxy)
          · by_cases heq : y = z
            · exact Or.inl heq.le
            · exact (hC.isMaxChain j₀).1 hyj (hdiff_sub ⟨hz, hzI⟩) heq
      exact ((hC.isMaxChain last).2 hch (Set.subset_insert y (C last))) ▸ Set.mem_insert y _
    exact ⟨hy_last, fun hyI ↦ hP'_not_le_I x
      (mem_chainPrefixUnion.mpr ⟨j₀, show j₀.1 ≤ ℓ - 2 by omega, hdiff_sub hxS⟩) y hyI hxy⟩
  set ℒ_bad := ℒ.filter fun p ↦ IsBottleneckSet (a := a) (pCard := Nat.card P) (s := s) ℱ ℒ
    (topMarkersOf s p)
  set ℒ' := ℒ \ ℒ_bad
  have hℒ_bad_le := card_badMarkedChains_le (pCard := Nat.card P) hn hs_lt hK_ge hα hℱ_low
    hK_max hℒ_sub
  have hP'_card_lt : Nat.card P' < Nat.card P := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ P]
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦
      Set.disjoint_left.mp hP'_I_disj (h ▸ Set.mem_univ v_min) hv_mem) (Set.toFinite _)
  have hcomb_ch : ((Nat.card P' + 1).choose 2 : ℝ) + (Nat.card P : ℝ) ≤
      ((Nat.card P + 1).choose 2 : ℝ) := by
    have h1 : (Nat.card P' + 1).choose 2 ≤ (Nat.card P).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    have h2 : (Nat.card P + 1).choose 2 = (Nat.card P).choose 2 + Nat.card P := by
      rw [← Nat.succ_eq_add_one, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    exact_mod_cast (by omega : (Nat.card P' + 1).choose 2 + Nat.card P ≤ (Nat.card P + 1).choose 2)
  have hℒ'_card : ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
      ((K.choose k : ℝ) ^ 2) * (((Nat.card P' + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) ≤
      (#ℒ' : ℝ) := by
    have hsub : ℒ_bad ⊆ ℒ := filter_subset _ _
    have hdiff_eq : (#ℒ' : ℝ) = (#ℒ : ℝ) - (#ℒ_bad : ℝ) := by
      rw [show ℒ' = ℒ \ ℒ_bad from rfl, card_sdiff_of_subset hsub,
        Nat.cast_sub (Finset.card_le_card hsub)]
    have hcoef_nn : 0 ≤ ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
        ((K.choose k : ℝ) ^ 2) * (n.factorial : ℝ) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg hα.le _)) (pow_pos (Nat.cast_pos.mpr hn) a).le) (sq_nonneg _))
        (Nat.cast_nonneg _)
    rw [hdiff_eq]; nlinarith
  obtain ⟨π', hπ'_inj, hπ'_mono, hπ'_mem, hπ'_cov⟩ := ih ℒ' (sdiff_subset.trans hℒ_sub) hℒ'_card
  obtain ⟨p₀, hp₀ℒ', hp₀_img⟩ := hπ'_cov ⟨j₀.1, by omega⟩
  have hp₀ℒ : p₀ ∈ ℒ := (mem_sdiff.mp hp₀ℒ').1
  have hp₀_good : ¬ IsBottleneckSet (a := a) (pCard := Nat.card P) (s := s) ℱ ℒ
      (topMarkersOf s p₀) := fun hbot ↦ (mem_sdiff.mp hp₀ℒ').2 (mem_filter.mpr ⟨hp₀ℒ, hbot⟩)
  have hp₀_mc : IsMarkedChain n k a p₀ := (mem_markedChainsIn.mp (hℒ_sub hp₀ℒ)).1
  have hp₀_subℱ : p₀.2 ⊆ ℱ := (mem_markedChainsIn.mp (hℒ_sub hp₀ℒ)).2
  rw [isMarkedChain_def] at hp₀_mc
  obtain ⟨_, _, F₀, hF₀_anti, hF₀_range, _⟩ := hp₀_mc
  have hdiff_j₀_card : (C j₀).ncard = k :=
    (isGradedPoset_iff_forall_isMaxChain_ncard.mp hgrad) (C j₀) (hC.isMaxChain j₀)
  obtain ⟨e_j⟩ := exists_orderIso_fin_of_isChain (hC.isMaxChain j₀).1
  let e_j₀ : Fin k ≃o C j₀ := (finOrderIsoCast hdiff_j₀_card.symm).trans e_j
  let Tj₀ : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ (e_j₀ r).1 ∈ S_top
  have hTj₀_card : #Tj₀ = s := by
    let bij : Tj₀ ≃ T_idx :=
      { toFun := fun ⟨r, hr⟩ ↦ ⟨e_last.symm ⟨(e_j₀ r).1, (mem_filter.mp hr).2.1⟩,
          mem_filter.mpr ⟨mem_univ _,
            (congrArg Subtype.val (e_last.apply_symm_apply _)).symm ▸ (mem_filter.mp hr).2⟩⟩
        invFun := fun ⟨q, hq⟩ ↦ ⟨e_j₀.symm ⟨(e_last q).1, hdiff_sub (mem_filter.mp hq).2⟩,
          mem_filter.mpr ⟨mem_univ _,
            (congrArg Subtype.val (e_j₀.apply_symm_apply _)).symm ▸ (mem_filter.mp hq).2⟩⟩
        left_inv := fun ⟨r, hr⟩ ↦ Subtype.ext (e_j₀.symm_apply_eq.mpr
          (Subtype.ext (congrArg (fun z : C last ↦ z.1) (e_last.apply_symm_apply _))))
        right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (e_last.symm_apply_eq.mpr
          (Subtype.ext (congrArg (fun z : C j₀ ↦ z.1) (e_j₀.apply_symm_apply _)))) }
    exact calc
      #Tj₀ = Fintype.card Tj₀ := (Fintype.card_coe Tj₀).symm
      _ = Fintype.card T_idx := Fintype.card_congr bij
      _ = s := Fintype.card_coe T_idx
  have hTj₀_iff : ∀ r : Fin k, (e_j₀ r).1 ∈ S_top ↔ k - s ≤ r.1 := fun r ↦ by
    rw [← hTj₀_card]
    simpa [Tj₀] using fin_upward_subset_eq (fun r₁ r₂ hr₁ hle ↦ mem_filter.mpr ⟨mem_univ _,
      hStop_up_j₀ _ (mem_filter.mp hr₁).2 _ (e_j₀ r₂).2 (e_j₀.monotone hle)⟩) r
  have htop_pair : ∀ i : Fin k, i.1 < s →
      (e_last ⟨k - 1 - i.1, by omega⟩).1 = (e_j₀ ⟨k - 1 - i.1, by omega⟩).1 := fun i hi ↦ by
    let f₁ : Fin s → {x : P // x ∈ S_top} := fun u ↦
      ⟨(e_last ⟨k - s + u.1, by have := u.2; omega⟩).1,
        (hT_iff ⟨k - s + u.1, by have := u.2; omega⟩).mpr (by dsimp; omega)⟩
    let f₂ : Fin s → {x : P // x ∈ S_top} := fun u ↦
      ⟨(e_j₀ ⟨k - s + u.1, by have := u.2; omega⟩).1,
        (hTj₀_iff ⟨k - s + u.1, by have := u.2; omega⟩).mpr (by dsimp; omega)⟩
    have hf₁_sm : StrictMono f₁ := fun u v huv ↦ e_last.strictMono
      (Fin.lt_def.mpr (by dsimp; have : u.1 < v.1 := huv; omega))
    have hf₂_sm : StrictMono f₂ := fun u v huv ↦ e_j₀.strictMono
      (Fin.lt_def.mpr (by dsimp; have : u.1 < v.1 := huv; omega))
    have hf₁_surj : Function.Surjective f₁ := fun ⟨y, hy⟩ ↦ by
      obtain ⟨r, hr⟩ := e_last.surjective ⟨y, hy.1⟩
      have hkr := (hT_iff r).mp (congrArg Subtype.val hr ▸ hy)
      exact ⟨⟨r.1 - (k - s), by omega⟩, Subtype.ext (by
        simpa [f₁, show k - s + (r.1 - (k - s)) = r.1 by omega] using congrArg Subtype.val hr)⟩
    have hf₂_surj : Function.Surjective f₂ := fun ⟨y, hy⟩ ↦ by
      obtain ⟨r, hr⟩ := e_j₀.surjective ⟨y, hdiff_sub hy⟩
      have hkr := (hTj₀_iff r).mp (congrArg Subtype.val hr ▸ hy)
      exact ⟨⟨r.1 - (k - s), by omega⟩, Subtype.ext (by
        simpa [f₂, show k - s + (r.1 - (k - s)) = r.1 by omega] using congrArg Subtype.val hr)⟩
    let iso₁ := StrictMono.orderIsoOfSurjective f₁ hf₁_sm hf₁_surj
    let iso₂ := StrictMono.orderIsoOfSurjective f₂ hf₂_sm hf₂_surj
    have hfin_auto : ∀ (g : Fin s ≃o Fin s) (u : Fin s), g u = u := fun g u ↦ by
      have himg : (Finset.Iio u).image g = Finset.Iio (g u) := by
        ext v; simp only [mem_image, mem_Iio]
        exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ g.lt_iff_lt.mpr hw,
          fun hv ↦ ⟨g.symm v, g.lt_iff_lt.mp (by simpa using hv), by simp⟩⟩
      have hcard := congrArg Finset.card himg
      rw [card_image_of_injective _ g.injective, Fin.card_Iio, Fin.card_Iio] at hcard
      exact Fin.ext hcard.symm
    have heq_iso : iso₁ = iso₂ := by
      ext u; exact congrArg Subtype.val
        ((iso₂.apply_symm_apply (iso₁ u)).symm.trans
          (congrArg iso₂ (hfin_auto (iso₁.trans iso₂.symm) u)))
    have hu := congrArg (fun g : Fin s ≃o {x : P // x ∈ S_top} ↦ (g ⟨s - 1 - i.1, by omega⟩).1)
      heq_iso
    simpa [iso₁, iso₂, f₁, f₂, show k - s + (s - 1 - i.1) = k - 1 - i.1 by omega] using hu
  let mkP' : {x : P // x ∈ C j₀} → P' := fun x ↦ ⟨x.1, mem_chainPrefixUnion.mpr
    ⟨j₀, show j₀.1 ≤ ℓ - 2 by omega, x.2⟩⟩
  let G₀ : Fin k → Finset (Fin n) := fun i ↦ π' (mkP' (e_j₀ ⟨k - 1 - i.1, by omega⟩))
  have hG₀_anti : StrictAnti G₀ := fun i₁ i₂ hlt ↦ by
    have hlt_x : e_j₀ ⟨k - 1 - i₂.1, by omega⟩ < e_j₀ ⟨k - 1 - i₁.1, by omega⟩ :=
      e_j₀.strictMono (by exact Nat.sub_lt_sub_left (by omega) hlt)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hπ'_mono hlt_x.le, fun heq ↦
      hlt_x.ne (Subtype.ext (congrArg (fun z : P' ↦ z.1) (hπ'_inj heq)))⟩
  have hG₀_range : Set.range G₀ = (p₀.2 : Set (Finset (Fin n))) := by
    rw [hp₀_img]; ext X; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, (e_j₀ ⟨k - 1 - i.1, by omega⟩).2, hi⟩, fun ⟨x, hxj₀, hx⟩ ↦ ?_⟩
    obtain ⟨r, hr⟩ := e_j₀.surjective ⟨x.1, hxj₀⟩
    refine ⟨⟨k - 1 - r.1, by omega⟩, ?_⟩
    have hr' : (⟨k - 1 - (k - 1 - r.1), by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
    dsimp [G₀]; rw [hr', hr]; exact hx
  have hG₀_eq : G₀ = F₀ :=
    strictAnti_unique_of_range_eq hG₀_anti hF₀_anti (hG₀_range.trans hF₀_range.symm)
  have htop_B : topMarkersOf s p₀ = (Finset.univ.filter fun i : Fin k ↦ i.1 < s).image F₀ :=
    topMarkersOf_eq_image hF₀_anti hF₀_range
  let bMin_p₀ := F₀ ⟨s - 1, by omega⟩
  have hbMin_mem : bMin_p₀ ∈ topMarkersOf s p₀ := by
    rw [htop_B]; exact mem_image.mpr
      ⟨⟨s - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
  have hbMin_sub : ∀ Y ∈ topMarkersOf s p₀, bMin_p₀ ⊆ Y := fun Y hY ↦ by
    rw [htop_B, mem_image] at hY; obtain ⟨i, hi, rfl⟩ := hY
    exact hF₀_anti.antitone
      (show i ≤ ⟨s - 1, by omega⟩ from Nat.le_pred_of_lt (mem_filter.mp hi).2)
  have hbMin_eq_b₁ : bMin_p₀ = π' ⟨b₁, hb₁P'⟩ := by
    have heq := congrFun hG₀_eq ⟨s - 1, by omega⟩
    dsimp [bMin_p₀, G₀] at heq ⊢
    rw [← heq]; congr 1; apply Subtype.ext
    simpa [b₁, show k - 1 - (s - 1) = k - s by omega] using
      (htop_pair ⟨s - 1, by omega⟩ (by dsimp; omega)).symm
  let S_wit : Finset (Finset (Fin n)) := ℱ.filter fun X ↦
    X ⊆ bMin_p₀ ∧ #X + a ≤ #bMin_p₀ ∧ ∃ x : P', π' x = X
  have hS_wit_sub : S_wit ⊆ ℱ.filter fun X ↦ X ⊆ bMin_p₀ ∧ #X + a ≤ #bMin_p₀ :=
    fun X hX ↦ mem_filter.mpr
      ⟨(mem_filter.mp hX).1, (mem_filter.mp hX).2.1, (mem_filter.mp hX).2.2.1⟩
  have hS_wit_card : #S_wit ≤ Nat.card P := by
    have himg : (S_wit : Set (Finset (Fin n))) ⊆ π' '' (Set.univ : Set P') := fun X hX ↦
      let ⟨x, hx⟩ := (mem_filter.mp (mem_coe.mp hX)).2.2.2; ⟨x, Set.mem_univ x, hx⟩
    calc
      #S_wit = (S_wit : Set (Finset (Fin n))).ncard := (Set.ncard_coe_finset S_wit).symm
      _ ≤ (π' '' (Set.univ : Set P')).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
      _ ≤ (Set.univ : Set P').ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Nat.card P' := Set.ncard_univ P'
      _ ≤ Nat.card P := hP'_card_lt.le
  have htop_card : #(topMarkersOf s p₀) = s := by
    rw [htop_B, card_image_of_injective _ hF₀_anti.injective]
    have hflt : (Finset.univ.filter fun i : Fin k ↦ i.1 < s) =
        Finset.Iio ⟨s, hs_lt⟩ := by ext i; simp [Fin.lt_def]
    rw [hflt, Fin.card_Iio]
  have hnot_hit : ∃ p ∈ ℒ,
      topMarkersOf s p = topMarkersOf s p₀ ∧ Disjoint S_wit (p.2 \ topMarkersOf s p₀) := by
    by_contra! hno
    exact hp₀_good (isBottleneckSet_iff.mpr ⟨htop_card,
      (hF₀_anti.antitone.isChain_range.mono fun _ hX ↦ by
        rw [htop_B, mem_coe, mem_image] at hX
        obtain ⟨i, _, rfl⟩ := hX; exact Set.mem_range_self i),
      fun X hX ↦ by rw [htop_B, mem_image] at hX; obtain ⟨i, _, rfl⟩ := hX
                    exact hp₀_subℱ (mem_coe.mp (hF₀_range.symm ▸ Set.mem_range_self i)),
      bMin_p₀, hbMin_mem, hbMin_sub, S_wit, hS_wit_sub, hS_wit_card, hno⟩)
  obtain ⟨p₁, hp₁ℒ, hp₁_top, hp₁_disj⟩ := hnot_hit
  have hp₁_mc : IsMarkedChain n k a p₁ := (mem_markedChainsIn.mp (hℒ_sub hp₁ℒ)).1
  have hp₁_subℱ : p₁.2 ⊆ ℱ := (mem_markedChainsIn.mp (hℒ_sub hp₁ℒ)).2
  rw [isMarkedChain_def] at hp₁_mc
  obtain ⟨_, _, F₁, hF₁_anti, hF₁_range, hF₁_gap⟩ := hp₁_mc
  have htop_p₁ : topMarkersOf s p₁ = (Finset.univ.filter fun i : Fin k ↦ i.1 < s).image F₁ :=
    topMarkersOf_eq_image hF₁_anti hF₁_range
  have hF₁_eq_F₀ : ∀ i : Fin k, i.1 < s → F₁ i = F₀ i := fun i hi ↦ by
    have h1 : topMarkersOf s p₁ = topMarkersOf s p₀ := hp₁_top
    rw [htop_p₁, htop_B] at h1
    have hmem : F₁ i ∈ ((Finset.univ.filter fun j : Fin k ↦ j.1 < s).image F₀ :
        Set (Finset (Fin n))) := by
      rw [← h1]; exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    obtain ⟨j, hj, hj_eq⟩ := mem_image.mp hmem
    have hc₁ : #(topMarkersOf s p₁ |>.filter fun Y ↦ F₁ i ⊂ Y) = i.1 := by
      have hf : (topMarkersOf s p₁).filter (fun Y ↦ F₁ i ⊂ Y) = (Finset.Iio i).image F₁ := by
        ext Y; rw [htop_p₁]; simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
        refine ⟨fun ⟨⟨r, _, hr⟩, hss⟩ ↦ ⟨r, ?_, hr⟩, fun ⟨r, hr, hrY⟩ ↦
          ⟨⟨r, Nat.lt_trans (Fin.lt_def.mp hr) hi, hrY⟩, hrY ▸ hF₁_anti hr⟩⟩
        by_contra! hle; exact (hr ▸ hss).not_subset (hF₁_anti.antitone hle)
      rw [hf, card_image_of_injective _ hF₁_anti.injective, Fin.card_Iio]
    have hc₀ : #(topMarkersOf s p₀ |>.filter fun Y ↦ F₀ j ⊂ Y) = j.1 := by
      have hf : (topMarkersOf s p₀).filter (fun Y ↦ F₀ j ⊂ Y) = (Finset.Iio j).image F₀ := by
        ext Y; rw [htop_B]; simp only [mem_filter, mem_image, mem_univ, true_and, mem_Iio]
        refine ⟨fun ⟨⟨r, _, hr⟩, hss⟩ ↦ ⟨r, ?_, hr⟩, fun ⟨r, hr, hrY⟩ ↦
          ⟨⟨r, Nat.lt_trans (Fin.lt_def.mp hr) (mem_filter.mp hj).2, hrY⟩, hrY ▸ hF₀_anti hr⟩⟩
        by_contra! hle; exact (hr ▸ hss).not_subset (hF₀_anti.antitone hle)
      rw [hf, card_image_of_injective _ hF₀_anti.injective, Fin.card_Iio]
    rw [← hp₁_top, hj_eq] at hc₀
    exact hj_eq.symm.trans (congrArg F₀ (Fin.ext (hc₀.symm.trans hc₁)))
  have hF₁_not_P' : ∀ i : Fin k, s ≤ i.1 → ∀ x : P', π' x ≠ F₁ i := fun i hi x hx ↦ by
    have hFi_not_top : F₁ i ∉ topMarkersOf s p₀ := by
      rw [← hp₁_top, htop_p₁, mem_image]; rintro ⟨j, hj, hje⟩
      have := hF₁_anti.injective hje; subst this; exact (mem_filter.mp hj).2.not_ge hi
    have hFi_sub_b : F₁ i ⊆ bMin_p₀ := by
      dsimp only [bMin_p₀]
      rw [← hF₁_eq_F₀ ⟨s - 1, by omega⟩ (by dsimp; omega)]
      exact hF₁_anti.antitone (Fin.le_def.mpr (by dsimp; omega))
    have hFi_gap : #(F₁ i) + a ≤ #bMin_p₀ := by
      dsimp only [bMin_p₀]
      rw [← hF₁_eq_F₀ ⟨s - 1, by omega⟩ (by dsimp; omega)]
      have hg : a ≤ #(F₁ ⟨s - 1, by omega⟩ \ F₁ i) :=
        (hF₁_gap ⟨s - 1, by omega⟩).trans (Finset.card_le_card (Finset.sdiff_subset_sdiff
          Subset.rfl (hF₁_anti.antitone (Fin.le_def.mpr (by dsimp; omega)))))
      rw [card_sdiff_of_subset
        (hF₁_anti.antitone (Fin.le_def.mpr (by dsimp; omega)))] at hg
      omega
    exact Finset.disjoint_left.mp hp₁_disj (mem_filter.mpr
      ⟨hp₁_subℱ (mem_coe.mp (hF₁_range.symm ▸ Set.mem_range_self i)), hFi_sub_b, hFi_gap, x, hx⟩)
      (mem_sdiff.mpr ⟨mem_coe.mp (hF₁_range.symm ▸ Set.mem_range_self i), hFi_not_top⟩)
  let π : P → Finset (Fin n) := fun x ↦
    if hx : x ∈ P' then π' ⟨x, hx⟩
    else F₁ ⟨k - 1 - (e_last.symm ⟨x, (mem_chainIncrement.mp ((hP'_or_I x).resolve_left hx)).1⟩).1,
      by omega⟩
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ hπ; by_cases h₁ : x₁ ∈ P' <;> by_cases h₂ : x₂ ∈ P'
    · simp only [π, h₁, h₂, ↓reduceDIte] at hπ; exact congrArg Subtype.val (hπ'_inj hπ)
    · simp only [π, h₁, h₂, ↓reduceDIte] at hπ
      have hx₂I := (hP'_or_I x₂).resolve_left h₂
      let r₂ := e_last.symm ⟨x₂, (mem_chainIncrement.mp hx₂I).1⟩
      have hr₂ :=
        (hI_iff r₂).mp ((congrArg Subtype.val (e_last.apply_symm_apply _)).symm ▸ hx₂I)
      dsimp only [r₂] at hr₂
      exact False.elim (hF₁_not_P' _ (by dsimp; omega) ⟨x₁, h₁⟩ hπ)
    · simp only [π, h₁, h₂, ↓reduceDIte] at hπ
      have hx₁I := (hP'_or_I x₁).resolve_left h₁
      let r₁ := e_last.symm ⟨x₁, (mem_chainIncrement.mp hx₁I).1⟩
      have hr₁ :=
        (hI_iff r₁).mp ((congrArg Subtype.val (e_last.apply_symm_apply _)).symm ▸ hx₁I)
      dsimp only [r₁] at hr₁
      exact False.elim (hF₁_not_P' _ (by dsimp; omega) ⟨x₂, h₂⟩ hπ.symm)
    · simp only [π, h₁, h₂, ↓reduceDIte] at hπ
      let r₁ := e_last.symm ⟨x₁, (mem_chainIncrement.mp ((hP'_or_I x₁).resolve_left h₁)).1⟩
      let r₂ := e_last.symm ⟨x₂, (mem_chainIncrement.mp ((hP'_or_I x₂).resolve_left h₂)).1⟩
      have hr_eq := congrArg Fin.val (hF₁_anti.injective hπ)
      dsimp at hr_eq
      have hr₁₂ : r₁ = r₂ := Fin.ext (by omega)
      exact congrArg Subtype.val (e_last.symm.injective hr₁₂)
  · intro x₁ x₂ hx₁₂; by_cases h₁ : x₁ ∈ P' <;> by_cases h₂ : x₂ ∈ P'
    · simpa [π, h₁, h₂] using hπ'_mono (show (⟨x₁, h₁⟩ : P') ≤ ⟨x₂, h₂⟩ from hx₁₂)
    · exact False.elim (hP'_not_le_I x₁ h₁ x₂ ((hP'_or_I x₂).resolve_left h₂) hx₁₂)
    · have hx₁I := (hP'_or_I x₁).resolve_left h₁
      have hb₁_le : b₁ ≤ x₂ := hI_le_P'_ge x₁ hx₁I x₂ h₂ hx₁₂
      have hsub₁ : π x₁ ⊆ bMin_p₀ := by
        simp only [π, h₁, ↓reduceDIte]
        let r₁ := e_last.symm ⟨x₁, (mem_chainIncrement.mp hx₁I).1⟩
        have hr₁ :=
          (hI_iff r₁).mp ((congrArg Subtype.val (e_last.apply_symm_apply _)).symm ▸ hx₁I)
        dsimp only [r₁] at hr₁
        have hb_eq : F₁ ⟨s - 1, by omega⟩ = bMin_p₀ :=
          hF₁_eq_F₀ ⟨s - 1, by omega⟩ (by dsimp; omega)
        rw [← hb_eq]
        exact hF₁_anti.antitone (Fin.le_def.mpr (by dsimp; omega))
      simpa [π, h₂] using
        hsub₁.trans (hbMin_eq_b₁ ▸ hπ'_mono (show (⟨b₁, hb₁P'⟩ : P') ≤ ⟨x₂, h₂⟩ from hb₁_le))
    · simp only [π, h₁, h₂, ↓reduceDIte]
      have hx₁C : x₁ ∈ C last := (mem_chainIncrement.mp ((hP'_or_I x₁).resolve_left h₁)).1
      have hx₂C : x₂ ∈ C last := (mem_chainIncrement.mp ((hP'_or_I x₂).resolve_left h₂)).1
      have hle_r := e_last.symm.monotone (show (⟨x₁, hx₁C⟩ : C last) ≤ ⟨x₂, hx₂C⟩ from hx₁₂)
      exact hF₁_anti.antitone (Fin.le_def.mpr (Nat.sub_le_sub_left (Fin.le_def.mp hle_r) (k - 1)))
  · intro x; by_cases hx : x ∈ P'
    · simpa [π, hx] using hπ'_mem ⟨x, hx⟩
    · simp only [π, hx, ↓reduceDIte]
      exact hp₁_subℱ (mem_coe.mp (hF₁_range.symm ▸ Set.mem_range_self _))
  · intro i; by_cases hi : i.1 ≤ ℓ - 2
    · obtain ⟨p, hpℒ', hp_img⟩ := hπ'_cov ⟨i.1, by omega⟩
      refine ⟨p, (mem_sdiff.mp hpℒ').1, ?_⟩
      rw [hp_img]; ext X; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hyC, rfl⟩
        have hyP' : y.1 ∈ P' := y.2
        refine ⟨y.1, hyC, ?_⟩
        dsimp only [π]; simp only [hyP', ↓reduceDIte]
      · rintro ⟨y, hyC, hyX⟩
        have hi' : i ≤ ⟨ℓ - 2, by omega⟩ := hi
        have hyP' : y ∈ P' := mem_chainPrefixUnion.mpr ⟨i, hi', hyC⟩
        simp only [π, hyP', ↓reduceDIte] at hyX
        exact ⟨⟨y, hyP'⟩, hyC, hyX⟩
    · have hil : i = last := Fin.ext (by dsimp [last]; have := i.2; omega)
      subst hil; refine ⟨p₁, hp₁ℒ, ?_⟩
      rw [← hF₁_range]; ext X; simp only [Set.mem_range, Set.mem_image]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨(e_last ⟨k - 1 - j.1, by omega⟩).1, (e_last _).2, ?_⟩,
          fun ⟨x, hxC, hxX⟩ ↦ ?_⟩
      · let r : Fin k := ⟨k - 1 - j.1, by omega⟩
        by_cases hj_lt : j.1 < s
        · have hrP' : (e_last r).1 ∈ P' := mem_chainPrefixUnion.mpr
            ⟨j₀, show j₀.1 ≤ ℓ - 2 by omega, hdiff_sub ((hT_iff r).mpr (by dsimp [r]; omega))⟩
          have hp_eq : π (e_last r).1 = G₀ j := by
            simp only [π, hrP', ↓reduceDIte]; dsimp [G₀, mkP']; congr 1; apply Subtype.ext
            simpa [r] using htop_pair j hj_lt
          rw [hp_eq, hG₀_eq, ← hF₁_eq_F₀ j hj_lt, hj]
        · have hr_not_P' : (e_last r).1 ∉ P' := fun hrP' ↦
            Set.disjoint_left.mp hP'_I_disj hrP' ((hI_iff r).mpr (by dsimp [r]; omega))
          dsimp only [r] at hr_not_P'
          have hp_eq : π (e_last r).1 = F₁ j := by
            dsimp only [π, r]; simp only [hr_not_P', ↓reduceDIte]
            congr 1; apply Fin.ext
            have hr_symm : (e_last.symm ⟨(e_last r).1, (e_last r).2⟩).1 = r.1 :=
              congrArg Fin.val (e_last.symm_apply_apply r)
            dsimp; dsimp only [r] at hr_symm; rw [hr_symm]; omega
          rw [hp_eq, hj]
      · let r := e_last.symm ⟨x, hxC⟩
        by_cases hxP' : x ∈ P'
        · have hr_ge : k - s ≤ r.1 := (hT_iff r).mp ((congrArg Subtype.val
            (e_last.apply_symm_apply ⟨x, hxC⟩)).symm ▸ ⟨hxC, fun hxI ↦
              Set.disjoint_left.mp hP'_I_disj hxP' hxI⟩)
          let j : Fin k := ⟨k - 1 - r.1, by omega⟩
          have hp_eq : π x = F₁ j := by
            simp only [π, hxP', ↓reduceDIte]; rw [hF₁_eq_F₀ j (by dsimp [j]; omega), ← hG₀_eq]
            dsimp [G₀, mkP']; congr 1; apply Subtype.ext
            have hkr : (⟨k - 1 - j.1, by omega⟩ : Fin k) = r := Fin.ext (by dsimp [j]; omega)
            rw [← htop_pair j (by dsimp [j]; omega), hkr]
            exact (congrArg Subtype.val (e_last.apply_symm_apply ⟨x, hxC⟩)).symm
          exact ⟨j, hp_eq ▸ hxX⟩
        · simp only [π, hxP', ↓reduceDIte] at hxX; exact ⟨⟨k - 1 - r.1, by omega⟩, hxX⟩

private lemma isMaxChain_image_compl {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n)))) :
    IsMaxChain (· ⊆ ·) ((M.image compl : Finset _) : Set (Finset (Fin n))) := by
  have hinj : Function.Injective (compl : Finset (Fin n) → Finset (Fin n)) := compl_injective
  have hch : ∀ A : Finset (Finset (Fin n)),
      IsChain ((· ⊆ ·) : Finset (Fin n) → Finset (Fin n) → Prop)
        ((A.image compl : Finset _) : Set _) ↔
      IsChain ((· ⊆ ·) : Finset (Fin n) → Finset (Fin n) → Prop) (A : Set _) := fun A ↦
    ⟨fun h X hX Y hY hne ↦ (h (mem_coe.mpr (mem_image_of_mem _ hX))
        (mem_coe.mpr (mem_image_of_mem _ hY)) (hinj.ne hne)).symm.imp
        (fun hsub ↦ Finset.compl_subset_compl.mp hsub)
        (fun hsub ↦ Finset.compl_subset_compl.mp hsub),
      fun h _ hX _ hY hne ↦ by
        obtain ⟨X', hX', rfl⟩ := mem_image.mp (mem_coe.mp hX)
        obtain ⟨Y', hY', rfl⟩ := mem_image.mp (mem_coe.mp hY)
        exact (h hX' hY' (fun hxy ↦ hne (hxy ▸ rfl))).symm.imp
          (fun hsub ↦ Finset.compl_subset_compl.mpr hsub)
          (fun hsub ↦ Finset.compl_subset_compl.mpr hsub)⟩
  refine ⟨(hch M).mpr hM.1, fun T hT hsubT ↦ Set.Subset.antisymm hsubT fun X hX ↦ ?_⟩
  have hT' : IsChain ((· ⊆ ·) : Finset (Fin n) → Finset (Fin n) → Prop) (compl '' T) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    exact (hT hA hB (fun h ↦ hne (h ▸ rfl))).symm.imp
      (fun hsub ↦ Finset.compl_subset_compl.mpr hsub)
      (fun hsub ↦ Finset.compl_subset_compl.mpr hsub)
  have hXc : Xᶜ ∈ (M : Set (Finset (Fin n))) :=
    (hM.2 hT' fun A hA ↦ ⟨Aᶜ, hsubT (mem_coe.mpr (mem_image_of_mem _ hA)), compl_compl A⟩) ▸
      ⟨X, hX, rfl⟩
  exact mem_coe.mpr (mem_image.mpr ⟨Xᶜ, mem_coe.mp hXc, compl_compl X⟩)

private lemma compl_isMarkedChain {n k a : ℕ}
    {p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))}
    (hp : IsMarkedChain n k a p) :
    IsMarkedChain n k a (p.1.image compl, p.2.image compl) := by
  rw [isMarkedChain_def] at hp ⊢
  obtain ⟨hM, hsub, F, hF_anti, hF_range, hF_gap⟩ := hp
  let G : Fin k → Finset (Fin n) := fun i ↦ (F ⟨k - 1 - i.1, by omega⟩)ᶜ
  have hG_anti : StrictAnti G := fun i₁ i₂ hlt ↦
    Finset.compl_ssubset_compl.mpr (hF_anti (by exact Nat.sub_lt_sub_left (by omega) hlt))
  have hG_range : Set.range G = ((p.2.image compl : Finset _) : Set (Finset (Fin n))) := by
    ext X; simp only [Set.mem_range, mem_coe, mem_image]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨F ⟨k - 1 - i.1, by omega⟩,
        mem_coe.mp (hF_range ▸ Set.mem_range_self _), hi⟩, fun ⟨A, hA, hAX⟩ ↦ ?_⟩
    obtain ⟨j, hj⟩ : A ∈ Set.range F := hF_range.symm ▸ mem_coe.mp hA
    exact ⟨⟨k - 1 - j.1, by omega⟩, by dsimp [G]; rw [show (⟨k - 1 - (k - 1 - j.1), by omega⟩ :
      Fin k) = j from Fin.ext (by dsimp; omega), hj, hAX]⟩
  refine ⟨isMaxChain_image_compl hM, Finset.image_subset_image hsub, G, hG_anti, hG_range,
    fun i ↦ ?_⟩
  have hcompl_diff : ∀ A B : Finset (Fin n), Aᶜ \ Bᶜ = B \ A := fun A B ↦ by ext x; simp [and_comm]
  dsimp [G]; rw [hcompl_diff]
  simpa [show k - 1 - (i.1 + 1) = k - 2 - i.1 by omega,
    show k - 2 - i.1 + 1 = k - 1 - i.1 by omega] using hF_gap ⟨k - 2 - i.1, by omega⟩

private lemma exists_embedding_of_markedChains_aux {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {a n K : ℕ} (ha : 0 < a) (hn : 0 < n) : ∀ (m : ℕ) {P₀ : Type*} [PartialOrder P₀] [Finite P₀],
      IsTreePoset P₀ → IsGradedPoset P₀ →
      ∀ {C₀ : Fin m → Set P₀}, IsGradedChainCover P₀ C₀ →
      ∀ {ℱ₀ : Finset (Finset (Fin n))},
        (∀ F ∈ ℱ₀, α * (n : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - α) * (n : ℝ)) →
      2 * posetHeight P₀ ≤ K →
      (∀ M : Finset (Finset (Fin n)),
        IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ ℱ₀) ≤ K) →
      ∀ {ℒ₀ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))},
        ℒ₀ ⊆ markedChainsIn n (posetHeight P₀) a ℱ₀ →
      ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
        ((K.choose (posetHeight P₀) : ℝ) ^ 2) *
        (((Nat.card P₀ + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) ≤ (#ℒ₀ : ℝ) →
      ∃ π : P₀ → Finset (Fin n),
        Function.Injective π ∧ Monotone π ∧ (∀ x : P₀, π x ∈ ℱ₀) ∧
        ∀ i : Fin m, ∃ p ∈ ℒ₀, (p.2 : Set (Finset (Fin n))) = π '' C₀ i := by
  classical
  intro m; induction m with
  | zero => intro P₀ _ _ _ _ C₀ hC₀; exact absurd hC₀.one_le_len (by omega)
  | succ m' ih =>
    intro P₀ _ _ hP₀ hgrad₀ C₀ hC₀ ℱ₀ hℱ₀_size hK_ge₀ hK_max₀ ℒ₀ hℒ₀_sub hℒ₀_card
    by_cases hm0 : m' = 0
    · subst hm0
      have hk_pos : 0 < posetHeight P₀ := @posetHeight_pos P₀ _ _ hP₀.nonempty
      have hcard_pos : 0 < (Nat.card P₀ + 1).choose 2 := by
        have := @Nat.card_pos P₀ hP₀.nonempty _; exact Nat.choose_pos (by omega)
      have hcoef_pos : 0 < ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
          ((K.choose (posetHeight P₀) : ℝ) ^ 2) *
          (((Nat.card P₀ + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) :=
        mul_pos (mul_pos (mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos a))
          (Real.rpow_pos_of_pos hα.1 _)) (pow_pos (Nat.cast_pos.mpr hn) a))
          (pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega : posetHeight P₀ ≤ K))) 2))
          (Nat.cast_pos.mpr hcard_pos)) (Nat.cast_pos.mpr (Nat.factorial_pos n))
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < #ℒ₀ from
        Nat.cast_pos.mp (hcoef_pos.trans_le hℒ₀_card))
      obtain ⟨hp_mc, hp_sub⟩ := mem_markedChainsIn.mp (hℒ₀_sub hp)
      rw [isMarkedChain_def] at hp_mc
      obtain ⟨_, _, F, hF_anti, hF_range, _⟩ := hp_mc
      have hC0_univ : C₀ 0 = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC₀.iUnion_eq_univ ▸ Set.mem_univ x)
        exact (Fin.eq_zero i) ▸ hi
      have hcard_eq : (C₀ 0).ncard = posetHeight P₀ :=
        (isGradedPoset_iff_forall_isMaxChain_ncard.mp hgrad₀) (C₀ 0) (hC₀.isMaxChain 0)
      obtain ⟨e₀⟩ := exists_orderIso_fin_of_isChain (hC₀.isMaxChain 0).1
      let e : Fin (posetHeight P₀) ≃o P₀ := ((finOrderIsoCast hcard_eq.symm).trans e₀).trans
        { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hC0_univ ▸ Set.mem_univ x⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      let π : P₀ → Finset (Fin n) := fun x ↦ F ⟨posetHeight P₀ - 1 - (e.symm x).1, by omega⟩
      refine ⟨π, fun x₁ x₂ h ↦ e.symm.injective (Fin.ext (by
          have := congrArg Fin.val (hF_anti.injective h); dsimp at this; omega)),
        fun x₁ x₂ h ↦
          hF_anti.antitone (Nat.sub_le_sub_left (e.symm.monotone h) (posetHeight P₀ - 1)),
        fun x ↦ hp_sub (mem_coe.mp (hF_range ▸ Set.mem_range_self _)),
        fun i ↦ ⟨p, hp, ?_⟩⟩
      rw [Fin.eq_zero i, hC0_univ, Set.image_univ, ← hF_range]; ext X; simp only [Set.mem_range, π]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨e ⟨posetHeight P₀ - 1 - j.1, by omega⟩, by
          simp only [e.symm_apply_apply]; rw [show (⟨posetHeight P₀ - 1 -
            (posetHeight P₀ - 1 - j.1), by omega⟩ : Fin (posetHeight P₀)) = j from
            Fin.ext (by dsimp; omega), hj]⟩,
        fun ⟨x, hx⟩ ↦ ⟨⟨posetHeight P₀ - 1 - (e.symm x).1, by omega⟩, hx⟩⟩
    · have hm_ge2 : 2 ≤ m' + 1 := by omega
      have ih_step : ∀ ℒ' ⊆ markedChainsIn n (posetHeight P₀) a ℱ₀,
          ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
            ((K.choose (posetHeight P₀) : ℝ) ^ 2) *
            (((Nat.card (chainPrefixUnion C₀ ⟨m' + 1 - 2, by omega⟩) + 1).choose 2 : ℕ) : ℝ) *
            (n.factorial : ℝ) ≤ (#ℒ' : ℝ) →
          ∃ π' : chainPrefixUnion C₀ ⟨m' + 1 - 2, by omega⟩ → Finset (Fin n),
            Function.Injective π' ∧ Monotone π' ∧ (∀ x, π' x ∈ ℱ₀) ∧
            ∀ i : Fin m', ∃ p ∈ ℒ', (p.2 : Set (Finset (Fin n))) =
              π' '' {x : chainPrefixUnion C₀ ⟨m' + 1 - 2, by omega⟩ |
                x.1 ∈ C₀ ⟨i.1, by omega⟩} := fun ℒ' hℒ'_sub hℒ'_card ↦ by
        set P' := chainPrefixUnion C₀ ⟨m' + 1 - 2, by omega⟩
        let C' : Fin m' → Set P' := fun i ↦ {x : P' | x.1 ∈ C₀ ⟨i.1, by omega⟩}
        have hh_eq := (hC₀.prefix_graded_height ⟨m' + 1 - 2, by omega⟩).2
        rw [← hh_eq] at hK_ge₀ hℒ'_sub hℒ'_card
        exact ih (hC₀.isTreePoset_prefix hP₀ _)
          (hC₀.prefix_graded_height ⟨m' + 1 - 2, by omega⟩).1 (isGradedChainCover_prefix hm_ge2 hC₀)
          hℱ₀_size hK_ge₀ hK_max₀ hℒ'_sub hℒ'_card
      obtain ⟨_, _, ⟨v, hv_mem, hv_ext⟩⟩ := hC₀.increment_interval_extremal
        ⟨m' + 1 - 1, by omega⟩ (by change 0 < m' + 1 - 1; omega)
      rcases hv_ext with hv_min | hv_max
      · exact exists_embedding_step_isMin hα.1 ha hn hP₀ hgrad₀ hm_ge2 hC₀
          (fun F hF ↦ (hℱ₀_size F hF).1) hK_ge₀ hK_max₀ hℒ₀_sub hℒ₀_card hv_mem hv_min ih_step
      · let ℱ_d := ℱ₀.image compl
        let ℒ_d := ℒ₀.image fun p ↦ (p.1.image compl, p.2.image compl)
        have hP_d : IsTreePoset P₀ᵒᵈ := (isTreePoset_dual_iff P₀).mpr hP₀
        have hgrad_d : IsGradedPoset P₀ᵒᵈ := (isGradedPoset_dual_iff P₀).mpr hgrad₀
        have hC_d := hC₀.dual
        have hh_d : posetHeight P₀ᵒᵈ = posetHeight P₀ := posetHeight_dual P₀
        have hℱ_d_size : ∀ F ∈ ℱ_d, α * (n : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - α) * (n : ℝ) :=
          fun F hF ↦ by
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hF
            rw [card_compl, Fintype.card_fin, Nat.cast_sub (card_finset_fin_le A)]
            exact ⟨by linarith [(hℱ₀_size A hA).2], by linarith [(hℱ₀_size A hA).1]⟩
        have hK_max_d : ∀ M : Finset (Finset (Fin n)),
            IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ ℱ_d) ≤ K := fun M hM ↦ by
          have hM_mc := isMaxChain_image_compl hM
          have hsub : (M ∩ ℱ_d).image compl ⊆ M.image compl ∩ ℱ₀ := fun X hX ↦ by
            obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX; obtain ⟨hYM, hYF⟩ := mem_inter.mp hY
            obtain ⟨A, hA, hAY⟩ := mem_image.mp hYF
            exact mem_inter.mpr ⟨mem_image_of_mem _ hYM,
              (compl_compl A ▸ hAY ▸ rfl : Yᶜ = A) ▸ hA⟩
          rw [← card_image_of_injective (M ∩ ℱ_d) compl_injective]
          exact (Finset.card_le_card hsub).trans (hK_max₀ _ hM_mc)
        have hℒ_d_sub : ℒ_d ⊆ markedChainsIn n (posetHeight P₀ᵒᵈ) a ℱ_d := fun q hq ↦ by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          obtain ⟨hmc, hsub⟩ := mem_markedChainsIn.mp (hℒ₀_sub hp)
          rw [mem_markedChainsIn, hh_d]
          exact ⟨compl_isMarkedChain hmc, Finset.image_subset_image hsub⟩
        have hℒ_d_inj : Function.Injective
            (fun p : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) ↦
              (p.1.image compl, p.2.image compl)) := fun p₁ p₂ h ↦
          Prod.ext (Finset.image_injective compl_injective (congrArg Prod.fst h))
            (Finset.image_injective compl_injective (congrArg Prod.snd h))
        have hℒ_d_card : ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
            ((K.choose (posetHeight P₀ᵒᵈ) : ℝ) ^ 2) *
            (((Nat.card P₀ᵒᵈ + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) ≤ (#ℒ_d : ℝ) := by
          rw [hh_d, show Nat.card P₀ᵒᵈ = Nat.card P₀ from Nat.card_congr OrderDual.ofDual,
            card_image_of_injective _ hℒ_d_inj]
          exact hℒ₀_card
        have hv_mem_d : OrderDual.toDual v ∈
            chainIncrement (fun i ↦ OrderDual.toDual '' C₀ i) ⟨m' + 1 - 1, by omega⟩ := by
          rw [mem_chainIncrement]; refine ⟨⟨v, (mem_chainIncrement.mp hv_mem).1, rfl⟩,
            fun i hi ⟨z, hzi, hzv⟩ ↦ (mem_chainIncrement.mp hv_mem).2 i hi
              ((OrderDual.toDual.injective hzv) ▸ hzi)⟩
        have hv_min_d : IsMin (OrderDual.toDual v) := fun _ hz ↦ hv_max hz
        have ih_d : ∀ ℒ' ⊆ markedChainsIn n (posetHeight P₀ᵒᵈ) a ℱ_d,
            ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
              ((K.choose (posetHeight P₀ᵒᵈ) : ℝ) ^ 2) *
              (((Nat.card (chainPrefixUnion (fun i ↦ OrderDual.toDual '' C₀ i)
                ⟨m' + 1 - 2, by omega⟩) + 1).choose 2 : ℕ) : ℝ) *
              (n.factorial : ℝ) ≤ (#ℒ' : ℝ) →
            ∃ π' : chainPrefixUnion (fun i ↦ OrderDual.toDual '' C₀ i)
                ⟨m' + 1 - 2, by omega⟩ → Finset (Fin n),
              Function.Injective π' ∧ Monotone π' ∧ (∀ x, π' x ∈ ℱ_d) ∧
              ∀ i : Fin m', ∃ p ∈ ℒ', (p.2 : Set (Finset (Fin n))) =
                π' '' {x : chainPrefixUnion (fun i ↦ OrderDual.toDual '' C₀ i)
                  ⟨m' + 1 - 2, by omega⟩ | x.1 ∈ (fun j ↦ OrderDual.toDual '' C₀ j)
                    ⟨i.1, by omega⟩} := fun ℒ' hℒ'_sub hℒ'_card ↦ by
          set P'_d := chainPrefixUnion (fun i ↦ OrderDual.toDual '' C₀ i) ⟨m' + 1 - 2, by omega⟩
          let C'_d : Fin m' → Set P'_d := fun i ↦
            {x : P'_d | x.1 ∈ OrderDual.toDual '' C₀ ⟨i.1, by omega⟩}
          have hh_eq := (hC_d.prefix_graded_height ⟨m' + 1 - 2, by omega⟩).2
          have hK_ge_d : 2 * posetHeight P'_d ≤ K := by rw [hh_eq, hh_d]; exact hK_ge₀
          rw [← hh_eq] at hℒ'_sub hℒ'_card
          exact ih (hC_d.isTreePoset_prefix hP_d _)
            (hC_d.prefix_graded_height ⟨m' + 1 - 2, by omega⟩).1
            (isGradedChainCover_prefix hm_ge2 hC_d) hℱ_d_size hK_ge_d hK_max_d hℒ'_sub hℒ'_card
        obtain ⟨π_d, hπ_d_inj, hπ_d_mono, hπ_d_mem, hπ_d_cov⟩ :=
          exists_embedding_step_isMin hα.1 ha hn hP_d hgrad_d hm_ge2 hC_d
            (fun F hF ↦ (hℱ_d_size F hF).1) (by rw [hh_d]; exact hK_ge₀) hK_max_d
            hℒ_d_sub hℒ_d_card hv_mem_d hv_min_d ih_d
        let π : P₀ → Finset (Fin n) := fun x ↦ (π_d (OrderDual.toDual x))ᶜ
        refine ⟨π, fun x₁ x₂ h ↦ OrderDual.toDual.injective (hπ_d_inj (compl_injective h)),
          fun x₁ x₂ h ↦ Finset.compl_subset_compl.mpr (hπ_d_mono h), fun x ↦ ?_, fun i ↦ ?_⟩
        · obtain ⟨A, hA, hA_eq⟩ := mem_image.mp (hπ_d_mem (OrderDual.toDual x))
          simpa [π, ← hA_eq] using hA
        · obtain ⟨q, hqℒd, hq_img⟩ := hπ_d_cov i
          obtain ⟨p, hpℒ₀, rfl⟩ := mem_image.mp hqℒd
          refine ⟨p, hpℒ₀, ?_⟩; ext X; simp only [Set.mem_image, π]
          constructor
          · intro hX
            have hXc : Xᶜ ∈ ((p.2.image compl : Finset _) : Set (Finset (Fin n))) :=
              mem_coe.mpr (mem_image.mpr ⟨X, mem_coe.mp hX, rfl⟩)
            rw [hq_img] at hXc; obtain ⟨y, ⟨z, hzC, rfl⟩, hyX⟩ := hXc
            exact ⟨z, hzC, compl_injective (by simpa using hyX)⟩
          · rintro ⟨z, hzC, rfl⟩
            have hz_img : π_d (OrderDual.toDual z) ∈
                ((p.2.image compl : Finset _) : Set (Finset (Fin n))) := by
              rw [hq_img]; exact ⟨OrderDual.toDual z, ⟨z, hzC, rfl⟩, rfl⟩
            obtain ⟨A, hA, hAz⟩ := mem_image.mp (mem_coe.mp hz_img)
            have hpi : (π_d (OrderDual.toDual z))ᶜ = A := by rw [← hAz, compl_compl]
            exact hpi ▸ hA

/-! ### Lemma 2.10 and Lemma 2.8 / 2.10 counterexample -/

/-- Marked-chain embedding: given a graded chain cover $\{C_0, \dots, C_{\ell - 1}\}$ of a
finite graded tree poset $P$ of height $k$, positive integers $a, n > 0$, $\alpha \in (0, 1/2)$,
a family $\mathcal{F} \subseteq 2^{[n]}$ whose members all have cardinality in
$[\alpha n, (1 - \alpha)n]$ and meeting every maximal chain of $2^{[n]}$ in at most $K \ge 2k$
sets, and a collection $\mathcal{L}$ of $(k, a)$-marked chains in $\mathcal{F}$ with
$|\mathcal{L}| \ge \frac{a! \alpha^{-a}}{n^a} \binom{K}{k}^2 \binom{|P| + 1}{2} n!$, there
exists an injective monotone map $\pi : P \to \mathcal{F}$ such that each $\pi(C_i)$ equals the
marker set of some pair in $\mathcal{L}$. -/
theorem exists_embedding_of_markedChains {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    {P : Type*} [PartialOrder P] [Finite P] (hP : IsTreePoset P) (hgrad : IsGradedPoset P)
    {ℓ : ℕ} {C : Fin ℓ → Set P} (hC : IsGradedChainCover P C)
    {ℱ : Finset (Finset (Fin n))}
    (hℱ_size : ∀ F ∈ ℱ, α * (n : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - α) * (n : ℝ))
    {K : ℕ} (hK_ge : 2 * posetHeight P ≤ K)
    (hK_max : ∀ M : Finset (Finset (Fin n)),
      IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ ℱ) ≤ K)
    {ℒ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))}
    (hℒ_sub : ℒ ⊆ markedChainsIn n (posetHeight P) a ℱ)
    (hℒ_card :
      ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
        ((K.choose (posetHeight P) : ℝ) ^ 2) *
        (((Nat.card P + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) ≤ (#ℒ : ℝ)) :
    ∃ π : P → Finset (Fin n),
      Function.Injective π ∧ Monotone π ∧ (∀ x : P, π x ∈ ℱ) ∧
      ∀ i : Fin ℓ, ∃ p ∈ ℒ, (p.2 : Set (Finset (Fin n))) = π '' C i :=
  exists_embedding_of_markedChains_aux hα ha hn ℓ hP hgrad hC hℱ_size hK_ge hK_max hℒ_sub hℒ_card

/-- Disjoint two-chain cover of `Fig2PathPoset` (`Order.NPoset`), sending `0` to
`{.of 0, .of 2}` and `1` to `{.of 1, .of 3}`. -/
def fig2DisjointCover : Fin 2 → Set Fig2PathPoset
  | 0 => {.of 0, .of 2}
  | 1 => {.of 1, .of 3}

@[simp]
lemma fig2DisjointCover_zero : fig2DisjointCover 0 = {.of 0, .of 2} := by rfl

@[simp]
lemma fig2DisjointCover_one : fig2DisjointCover 1 = {.of 1, .of 3} := by rfl

private lemma isMaxChain_fig2PathPoset_iff {C : Set Fig2PathPoset} :
    IsMaxChain (· ≤ ·) C ↔
      C = {.of 0, .of 2} ∨ C = {.of 1, .of 2} ∨ C = {.of 1, .of 3} := by
  have hmax1 : IsMaxChain (· ≤ ·) ({.of 0, .of 2} : Set Fig2PathPoset) := by
    refine ⟨fun a ha b hb hne ↦ ?_, fun T hT hsub ↦ Set.Subset.antisymm hsub fun z hz ↦ ?_⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
      · exact absurd rfl hne
    · rcases z with ⟨i⟩
      fin_cases i
      · exact Or.inl rfl
      · exfalso
        have h1 := hT (hsub (by simp : Order.NPoset.of 0 ∈ _)) hz (by decide)
        rcases h1 with h | h <;> exact absurd h (by decide)
      · exact Or.inr rfl
      · exfalso
        have h1 := hT (hsub (by simp : Order.NPoset.of 0 ∈ _)) hz (by decide)
        rcases h1 with h | h <;> exact absurd h (by decide)
  have hmax2 : IsMaxChain (· ≤ ·) ({.of 1, .of 2} : Set Fig2PathPoset) := by
    refine ⟨fun a ha b hb hne ↦ ?_, fun T hT hsub ↦ Set.Subset.antisymm hsub fun z hz ↦ ?_⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
      · exact absurd rfl hne
    · rcases z with ⟨i⟩
      fin_cases i
      · exfalso
        have h1 := hT (hsub (by simp : Order.NPoset.of 1 ∈ _)) hz (by decide)
        rcases h1 with h | h <;> exact absurd h (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have h1 := hT (hsub (by simp : Order.NPoset.of 2 ∈ _)) hz (by decide)
        rcases h1 with h | h <;> exact absurd h (by decide)
  have hmax3 : IsMaxChain (· ≤ ·) ({.of 1, .of 3} : Set Fig2PathPoset) := by
    refine ⟨fun a ha b hb hne ↦ ?_, fun T hT hsub ↦ Set.Subset.antisymm hsub fun z hz ↦ ?_⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
      · exact absurd rfl hne
    · rcases z with ⟨i⟩
      fin_cases i
      · exfalso
        have h1 := hT (hsub (by simp : Order.NPoset.of 3 ∈ _)) hz (by decide)
        rcases h1 with h | h <;> exact absurd h (by decide)
      · exact Or.inl rfl
      · exfalso
        have h1 := hT (hsub (by simp : Order.NPoset.of 3 ∈ _)) hz (by decide)
        rcases h1 with h | h <;> exact absurd h (by decide)
      · exact Or.inr rfl
  refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (· ▸ hmax1) (fun h ↦ h.elim (· ▸ hmax2) (· ▸ hmax3))⟩
  by_cases h0 : Order.NPoset.of 0 ∈ C
  · refine Or.inl ((hmax1.2 hC.1 fun z hz ↦ ?_).symm)
    rcases hz with rfl | rfl
    · exact h0
    · have hCins : IsChain (· ≤ ·) (insert (.of 2) C) := hC.1.insert fun y hy hne ↦ by
        rcases eq_or_ne y (.of 0) with rfl | hy0
        · exact Or.inr (by decide)
        · have hy_comp := hC.1 h0 hy (Ne.symm hy0)
          exfalso
          rcases y with ⟨i⟩
          fin_cases i
          · exact hy0 rfl
          · rcases hy_comp with h | h <;> exact absurd h (by decide)
          · exact hne rfl
          · rcases hy_comp with h | h <;> exact absurd h (by decide)
      exact (hC.2 hCins (Set.subset_insert _ C)) ▸ Set.mem_insert (.of 2) C
  · by_cases h3 : Order.NPoset.of 3 ∈ C
    · refine Or.inr (Or.inr ((hmax3.2 hC.1 fun z hz ↦ ?_).symm))
      rcases hz with rfl | rfl
      · have hCins : IsChain (· ≤ ·) (insert (.of 1) C) := hC.1.insert fun y hy hne ↦ by
          rcases eq_or_ne y (.of 3) with rfl | hy3
          · exact Or.inl (by decide)
          · have hy_comp := hC.1 h3 hy (Ne.symm hy3)
            exfalso
            rcases y with ⟨i⟩
            fin_cases i
            · rcases hy_comp with h | h <;> exact absurd h (by decide)
            · exact hne rfl
            · rcases hy_comp with h | h <;> exact absurd h (by decide)
            · exact hy3 rfl
        exact (hC.2 hCins (Set.subset_insert _ C)) ▸ Set.mem_insert (.of 1) C
      · exact h3
    · refine Or.inr (Or.inl (hC.2 hmax2.1 fun z hz ↦ ?_))
      rcases z with ⟨i⟩
      fin_cases i
      · exact False.elim (h0 hz)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (h3 hz)

/-- Counterexample showing that a verbatim maximal-chain cover without the nonempty-difference
requirement can have an empty complement outside its increment: on the graded height-$2$ tree
poset `Fig2PathPoset` (`Order.NPoset`), `fig2DisjointCover` partitions the poset into two
maximal chains whose prefix unions are graded of height $2$, whose increments are nonempty
extremal intervals, and whose complements outside each increment lie in an earlier chain, yet
`fig2DisjointCover 1 \ chainIncrement fig2DisjointCover 1 = ∅`. -/
theorem fig2DisjointCover_counterexample :
    IsTreePoset Fig2PathPoset ∧
    IsGradedPoset Fig2PathPoset ∧
    posetHeight Fig2PathPoset = 2 ∧
    (∀ i : Fin 2, IsMaxChain (· ≤ ·) (fig2DisjointCover i)) ∧
    (∀ j : Fin 2, IsGradedPoset (chainPrefixUnion fig2DisjointCover j) ∧
      posetHeight (chainPrefixUnion fig2DisjointCover j) = posetHeight Fig2PathPoset) ∧
    (⋃ i : Fin 2, fig2DisjointCover i) = Set.univ ∧
    (∀ j : Fin 2, 0 < j.1 →
      (chainIncrement fig2DisjointCover j).Nonempty ∧
      (∃ a b : Fig2PathPoset, chainIncrement fig2DisjointCover j = Set.Icc a b) ∧
      (∃ v ∈ chainIncrement fig2DisjointCover j, IsMin v ∨ IsMax v)) ∧
    (∀ j : Fin 2, 0 < j.1 →
      ∃ i : Fin 2, i < j ∧
        fig2DisjointCover j \ chainIncrement fig2DisjointCover j ⊆ fig2DisjointCover i) ∧
    fig2DisjointCover 1 \ chainIncrement fig2DisjointCover 1 = ∅ := by
  have hpair_ncard : ∀ {a b : Fig2PathPoset}, a ≠ b → ({a, b} : Set Fig2PathPoset).ncard = 2 :=
    fun hne ↦ Set.ncard_pair hne
  have hmax_ncard : ∀ C : Set Fig2PathPoset, IsMaxChain (· ≤ ·) C → C.ncard = 2 := by
    intro C hC
    rcases isMaxChain_fig2PathPoset_iff.mp hC with rfl | rfl | rfl
    · exact hpair_ncard (by decide)
    · exact hpair_ncard (by decide)
    · exact hpair_ncard (by decide)
  have hgrad : IsGradedPoset Fig2PathPoset := isGradedPoset_def Fig2PathPoset ▸ fun C₁ C₂ h₁ h₂ ↦
    (hmax_ncard C₁ h₁).trans (hmax_ncard C₂ h₂).symm
  have hht : posetHeight Fig2PathPoset = 2 :=
    let ⟨C, hC, hCc⟩ := exists_isMaxChain_ncard_eq_posetHeight Fig2PathPoset
    hCc.symm.trans (hmax_ncard C hC)
  have hcov : ∀ i : Fin 2, IsMaxChain (· ≤ ·) (fig2DisjointCover i) := fun i ↦ by
    fin_cases i
    · exact isMaxChain_fig2PathPoset_iff.mpr (Or.inl rfl)
    · exact isMaxChain_fig2PathPoset_iff.mpr (Or.inr (Or.inr rfl))
  have hp0 : chainPrefixUnion fig2DisjointCover 0 = {.of 0, .of 2} := by
    ext z; simp only [mem_chainPrefixUnion, Fin.le_zero_iff, exists_eq_left,
      fig2DisjointCover_zero]
  have hp1 : chainPrefixUnion fig2DisjointCover 1 = Set.univ := by
    ext z; simp only [mem_chainPrefixUnion, Set.mem_univ, iff_true]
    rcases z with ⟨i⟩
    fin_cases i
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩
  have hinc1 : chainIncrement fig2DisjointCover 1 = {.of 1, .of 3} := by
    ext z; simp only [mem_chainIncrement, fig2DisjointCover_one]
    constructor
    · exact fun h ↦ h.1
    · intro hz; refine ⟨hz, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Fin.ext (by have := hi; omega)
      rcases hz with rfl | rfl <;> simp
  refine ⟨isTreePoset_fig2PathPoset, hgrad, hht, hcov, fun j ↦ ?_, ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_, ?_⟩
  · fin_cases j <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hp0]
      let e₀ : Fin 2 ≃o ({.of 0, .of 2} : Set Fig2PathPoset) :=
        { toFun := fun | 0 => ⟨.of 0, by simp⟩ | 1 => ⟨.of 2, by simp⟩
          invFun := fun z ↦ if z.1 = .of 0 then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> decide
          right_inv := fun ⟨z, hz⟩ ↦ by rcases hz with rfl | rfl <;> decide
          map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
      refine ⟨(OrderIso.isGradedPoset_iff e₀).mp (isGradedPoset_of_linearOrder _),
        (OrderIso.posetHeight_eq e₀).symm.trans ((posetHeight_fin 2).trans hht.symm)⟩
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hp1]
      let e₁ : (Set.univ : Set Fig2PathPoset) ≃o Fig2PathPoset :=
        { toFun := Subtype.val, invFun := fun z ↦ ⟨z, trivial⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact ⟨(OrderIso.isGradedPoset_iff e₁).mpr hgrad, OrderIso.posetHeight_eq e₁⟩
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases z with ⟨i⟩
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · obtain rfl : j = 1 := Fin.ext (by have := j.2; omega)
    rw [hinc1]
    refine ⟨⟨.of 1, by simp⟩,
      ⟨.of 1, .of 3, by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
        rcases z with ⟨i⟩
        fin_cases i <;> decide⟩,
      ⟨.of 1, by simp, Or.inl fun y hy ↦ by
        revert hy; rcases y with ⟨i⟩; fin_cases i <;> decide⟩⟩
  · obtain rfl : j = 1 := Fin.ext (by have := j.2; omega)
    rw [hinc1, fig2DisjointCover_one, Set.sdiff_self]
    exact ⟨0, by decide, Set.empty_subset _⟩
  · rw [hinc1, fig2DisjointCover_one, Set.sdiff_self]

/-- Unconditional non-degenerate joint-hypothesis witness for `exists_embedding_of_markedChains`:
on the $2$-element graded tree poset `Fin 2` with single-chain cover `C 0 = Set.univ`, parameters
$\alpha = 1 / 4$, $a = 1$, $n = 1000$, $K = 4$, central two-layer family
$\mathcal{F} = \binom{[1000]}{500} \cup \binom{[1000]}{501}$, and all $(2, 1)$-marked chains
$\mathcal{L}$ in $\mathcal{F}$, all hypotheses of `exists_embedding_of_markedChains` hold
simultaneously with `Nontrivial P`, `ℱ.Nonempty`, and `ℒ.Nonempty`. -/
theorem exists_embedding_of_markedChains_witness :
    ∃ (α : ℝ) (a n : ℕ) (P : Type) (_ : PartialOrder P) (_ : Finite P)
      (ℓ : ℕ) (C : Fin ℓ → Set P) (ℱ : Finset (Finset (Fin n))) (K : ℕ)
      (ℒ : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n)))),
      Nontrivial P ∧ ℱ.Nonempty ∧ ℒ.Nonempty ∧
      α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < a ∧ 0 < n ∧
      IsTreePoset P ∧ IsGradedPoset P ∧ IsGradedChainCover P C ∧
      (∀ F ∈ ℱ, α * (n : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - α) * (n : ℝ)) ∧
      2 * posetHeight P ≤ K ∧
      (∀ M : Finset (Finset (Fin n)),
        IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin n))) → #(M ∩ ℱ) ≤ K) ∧
      ℒ ⊆ markedChainsIn n (posetHeight P) a ℱ ∧
      ((a.factorial : ℝ) * α ^ (-(a : ℝ)) / (n : ℝ) ^ a) *
        ((K.choose (posetHeight P) : ℝ) ^ 2) *
        (((Nat.card P + 1).choose 2 : ℕ) : ℝ) * (n.factorial : ℝ) ≤ (#ℒ : ℝ) := by
  let C : Fin 1 → Set (Fin 2) := fun _ ↦ Set.univ
  generalize hℱ_def : consecutiveLayers 1000 500 2 = ℱ
  generalize hℒ_def : markedChainsIn 1000 2 1 ℱ = ℒ
  have hP : IsTreePoset (Fin 2) := by
    rw [isTreePoset_def, show SimpleGraph.hasse (Fin 2) = SimpleGraph.pathGraph 2 by
      ext u v; fin_cases u <;> fin_cases v <;> decide]
    exact SimpleGraph.isTree_pathGraph_add_one 1
  have hgrad : IsGradedPoset (Fin 2) := isGradedPoset_of_linearOrder (Fin 2)
  have hC : IsGradedChainCover (Fin 2) C := by
    let e : (Set.univ : Set (Fin 2)) ≃o Fin 2 :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, trivial⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine ⟨le_rfl, fun _ ↦ ⟨fun _ _ _ _ _ ↦ le_total _ _,
      fun _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩, fun j ↦ ?_,
      Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩,
      fun _ hj ↦ by omega, fun _ hj ↦ by omega⟩
    rw [Set.eq_univ_iff_forall.mpr fun x ↦ mem_chainPrefixUnion.mpr ⟨0, by omega, trivial⟩]
    exact ⟨(OrderIso.isGradedPoset_iff e).mpr hgrad, OrderIso.posetHeight_eq e⟩
  have hℱ_size : ∀ F ∈ ℱ,
      (1 / 4 : ℝ) * (1000 : ℝ) ≤ (#F : ℝ) ∧ (#F : ℝ) ≤ (1 - 1 / 4 : ℝ) * (1000 : ℝ) := by
    intro F hF
    rw [← hℱ_def] at hF
    obtain ⟨hlo, hhi⟩ := mem_consecutiveLayers.mp hF
    have hloR : (500 : ℝ) ≤ (#F : ℝ) := by exact_mod_cast hlo
    have hhiR : (#F : ℝ) ≤ (501 : ℝ) := by exact_mod_cast (by omega : #F ≤ 501)
    constructor <;> linarith
  have hK_max : ∀ M : Finset (Finset (Fin 1000)),
      IsMaxChain (· ⊆ ·) (M : Set (Finset (Fin 1000))) → #(M ∩ ℱ) ≤ 4 := by
    intro M hM
    have hinj : Set.InjOn Finset.card ((M ∩ ℱ : Finset _) : Set (Finset (Fin 1000))) := by
      intro A hA B hB hcard
      rw [mem_coe, mem_inter] at hA hB
      by_contra hne
      rcases hM.1 (mem_coe.mpr hA.1) (mem_coe.mpr hB.1) hne with hsub | hsub
      · exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
      · exact hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    have hsub_pair : (M ∩ ℱ).image Finset.card ⊆ ({500, 501} : Finset ℕ) := by
      intro c hc
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hc
      have hAℱ := (mem_inter.mp hA).2
      rw [← hℱ_def] at hAℱ
      obtain ⟨h1, h2⟩ := mem_consecutiveLayers.mp hAℱ
      simp only [mem_insert, mem_singleton]
      omega
    have hcard_le : #(M ∩ ℱ) ≤ #({500, 501} : Finset ℕ) := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub_pair
    exact hcard_le.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hℱ_card : #ℱ = (1000 : ℕ).choose 500 + (1000 : ℕ).choose 501 := by
    rw [← hℱ_def, card_consecutiveLayers, Finset.sum_range_succ, Finset.sum_range_one]
  have hchoose_rel :
      ((1000 : ℕ).choose 501 : ℝ) * 501 = ((1000 : ℕ).choose 500 : ℝ) * 500 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq 1000 500)
    rw [Nat.cast_mul, Nat.cast_mul, show ((500 + 1 : ℕ) : ℝ) = 501 by norm_num,
      show ((1000 - 500 : ℕ) : ℝ) = 500 by norm_num] at h
    exact h
  have hc500_pos : (0 : ℝ) < ((1000 : ℕ).choose 500 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : 500 ≤ 1000))
  have hℱ_gt :
      ((((2 - 1) * 1 : ℕ) : ℝ) + (499 / 501 : ℝ)) *
        ((1000 : ℕ).choose (1000 / 2) : ℝ) < (#ℱ : ℝ) := by
    have hℱR : (#ℱ : ℝ) = ((1000 : ℕ).choose 500 : ℝ) + ((1000 : ℕ).choose 501 : ℝ) := by
      exact_mod_cast hℱ_card
    have hhalf : ((1000 : ℕ).choose (1000 / 2) : ℝ) = ((1000 : ℕ).choose 500 : ℝ) := by
      rw [show 1000 / 2 = 500 by omega]
    rw [hℱR, hhalf]
    linarith
  have hℒ_ge : ((499 / 501 : ℝ) / 2) * ((1000 : ℕ).factorial : ℝ) ≤ (#ℒ : ℝ) := by
    rw [← hℒ_def]
    exact card_markedChainsIn_ge (by omega : 0 < 2) Nat.one_pos
      (by norm_num : (0 : ℝ) < 499 / 501) hℱ_gt
  have hfact_pos : (0 : ℝ) < ((1000 : ℕ).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos 1000)
  have hℒ_card :
      (((1 : ℕ).factorial : ℝ) * (1 / 4 : ℝ) ^ (-((1 : ℕ) : ℝ)) / ((1000 : ℕ) : ℝ) ^ 1) *
        (((4 : ℕ).choose (posetHeight (Fin 2)) : ℝ) ^ 2) *
        (((Nat.card (Fin 2) + 1).choose 2 : ℕ) : ℝ) * ((1000 : ℕ).factorial : ℝ) ≤ (#ℒ : ℝ) := by
    have hch42 : (4 : ℕ).choose (posetHeight (Fin 2)) = 6 := by
      rw [posetHeight_fin]
      decide
    have hch32 : (Nat.card (Fin 2) + 1).choose 2 = 3 := by
      rw [Nat.card_fin]
      decide
    rw [hch42, hch32]
    have hcoef :
        (((1 : ℕ).factorial : ℝ) * (1 / 4 : ℝ) ^ (-((1 : ℕ) : ℝ)) / ((1000 : ℕ) : ℝ) ^ 1) *
          (((6 : ℕ) : ℝ) ^ 2) * ((3 : ℕ) : ℝ) ≤ (499 / 501 : ℝ) / 2 := by
      norm_num
    exact (mul_le_mul_of_nonneg_right hcoef hfact_pos.le).trans hℒ_ge
  have hℱ_ne : ℱ.Nonempty := by
    rw [← Finset.card_pos]
    exact Nat.cast_pos.mp (lt_trans (by positivity) hℱ_gt)
  have hℒ_ne : ℒ.Nonempty := by
    rw [← Finset.card_pos]
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hℒ_ge)
  exact ⟨1 / 4, 1, 1000, Fin 2, inferInstance, inferInstance, 1, C, ℱ, 4, ℒ,
    inferInstance, hℱ_ne, hℒ_ne, ⟨by norm_num, by norm_num⟩, Nat.one_pos, by omega,
    hP, hgrad, hC, hℱ_size, by simp, hK_max, by simp [← hℒ_def], hℒ_card⟩

end Papers.arxiv_2405_09635

