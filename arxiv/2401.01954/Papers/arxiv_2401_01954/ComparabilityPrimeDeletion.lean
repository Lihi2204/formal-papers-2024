module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.ComparabilityPrimeGraphs
public import Papers.arxiv_2401_01954.ComparabilityPrimeExtension
public import Papers.arxiv_2401_01954.ComparabilityPrimeExtensionStep

/-!
# Schmerl–Trotter Prime Vertex-Deletion Lemma

This module proves the Schmerl–Trotter vertex-deletion lemma for finite prime simple graphs:
every finite simple graph $G$ on $|V| \ge 6$ vertices having no nontrivial proper autonomous set
(module) contains either a single vertex $v$ or a pair of distinct vertices $\{u, v\}$ whose
deletion leaves a prime induced subgraph.

## Main declarations

- `Papers.arxiv_2401_01954.exists_prime_extension`: extending a prime induced subgraph of
  cardinality $4 \le |U| \le |V| - 2$ by one or two vertices.

## Source correspondence

- Supporting order-theoretic ingredient for Section 2 (`paper.tex`,
  line 94) and Section 4.2 (`paper.tex`, line 341): $\mathcal{R}^p(G) = k \iff \dim(P_G) = k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section PrimeDeletion

/-- **Prime extension lemma**: if `G` has no module of cardinality `2 ≤ |S| ≤ |W| - 2`, then
every prime set `U` of cardinality `4 ≤ |U| ≤ |W| - 2` can be extended to a prime set `U'` of
cardinality `|U| + 1` or `|U| + 2`. -/
lemma exists_prime_extension {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hnot_mod_W : ∀ S : Set W,
      2 ≤ S.ncard →
      S.ncard ≤ Fintype.card W - 2 →
      IsModule G S → False)
    (U : Set W)
    (hU4 : 4 ≤ U.ncard)
    (hUle : U.ncard ≤ Fintype.card W - 2)
    (hU : IsPrimeSet G U) :
    ∃ U' : Set W,
      (U'.ncard = U.ncard + 1 ∨ U'.ncard = U.ncard + 2) ∧
      IsPrimeSet G U' := by
  classical
  have hncard_W : ∀ S : Set W, S.ncard = (Finset.univ.filter (· ∈ S)).card := fun S ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
  have hnot_mod_W : ∀ S : Set W,
      2 ≤ (Finset.univ.filter (· ∈ S)).card →
      (Finset.univ.filter (· ∈ S)).card ≤ Fintype.card W - 2 →
      IsModule G S → False := fun S h2 hle hmod ↦
    hnot_mod_W S (by rw [hncard_W]; exact h2) (by rw [hncard_W]; exact hle) hmod
  have hU4_fin : 4 ≤ (Finset.univ.filter (· ∈ U)).card := by rw [← hncard_W]; exact hU4
  have hUle_fin : (Finset.univ.filter (· ∈ U)).card ≤ Fintype.card W - 2 := by
    rw [← hncard_W]; exact hUle
  clear hU4 hUle
  by_contra hno_ext
  push Not at hno_ext
  have hcard_congr : ∀ {S₁ S₂ : Set W} {inst1 : DecidablePred (· ∈ S₁)} {inst2 : DecidablePred (·
    ∈ S₂)},
      S₁ = S₂ →
      @Finset.card W (@Finset.filter W (· ∈ S₁) inst1 Finset.univ) =
      @Finset.card W (@Finset.filter W (· ∈ S₂) inst2 Finset.univ) := by
    intro S₁ S₂ inst1 inst2 h; subst h; congr 1; ext x; simp
  have hno_ext2 : ∀ U' : Set W,
      (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 2 →
      ¬ IsPrimeSet G U' := fun U' hcard ↦
    hno_ext U' (Or.inr (by rw [hncard_W, hncard_W]; exact hcard))
  have hno_ext : ∀ U' : Set W,
      (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 1 →
      ¬ IsPrimeSet G U' := fun U' hcard ↦
    hno_ext U' (Or.inl (by rw [hncard_W, hncard_W]; exact hcard))
  let T : U → Set W := fun u ↦ {z : W | ∀ x ∈ U, x ≠ u.1 → (G.Adj z x ↔ G.Adj u.1 x)}
  have hu_mem_T : ∀ u : U, u.1 ∈ T u := fun u _ _ _ ↦ Iff.rfl
  have hT_disj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → ∀ z : W, z ∈ T u₁ → z ∈ T u₂ → False := by
    intro u₁ u₂ hne z hz₁ hz₂
    refine not_twins_in_primeSet (by rw [hncard_W]; omega) hU u₁.2 u₂.2
      (fun h ↦ hne (Subtype.ext h)) fun x hx hx₁ hx₂ ↦ ?_
    simpa [G.adj_comm] using (hz₁ x hx hx₁).symm.trans (hz₂ x hx hx₂)
  have hT_not_U_other : ∀ {u : U} {x : W}, x ∈ T u → x ∈ U → x = u.1 := by
    intro u x hxT hxU
    by_contra hxu
    exact hT_disj (fun h ↦ hxu (congrArg Subtype.val h).symm) x hxT (hu_mem_T ⟨x, hxU⟩)
  have hcard_ins : ∀ (S : Set W) (z : W), z ∉ S →
      (Finset.univ.filter (· ∈ (S ∪ {z} : Set W))).card = (Finset.univ.filter (· ∈ S)).card +
      1 := by
    intro S z hzS
    have heq : Finset.univ.filter (· ∈ (S ∪ {z} : Set W)) = insert z (Finset.univ.filter (· ∈
      S)) := by
      ext w; simp
    rw [heq, Finset.card_insert_of_notMem (by simp [hzS])]
  have hcard_swap : ∀ (S : Set W) (u x : W), u ∈ S → x ∉ S →
      (Finset.univ.filter (· ∈ ((S \ {u}) ∪ {x} : Set W))).card = (Finset.univ.filter (· ∈
      S)).card := by
    intro S u x huS hxS
    have heq : Finset.univ.filter (· ∈ ((S \ {u}) ∪ {x} : Set W)) =
        insert x ((Finset.univ.filter (· ∈ S)).erase u) := by
      ext w; simp [and_comm]
    rw [heq, Finset.card_insert_of_notMem (by simp [hxS]),
      Finset.card_erase_of_mem (s := Finset.univ.filter (· ∈ S))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩)]
    have hpos : 0 < (Finset.univ.filter (· ∈ S)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩⟩
    omega
  by_cases hT_all_mod :
      ∀ (u : U) (x : W), x ∈ T u → ∀ (y : W), y ∈ T u → ∀ (z : W), z ∉ T u →
        (G.Adj z x ↔ G.Adj z y)
  · have hT_sing : ∀ (u : U) (x : W), x ∈ T u → x = u.1 := by
      intro u x hxT
      by_contra hxu
      have hT_mod : IsModule G (T u) := by
        intro z hz
        by_cases hzu : G.Adj z u.1
        · left; intro w hw; exact (hT_all_mod u w hw u.1 (hu_mem_T u) z hz).mpr hzu
        · right; intro w hw hzw; exact hzu ((hT_all_mod u w hw u.1 (hu_mem_T u) z hz).mp hzw)
      have hT2 : 2 ≤ (Finset.univ.filter (· ∈ T u)).card := by
        have hsub : ({u.1, x} : Finset W) ⊆ Finset.univ.filter (· ∈ T u) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hw with rfl | rfl
          · exact hu_mem_T u
          · exact hxT
        calc 2 = ({u.1, x} : Finset W).card := (Finset.card_pair (Ne.symm hxu)).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hT_le : (Finset.univ.filter (· ∈ T u)).card ≤ Fintype.card W - 2 := by
        have hsub : Finset.univ.filter (· ∈ T u) ⊆
            Finset.univ \ ((Finset.univ.filter (· ∈ U)).erase u.1) := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_erase] at hw ⊢
          exact fun h ↦ h.1 (hT_not_U_other hw h.2)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_erase_of_mem (s := Finset.univ.filter (· ∈ U))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2⟩),
          Finset.card_univ] at hle
        omega
      exact hnot_mod_W (T u) (hT2.trans_eq (hcard_congr rfl))
        ((hcard_congr rfl).trans_le hT_le) hT_mod
    refine hnot_mod_W U (by omega) hUle_fin fun z hzU ↦ ?_
    have hnot_pr : ¬ IsPrimeSet G (insert z U) := by
      rw [← Set.union_singleton]
      exact hno_ext (U ∪ {z}) ((hcard_congr rfl).trans (hcard_ins U z hzU))
    rcases not_isPrimeSet_insert hU hzU hnot_pr with hall | hnone | ⟨w, hwU, htwin⟩
    · exact Or.inl hall
    · exact Or.inr hnone
    · exact absurd (hT_sing ⟨w, hwU⟩ z htwin) (fun h ↦ hzU (h ▸ hwU))
  · push Not at hT_all_mod
    obtain ⟨u, x, hxT, y, hyT, z, hzT, hndiff⟩ := hT_all_mod
    have hndiff₀ : ¬ (G.Adj z x ↔ G.Adj z y) := fun heq ↦
      hndiff.elim (fun h ↦ h.2 (heq.mp h.1)) (fun h ↦ h.1 (heq.mpr h.2))
    have hxy : x ≠ y := fun h ↦ hndiff₀ (h ▸ Iff.rfl)
    have hzx_ne : z ≠ x := fun h ↦ hzT (h ▸ hxT)
    have hzy_ne : z ≠ y := fun h ↦ hzT (h ▸ hyT)
    have hzU : z ∉ U := by
      intro hzU
      by_cases hzu : z = u.1
      · exact hzT (hzu ▸ hu_mem_T u)
      · exact hndiff₀ ((G.adj_comm z x).trans
          ((hxT z hzU hzu).trans ((hyT z hzU hzu).symm.trans (G.adj_comm y z))))
    have h_step_ne : ∀ (x y : W), x ∈ T u → y ∈ T u → x ≠ u.1 → x ≠ y →
        ¬ (G.Adj z x ↔ G.Adj z y) → False := by
      intro x y hxT hyT hxu hxy hndiff
      have hxU : x ∉ U := fun hxU ↦ hxu (hT_not_U_other hxT hxU)
      have hz_ne_x : z ≠ x := fun h ↦ hzT (h ▸ hxT)
      have hz_ne_y : z ≠ y := fun h ↦ hzT (h ▸ hyT)
      let Ux : Set W := (U \ {u.1}) ∪ {x}
      let Uy : Set W := (U \ {u.1}) ∪ {y}
      have hUx_card : (Finset.univ.filter (· ∈ Ux)).card = (Finset.univ.filter (· ∈ U)).card :=
        hcard_swap U u.1 x u.2 hxU
      have hUx_prime : IsPrimeSet G Ux := isPrimeSet_swap_vertex hU u.2 hxU hxT
      have hUy_eq_or_swap : Uy = U ∨ (y ∉ U) := by
        by_cases hyu : y = u.1
        · left; ext w; simp only [Uy, hyu, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨by rintro (⟨hw, _⟩ | rfl)
                    · exact hw
                    · exact u.2,
            fun hw ↦ by
              by_cases hwu : w = u.1
              · exact Or.inr hwu
              · exact Or.inl ⟨hw, hwu⟩⟩
        · right; exact fun hyU ↦ hyu (hT_not_U_other hyT hyU)
      have hUy_card : (Finset.univ.filter (· ∈ Uy)).card = (Finset.univ.filter (· ∈ U)).card := by
        rcases hUy_eq_or_swap with hUyU | hyU
        · exact hcard_congr hUyU
        · exact hcard_swap U u.1 y u.2 hyU
      have hUy_prime : IsPrimeSet G Uy := by
        rcases hUy_eq_or_swap with hUyU | hyU
        · rw [hUyU]; exact hU
        · exact isPrimeSet_swap_vertex hU u.2 hyU hyT
      have hzUx : z ∉ Ux := by
        rintro (⟨hzU', _⟩ | rfl)
        · exact hzU hzU'
        · exact hz_ne_x rfl
      have hzUy : z ∉ Uy := by
        rintro (⟨hzU', _⟩ | rfl)
        · exact hzU hzU'
        · exact hz_ne_y rfl
      have hnot_Uxz : ¬ IsPrimeSet G (insert z Ux) := by
        rw [← Set.union_singleton]
        exact hno_ext (Ux ∪ {z})
          (((hcard_congr rfl).trans (hcard_ins Ux z hzUx)).trans
            (congrArg (· + 1) ((hcard_congr rfl).trans hUx_card)))
      have hnot_Uyz : ¬ IsPrimeSet G (insert z Uy) := by
        rw [← Set.union_singleton]
        exact hno_ext (Uy ∪ {z})
          (((hcard_congr rfl).trans (hcard_ins Uy z hzUy)).trans
            (congrArg (· + 1) ((hcard_congr rfl).trans hUy_card)))
      have hcrit_x := not_isPrimeSet_insert hUx_prime hzUx hnot_Uxz
      have hcrit_y := not_isPrimeSet_insert hUy_prime hzUy hnot_Uyz
      have hx_agrees : ∀ v ∈ U, v ≠ u.1 → (G.Adj x v ↔ G.Adj u.1 v) := hxT
      have hy_agrees : ∀ v ∈ U, v ≠ u.1 → (G.Adj y v ↔ G.Adj u.1 v) := hyT
      have hex_v₁ : ∃ v₁ ∈ U, v₁ ≠ u.1 := by
        obtain ⟨a, haU, hau, _⟩ := (not_uniform_in_primeSet (by rw [hncard_W]; omega) hU u.2).1
        exact ⟨a, haU, hau⟩
      obtain ⟨v₁, hv₁U, hv₁u⟩ := hex_v₁
      have hnot_twin_x : ¬ ∀ v ∈ Ux, v ≠ x → (G.Adj z v ↔ G.Adj x v) := by
        intro htw
        apply hzT
        intro v hvU hvu
        have hvUx : v ∈ Ux := Or.inl ⟨hvU, hvu⟩
        have hvx : v ≠ x := fun h ↦ hxU (h ▸ hvU)
        exact (htw v hvUx hvx).trans (hx_agrees v hvU hvu)
      have hy_eq_or_not : y = u.1 ∨ y ∉ U :=
        hUy_eq_or_swap.imp (fun hUyU ↦ hT_not_U_other hyT (by rw [← hUyU]; exact Or.inr rfl)) id
      have hnot_twin_y : ¬ ∀ v ∈ Uy, v ≠ y → (G.Adj z v ↔ G.Adj y v) := by
        intro htw
        apply hzT
        intro v hvU hvu
        have hvUy : v ∈ Uy := Or.inl ⟨hvU, hvu⟩
        have hvy : v ≠ y := fun h ↦
          hy_eq_or_not.elim (fun hyu ↦ hvu (h.trans hyu)) (fun hyU ↦ hyU (h ▸ hvU))
        exact (htw v hvUy hvy).trans (hy_agrees v hvU hvu)
      have hunif_plus_twin : ∀ (w₂ : W), w₂ ∈ U → w₂ ≠ u.1 →
          (∀ v ∈ U, v ≠ u.1 → (G.Adj z v ↔ G.Adj z x)) →
          (∀ v ∈ Uy, v ≠ w₂ → (G.Adj z v ↔ G.Adj w₂ v)) → False :=
        fun w₂ hw₂U hw₂u hzunif hztw₂ ↦
          prime_extension_unif_plus_twin G U (by rw [hncard_W]; exact hU4_fin) hU
            (fun U' hc ↦ hno_ext U' (by rw [← hncard_W, ← hncard_W]; exact hc))
            (fun U' hc ↦ hno_ext2 U' (by rw [← hncard_W, ← hncard_W]; exact hc))
            u z hzU x y Uy rfl (by rw [hncard_W, hncard_W]; exact (hcard_congr rfl).trans hUy_card)
              hUy_prime hzUy
            hxU hz_ne_x hz_ne_y hxy hndiff
            hx_agrees hy_agrees hy_eq_or_not w₂ hw₂U hw₂u hzunif hztw₂
      -- Symmetric wrapper when z is uniform on U \ {u.1} with value (G.Adj z y) and twin of w₁ on
      -- Ux \ {w₁}
      have htwin_plus_unif : ∀ (w₁ : W), w₁ ∈ U → w₁ ≠ u.1 →
          (∀ v ∈ Ux, v ≠ w₁ → (G.Adj z v ↔ G.Adj w₁ v)) →
          (∀ v ∈ U, v ≠ u.1 → (G.Adj z v ↔ G.Adj z y)) → False := by
        intro w₁ hw₁U hw₁u hztw₁ hzunif_y
        have hw₁_unif_rest : ∀ v ∈ U, v ≠ u.1 → v ≠ w₁ → (G.Adj w₁ v ↔ G.Adj z y) := by
          intro v hvU hvu hvw₁
          exact (hztw₁ v (Or.inl ⟨hvU, hvu⟩) hvw₁).symm.trans (hzunif_y v hvU hvu)
        have hw₁_u_opp : ¬ (G.Adj w₁ u.1 ↔ G.Adj z y) := by
          intro heq
          have hxUx : x ∈ Ux := Or.inr rfl
          have hxw₁ : x ≠ w₁ := fun h ↦ hxU (h ▸ hw₁U)
          have hzx : G.Adj z x ↔ G.Adj z y := by
            calc G.Adj z x ↔ G.Adj w₁ x := hztw₁ x hxUx hxw₁
              _ ↔ G.Adj w₁ u.1 := by simpa [adj_comm] using hx_agrees w₁ hw₁U hw₁u
              _ ↔ G.Adj z y := heq
          exact hndiff hzx
        -- Now (U \ {u.1, w₁}) ∪ {x, y, z} has size |U| + 1 and is prime!
        have hw₁Ux : w₁ ∈ Ux := Or.inl ⟨hw₁U, hw₁u⟩
        let U'' : Set W := (Ux \ {w₁}) ∪ {z}
        have hU''_prime : IsPrimeSet G U'' := isPrimeSet_swap_vertex hUx_prime hw₁Ux hzUx hztw₁
        have hU''_card : (Finset.univ.filter (· ∈ U'')).card = (Finset.univ.filter (· ∈ U)).card :=
          ((hcard_congr rfl).trans (hcard_swap Ux w₁ z hw₁Ux hzUx)).trans
            ((hcard_congr rfl).trans hUx_card)
        by_cases hyU'' : y ∈ U''
        · rcases hyU'' with ⟨⟨hyU_mem, hyu⟩ | hyx, _⟩ | hyz
          · exact hyu (Set.mem_singleton_iff.mpr (hT_not_U_other hyT hyU_mem))
          · exact hxy (Set.mem_singleton_iff.mp hyx).symm
          · exact hz_ne_y (Set.mem_singleton_iff.mp hyz).symm
        · have hnot_U''y : ¬ IsPrimeSet G (insert y U'') := by
            rw [← Set.union_singleton]
            exact hno_ext (U'' ∪ {y})
              (((hcard_congr rfl).trans (hcard_ins U'' y hyU'')).trans
                (congrArg (· + 1) ((hcard_congr rfl).trans hU''_card)))
          rcases not_isPrimeSet_insert hU''_prime hyU'' hnot_U''y with hall | hnone | ⟨q, hqU'',
            htwq⟩
          · have hzy_t : G.Adj z y := (hall z (Or.inr rfl)).symm
            exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU u.2 hw₁U hw₁u.symm
              fun v hvU hvu hvw₁ ↦
                iff_of_true ((hy_agrees v hvU hvu).mp (hall v (Or.inl ⟨Or.inl ⟨hvU, hvu⟩,
                hvw₁⟩))).symm
                  ((hw₁_unif_rest v hvU hvu hvw₁).mpr hzy_t).symm
          · have hzy_f : ¬ G.Adj z y := fun h ↦ hnone z (Or.inr rfl) h.symm
            exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU u.2 hw₁U hw₁u.symm
              fun v hvU hvu hvw₁ ↦
                iff_of_false (fun h ↦ hnone v (Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩)
                    ((hy_agrees v hvU hvu).mpr h.symm))
                  (fun h ↦ hzy_f ((hw₁_unif_rest v hvU hvu hvw₁).mp h.symm))
          · rcases hqU'' with ⟨⟨hqU, hqu⟩ | hqx_eq, hqw₁⟩ | hqz_eq
            · have hy_agrees_x : ∀ v ∈ U, v ≠ u.1 → (G.Adj y v ↔ G.Adj x v) := fun v hvU hvu ↦
                (hy_agrees v hvU hvu).trans (hx_agrees v hvU hvu).symm
              -- q ∈ U \ {u.1, w₁} is a twin of y on U'' \ {q}: exact mirror of hunif_plus_twin
              -- with x ↔ y!
              have hqU'' : q ∈ U'' := Or.inl ⟨Or.inl ⟨hqU, hqu⟩, hqw₁⟩
              have hqy_u : G.Adj y x ↔ G.Adj q u.1 :=
                (htwq x (Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩) (fun h ↦ hxU (h ▸ hqU))).trans
                  (by simpa [adj_comm] using hx_agrees q hqU hqu)
              have hqz : G.Adj q z ↔ G.Adj z y :=
                (htwq z (Or.inr rfl) (fun h ↦ hzU (h ▸ hqU))).symm.trans (G.adj_comm y z)
              have hw₁q : G.Adj w₁ q ↔ G.Adj z y := hw₁_unif_rest q hqU hqu hqw₁
              -- Check U_qy = (U'' \ {q}) ∪ {y} + w₁:
              let U_qy : Set W := (U'' \ {q}) ∪ {y}
              have hU_qy_prime : IsPrimeSet G U_qy := isPrimeSet_swap_vertex hU''_prime hqU''
                hyU'' htwq
              have hU_qy_card : (Finset.univ.filter (· ∈ U_qy)).card = (Finset.univ.filter (· ∈
                U)).card :=
                ((hcard_congr rfl).trans (hcard_swap U'' q y hqU'' hyU'')).trans
                  ((hcard_congr rfl).trans hU''_card)
              have hw₁U_qy : w₁ ∉ U_qy := by
                rintro (⟨⟨⟨_, _⟩ | hw₁x_eq, hne⟩ | hw₁z_eq, _⟩ | hw₁y_eq)
                · exact hne rfl
                · exact hxU ((Set.mem_singleton_iff.mp hw₁x_eq) ▸ hw₁U)
                · exact hzU ((Set.mem_singleton_iff.mp hw₁z_eq) ▸ hw₁U)
                · exact hw₁u ((Set.mem_singleton_iff.mp hw₁y_eq).trans
                    (hT_not_U_other hyT ((Set.mem_singleton_iff.mp hw₁y_eq) ▸ hw₁U)))
              have hnot_U_qy_w₁ : ¬ IsPrimeSet G (insert w₁ U_qy) := by
                rw [← Set.union_singleton]
                exact hno_ext (U_qy ∪ {w₁})
                  (((hcard_congr rfl).trans (hcard_ins U_qy w₁ hw₁U_qy)).trans
                    (congrArg (· + 1) ((hcard_congr rfl).trans hU_qy_card)))
              have hw₁x : ¬ (G.Adj w₁ x ↔ G.Adj z y) := fun h ↦
                hw₁_u_opp ((by simpa [adj_comm] using hx_agrees w₁ hw₁U hw₁u : G.Adj w₁ x ↔ G.Adj
                w₁ u.1).symm.trans h)
              have hw₁y : ¬ (G.Adj w₁ y ↔ G.Adj z y) := fun h ↦
                hw₁_u_opp ((by simpa [adj_comm] using hy_agrees w₁ hw₁U hw₁u : G.Adj w₁ y ↔ G.Adj
                w₁ u.1).symm.trans h)
              have hw₁z : G.Adj w₁ z ↔ G.Adj z y := (G.adj_comm w₁ z).trans (hzunif_y w₁ hw₁U hw₁u)
              rcases not_isPrimeSet_insert hU_qy_prime hw₁U_qy hnot_U_qy_w₁ with
                hall2 | hnone2 | ⟨r, hrU_qy, htwr⟩
              · exact hw₁y (iff_of_true (hall2 y (Or.inr rfl))
                  (hw₁z.mp (hall2 z (Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩))))
              · exact hw₁y (iff_of_false (hnone2 y (Or.inr rfl))
                  (fun h ↦ hnone2 z (Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩) (hw₁z.mpr h)))
              · rcases hrU_qy with ⟨⟨⟨hrU, hru⟩ | hrx_eq, hrw₁⟩ | hrz_eq, hrq⟩ | hry_eq
                · -- r ∈ U \ {u.1, w₁, q}: swap r ↦ w₁ in U_qy and add q
                  have hrU'' : r ∈ U'' := Or.inl ⟨Or.inl ⟨hrU, hru⟩, hrw₁⟩
                  have hrU_qy' : r ∈ U_qy := Or.inl ⟨hrU'', hrq⟩
                  let U_qyw₁ : Set W := (U_qy \ {r}) ∪ {w₁}
                  have hU_qyw₁_prime : IsPrimeSet G U_qyw₁ := isPrimeSet_swap_vertex hU_qy_prime
                    hrU_qy' hw₁U_qy htwr
                  have hU_qyw₁_card : (Finset.univ.filter (· ∈ U_qyw₁)).card = (Finset.univ.filter
                    (· ∈ U)).card :=
                    ((hcard_congr rfl).trans (hcard_swap U_qy r w₁ hrU_qy' hw₁U_qy)).trans
                      ((hcard_congr rfl).trans hU_qy_card)
                  have hqU_qyw₁ : q ∉ U_qyw₁ := by
                    intro hq_mem
                    rcases hq_mem with ⟨⟨_, hqq⟩ | hqy', _⟩ | hqw₁'
                    · exact hqq (Set.mem_singleton q)
                    · rw [Set.mem_singleton_iff] at hqy'
                      exact hqu (hqy' ▸ (hT_not_U_other hyT (hqy' ▸ hqU)))
                    · exact hqw₁ hqw₁'
                  have hnot_fin : ¬ IsPrimeSet G (insert q U_qyw₁) := by
                    rw [← Set.union_singleton]
                    exact hno_ext (U_qyw₁ ∪ {q})
                      (((hcard_congr rfl).trans (hcard_ins U_qyw₁ q hqU_qyw₁)).trans
                        (congrArg (· + 1) ((hcard_congr rfl).trans hU_qyw₁_card)))
                  have hxU_qyw₁ : x ∈ U_qyw₁ :=
                    Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩,
                      fun h ↦ hxU (h ▸ hqU)⟩, fun h ↦ hxU (h ▸ hrU)⟩
                  have hzU_qyw₁ : z ∈ U_qyw₁ :=
                    Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩, fun h ↦ hzU (h ▸ hrU)⟩
                  have hyU_qyw₁ : y ∈ U_qyw₁ := Or.inl ⟨Or.inr rfl, fun h ↦ hyU'' (h ▸ hrU'')⟩
                  have hw₁U_qyw₁ : w₁ ∈ U_qyw₁ := Or.inr rfl
                  have hru_opp : ¬ (G.Adj r u.1 ↔ G.Adj z y) := by
                    have hry : G.Adj r y ↔ G.Adj w₁ y :=
                      (htwr y (Or.inr rfl) (fun h ↦ hyU'' (h ▸ hrU''))).symm
                    have hryu : G.Adj r y ↔ G.Adj r u.1 := by
                      simpa [adj_comm] using hy_agrees r
                        hrU hru
                    exact fun h ↦ hw₁y (hry.symm.trans (hryu.trans h))
                  have hrq_opp : ¬ (G.Adj r q ↔ G.Adj z y) := by
                    have hry : G.Adj r y ↔ G.Adj r q :=
                      (G.adj_comm r y).trans ((htwq r hrU'' hrq).trans (G.adj_comm q r))
                    have hryu : G.Adj r y ↔ G.Adj r u.1 := by
                      simpa [adj_comm] using hy_agrees r
                        hrU hru
                    exact fun h ↦ hru_opp (hryu.symm.trans (hry.trans h))
                  have h_contradict_q_unif : (G.Adj q x ↔ G.Adj q z) →
                      (G.Adj q y ↔ G.Adj q z) → (G.Adj q w₁ ↔ G.Adj q z) → False := by
                    intro hqx_p hqy_p hqw₁_p
                    let p : Prop := G.Adj q z
                    have hzy_p : G.Adj z y ↔ p := hqz.symm
                    have hzx_p : G.Adj z x ↔ ¬ p :=
                      ⟨fun hzx hp ↦ hndiff (iff_of_true hzx (hzy_p.mpr hp)),
                       fun hnp ↦ by_contra fun hnzx ↦ hndiff (iff_of_false hnzx fun hzy ↦ hnp
                       (hzy_p.mp hzy))⟩
                    have hqu_p : G.Adj q u.1 ↔ p :=
                      (G.adj_comm q u.1).trans ((hy_agrees q hqU hqu).symm.trans
                        ((G.adj_comm y q).trans hqy_p))
                    have hyx_p : G.Adj y x ↔ p := hqy_u.trans hqu_p
                    have hw₁u_p : G.Adj w₁ u.1 ↔ ¬ p :=
                      ⟨fun hw₁u' hp ↦ hw₁_u_opp (iff_of_true hw₁u' (hzy_p.mpr hp)),
                       fun hnp ↦ by_contra fun hnw₁u ↦
                         hw₁_u_opp (iff_of_false hnw₁u fun hzy ↦ hnp (hzy_p.mp hzy))⟩
                    have hw₁x_p : G.Adj w₁ x ↔ ¬ p :=
                      (G.adj_comm w₁ x).trans ((hx_agrees w₁ hw₁U hw₁u).trans
                        ((G.adj_comm u.1 w₁).trans hw₁u_p))
                    have hw₁y_p : G.Adj w₁ y ↔ ¬ p :=
                      (G.adj_comm w₁ y).trans ((hy_agrees w₁ hw₁U hw₁u).trans
                        ((G.adj_comm u.1 w₁).trans hw₁u_p))
                    have hw₁z_p : G.Adj w₁ z ↔ p := hw₁z.trans hzy_p
                    have hru_p : G.Adj r u.1 ↔ ¬ p :=
                      ⟨fun hru' hp ↦ hru_opp (iff_of_true hru' (hzy_p.mpr hp)),
                       fun hnp ↦ by_contra fun hnru ↦
                         hru_opp (iff_of_false hnru fun hzy ↦ hnp (hzy_p.mp hzy))⟩
                    have hxr_p : G.Adj x r ↔ ¬ p :=
                      (hx_agrees r hrU hru).trans ((G.adj_comm u.1 r).trans hru_p)
                    have hyr_p : G.Adj y r ↔ ¬ p :=
                      (hy_agrees r hrU hru).trans ((G.adj_comm u.1 r).trans hru_p)
                    have hzr_p : G.Adj z r ↔ p := (hzunif_y r hrU hru).trans hzy_p
                    have hqr_p : G.Adj q r ↔ ¬ p :=
                      ⟨fun hqr hp ↦ hrq_opp (iff_of_true ((G.adj_comm q r).mp hqr) (hzy_p.mpr hp)),
                       fun hnp ↦ by_contra fun hnqr ↦ hrq_opp
                         (iff_of_false (fun hrq' ↦ hnqr ((G.adj_comm q r).mpr hrq'))
                           fun hzy ↦ hnp (hzy_p.mp hzy))⟩
                    let S_xyz : Set W := Ux ∪ {y, z}
                    have hyUx : y ∉ Ux := by
                      rintro (⟨hyU_mem, hyu⟩ | rfl)
                      · exact hyu (hT_not_U_other hyT hyU_mem)
                      · exact hndiff Iff.rfl
                    have hzUxy : z ∉ Ux ∪ {y} := by
                      rintro (hzUx' | hzy_eq)
                      · exact hzUx hzUx'
                      · exact hz_ne_y hzy_eq
                    have hS_xyz_card :
                        (Finset.univ.filter (· ∈ S_xyz)).card = (Finset.univ.filter (· ∈ U)).card
                        + 2 :=
                      ((hcard_congr (by ext v; simp [S_xyz, or_left_comm])).trans
                        (hcard_ins (Ux ∪ {y}) z hzUxy)).trans
                        (congrArg (· + 1) (((hcard_congr rfl).trans (hcard_ins Ux y hyUx)).trans
                          (congrArg (· + 1) ((hcard_congr rfl).trans hUx_card))))
                    refine hno_ext2 S_xyz ((hcard_congr rfl).trans hS_xyz_card) fun M hMmod hMnt ↦
                      ?_
                    let M' : Set W := Subtype.val '' M
                    have hM'_unif : ∀ s ∈ S_xyz, s ∉ M' →
                        (∀ m ∈ M', G.Adj s m) ∨ (∀ m ∈ M', ¬ G.Adj s m) := by
                      intro s hs hsM'
                      rcases hMmod ⟨s, hs⟩ (fun hsM ↦ hsM' ⟨⟨s, hs⟩, hsM, rfl⟩) with hall | hnone
                      · left; rintro m ⟨x, hxM, rfl⟩; exact hall x hxM
                      · right; rintro m ⟨x, hxM, rfl⟩; exact hnone x hxM
                    have hUx_sub : Ux ⊆ S_xyz := Set.subset_union_left
                    have hUy_sub : Uy ⊆ S_xyz := by
                      intro v hv; rcases hv with hv | rfl
                      · exact Or.inl (Or.inl hv)
                      · exact Or.inr (Or.inl rfl)
                    have hUqy_sub : U_qy ⊆ S_xyz := by
                      intro v hv
                      simp only [U_qy, U'', S_xyz, Set.mem_union, Set.mem_sdiff,
                        Set.mem_singleton_iff] at hv ⊢
                      rcases hv with ⟨⟨⟨hv, _⟩ | rfl, _⟩⟩ | rfl
                      · exact Or.inl hv
                      · exact Or.inr (Or.inr rfl)
                      · exact Or.inr (Or.inl rfl)
                    have hUqyw₁_sub : U_qyw₁ ⊆ S_xyz := by
                      intro v hv
                      simp only [U_qyw₁, U_qy, U'', S_xyz, Set.mem_union, Set.mem_sdiff,
                        Set.mem_singleton_iff] at hv ⊢
                      rcases hv with ⟨⟨⟨⟨hv, _⟩ | rfl, _⟩ | rfl, _⟩⟩ | rfl
                      · exact Or.inl hv
                      · exact Or.inr (Or.inr rfl)
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inl hw₁Ux
                    have hS_sub_M' : S_xyz ⊆ M' → M = Set.univ := by
                      intro hsub; ext ⟨v, hv⟩; simp only [Set.mem_univ, iff_true]
                      obtain ⟨⟨w, hw⟩, hwM, hwv⟩ := hsub hv
                      simp only at hwv; subst hwv; exact hwM
                    have hUx_imp : Ux ⊆ M' → M = Set.univ := by
                      intro hUxM; apply hS_sub_M'
                      have hyM : y ∈ M' := by
                        by_contra hyM
                        rcases hM'_unif y (Or.inr (Or.inl rfl)) hyM with hall | hnone
                        · by_cases hp : p
                          · exact (hyr_p.mp (hall r (hUxM (Or.inl ⟨hrU, hru⟩)))) hp
                          · exact hp (hyx_p.mp (hall x (hUxM (Or.inr rfl))))
                        · by_cases hp : p
                          · exact hnone x (hUxM (Or.inr rfl)) (hyx_p.mpr hp)
                          · exact hnone r (hUxM (Or.inl ⟨hrU, hru⟩)) (hyr_p.mpr hp)
                      have hzM : z ∈ M' := by
                        by_contra hzM
                        rcases hM'_unif z (Or.inr (Or.inr rfl)) hzM with hall | hnone
                        · by_cases hp : p
                          · exact (hzx_p.mp (hall x (hUxM (Or.inr rfl)))) hp
                          · exact hp (hzr_p.mp (hall r (hUxM (Or.inl ⟨hrU, hru⟩))))
                        · by_cases hp : p
                          · exact hnone r (hUxM (Or.inl ⟨hrU, hru⟩)) (hzr_p.mpr hp)
                          · exact hnone x (hUxM (Or.inr rfl)) (hzx_p.mpr hp)
                      intro v hv; rcases hv with hv | hvy | hvz
                      · exact hUxM hv
                      · exact hvy ▸ hyM
                      · exact hvz ▸ hzM
                    rcases module_inter_primeSet_le_one_or_subset hUx_sub hUx_prime hM'_unif with
                      hle_Ux | hsub_Ux
                    · rcases module_inter_primeSet_le_one_or_subset hUy_sub hUy_prime hM'_unif with
                        hle_Uy | hsub_Uy
                      · rcases module_inter_primeSet_le_one_or_subset hUqy_sub hU_qy_prime
                            hM'_unif with
                          hle_Uqy | hsub_Uqy
                        · rcases module_inter_primeSet_le_one_or_subset hUqyw₁_sub hU_qyw₁_prime
                              hM'_unif with
                            hle_Uqyw₁ | hsub_Uqyw₁
                          · exfalso
                            have hM'_card2 : 2 ≤ (Finset.univ.filter (· ∈ M')).card := by
                              obtain ⟨⟨a, haM⟩, ⟨b, hbM⟩, hab⟩ := hMnt
                              have hab' : (a : W) ≠ (b : W) := fun h ↦ hab (Subtype.ext
                                (Subtype.ext h))
                              have h2 : 1 < (Finset.univ.filter (· ∈ M')).card :=
                                Finset.one_lt_card.mpr
                                  ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, haM, rfl⟩⟩,
                                   b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, hbM, rfl⟩⟩,
                                   hab'⟩
                              omega
                            have hnot_yz : ¬ (y ∈ M' ∧ z ∈ M') := by
                              rintro ⟨hyM, hzM⟩
                              have hxM : x ∈ M' := by
                                by_contra hxM
                                rcases hM'_unif x (Or.inl (Or.inr rfl)) hxM with hall | hnone
                                · by_cases hp : p
                                  · exact (hzx_p.mp ((G.adj_comm x z).mp (hall z hzM))) hp
                                  · exact hp (hyx_p.mp ((G.adj_comm x y).mp (hall y hyM)))
                                · by_cases hp : p
                                  · exact hnone y hyM ((G.adj_comm y x).mp (hyx_p.mpr hp))
                                  · exact hnone z hzM ((G.adj_comm z x).mp (hzx_p.mpr hp))
                              have hw₁M : w₁ ∉ M' := by
                                intro hw₁M
                                have h2 : 1 < (Finset.univ.filter (· ∈ M' ∩ Ux)).card :=
                                  Finset.one_lt_card.mpr
                                    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨hxM, Or.inr
                                    rfl⟩⟩,
                                     w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, ⟨hw₁M, hw₁Ux⟩⟩,
                                     fun h ↦ hxU (h ▸ hw₁U)⟩
                                exact Nat.not_lt.mpr ((hcard_congr rfl).trans_le hle_Ux) h2
                              rcases hM'_unif w₁ (Or.inl hw₁Ux) hw₁M with hall | hnone
                              · by_cases hp : p
                                · exact (hw₁y_p.mp (hall y hyM)) hp
                                · exact hp (hw₁z_p.mp (hall z hzM))
                              · by_cases hp : p
                                · exact hnone z hzM (hw₁z_p.mpr hp)
                                · exact hnone y hyM (hw₁y_p.mpr hp)
                            by_cases hyM : y ∈ M'
                            · have hzM : z ∉ M' := fun hzM ↦ hnot_yz ⟨hyM, hzM⟩
                              have h1 : 1 < (Finset.univ.filter (· ∈ M')).card := by omega
                              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
                              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                              have hpick : ∃ c ∈ M', c ≠ y := by
                                by_cases hay : a = y
                                · exact ⟨b, hb, fun h ↦ hab (hay.trans h.symm)⟩
                                · exact ⟨a, ha, hay⟩
                              obtain ⟨c, hcM, hcy⟩ := hpick
                              have hcUx : c ∈ Ux := by
                                have hcM_ex := hcM
                                obtain ⟨⟨c', hc'S⟩, _, hcc'⟩ := hcM_ex
                                simp only at hcc'; rw [hcc'] at hc'S
                                rcases hc'S with hUx' | hcy' | hcz'
                                · exact hUx'
                                · exact absurd hcy' hcy
                                · exact absurd (hcz' ▸ hcM) hzM
                              have hc_not_Uy : c ∉ Uy := by
                                intro hcUy
                                have h2 : 1 < (Finset.univ.filter (· ∈ M' ∩ Uy)).card :=
                                  Finset.one_lt_card.mpr
                                    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨hcM, hcUy⟩⟩,
                                     y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hyM, Or.inr
                                     rfl⟩⟩, hcy⟩
                                exact Nat.not_lt.mpr ((hcard_congr rfl).trans_le hle_Uy) h2
                              have hcx : c = x := by
                                rcases hcUx with hcU' | rfl
                                · exact absurd (Or.inl hcU') hc_not_Uy
                                · rfl
                              have hxM : x ∈ M' := hcx ▸ hcM
                              rcases hM'_unif z (Or.inr (Or.inr rfl)) hzM with hall | hnone
                              · by_cases hp : p
                                · exact (hzx_p.mp (hall x hxM)) hp
                                · exact hp (hzy_p.mp (hall y hyM))
                              · by_cases hp : p
                                · exact hnone y hyM (hzy_p.mpr hp)
                                · exact hnone x hxM (hzx_p.mpr hp)
                            · have hzM : z ∈ M' := by
                                by_contra hzM
                                have hsub_Ux' : M' ⊆ M' ∩ Ux := by
                                  intro v hvM
                                  refine ⟨hvM, ?_⟩
                                  have hvM_ex := hvM
                                  obtain ⟨⟨v', hv'S⟩, _, hvv'⟩ := hvM_ex
                                  simp only at hvv'; rw [hvv'] at hv'S
                                  rcases hv'S with hUx' | hvy' | hvz'
                                  · exact hUx'
                                  · exact absurd (hvy' ▸ hvM) hyM
                                  · exact absurd (hvz' ▸ hvM) hzM
                                have hle : (Finset.univ.filter (· ∈ M')).card ≤
                                    (Finset.univ.filter (· ∈ M' ∩ Ux)).card :=
                                  Finset.card_le_card fun v hv ↦ by
                                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                                    exact hsub_Ux' hv
                                exact Nat.not_le.mpr hM'_card2
                                  (hle.trans ((hcard_congr rfl).trans_le hle_Ux))
                              have h1 : 1 < (Finset.univ.filter (· ∈ M')).card := by omega
                              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
                              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                              have hpick : ∃ c ∈ M', c ≠ z := by
                                by_cases haz : a = z
                                · exact ⟨b, hb, fun h ↦ hab (haz.trans h.symm)⟩
                                · exact ⟨a, ha, haz⟩
                              obtain ⟨c, hcM, hcz⟩ := hpick
                              have hcUx : c ∈ Ux := by
                                have hcM_ex := hcM
                                obtain ⟨⟨c', hc'S⟩, _, hcc'⟩ := hcM_ex
                                simp only at hcc'; rw [hcc'] at hc'S
                                rcases hc'S with hUx' | hcy' | hcz'
                                · exact hUx'
                                · exact absurd (hcy' ▸ hcM) hyM
                                · exact absurd hcz' hcz
                              have hc_not_Uqy : c ∉ U_qy := by
                                intro hcUqy
                                have h2 : 1 < (Finset.univ.filter (· ∈ M' ∩ U_qy)).card :=
                                  Finset.one_lt_card.mpr
                                    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨hcM, hcUqy⟩⟩,
                                     z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨hzM,
                                       Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩⟩⟩, hcz⟩
                                exact Nat.not_lt.mpr ((hcard_congr rfl).trans_le hle_Uqy) h2
                              have hc_not_Uqyw₁ : c ∉ U_qyw₁ := by
                                intro hcUqyw₁
                                have h2 : 1 < (Finset.univ.filter (· ∈ M' ∩ U_qyw₁)).card :=
                                  Finset.one_lt_card.mpr
                                    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨hcM, hcUqyw₁⟩⟩,
                                     z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨hzM,
                                     hzU_qyw₁⟩⟩, hcz⟩
                                exact Nat.not_lt.mpr ((hcard_congr rfl).trans_le hle_Uqyw₁) h2
                              have hcq : c = q := by
                                by_cases hcw₁ : c = w₁
                                · subst hcw₁; exact absurd hw₁U_qyw₁ hc_not_Uqyw₁
                                · by_cases hcq' : c = q
                                  · exact hcq'
                                  · exact absurd (Or.inl ⟨Or.inl ⟨hcUx, hcw₁⟩, hcq'⟩) hc_not_Uqy
                              have hqM : q ∈ M' := hcq ▸ hcM
                              have hxM : x ∉ M' := by
                                intro hxM
                                have h2 : 1 < (Finset.univ.filter (· ∈ M' ∩ Ux)).card :=
                                  Finset.one_lt_card.mpr
                                    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨hxM, Or.inr
                                    rfl⟩⟩,
                                     q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ⟨hqM, Or.inl
                                     ⟨hqU, hqu⟩⟩⟩,
                                     fun h ↦ hxU (h ▸ hqU)⟩
                                exact Nat.not_lt.mpr ((hcard_congr rfl).trans_le hle_Ux) h2
                              rcases hM'_unif x (Or.inl (Or.inr rfl)) hxM with hall | hnone
                              · by_cases hp : p
                                · exact (hzx_p.mp ((G.adj_comm x z).mp (hall z hzM))) hp
                                · exact hp (hqx_p.mp ((G.adj_comm x q).mp (hall q hqM)))
                              · by_cases hp : p
                                · exact hnone q hqM ((G.adj_comm q x).mp (hqx_p.mpr hp))
                                · exact hnone z hzM ((G.adj_comm z x).mp (hzx_p.mpr hp))
                          · apply hUx_imp
                            have hrM : r ∈ M' := by
                              by_contra hrM
                              rcases hM'_unif r (Or.inl (Or.inl ⟨hrU, hru⟩)) hrM with hall | hnone
                              · by_cases hp : p
                                · exact (hyr_p.mp ((G.adj_comm r y).mp (hall y (hsub_Uqyw₁
                                  hyU_qyw₁)))) hp
                                · exact hp (hzr_p.mp ((G.adj_comm r z).mp (hall z (hsub_Uqyw₁
                                  hzU_qyw₁))))
                              · by_cases hp : p
                                · exact hnone z (hsub_Uqyw₁ hzU_qyw₁) ((G.adj_comm z r).mp
                                  (hzr_p.mpr hp))
                                · exact hnone y (hsub_Uqyw₁ hyU_qyw₁) ((G.adj_comm y r).mp
                                  (hyr_p.mpr hp))
                            have hqM : q ∈ M' := by
                              by_contra hqM
                              rcases hM'_unif q (Or.inl (Or.inl ⟨hqU, hqu⟩)) hqM with hall | hnone
                              · by_cases hp : p
                                · exact (hqr_p.mp (hall r hrM)) hp
                                · exact hp (hqy_p.mp (hall y (hsub_Uqyw₁ hyU_qyw₁)))
                              · by_cases hp : p
                                · exact hnone y (hsub_Uqyw₁ hyU_qyw₁) (hqy_p.mpr hp)
                                · exact hnone r hrM (hqr_p.mpr hp)
                            intro v hv
                            by_cases hvr : v = r
                            · exact hvr ▸ hrM
                            · by_cases hvq : v = q
                              · exact hvq ▸ hqM
                              · by_cases hvw₁ : v = w₁
                                · exact hvw₁ ▸ hsub_Uqyw₁ hw₁U_qyw₁
                                · exact hsub_Uqyw₁ (Or.inl ⟨Or.inl ⟨Or.inl ⟨hv, hvw₁⟩, hvq⟩, hvr⟩)
                        · apply hUx_imp
                          have hw₁M : w₁ ∈ M' := by
                            by_contra hw₁M
                            rcases hM'_unif w₁ (Or.inl hw₁Ux) hw₁M with hall | hnone
                            · by_cases hp : p
                              · exact (hw₁x_p.mp (hall x (hsub_Uqy
                                  (Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩,
                                    fun h ↦ hxU (h ▸ hqU)⟩)))) hp
                              · exact hp (hw₁z_p.mp (hall z (hsub_Uqy (Or.inl ⟨Or.inr rfl, fun h ↦
                                hzU (h ▸ hqU)⟩))))
                            · by_cases hp : p
                              · exact hnone z (hsub_Uqy (Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸
                                hqU)⟩)) (hw₁z_p.mpr hp)
                              · exact hnone x (hsub_Uqy
                                  (Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩,
                                    fun h ↦ hxU (h ▸ hqU)⟩)) (hw₁x_p.mpr hp)
                          have hqM : q ∈ M' := by
                            by_contra hqM
                            rcases hM'_unif q (Or.inl (Or.inl ⟨hqU, hqu⟩)) hqM with hall | hnone
                            · by_cases hp : p
                              · exact (hqr_p.mp (hall r (hsub_Uqy hrU_qy'))) hp
                              · exact hp (hqy_p.mp (hall y (hsub_Uqy (Or.inr rfl))))
                            · by_cases hp : p
                              · exact hnone y (hsub_Uqy (Or.inr rfl)) (hqy_p.mpr hp)
                              · exact hnone r (hsub_Uqy hrU_qy') (hqr_p.mpr hp)
                          intro v hv
                          by_cases hvw₁ : v = w₁
                          · exact hvw₁ ▸ hw₁M
                          · by_cases hvq : v = q
                            · exact hvq ▸ hqM
                            · exact hsub_Uqy (Or.inl ⟨Or.inl ⟨hv, hvw₁⟩, hvq⟩)
                      · apply hUx_imp
                        have hxM : x ∈ M' := by
                          by_contra hxM
                          rcases hM'_unif x (Or.inl (Or.inr rfl)) hxM with hall | hnone
                          · by_cases hp : p
                            · exact (hxr_p.mp (hall r (hsub_Uy (Or.inl ⟨hrU, hru⟩)))) hp
                            · exact hp (hyx_p.mp ((G.adj_comm x y).mp (hall y (hsub_Uy (Or.inr
                              rfl)))))
                          · by_cases hp : p
                            · exact hnone y (hsub_Uy (Or.inr rfl)) ((G.adj_comm y x).mp (hyx_p.mpr
                              hp))
                            · exact hnone r (hsub_Uy (Or.inl ⟨hrU, hru⟩)) (hxr_p.mpr hp)
                        intro v hv; rcases hv with hv | rfl
                        · exact hsub_Uy (Or.inl hv)
                        · exact hxM
                    · exact hUx_imp hsub_Ux
                  rcases not_isPrimeSet_insert hU_qyw₁_prime hqU_qyw₁ hnot_fin with
                    hall3 | hnone3 | ⟨s, hsU_qyw₁, htws⟩
                  · exact h_contradict_q_unif
                      (iff_of_true (hall3 x hxU_qyw₁) (hall3 z hzU_qyw₁))
                      (iff_of_true (hall3 y hyU_qyw₁) (hall3 z hzU_qyw₁))
                      (iff_of_true (hall3 w₁ hw₁U_qyw₁) (hall3 z hzU_qyw₁))
                  · exact h_contradict_q_unif
                      (iff_of_false (hnone3 x hxU_qyw₁) (hnone3 z hzU_qyw₁))
                      (iff_of_false (hnone3 y hyU_qyw₁) (hnone3 z hzU_qyw₁))
                      (iff_of_false (hnone3 w₁ hw₁U_qyw₁) (hnone3 z hzU_qyw₁))
                  · rcases hsU_qyw₁ with ⟨⟨⟨⟨hsU, hsu⟩ | hsx_eq, hsw₁⟩ | hsz_eq, hsq⟩ |
                    hsy_eq, hsr⟩ | hsw₁_eq
                    · have hsU_qyw₁' : s ∈ U_qyw₁ :=
                        Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨hsU, hsu⟩, hsw₁⟩, hsq⟩, hsr⟩
                      have hqs : q ≠ s := fun h ↦ hqU_qyw₁ (h ▸ hsU_qyw₁')
                      have hrs : r ≠ s := fun h ↦ hsr (Set.mem_singleton_iff.mpr h.symm)
                      have hsw₁_ne : s ≠ w₁ := fun h ↦ hsw₁ (Set.mem_singleton_iff.mpr h)
                      let U_qs : Set W := (U_qyw₁ \ {s}) ∪ {q}
                      have hU_qs_prime : IsPrimeSet G U_qs :=
                        isPrimeSet_swap_vertex hU_qyw₁_prime hsU_qyw₁' hqU_qyw₁ htws
                      have hU_qs_card : (Finset.univ.filter (· ∈ U_qs)).card =
                          (Finset.univ.filter (· ∈ U)).card :=
                        ((hcard_congr rfl).trans
                          (hcard_swap U_qyw₁ s q hsU_qyw₁' hqU_qyw₁)).trans
                          ((hcard_congr rfl).trans hU_qyw₁_card)
                      have hrU_qs : r ∉ U_qs := by
                        rintro (⟨⟨_, hrr⟩ | hrw₁_eq, _⟩ | hrq_eq)
                        · exact hrr (Set.mem_singleton r)
                        · exact hrw₁ hrw₁_eq
                        · exact hrq hrq_eq
                      have hnot_U_qs_r : ¬ IsPrimeSet G (insert r U_qs) := by
                        rw [← Set.union_singleton]
                        exact hno_ext (U_qs ∪ {r})
                          (((hcard_congr rfl).trans (hcard_ins U_qs r hrU_qs)).trans
                            (congrArg (· + 1) ((hcard_congr rfl).trans hU_qs_card)))
                      have hqU_qs : q ∈ U_qs := Or.inr rfl
                      have hxU_qs : x ∈ U_qs := Or.inl ⟨hxU_qyw₁, fun h ↦ hxU (h ▸ hsU)⟩
                      have hzU_qs : z ∈ U_qs := Or.inl ⟨hzU_qyw₁, fun h ↦ hzU (h ▸ hsU)⟩
                      have hyw₁_ne : y ≠ w₁ := fun h ↦
                        hy_eq_or_not.elim (fun hyu ↦ hw₁u (h ▸ hyu)) (fun hyU ↦ hyU (h ▸ hw₁U))
                      have hyU_qs : y ∈ U_qs := Or.inl ⟨hyU_qyw₁, fun h ↦
                        hy_eq_or_not.elim (fun hyu ↦ hsu (h.symm.trans hyu)) (fun hyU ↦ hyU (h ▸
                        hsU))⟩
                      have hw₁U_qs : w₁ ∈ U_qs := Or.inl ⟨hw₁U_qyw₁, hsw₁_ne.symm⟩
                      have hw₁x_y : G.Adj w₁ x ↔ G.Adj w₁ y :=
                        ((G.adj_comm w₁ x).trans ((hx_agrees w₁ hw₁U hw₁u).trans
                          ((hy_agrees w₁ hw₁U hw₁u).symm.trans (G.adj_comm y w₁))))
                      have hrz_zy : G.Adj r z ↔ G.Adj z y :=
                        (G.adj_comm r z).trans (hzunif_y r hrU hru)
                      have hrx_ru : G.Adj r x ↔ G.Adj r u.1 := by
                        simpa [adj_comm] using hx_agrees r hrU hru
                      rcases not_isPrimeSet_insert hU_qs_prime hrU_qs hnot_U_qs_r with
                        hall4 | hnone4 | ⟨t, htU_qs, htwt⟩
                      · exact hru_opp (iff_of_true (hrx_ru.mp (hall4 x hxU_qs))
                          (hrz_zy.mp (hall4 z hzU_qs)))
                      · exact hru_opp (iff_of_false (fun h ↦ hnone4 x hxU_qs (hrx_ru.mpr h))
                          (fun h ↦ hnone4 z hzU_qs (hrz_zy.mpr h)))
                      · have htU_qs_mem : t ∈ ((((((U \ {u.1} ∪ ({x} : Set W)) \
                        ({w₁} : Set W)) ∪ ({z} : Set W)) \ ({q} : Set W)) ∪ ({y} : Set W)) \
                          ({r} : Set W) ∪ ({w₁} : Set W)) \ ({s} : Set W) ∨ t ∈ ({q} : Set W) :=
                            htU_qs
                        rcases htU_qs_mem with
                          ⟨⟨⟨⟨⟨htU, htu⟩ | htx_eq, htw₁⟩ | htz_eq, htq⟩ | hty_eq, htr⟩ |
                            htw₁_eq, hts⟩ | htq_eq
                        · have hrt : r ≠ t := fun h ↦ htr (Set.mem_singleton_iff.mpr h.symm)
                          have htU'' : t ∈ U'' := Or.inl ⟨Or.inl ⟨htU, htu⟩, htw₁⟩
                          have htU_qy : t ∈ U_qy := Or.inl ⟨htU'', htq⟩
                          have htU_qyw₁ : t ∈ U_qyw₁ := Or.inl ⟨htU_qy, htr⟩
                          have htq_ne : t ≠ q := fun h ↦ htq (Set.mem_singleton_iff.mpr h)
                          have hts_ne : t ≠ s := fun h ↦ hts (Set.mem_singleton_iff.mpr h)
                          have hty_ne : t ≠ y := fun h ↦
                            hy_eq_or_not.elim (fun hyu ↦ htu (h.trans hyu)) (fun hyU ↦ hyU
                              (h ▸ htU))
                          have hyr_ne : y ≠ r := fun h ↦
                            hy_eq_or_not.elim (fun hyu ↦ hru (h.symm.trans hyu)) (fun hyU ↦ hyU
                              (h ▸ hrU))
                          have hsU_qs : s ∉ U_qs := by
                            rintro (⟨_, hss⟩ | hsq_eq)
                            · exact hss (Set.mem_singleton s)
                            · exact hqs (Set.mem_singleton_iff.mp hsq_eq).symm
                          have ht_in_qs : t ∈ U_qs := Or.inl ⟨htU_qyw₁, hts⟩
                          have h3_qs : 3 ≤ U_qs.ncard := by
                            rw [hncard_W, (hcard_congr rfl).trans hU_qs_card]; omega
                          have hry_opp : ¬ (G.Adj r y ↔ G.Adj z y) := fun h ↦
                            hru_opp ((by simpa [adj_comm] using hy_agrees r hrU hru :
                              G.Adj r y ↔ G.Adj r u.1).symm.trans h)
                          have htws_qs : ∀ v ∈ U_qs, v ≠ q → (G.Adj q v ↔ G.Adj s v) := by
                            intro v hv hvq
                            rcases hv with ⟨hv_qyw₁, hvs⟩ | hvq_eq
                            · exact htws v hv_qyw₁ (fun h ↦ hvs (Set.mem_singleton_iff.mpr h))
                            · exact absurd (Set.mem_singleton_iff.mp hvq_eq) hvq
                          have hU_qs_qyw₁_card : (Finset.univ.filter (· ∈ U_qs)).card =
                              (Finset.univ.filter (· ∈ U_qyw₁)).card :=
                            (hcard_congr rfl).trans
                              (hU_qs_card.trans ((hcard_congr rfl).trans hU_qyw₁_card).symm)
                          have hno_ext2_qyw₁ : ∀ U' : Set W, U'.ncard = U_qyw₁.ncard + 2 →
                              ¬ IsPrimeSet G U' := fun U' hc ↦ by
                            rw [hncard_W, hncard_W] at hc
                            exact hno_ext2 U' (hc.trans (congrArg (· + 2)
                              ((hcard_congr rfl).trans hU_qyw₁_card)))
                          have mk_hrs_t : t ≠ q → (G.Adj r s ↔ G.Adj s t) := fun htq_ne ↦
                            twin_in_swap_extends_to_swapped_vertex (U := U_qyw₁) (U_qs := U_qs) G
                              hU_qs_prime h3_qs (fun S _ ↦ by convert hncard_W S)
                              (fun {S₁ S₂} _ _ h ↦ by convert hcard_congr h)
                              (fun S _ v _ hv ↦ by convert hcard_ins S v hv)
                              ((hcard_congr rfl).trans (hU_qs_qyw₁_card.trans (hcard_congr rfl)))
                              hno_ext2_qyw₁ hrs hrU_qs hsU_qs htU_qs hqU_qs hyU_qs hzU_qs
                              htq_ne.symm hrz_zy hry_opp htwt htws_qs
                          exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hrU htU hrt
                            fun v hvU hvr hvt ↦ by
                              by_cases hvw₁ : v = w₁
                              · subst v
                                exact (G.adj_comm w₁ r).trans
                                  ((htwt w₁ hw₁U_qs (fun h ↦ htw₁
                                    (Set.mem_singleton_iff.mpr h.symm))).trans
                                    (G.adj_comm t w₁))
                              · by_cases hvu : v = u.1
                                · subst v
                                  have htu_ty : G.Adj t u.1 ↔ G.Adj t y := by
                                    simpa [adj_comm] using (hy_agrees t htU htu).symm
                                  have hru_t : G.Adj r u.1 ↔ G.Adj t u.1 := by
                                    calc G.Adj r u.1 ↔ G.Adj r x := hrx_ru.symm
                                      _ ↔ G.Adj w₁ x :=
                                        (htwr x (Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸
                                        hw₁U)⟩,
                                          fun h ↦ hxU (h ▸ hqU)⟩) (fun h ↦ hxU (h ▸ hrU))).symm
                                      _ ↔ G.Adj w₁ y := hw₁x_y
                                      _ ↔ G.Adj r y := htwr y (Or.inr rfl) hyr_ne
                                      _ ↔ G.Adj t y := htwt y hyU_qs hty_ne.symm
                                      _ ↔ G.Adj t u.1 := htu_ty.symm
                                  exact (G.adj_comm u.1 r).trans (hru_t.trans (G.adj_comm t u.1))
                                · by_cases hvq : v = q
                                  · subst v
                                    exact (G.adj_comm q r).trans
                                      ((htwt q hqU_qs htq_ne.symm).trans (G.adj_comm t q))
                                  · by_cases hvs : v = s
                                    · subst v
                                      exact (G.adj_comm s r).trans (mk_hrs_t htq_ne)
                                    · have hvU_qs : v ∈ U_qs :=
                                        Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl
                                          ⟨hvU, hvu⟩, hvw₁⟩, hvq⟩, hvr⟩, hvs⟩
                                      exact (G.adj_comm v r).trans
                                        ((htwt v hvU_qs hvt).trans (G.adj_comm t v))
                        · rw [Set.mem_singleton_iff] at htx_eq; subst t
                          exact hndiff ((G.adj_comm z x).trans
                            ((htwt z hzU_qs hz_ne_x).symm.trans hrz_zy))
                        · rw [Set.mem_singleton_iff] at htz_eq; subst t
                          have hzq : z ≠ q := fun h ↦ hzU (h ▸ hqU)
                          exact hrq_opp ((htwt q hqU_qs hzq.symm).trans ((G.adj_comm z q).trans
                            hqz))
                        · rw [Set.mem_singleton_iff] at hty_eq; subst t
                          have hyq : y ≠ q := fun h ↦
                            hy_eq_or_not.elim (fun hyu ↦ hqu (h.symm.trans hyu)) (fun hyU ↦ hyU
                              (h ▸ hqU))
                          have hsU_qs : s ∉ U_qs := by
                            rintro (⟨_, hss⟩ | hsq_eq)
                            · exact hss (Set.mem_singleton s)
                            · exact hqs (Set.mem_singleton_iff.mp hsq_eq).symm
                          have h3_qs : 3 ≤ U_qs.ncard := by
                            rw [hncard_W, (hcard_congr rfl).trans hU_qs_card]; omega
                          have hry_opp : ¬ (G.Adj r y ↔ G.Adj z y) := fun h ↦
                            hru_opp ((by simpa [adj_comm] using hy_agrees r hrU hru :
                              G.Adj r y ↔ G.Adj r u.1).symm.trans h)
                          have htws_qs : ∀ v ∈ U_qs, v ≠ q → (G.Adj q v ↔ G.Adj s v) := by
                            intro v hv hvq
                            rcases hv with ⟨hv_qyw₁, hvs⟩ | hvq_eq
                            · exact htws v hv_qyw₁ (fun h ↦ hvs (Set.mem_singleton_iff.mpr h))
                            · exact absurd (Set.mem_singleton_iff.mp hvq_eq) hvq
                          have hU_qs_qyw₁_card : (Finset.univ.filter (· ∈ U_qs)).card =
                              (Finset.univ.filter (· ∈ U_qyw₁)).card :=
                            (hcard_congr rfl).trans
                              (hU_qs_card.trans ((hcard_congr rfl).trans hU_qyw₁_card).symm)
                          have hno_ext2_qyw₁ : ∀ U' : Set W, U'.ncard = U_qyw₁.ncard + 2 →
                              ¬ IsPrimeSet G U' := fun U' hc ↦ by
                            rw [hncard_W, hncard_W] at hc
                            exact hno_ext2 U' (hc.trans (congrArg (· + 2)
                              ((hcard_congr rfl).trans hU_qyw₁_card)))
                          have hr_s_y : G.Adj r s ↔ G.Adj s y :=
                            twin_in_swap_extends_to_swapped_vertex (U := U_qyw₁) (U_qs := U_qs) G
                              hU_qs_prime h3_qs (fun S _ ↦ by convert hncard_W S)
                              (fun {S₁ S₂} _ _ h ↦ by convert hcard_congr h)
                              (fun S _ v _ hv ↦ by convert hcard_ins S v hv)
                              ((hcard_congr rfl).trans (hU_qs_qyw₁_card.trans (hcard_congr rfl)))
                              hno_ext2_qyw₁ hrs hrU_qs hsU_qs hyU_qs hqU_qs hyU_qs hzU_qs
                              hyq.symm hrz_zy hry_opp htwt htws_qs
                          exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hrU u.2 hru
                            fun v hvU hvr hvu ↦ by
                              by_cases hvw₁ : v = w₁
                              · subst v
                                exact (G.adj_comm w₁ r).trans
                                  ((htwt w₁ hw₁U_qs hyw₁_ne.symm).trans
                                    ((hy_agrees w₁ hw₁U hw₁u).trans (G.adj_comm u.1 w₁)))
                              · by_cases hvq : v = q
                                · subst v
                                  exact (G.adj_comm q r).trans
                                    ((htwt q hqU_qs hyq.symm).trans
                                      ((hy_agrees q hqU hqu).trans (G.adj_comm u.1 q)))
                                · by_cases hvs : v = s
                                  · subst v
                                    exact (G.adj_comm s r).trans
                                      (hr_s_y.trans ((G.adj_comm s y).trans
                                        ((hy_agrees s hsU hsu).trans (G.adj_comm u.1 s))))
                                  · have hvU_qs : v ∈ U_qs :=
                                      Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl
                                        ⟨hvU, hvu⟩, hvw₁⟩, hvq⟩, hvr⟩, hvs⟩
                                    have hvy : v ≠ y := fun h ↦
                                      hy_eq_or_not.elim (fun hyu ↦ hvu (h.trans hyu)) (fun hyU ↦ hyU
                                        (h ▸ hvU))
                                    exact (G.adj_comm v r).trans
                                      ((htwt v hvU_qs hvy).trans
                                        ((hy_agrees v hvU hvu).trans (G.adj_comm u.1 v)))
                        · rw [Set.mem_singleton_iff] at htw₁_eq; subst t
                          have hw₁q_ne : w₁ ≠ q := fun h ↦ hqw₁ (Set.mem_singleton_iff.mpr h.symm)
                          exact hrq_opp ((htwt q hqU_qs hw₁q_ne.symm).trans hw₁q)
                        · rw [Set.mem_singleton_iff] at htq_eq; subst t
                          have hq_eq_s_of_mem : ∀ v ∈ U_qyw₁, v ≠ s → (G.Adj r v ↔ G.Adj s v) := by
                            intro v hv hv_s
                            have hv_qs : v ∈ U_qs := Or.inl ⟨hv, fun h ↦ hv_s
                              (Set.mem_singleton_iff.mp h)⟩
                            have hv_q : v ≠ q := fun h ↦ hqU_qyw₁ (h ▸ hv)
                            exact (htwt v hv_qs hv_q).trans (htws v hv hv_s)
                          have hr_s_x : G.Adj r x ↔ G.Adj s x :=
                            hq_eq_s_of_mem x hxU_qyw₁ (fun h ↦ hxU (h ▸ hsU))
                          have hr_s_y : G.Adj r y ↔ G.Adj s y :=
                            hq_eq_s_of_mem y hyU_qyw₁ (fun h ↦
                              hy_eq_or_not.elim (fun hyu ↦ hsu (h.symm.trans hyu)) (fun hyU ↦ hyU
                              (h ▸ hsU)))
                          have hyq : y ≠ q := fun h ↦
                            hy_eq_or_not.elim (fun hyu ↦ hqu (h.symm.trans hyu)) (fun hyU ↦ hyU
                              (h ▸ hqU))
                          have hsU'' : s ∈ U'' := Or.inl ⟨Or.inl ⟨hsU, hsu⟩, hsw₁⟩
                          exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hrU hsU hrs
                            fun v hvU hvr hvs ↦ by
                              by_cases hvw₁ : v = w₁
                              · subst v
                                exact (G.adj_comm w₁ r).trans
                                  ((hq_eq_s_of_mem w₁ hw₁U_qyw₁ hsw₁_ne.symm).trans (G.adj_comm s
                                  w₁))
                              · by_cases hvu : v = u.1
                                · subst v
                                  have hsu_sx : G.Adj s u.1 ↔ G.Adj s x := by
                                    simpa [adj_comm] using (hx_agrees s hsU hsu).symm
                                  exact (G.adj_comm u.1 r).trans
                                    ((hrx_ru.symm.trans (hr_s_x.trans hsu_sx.symm)).trans
                                      (G.adj_comm s u.1))
                                · by_cases hvq : v = q
                                  · subst v
                                    have hrq_ru : G.Adj r q ↔ G.Adj r u.1 := by
                                      by_cases hp : G.Adj z y
                                      · exact iff_of_false (fun h ↦ hrq_opp (iff_of_true h hp))
                                          (fun h ↦ hru_opp (iff_of_true h hp))
                                      · exact iff_of_true (by_contra fun h ↦ hrq_opp (iff_of_false
                                        h hp))
                                          (by_contra fun h ↦ hru_opp (iff_of_false h hp))
                                    have hrq_ry : G.Adj r q ↔ G.Adj r y :=
                                      hrq_ru.trans (hrx_ru.symm.trans
                                        ((htwt x hxU_qs (fun h ↦ hxU (h ▸ hqU))).trans
                                          ((G.adj_comm q x).trans ((hx_agrees q hqU hqu).trans
                                            ((hy_agrees q hqU hqu).symm.trans
                                              ((G.adj_comm y q).trans
                                                (htwt y hyU_qs hyq).symm))))))
                                    have hsy_sq : G.Adj s y ↔ G.Adj s q :=
                                      (G.adj_comm s y).trans
                                        ((htwq s hsU'' hqs.symm).trans (G.adj_comm q s))
                                    exact (G.adj_comm q r).trans
                                      ((hrq_ry.trans (hr_s_y.trans hsy_sq)).trans (G.adj_comm s q))
                                  · have hv_qyw₁ : v ∈ U_qyw₁ :=
                                      Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩, hvq⟩, hvr⟩
                                    exact (G.adj_comm v r).trans
                                      ((hq_eq_s_of_mem v hv_qyw₁ hvs).trans (G.adj_comm s v))
                    · rw [Set.mem_singleton_iff] at hsx_eq; subst s
                      exact hndiff ((G.adj_comm z x).trans
                        ((htws z hzU_qyw₁ hz_ne_x).symm.trans hqz))
                    · rw [Set.mem_singleton_iff] at hsz_eq; subst s
                      have hqy_u' : G.Adj q y ↔ G.Adj q u.1 :=
                        (G.adj_comm q y).trans ((hy_agrees q hqU hqu).trans (G.adj_comm u.1 q))
                      have hqx_u' : G.Adj q x ↔ G.Adj q u.1 :=
                        (G.adj_comm q x).trans ((hx_agrees q hqU hqu).trans (G.adj_comm u.1 q))
                      exact hndiff ((htws x hxU_qyw₁ hz_ne_x.symm).symm.trans
                        (hqx_u'.trans (hqy_u'.symm.trans (htws y hyU_qyw₁ hz_ne_y.symm))))
                    · rw [Set.mem_singleton_iff] at hsy_eq; subst s
                      have hyw₁_ne : y ≠ w₁ := fun h ↦
                        hy_eq_or_not.elim (fun hyu ↦ hw₁u (h ▸ hyu)) (fun hyU ↦ hyU (h ▸ hw₁U))
                      exact hw₁y ((G.adj_comm w₁ y).trans
                        ((htws w₁ hw₁U_qyw₁ hyw₁_ne.symm).symm.trans
                          ((G.adj_comm q w₁).trans hw₁q)))
                    · rw [Set.mem_singleton_iff] at hsw₁_eq; subst s
                      -- s = w₁: swap w₁ ↦ q in U_qyw₁ to get U_fin = (U_qy \ {r}) ∪ {q} and add r!
                      let U_fin : Set W := (U_qyw₁ \ {w₁}) ∪ {q}
                      have hU_fin_prime : IsPrimeSet G U_fin :=
                        isPrimeSet_swap_vertex hU_qyw₁_prime hw₁U_qyw₁ hqU_qyw₁ htws
                      have hU_fin_card : (Finset.univ.filter (· ∈ U_fin)).card =
                          (Finset.univ.filter (· ∈ U)).card :=
                        ((hcard_congr rfl).trans (hcard_swap U_qyw₁ w₁ q hw₁U_qyw₁ hqU_qyw₁)).trans
                          ((hcard_congr rfl).trans hU_qyw₁_card)
                      have hrU_fin : r ∉ U_fin := by
                        rintro (⟨⟨⟨⟨⟨_, _⟩ | hrx_eq, _⟩ | hrz_eq, _⟩ | hry_eq, hrr⟩ | hrw₁_eq,
                          _⟩ | hrq_eq)
                        · exact hrr (Set.mem_singleton r)
                        · exact hxU ((Set.mem_singleton_iff.mp hrx_eq) ▸ hrU)
                        · exact hzU ((Set.mem_singleton_iff.mp hrz_eq) ▸ hrU)
                        · exact hy_eq_or_not.elim
                            (fun hyu ↦ hru ((Set.mem_singleton_iff.mp hry_eq) ▸ hyu))
                            (fun hyU ↦ hyU ((Set.mem_singleton_iff.mp hry_eq) ▸ hrU))
                        · exact hrw₁ hrw₁_eq
                        · exact hrq hrq_eq
                      have hnot_U_fin_r : ¬ IsPrimeSet G (insert r U_fin) := by
                        rw [← Set.union_singleton]
                        exact hno_ext (U_fin ∪ {r})
                          (((hcard_congr rfl).trans (hcard_ins U_fin r hrU_fin)).trans
                            (congrArg (· + 1) ((hcard_congr rfl).trans hU_fin_card)))
                      have hqU_fin : q ∈ U_fin := Or.inr rfl
                      have hzU_fin : z ∈ U_fin :=
                        Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩,
                          fun h ↦ hzU (h ▸ hrU)⟩, fun h ↦ hzU (h ▸ hw₁U)⟩
                      have hyw₁_ne : y ≠ w₁ := fun h ↦
                        hy_eq_or_not.elim (fun hyu ↦ hw₁u (h ▸ hyu)) (fun hyU ↦ hyU (h ▸ hw₁U))
                      rcases not_isPrimeSet_insert hU_fin_prime hrU_fin hnot_U_fin_r with
                        hall4 | hnone4 | ⟨t, htU_fin, htwt⟩
                      · exact hrq_opp (iff_of_true (hall4 q hqU_fin)
                          ((hzunif_y r hrU hru).mp ((G.adj_comm r z).mp (hall4 z hzU_fin))))
                      · exact hrq_opp (iff_of_false (fun h ↦ hnone4 q hqU_fin h)
                          (fun h ↦ hnone4 z hzU_fin ((G.adj_comm z r).mp ((hzunif_y r hrU hru).mpr
                          h))))
                      · have ht_Uqy : t ∈ U_qy \ {r} ∨ t = q := by
                          rcases htU_fin with
                            ⟨⟨⟨⟨⟨htU, htu⟩ | htx_eq, htw₁⟩ | htz_eq, htq⟩ | hty_eq, htr⟩ |
                            htw₁_eq, hnw₁⟩ | htq_eq
                          · exact Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨htU, htu⟩, htw₁⟩, htq⟩, htr⟩
                          · rw [Set.mem_singleton_iff] at htx_eq; subst t
                            exact Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩,
                              fun h ↦ hxU (h ▸ hqU)⟩, fun h ↦ hxU (h ▸ hrU)⟩
                          · rw [Set.mem_singleton_iff] at htz_eq; subst t
                            exact Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩, fun h ↦ hzU
                              (h ▸ hrU)⟩
                          · rw [Set.mem_singleton_iff] at hty_eq; subst t
                            exact Or.inl ⟨Or.inr rfl, fun h ↦ hy_eq_or_not.elim
                              (fun hyu ↦ hru ((Set.mem_singleton_iff.mp h) ▸ hyu))
                              (fun hyU ↦ hyU ((Set.mem_singleton_iff.mp h) ▸ hrU))⟩
                          · exact absurd htw₁_eq hnw₁
                          · exact Or.inr (Set.mem_singleton_iff.mp htq_eq)
                        rcases ht_Uqy with ⟨htUqy, htr_ne⟩ | ht_is_q
                        · have htr_ne' : r ≠ t := fun h ↦ htr_ne (Set.mem_singleton_iff.mpr h.symm)
                          have h4 : 4 ≤ U_qy.ncard := by
                            rw [hncard_W, (hcard_congr rfl).trans hU_qy_card]; exact hU4_fin
                          exact not_twins_in_primeSet (by omega)
                            hU_qy_prime hrU_qy' htUqy htr_ne'
                            fun v hvUqy hvr hvt ↦ by
                              have hvU_fin : v ∈ U_fin := by
                                by_cases hvq : v = q
                                · exact hvq ▸ hqU_fin
                                · rcases hvUqy with ⟨⟨⟨hvU, hvu⟩ | hvx_eq, hvw₁⟩ | hvz_eq, hvq'⟩ |
                                  hvy_eq
                                  · exact Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩,
                                    hvw₁⟩, hvq'⟩, hvr⟩, hvw₁⟩
                                  · rw [Set.mem_singleton_iff] at hvx_eq; subst v
                                    exact Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inr rfl, hvw₁⟩,
                                      hvq'⟩, hvr⟩, hvw₁⟩
                                  · rw [Set.mem_singleton_iff] at hvz_eq; subst v
                                    exact hzU_fin
                                  · rw [Set.mem_singleton_iff] at hvy_eq; subst v
                                    exact Or.inl ⟨Or.inl ⟨Or.inr rfl, hvr⟩, hyw₁_ne⟩
                              simpa [adj_comm] using htwt v hvU_fin hvt
                        · subst t
                          -- t = q: then {w₁, q, r} is a 3-element proper module of U,
                          -- contradicting hU!
                          have hxq : x ≠ q := fun h ↦ hxU (h ▸ hqU)
                          have hw₁q_ne : w₁ ≠ q := fun h ↦ hqw₁ (Set.mem_singleton_iff.mpr h.symm)
                          have hqr_ne : q ≠ r := fun h ↦ hrq (Set.mem_singleton_iff.mpr h.symm)
                          have hw₁r_ne : w₁ ≠ r := fun h ↦ hrw₁ (Set.mem_singleton_iff.mpr h.symm)
                          let M3 : Set U := {v : U | v.1 = w₁ ∨ v.1 = q ∨ v.1 = r}
                          have hM3_mod : IsModule (G.induce U) M3 := by
                            intro v hvM3
                            have hvw₁ : v.1 ≠ w₁ := fun h ↦ hvM3 (Or.inl h)
                            have hvq : v.1 ≠ q := fun h ↦ hvM3 (Or.inr (Or.inl h))
                            have hvr : v.1 ≠ r := fun h ↦ hvM3 (Or.inr (Or.inr h))
                            have hvw₁_r : G.Adj v.1 w₁ ↔ G.Adj v.1 r := by
                              by_cases hvu : v.1 = u.1
                              · rw [hvu]
                                have hw₁x_u : G.Adj w₁ u.1 ↔ G.Adj w₁ x :=
                                  (G.adj_comm w₁ u.1).trans ((hx_agrees w₁ hw₁U hw₁u).symm.trans
                                  (G.adj_comm x w₁))
                                have hrx_u : G.Adj r u.1 ↔ G.Adj r x :=
                                  (G.adj_comm r u.1).trans ((hx_agrees r hrU hru).symm.trans
                                  (G.adj_comm x r))
                                have hxU_qy : x ∈ U_qy :=
                                  Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩, hxq⟩
                                exact (G.adj_comm u.1 w₁).trans
                                  (hw₁x_u.trans ((htwr x hxU_qy (fun h ↦ hxU (h ▸ hrU))).trans
                                    (hrx_u.symm.trans (G.adj_comm r u.1))))
                              · have hvU_qy : v.1 ∈ U_qy :=
                                  Or.inl ⟨Or.inl ⟨Or.inl ⟨v.2, hvu⟩, hvw₁⟩, hvq⟩
                                exact (G.adj_comm v.1 w₁).trans ((htwr v.1 hvU_qy hvr).trans
                                  (G.adj_comm r v.1))
                            have hvr_q : G.Adj v.1 r ↔ G.Adj v.1 q := by
                              by_cases hvu : v.1 = u.1
                              · rw [hvu]
                                have hrx_u : G.Adj r u.1 ↔ G.Adj r x :=
                                  (G.adj_comm r u.1).trans ((hx_agrees r hrU hru).symm.trans
                                  (G.adj_comm x r))
                                have hqx_u : G.Adj q u.1 ↔ G.Adj q x :=
                                  (G.adj_comm q u.1).trans ((hx_agrees q hqU hqu).symm.trans
                                  (G.adj_comm x q))
                                have hxU_fin : x ∈ U_fin :=
                                  Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸
                                  hw₁U)⟩, hxq⟩,
                                    fun h ↦ hxU (h ▸ hrU)⟩, fun h ↦ hxU (h ▸ hw₁U)⟩
                                exact (G.adj_comm u.1 r).trans
                                  (hrx_u.trans ((htwt x hxU_fin hxq).trans
                                    (hqx_u.symm.trans (G.adj_comm q u.1))))
                              · have hvU_fin : v.1 ∈ U_fin :=
                                  Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨Or.inl ⟨v.2, hvu⟩, hvw₁⟩, hvq⟩,
                                  hvr⟩, hvw₁⟩
                                exact (G.adj_comm v.1 r).trans ((htwt v.1 hvU_fin hvq).trans
                                  (G.adj_comm q v.1))
                            by_cases hadj : G.Adj v.1 w₁
                            · left; rintro m (hm1 | hm2 | hm3)
                              · change G.Adj v.1 m.1; rw [hm1]; exact hadj
                              · change G.Adj v.1 m.1; rw [hm2]; exact hvr_q.mp (hvw₁_r.mp hadj)
                              · change G.Adj v.1 m.1; rw [hm3]; exact hvw₁_r.mp hadj
                            · right; rintro m (hm1 | hm2 | hm3)
                              · change ¬ G.Adj v.1 m.1; rw [hm1]; exact hadj
                              · change ¬ G.Adj v.1 m.1; rw [hm2]; exact fun h ↦ hadj (hvw₁_r.mpr
                                (hvr_q.mpr h))
                              · change ¬ G.Adj v.1 m.1; rw [hm3]; exact fun h ↦ hadj (hvw₁_r.mpr h)
                          have hM3_nt : Nontrivial {x : U // x ∈ M3} :=
                            ⟨⟨⟨w₁, hw₁U⟩, Or.inl rfl⟩, ⟨⟨q, hqU⟩, Or.inr (Or.inl rfl)⟩,
                              fun h ↦ hw₁q_ne (congrArg (fun a ↦ a.1.1) h)⟩
                          have hM3_univ : M3 = Set.univ := hU M3 hM3_mod hM3_nt
                          have hsub3 : Finset.univ.filter (· ∈ U) ⊆ ({w₁, q, r} : Finset W) := by
                            intro v hv
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                            have hm : (⟨v, hv⟩ : U) ∈ M3 := hM3_univ ▸ Set.mem_univ _
                            simp only [Finset.mem_insert, Finset.mem_singleton]
                            exact hm
                          have hle3 : (Finset.univ.filter (· ∈ U)).card ≤ 3 :=
                            (Finset.card_le_card hsub3).trans (by
                              calc ({w₁, q, r} : Finset W).card ≤ ({q, r} : Finset W).card + 1 :=
                                Finset.card_insert_le _ _
                                _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                                _ = 3 := rfl)
                          omega
                · rw [Set.mem_singleton_iff] at hrx_eq; subst r
                  have hzU_qy : z ∈ U_qy :=
                    Or.inl ⟨Or.inr rfl, fun h ↦ hzU (h ▸ hqU)⟩
                  exact hndiff ((G.adj_comm z x).trans ((htwr z hzU_qy hz_ne_x).symm.trans hw₁z))
                · rw [Set.mem_singleton_iff] at hrz_eq; subst r
                  exact hw₁y (htwr y (Or.inr rfl) hz_ne_y.symm)
                · rw [Set.mem_singleton_iff] at hry_eq; subst r
                  have hw₁q_ne : w₁ ≠ q := fun h ↦ hqw₁ (Set.mem_singleton_iff.mpr h.symm)
                  exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hw₁U hqU hw₁q_ne
                    fun v hvU hvw₁ hvq ↦ by
                      have hxq : x ≠ q := fun h ↦ hxU (h ▸ hqU)
                      have hxU'' : x ∈ U'' := Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩
                      have hxU_qy : x ∈ U_qy := Or.inl ⟨hxU'', hxq⟩
                      by_cases hvu : v = u.1
                      · subst hvu
                        have hw₁x_eq : G.Adj w₁ x ↔ G.Adj w₁ u.1 := by
                          simpa [adj_comm] using hx_agrees w₁ hw₁U hw₁u
                        have hqx_eq : G.Adj q x ↔ G.Adj q u.1 := by
                          simpa [adj_comm] using hx_agrees q hqU hqu
                        simpa [adj_comm] using
                          hw₁x_eq.symm.trans ((htwr x hxU_qy hxy).trans
                            ((htwq x hxU'' hxq).trans hqx_eq))
                      · have hvU'' : v ∈ U'' := Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩
                        have hvU_qy : v ∈ U_qy := Or.inl ⟨hvU'', hvq⟩
                        have hvy : v ≠ y := fun h ↦
                          hy_eq_or_not.elim (fun hyu ↦ hvu (h.trans hyu)) (fun hyU ↦ hyU (h ▸ hvU))
                        simpa [adj_comm] using (htwr v hvU_qy hvy).trans (htwq v hvU'' hvq)
            · rw [Set.mem_singleton_iff] at hqx_eq; subst q
              exact hndiff ((G.adj_comm z x).trans ((htwq z (Or.inr rfl) hz_ne_x).symm.trans
                (G.adj_comm y z)))
            · rw [Set.mem_singleton_iff] at hqz_eq; subst q
              -- Swap z ↦ y in U'' to obtain prime U_yz = (Ux \ {w₁}) ∪ {y} of size |U|, then add
              -- w₁!
              let U_yz : Set W := (U'' \ {z}) ∪ {y}
              have hU_yz_prime : IsPrimeSet G U_yz :=
                isPrimeSet_swap_vertex hU''_prime (Or.inr rfl) hyU'' htwq
              have hU_yz_card : (Finset.univ.filter (· ∈ U_yz)).card = (Finset.univ.filter (· ∈
                U)).card :=
                ((hcard_congr rfl).trans (hcard_swap U'' z y (Or.inr rfl) hyU'')).trans
                  ((hcard_congr rfl).trans hU''_card)
              have hw₁U_yz : w₁ ∉ U_yz := by
                rintro (⟨⟨⟨_, _⟩ | hw₁x_eq, hne⟩ | hw₁z_eq, _⟩ | hw₁y_eq)
                · exact hne rfl
                · exact hxU ((Set.mem_singleton_iff.mp hw₁x_eq) ▸ hw₁U)
                · exact hzU ((Set.mem_singleton_iff.mp hw₁z_eq) ▸ hw₁U)
                · exact hw₁u ((Set.mem_singleton_iff.mp hw₁y_eq).trans
                    (hT_not_U_other hyT ((Set.mem_singleton_iff.mp hw₁y_eq) ▸ hw₁U)))
              have hnot_U_yz_w₁ : ¬ IsPrimeSet G (insert w₁ U_yz) := by
                rw [← Set.union_singleton]
                exact hno_ext (U_yz ∪ {w₁})
                  (((hcard_congr rfl).trans (hcard_ins U_yz w₁ hw₁U_yz)).trans
                    (congrArg (· + 1) ((hcard_congr rfl).trans hU_yz_card)))
              have hyw₁_ne : y ≠ w₁ := fun h ↦
                hy_eq_or_not.elim (fun hyu ↦ hw₁u (h ▸ hyu)) (fun hyU ↦ hyU (h ▸ hw₁U))
              have hw₁y : ¬ (G.Adj w₁ y ↔ G.Adj z y) := fun h ↦
                hw₁_u_opp ((by simpa [adj_comm] using hy_agrees w₁ hw₁U hw₁u : G.Adj w₁ y ↔ G.Adj
                w₁ u.1).symm.trans h)
              have hxU_yz : x ∈ U_yz :=
                Or.inl ⟨Or.inl ⟨Or.inr rfl, fun h ↦ hxU (h ▸ hw₁U)⟩, fun h ↦ hz_ne_x
                (Set.mem_singleton_iff.mp h).symm⟩
              have hyU_yz : y ∈ U_yz := Or.inr rfl
              rcases not_isPrimeSet_insert hU_yz_prime hw₁U_yz hnot_U_yz_w₁ with
                hall2 | hnone2 | ⟨s, hsU_yz, htws⟩
              · exact hw₁y (iff_of_true (hall2 y hyU_yz)
                  (by
                    obtain ⟨v, hvU, hvu, hvw₁⟩ : ∃ v ∈ U, v ≠ u.1 ∧ v ≠ w₁ := by
                      by_contra hnone_v; push Not at hnone_v
                      have hsub2 : Finset.univ.filter (· ∈ U) ⊆ ({u.1, w₁} : Finset W) := by
                        intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                        simp only [Finset.mem_insert, Finset.mem_singleton]
                        by_cases hvu : v = u.1; · exact Or.inl hvu
                        · exact Or.inr (hnone_v v hv hvu)
                      have hle2 : (Finset.univ.filter (· ∈ U)).card ≤ 2 :=
                        (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
                      omega
                    have hvU_yz : v ∈ U_yz :=
                      Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩, fun h ↦ hzU (h ▸ hvU)⟩
                    exact (hw₁_unif_rest v hvU hvu hvw₁).mp (hall2 v hvU_yz)))
              · exact hw₁y (iff_of_false (hnone2 y hyU_yz) fun hzy_t ↦ by
                  obtain ⟨v, hvU, hvu, hvw₁⟩ : ∃ v ∈ U, v ≠ u.1 ∧ v ≠ w₁ := by
                    by_contra hnone_v; push Not at hnone_v
                    have hsub2 : Finset.univ.filter (· ∈ U) ⊆ ({u.1, w₁} : Finset W) := by
                      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                      simp only [Finset.mem_insert, Finset.mem_singleton]
                      by_cases hvu : v = u.1; · exact Or.inl hvu
                      · exact Or.inr (hnone_v v hv hvu)
                    have hle2 : (Finset.univ.filter (· ∈ U)).card ≤ 2 :=
                      (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
                    omega
                  have hvU_yz : v ∈ U_yz :=
                    Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩, fun h ↦ hzU (h ▸ hvU)⟩
                  exact hnone2 v hvU_yz ((hw₁_unif_rest v hvU hvu hvw₁).mpr hzy_t))
              · rcases hsU_yz with ⟨⟨⟨hsU, hsu⟩ | hsx_eq, hsw₁⟩ | hsz_eq, _⟩ | hsy_eq
                · have hw₁s_ne : w₁ ≠ s := fun h ↦ hsw₁ (Set.mem_singleton_iff.mpr h.symm)
                  exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hw₁U hsU hw₁s_ne
                    fun v hvU hvw₁ hvs ↦ by
                      by_cases hvu : v = u.1
                      · subst hvu
                        have hw₁x_eq : G.Adj w₁ x ↔ G.Adj w₁ u.1 := by
                          simpa [adj_comm] using hx_agrees w₁ hw₁U hw₁u
                        have hsx_eq : G.Adj s x ↔ G.Adj s u.1 := by
                          simpa [adj_comm] using hx_agrees s hsU hsu
                        simpa [adj_comm] using
                          hw₁x_eq.symm.trans ((htws x hxU_yz (fun h ↦ hxU (h ▸ hsU))).trans hsx_eq)
                      · have hvU_yz : v ∈ U_yz :=
                          Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩, fun h ↦ hzU (h ▸ hvU)⟩
                        exact (G.adj_comm v w₁).trans ((htws v hvU_yz hvs).trans (G.adj_comm s v))
                · rw [Set.mem_singleton_iff] at hsx_eq; subst s
                  have hu_rest : ∀ v ∈ U, v ≠ u.1 → v ≠ w₁ → (G.Adj u.1 v ↔ G.Adj z y) := by
                    intro v hvU hvu hvw₁
                    have hvU_yz : v ∈ U_yz :=
                      Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩, fun h ↦ hzU (h ▸ hvU)⟩
                    have hvx : v ≠ x := fun h ↦ hxU (h ▸ hvU)
                    calc G.Adj u.1 v ↔ G.Adj x v := (hx_agrees v hvU hvu).symm
                      _ ↔ G.Adj w₁ v := (htws v hvU_yz hvx).symm
                      _ ↔ G.Adj z y := hw₁_unif_rest v hvU hvu hvw₁
                  exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU u.2 hw₁U hw₁u.symm
                    fun v hvU hvu hvw₁ ↦ by
                      simpa [adj_comm] using
                        (hu_rest v hvU hvu hvw₁).trans (hw₁_unif_rest v hvU hvu hvw₁).symm
                · exact absurd (Set.mem_singleton_iff.mp hsz_eq) (by assumption)
                · rw [Set.mem_singleton_iff] at hsy_eq; subst s
                  have hu_rest : ∀ v ∈ U, v ≠ u.1 → v ≠ w₁ → (G.Adj u.1 v ↔ G.Adj z y) := by
                    intro v hvU hvu hvw₁
                    have hvU_yz : v ∈ U_yz :=
                      Or.inl ⟨Or.inl ⟨Or.inl ⟨hvU, hvu⟩, hvw₁⟩, fun h ↦ hzU (h ▸ hvU)⟩
                    have hvy : v ≠ y := fun h ↦
                      hy_eq_or_not.elim (fun hyu ↦ hvu (h.trans hyu)) (fun hyU ↦ hyU (h ▸ hvU))
                    calc G.Adj u.1 v ↔ G.Adj y v := (hy_agrees v hvU hvu).symm
                      _ ↔ G.Adj w₁ v := (htws v hvU_yz hvy).symm
                      _ ↔ G.Adj z y := hw₁_unif_rest v hvU hvu hvw₁
                  exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU u.2 hw₁U hw₁u.symm
                    fun v hvU hvu hvw₁ ↦ by
                      simpa [adj_comm] using
                        (hu_rest v hvU hvu hvw₁).trans (hw₁_unif_rest v hvU hvu hvw₁).symm
      -- Dispatch hcrit_x and hcrit_y!
      have hv₁Ux : v₁ ∈ Ux := Or.inl ⟨hv₁U, hv₁u⟩
      have hv₁Uy : v₁ ∈ Uy := Or.inl ⟨hv₁U, hv₁u⟩
      rcases hcrit_x with hallx | hnonex | ⟨w₁, hw₁Ux, htw₁⟩
      · rcases hcrit_y with hally | hnoney | ⟨w₂, hw₂Uy, htw₂⟩
        · exact hndiff (iff_of_true (hallx x (Or.inr rfl)) (hally y (Or.inr rfl)))
        · exact hnoney v₁ hv₁Uy (hallx v₁ hv₁Ux)
        · rcases hw₂Uy with ⟨hw₂U, hw₂u⟩ | rfl
          · exact hunif_plus_twin w₂ hw₂U hw₂u
              (fun v hvU hvu ↦ iff_of_true (hallx v (Or.inl ⟨hvU, hvu⟩)) (hallx x (Or.inr rfl)))
              htw₂
          · exact hnot_twin_y htw₂
      · rcases hcrit_y with hally | hnoney | ⟨w₂, hw₂Uy, htw₂⟩
        · exact hnonex v₁ hv₁Ux (hally v₁ hv₁Uy)
        · exact hndiff (iff_of_false (hnonex x (Or.inr rfl)) (hnoney y (Or.inr rfl)))
        · rcases hw₂Uy with ⟨hw₂U, hw₂u⟩ | rfl
          · exact hunif_plus_twin w₂ hw₂U hw₂u
              (fun v hvU hvu ↦ iff_of_false (hnonex v (Or.inl ⟨hvU, hvu⟩)) (hnonex x (Or.inr
              rfl))) htw₂
          · exact hnot_twin_y htw₂
      · rcases hw₁Ux with ⟨hw₁U, hw₁u⟩ | rfl
        · rcases hcrit_y with hally | hnoney | ⟨w₂, hw₂Uy, htw₂⟩
          · exact htwin_plus_unif w₁ hw₁U hw₁u htw₁
              (fun v hvU hvu ↦ iff_of_true (hally v (Or.inl ⟨hvU, hvu⟩)) (hally y (Or.inr rfl)))
          · exact htwin_plus_unif w₁ hw₁U hw₁u htw₁
              (fun v hvU hvu ↦ iff_of_false (hnoney v (Or.inl ⟨hvU, hvu⟩)) (hnoney y (Or.inr rfl)))
          · rcases hw₂Uy with ⟨hw₂U, hw₂u⟩ | rfl
            · by_cases hw12 : w₁ = w₂
              · subst hw12
                have hxw₁ : x ≠ w₁ := fun h ↦ hxU (h ▸ hw₁U)
                have hyw₁ : y ≠ w₁ := fun h ↦
                  hy_eq_or_not.elim (fun hyu ↦ hw₁u (h ▸ hyu)) (fun hyU ↦ hyU (h ▸ hw₁U))
                have hzx_w : G.Adj z x ↔ G.Adj w₁ u.1 :=
                  (htw₁ x (Or.inr rfl) hxw₁).trans
                    (by simpa [adj_comm] using hx_agrees w₁ hw₁U hw₁u)
                have hzy_w : G.Adj z y ↔ G.Adj w₁ u.1 :=
                  (htw₂ y (Or.inr rfl) hyw₁).trans
                    (by simpa [adj_comm] using hy_agrees w₁ hw₁U hw₁u)
                exact hndiff (hzx_w.trans hzy_w.symm)
              · -- w₁ ≠ w₂: use not_isPrimeSet_insert on U and z
                have hnot_Uz : ¬ IsPrimeSet G (insert z U) := by
                  rw [← Set.union_singleton]
                  exact hno_ext (U ∪ {z}) ((hcard_congr rfl).trans (hcard_ins U z hzU))
                rcases not_isPrimeSet_insert hU hzU hnot_Uz with hallU | hnoneU | ⟨w₀, hw₀U, htw₀⟩
                · exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hw₁U hw₂U hw12 fun v
                  hvU hvw₁ hvw₂ ↦ by
                    by_cases hvu : v = u.1
                    · subst hvu
                      obtain ⟨b₁, hb₁U, hb₁w₁, hnb₁⟩ :=
                        (not_uniform_in_primeSet (by rw [hncard_W]; omega) hU hw₁U).2
                      have hb₁u : b₁ = u.1 := by
                        by_contra hb₁u
                        exact hnb₁ ((htw₁ b₁ (Or.inl ⟨hb₁U, hb₁u⟩) hb₁w₁).mp (hallU b₁ hb₁U))
                      obtain ⟨b₂, hb₂U, hb₂w₂, hnb₂⟩ :=
                        (not_uniform_in_primeSet (by rw [hncard_W]; omega) hU hw₂U).2
                      have hb₂u : b₂ = u.1 := by
                        by_contra hb₂u
                        exact hnb₂ ((htw₂ b₂ (Or.inl ⟨hb₂U, hb₂u⟩) hb₂w₂).mp (hallU b₂ hb₂U))
                      exact iff_of_false (fun h ↦ (hb₁u ▸ hnb₁) h.symm)
                        (fun h ↦ (hb₂u ▸ hnb₂) h.symm)
                    · simpa [adj_comm] using
                        ((htw₁ v (Or.inl ⟨hvU, hvu⟩) hvw₁).symm.trans (iff_of_true (hallU v hvU)
                        (hallU v hvU))).trans
                          (htw₂ v (Or.inl ⟨hvU, hvu⟩) hvw₂)
                · exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hw₁U hw₂U hw12 fun v
                  hvU hvw₁ hvw₂ ↦ by
                    by_cases hvu : v = u.1
                    · subst hvu
                      obtain ⟨a₁, ha₁U, ha₁w₁, ha₁⟩ :=
                        (not_uniform_in_primeSet (by rw [hncard_W]; omega) hU hw₁U).1
                      have ha₁u : a₁ = u.1 := by
                        by_contra ha₁u
                        exact hnoneU a₁ ha₁U ((htw₁ a₁ (Or.inl ⟨ha₁U, ha₁u⟩) ha₁w₁).mpr ha₁)
                      obtain ⟨a₂, ha₂U, ha₂w₂, ha₂⟩ :=
                        (not_uniform_in_primeSet (by rw [hncard_W]; omega) hU hw₂U).1
                      have ha₂u : a₂ = u.1 := by
                        by_contra ha₂u
                        exact hnoneU a₂ ha₂U ((htw₂ a₂ (Or.inl ⟨ha₂U, ha₂u⟩) ha₂w₂).mpr ha₂)
                      exact iff_of_true (ha₁u ▸ ha₁).symm (ha₂u ▸ ha₂).symm
                    · simpa [adj_comm] using
                        ((htw₁ v (Or.inl ⟨hvU, hvu⟩) hvw₁).symm.trans (iff_of_false (hnoneU v hvU)
                        (hnoneU v hvU))).trans
                          (htw₂ v (Or.inl ⟨hvU, hvu⟩) hvw₂)
                · -- z is a twin of w₀ ∈ U on U \ {w₀}
                  have hw₀_ne_u : w₀ ≠ u.1 := fun h ↦ hzT (by simpa [T, h] using htw₀)
                  have hzx_0 : G.Adj z x ↔ G.Adj w₁ u.1 :=
                    (htw₁ x (Or.inr rfl) (fun h ↦ hxU (h ▸ hw₁U))).trans
                      (by simpa [adj_comm] using hx_agrees w₁ hw₁U hw₁u)
                  have hyw₂_ne' : y ≠ w₂ := fun h ↦
                    hy_eq_or_not.elim (fun hyu ↦ hw₂u (h ▸ hyu)) (fun hyU ↦ hyU (h ▸ hw₂U))
                  have hzy_0 : G.Adj z y ↔ G.Adj w₂ u.1 :=
                    (htw₂ y (Or.inr rfl) hyw₂_ne').trans
                      (by simpa [adj_comm] using hy_agrees w₂ hw₂U hw₂u)
                  by_cases hw01 : w₀ = w₁
                  · subst w₀
                    exact prime_extension_double_twin G U hU4_fin hU
                      (fun U' _ h ↦ hno_ext2 U' (by convert h))
                      u z hzU hzT w₁ w₂ x y Ux Uy hw₁U hw₁u hw₂U hw₂u hxT hyT hndiff rfl rfl
                      htw₀ htw₁ htw₂
                  · by_cases hw02 : w₀ = w₂
                    · subst w₀
                      exact prime_extension_double_twin G U hU4_fin hU
                        (fun U' _ h ↦ hno_ext2 U' (by convert h))
                        u z hzU hzT w₂ w₁ y x Uy Ux hw₂U hw₂u hw₁U hw₁u hyT hxT
                        (fun h ↦ hndiff h.symm) rfl rfl
                        htw₀ htw₂ htw₁
                    · -- w₀ ≠ w₁ and w₀ ≠ w₂: either {w₀, w₁} or {w₀, w₂} are twins in U!
                      have hw₀_agree_w₁ : ∀ v ∈ U, v ≠ u.1 → v ≠ w₀ → v ≠ w₁ → (G.Adj w₀ v ↔ G.Adj
                        w₁ v) := by
                        intro v hvU hvu hvw₀ hvw₁
                        exact (htw₀ v hvU hvw₀).symm.trans (htw₁ v (Or.inl ⟨hvU, hvu⟩) hvw₁)
                      have hw₀_agree_w₂ : ∀ v ∈ U, v ≠ u.1 → v ≠ w₀ → v ≠ w₂ → (G.Adj w₀ v ↔ G.Adj
                        w₂ v) := by
                        intro v hvU hvu hvw₀ hvw₂
                        exact (htw₀ v hvU hvw₀).symm.trans (htw₂ v (Or.inl ⟨hvU, hvu⟩) hvw₂)
                      have hzu_w₀ : G.Adj z u.1 ↔ G.Adj w₀ u.1 := htw₀ u.1 u.2 hw₀_ne_u.symm
                      by_cases hzu_x : G.Adj z u.1 ↔ G.Adj z x
                      · exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hw₀U hw₁U hw01
                          fun v hvU hvw₀ hvw₁ ↦ by
                            by_cases hvu : v = u.1
                            · subst v; exact (by simpa [adj_comm] using (hzu_w₀.symm.trans
                              (hzu_x.trans hzx_0)))
                            · exact (G.adj_comm v w₀).trans ((hw₀_agree_w₁ v hvU hvu hvw₀
                              hvw₁).trans (G.adj_comm w₁ v))
                      · have hzu_y : G.Adj z u.1 ↔ G.Adj z y :=
                          ⟨fun hzu' ↦ by_contra fun hnzy ↦ hndiff (iff_of_false (fun hzx ↦ hzu_x
                          (iff_of_true hzu' hzx)) hnzy),
                           fun hzy' ↦ by_contra fun hnzu ↦ hndiff (iff_of_true (by_contra fun
                           hnzx ↦ hzu_x (iff_of_false hnzu hnzx)) hzy')⟩
                        exact not_twins_in_primeSet (by rw [hncard_W]; omega) hU hw₀U hw₂U hw02
                          fun v hvU hvw₀ hvw₂ ↦ by
                          by_cases hvu : v = u.1
                          · subst v; exact (by simpa [adj_comm] using (hzu_w₀.symm.trans
                            (hzu_y.trans hzy_0)))
                          · exact (G.adj_comm v w₀).trans ((hw₀_agree_w₂ v hvU hvu hvw₀
                            hvw₂).trans (G.adj_comm w₂ v))
            · exact hnot_twin_y htw₂
        · exact hnot_twin_x htw₁
    have hndiff' : ¬ (G.Adj z x ↔ G.Adj z y) := by
      rcases hndiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro heq
      · exact h2 (heq.mp h1)
      · exact h1 (heq.mpr h2)
    by_cases hxu : x = u.1
    · have hyu : y ≠ u.1 := fun h ↦ hxy (hxu.trans h.symm)
      exact h_step_ne y x hyT hxT hyu hxy.symm (fun h ↦ hndiff' h.symm)
    · exact h_step_ne x y hxT hyT hxu hxy hndiff'

end PrimeDeletion

end Papers.arxiv_2401_01954

