module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.ComplCycleBasic

/-!
# Sharp Lower Bound on `rvcl(complCycleGraph n)` (`n ≥ 7`)

Proves the sharp lower bound `(n + 6) / 3 ≤ r` for every `r`-locating-rainbow coloring of the
complement cycle graph `complCycleGraph n` (`n ≥ 7`), via color-class multiplicity and
distance-$2$ counting bounds.
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

private lemma two_neighbors_eq_imp_eq {n : ℕ} [NeZero n] (hn : 5 ≤ n) {v₁ v₂ : Fin n}
    (h1 : v₁ - 1 = v₂ - 1 ∨ v₁ - 1 = v₂ + 1)
    (h2 : v₁ + 1 = v₂ - 1 ∨ v₁ + 1 = v₂ + 1) : v₁ = v₂ := by
  rcases h1 with h1l | h1r <;> rcases h2 with h2l | h2r
  · exact sub_left_inj.mp h1l
  · exact add_right_cancel h2r
  · exfalso
    have hsum1 : (v₁ + 1) - (v₁ - 1) = (1 + 1 : Fin n) := by abel
    have hsum2 : (v₂ - 1) - (v₂ + 1) = -(1 + 1 : Fin n) := by abel
    have heq : (1 + 1 : Fin n) = -(1 + 1) :=
      calc (1 + 1 : Fin n) = (v₁ + 1) - (v₁ - 1) := hsum1.symm
        _ = (v₂ - 1) - (v₂ + 1) := by rw [h1r, h2l]
        _ = -(1 + 1) := hsum2
    have h4 : (1 + 1 + (1 + 1) : Fin n) = 0 := eq_neg_iff_add_eq_zero.mp heq
    have hv := congrArg Fin.val h4
    have h1val : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    simp only [Fin.val_add, Fin.val_zero, h1val] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n),
      Nat.mod_eq_of_lt (by omega : 1 + 1 + (1 + 1) < n)] at hv
    omega
  · exact add_right_cancel h2r

private lemma card_colorCode_eq_two_le_one_of_card_eq_two {n r : ℕ} [NeZero n] (hn : 5 ≤ n)
    (c : Fin n → Fin r) (w : Fin r)
    (hcard2 : (Finset.univ.filter fun u : Fin n ↦ c u = w).card = 2) :
    (Finset.univ.filter fun v : Fin n ↦ (complCycleGraph n).colorCode c v w = 2).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [Finset.mem_filter] at hv₁ hv₂
  obtain ⟨u₁, u₂, hu12, hset⟩ := Finset.card_eq_two.mp hcard2
  have hm1 : u₁ ∈ Finset.univ.filter fun u : Fin n ↦ c u = w := by
    rw [hset]; exact Finset.mem_insert_self u₁ {u₂}
  have hm2 : u₂ ∈ Finset.univ.filter fun u : Fin n ↦ c u = w := by
    rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
  have hw_range : w ∈ Set.range c := ⟨u₁, (Finset.mem_filter.mp hm1).2⟩
  have hsv1 := (complCycleGraph_colorCode_eq_two_iff hn v₁ hw_range).mp hv₁.2
  have hsv2 := (complCycleGraph_colorCode_eq_two_iff hn v₂ hw_range).mp hv₂.2
  have hcu1 : c u₁ = w := (Finset.mem_filter.mp hm1).2
  have hcu2 : c u₂ = w := (Finset.mem_filter.mp hm2).2
  have h_u1_v1 := hsv1.2 u₁ hcu1
  have h_u2_v1 := hsv1.2 u₂ hcu2
  have h_u1_v2 := hsv2.2 u₁ hcu1
  have h_u2_v2 := hsv2.2 u₂ hcu2
  have h_v1_sub : v₁ - 1 = u₁ ∨ v₁ - 1 = u₂ := by
    rcases h_u1_v1 with h1 | h1 <;> rcases h_u2_v1 with h2 | h2
    · exact absurd (h1.trans h2.symm) hu12
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
    · exact absurd (h1.trans h2.symm) hu12
  have h_v1_add : v₁ + 1 = u₁ ∨ v₁ + 1 = u₂ := by
    rcases h_u1_v1 with h1 | h1 <;> rcases h_u2_v1 with h2 | h2
    · exact absurd (h1.trans h2.symm) hu12
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm
    · exact absurd (h1.trans h2.symm) hu12
  have h_v1m : v₁ - 1 = v₂ - 1 ∨ v₁ - 1 = v₂ + 1 := by
    rcases h_v1_sub with h | h
    · rw [h]; exact h_u1_v2
    · rw [h]; exact h_u2_v2
  have h_v1p : v₁ + 1 = v₂ - 1 ∨ v₁ + 1 = v₂ + 1 := by
    rcases h_v1_add with h | h
    · rw [h]; exact h_u1_v2
    · rw [h]; exact h_u2_v2
  exact two_neighbors_eq_imp_eq hn h_v1m h_v1p

private lemma card_colorCode_eq_two_eq_zero_of_three_le {n r : ℕ} [NeZero n] (hn : 5 ≤ n)
    (c : Fin n → Fin r) (w : Fin r)
    (hcard3 : 3 ≤ (Finset.univ.filter fun u : Fin n ↦ c u = w).card) :
    (Finset.univ.filter fun v : Fin n ↦ (complCycleGraph n).colorCode c v w = 2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [Finset.mem_filter] at hv
  have hw_range : w ∈ Set.range c := by
    have hpos : 0 < (Finset.univ.filter fun u : Fin n ↦ c u = w).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  have hsv := (complCycleGraph_colorCode_eq_two_iff hn v hw_range).mp hv.2
  have hsub : (Finset.univ.filter fun u : Fin n ↦ c u = w) ⊆ {v - 1, v + 1} := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hsv.2 u (Finset.mem_filter.mp hu).2
  have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
  omega

private lemma card_colorCode_eq_two_eq_zero_of_card_zero {n r : ℕ} (c : Fin n → Fin r) (w : Fin r)
    (hcard0 : (Finset.univ.filter fun u : Fin n ↦ c u = w).card = 0) :
    (Finset.univ.filter fun v : Fin n ↦ (complCycleGraph n).colorCode c v w = 2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [Finset.mem_filter] at hv
  have hnot : w ∉ Set.range c := fun ⟨u, hu⟩ ↦ by
    have hm : u ∈ Finset.univ.filter fun u : Fin n ↦ c u = w := by simp [hu]
    rw [Finset.card_eq_zero.mp hcard0] at hm
    exact Finset.notMem_empty u hm
  have htop := colorClassEDist_eq_top_of_notMem_range (G := complCycleGraph n) hnot (v := v)
  have heq : (complCycleGraph n).colorCode c v w = ⊤ := by rw [colorCode_apply, htop]
  rw [hv.2] at heq
  exact absurd heq (by decide)

private lemma card_twoEntries_eq_zero_le_one {n r : ℕ} (hn : 5 ≤ n) {c : Fin n → Fin r}
    (hc : (complCycleGraph n).IsLocatingRainbowColoring c) (a : Fin r) :
    (Finset.univ.filter fun v : Fin n ↦
      c v = a ∧ (Finset.univ.filter fun w : Fin r ↦
        (complCycleGraph n).colorCode c v w = 2).card = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [Finset.mem_filter] at hv₁ hv₂
  refine hc.injective_colorCode (funext fun w ↦ ?_)
  by_cases hwa : w = a
  · subst hwa
    rw [colorCode_apply, colorCode_apply, ← hv₁.2.1, colorClassEDist_self, hv₁.2.1, ← hv₂.2.1,
      colorClassEDist_self]
  · by_cases hw_range : w ∈ Set.range c
    · have hne1 : c v₁ ≠ w := fun h ↦ hwa (h.symm.trans hv₁.2.1)
      have hne2 : c v₂ ≠ w := fun h ↦ hwa (h.symm.trans hv₂.2.1)
      have hn1 : (complCycleGraph n).colorCode c v₁ w ≠ 2 := fun h2 ↦ by
        have hm : w ∈ Finset.univ.filter fun w : Fin r ↦
            (complCycleGraph n).colorCode c v₁ w = 2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        rw [Finset.card_eq_zero.mp hv₁.2.2] at hm
        exact Finset.notMem_empty w hm
      have hn2 : (complCycleGraph n).colorCode c v₂ w ≠ 2 := fun h2 ↦ by
        have hm : w ∈ Finset.univ.filter fun w : Fin r ↦
            (complCycleGraph n).colorCode c v₂ w = 2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        rw [Finset.card_eq_zero.mp hv₂.2.2] at hm
        exact Finset.notMem_empty w hm
      have h1 := (complCycleGraph_colorCode_eq_one_or_two hn c v₁ hw_range hne1).resolve_right hn1
      have h2 := (complCycleGraph_colorCode_eq_one_or_two hn c v₂ hw_range hne2).resolve_right hn2
      rw [h1, h2]
    · rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range hw_range,
        colorClassEDist_eq_top_of_notMem_range hw_range]

private lemma card_twoEntries_eq_one_le_sub_one {n r : ℕ} (hn : 5 ≤ n) {c : Fin n → Fin r}
    (hc : (complCycleGraph n).IsLocatingRainbowColoring c) (a : Fin r) :
    (Finset.univ.filter fun v : Fin n ↦
      c v = a ∧ (Finset.univ.filter fun w : Fin r ↦
        (complCycleGraph n).colorCode c v w = 2).card = 1).card ≤ r - 1 := by
  let V₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    c v = a ∧ (Finset.univ.filter fun w : Fin r ↦
      (complCycleGraph n).colorCode c v w = 2).card = 1
  change V₁.card ≤ r - 1
  have hex : ∀ v ∈ V₁, ∃ b : Fin r, b ≠ a ∧
      (Finset.univ.filter fun w : Fin r ↦ (complCycleGraph n).colorCode c v w = 2) = {b} := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hv.2.2
    have hmem : b ∈ Finset.univ.filter fun w : Fin r ↦
        (complCycleGraph n).colorCode c v w = 2 := by
      rw [hb]
      exact Finset.mem_singleton_self b
    have hb2 : (complCycleGraph n).colorCode c v b = 2 := (Finset.mem_filter.mp hmem).2
    have hba : b ≠ a := by
      rintro rfl
      rw [colorCode_apply, ← hv.2.1, colorClassEDist_self] at hb2
      exact absurd hb2 (by decide)
    exact ⟨b, hba, hb⟩
  let g : Fin n → Fin r := fun v ↦
    if hv : v ∈ V₁ then Classical.choose (hex v hv) else a
  have hg_maps : Set.MapsTo g (V₁ : Set (Fin n)) (Finset.univ.erase a : Finset (Fin r)) := by
    intro v hv
    have hv' : v ∈ V₁ := Finset.mem_coe.mp hv
    simp only [g, hv', ↓reduceDIte, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact (Classical.choose_spec (hex v hv')).1
  have hg_inj : Set.InjOn g (V₁ : Set (Fin n)) := by
    intro v₁ hv₁ v₂ hv₂ hge
    have hv₁' : v₁ ∈ V₁ := Finset.mem_coe.mp hv₁
    have hv₂' : v₂ ∈ V₁ := Finset.mem_coe.mp hv₂
    have hs1 := Classical.choose_spec (hex v₁ hv₁')
    have hs2 := Classical.choose_spec (hex v₂ hv₂')
    have hb_eq : Classical.choose (hex v₁ hv₁') = Classical.choose (hex v₂ hv₂') := by
      simpa only [g, hv₁', hv₂', ↓reduceDIte] using hge
    have hset_eq :
        (Finset.univ.filter fun w : Fin r ↦ (complCycleGraph n).colorCode c v₁ w = 2) =
        Finset.univ.filter fun w : Fin r ↦ (complCycleGraph n).colorCode c v₂ w = 2 := by
      rw [hs1.2, hs2.2, hb_eq]
    have hc1 : c v₁ = a := (Finset.mem_filter.mp hv₁').2.1
    have hc2 : c v₂ = a := (Finset.mem_filter.mp hv₂').2.1
    refine hc.injective_colorCode (funext fun w ↦ ?_)
    by_cases hwa : w = a
    · subst hwa
      rw [colorCode_apply, colorCode_apply, ← hc1, colorClassEDist_self, hc1, ← hc2,
        colorClassEDist_self]
    · by_cases hw_range : w ∈ Set.range c
      · have hne1 : c v₁ ≠ w := fun h ↦ hwa (h.symm.trans hc1)
        have hne2 : c v₂ ≠ w := fun h ↦ hwa (h.symm.trans hc2)
        have hiff : (complCycleGraph n).colorCode c v₁ w = 2 ↔
            (complCycleGraph n).colorCode c v₂ w = 2 := by
          have he := Finset.ext_iff.mp hset_eq w
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using he
        rcases complCycleGraph_colorCode_eq_one_or_two hn c v₁ hw_range hne1 with h1 | h1 <;>
          rcases complCycleGraph_colorCode_eq_one_or_two hn c v₂ hw_range hne2 with h2 | h2
        · rw [h1, h2]
        · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
        · exact absurd (hiff.mp h1) (by rw [h2]; decide)
        · rw [h1, h2]
      · rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range hw_range,
          colorClassEDist_eq_top_of_notMem_range hw_range]
  have hle := Finset.card_le_card_of_injOn g hg_maps hg_inj
  rwa [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin] at hle

/-- Sharp lower bound on `complCycleGraph n` (`n ≥ 7`): any locating rainbow `r`-coloring
uses at least `(n + 6) / 3` colors. -/
theorem le_of_isKLocatingRainbowColored_complCycleGraph {n r : ℕ} (hn : 7 ≤ n)
    (hr : (complCycleGraph n).IsKLocatingRainbowColored r) : (n + 6) / 3 ≤ r := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn5 : 5 ≤ n := by omega
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hreg : (complCycleGraph n).IsRegularOfDegree (n - 3) :=
    complCycleGraph_isRegularOfDegree (by omega)
  obtain ⟨c, hc⟩ := isKLocatingRainbowColored_iff.mp hr
  let R : Fin r → Finset (Fin n) := fun a ↦ Finset.univ.filter fun u : Fin n ↦ c u = a
  let S : Fin n → Finset (Fin r) :=
    fun v ↦ Finset.univ.filter fun w : Fin r ↦ (complCycleGraph n).colorCode c v w = 2
  let T : Fin r → Finset (Fin n) :=
    fun w ↦ Finset.univ.filter fun v : Fin n ↦ (complCycleGraph n).colorCode c v w = 2
  have hS_le : ∀ v : Fin n, (S v).card ≤ 2 := fun v ↦ by
    have h1 := co2_part1 hcard hreg c v (t := 3)
    have hcoe : (S v).card = ({w : Fin r | (complCycleGraph n).colorCode c v w = 2}).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and]
    omega
  have hT_le : ∀ w : Fin r,
      (T w).card ≤ 2 * (if (R w).card = 1 then 1 else 0) + (if (R w).card = 2 then 1 else 0) := by
    intro w
    rcases Nat.lt_trichotomy (R w).card 2 with hlt | heq2 | hgt2
    · have h01 : (R w).card = 0 ∨ (R w).card = 1 := by omega
      rcases h01 with h0 | h1
      · have hT0 := card_colorCode_eq_two_eq_zero_of_card_zero c w h0
        change (T w).card = 0 at hT0
        simp [h0, hT0]
      · have hco3 := co2_part3 hcard hreg c w (t := 3)
        have hcoe : (T w).card =
            ({v : Fin n | (complCycleGraph n).colorCode c v w = 2}).ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext v
          simp only [T, Finset.coe_filter, Finset.mem_univ, true_and]
        simp [h1]
        omega
    · have hle1 := card_colorCode_eq_two_le_one_of_card_eq_two hn5 c w heq2
      change (T w).card ≤ 1 at hle1
      simp [heq2, hle1]
    · have h0 := card_colorCode_eq_two_eq_zero_of_three_le hn5 c w hgt2
      change (T w).card = 0 at h0
      rw [h0]
      exact Nat.zero_le _
  let z : Fin r → ℕ := fun a ↦
    (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 0).card
  let o : Fin r → ℕ := fun a ↦
    (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 1).card
  let d : Fin r → ℕ := fun a ↦
    (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 2).card
  have hz_le : ∀ a : Fin r, z a ≤ if 1 ≤ (R a).card then 1 else 0 := fun a ↦ by
    by_cases h0 : (R a).card = 0
    · have hz0 : z a = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_filter] at hv
        have hm : v ∈ R a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1⟩
        rw [Finset.card_eq_zero.mp h0] at hm
        exact Finset.notMem_empty v hm
      simp [h0, hz0]
    · have h1 : 1 ≤ (R a).card := by omega
      simp only [h1, ↓reduceIte]
      exact card_twoEntries_eq_zero_le_one hn5 hc a
  have ho_le : ∀ a : Fin r, o a ≤ r - 1 := fun a ↦ card_twoEntries_eq_one_le_sub_one hn5 hc a
  have hR_split : ∀ a : Fin r, (R a).card = z a + o a + d a := fun a ↦ by
    have hfilter : R a =
        (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 0) ∪
        ((Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 1) ∪
         (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 2)) := by
      ext v
      simp only [R, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      refine ⟨fun hcv ↦ ?_, ?_⟩
      · have hle2 := hS_le v
        omega
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj1 : Disjoint
        (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 0)
        ((Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 1) ∪
         (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 2)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_union] at hv1 hv2
      rcases hv2 with hv2 | hv2 <;> omega
    have hdisj2 : Disjoint
        (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 1)
        (Finset.univ.filter fun v : Fin n ↦ c v = a ∧ (S v).card = 2) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      omega
    rw [hfilter, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    ring
  let c₁ : ℕ := ∑ w : Fin r, if (R w).card = 1 then 1 else 0
  let c₂ : ℕ := ∑ w : Fin r, if (R w).card = 2 then 1 else 0
  let c₃ : ℕ := ∑ w : Fin r, if 3 ≤ (R w).card then 1 else 0
  let Z : ℕ := ∑ a : Fin r, z a
  let O : ℕ := ∑ a : Fin r, o a
  let D : ℕ := ∑ a : Fin r, d a
  have hsum_R : ∑ a : Fin r, (R a).card = n := by
    calc ∑ a : Fin r, (R a).card
        = (Finset.univ : Finset (Fin n)).card :=
          (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
            fun _ _ ↦ Finset.mem_univ _).symm
      _ = n := Finset.card_fin n
  have hZOD : Z + O + D = n := by
    calc Z + O + D = ∑ a : Fin r, (z a + o a + d a) := by
          simp only [Z, O, D, Finset.sum_add_distrib]
      _ = ∑ a : Fin r, (R a).card := Finset.sum_congr rfl fun a _ ↦ (hR_split a).symm
      _ = n := hsum_R
  have hS_sum : ∑ v : Fin n, (S v).card = O + 2 * D := by
    have hv_sum : ∀ v : Fin n, (S v).card =
        (∑ a : Fin r, if c v = a ∧ (S v).card = 1 then 1 else 0) +
        2 * (∑ a : Fin r, if c v = a ∧ (S v).card = 2 then 1 else 0) := fun v ↦ by
      have h1 : (∑ a : Fin r, if c v = a ∧ (S v).card = 1 then 1 else 0) =
          if (S v).card = 1 then 1 else 0 := by
        by_cases hs1 : (S v).card = 1 <;> simp [hs1]
      have h2 : (∑ a : Fin r, if c v = a ∧ (S v).card = 2 then 1 else 0) =
          if (S v).card = 2 then 1 else 0 := by
        by_cases hs2 : (S v).card = 2 <;> simp [hs2]
      rw [h1, h2]
      have hle2 := hS_le v
      split_ifs <;> omega
    have hsc1 : (∑ v : Fin n, ∑ a : Fin r, if c v = a ∧ (S v).card = 1 then 1 else 0) =
        ∑ a : Fin r, ∑ v : Fin n, if c v = a ∧ (S v).card = 1 then 1 else 0 := Finset.sum_comm
    have hsc2 : (∑ v : Fin n, ∑ a : Fin r, if c v = a ∧ (S v).card = 2 then 1 else 0) =
        ∑ a : Fin r, ∑ v : Fin n, if c v = a ∧ (S v).card = 2 then 1 else 0 := Finset.sum_comm
    calc ∑ v : Fin n, (S v).card
        = ∑ v : Fin n, ((∑ a : Fin r, if c v = a ∧ (S v).card = 1 then 1 else 0) +
            2 * (∑ a : Fin r, if c v = a ∧ (S v).card = 2 then 1 else 0)) :=
          Finset.sum_congr rfl fun v _ ↦ hv_sum v
      _ = (∑ v : Fin n, ∑ a : Fin r, if c v = a ∧ (S v).card = 1 then 1 else 0) +
            2 * (∑ v : Fin n, ∑ a : Fin r, if c v = a ∧ (S v).card = 2 then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ a : Fin r, ∑ v : Fin n, if c v = a ∧ (S v).card = 1 then 1 else 0) +
            2 * (∑ a : Fin r, ∑ v : Fin n, if c v = a ∧ (S v).card = 2 then 1 else 0) := by
          rw [hsc1, hsc2]
      _ = O + 2 * D := by
          simp only [O, D, o, d, Finset.card_filter]
  have hS_T : ∑ v : Fin n, (S v).card = ∑ w : Fin r, (T w).card := by
    simp only [S, T, Finset.card_filter]
    exact Finset.sum_comm
  have hOD_le : O + 2 * D ≤ 2 * c₁ + c₂ := by
    rw [← hS_sum, hS_T]
    calc ∑ w : Fin r, (T w).card
        ≤ ∑ w : Fin r, (2 * (if (R w).card = 1 then 1 else 0) +
            (if (R w).card = 2 then 1 else 0)) := Finset.sum_le_sum fun w _ ↦ hT_le w
      _ = 2 * c₁ + c₂ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hZ_le : Z ≤ c₁ + c₂ + c₃ := by
    calc Z ≤ ∑ a : Fin r, if 1 ≤ (R a).card then 1 else 0 := Finset.sum_le_sum fun a _ ↦ hz_le a
      _ = ∑ a : Fin r, ((if (R a).card = 1 then 1 else 0) +
            (if (R a).card = 2 then 1 else 0) + (if 3 ≤ (R a).card then 1 else 0)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs <;> omega
      _ = c₁ + c₂ + c₃ := by simp only [c₁, c₂, c₃, Finset.sum_add_distrib]
  have hc_sum_le : c₁ + c₂ + c₃ ≤ r := by
    calc c₁ + c₂ + c₃ = ∑ a : Fin r, ((if (R a).card = 1 then 1 else 0) +
          (if (R a).card = 2 then 1 else 0) + (if 3 ≤ (R a).card then 1 else 0)) := by
          simp only [c₁, c₂, c₃, Finset.sum_add_distrib]
      _ ≤ ∑ _a : Fin r, 1 := Finset.sum_le_sum fun a _ ↦ by split_ifs <;> omega
      _ = r := by simp
  by_contra hlt_div
  have hn_big : 3 * r ≤ n + 3 := by omega
  have hc3_pos : 1 ≤ c₃ := by
    by_contra h0
    have hc3_0 : c₃ = 0 := by omega
    have hlt3 : ∀ a : Fin r, (R a).card ≤ 2 := fun a ↦ by
      by_contra h3
      have hmem : 1 ≤ if 3 ≤ (R a).card then 1 else 0 := by simp [show 3 ≤ (R a).card by omega]
      have hle : (if 3 ≤ (R a).card then 1 else 0) ≤ c₃ :=
        Finset.single_le_sum (f := fun b : Fin r ↦ if 3 ≤ (R b).card then 1 else 0)
          (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
    have hle2r : n ≤ 2 * r := by
      calc n = ∑ a : Fin r, (R a).card := hsum_R.symm
        _ ≤ ∑ _a : Fin r, 2 := Finset.sum_le_sum fun a _ ↦ hlt3 a
        _ = 2 * r := by simp [mul_comm]
    omega
  have hex3 : ∃ a₀ : Fin r, 3 ≤ (R a₀).card := by
    by_contra hnot
    push Not at hnot
    have hc3_0 : c₃ = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [Nat.not_le.mpr (hnot a)]
    omega
  obtain ⟨a₀, ha₀⟩ := hex3
  have hn_le : n ≤ 3 * (c₁ + c₂ + c₃) - c₂ - 2 * c₃ := by omega
  have hr3 : 3 ≤ r := by omega
  have hc23 : c₂ + 2 * c₃ ≤ 3 := by omega
  have hc3_eq : c₃ = 1 := by omega
  have ha₀_uniq : ∀ a : Fin r, a ≠ a₀ → (R a).card ≤ 2 := fun a ha ↦ by
    by_contra h3
    have hge2 : (if 3 ≤ (R a₀).card then 1 else 0) + (if 3 ≤ (R a).card then 1 else 0) ≤ c₃ :=
      Finset.add_le_sum (f := fun b : Fin r ↦ if 3 ≤ (R b).card then 1 else 0)
        (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a₀) (Finset.mem_univ a) ha.symm
    have h1 : (if 3 ≤ (R a₀).card then 1 else 0) = 1 := by simp [ha₀]
    have h2 : (if 3 ≤ (R a).card then 1 else 0) = 1 := by simp [show 3 ≤ (R a).card by omega]
    omega
  have hc2_cases : c₂ = 0 ∨ c₂ = 1 := by omega
  rcases hc2_cases with hc2_0 | hc2_1
  · have hother : ∀ a : Fin r, a ≠ a₀ → (R a).card = if (R a).card = 1 then 1 else 0 := by
      intro a ha
      have hle2 := ha₀_uniq a ha
      have hne2 : (R a).card ≠ 2 := fun heq ↦ by
        have hle : (if (R a).card = 2 then 1 else 0) ≤ c₂ :=
          Finset.single_le_sum (f := fun b : Fin r ↦ if (R b).card = 2 then 1 else 0)
            (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        exact absurd hle (by rw [hc2_0, heq]; decide)
      split_ifs <;> omega
    have hsum_other : ∑ a ∈ Finset.univ.erase a₀, (R a).card ≤ c₁ := by
      calc ∑ a ∈ Finset.univ.erase a₀, (R a).card
          = ∑ a ∈ Finset.univ.erase a₀, if (R a).card = 1 then 1 else 0 :=
            Finset.sum_congr rfl fun a ha ↦ hother a (Finset.mem_erase.mp ha).1
        _ ≤ ∑ a : Fin r, if (R a).card = 1 then 1 else 0 :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have hsplit_a0 : (R a₀).card + ∑ a ∈ Finset.univ.erase a₀, (R a).card = n :=
      calc (R a₀).card + ∑ a ∈ Finset.univ.erase a₀, (R a).card
          = ∑ a : Fin r, (R a).card :=
            Finset.add_sum_erase Finset.univ (fun a ↦ (R a).card) (Finset.mem_univ a₀)
        _ = n := hsum_R
    have hca₀_eq : (R a₀).card = z a₀ + o a₀ + d a₀ := hR_split a₀
    have hza₀ : z a₀ ≤ 1 := (hz_le a₀).trans (by split_ifs <;> omega)
    have hoa₀ : o a₀ ≤ r - 1 := ho_le a₀
    have hoa₀_sum : o a₀ + 2 * d a₀ ≤ O + 2 * D := by
      have hO : o a₀ ≤ O := Finset.single_le_sum (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a₀)
      have hD : d a₀ ≤ D := Finset.single_le_sum (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a₀)
      omega
    omega
  · have hex2 : ∃ a₁ : Fin r, (R a₁).card = 2 := by
      by_contra hnot
      have hc2_0 : c₂ = 0 := Finset.sum_eq_zero fun a _ ↦ by
        simp [show (R a).card ≠ 2 from fun h ↦ hnot ⟨a, h⟩]
      omega
    obtain ⟨a₁, ha₁⟩ := hex2
    have ha₁_ne : a₁ ≠ a₀ := by
      rintro rfl
      omega
    have ha₁_uniq : ∀ a : Fin r, a ≠ a₀ → a ≠ a₁ →
        (R a).card = if (R a).card = 1 then 1 else 0 := by
      intro a ha0 ha1
      have hle2 := ha₀_uniq a ha0
      have hne2 : (R a).card ≠ 2 := fun heq ↦ by
        have hge2 : (if (R a₁).card = 2 then 1 else 0) + (if (R a).card = 2 then 1 else 0) ≤ c₂ :=
          Finset.add_le_sum (f := fun b : Fin r ↦ if (R b).card = 2 then 1 else 0)
            (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a₁) (Finset.mem_univ a) ha1.symm
        exact absurd hge2 (by rw [hc2_1, ha₁, heq]; decide)
      split_ifs <;> omega
    have hsum_other : ∑ a ∈ (Finset.univ.erase a₀).erase a₁, (R a).card ≤ c₁ := by
      calc ∑ a ∈ (Finset.univ.erase a₀).erase a₁, (R a).card
          = ∑ a ∈ (Finset.univ.erase a₀).erase a₁, if (R a).card = 1 then 1 else 0 :=
            Finset.sum_congr rfl fun a ha ↦
              ha₁_uniq a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                (Finset.mem_erase.mp ha).1
        _ ≤ ∑ a : Fin r, if (R a).card = 1 then 1 else 0 :=
            Finset.sum_le_sum_of_subset ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have ha₁_mem : a₁ ∈ Finset.univ.erase a₀ := Finset.mem_erase.mpr ⟨ha₁_ne, Finset.mem_univ a₁⟩
    have hsplit_a01 : (R a₀).card + (R a₁).card +
        ∑ a ∈ (Finset.univ.erase a₀).erase a₁, (R a).card = n :=
      calc (R a₀).card + (R a₁).card + ∑ a ∈ (Finset.univ.erase a₀).erase a₁, (R a).card
          = (R a₀).card + ((R a₁).card + ∑ a ∈ (Finset.univ.erase a₀).erase a₁, (R a).card) := by
            ring
        _ = (R a₀).card + ∑ a ∈ Finset.univ.erase a₀, (R a).card := by
            rw [Finset.add_sum_erase _ (fun a ↦ (R a).card) ha₁_mem]
        _ = ∑ a : Fin r, (R a).card :=
            Finset.add_sum_erase Finset.univ (fun a ↦ (R a).card) (Finset.mem_univ a₀)
        _ = n := hsum_R
    have hca₀_eq : (R a₀).card = z a₀ + o a₀ + d a₀ := hR_split a₀
    have hca₁_eq : (R a₁).card = z a₁ + o a₁ + d a₁ := hR_split a₁
    have hza₀ : z a₀ ≤ 1 := (hz_le a₀).trans (by split_ifs <;> omega)
    have hza₁ : z a₁ ≤ 1 := (hz_le a₁).trans (by split_ifs <;> omega)
    have hoa₀ : o a₀ ≤ r - 1 := ho_le a₀
    have hOD_sub : (o a₀ + o a₁) + 2 * (d a₀ + d a₁) ≤ O + 2 * D := by
      have hO : o a₀ + o a₁ ≤ O :=
        Finset.add_le_sum (f := o) (fun b _ ↦ Nat.zero_le _)
          (Finset.mem_univ a₀) (Finset.mem_univ a₁) ha₁_ne.symm
      have hD : d a₀ + d a₁ ≤ D :=
        Finset.add_le_sum (f := d) (fun b _ ↦ Nat.zero_le _)
          (Finset.mem_univ a₀) (Finset.mem_univ a₁) ha₁_ne.symm
      omega
    omega

end Papers.arxiv_2403_06004
