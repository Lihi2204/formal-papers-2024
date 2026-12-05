module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.ValuationGraphClasses

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.FinCases

/-!
# Ultrametric Block Decomposition and Valuation Graph Class Counts

Exhaustion of valuation graph equivalence classes on `2`, `3`, `4`, and `5` vertices and exact
evaluations $a_2 = 1$, $a_3 = 2$, $a_4 = 6$, and $a_5 = 20$ (including the disproof $a_2 \neq 3$
of the Section 9 remark in `arXiv:2412.11358v1`, line 1005), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_11358

/-! ### 5. Ultrametric Block Decomposition and Exact Class Counts -/

section ExhaustionAndCounts

private theorem sameValuationGraphClass_of_vec {n : ℕ}
    (G H : ValuationGraph (Fin n)) (v : Fin n → Fin n) (hv : Function.Injective v)
    (S : Finset ℕ) (F : ℕ → ℕ)
    (hS : ∀ i j : Fin n, i ≠ j → G.weight (v i) (v j) ∈ S)
    (hF : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ < w₂ → F w₁ < F w₂)
    (hw : ∀ i j : Fin n, i ≠ j → H.weight i j = F (G.weight (v i) (v j))) :
    SameValuationGraphClass G H := by
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
  have hev : ∀ k, e k = v k := fun _ ↦ rfl
  have hve : ∀ p, v (e.symm p) = p := fun p ↦ by rw [← hev, e.apply_symm_apply]
  refine ⟨e⁻¹, F, fun w₁ hw₁ w₂ hw₂ hlt ↦ ?_, fun u v' huv' ↦ ?_⟩
  · have hsub : ∀ w ∈ distinctWeights G, w ∈ S := fun w hwm ↦ by
      obtain ⟨p, q, hpq, rfl⟩ := (mem_distinctWeights_iff G).mp hwm
      simpa [hve] using hS (e.symm p) (e.symm q) (e.symm.injective.ne hpq)
    exact hF w₁ (hsub w₁ hw₁) w₂ (hsub w₂ hw₂) hlt
  · simpa [Equiv.Perm.inv_def, hve] using hw (e⁻¹ u) (e⁻¹ v') (e⁻¹.injective.ne huv')

private theorem strictMono_step2 {a b : ℕ} (hab : a < b) :
    ∀ x ∈ ({a, b} : Finset ℕ), ∀ y ∈ ({a, b} : Finset ℕ), x < y →
      (if x = a then 0 else 1) < (if y = a then 0 else 1) := by
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (split_ifs <;> omega)

private theorem strictMono_step3 {a b c : ℕ} (hab : a < b) (hbc : b < c) {S : Finset ℕ}
    (hS : S ⊆ {a, b, c}) :
    ∀ x ∈ S, ∀ y ∈ S, x < y →
      (if x = a then 0 else if x = b then 1 else 2) <
        (if y = a then 0 else if y = b then 1 else 2) := by
  intro x hx y hy hxy
  have hx' := hS hx; have hy' := hS hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> (split_ifs <;> omega)

private theorem strictMono_step4 {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {S : Finset ℕ} (hS : S ⊆ {a, b, c, d}) :
    ∀ x ∈ S, ∀ y ∈ S, x < y →
      (if x = a then 0 else if x = b then 1 else if x = c then 2 else 3) <
        (if y = a then 0 else if y = b then 1 else if y = c then 2 else 3) := by
  intro x hx y hy hxy
  have hx' := hS hx; have hy' := hS hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
    (split_ifs <;> omega)

private theorem distinctWeights_nonempty_of_two_le {n : ℕ} (G : ValuationGraph (Fin n))
    (hn : 2 ≤ n) : (distinctWeights G).Nonempty :=
  ⟨G.weight ⟨0, by omega⟩ ⟨1, by omega⟩,
    (mem_distinctWeights_iff G).mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], rfl⟩⟩

private def minOffDiagWeight {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n) : ℕ :=
  (distinctWeights G).min' (distinctWeights_nonempty_of_two_le G hn)

private theorem minOffDiagWeight_le {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    {u v : Fin n} (huv : u ≠ v) : minOffDiagWeight G hn ≤ G.weight u v :=
  Finset.min'_le _ _ ((mem_distinctWeights_iff G).mpr ⟨u, v, huv, rfl⟩)

private def topBlock {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n) (u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun v ↦ u = v ∨ minOffDiagWeight G hn < G.weight u v

private theorem mem_topBlock_self {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    (u : Fin n) : u ∈ topBlock G hn u :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩

private theorem mem_topBlock_iff {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    {u v : Fin n} : v ∈ topBlock G hn u ↔ u = v ∨ minOffDiagWeight G hn < G.weight u v := by
  simp [topBlock]

private theorem topBlock_symm {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    {u v : Fin n} (h : v ∈ topBlock G hn u) : u ∈ topBlock G hn v := by
  rw [mem_topBlock_iff] at h ⊢
  rcases h with rfl | hgt
  · exact Or.inl rfl
  · exact Or.inr (by rw [G.weight_symm]; exact hgt)

private theorem topBlock_trans {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    {a b c : Fin n} (hab : b ∈ topBlock G hn a) (hbc : c ∈ topBlock G hn b) :
    c ∈ topBlock G hn a := by
  rw [mem_topBlock_iff] at hab hbc ⊢
  rcases hab with rfl | hab_gt
  · exact hbc
  · rcases hbc with rfl | hbc_gt
    · exact Or.inr hab_gt
    · by_cases hac : a = c
      · exact Or.inl hac
      · right
        have hba : b ≠ a := fun h ↦ by subst h; rw [G.weight_diag] at hab_gt; omega
        have hcb : b ≠ c := fun h ↦ by subst h; rw [G.weight_diag] at hbc_gt; omega
        have hum := G.ultrametric hba hcb hac; rw [G.weight_symm b a] at hum
        exact lt_of_lt_of_le (lt_min hab_gt hbc_gt) hum

private theorem topBlock_eq_of_mem {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    {u v : Fin n} (hv : v ∈ topBlock G hn u) : topBlock G hn v = topBlock G hn u := by
  ext z; exact ⟨fun hz ↦ topBlock_trans G hn hv hz,
    fun hz ↦ topBlock_trans G hn (topBlock_symm G hn hv) hz⟩

private theorem weight_eq_min_of_not_mem_topBlock {n : ℕ} (G : ValuationGraph (Fin n))
    (hn : 2 ≤ n) {u v : Fin n} (huv : v ∉ topBlock G hn u) :
    G.weight u v = minOffDiagWeight G hn := by
  rw [mem_topBlock_iff] at huv; push Not at huv
  exact le_antisymm huv.2 (minOffDiagWeight_le G hn huv.1)

private theorem min_lt_weight_of_mem_topBlock {n : ℕ} (G : ValuationGraph (Fin n))
    (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) (hmem : v ∈ topBlock G hn u) :
    minOffDiagWeight G hn < G.weight u v :=
  ((mem_topBlock_iff G hn).mp hmem).resolve_left huv

private theorem topBlock_card_le_pred {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    (u : Fin n) : (topBlock G hn u).card ≤ n - 1 := by
  obtain ⟨a, b, hab, hw⟩ :=
    (mem_distinctWeights_iff G).mp (Finset.min'_mem _ (distinctWeights_nonempty_of_two_le G hn))
  have hnot : a ∉ topBlock G hn b := fun h ↦ by
    have hlt := min_lt_weight_of_mem_topBlock G hn hab.symm h
    rw [G.weight_symm, hw] at hlt; exact (lt_irrefl _) hlt
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z ∉ topBlock G hn u := by
    by_cases ha : a ∈ topBlock G hn u
    · exact ⟨b, fun hb ↦ hnot (topBlock_trans G hn (topBlock_symm G hn hb) ha)⟩
    · exact ⟨a, ha⟩
  have hsub : topBlock G hn u ⊆ (Finset.univ : Finset (Fin n)).erase z := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxz ↦ hz (hxz ▸ hx), Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private theorem sameValuationGraphClass_constZero_of_topBlock_card_eq_one {n : ℕ}
    (hn : 2 ≤ n) (G : ValuationGraph (Fin n))
    (hmax1 : ∀ x : Fin n, (topBlock G hn x).card ≤ 1) :
    SameValuationGraphClass G (constZeroGraph n) := by
  have hw_all : ∀ x y : Fin n, x ≠ y → G.weight x y = minOffDiagWeight G hn := fun x y hxy ↦ by
    apply weight_eq_min_of_not_mem_topBlock G hn; intro hmem
    have := Finset.one_lt_card.mpr ⟨x, mem_topBlock_self G hn x, y, hmem, hxy⟩
    have := hmax1 x; omega
  refine ⟨1, fun _ ↦ 0, fun w₁ hw₁ w₂ hw₂ hlt ↦ ?_, fun _ _ _ ↦ rfl⟩
  obtain ⟨p₁, q₁, hpq₁, rfl⟩ := (mem_distinctWeights_iff G).mp hw₁
  obtain ⟨p₂, q₂, hpq₂, rfl⟩ := (mem_distinctWeights_iff G).mp hw₂
  rw [hw_all p₁ q₁ hpq₁, hw_all p₂ q₂ hpq₂] at hlt; exact absurd hlt (lt_irrefl _)

private def restrictGraph {m n : ℕ} (G : ValuationGraph (Fin n)) (ι : Fin m ↪ Fin n) :
    ValuationGraph (Fin m) where
  weight u v := G.weight (ι u) (ι v)
  weight_diag _ := G.weight_diag _
  weight_symm _ _ := G.weight_symm _ _
  ultrametric _ _ _ hab hac hbc :=
    G.ultrametric (ι.injective.ne hab) (ι.injective.ne hac) (ι.injective.ne hbc)

private theorem sameValuationGraphClass_restrict_constZero_two {n : ℕ}
    (G : ValuationGraph (Fin n)) (ι : Fin 2 ↪ Fin n) :
    SameValuationGraphClass (restrictGraph G ι) (constZeroGraph 2) := by
  refine ⟨1, fun _ ↦ 0, fun w₁ hw₁ w₂ hw₂ _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  exfalso; rw [mem_distinctWeights_iff] at hw₁ hw₂
  rcases hw₁ with ⟨p₁, q₁, _, rfl⟩; rcases hw₂ with ⟨p₂, q₂, _, rfl⟩
  fin_cases p₁ <;> fin_cases q₁ <;> fin_cases p₂ <;> fin_cases q₂ <;>
    simp_all [(restrictGraph G ι).weight_symm]

private def permOfBlockCompl {n₁ n₂ : ℕ} (B : Finset (Fin (n₁ + n₂)))
    (e₁ : Fin n₁ ≃ B) (e₂ : Fin n₂ ≃ ↥((Finset.univ : Finset (Fin (n₁ + n₂))) \ B)) :
    Equiv.Perm (Fin (n₁ + n₂)) where
  toFun u := if hu : u.1 < n₁ then (e₁ ⟨u.1, hu⟩).1 else (e₂ ⟨u.1 - n₁, by omega⟩).1
  invFun y :=
    if hy : y ∈ B then ⟨(e₁.symm ⟨y, hy⟩).1, by omega⟩
    else ⟨n₁ + (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1, by omega⟩
  left_inv u := by
    by_cases hu : u.1 < n₁
    · have hmem : (e₁ ⟨u.1, hu⟩).1 ∈ B := (e₁ ⟨u.1, hu⟩).2
      simp only [hu, ↓reduceDIte, hmem]; ext; simp
    · have hnot : (e₂ ⟨u.1 - n₁, by omega⟩).1 ∉ B :=
        (Finset.mem_sdiff.mp (e₂ ⟨u.1 - n₁, by omega⟩).2).2
      simp only [hu, ↓reduceDIte, hnot]
      exact Fin.ext ((congrArg (n₁ + ·)
        (congrArg Fin.val (e₂.symm_apply_apply ⟨u.1 - n₁, by omega⟩))).trans
        (Nat.add_sub_of_le (not_lt.mp hu)))
  right_inv y := by
    by_cases hy : y ∈ B
    · simp only [hy, ↓reduceDIte, Fin.isLt]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
    · have hge : ¬ n₁ + (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 < n₁ := by
        omega
      simp only [hy, ↓reduceDIte, hge, Nat.add_sub_cancel_left, Fin.eta]
      exact congrArg Subtype.val
        (e₂.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩)

private theorem permOfBlockCompl_lt {n₁ n₂ : ℕ} (B : Finset (Fin (n₁ + n₂)))
    (e₁ : Fin n₁ ≃ B) (e₂ : Fin n₂ ≃ ↥((Finset.univ : Finset (Fin (n₁ + n₂))) \ B))
    {u : Fin (n₁ + n₂)} (hu : u.1 < n₁) :
    permOfBlockCompl B e₁ e₂ u = (e₁ ⟨u.1, hu⟩).1 := by
  change (if h : u.1 < n₁ then (e₁ ⟨u.1, h⟩).1 else _) = _; simp [hu]

private theorem permOfBlockCompl_ge {n₁ n₂ : ℕ} (B : Finset (Fin (n₁ + n₂)))
    (e₁ : Fin n₁ ≃ B) (e₂ : Fin n₂ ≃ ↥((Finset.univ : Finset (Fin (n₁ + n₂))) \ B))
    {u : Fin (n₁ + n₂)} (hu : ¬ u.1 < n₁) :
    permOfBlockCompl B e₁ e₂ u = (e₂ ⟨u.1 - n₁, by omega⟩).1 := by
  change (if h : u.1 < n₁ then _ else (e₂ ⟨u.1 - n₁, by omega⟩).1) = _; simp [hu]

private theorem sameValuationGraphClass_extendConstZero (n₁ n₂ : ℕ) (hn : 2 ≤ n₁ + n₂)
    (G : ValuationGraph (Fin (n₁ + n₂))) (B : Finset (Fin (n₁ + n₂)))
    (eB : Fin n₁ ≃ B) (eR : Fin n₂ ≃ ↥((Finset.univ : Finset (Fin (n₁ + n₂))) \ B))
    (hcross : ∀ y ∈ B, ∀ z ∉ B, G.weight y z = minOffDiagWeight G hn)
    (hR_inner : ∀ z₁ ∉ B, ∀ z₂ ∉ B, z₁ ≠ z₂ → G.weight z₁ z₂ = minOffDiagWeight G hn)
    (hB_inner : ∀ y₁ ∈ B, ∀ y₂ ∈ B, y₁ ≠ y₂ → minOffDiagWeight G hn < G.weight y₁ y₂)
    (H : ValuationGraph (Fin n₁))
    (hsub : SameValuationGraphClass
      (restrictGraph G (eB.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)) H) :
    SameValuationGraphClass G (joinShift H (constZeroGraph n₂) 1 1 0 0) := by
  let ι : Fin n₁ ↪ Fin (n₁ + n₂) := eB.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨σ, f, hf, hw⟩ := hsub
  let e := permOfBlockCompl B (σ⁻¹.trans eB) eR
  let w₀ := minOffDiagWeight G hn
  let F : ℕ → ℕ := fun w ↦ if w = w₀ then 0 else f w + 1
  have he_lt : ∀ {u} (hu : u.1 < n₁), e u = ι (σ⁻¹ ⟨u.1, hu⟩) := fun hu ↦ by
    rw [permOfBlockCompl_lt _ _ _ hu]; rfl
  have he_not : ∀ {u} (hu : ¬ u.1 < n₁), e u ∉ B := fun {u} hu ↦ by
    rw [permOfBlockCompl_ge _ _ _ hu]
    exact (Finset.mem_sdiff.mp (eR ⟨u.1 - n₁, by omega⟩).2).2
  have hmem_Gsub : ∀ w ∈ distinctWeights G, w ≠ w₀ →
      w₀ < w ∧ w ∈ distinctWeights (restrictGraph G ι) := fun w hw_mem hne ↦ by
    obtain ⟨u, v, huv, rfl⟩ := (mem_distinctWeights_iff G).mp hw_mem
    have huB : u ∈ B := by
      by_contra hu; by_cases hvB : v ∈ B
      · exact hne (by rw [G.weight_symm]; exact hcross v hvB u hu)
      · exact hne (hR_inner u hu v hvB huv)
    have hvB : v ∈ B := by by_contra hv; exact hne (hcross u huB v hv)
    exact ⟨hB_inner u huB v hvB huv, (mem_distinctWeights_iff (restrictGraph G ι)).mpr
      ⟨eB.symm ⟨u, huB⟩, eB.symm ⟨v, hvB⟩,
        fun heq ↦ huv (congrArg Subtype.val (eB.symm.injective heq)), by simp [restrictGraph, ι]⟩⟩
  refine ⟨e⁻¹, F, fun w₁ hw₁ w₂ hw₂ hlt ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases h1 : w₁ = w₀
    · subst h1; simp only [F, ↓reduceIte, hlt.ne']; exact Nat.zero_lt_succ _
    · obtain ⟨hw₁_gt, hw₁_sub⟩ := hmem_Gsub w₁ hw₁ h1
      have h2 : w₂ ≠ w₀ := (lt_trans hw₁_gt hlt).ne'
      obtain ⟨_, hw₂_sub⟩ := hmem_Gsub w₂ hw₂ h2
      simp only [F, h1, h2, ↓reduceIte, Nat.add_lt_add_iff_right]
      exact hf w₁ hw₁_sub w₂ hw₂_sub hlt
  · have huv' : e⁻¹ u ≠ e⁻¹ v := e⁻¹.injective.ne huv
    by_cases hu : (e⁻¹ u).1 < n₁ <;> by_cases hv : (e⁻¹ v).1 < n₁
    · rw [joinShift_def]; simp only [huv', hu, hv, ↓reduceIte, ↓reduceDIte, Nat.one_mul]
      have hu' : (⟨(e⁻¹ u).1, hu⟩ : Fin n₁) ≠ ⟨(e⁻¹ v).1, hv⟩ := fun h ↦
        huv' (Fin.ext (by simp_all))
      have hσ1 : σ (σ⁻¹ ⟨(e⁻¹ u).1, hu⟩) = ⟨(e⁻¹ u).1, hu⟩ := σ.apply_symm_apply _
      have hσ2 : σ (σ⁻¹ ⟨(e⁻¹ v).1, hv⟩) = ⟨(e⁻¹ v).1, hv⟩ := σ.apply_symm_apply _
      have hwt := hw (σ⁻¹ ⟨(e⁻¹ u).1, hu⟩) (σ⁻¹ ⟨(e⁻¹ v).1, hv⟩) (σ⁻¹.injective.ne hu')
      rw [hσ1, hσ2] at hwt
      have heu : u = ι (σ⁻¹ ⟨(e⁻¹ u).1, hu⟩) := (e.apply_symm_apply u).symm.trans (he_lt hu)
      have hev : v = ι (σ⁻¹ ⟨(e⁻¹ v).1, hv⟩) := (e.apply_symm_apply v).symm.trans (he_lt hv)
      have hw_gt : w₀ < G.weight u v := by
        have huB : u ∈ B := by rw [heu]; exact (eB (σ⁻¹ ⟨(e⁻¹ u).1, hu⟩)).2
        have hvB : v ∈ B := by rw [hev]; exact (eB (σ⁻¹ ⟨(e⁻¹ v).1, hv⟩)).2
        exact hB_inner u huB v hvB huv
      have hwt' : H.weight _ _ =
          f ((restrictGraph G ι).weight (σ⁻¹ ⟨(e⁻¹ u).1, hu⟩) (σ⁻¹ ⟨(e⁻¹ v).1, hv⟩)) := hwt
      rw [hwt']; dsimp only [restrictGraph]
      rw [← heu, ← hev]; simp only [F, ite_eq_right_iff.mpr (fun h ↦ absurd h hw_gt.ne')]
    · rw [joinShift_def]; simp only [huv', hu, hv, ↓reduceIte, ↓reduceDIte]
      have heuB : u ∈ B := by
        have h1 := (he_lt hu).symm
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
        rw [← h1]; exact (eB _).2
      rw [hcross u heuB v (by simpa [Equiv.Perm.inv_def] using he_not hv)]; simp [F, w₀]
    · rw [joinShift_def]; simp only [huv', hu, hv, ↓reduceIte, ↓reduceDIte]
      have hevB : v ∈ B := by
        have h1 := (he_lt hv).symm
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
        rw [← h1]; exact (eB _).2
      rw [G.weight_symm, hcross v hevB u (by simpa [Equiv.Perm.inv_def] using he_not hu)]
      simp [F, w₀]
    · rw [joinShift_def]
      simp only [huv', hu, hv, ↓reduceIte, ↓reduceDIte, constZeroGraph_def, mul_zero, add_zero]
      rw [hR_inner u (by simpa [Equiv.Perm.inv_def] using he_not hu)
        v (by simpa [Equiv.Perm.inv_def] using he_not hv) huv]
      simp [F, w₀]

private theorem card_compl_univ_eq {n k : ℕ} (B : Finset (Fin n)) (hB : B.card = k) :
    ((Finset.univ : Finset (Fin n)) \ B).card = n - k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB]

private theorem all_eq_of_compl_card_one {n : ℕ} (G : ValuationGraph (Fin n)) (hn : 2 ≤ n)
    {B : Finset (Fin n)} (hcomp : ((Finset.univ : Finset (Fin n)) \ B).card = 1) :
    ∀ z₁ ∉ B, ∀ z₂ ∉ B, z₁ ≠ z₂ → G.weight z₁ z₂ = minOffDiagWeight G hn := by
  intro z₁ hz₁ z₂ hz₂ hne; exfalso; obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp
  have h1 := Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₁⟩)
  have h2 := Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₂⟩)
  exact hne (h1.trans h2.symm)

private theorem all_eq_of_compl_pair {n : ℕ} {G : ValuationGraph (Fin n)}
    {B : Finset (Fin n)} {c d : Fin n} {w₀ : ℕ}
    (hR : (Finset.univ : Finset (Fin n)) \ B = {c, d}) (hcd : G.weight c d = w₀) :
    ∀ z₁ ∉ B, ∀ z₂ ∉ B, z₁ ≠ z₂ → G.weight z₁ z₂ = w₀ := by
  intro z₁ hz₁ z₂ hz₂ hne
  have hz1' := Finset.mem_insert.mp (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₁⟩)
  have hz2' := Finset.mem_insert.mp (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₂⟩)
  simp only [Finset.mem_singleton] at hz1' hz2'
  rcases hz1' with rfl | rfl <;> rcases hz2' with rfl | rfl
  · exact absurd rfl hne
  · exact hcd
  · rw [G.weight_symm]; exact hcd
  · exact absurd rfl hne

private theorem valuationGraphClassCount_eq_of_reps {n K : ℕ}
    (rep : Fin K → ValuationGraph (Fin n))
    (hinj : ∀ i j : Fin K, i ≠ j → ¬ SameValuationGraphClass (rep i) (rep j))
    (hsurj : ∀ G : ValuationGraph (Fin n), ∃ i : Fin K, SameValuationGraphClass G (rep i)) :
    valuationGraphClassCount n = K := by
  let φ : Fin K → ValuationGraphClass n :=
    fun i ↦ Quotient.mk (sameValuationGraphClassSetoid n) (rep i)
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    by_contra hne; exact hinj i j hne (Quotient.exact hij)
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    obtain ⟨G, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i, hi⟩ := hsurj G; exact ⟨i, (Quotient.sound hi).symm⟩
  simpa [valuationGraphClassCount_def] using (Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩).symm

/-- For `n = 2`, there is a unique valuation graph class: `a_2 = 1`. -/
theorem valuationGraphClassCount_two : valuationGraphClassCount 2 = 1 := by
  refine valuationGraphClassCount_eq_of_reps (fun _ ↦ constZeroGraph 2)
    (fun i j hij ↦ absurd (Fin.ext (by omega)) hij) (fun G ↦ ⟨0, 1, fun _ ↦ 0, ?_, ?_⟩)
  · intro w₁ hw₁ w₂ hw₂ _; exfalso; rw [mem_distinctWeights_iff] at hw₁ hw₂
    rcases hw₁ with ⟨u₁, v₁, _, rfl⟩; rcases hw₂ with ⟨u₂, v₂, _, rfl⟩
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> simp_all [G.weight_symm]
  · intro _ _ _; simp [constZeroGraph_def]

/-- Disproof of the Section 9 (`arXiv:2412.11358v1`, line 1005) claim `$a_2 = 3$`:
`valuationGraphClassCount 2 ≠ 3`. -/
theorem valuationGraphClassCount_two_ne_three : valuationGraphClassCount 2 ≠ 3 := by
  rw [valuationGraphClassCount_two]; decide

/-- Exhaustion for `n = 3`: every valuation graph on `Fin 3` lies in the class of `repThree 0`
or `repThree 1`. -/
theorem exists_sameValuationGraphClass_repThree (G : ValuationGraph (Fin 3)) :
    ∃ i : Fin 2, SameValuationGraphClass G (repThree i) := by
  have hn : (2 : ℕ) ≤ 3 := by decide
  obtain ⟨u, _, hmax⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image
    (fun v ↦ (topBlock G hn v).card) ⟨0, Finset.mem_univ _⟩
  obtain ⟨B, hB_eq⟩ : ∃ B : Finset (Fin 3), B = topBlock G hn u := ⟨_, rfl⟩
  have hB_pos : 1 ≤ B.card := hB_eq ▸ Finset.card_pos.mpr ⟨u, mem_topBlock_self G hn u⟩
  have hB_le : B.card ≤ 2 := hB_eq ▸ topBlock_card_le_pred G hn u
  by_cases hB2 : B.card = 2
  · obtain ⟨a, b, hab, hBab⟩ := Finset.card_eq_two.mp hB2
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (card_compl_univ_eq B hB2)
    have hc_not : c ∉ B := (Finset.mem_sdiff.mp (hc_eq ▸ Finset.mem_singleton_self c)).2
    have hac : a ≠ c := fun h ↦ hc_not (h ▸ hBab.symm ▸ Finset.mem_insert_self a {b})
    have hbc : b ≠ c :=
      fun h ↦ hc_not (h ▸ hBab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    let w₀ := minOffDiagWeight G hn
    have haB : a ∈ B := hBab.symm ▸ Finset.mem_insert_self a {b}
    have hbB : b ∈ B := hBab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hBa : topBlock G hn a = B := hB_eq ▸ topBlock_eq_of_mem G hn (hB_eq ▸ haB)
    have hBb : topBlock G hn b = B := hB_eq ▸ topBlock_eq_of_mem G hn (hB_eq ▸ hbB)
    have hw_ab : w₀ < G.weight a b := min_lt_weight_of_mem_topBlock G hn hab (hBa.symm ▸ hbB)
    have hw_ac : G.weight a c = w₀ := weight_eq_min_of_not_mem_topBlock G hn (hBa.symm ▸ hc_not)
    have hw_bc : G.weight b c = w₀ := weight_eq_min_of_not_mem_topBlock G hn (hBb.symm ▸ hc_not)
    let v : Fin 3 → Fin 3 := ![a, b, c]
    have hv : Function.Injective v := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [v, hab.symm, hac.symm, hbc.symm]
    let F : ℕ → ℕ := fun w ↦ if w = w₀ then 0 else 1
    refine ⟨1, sameValuationGraphClass_of_vec G (repThree 1) v hv {w₀, G.weight a b} F ?_
      (strictMono_step2 hw_ab) ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        simp [v, G.weight_symm, hw_ac, hw_bc, Finset.mem_insert, Finset.mem_singleton] at hij ⊢
    · intro i j hij; rw [repThree_def]; dsimp; fin_cases i <;> fin_cases j <;>
        simp [v, joinShift_def, constZeroGraph_def, F, G.weight_symm, hw_ac, hw_bc,
          hw_ab.ne'] at hij ⊢
  · have hB1 : B.card = 1 := by omega
    exact ⟨0, sameValuationGraphClass_constZero_of_topBlock_card_eq_one hn G fun x ↦
      (hmax x (Finset.mem_univ x)).trans (hB_eq ▸ hB1).le⟩

/-- Exact evaluation `a_3 = 2`. -/
theorem valuationGraphClassCount_three : valuationGraphClassCount 3 = 2 := by
  refine valuationGraphClassCount_eq_of_reps repThree (fun i j hij h ↦ ?_)
    exists_sameValuationGraphClass_repThree
  exact hij (vertexWeightMultiset_repThree_injective
    (vertexWeightMultiset_eq_of_sameValuationGraphClass h))

private theorem repFour_extend (j : Fin 2) :
    repFour ⟨4 + j.1, by omega⟩ = joinShift (repThree j) (constZeroGraph 1) 1 1 0 0 := by
  fin_cases j <;> rfl

private theorem sameValuationGraphClass_twoTwo_joinShift (G : ValuationGraph (Fin 4))
    (v : Fin 4 → Fin 4) (hv : Function.Injective v) (c₂ : ℕ) (S : Finset ℕ) (F : ℕ → ℕ)
    (hS : ∀ p q : Fin 4, p ≠ q → G.weight (v p) (v q) ∈ S)
    (hF : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ < w₂ → F w₁ < F w₂)
    (h01 : F (G.weight (v 0) (v 1)) = 1) (h23 : F (G.weight (v 2) (v 3)) = c₂)
    (h02 : F (G.weight (v 0) (v 2)) = 0) (h03 : F (G.weight (v 0) (v 3)) = 0)
    (h12 : F (G.weight (v 1) (v 2)) = 0) (h13 : F (G.weight (v 1) (v 3)) = 0) :
    SameValuationGraphClass G (joinShift (constZeroGraph 2) (constZeroGraph 2) 1 1 1 c₂) := by
  refine sameValuationGraphClass_of_vec G _ v hv S F hS hF fun p q hpq ↦ ?_
  fin_cases p <;> fin_cases q <;> dsimp only
  all_goals first
    | exact absurd rfl hpq
    | (simp [joinShift_def, constZeroGraph_def, h01, h23, h02, h03, h12, h13]; done)
    | (rw [G.weight_symm]; simp [joinShift_def, constZeroGraph_def, h01, h23, h02, h03, h12, h13])

private theorem classifyTwoTwo_four_le (G : ValuationGraph (Fin 4)) (hn : (2 : ℕ) ≤ 4)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hw_ab : minOffDiagWeight G hn < G.weight a b) (hle : G.weight a b ≤ G.weight c d)
    (hw_ac : G.weight a c = minOffDiagWeight G hn) (hw_ad : G.weight a d = minOffDiagWeight G hn)
    (hw_bc : G.weight b c = minOffDiagWeight G hn) (hw_bd : G.weight b d = minOffDiagWeight G hn) :
    ∃ i : Fin 6, SameValuationGraphClass G (repFour i) := by
  let w₀ := minOffDiagWeight G hn
  let v : Fin 4 → Fin 4 := ![a, b, c, d]
  have hv : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [v, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have hS : ∀ i j : Fin 4, i ≠ j →
      G.weight (v i) (v j) ∈ ({w₀, G.weight a b, G.weight c d} : Finset ℕ) := fun i j hij ↦ by
    have hac' : G.weight a c = w₀ := hw_ac
    have had' : G.weight a d = w₀ := hw_ad
    have hbc' : G.weight b c = w₀ := hw_bc
    have hbd' : G.weight b d = w₀ := hw_bd
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [v]
    · simp [v, hac']
    · simp [v, had']
    · simp [v, G.weight_symm]
    · exact absurd rfl hij
    · simp [v, hbc']
    · simp [v, hbd']
    · simp [v, G.weight_symm, hac']
    · simp [v, G.weight_symm, hbc']
    · exact absurd rfl hij
    · simp [v]
    · simp [v, G.weight_symm, had']
    · simp [v, G.weight_symm, hbd']
    · simp [v, G.weight_symm]
    · exact absurd rfl hij
  have hab_ne : G.weight a b ≠ w₀ := hw_ab.ne'
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hcd_ne : G.weight c d ≠ w₀ := (lt_trans hw_ab hlt).ne'
    have hcd_ne2 : G.weight c d ≠ G.weight a b := hlt.ne'
    refine ⟨3, sameValuationGraphClass_twoTwo_joinShift G v hv 2 _
      (fun w ↦ if w = w₀ then 0 else if w = G.weight a b then 1 else 2) hS
      (strictMono_step3 hw_ab hlt (Finset.Subset.refl _)) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [v, hab_ne]
    · simp [v, hcd_ne, hcd_ne2]
    · simp [v, hw_ac, w₀]
    · simp [v, hw_ad, w₀]
    · simp [v, hw_bc, w₀]
    · simp [v, hw_bd, w₀]
  · have hS2 : ∀ i j : Fin 4, i ≠ j → G.weight (v i) (v j) ∈ ({w₀, G.weight a b} : Finset ℕ) :=
      fun i j hij ↦ by simpa [heq] using hS i j hij
    refine ⟨2, sameValuationGraphClass_twoTwo_joinShift G v hv 1 _
      (fun w ↦ if w = w₀ then 0 else 1) hS2 (strictMono_step2 hw_ab) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [v, hab_ne]
    · simp [v, ← heq, hab_ne]
    · simp [v, hw_ac, w₀]
    · simp [v, hw_ad, w₀]
    · simp [v, hw_bc, w₀]
    · simp [v, hw_bd, w₀]

private theorem classifyTwoTwo_four (G : ValuationGraph (Fin 4)) (hn : (2 : ℕ) ≤ 4)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hw_ab : minOffDiagWeight G hn < G.weight a b) (hw_cd : minOffDiagWeight G hn < G.weight c d)
    (hw_ac : G.weight a c = minOffDiagWeight G hn) (hw_ad : G.weight a d = minOffDiagWeight G hn)
    (hw_bc : G.weight b c = minOffDiagWeight G hn) (hw_bd : G.weight b d = minOffDiagWeight G hn) :
    ∃ i : Fin 6, SameValuationGraphClass G (repFour i) := by
  rcases le_total (G.weight a b) (G.weight c d) with hle | hle
  · exact classifyTwoTwo_four_le G hn a b c d hab hac had hbc hbd hcd hw_ab hle
      hw_ac hw_ad hw_bc hw_bd
  · exact classifyTwoTwo_four_le G hn c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab
      hw_cd hle (by rw [G.weight_symm]; exact hw_ac) (by rw [G.weight_symm]; exact hw_bc)
      (by rw [G.weight_symm]; exact hw_ad) (by rw [G.weight_symm]; exact hw_bd)

/-- Exhaustion for `n = 4`: every valuation graph on `Fin 4` lies in the class of `repFour i`
for some `i : Fin 6`. -/
theorem exists_sameValuationGraphClass_repFour (G : ValuationGraph (Fin 4)) :
    ∃ i : Fin 6, SameValuationGraphClass G (repFour i) := by
  have hn : (2 : ℕ) ≤ 4 := by decide
  obtain ⟨u, _, hmax⟩ := (Finset.univ : Finset (Fin 4)).exists_max_image
    (fun v ↦ (topBlock G hn v).card) ⟨0, Finset.mem_univ _⟩
  obtain ⟨B, hB_eq⟩ : ∃ B : Finset (Fin 4), B = topBlock G hn u := ⟨_, rfl⟩
  have hB_pos : 1 ≤ B.card := hB_eq ▸ Finset.card_pos.mpr ⟨u, mem_topBlock_self G hn u⟩
  have hB_le : B.card ≤ 3 := hB_eq ▸ topBlock_card_le_pred G hn u
  let w₀ := minOffDiagWeight G hn
  have hcross : ∀ y ∈ B, ∀ z ∉ B, G.weight y z = w₀ := fun y hy z hz ↦
    weight_eq_min_of_not_mem_topBlock G hn
      ((topBlock_eq_of_mem G hn (hB_eq ▸ hy)).symm ▸ hB_eq ▸ hz)
  have hinner : ∀ y₁ ∈ B, ∀ y₂ ∈ B, y₁ ≠ y₂ → w₀ < G.weight y₁ y₂ := fun y₁ hy₁ y₂ hy₂ hne ↦
    min_lt_weight_of_mem_topBlock G hn hne
      ((topBlock_eq_of_mem G hn (hB_eq ▸ hy₁)).symm ▸ hB_eq ▸ hy₂)
  by_cases hB3 : B.card = 3
  · have hcomp := card_compl_univ_eq B hB3
    obtain ⟨eB⟩ : Nonempty (Fin 3 ≃ B) := ⟨(B.equivFinOfCardEq hB3).symm⟩
    obtain ⟨eR⟩ : Nonempty (Fin 1 ≃ ↥((Finset.univ : Finset (Fin 4)) \ B)) :=
      ⟨(((Finset.univ : Finset (Fin 4)) \ B).equivFinOfCardEq hcomp).symm⟩
    obtain ⟨j, hj⟩ := exists_sameValuationGraphClass_repThree
      (restrictGraph G (eB.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩))
    refine ⟨⟨4 + j.1, by omega⟩, ?_⟩
    rw [repFour_extend j]
    exact sameValuationGraphClass_extendConstZero 3 1 hn G B eB eR hcross
      (all_eq_of_compl_card_one G hn hcomp) hinner (repThree j) hj
  · by_cases hB2 : B.card = 2
    · have hcomp := card_compl_univ_eq B hB2
      obtain ⟨a, b, hab, hBab⟩ := Finset.card_eq_two.mp hB2
      obtain ⟨c, d, hcd, hRcd⟩ := Finset.card_eq_two.mp hcomp
      have haB : a ∈ B := hBab.symm ▸ Finset.mem_insert_self a {b}
      have hbB : b ∈ B := hBab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hc_not : c ∉ B := (Finset.mem_sdiff.mp (hRcd.symm ▸ Finset.mem_insert_self c {d})).2
      have hd_not : d ∉ B := (Finset.mem_sdiff.mp
        (hRcd.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).2
      rcases lt_or_eq_of_le (minOffDiagWeight_le G hn hcd) with hcd_gt | hcd_eq
      · exact classifyTwoTwo_four G hn a b c d hab
          (fun h ↦ hc_not (h ▸ haB)) (fun h ↦ hd_not (h ▸ haB))
          (fun h ↦ hc_not (h ▸ hbB)) (fun h ↦ hd_not (h ▸ hbB)) hcd
          (hinner a haB b hbB hab) hcd_gt (hcross a haB c hc_not) (hcross a haB d hd_not)
          (hcross b hbB c hc_not) (hcross b hbB d hd_not)
      · obtain ⟨eB⟩ : Nonempty (Fin 2 ≃ B) := ⟨(B.equivFinOfCardEq hB2).symm⟩
        obtain ⟨eR⟩ : Nonempty (Fin 2 ≃ ↥((Finset.univ : Finset (Fin 4)) \ B)) :=
          ⟨(((Finset.univ : Finset (Fin 4)) \ B).equivFinOfCardEq hcomp).symm⟩
        let ι : Fin 2 ↪ Fin 4 := eB.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
        exact ⟨1, sameValuationGraphClass_extendConstZero 2 2 hn G B eB eR hcross
          (all_eq_of_compl_pair hRcd hcd_eq.symm) hinner (constZeroGraph 2)
          (sameValuationGraphClass_restrict_constZero_two G ι)⟩
    · have hB1 : B.card = 1 := by omega
      exact ⟨0, sameValuationGraphClass_constZero_of_topBlock_card_eq_one hn G fun x ↦
        (hmax x (Finset.mem_univ x)).trans (hB_eq ▸ hB1).le⟩

/-- Exact evaluation `a_4 = 6`. -/
theorem valuationGraphClassCount_four : valuationGraphClassCount 4 = 6 := by
  refine valuationGraphClassCount_eq_of_reps repFour (fun i j hij h ↦ ?_)
    exists_sameValuationGraphClass_repFour
  exact hij (vertexWeightMultiset_repFour_injective
    (vertexWeightMultiset_eq_of_sameValuationGraphClass h))

private theorem repFive_extendThree (j : Fin 2) :
    repFive ⟨4 + j.1, by omega⟩ = joinShift (repThree j) (constZeroGraph 2) 1 1 0 0 := by
  fin_cases j <;> rfl

private theorem repFive_extendFour (j : Fin 6) :
    repFive ⟨6 + j.1, by omega⟩ = joinShift (repFour j) (constZeroGraph 1) 1 1 0 0 := by
  fin_cases j <;> rfl

private theorem sameValuationGraphClass_threeTwo_joinShift (G : ValuationGraph (Fin 5))
    (v : Fin 5 → Fin 5) (hv : Function.Injective v)
    (j : Fin 2) (m₁ c₁ c₂ w₀ : ℕ) (S : Finset ℕ) (F : ℕ → ℕ)
    (hS : ∀ p q : Fin 5, p ≠ q → G.weight (v p) (v q) ∈ S)
    (hF : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ < w₂ → F w₁ < F w₂) (hFw₀ : F w₀ = 0)
    (hw01 : F (G.weight (v 0) (v 1)) = m₁ * (repThree j).weight 0 1 + c₁)
    (hw02 : F (G.weight (v 0) (v 2)) = m₁ * (repThree j).weight 0 2 + c₁)
    (hw12 : F (G.weight (v 1) (v 2)) = m₁ * (repThree j).weight 1 2 + c₁)
    (hw34 : F (G.weight (v 3) (v 4)) = c₂)
    (hcross : ∀ p : Fin 3, ∀ q : Fin 2,
      G.weight (v ⟨p.1, by omega⟩) (v ⟨3 + q.1, by omega⟩) = w₀) :
    SameValuationGraphClass G (joinShift (repThree j) (constZeroGraph 2) m₁ c₁ 1 c₂) := by
  have hr10 : (repThree j).weight 1 0 = (repThree j).weight 0 1 := (repThree j).weight_symm 1 0
  have hr20 : (repThree j).weight 2 0 = (repThree j).weight 0 2 := (repThree j).weight_symm 2 0
  have hr21 : (repThree j).weight 2 1 = (repThree j).weight 1 2 := (repThree j).weight_symm 2 1
  have h03 : F (G.weight (v 0) (v 3)) = 0 := by simpa [hFw₀] using congrArg F (hcross 0 0)
  have h04 : F (G.weight (v 0) (v 4)) = 0 := by simpa [hFw₀] using congrArg F (hcross 0 1)
  have h13 : F (G.weight (v 1) (v 3)) = 0 := by simpa [hFw₀] using congrArg F (hcross 1 0)
  have h14 : F (G.weight (v 1) (v 4)) = 0 := by simpa [hFw₀] using congrArg F (hcross 1 1)
  have h23 : F (G.weight (v 2) (v 3)) = 0 := by simpa [hFw₀] using congrArg F (hcross 2 0)
  have h24 : F (G.weight (v 2) (v 4)) = 0 := by simpa [hFw₀] using congrArg F (hcross 2 1)
  refine sameValuationGraphClass_of_vec G _ v hv S F hS hF fun p q hpq ↦ ?_
  fin_cases p <;> fin_cases q <;> dsimp only
  all_goals first
    | exact absurd rfl hpq
    | (simp [joinShift_def, constZeroGraph_def, hr10, hr20, hr21,
        hw01, hw02, hw12, hw34, h03, h04, h13, h14, h23, h24]; done)
    | (rw [G.weight_symm]; simp [joinShift_def, constZeroGraph_def, hr10, hr20, hr21,
        hw01, hw02, hw12, hw34, h03, h04, h13, h14, h23, h24])

private theorem mem_five_of_cross {G : ValuationGraph (Fin 5)} {v : Fin 5 → Fin 5}
    {w₀ : ℕ} {S : Finset ℕ} (hw₀ : w₀ ∈ S)
    (hcross : ∀ p : Fin 3, ∀ q : Fin 2, G.weight (v ⟨p.1, by omega⟩) (v ⟨3 + q.1, by omega⟩) = w₀)
    (h01 : G.weight (v 0) (v 1) ∈ S) (h02 : G.weight (v 0) (v 2) ∈ S)
    (h12 : G.weight (v 1) (v 2) ∈ S) (h34 : G.weight (v 3) (v 4) ∈ S) :
    ∀ i j : Fin 5, i ≠ j → G.weight (v i) (v j) ∈ S := by
  have hc (p : Fin 3) (q : Fin 2) :
      G.weight (v ⟨p.1, by omega⟩) (v ⟨3 + q.1, by omega⟩) ∈ S :=
    hcross p q ▸ hw₀
  intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · exact hc 0 0
  · exact hc 0 1
  · rw [G.weight_symm]; exact h01
  · exact absurd rfl hij
  · exact h12
  · exact hc 1 0
  · exact hc 1 1
  · rw [G.weight_symm]; exact h02
  · rw [G.weight_symm]; exact h12
  · exact absurd rfl hij
  · exact hc 2 0
  · exact hc 2 1
  · rw [G.weight_symm]; exact hc 0 0
  · rw [G.weight_symm]; exact hc 1 0
  · rw [G.weight_symm]; exact hc 2 0
  · exact absurd rfl hij
  · exact h34
  · rw [G.weight_symm]; exact hc 0 1
  · rw [G.weight_symm]; exact hc 1 1
  · rw [G.weight_symm]; exact hc 2 1
  · rw [G.weight_symm]; exact h34
  · exact absurd rfl hij

private theorem classifyThreeTwoEq (G : ValuationGraph (Fin 5))
    (v : Fin 5 → Fin 5) (hv : Function.Injective v) (w₀ a₁ b : ℕ)
    (ha₁ : w₀ < a₁) (hb : w₀ < b)
    (h01 : G.weight (v 0) (v 1) = a₁) (h02 : G.weight (v 0) (v 2) = a₁)
    (h12 : G.weight (v 1) (v 2) = a₁) (h34 : G.weight (v 3) (v 4) = b)
    (hcross : ∀ p : Fin 3, ∀ q : Fin 2,
      G.weight (v ⟨p.1, by omega⟩) (v ⟨3 + q.1, by omega⟩) = w₀) :
    ∃ i : Fin 20, SameValuationGraphClass G (repFive i) := by
  have hr01 : (repThree 0).weight 0 1 = 0 := by decide
  have hr02 : (repThree 0).weight 0 2 = 0 := by decide
  have hr12 : (repThree 0).weight 1 2 = 0 := by decide
  have hS : ∀ i j : Fin 5, i ≠ j → G.weight (v i) (v j) ∈ ({w₀, b, a₁} : Finset ℕ) :=
    mem_five_of_cross (by simp) hcross (by simp [h01]) (by simp [h02]) (by simp [h12])
      (by simp [h34])
  rcases lt_trichotomy b a₁ with hlt | heq | hgt
  · refine ⟨12, sameValuationGraphClass_threeTwo_joinShift G v hv 0 1 2 1 w₀ {w₀, b, a₁}
      (fun w ↦ if w = w₀ then 0 else if w = b then 1 else 2) hS
      (strictMono_step3 hb hlt (Finset.Subset.refl _)) (by simp) ?_ ?_ ?_ ?_ hcross⟩ <;>
      (simp only [hr01, hr02, hr12, h01, h02, h12, h34, ↓reduceIte, mul_zero,
        zero_add]; split_ifs <;> omega)
  · have hS2 : ∀ i j : Fin 5, i ≠ j → G.weight (v i) (v j) ∈ ({w₀, a₁} : Finset ℕ) :=
      fun i j hij ↦ by simpa [heq] using hS i j hij
    refine ⟨13, sameValuationGraphClass_threeTwo_joinShift G v hv 0 1 1 1 w₀ {w₀, a₁}
      (fun w ↦ if w = w₀ then 0 else 1) hS2 (strictMono_step2 ha₁) (by simp)
      ?_ ?_ ?_ ?_ hcross⟩ <;>
      (simp only [hr01, hr02, hr12, h01, h02, h12, h34, heq, mul_zero,
        zero_add]; split_ifs <;> omega)
  · refine ⟨14, sameValuationGraphClass_threeTwo_joinShift G v hv 0 1 1 2 w₀ {w₀, b, a₁}
      (fun w ↦ if w = w₀ then 0 else if w = a₁ then 1 else 2) hS
      (strictMono_step3 ha₁ hgt (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
      (by simp) ?_ ?_ ?_ ?_ hcross⟩ <;>
      (simp only [hr01, hr02, hr12, h01, h02, h12, h34, ↓reduceIte, mul_zero,
        zero_add]; split_ifs <;> omega)

private theorem classifyThreeTwoLt (G : ValuationGraph (Fin 5))
    (v : Fin 5 → Fin 5) (hv : Function.Injective v) (w₀ a₁ a₂ b : ℕ)
    (ha₁ : w₀ < a₁) (ha₁₂ : a₁ < a₂) (hb : w₀ < b)
    (h01 : G.weight (v 0) (v 1) = a₂) (h02 : G.weight (v 0) (v 2) = a₁)
    (h12 : G.weight (v 1) (v 2) = a₁) (h34 : G.weight (v 3) (v 4) = b)
    (hcross : ∀ p : Fin 3, ∀ q : Fin 2,
      G.weight (v ⟨p.1, by omega⟩) (v ⟨3 + q.1, by omega⟩) = w₀) :
    ∃ i : Fin 20, SameValuationGraphClass G (repFive i) := by
  have hr01 : (repThree 1).weight 0 1 = 1 := by decide
  have hr02 : (repThree 1).weight 0 2 = 0 := by decide
  have hr12 : (repThree 1).weight 1 2 = 0 := by decide
  have hS : ∀ i j : Fin 5, i ≠ j → G.weight (v i) (v j) ∈ ({w₀, a₁, a₂, b} : Finset ℕ) :=
    mem_five_of_cross (by simp) hcross (by simp [h01]) (by simp [h02]) (by simp [h12])
      (by simp [h34])
  rcases lt_trichotomy b a₁ with h_b_lt1 | h_b_eq1 | h_b_gt1
  · refine ⟨15, sameValuationGraphClass_threeTwo_joinShift G v hv 1 1 2 1 w₀ {w₀, a₁, a₂, b}
      (fun w ↦ if w = w₀ then 0 else if w = b then 1 else if w = a₁ then 2 else 3)
      hS (strictMono_step4 hb h_b_lt1 ha₁₂ (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
      (by simp) ?_ ?_ ?_ ?_ hcross⟩ <;>
      (simp only [hr01, hr02, hr12, h01, h02, h12, h34, ↓reduceIte, one_mul, mul_zero,
        zero_add]; split_ifs <;> omega)
  · have hS' : ∀ i j : Fin 5, i ≠ j → G.weight (v i) (v j) ∈ ({w₀, a₁, a₂} : Finset ℕ) :=
      fun i j hij ↦ by
        have h := hS i j hij
        simp only [Finset.mem_insert, Finset.mem_singleton, h_b_eq1] at h ⊢; tauto
    refine ⟨16, sameValuationGraphClass_threeTwo_joinShift G v hv 1 1 1 1 w₀ {w₀, a₁, a₂}
      (fun w ↦ if w = w₀ then 0 else if w = a₁ then 1 else 2)
      hS' (strictMono_step3 ha₁ ha₁₂ (Finset.Subset.refl _)) (by simp) ?_ ?_ ?_ ?_ hcross⟩ <;>
      (simp only [hr01, hr02, hr12, h01, h02, h12, h34, h_b_eq1, ↓reduceIte, one_mul, mul_zero,
        zero_add]; split_ifs <;> omega)
  · rcases lt_trichotomy b a₂ with h_b_lt2 | h_b_eq2 | h_b_gt2
    · refine ⟨17, sameValuationGraphClass_threeTwo_joinShift G v hv 1 2 1 2 w₀ {w₀, a₁, a₂, b}
        (fun w ↦ if w = w₀ then 0 else if w = a₁ then 1 else if w = b then 2 else 3)
        hS (strictMono_step4 ha₁ h_b_gt1 h_b_lt2 (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
        (by simp) ?_ ?_ ?_ ?_ hcross⟩ <;>
        (simp only [hr01, hr02, hr12, h01, h02, h12, h34, ↓reduceIte, mul_one, mul_zero,
          zero_add]; split_ifs <;> omega)
    · have hS' : ∀ i j : Fin 5, i ≠ j → G.weight (v i) (v j) ∈ ({w₀, a₁, a₂} : Finset ℕ) :=
        fun i j hij ↦ by
          have h := hS i j hij
          simp only [Finset.mem_insert, Finset.mem_singleton, h_b_eq2] at h ⊢; tauto
      refine ⟨18, sameValuationGraphClass_threeTwo_joinShift G v hv 1 1 1 2 w₀ {w₀, a₁, a₂}
        (fun w ↦ if w = w₀ then 0 else if w = a₁ then 1 else 2)
        hS' (strictMono_step3 ha₁ ha₁₂ (Finset.Subset.refl _)) (by simp) ?_ ?_ ?_ ?_ hcross⟩ <;>
        (simp only [hr01, hr02, hr12, h01, h02, h12, h34, h_b_eq2, ↓reduceIte, one_mul, mul_zero,
          zero_add]; split_ifs <;> omega)
    · refine ⟨19, sameValuationGraphClass_threeTwo_joinShift G v hv 1 1 1 3 w₀ {w₀, a₁, a₂, b}
        (fun w ↦ if w = w₀ then 0 else if w = a₁ then 1 else if w = a₂ then 2 else 3)
        hS (strictMono_step4 ha₁ ha₁₂ h_b_gt2 (Finset.Subset.refl _))
        (by simp) ?_ ?_ ?_ ?_ hcross⟩ <;>
        (simp only [hr01, hr02, hr12, h01, h02, h12, h34, ↓reduceIte, one_mul, mul_zero,
          zero_add]; split_ifs <;> omega)

private theorem sameValuationGraphClass_twoThree_joinShift (G : ValuationGraph (Fin 5))
    (v : Fin 5 → Fin 5) (hv : Function.Injective v) (m₂ : ℕ) (S : Finset ℕ) (F : ℕ → ℕ)
    (hS : ∀ p q : Fin 5, p ≠ q → G.weight (v p) (v q) ∈ S)
    (hF : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ < w₂ → F w₁ < F w₂)
    (h01 : F (G.weight (v 0) (v 1)) = 1) (h23 : F (G.weight (v 2) (v 3)) = m₂)
    (h02 : F (G.weight (v 0) (v 2)) = 0) (h03 : F (G.weight (v 0) (v 3)) = 0)
    (h04 : F (G.weight (v 0) (v 4)) = 0) (h12 : F (G.weight (v 1) (v 2)) = 0)
    (h13 : F (G.weight (v 1) (v 3)) = 0) (h14 : F (G.weight (v 1) (v 4)) = 0)
    (h24 : F (G.weight (v 2) (v 4)) = 0) (h34 : F (G.weight (v 3) (v 4)) = 0) :
    SameValuationGraphClass G (joinShift (constZeroGraph 2) (repThree 1) 1 1 m₂ 0) := by
  have hr01 : (repThree 1).weight 0 1 = 1 := by decide
  have hr02 : (repThree 1).weight 0 2 = 0 := by decide
  have hr12 : (repThree 1).weight 1 2 = 0 := by decide
  have hr10 : (repThree 1).weight 1 0 = 1 := by decide
  have hr20 : (repThree 1).weight 2 0 = 0 := by decide
  have hr21 : (repThree 1).weight 2 1 = 0 := by decide
  refine sameValuationGraphClass_of_vec G _ v hv S F hS hF fun p q hpq ↦ ?_
  fin_cases p <;> fin_cases q <;> dsimp only
  all_goals first
    | exact absurd rfl hpq
    | (simp [joinShift_def, constZeroGraph_def, hr01, hr02, hr12, hr10, hr20, hr21,
        h01, h23, h02, h03, h04, h12, h13, h14, h24, h34]; done)
    | (rw [G.weight_symm]; simp [joinShift_def, constZeroGraph_def, hr10, hr20,
        hr21, h01, h23, h02, h03, h04, h12, h13, h14, h24, h34])

private theorem classifyTwoTwoOne_le (G : ValuationGraph (Fin 5)) (hn : (2 : ℕ) ≤ 5)
    (a₁ a₂ p₁ p₂ q : Fin 5) (ha₁₂ : a₁ ≠ a₂) (hap1 : a₁ ≠ p₁) (hap2 : a₁ ≠ p₂) (haq : a₁ ≠ q)
    (hbp1 : a₂ ≠ p₁) (hbp2 : a₂ ≠ p₂) (hbq : a₂ ≠ q) (hp₁₂ : p₁ ≠ p₂) (hp₁q : p₁ ≠ q)
    (hp₂q : p₂ ≠ q) (hw_a : minOffDiagWeight G hn < G.weight a₁ a₂)
    (hle : G.weight a₁ a₂ ≤ G.weight p₁ p₂)
    (h1p1 : G.weight a₁ p₁ = minOffDiagWeight G hn) (h1p2 : G.weight a₁ p₂ = minOffDiagWeight G hn)
    (h1q : G.weight a₁ q = minOffDiagWeight G hn) (h2p1 : G.weight a₂ p₁ = minOffDiagWeight G hn)
    (h2p2 : G.weight a₂ p₂ = minOffDiagWeight G hn) (h2q : G.weight a₂ q = minOffDiagWeight G hn)
    (hp1q : G.weight p₁ q = minOffDiagWeight G hn)
    (hp2q : G.weight p₂ q = minOffDiagWeight G hn) :
    ∃ i : Fin 20, SameValuationGraphClass G (repFive i) := by
  let w₀ := minOffDiagWeight G hn
  let v : Fin 5 → Fin 5 := ![a₁, a₂, p₁, p₂, q]
  have hv : Function.Injective v := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v, ha₁₂.symm, hap1.symm, hap2.symm, haq.symm,
      hbp1.symm, hbp2.symm, hbq.symm, hp₁₂.symm, hp₁q.symm, hp₂q.symm]
  have hS : ∀ i j : Fin 5, i ≠ j →
      G.weight (v i) (v j) ∈ ({w₀, G.weight a₁ a₂, G.weight p₁ p₂} : Finset ℕ) := by
    have h1p1' : G.weight a₁ p₁ = w₀ := h1p1
    have h1p2' : G.weight a₁ p₂ = w₀ := h1p2
    have h1q' : G.weight a₁ q = w₀ := h1q
    have h2p1' : G.weight a₂ p₁ = w₀ := h2p1
    have h2p2' : G.weight a₂ p₂ = w₀ := h2p2
    have h2q' : G.weight a₂ q = w₀ := h2q
    have hp1q' : G.weight p₁ q = w₀ := hp1q
    have hp2q' : G.weight p₂ q = w₀ := hp2q
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [v]
    · simp [v, h1p1']
    · simp [v, h1p2']
    · simp [v, h1q']
    · simp [v, G.weight_symm]
    · exact absurd rfl hij
    · simp [v, h2p1']
    · simp [v, h2p2']
    · simp [v, h2q']
    · simp [v, G.weight_symm, h1p1']
    · simp [v, G.weight_symm, h2p1']
    · exact absurd rfl hij
    · simp [v]
    · simp [v, hp1q']
    · simp [v, G.weight_symm, h1p2']
    · simp [v, G.weight_symm, h2p2']
    · simp [v, G.weight_symm]
    · exact absurd rfl hij
    · simp [v, hp2q']
    · simp [v, G.weight_symm, h1q']
    · simp [v, G.weight_symm, h2q']
    · simp [v, G.weight_symm, hp1q']
    · simp [v, G.weight_symm, hp2q']
    · exact absurd rfl hij
  have ha_ne : G.weight a₁ a₂ ≠ w₀ := hw_a.ne'
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hp_ne : G.weight p₁ p₂ ≠ w₀ := (lt_trans hw_a hlt).ne'
    have hp_ne2 : G.weight p₁ p₂ ≠ G.weight a₁ a₂ := hlt.ne'
    refine ⟨3, sameValuationGraphClass_twoThree_joinShift G v hv 2 _
      (fun w ↦ if w = w₀ then 0 else if w = G.weight a₁ a₂ then 1 else 2) hS
      (strictMono_step3 hw_a hlt (Finset.Subset.refl _)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [v, ha_ne]
    · simp [v, hp_ne, hp_ne2]
    · simp [v, h1p1, w₀]
    · simp [v, h1p2, w₀]
    · simp [v, h1q, w₀]
    · simp [v, h2p1, w₀]
    · simp [v, h2p2, w₀]
    · simp [v, h2q, w₀]
    · simp [v, hp1q, w₀]
    · simp [v, hp2q, w₀]
  · have hS2 : ∀ i j : Fin 5, i ≠ j → G.weight (v i) (v j) ∈ ({w₀, G.weight a₁ a₂} : Finset ℕ) :=
      fun i j hij ↦ by simpa [heq] using hS i j hij
    refine ⟨2, sameValuationGraphClass_twoThree_joinShift G v hv 1 _
      (fun w ↦ if w = w₀ then 0 else 1) hS2 (strictMono_step2 hw_a)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp [v, ha_ne]
    · simp [v, ← heq, ha_ne]
    · simp [v, h1p1, w₀]
    · simp [v, h1p2, w₀]
    · simp [v, h1q, w₀]
    · simp [v, h2p1, w₀]
    · simp [v, h2p2, w₀]
    · simp [v, h2q, w₀]
    · simp [v, hp1q, w₀]
    · simp [v, hp2q, w₀]

private theorem classifyTwoTwoOne (G : ValuationGraph (Fin 5)) (hn : (2 : ℕ) ≤ 5)
    (a₁ a₂ p₁ p₂ q : Fin 5) (ha₁₂ : a₁ ≠ a₂) (hap1 : a₁ ≠ p₁) (hap2 : a₁ ≠ p₂) (haq : a₁ ≠ q)
    (hbp1 : a₂ ≠ p₁) (hbp2 : a₂ ≠ p₂) (hbq : a₂ ≠ q) (hp₁₂ : p₁ ≠ p₂) (hp₁q : p₁ ≠ q)
    (hp₂q : p₂ ≠ q) (hw_a : minOffDiagWeight G hn < G.weight a₁ a₂)
    (hw_p : minOffDiagWeight G hn < G.weight p₁ p₂)
    (h1p1 : G.weight a₁ p₁ = minOffDiagWeight G hn) (h1p2 : G.weight a₁ p₂ = minOffDiagWeight G hn)
    (h1q : G.weight a₁ q = minOffDiagWeight G hn) (h2p1 : G.weight a₂ p₁ = minOffDiagWeight G hn)
    (h2p2 : G.weight a₂ p₂ = minOffDiagWeight G hn) (h2q : G.weight a₂ q = minOffDiagWeight G hn)
    (hp1q : G.weight p₁ q = minOffDiagWeight G hn)
    (hp2q : G.weight p₂ q = minOffDiagWeight G hn) :
    ∃ i : Fin 20, SameValuationGraphClass G (repFive i) := by
  rcases le_total (G.weight a₁ a₂) (G.weight p₁ p₂) with hle | hle
  · exact classifyTwoTwoOne_le G hn a₁ a₂ p₁ p₂ q ha₁₂ hap1 hap2 haq hbp1 hbp2 hbq hp₁₂ hp₁q
      hp₂q hw_a hle h1p1 h1p2 h1q h2p1 h2p2 h2q hp1q hp2q
  · exact classifyTwoTwoOne_le G hn p₁ p₂ a₁ a₂ q hp₁₂ hap1.symm hbp1.symm hp₁q hap2.symm
      hbp2.symm hp₂q ha₁₂ haq hbq hw_p hle (by rw [G.weight_symm]; exact h1p1)
      (by rw [G.weight_symm]; exact h2p1) hp1q (by rw [G.weight_symm]; exact h1p2)
      (by rw [G.weight_symm]; exact h2p2) hp2q h1q h2q

/-- Exhaustion for `n = 5`: every valuation graph on `Fin 5` lies in the class of `repFive i`
for some `i : Fin 20`. -/
theorem exists_sameValuationGraphClass_repFive (G : ValuationGraph (Fin 5)) :
    ∃ i : Fin 20, SameValuationGraphClass G (repFive i) := by
  have hn : (2 : ℕ) ≤ 5 := by decide
  obtain ⟨u, _, hmax⟩ := (Finset.univ : Finset (Fin 5)).exists_max_image
    (fun v ↦ (topBlock G hn v).card) ⟨0, Finset.mem_univ _⟩
  obtain ⟨B, hB_eq⟩ : ∃ B : Finset (Fin 5), B = topBlock G hn u := ⟨_, rfl⟩
  have hB_pos : 1 ≤ B.card := hB_eq ▸ Finset.card_pos.mpr ⟨u, mem_topBlock_self G hn u⟩
  have hB_le : B.card ≤ 4 := hB_eq ▸ topBlock_card_le_pred G hn u
  let w₀ := minOffDiagWeight G hn
  have hcross_gen : ∀ y ∈ B, ∀ z ∉ B, G.weight y z = w₀ := fun y hy z hz ↦
    weight_eq_min_of_not_mem_topBlock G hn
      ((topBlock_eq_of_mem G hn (hB_eq ▸ hy)).symm ▸ hB_eq ▸ hz)
  have hinner : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ ≠ z₂ → w₀ < G.weight z₁ z₂ := fun z₁ hz₁ z₂ hz₂ hne ↦
    min_lt_weight_of_mem_topBlock G hn hne
      ((topBlock_eq_of_mem G hn (hB_eq ▸ hz₁)).symm ▸ hB_eq ▸ hz₂)
  by_cases hB4 : B.card = 4
  · have hcomp := card_compl_univ_eq B hB4
    obtain ⟨eB⟩ : Nonempty (Fin 4 ≃ B) := ⟨(B.equivFinOfCardEq hB4).symm⟩
    obtain ⟨eR⟩ : Nonempty (Fin 1 ≃ ↥((Finset.univ : Finset (Fin 5)) \ B)) :=
      ⟨(((Finset.univ : Finset (Fin 5)) \ B).equivFinOfCardEq hcomp).symm⟩
    obtain ⟨j, hj⟩ := exists_sameValuationGraphClass_repFour
      (restrictGraph G (eB.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩))
    refine ⟨⟨6 + j.1, by omega⟩, ?_⟩
    rw [repFive_extendFour j]
    exact sameValuationGraphClass_extendConstZero 4 1 hn G B eB eR hcross_gen
      (all_eq_of_compl_card_one G hn hcomp) hinner (repFour j) hj
  · by_cases hB3 : B.card = 3
    · have hcomp := card_compl_univ_eq B hB3
      obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp hcomp
      have hx_not : x ∉ B := (Finset.mem_sdiff.mp (hR ▸ Finset.mem_insert_self x {y})).2
      have hy_not : y ∉ B := (Finset.mem_sdiff.mp (hR ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
      obtain ⟨eB⟩ : Nonempty (Fin 3 ≃ B) := ⟨(B.equivFinOfCardEq hB3).symm⟩
      let ι : Fin 3 ↪ Fin 5 := eB.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
      obtain ⟨j, σ₃, f₃, hf₃, hw₃⟩ := exists_sameValuationGraphClass_repThree (restrictGraph G ι)
      rcases lt_or_eq_of_le (minOffDiagWeight_le G hn hxy) with hxy_gt | hxy_eq
      · let f : Fin 3 → Fin 5 := fun k ↦ (eB (σ₃⁻¹ k)).1
        have hfB : ∀ k, f k ∈ B := fun k ↦ (eB (σ₃⁻¹ k)).2
        have hf_inj : Function.Injective f :=
          Subtype.val_injective.comp (eB.injective.comp σ₃⁻¹.injective)
        let v : Fin 5 → Fin 5 := ![f 0, f 1, f 2, x, y]
        have hv : Function.Injective v := fun p q hpq ↦ by
          have hfx : ∀ k, f k ≠ x := fun k h ↦ hx_not (h ▸ hfB k)
          have hfy : ∀ k, f k ≠ y := fun k h ↦ hy_not (h ▸ hfB k)
          fin_cases p <;> fin_cases q <;> dsimp only [v] at hpq
          · rfl
          · exact absurd hpq (hf_inj.ne (by decide))
          · exact absurd hpq (hf_inj.ne (by decide))
          · exact absurd hpq (hfx 0)
          · exact absurd hpq (hfy 0)
          · exact absurd hpq.symm (hf_inj.ne (by decide))
          · rfl
          · exact absurd hpq (hf_inj.ne (by decide))
          · exact absurd hpq (hfx 1)
          · exact absurd hpq (hfy 1)
          · exact absurd hpq.symm (hf_inj.ne (by decide))
          · exact absurd hpq.symm (hf_inj.ne (by decide))
          · rfl
          · exact absurd hpq (hfx 2)
          · exact absurd hpq (hfy 2)
          · exact absurd hpq.symm (hfx 0)
          · exact absurd hpq.symm (hfx 1)
          · exact absurd hpq.symm (hfx 2)
          · rfl
          · exact absurd hpq hxy
          · exact absurd hpq.symm (hfy 0)
          · exact absurd hpq.symm (hfy 1)
          · exact absurd hpq.symm (hfy 2)
          · exact absurd hpq.symm hxy
          · rfl
        have hcross32 : ∀ p : Fin 3, ∀ q : Fin 2,
            G.weight (v ⟨p.1, by omega⟩) (v ⟨3 + q.1, by omega⟩) = w₀ := fun p q ↦ by
          fin_cases p <;> fin_cases q <;> dsimp only
          · exact hcross_gen _ (hfB 0) x hx_not
          · exact hcross_gen _ (hfB 0) y hy_not
          · exact hcross_gen _ (hfB 1) x hx_not
          · exact hcross_gen _ (hfB 1) y hy_not
          · exact hcross_gen _ (hfB 2) x hx_not
          · exact hcross_gen _ (hfB 2) y hy_not
        have hwt (p q : Fin 3) (hpq : p ≠ q) :
            f₃ (G.weight (f p) (f q)) = (repThree j).weight p q := by
          simpa [restrictGraph, ι, f, Equiv.Perm.inv_def] using
            (hw₃ (σ₃⁻¹ p) (σ₃⁻¹ q) (σ₃⁻¹.injective.ne hpq)).symm
        have hm (p q : Fin 3) (hpq : p ≠ q) :
            G.weight (f p) (f q) ∈ distinctWeights (restrictGraph G ι) :=
          (mem_distinctWeights_iff (restrictGraph G ι)).mpr
            ⟨σ₃⁻¹ p, σ₃⁻¹ q, σ₃⁻¹.injective.ne hpq, rfl⟩
        have hinj3 : Set.InjOn f₃ (distinctWeights (restrictGraph G ι)) :=
          fun w₁ hw₁ w₂ hw₂ hfeq ↦ by
            rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
            · exact absurd hfeq (hf₃ w₁ hw₁ w₂ hw₂ hlt).ne
            · rfl
            · exact absurd hfeq.symm (hf₃ w₂ hw₂ w₁ hw₁ hgt).ne
        fin_cases j
        · exact classifyThreeTwoEq G v hv w₀ (G.weight (f 0) (f 1)) (G.weight x y)
            (hinner (f 0) (hfB 0) (f 1) (hfB 1) (hf_inj.ne (by decide))) hxy_gt rfl
            (hinj3 (hm 0 2 (by decide)) (hm 0 1 (by decide))
              ((hwt 0 2 (by decide)).trans (hwt 0 1 (by decide)).symm))
            (hinj3 (hm 1 2 (by decide)) (hm 0 1 (by decide))
              ((hwt 1 2 (by decide)).trans (hwt 0 1 (by decide)).symm)) rfl hcross32
        · have ha₁₂ : G.weight (f 0) (f 2) < G.weight (f 0) (f 1) := by
            rcases lt_trichotomy (G.weight (f 0) (f 2)) (G.weight (f 0) (f 1)) with hlt | heq | hgt
            · exact hlt
            · have : (repThree 1).weight 0 2 = (repThree 1).weight 0 1 := by
                have h1 := hwt 0 2 (by decide)
                have h2 := hwt 0 1 (by decide)
                change f₃ (G.weight (f 0) (f 2)) = (repThree 1).weight 0 2 at h1
                change f₃ (G.weight (f 0) (f 1)) = (repThree 1).weight 0 1 at h2
                rw [← h1, ← h2, heq]
              exact absurd this (by decide)
            · have hlt' := hf₃ _ (hm 0 1 (by decide)) _ (hm 0 2 (by decide)) hgt
              have h1 := hwt 0 1 (by decide)
              have h2 := hwt 0 2 (by decide)
              change f₃ (G.weight (f 0) (f 1)) = (repThree 1).weight 0 1 at h1
              change f₃ (G.weight (f 0) (f 2)) = (repThree 1).weight 0 2 at h2
              rw [h1, h2] at hlt'; exact absurd hlt' (by decide)
          exact classifyThreeTwoLt G v hv w₀ (G.weight (f 0) (f 2)) (G.weight (f 0) (f 1))
            (G.weight x y) (hinner (f 0) (hfB 0) (f 2) (hfB 2) (hf_inj.ne (by decide))) ha₁₂
            hxy_gt rfl rfl (hinj3 (hm 1 2 (by decide)) (hm 0 2 (by decide))
              ((hwt 1 2 (by decide)).trans (hwt 0 2 (by decide)).symm)) rfl hcross32
      · obtain ⟨eR⟩ : Nonempty (Fin 2 ≃ ↥((Finset.univ : Finset (Fin 5)) \ B)) :=
          ⟨(((Finset.univ : Finset (Fin 5)) \ B).equivFinOfCardEq hcomp).symm⟩
        refine ⟨⟨4 + j.1, by omega⟩, ?_⟩
        rw [repFive_extendThree j]
        exact sameValuationGraphClass_extendConstZero 3 2 hn G B eB eR hcross_gen
          (all_eq_of_compl_pair hR hxy_eq.symm) hinner (repThree j) ⟨σ₃, f₃, hf₃, hw₃⟩
    · by_cases hB2 : B.card = 2
      · obtain ⟨a₁, a₂, ha₁₂, hBa⟩ := Finset.card_eq_two.mp hB2
        have hcomp := card_compl_univ_eq B hB2
        obtain ⟨b₁, b₂, b₃, hb₁₂, hb₁₃, hb₂₃, hRb⟩ := Finset.card_eq_three.mp hcomp
        have ha₁B : a₁ ∈ B := hBa.symm ▸ Finset.mem_insert_self a₁ {a₂}
        have ha₂B : a₂ ∈ B := hBa.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
        have hb₁_not : b₁ ∉ B := (Finset.mem_sdiff.mp (hRb ▸ Finset.mem_insert_self b₁ _)).2
        have hb₂_not : b₂ ∉ B := (Finset.mem_sdiff.mp (hRb ▸
          Finset.mem_insert_of_mem (Finset.mem_insert_self b₂ _))).2
        have hb₃_not : b₃ ∉ B := (Finset.mem_sdiff.mp (hRb ▸
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₃)))).2
        have hno3 : ∀ p q r : Fin 5, p ≠ q → p ≠ r → q ≠ r →
            ¬ (w₀ < G.weight p q ∧ w₀ < G.weight p r) := fun p q r hpq hpr hqr ⟨hpq_gt, hpr_gt⟩ ↦ by
          have hp_card : 3 ≤ (topBlock G hn p).card := by
            have h3 : ({p, q, r} : Finset (Fin 5)).card = 3 :=
              Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
            refine h3 ▸ Finset.card_le_card fun z hz ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact mem_topBlock_self G hn _
            · exact (mem_topBlock_iff G hn).mpr (Or.inr hpq_gt)
            · exact (mem_topBlock_iff G hn).mpr (Or.inr hpr_gt)
          have := (hmax p (Finset.mem_univ p)).trans (hB_eq ▸ hB2).le; omega
        have hzero : ∀ {p₁ p₂ q : Fin 5}, p₁ ≠ p₂ → p₁ ≠ q → p₂ ≠ q →
            w₀ < G.weight p₁ p₂ → G.weight p₁ q = w₀ := fun hp12 hp1q hp2q hgt ↦
          le_antisymm (not_lt.mp fun h ↦ hno3 _ _ _ hp12 hp1q hp2q ⟨hgt, h⟩)
            (minOffDiagWeight_le G hn hp1q)
        have hcall : ∀ p₁ p₂ q : Fin 5, p₁ ∉ B → p₂ ∉ B → q ∉ B → p₁ ≠ p₂ → p₁ ≠ q → p₂ ≠ q →
            w₀ < G.weight p₁ p₂ → ∃ i : Fin 20, SameValuationGraphClass G (repFive i) :=
          fun p₁ p₂ q hp1 hp2 hq hp12 hp1q hp2q hgt ↦
            classifyTwoTwoOne G hn a₁ a₂ p₁ p₂ q ha₁₂
              (fun h ↦ hp1 (h ▸ ha₁B)) (fun h ↦ hp2 (h ▸ ha₁B)) (fun h ↦ hq (h ▸ ha₁B))
              (fun h ↦ hp1 (h ▸ ha₂B)) (fun h ↦ hp2 (h ▸ ha₂B)) (fun h ↦ hq (h ▸ ha₂B))
              hp12 hp1q hp2q (hinner a₁ ha₁B a₂ ha₂B ha₁₂) hgt
              (hcross_gen a₁ ha₁B p₁ hp1) (hcross_gen a₁ ha₁B p₂ hp2) (hcross_gen a₁ ha₁B q hq)
              (hcross_gen a₂ ha₂B p₁ hp1) (hcross_gen a₂ ha₂B p₂ hp2) (hcross_gen a₂ ha₂B q hq)
              (hzero hp12 hp1q hp2q hgt)
              (hzero hp12.symm hp2q hp1q (by rw [G.weight_symm]; exact hgt))
        by_cases h12 : w₀ < G.weight b₁ b₂
        · exact hcall b₁ b₂ b₃ hb₁_not hb₂_not hb₃_not hb₁₂ hb₁₃ hb₂₃ h12
        · by_cases h13 : w₀ < G.weight b₁ b₃
          · exact hcall b₁ b₃ b₂ hb₁_not hb₃_not hb₂_not hb₁₃ hb₁₂ hb₂₃.symm h13
          · by_cases h23 : w₀ < G.weight b₂ b₃
            · exact hcall b₂ b₃ b₁ hb₂_not hb₃_not hb₁_not hb₂₃ hb₁₂.symm hb₁₃.symm h23
            · obtain ⟨eB⟩ : Nonempty (Fin 2 ≃ B) := ⟨(B.equivFinOfCardEq hB2).symm⟩
              obtain ⟨eR⟩ : Nonempty (Fin 3 ≃ ↥((Finset.univ : Finset (Fin 5)) \ B)) :=
                ⟨(((Finset.univ : Finset (Fin 5)) \ B).equivFinOfCardEq hcomp).symm⟩
              let ι : Fin 2 ↪ Fin 5 := eB.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
              have h12_eq := le_antisymm (not_lt.mp h12) (minOffDiagWeight_le G hn hb₁₂)
              have h13_eq := le_antisymm (not_lt.mp h13) (minOffDiagWeight_le G hn hb₁₃)
              have h23_eq := le_antisymm (not_lt.mp h23) (minOffDiagWeight_le G hn hb₂₃)
              have hR_inner : ∀ z₁ ∉ B, ∀ z₂ ∉ B, z₁ ≠ z₂ → G.weight z₁ z₂ = w₀ :=
                fun z₁ hz₁ z₂ hz₂ hne ↦ by
                  have hz1' := Finset.mem_insert.mp
                    (hRb ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₁⟩)
                  have hz2' := Finset.mem_insert.mp
                    (hRb ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₂⟩)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1' hz2'
                  rcases hz1' with rfl | rfl | rfl <;> rcases hz2' with rfl | rfl | rfl
                  exacts [absurd rfl hne, h12_eq, h13_eq, by rw [G.weight_symm]; exact h12_eq,
                    absurd rfl hne, h23_eq, by rw [G.weight_symm]; exact h13_eq,
                    by rw [G.weight_symm]; exact h23_eq, absurd rfl hne]
              exact ⟨1, sameValuationGraphClass_extendConstZero 2 3 hn G B eB eR hcross_gen
                hR_inner hinner (constZeroGraph 2)
                  (sameValuationGraphClass_restrict_constZero_two G ι)⟩
      · have hB1 : B.card = 1 := by omega
        exact ⟨0, sameValuationGraphClass_constZero_of_topBlock_card_eq_one hn G fun x ↦
          (hmax x (Finset.mem_univ x)).trans (hB_eq ▸ hB1).le⟩

/-- Exact evaluation `a_5 = 20`. -/
theorem valuationGraphClassCount_five : valuationGraphClassCount 5 = 20 := by
  refine valuationGraphClassCount_eq_of_reps repFive (fun i j hij h ↦ ?_)
    exists_sameValuationGraphClass_repFive
  exact hij (vertexWeightMultiset_repFive_injective
    (vertexWeightMultiset_eq_of_sameValuationGraphClass h))

end ExhaustionAndCounts

end Papers.arxiv_2412_11358
