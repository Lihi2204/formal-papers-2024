module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lyons, McCabe Olsen,
   "Self-Reachable Chip Configurations on Trees", arXiv:2409.00763 (v1),
   https://arxiv.org/abs/2409.00763v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00763.TreeCharacterization

/-!
# Mutual Reachability of Self-Reachable Configurations on Trees (`arXiv:2409.00763v1`)

This module formalizes the mutual reachability theorem (`srcmutualreachability`), the
single-equivalence-class corollary on trees, and the concrete `pathGraph 3` witness of Section 4
from Benjamin Lyons and McCabe Olsen, *Self-Reachable Chip Configurations on Trees*,
`arXiv:2409.00763v1` (`main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2409_00763.mem_reachableConfigs_iff_isSelfReachable`
- `Papers.arxiv_2409_00763.rel_selfReachableSetoid_of_isTree`,
  `Papers.arxiv_2409_00763.subsingleton_quotient_selfReachableSetoid`,
  `Papers.arxiv_2409_00763.filter_reachable_selfReachableFinset_eq_self`,
  `Papers.arxiv_2409_00763.nonempty_selfReachableFinset_iff`,
  `Papers.arxiv_2409_00763.natCard_quotient_selfReachableSetoid_eq_one`,
  `Papers.arxiv_2409_00763.card_quotient_selfReachableSetoid_eq_one`
- `Papers.arxiv_2409_00763.pathGraph_three_selfReachable_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.00763v1`), Section 4:
- `\label{srcmutualreachability}` (`lines 534–536`, proved `lines 1022–1057`):
  `mem_reachableConfigs_iff_isSelfReachable`.
- Unlabeled single-equivalence-class corollary (`lines 1085–1087`):
  `rel_selfReachableSetoid_of_isTree`, `subsingleton_quotient_selfReachableSetoid`,
  `filter_reachable_selfReachableFinset_eq_self`, `nonempty_selfReachableFinset_iff`,
  `natCard_quotient_selfReachableSetoid_eq_one`, `card_quotient_selfReachableSetoid_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00763

open SimpleGraph

/-! ### 1. Mutual Reachability of Self-Reachable Configurations on Trees -/

section MutualReachability

private theorem card_compl_singleton_mr {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card ↥({u}ᶜ : Set V) = Fintype.card V - 1 := by
  have h1 := sum_extendLeafConfig u (fun _ ↦ 1) 0
  simp only [Finset.sum_const, smul_eq_mul, mul_one, add_zero, Finset.card_univ] at h1
  have h2 : ∑ w : V, extendLeafConfig u (fun _ ↦ 1) 0 w = (Finset.univ.erase u).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), extendLeafConfig_self, zero_add,
      Finset.sum_congr rfl fun w hw ↦
        extendLeafConfig_of_ne (Finset.ne_of_mem_erase hw) (fun _ ↦ 1) 0]
    simp
  rw [← h1, h2, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

private theorem reachable_of_isSelfReachable_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → Fintype.card V = n → ∀ {s c : V → ℕ},
      IsSelfReachable T s → IsSelfReachable T c → ∑ v, c v = ∑ v, s v →
      c ∈ T.reachableConfigs s
  | 0, V, _, _, T, _, hT, hcard, _, _, _, _, _ => by
    obtain ⟨v₀⟩ := hT.connected.nonempty
    exact absurd hcard (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨v₀⟩))
  | 1, V, _, _, T, _, hT, hcard, s, c, hs, _, hsum => by
    obtain ⟨v₀⟩ := hT.connected.nonempty
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hcs : c = s := by
      ext w
      rw [Subsingleton.elim w v₀]
      have h1 : ∑ v, c v = c v₀ := Fintype.sum_subsingleton c v₀
      have h2 : ∑ v, s v = s v₀ := Fintype.sum_subsingleton s v₀
      omega
    rwa [hcs]
  | k + 2, V, _, _, T, _, hT, hcard, s, c, hs, hc, hsum => by
    obtain ⟨u, v, hdeg, hadj, hT'⟩ := exists_leaf_adj_and_isTree_induce hT (by omega)
    set T' := T.induce ({u}ᶜ : Set V)
    let v' : ↥({u}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
    have hcardU : Fintype.card ↥({u}ᶜ : Set V) = k + 1 := by
      have hc0 := card_compl_singleton_mr u
      omega
    have hpos_ge : ∀ {s₁ c₁ : V → ℕ}, IsSelfReachable T s₁ → IsSelfReachable T c₁ →
        ∑ w, c₁ w = ∑ w, s₁ w → 1 ≤ c₁ u → c₁ u ≤ s₁ u → c₁ ∈ T.reachableConfigs s₁ := by
      intro s₁ c₁ hs₁ hc₁ hsum₁ hcu₁ hle_u
      let σs : ↥({u}ᶜ : Set V) → ℕ := fun w ↦ s₁ w.1
      let σc : ↥({u}ᶜ : Set V) → ℕ := fun w ↦ c₁ w.1
      let d := s₁ u - c₁ u
      let σ₂ : ↥({u}ᶜ : Set V) → ℕ := σs + Pi.single v' d
      let s₂ : V → ℕ := extendLeafConfig u σ₂ (c₁ u)
      have hs₂_props : IsSelfReachable T s₂ ∧ ∑ w, s₂ w = ∑ w, s₁ w ∧
          (d = 0 → s₂ = s₁) ∧ (0 < d → s₂ ∈ T.reachableConfigs s₁) := by
        by_cases hd : d = 0
        · have hs₂_eq : s₂ = s₁ := by
            have hsu_eq : c₁ u = s₁ u := by omega
            have hσ₂_eq : σ₂ = σs := by ext w; simp [σ₂, hd]
            simp only [s₂, hσ₂_eq, hsu_eq]
            exact extendLeafConfig_restrict u s₁
          exact ⟨hs₂_eq ▸ hs₁, hs₂_eq ▸ rfl, fun _ ↦ hs₂_eq, fun h ↦ absurd hd (Nat.ne_of_gt h)⟩
        · obtain ⟨hrep_leg, hrep_eq⟩ :=
            fireSeq_replicate_leaf hdeg hadj σs (k := d) (ku := s₁ u) (by omega)
          rw [extendLeafConfig_restrict] at hrep_leg hrep_eq
          have hsub_u : s₁ u - d = c₁ u := by omega
          rw [hsub_u] at hrep_eq
          have hmem_s₂ : s₂ ∈ T.reachableConfigs s₁ :=
            ⟨List.replicate d u, by simp [hd], hrep_leg, hrep_eq⟩
          exact ⟨isSelfReachable_of_mem_reachableConfigs hT.connected hs₁ hmem_s₂,
            T.sum_eq_of_mem_reachableConfigs hmem_s₂, fun h ↦ absurd h hd, fun _ ↦ hmem_s₂⟩
      obtain ⟨hs₂_sr, hs₂_sum, hs₂_zero, hs₂_pos⟩ := hs₂_props
      have hσ₂_sr : IsSelfReachable T' σ₂ := by
        simpa [s₂] using isSelfReachable_induce_of_isTree hT hs₂_sr hT'
      have hσc_sr : IsSelfReachable T' σc := isSelfReachable_induce_of_isTree hT hc₁ hT'
      have hsum_U : ∑ w : ↥({u}ᶜ : Set V), σc w = ∑ w : ↥({u}ᶜ : Set V), σ₂ w := by
        have h1 : ∑ w, c₁ w = ∑ w : ↥({u}ᶜ : Set V), σc w + c₁ u := by
          simpa [σc] using sum_extendLeafConfig u σc (c₁ u)
        have h2 : ∑ w, s₂ w = ∑ w : ↥({u}ᶜ : Set V), σ₂ w + c₁ u :=
          sum_extendLeafConfig u σ₂ (c₁ u)
        omega
      have hreach_U : σc ∈ T'.reachableConfigs σ₂ :=
        reachable_of_isSelfReachable_aux (k + 1) hT' hcardU hσ₂_sr hσc_sr hsum_U
      have hreach_s₂ : c₁ ∈ T.reachableConfigs s₂ := by
        simpa [σc, s₂] using exists_liftLeafSeq_reachable hdeg hadj hcu₁ hreach_U
      by_cases hd : d = 0
      · rwa [hs₂_zero hd] at hreach_s₂
      · exact T.mem_reachableConfigs_trans (hs₂_pos (Nat.pos_of_ne_zero hd)) hreach_s₂
    have hpos_both : ∀ {s₁ c₁ : V → ℕ}, IsSelfReachable T s₁ → IsSelfReachable T c₁ →
        ∑ w, c₁ w = ∑ w, s₁ w → 1 ≤ s₁ u → 1 ≤ c₁ u → c₁ ∈ T.reachableConfigs s₁ := by
      intro s₁ c₁ hs₁ hc₁ hsum₁ hsu₁ hcu₁
      by_cases hle : c₁ u ≤ s₁ u
      · exact hpos_ge hs₁ hc₁ hsum₁ hcu₁ hle
      · exact reachable_symm_of_isSelfReachable hT.connected hc₁
          (hpos_ge hc₁ hs₁ hsum₁.symm hsu₁ (by omega))
    have hex_pos : ∀ {x : V → ℕ}, IsSelfReachable T x →
        ∃ y, (y = x ∨ y ∈ T.reachableConfigs x) ∧ IsSelfReachable T y ∧
          ∑ w, y w = ∑ w, x w ∧ 1 ≤ y u := by
      intro x hx
      by_cases hxu : 1 ≤ x u
      · exact ⟨x, Or.inl rfl, hx, rfl, hxu⟩
      · obtain ⟨y, hy_reach, hy_leg⟩ := exists_reachable_isLegalFiring hT.connected hx u
        have hyu : 1 ≤ y u := by have := T.isLegalFiring_iff.mp hy_leg; omega
        exact ⟨y, Or.inr hy_reach, isSelfReachable_of_mem_reachableConfigs hT.connected hx hy_reach,
          T.sum_eq_of_mem_reachableConfigs hy_reach, hyu⟩
    obtain ⟨σ, hσ_rel, hσ_sr, hσ_sum, hσu⟩ := hex_pos hs
    obtain ⟨d, hd_rel, hd_sr, hd_sum, hdu⟩ := hex_pos hc
    have hd_from_σ : d ∈ T.reachableConfigs σ :=
      hpos_both hσ_sr hd_sr (hd_sum.trans (hsum.trans hσ_sum.symm)) hσu hdu
    have hd_from_s : d ∈ T.reachableConfigs s := by
      rcases hσ_rel with rfl | hσ_reach
      · exact hd_from_σ
      · exact T.mem_reachableConfigs_trans hσ_reach hd_from_σ
    rcases hd_rel with rfl | hd_reach
    · exact hd_from_s
    · exact T.mem_reachableConfigs_trans hd_from_s
        (reachable_symm_of_isSelfReachable hT.connected hc hd_reach)

/-- Let `T` be a finite tree and `s` a self-reachable configuration on `T`. For any configuration
`c` on `T` with the same total number of chips as `s`, `c` is reachable from `s` via a nonempty
legal firing sequence if and only if `c` is itself self-reachable on `T`. -/
theorem mem_reachableConfigs_iff_isSelfReachable {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s c : V → ℕ}
    (hs : IsSelfReachable T s) (hsum : ∑ v, c v = ∑ v, s v) :
    c ∈ T.reachableConfigs s ↔ IsSelfReachable T c :=
  ⟨isSelfReachable_of_mem_reachableConfigs hT.connected hs,
    fun hc ↦ reachable_of_isSelfReachable_aux (Fintype.card V) hT rfl hs hc hsum⟩

end MutualReachability

/-! ### 2. Single Equivalence Class of Self-Reachable Configurations on a Tree -/

section EquivalenceClass

/-- Any two self-reachable chip configurations on a finite tree `T` with total chip sum `ℓ` are
related by `selfReachableSetoid T hT.connected ℓ`. -/
theorem rel_selfReachableSetoid_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : ℕ)
    (x y : selfReachableFinset T ℓ) :
    (selfReachableSetoid T hT.connected ℓ) x y := by
  obtain ⟨hx_sr, hx_sum⟩ := (mem_selfReachableFinset_iff T).mp x.2
  obtain ⟨hy_sr, hy_sum⟩ := (mem_selfReachableFinset_iff T).mp y.2
  exact (mem_reachableConfigs_iff_isSelfReachable hT hy_sr (hx_sum.trans hy_sum.symm)).mpr hx_sr

/-- The quotient of `selfReachableFinset T ℓ` by mutual reachability on a finite tree `T` has at
most one element. -/
theorem subsingleton_quotient_selfReachableSetoid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : ℕ) :
    Subsingleton (Quotient (selfReachableSetoid T hT.connected ℓ)) :=
  ⟨Quotient.ind₂ fun x y ↦ Quotient.sound (rel_selfReachableSetoid_of_isTree hT ℓ x y)⟩

/-- For every `s ∈ selfReachableFinset T ℓ` on a finite tree `T`, the configurations in
`selfReachableFinset T ℓ` reachable from `s` form all of `selfReachableFinset T ℓ`. -/
theorem filter_reachable_selfReachableFinset_eq_self {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : ℕ)
    {s : V → ℕ} [DecidablePred (· ∈ T.reachableConfigs s)]
    (hs : s ∈ selfReachableFinset T ℓ) :
    (selfReachableFinset T ℓ).filter (fun c ↦ c ∈ T.reachableConfigs s) =
      selfReachableFinset T ℓ := by
  rw [Finset.filter_eq_self]
  exact fun c hc ↦ rel_selfReachableSetoid_of_isTree hT ℓ ⟨c, hc⟩ ⟨s, hs⟩

/-- On a finite tree `T`, there exists a self-reachable configuration with `ℓ` chips if and only if
`Fintype.card V - 1 ≤ ℓ`. -/
theorem nonempty_selfReachableFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : ℕ) :
    (selfReachableFinset T ℓ).Nonempty ↔ Fintype.card V - 1 ≤ ℓ := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hs_sr, hs_sum⟩ := (mem_selfReachableFinset_iff T).mp hs
    let huniv_iso : T.induce ((Finset.univ : Finset V) : Set V) ≃g T :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hbound := (isSelfReachable_iff_forall_induce_isTree hT s).mp hs_sr Finset.univ
      (huniv_iso.isTree_iff.mpr hT)
    simpa [hs_sum] using hbound
  · intro hℓ
    obtain ⟨o⟩ := hT.connected.nonempty
    let s : V → ℕ := fun v ↦ if v = o then ℓ - (Fintype.card V - 1) else 1
    have hsum : ∑ v, s v = ℓ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
      simp only [s, ↓reduceIte]
      have herase : ∑ v ∈ Finset.univ.erase o, (if v = o then ℓ - (Fintype.card V - 1) else 1) =
          Fintype.card V - 1 := by
        rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_right_iff.mpr
          fun hvo ↦ absurd hvo (Finset.ne_of_mem_erase hv)]
        simp [Finset.card_erase_of_mem (Finset.mem_univ o)]
      rw [herase]
      omega
    have hsr : IsSelfReachable T s := by
      rw [isSelfReachable_iff_forall_induce_isTree hT]
      intro S _
      have hge : (S.erase o).card ≤ ∑ v ∈ S, s v := by
        calc
          (S.erase o).card = ∑ v ∈ S.erase o, s v := by
            rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_right_iff.mpr
              fun hvo ↦ absurd hvo (Finset.ne_of_mem_erase hv)]
            simp
          _ ≤ ∑ v ∈ S, s v := Finset.sum_le_sum_of_subset (Finset.erase_subset o S)
      have hcard_erase : S.card - 1 ≤ (S.erase o).card := by
        by_cases ho : o ∈ S
        · rw [Finset.card_erase_of_mem ho]
        · rw [Finset.erase_eq_of_notMem ho]
          omega
      exact le_trans hcard_erase hge
    exact ⟨s, (mem_selfReachableFinset_iff T).mpr ⟨hsr, hsum⟩⟩

/-- Whenever `Fintype.card V - 1 ≤ ℓ`, the reachability setoid on `selfReachableFinset T ℓ` has
`Nat.card` equal to `1`. -/
theorem natCard_quotient_selfReachableSetoid_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {ℓ : ℕ}
    (hℓ : Fintype.card V - 1 ≤ ℓ) :
    Nat.card (Quotient (selfReachableSetoid T hT.connected ℓ)) = 1 := by
  classical
  obtain ⟨s, hs⟩ := (nonempty_selfReachableFinset_iff hT ℓ).mpr hℓ
  have : Subsingleton (Quotient (selfReachableSetoid T hT.connected ℓ)) :=
    subsingleton_quotient_selfReachableSetoid hT ℓ
  have : Unique (Quotient (selfReachableSetoid T hT.connected ℓ)) :=
    { default := Quotient.mk _ ⟨s, hs⟩
      uniq := fun q ↦ Subsingleton.elim q _ }
  exact Nat.card_unique

/-- Whenever `Fintype.card V - 1 ≤ ℓ`, the reachability setoid on `selfReachableFinset T ℓ` has
exactly one equivalence class. -/
theorem card_quotient_selfReachableSetoid_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {ℓ : ℕ}
    [DecidableRel (selfReachableSetoid T hT.connected ℓ).r]
    (hℓ : Fintype.card V - 1 ≤ ℓ) :
    Fintype.card (Quotient (selfReachableSetoid T hT.connected ℓ)) = 1 := by
  obtain ⟨s, hs⟩ := (nonempty_selfReachableFinset_iff hT ℓ).mpr hℓ
  have : Subsingleton (Quotient (selfReachableSetoid T hT.connected ℓ)) :=
    subsingleton_quotient_selfReachableSetoid hT ℓ
  exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ ⟨s, hs⟩, fun q ↦ Subsingleton.elim q _⟩

end EquivalenceClass

/-! ### 3. Concrete Non-Degenerate Witness on `pathGraph 3` -/

section ConcreteWitness

/-- On the 3-vertex path tree `pathGraph 3`, the two distinct 2-chip configurations `![1, 1, 0]`
and `![0, 1, 1]` are both self-reachable and mutually reachable, whereas the 2-chip configuration
`![2, 0, 0]` is not self-reachable. -/
theorem pathGraph_three_selfReachable_witness :
    (![1, 1, 0] : Fin 3 → ℕ) ≠ ![0, 1, 1] ∧
      IsSelfReachable (pathGraph 3) ![1, 1, 0] ∧
      IsSelfReachable (pathGraph 3) ![0, 1, 1] ∧
      ![0, 1, 1] ∈ (pathGraph 3).reachableConfigs ![1, 1, 0] ∧
      ![1, 1, 0] ∈ (pathGraph 3).reachableConfigs ![0, 1, 1] ∧
      ¬IsSelfReachable (pathGraph 3) ![2, 0, 0] := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hne : (![1, 1, 0] : Fin 3 → ℕ) ≠ ![0, 1, 1] := by
    intro h
    have h0 := congr_fun h 0
    simp at h0
  have hsr₁ : IsSelfReachable (pathGraph 3) ![1, 1, 0] := by
    refine ⟨[0, 1, 2], by simp, ⟨by decide, by decide, by decide, trivial⟩, ?_⟩
    ext i
    fin_cases i <;> decide
  have hsr₂ : IsSelfReachable (pathGraph 3) ![0, 1, 1] := by
    refine ⟨[2, 1, 0], by simp, ⟨by decide, by decide, by decide, trivial⟩, ?_⟩
    ext i
    fin_cases i <;> decide
  have hsum :
      (∑ v : Fin 3, (![0, 1, 1] : Fin 3 → ℕ) v) = ∑ v : Fin 3, (![1, 1, 0] : Fin 3 → ℕ) v := by
    decide
  have hreach₁₂ : ![0, 1, 1] ∈ (pathGraph 3).reachableConfigs ![1, 1, 0] :=
    (mem_reachableConfigs_iff_isSelfReachable hT hsr₁ hsum).mpr hsr₂
  have hreach₂₁ : ![1, 1, 0] ∈ (pathGraph 3).reachableConfigs ![0, 1, 1] :=
    (mem_reachableConfigs_iff_isSelfReachable hT hsr₂ hsum.symm).mpr hsr₁
  have hnot : ¬IsSelfReachable (pathGraph 3) ![2, 0, 0] := by
    intro hsr₃
    let H := hT.pathSubgraph 1 2
    have hverts : H.verts = ({1, 2} : Set (Fin 3)) :=
      hT.verts_pathSubgraph_of_adj (by decide : (pathGraph 3).Adj 1 2)
    have hbound :=
      (isSelfReachable_iff_forall_isSubtree hT ![2, 0, 0]).mp hsr₃ H (hT.isSubtree_pathSubgraph 1 2)
    have hfin : (Set.toFinite H.verts).toFinset = {1, 2} := by ext w; simp [hverts]
    rw [hfin, hverts, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)] at hbound
    have hfalse : ¬(2 - 1 ≤ ∑ v ∈ ({1, 2} : Finset (Fin 3)), (![2, 0, 0] : Fin 3 → ℕ) v) := by
      decide
    exact hfalse hbound
  exact ⟨hne, hsr₁, hsr₂, hreach₁₂, hreach₂₁, hnot⟩

end ConcreteWitness

end Papers.arxiv_2409_00763
