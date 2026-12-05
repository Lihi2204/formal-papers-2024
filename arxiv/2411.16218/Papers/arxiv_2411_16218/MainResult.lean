module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Giovanne Santos,
   Mathias Schacht, "Canonical Ramsey numbers for partite hypergraphs", arXiv:2411.16218,
   https://arxiv.org/abs/2411.16218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16218.Defs
public import Papers.arxiv_2411_16218.ParameterBounds
public import Papers.arxiv_2411_16218.Extremal
public import Papers.arxiv_2411_16218.BoundedColorings
public import Papers.arxiv_2411_16218.DensityRainbow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Main Canonical Ramsey Bounds for Partite Hypergraphs

Section 3 proof assembly, Theorem 1.2, the sharp $k = 2$ bound with exponent
$(3 + \varepsilon) t$, bridges to `Nat.multipartiteErdosRado` and `Nat.bipartiteErdosRado`, and
joint non-vacuity theorems formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2411_16218.permColoring`,
  `Papers.arxiv_2411_16218.isDeltaJBoundedOn_permColoring_iff`,
  `Papers.arxiv_2411_16218.hasJCanonicalCopy_of_permColoring`: coordinate-permutation WLOG
  transport for `completeEquipartite k n`.
- `Papers.arxiv_2411_16218.isPartiteErdosRado_of_isValidParamSystem`: unified Section 3 master
  theorem deriving `IsPartiteErdosRado k n t` from `IsValidParamSystem k t n δ m`.
- `Papers.arxiv_2411_16218.erdosRadoPartite_two_le_four_mul`,
  `Papers.arxiv_2411_16218.bipartiteErdosRado_le_four_mul`,
  `Papers.arxiv_2411_16218.erdosRadoPartite_two_le_rpow_add`,
  `Papers.arxiv_2411_16218.bipartiteErdosRado_le_rpow_add`,
  `Papers.arxiv_2411_16218.erdosRadoPartite_three_le`,
  `Papers.arxiv_2411_16218.multipartiteErdosRado_three_le`,
  `Papers.arxiv_2411_16218.erdosRadoPartite_le_of_four_le`,
  `Papers.arxiv_2411_16218.multipartiteErdosRado_le_of_four_le`,
  `Papers.arxiv_2411_16218.main_thm_1_2`,
  `Papers.arxiv_2411_16218.multipartiteErdosRado_main_thm_1_2`: Theorem 1.2 and its $k = 2$
  $(3 + \varepsilon) t$ improvement in both `erdosRadoPartite` and `Nat.multipartiteErdosRado` /
  `Nat.bipartiteErdosRado` forms.
- `Papers.arxiv_2411_16218.isValidParamSystem_two_nonvacuous`,
  `Papers.arxiv_2411_16218.isValidParamSystem_three_nonvacuous`,
  `Papers.arxiv_2411_16218.isValidParamSystem_general_nonvacuous`,
  `Papers.arxiv_2411_16218.prop21_nonvacuous`,
  `Papers.arxiv_2411_16218.prop23_nonvacuous`,
  `Papers.arxiv_2411_16218.prop24_nonvacuous`: joint non-vacuity checks on genuine
  non-degenerate hypergraphs and colourings.

## Source correspondence

Corresponds to `canonical-partite.tex`:
- Theorem 1.2 (`\label{thm:main}`, lines 410–416): `main_thm_1_2`,
  `multipartiteErdosRado_main_thm_1_2`, `erdosRadoPartite_two_le_four_mul`,
  `erdosRadoPartite_three_le`, `erdosRadoPartite_le_of_four_le`.
- Graph $(3 + \varepsilon) t$ remark (lines 419–420 and 929–932):
  `erdosRadoPartite_two_le_rpow_add`, `bipartiteErdosRado_le_rpow_add`.
- Section 3 (`Proof of the main result`, lines 825–940):
  `isPartiteErdosRado_of_isValidParamSystem`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2411_16218

/-! ### 1. Coordinate-Permutation Transport for Complete Equipartite Hypergraphs -/

/-- Pullback of an ambient colouring `ϕ : (Fin k → α) → C` along a coordinate permutation
`σ : Equiv.Perm (Fin k)`. -/
def permColoring {k : ℕ} {α C : Type*} (σ : Equiv.Perm (Fin k))
    (ϕ : (Fin k → α) → C) (e : Fin k → α) : C :=
  ϕ fun r ↦ e (σ.symm r)

/-- Definitional unfolding of `permColoring`. -/
lemma permColoring_def {k : ℕ} {α C : Type*} (σ : Equiv.Perm (Fin k))
    (ϕ : (Fin k → α) → C) :
    permColoring σ ϕ = fun e ↦ ϕ fun r ↦ e (σ.symm r) := by rfl

/-- Evaluation of `permColoring`. -/
@[simp, grind =] lemma permColoring_apply {k : ℕ} {α C : Type*} (σ : Equiv.Perm (Fin k))
    (ϕ : (Fin k → α) → C) (e : Fin k → α) :
    permColoring σ ϕ e = ϕ fun r ↦ e (σ.symm r) := by rfl

private lemma exists_perm_image_prefix (k : ℕ) (Js : Finset (Fin k)) :
    ∃ σ : Equiv.Perm (Fin k), (Finset.univ.filter fun i : Fin k ↦ i.1 < #Js).image σ = Js := by
  let I₀ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < #Js
  have hjs : #Js ≤ k := (Finset.card_le_univ Js).trans_eq (Fintype.card_fin k)
  have hI₀_eq : I₀ = (Finset.univ : Finset (Fin #Js)).map (Fin.castLEEmb hjs) := by
    ext i
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
  have hcard : #I₀ = #Js := by rw [hI₀_eq, Finset.card_map, Finset.card_fin]
  have hcard_compl : #(I₀ᶜ) = #(Jsᶜ) := by
    simp only [Finset.card_compl, Fintype.card_fin, hcard]
  let e₁ : ↥I₀ ≃ ↥Js := Finset.equivOfCardEq hcard
  let e₂ : {i : Fin k // i ∉ I₀} ≃ {i : Fin k // i ∉ Js} :=
    (Equiv.subtypeEquivRight fun _ ↦ (Finset.mem_compl).symm).trans
      ((Finset.equivOfCardEq hcard_compl).trans
        (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ I₀)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ Js)))
  have hσ : ∀ i : Fin k, σ i ∈ Js ↔ i ∈ I₀ := fun i ↦ by
    by_cases hi : i ∈ I₀
    · simp [σ, hi, (e₁ ⟨i, hi⟩).2]
    · simp [σ, hi, (e₂ ⟨i, hi⟩).2]
  refine ⟨σ, ?_⟩
  ext x
  simp only [Finset.mem_image]
  refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ (hσ i).mpr hi, fun hx ↦ ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩⟩
  exact (hσ (σ.symm x)).mp (by simpa using hx)

/-- `IsDeltaJBoundedOn` on `completeEquipartite k n` transports along coordinate permutations. -/
theorem isDeltaJBoundedOn_permColoring_iff {k n : ℕ} {C : Type*} (σ : Equiv.Perm (Fin k))
    (δ₀ : ℝ) (J' : Finset (Fin k)) (ϕ : (Fin k → Fin n) → C) :
    (completeEquipartite k n).IsDeltaJBoundedOn δ₀ J' (permColoring σ ϕ) ↔
      (completeEquipartite k n).IsDeltaJBoundedOn δ₀ (J'.image σ) ϕ := by
  classical
  let H₀ := completeEquipartite k n
  let V₀ : Fin k → Finset (Fin n) := fun _ ↦ Finset.univ
  have hV₀ : ∀ i, (#(V₀ i) : ℝ) = (n : ℝ) := fun _ ↦ by simp [V₀]
  let eJ : ↥J' ≃ ↥(J'.image σ) :=
    { toFun := fun j ↦ ⟨σ j.1, Finset.mem_image_of_mem σ j.2⟩
      invFun := fun r ↦ ⟨σ.symm r.1, by
        obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp r.2
        simpa [← hjr] using hj⟩
      left_inv := fun j ↦ Subtype.ext (σ.symm_apply_apply j.1)
      right_inv := fun r ↦ Subtype.ext (σ.apply_symm_apply r.1) }
  let mapT : (∀ j : ↥J', Fin n) → (∀ r : ↥(J'.image σ), Fin n) := fun S' r ↦ S' (eJ.symm r)
  have hmapT_inj : Function.Injective mapT := fun S₁ S₂ h ↦ by
    funext j
    have h' := congrFun h (eJ j)
    simpa [mapT] using h'
  have hcount : ∀ S' c,
      H₀.colorExtensionCount J' S' (permColoring σ ϕ) c =
        H₀.colorExtensionCount (J'.image σ) (mapT S') ϕ c := fun S' c ↦ by
    rw [H₀.colorExtensionCount_eq_card_filter, H₀.colorExtensionCount_eq_card_filter]
    refine Finset.card_nbij (fun e r ↦ e (σ.symm r)) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      refine ⟨mem_completeEquipartite_edges _, ?_, ?_⟩
      · funext r
        obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp r.2
        have hej := congrFun he.2.1 ⟨j, hj⟩
        rw [edgeRestrict_apply] at hej ⊢
        have hr_eq : eJ.symm r = ⟨j, hj⟩ := Subtype.ext (by
          simp [eJ, ← hjr])
        simpa [mapT, hr_eq, ← hjr] using hej
      · simpa [permColoring_apply] using he.2.2
    · intro e₁ _ e₂ _ heq
      funext i
      simpa using congrFun heq (σ i)
    · intro e' he'
      rw [Finset.mem_coe, Finset.mem_filter] at he'
      have hinv_e' : (fun r ↦ e' (σ (σ.symm r))) = e' := by
        funext r
        simp
      refine ⟨fun i ↦ e' (σ i), ?_, hinv_e'⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨mem_completeEquipartite_edges _, ?_, ?_⟩
      · funext j
        have h' := congrFun he'.2.1 ⟨σ j.1, Finset.mem_image_of_mem σ j.2⟩
        rw [edgeRestrict_apply] at h' ⊢
        have hj_eq : eJ.symm ⟨σ j.1, Finset.mem_image_of_mem σ j.2⟩ = j :=
          Subtype.ext (σ.symm_apply_apply j.1)
        simpa [mapT, hj_eq] using h'
      · simpa [permColoring_apply] using he'.2.2
  have hJ_card : #(J'.image σ) = #J' := Finset.card_image_of_injective J' σ.injective
  have hV_J : #(tupleSet V₀ J') = #(tupleSet V₀ (J'.image σ)) := by
    simp only [card_tupleSet, V₀, Finset.card_univ, Fintype.card_fin, Finset.prod_const, hJ_card]
  have hV_Jc : #(tupleSet V₀ J'ᶜ) = #(tupleSet V₀ (J'.image σ)ᶜ) := by
    simp only [card_tupleSet, V₀, Finset.card_univ, Fintype.card_fin, Finset.prod_const,
      Finset.card_compl, hJ_card]
  rw [PartiteHypergraph.isDeltaJBoundedOn_def, PartiteHypergraph.isDeltaJBoundedOn_def]
  let B₁ := (tupleSet V₀ J').filter fun S' ↦
    ¬ ∀ c, (H₀.colorExtensionCount J' S' (permColoring σ ϕ) c : ℝ) ≤ δ₀ * (#(tupleSet V₀ J'ᶜ) : ℝ)
  let B₂ := (tupleSet V₀ (J'.image σ)).filter fun S ↦
    ¬ ∀ c, (H₀.colorExtensionCount (J'.image σ) S ϕ c : ℝ) ≤
      δ₀ * (#(tupleSet V₀ (J'.image σ)ᶜ) : ℝ)
  have hB₁ : ({S' ∈ (tupleSet V₀ J' : Set _) |
      ¬ ∀ c, (H₀.colorExtensionCount J' S' (permColoring σ ϕ) c : ℝ) ≤
        δ₀ * (#(tupleSet V₀ J'ᶜ) : ℝ)} : Set _) = (B₁ : Set _) := by
    ext
    simp [B₁]
  have hB₂ : ({S ∈ (tupleSet V₀ (J'.image σ) : Set _) |
      ¬ ∀ c, (H₀.colorExtensionCount (J'.image σ) S ϕ c : ℝ) ≤
        δ₀ * (#(tupleSet V₀ (J'.image σ)ᶜ) : ℝ)} : Set _) = (B₂ : Set _) := by
    ext
    simp [B₂]
  have hcardB : #B₁ = #B₂ := by
    refine Finset.card_nbij mapT ?_ (fun _ _ _ _ h ↦ hmapT_inj h) ?_
    · intro S' hS'
      rw [Finset.mem_coe, Finset.mem_filter] at hS' ⊢
      refine ⟨mem_tupleSet_iff.mpr fun _ ↦ Finset.mem_univ _, ?_⟩
      simpa only [hcount, hV_Jc] using hS'.2
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      let S' : ∀ j : ↥J', Fin n := fun j ↦ S (eJ j)
      have hmap : mapT S' = S := by
        funext r
        simp [mapT, S']
      refine ⟨S', ?_, hmap⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨mem_tupleSet_iff.mpr fun _ ↦ Finset.mem_univ _, ?_⟩
      simpa only [hcount, hmap, hV_Jc] using hS.2
  change (({S' ∈ (tupleSet V₀ J' : Set _) |
      ¬ ∀ c, (H₀.colorExtensionCount J' S' (permColoring σ ϕ) c : ℝ) ≤
        δ₀ * (#(tupleSet V₀ J'ᶜ) : ℝ)}.ncard : ℝ) ≤ δ₀ * (#(tupleSet V₀ J') : ℝ)) ↔
    (({S ∈ (tupleSet V₀ (J'.image σ) : Set _) |
      ¬ ∀ c, (H₀.colorExtensionCount (J'.image σ) S ϕ c : ℝ) ≤
        δ₀ * (#(tupleSet V₀ (J'.image σ)ᶜ) : ℝ)}.ncard : ℝ) ≤
      δ₀ * (#(tupleSet V₀ (J'.image σ)) : ℝ))
  rw [hB₁, hB₂, Set.ncard_coe_finset, Set.ncard_coe_finset, hcardB, hV_J]

/-- `IsDeltajBoundedOn` on `completeEquipartite k n` is invariant under coordinate
permutations. -/
theorem isDeltajBoundedOn_permColoring_iff {k n : ℕ} {C : Type*} (σ : Equiv.Perm (Fin k))
    (δ₀ : ℝ) (j : ℕ) (ϕ : (Fin k → Fin n) → C) :
    (completeEquipartite k n).IsDeltajBoundedOn δ₀ j (permColoring σ ϕ) ↔
      (completeEquipartite k n).IsDeltajBoundedOn δ₀ j ϕ := by
  simp only [PartiteHypergraph.isDeltajBoundedOn_iff]
  constructor
  · intro h J hcard
    have hcard' : #(J.image σ.symm) = j := by
      rw [Finset.card_image_of_injective _ σ.symm.injective, hcard]
    have himg : (J.image σ.symm).image σ = J := by
      ext i
      simp [Finset.mem_image]
    simpa [himg] using (isDeltaJBoundedOn_permColoring_iff σ δ₀ (J.image σ.symm) ϕ).mp
      (h (J.image σ.symm) hcard')
  · intro h J' hcard
    rw [isDeltaJBoundedOn_permColoring_iff]
    exact h (J'.image σ) (by rw [Finset.card_image_of_injective _ σ.injective, hcard])

/-- Back-transport of a `J'`-canonical copy from `permColoring σ ϕ` to `ϕ`. -/
theorem hasJCanonicalCopy_of_permColoring {k n t : ℕ} {C : Type*}
    {σ : Equiv.Perm (Fin k)} {J' : Finset (Fin k)} {ϕ : (Fin k → Fin n) → C}
    (h : (completeEquipartite k n).HasJCanonicalCopy J' (fun _ ↦ t) (permColoring σ ϕ)) :
    (completeEquipartite k n).HasJCanonicalCopy (J'.image σ) (fun _ ↦ t) ϕ := by
  rw [PartiteHypergraph.hasJCanonicalCopy_iff] at h ⊢
  obtain ⟨U, _, hcard, _, hcan⟩ := h
  let U' : Fin k → Finset (Fin n) := fun r ↦ U (σ.symm r)
  refine ⟨U', fun _ ↦ Finset.subset_univ _, fun r ↦ hcard (σ.symm r),
    fun e _ ↦ mem_completeEquipartite_edges e, ?_⟩
  rw [PartiteHypergraph.isJCanonicalOn_iff] at hcan ⊢
  intro e₁ he₁ e₂ he₂
  rw [mem_completePartite_edges_iff] at he₁ he₂
  let e₁' : Fin k → Fin n := fun i ↦ e₁ (σ i)
  let e₂' : Fin k → Fin n := fun i ↦ e₂ (σ i)
  have he₁' : e₁' ∈ (completePartite U).edges :=
    mem_completePartite_edges_iff.mpr fun i ↦ by simpa [U', e₁'] using he₁ (σ i)
  have he₂' : e₂' ∈ (completePartite U).edges :=
    mem_completePartite_edges_iff.mpr fun i ↦ by simpa [U', e₂'] using he₂ (σ i)
  have hact₁ : (fun r ↦ e₁' (σ.symm r)) = e₁ := by
    funext r
    simp [e₁']
  have hact₂ : (fun r ↦ e₂' (σ.symm r)) = e₂ := by
    funext r
    simp [e₂']
  have hcan' := hcan he₁' he₂'
  rw [permColoring_apply, permColoring_apply, hact₁, hact₂] at hcan'
  rw [hcan']
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, e₁', e₂']

/-! ### 2. Section 3 Proof Assembly and Master Theorem -/

private lemma canonicalCopy_case_zero {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {ϕ : (Fin k → Fin n) → ℕ}
    (hnot : ¬ (completeEquipartite k n).IsDeltaJBoundedOn
      (δ ⟨0, Nat.zero_lt_of_lt h.two_le_k⟩) ∅ ϕ) :
    (completeEquipartite k n).HasJCanonicalCopy ∅ (fun _ ↦ t) ϕ := by
  classical
  have hk0 : 0 < k := Nat.zero_lt_of_lt h.two_le_k
  have hk1 : 1 ≤ k := hk0
  have ht1 : 1 ≤ t := Nat.le_of_succ_le h.two_le_t
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by norm_num) ht1) h.two_mul_le_n
  let H₀ := completeEquipartite k n
  let V₀ : Fin k → Finset (Fin n) := fun _ ↦ Finset.univ
  let δ₀ := δ ⟨0, hk0⟩
  have hδ₀ : 0 ≤ δ₀ := (h.delta_pos ⟨0, hk0⟩).le
  rw [H₀.isDeltaJBoundedOn_empty_iff hδ₀ ϕ] at hnot
  push Not at hnot
  obtain ⟨ℓ₀, hℓ₀⟩ := hnot
  let Emono : Finset (Fin k → Fin n) := H₀.edges.filter fun e ↦ ϕ e = ℓ₀
  let Hmono : PartiteHypergraph k V₀ := H₀.spanningSub Emono (Finset.filter_subset _ _)
  have hcard_Emono : (#Hmono.edges : ℝ) = (H₀.colorCount ϕ ℓ₀ : ℝ) := by
    rw [H₀.spanningSub_edges, H₀.colorCount_eq_card_filter]
  have hprod_V₀ : ∏ i : Fin k, (#(V₀ i) : ℝ) = (n : ℝ) ^ k := by
    simp [V₀]
  have hprod_pos : 0 < ∏ i : Fin k, (#(V₀ i) : ℝ) := by
    rw [hprod_V₀]
    positivity
  have hd_mono : δ₀ ≤ Hmono.density := by
    rw [PartiteHypergraph.density_def, le_div_iff₀ hprod_pos, hcard_Emono]
    simpa [V₀] using hℓ₀.le
  have hcopy : (Hmono.copySet fun _ ↦ t).Nonempty :=
    Hmono.copySet_nonempty_of_density_const hk1 ht1
      (h.prop21_cond_zero hk0 hd_mono fun _ ↦ by simp [V₀])
  have hcan : Hmono.IsJCanonicalOn ∅ ϕ := by
    rw [PartiteHypergraph.isJCanonicalOn_empty_iff, PartiteHypergraph.isMonochromaticOn_iff]
    intro e₁ he₁ e₂ he₂
    rw [PartiteHypergraph.mem_spanningSub_edges_iff] at he₁ he₂
    exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
  exact PartiteHypergraph.hasJCanonicalCopy_of_subhypergraph
    (fun _ ↦ Finset.subset_univ _) (fun e _ ↦ mem_completeEquipartite_edges e) hcan hcopy

private lemma pigeonhole_fiber_or_image {α : Type*}
    {U : Finset α} {ℓ : α → ℕ} {s : ℝ} (hs : 0 ≤ s) (hU : s ^ 2 < (#U : ℝ)) :
    (∃ c₀ ∈ U.image ℓ, s ≤ (#(U.filter fun u ↦ ℓ u = c₀) : ℝ)) ∨
      ∃ U_star ⊆ U, s ≤ (#U_star : ℝ) ∧ Set.InjOn ℓ (U_star : Set α) := by
  classical
  let C_U : Finset ℕ := U.image ℓ
  by_cases hC : s ≤ (#C_U : ℝ)
  · right
    have hex : ∀ c : ↥C_U, ∃ u ∈ U, ℓ u = c.1 := fun c ↦ Finset.mem_image.mp c.2
    choose g hgU hgℓ using hex
    let U_star : Finset α := C_U.attach.image g
    have hg_inj : Function.Injective g := fun c₁ c₂ heq ↦
      Subtype.ext ((hgℓ c₁).symm.trans ((congrArg ℓ heq).trans (hgℓ c₂)))
    refine ⟨U_star, fun u hu ↦ ?_, ?_, ?_⟩
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
      exact hgU c
    · have hcard : #U_star = #C_U := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
      simpa [hcard] using hC
    · intro u₁ hu₁ u₂ hu₂ hcol
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hu₂
      have hc : c₁ = c₂ := Subtype.ext ((hgℓ c₁).symm.trans (hcol.trans (hgℓ c₂)))
      subst hc
      rfl
  · left
    push Not at hC
    have hU_ne : U.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (#U : ℝ) := lt_of_le_of_lt (sq_nonneg s) hU
      exact_mod_cast this
    have hC_ne : C_U.Nonempty := hU_ne.image ℓ
    by_contra hnone
    push Not at hnone
    have hsum_eq : (#U : ℝ) = ∑ c ∈ C_U, (#(U.filter fun u ↦ ℓ u = c) : ℝ) := by
      have hnat : #U = ∑ c ∈ C_U, #(U.filter fun u ↦ ℓ u = c) := by
        simpa [C_U] using Finset.card_eq_sum_card_fiberwise (f := ℓ) (s := U) (t := C_U)
          fun u hu ↦ Finset.mem_image_of_mem ℓ hu
      exact_mod_cast hnat
    have hsum_lt : (#U : ℝ) < (#C_U : ℝ) * s := by
      rw [hsum_eq]
      calc ∑ c ∈ C_U, (#(U.filter fun u ↦ ℓ u = c) : ℝ)
          < ∑ _c ∈ C_U, s := Finset.sum_lt_sum_of_nonempty hC_ne hnone
        _ = (#C_U : ℝ) * s := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul_le : (#C_U : ℝ) * s ≤ s ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hC.le hs
    linarith

private lemma canonicalCopy_case_one {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {ϕ : (Fin k → Fin n) → ℕ}
    (hk1_lt : 1 < k)
    (hnot : ¬ (completeEquipartite k n).IsDeltaJBoundedOn (δ ⟨1, hk1_lt⟩)
      (Finset.univ.filter fun i : Fin k ↦ i.1 < 1) ϕ) :
    (completeEquipartite k n).HasCanonicalCopy (fun _ ↦ t) ϕ := by
  classical
  have hk1 : 1 ≤ k := by omega
  have ht1 : 1 ≤ t := Nat.le_of_succ_le h.two_le_t
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by norm_num) ht1) h.two_mul_le_n
  let H₀ := completeEquipartite k n
  let V₀ : Fin k → Finset (Fin n) := fun _ ↦ Finset.univ
  let i₀ : Fin k := ⟨0, by omega⟩
  let I₀ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < 1
  have hI₀_eq : I₀ = {i₀} := by
    ext j
    simp [I₀, i₀, Fin.ext_iff]
  have hi₀_mem : i₀ ∈ I₀ := by simp [hI₀_eq]
  have hI₀_sub : ∀ j : ↥I₀, j = ⟨i₀, hi₀_mem⟩ := fun j ↦ Subtype.ext (by
    have hmem : j.1 ∈ ({i₀} : Finset (Fin k)) := hI₀_eq ▸ j.2
    exact Finset.mem_singleton.mp hmem)
  let δ₁ := δ ⟨1, hk1_lt⟩
  have hδ₁_pos : 0 < δ₁ := h.delta_pos ⟨1, hk1_lt⟩
  obtain ⟨U_I₀, ℓ, _, hU_I₀_card, hU_I₀_ext⟩ :=
    H₀.exists_heavy_tuples_of_not_isDeltaJBoundedOn hnot
  let proj : (∀ j : ↥I₀, Fin n) → Fin n := fun S ↦ S ⟨i₀, hi₀_mem⟩
  let lift : Fin n → (∀ j : ↥I₀, Fin n) := fun u _ ↦ u
  have hproj_inj : Function.Injective proj := fun S₁ S₂ h ↦ by
    funext j
    rw [hI₀_sub j]
    exact h
  let U : Finset (Fin n) := U_I₀.image proj
  let ℓ' : Fin n → ℕ := fun u ↦ ℓ (lift u)
  have hU_card : #U = #U_I₀ := Finset.card_image_of_injective U_I₀ hproj_inj
  have hcard_tuple_I₀ : #(tupleSet V₀ I₀) = n := by
    rw [card_tupleSet, hI₀_eq, Finset.prod_singleton]
    simp [V₀]
  have hcard_tuple_I₀c : #(tupleSet V₀ I₀ᶜ) = n ^ (k - 1) := by
    rw [card_tupleSet]
    have hcomp : #I₀ᶜ = k - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hI₀_eq, Finset.card_singleton]
    simp [V₀, hcomp]
  have hU_gt : δ₁ * (n : ℝ) < (#U : ℝ) := by
    rw [hU_card]
    rw [hcard_tuple_I₀] at hU_I₀_card
    exact hU_I₀_card
  have hU_ext : ∀ u ∈ U,
      δ₁ * (n : ℝ) ^ (k - 1) < (H₀.colorExtensionCount I₀ (lift u) ϕ (ℓ' u) : ℝ) := by
    intro u hu
    obtain ⟨S, hSU, rfl⟩ := Finset.mem_image.mp hu
    have hS : lift (proj S) = S := by
      funext j
      rw [hI₀_sub j]
    have hext := hU_I₀_ext S hSU
    rw [hcard_tuple_I₀c, Nat.cast_pow] at hext
    simpa [ℓ', hS] using hext
  let s : ℝ := Real.sqrt (δ₁ * (n : ℝ))
  have hs_sq : s ^ 2 < (#U : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    exact hU_gt
  have hpig := pigeonhole_fiber_or_image (ℓ := ℓ') (Real.sqrt_nonneg _) hs_sq
  have build_star : ∀ (U_star : Finset (Fin n)) (J' : Finset (Fin k)),
      U_star ⊆ U → s ≤ (#U_star : ℝ) →
      ((J' = ∅ ∧ ∃ c₀, ∀ u ∈ U_star, ℓ' u = c₀) ∨
       (J' = {i₀} ∧ Set.InjOn ℓ' (U_star : Set (Fin n)))) →
      (completeEquipartite k n).HasJCanonicalCopy J' (fun _ ↦ t) ϕ := by
    intro U_star J' hUU hsU hkind
    let V_star : Fin k → Finset (Fin n) := fun i ↦ if i = i₀ then U_star else Finset.univ
    let E_star : Finset (Fin k → Fin n) :=
      (completePartite V_star).edges.filter fun e ↦ ϕ e = ℓ' (e i₀)
    let H_star : PartiteHypergraph k V_star :=
      (completePartite V_star).spanningSub E_star (Finset.filter_subset _ _)
    have hV_star0 : V_star i₀ = U_star := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    have hV_star_ne : ∀ {i : Fin k}, i ≠ i₀ → V_star i = Finset.univ := fun hi ↦
      ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    have hprod_V_star : ∏ i : Fin k, (#(V_star i) : ℝ) = (#U_star : ℝ) * (n : ℝ) ^ (k - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (#(V_star i) : ℝ)) (Finset.mem_univ i₀),
        hV_star0]
      congr 1
      have hconst : ∀ i ∈ Finset.univ.erase i₀, (#(V_star i) : ℝ) = (n : ℝ) := fun i hi ↦ by
        rw [hV_star_ne (Finset.mem_erase.mp hi).1]
        simp
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hδ₁_pos (Nat.cast_pos.mpr hn))
    have hU_star_pos : 0 < (#U_star : ℝ) := lt_of_lt_of_le hs_pos hsU
    have hprod_pos : 0 < ∏ i : Fin k, (#(V_star i) : ℝ) := by
      rw [hprod_V_star]
      exact mul_pos hU_star_pos (pow_pos (Nat.cast_pos.mpr hn) _)
    have hfib : ∀ u ∈ U_star,
        #(H_star.edges.filter fun e ↦ e i₀ = u) =
          H₀.colorExtensionCount I₀ (lift u) ϕ (ℓ' u) := by
      intro u hu
      rw [H₀.colorExtensionCount_eq_card_filter]
      congr 1
      ext e
      simp only [H_star, E_star, PartiteHypergraph.spanningSub_edges, Finset.mem_filter,
        mem_completePartite_edges_iff]
      constructor
      · rintro ⟨⟨_, hcol⟩, rfl⟩
        refine ⟨mem_completeEquipartite_edges e, ?_, hcol⟩
        funext j
        rw [edgeRestrict_apply, hI₀_sub j]
      · rintro ⟨_, hrest, hcol⟩
        have hei₀ : e i₀ = u := by
          have h1 := congrFun hrest ⟨i₀, hi₀_mem⟩
          simpa [edgeRestrict_apply, lift] using h1
        refine ⟨⟨fun i ↦ ?_, hei₀.symm ▸ hcol⟩, hei₀⟩
        by_cases hi : i = i₀
        · subst hi
          rw [hV_star0, hei₀]
          exact hu
        · rw [hV_star_ne hi]
          exact Finset.mem_univ _
    have hE_star_card :
        (#U_star : ℝ) * (δ₁ * (n : ℝ) ^ (k - 1)) ≤ (#H_star.edges : ℝ) := by
      have hpart : #H_star.edges = ∑ u ∈ U_star, #(H_star.edges.filter fun e ↦ e i₀ = u) := by
        refine Finset.card_eq_sum_card_fiberwise fun e he ↦ ?_
        have he' : e ∈ E_star := by rwa [PartiteHypergraph.spanningSub_edges] at he
        have he'' := (mem_completePartite_edges_iff.mp (Finset.mem_filter.mp he').1) i₀
        rwa [hV_star0] at he''
      have hpartR : (#H_star.edges : ℝ) =
          ∑ u ∈ U_star, (#(H_star.edges.filter fun e ↦ e i₀ = u) : ℝ) := by
        exact_mod_cast hpart
      rw [hpartR]
      calc (#U_star : ℝ) * (δ₁ * (n : ℝ) ^ (k - 1))
          = ∑ _u ∈ U_star, (δ₁ * (n : ℝ) ^ (k - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ U_star, (#(H_star.edges.filter fun e ↦ e i₀ = u) : ℝ) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            rw [hfib u hu]
            exact (hU_ext u (hUU hu)).le
    have hd_star : δ₁ ≤ H_star.density := by
      rw [PartiteHypergraph.density_def, le_div_iff₀ hprod_pos, hprod_V_star]
      linarith
    have hcopy : (H_star.copySet fun _ ↦ t).Nonempty := by
      refine H_star.copySet_nonempty_of_density_const hk1 ht1
        (h.prop21_cond_one hk1_lt hd_star (fun i hi0 ↦ ?_) (fun i hi1 ↦ ?_))
      · have hieq : i = i₀ := Fin.ext hi0
        subst hieq
        simpa [V_star, hV_star0, s] using hsU
      · have hine : i ≠ i₀ := fun heq ↦ by simp [i₀, heq] at hi1
        simp [V_star, hV_star_ne hine]
    have hcan : H_star.IsJCanonicalOn J' ϕ := by
      rw [PartiteHypergraph.isJCanonicalOn_iff]
      intro e₁ he₁ e₂ he₂
      rw [PartiteHypergraph.spanningSub_edges, Finset.mem_filter,
        mem_completePartite_edges_iff] at he₁ he₂
      have he₁_u : e₁ i₀ ∈ U_star := by simpa [hV_star0] using he₁.1 i₀
      have he₂_u : e₂ i₀ ∈ U_star := by simpa [hV_star0] using he₂.1 i₀
      rw [he₁.2, he₂.2]
      rcases hkind with ⟨rfl, c₀, hc₀⟩ | ⟨rfl, hinj⟩
      · simp [hc₀ _ he₁_u, hc₀ _ he₂_u]
      · simp only [Finset.mem_singleton, forall_eq]
        exact ⟨fun hcol ↦ hinj he₁_u he₂_u hcol, fun heq ↦ congrArg ℓ' heq⟩
    exact PartiteHypergraph.hasJCanonicalCopy_of_subhypergraph
      (fun _ ↦ Finset.subset_univ _)
      (fun e _ ↦ mem_completeEquipartite_edges e) hcan hcopy
  rcases hpig with ⟨c₀, _, hfib_ge⟩ | ⟨U_star, hUU, hU_star_ge, hinj⟩
  · exact (build_star (U.filter fun u ↦ ℓ' u = c₀) ∅ (Finset.filter_subset _ _) hfib_ge
      (Or.inl ⟨rfl, c₀, fun _ hu ↦ (Finset.mem_filter.mp hu).2⟩)).hasCanonicalCopy
  · exact (build_star U_star {i₀} hUU hU_star_ge
      (Or.inr ⟨rfl, hinj⟩)).hasCanonicalCopy

private lemma canonicalCopy_case_ge_two {k t n js : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {ϕ : (Fin k → Fin n) → ℕ}
    (hjs2 : 2 ≤ js) (hjs_lt : js < k)
    (hnot : ¬ (completeEquipartite k n).IsDeltaJBoundedOn (δ ⟨js, hjs_lt⟩)
      (Finset.univ.filter fun i : Fin k ↦ i.1 < js) ϕ)
    (hmin : ∀ j < js, ∀ hj : j < k,
      (completeEquipartite k n).IsDeltajBoundedOn (δ ⟨j, hj⟩) j ϕ) :
    (completeEquipartite k n).HasJCanonicalCopy
      (Finset.univ.filter fun i : Fin k ↦ i.1 < js) (fun _ ↦ t) ϕ := by
  classical
  have hk1 : 1 ≤ k := by omega
  have ht1 : 1 ≤ t := Nat.le_of_succ_le h.two_le_t
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by norm_num) ht1) h.two_mul_le_n
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let H₀ := completeEquipartite k n
  let V₀ : Fin k → Finset (Fin n) := fun _ ↦ Finset.univ
  let I₀ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < js
  let δjs := δ ⟨js, hjs_lt⟩
  let mjs := m js
  have hδjs_pos : 0 < δjs := h.delta_pos ⟨js, hjs_lt⟩
  have hδjs_le1 : δjs ≤ 1 := h.delta_le_one ⟨js, hjs_lt⟩
  have hm_le_n : mjs ≤ n := h.m_le_n hjs2 hjs_lt
  obtain ⟨hm_rain_lb, hδ_rain_lt⟩ := h.rainbow_density_cond hjs2 hjs_lt
  obtain ⟨U_I₀, ℓ, _, hU_I₀_card, hU_I₀_ext⟩ :=
    H₀.exists_heavy_tuples_of_not_isDeltaJBoundedOn hnot
  let ι : Fin js ↪ Fin k := Fin.castLEEmb hjs_lt.le
  let eI₀ : Fin js ≃ ↥I₀ :=
    { toFun := fun r ↦ ⟨ι r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
      invFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun r ↦ Fin.ext rfl
      right_inv := fun i ↦ Subtype.ext (Fin.ext rfl) }
  let toPartial : (Fin js → Fin n) → (∀ j : ↥I₀, Fin n) := fun S j ↦ S (eI₀.symm j)
  let ofPartial : (∀ j : ↥I₀, Fin n) → (Fin js → Fin n) := fun S r ↦ S (eI₀ r)
  have hofPartial_inj : Function.Injective ofPartial := fun S₁ S₂ heq ↦ by
    funext j
    simpa [ofPartial] using congrFun heq (eI₀.symm j)
  have hto_of : ∀ S, toPartial (ofPartial S) = S := fun S ↦ by
    funext j
    simp [toPartial, ofPartial]
  have hof_to : ∀ S, ofPartial (toPartial S) = S := fun S ↦ by
    funext r
    simp [toPartial, ofPartial]
  let eToPart : (Fin k → Fin n) → (Fin js → Fin n) := fun e r ↦ e (ι r)
  let VG : Fin js → Finset (Fin n) := fun _ ↦ Finset.univ
  let G : PartiteHypergraph js VG :=
    ⟨U_I₀.image ofPartial, fun _ _ _ ↦ Finset.mem_univ _⟩
  let ϕG : (Fin js → Fin n) → ℕ := fun S ↦ ℓ (toPartial S)
  have hI₀_card : #I₀ = js := by
    have heq : I₀ = (Finset.univ : Finset (Fin js)).map ι := by
      ext i
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, ι,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hcard_tuple_I₀ : #(tupleSet V₀ I₀) = n ^ js := by
    simp [card_tupleSet, V₀, hI₀_card]
  have hcard_tuple_I₀c : #(tupleSet V₀ I₀ᶜ) = n ^ (k - js) := by
    simp [card_tupleSet, V₀, Finset.card_compl, hI₀_card]
  have hG_dens : δjs ≤ G.density := by
    have hcard_G : #G.edges = #U_I₀ := Finset.card_image_of_injective U_I₀ hofPartial_inj
    have hprod_VG : ∏ r : Fin js, (#(VG r) : ℝ) = (n : ℝ) ^ js := by simp [VG]
    rw [PartiteHypergraph.density_def, hprod_VG, le_div_iff₀ (pow_pos hnR js), hcard_G]
    rw [hcard_tuple_I₀, Nat.cast_pow] at hU_I₀_card
    exact hU_I₀_card.le
  have hG_pos : 0 < G.density := lt_of_lt_of_le hδjs_pos hG_dens
  let δG : Fin js → ℝ := fun j ↦ δ ⟨j.1, lt_trans j.2 hjs_lt⟩ / δjs
  have hG_bdd : G.IsBoundedColoringOn δG ϕG := by
    rw [PartiteHypergraph.isBoundedColoringOn_iff]
    intro j
    rw [PartiteHypergraph.isDeltajBoundedOn_iff]
    intro J₀ hJ₀_card
    let J : Finset (Fin k) := J₀.map ι
    have hJ_card : #J = j.1 := by rw [Finset.card_map, hJ₀_card]
    have hJ_sub : J ⊆ I₀ := fun i hi ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
    have hH₀_bdd :=
      (PartiteHypergraph.isDeltajBoundedOn_iff.mp
        (hmin j.1 j.2 (lt_trans j.2 hjs_lt))) J hJ_card
    let eJ : ↥J₀ ≃ ↥J :=
      { toFun := fun r ↦ ⟨ι r.1, Finset.mem_map_of_mem ι r.2⟩
        invFun := fun i ↦
          ⟨⟨i.1.1, by
            obtain ⟨r, _, hr⟩ := Finset.mem_map.mp i.2
            exact hr ▸ r.2⟩, by
            obtain ⟨r, hr, hreq⟩ := Finset.mem_map.mp i.2
            have hval : i.1.1 = r.1 := by simpa [ι] using congrArg Fin.val hreq.symm
            exact (Fin.ext hval : (⟨i.1.1, _⟩ : Fin js) = r).symm ▸ hr⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    let liftT : (∀ r : ↥J₀, Fin n) → (∀ i : ↥J, Fin n) := fun T₀ i ↦ T₀ (eJ.symm i)
    have hliftT_inj : Function.Injective liftT := fun T₁ T₂ heq ↦ by
      funext r
      simpa [liftT] using congrFun heq (eJ r)
    let δj := δ ⟨j.1, lt_trans j.2 hjs_lt⟩
    let B_G := (tupleSet VG J₀).filter fun T₀ ↦
      ¬ ∀ c, (G.colorExtensionCount J₀ T₀ ϕG c : ℝ) ≤ δG j * (#(tupleSet VG J₀ᶜ) : ℝ)
    let B_H := (tupleSet V₀ J).filter fun T ↦
      ¬ ∀ c, (H₀.colorExtensionCount J T ϕ c : ℝ) ≤ δj * (#(tupleSet V₀ Jᶜ) : ℝ)
    have hmap_bad : ∀ T₀ ∈ B_G, liftT T₀ ∈ B_H := fun T₀ hT₀ ↦ by
      rw [Finset.mem_filter] at hT₀ ⊢
      refine ⟨mem_tupleSet_iff.mpr fun _ ↦ Finset.mem_univ _, ?_⟩
      obtain ⟨c, hc⟩ := not_forall.mp hT₀.2
      rw [not_le] at hc
      let F_G := G.edges.filter fun S ↦ edgeRestrict J₀ S = T₀ ∧ ϕG S = c
      let F_H := H₀.edges.filter fun e ↦ edgeRestrict J e = liftT T₀ ∧ ϕ e = c
      let extS : (Fin js → Fin n) → Finset (Fin k → Fin n) := fun S ↦
        H₀.edges.filter fun e ↦ edgeRestrict I₀ e = toPartial S ∧ ϕ e = c
      have hcard_FG : #F_G = G.colorExtensionCount J₀ T₀ ϕG c :=
        (G.colorExtensionCount_eq_card_filter J₀ T₀ ϕG c).symm
      have hcard_FH : #F_H = H₀.colorExtensionCount J (liftT T₀) ϕ c :=
        (H₀.colorExtensionCount_eq_card_filter J (liftT T₀) ϕ c).symm
      have hsub_FH : F_G.biUnion extS ⊆ F_H := by
        intro e he
        obtain ⟨S, hSF, heS⟩ := Finset.mem_biUnion.mp he
        rw [Finset.mem_filter] at hSF heS ⊢
        refine ⟨heS.1, ?_, heS.2.2⟩
        funext ⟨i, hi⟩
        have hiI₀ : i ∈ I₀ := hJ_sub hi
        have h1 := congrFun heS.2.1 ⟨i, hiI₀⟩
        rw [edgeRestrict_apply] at h1
        have h2 := congrFun hSF.2.1 (eJ.symm ⟨i, hi⟩)
        rw [edgeRestrict_apply] at h2
        have h3 : (liftT T₀) ⟨i, hi⟩ = T₀ (eJ.symm ⟨i, hi⟩) := rfl
        have heq_idx : eI₀.symm ⟨i, hiI₀⟩ = (eJ.symm ⟨i, hi⟩).1 := Fin.ext rfl
        rw [edgeRestrict_apply, h1, h3, ← h2]
        simp [toPartial, heq_idx]
      have hdisj : (F_G : Set (Fin js → Fin n)).PairwiseDisjoint extS := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he₁ he₂
        rw [Finset.mem_filter] at he₁ he₂
        have hto : toPartial S₁ = toPartial S₂ := he₁.2.1.symm.trans he₂.2.1
        exact hne (by rw [← hof_to S₁, ← hof_to S₂, hto])
      have hsum_le : ∑ S ∈ F_G, (#(extS S) : ℝ) ≤ (#F_H : ℝ) := by
        have hnat : ∑ S ∈ F_G, #(extS S) ≤ #F_H := by
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card hsub_FH
        exact_mod_cast hnat
      have hFG_ne : F_G.Nonempty := by
        rw [← Finset.card_pos, hcard_FG]
        have h0 : (0 : ℝ) ≤ δG j * (#(tupleSet VG J₀ᶜ) : ℝ) := by
          have := (h.delta_pos ⟨j.1, lt_trans j.2 hjs_lt⟩).le
          exact mul_nonneg (div_nonneg this hδjs_pos.le) (Nat.cast_nonneg _)
        exact_mod_cast (h0.trans_lt hc)
      have hext_gt : ∀ S ∈ F_G, δjs * (n : ℝ) ^ (k - js) < (#(extS S) : ℝ) := by
        intro S hS
        rw [Finset.mem_filter] at hS
        obtain ⟨S', hS'U, hS'_eq⟩ := Finset.mem_image.mp hS.1
        have hS'_to : toPartial S = S' := by rw [← hS'_eq, hto_of]
        have hℓS' : ℓ S' = c := by simpa [ϕG, hS'_to] using hS.2.2
        have hex := hU_I₀_ext S' hS'U
        rw [hcard_tuple_I₀c, Nat.cast_pow, H₀.colorExtensionCount_eq_card_filter] at hex
        simpa [extS, hS'_to, hℓS'] using hex
      have hmul_lt : (#F_G : ℝ) * (δjs * (n : ℝ) ^ (k - js)) < (#F_H : ℝ) := by
        calc (#F_G : ℝ) * (δjs * (n : ℝ) ^ (k - js))
            = ∑ _S ∈ F_G, (δjs * (n : ℝ) ^ (k - js)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ S ∈ F_G, (#(extS S) : ℝ) := Finset.sum_lt_sum_of_nonempty hFG_ne hext_gt
          _ ≤ (#F_H : ℝ) := hsum_le
      have hcard_VGc : (#(tupleSet VG J₀ᶜ) : ℝ) = (n : ℝ) ^ (js - j.1) := by
        simp [card_tupleSet, VG, Finset.card_compl, hJ₀_card]
      have hcard_V₀c : (#(tupleSet V₀ Jᶜ) : ℝ) = (n : ℝ) ^ (k - j.1) := by
        simp [card_tupleSet, V₀, Finset.card_compl, hJ_card]
      have hexp : (js - j.1) + (k - js) = k - j.1 := by omega
      have hpos_prod : 0 < δjs * (n : ℝ) ^ (k - js) := mul_pos hδjs_pos (pow_pos hnR _)
      have hfinal_lt : δj * (#(tupleSet V₀ Jᶜ) : ℝ) < (#F_H : ℝ) := by
        calc δj * (#(tupleSet V₀ Jᶜ) : ℝ)
            = (δG j * (n : ℝ) ^ (js - j.1)) * (δjs * (n : ℝ) ^ (k - js)) := by
              rw [hcard_V₀c]
              dsimp only [δG, δj]
              have hexp_pow :
                  (n : ℝ) ^ (k - j.1) = (n : ℝ) ^ (js - j.1) * (n : ℝ) ^ (k - js) := by
                rw [← pow_add, hexp]
              rw [hexp_pow]
              field_simp [hδjs_pos.ne']
          _ = (δG j * (#(tupleSet VG J₀ᶜ) : ℝ)) * (δjs * (n : ℝ) ^ (k - js)) := by
              rw [hcard_VGc]
          _ < (#F_G : ℝ) * (δjs * (n : ℝ) ^ (k - js)) := by
              rw [hcard_FG]
              exact mul_lt_mul_of_pos_right hc hpos_prod
          _ < (#F_H : ℝ) := hmul_lt
      have hlt_ext :
          ¬ (H₀.colorExtensionCount J (liftT T₀) ϕ c : ℝ) ≤ δj * (#(tupleSet V₀ Jᶜ) : ℝ) := by
        rw [← hcard_FH]
        exact not_le.mpr hfinal_lt
      exact not_forall.mpr ⟨c, hlt_ext⟩
    have hB_le : (#B_G : ℝ) ≤ (#B_H : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn liftT
        (fun T₀ hT₀ ↦ Finset.mem_coe.mpr (hmap_bad T₀ hT₀))
        (fun _ _ _ _ h ↦ hliftT_inj h)
    have hB_H_coe : (#B_H : ℝ) =
        ({T ∈ (tupleSet V₀ J : Set _) |
          ¬ ∀ c, (H₀.colorExtensionCount J T ϕ c : ℝ) ≤
            δj * (#(tupleSet V₀ Jᶜ) : ℝ)}.ncard : ℝ) := by
      have : ({T ∈ (tupleSet V₀ J : Set _) |
          ¬ ∀ c, (H₀.colorExtensionCount J T ϕ c : ℝ) ≤ δj * (#(tupleSet V₀ Jᶜ) : ℝ)} : Set _) =
          (B_H : Set _) := by
        ext
        simp [B_H]
      rw [this, Set.ncard_coe_finset]
    have hB_G_coe : (#B_G : ℝ) =
        ({T₀ ∈ (tupleSet VG J₀ : Set _) |
          ¬ ∀ c, (G.colorExtensionCount J₀ T₀ ϕG c : ℝ) ≤
            δG j * (#(tupleSet VG J₀ᶜ) : ℝ)}.ncard : ℝ) := by
      have : ({T₀ ∈ (tupleSet VG J₀ : Set _) |
          ¬ ∀ c, (G.colorExtensionCount J₀ T₀ ϕG c : ℝ) ≤
            δG j * (#(tupleSet VG J₀ᶜ) : ℝ)} : Set _) = (B_G : Set _) := by
        ext
        simp [B_G]
      rw [this, Set.ncard_coe_finset]
    have hV_J_eq : (#(tupleSet V₀ J) : ℝ) = (#(tupleSet VG J₀) : ℝ) := by
      simp [card_tupleSet, V₀, VG, hJ_card, hJ₀_card]
    have hδ_le_div : δj ≤ δG j := by
      dsimp only [δG, δj]
      exact le_div_self (h.delta_pos ⟨j.1, lt_trans j.2 hjs_lt⟩).le hδjs_pos hδjs_le1
    rw [PartiteHypergraph.isDeltaJBoundedOn_def, ← hB_G_coe]
    calc (#B_G : ℝ) ≤ (#B_H : ℝ) := hB_le
      _ ≤ δj * (#(tupleSet V₀ J) : ℝ) := by
          rw [hB_H_coe]
          exact (PartiteHypergraph.isDeltaJBoundedOn_def H₀ δj J ϕ).mp hH₀_bdd
      _ = δj * (#(tupleSet VG J₀) : ℝ) := by rw [hV_J_eq]
      _ ≤ δG j * (#(tupleSet VG J₀) : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_le_div (Nat.cast_nonneg _)
  have hm_lb' : (2 : ℝ) ^ (js + 3) / G.density ≤ (mjs : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) hδjs_pos hG_dens).trans hm_rain_lb
  have hm_ub' : ∀ r : Fin js, mjs ≤ #(VG r) := fun r ↦ by simpa [VG] using hm_le_n
  obtain ⟨U_G, _, hU_G_card, hG_star_dens, hG_star_rain⟩ :=
    G.exists_inducedSub_rainbow_density_ge_of_isBoundedColoringOn
      hjs2 hG_pos hm_lb' hm_ub' hG_bdd hδ_rain_lt
  let G_star := G.inducedSub U_G
  let V_star : Fin k → Finset (Fin n) :=
    fun i ↦ if hi : i.1 < js then U_G ⟨i.1, hi⟩ else Finset.univ
  let E_star : Finset (Fin k → Fin n) :=
    (completePartite V_star).edges.filter fun e ↦ eToPart e ∈ G_star.edges ∧ ϕ e = ϕG (eToPart e)
  let H_star : PartiteHypergraph k V_star :=
    (completePartite V_star).spanningSub E_star (Finset.filter_subset _ _)
  have hm_pos : (0 : ℝ) < (mjs : ℝ) :=
    lt_of_lt_of_le (div_pos (by positivity) hδjs_pos) hm_rain_lb
  have hprod_V_star : ∏ i : Fin k, (#(V_star i) : ℝ) =
      (mjs : ℝ) ^ js * (n : ℝ) ^ (k - js) := by
    rw [← Finset.prod_mul_prod_compl I₀]
    congr 1
    · have h1 : ∀ i ∈ I₀, (#(V_star i) : ℝ) = (mjs : ℝ) := fun i hi ↦ by
        have hilt : i.1 < js := (Finset.mem_filter.mp hi).2
        simp [V_star, hilt, hU_G_card ⟨i.1, hilt⟩]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, hI₀_card]
    · have h2 : ∀ i ∈ I₀ᶜ, (#(V_star i) : ℝ) = (n : ℝ) := fun i hi ↦ by
        have hge : ¬ i.1 < js := by
          simpa [I₀] using Finset.mem_compl.mp hi
        simp [V_star, hge]
      have hc : #I₀ᶜ = k - js := by rw [Finset.card_compl, Fintype.card_fin, hI₀_card]
      rw [Finset.prod_congr rfl h2, Finset.prod_const, hc]
  have hprod_pos : 0 < ∏ i : Fin k, (#(V_star i) : ℝ) := by
    rw [hprod_V_star]
    exact mul_pos (pow_pos hm_pos js) (pow_pos hnR _)
  have hG_star_edges : (δjs / 2) * (mjs : ℝ) ^ js ≤ (#G_star.edges : ℝ) := by
    have hprod_UG : ∏ r : Fin js, (#(U_G r) : ℝ) = (mjs : ℝ) ^ js := by
      have : ∀ r : Fin js, (#(U_G r) : ℝ) = (mjs : ℝ) := fun r ↦ by exact_mod_cast hU_G_card r
      simp [this]
    have hdG : δjs / 2 ≤ G_star.density :=
      (div_le_div_of_nonneg_right hG_dens (by norm_num)).trans hG_star_dens
    rw [PartiteHypergraph.density_def, hprod_UG, le_div_iff₀ (pow_pos hm_pos js)] at hdG
    exact hdG
  have hfib_eq : ∀ S ∈ G_star.edges,
      H_star.edges.filter (fun e ↦ eToPart e = S) =
        H₀.edges.filter fun e ↦ edgeRestrict I₀ e = toPartial S ∧ ϕ e = ℓ (toPartial S) := by
    intro S hS
    ext e
    simp only [H_star, E_star, PartiteHypergraph.spanningSub_edges, Finset.mem_filter,
      mem_completePartite_edges_iff]
    constructor
    · rintro ⟨⟨_, _, hcol⟩, rfl⟩
      refine ⟨mem_completeEquipartite_edges e, ?_, hcol⟩
      funext j
      have hilt : j.1.1 < js := (Finset.mem_filter.mp j.2).2
      have heq : eI₀.symm j = ⟨j.1.1, hilt⟩ := Fin.ext rfl
      have h1 := congrFun (rfl : eToPart e = eToPart e) ⟨j.1.1, hilt⟩
      simp [edgeRestrict_apply, toPartial, heq, eToPart, ι]
    · rintro ⟨_, hrest, hcol⟩
      have heTo : eToPart e = S := by
        funext r
        have hr_mem : ι r ∈ I₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (ι r).1 < js from r.2⟩
        have h1 := congrFun hrest ⟨ι r, hr_mem⟩
        have hr_eq : eI₀.symm ⟨ι r, hr_mem⟩ = r := Fin.ext rfl
        simpa [edgeRestrict_apply, eToPart, toPartial, hr_eq] using h1
      have hS_UG : ∀ r : Fin js, S r ∈ U_G r :=
        ((G.mem_inducedSub_edges_iff U_G).mp hS).2
      refine ⟨⟨fun i ↦ ?_, heTo.symm ▸ hS, by simpa [heTo, ϕG] using hcol⟩, heTo⟩
      dsimp only [V_star]
      split_ifs with hilt
      · have h1 := congrFun heTo ⟨i.1, hilt⟩
        have hie : ι ⟨i.1, hilt⟩ = i := Fin.ext rfl
        have he_eq : e i = S ⟨i.1, hilt⟩ := by simpa [eToPart, hie] using h1
        exact he_eq ▸ hS_UG ⟨i.1, hilt⟩
      · exact Finset.mem_univ _
  have hH_star_card :
      ((δjs / 2) * (mjs : ℝ) ^ js) * (δjs * (n : ℝ) ^ (k - js)) ≤ (#H_star.edges : ℝ) := by
    have hpart :
        #H_star.edges = ∑ S ∈ G_star.edges, #(H_star.edges.filter fun e ↦ eToPart e = S) := by
      refine Finset.card_eq_sum_card_fiberwise fun e he ↦ ?_
      have he' : e ∈ E_star := by rwa [PartiteHypergraph.spanningSub_edges] at he
      exact (Finset.mem_filter.mp he').2.1
    have hpartR : (#H_star.edges : ℝ) =
        ∑ S ∈ G_star.edges, (#(H_star.edges.filter fun e ↦ eToPart e = S) : ℝ) := by
      exact_mod_cast hpart
    have hterm : ∀ S ∈ G_star.edges,
        δjs * (n : ℝ) ^ (k - js) ≤ (#(H_star.edges.filter fun e ↦ eToPart e = S) : ℝ) := by
      intro S hS
      rw [hfib_eq S hS]
      have hSG : S ∈ G.edges := (G.inducedSub_edges_subset U_G) hS
      obtain ⟨S', hS'U, hS'_eq⟩ := Finset.mem_image.mp hSG
      have hS'_to : toPartial S = S' := by rw [← hS'_eq, hto_of]
      have hex := hU_I₀_ext S' hS'U
      rw [hcard_tuple_I₀c, Nat.cast_pow, H₀.colorExtensionCount_eq_card_filter] at hex
      simpa [hS'_to] using hex.le
    calc ((δjs / 2) * (mjs : ℝ) ^ js) * (δjs * (n : ℝ) ^ (k - js))
        ≤ (#G_star.edges : ℝ) * (δjs * (n : ℝ) ^ (k - js)) :=
          mul_le_mul_of_nonneg_right hG_star_edges (by positivity)
      _ = ∑ _S ∈ G_star.edges, (δjs * (n : ℝ) ^ (k - js)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ G_star.edges, (#(H_star.edges.filter fun e ↦ eToPart e = S) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (#H_star.edges : ℝ) := hpartR.symm
  have hd_star : δjs ^ 2 / 2 ≤ H_star.density := by
    rw [PartiteHypergraph.density_def, le_div_iff₀ hprod_pos, hprod_V_star]
    linarith
  have hcopy : (H_star.copySet fun _ ↦ t).Nonempty := by
    refine H_star.copySet_nonempty_of_density_const hk1 ht1
      (h.prop21_cond_ge_two hjs2 hjs_lt hd_star (fun i hilt ↦ ?_) (fun i hige ↦ ?_))
    · have hV : V_star i = U_G ⟨i.1, hilt⟩ := by
        dsimp only [V_star]
        simp [hilt]
      rw [hV, hU_G_card ⟨i.1, hilt⟩]
    · have hV : V_star i = Finset.univ := by
        dsimp only [V_star]
        simp [show ¬ i.1 < js by omega]
      rw [hV, Finset.card_univ, Fintype.card_fin]
  have hcan : H_star.IsJCanonicalOn I₀ ϕ := by
    rw [PartiteHypergraph.isJCanonicalOn_iff]
    intro e₁ he₁ e₂ he₂
    simp only [H_star, E_star, PartiteHypergraph.spanningSub_edges, Finset.mem_filter] at he₁ he₂
    rw [he₁.2.2, he₂.2.2]
    have hrain := (PartiteHypergraph.isRainbowOn_iff.mp hG_star_rain) he₁.2.1 he₂.2.1
    constructor
    · intro hcol i hi
      have hilt : i.1 < js := (Finset.mem_filter.mp hi).2
      have heq := congrFun (hrain hcol) ⟨i.1, hilt⟩
      have hie : ι ⟨i.1, hilt⟩ = i := Fin.ext rfl
      simpa [eToPart, hie] using heq
    · intro heq
      have hS : eToPart e₁ = eToPart e₂ := by
        funext r
        exact heq (ι r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      exact congrArg ϕG hS
  exact PartiteHypergraph.hasJCanonicalCopy_of_subhypergraph
    (fun _ ↦ Finset.subset_univ _)
    (fun e _ ↦ mem_completeEquipartite_edges e) hcan hcopy

/-- Master canonical-copy dichotomy: any valid parameter system `(k, t, n, δ, m)` forces
`IsPartiteErdosRado k n t`. -/
theorem isPartiteErdosRado_of_isValidParamSystem {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) : IsPartiteErdosRado k n t := by
  classical
  rw [isPartiteErdosRado_iff_ambient]
  intro ϕ
  let H₀ := completeEquipartite k n
  by_cases hbdd : H₀.IsBoundedColoringOn δ ϕ
  · have hk2 : 2 ≤ k := h.two_le_k
    have ht1 : 1 ≤ t := Nat.le_of_succ_le h.two_le_t
    have hV : ∀ i : Fin k, 2 * t ≤ #((fun _ : Fin k ↦ (Finset.univ : Finset (Fin n))) i) :=
      fun _ ↦ by simpa using h.two_mul_le_n
    have hbdd' :
        (completePartite fun _ : Fin k ↦ (Finset.univ : Finset (Fin n))).IsBoundedColoringOn
          δ ϕ := by
      simpa [← completeEquipartite_def] using hbdd
    have hrain := completePartite_hasRainbowCopy_of_isBoundedColoringOn hk2 ht1 hV hbdd'
      ((ineqBdd_iff _ _ _).mp h.ineqBdd)
    rw [← completeEquipartite_def] at hrain
    exact hrain.hasCanonicalCopy
  · have hex : ∃ j : ℕ, ∃ hj : j < k, ¬ H₀.IsDeltajBoundedOn (δ ⟨j, hj⟩) j ϕ := by
      rw [PartiteHypergraph.isBoundedColoringOn_iff] at hbdd
      push Not at hbdd
      obtain ⟨j, hj⟩ := hbdd
      exact ⟨j.1, j.2, hj⟩
    let js := Nat.find hex
    have hjs_spec := Nat.find_spec hex
    have hjs_lt : js < k := hjs_spec.1
    have hjs_not : ¬ H₀.IsDeltajBoundedOn (δ ⟨js, hjs_lt⟩) js ϕ := hjs_spec.2
    have hjs_min : ∀ j < js, ∀ hj : j < k, H₀.IsDeltajBoundedOn (δ ⟨j, hj⟩) j ϕ := by
      intro j hj hj_lt
      by_contra hbad
      exact Nat.find_min hex hj ⟨hj_lt, hbad⟩
    rw [PartiteHypergraph.isDeltajBoundedOn_iff] at hjs_not
    push Not at hjs_not
    obtain ⟨Js, hJs_card, hJs_not⟩ := hjs_not
    let I₀ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < js
    obtain ⟨σ, hσ_img⟩ := exists_perm_image_prefix k Js
    have hσ_img' : I₀.image σ = Js := by simpa [I₀, hJs_card] using hσ_img
    let ϕ' := permColoring σ ϕ
    have hI₀_not : ¬ H₀.IsDeltaJBoundedOn (δ ⟨js, hjs_lt⟩) I₀ ϕ' := by
      rw [isDeltaJBoundedOn_permColoring_iff, hσ_img']
      exact hJs_not
    have hmin' : ∀ j < js, ∀ hj : j < k, H₀.IsDeltajBoundedOn (δ ⟨j, hj⟩) j ϕ' :=
      fun j hj hj_lt ↦ (isDeltajBoundedOn_permColoring_iff σ _ j ϕ).mpr (hjs_min j hj hj_lt)
    have hcopy' : H₀.HasCanonicalCopy (fun _ ↦ t) ϕ' := by
      rcases Nat.eq_zero_or_pos js with hjs0 | hjs_pos
      · have hI₀_empty : I₀ = ∅ := by
          ext i
          simp [I₀, hjs0]
        have hfin : (⟨js, hjs_lt⟩ : Fin k) = ⟨0, Nat.zero_lt_of_lt h.two_le_k⟩ := Fin.ext hjs0
        have hnot0 : ¬ H₀.IsDeltaJBoundedOn (δ ⟨0, Nat.zero_lt_of_lt h.two_le_k⟩) ∅ ϕ' := by
          rw [← hfin, ← hI₀_empty]
          exact hI₀_not
        exact (canonicalCopy_case_zero h hnot0).hasCanonicalCopy
      · rcases Nat.eq_or_lt_of_le hjs_pos with hjs1 | hjs2
        · have h1_lt : 1 < k := by omega
          have hfin : (⟨1, h1_lt⟩ : Fin k) = ⟨js, hjs_lt⟩ := Fin.ext hjs1
          have hI₀_1 : (Finset.univ.filter fun i : Fin k ↦ i.1 < 1) = I₀ := by
            ext i
            simp [I₀, ← hjs1]
          have hnot1 : ¬ H₀.IsDeltaJBoundedOn (δ ⟨1, h1_lt⟩)
              (Finset.univ.filter fun i : Fin k ↦ i.1 < 1) ϕ' := by
            rw [hfin, hI₀_1]
            exact hI₀_not
          exact canonicalCopy_case_one h h1_lt hnot1
        · exact (canonicalCopy_case_ge_two h hjs2 hjs_lt hI₀_not hmin').hasCanonicalCopy
    rw [PartiteHypergraph.hasCanonicalCopy_iff] at hcopy'
    obtain ⟨J', hJ'⟩ := hcopy'
    exact (hasJCanonicalCopy_of_permColoring hJ').hasCanonicalCopy

/-! ### 3. Theorem 1.2, Sharp Graph Exponent `(3 + ε) t`, and Bridges -/

/-- For `k = 2` and every `t ≥ 2 ^ 24`, `erdosRadoPartite 2 t ≤ t ^ (4 * t)`. -/
theorem erdosRadoPartite_two_le_four_mul {t : ℕ} (ht : 2 ^ 24 ≤ t) :
    erdosRadoPartite 2 t ≤ t ^ (4 * t) :=
  erdosRadoPartite_le_iff.mpr (isPartiteErdosRado_of_isValidParamSystem (two_pow_four_mul ht))

/-- Bipartite bridge for `k = 2` and `t ≥ 2 ^ 24`: `Nat.bipartiteErdosRado t ≤ t ^ (4 * t)`. -/
theorem bipartiteErdosRado_le_four_mul {t : ℕ} (ht : 2 ^ 24 ≤ t) :
    Nat.bipartiteErdosRado t ≤ t ^ (4 * t) := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  rw [Nat.bipartiteErdosRado_eq_multipartiteErdosRado_two ht1,
    ← erdosRadoPartite_eq_multipartiteErdosRado (by norm_num) ht1]
  exact erdosRadoPartite_two_le_four_mul ht

/-- Sharp graph remark for `k = 2`: for every `ε > 0`, `erdosRadoPartite 2 t ≤ t ^ ((3 + ε) * t)`
for all sufficiently large `t`. -/
theorem erdosRadoPartite_two_le_rpow_add {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, (erdosRadoPartite 2 t : ℝ) ≤ (t : ℝ) ^ ((3 + ε) * (t : ℝ)) := by
  obtain ⟨T₀, hT₀, hvalid⟩ := exists_threshold_two_rpow (half_pos hε)
  refine ⟨max T₀ (Nat.ceil (2 / ε) + 2), fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := le_trans hT₀ htT₀
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht_ceil : Nat.ceil (2 / ε) ≤ t :=
    le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) ht)
  have ht_eps : 2 / ε ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ht_ceil)
  have hhalf_ge : 1 ≤ (ε / 2) * (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht_eps (half_pos hε).le
    have heq : (ε / 2) * (2 / ε) = 1 := by field_simp [hε.ne']
    linarith
  have hpow_half : (2 : ℝ) ≤ (t : ℝ) ^ ((ε / 2) * (t : ℝ)) := by
    have h1 : (t : ℝ) ^ (1 : ℝ) ≤ (t : ℝ) ^ ((ε / 2) * (t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hhalf_ge
    rw [Real.rpow_one] at h1
    exact htR.trans h1
  have hpow_base_ge : (1 : ℝ) ≤ (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hprod_eq :
      (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) * (t : ℝ) ^ ((ε / 2) * (t : ℝ)) =
        (t : ℝ) ^ ((3 + ε) * (t : ℝ)) := by
    rw [← Real.rpow_add htpos]
    ring_nf
  have hle_plus : (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) + 1 ≤ (t : ℝ) ^ ((3 + ε) * (t : ℝ)) := by
    calc (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) + 1
        ≤ (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) + (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) := by linarith
      _ = (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) * 2 := by ring
      _ ≤ (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) * (t : ℝ) ^ ((ε / 2) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_half (by positivity)
      _ = (t : ℝ) ^ ((3 + ε) * (t : ℝ)) := hprod_eq
  let n : ℕ := Nat.floor ((t : ℝ) ^ ((3 + ε) * (t : ℝ)))
  have hn_ub : (n : ℝ) ≤ (t : ℝ) ^ ((3 + ε) * (t : ℝ)) := Nat.floor_le (by positivity)
  have hn_lt : (t : ℝ) ^ ((3 + ε) * (t : ℝ)) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn_lb : (t : ℝ) ^ ((3 + ε / 2) * (t : ℝ)) ≤ (n : ℝ) := by linarith
  have hER : erdosRadoPartite 2 t ≤ n :=
    erdosRadoPartite_le_iff.mpr (isPartiteErdosRado_of_isValidParamSystem (hvalid t htT₀ n hn_lb))
  exact (Nat.cast_le.mpr hER).trans hn_ub

/-- Bipartite bridge for the sharp `(3 + ε) * t` remark. -/
theorem bipartiteErdosRado_le_rpow_add {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, (Nat.bipartiteErdosRado t : ℝ) ≤ (t : ℝ) ^ ((3 + ε) * (t : ℝ)) := by
  obtain ⟨T, hT⟩ := erdosRadoPartite_two_le_rpow_add hε
  refine ⟨max T 1, fun t ht ↦ ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  rw [Nat.bipartiteErdosRado_eq_multipartiteErdosRado_two ht1,
    ← erdosRadoPartite_eq_multipartiteErdosRado (by norm_num) ht1]
  exact hT t htT

/-- For `k = 3` and every `t ≥ 2 ^ 20`, `erdosRadoPartite 3 t ≤ t ^ (30 * t ^ 3)`. -/
theorem erdosRadoPartite_three_le {t : ℕ} (ht : 2 ^ 20 ≤ t) :
    erdosRadoPartite 3 t ≤ t ^ (30 * t ^ 3) := by
  simpa [threeN_apply] using erdosRadoPartite_le_iff.mpr
    (isPartiteErdosRado_of_isValidParamSystem (isValidParamSystem_three ht))

/-- Multipartite bridge for `k = 3` and `t ≥ 2 ^ 20`:
`Nat.multipartiteErdosRado 3 t ≤ t ^ (30 * t ^ 3)`. -/
theorem multipartiteErdosRado_three_le {t : ℕ} (ht : 2 ^ 20 ≤ t) :
    Nat.multipartiteErdosRado 3 t ≤ t ^ (30 * t ^ 3) := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  rw [← erdosRadoPartite_eq_multipartiteErdosRado (by norm_num) ht1]
  exact erdosRadoPartite_three_le ht

/-- Explicit bound for `k ≥ 4` and `t ≥ 2 ^ (2 * k + 1)`:
`erdosRadoPartite k t ≤ t ^ (t ^ (k ^ 2))`. -/
theorem erdosRadoPartite_le_of_two_pow {k t : ℕ} (hk : 4 ≤ k) (ht : 2 ^ (2 * k + 1) ≤ t) :
    erdosRadoPartite k t ≤ t ^ (t ^ (k ^ 2)) := by
  simpa [genN_apply] using erdosRadoPartite_le_iff.mpr
    (isPartiteErdosRado_of_isValidParamSystem (isValidParamSystem_general hk ht))

/-- Asymptotic bound for `k ≥ 4`: `erdosRadoPartite k t ≤ t ^ (t ^ (k ^ 2))` for all
sufficiently large `t`. -/
theorem erdosRadoPartite_le_of_four_le (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : ℕ, ∀ t ≥ T, erdosRadoPartite k t ≤ t ^ (t ^ (k ^ 2)) :=
  ⟨2 ^ (2 * k + 1), fun _ ht ↦ erdosRadoPartite_le_of_two_pow hk ht⟩

/-- Multipartite bridge for `k ≥ 4`: `Nat.multipartiteErdosRado k t ≤ t ^ (t ^ (k ^ 2))` for all
sufficiently large `t`. -/
theorem multipartiteErdosRado_le_of_four_le (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : ℕ, ∀ t ≥ T, Nat.multipartiteErdosRado k t ≤ t ^ (t ^ (k ^ 2)) := by
  refine ⟨2 ^ (2 * k + 1), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_trans (Nat.one_le_pow _ _ (by norm_num)) ht
  rw [← erdosRadoPartite_eq_multipartiteErdosRado (by omega) ht1]
  exact erdosRadoPartite_le_of_two_pow hk ht

/-- Main theorem combining the upper bounds on `erdosRadoPartite` for `k = 2`, `k = 3`, and
`k ≥ 4`. -/
theorem main_thm_1_2 :
    (∃ T₂ : ℕ, ∀ t ≥ T₂, erdosRadoPartite 2 t ≤ t ^ (4 * t)) ∧
    (∃ T₃ : ℕ, ∀ t ≥ T₃, erdosRadoPartite 3 t ≤ t ^ (30 * t ^ 3)) ∧
    (∀ k ≥ 4, ∃ T : ℕ, ∀ t ≥ T, erdosRadoPartite k t ≤ t ^ (t ^ (k ^ 2))) :=
  ⟨⟨2 ^ 24, fun _ ht ↦ erdosRadoPartite_two_le_four_mul ht⟩,
   ⟨2 ^ 20, fun _ ht ↦ erdosRadoPartite_three_le ht⟩,
   fun k hk ↦ erdosRadoPartite_le_of_four_le k hk⟩

/-- Main theorem restated in terms of `Nat.multipartiteErdosRado` for `k = 2`, `k = 3`, and
`k ≥ 4`. -/
theorem multipartiteErdosRado_main_thm_1_2 :
    (∃ T₂ : ℕ, ∀ t ≥ T₂, Nat.multipartiteErdosRado 2 t ≤ t ^ (4 * t)) ∧
    (∃ T₃ : ℕ, ∀ t ≥ T₃, Nat.multipartiteErdosRado 3 t ≤ t ^ (30 * t ^ 3)) ∧
    (∀ k ≥ 4, ∃ T : ℕ, ∀ t ≥ T, Nat.multipartiteErdosRado k t ≤ t ^ (t ^ (k ^ 2))) :=
  ⟨⟨2 ^ 24, fun t ht ↦ by
      have ht1 : 1 ≤ t := le_trans (by norm_num) ht
      rw [← erdosRadoPartite_eq_multipartiteErdosRado (by norm_num) ht1]
      exact erdosRadoPartite_two_le_four_mul ht⟩,
   ⟨2 ^ 20, fun _ ht ↦ multipartiteErdosRado_three_le ht⟩,
   fun k hk ↦ multipartiteErdosRado_le_of_four_le k hk⟩

/-! ### 4. Joint Non-Vacuity Checks -/

/-- Joint non-vacuity of the `k = 2` parameter system at `t = 2 ^ 24`. -/
theorem isValidParamSystem_two_nonvacuous :
    IsValidParamSystem 2 (2 ^ 24) ((2 ^ 24) ^ (4 * 2 ^ 24)) (twoDelta (2 ^ 24)) (fun _ ↦ 0) :=
  two_pow_four_mul le_rfl

/-- Joint non-vacuity of the `k = 3` parameter system at `t = 2 ^ 20`. -/
theorem isValidParamSystem_three_nonvacuous :
    IsValidParamSystem 3 (2 ^ 20) (threeN (2 ^ 20)) (threeDelta (2 ^ 20))
      (fun _ ↦ threeM2 (2 ^ 20)) :=
  isValidParamSystem_three le_rfl

/-- Joint non-vacuity of the general `k = 4` parameter system at `t = 2 ^ 9`. -/
theorem isValidParamSystem_general_nonvacuous :
    IsValidParamSystem 4 (2 ^ 9) (genN 4 (2 ^ 9)) (genDelta 4 (2 ^ 9)) (genM 4 (2 ^ 9)) :=
  isValidParamSystem_general (le_refl 4) le_rfl

private lemma card_filter_lt_fin (a b : ℕ) (h : a ≤ b) :
    #(Finset.univ.filter fun x : Fin b ↦ x.1 < a) = a := by
  have heq : (Finset.univ.filter fun x : Fin b ↦ x.1 < a) =
      (Finset.univ : Finset (Fin a)).map (Fin.castLEEmb h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_fiber_half_le_two {n : ℕ} (a : ℕ) (h : n ≤ 2 * a) (c : ℕ)
    (S : Finset (Fin 2 → Fin n))
    (hS : ∀ e ∈ S, (e 0).1 * a + (e 1).1 / 2 = c) : #S ≤ 2 := by
  have hle : #S ≤ #(Finset.univ : Finset (Fin 2)) := by
    refine Finset.card_le_card_of_injOn (fun e ↦ ⟨(e 1).1 % 2, Nat.mod_lt _ (by norm_num)⟩)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro e₁ he₁ e₂ he₂ hmod
    have h1 := hS e₁ (Finset.mem_coe.mp he₁)
    have h2 := hS e₂ (Finset.mem_coe.mp he₂)
    have hm : (e₁ 1).1 % 2 = (e₂ 1).1 % 2 := congrArg Fin.val hmod
    have he1_lt : (e₁ 1).1 < 2 * a := lt_of_lt_of_le (e₁ 1).2 h
    have he2_lt : (e₂ 1).1 < 2 * a := lt_of_lt_of_le (e₂ 1).2 h
    have ha1 : (e₁ 1).1 / 2 < a := Nat.div_lt_of_lt_mul he1_lt
    have ha2 : (e₂ 1).1 / 2 < a := Nat.div_lt_of_lt_mul he2_lt
    have h0 : (e₁ 0).1 = (e₂ 0).1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : (e₁ 0).1 + 1 ≤ (e₂ 0).1 := hlt
        have hstep : (e₁ 0).1 * a + a ≤ (e₂ 0).1 * a := calc
          (e₁ 0).1 * a + a = ((e₁ 0).1 + 1) * a := by ring
          _ ≤ (e₂ 0).1 * a := Nat.mul_le_mul_right a hle1
        omega
      · have hle2 : (e₂ 0).1 + 1 ≤ (e₁ 0).1 := hgt
        have hstep : (e₂ 0).1 * a + a ≤ (e₁ 0).1 * a := calc
          (e₂ 0).1 * a + a = ((e₂ 0).1 + 1) * a := by ring
          _ ≤ (e₁ 0).1 * a := Nat.mul_le_mul_right a hle2
        omega
    have hdiv : (e₁ 1).1 / 2 = (e₂ 1).1 / 2 := by
      rw [h0] at h1
      omega
    have h1v : (e₁ 1).1 = (e₂ 1).1 := by omega
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1v
  simpa using hle

private lemma prop21_nonvacuous_aux {N M : ℕ} (hN : N = 128) (hM : M = 126) :
    ∃ (V : Fin 2 → Finset (Fin N)) (H : PartiteHypergraph 2 V),
      H.edges ≠ (completePartite V).edges ∧ H.density = 63 / 64 ∧
        (∀ i : Fin 2,
          (H.density / (4 : ℝ) ^ (2 - 1)) ^ (2 ^ i.1) * (#(V i) : ℝ) ≥ 2 * (2 : ℝ)) ∧
        (H.copySet fun _ ↦ 2).Nonempty := by
  let V : Fin 2 → Finset (Fin N) := fun _ ↦ Finset.univ
  let A₀ : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ x.1 < M
  have hA₀_card : #A₀ = M := card_filter_lt_fin M N (by omega)
  let W : Fin 2 → Finset (Fin N) := fun i ↦ if i = 0 then A₀ else Finset.univ
  let H : PartiteHypergraph 2 V :=
    ⟨(completePartite W).edges, fun _ _ _ ↦ Finset.mem_univ _⟩
  have hW0 : W 0 = A₀ := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hW1 : W 1 = Finset.univ := ite_eq_right_iff.mpr fun h ↦ by cases h
  have hne : H.edges ≠ (completePartite V).edges := by
    intro heq
    let e0 : Fin 2 → Fin N := fun _ ↦ ⟨M, by omega⟩
    have hmem : e0 ∈ (completePartite W).edges := by
      change e0 ∈ H.edges
      rw [heq]
      exact mem_completePartite_edges_iff.mpr fun _ ↦ Finset.mem_univ _
    have h0 : e0 0 ∈ W 0 := (mem_completePartite_edges_iff (V := W)).mp hmem 0
    rw [hW0] at h0
    have hlt : M < M := (Finset.mem_filter.mp h0).2
    omega
  have hcard_H : #H.edges = 16128 := by
    change #(completePartite W).edges = 16128
    rw [card_edges_completePartite, Fin.prod_univ_two, hW0, hW1, hA₀_card,
      Finset.card_univ, Fintype.card_fin, hM, hN]
    norm_num
  have hdens : H.density = 63 / 64 := by
    rw [PartiteHypergraph.density_def, hcard_H]
    simp only [V, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two, hN]
    norm_num
  have hcond : ∀ i : Fin 2,
      (H.density / (4 : ℝ) ^ (2 - 1)) ^ (2 ^ i.1) * (#(V i) : ℝ) ≥ 2 * (2 : ℝ) := by
    intro i
    rw [hdens]
    simp only [V, Finset.card_univ, Fintype.card_fin, hN]
    fin_cases i
    · norm_num
    · norm_num
  exact ⟨V, H, hne, hdens, hcond,
    H.copySet_nonempty_of_density_const (by norm_num) (by norm_num) hcond⟩

/-- Joint non-vacuity of the unbalanced extremal lemma on a proper non-complete `2`-partite
hypergraph of exact density `63 / 64` on `Fin 2 → Fin 128`. -/
theorem prop21_nonvacuous :
    ∃ (V : Fin 2 → Finset (Fin 128)) (H : PartiteHypergraph 2 V),
      H.edges ≠ (completePartite V).edges ∧ H.density = 63 / 64 ∧
        (∀ i : Fin 2,
          (H.density / (4 : ℝ) ^ (2 - 1)) ^ (2 ^ i.1) * (#(V i) : ℝ) ≥ 2 * (2 : ℝ)) ∧
        (H.copySet fun _ ↦ 2).Nonempty :=
  prop21_nonvacuous_aux rfl rfl

private lemma prop23_nonvacuous_aux {N A : ℕ} (hN : N = 512) (hA : A = 256) :
    ∃ (V : Fin 2 → Finset (Fin N)) (δ : Fin 2 → ℝ) (ϕ : (Fin 2 → Fin N) → ℕ),
      ¬ Function.Injective ϕ ∧
      (∀ i : Fin 2, 2 * 2 ≤ #(V i)) ∧
      (completePartite V).IsBoundedColoringOn δ ϕ ∧
      (∀ j : Fin 2, δ j ≤ 1 / ((2 : ℝ) ^ (3 * 2 - j.1) * (2 : ℝ) ^ (2 * 2 - j.1 - 1))) ∧
      (completePartite V).HasRainbowCopy (fun _ ↦ 2) ϕ := by
  let V : Fin 2 → Finset (Fin N) := fun _ ↦ Finset.univ
  let δ : Fin 2 → ℝ := ![1 / 512, 1 / 128]
  let ϕ : (Fin 2 → Fin N) → ℕ := fun e ↦ (e 0).1 * A + (e 1).1 / 2
  have hnot_inj : ¬ Function.Injective ϕ := by
    intro hinj
    let e0 : Fin 2 → Fin N := fun _ ↦ ⟨0, by omega⟩
    let e1 : Fin 2 → Fin N := fun i ↦ if i = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have h01 : ϕ e0 = ϕ e1 := by
      dsimp only [ϕ, e0, e1]
      simp
    have heq := congrArg Fin.val (congrFun (hinj h01) 1)
    dsimp only [e0, e1] at heq
    simp at heq
  have hδ_nonneg : ∀ j : Fin 2, 0 ≤ δ j := fun j ↦ by
    fin_cases j
    · norm_num [δ]
    · norm_num [δ]
  have hbdd : (completePartite V).IsBoundedColoringOn δ ϕ := by
    rw [PartiteHypergraph.isBoundedColoringOn_iff]
    intro j
    rw [PartiteHypergraph.isDeltajBoundedOn_iff]
    intro J hJ
    have hcount_le : ∀ S c, (completePartite V).colorExtensionCount J S ϕ c ≤ 2 := fun S c ↦ by
      rw [PartiteHypergraph.colorExtensionCount_eq_card_filter]
      exact card_fiber_half_le_two A (by omega) c _ fun _ he ↦
        (Finset.mem_filter.mp he).2.2
    have hbad_empty : {S ∈ (tupleSet V J : Set _) |
        ¬ ∀ c, ((completePartite V).colorExtensionCount J S ϕ c : ℝ) ≤
          δ j * (#(tupleSet V Jᶜ) : ℝ)} = ∅ := by
      ext S
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ c
      have hc2 : ((completePartite V).colorExtensionCount J S ϕ c : ℝ) ≤ 2 :=
        by exact_mod_cast hcount_le S c
      have hrhs : (2 : ℝ) ≤ δ j * (#(tupleSet V Jᶜ) : ℝ) := by
        have hcomp : #Jᶜ = 2 - j.1 := by rw [Finset.card_compl, Fintype.card_fin, hJ]
        have hcardJc : (#(tupleSet V Jᶜ) : ℝ) = (512 : ℝ) ^ (2 - j.1) := by
          simp only [card_tupleSet, V, Finset.card_univ, Fintype.card_fin, Finset.prod_const,
            hcomp, hN, Nat.cast_pow]
          norm_num
        rw [hcardJc]
        fin_cases j
        · norm_num [δ]
        · norm_num [δ]
      exact hc2.trans hrhs
    rw [PartiteHypergraph.isDeltaJBoundedOn_def, hbad_empty, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (hδ_nonneg j) (Nat.cast_nonneg _)
  have hδ : ∀ j : Fin 2, δ j ≤ 1 / ((2 : ℝ) ^ (3 * 2 - j.1) * (2 : ℝ) ^ (2 * 2 - j.1 - 1)) := by
    intro j
    fin_cases j
    · norm_num [δ]
    · norm_num [δ]
  have hV : ∀ i : Fin 2, 2 * 2 ≤ #(V i) := fun _ ↦ by
    simp only [V, Finset.card_univ, Fintype.card_fin, hN]
    norm_num
  exact ⟨V, δ, ϕ, hnot_inj, hV, hbdd, hδ,
    completePartite_hasRainbowCopy_of_isBoundedColoringOn (le_refl 2) (by norm_num) hV hbdd hδ⟩

/-- Joint non-vacuity of bounded-colouring rainbow extraction on a non-injective `2`-to-`1`
colouring of `completePartite` on `Fin 2 → Fin 512`. -/
theorem prop23_nonvacuous :
    ∃ (V : Fin 2 → Finset (Fin 512)) (δ : Fin 2 → ℝ) (ϕ : (Fin 2 → Fin 512) → ℕ),
      ¬ Function.Injective ϕ ∧
      (∀ i : Fin 2, 2 * 2 ≤ #(V i)) ∧
      (completePartite V).IsBoundedColoringOn δ ϕ ∧
      (∀ j : Fin 2, δ j ≤ 1 / ((2 : ℝ) ^ (3 * 2 - j.1) * (2 : ℝ) ^ (2 * 2 - j.1 - 1))) ∧
      (completePartite V).HasRainbowCopy (fun _ ↦ 2) ϕ :=
  prop23_nonvacuous_aux rfl rfl

private lemma prop24_nonvacuous_aux {N A : ℕ} (hN : N = 2 ^ 23) (hA : A = 2 ^ 22) :
    ∃ (V : Fin 2 → Finset (Fin N)) (H : PartiteHypergraph 2 V)
      (δ : Fin 2 → ℝ) (ϕ : (Fin 2 → Fin N) → ℕ),
      H.edges ≠ (completePartite V).edges ∧
      H.density = 1 / 2 ∧
      0 < H.density ∧
      (2 : ℝ) ^ (2 + 3) / H.density ≤ (64 : ℝ) ∧
      (∀ i : Fin 2, 64 ≤ #(V i)) ∧
      H.IsBoundedColoringOn δ ϕ ∧
      (∀ j : Fin 2, δ j < 1 / ((2 : ℝ) ^ (2 + 1) * (64 : ℝ) ^ (2 * 2 - j.1))) ∧
      ∃ U : Fin 2 → Finset (Fin N),
        (∀ i : Fin 2, U i ⊆ V i) ∧ (∀ i : Fin 2, #(U i) = 64) ∧
          H.density / 2 ≤ (H.inducedSub U).density ∧ (H.inducedSub U).IsRainbowOn ϕ := by
  have hAN : A < N := by omega
  have hN2A : N ≤ 2 * A := by omega
  let V : Fin 2 → Finset (Fin N) := fun _ ↦ Finset.univ
  let A₀ : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ x.1 < A
  have hA₀_card : #A₀ = A := card_filter_lt_fin A N hAN.le
  let W : Fin 2 → Finset (Fin N) := fun i ↦ if i = 0 then A₀ else Finset.univ
  let H : PartiteHypergraph 2 V :=
    ⟨(completePartite W).edges, fun _ _ _ ↦ Finset.mem_univ _⟩
  have hW0 : W 0 = A₀ := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hW1 : W 1 = Finset.univ := ite_eq_right_iff.mpr fun h ↦ by cases h
  let δ : Fin 2 → ℝ := ![1 / (2 : ℝ) ^ 28, 1 / (2 : ℝ) ^ 22]
  let ϕ : (Fin 2 → Fin N) → ℕ := fun e ↦ (e 0).1 * A + (e 1).1 / 2
  have hne : H.edges ≠ (completePartite V).edges := by
    intro heq
    let ebad : Fin 2 → Fin N := fun _ ↦ ⟨A, hAN⟩
    have hmem : ebad ∈ (completePartite W).edges := by
      change ebad ∈ H.edges
      rw [heq]
      exact mem_completePartite_edges_iff.mpr fun _ ↦ Finset.mem_univ _
    have h0 : ebad 0 ∈ W 0 := (mem_completePartite_edges_iff (V := W)).mp hmem 0
    rw [hW0] at h0
    have : A < A := (Finset.mem_filter.mp h0).2
    omega
  have hcard_H : #H.edges = 2 ^ 22 * 2 ^ 23 := by
    change #(completePartite W).edges = 2 ^ 22 * 2 ^ 23
    rw [card_edges_completePartite, Fin.prod_univ_two, hW0, hW1, hA₀_card,
      Finset.card_univ, Fintype.card_fin, hA, hN]
  have hdens : H.density = 1 / 2 := by
    rw [PartiteHypergraph.density_def, hcard_H]
    simp only [V, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two, hN]
    norm_num
  have hδ_nonneg : ∀ j : Fin 2, 0 ≤ δ j := fun j ↦ by
    fin_cases j
    · norm_num [δ]
    · norm_num [δ]
  have hbdd : H.IsBoundedColoringOn δ ϕ := by
    rw [PartiteHypergraph.isBoundedColoringOn_iff]
    intro j
    rw [PartiteHypergraph.isDeltajBoundedOn_iff]
    intro J hJ
    have hcount_le : ∀ S c, H.colorExtensionCount J S ϕ c ≤ 2 := fun S c ↦ by
      rw [H.colorExtensionCount_eq_card_filter]
      exact card_fiber_half_le_two A hN2A c
        (H.edges.filter fun e ↦ edgeRestrict J e = S ∧ ϕ e = c)
        fun e he ↦ (Finset.mem_filter.mp he).2.2
    have hbad_empty : {S ∈ (tupleSet V J : Set _) |
        ¬ ∀ c, (H.colorExtensionCount J S ϕ c : ℝ) ≤ δ j * (#(tupleSet V Jᶜ) : ℝ)} = ∅ := by
      ext S
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ c
      have hc2 : (H.colorExtensionCount J S ϕ c : ℝ) ≤ 2 := by exact_mod_cast hcount_le S c
      have hrhs : (2 : ℝ) ≤ δ j * (#(tupleSet V Jᶜ) : ℝ) := by
        have hcomp : #Jᶜ = 2 - j.1 := by rw [Finset.card_compl, Fintype.card_fin, hJ]
        have hcardJc : (#(tupleSet V Jᶜ) : ℝ) = ((2 ^ 23 : ℕ) : ℝ) ^ (2 - j.1) := by
          simp only [card_tupleSet, V, Finset.card_univ, Fintype.card_fin, Finset.prod_const,
            hcomp, hN, Nat.cast_pow]
        rw [hcardJc]
        fin_cases j
        · norm_num [δ]
        · norm_num [δ]
      exact hc2.trans hrhs
    rw [PartiteHypergraph.isDeltaJBoundedOn_def, hbad_empty, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (hδ_nonneg j) (Nat.cast_nonneg _)
  have hδ : ∀ j : Fin 2, δ j < 1 / ((2 : ℝ) ^ (2 + 1) * (64 : ℝ) ^ (2 * 2 - j.1)) := by
    intro j
    fin_cases j
    · norm_num [δ]
    · norm_num [δ]
  have hd_pos : 0 < H.density := by
    rw [hdens]
    norm_num
  have hm_lb : (2 : ℝ) ^ (2 + 3) / H.density ≤ (64 : ℝ) := by
    rw [hdens]
    norm_num
  have hm_ub : ∀ i : Fin 2, 64 ≤ #(V i) := fun _ ↦ by
    simp only [V, Finset.card_univ, Fintype.card_fin, hN]
    norm_num
  exact ⟨V, H, δ, ϕ, hne, hdens, hd_pos, hm_lb, hm_ub, hbdd, hδ,
    H.exists_inducedSub_rainbow_density_ge_of_isBoundedColoringOn
      (le_refl 2) hd_pos hm_lb hm_ub hbdd hδ⟩

/-- Joint non-vacuity of dense rainbow extraction on a proper non-complete `2`-partite
hypergraph of exact density `1 / 2` and a non-injective `2`-to-`1` colouring. -/
theorem prop24_nonvacuous :
    ∃ (V : Fin 2 → Finset (Fin (2 ^ 23))) (H : PartiteHypergraph 2 V)
      (δ : Fin 2 → ℝ) (ϕ : (Fin 2 → Fin (2 ^ 23)) → ℕ),
      H.edges ≠ (completePartite V).edges ∧
      H.density = 1 / 2 ∧
      0 < H.density ∧
      (2 : ℝ) ^ (2 + 3) / H.density ≤ (64 : ℝ) ∧
      (∀ i : Fin 2, 64 ≤ #(V i)) ∧
      H.IsBoundedColoringOn δ ϕ ∧
      (∀ j : Fin 2, δ j < 1 / ((2 : ℝ) ^ (2 + 1) * (64 : ℝ) ^ (2 * 2 - j.1))) ∧
      ∃ U : Fin 2 → Finset (Fin (2 ^ 23)),
        (∀ i : Fin 2, U i ⊆ V i) ∧ (∀ i : Fin 2, #(U i) = 64) ∧
          H.density / 2 ≤ (H.inducedSub U).density ∧ (H.inducedSub U).IsRainbowOn ϕ :=
  prop24_nonvacuous_aux rfl rfl

end Papers.arxiv_2411_16218
