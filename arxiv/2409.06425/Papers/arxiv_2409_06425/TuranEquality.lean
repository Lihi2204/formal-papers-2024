module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, Oleg Verbitsky, Maksim
   Zhukovskii, "New Bounds for the Optimal Density of Covering Single-Insertion Codes via the
   Turán Density", arXiv:2409.06425 (v3), https://arxiv.org/abs/2409.06425, DOI:
   https://doi.org/10.1109/tit.2025.3557393. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem
public import Papers.arxiv_2409_06425.Defs

import PaperLib.Combinatorics.Hypergraph.TuranSystem.StrictLower
import Papers.arxiv_2409_06425.AnalyticLimit
import Papers.arxiv_2409_06425.LowerBound
import Papers.arxiv_2409_06425.TuranBridge

/-!
# Equality of Covering Insertion Code Density and Turán System Density (`s(k, r) = t(k, r)`)

This module formalizes the Appendix,
the exact `r = 2` completion of Section 5, and the quantitative lower-bound consequences from Oleg
Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii, *New bounds for the optimal density of covering
single-insertion codes via the Turán density*
(`arXiv:2409.06425v3`, `cover-arxiv-3.tex`):

1. **Order-based hypergraph extraction**:
   `orderTuranHypergraph`, `orderTuranHypergraph_def`, `mem_edges_orderTuranHypergraph_iff`, and
   `isTuranSystem_orderTuranHypergraph`, showing that for every strict linear order `ord` on
   `Fin n` and every covering `(k - r)`-insertion code `C ⊆ (Fin n)^r`, the family `G_≺` of
   `r`-element subsets occurring in `C` in `ord`-increasing order forms a Turán `(n, k, r)`-system.
2. **Expectation over random linear orders**:
   `sum_card_edges_orderTuranHypergraph_le`, `mean_card_edges_orderTuranHypergraph_le`,
   `exists_linearOrder_card_edges_orderTuranHypergraph_le`, and
   `factorial_mul_turanSystemNumber_le_minCoveringCard`, bounding the average size of `G_≺` over
   all `n!` strict linear orders by `|C| / r!` and deducing `r! * T(n, k, r) ≤ S(n, k, r)`.
3. **Asymptotic density equality**:
   `turanSystemDensity_le_coveringDensity` and `coveringDensity_eq_turanSystemDensity`, proving
   `s(k, r) = t(k, r)` for all `0 < r < k`.
4. **Analytic symmetry, exact `r = 2` value, and single-insertion lower bounds**:
   `analyticCoveringDensity_unitInterval_eq_symmAnalyticCoveringDensity`
   (`s([0, 1], k, r) = s^\star([0, 1], k, r)`), `analyticCoveringDensity_three_two`
   (`s([0, 1], 3, 2) = 1 / 2`), `coveringDensity_three_two` (`s(3, 2) = 1 / 2`), the Section 6
   comparison inequality `turanSystemDensity_le_coveringDensity_add_sqrt` and
   its inversion `coveringDensity_succ_ge_inv_add_sq_div`, the
   strengthened odd-`r` bounds `odd_coveringDensity_lower_quad`, `inv_add_odd_le_coveringDensity`,
   `inv_add_inv_sq_sub_le_coveringDensity_odd`, `coveringDensity_four_three_ge`
   (`0.3333429 ≤ s(4, 3)`), `coveringDensity_four_three_ge_356` (`0.356 ≤ s(4, 3)`), the strict
   general bound `inv_lt_coveringDensity_succ` (`1 / r < s(r + 1, r)` for all `r ≥ 3`), and its
   finite-alphabet additive margin `exists_pos_inv_add_le_minCoveringCard_div_pow`.

## Main declarations

- `Papers.arxiv_2409_06425.orderTuranHypergraph`
- `Papers.arxiv_2409_06425.mem_edges_orderTuranHypergraph_iff`
- `Papers.arxiv_2409_06425.isTuranSystem_orderTuranHypergraph`
- `Papers.arxiv_2409_06425.sum_card_edges_orderTuranHypergraph_le`
- `Papers.arxiv_2409_06425.mean_card_edges_orderTuranHypergraph_le`
- `Papers.arxiv_2409_06425.exists_linearOrder_card_edges_orderTuranHypergraph_le`
- `Papers.arxiv_2409_06425.factorial_mul_turanSystemNumber_le_minCoveringCard`
- `Papers.arxiv_2409_06425.turanSystemDensity_le_coveringDensity`
- `Papers.arxiv_2409_06425.coveringDensity_eq_turanSystemDensity`
- `Papers.arxiv_2409_06425.analyticCoveringDensity_unitInterval_eq_symmAnalyticCoveringDensity`
- `Papers.arxiv_2409_06425.analyticCoveringDensity_three_two`
- `Papers.arxiv_2409_06425.coveringDensity_three_two`
- `Papers.arxiv_2409_06425.turanSystemDensity_le_coveringDensity_add_sqrt`
- `Papers.arxiv_2409_06425.coveringDensity_succ_ge_inv_add_sq_div`
- `Papers.arxiv_2409_06425.exists_tendsto_one_inv_add_mul_sq_le_coveringDensity`
- `Papers.arxiv_2409_06425.odd_coveringDensity_lower_quad`
- `Papers.arxiv_2409_06425.inv_add_odd_le_coveringDensity`
- `Papers.arxiv_2409_06425.inv_add_inv_sq_sub_le_coveringDensity_odd`
- `Papers.arxiv_2409_06425.inv_add_inv_four_pow_six_mul_factorial_sq_le_coveringDensity_odd`
- `Papers.arxiv_2409_06425.coveringDensity_four_three_ge`
- `Papers.arxiv_2409_06425.coveringDensity_four_three_ge_356`
- `Papers.arxiv_2409_06425.inv_lt_coveringDensity_succ`
- `Papers.arxiv_2409_06425.inv_lt_coveringDensity_succ_and_le`
- `Papers.arxiv_2409_06425.exists_pos_inv_add_le_minCoveringCard_div_pow`
- `Papers.arxiv_2409_06425.not_inv_lt_coveringDensity_one_two`

## Source correspondence

- `\label{thm:intro}` strict lower bound and combined double inequality (Section 1, lines 208–218):
  `inv_lt_coveringDensity_succ`, `inv_lt_coveringDensity_succ_and_le`,
  `exists_pos_inv_add_le_minCoveringCard_div_pow`, `not_inv_lt_coveringDensity_one_two`.
- Section 5 `r = 2` exact values (lines 604–623): `analyticCoveringDensity_three_two`,
  `coveringDensity_three_two`.
- `\label{thm:tr-sr}`, `\label{cor:s43}` (Section 6,
  lines 677–896): `turanSystemDensity_le_coveringDensity_add_sqrt`,
  `coveringDensity_succ_ge_inv_add_sq_div`,
  `exists_tendsto_one_inv_add_mul_sq_le_coveringDensity`, `odd_coveringDensity_lower_quad`,
  `inv_add_odd_le_coveringDensity`, `inv_add_inv_sq_sub_le_coveringDensity_odd`,
  `inv_add_inv_four_pow_six_mul_factorial_sq_le_coveringDensity_odd`,
  `coveringDensity_four_three_ge`.
- `\label{cl:C-G}` (Appendix, lines 1057–1076): `orderTuranHypergraph`, `orderTuranHypergraph_def`,
  `mem_edges_orderTuranHypergraph_iff`, `isTuranSystem_orderTuranHypergraph`.
- `\label{eq:lin-exp}` (Appendix, lines 1078–1092): `sum_card_edges_orderTuranHypergraph_le`,
  `mean_card_edges_orderTuranHypergraph_le`,
  `exists_linearOrder_card_edges_orderTuranHypergraph_le`,
  `factorial_mul_turanSystemNumber_le_minCoveringCard`.
- `\label{thm:s-t}` (Appendix, lines 1048–1100): `turanSystemDensity_le_coveringDensity`,
  `coveringDensity_eq_turanSystemDensity`.
- Post-`\label{thm:s-t}` consequences and strengthened `\label{cor:odd}` / `\label{cor:s43}`
  (Appendix, lines 1102–1109):
  `analyticCoveringDensity_unitInterval_eq_symmAnalyticCoveringDensity`,
  `odd_coveringDensity_lower_quad`, `inv_add_odd_le_coveringDensity`,
  `inv_add_inv_sq_sub_le_coveringDensity_odd`, `coveringDensity_four_three_ge_356`.

## Formalization Notes

- In `\label{thm:intro}` (Section 1, lines 208–214), the strict inequality `1 / r < s(r + 1, r)`
  holds for all `r ≥ 3`, whereas `s(2, 1) = 1 = 1 / 1` and `s(3, 2) = 1 / 2` (recorded explicitly
  by `coveringDensity_one`, `coveringDensity_three_two`, and
  `not_inv_lt_coveringDensity_one_two`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Finset Topology

namespace Papers.arxiv_2409_06425

/-! ### 1. Order-based hypergraph extraction -/

/-- Given a linear order `ord` on `Fin n` and a subset `C ⊆ (Fin n)^r`, `orderTuranHypergraph ord C`
is the `r`-uniform hypergraph `G_≺` on `Fin n` whose hyperedges are the `r`-element subsets
`{x_0, …, x_{r-1}}` arising from strictly `ord`-increasing tuples `x ∈ C`. -/
noncomputable def orderTuranHypergraph {n r : ℕ} (ord : LinearOrder (Fin n))
    (C : Set (Fin r → Fin n)) : TauCeti.UniformHypergraph r (Fin n) := by
  classical
  exact
    { edges := (Finset.univ : Finset (Fin n)).powersetCard r |>.filter fun e ↦
        ∃ x : Fin r → Fin n, (∀ i j : Fin r, i < j → ord.lt (x i) (x j)) ∧
          Finset.univ.image x = e ∧ x ∈ C
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }

/-- Definitional unfolding of `orderTuranHypergraph ord C`. -/
theorem orderTuranHypergraph_def {n r : ℕ} (ord : LinearOrder (Fin n))
    (C : Set (Fin r → Fin n)) :
    (orderTuranHypergraph ord C).edges = by
      classical
      exact (Finset.univ : Finset (Fin n)).powersetCard r |>.filter fun e ↦
        ∃ x : Fin r → Fin n, (∀ i j : Fin r, i < j → ord.lt (x i) (x j)) ∧
          Finset.univ.image x = e ∧ x ∈ C := rfl

private lemma injective_of_strictMono_ord {m n : ℕ} {ord : LinearOrder (Fin n)}
    {x : Fin m → Fin n} (hmono : ∀ i j : Fin m, i < j → ord.lt (x i) (x j)) :
    Function.Injective x := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hlt' := hmono i j hlt
    rw [hij] at hlt'
    exact absurd hlt' (@lt_irrefl (Fin n) ord.toPreorder _)
  · rfl
  · have hgt' := hmono j i hgt
    rw [hij] at hgt'
    exact absurd hgt' (@lt_irrefl (Fin n) ord.toPreorder _)

@[simp, grind =]
theorem mem_edges_orderTuranHypergraph_iff {n r : ℕ} {ord : LinearOrder (Fin n)}
    {C : Set (Fin r → Fin n)} {e : Finset (Fin n)} :
    e ∈ (orderTuranHypergraph ord C).edges ↔
      ∃ x : Fin r → Fin n, (∀ i j : Fin r, i < j → ord.lt (x i) (x j)) ∧
        Finset.univ.image x = e ∧ x ∈ C := by
  classical
  rw [orderTuranHypergraph_def, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun h ↦ h.2,
    fun ⟨x, hmono, himg, hxC⟩ ↦ ⟨⟨Finset.subset_univ e, ?_⟩, x, hmono, himg, hxC⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (injective_of_strictMono_ord hmono),
    Finset.card_univ, Fintype.card_fin]

/-- For any linear order `ord` on `Fin n` and any finite subset `K ⊆ Fin n` of size `k`, there is
a strictly `ord`-increasing enumeration `a : Fin k → Fin n` with image `K`. -/
private lemma exists_strictMono_ord_image_eq {n k : ℕ} (ord : LinearOrder (Fin n))
    (K : Finset (Fin n)) (hK : #K = k) :
    ∃ a : Fin k → Fin n, (∀ i j : Fin k, i < j → ord.lt (a i) (a j)) ∧
      Finset.univ.image a = K := by
  let emb := @Finset.orderEmbOfFin (Fin n) ord K k hK
  refine ⟨fun i ↦ emb i, fun i j hij ↦ ?_, ?_⟩
  · exact (@OrderEmbedding.lt_iff_lt (Fin k) (Fin n) _ ord.toPreorder emb i j).mpr hij
  · refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact @Finset.orderEmbOfFin_mem (Fin n) ord K k hK i
    · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin, hK]

/-- If `C ⊆ (Fin n)^r` is a covering `(k - r)`-insertion code, then for every linear order `ord`
on `Fin n`, `orderTuranHypergraph ord C` is a Turán `(n, k, r)`-system. -/
theorem isTuranSystem_orderTuranHypergraph {n k r : ℕ} (ord : LinearOrder (Fin n))
    {C : Set (Fin r → Fin n)} (hC : IsCoveringCode k r C) :
    PaperLib.UniformHypergraph.IsTuranSystem (orderTuranHypergraph ord C) k := by
  rw [PaperLib.UniformHypergraph.isTuranSystem_iff]
  intro K hK
  obtain ⟨a, ha_mono, ha_img⟩ := exists_strictMono_ord_image_eq ord K hK
  obtain ⟨x, hxC, ι, hι⟩ := (isCoveringCode_iff k r C).mp hC a
  refine ⟨Finset.univ.image x, mem_edges_orderTuranHypergraph_iff.mpr ⟨x, ?_, rfl, hxC⟩, ?_⟩
  · intro i j hij
    rw [← hι]
    exact ha_mono (ι i) (ι j) (ι.strictMono hij)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    rw [← hι, ← ha_img]
    exact Finset.mem_image_of_mem a (Finset.mem_univ (ι i))

/-! ### 2. Expectation over random linear orders -/

private noncomputable def permOnRange {n r : ℕ} {x : Fin r → Fin n} (hx : Function.Injective x)
    (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin n) := by
  classical
  let f : Fin n → Fin n := fun v ↦
    if hv : v ∈ Set.range x then x (τ hv.choose) else v
  have hf_inj : Function.Injective f := by
    intro u v huv
    dsimp only [f] at huv
    by_cases hu : u ∈ Set.range x <;> by_cases hv : v ∈ Set.range x <;>
      simp only [hu, hv, ↓reduceDIte] at huv
    · have hτ : τ hu.choose = τ hv.choose := hx huv
      have hc : hu.choose = hv.choose := τ.injective hτ
      rw [← hu.choose_spec, ← hv.choose_spec, hc]
    · exact absurd (huv ▸ Set.mem_range_self (τ hu.choose)) hv
    · exact absurd (huv.symm ▸ Set.mem_range_self (τ hv.choose)) hu
    · exact huv
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private lemma permOnRange_apply_image {n r : ℕ} {x : Fin r → Fin n} (hx : Function.Injective x)
    (τ : Equiv.Perm (Fin r)) (i : Fin r) :
    permOnRange hx τ (x i) = x (τ i) := by
  classical
  have hi : x i ∈ Set.range x := ⟨i, rfl⟩
  have hchoose : hi.choose = i := hx hi.choose_spec
  change (if hv : x i ∈ Set.range x then x (τ hv.choose) else x i) = x (τ i)
  simp only [hi, ↓reduceDIte, hchoose]

private lemma card_perm_strictMono_comp_le {n r : ℕ} {x : Fin r → Fin n}
    (hx : Function.Injective x) :
    r.factorial *
      #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ StrictMono (π ∘ x)) ≤
      n.factorial := by
  classical
  let G₀ : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ StrictMono (π ∘ x)
  let G : Equiv.Perm (Fin r) → Finset (Equiv.Perm (Fin n)) := fun τ ↦
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ StrictMono (π ∘ x ∘ τ)
  have hG_card : ∀ τ : Equiv.Perm (Fin r), #(G τ) = #G₀ := by
    intro τ
    let φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) :=
      fun π ↦ π * (permOnRange hx τ)⁻¹
    have hcomp : ∀ π : Equiv.Perm (Fin n), (φ π) ∘ x ∘ τ = π ∘ x := by
      intro π
      funext i
      simp only [φ, Function.comp_apply, Equiv.Perm.coe_mul]
      have h1 : (permOnRange hx τ) (x (τ.symm i)) = x i := by
        rw [permOnRange_apply_image hx τ, Equiv.apply_symm_apply]
      have h2 : (permOnRange hx τ)⁻¹ (x (τ i)) = x i := by
        have h3 := permOnRange_apply_image hx τ i
        exact (permOnRange hx τ).injective (by simpa using h3.symm)
      rw [h2]
    refine (Finset.card_bij (s := G₀) (t := G τ)
      (fun π _ ↦ φ π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hcomp π]
        exact (Finset.mem_filter.mp hπ).2⟩)
      (fun π₁ _ π₂ _ hEq ↦ mul_right_cancel hEq)
      (fun π' hπ' ↦ ⟨π' * permOnRange hx τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hEq : (π' * permOnRange hx τ) ∘ x = π' ∘ x ∘ τ := by
          funext i
          simp only [Function.comp_apply, Equiv.Perm.coe_mul, permOnRange_apply_image hx τ]
        rw [hEq]
        exact (Finset.mem_filter.mp hπ').2⟩, by simp [φ]⟩)).symm
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin r)))) G := by
    intro τ₁ _ τ₂ _ hne
    refine Finset.disjoint_left.mpr fun π h₁ h₂ ↦ hne ?_
    have hm₁ : StrictMono ((π ∘ x) ∘ τ₁) := (Finset.mem_filter.mp h₁).2
    have hm₂ : StrictMono ((π ∘ x) ∘ τ₂) := (Finset.mem_filter.mp h₂).2
    have himg₁ : Finset.univ.image ((π ∘ x) ∘ τ₁) = Finset.univ.image (π ∘ x) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ₁ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨τ₁.symm j, by simpa using hj⟩⟩
    have himg₂ : Finset.univ.image ((π ∘ x) ∘ τ₂) = Finset.univ.image (π ∘ x) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ₂ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨τ₂.symm j, by simpa using hj⟩⟩
    have hcard : #(Finset.univ.image (π ∘ x)) = r := by
      rw [Finset.card_image_of_injective _ (π.injective.comp hx), Finset.card_univ,
        Fintype.card_fin]
    have he₁ := Finset.orderEmbOfFin_unique hcard
      (fun i ↦ by rw [← himg₁]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm₁
    have he₂ := Finset.orderEmbOfFin_unique hcard
      (fun i ↦ by rw [← himg₂]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm₂
    apply Equiv.ext
    intro i
    have hi : ((π ∘ x) ∘ τ₁) i = ((π ∘ x) ∘ τ₂) i := congr_fun (he₁.trans he₂.symm) i
    exact (π.injective.comp hx) hi
  calc r.factorial * #G₀
      = ∑ τ : Equiv.Perm (Fin r), #(G τ) := by
          simp only [hG_card, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, smul_eq_mul]
    _ = #(Finset.univ.biUnion G) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(Finset.univ : Finset (Equiv.Perm (Fin n))) := Finset.card_le_univ _
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma card_edges_orderTuranHypergraph_lift_le {n r : ℕ} (π : Equiv.Perm (Fin n))
    (C : Finset (Fin r → Fin n)) :
    #(orderTuranHypergraph (LinearOrder.lift' π π.injective) (C : Set (Fin r → Fin n))).edges ≤
      #((C.filter Function.Injective).filter fun x ↦ StrictMono (π ∘ x)) := by
  classical
  let ord : LinearOrder (Fin n) := LinearOrder.lift' π π.injective
  let S : Finset (Fin r → Fin n) :=
    (C.filter Function.Injective).filter fun x ↦ StrictMono (π ∘ x)
  have hsub : (orderTuranHypergraph ord (C : Set (Fin r → Fin n))).edges ⊆
      S.image (fun x ↦ Finset.univ.image x) := by
    intro e he
    rcases mem_edges_orderTuranHypergraph_iff.mp he with ⟨x, hmono, himg, hxC⟩
    have hsm : StrictMono (π ∘ x) := fun i j hij ↦ hmono i j hij
    have hinj : Function.Injective x := injective_of_strictMono_ord (ord := ord) hmono
    exact Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxC, hinj⟩, hsm⟩, himg⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Summed over all `n!` permutations `π : Equiv.Perm (Fin n)` inducing strict linear orders on
`Fin n`, the hyperedge counts of `orderTuranHypergraph` satisfy
`r! * ∑ π, #(orderTuranHypergraph (LinearOrder.lift' π π.injective) C).edges ≤ n! * #C`. -/
theorem sum_card_edges_orderTuranHypergraph_le {n r : ℕ} (C : Finset (Fin r → Fin n)) :
    r.factorial *
      ∑ π : Equiv.Perm (Fin n),
        #(orderTuranHypergraph (LinearOrder.lift' π π.injective) (C : Set (Fin r → Fin n))).edges ≤
      n.factorial * #C := by
  classical
  let Cinj : Finset (Fin r → Fin n) := C.filter Function.Injective
  calc r.factorial *
        ∑ π : Equiv.Perm (Fin n),
          #(orderTuranHypergraph (LinearOrder.lift' π π.injective)
            (C : Set (Fin r → Fin n))).edges
      ≤ r.factorial *
          ∑ π : Equiv.Perm (Fin n), #(Cinj.filter fun x ↦ StrictMono (π ∘ x)) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun π _ ↦
          card_edges_orderTuranHypergraph_lift_le π C)
    _ = r.factorial *
          ∑ π : Equiv.Perm (Fin n), ∑ x ∈ Cinj, (if StrictMono (π ∘ x) then 1 else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [Finset.card_filter]
    _ = r.factorial *
          ∑ x ∈ Cinj, ∑ π : Equiv.Perm (Fin n), (if StrictMono (π ∘ x) then 1 else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ x ∈ Cinj,
          r.factorial *
            #(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ StrictMono (π ∘ x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _x ∈ Cinj, n.factorial :=
        Finset.sum_le_sum fun x hx ↦
          card_perm_strictMono_comp_le (Finset.mem_filter.mp hx).2
    _ = n.factorial * #Cinj := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ n.factorial * #C := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)

/-- Expectation bound over uniform random linear orders: for every subset
`C : Finset (Fin r → Fin n)`, the average number of hyperedges of `orderTuranHypergraph` over all
`n!` permutation-induced linear orders on `Fin n` is at most `#C / r!`. -/
theorem mean_card_edges_orderTuranHypergraph_le {n r : ℕ} (C : Finset (Fin r → Fin n)) :
    (∑ π : Equiv.Perm (Fin n),
        (#(orderTuranHypergraph (LinearOrder.lift' π π.injective)
          (C : Set (Fin r → Fin n))).edges : ℝ)) /
      (n.factorial : ℝ) ≤
      (#C : ℝ) / (r.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hr_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_div_iff₀ hn_pos hr_pos]
  have hnat := sum_card_edges_orderTuranHypergraph_le C
  have hcast : ((r.factorial : ℝ) *
      ∑ π : Equiv.Perm (Fin n),
        (#(orderTuranHypergraph (LinearOrder.lift' π π.injective)
          (C : Set (Fin r → Fin n))).edges : ℝ)) ≤
      (n.factorial : ℝ) * (#C : ℝ) := by exact_mod_cast hnat
  linarith

/-- By averaging over all `n!` permutations of `Fin n`, for every `C : Finset (Fin r → Fin n)`
there exists a linear order `ord : LinearOrder (Fin n)` such that
`r! * #(orderTuranHypergraph ord C).edges ≤ #C`. -/
theorem exists_linearOrder_card_edges_orderTuranHypergraph_le {n r : ℕ}
    (C : Finset (Fin r → Fin n)) :
    ∃ ord : LinearOrder (Fin n),
      r.factorial * #(orderTuranHypergraph ord (C : Set (Fin r → Fin n))).edges ≤ #C := by
  by_contra! hgt
  have hsum_gt :
      n.factorial * #C <
        r.factorial *
          ∑ π : Equiv.Perm (Fin n),
            #(orderTuranHypergraph (LinearOrder.lift' π π.injective)
              (C : Set (Fin r → Fin n))).edges := by
    calc n.factorial * #C
        = ∑ _π : Equiv.Perm (Fin n), #C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              smul_eq_mul]
      _ < ∑ π : Equiv.Perm (Fin n),
            r.factorial *
              #(orderTuranHypergraph (LinearOrder.lift' π π.injective)
                (C : Set (Fin r → Fin n))).edges :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun π _ ↦
            hgt (LinearOrder.lift' π π.injective)
      _ = r.factorial *
            ∑ π : Equiv.Perm (Fin n),
              #(orderTuranHypergraph (LinearOrder.lift' π π.injective)
                (C : Set (Fin r → Fin n))).edges :=
          (Finset.mul_sum _ _ _).symm
  exact not_le_of_gt hsum_gt (sum_card_edges_orderTuranHypergraph_le C)

/-- Finite-alphabet bound `r! * T(n, k, r) ≤ S(n, k, r)` whenever `r ≤ k`. -/
theorem factorial_mul_turanSystemNumber_le_minCoveringCard {n k r : ℕ} (hrk : r ≤ k) :
    r.factorial * PaperLib.UniformHypergraph.turanSystemNumber k r n ≤ minCoveringCard n k r := by
  obtain ⟨C, hCcov, hCcard⟩ := exists_isCoveringCode_card_eq_minCoveringCard (n := n) hrk
  obtain ⟨ord, hord⟩ := exists_linearOrder_card_edges_orderTuranHypergraph_le C
  have hT := PaperLib.UniformHypergraph.turanSystemNumber_le_card_edges
    (isTuranSystem_orderTuranHypergraph ord hCcov)
  calc r.factorial * PaperLib.UniformHypergraph.turanSystemNumber k r n
      ≤ r.factorial * #(orderTuranHypergraph ord (C : Set (Fin r → Fin n))).edges :=
        Nat.mul_le_mul_left _ hT
    _ ≤ #C := hord
    _ = minCoveringCard n k r := hCcard

/-! ### 3. Asymptotic density equality -/

/-- For all integers `0 < r < k`, the Turán system density is at most the optimal covering
insertion code density: `t(k, r) ≤ s(k, r)`. -/
theorem turanSystemDensity_le_coveringDensity {k r : ℕ} (hr : 0 < r) (hrk : r < k) :
    PaperLib.UniformHypergraph.turanSystemDensity k r ≤ coveringDensity k r := by
  refine le_of_tendsto_of_tendsto
    (PaperLib.UniformHypergraph.tendsto_factorial_mul_turanSystemNumber_div_pow k r)
    (tendsto_minCoveringCard_div_pow hr hrk) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hle : (r.factorial : ℝ) *
      (PaperLib.UniformHypergraph.turanSystemNumber k r n : ℝ) ≤
      (minCoveringCard n k r : ℝ) := by
    exact_mod_cast factorial_mul_turanSystemNumber_le_minCoveringCard (n := n) hrk.le
  exact div_le_div_of_nonneg_right hle hpow_pos.le

/-- For all positive integers `r < k`, the optimal covering insertion code density equals the
Turán system density: `s(k, r) = t(k, r)`. -/
theorem coveringDensity_eq_turanSystemDensity {k r : ℕ} (hr : 0 < r) (hrk : r < k) :
    coveringDensity k r = PaperLib.UniformHypergraph.turanSystemDensity k r :=
  le_antisymm
    (coveringDensity_le_turanSystemDensity hr hrk)
    (turanSystemDensity_le_coveringDensity hr hrk)

/-! ### 4. Analytic symmetry, `r = 2` completion, and strengthened lower bounds -/

/-- For all positive integers `r < k`, the analytic covering density over `[0, 1]` coincides with
the symmetric analytic covering density: `s([0, 1], k, r) = s^\star([0, 1], k, r)`. -/
theorem analyticCoveringDensity_unitInterval_eq_symmAnalyticCoveringDensity {k r : ℕ}
    (hr : 0 < r) (hrk : r < k) :
    analyticCoveringDensity unitIntervalMeasure k r =
      symmAnalyticCoveringDensity unitIntervalMeasure k r := by
  rw [← coveringDensity_eq_analyticCoveringDensity hr hrk,
    coveringDensity_eq_turanSystemDensity hr hrk,
    turanSystemDensity_eq_symmAnalyticCoveringDensity hr hrk]

/-- Exact value of the analytic single-insertion covering density at `r = 2`:
`s([0, 1], 3, 2) = 1 / 2`. -/
theorem analyticCoveringDensity_three_two :
    analyticCoveringDensity unitIntervalMeasure 3 2 = 1 / 2 :=
  le_antisymm
    ((analyticCoveringDensity_le_symmAnalyticCoveringDensity unitIntervalMeasure
      (by omega)).trans_eq symmAnalyticCoveringDensity_three_two)
    (by simpa using inv_le_analyticCoveringDensity unitIntervalMeasure (r := 2) (by omega))

/-- Exact value of the asymptotic single-insertion covering code density at `r = 2`:
`s(3, 2) = 1 / 2`. -/
theorem coveringDensity_three_two : coveringDensity 3 2 = 1 / 2 := by
  rw [coveringDensity_eq_analyticCoveringDensity (by omega) (by omega),
    analyticCoveringDensity_three_two]

/-- Quantitative density comparison between Turán system density and covering density for
every integer `3 ≤ r`:
`t(r + 1, r) ≤ s(r + 1, r) + 2 * r! * √(r * (r + 1) * (1 - s(r + 1, r)) * (s(r + 1, r) - 1 / r))`.
-/
theorem turanSystemDensity_le_coveringDensity_add_sqrt {r : ℕ} (hr : 3 ≤ r) :
    PaperLib.UniformHypergraph.turanSystemDensity (r + 1) r ≤
      coveringDensity (r + 1) r +
        2 * (r.factorial : ℝ) *
          Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) * (1 - coveringDensity (r + 1) r) *
            (coveringDensity (r + 1) r - 1 / (r : ℝ))) := by
  have hst := coveringDensity_eq_turanSystemDensity
    (Nat.lt_of_lt_of_le (by decide : 0 < 3) hr) (Nat.lt_succ_self r)
  have hnonneg :
      0 ≤ 2 * (r.factorial : ℝ) *
        Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) * (1 - coveringDensity (r + 1) r) *
          (coveringDensity (r + 1) r - 1 / (r : ℝ))) := by
    positivity
  linarith

/-- Explicit quantitative lower-bound inversion between `t(r + 1, r)` and `s(r + 1, r)`: for
every `3 ≤ r`, writing `R = r * r!`,
`1 / r + ((t(r + 1, r) - 1 / r) / (R + √(R^2 + 1)))^2 ≤ s(r + 1, r)`. -/
theorem coveringDensity_succ_ge_inv_add_sq_div {r : ℕ} (hr : 3 ≤ r) :
    (1 : ℝ) / (r : ℝ) +
        ((PaperLib.UniformHypergraph.turanSystemDensity (r + 1) r - (1 : ℝ) / (r : ℝ)) /
          ((r : ℝ) * (r.factorial : ℝ) +
            Real.sqrt (((r : ℝ) * (r.factorial : ℝ)) ^ 2 + 1))) ^ 2 ≤
      coveringDensity (r + 1) r := by
  have hr_pos_nat : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 3) hr
  have hst := coveringDensity_eq_turanSystemDensity hr_pos_nat (Nat.lt_succ_self r)
  have hlb := inv_le_coveringDensity hr_pos_nat
  set s := coveringDensity (r + 1) r
  set t := PaperLib.UniformHypergraph.turanSystemDensity (r + 1) r
  set R : ℝ := (r : ℝ) * (r.factorial : ℝ)
  have hR_pos : 0 < R := by positivity
  have hR1 : (1 : ℝ) ≤ R := by
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrf1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    nlinarith
  have hden_gt_one : 1 < R + Real.sqrt (R ^ 2 + 1) := by
    have hsqrt_gt : R < Real.sqrt (R ^ 2 + 1) := by
      conv_lhs => rw [← Real.sqrt_sq hR_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith)
    linarith
  have hd_nn : 0 ≤ t - (1 : ℝ) / (r : ℝ) := by linarith
  have hd_le_one : t - (1 : ℝ) / (r : ℝ) ≤ 1 := by
    have ht_le_one := PaperLib.UniformHypergraph.turanSystemDensity_le_one (r + 1) r
    have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ) := by positivity
    linarith
  have hquot_nn : 0 ≤ (t - (1 : ℝ) / (r : ℝ)) / (R + Real.sqrt (R ^ 2 + 1)) := by positivity
  have hquot_le_one : (t - (1 : ℝ) / (r : ℝ)) / (R + Real.sqrt (R ^ 2 + 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsq_le : ((t - (1 : ℝ) / (r : ℝ)) / (R + Real.sqrt (R ^ 2 + 1))) ^ 2 ≤
      (t - (1 : ℝ) / (r : ℝ)) / (R + Real.sqrt (R ^ 2 + 1)) := by
    nlinarith
  have hdiv_le : (t - (1 : ℝ) / (r : ℝ)) / (R + Real.sqrt (R ^ 2 + 1)) ≤
      t - (1 : ℝ) / (r : ℝ) :=
    div_le_self hd_nn hden_gt_one.le
  linarith

/-- Asymptotic `(1 - o(1))` lower-bound inversion between `t(r + 1, r)` and `s(r + 1, r)`:
there exists a sequence
`c : ℕ → ℝ` converging to `1` such that
`1 / r + c r * ((t(r + 1, r) - 1 / r) / (2 * r * r!))^2 ≤ s(r + 1, r)` for every `3 ≤ r`. -/
theorem exists_tendsto_one_inv_add_mul_sq_le_coveringDensity :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ r : ℕ, 3 ≤ r →
      (1 : ℝ) / (r : ℝ) + c r *
          ((PaperLib.UniformHypergraph.turanSystemDensity (r + 1) r - (1 : ℝ) / (r : ℝ)) /
            (2 * (r : ℝ) * (r.factorial : ℝ))) ^ 2 ≤
        coveringDensity (r + 1) r := by
  let R : ℕ → ℝ := fun r ↦ (r : ℝ) * (r.factorial : ℝ)
  let c : ℕ → ℝ := fun r ↦ (2 * R r / (R r + Real.sqrt ((R r) ^ 2 + 1))) ^ 2
  refine ⟨c, ?_, fun r hr ↦ ?_⟩
  · have hR_sq_atTop : Tendsto (fun r : ℕ ↦ (R r) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop 1] with r hr
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hf1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hRr : (r : ℝ) ≤ R r := by dsimp only [R]; nlinarith
      nlinarith
    have hinv_sq : Tendsto (fun r ↦ (1 : ℝ) / (R r) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hR_sq_atTop
    have hrad : Tendsto (fun r ↦ Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun r ↦ 1 + (1 : ℝ) / (R r) ^ 2) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds (x := (1 : ℝ)).add hinv_sq
      have h2 : Tendsto (fun r ↦ Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2)) atTop (𝓝 (Real.sqrt 1)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      simpa only [Real.sqrt_one] using h2
    have hden : Tendsto (fun r ↦ 1 + Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2)) atTop (𝓝 2) := by
      simpa only [one_add_one_eq_two] using tendsto_const_nhds (x := (1 : ℝ)).add hrad
    have hratio : Tendsto (fun r ↦ 2 / (1 + Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun r ↦ 2 / (1 + Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2))) atTop
          (𝓝 ((2 : ℝ) / 2)) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div hden (by norm_num)
      simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using h2
    have hsq : Tendsto (fun r ↦ (2 / (1 + Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2))) ^ 2)
        atTop (𝓝 1) := by
      simpa only [one_pow] using hratio.pow 2
    refine hsq.congr' <| (Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_
    have hRpos : 0 < R r := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hf1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      dsimp only [R]; positivity
    have hsqrt_eq : Real.sqrt ((R r) ^ 2 + 1) = R r * Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2) := by
      rw [show (R r) ^ 2 + 1 = (R r) ^ 2 * (1 + (1 : ℝ) / (R r) ^ 2) by
          field_simp [hRpos.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRpos.le]
    dsimp only [c]
    rw [hsqrt_eq]
    congr 1
    have hden_pos : 0 < 1 + Real.sqrt (1 + (1 : ℝ) / (R r) ^ 2) := by positivity
    field_simp [hRpos.ne', hden_pos.ne']
  · have hRpos : 0 < R r := by
      have hf1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      dsimp only [R]; positivity
    have hden_pos : 0 < R r + Real.sqrt ((R r) ^ 2 + 1) := by positivity
    have heq :
        c r *
            ((PaperLib.UniformHypergraph.turanSystemDensity (r + 1) r - (1 : ℝ) / (r : ℝ)) /
              (2 * (r : ℝ) * (r.factorial : ℝ))) ^ 2 =
          ((PaperLib.UniformHypergraph.turanSystemDensity (r + 1) r - (1 : ℝ) / (r : ℝ)) /
            (R r + Real.sqrt ((R r) ^ 2 + 1))) ^ 2 := by
      dsimp only [c, R]
      field_simp [hRpos.ne', hden_pos.ne']
    rw [heq]
    exact coveringDensity_succ_ge_inv_add_sq_div hr

/-- Strengthened quadratic odd-`r` lower bound on `s(r + 1, r)`: for every odd `r ≥ 3`,
`r * (r + 1) * (r + 2) * s(r + 1, r)^2 - (r + 1) * (r + 2)^2 * s(r + 1, r) + (r + 2)^2 + r ≤ 0`. -/
theorem odd_coveringDensity_lower_quad {r : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) :
    (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (coveringDensity (r + 1) r) ^ 2 -
      ((r : ℝ) + 1) * ((r : ℝ) + 2) ^ 2 * coveringDensity (r + 1) r +
      ((r : ℝ) + 2) ^ 2 + (r : ℝ) ≤ 0 := by
  rw [coveringDensity_eq_turanSystemDensity (by omega) (Nat.lt_succ_self r)]
  exact TauCeti.UniformHypergraph.odd_turanSystemDensity_lower_quad hr hrodd

/-- Strengthened explicit odd-`r` lower bound on `s(r + 1, r)`: for every odd `r ≥ 3`,
`1 / r + (r^2 - r - 2) / (r^2 * (r + 1) * (r + 2)) ≤ coveringDensity (r + 1) r`. -/
theorem inv_add_odd_le_coveringDensity {r : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) :
    (1 : ℝ) / (r : ℝ) +
        ((r : ℝ) ^ 2 - (r : ℝ) - 2) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤
      coveringDensity (r + 1) r := by
  rw [coveringDensity_eq_turanSystemDensity (by omega) (Nat.lt_succ_self r)]
  exact TauCeti.UniformHypergraph.inv_add_odd_le_turanSystemDensity hr hrodd

/-- Strengthened `1 / r + (1 - o(1)) / r^2` odd-`r` lower bound on `s(r + 1, r)`: for every odd
`r ≥ 3`, `1 / r + 1 / r^2 - 4 / r^3 ≤ coveringDensity (r + 1) r`. -/
theorem inv_add_inv_sq_sub_le_coveringDensity_odd {r : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) :
    (1 : ℝ) / (r : ℝ) + (1 : ℝ) / (r : ℝ) ^ 2 - (4 : ℝ) / (r : ℝ) ^ 3 ≤
      coveringDensity (r + 1) r := by
  rw [coveringDensity_eq_turanSystemDensity (by omega) (Nat.lt_succ_self r)]
  exact TauCeti.UniformHypergraph.inv_add_inv_sq_sub_le_turanSystemDensity_odd hr hrodd

/-- Explicit odd-`r` lower bound (holding unconditionally without the `(1 - o(1))` factor for
all odd `r ≥ 3`): `1 / r + 1 / (4 * r^6 * (r!)^2) ≤ s(r + 1, r)`. -/
theorem inv_add_inv_four_pow_six_mul_factorial_sq_le_coveringDensity_odd {r : ℕ}
    (hr : 3 ≤ r) (hrodd : Odd r) :
    (1 : ℝ) / (r : ℝ) + (1 : ℝ) / (4 * (r : ℝ) ^ 6 * (r.factorial : ℝ) ^ 2) ≤
      coveringDensity (r + 1) r := by
  have hmain := inv_add_odd_le_coveringDensity hr hrodd
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfac : (6 : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast (show (3 : ℕ).factorial ≤ r.factorial from Nat.factorial_le hr)
  have hden1 : (0 : ℝ) < 4 * (r : ℝ) ^ 6 * (r.factorial : ℝ) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < (r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2) := by positivity
  have hcomp :
      (1 : ℝ) / (4 * (r : ℝ) ^ 6 * (r.factorial : ℝ) ^ 2) ≤
        ((r : ℝ) ^ 2 - (r : ℝ) - 2) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
    rw [div_le_div_iff₀ hden1 hden2, one_mul]
    have hq : (4 : ℝ) ≤ (r : ℝ) ^ 2 - (r : ℝ) - 2 := by nlinarith
    have hfac2 : (36 : ℝ) ≤ (r.factorial : ℝ) ^ 2 := by nlinarith
    have hr2 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hr4 : (81 : ℝ) ≤ (r : ℝ) ^ 4 := by nlinarith
    have hleft : (r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2) ≤ 4 * (r : ℝ) ^ 4 := by nlinarith
    have hright : 16 * (r : ℝ) ^ 4 ≤
        ((r : ℝ) ^ 2 - (r : ℝ) - 2) * (4 * (r : ℝ) ^ 4 * (r.factorial : ℝ) ^ 2) := by
      calc 16 * (r : ℝ) ^ 4
          ≤ 4 * (4 * (r : ℝ) ^ 4 * 36) := by linarith
        _ ≤ ((r : ℝ) ^ 2 - (r : ℝ) - 2) * (4 * (r : ℝ) ^ 4 * (r.factorial : ℝ) ^ 2) := by
            gcongr
    nlinarith [show 4 * (r : ℝ) ^ 6 * (r.factorial : ℝ) ^ 2 *
        ((r : ℝ) ^ 2 - (r : ℝ) - 2) =
      (r : ℝ) ^ 2 * (((r : ℝ) ^ 2 - (r : ℝ) - 2) * (4 * (r : ℝ) ^ 4 * (r.factorial : ℝ) ^ 2)) by
      ring]
  linarith

/-- Concrete strengthened lower bound at `r = 3`: `0.356 ≤ coveringDensity 4 3`. -/
theorem coveringDensity_four_three_ge_356 : (0.356 : ℝ) ≤ coveringDensity 4 3 := by
  rw [coveringDensity_eq_turanSystemDensity (by omega) (by omega)]
  exact TauCeti.UniformHypergraph.turanSystemDensity_four_three_ge_356

/-- Quantitative lower bound for `3`-element single-insertion covering codes:
`0.3333429 ≤ coveringDensity 4 3`. -/
theorem coveringDensity_four_three_ge : (0.3333429 : ℝ) ≤ coveringDensity 4 3 :=
  le_trans (by norm_num) coveringDensity_four_three_ge_356

/-- Strict lower bound `1 / r < coveringDensity (r + 1) r` for every `r ≥ 3`. -/
theorem inv_lt_coveringDensity_succ {r : ℕ} (hr : 3 ≤ r) :
    (1 : ℝ) / (r : ℝ) < coveringDensity (r + 1) r := by
  rw [coveringDensity_eq_turanSystemDensity (by omega) (Nat.lt_succ_self r)]
  exact TauCeti.UniformHypergraph.inv_lt_turanSystemDensity_succ hr

/-- Combined strict lower and asymptotic upper bounds on `s(r + 1, r)` for all `r ≥ 3`:
`1 / r < s(r + 1, r) ≤ 4.911 / (r + 1)`. -/
theorem inv_lt_coveringDensity_succ_and_le {r : ℕ} (hr : 3 ≤ r) :
    (1 : ℝ) / (r : ℝ) < coveringDensity (r + 1) r ∧
      coveringDensity (r + 1) r ≤ (4.911 : ℝ) / ((r : ℝ) + 1) :=
  ⟨inv_lt_coveringDensity_succ hr, coveringDensity_succ_le_four_nine_one_one_div (by omega)⟩

/-- Finite-alphabet uniform additive margin: for every `3 ≤ r`,
there exists `δ > 0` independent of `n` such that `1 / r + δ ≤ S(n, r + 1, r) / n^r` for all
`1 ≤ n`. -/
theorem exists_pos_inv_add_le_minCoveringCard_div_pow {r : ℕ} (hr : 3 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      (1 : ℝ) / (r : ℝ) + δ ≤ (minCoveringCard n (r + 1) r : ℝ) / (n : ℝ) ^ r := by
  refine ⟨coveringDensity (r + 1) r - (1 : ℝ) / (r : ℝ),
    sub_pos.mpr (inv_lt_coveringDensity_succ hr), fun n hn ↦ ?_⟩
  linarith [coveringDensity_le_div_pow (k := r + 1) (r := r) hn]

/-- Sharpness of `3 ≤ r` in `inv_lt_coveringDensity_succ`: for `r = 1` and `r = 2`,
`1 / r < coveringDensity (r + 1) r` fails since `s(2, 1) = 1` and `s(3, 2) = 1 / 2`. -/
theorem not_inv_lt_coveringDensity_one_two :
    ¬ ((1 : ℝ) / (1 : ℕ) < coveringDensity (1 + 1) 1) ∧
      ¬ ((1 : ℝ) / (2 : ℕ) < coveringDensity (2 + 1) 2) := by
  refine ⟨?_, ?_⟩
  · rw [coveringDensity_one (by omega)]; norm_num
  · rw [coveringDensity_three_two]; norm_num

end Papers.arxiv_2409_06425
