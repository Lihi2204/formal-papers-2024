module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Frankl, Attila Jung, István Tomon,
   "The quantitative fractional Helly theorem", arXiv:2402.12268,
   https://arxiv.org/abs/2402.12268, DOI: https://doi.org/10.1007/s11856-025-2862-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12268.Section2
public import Papers.arxiv_2402_12268.Section3

/-!
# Section 4: Quantitative Fractional Helly Theorem for `(d + 1)`-Tuples

This module formalizes Section 4 of Nóra Frankl, Attila Jung, and István Tomon,
*The quantitative fractional Helly theorem* (`arXiv:2402.12268`), inside
`namespace Papers.arxiv_2402_12268`:

1. **`(m, α, s, ε)`-rainbow tuples** (`IsRainbowTuple`): `(d + 1)`-tuples of `m`-element families
   of convex sets in `EuclideanSpace ℝ (Fin d)` whose rainbow selections each have intersection
   volume at least `α` while every `s`-element subfamily inside any single color class has
   intersection volume at most `ε`.
2. **Sparsification lemma** (`exists_sparsify_rainbow`, Lemma 4.1 / `lemma:sparsify`): for any
   `1 ≤ d`, `1 ≤ s`, and `1 ≤ m`, if `0 < ε ≤ ε₀(d, s, m)` is sufficiently small and `M(d, s, m)`
   is sufficiently large, any `(M, 1, s, ε)`-rainbow tuple yields an `m`-element family `ℱ*` with
   no `s` members sharing a point and subfamilies `ℱ₂', …, ℱ_{d+1}'` forming an
   `(m, α, s, ε)`-rainbow tuple.
3. **Weak Quantitative Colorful Helly theorem** (`weak_quantitative_colorful_helly`, Lemma 4.2 /
   `lemma:QCFH`): iterating `exists_sparsify_rainbow` `d + 1` times and applying the Colorful
   Helly theorem (`colorful_helly_finset`) bounds `m < N(d, s)` for any `(m, 1, s, δ)`-rainbow
   tuple.
4. **Quantitative Fractional Helly theorem for `(d + 1)`-tuples**
   (`quantitative_fractional_helly_succ`, `quantitative_fractional_helly_succ_finset`,
   `exists_quantitative_fractional_helly_succ`, Theorem 1.2 / `thm:QFH_d+1`): combining
   `weak_quantitative_colorful_helly` (with `s = 2d`), hypergraph supersaturation
   (`exists_supersaturation_fin`), and `quantitative_fractional_helly_two_mul` proves the optimal
   `(d + 1)`-tuple Quantitative Fractional Helly theorem.

## Main declarations

- `Papers.arxiv_2402_12268.IsRainbowTuple`,
  `Papers.arxiv_2402_12268.isRainbowTuple_def`,
  `Papers.arxiv_2402_12268.isRainbowTuple_iff`
- `Papers.arxiv_2402_12268.exists_sparsify_rainbow`
- `Papers.arxiv_2402_12268.weak_quantitative_colorful_helly`
- `Papers.arxiv_2402_12268.quantitative_fractional_helly_succ`,
  `Papers.arxiv_2402_12268.quantitative_fractional_helly_succ_finset`,
  `Papers.arxiv_2402_12268.exists_quantitative_fractional_helly_succ`

## Source correspondence

Source file: `main.tex` (`arXiv:2402.12268`), Section 4:
- Definition of `(m, α, s, ε)`-rainbow `(d + 1)`-tuple (lines 225–230): `IsRainbowTuple`.
- Lemma 4.1 (`lemma:sparsify`, lines 234–242): `exists_sparsify_rainbow`.
- Lemma 4.2 (`lemma:QCFH`, lines 244–254): `weak_quantitative_colorful_helly`.
- Theorem 1.2 (`thm:QFH_d+1`, lines 89–91 and 258–264):
  `quantitative_fractional_helly_succ`, `quantitative_fractional_helly_succ_finset`,
  `exists_quantitative_fractional_helly_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_12268

open Convex Filter HyperplaneArrangement MeasureTheory Metric Set Topology
open scoped ENNReal Finset Pointwise

/-! ### 1. `(m, α, s, ε)`-Rainbow Tuples -/

/-- A `(d + 1)`-tuple of `m`-element families
`ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))`
is `(m, α, s, ε)`-rainbow if every member `ℱ i j` is convex, every rainbow selection
`sel : Fin (d + 1) → Fin m` satisfies `ENNReal.ofReal α ≤ volume (⋂ i, ℱ i (sel i))`, and every
`s`-element subfamily `I : Finset (Fin m)` within any color class `i` satisfies
`volume (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε`. -/
def IsRainbowTuple {d m : ℕ} (α : ℝ) (s : ℕ) (ε : ℝ)
    (ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i j, Convex ℝ (ℱ i j)) ∧
  (∀ sel : Fin (d + 1) → Fin m, ENNReal.ofReal α ≤ volume (⋂ i, ℱ i (sel i))) ∧
  (∀ (i : Fin (d + 1)) (I : Finset (Fin m)), I.card = s →
    volume (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε)

/-- Definitional unfolding of `IsRainbowTuple`. -/
theorem isRainbowTuple_def {d m : ℕ} (α : ℝ) (s : ℕ) (ε : ℝ)
    (ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))) :
    IsRainbowTuple α s ε ℱ =
      ((∀ i j, Convex ℝ (ℱ i j)) ∧
       (∀ sel : Fin (d + 1) → Fin m, ENNReal.ofReal α ≤ volume (⋂ i, ℱ i (sel i))) ∧
       (∀ (i : Fin (d + 1)) (I : Finset (Fin m)), I.card = s →
         volume (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε)) :=
  rfl

/-- Characterization of `IsRainbowTuple`. -/
@[simp, grind =]
theorem isRainbowTuple_iff {d m : ℕ} {α : ℝ} {s : ℕ} {ε : ℝ}
    {ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))} :
    IsRainbowTuple α s ε ℱ ↔
      (∀ i j, Convex ℝ (ℱ i j)) ∧
      (∀ sel : Fin (d + 1) → Fin m, ENNReal.ofReal α ≤ volume (⋂ i, ℱ i (sel i))) ∧
      (∀ (i : Fin (d + 1)) (I : Finset (Fin m)), I.card = s →
        volume (⋂ j ∈ I, ℱ i j) ≤ ENNReal.ofReal ε) :=
  Iff.rfl

/-! ### 2. Sparsification Lemma (Lemma 4.1) -/

private lemma exists_ball_truncate_half_volume {d M : ℕ} (hM : 1 ≤ M)
    (ℱ : Fin (d + 1) → Fin M → Set (EuclideanSpace ℝ (Fin d)))
    (h1 : ∀ sel : Fin (d + 1) → Fin M, 1 ≤ volume (⋂ i, ℱ i (sel i))) :
    ∃ R : ℝ, 0 < R ∧
      ∀ sel : Fin (d + 1) → Fin M,
        ENNReal.ofReal (1 / 2) ≤ volume ((⋂ i, ℱ i (sel i)) ∩ closedBall 0 R) := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hex_sel : ∀ sel : Fin (d + 1) → Fin M, ∃ N : ℕ,
      ENNReal.ofReal (1 / 2) ≤ volume ((⋂ i, ℱ i (sel i)) ∩ closedBall 0 (N : ℝ)) := by
    intro sel
    set X := ⋂ i, ℱ i (sel i)
    have hUnion : (⋃ N : ℕ, X ∩ closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)) = X := by
      rw [← inter_iUnion]
      suffices (⋃ N : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)) = Set.univ by
        rw [this, inter_univ]
      ext x
      simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      exact ⟨N, hN⟩
    have htend : Tendsto (fun N : ℕ ↦ volume (X ∩ closedBall 0 (N : ℝ))) atTop (𝓝 (volume X)) := by
      have hlim :
          Tendsto (fun N : ℕ ↦ volume (X ∩ closedBall 0 (N : ℝ))) atTop
            (𝓝 (volume (⋃ N : ℕ, X ∩ closedBall 0 (N : ℝ)))) :=
        tendsto_measure_iUnion_atTop
          (fun a b hab ↦ inter_subset_inter_right X
            (closedBall_subset_closedBall (Nat.cast_le.mpr hab)))
      rwa [hUnion] at hlim
    have hlt : ENNReal.ofReal (1 / 2) < volume X := by
      calc ENNReal.ofReal (1 / 2) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
        _ ≤ volume X := h1 sel
    obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds hlt)).exists
    exact ⟨N, hN.le⟩
  choose Nsel hNsel using hex_sel
  let Nmax : ℕ := Finset.univ.sup Nsel + 1
  refine ⟨(Nmax : ℝ), by positivity, fun sel ↦ ?_⟩
  have hle : Nsel sel ≤ Nmax :=
    (Finset.le_sup (Finset.mem_univ sel)).trans (Nat.le_succ _)
  exact (hNsel sel).trans (measure_mono (inter_subset_inter_right _
    (closedBall_subset_closedBall (Nat.cast_le.mpr hle))))

private lemma region_subset_or_disjoint_convexHull_simplex {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_conv : Convex ℝ U)
    {f : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ}
    (hdisj_hyp : ∀ k : Fin (d + 1), Disjoint U {x | eval (f k) x = 0}) :
    U ⊆ (⋂ k : Fin (d + 1), {x | eval (f k) x ≤ 0}) ∨
      Disjoint U (⋂ k : Fin (d + 1), {x | eval (f k) x ≤ 0}) := by
  by_cases hall : ∀ (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)), x ∈ U → eval (f k) x ≤ 0
  · exact Or.inl fun x hx ↦ mem_iInter.mpr fun k ↦ hall k x hx
  · push Not at hall
    obtain ⟨k₀, x₀, hx₀U, hx₀_pos⟩ := hall
    right
    rw [Set.disjoint_left]
    intro x hxU hx_inter
    have hxk₀ : eval (f k₀) x ≤ 0 := mem_iInter.mp hx_inter k₀
    have hx_ne : eval (f k₀) x ≠ 0 := fun h0 ↦
      Set.disjoint_left.mp (hdisj_hyp k₀) hxU h0
    have hxk₀_neg : eval (f k₀) x < 0 := lt_of_le_of_ne hxk₀ hx_ne
    have hden_pos : 0 < eval (f k₀) x₀ - eval (f k₀) x := by linarith
    set t : ℝ := eval (f k₀) x₀ / (eval (f k₀) x₀ - eval (f k₀) x)
    have ht_nonneg : 0 ≤ t := div_nonneg hx₀_pos.le hden_pos.le
    have h1t_nonneg : 0 ≤ 1 - t := by
      have : 1 - t = (-eval (f k₀) x) / (eval (f k₀) x₀ - eval (f k₀) x) := by
        dsimp only [t]; field_simp [hden_pos.ne']; ring
      rw [this]
      exact div_nonneg (by linarith) hden_pos.le
    set z : EuclideanSpace ℝ (Fin d) := (1 - t) • x₀ + t • x
    have hzU : z ∈ U := hU_conv hx₀U hxU h1t_nonneg ht_nonneg (by ring)
    have hz0 : eval (f k₀) z = 0 := by
      dsimp only [z, t]
      rw [eval_convex_combo (f k₀) (by ring)]
      field_simp [hden_pos.ne']
      ring
    exact Set.disjoint_left.mp (hdisj_hyp k₀) hzU hz0

private lemma exists_simplex_halfspaces_sec4 {d : ℕ} (hd : 1 ≤ d)
    (Simp : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ f : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ,
      (∀ k, (f k).1 ≠ 0) ∧
      convexHull ℝ (Set.range Simp.points) = ⋂ k : Fin (d + 1), {x | eval (f k) x ≤ 0} := by
  obtain ⟨g, c, hEq⟩ := Convex.exists_halfspaces_eq_convexHull_simplex Simp
  refine ⟨fun k ↦ (g k, c k), fun k hk0 ↦ ?_, ?_⟩
  · have h0_mem : Simp.points 0 ∈ convexHull ℝ (Set.range Simp.points) :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have h0_le : ∀ j : Fin (d + 1), g j (Simp.points 0) ≤ c j := by
      intro j
      have hm := mem_iInter.mp (hEq ▸ h0_mem) j
      exact hm
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun v j ↦ g (k.succAbove j) v
        map_add' := fun u v ↦ by ext j; exact map_add _ u v
        map_smul' := fun r v ↦ by ext j; exact map_smul _ r v }
    have hex_ray : ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ∀ j : Fin (d + 1), g j v ≤ 0 := by
      by_cases hinj : Function.Injective L
      · have hsurj : Function.Surjective L :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (by rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_fin])).mp hinj
        obtain ⟨v, hv⟩ := hsurj (fun _ ↦ -1)
        refine ⟨v, fun hv0 ↦ ?_, fun j ↦ ?_⟩
        · have h0 := congrFun (hv0 ▸ map_zero L : L v = 0) ⟨0, hd⟩
          rw [hv] at h0
          norm_num at h0
        · by_cases hjk : j = k
          · subst hjk; dsimp only at hk0; simp [hk0]
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
            have hm := congrFun hv m
            change g (k.succAbove m) v = -1 at hm
            linarith
      · rw [injective_iff_map_eq_zero] at hinj
        push Not at hinj
        obtain ⟨v, hvL, hv0⟩ := hinj
        refine ⟨v, hv0, fun j ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk; dsimp only at hk0; simp [hk0]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
          have hm := congrFun hvL m
          change g (k.succAbove m) v = 0 at hm
          linarith
    obtain ⟨v, hv0, hgv⟩ := hex_ray
    have hray_sub : ∀ t : ℝ, 0 ≤ t →
        Simp.points 0 + t • v ∈ convexHull ℝ (Set.range Simp.points) := by
      intro t ht
      rw [hEq, mem_iInter]
      intro j
      change g j (Simp.points 0 + t • v) ≤ c j
      rw [map_add, map_smul, smul_eq_mul]
      nlinarith [h0_le j, hgv j]
    obtain ⟨R, hR⟩ :=
      ((Set.finite_range Simp.points).isCompact_convexHull (𝕜 := ℝ)).isBounded.subset_closedBall
        (Simp.points 0)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set t : ℝ := (|R| + 1) / ‖v‖
    have ht_nonneg : 0 ≤ t := by positivity
    have hmem := hR (hray_sub t ht_nonneg)
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_nonneg] at hmem
    have hval : t * ‖v‖ = |R| + 1 := div_mul_cancel₀ _ hv_pos.ne'
    linarith [le_abs_self R]
  · ext x
    rw [hEq]
    simp only [mem_iInter, mem_ofPred_eq, eval_def, sub_nonpos]

/-- **Sparsification lemma (Lemma 4.1).** Given positive integers `d, s, m`, there exist
`ε₀ > 0`, `α > 0`, and `M ≥ m` such that for every `0 < ε ≤ ε₀` and every `(M, 1, s, ε)`-rainbow
`(d + 1)`-tuple `ℱ`, there exist an `m`-element family `ℱ*` of convex sets in
`EuclideanSpace ℝ (Fin d)` no `s` of whose members share a point, and `m`-element subfamilies
`ℱ₂', …, ℱ_{d+1}'` of `ℱ₂, …, ℱ_{d+1}`, such that `(ℱ*, ℱ₂', …, ℱ_{d+1}')` is
`(m, α, s, ε)`-rainbow. -/
theorem exists_sparsify_rainbow {d s m : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∃ (ε₀ α : ℝ) (M : ℕ), 0 < ε₀ ∧ 0 < α ∧ m ≤ M ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {ℱ : Fin (d + 1) → Fin M → Set (EuclideanSpace ℝ (Fin d))},
          IsRainbowTuple 1 s ε ℱ →
          ∃ (ℱ_star : Fin m → Set (EuclideanSpace ℝ (Fin d)))
            (idx : Fin d → (Fin m ↪ Fin M)),
            (∀ I : Finset (Fin m), I.card = s → (⋂ j ∈ I, ℱ_star j) = ∅) ∧
            IsRainbowTuple α s ε
              (Fin.cases ℱ_star (fun k j ↦ ℱ k.succ (idx k j))) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let numPairs : ℕ := m.choose s
  let numHyps : ℕ := numPairs * (d + 1)
  let q_bound : ℕ := (numHyps + 1) ^ d + 1
  have hq_pos : 1 ≤ q_bound := Nat.le_add_left 1 _
  set ε₀ : ℝ := 1 / (4 * ((numPairs : ℝ) + 1) * ((d : ℝ) ^ d))
  set α : ℝ := 1 / (4 * (q_bound : ℝ))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hα_pos : 0 < α := by positivity
  obtain ⟨M₀, hM₀_ge1, hRam⟩ :=
    exists_monochromatic_complete_partite_of_card_le.{0, 0} hd hm (Nat.pow_pos hq_pos)
  let M : ℕ := max M₀ m
  have hmM : m ≤ M := le_max_right M₀ m
  have hM_ge1 : 1 ≤ M := hm.trans hmM
  refine ⟨ε₀, α, M, hε₀_pos, hα_pos, hmM, fun {ε} hε_pos hε_le {ℱ} hRain ↦ ?_⟩
  obtain ⟨hconv, h1_vol, hs_vol⟩ := hRain
  obtain ⟨R, hR_pos, hball_half⟩ := exists_ball_truncate_half_volume hM_ge1 ℱ
    (fun sel ↦ by simpa using h1_vol sel)
  let B₀ : Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ ℱ 0 (Fin.castLE hmM j) ∩ closedBall 0 R
  have hB₀_conv : ∀ j : Fin m, Convex ℝ (B₀ j) :=
    fun j ↦ (hconv 0 _).inter (convex_closedBall 0 R)
  let S_idx : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard s
  have hS_idx_card : #S_idx = numPairs := by
    simp [S_idx, numPairs, Finset.card_powersetCard]
  have hex_simp : ∀ I : S_idx,
      ∃ (Simp : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
        (f : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ),
        (⋂ j ∈ I.1, B₀ j) ⊆ convexHull ℝ (Set.range Simp.points) ∧
        volume (convexHull ℝ (Set.range Simp.points)) ≤ ENNReal.ofReal ((d : ℝ) ^ d * ε) ∧
        (∀ k, (f k).1 ≠ 0) ∧
        convexHull ℝ (Set.range Simp.points) =
          ⋂ k : Fin (d + 1), {x | eval (f k) x ≤ 0} := by
    intro I
    have hI_card : I.1.card = s := (Finset.mem_powersetCard.mp I.2).2
    obtain ⟨j₀, hj₀⟩ : I.1.Nonempty := Finset.card_pos.mp (by omega)
    have hKI_conv : Convex ℝ (⋂ j ∈ I.1, B₀ j) := convex_iInter₂ fun j _ ↦ hB₀_conv j
    have hKI_bdd : Bornology.IsBounded (⋂ j ∈ I.1, B₀ j) :=
      isBounded_closedBall.subset ((iInter₂_subset j₀ hj₀).trans inter_subset_right)
    have hKI_vol : volume (⋂ j ∈ I.1, B₀ j) ≤ ENNReal.ofReal ε := by
      calc volume (⋂ j ∈ I.1, B₀ j)
          ≤ volume (⋂ j ∈ I.1, ℱ 0 (Fin.castLE hmM j)) :=
            measure_mono (iInter₂_mono fun j _ ↦ inter_subset_left)
        _ = volume (⋂ l ∈ I.1.image (Fin.castLE hmM), ℱ 0 l) := by
            rw [Finset.set_biInter_finset_image]
        _ ≤ ENNReal.ofReal ε := by
            refine hs_vol 0 (I.1.image (Fin.castLE hmM)) ?_
            rw [Finset.card_image_of_injective _ (Fin.castLE_injective hmM), hI_card]
    obtain ⟨Simp, hsub, hvol⟩ :=
      exists_simplex_containing_of_isBounded_volume_le hd hKI_conv hKI_bdd hε_pos hKI_vol
    obtain ⟨f, hf_ne, hf_eq⟩ := exists_simplex_halfspaces_sec4 hd Simp
    exact ⟨Simp, f, hsub, hvol, hf_ne, hf_eq⟩
  choose Simp fSimp hSimp_sub hSimp_vol hfSimp_ne hfSimp_eq using hex_simp
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ I : S_idx, convexHull ℝ (Set.range (Simp I).points)
  have hS_vol : volume S ≤ ENNReal.ofReal (1 / 4) := by
    have hsum : volume S ≤ ∑ I : S_idx, volume (convexHull ℝ (Set.range (Simp I).points)) :=
      measure_iUnion_fintype_le volume fun I : S_idx ↦ convexHull ℝ (Set.range (Simp I).points)
    calc volume S
        ≤ ∑ _I : S_idx, ENNReal.ofReal ((d : ℝ) ^ d * ε) :=
          hsum.trans (Finset.sum_le_sum fun I _ ↦ hSimp_vol I)
      _ = ENNReal.ofReal ((numPairs : ℝ) * ((d : ℝ) ^ d * ε)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS_idx_card, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hd_pow_pos : 0 < (d : ℝ) ^ d := pow_pos hd_pos d
          have h1 : (numPairs : ℝ) * ((d : ℝ) ^ d * ε) ≤
              ((numPairs : ℝ) + 1) * ((d : ℝ) ^ d * ε₀) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hε_le hd_pow_pos.le)
              (by positivity) (by positivity)
          have h2 : ((numPairs : ℝ) + 1) * ((d : ℝ) ^ d * ε₀) = 1 / 4 := by
            dsimp only [ε₀]
            have hp : (0 : ℝ) < (numPairs : ℝ) + 1 := by positivity
            field_simp [hp.ne', hd_pow_pos.ne']
          linarith
  let eIdx : Fin numPairs ≃ S_idx := (finCongr hS_idx_card.symm).trans S_idx.equivFin.symm
  let eHyp : Fin numHyps ≃ S_idx × Fin (d + 1) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr eIdx (Equiv.refl _))
  let A : Fin numHyps → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ :=
    fun idx ↦ fSimp (eHyp idx).1 (eHyp idx).2
  have hA_ne : ∀ idx : Fin numHyps, (A idx).1 ≠ 0 :=
    fun idx ↦ hfSimp_ne (eHyp idx).1 (eHyp idx).2
  have hReg_card : Fintype.card (FaceOfDim A d) ≤ q_bound :=
    (card_regions_le_add_one_pow A).trans (Nat.le_succ _)
  have hReg_dichotomy : ∀ Reg : FaceOfDim A d, Reg.1.1 ⊆ S ∨ Disjoint Reg.1.1 S := by
    intro Reg
    by_cases hexI : ∃ I : S_idx, Reg.1.1 ⊆ convexHull ℝ (Set.range (Simp I).points)
    · obtain ⟨I, hI⟩ := hexI
      exact Or.inl (hI.trans
        (subset_iUnion (fun J : S_idx ↦ convexHull ℝ (Set.range (Simp J).points)) I))
    · push Not at hexI
      right
      rw [Set.disjoint_iUnion_right]
      intro I
      rw [hfSimp_eq I]
      have hsub_or_disj := region_subset_or_disjoint_convexHull_simplex
        (convex_coe_faceOfDim_top Reg)
        (fun k ↦ by
          have hpre := disjoint_hyperplane_of_faceOfDim_top hA_ne Reg (eHyp.symm (I, k))
          simpa [A] using hpre)
      refine hsub_or_disj.resolve_left fun hsub ↦ hexI I ?_
      rwa [hfSimp_eq I]
  let DisjRegs : Finset (FaceOfDim A d) :=
    Finset.univ.filter fun Reg ↦ Disjoint Reg.1.1 S
  have hex_reg : ∀ (j : Fin m) (sel : Fin d → Fin M),
      ∃ Reg ∈ DisjRegs,
        ENNReal.ofReal α ≤
          volume ((B₀ j ∩ ⋂ k : Fin d, ℱ k.succ (sel k)) ∩ Reg.1.1) := by
    intro j sel
    let selFull : Fin (d + 1) → Fin M := Fin.cases (Fin.castLE hmM j) sel
    have hX_eq : B₀ j ∩ ⋂ k : Fin d, ℱ k.succ (sel k) =
        (⋂ i : Fin (d + 1), ℱ i (selFull i)) ∩ closedBall 0 R := by
      ext x
      simp only [B₀, selFull, Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ,
        mem_inter_iff, mem_iInter]
      tauto
    set X := B₀ j ∩ ⋂ k : Fin d, ℱ k.succ (sel k)
    have hX_vol : ENNReal.ofReal (1 / 2) ≤ volume X := by
      rw [hX_eq]; exact hball_half selFull
    have hX_sdiff : ENNReal.ofReal (1 / 4) ≤ volume (X \ S) := by
      have hS_null : NullMeasurableSet S volume :=
        MeasurableSet.nullMeasurableSet (MeasurableSet.iUnion fun I ↦
          ((Set.finite_range (Simp I).points).isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet)
      have hadd := measure_inter_add_sdiff₀ X hS_null
      have h14 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num
      have hle_sum : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) ≤
          volume (X \ S) + ENNReal.ofReal (1 / 4) := by
        calc ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4)
            = ENNReal.ofReal (1 / 2) := h14
          _ ≤ volume X := hX_vol
          _ = volume (X ∩ S) + volume (X \ S) := hadd.symm
          _ ≤ volume S + volume (X \ S) := by gcongr; exact inter_subset_right
          _ ≤ ENNReal.ofReal (1 / 4) + volume (X \ S) := by gcongr
          _ = volume (X \ S) + ENNReal.ofReal (1 / 4) := add_comm _ _
      exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle_sum
    have hXS_sub : X \ S ⊆ (⋃ Reg ∈ DisjRegs, X ∩ Reg.1.1) ∪ (⋃ Reg : FaceOfDim A d, Reg.1.1)ᶜ := by
      intro x ⟨hxX, hxS⟩
      by_cases hunion : x ∈ ⋃ Reg : FaceOfDim A d, Reg.1.1
      · left
        obtain ⟨Reg, hxReg⟩ := mem_iUnion.mp hunion
        refine mem_iUnion₂.mpr ⟨Reg, Finset.mem_filter.mpr ⟨Finset.mem_univ Reg, ?_⟩, hxX, hxReg⟩
        exact (hReg_dichotomy Reg).resolve_left fun hsub ↦ hxS (hsub hxReg)
      · exact Or.inr hunion
    have hXS_le_sum : volume (X \ S) ≤ ∑ Reg ∈ DisjRegs, volume (X ∩ Reg.1.1) := by
      calc volume (X \ S)
          ≤ volume ((⋃ Reg ∈ DisjRegs, X ∩ Reg.1.1) ∪ (⋃ Reg : FaceOfDim A d, Reg.1.1)ᶜ) :=
            measure_mono hXS_sub
        _ ≤ volume (⋃ Reg ∈ DisjRegs, X ∩ Reg.1.1) + volume ((⋃ Reg : FaceOfDim A d, Reg.1.1)ᶜ) :=
            measure_union_le _ _
        _ = volume (⋃ Reg ∈ DisjRegs, X ∩ Reg.1.1) := by
            rw [volume_compl_iUnion_faceOfDim_top hA_ne, add_zero]
        _ ≤ ∑ Reg ∈ DisjRegs, volume (X ∩ Reg.1.1) := measure_biUnion_finset_le _ _
    have hDisj_ne : DisjRegs.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hXS_le_sum
      exact not_lt_of_ge (hX_sdiff.trans hXS_le_sum) (ENNReal.ofReal_pos.mpr (by norm_num))
    by_contra hnone
    push Not at hnone
    obtain ⟨Reg₀, hReg₀⟩ := hDisj_ne
    have hsum_lt : ∑ Reg ∈ DisjRegs, volume (X ∩ Reg.1.1) <
        ∑ _Reg ∈ DisjRegs, ENNReal.ofReal α := by
      rw [← Finset.add_sum_erase DisjRegs _ hReg₀,
        ← Finset.add_sum_erase DisjRegs (fun _ ↦ ENNReal.ofReal α) hReg₀]
      refine ENNReal.add_lt_add_of_lt_of_le
        (ENNReal.sum_ne_top.mpr fun _ hmem ↦ (hnone _ (Finset.mem_of_mem_erase hmem)).ne_top)
        (hnone Reg₀ hReg₀)
        (Finset.sum_le_sum fun Reg hReg ↦ (hnone Reg (Finset.mem_of_mem_erase hReg)).le)
    have hcard_le : (#DisjRegs : ℝ) ≤ (q_bound : ℝ) := by
      exact_mod_cast (Finset.card_le_univ DisjRegs).trans hReg_card
    have hbound_le : ∑ _Reg ∈ DisjRegs, ENNReal.ofReal α ≤ ENNReal.ofReal (1 / 4) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (#DisjRegs : ℝ) * α ≤ (q_bound : ℝ) * α :=
            mul_le_mul_of_nonneg_right hcard_le hα_pos.le
        _ = 1 / 4 := by dsimp only [α]; field_simp [(by positivity : (0 : ℝ) < q_bound).ne']
    exact not_lt_of_ge hX_sdiff (hXS_le_sum.trans_lt (hsum_lt.trans_le hbound_le))
  have hReg_ne : Nonempty (FaceOfDim A d) := by
    obtain ⟨Reg, _, _⟩ := hex_reg ⟨0, hm⟩ (fun _ ↦ ⟨0, hM_ge1⟩)
    exact ⟨Reg⟩
  choose regPick hreg_disj hreg_vol using hex_reg
  let col : (Fin d → Fin M) → (Fin m → FaceOfDim A d) :=
    fun sel j ↦ regPick j sel
  have hC_card : Fintype.card (Fin m → FaceOfDim A d) ≤ q_bound ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left hReg_card m
  obtain ⟨c_star, B_sub, -, hB_card, hB_mono⟩ :=
    hRam (V := Fin M) (C := Fin m → FaceOfDim A d) hC_card
      (fun _ ↦ Finset.univ) col (fun _ ↦ by simp [M])
  have hB_ne : ∀ k : Fin d, (B_sub k).Nonempty :=
    fun k ↦ Finset.card_pos.mp (by rw [hB_card k]; omega)
  let sel₀ : Fin d → Fin M := fun k ↦ (hB_ne k).choose
  have hsel₀_mem : ∀ k : Fin d, sel₀ k ∈ B_sub k := fun k ↦ (hB_ne k).choose_spec
  have hc_star_eq : c_star = col sel₀ := (hB_mono sel₀ hsel₀_mem).symm
  have hc_disj : ∀ j : Fin m, Disjoint (c_star j).1.1 S := by
    intro j
    rw [hc_star_eq]
    exact (Finset.mem_filter.mp (hreg_disj j sel₀)).2
  let idx : Fin d → (Fin m ↪ Fin M) := fun k ↦
    ⟨fun j ↦ ((B_sub k).equivFin.symm ⟨j, by rw [hB_card k]; exact j.2⟩).1,
      fun j₁ j₂ hEq ↦ by
        have hsub : (B_sub k).equivFin.symm ⟨j₁, by rw [hB_card k]; exact j₁.2⟩ =
            (B_sub k).equivFin.symm ⟨j₂, by rw [hB_card k]; exact j₂.2⟩ := Subtype.ext hEq
        have hfin : (⟨j₁, by rw [hB_card k]; exact j₁.2⟩ : Fin #(B_sub k)) =
            ⟨j₂, by rw [hB_card k]; exact j₂.2⟩ := ((B_sub k).equivFin.symm).injective hsub
        exact Fin.ext (congrArg (Fin.val : Fin #(B_sub k) → ℕ) hfin)⟩
  have hidx_mem : ∀ (k : Fin d) (j : Fin m), idx k j ∈ B_sub k :=
    fun k j ↦ ((B_sub k).equivFin.symm ⟨j, by rw [hB_card k]; exact j.2⟩).2
  let ℱ_star : Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ B₀ j ∩ (c_star j).1.1
  refine ⟨ℱ_star, idx, ?_, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨j₀, hj₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
    let I_sub : S_idx := ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    have hx_KI : x ∈ ⋂ j ∈ I_sub.1, B₀ j := mem_iInter₂.mpr fun j hj ↦ (hx j hj).1
    have hx_S : x ∈ S := mem_iUnion.mpr ⟨I_sub, hSimp_sub I_sub hx_KI⟩
    have hx_reg : x ∈ (c_star j₀).1.1 := (hx j₀ hj₀).2
    exact Set.disjoint_left.mp (hc_disj j₀) hx_reg hx_S
  · intro i j
    refine Fin.cases ?_ ?_ i
    · exact (hB₀_conv j).inter (convex_coe_faceOfDim_top (c_star j))
    · intro k
      exact hconv k.succ (idx k j)
  · intro sel
    let sel_d : Fin d → Fin M := fun k ↦ idx k (sel k.succ)
    have hsel_d_mem : ∀ k : Fin d, sel_d k ∈ B_sub k := fun k ↦ hidx_mem k (sel k.succ)
    have hcol_eq : col sel_d (sel 0) = c_star (sel 0) :=
      congrFun (hB_mono sel_d hsel_d_mem) (sel 0)
    have hinter_eq : (⋂ i : Fin (d + 1),
        Fin.cases ℱ_star (fun k j ↦ ℱ k.succ (idx k j)) i (sel i)) =
        (B₀ (sel 0) ∩ ⋂ k : Fin d, ℱ k.succ (sel_d k)) ∩ (c_star (sel 0)).1.1 := by
      ext x
      simp only [ℱ_star, sel_d, Fin.forall_fin_succ, Fin.cases_zero, Fin.cases_succ,
        mem_inter_iff, mem_iInter]
      tauto
    rw [hinter_eq, ← hcol_eq]
    exact hreg_vol (sel 0) sel_d
  · intro i I hI
    refine Fin.cases ?_ ?_ i
    · have hemp : (⋂ j ∈ I, ℱ_star j) = ∅ := by
        obtain ⟨j₀, hj₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
        let I_sub : S_idx := ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩
        ext x
        simp only [mem_iInter, mem_empty_iff_false, iff_false]
        intro hx
        have hx_KI : x ∈ ⋂ j ∈ I_sub.1, B₀ j := mem_iInter₂.mpr fun j hj ↦ (hx j hj).1
        exact Set.disjoint_left.mp (hc_disj j₀) (hx j₀ hj₀).2
          (mem_iUnion.mpr ⟨I_sub, hSimp_sub I_sub hx_KI⟩)
      simp only [Fin.cases_zero]
      rw [hemp, measure_empty]
      exact zero_le
    · intro k
      have hbi : (⋂ j ∈ I, ℱ k.succ (idx k j)) = ⋂ l ∈ I.image (idx k), ℱ k.succ l := by
        rw [Finset.set_biInter_finset_image]
      simp only [Fin.cases_succ]
      rw [hbi]
      refine hs_vol k.succ (I.image (idx k)) ?_
      rw [Finset.card_image_of_injective _ (idx k).injective, hI]

/-! ### 3. Weak Quantitative Colorful Helly Theorem (Lemma 4.2) -/

private def swapZero {d : ℕ} (p : Fin (d + 1)) : Fin (d + 1) ≃ Fin (d + 1) where
  toFun i := if i = 0 then p else if i = p then 0 else i
  invFun i := if i = 0 then p else if i = p then 0 else i
  left_inv i := by
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hp : i = p
      · subst hp; simp [h0]
      · simp [h0, hp]
  right_inv i := by
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hp : i = p
      · subst hp; simp [h0]
      · simp [h0, hp]

private lemma exists_sparsify_rainbow_at {d s m : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (p : Fin (d + 1)) :
    ∃ (ε₀ α : ℝ) (M : ℕ), 0 < ε₀ ∧ 0 < α ∧ m ≤ M ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {ℱ : Fin (d + 1) → Fin M → Set (EuclideanSpace ℝ (Fin d))},
          IsRainbowTuple 1 s ε ℱ →
          ∃ ℱ' : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d)),
            (∀ I : Finset (Fin m), I.card = s → (⋂ j ∈ I, ℱ' p j) = ∅) ∧
            (∀ (i : Fin (d + 1)), i ≠ p → ∃ f : Fin m ↪ Fin M, ∀ j, ℱ' i j = ℱ i (f j)) ∧
            IsRainbowTuple α s ε ℱ' := by
  obtain ⟨ε₀, α, M, hε₀, hα, hmM, hsp⟩ := exists_sparsify_rainbow hd hs hm
  refine ⟨ε₀, α, M, hε₀, hα, hmM, fun {ε} hε_pos hε_le {ℱ} hRain ↦ ?_⟩
  let σ := swapZero p
  have hRain_σ : IsRainbowTuple 1 s ε (fun i ↦ ℱ (σ i)) := by
    refine ⟨fun i j ↦ hRain.1 (σ i) j, fun sel ↦ ?_, fun i I hI ↦ hRain.2.2 (σ i) I hI⟩
    have heq : (⋂ i : Fin (d + 1), ℱ (σ i) (sel i)) =
        ⋂ i : Fin (d + 1), ℱ i (sel (σ.symm i)) := by
      ext x
      simp only [mem_iInter]
      exact ⟨fun h i ↦ by simpa using h (σ.symm i),
        fun h i ↦ by have hi := h (σ i); rwa [Equiv.symm_apply_apply] at hi⟩
    rw [heq]
    exact hRain.2.1 _
  obtain ⟨ℱ_star, idx, hemp_star, hRain'⟩ := hsp hε_pos hε_le hRain_σ
  let G : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    Fin.cases ℱ_star (fun k j ↦ ℱ (σ k.succ) (idx k j))
  let ℱ' : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ G (σ.symm i)
  have hσp : σ.symm p = 0 := by
    by_cases hp0 : p = 0
    · subst hp0; simp [σ, swapZero]
    · simp [σ, swapZero, hp0]
  refine ⟨ℱ', ?_, ?_, ?_⟩
  · intro I hI
    simpa [ℱ', hσp, G] using hemp_star I hI
  · intro i hip
    have hne0 : σ.symm i ≠ 0 := fun h0 ↦ hip (σ.symm.injective (h0.trans hσp.symm))
    let k : Fin d := (σ.symm i).pred hne0
    have hk_succ : k.succ = σ.symm i := Fin.succ_pred _ hne0
    have hσ_succ : σ k.succ = i := by rw [hk_succ, Equiv.apply_symm_apply]
    refine ⟨idx k, fun j ↦ ?_⟩
    change G (σ.symm i) j = ℱ i (idx k j)
    rw [← hk_succ]
    simp [G, hσ_succ]
  · refine ⟨fun i j ↦ hRain'.1 (σ.symm i) j, fun sel ↦ ?_, fun i I hI ↦ hRain'.2.2 (σ.symm i) I hI⟩
    have heq : (⋂ i : Fin (d + 1), ℱ' i (sel i)) =
        ⋂ i : Fin (d + 1), G i (sel (σ i)) := by
      ext x
      simp only [ℱ', mem_iInter]
      exact ⟨fun h i ↦ by simpa using h (σ i),
        fun h i ↦ by have hi := h (σ.symm i); rwa [Equiv.apply_symm_apply] at hi⟩
    rw [heq]
    exact hRain'.2.1 _

/-- **Weak Quantitative Colorful Helly theorem (Lemma 4.2).** Given positive integers `d` and `s`,
there exist `N ≥ s` and `δ > 0` such that no `(m, 1, s, δ)`-rainbow `(d + 1)`-tuple exists in
`EuclideanSpace ℝ (Fin d)` for `m ≥ N`. -/
theorem weak_quantitative_colorful_helly {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    ∃ (N : ℕ) (δ : ℝ), s ≤ N ∧ 0 < δ ∧
      ∀ {m : ℕ} {ℱ : Fin (d + 1) → Fin m → Set (EuclideanSpace ℝ (Fin d))},
        IsRainbowTuple 1 s δ ℱ → m < N := by
  classical
  have hstep : ∀ (r : ℕ) (hr : r ≤ d + 1),
      ∃ (Nr : ℕ) (δr : ℝ), s ≤ Nr ∧ 0 < δr ∧
        ∀ (ℱ : Fin (d + 1) → Fin Nr → Set (EuclideanSpace ℝ (Fin d))),
          IsRainbowTuple 1 s δr ℱ →
          ∃ ℱ' : Fin (d + 1) → Fin s → Set (EuclideanSpace ℝ (Fin d)),
            (∀ i j, Convex ℝ (ℱ' i j)) ∧
            (∀ (i : Fin (d + 1)), r ≤ (i : ℕ) → ∃ (f : Fin s ↪ Fin Nr)
              (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
              ∀ j : Fin s, ℱ' i j = e '' ℱ i (f j)) ∧
            (∀ (i : Fin (d + 1)), (i : ℕ) < r → (⋂ j : Fin s, ℱ' i j) = ∅) ∧
            (∀ sel : Fin (d + 1) → Fin s, (⋂ i, ℱ' i (sel i)).Nonempty) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨s, 1, le_rfl, zero_lt_one, fun ℱ hRain ↦
        ⟨ℱ, hRain.1, fun i _ ↦ ⟨Function.Embedding.refl (Fin s), AffineEquiv.refl ℝ _,
          fun j ↦ by simp⟩, fun i hi ↦ by omega, fun sel ↦ ?_⟩⟩
      have hpos : (0 : ℝ≥0∞) < volume (⋂ i, ℱ i (sel i)) :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr zero_lt_one) (hRain.2.1 sel)
      exact nonempty_of_measure_ne_zero hpos.ne'
    | succ r ih =>
      intro hr
      obtain ⟨Nr, δr, hsNr, hδr_pos, hIH⟩ := ih (Nat.le_of_succ_le hr)
      let p : Fin (d + 1) := ⟨r, hr⟩
      obtain ⟨ε₀, α, M, hε₀_pos, hα_pos, hNrM, hsp⟩ :=
        exists_sparsify_rainbow_at hd hs (hs.trans hsNr) p
      let δ_next : ℝ := min ε₀ (δr * α)
      have hδ_next_pos : 0 < δ_next := lt_min hε₀_pos (mul_pos hδr_pos hα_pos)
      refine ⟨M, δ_next, hsNr.trans hNrM, hδ_next_pos, fun ℱ hRain ↦ ?_⟩
      obtain ⟨ℱ₁, hemp_p, hsub₁, hRain_α⟩ := hsp hδ_next_pos (min_le_left _ _) hRain
      let scale : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
        AffineEquiv.homothetyUnitsMulHom 0
          (Units.mk0 (α ^ (-(d : ℝ)⁻¹)) (Real.rpow_pos_of_pos hα_pos _).ne')
      have hscale_det : |LinearMap.det scale.linear.toLinearMap| = α⁻¹ := by
        have hlin : scale.linear.toLinearMap = (α ^ (-(d : ℝ)⁻¹)) • LinearMap.id := by
          ext x k
          have h1 : scale.linear x = scale (x + 0) - scale 0 := by
            have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h
            exact eq_sub_of_add_eq h.symm
          change (scale.linear x) k = (α ^ (-(d : ℝ)⁻¹)) * x k
          rw [h1, add_zero]; simp [scale, AffineMap.homothety_apply]
        rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
          abs_of_pos (pow_pos (Real.rpow_pos_of_pos hα_pos _) d), ← Real.rpow_natCast,
          ← Real.rpow_mul hα_pos.le, neg_mul,
          inv_mul_cancel₀ (Nat.cast_pos.mpr hd).ne', Real.rpow_neg_one]
      have hscale_vol (S : Set (EuclideanSpace ℝ (Fin d))) :
          volume (scale '' S) = ENNReal.ofReal α⁻¹ * volume S := by
        have himg : scale '' S = scale 0 +ᵥ (scale.linear.toLinearMap '' S) := by
          ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, hx, rfl⟩
            refine ⟨scale.linear x, ⟨x, hx, rfl⟩, ?_⟩
            have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
            rw [h, add_comm]
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
            rw [h, add_comm]; rfl
        rw [himg, measure_vadd, Measure.addHaar_image_linearMap, hscale_det]
      let ℱ_scaled : Fin (d + 1) → Fin Nr → Set (EuclideanSpace ℝ (Fin d)) :=
        fun i j ↦ scale '' ℱ₁ i j
      have hRain_scaled : IsRainbowTuple 1 s δr ℱ_scaled := by
        refine ⟨fun i j ↦ (hRain_α.1 i j).affine_image scale.toAffineMap, fun sel ↦ ?_,
          fun i I hI ↦ ?_⟩
        · have himg_inter : (⋂ i : Fin (d + 1), scale '' ℱ₁ i (sel i)) =
              scale '' (⋂ i : Fin (d + 1), ℱ₁ i (sel i)) :=
            (Set.image_iInter scale.bijective _).symm
          rw [himg_inter, hscale_vol]
          calc ENNReal.ofReal 1 = ENNReal.ofReal α⁻¹ * ENNReal.ofReal α := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le),
                  inv_mul_cancel₀ hα_pos.ne', ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal α⁻¹ * volume (⋂ i : Fin (d + 1), ℱ₁ i (sel i)) :=
                mul_le_mul_of_nonneg_left (hRain_α.2.1 sel) zero_le
        · have himg_biInter : (⋂ j ∈ I, scale '' ℱ₁ i j) = scale '' (⋂ j ∈ I, ℱ₁ i j) := by
            ext x
            simp only [mem_iInter, mem_image]
            refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ j hj ↦ ⟨y, hy j hj, hyx⟩⟩
            by_cases hIne : I.Nonempty
            · obtain ⟨j₀, hj₀⟩ := hIne
              obtain ⟨y, hy₀, rfl⟩ := h j₀ hj₀
              refine ⟨y, fun j hj ↦ ?_, rfl⟩
              obtain ⟨y', hy', heq⟩ := h j hj
              exact scale.injective heq ▸ hy'
            · rw [Finset.not_nonempty_iff_eq_empty] at hIne
              subst hIne
              obtain ⟨y, hy⟩ := scale.surjective x
              exact ⟨y, by simp, hy⟩
          rw [himg_biInter, hscale_vol]
          have hvol_le : volume (⋂ j ∈ I, ℱ₁ i j) ≤ ENNReal.ofReal (δr * α) :=
            (hRain_α.2.2 i I hI).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
          calc ENNReal.ofReal α⁻¹ * volume (⋂ j ∈ I, ℱ₁ i j)
              ≤ ENNReal.ofReal α⁻¹ * ENNReal.ofReal (δr * α) :=
                mul_le_mul_of_nonneg_left hvol_le zero_le
            _ = ENNReal.ofReal δr := by
                rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hα_pos.le)]
                congr 1
                field_simp [hα_pos.ne']
      obtain ⟨ℱ₂, hconv₂, hsub₂, hemp_lt_r, hne_sel⟩ := hIH ℱ_scaled hRain_scaled
      refine ⟨ℱ₂, hconv₂, ?_, ?_, hne_sel⟩
      · intro i hi_ge
        have hip : i ≠ p := fun h ↦ by subst h; dsimp [p] at hi_ge; omega
        obtain ⟨f, e, hf⟩ := hsub₂ i (Nat.le_of_succ_le hi_ge)
        obtain ⟨g, hg⟩ := hsub₁ i hip
        refine ⟨f.trans g, scale.trans e, fun j ↦ ?_⟩
        rw [hf j]
        ext x
        simp [ℱ_scaled, hg, AffineEquiv.trans_apply]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq_r
        · exact hemp_lt_r i hlt
        · have hip : i = p := Fin.ext heq_r
          subst hip
          obtain ⟨f, e, hf⟩ := hsub₂ p le_rfl
          have hcard_eq : #(Finset.univ.image f) = s := by
            rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
          have hsub_inter :
              (⋂ j : Fin s, ℱ₂ p j) ⊆ (scale.trans e) '' (⋂ l ∈ Finset.univ.image f, ℱ₁ p l) := by
            rintro x hx
            have hx0 : x ∈ ℱ₂ p ⟨0, hs⟩ := mem_iInter.mp hx ⟨0, hs⟩
            rw [hf ⟨0, hs⟩] at hx0
            obtain ⟨_, ⟨y, hy₀, rfl⟩, rfl⟩ := hx0
            refine ⟨y, mem_iInter₂.mpr fun l hl ↦ ?_, rfl⟩
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hl
            have hxj := mem_iInter.mp hx j
            rw [hf j] at hxj
            obtain ⟨w, ⟨y', hy', hyeq⟩, heq⟩ := hxj
            have hweq : w = scale y := e.injective heq
            exact scale.injective (hyeq.trans hweq) ▸ hy'
          rw [hemp_p _ hcard_eq, image_empty, subset_empty_iff] at hsub_inter
          exact hsub_inter
  obtain ⟨N, δ, hsN, hδ_pos, hAll⟩ := hstep (d + 1) le_rfl
  refine ⟨N, δ, hsN, hδ_pos, fun {m} {ℱ} hRain ↦ ?_⟩
  by_contra hNm
  push Not at hNm
  let ℱ_sub : Fin (d + 1) → Fin N → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i j ↦ ℱ i (Fin.castLE hNm j)
  have hRain_sub : IsRainbowTuple 1 s δ ℱ_sub :=
    ⟨fun i j ↦ hRain.1 i _, fun sel ↦ hRain.2.1 _, fun i I hI ↦ by
      have hbi : (⋂ j ∈ I, ℱ i (Fin.castLE hNm j)) =
          ⋂ l ∈ I.image (Fin.castLE hNm), ℱ i l := by
        rw [Finset.set_biInter_finset_image]
      rw [hbi]
      refine hRain.2.2 i (I.image (Fin.castLE hNm)) ?_
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hNm), hI]⟩
  obtain ⟨ℱ_final, hconv_final, -, hemp_all, hne_sel⟩ := hAll ℱ_sub hRain_sub
  let 𝒞 : Fin (d + 1) → Finset (Set (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ Finset.univ.image (ℱ_final i)
  have h𝒞_conv : ∀ i : Fin (d + 1), ∀ A ∈ 𝒞 i, Convex ℝ A := by
    intro i A hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hA
    exact hconv_final i j
  have h𝒞_rain : ∀ A : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, A i ∈ 𝒞 i) → (⋂ i, A i).Nonempty := by
    intro A hA
    choose sel hsel using fun i ↦ Finset.mem_image.mp (hA i)
    have heq : (⋂ i : Fin (d + 1), A i) = ⋂ i : Fin (d + 1), ℱ_final i (sel i) :=
      iInter_congr fun i ↦ (hsel i).2.symm
    rw [heq]
    exact hne_sel sel
  obtain ⟨i₀, x₀, hx₀⟩ := colorful_helly_finset h𝒞_conv h𝒞_rain
  have hemp := hemp_all i₀ (i₀.2)
  have hx₀_all : x₀ ∈ ⋂ j : Fin s, ℱ_final i₀ j :=
    mem_iInter.mpr fun j ↦ mem_iInter₂.mp hx₀ (ℱ_final i₀ j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [hemp] at hx₀_all
  exact hx₀_all

/-! ### 4. Quantitative Fractional Helly Theorem for `(d + 1)`-Tuples (Theorem 1.2) -/

private lemma ncard_good_succ_eq_card_filter {d n k : ℕ}
    (F : Fin n → Set (EuclideanSpace ℝ (Fin d))) :
    (Set.ncard {I : Finset (Fin n) | I.card = k ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) =
      (#(((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))) : ℝ) := by
  classical
  have hset : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i)) : Set (Finset (Fin n))) =
      {I : Finset (Fin n) | I.card = k ∧ 1 ≤ volume (⋂ i ∈ I, F i)} := by
    ext I; simp [Finset.mem_powersetCard]
  rw [← hset, Set.ncard_coe_finset]

/-- **Quantitative Fractional Helly theorem for `(d + 1)`-tuples (Theorem 1.2, indexed form).**
For every `1 ≤ d`, there exists `v > 0`, and for every `α ∈ Set.Ioo (0 : ℝ) 1`, there exists
`β > 0` such that for every `n ≥ d + 1` and every `n`-family `F` of convex sets in
`EuclideanSpace ℝ (Fin d)` having at least `α * n.choose (d + 1)` subfamilies of size `d + 1`
with intersection volume at least `1`, there exists `S : Finset (Fin n)` with `β * n ≤ #S` and
`ENNReal.ofReal v ≤ volume (⋂ i ∈ S, F i)`. -/
theorem quantitative_fractional_helly_succ {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ β : ℝ, 0 < β ∧
          ∀ {n : ℕ}, d + 1 ≤ n → ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
            (∀ i, Convex ℝ (F i)) →
            α * (n.choose (d + 1) : ℝ) ≤
              (Set.ncard {I : Finset (Fin n) |
                I.card = d + 1 ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) →
            ∃ S : Finset (Fin n), β * (n : ℝ) ≤ (#S : ℝ) ∧
              ENNReal.ofReal v ≤ volume (⋂ i ∈ S, F i) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨N, δ, hsN, hδ_pos, hQCFH⟩ := weak_quantitative_colorful_helly hd (s := 2 * d) (by omega)
  obtain ⟨c₀, hc₀_pos, hQFH2d⟩ := quantitative_fractional_helly_two_mul hd
  let v : ℝ := min δ 1 * (d : ℝ) ^ (-(5 : ℝ) * d)
  have hv_pos : 0 < v := mul_pos (lt_min hδ_pos zero_lt_one) (Real.rpow_pos_of_pos hd_pos _)
  have hv_le1 : v ≤ 1 := by
    have hpow_le : (d : ℝ) ^ (-(5 : ℝ) * d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hd1 (by nlinarith)
    calc v ≤ 1 * (d : ℝ) ^ (-(5 : ℝ) * d) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hd_pos _).le
      _ ≤ 1 := by linarith
  refine ⟨v, hv_pos, fun {α} hα ↦ ?_⟩
  obtain ⟨γ, n₀, hγ_pos, hn₀_pos, hSat⟩ :=
    exists_supersaturation_fin (h := d + 1) (m := N) (by omega) (by omega) hα.1
  let n_cut : ℕ := max (max n₀ (2 * d + 1)) (d + 2)
  let β : ℝ := min (c₀ * γ) (1 / (n_cut : ℝ))
  have hβ_pos : 0 < β := lt_min (mul_pos hc₀_pos hγ_pos) (div_pos zero_lt_one (by positivity))
  refine ⟨β, hβ_pos, fun {n} hn {F} hconv hgood_ncard ↦ ?_⟩
  rw [ncard_good_succ_eq_card_filter] at hgood_ncard
  let H : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (d + 1)).filter
      (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))
  by_cases hn_small : n < n_cut
  · have hchoose_pos : 0 < (n.choose (d + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos hn
    have hH_pos : 0 < (#H : ℝ) :=
      (mul_pos hα.1 hchoose_pos).trans_le hgood_ncard
    obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hH_pos)
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hI₀
    refine ⟨I₀, ?_, (ENNReal.ofReal_le_one.mpr hv_le1).trans hI₀.2⟩
    have hn_le : (n : ℝ) ≤ (n_cut : ℝ) := by exact_mod_cast hn_small.le
    calc β * (n : ℝ) ≤ (1 / (n_cut : ℝ)) * (n_cut : ℝ) :=
          mul_le_mul (min_le_right _ _) hn_le (Nat.cast_nonneg n) (by positivity)
      _ = 1 := div_mul_cancel₀ 1 (by positivity)
      _ ≤ (d + 1 : ℝ) := by linarith
      _ = (#I₀ : ℝ) := by exact_mod_cast hI₀.1.2.symm
  · push Not at hn_small
    have hn_ge_n0 : n₀ ≤ n := ((le_max_left n₀ _).trans (le_max_left _ _)).trans hn_small
    have hn_ge_2d : 2 * d ≤ n := by
      have : 2 * d + 1 ≤ n := ((le_max_right n₀ _).trans (le_max_left _ _)).trans hn_small
      omega
    let H_hyp : TauCeti.UniformHypergraph (d + 1) (Fin n) :=
      ⟨H, fun I hI ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2⟩
    let Copies : Finset (Finset (Fin n)) := H_hyp.completePartiteSpanFinset N
    have hCopies_card : γ * (n : ℝ) ^ ((d + 1) * N) ≤ (#Copies : ℝ) :=
      hSat hn_ge_n0 H_hyp hgood_ncard
    let H' : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ ENNReal.ofReal δ ≤ volume (⋂ l ∈ I, F l))
    have hex_witness : ∀ S ∈ Copies, ∃ I ∈ H', I ⊆ S := by
      intro S hS
      obtain ⟨B, -, hB_card, hB_union, hB_edge⟩ :=
        PaperLib.UniformHypergraph.isCompletePartiteSpan_iff.mp
          (PaperLib.UniformHypergraph.mem_completePartiteSpanFinset_iff.mp hS)
      let eB (i : Fin (d + 1)) : Fin N ≃ B i :=
        (finCongr (hB_card i).symm).trans (B i).equivFin.symm
      let ℱ_S : Fin (d + 1) → Fin N → Set (EuclideanSpace ℝ (Fin d)) :=
        fun i j ↦ F (eB i j).1
      have hnot_rain : ¬ IsRainbowTuple 1 (2 * d) δ ℱ_S :=
        fun hR ↦ not_lt_of_ge le_rfl (hQCFH hR)
      simp only [isRainbowTuple_iff, not_and, not_forall, not_le] at hnot_rain
      obtain ⟨i₀, J, hJ_card, hJ_gt⟩ :=
        hnot_rain (fun i j ↦ hconv _) (fun sel ↦ by
          have hedge := hB_edge (fun i ↦ (eB i (sel i)).1) (fun i ↦ (eB i (sel i)).2)
          have hmem := (Finset.mem_filter.mp hedge).2
          have hbi : (⋂ l ∈ Finset.univ.image (fun i ↦ (eB i (sel i)).1), F l) =
              ⋂ i : Fin (d + 1), ℱ_S i (sel i) := by
            ext x
            simp only [ℱ_S, mem_iInter, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun h i ↦ h _ ⟨i, rfl⟩, fun h l ⟨i, hi⟩ ↦ hi ▸ h i⟩
          rw [← hbi]
          simpa using hmem)
      let emb : Fin N ↪ Fin n :=
        ⟨fun j ↦ (eB i₀ j).1, fun j₁ j₂ hEq ↦ (eB i₀).injective (Subtype.ext hEq)⟩
      let I : Finset (Fin n) := J.map emb
      have hI_card : I.card = 2 * d := by
        rw [Finset.card_map, hJ_card]
      have hI_vol : ENNReal.ofReal δ ≤ volume (⋂ l ∈ I, F l) := by
        have hbi : (⋂ l ∈ I, F l) = ⋂ j ∈ J, ℱ_S i₀ j := by
          ext x
          simp only [I, ℱ_S, emb, mem_iInter, Finset.mem_map]
          exact ⟨fun h j hj ↦ h _ ⟨j, hj, rfl⟩, fun h l ⟨j, hj, hl⟩ ↦ hl ▸ h j hj⟩
        rw [hbi]
        exact hJ_gt.le
      refine ⟨I, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩, hI_vol⟩, ?_⟩
      intro l hl
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hl
      rw [← hB_union]
      exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, (eB i₀ j).2⟩
    have hCopies_sub : Copies ⊆ H'.biUnion (fun I ↦ Copies.filter (I ⊆ ·)) := by
      intro S hS
      obtain ⟨I, hIH', hIS⟩ := hex_witness S hS
      exact Finset.mem_biUnion.mpr ⟨I, hIH', Finset.mem_filter.mpr ⟨hS, hIS⟩⟩
    have hCopies_le : (#Copies : ℝ) ≤ (#H' : ℝ) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := by
      have hnat : #Copies ≤ #H' * n ^ ((d + 1) * N - 2 * d) := by
        calc #Copies ≤ #(H'.biUnion (fun I ↦ Copies.filter (I ⊆ ·))) :=
              Finset.card_le_card hCopies_sub
          _ ≤ ∑ I ∈ H', #(Copies.filter (I ⊆ ·)) := Finset.card_biUnion_le
          _ ≤ ∑ _I ∈ H', n ^ ((d + 1) * N - 2 * d) := Finset.sum_le_sum fun I hI ↦ by
              have hI_card : I.card = 2 * d :=
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
              simpa [Copies, Fintype.card_fin] using
                PaperLib.UniformHypergraph.card_completePartiteSpanFinset_superset_le
                  H_hyp (by nlinarith) hI_card
          _ = #H' * n ^ ((d + 1) * N - 2 * d) := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have hH'_card_lb : γ * (n.choose (2 * d) : ℝ) ≤ (#H' : ℝ) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_split : (n : ℝ) ^ ((d + 1) * N) =
          (n : ℝ) ^ (2 * d) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := by
        rw [← pow_add]
        congr 1
        have : 2 * d ≤ (d + 1) * N := by nlinarith
        omega
      have htail_pos : 0 < (n : ℝ) ^ ((d + 1) * N - 2 * d) := pow_pos hn_pos _
      have hchoose_le : (n.choose (2 * d) : ℝ) ≤ (n : ℝ) ^ (2 * d) := by
        exact_mod_cast Nat.choose_le_pow n (2 * d)
      have h1 : γ * (n : ℝ) ^ (2 * d) ≤ (#H' : ℝ) := by
        have h2 : (γ * (n : ℝ) ^ (2 * d)) * (n : ℝ) ^ ((d + 1) * N - 2 * d) ≤
            (#H' : ℝ) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := by
          calc (γ * (n : ℝ) ^ (2 * d)) * (n : ℝ) ^ ((d + 1) * N - 2 * d)
              = γ * ((n : ℝ) ^ (2 * d) * (n : ℝ) ^ ((d + 1) * N - 2 * d)) := by ring
            _ = γ * (n : ℝ) ^ ((d + 1) * N) := by rw [hpow_split]
            _ ≤ (#Copies : ℝ) := hCopies_card
            _ ≤ (#H' : ℝ) * (n : ℝ) ^ ((d + 1) * N - 2 * d) := hCopies_le
        exact le_of_mul_le_mul_right h2 htail_pos
      calc γ * (n.choose (2 * d) : ℝ)
          ≤ γ * (n : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_left hchoose_le hγ_pos.le
        _ ≤ (#H' : ℝ) := h1
    let scale : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.homothetyUnitsMulHom 0
        (Units.mk0 (δ ^ (-(d : ℝ)⁻¹)) (Real.rpow_pos_of_pos hδ_pos _).ne')
    have hscale_det : |LinearMap.det scale.linear.toLinearMap| = δ⁻¹ := by
      have hlin : scale.linear.toLinearMap = (δ ^ (-(d : ℝ)⁻¹)) • LinearMap.id := by
        ext x k
        have h1 : scale.linear x = scale (x + 0) - scale 0 := by
          have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h
          exact eq_sub_of_add_eq h.symm
        change (scale.linear x) k = (δ ^ (-(d : ℝ)⁻¹)) * x k
        rw [h1, add_zero]; simp [scale, AffineMap.homothety_apply]
      rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos (Real.rpow_pos_of_pos hδ_pos _) d), ← Real.rpow_natCast,
        ← Real.rpow_mul hδ_pos.le, neg_mul,
        inv_mul_cancel₀ hd_pos.ne', Real.rpow_neg_one]
    have hscale_vol (X : Set (EuclideanSpace ℝ (Fin d))) :
        volume (scale '' X) = ENNReal.ofReal δ⁻¹ * volume X := by
      have himg : scale '' X = scale 0 +ᵥ (scale.linear.toLinearMap '' X) := by
        ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨scale.linear x, ⟨x, hx, rfl⟩, ?_⟩
          have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
          rw [h, add_comm]
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨x, hx, ?_⟩
          have h := scale.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
          rw [h, add_comm]; rfl
      rw [himg, measure_vadd, Measure.addHaar_image_linearMap, hscale_det]
    let F_scaled : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun l ↦ scale '' F l
    have hH'_sub_scaled : H' ⊆ ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ 1 ≤ volume (⋂ l ∈ I, F_scaled l)) := by
      intro I hI
      rw [Finset.mem_filter] at hI ⊢
      refine ⟨hI.1, ?_⟩
      have himg_biInter : (⋂ l ∈ I, F_scaled l) = scale '' (⋂ l ∈ I, F l) := by
        ext x
        simp only [F_scaled, mem_iInter, mem_image]
        refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ l hl ↦ ⟨y, hy l hl, hyx⟩⟩
        obtain ⟨l₀, hl₀⟩ : I.Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hI.1).2]; omega)
        obtain ⟨y, hy₀, rfl⟩ := h l₀ hl₀
        refine ⟨y, fun l hl ↦ ?_, rfl⟩
        obtain ⟨y', hy', heq⟩ := h l hl
        exact scale.injective heq ▸ hy'
      rw [himg_biInter, hscale_vol]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le),
              inv_mul_cancel₀ hδ_pos.ne', ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal δ⁻¹ * volume (⋂ l ∈ I, F l) :=
            mul_le_mul_of_nonneg_left hI.2 zero_le
    have hgood_2d : γ * (n.choose (2 * d) : ℝ) ≤
        (Set.ncard {I : Finset (Fin n) |
          I.card = 2 * d ∧ 1 ≤ volume (⋂ l ∈ I, F_scaled l)} : ℝ) := by
      rw [ncard_good_succ_eq_card_filter]
      exact hH'_card_lb.trans (Nat.cast_le.mpr (Finset.card_le_card hH'_sub_scaled))
    obtain ⟨S, hS_card, hS_vol_scaled⟩ :=
      hQFH2d hn_ge_2d hγ_pos (fun l ↦ (hconv l).affine_image scale.toAffineMap) hgood_2d
    refine ⟨S, ?_, ?_⟩
    · calc β * (n : ℝ) ≤ (c₀ * γ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
        _ ≤ (#S : ℝ) := hS_card
    · have himg_S : (⋂ l ∈ S, F_scaled l) = scale '' (⋂ l ∈ S, F l) := by
        ext x
        simp only [F_scaled, mem_iInter, mem_image]
        refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ l hl ↦ ⟨y, hy l hl, hyx⟩⟩
        by_cases hSne : S.Nonempty
        · obtain ⟨l₀, hl₀⟩ := hSne
          obtain ⟨y, hy₀, rfl⟩ := h l₀ hl₀
          refine ⟨y, fun l hl ↦ ?_, rfl⟩
          obtain ⟨y', hy', heq⟩ := h l hl
          exact scale.injective heq ▸ hy'
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          subst hSne
          obtain ⟨y, hy⟩ := scale.surjective x
          exact ⟨y, by simp, hy⟩
      have hS_vol_scaled' :
          ENNReal.ofReal (d ^ (-5 * (d : ℝ))) ≤ volume (scale '' (⋂ l ∈ S, F l)) := by
        rw [← himg_S]
        exact hS_vol_scaled
      rw [hscale_vol] at hS_vol_scaled'
      have hmul : ENNReal.ofReal δ * ENNReal.ofReal (d ^ (-5 * (d : ℝ))) ≤
          ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ * volume (⋂ l ∈ S, F l)) := by
        gcongr
      have hcancel : ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ * volume (⋂ l ∈ S, F l)) =
          volume (⋂ l ∈ S, F l) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hδ_pos.le, mul_inv_cancel₀ hδ_pos.ne',
          ENNReal.ofReal_one, one_mul]
      rw [hcancel, ← ENNReal.ofReal_mul hδ_pos.le] at hmul
      refine (ENNReal.ofReal_le_ofReal ?_).trans hmul
      calc v = min δ 1 * (d : ℝ) ^ (-5 * (d : ℝ)) := rfl
        _ ≤ δ * (d : ℝ) ^ (-5 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_left δ 1) (Real.rpow_pos_of_pos hd_pos _).le

/-- **Quantitative Fractional Helly theorem for `(d + 1)`-tuples (`Finset` form).** -/
theorem quantitative_fractional_helly_succ_finset {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ β : ℝ, 0 < β ∧
          ∀ {ℱ : Finset (Set (EuclideanSpace ℝ (Fin d)))},
            d + 1 ≤ #ℱ →
            (∀ A ∈ ℱ, Convex ℝ A) →
            α * ((#ℱ).choose (d + 1) : ℝ) ≤
              (Set.ncard {I : Finset (Set (EuclideanSpace ℝ (Fin d))) |
                I ⊆ ℱ ∧ I.card = d + 1 ∧ 1 ≤ volume (⋂ A ∈ I, A)} : ℝ) →
            ∃ 𝒢 : Finset (Set (EuclideanSpace ℝ (Fin d))),
              𝒢 ⊆ ℱ ∧ β * (#ℱ : ℝ) ≤ (#𝒢 : ℝ) ∧
              ENNReal.ofReal v ≤ volume (⋂ A ∈ 𝒢, A) := by
  classical
  obtain ⟨v, hv_pos, hMain⟩ := quantitative_fractional_helly_succ hd
  refine ⟨v, hv_pos, fun {α} hα ↦ ?_⟩
  obtain ⟨β, hβ_pos, hFam⟩ := hMain hα
  refine ⟨β, hβ_pos, fun {ℱ} hℱ_card hconv hgood ↦ ?_⟩
  let e : Fin #ℱ ≃ ℱ := ℱ.equivFin.symm
  let F : Fin #ℱ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ (e i).1
  have hF_inj : Function.Injective F := fun i₁ i₂ hEq ↦ e.injective (Subtype.ext hEq)
  have hset_img :
      {I : Finset (Set (EuclideanSpace ℝ (Fin d))) |
        I ⊆ ℱ ∧ I.card = d + 1 ∧ 1 ≤ volume (⋂ A ∈ I, A)} =
      (fun J : Finset (Fin #ℱ) ↦ J.image F) ''
        {J : Finset (Fin #ℱ) | J.card = d + 1 ∧ 1 ≤ volume (⋂ i ∈ J, F i)} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hI_sub, hI_card, hI_vol⟩
      let J : Finset (Fin #ℱ) := ℱ.attach.filter (fun x ↦ x.1 ∈ I) |>.image e.symm
      have hJ_img : J.image F = I := by
        ext A
        simp only [J, F, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        refine ⟨?_, fun hA ↦ ⟨e.symm ⟨A, hI_sub hA⟩,
          ⟨⟨A, hI_sub hA⟩, hA, rfl⟩, by simp⟩⟩
        rintro ⟨i, ⟨x, hxI, rfl⟩, rfl⟩
        simpa using hxI
      refine ⟨J, ⟨?_, ?_⟩, hJ_img⟩
      · rw [← Finset.card_image_of_injective J hF_inj, hJ_img, hI_card]
      · rw [← hJ_img, Finset.set_biInter_finset_image] at hI_vol
        exact hI_vol
    · rintro ⟨J, ⟨hJ_card, hJ_vol⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro A hA
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
        exact (e i).2
      · rw [Finset.card_image_of_injective J hF_inj, hJ_card]
      · rwa [Finset.set_biInter_finset_image]
  have hgood_idx : α * ((#ℱ).choose (d + 1) : ℝ) ≤
      (Set.ncard {I : Finset (Fin #ℱ) |
        I.card = d + 1 ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) := by
    rw [hset_img, Set.ncard_image_of_injective _ (Finset.image_injective hF_inj)] at hgood
    exact hgood
  obtain ⟨S, hS_card, hS_vol⟩ := hFam hℱ_card (fun i ↦ hconv _ (e i).2) hgood_idx
  refine ⟨S.image F, fun A hA ↦ ?_, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact (e i).2
  · rwa [Finset.card_image_of_injective _ hF_inj]
  · rwa [Finset.set_biInter_finset_image]

/-- **Existential Quantitative Fractional Helly theorem for `(d + 1)`-tuples (Theorem 1.2).**
For every `1 ≤ d`, there exists `v > 0`, and for every `α ∈ Set.Ioo (0 : ℝ) 1`, there exists
`β > 0` such that every `n`-family (`n ≥ d + 1`) of convex sets in `EuclideanSpace ℝ (Fin d)` with
at least `α * n.choose (d + 1)` subfamilies of size `d + 1` intersecting in volume at least `1`
contains at least `β * n` members whose common intersection has volume at least `v`. -/
theorem exists_quantitative_fractional_helly_succ {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ β : ℝ, 0 < β ∧
          ∀ {n : ℕ}, d + 1 ≤ n → ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
            (∀ i, Convex ℝ (F i)) →
            α * (n.choose (d + 1) : ℝ) ≤
              (Set.ncard {I : Finset (Fin n) |
                I.card = d + 1 ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) →
            ∃ S : Finset (Fin n), β * (n : ℝ) ≤ (#S : ℝ) ∧
              ENNReal.ofReal v ≤ volume (⋂ i ∈ S, F i) :=
  quantitative_fractional_helly_succ hd

end Papers.arxiv_2402_12268

end

