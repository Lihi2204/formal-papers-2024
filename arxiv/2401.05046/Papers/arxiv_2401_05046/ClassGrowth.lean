module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.VirtuallyAbelian

import PaperLib.GroupTheory.Growth.SphericalNilpotent
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Twisted Conjugacy Class Growth in Virtually Abelian Groups (Section 4)

Formalization of Section 4 (`\label{sec:tc class growth}`, Definition of subset growth and
Theorem 4.1) of Dekimpe and Lathouwers, *The twisted conjugacy growth of virtually abelian groups*
(`arXiv:2401.05046`), under standard Lean axioms.

## Main declarations

- `subsetGrowthNat`, `subsetGrowthFn`: subset growth function
  $\beta_{U \subset G}^S(r) = \#(U \cap B_G^S(r))$.
- `twistedConjClassGrowthFn`: twisted conjugacy class growth $\beta_{[g_0]_\varphi \subset G}^S(r)$.
- `subsetGrowthFn_quasiEquiv_of_generating`, `subsetGrowthFn_bigTheta_pow_of_generating`,
  `subsetGrowthFn_rightMulMap_quasiEquiv`, `subsetGrowthFn_addSubgroup_range_bigTheta`:
  subset-growth invariance under change of generating set, finite unions, quasi-isometric
  coset embeddings `rightMulMap`, and subgroup-image polynomial growth.
- `maxClassLangEndRank`: $\max\{\mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N) \mid
  gN \in G/N,\,[g_0]_\varphi \cap gN \neq \emptyset\}$.
- `twistedConjClassGrowth_virtuallyAbelian`: Theorem 4.1, showing that every twisted conjugacy
  class $[g_0]_\varphi$ in a finitely generated virtually abelian group $G$ grows polynomially of
  degree `maxClassLangEndRank N φ hφ g₀`.

## Source correspondence

- `main.tex` (Section 4, lines 529–561):
  - Subset growth and twisted conjugacy class growth (lines 530–532):
    `subsetGrowthNat`, `subsetGrowthFn`, `twistedConjClassGrowthFn`.
  - `\label{thm:twisted conjugacy class growth}`:
    `maxClassLangEndRank`, `twistedConjClassGrowth_virtuallyAbelian`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Papers.arxiv_2401_05046

/-! ### Subset Growth and Twisted Conjugacy Class Growth -/

section SubsetGrowth

/-- Natural-number subset growth $\beta_{U \subset G}^S(n) = \#(U \cap B_G^S(n))$ for `U : Set G`,
`S : Finset G`, and `n : ℕ`. -/
noncomputable def subsetGrowthNat {G : Type*} [Group G] (U : Set G) (S : Finset G) (n : ℕ) : ℕ :=
  (U ∩ Group.symmUnit (S : Set G) ^ n).ncard

/-- Definitional unfolding of `subsetGrowthNat`. -/
theorem subsetGrowthNat_def {G : Type*} [Group G] (U : Set G) (S : Finset G) (n : ℕ) :
    subsetGrowthNat U S n = (U ∩ Group.symmUnit (S : Set G) ^ n).ncard := rfl

/-- Real-valued subset growth $\beta_{U \subset G}^S(r) = \#(U \cap B_G^S(r))$ on `r : ℝ`. -/
noncomputable def subsetGrowthFn {G : Type*} [Group G] (U : Set G) (S : Finset G) (r : ℝ) : ℝ :=
  (subsetGrowthNat U S ⌊r⌋₊ : ℝ)

/-- Definitional unfolding of `subsetGrowthFn`. -/
theorem subsetGrowthFn_def {G : Type*} [Group G] (U : Set G) (S : Finset G) (r : ℝ) :
    subsetGrowthFn U S r = (subsetGrowthNat U S ⌊r⌋₊ : ℝ) := rfl

/-- Finset-filter formula for `subsetGrowthFn`. -/
theorem subsetGrowthFn_eq_card_filter {G : Type*} [Group G] [DecidableEq G] (U : Set G)
    (S : Finset G) (r : ℝ) :
    subsetGrowthFn U S r =
      let _ : DecidablePred (· ∈ U) := Classical.decPred _
      (((closedBall S r).filter (· ∈ U)).card : ℝ) := by
  classical
  rw [subsetGrowthFn_def, subsetGrowthNat_def, closedBall_def]
  have hinter : U ∩ Group.symmUnit (S : Set G) ^ ⌊r⌋₊ =
      (((Group.wordBall S ⌊r⌋₊).filter (· ∈ U) : Finset G) : Set G) := by
    ext x
    rw [Set.mem_inter_iff, ← Group.coe_wordBall, Finset.mem_coe, Finset.mem_coe,
      Finset.mem_filter, and_comm]
  rw [hinter, Set.ncard_coe_finset]

/-- Nonnegativity of `subsetGrowthFn`. -/
theorem subsetGrowthFn_nonneg {G : Type*} [Group G] (U : Set G) (S : Finset G) (r : ℝ) :
    0 ≤ subsetGrowthFn U S r :=
  Nat.cast_nonneg _

/-- Monotonicity of `subsetGrowthFn U S` in `r`. -/
theorem monotone_subsetGrowthFn {G : Type*} [Group G] (U : Set G) (S : Finset G) :
    Monotone (subsetGrowthFn U S) := fun r₁ r₂ hr ↦ by
  classical
  rw [subsetGrowthFn_eq_card_filter, subsetGrowthFn_eq_card_filter]
  exact Nat.cast_le.mpr (Finset.card_le_card
    (Finset.filter_subset_filter _ (closedBall_mono S hr)))

/-- Monotonicity of `subsetGrowthFn U S` on `[0, ∞)`. -/
theorem monotoneOn_subsetGrowthFn {G : Type*} [Group G] (U : Set G) (S : Finset G) :
    MonotoneOn (subsetGrowthFn U S) (Set.Ici 0) :=
  (monotone_subsetGrowthFn U S).monotoneOn _

/-- Monotonicity of `subsetGrowthFn` in the subset `U`. -/
theorem subsetGrowthFn_mono_set {G : Type*} [Group G] {U₁ U₂ : Set G} (hU : U₁ ⊆ U₂)
    (S : Finset G) (r : ℝ) :
    subsetGrowthFn U₁ S r ≤ subsetGrowthFn U₂ S r := by
  classical
  rw [subsetGrowthFn_eq_card_filter, subsetGrowthFn_eq_card_filter]
  exact Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hU (Finset.mem_filter.mp hx).2⟩)

/-- Twisted conjugacy class growth $\beta_{[g_0]_\varphi \subset G}^S(r)$ of the $\varphi$-twisted
conjugacy class $[g_0]_\varphi$ in `G` with respect to `S`. -/
noncomputable def twistedConjClassGrowthFn {G : Type*} [Group G] (φ : G →* G) (g₀ : G)
    (S : Finset G) (r : ℝ) : ℝ :=
  subsetGrowthFn {x : G | MonoidHom.IsTwistedConj φ g₀ x} S r

/-- Definitional unfolding of `twistedConjClassGrowthFn`. -/
theorem twistedConjClassGrowthFn_def {G : Type*} [Group G] (φ : G →* G) (g₀ : G)
    (S : Finset G) (r : ℝ) :
    twistedConjClassGrowthFn φ g₀ S r =
      subsetGrowthFn {x : G | MonoidHom.IsTwistedConj φ g₀ x} S r := rfl

private lemma vSet_subset_eq {G : Type*} [Group G] (U : Set G) (S : Finset G) (r : ℝ) :
    vSet S U (fun x ↦ {x}) r = U ∩ Group.symmUnit (S : Set G) ^ ⌊r⌋₊ := by
  ext x
  simp only [mem_vSet_iff, Set.mem_inter_iff, Set.singleton_inter_nonempty]

private lemma vCard_subset_eq {G : Type*} [Group G] (U : Set G) (S : Finset G) :
    vCard S U (fun x ↦ {x}) = subsetGrowthFn U S := by
  funext r
  rw [vCard_def, subsetGrowthFn_def, subsetGrowthNat_def, vSet_subset_eq]

/-- Subset growth is quasi-equivalent across any two finite generating sets `S, T` of `G`. -/
theorem subsetGrowthFn_quasiEquiv_of_generating {G : Type*} [Group G] (U : Set G)
    {S T : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hT : Subgroup.closure (T : Set G) = ⊤) :
    QuasiEquiv (subsetGrowthFn U S) (subsetGrowthFn U T) := by
  classical
  rw [← vCard_subset_eq U S, ← vCard_subset_eq U T]
  refine vCard_quasiEquiv_of_generating hS hT U (fun x ↦ {x}) fun n ↦ ?_
  rw [vSet_subset_eq, Nat.floor_natCast, ← Group.coe_wordBall]
  exact (Finset.finite_toSet _).inter_of_right U

/-- Polynomial `BigTheta`-growth of `subsetGrowthFn U` is independent of the finite generating
set of `G`. -/
theorem subsetGrowthFn_bigTheta_pow_of_generating {G : Type*} [Group G] (U : Set G)
    {S T : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hT : Subgroup.closure (T : Set G) = ⊤) (k : ℕ)
    (hθ : BigTheta (subsetGrowthFn U S) (fun r ↦ r ^ k)) :
    BigTheta (subsetGrowthFn U T) (fun r ↦ r ^ k) := by
  rw [← vCard_subset_eq U S] at hθ
  rw [← vCard_subset_eq U T]
  exact vCard_bigTheta_pow_of_generating hS hT U (fun x ↦ {x}) k hθ

/-- Subset growth of an image under a group isomorphism equals subset growth of the preimage. -/
theorem subsetGrowthFn_image_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (U : Set G) (S : Finset G) :
    let _ : DecidableEq H := Classical.decEq H
    subsetGrowthFn (e '' U) (S.image e) = subsetGrowthFn U S := by
  classical
  funext r
  rw [subsetGrowthFn_def, subsetGrowthFn_def, subsetGrowthNat_def, subsetGrowthNat_def]
  have himg_symm : Group.symmUnit ((S.image e : Finset H) : Set H) =
      e '' Group.symmUnit (S : Set G) := by
    ext y
    simp only [Set.mem_image, Group.mem_symmUnit_iff, Finset.coe_image]
    refine ⟨?_, ?_⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, hxy⟩ | rfl)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x⁻¹, Or.inr (Or.inl (by simpa using hx)), by rw [map_inv, hxy, inv_inv]⟩
      · exact ⟨1, Or.inr (Or.inr rfl), map_one e⟩
    · rintro ⟨x, hx | hx | rfl, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl ⟨x⁻¹, hx, (map_inv e x)⟩)
      · exact Or.inr (Or.inr (map_one e))
  have himg_mul : ∀ A B : Set G, e '' (A * B) = (e '' A) * (e '' B) := fun A B ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_mul e a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul e a b⟩
  have himg_pow : ∀ k : ℕ, e '' (Group.symmUnit (S : Set G) ^ k) =
      (Group.symmUnit ((S.image e : Finset H) : Set H)) ^ k := fun k ↦ by
    induction k with
    | zero => ext y; simp [Set.mem_one]
    | succ k ih => rw [pow_succ, pow_succ, himg_mul, ih, himg_symm]
  have hinter : (e '' U) ∩ Group.symmUnit ((S.image e : Finset H) : Set H) ^ ⌊r⌋₊ =
      e '' (U ∩ Group.symmUnit (S : Set G) ^ ⌊r⌋₊) := by
    rw [← himg_pow ⌊r⌋₊, Set.image_inter e.injective]
  rw [hinter, Set.ncard_image_of_injective _ e.injective]

/-- Subset growth under a group isomorphism preserves polynomial `BigTheta`-growth. -/
theorem subsetGrowthFn_mulEquiv_bigTheta {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {U : Set G} {S : Finset G} {T : Finset H} (hS : Subgroup.closure (S : Set G) = ⊤)
    (hT : Subgroup.closure (T : Set H) = ⊤) {d : ℕ}
    (hθ : BigTheta (subsetGrowthFn U S) (fun r ↦ r ^ d)) :
    BigTheta (subsetGrowthFn (e '' U) T) (fun r ↦ r ^ d) := by
  classical
  have hSe : Subgroup.closure ((S.image e : Finset H) : Set H) = ⊤ := by
    have himg : (⇑e '' (S : Set G)) = (e.toMonoidHom '' (S : Set G)) := rfl
    rw [Finset.coe_image, himg, ← MonoidHom.map_closure e.toMonoidHom (S : Set G), hS,
      Subgroup.map_top_of_surjective _ e.surjective]
  have hθe : BigTheta (subsetGrowthFn (e '' U) (S.image e)) (fun r ↦ r ^ d) := by
    rw [subsetGrowthFn_image_mulEquiv e U S]
    exact hθ
  exact subsetGrowthFn_bigTheta_pow_of_generating (e '' U) hSe hT d hθe

/-- Finite union of subset growths: if `ι` is a nonempty finite index type and each `U i` has
polynomial subset growth `Θ(r ^ d i)`, then `⋃ i, U i` has polynomial subset growth
`Θ(r ^ Finset.univ.sup d)`. -/
theorem subsetGrowthFn_iUnion_bigTheta {G : Type*} [Group G] {ι : Type*} [Fintype ι]
    [Nonempty ι] {U : ι → Set G} {S : Finset G} {d : ι → ℕ}
    (hU : ∀ i : ι, BigTheta (subsetGrowthFn (U i) S) (fun r ↦ r ^ d i)) :
    BigTheta (subsetGrowthFn (⋃ i : ι, U i) S) (fun r ↦ r ^ (Finset.univ.sup d)) := by
  classical
  have hsup : Finset.univ.sup d = Finset.univ.sup' Finset.univ_nonempty d :=
    (Finset.sup'_eq_sup Finset.univ_nonempty d).symm
  rw [hsup]
  have hsum : BigTheta (fun r ↦ ∑ i : ι, subsetGrowthFn (U i) S r)
      (fun r ↦ r ^ (Finset.univ.sup' Finset.univ_nonempty d)) :=
    BigTheta.sum_finset_pow Finset.univ_nonempty fun i _ ↦ hU i
  have hle : ∀ r : ℝ, subsetGrowthFn (⋃ i : ι, U i) S r ≤
      ∑ i : ι, subsetGrowthFn (U i) S r := fun r ↦ by
    rw [subsetGrowthFn_eq_card_filter]
    have hsub : (closedBall S r).filter (· ∈ ⋃ i : ι, U i) ⊆
        Finset.univ.biUnion fun i : ι ↦ (closedBall S r).filter (· ∈ U i) := by
      intro x hx
      rw [Finset.mem_filter, Set.mem_iUnion] at hx
      obtain ⟨hxB, i, hxi⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hxB, hxi⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (((closedBall S r).filter (· ∈ ⋃ i : ι, U i)).card : ℝ)
        ≤ ((∑ i : ι, ((closedBall S r).filter (· ∈ U i)).card : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = ∑ i : ι, subsetGrowthFn (U i) S r := by
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [subsetGrowthFn_eq_card_filter]
  have hge : ∀ r : ℝ, ∀ i : ι, subsetGrowthFn (U i) S r ≤ subsetGrowthFn (⋃ j : ι, U j) S r :=
    fun r i ↦ subsetGrowthFn_mono_set (Set.subset_iUnion U i) S r
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := hsum
  let m : ℝ := (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨c₁ / m, div_pos hc₁ hm_pos, c₂, hc₂, n₀, hn₀, fun r hr ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd r hr
  have hsum_le : ∑ i : ι, subsetGrowthFn (U i) S r ≤
      m * subsetGrowthFn (⋃ j : ι, U j) S r := by
    calc ∑ i : ι, subsetGrowthFn (U i) S r
        ≤ ∑ _i : ι, subsetGrowthFn (⋃ j : ι, U j) S r :=
          Finset.sum_le_sum fun i _ ↦ hge r i
      _ = m * subsetGrowthFn (⋃ j : ι, U j) S r := by
          simp [m, nsmul_eq_mul]
  refine ⟨?_, (hle r).trans hhi⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
  linarith [hlo, hsum_le]

/-- Translation invariance of subset growth: left multiplication by a fixed element `x : G`
preserves polynomial `BigTheta`-growth of `subsetGrowthFn`. -/
theorem subsetGrowthFn_leftMul_bigTheta {G : Type*} [Group G] (U : Set G) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (x : G) {d : ℕ}
    (hθ : BigTheta (subsetGrowthFn U S) (fun r ↦ r ^ d)) :
    BigTheta (subsetGrowthFn ((fun y ↦ x * y) '' U) S) (fun r ↦ r ^ d) := by
  classical
  let k : ℕ := wordLen S x
  have hmem_x : x ∈ Group.symmUnit (S : Set G) ^ k :=
    Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top x) le_rfl
  have hmem_xinv : x⁻¹ ∈ Group.symmUnit (S : Set G) ^ k := by
    have hk_inv : Group.wordLength (S : Set G) x⁻¹ = k := Group.wordLength_inv (S : Set G) x
    exact hk_inv ▸ Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top x⁻¹) le_rfl
  have hle_plus : ∀ r : ℝ, 0 ≤ r →
      subsetGrowthFn U S r ≤ subsetGrowthFn ((fun y ↦ x * y) '' U) S (r + (k : ℝ)) := by
    intro r hr
    rw [subsetGrowthFn_eq_card_filter, subsetGrowthFn_eq_card_filter]
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun y ↦ x * y) (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ h ↦ mul_left_cancel h))
    rw [Finset.mem_coe, Finset.mem_filter, mem_closedBall_iff_of_nonneg hS hr] at hy
    rw [Finset.mem_coe, Finset.mem_filter, mem_closedBall_iff_of_nonneg hS (by positivity)]
    refine ⟨?_, ⟨y, hy.2, rfl⟩⟩
    have htri : wordLen S (x * y) ≤ k + wordLen S y := Group.wordLength_mul_le hS x y
    have htriR : (wordLen S (x * y) : ℝ) ≤ (k : ℝ) + (wordLen S y : ℝ) := by
      exact_mod_cast htri
    linarith [hy.1]
  have hge_plus : ∀ r : ℝ, 0 ≤ r →
      subsetGrowthFn ((fun y ↦ x * y) '' U) S r ≤ subsetGrowthFn U S (r + (k : ℝ)) := by
    intro r hr
    rw [subsetGrowthFn_eq_card_filter, subsetGrowthFn_eq_card_filter]
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun z ↦ x⁻¹ * z) (fun z hz ↦ ?_)
      (fun z₁ _ z₂ _ h ↦ mul_left_cancel h))
    rw [Finset.mem_coe, Finset.mem_filter, mem_closedBall_iff_of_nonneg hS hr] at hz
    obtain ⟨y, hyU, hy_eq⟩ := hz.2
    have hz1 := hz.1
    rw [← hy_eq] at hz1
    rw [Finset.mem_coe, Finset.mem_filter, mem_closedBall_iff_of_nonneg hS (by positivity)]
    dsimp only
    rw [← hy_eq, inv_mul_cancel_left]
    refine ⟨?_, hyU⟩
    have h_len_y : wordLen S y ≤ k + wordLen S (x * y) := by
      have h := Group.wordLength_mul_le hS x⁻¹ (x * y)
      rw [inv_mul_cancel_left, Group.wordLength_inv] at h
      exact h
    have htriR : (wordLen S y : ℝ) ≤ (k : ℝ) + (wordLen S (x * y) : ℝ) := by
      exact_mod_cast h_len_y
    linarith [hz1]
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := hθ
  let N₀ : ℕ := max (n₀ + k) (2 * k + 1)
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  let d₁ : ℝ := c₁ / (2 : ℝ) ^ d
  let d₂ : ℝ := c₂ * (2 : ℝ) ^ d
  refine ⟨d₁, div_pos hc₁ (pow_pos zero_lt_two d), d₂, mul_pos hc₂ (pow_pos zero_lt_two d),
    N₀, hN₀_pos, fun r hr ↦ ?_⟩
  have hk2_le : 2 * (k : ℝ) ≤ r := by
    have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_right _ _)) hr
    push_cast at h1
    linarith
  have hn0k_le : (n₀ : ℝ) + (k : ℝ) ≤ r := by
    have h1 : ((n₀ + k : ℕ) : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
    push_cast at h1
    exact h1
  have hr_sub_nn : 0 ≤ r - (k : ℝ) := by linarith
  have hr_sub_n0 : (n₀ : ℝ) ≤ r - (k : ℝ) := by linarith
  have hr_half : r / 2 ≤ r - (k : ℝ) := by linarith
  have hr_nn : 0 ≤ r := le_trans (Nat.cast_nonneg N₀) hr
  have hr_plus_n0 : (n₀ : ℝ) ≤ r + (k : ℝ) := by linarith
  have hr_plus_2r : r + (k : ℝ) ≤ 2 * r := by linarith
  have hlo1 := (hbd (r - (k : ℝ)) hr_sub_n0).1
  have hlo2 := hle_plus (r - (k : ℝ)) hr_sub_nn
  rw [sub_add_cancel] at hlo2
  have hhi1 := (hbd (r + (k : ℝ)) hr_plus_n0).2
  have hhi2 := hge_plus r hr_nn
  refine ⟨?_, ?_⟩
  · calc d₁ * r ^ d = c₁ * (r / 2) ^ d := by dsimp only [d₁]; rw [div_pow]; ring
      _ ≤ c₁ * (r - (k : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr_half d) hc₁.le
      _ ≤ subsetGrowthFn U S (r - (k : ℝ)) := hlo1
      _ ≤ subsetGrowthFn ((fun y ↦ x * y) '' U) S r := hlo2
  · calc subsetGrowthFn ((fun y ↦ x * y) '' U) S r
        ≤ subsetGrowthFn U S (r + (k : ℝ)) := hhi2
      _ ≤ c₂ * (r + (k : ℝ)) ^ d := hhi1
      _ ≤ c₂ * (2 * r) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr_plus_2r d) hc₂.le
      _ = d₂ * r ^ d := by dsimp only [d₂]; rw [mul_pow]; ring

/-- Quasi-isometry transfer of subset growth along `rightMulMap H g`: for any finite-index
subgroup `H ≤ G`, `g : G`, subset `V ⊆ H`, and finite generating sets `S` of `G` and `T` of `H`,
`subsetGrowthFn (rightMulMap H g '' V) S` grows as `Θ(r ^ d)` if and only if `subsetGrowthFn V T`
does. -/
theorem subsetGrowthFn_rightMulMap_bigTheta_iff {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (H : Subgroup G) [H.FiniteIndex] {T : Finset H}
    (hT : Subgroup.closure (T : Set H) = ⊤) (g : G) (V : Set H) (d : ℕ) :
    BigTheta (subsetGrowthFn (rightMulMap H g '' V) S) (fun r ↦ r ^ d) ↔
      BigTheta (subsetGrowthFn V T) (fun r ↦ r ^ d) := by
  classical
  obtain ⟨r₀, hr₀_nn, c₁, hc₁_pos, c₂, hc₂_pos, hsand⟩ :=
    rightMulMap_ball_sandwich hS hT g
  have hcard : ∀ r ≥ r₀,
      subsetGrowthFn V T (c₁ * r) ≤ subsetGrowthFn (rightMulMap H g '' V) S r ∧
      subsetGrowthFn (rightMulMap H g '' V) S r ≤ subsetGrowthFn V T (c₂ * r) := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := hsand r hr
    rw [subsetGrowthFn_eq_card_filter, subsetGrowthFn_eq_card_filter,
      subsetGrowthFn_eq_card_filter]
    refine ⟨?_, ?_⟩
    · refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (rightMulMap H g) (fun h hh ↦ ?_)
        (fun h₁ _ h₂ _ heq ↦ rightMulMap_injective H g heq))
      rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
      have hmemB : rightMulMap H g h ∈ (closedBall S r : Set G) ∩ Set.range (rightMulMap H g) :=
        h1 ⟨h, Finset.mem_coe.mpr hh.1, rfl⟩
      exact ⟨Finset.mem_coe.mp hmemB.1, ⟨h, hh.2, rfl⟩⟩
    · let pull : G → H := fun x ↦ if hx : x * g⁻¹ ∈ H then ⟨x * g⁻¹, hx⟩ else 1
      have hcard_le : ((closedBall S r).filter (· ∈ rightMulMap H g '' V)).card ≤
          ((closedBall T (c₂ * r)).filter (· ∈ V)).card := by
        refine Finset.card_le_card_of_injOn pull (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hx
          obtain ⟨h, hhV, hh_eq⟩ := hx.2
          have hmem_range : x ∈ (closedBall S r : Set G) ∩ Set.range (rightMulMap H g) :=
            ⟨Finset.mem_coe.mpr hx.1, h, hh_eq⟩
          obtain ⟨h', hh'B, hh'_eq⟩ := h2 hmem_range
          have hh'eq : h' = h := rightMulMap_injective H g (hh'_eq.trans hh_eq.symm)
          have h_inv_mem : x * g⁻¹ ∈ H := by
            rw [← hh_eq, rightMulMap_apply, mul_inv_cancel_right]
            exact h.2
          have h_pull_eq : pull x = h := by
            dsimp only [pull]
            rw [dite_eq_left h_inv_mem]
            exact Subtype.ext (by
              change x * g⁻¹ = (h : G)
              rw [← hh_eq, rightMulMap_apply, mul_inv_cancel_right])
          rw [Finset.mem_coe, Finset.mem_filter, h_pull_eq]
          exact ⟨Finset.mem_coe.mp (hh'eq ▸ hh'B), hhV⟩
        · rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          obtain ⟨h₁, _, hh₁⟩ := hx₁.2
          obtain ⟨h₂, _, hh₂⟩ := hx₂.2
          have h1_mem : x₁ * g⁻¹ ∈ H := by
            rw [← hh₁, rightMulMap_apply, mul_inv_cancel_right]; exact h₁.2
          have h2_mem : x₂ * g⁻¹ ∈ H := by
            rw [← hh₂, rightMulMap_apply, mul_inv_cancel_right]; exact h₂.2
          dsimp only [pull] at heq
          rw [dite_eq_left h1_mem, dite_eq_left h2_mem] at heq
          have hval := congrArg Subtype.val heq
          exact mul_right_cancel hval
      exact Nat.cast_le.mpr hcard_le
  have hcomp : ∀ {f : ℝ → ℝ} {c : ℝ}, 0 < c →
      BigTheta f (fun r ↦ r ^ d) → BigTheta (fun r ↦ f (c * r)) (fun r ↦ r ^ d) := by
    intro f c hc ⟨a₁, ha₁, a₂, ha₂, n₀, hn₀, hbd⟩
    let N₀ : ℕ := max ⌈(n₀ : ℝ) / c⌉₊ 1
    have hN₀_pos : 0 < N₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    refine ⟨a₁ * c ^ d, mul_pos ha₁ (pow_pos hc d), a₂ * c ^ d, mul_pos ha₂ (pow_pos hc d),
      N₀, hN₀_pos, fun r hr ↦ ?_⟩
    have hceil : (n₀ : ℝ) / c ≤ r :=
      (Nat.le_ceil _).trans (le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr)
    have hcr : (n₀ : ℝ) ≤ c * r := (div_le_iff₀' hc).mp hceil
    obtain ⟨hlo, hhi⟩ := hbd (c * r) hcr
    refine ⟨?_, ?_⟩
    · calc a₁ * c ^ d * r ^ d = a₁ * (c * r) ^ d := by rw [mul_pow]; ring
        _ ≤ f (c * r) := hlo
    · calc f (c * r) ≤ a₂ * (c * r) ^ d := hhi
        _ = a₂ * c ^ d * r ^ d := by rw [mul_pow]; ring
  refine ⟨fun hS_θ ↦ ?_, fun hT_θ ↦ ?_⟩
  · have h_hi := hcomp (inv_pos.mpr hc₁_pos) hS_θ
    have h_lo := hcomp (inv_pos.mpr hc₂_pos) hS_θ
    obtain ⟨a₁, ha₁, _, _, n₁, hn₁, hbd₁⟩ := h_lo
    obtain ⟨_, _, a₂, ha₂, n₂, hn₂, hbd₂⟩ := h_hi
    let N₀ : ℕ := max (max n₁ n₂) (max ⌈r₀ * c₁⌉₊ ⌈r₀ * c₂⌉₊)
    have hN₀_pos : 0 < N₀ :=
      lt_of_lt_of_le (lt_of_lt_of_le hn₁ (le_max_left _ _)) (le_max_left _ _)
    refine ⟨a₁, ha₁, a₂, ha₂, N₀, hN₀_pos, fun r hr ↦ ?_⟩
    have hr1 : (n₁ : ℝ) ≤ r :=
      (Nat.cast_le.mpr (le_max_left _ _)).trans ((Nat.cast_le.mpr (le_max_left _ _)).trans hr)
    have hr2 : (n₂ : ℝ) ≤ r :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans ((Nat.cast_le.mpr (le_max_left _ _)).trans hr)
    have hrc₁ : r₀ ≤ c₁⁻¹ * r := by
      have hceil : r₀ * c₁ ≤ r := (Nat.le_ceil _).trans
        ((Nat.cast_le.mpr (le_max_left _ _)).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hr))
      have h := div_le_div_of_nonneg_right hceil hc₁_pos.le
      rw [mul_div_cancel_right₀ r₀ hc₁_pos.ne', div_eq_inv_mul] at h
      exact h
    have hrc₂ : r₀ ≤ c₂⁻¹ * r := by
      have hceil : r₀ * c₂ ≤ r := (Nat.le_ceil _).trans
        ((Nat.cast_le.mpr (le_max_right _ _)).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hr))
      have h := div_le_div_of_nonneg_right hceil hc₂_pos.le
      rw [mul_div_cancel_right₀ r₀ hc₂_pos.ne', div_eq_inv_mul] at h
      exact h
    have hlo_r : a₁ * r ^ d ≤ subsetGrowthFn V T r := by
      have h := (hcard (c₂⁻¹ * r) hrc₂).2
      rw [← mul_assoc, mul_inv_cancel₀ hc₂_pos.ne', one_mul] at h
      exact (hbd₁ r hr1).1.trans h
    have hhi_r : subsetGrowthFn V T r ≤ a₂ * r ^ d := by
      have h := (hcard (c₁⁻¹ * r) hrc₁).1
      rw [← mul_assoc, mul_inv_cancel₀ hc₁_pos.ne', one_mul] at h
      exact h.trans (hbd₂ r hr2).2
    exact ⟨hlo_r, hhi_r⟩
  · have h_lo := hcomp hc₁_pos hT_θ
    have h_hi := hcomp hc₂_pos hT_θ
    obtain ⟨a₁, ha₁, _, _, n₁, hn₁, hbd₁⟩ := h_lo
    obtain ⟨_, _, a₂, ha₂, n₂, hn₂, hbd₂⟩ := h_hi
    let N₀ : ℕ := max (max n₁ n₂) ⌈r₀⌉₊
    have hN₀_pos : 0 < N₀ :=
      lt_of_lt_of_le (lt_of_lt_of_le hn₁ (le_max_left _ _)) (le_max_left _ _)
    refine ⟨a₁, ha₁, a₂, ha₂, N₀, hN₀_pos, fun r hr ↦ ?_⟩
    have hr1 : (n₁ : ℝ) ≤ r :=
      (Nat.cast_le.mpr (le_max_left _ _)).trans ((Nat.cast_le.mpr (le_max_left _ _)).trans hr)
    have hr2 : (n₂ : ℝ) ≤ r :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans ((Nat.cast_le.mpr (le_max_left _ _)).trans hr)
    have hr0 : r₀ ≤ r :=
      (Nat.le_ceil r₀).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hr)
    exact ⟨(hbd₁ r hr1).1.trans (hcard r hr0).1, (hcard r hr0).2.trans (hbd₂ r hr2).2⟩

/-- On `(Fin n → Multiplicative ℤ)`, the subgroup `(matrixMulHom (Matrix.rectDiagonal n n d)).range`
(with `0 < d i`) has polynomial subset growth of degree `l` with respect to the standard
generating set `Group.freeAbelianStdGenFinset n`. -/
private lemma subsetGrowthFn_rectDiagonal_range_bigTheta {n l : ℕ} (hl : l ≤ n)
    (d : Fin l → ℤ) (hd : ∀ i, 0 < d i) :
    BigTheta
      (subsetGrowthFn ((matrixMulHom (Matrix.rectDiagonal n n d)).range :
        Set (Fin n → Multiplicative ℤ)) (Group.freeAbelianStdGenFinset n))
      (fun r ↦ r ^ l) := by
  classical
  let ε := Group.freeAbelianStdGenFinset n
  let εl := Group.freeAbelianStdGenFinset l
  let Λ := Matrix.rectDiagonal n n d
  let dmax : ℕ := max 1 (Finset.univ.sup fun i : Fin l ↦ (d i).natAbs)
  have hdmax_pos : 0 < dmax := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let emb : (Fin l → Multiplicative ℤ) → (Fin n → Multiplicative ℤ) := fun z j ↦
    if hj : (j : ℕ) < l then Multiplicative.ofAdd (d ⟨j, hj⟩ * (z ⟨j, hj⟩).toAdd) else 1
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦ by
    ext i
    have hi := congrFun h (Fin.castLE hl i)
    have hlt : (Fin.castLE hl i : ℕ) < l := i.isLt
    simp only [emb, dite_eq_left hlt] at hi
    apply Multiplicative.toAdd.injective
    have hi' := congrArg Multiplicative.toAdd hi
    simp only [toAdd_ofAdd] at hi'
    have hi'' : d i * (z₁ i).toAdd = d i * (z₂ i).toAdd := hi'
    exact mul_left_cancel₀ (hd i).ne' hi''
  have hmem_range : ∀ w : Fin n → Multiplicative ℤ,
      w ∈ (matrixMulHom Λ).range ↔ ∃ z : Fin l → Multiplicative ℤ, emb z = w := fun w ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨fun i ↦ x (Fin.castLE hl i), ?_⟩
      ext j
      apply Multiplicative.toAdd.injective
      rw [matrixMulHom_apply, toAdd_ofAdd, Matrix.rectDiagonal_mulVec_apply]
      by_cases hj : (j : ℕ) < l
      · rw [dite_eq_left ⟨hj, j.isLt⟩]
        simp only [emb, dite_eq_left hj, toAdd_ofAdd]
        rfl
      · rw [dite_eq_right (fun h ↦ hj h.1)]
        simp only [emb, dite_eq_right hj, toAdd_one]
    · rintro ⟨z, rfl⟩
      refine ⟨fun j ↦ if hj : (j : ℕ) < l then z ⟨j, hj⟩ else 1, ?_⟩
      ext j
      apply Multiplicative.toAdd.injective
      rw [matrixMulHom_apply, toAdd_ofAdd, Matrix.rectDiagonal_mulVec_apply]
      by_cases hj : (j : ℕ) < l
      · rw [dite_eq_left ⟨hj, j.isLt⟩]
        simp only [emb, dite_eq_left hj, toAdd_ofAdd]
      · rw [dite_eq_right (fun h ↦ hj h.1)]
        simp only [emb, dite_eq_right hj, toAdd_one]
  have hlen_emb : ∀ z : Fin l → Multiplicative ℤ,
      wordLen εl z ≤ wordLen ε (emb z) ∧ wordLen ε (emb z) ≤ dmax * wordLen εl z := fun z ↦ by
    rw [wordLen_def, wordLen_def, Group.wordLength_freeAbelianStdGenFinset,
      Group.wordLength_freeAbelianStdGenFinset]
    have hsum_emb : ∑ j : Fin n, (emb z j).toAdd.natAbs =
        ∑ i : Fin l, (d i).natAbs * (z i).toAdd.natAbs := by
      let eIdx : Fin l ⊕ Fin (n - l) ≃ Fin n :=
        { toFun := Sum.elim (Fin.castLE hl) (fun j ↦ ⟨l + j, by omega⟩)
          invFun := fun i ↦ if hi : (i : ℕ) < l then Sum.inl ⟨i, hi⟩
            else Sum.inr ⟨(i : ℕ) - l, by omega⟩
          left_inv := fun s ↦ by
            cases s with
            | inl i => simp [i.isLt]
            | inr j =>
              have hnot : ¬ (l + (j : ℕ) < l) := by omega
              simp [hnot, show l + (j : ℕ) - l = (j : ℕ) by omega]
          right_inv := fun i ↦ by
            by_cases hi : (i : ℕ) < l
            · simp [hi]
            · simp [hi, Fin.ext_iff]; omega }
      rw [← Fintype.sum_equiv eIdx (fun s ↦ (emb z (eIdx s)).toAdd.natAbs)
        (fun j ↦ (emb z j).toAdd.natAbs) (fun _ ↦ rfl), Fintype.sum_sum_type]
      have hleft : ∑ i : Fin l, (emb z (eIdx (Sum.inl i))).toAdd.natAbs =
          ∑ i : Fin l, (d i).natAbs * (z i).toAdd.natAbs := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : (Fin.castLE hl i : ℕ) < l := i.isLt
        change (emb z (Fin.castLE hl i)).toAdd.natAbs = _
        simp only [emb, dite_eq_left hlt, toAdd_ofAdd, Int.natAbs_mul]
        rfl
      have hright : ∑ j : Fin (n - l), (emb z (eIdx (Sum.inr j))).toAdd.natAbs = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (l + (j : ℕ) < l) := by omega
        change (emb z ⟨l + j, by omega⟩).toAdd.natAbs = 0
        simp only [emb, dite_eq_right hnot, toAdd_one, Int.natAbs_zero]
      rw [hleft, hright, add_zero]
    rw [hsum_emb]
    refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, ?_⟩
    · have hdi : 1 ≤ (d i).natAbs := Int.natAbs_pos.mpr (hd i).ne'
      exact Nat.le_mul_of_pos_left _ hdi
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul_right _
          ((Finset.le_sup (f := fun i : Fin l ↦ (d i).natAbs) (Finset.mem_univ i)).trans
            (le_max_right 1 _))
  have hcard : ∀ r : ℝ, 0 ≤ r →
      wordGrowthFn εl (r / (dmax : ℝ)) ≤
        subsetGrowthFn ((matrixMulHom Λ).range : Set (Fin n → Multiplicative ℤ)) ε r ∧
      subsetGrowthFn ((matrixMulHom Λ).range : Set (Fin n → Multiplicative ℤ)) ε r ≤
        wordGrowthFn εl r := fun r hr ↦ by
    rw [wordGrowthFn_eq_card_closedBall, wordGrowthFn_eq_card_closedBall,
      subsetGrowthFn_eq_card_filter]
    refine ⟨?_, ?_⟩
    · refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn emb (fun z hz ↦ ?_)
        (fun z₁ _ z₂ _ heq ↦ hemb_inj heq))
      rw [Finset.mem_coe, mem_closedBall_iff_of_nonneg
        (Group.closure_freeAbelianStdGenFinset_eq_top l)
        (div_nonneg hr (Nat.cast_nonneg dmax))] at hz
      rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_closedBall_iff_of_nonneg
        (Group.closure_freeAbelianStdGenFinset_eq_top n) hr]
      refine ⟨?_, (hmem_range (emb z)).mpr ⟨z, rfl⟩⟩
      have h1 : (wordLen ε (emb z) : ℝ) ≤ (dmax : ℝ) * (wordLen εl z : ℝ) := by
        exact_mod_cast (hlen_emb z).2
      have h2 := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg dmax)
      rw [mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hdmax_pos.ne')] at h2
      exact h1.trans h2
    · let pull : (Fin n → Multiplicative ℤ) → (Fin l → Multiplicative ℤ) := fun w i ↦
        if hw : w ∈ (matrixMulHom Λ).range then
          (Classical.choose ((hmem_range w).mp hw)) i
        else 1
      refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn pull (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_))
      · rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_closedBall_iff_of_nonneg
          (Group.closure_freeAbelianStdGenFinset_eq_top n) hr] at hw
        obtain ⟨hw_len, hw_ran⟩ := hw
        let z := Classical.choose ((hmem_range w).mp hw_ran)
        have hz_eq : emb z = w := Classical.choose_spec ((hmem_range w).mp hw_ran)
        have h_pull_eq : pull w = z := by
          ext i
          dsimp only [pull]
          split_ifs with hw_m
          · rfl
          · exact absurd hw_ran hw_m
        rw [h_pull_eq, Finset.mem_coe, mem_closedBall_iff_of_nonneg
          (Group.closure_freeAbelianStdGenFinset_eq_top l) hr]
        have hlenR : (wordLen εl z : ℝ) ≤ (wordLen ε w : ℝ) := by
          have h := (hlen_emb z).1
          rw [hz_eq] at h
          exact_mod_cast h
        exact hlenR.trans hw_len
      · rw [Finset.coe_filter, Set.mem_ofPred_eq] at hw₁ hw₂
        have h1_ran : w₁ ∈ (matrixMulHom Λ).range := hw₁.2
        have h2_ran : w₂ ∈ (matrixMulHom Λ).range := hw₂.2
        have h1_eq := Classical.choose_spec ((hmem_range w₁).mp h1_ran)
        have h2_eq := Classical.choose_spec ((hmem_range w₂).mp h2_ran)
        have hz_eq : Classical.choose ((hmem_range w₁).mp h1_ran) =
            Classical.choose ((hmem_range w₂).mp h2_ran) := by
          ext i
          have hi := congrFun heq i
          dsimp only [pull] at hi
          rw [dite_eq_left h1_ran, dite_eq_left h2_ran] at hi
          exact congrArg Multiplicative.toAdd hi
        rw [← h1_eq, ← h2_eq, hz_eq]
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := wordGrowthFn_freeAbelianStdGenFinset_bigTheta l
  let N₀ : ℕ := max (n₀ * dmax) 1
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨c₁ / (dmax : ℝ) ^ l, div_pos hc₁ (pow_pos (Nat.cast_pos.mpr hdmax_pos) l),
    c₂, hc₂, N₀, hN₀_pos, fun r hr ↦ ?_⟩
  have hr_nn : 0 ≤ r := le_trans (Nat.cast_nonneg N₀) hr
  have hr_dmax : (n₀ : ℝ) ≤ r / (dmax : ℝ) := by
    have h1 : ((n₀ * dmax : ℕ) : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
    rw [Nat.cast_mul] at h1
    exact (le_div_iff₀ (Nat.cast_pos.mpr hdmax_pos)).mpr h1
  have hr_n0 : (n₀ : ℝ) ≤ r := by
    have hmul : (n₀ : ℝ) ≤ (n₀ : ℝ) * (dmax : ℝ) := by
      have h1 : (1 : ℝ) ≤ (dmax : ℝ) := by exact_mod_cast hdmax_pos
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n₀)
    have h1 : ((n₀ * dmax : ℕ) : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
    rw [Nat.cast_mul] at h1
    exact hmul.trans h1
  obtain ⟨hlo, _⟩ := hbd (r / (dmax : ℝ)) hr_dmax
  obtain ⟨_, hhi⟩ := hbd r hr_n0
  obtain ⟨hcard_lo, hcard_hi⟩ := hcard r hr_nn
  refine ⟨?_, hcard_hi.trans hhi⟩
  calc c₁ / (dmax : ℝ) ^ l * r ^ l = c₁ * (r / (dmax : ℝ)) ^ l := by rw [div_pow]; ring
    _ ≤ wordGrowthFn εl (r / (dmax : ℝ)) := hlo
    _ ≤ subsetGrowthFn ((matrixMulHom Λ).range : Set (Fin n → Multiplicative ℤ)) ε r := hcard_lo

/-- The image of a homomorphism `ψ : N →* N` on a finitely generated torsion-free commutative
group `N` has polynomial subset growth of degree `endRank ψ`. -/
theorem subsetGrowthFn_hom_range_bigTheta {N : Type*} [CommGroup N] [IsMulTorsionFree N]
    {T : Finset N} (hT : Subgroup.closure (T : Set N) = ⊤) (ψ : N →* N) :
    BigTheta (subsetGrowthFn (ψ.range : Set N) T) (fun r ↦ r ^ endRank ψ) := by
  classical
  obtain ⟨n, _, ⟨e₀⟩⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree hT
  let ePi : Multiplicative (Fin n → ℤ) ≃* (Fin n → Multiplicative ℤ) :=
    { toFun := fun x i ↦ Multiplicative.ofAdd (Multiplicative.toAdd x i)
      invFun := fun y ↦ Multiplicative.ofAdd fun i ↦ (y i).toAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext i; rfl
      map_mul' := fun _ _ ↦ by ext i; rfl }
  let e : N ≃* (Fin n → Multiplicative ℤ) := e₀.trans ePi
  let ψ' : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ) :=
    (e.toMonoidHom.comp ψ).comp e.symm.toMonoidHom
  let B : Matrix (Fin n) (Fin n) ℤ := homToMatrix ψ'
  have hB_eq : matrixMulHom B = ψ' := matrixMulHom_homToMatrix ψ'
  obtain ⟨l, hl, _, U, V, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form B
  let eU : (Fin n → Multiplicative ℤ) ≃* (Fin n → Multiplicative ℤ) :=
    { toFun := matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)
      invFun := matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)
      left_inv := fun x ↦ by
        change ((matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)).comp
          (matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ))) x = x
        rw [← matrixMulHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrixMulHom_one,
          MonoidHom.id_apply]
      right_inv := fun x ↦ by
        change ((matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).comp
          (matrixMulHom (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ))) x = x
        rw [← matrixMulHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixMulHom_one,
          MonoidHom.id_apply]
      map_mul' := (matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).map_mul }
  let eV : (Fin n → Multiplicative ℤ) ≃* (Fin n → Multiplicative ℤ) :=
    { toFun := matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ)
      invFun := matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)
      left_inv := fun x ↦ by
        change ((matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)).comp
          (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ))) x = x
        rw [← matrixMulHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrixMulHom_one,
          MonoidHom.id_apply]
      right_inv := fun x ↦ by
        change ((matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ)).comp
          (matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ))) x = x
        rw [← matrixMulHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixMulHom_one,
          MonoidHom.id_apply]
      map_mul' := (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ)).map_mul }
  let φ : N ≃* (Fin n → Multiplicative ℤ) := e.trans eU
  have himg_ran : φ '' (ψ.range : Set N) =
      ((matrixMulHom (Matrix.rectDiagonal n n d)).range : Set (Fin n → Multiplicative ℤ)) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, MonoidHom.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ) (e x), ?_⟩
      change ((matrixMulHom (Matrix.rectDiagonal n n d)).comp
          (matrixMulHom (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ))) (e x) =
        matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ) (e (ψ x))
      rw [← matrixMulHom_mul, ← hSNF, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.mul_one, matrixMulHom_mul, hB_eq]
      change matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ) (ψ' (e x)) = _
      simp [ψ']
    · rintro ⟨z, rfl⟩
      refine ⟨ψ (e.symm (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ) z)), ⟨_, rfl⟩, ?_⟩
      have he_eq : e (ψ (e.symm (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ) z))) =
          ψ' (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ) z) := by
        simp [ψ']
      change matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)
          (e (ψ (e.symm (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ) z)))) =
        matrixMulHom (Matrix.rectDiagonal n n d) z
      rw [he_eq, ← hB_eq]
      change ((matrixMulHom (U : Matrix (Fin n) (Fin n) ℤ)).comp
          ((matrixMulHom B).comp (matrixMulHom (V : Matrix (Fin n) (Fin n) ℤ)))) z = _
      rw [← matrixMulHom_mul, ← matrixMulHom_mul, ← Matrix.mul_assoc, hSNF]
  have hrank : endRank ψ = l := by
    have hcomp : e.toMonoidHom.comp ψ = ψ'.comp e.toMonoidHom := by
      ext x; simp [ψ']
    have hrank1 : endRank ψ = B.rank := by
      rw [endRank_conj_mulEquiv e hcomp, ← hB_eq, endRank_matrixMulHom]
    let lU : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      LinearEquiv.ofLinearMap (U : Matrix (Fin n) (Fin n) ℤ).mulVecLin
        (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ).mulVecLin
        (by
          rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mulVecLin_one])
        (by
          rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.mulVecLin_one])
    let lV : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      LinearEquiv.ofLinearMap (V : Matrix (Fin n) (Fin n) ℤ).mulVecLin
        (↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ).mulVecLin
        (by
          rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mulVecLin_one])
        (by
          rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.mulVecLin_one])
    have hrange_map : (LinearMap.range B.mulVecLin).map lU.toLinearMap =
        LinearMap.range (Matrix.rectDiagonal n n d).mulVecLin := by
      rw [← LinearMap.range_comp]
      change LinearMap.range ((U : Matrix (Fin n) (Fin n) ℤ).mulVecLin.comp B.mulVecLin) = _
      rw [← LinearMap.range_comp_of_range_eq_top _ lV.range, LinearMap.comp_assoc]
      change LinearMap.range
        (((U : Matrix (Fin n) (Fin n) ℤ).mulVecLin.comp B.mulVecLin).comp
          (V : Matrix (Fin n) (Fin n) ℤ).mulVecLin) = _
      rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hSNF]
    have hrank_diag : (Matrix.rectDiagonal n n d).rank = l := by
      let inc : (Fin l → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
        { toFun := fun z j ↦ if hj : (j : ℕ) < l then z ⟨j, hj⟩ else 0
          map_add' := fun x y ↦ by ext j; by_cases hj : (j : ℕ) < l <;> simp [hj]
          map_smul' := fun c x ↦ by ext j; by_cases hj : (j : ℕ) < l <;> simp [hj] }
      let L : (Fin l → ℤ) →ₗ[ℤ] LinearMap.range (Matrix.rectDiagonal n n d).mulVecLin :=
        LinearMap.codRestrict (LinearMap.range (Matrix.rectDiagonal n n d).mulVecLin)
          ((Matrix.rectDiagonal n n d).mulVecLin.comp inc) fun z ↦ ⟨inc z, rfl⟩
      have hbij : Function.Bijective L := by
        refine ⟨fun x y hxy ↦ ?_, fun ⟨y, v, hv⟩ ↦ ?_⟩
        · ext i
          have hi := congrFun (congrArg Subtype.val hxy) (Fin.castLE hl i)
          change (Matrix.rectDiagonal n n d).mulVec (inc x) (Fin.castLE hl i) =
              (Matrix.rectDiagonal n n d).mulVec (inc y) (Fin.castLE hl i) at hi
          rw [Matrix.rectDiagonal_mulVec_apply, Matrix.rectDiagonal_mulVec_apply,
            dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hl⟩,
            dite_eq_left ⟨i.isLt, lt_of_lt_of_le i.isLt hl⟩] at hi
          have hinc : ∀ z : Fin l → ℤ, inc z (Fin.castLE hl i) = z i := fun z ↦ by
            simp [inc, i.isLt]
          rw [hinc x, hinc y] at hi
          exact mul_left_cancel₀ (hd_pos i).ne' hi
        · refine ⟨fun i ↦ v (Fin.castLE hl i), Subtype.ext (funext fun i ↦ ?_)⟩
          change (Matrix.rectDiagonal n n d).mulVec (inc fun j ↦ v (Fin.castLE hl j)) i = y i
          rw [← hv, Matrix.mulVecLin_apply, Matrix.rectDiagonal_mulVec_apply,
            Matrix.rectDiagonal_mulVec_apply]
          by_cases hi : (i : ℕ) < l
          · rw [dite_eq_left ⟨hi, i.isLt⟩, dite_eq_left ⟨hi, i.isLt⟩]
            simp [inc, hi, Fin.castLE]
          · rw [dite_eq_right (fun h ↦ hi h.1), dite_eq_right (fun h ↦ hi h.1)]
      rw [Matrix.rank, ← (LinearEquiv.ofBijective L hbij).finrank_eq, Module.finrank_fin_fun]
    rw [hrank1, Matrix.rank, ← LinearEquiv.finrank_map_eq lU (LinearMap.range B.mulVecLin),
      hrange_map, ← Matrix.rank, hrank_diag]
  rw [hrank]
  have hθ_snf := subsetGrowthFn_rectDiagonal_range_bigTheta hl d hd_pos
  have hθ_img : BigTheta (subsetGrowthFn (φ '' (ψ.range : Set N))
      (Group.freeAbelianStdGenFinset n)) (fun r ↦ r ^ l) := by
    simpa only [himg_ran] using hθ_snf
  have hθ_back := subsetGrowthFn_mulEquiv_bigTheta φ.symm
    (Group.closure_freeAbelianStdGenFinset_eq_top n) hT hθ_img
  simpa only [Set.image_image, MulEquiv.symm_apply_apply, Set.image_id'] using hθ_back

end SubsetGrowth

/-! ### Twisted Conjugacy Class Growth in Virtually Abelian Groups (Theorem 4.1) -/

section ClassGrowthTheorem

/-- The maximum $\max\{\mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N) \mid g \in G,\,
[g_0]_\varphi \cap g N \neq \emptyset\}$ over all cosets of `N` meeting the twisted conjugacy
class `[g₀]_φ`. -/
noncomputable def maxClassLangEndRank {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (g₀ : G) : ℕ :=
  sSup {k : ℕ | ∃ g : G, MonoidHom.IsTwistedConj φ g₀ g ∧ k = langEndRank N φ hφ g}

/-- Definitional unfolding of `maxClassLangEndRank`. -/
theorem maxClassLangEndRank_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) (g₀ : G) :
    maxClassLangEndRank N φ hφ g₀ =
      sSup {k : ℕ | ∃ g : G, MonoidHom.IsTwistedConj φ g₀ g ∧ k = langEndRank N φ hφ g} := rfl

/-- Characterization of `maxClassLangEndRank` via any coset-representative set `A` covering
`G / N`. -/
theorem maxClassLangEndRank_eq_sup {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {A : Finset G}
    (hA_cover : ∀ g : G, ∃ a ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N a) (g₀ : G) :
    let A₀ : Finset G := by
      classical exact A.filter fun a ↦
        ∃ x : N, MonoidHom.IsTwistedConj φ g₀ (rightMulMap N a x)
    maxClassLangEndRank N φ hφ g₀ = A₀.sup (langEndRank N φ hφ) := by
  classical
  intro A₀
  have h_mem_A₀ : ∀ a : G, a ∈ A₀ ↔
      a ∈ A ∧ ∃ x : N, MonoidHom.IsTwistedConj φ g₀ (rightMulMap N a x) := fun a ↦ by
    dsimp only [A₀]; rw [Finset.mem_filter]
  have hS_bdd : BddAbove
      {k : ℕ | ∃ g : G, MonoidHom.IsTwistedConj φ g₀ g ∧ k = langEndRank N φ hφ g} := by
    refine ⟨A.sup (langEndRank N φ hφ), ?_⟩
    rintro k ⟨g, _, rfl⟩
    obtain ⟨a, haA, hga⟩ := hA_cover g
    rw [langEndRank_eq_of_mk'_eq N φ hφ hga]
    exact Finset.le_sup haA
  have hS_ne :
      ({k : ℕ | ∃ g : G, MonoidHom.IsTwistedConj φ g₀ g ∧ k = langEndRank N φ hφ g}).Nonempty :=
    ⟨langEndRank N φ hφ g₀, g₀, MonoidHom.IsTwistedConj.refl φ g₀, rfl⟩
  rw [maxClassLangEndRank_def]
  apply le_antisymm
  · refine csSup_le hS_ne ?_
    rintro k ⟨g, hg, rfl⟩
    obtain ⟨a, haA, hga⟩ := hA_cover g
    have hq : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk g := hga.symm
    rw [QuotientGroup.eq] at hq
    have hx_mem : g * a⁻¹ ∈ N := by
      simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem _ hq a
    have ha₀ : a ∈ A₀ := (h_mem_A₀ a).mpr ⟨haA, ⟨g * a⁻¹, hx_mem⟩, by
      simpa only [rightMulMap_apply, inv_mul_cancel_right] using hg⟩
    rw [langEndRank_eq_of_mk'_eq N φ hφ hga]
    exact Finset.le_sup ha₀
  · refine Finset.sup_le fun a ha₀ ↦ ?_
    obtain ⟨_, x, hx⟩ := (h_mem_A₀ a).mp ha₀
    rw [← langEndRank_mul_mem N φ hφ x.2 a]
    exact le_csSup hS_bdd ⟨rightMulMap N a x, hx, rfl⟩

private lemma maxClassLangEndRank_eq_univ_sup {G : Type*} [Group G] (N : Subgroup G)
    [hN_norm : N.Normal] [IsMulCommutative N] (φ : G →* G) (hφ : N.map φ ≤ N) {A : Finset G}
    (hA_cover : ∀ g : G, ∃ a ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N a) (g₀ : G)
    (A₀ : Finset G)
    (hA₀_iff : ∀ a : G, a ∈ A₀ ↔
      a ∈ A ∧ ∃ x : N, MonoidHom.IsTwistedConj φ g₀ (rightMulMap N a x)) :
    maxClassLangEndRank N φ hφ g₀ = Finset.univ.sup (fun a : A₀ ↦ langEndRank N φ hφ a.1) := by
  let S_ranks : Set ℕ :=
    {k : ℕ | ∃ g : G, MonoidHom.IsTwistedConj φ g₀ g ∧ k = langEndRank N φ hφ g}
  have h_bdd : BddAbove S_ranks := by
    refine ⟨A.sup (langEndRank N φ hφ), ?_⟩
    rintro k ⟨g, _, rfl⟩
    obtain ⟨a, haA, hga⟩ := hA_cover g
    rw [langEndRank_eq_of_mk'_eq N φ hφ hga]
    exact Finset.le_sup haA
  have h_ne : S_ranks.Nonempty :=
    ⟨langEndRank N φ hφ g₀, g₀, MonoidHom.IsTwistedConj.refl φ g₀, rfl⟩
  have hsup_attach : A₀.sup (langEndRank N φ hφ) =
      Finset.univ.sup (fun b : A₀ ↦ langEndRank N φ hφ b.1) := by
    let f₀ : A₀ → ℕ := fun b ↦ langEndRank N φ hφ b.1
    change A₀.sup (langEndRank N φ hφ) = Finset.univ.sup f₀
    apply le_antisymm
    · refine Finset.sup_le fun b hb ↦ ?_
      let b' : A₀ := ⟨b, hb⟩
      change f₀ b' ≤ Finset.univ.sup f₀
      exact Finset.le_sup (f := f₀) (Finset.mem_univ b')
    · refine Finset.sup_le fun b _ ↦ ?_
      change langEndRank N φ hφ b.1 ≤ A₀.sup (langEndRank N φ hφ)
      exact Finset.le_sup (f := langEndRank N φ hφ) b.2
  rw [← hsup_attach]
  change sSup S_ranks = A₀.sup (langEndRank N φ hφ)
  apply le_antisymm
  · refine csSup_le h_ne ?_
    rintro k ⟨g, hg, rfl⟩
    obtain ⟨a, haA, hga⟩ := hA_cover g
    have hq : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk g := hga.symm
    rw [QuotientGroup.eq] at hq
    have hx_mem : g * a⁻¹ ∈ N := by simpa [mul_assoc] using hN_norm.conj_mem _ hq a
    have ha₀ : a ∈ A₀ := (hA₀_iff a).mpr ⟨haA, ⟨g * a⁻¹, hx_mem⟩, by
      simpa only [rightMulMap_apply, inv_mul_cancel_right] using hg⟩
    have h_le : langEndRank N φ hφ a ≤ A₀.sup (langEndRank N φ hφ) := Finset.le_sup ha₀
    have h_eq : langEndRank N φ hφ g = langEndRank N φ hφ a :=
      langEndRank_eq_of_mk'_eq N φ hφ hga
    exact h_eq ▸ h_le
  · refine Finset.sup_le fun a ha ↦ ?_
    obtain ⟨_, x, hx⟩ := (hA₀_iff a).mp ha
    have h_mem : langEndRank N φ hφ (rightMulMap N a x) ∈ S_ranks :=
      ⟨rightMulMap N a x, hx, rfl⟩
    have h_le : langEndRank N φ hφ (rightMulMap N a x) ≤ sSup S_ranks :=
      le_csSup h_bdd h_mem
    have h_eq : langEndRank N φ hφ (rightMulMap N a x) = langEndRank N φ hφ a :=
      langEndRank_mul_mem N φ hφ x.2 a
    exact h_eq ▸ h_le

/-- **Twisted conjugacy class growth in virtually abelian groups**: for any finitely generated
virtually abelian group `G` generated by `S : Finset G`, any normal finite-index torsion-free
abelian subgroup `N ≤ G`, and any endomorphism `φ : G →* G` leaving `N` invariant
(`N.map φ ≤ N`), every twisted conjugacy class `[g₀]_φ` grows polynomially of degree
`maxClassLangEndRank N φ hφ g₀`:
`β_{[g₀]_φ ⊂ G}^S(r) = Θ(r ^ maxClassLangEndRank N φ hφ g₀)`. -/
theorem twistedConjClassGrowth_virtuallyAbelian {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (N : Subgroup G) [hN_norm : N.Normal]
    [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N] (φ : G →* G)
    (hφ : N.map φ ≤ N) (g₀ : G) :
    BigTheta (twistedConjClassGrowthFn φ g₀ S)
      (fun r ↦ r ^ maxClassLangEndRank N φ hφ g₀) := by
  classical
  have hG_fg : Group.FG G := Group.fg_iff.mpr ⟨(S : Set G), hS, S.finite_toSet⟩
  have hN_fg : Group.FG N := (Group.fg_iff_fg_of_finiteIndex N).mp inferInstance
  obtain ⟨T_set, hT_gen, hT_fin⟩ := Group.fg_iff.mp hN_fg
  let T : Finset N := hT_fin.toFinset
  have hT : Subgroup.closure (T : Set N) = ⊤ := by
    simpa only [T, Set.Finite.coe_toFinset] using hT_gen
  let _ : Fintype (G ⧸ N) := Subgroup.fintypeQuotientOfFiniteIndex
  let repQuot : (G ⧸ N) → G := fun q ↦
    if q = 1 then (1 : G) else Classical.choose (QuotientGroup.mk'_surjective N q)
  have hrep_one : repQuot 1 = 1 := ite_eq_left (by simp)
  have hrep_mk : ∀ q : G ⧸ N, QuotientGroup.mk' N (repQuot q) = q := fun q ↦ by
    dsimp only [repQuot]
    split_ifs with hq
    · subst hq; simp
    · exact Classical.choose_spec (QuotientGroup.mk'_surjective N q)
  let A : Finset G := Finset.univ.image repQuot
  have h1A : (1 : G) ∈ A := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, hrep_one⟩
  have hA_cover : ∀ g : G, ∃ c ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N c := fun g ↦
    ⟨repQuot (QuotientGroup.mk' N g), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      (hrep_mk (QuotientGroup.mk' N g)).symm⟩
  let A₀ : Finset G := A.filter fun a ↦
    ∃ x : N, MonoidHom.IsTwistedConj φ g₀ (rightMulMap N a x)
  have hA₀_iff : ∀ a : G, a ∈ A₀ ↔
      a ∈ A ∧ ∃ x : N, MonoidHom.IsTwistedConj φ g₀ (rightMulMap N a x) := fun a ↦ by
    dsimp only [A₀]; exact Finset.mem_filter
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨a, haA, hga⟩ := hA_cover g₀
    have hq : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk g₀ := hga.symm
    rw [QuotientGroup.eq] at hq
    have hx_mem : g₀ * a⁻¹ ∈ N := by simpa [mul_assoc] using hN_norm.conj_mem _ hq a
    exact ⟨a, (hA₀_iff a).mpr ⟨haA, ⟨g₀ * a⁻¹, hx_mem⟩, by
      simpa only [rightMulMap_apply, inv_mul_cancel_right] using
        MonoidHom.IsTwistedConj.refl φ g₀⟩⟩
  let a₀_wit : A₀ := ⟨hA₀_ne.choose, hA₀_ne.choose_spec⟩
  let _ : Nonempty A₀ := ⟨a₀_wit⟩
  have hmax_eq : maxClassLangEndRank N φ hφ g₀ =
      Finset.univ.sup (fun a : A₀ ↦ langEndRank N φ hφ a.1) :=
    maxClassLangEndRank_eq_univ_sup N φ hφ hA_cover g₀ A₀ hA₀_iff
  let xPick : A₀ → N := fun a ↦ Classical.choose ((hA₀_iff a.1).mp a.2).2
  have hxPick_spec : ∀ a : A₀, MonoidHom.IsTwistedConj φ g₀ (rightMulMap N a.1 (xPick a)) :=
    fun a ↦ Classical.choose_spec ((hA₀_iff a.1).mp a.2).2
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  let ranN : G → Set N := fun a ↦ (MonoidHom.commLangHom (twistedEndo N φ hφ a)).range
  let V : A₀ → Set N := fun a ↦
    ⋃ (c : eSet N φ A a.1),
      (fun w : N ↦ MulAut.conjNormal c.1 (xPick a) *
        (MulAut.conjNormal a.1 ⟨phiTwisted φ a.1 c.1, phiTwisted_mem_of_mem_eSet N φ c.2⟩)⁻¹ *
        w) '' ranN a.1
  have hclass_eq : {g : G | MonoidHom.IsTwistedConj φ g₀ g} =
      ⋃ a : A₀, rightMulMap N a.1 '' V a := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    refine ⟨?_, ?_⟩
    · intro hg
      obtain ⟨a, haA, hga⟩ := hA_cover g
      have hq : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk g := hga.symm
      rw [QuotientGroup.eq] at hq
      have hx_mem : g * a⁻¹ ∈ N := by simpa [mul_assoc] using hN_norm.conj_mem _ hq a
      let y : N := ⟨g * a⁻¹, hx_mem⟩
      have hy_eq : rightMulMap N a y = g := by
        simp only [rightMulMap_apply, y, inv_mul_cancel_right]
      have ha₀ : a ∈ A₀ := (hA₀_iff a).mpr ⟨haA, y, hy_eq ▸ hg⟩
      let a' : A₀ := ⟨a, ha₀⟩
      have hy_iff := (isTwistedConj_rightMulMap_iff N φ hφ hA_cover a y (xPick a')).mp
        (by rw [hy_eq]; exact hg.symm.trans (hxPick_spec a'))
      obtain ⟨c, hcE, _, z, hz⟩ := hy_iff
      refine ⟨a', y, Set.mem_iUnion.mpr ⟨⟨c, hcE⟩, ?_⟩, hy_eq⟩
      refine ⟨z * (twistedEndo N φ hφ a z)⁻¹, ⟨z, ?_⟩, hz.symm⟩
      dsimp only [a']
      simp [MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv]
    · rintro ⟨a, y, hyV, rfl⟩
      rw [Set.mem_iUnion] at hyV
      obtain ⟨⟨c, hcE⟩, w, ⟨z, hz⟩, hw⟩ := hyV
      have hz' : z * (twistedEndo N φ hφ a.1 z)⁻¹ = w := by
        simpa [MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, div_eq_mul_inv] using hz
      rw [← hz'] at hw
      have hy_conj : MonoidHom.IsTwistedConj φ (rightMulMap N a.1 y)
          (rightMulMap N a.1 (xPick a)) :=
        (isTwistedConj_rightMulMap_iff N φ hφ hA_cover a.1 y (xPick a)).mpr
          ⟨c, hcE, phiTwisted_mem_of_mem_eSet N φ hcE, z, hw.symm⟩
      exact (hxPick_spec a).trans hy_conj.symm
  have hV_θ : ∀ a : A₀, BigTheta (subsetGrowthFn (V a) T) (fun r ↦ r ^ langEndRank N φ hφ a.1) := by
    intro a
    have h_range_θ : BigTheta (subsetGrowthFn (ranN a.1) T)
        (fun r ↦ r ^ langEndRank N φ hφ a.1) := by
      dsimp only [ranN]
      rw [langEndRank_def]
      exact subsetGrowthFn_hom_range_bigTheta hT (MonoidHom.commLangHom (twistedEndo N φ hφ a.1))
    let _ : Nonempty (eSet N φ A a.1) :=
      ⟨⟨1, one_mem_eSet N φ h1A a.1⟩⟩
    have h_sup : (Finset.univ.sup fun _ : eSet N φ A a.1 ↦ langEndRank N φ hφ a.1) =
        langEndRank N φ hφ a.1 := by
      apply le_antisymm
      · exact Finset.sup_le fun _ _ ↦ le_rfl
      · exact Finset.le_sup (f := fun _ : eSet N φ A a.1 ↦ langEndRank N φ hφ a.1)
          (Finset.mem_univ ⟨1, one_mem_eSet N φ h1A a.1⟩)
    rw [← h_sup]
    refine subsetGrowthFn_iUnion_bigTheta fun c ↦ ?_
    exact subsetGrowthFn_leftMul_bigTheta (ranN a.1) hT _ h_range_θ
  have h_layer_θ : ∀ a : A₀,
      BigTheta (subsetGrowthFn (rightMulMap N a.1 '' V a) S)
        (fun r ↦ r ^ langEndRank N φ hφ a.1) := fun a ↦
    (subsetGrowthFn_rightMulMap_bigTheta_iff hS N hT a.1 (V a) (langEndRank N φ hφ a.1)).mpr
      (hV_θ a)
  change BigTheta (subsetGrowthFn {g : G | MonoidHom.IsTwistedConj φ g₀ g} S)
    (fun r ↦ r ^ maxClassLangEndRank N φ hφ g₀)
  rw [hclass_eq, hmax_eq]
  exact subsetGrowthFn_iUnion_bigTheta h_layer_θ

end ClassGrowthTheorem

end Papers.arxiv_2401_05046

end
