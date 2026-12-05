module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17375.ZeroFaces

import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Active Supports $P_*(s)$, Face CP Cones $\mathcal{F}(s)$, and Dual Strict Complementarity

This module formalizes active supports $P_*(s)$, face completely positive cones $\mathcal{F}(s)$,
complementary face decompositions, the rank-one dimension identity, and Lemma 3.2 (the upper-pair
positivity characterization of dual strict complementarity) from Section 3 of O. I. Kostyukova,
*Properties of the complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`):

1. **Face CP cones $\mathcal{F}(s)$ and linear spans**: `faceCpCone`, conic hull sum
   characterization `mem_faceCpCone_iff_exists_sum_hull`, linear span equivalence
   `span_faceCpCone_eq_span_rankOneSymm`, upper-pair span identity
   `span_rankOneSymm_normZeroFace_eq_span_upperPairs`, basis-subset extraction
   `exists_linearIndependent_subset_span_eq`, and the face rank-one dimension identity
   `finrank_span_rankOneSymm_normZeroFace`.
2. **Active supports $P_*(s)$ and uniqueness**: `activeSupport`, membership and support
   inclusions (`activeSupport_subset_zeroAnnihilator`,
   `apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport`), canonical uniqueness across
   maximal zero covers `range_activeSupport_eq_of_isMaximalZeroCover`, and entry vanishing
   `toMatrix_apply_eq_zero_of_mem_faceCpCone`.
3. **Complementary face decomposition and Lemma 3.2**: exact decomposition
   `mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone` and the upper-pair positivity
   characterizations of dual strict complementarity
   `isDualStrictlyComplementary_iff_exists_pos_upperPairs_add_faceCpCone` and
   `isDualStrictlyComplementary_iff_exists_pos_upperPairs`.

## Main declarations

- `Papers.arxiv_2404_17375.faceCpCone`,
  `Papers.arxiv_2404_17375.mem_faceCpCone_iff_exists_sum_hull`,
  `Papers.arxiv_2404_17375.span_faceCpCone_eq_span_rankOneSymm`,
  `Papers.arxiv_2404_17375.span_rankOneSymm_normZeroFace_eq_span_upperPairs`,
  `Papers.arxiv_2404_17375.finrank_span_rankOneSymm_normZeroFace`,
  `Papers.arxiv_2404_17375.exists_linearIndependent_subset_span_eq`.
- `Papers.arxiv_2404_17375.activeSupport`,
  `Papers.arxiv_2404_17375.activeSupport_subset_zeroAnnihilator`,
  `Papers.arxiv_2404_17375.range_activeSupport_eq_of_isMaximalZeroCover`,
  `Papers.arxiv_2404_17375.toMatrix_apply_eq_zero_of_mem_faceCpCone`.
- `Papers.arxiv_2404_17375.mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone`,
  `Papers.arxiv_2404_17375.isDualStrictlyComplementary_iff_exists_pos_upperPairs_add_faceCpCone`,
  `Papers.arxiv_2404_17375.isDualStrictlyComplementary_iff_exists_pos_upperPairs`.

## Source correspondence

`Complement.tex`, Section 3 (`\label{S-3}`, lines 287–318):
- Active support $P_*(s)$, equations `(\ref{1})`–`(\ref{1.10})`, rank identity
  `(\ref{rank1})`, and Lemma 3.2: `activeSupport`, `faceCpCone`,
  `mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone`, `toMatrix_apply_eq_zero_of_mem_faceCpCone`,
  `exists_linearIndependent_subset_span_eq`, `finrank_span_rankOneSymm_normZeroFace`,
  `isDualStrictlyComplementary_iff_exists_pos_upperPairs`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

section ActiveSupportAndFaceCone

/-- Face completely positive cone $\mathcal{F}(s) = \mathrm{cone}\{t t^\top : t \in T_a(s, X^0)\}$
packaged as a `PointedCone ℝ (Matrix.SymmFrobenius P)`. -/
def faceCpCone {P ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) (s : σ) :
    PointedCone ℝ (Matrix.SymmFrobenius P) :=
  PointedCone.hull ℝ (rankOneSymm '' normZeroFace τ J_part s)

/-- Definitional equality for `faceCpCone`. -/
lemma faceCpCone_def {P ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) (s : σ) :
    faceCpCone τ J_part s = PointedCone.hull ℝ (rankOneSymm '' normZeroFace τ J_part s) := rfl

lemma mem_hull_of_convex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {v : E} :
    v ∈ PointedCone.hull ℝ C ↔ v = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ u ∈ C, v = c • u := by
  let S : Set E := { w | w = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ u ∈ C, w = c • u }
  let Scone : PointedCone ℝ E :=
    PointedCone.ofConeComb S ⟨0, Or.inl rfl⟩ (by
      rintro x hx y hy a ha b hb
      have hsmul : ∀ {z : E} {r : ℝ}, z ∈ S → 0 ≤ r → r • z ∈ S := fun {z r} hz hr ↦ by
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · exact Or.inl (zero_smul ℝ z)
        · rcases hz with rfl | ⟨c, hc, u, hu, rfl⟩
          · exact Or.inl (smul_zero r)
          · exact Or.inr ⟨r * c, mul_pos hr_pos hc, u, hu, (mul_smul r c u).symm⟩
      rcases hsmul hx ha with hax0 | ⟨c₁, hc₁, u₁, hu₁, hax⟩
      · rw [hax0, zero_add]; exact hsmul hy hb
      · rcases hsmul hy hb with hby0 | ⟨c₂, hc₂, u₂, hu₂, hby⟩
        · rw [hby0, add_zero]; exact Or.inr ⟨c₁, hc₁, u₁, hu₁, hax⟩
        · have hsum_pos : 0 < c₁ + c₂ := add_pos hc₁ hc₂
          refine Or.inr ⟨c₁ + c₂, hsum_pos,
            (c₁ / (c₁ + c₂)) • u₁ + (c₂ / (c₁ + c₂)) • u₂,
            hC hu₁ hu₂ (div_nonneg hc₁.le hsum_pos.le) (div_nonneg hc₂.le hsum_pos.le)
              (by rw [← add_div, div_self hsum_pos.ne']), ?_⟩
          rw [hax, hby, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
            mul_div_cancel₀ _ hsum_pos.ne'])
  change v ∈ (PointedCone.hull ℝ C : Set E) ↔ v ∈ S
  refine ⟨fun hv ↦ Submodule.span_le (p := Scone).mpr ?_ hv, ?_⟩
  · intro u hu; exact Or.inr ⟨1, zero_lt_one, u, hu, (one_smul ℝ u).symm⟩
  · rintro (rfl | ⟨c, hc, u, hu, rfl⟩)
    · exact (PointedCone.hull ℝ C).zero_mem
    · exact (PointedCone.hull ℝ C).smul_mem hc.le (PointedCone.subset_hull hu)

/-- For `v ∈ PointedCone.hull ℝ (normZeroFace τ J_part s)`, `rankOneSymm v ∈ faceCpCone τ J_part s`.
-/
theorem rankOneSymm_mem_faceCpCone_of_mem_hull {P ι σ : Type*} {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} {s : σ} {v : P → ℝ}
    (hv : v ∈ PointedCone.hull ℝ (normZeroFace τ J_part s)) :
    rankOneSymm v ∈ faceCpCone τ J_part s := by
  rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp hv with
    rfl | ⟨c, hc, u, hu, rfl⟩
  · rw [rankOneSymm_zero]; exact (faceCpCone τ J_part s).zero_mem
  · rw [rankOneSymm_smul]
    exact (faceCpCone τ J_part s).smul_mem (sq_nonneg c) (PointedCone.subset_hull ⟨u, hu, rfl⟩)

/-- For `i, j ∈ J_part s`, `rankOneSymm (τ i + τ j) ∈ faceCpCone τ J_part s`. -/
theorem rankOneSymm_add_mem_faceCpCone {P ι σ : Type*} {τ : ι → P → ℝ} {J_part : σ → Finset ι}
    {s : σ} {i j : ι} (hi : i ∈ J_part s) (hj : j ∈ J_part s) :
    rankOneSymm (τ i + τ j) ∈ faceCpCone τ J_part s := by
  have hmid : (1 / 2 : ℝ) • τ i + (1 / 2 : ℝ) • τ j ∈ normZeroFace τ J_part s :=
    (convex_normZeroFace τ J_part s) (tau_mem_normZeroFace τ J_part hi)
      (tau_mem_normZeroFace τ J_part hj) (by positivity) (by positivity) (by ring)
  have h2 : τ i + τ j = (2 : ℝ) • ((1 / 2 : ℝ) • τ i + (1 / 2 : ℝ) • τ j) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h2]
  exact rankOneSymm_mem_faceCpCone_of_mem_hull <|
    (PointedCone.hull ℝ _).smul_mem (by positivity) (PointedCone.subset_hull hmid)

/-- Finite rank-one sum characterization of `faceCpCone τ J_part s` via vectors in
`PointedCone.hull ℝ (normZeroFace τ J_part s)`. -/
theorem mem_faceCpCone_iff_exists_sum_hull {P ι σ : Type*} {τ : ι → P → ℝ} {J_part : σ → Finset ι}
    {s : σ} {U : Matrix.SymmFrobenius P} :
    U ∈ faceCpCone τ J_part s ↔
      ∃ (m : ℕ) (t : Fin m → P → ℝ),
        (∀ i : Fin m, t i ∈ PointedCone.hull ℝ (normZeroFace τ J_part s)) ∧
        U = ∑ i : Fin m, rankOneSymm (t i) := by
  refine ⟨fun hU ↦ ?_, fun ⟨m, t, ht, hEq⟩ ↦
    hEq ▸ Submodule.sum_mem _ fun i _ ↦ rankOneSymm_mem_faceCpCone_of_mem_hull (ht i)⟩
  let Scone : PointedCone ℝ (Matrix.SymmFrobenius P) :=
    PointedCone.ofConeComb
      { W | ∃ (m : ℕ) (t : Fin m → P → ℝ),
          (∀ i, t i ∈ PointedCone.hull ℝ (normZeroFace τ J_part s)) ∧
          W = ∑ i, rankOneSymm (t i) }
      ⟨0, 0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
      (by
        rintro _ ⟨m₁, t₁, ht₁, rfl⟩ _ ⟨m₂, t₂, ht₂, rfl⟩ a ha b hb
        let t : Fin (m₁ + m₂) → P → ℝ :=
          Fin.addCases (fun i ↦ √a • t₁ i) (fun i ↦ √b • t₂ i)
        refine ⟨m₁ + m₂, t, fun i ↦ ?_, ?_⟩
        · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
          · simp only [t, Fin.addCases_left]
            exact (PointedCone.hull ℝ _).smul_mem (Real.sqrt_nonneg a) (ht₁ j)
          · simp only [t, Fin.addCases_right]
            exact (PointedCone.hull ℝ _).smul_mem (Real.sqrt_nonneg b) (ht₂ j)
        · rw [Fin.sum_univ_add]
          simp only [t, Fin.addCases_left, Fin.addCases_right, rankOneSymm_smul,
            Real.sq_sqrt ha, Real.sq_sqrt hb, ← Finset.smul_sum])
  have hle : faceCpCone τ J_part s ≤ Scone := by
    rw [faceCpCone_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨1, fun _ ↦ u, fun _ ↦ PointedCone.subset_hull hu, by simp⟩
  exact hle hU

/-- The linear span of `faceCpCone τ J_part s` equals the linear span of
`rankOneSymm '' normZeroFace τ J_part s`. -/
theorem span_faceCpCone_eq_span_rankOneSymm {P ι σ : Type*} (τ : ι → P → ℝ)
    (J_part : σ → Finset ι) (s : σ) :
    Submodule.span ℝ (faceCpCone τ J_part s : Set (Matrix.SymmFrobenius P)) =
      Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s) := by
  refine le_antisymm ?_ (Submodule.span_mono PointedCone.subset_hull)
  rw [Submodule.span_le]
  intro X hX
  obtain ⟨m, t, ht, rfl⟩ := mem_faceCpCone_iff_exists_sum_hull.mp hX
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp (ht i) with
    hi0 | ⟨c, -, u, hu, hti⟩
  · rw [hi0, rankOneSymm_zero]; exact Submodule.zero_mem _
  · rw [hti, rankOneSymm_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)

private lemma rankOneSymm_mem_span_upperPairs {Q ι : Type*} [LinearOrder ι] (I_b : Finset ι)
    (τ : ι → (Q → ℝ)) {v : Q → ℝ} (hv : v ∈ Submodule.span ℝ (τ '' (I_b : Set ι))) :
    rankOneSymm v ∈ Submodule.span ℝ
      ((fun p : ι × ι ↦ rankOneSymm (τ p.1 + τ p.2)) '' (upperPairs I_b : Set (ι × ι))) := by
  set S := Submodule.span ℝ
    ((fun p : ι × ι ↦ rankOneSymm (τ p.1 + τ p.2)) '' (upperPairs I_b : Set (ι × ι)))
  have hdiag : ∀ i ∈ I_b, rankOneSymm (τ i) ∈ S := fun i hi ↦ by
    have hmem : rankOneSymm (τ i + τ i) ∈ S :=
      Submodule.subset_span ⟨(i, i), mem_upperPairs_iff.mpr ⟨hi, hi, le_rfl⟩, rfl⟩
    have h4 : (1 / 4 : ℝ) • rankOneSymm (τ i + τ i) = rankOneSymm (τ i) := by
      ext r c; simp only [map_smul, Matrix.smul_apply, toMatrix_rankOneSymm_apply,
        Pi.add_apply, smul_eq_mul]; ring
    exact h4 ▸ S.smul_mem (1 / 4 : ℝ) hmem
  have hpol : ∀ i ∈ I_b, ∀ j ∈ I_b,
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.vecMulVec (τ i) (τ j) + Matrix.vecMulVec (τ j) (τ i))
        (by ext r c; simp [Matrix.vecMulVec_apply, mul_comm, add_comm]) ∈ S := by
    intro i hi j hj
    have hadd : rankOneSymm (τ i + τ j) ∈ S := by
      rcases le_total i j with hij | hji
      · exact Submodule.subset_span ⟨(i, j), mem_upperPairs_iff.mpr ⟨hi, hj, hij⟩, rfl⟩
      · exact (add_comm (τ j) (τ i)) ▸
          Submodule.subset_span ⟨(j, i), mem_upperPairs_iff.mpr ⟨hj, hi, hji⟩, rfl⟩
    have heq : Matrix.SymmFrobenius.ofIsSymm
        (Matrix.vecMulVec (τ i) (τ j) + Matrix.vecMulVec (τ j) (τ i))
        (by ext r c; simp [Matrix.vecMulVec_apply, mul_comm, add_comm]) =
        rankOneSymm (τ i + τ j) - rankOneSymm (τ i) - rankOneSymm (τ j) := by
      ext r c
      simp only [map_sub, Matrix.sub_apply, toMatrix_rankOneSymm_apply, Pi.add_apply]
      change (Matrix.vecMulVec (τ i) (τ j) r c + Matrix.vecMulVec (τ j) (τ i) r c) =
        (τ i r + τ j r) * (τ i c + τ j c) - τ i r * τ i c - τ j r * τ j c
      simp only [Matrix.vecMulVec_apply]
      ring
    rw [heq]; exact S.sub_mem (S.sub_mem hadd (hdiag i hi)) (hdiag j hj)
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hv
  have hexp : rankOneSymm (∑ i ∈ I_b, α i • τ i) =
      (1 / 2 : ℝ) • ∑ i ∈ I_b, ∑ j ∈ I_b, (α i * α j) •
        Matrix.SymmFrobenius.ofIsSymm
          (Matrix.vecMulVec (τ i) (τ j) + Matrix.vecMulVec (τ j) (τ i))
          (by ext r c; simp [Matrix.vecMulVec_apply, mul_comm, add_comm]) := by
    ext r c
    simp only [toMatrix_rankOneSymm_apply, Finset.sum_apply, Pi.smul_apply, map_smul,
      map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hterm : ∀ i j : ι, (Matrix.SymmFrobenius.ofIsSymm
        (Matrix.vecMulVec (τ i) (τ j) + Matrix.vecMulVec (τ j) (τ i))
        (by ext r c; simp [Matrix.vecMulVec_apply, mul_comm, add_comm])).toMatrix r c =
        τ i r * τ j c + τ j r * τ i c := fun i j ↦ rfl
    simp_rw [hterm]
    have h1 : (∑ i ∈ I_b, α i * τ i r) * (∑ j ∈ I_b, α j * τ j c) =
        ∑ i ∈ I_b, ∑ j ∈ I_b, α i * α j * (τ i r * τ j c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : ∑ i ∈ I_b, ∑ j ∈ I_b, α i * α j * (τ i r * τ j c) =
        ∑ i ∈ I_b, ∑ j ∈ I_b, α i * α j * (τ j r * τ i c) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc (∑ i ∈ I_b, α i * τ i r) * (∑ j ∈ I_b, α j * τ j c)
      _ = (1 / 2 : ℝ) * ((∑ i ∈ I_b, ∑ j ∈ I_b, α i * α j * (τ i r * τ j c)) +
            (∑ i ∈ I_b, ∑ j ∈ I_b, α i * α j * (τ j r * τ i c))) := by
            rw [h1, ← hswap]; ring
      _ = (1 / 2 : ℝ) * ∑ i ∈ I_b, ∑ j ∈ I_b, α i * α j * (τ i r * τ j c + τ j r * τ i c) := by
            congr 1; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  exact S.smul_mem (1 / 2 : ℝ) <| S.sum_mem fun i hi ↦ S.sum_mem fun j hj ↦
    S.smul_mem (α i * α j) (hpol i hi j hj)

/-- For any spanning subset `I_b ⊆ J_part s` (`span (τ '' I_b) = span (τ '' J_part s)`), the
linear span of `{rankOneSymm t : t ∈ normZeroFace τ J_part s}` equals the linear span of
`{rankOneSymm (τ i + τ j) : (i, j) ∈ upperPairs I_b}`. -/
theorem span_rankOneSymm_normZeroFace_eq_span_upperPairs {Q ι σ : Type*} [LinearOrder ι]
    (τ : ι → Q → ℝ) (J_part : σ → Finset ι) (s : σ) {I_b : Finset ι} (hsub : I_b ⊆ J_part s)
    (hspan : Submodule.span ℝ (τ '' (I_b : Set ι)) =
      Submodule.span ℝ (τ '' (J_part s : Set ι))) :
    Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s) =
      Submodule.span ℝ ((fun p : ι × ι ↦ rankOneSymm (τ p.1 + τ p.2)) ''
        (upperPairs I_b : Set (ι × ι))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨t, ht, rfl⟩
    have ht_span : t ∈ Submodule.span ℝ (τ '' (I_b : Set ι)) := by
      rw [hspan]
      exact convexHull_min Submodule.subset_span (Submodule.convex _) ht
    exact rankOneSymm_mem_span_upperPairs I_b τ ht_span
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp (Finset.mem_coe.mp hp)
    have hmem := rankOneSymm_add_mem_faceCpCone (τ := τ) (J_part := J_part)
      (hsub hp1) (hsub hp2)
    rw [← span_faceCpCone_eq_span_rankOneSymm]
    exact Submodule.subset_span hmem

/-- **Face rank-one dimension identity**: for any basis subset `J_b ⊆ J_part s` of
`{τ j : j ∈ J_part s}`, both `Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s)` and
`Submodule.span ℝ (Set.range fun p : ↥(upperPairs J_b) ↦ rankOneSymm (τ p.1.1 + τ p.1.2))` have
dimension `(upperPairs J_b).card = J_b.card * (J_b.card + 1) / 2`. -/
theorem finrank_span_rankOneSymm_normZeroFace {Q ι σ : Type*} [LinearOrder ι]
    (τ : ι → Q → ℝ) (J_part : σ → Finset ι) (s : σ) {J_b : Finset ι} (hsub : J_b ⊆ J_part s)
    (hli : LinearIndependent ℝ (fun j : ↥J_b ↦ τ j))
    (hspan : Submodule.span ℝ (τ '' (J_b : Set ι)) =
      Submodule.span ℝ (τ '' (J_part s : Set ι))) :
    Module.finrank ℝ (Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s)) =
      Module.finrank ℝ
        (Submodule.span ℝ
          (Set.range fun p : ↥(upperPairs J_b) ↦ rankOneSymm (τ p.1.1 + τ p.1.2))) ∧
    Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range fun p : ↥(upperPairs J_b) ↦ rankOneSymm (τ p.1.1 + τ p.1.2))) =
      (upperPairs J_b).card := by
  have himg_range : ((fun p : ι × ι ↦ rankOneSymm (τ p.1 + τ p.2)) ''
      (upperPairs J_b : Set (ι × ι))) =
      Set.range (fun p : ↥(upperPairs J_b) ↦ rankOneSymm (τ p.1.1 + τ p.1.2)) := by
    ext X; simp
  have hli_up : LinearIndependent ℝ
      (fun p : ↥(upperPairs J_b) ↦ rankOneSymm (τ p.1.1 + τ p.1.2)) :=
    linearIndependent_upperPairs_outerSelf_add hli
  refine ⟨by rw [span_rankOneSymm_normZeroFace_eq_span_upperPairs τ J_part s hsub hspan,
    himg_range], ?_⟩
  rw [finrank_span_eq_card hli_up, Fintype.card_coe]

/-- Extraction of a linearly independent spanning subset `I_b ⊆ I` for any finite family
`τ : ι → E` over `ℝ`. -/
theorem exists_linearIndependent_subset_span_eq {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (I : Finset ι) (τ : ι → E) :
    ∃ I_b : Finset ι, I_b ⊆ I ∧ LinearIndependent ℝ (fun j : ↥I_b ↦ τ j) ∧
      Submodule.span ℝ (τ '' (I_b : Set ι)) = Submodule.span ℝ (τ '' (I : Set ι)) := by
  classical
  let fam : Finset (Finset ι) :=
    I.powerset.filter fun B ↦ LinearIndependent ℝ (fun j : ↥B ↦ τ j)
  have hemp : ∅ ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset I), linearIndependent_empty_type⟩
  obtain ⟨I_b, hIb_mem, hIb_max⟩ := fam.exists_max_image Finset.card ⟨∅, hemp⟩
  obtain ⟨hIb_pow, hIb_li⟩ := Finset.mem_filter.mp hIb_mem
  have hIb_sub : I_b ⊆ I := Finset.mem_powerset.mp hIb_pow
  refine ⟨I_b, hIb_sub, hIb_li, le_antisymm (Submodule.span_mono (Set.image_mono hIb_sub)) ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨j, hjI, rfl⟩
  by_contra hj_not_span
  have hj_not_Ib : j ∉ I_b := fun hjIb ↦
    hj_not_span (Submodule.subset_span ⟨j, hjIb, rfl⟩)
  have hins_li : LinearIndependent ℝ (fun k : ↥(insert j I_b) ↦ τ k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let G : ι → E := fun k ↦ if hk : k ∈ insert j I_b then g ⟨k, hk⟩ • τ k else 0
    have hsplit : ∑ i : ↥(insert j I_b), g i • τ i.1 =
        g ⟨j, Finset.mem_insert_self j I_b⟩ • τ j +
          ∑ k : ↥I_b, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • τ k.1 := by
      have h1 : ∑ i : ↥(insert j I_b), g i • τ i.1 = ∑ i ∈ (insert j I_b).attach, G i.1 :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [G, i.2, ↓reduceDIte]
      rw [h1, Finset.sum_attach (insert j I_b) G, Finset.sum_insert hj_not_Ib]
      congr 1
      · simp only [G, Finset.mem_insert_self, ↓reduceDIte]
      · rw [← Finset.sum_coe_sort (s := I_b)]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [G, Finset.mem_insert_of_mem k.2, ↓reduceDIte]
    by_cases hgj : g ⟨j, Finset.mem_insert_self j I_b⟩ = 0
    · have hsum_Ib : ∑ k : ↥I_b,
          g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • τ k.1 = 0 := by
        have hg' := hg
        rw [hsplit, hgj, zero_smul, zero_add] at hg'
        exact hg'
      have hall0 := Fintype.linearIndependent_iff.mp hIb_li
        (fun k : ↥I_b ↦ g ⟨k.1, Finset.mem_insert_of_mem k.2⟩) hsum_Ib
      intro k
      rcases Finset.mem_insert.mp k.2 with hkj | hkIb
      · have hkeq : k = ⟨j, Finset.mem_insert_self j I_b⟩ := Subtype.ext hkj
        exact hkeq ▸ hgj
      · exact hall0 ⟨k.1, hkIb⟩
    · exfalso
      apply hj_not_span
      let c₀ : ℝ := g ⟨j, Finset.mem_insert_self j I_b⟩
      have htau_eq : τ j = ∑ k : ↥I_b,
          (-(c₀⁻¹ * g ⟨k.1, Finset.mem_insert_of_mem k.2⟩)) • τ k.1 := by
        have hsplit0 : c₀ • τ j +
            ∑ k : ↥I_b, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • τ k.1 = 0 := hsplit ▸ hg
        have hcj : c₀ • τ j = -∑ k : ↥I_b, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • τ k.1 :=
          eq_neg_of_add_eq_zero_left hsplit0
        calc τ j = c₀⁻¹ • (c₀ • τ j) := (inv_smul_smul₀ hgj (τ j)).symm
          _ = c₀⁻¹ • (-∑ k : ↥I_b, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • τ k.1) := by rw [hcj]
          _ = ∑ k : ↥I_b, (-(c₀⁻¹ * g ⟨k.1, Finset.mem_insert_of_mem k.2⟩)) • τ k.1 := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, neg_smul]
      rw [htau_eq]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
  have hins_mem : insert j I_b ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_coe.mp hjI) hIb_sub), hins_li⟩
  have hle := hIb_max (insert j I_b) hins_mem
  rw [Finset.card_insert_of_notMem hj_not_Ib] at hle
  omega

variable {P : Type*} [Fintype P]

/-- Active support $P_*(s) = \bigcup_{j \in J(s)} \mathrm{supp}(\tau(j)) \subseteq P$ of subset
`J_part s`. -/
noncomputable def activeSupport {ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) (s : σ) :
    Finset P :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun k ↦ ∃ j ∈ J_part s, k ∈ vecSupp (τ j)

/-- Definitional filter formula for `activeSupport`. -/
lemma activeSupport_def {ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) (s : σ) :
    activeSupport τ J_part s =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun k ↦ ∃ j ∈ J_part s, k ∈ vecSupp (τ j)) := rfl

/-- Membership characterization for `activeSupport τ J_part s`. -/
@[simp, grind =] lemma mem_activeSupport_iff {ι σ : Type*} {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} {s : σ} {k : P} :
    k ∈ activeSupport τ J_part s ↔ ∃ j ∈ J_part s, k ∈ vecSupp (τ j) := by
  classical simp [activeSupport]

/-- Finset `biUnion` representation of `activeSupport` when `[DecidableEq P]`. -/
theorem activeSupport_eq_biUnion {ι σ : Type*} [DecidableEq P] (τ : ι → P → ℝ)
    (J_part : σ → Finset ι) (s : σ) :
    activeSupport τ J_part s = (J_part s).biUnion fun j ↦ vecSupp (τ j) := by
  ext k; simp

/-- For `j ∈ J_part s`, `vecSupp (τ j) ⊆ activeSupport τ J_part s`. -/
theorem vecSupp_subset_activeSupport {ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι)
    {s : σ} {j : ι} (hj : j ∈ J_part s) :
    vecSupp (τ j) ⊆ activeSupport τ J_part s :=
  fun _ hk ↦ mem_activeSupport_iff.mpr ⟨j, hj, hk⟩

/-- Under condition **b)** (`IsZeroCover`), `activeSupport τ J_part s ⊆ zeroAnnihilator X₀ (τ j)`
for every `s ∈ S` and `j ∈ J_part s`. -/
theorem activeSupport_subset_zeroAnnihilator {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    {J : Finset ι} {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι}
    (hcov : IsZeroCover X₀ J τ S J_part) {s : σ} (hs : s ∈ S) {j : ι} (hj : j ∈ J_part s) :
    activeSupport τ J_part s ⊆ zeroAnnihilator X₀ (τ j) := by
  intro k hk
  obtain ⟨i, hi, hik⟩ := mem_activeSupport_iff.mp hk
  exact hcov.2.2.1 s hs j hj i hi hik

/-- Every `t ∈ normZeroFace τ J_part s` vanishes outside `activeSupport τ J_part s`. -/
theorem apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport {ι σ : Type*} {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} {s : σ} {t : P → ℝ} (ht : t ∈ normZeroFace τ J_part s) {k : P}
    (hk : k ∉ activeSupport τ J_part s) : t k = 0 := by
  obtain ⟨w, -, -, rfl⟩ := mem_convexHull_image_finset_iff.mp ht
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hnot : k ∉ vecSupp (τ j) := fun hkj ↦ hk (vecSupp_subset_activeSupport τ J_part hj hkj)
  rw [notMem_vecSupp_iff.mp hnot, mul_zero]

/-- When `(J_part s).Nonempty` and `∀ j ∈ J_part s, τ j ∈ Optimization.piStdSimplex P`,
`activeSupport τ J_part s` is nonempty. -/
theorem activeSupport_nonempty {ι σ : Type*} {τ : ι → P → ℝ} {J_part : σ → Finset ι} {s : σ}
    (hne : (J_part s).Nonempty) (hτ : ∀ j ∈ J_part s, τ j ∈ Optimization.piStdSimplex P) :
    (activeSupport τ J_part s).Nonempty := by
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨k₀, hk₀⟩ := vecSupp_nonempty_of_mem_piStdSimplex (hτ j₀ hj₀)
  exact ⟨k₀, vecSupp_subset_activeSupport τ J_part hj₀ hk₀⟩

private lemma range_activeSupport_eq_canonical {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) (hne : (normZeroSet X₀).Nonempty) {J : Finset ι}
    {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) :
    (activeSupport τ J_part '' (S : Set σ)) =
      { Q : Finset P | ∃ C : Finset (P → ℝ),
          IsMaximalZeroClique X₀ (zeroVertices X₀) id C ∧
          Q = activeSupport id (fun D ↦ D) C } := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  obtain ⟨-, hall_max, hsurj⟩ := (isMaximalZeroCover_iff_maximalCliques hX₀ hτ hJne).mp hmax
  have h_img_cl : ∀ {C : Finset ι}, IsZeroClique X₀ J τ C →
      IsZeroClique X₀ (zeroVertices X₀) id (C.image τ) := fun {C} hC ↦ by
    refine ⟨fun v hv ↦ ?_, hC.2.1.image τ, fun u hu v hv ↦ ?_⟩
    · obtain ⟨j, hjC, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_zeroVertices_iff hX₀).mpr (hJ.2 ▸ ⟨j, Finset.mem_coe.mpr (hC.1 hjC), rfl⟩)
    · obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hjC, rfl⟩ := Finset.mem_image.mp hv
      exact hC.2.2 i hiC j hjC
  have h_pre_cl : ∀ {D : Finset (P → ℝ)}, IsZeroClique X₀ (zeroVertices X₀) id D →
      IsZeroClique X₀ J τ (J.filter fun j ↦ τ j ∈ D) ∧
      (J.filter fun j ↦ τ j ∈ D).image τ = D := fun {D} hD ↦ by
    have himg : (J.filter fun j ↦ τ j ∈ D).image τ = D := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨j, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv, fun hvD ↦ ?_⟩
      have hv_set : v ∈ τ '' (J : Set ι) :=
        hJ.2.symm ▸ (mem_zeroVertices_iff hX₀).mp (hD.1 hvD)
      obtain ⟨j, hjJ, hvj⟩ := hv_set
      exact ⟨j, ⟨Finset.mem_coe.mp hjJ, hvj ▸ hvD⟩, hvj⟩
    refine ⟨⟨Finset.filter_subset _ J, ?_, fun i hi j hj ↦ ?_⟩, himg⟩
    · obtain ⟨v₀, hv₀⟩ := hD.2.1
      obtain ⟨j₀, hj₀, -⟩ := Finset.mem_image.mp (himg.symm ▸ hv₀)
      exact ⟨j₀, hj₀⟩
    · exact hD.2.2 (τ i) (Finset.mem_filter.mp hi).2 (τ j) (Finset.mem_filter.mp hj).2
  ext Q
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hs_max := hall_max s hs
    refine ⟨(J_part s).image τ, ⟨h_img_cl hs_max.1, fun D hD hsub ↦ ?_⟩, ?_⟩
    · obtain ⟨hD_cl, hD_img⟩ := h_pre_cl hD
      have hsub_J : J_part s ⊆ J.filter fun j ↦ τ j ∈ D := fun j hj ↦
        Finset.mem_filter.mpr ⟨hs_max.1.1 hj, hsub (Finset.mem_image_of_mem τ hj)⟩
      rw [← hD_img, ← hs_max.2 _ hD_cl hsub_J]
    · ext k; simp
  · rintro ⟨D, hD_max, rfl⟩
    obtain ⟨hD_cl, hD_img⟩ := h_pre_cl hD_max.1
    have hpre_max : IsMaximalZeroClique X₀ J τ (J.filter fun j ↦ τ j ∈ D) := by
      refine ⟨hD_cl, fun C' hC' hsub ↦ ?_⟩
      have himg_eq : C'.image τ = D :=
        (hD_max.2 (C'.image τ) (h_img_cl hC') (hD_img ▸ Finset.image_subset_image hsub)).symm
      refine Finset.Subset.antisymm hsub fun j hj ↦ Finset.mem_filter.mpr ⟨hC'.1 hj, ?_⟩
      rw [← himg_eq]; exact Finset.mem_image_of_mem τ hj
    obtain ⟨s, hs, hEq⟩ := hsurj _ hpre_max
    refine ⟨s, hs, ?_⟩
    ext k
    simp only [mem_activeSupport_iff, hEq, Finset.mem_filter, id_eq]
    refine ⟨fun ⟨j, hj, hk⟩ ↦ ⟨τ j, hj.2, hk⟩, fun ⟨v, hv, hk⟩ ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hD_img ▸ hv)
    exact ⟨j, Finset.mem_filter.mp hj, hk⟩

/-- **Uniqueness of the family of active support sets $\{P_*(s) : s \in S\}$**: any two maximal
zero covers (over possibly different vertex and cover indexings) induce the exact same set of
active supports in `Finset P`. -/
theorem range_activeSupport_eq_of_isMaximalZeroCover {ι₁ σ₁ ι₂ σ₂ : Type*}
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J₁ : Finset ι₁} {τ₁ : ι₁ → P → ℝ}
    (hJ₁ : IsZeroVertexIndexing X₀ J₁ τ₁) {S₁ : Finset σ₁} {J_part₁ : σ₁ → Finset ι₁}
    (hmax₁ : IsMaximalZeroCover X₀ J₁ τ₁ S₁ J_part₁) {J₂ : Finset ι₂} {τ₂ : ι₂ → P → ℝ}
    (hJ₂ : IsZeroVertexIndexing X₀ J₂ τ₂) {S₂ : Finset σ₂} {J_part₂ : σ₂ → Finset ι₂}
    (hmax₂ : IsMaximalZeroCover X₀ J₂ τ₂ S₂ J_part₂) :
    (activeSupport τ₁ J_part₁ '' (S₁ : Set σ₁)) =
      (activeSupport τ₂ J_part₂ '' (S₂ : Set σ₂)) :=
  (range_activeSupport_eq_canonical hX₀ hne hJ₁ hmax₁).trans
    (range_activeSupport_eq_canonical hX₀ hne hJ₂ hmax₂).symm

/-- When `∀ j ∈ J_part s, ∀ k, 0 ≤ τ j k`, `faceCpCone τ J_part s` is contained in `cpCone P`. -/
theorem faceCpCone_le_cpCone {ι σ : Type*} {τ : ι → P → ℝ} {J_part : σ → Finset ι} {s : σ}
    (hτ : ∀ j ∈ J_part s, ∀ k, 0 ≤ τ j k) :
    faceCpCone τ J_part s ≤ (cpCone P).toPointedCone := by
  rw [faceCpCone_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw₀, -, rfl⟩ := mem_convexHull_image_finset_iff.mp hu
  exact rankOneSymm_mem_cpCone fun k ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw₀ j hj) (hτ j hj k)

/-- Every matrix `U ∈ faceCpCone τ J_part s` vanishes outside `activeSupport τ J_part s ×
activeSupport τ J_part s`. -/
theorem toMatrix_apply_eq_zero_of_mem_faceCpCone {ι σ : Type*} {τ : ι → P → ℝ}
    {J_part : σ → Finset ι} {s : σ} {U : Matrix.SymmFrobenius P}
    (hU : U ∈ faceCpCone τ J_part s) {k : P} (hk : k ∉ activeSupport τ J_part s) (q : P) :
    U.toMatrix k q = 0 ∧ U.toMatrix q k = 0 := by
  have hrow : U.toMatrix k q = 0 := by
    obtain ⟨m, t, ht, rfl⟩ := mem_faceCpCone_iff_exists_sum_hull.mp hU
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [toMatrix_rankOneSymm_apply]
    rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp (ht i) with
      hti0 | ⟨c, -, u, hu, hti⟩
    · simp [hti0]
    · rw [hti, Pi.smul_apply, smul_eq_mul,
        apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport hu hk, mul_zero, zero_mul]
  exact ⟨hrow, (U.toMatrix_apply_comm q k).trans hrow⟩

/-- Every matrix `U ∈ faceCpCone τ J_part s` (`s ∈ S`) is orthogonal to `X₀` under `IsZeroCover`. -/
theorem inner_eq_zero_of_mem_faceCpCone {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀) {S : Finset σ} {J_part : σ → Finset ι}
    (hcov : IsZeroCover X₀ J τ S J_part) {s : σ} (hs : s ∈ S) {U : Matrix.SymmFrobenius P}
    (hU : U ∈ faceCpCone τ J_part s) :
    inner ℝ X₀ U = 0 := by
  obtain ⟨m, t, ht, rfl⟩ := mem_faceCpCone_iff_exists_sum_hull.mp hU
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_rankOneSymm_right]
  rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp (ht i) with
    hti0 | ⟨c, -, u, hu, hti⟩
  · simp [hti0]
  · have hu0 : u ⬝ᵥ (X₀.toMatrix *ᵥ u) = 0 :=
      (normZeroFace_subset_normZeroSet hX₀ hτ hcov hs hu).2
    simp only [hti, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu0,
      mul_zero]

/-- **Complementary face-cone decomposition**: for `X₀ ∈ copositiveCone P` with nonempty
`normZeroSet X₀` and maximal cover `(S, J_part)`, `(X₀, U₀) ∈ copositiveComplementaritySet P`
holds iff `U₀ = ∑ s ∈ S, U_part s` for some family `U_part s ∈ faceCpCone τ J_part s`. -/
theorem mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone {ι σ : Type*}
    {X₀ U₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) :
    (X₀, U₀) ∈ copositiveComplementaritySet P ↔
      ∃ U_part : σ → Matrix.SymmFrobenius P,
        (∀ s ∈ S, U_part s ∈ faceCpCone τ J_part s) ∧ U₀ = ∑ s ∈ S, U_part s := by
  classical
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  refine ⟨fun hXU ↦ ?_, fun ⟨U_part, hmem, hU₀⟩ ↦ ?_⟩
  · have ⟨t₀, ht₀⟩ := hne
    obtain ⟨k₀, -⟩ := vecSupp_nonempty_of_mem_piStdSimplex ht₀.1
    let _ : Nonempty P := ⟨k₀⟩
    obtain ⟨α, u, hα, hu, hU₀, hzero⟩ :=
      exists_fin_sum_piStdSimplex_of_mem_copositiveComplementaritySet hXU
    obtain ⟨s₀, hs₀⟩ := hmax.1.1
    have hface_mem : ∀ r, 0 < α r → ∃ s ∈ S, u r ∈ normZeroFace τ J_part s := fun r hr ↦ by
      have hur : u r ∈ normZeroSet X₀ := ⟨hu r, hzero r hr⟩
      rw [normZeroSet_eq_biUnion_normZeroFace hX₀ hJ hmax, Set.mem_iUnion₂] at hur
      simpa only [exists_prop] using hur
    let σ_of := fun r ↦ if hr : 0 < α r then (hface_mem r hr).choose else s₀
    have hσ_mem : ∀ r, σ_of r ∈ S := fun r ↦ by
      dsimp [σ_of]; split_ifs with hr
      · exact (hface_mem r hr).choose_spec.1
      · exact hs₀
    let U_part : σ → Matrix.SymmFrobenius P := fun s ↦
      ∑ r ∈ Finset.univ.filter (fun r ↦ σ_of r = s), α r • rankOneSymm (u r)
    refine ⟨U_part, fun s _ ↦ Submodule.sum_mem _ fun r hr ↦ ?_, ?_⟩
    · have hsr : σ_of r = s := (Finset.mem_filter.mp hr).2
      rcases eq_or_lt_of_le (hα r) with hα0 | hα_pos
      · rw [← hα0, zero_smul]; exact (faceCpCone τ J_part s).zero_mem
      · have hur_face : u r ∈ normZeroFace τ J_part s := by
          have hspec := (hface_mem r hα_pos).choose_spec.2
          have hchoose : (hface_mem r hα_pos).choose = s := by
            simpa [σ_of, hα_pos] using hsr
          rwa [hchoose] at hspec
        exact (faceCpCone τ J_part s).smul_mem hα_pos.le
          (PointedCone.subset_hull ⟨u r, hur_face, rfl⟩)
    · rw [hU₀]
      exact (Finset.sum_fiberwise_of_maps_to (fun r _ ↦ hσ_mem r) _).symm
  · rw [hU₀, mem_copositiveComplementaritySet_iff]
    refine ⟨hX₀, Submodule.sum_mem (cpCone P).toPointedCone fun s hs ↦ ?_, ?_⟩
    · exact faceCpCone_le_cpCone (fun j hj k ↦ (hτ j (hmax.1.part_subset hs hj)).1.1 k)
        (hmem s hs)
    · rw [inner_sum]
      exact Finset.sum_eq_zero fun s hs ↦
        inner_eq_zero_of_mem_faceCpCone hX₀ hτ hmax.1 hs (hmem s hs)

private lemma affineSpan_eq_span_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (h0 : (0 : E) ∈ C) :
    affineSpan ℝ C = (Submodule.span ℝ C).toAffineSubspace := by
  refine le_antisymm (affineSpan_le.mpr Submodule.subset_span) ?_
  intro x hx
  change x ∈ Submodule.span ℝ C at hx
  have hdir : Submodule.span ℝ C ≤ (affineSpan ℝ C).direction := by
    rw [Submodule.span_le]
    intro y hy
    change y ∈ (affineSpan ℝ C).direction
    rw [direction_affineSpan]
    simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ hy h0
  simpa only [vadd_eq_add, add_zero] using
    AffineSubspace.vadd_mem_of_mem_direction (hdir hx) (subset_affineSpan ℝ C h0)

/-- **Cone-remainder characterization of dual strict complementarity**: for
`X₀ ∈ copositiveCone P` with nonempty `normZeroSet X₀` and maximal cover `(S, J_part)`,
`IsDualStrictlyComplementary X₀ U₀` holds iff `U₀ = ∑ s ∈ S, U_part s` where each `U_part s`
splits as `∑ p ∈ upperPairs (J_part s), α p • rankOneSymm (τ p.1 + τ p.2) + R` with `α p > 0`
and `R ∈ faceCpCone τ J_part s`. -/
theorem isDualStrictlyComplementary_iff_exists_pos_upperPairs_add_faceCpCone {ι σ : Type*}
    [LinearOrder ι] {X₀ U₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) :
    IsDualStrictlyComplementary X₀ U₀ ↔
      ∃ U_part : σ → Matrix.SymmFrobenius P,
        U₀ = ∑ s ∈ S, U_part s ∧
        ∀ s ∈ S, ∃ (α : ι × ι → ℝ) (R : Matrix.SymmFrobenius P),
          (∀ p ∈ upperPairs (J_part s), 0 < α p) ∧
          R ∈ faceCpCone τ J_part s ∧
          U_part s = (∑ p ∈ upperPairs (J_part s), α p • rankOneSymm (τ p.1 + τ p.2)) + R := by
  classical
  let C : Set (Matrix.SymmFrobenius P) :=
    (cpCone P : Set _) ∩ (Submodule.span ℝ ({X₀} : Set _))ᗮ
  have hmem_C_iff : ∀ Y : Matrix.SymmFrobenius P,
      Y ∈ C ↔ (X₀, Y) ∈ copositiveComplementaritySet P := fun Y ↦ by
    rw [mem_copositiveComplementaritySet_iff]
    simp only [C, Set.mem_inter_iff, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hX₀, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have h0C : (0 : Matrix.SymmFrobenius P) ∈ C :=
    (hmem_C_iff 0).mpr (mem_copositiveComplementaritySet_iff.mpr
      ⟨hX₀, (cpCone P).zero_mem, inner_zero_right X₀⟩)
  have haff : affineSpan ℝ C = (Submodule.span ℝ C).toAffineSubspace :=
    affineSpan_eq_span_of_zero_mem h0C
  let Idx := (s : ↥S) × ↥(upperPairs (J_part s.1))
  let g : Idx → Matrix.SymmFrobenius P :=
    fun sp ↦ rankOneSymm (τ sp.2.1.1 + τ sp.2.1.2)
  have hg_face : ∀ sp : Idx, g sp ∈ faceCpCone τ J_part sp.1.1 := fun sp ↦ by
    obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp sp.2.2
    exact rankOneSymm_add_mem_faceCpCone hp1 hp2
  have hspan_C : Submodule.span ℝ C = Submodule.span ℝ (Set.range g) := by
    refine le_antisymm (Submodule.span_le.mpr fun Y hY ↦ ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨Yp, hYp_face, rfl⟩ :=
        (mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone hX₀ hne hJ hmax).mp
          ((hmem_C_iff Y).mp hY)
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      have hYs_span : Yp s ∈ Submodule.span ℝ
          ((fun p : ι × ι ↦ rankOneSymm (τ p.1 + τ p.2)) ''
            (upperPairs (J_part s) : Set (ι × ι))) := by
        rw [← span_rankOneSymm_normZeroFace_eq_span_upperPairs τ J_part s Subset.rfl rfl,
          ← span_faceCpCone_eq_span_rankOneSymm]
        exact Submodule.subset_span (hYp_face s hs)
      exact Submodule.span_mono (by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨⟨⟨s, hs⟩, ⟨p, Finset.mem_coe.mp hp⟩⟩, rfl⟩) hYs_span
    · rintro _ ⟨sp, rfl⟩
      refine Submodule.subset_span ((hmem_C_iff (g sp)).mpr ?_)
      rw [mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone hX₀ hne hJ hmax]
      refine ⟨fun s ↦ if s = sp.1.1 then g sp else 0, fun s _ ↦ ?_, by simp [sp.1.2]⟩
      by_cases hseq : s = sp.1.1
      · simp only [hseq, ↓reduceIte]; exact hg_face sp
      · simp only [hseq, ↓reduceIte]; exact (faceCpCone τ J_part s).zero_mem
  refine ⟨fun hdual ↦ ?_, fun ⟨U_part, hU₀_eq, hspec⟩ ↦ ?_⟩
  · have hU₀_ri : U₀ ∈ intrinsicInterior ℝ C := hdual.2.2
    let G : Matrix.SymmFrobenius P :=
      ∑ s ∈ S, ∑ p ∈ upperPairs (J_part s), rankOneSymm (τ p.1 + τ p.2)
    have hG_C : G ∈ C := by
      rw [hmem_C_iff, mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone hX₀ hne hJ hmax]
      refine ⟨fun s ↦ ∑ p ∈ upperPairs (J_part s), rankOneSymm (τ p.1 + τ p.2),
        fun s _ ↦ Submodule.sum_mem _ fun p hp ↦ ?_, rfl⟩
      obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
      exact rankOneSymm_add_mem_faceCpCone hp1 hp2
    have hv_dir : U₀ - G ∈ (affineSpan ℝ C).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hU₀_ri) hG_C
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hU₀_ri hv_dir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace hε_pos : 0 < ε := Set.mem_Ioi.mp hε_pos
    have h1ε_pos : 0 < 1 + ε := by linarith
    obtain ⟨R', hR'_face, hR'_eq⟩ :=
      (mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone hX₀ hne hJ hmax).mp
        ((hmem_C_iff _).mp hε_mem)
    let cα : ℝ := ε / (1 + ε)
    have hcα_pos : 0 < cα := div_pos hε_pos h1ε_pos
    let U_part : σ → Matrix.SymmFrobenius P := fun s ↦
      (∑ p ∈ upperPairs (J_part s), cα • rankOneSymm (τ p.1 + τ p.2)) + (1 + ε)⁻¹ • R' s
    refine ⟨U_part, ?_, fun s hs ↦ ⟨fun _ ↦ cα, (1 + ε)⁻¹ • R' s, fun _ _ ↦ hcα_pos,
      (faceCpCone τ J_part s).smul_mem (inv_nonneg.mpr h1ε_pos.le) (hR'_face s hs), rfl⟩⟩
    have hlin : (1 + ε) • U₀ =
        (∑ s ∈ S, R' s) + ε • ∑ s ∈ S, ∑ p ∈ upperPairs (J_part s),
          rankOneSymm (τ p.1 + τ p.2) := by
      rw [← hR'_eq]
      change (1 + ε) • U₀ = (U₀ + ε • (U₀ - G)) + ε • G
      rw [add_smul, one_smul, smul_sub]
      abel
    calc U₀ = (1 + ε)⁻¹ • ((1 + ε) • U₀) := (inv_smul_smul₀ h1ε_pos.ne' U₀).symm
      _ = ∑ s ∈ S, U_part s := by
          rw [hlin, smul_add, Finset.smul_sum, smul_smul, Finset.smul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [add_comm, Finset.smul_sum]
          congr 1
          exact Finset.sum_congr rfl fun p _ ↦ by simp only [cα, div_eq_inv_mul]
  · choose α R hα_pos hR_face hUp_eq using fun s : ↥S ↦ hspec s.1 s.2
    have hUp_mem : ∀ s ∈ S, U_part s ∈ faceCpCone τ J_part s := fun s hs ↦ by
      rw [hUp_eq ⟨s, hs⟩]
      refine (faceCpCone τ J_part s).add_mem (Submodule.sum_mem _ fun p hp ↦ ?_) (hR_face ⟨s, hs⟩)
      obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
      exact (faceCpCone τ J_part s).smul_mem (hα_pos ⟨s, hs⟩ p hp).le
        (rankOneSymm_add_mem_faceCpCone hp1 hp2)
    have hU₀_C : U₀ ∈ C := (hmem_C_iff U₀).mpr <|
      (mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone hX₀ hne hJ hmax).mpr
        ⟨U_part, hUp_mem, hU₀_eq⟩
    refine ⟨hX₀, hU₀_C.1, ?_⟩
    obtain ⟨B, -, hB_li, hB_span⟩ :=
      exists_linearIndependent_subset_span_eq (Finset.univ : Finset Idx) g
    have hB_span' : Submodule.span ℝ (Set.range fun b : ↥B ↦ g b.1) = Submodule.span ℝ C := by
      have himg : g '' (B : Set Idx) = Set.range (fun b : ↥B ↦ g b.1) := by ext; simp
      rw [← himg, hB_span, hspan_C]; simp
    let W := Submodule.span ℝ C
    let bW : Module.Basis ↥B ℝ W :=
      (Module.Basis.span hB_li).map (LinearEquiv.ofEq _ _ hB_span')
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let proj : Matrix.SymmFrobenius P →ₗ[ℝ] W := W.projectionOnto W' hW'
    let Φ : Matrix.SymmFrobenius P →ₗ[ℝ] (Idx → ℝ) :=
      { toFun Y sp := if hsp : sp ∈ B then bW.repr (proj Y) ⟨sp, hsp⟩ else 0
        map_add' Y₁ Y₂ := by
          ext sp
          by_cases hsp : sp ∈ B
          · simp [hsp, map_add]
          · simp [hsp]
        map_smul' c Y := by
          ext sp
          by_cases hsp : sp ∈ B
          · simp [hsp, map_smul]
          · simp [hsp] }
    have hΦ_sum : ∀ Z ∈ W, Z = ∑ sp : Idx, Φ Z sp • g sp := fun Z hZ ↦ by
      have hprojZ : proj Z = ⟨Z, hZ⟩ := W.projectionOnto_apply_left hW' ⟨Z, hZ⟩
      have hrepr := (bW.sum_repr ⟨Z, hZ⟩).symm
      have hbW_val : ∀ b : ↥B, (bW b : Matrix.SymmFrobenius P) = g b.1 := fun b ↦ by
        simp only [bW, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
          Module.Basis.span_apply]
      have hval : Z = ∑ b : ↥B, bW.repr ⟨Z, hZ⟩ b • g b.1 := by
        have hv := congrArg Subtype.val hrepr
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbW_val] using hv
      conv_lhs => rw [hval]
      symm
      have hsub_sum : ∑ sp : Idx, Φ Z sp • g sp = ∑ sp ∈ B, Φ Z sp • g sp := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B) fun sp _ hnot ↦ ?_
        simp [Φ, hnot]
      rw [hsub_sum, ← Finset.sum_coe_sort (s := B)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Φ, b.2, hprojZ]
    let δ : ℝ := if hI : (Finset.univ : Finset Idx).Nonempty then
      (Finset.univ.inf' hI fun sp ↦ α sp.1 sp.2.1) / 2 else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hI
      · refine half_pos ((Finset.lt_inf'_iff hI).mpr fun sp _ ↦ hα_pos sp.1 sp.2.1 sp.2.2)
      · exact zero_lt_one
    have hδ_le : ∀ sp : Idx, δ ≤ α sp.1 sp.2.1 := fun sp ↦ by
      have hI : (Finset.univ : Finset Idx).Nonempty := ⟨sp, Finset.mem_univ sp⟩
      have hinf : Finset.univ.inf' hI (fun q : Idx ↦ α q.1 q.2.1) ≤ α sp.1 sp.2.1 :=
        Finset.inf'_le _ (Finset.mem_univ sp)
      have hpos_sp := hα_pos sp.1 sp.2.1 sp.2.2
      simp only [δ, hI, ↓reduceDIte]
      linarith
    have hΦ_cont : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
    let V : Set (Matrix.SymmFrobenius P) := { Y | ∀ sp : Idx, |Φ (Y - U₀) sp| < δ }
    have hV_open : IsOpen V := by
      have hV_eq : V = ⋂ sp : Idx, { Y | |Φ (Y - U₀) sp| < δ } := by ext; simp [V]
      rw [hV_eq]
      exact isOpen_iInter_of_finite fun sp ↦
        isOpen_lt
          (((continuous_apply sp).comp (hΦ_cont.comp (continuous_id.sub continuous_const))).abs)
          continuous_const
    rw [mem_intrinsicInterior_iff_exists_isOpen]
    refine ⟨subset_affineSpan ℝ C hU₀_C, V, hV_open, ?_, ?_⟩
    · intro sp; simp [sub_self, hδ_pos]
    · rintro Y ⟨hYV, hYaff⟩
      rw [haff] at hYaff
      have hdiff_W : Y - U₀ ∈ W := W.sub_mem hYaff (Submodule.subset_span hU₀_C)
      have hY_eq : Y = U₀ + ∑ sp : Idx, Φ (Y - U₀) sp • g sp := by
        rw [← hΦ_sum (Y - U₀) hdiff_W, add_sub_cancel]
      have hsigma_sum : (∑ sp : Idx, Φ (Y - U₀) sp • g sp) =
          ∑ s : ↥S, ∑ p : ↥(upperPairs (J_part s.1)), Φ (Y - U₀) ⟨s, p⟩ • g ⟨s, p⟩ :=
        Fintype.sum_sigma _
      rw [hmem_C_iff, mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone hX₀ hne hJ hmax]
      let Y_part : σ → Matrix.SymmFrobenius P := fun s ↦
        if hs : s ∈ S then
          (∑ p : ↥(upperPairs (J_part s)),
            (α ⟨s, hs⟩ p.1 + Φ (Y - U₀) ⟨⟨s, hs⟩, p⟩) • rankOneSymm (τ p.1.1 + τ p.1.2)) +
          R ⟨s, hs⟩
        else 0
      refine ⟨Y_part, fun s hs ↦ ?_, ?_⟩
      · simp only [Y_part, hs, ↓reduceDIte]
        refine (faceCpCone τ J_part s).add_mem (Submodule.sum_mem _ fun p _ ↦ ?_)
          (hR_face ⟨s, hs⟩)
        have hlt : |Φ (Y - U₀) ⟨⟨s, hs⟩, p⟩| < δ := hYV ⟨⟨s, hs⟩, p⟩
        have hle := hδ_le ⟨⟨s, hs⟩, p⟩
        have hcoef_pos : 0 < α ⟨s, hs⟩ p.1 + Φ (Y - U₀) ⟨⟨s, hs⟩, p⟩ := by
          linarith [neg_abs_le (Φ (Y - U₀) ⟨⟨s, hs⟩, p⟩)]
        exact (faceCpCone τ J_part s).smul_mem hcoef_pos.le (hg_face ⟨⟨s, hs⟩, p⟩)
      · have hY_eq' : Y = (∑ s ∈ S, U_part s) + ∑ sp : Idx, Φ (Y - U₀) sp • g sp := by
          rw [← hU₀_eq]; exact hY_eq
        rw [hY_eq', hsigma_sum, ← Finset.sum_coe_sort (s := S), ← Finset.sum_add_distrib]
        conv_rhs => rw [← Finset.sum_coe_sort (s := S)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Y_part, s.2, ↓reduceDIte, hUp_eq s, add_smul, Finset.sum_add_distrib,
          ← Finset.sum_coe_sort (s := upperPairs (J_part s.1)), g]
        abel

/-- **Explicit conic-generator form of dual strict complementarity**: `IsDualStrictlyComplementary`
holds iff `U₀ = ∑ s ∈ S, U_part s` where each `U_part s` equals
`∑ p ∈ upperPairs (J_part s), α p • rankOneSymm (τ p.1 + τ p.2) + ∑ i : Fin m, rankOneSymm (t i)`
with `0 < α p` and `t i ∈ PointedCone.hull ℝ (normZeroFace τ J_part s)`. -/
theorem isDualStrictlyComplementary_iff_exists_pos_upperPairs {ι σ : Type*} [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) :
    IsDualStrictlyComplementary X₀ U₀ ↔
      ∃ U_part : σ → Matrix.SymmFrobenius P,
        (∀ s ∈ S, U_part s ∈ faceCpCone τ J_part s) ∧
        U₀ = ∑ s ∈ S, U_part s ∧
        ∀ s ∈ S, ∃ (α : ι × ι → ℝ) (m : ℕ) (t : Fin m → P → ℝ),
          (∀ p ∈ upperPairs (J_part s), 0 < α p) ∧
          (∀ i : Fin m, t i ∈ PointedCone.hull ℝ (normZeroFace τ J_part s)) ∧
          U_part s = (∑ p ∈ upperPairs (J_part s), α p • rankOneSymm (τ p.1 + τ p.2)) +
            ∑ i : Fin m, rankOneSymm (t i) := by
  rw [isDualStrictlyComplementary_iff_exists_pos_upperPairs_add_faceCpCone hX₀ hne hJ hmax]
  refine ⟨fun ⟨U_part, hU₀, hspec⟩ ↦ ⟨U_part, fun s hs ↦ ?_, hU₀, fun s hs ↦ ?_⟩,
    fun ⟨U_part, _, hU₀, hspec⟩ ↦ ⟨U_part, hU₀, fun s hs ↦ ?_⟩⟩
  · obtain ⟨α, R, hα, hR, hEq⟩ := hspec s hs
    rw [hEq]
    refine (faceCpCone τ J_part s).add_mem (Submodule.sum_mem _ fun p hp ↦ ?_) hR
    obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
    exact (faceCpCone τ J_part s).smul_mem (hα p hp).le (rankOneSymm_add_mem_faceCpCone hp1 hp2)
  · obtain ⟨α, R, hα, hR, hEq⟩ := hspec s hs
    obtain ⟨m, t, ht, rfl⟩ := mem_faceCpCone_iff_exists_sum_hull.mp hR
    exact ⟨α, m, t, hα, ht, hEq⟩
  · obtain ⟨α, m, t, hα, ht, hEq⟩ := hspec s hs
    exact ⟨α, ∑ i : Fin m, rankOneSymm (t i), hα,
      mem_faceCpCone_iff_exists_sum_hull.mpr ⟨m, t, ht, rfl⟩, hEq⟩

end ActiveSupportAndFaceCone

end Papers.arxiv_2404_17375
