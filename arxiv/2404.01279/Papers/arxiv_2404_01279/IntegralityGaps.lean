module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ellison, "Lower bounds and
   integrality gaps in simplicial decomposition", arXiv:2404.01279,
   https://arxiv.org/abs/2404.01279v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01279.IntegralAdditivity
public import Papers.arxiv_2404_01279.IntegralConnectedSum

/-!
# Integrality Gaps in Dimensions 1 and 2 (Sections 8 & 9)

Formalization of Sections 8 and 9 of Matthew Ellison, *Lower bounds and integrality gaps in
simplicial decomposition* (`arXiv:2404.01279v1`):

1. **Section 8 (`sec_ig_1d`, `main.tex` lines 406–424, Figures `fig:1dgapmain`, `fig:1dgap1`,
   `fig:1dgap2`) — Minimal 1-dimensional integrality gap**:
   - `gap1DComplex : AdmissibleComplex (Fin 7) 1` on vertices `A = 0, D = 1, C = 2, B = 3,
     G = 4, F = 5, E = 6` with outer clockwise cycle `D → E → F → G → B → C → D`, spokes
     `A → D, B, F` and `C, G, E → A`, and diagonals `D → G, F → C, B → E`.
   - `gap1DDecomp7 : VertexChain (Fin 7) ℤ 2` (the 7-triangle integral decomposition
     `ABE + CAF + GAD` plus 4 triangles decomposing `BCDEFG`) and `gap1DDecomp7_l1Norm`.
   - `gap1DDoubledDecomp12 : VertexChain (Fin 7) ℤ 2` (the 12-triangle integral decomposition of
     `2 • gap1DComplex.chain` combining `fig:1dgap1` and `fig:1dgap2`) and `gap1DDecompQ6`
     (halved 6-triangle rational decomposition).
   - `gap1DFlux : OrientedSimplex (Fin 7) 1 → ℚ` (dual flux attaining `6`), proving
     `gap1D_volQ_eq_six : V_ℚ(gap1DComplex) = 6`.
   - Complementary-slackness parity infeasibility over `ℤ` on the 18 tight triangles, proving
     `gap1D_volZ_eq_seven : V_ℤ(gap1DComplex) = 7` and `gap1D_integrality_gap : V_ℤ - V_ℚ = 1`.
2. **Section 9 (`sec_ig_2d`, `main.tex` lines 425–469, Figure `fig:n17_gap_polys`) — 2-sphere
   triangulations, linear gap growth, and the greedy ceiling algorithm**:
   - `sphere17LeftComplex : AdmissibleComplex (Fin 17) 2`: the 17-vertex, 30-facet triangulation of
     the 2-sphere encoded by the left `plantri` string in Figure `fig:n17_gap_polys`, together with
     `sphere17Left_volZ_le_24` (upper bound `V_ℤ ≤ 24` by coning at the degree-6 vertex `a = 0`).
   - `integralityGap`, `iteratedDisjointUnion`, `integralityGap_iteratedDisjointUnion`,
     `integralityGap_connectedSum`, and `two_copies_gap_half_refutes_ceiling` (showing that two
     copies via disjoint union or connected sum of any gap-`1/2` shape with `V_ℚ = 47/2, V_ℤ = 24`
     yield `V_ℚ = 47, V_ℤ = 48`, gap `1`, and refute `⌈V_ℚ⌉ = V_ℤ`).
   - `IsGreedyCeilingStep`, `exists_isGreedyCeilingStep`, `greedy_ceiling_step_optimal`, and
     `greedy_ceiling_decomp_optimal` formalizing existence and optimality of the recursive greedy
     ceiling procedure (`⌈V_ℚ(K - ∂τ)⌉ + 1 = ⌈V_ℚ(K)⌉`) whenever `⌈V_ℚ(·)⌉ = V_ℤ(·)` holds.

## Main declarations

- `gap1DComplex`, `gap1DDecomp7`, `gap1DDoubledDecomp12`, `gap1DDecompQ6`, `gap1DFlux`,
  `gap1D_volQ_eq_six`, `gap1D_volZ_eq_seven`, `gap1D_integrality_gap`, `gap1D_not_ceil_eq_volZ`.
- `sphere17LeftComplex`, `sphere17Left_volZ_le_24`, `integralityGap`, `iteratedDisjointUnion`,
  `integralityGap_iteratedDisjointUnion`, `integralityGap_connectedSum`,
  `two_copies_gap_half_refutes_ceiling`, `IsGreedyCeilingStep`, `exists_isGreedyCeilingStep`,
  `greedy_ceiling_step_optimal`, `greedy_ceiling_decomp_optimal`.

## Source correspondence

- Section 8 (`main.tex`, lines 406–424, `tikz_1d_gap_whole.tex`,
  `tikz_1d_gap_part1.tex`, `tikz_1d_gap_part2.tex`).
- Section 9 (`main.tex`, lines 425–469, Figure `fig:n17_gap_polys`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp

namespace Papers.arxiv_2404_01279

private lemma l1Norm_mapChain_int_rat_ig {V : Type*} {n : ℕ} (α : VertexChain V ℤ n) :
    l1Norm (mapChain V (Int.castRingHom ℚ) α) = (l1Norm (R := ℤ) α : ℚ) := by
  rw [l1Norm_def, mapChain_def, Finsupp.sum_mapRange_index (fun _ ↦ abs_zero),
    l1Norm_def, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

private lemma l1Norm_add_single_of_apply_zero_ig {V : Type*} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (α : VertexChain V R n) (c : SimplexCell V n)
    (hc : α c = 0) (a : R) :
    l1Norm (α + single c a) = l1Norm α + |a| := by
  classical
  have hdisj : Disjoint α.support (single c a).support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxc : x = c := Finset.mem_singleton.mp (Finsupp.support_single_subset hx2)
    subst hxc
    exact (Finsupp.mem_support_iff.mp hx1) hc
  rw [l1Norm_def, Finsupp.sum_add_index_of_disjoint hdisj, ← l1Norm_def,
    Finsupp.sum_single_index abs_zero]

private lemma mapChain_add_ig {V : Type*} {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (α β : VertexChain V R n) :
    mapChain V f (α + β) = mapChain V f α + mapChain V f β := by
  ext c; simp

private lemma fluxPairing_sum_fintype_ig {V : Type*} [Fintype V] {R : Type*} [Ring R] {d : ℕ}
    (ϕ : OrientedSimplex V d → R) (κ : VertexChain V R d) :
    fluxPairing ϕ κ = ∑ c : SimplexCell V d, κ c * ϕ (c, true) :=
  Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ zero_mul _)

private lemma l1Norm_sum_fintype_ig {V : Type*} [Fintype V] {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (α : VertexChain V R n) :
    l1Norm α = ∑ c : SimplexCell V n, |α c| :=
  Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ abs_zero)

/-! ### Section 8: Minimal 1-dimensional integrality gap -/

section Gap1D

/-- The 15 edges of the 1-dimensional integrality gap complex (`tikz_1d_gap_whole.tex`,
with `A=0, D=1, C=2, B=3, G=4, F=5, E=6`). -/
def gap1DFacetSet : Finset (Finset (Fin 7)) :=
  { -- Outer clockwise cycle `D → E → F → G → B → C → D`
    {1, 6}, {5, 6}, {4, 5}, {3, 4}, {2, 3}, {1, 2},
    -- Spokes `A → D, B, F` and `C, G, E → A`
    {0, 1}, {0, 3}, {0, 5}, {0, 2}, {0, 4}, {0, 6},
    -- Diagonals `D → G, F → C, B → E`
    {1, 4}, {2, 5}, {3, 6} }

/-- **Section 8 (`main.tex` line 409, Figure `fig:1dgapmain`)**: the 7-vertex, 15-edge admissible
`1`-complex on `A=0, D=1, C=2, B=3, G=4, F=5, E=6` exhibiting `V_ℚ = 6` and `V_ℤ = 7`
(where a directed edge `u → v` with `u < v` has coefficient `+1` on `{u, v}` so
`∂(u → v) = [v] - [u]`). -/
noncomputable def gap1DComplex : AdmissibleComplex (Fin 7) 1 where
  one_le_dim := by decide
  complex :=
    { faces := { s : Finset (Fin 7) | s.Nonempty ∧ ∃ f ∈ gap1DFacetSet, s ⊆ f }
      isRelLowerSet_faces := by
        rintro s ⟨hσ, f, hf, hsf⟩
        exact ⟨hσ, fun t hts ht ↦ ⟨ht, f, hf, hts.trans hsf⟩⟩
      singleton_mem := by
        intro v
        fin_cases v
        · exact ⟨Finset.singleton_nonempty _, {0, 1}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 1}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 2}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 3}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 4}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 5}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 6}, by decide, by decide⟩ }
  isPure := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    rintro s ⟨_, f, hf, hsf⟩
    refine ⟨f, ⟨?_, f, hf, Subset.rfl⟩, hsf, ?_⟩
    · fin_cases hf <;> decide
    · fin_cases hf <;> decide
  chain :=
    -- Outer clockwise cycle `D(1) → E(6) → F(5) → G(4) → B(3) → C(2) → D(1)`
    single (mkCell1 (by decide : (1 : Fin 7) < 6)) 1 +
      single (mkCell1 (by decide : (5 : Fin 7) < 6)) (-1) +
      single (mkCell1 (by decide : (4 : Fin 7) < 5)) (-1) +
      single (mkCell1 (by decide : (3 : Fin 7) < 4)) (-1) +
      single (mkCell1 (by decide : (2 : Fin 7) < 3)) (-1) +
      single (mkCell1 (by decide : (1 : Fin 7) < 2)) (-1) +
      -- Spokes `A(0) → D(1), B(3), F(5)` and `C(2), G(4), E(6) → A(0)`
      single (mkCell1 (by decide : (0 : Fin 7) < 1)) 1 +
      single (mkCell1 (by decide : (0 : Fin 7) < 3)) 1 +
      single (mkCell1 (by decide : (0 : Fin 7) < 5)) 1 +
      single (mkCell1 (by decide : (0 : Fin 7) < 2)) (-1) +
      single (mkCell1 (by decide : (0 : Fin 7) < 4)) (-1) +
      single (mkCell1 (by decide : (0 : Fin 7) < 6)) (-1) +
      -- Diagonals `D(1) → G(4)`, `F(5) → C(2)`, `B(3) → E(6)`
      single (mkCell1 (by decide : (1 : Fin 7) < 4)) 1 +
      single (mkCell1 (by decide : (2 : Fin 7) < 5)) (-1) +
      single (mkCell1 (by decide : (3 : Fin 7) < 6)) 1
  coeff_facet := by
    intro c hc
    obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkCell1 c
    have hmem : ({a, b} : Finset (Fin 7)) ∈ gap1DFacetSet := by
      rcases hc with ⟨_, f, hf, hsf⟩
      have hcf : f.card = 2 := by fin_cases hf <;> decide
      have hseq : ({a, b} : Finset (Fin 7)) = f :=
        Finset.eq_of_subset_of_card_le hsf (by rw [hcf, Finset.card_pair hab.ne])
      exact hseq ▸ hf
    clear hc
    simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell1_eq_iff]
    fin_cases a <;> revert b hab hmem <;> decide
  coeff_outside := by
    intro c hc
    obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkCell1 c
    have hnot : ({a, b} : Finset (Fin 7)) ∉ gap1DFacetSet := fun hm ↦
      hc ⟨Finset.insert_nonempty _ _, {a, b}, hm, Subset.rfl⟩
    clear hc
    simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell1_eq_iff]
    fin_cases a <;> revert b hab hnot <;> decide
  boundaryless := by
    rw [isBoundaryless_succ_iff]
    have hneg : ∀ x : SimplexCell (Fin 7) 0, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [map_add, simplexBoundary_mkCell1_single, hneg]
    abel

/-- **Section 8 (`main.tex` line 421)**: 7-triangle integral decomposition of `gap1DComplex`
consisting of `ABE, CAF, GAD` together with the 4-triangle fan `DCB, DEB, EFB, FGB` of the
outer hexagon `DEFGBC`. -/
noncomputable def gap1DDecomp7 : VertexChain (Fin 7) ℤ 2 :=
  single (mkCell2 (by decide : (0 : Fin 7) < 3) (by decide : (3 : Fin 7) < 6)) 1 +
    single (mkCell2 (by decide : (0 : Fin 7) < 2) (by decide : (2 : Fin 7) < 5)) (-1) +
    single (mkCell2 (by decide : (0 : Fin 7) < 1) (by decide : (1 : Fin 7) < 4)) 1 +
    single (mkCell2 (by decide : (1 : Fin 7) < 2) (by decide : (2 : Fin 7) < 3)) (-1) +
    single (mkCell2 (by decide : (1 : Fin 7) < 3) (by decide : (3 : Fin 7) < 6)) (-1) +
    single (mkCell2 (by decide : (3 : Fin 7) < 5) (by decide : (5 : Fin 7) < 6)) (-1) +
    single (mkCell2 (by decide : (3 : Fin 7) < 4) (by decide : (4 : Fin 7) < 5)) (-1)

theorem gap1DDecomp7_isDecomp : IsDecomp ℤ gap1DComplex.chain gap1DDecomp7 := by
  rw [isDecomp_def]
  dsimp [gap1DComplex, gap1DDecomp7]
  have hneg : ∀ x : SimplexCell (Fin 7) 1, single x (-1 : ℤ) = -single x 1 :=
    fun x ↦ Finsupp.single_neg x (1 : ℤ)
  simp only [map_add, simplexBoundary_mkCell2_single, hneg]
  abel

theorem gap1DDecomp7_l1Norm : l1Norm gap1DDecomp7 = 7 := by
  dsimp [gap1DDecomp7]
  repeat' rw [l1Norm_add_single_of_apply_zero_ig _ _
    (by simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell2_eq_iff]; decide)]
  rw [l1Norm_single]
  norm_num

/-- **Section 8 (`main.tex` line 423, Figures `fig:1dgap1` & `fig:1dgap2`)**: 12-triangle integral
decomposition of `2 • gap1DComplex.chain` combining `ABE, CAF, GAD, ABC, ADE, AFG` (Part 1) and
`GBC, GCD, CDE, CEF, EFG, EGB` (Part 2). -/
noncomputable def gap1DDoubledDecomp12 : VertexChain (Fin 7) ℤ 2 :=
  -- Part 1 (`tikz_1d_gap_part1.tex`): `ABE, CAF, GAD, ABC, ADE, AFG`
  single (mkCell2 (by decide : (0 : Fin 7) < 3) (by decide : (3 : Fin 7) < 6)) 1 +
    single (mkCell2 (by decide : (0 : Fin 7) < 2) (by decide : (2 : Fin 7) < 5)) (-1) +
    single (mkCell2 (by decide : (0 : Fin 7) < 1) (by decide : (1 : Fin 7) < 4)) 1 +
    single (mkCell2 (by decide : (0 : Fin 7) < 2) (by decide : (2 : Fin 7) < 3)) (-1) +
    single (mkCell2 (by decide : (0 : Fin 7) < 1) (by decide : (1 : Fin 7) < 6)) 1 +
    single (mkCell2 (by decide : (0 : Fin 7) < 4) (by decide : (4 : Fin 7) < 5)) (-1) +
    -- Part 2 (`tikz_1d_gap_part2.tex`): `GBC, GCD, CDE, CEF, EFG, EGB`
    single (mkCell2 (by decide : (2 : Fin 7) < 3) (by decide : (3 : Fin 7) < 4)) (-1) +
    single (mkCell2 (by decide : (1 : Fin 7) < 2) (by decide : (2 : Fin 7) < 4)) (-1) +
    single (mkCell2 (by decide : (1 : Fin 7) < 2) (by decide : (2 : Fin 7) < 6)) (-1) +
    single (mkCell2 (by decide : (2 : Fin 7) < 5) (by decide : (5 : Fin 7) < 6)) (-1) +
    single (mkCell2 (by decide : (4 : Fin 7) < 5) (by decide : (5 : Fin 7) < 6)) (-1) +
    single (mkCell2 (by decide : (3 : Fin 7) < 4) (by decide : (4 : Fin 7) < 6)) (-1)

theorem gap1DDoubledDecomp12_isDecomp :
    IsDecomp ℤ ((2 : ℤ) • gap1DComplex.chain) gap1DDoubledDecomp12 := by
  rw [isDecomp_def, two_smul]
  dsimp [gap1DComplex, gap1DDoubledDecomp12]
  have hneg : ∀ x : SimplexCell (Fin 7) 1, single x (-1 : ℤ) = -single x 1 :=
    fun x ↦ Finsupp.single_neg x (1 : ℤ)
  simp only [map_add, simplexBoundary_mkCell2_single, hneg]
  abel

theorem gap1DDoubledDecomp12_l1Norm : l1Norm gap1DDoubledDecomp12 = 12 := by
  dsimp [gap1DDoubledDecomp12]
  repeat' rw [l1Norm_add_single_of_apply_zero_ig _ _
    (by simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell2_eq_iff]; decide)]
  rw [l1Norm_single]
  norm_num

/-- Half-integral 6-triangle rational decomposition `(1/2) • gap1DDoubledDecomp12`
(`main.tex:423`). -/
noncomputable def gap1DDecompQ6 : VertexChain (Fin 7) ℚ 2 :=
  (1 / 2 : ℚ) • mapChain (Fin 7) (Int.castRingHom ℚ) gap1DDoubledDecomp12

theorem gap1DDecompQ6_isDecomp :
    IsDecomp ℚ (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain) gap1DDecompQ6 := by
  rw [isDecomp_iff, gap1DDecompQ6, map_smul, ← mapChain_simplexBoundary,
    gap1DDoubledDecomp12_isDecomp]
  ext e
  simp [mapChain_apply]

theorem gap1DDecompQ6_l1Norm : l1Norm gap1DDecompQ6 = 6 := by
  rw [gap1DDecompQ6, l1Norm_smul, l1Norm_mapChain_int_rat_ig, gap1DDoubledDecomp12_l1Norm]
  norm_num

/-- Integer numerator of the dual flux for `gap1DComplex` (`gap1DFlux = gap1DFluxInt / 4`). -/
def gap1DFluxInt (s : Finset (Fin 7)) : ℤ :=
  if s = {1, 6} ∨ s = {1, 4} ∨ s = {3, 6} then 2
  else if s = {5, 6} ∨ s = {4, 5} ∨ s = {3, 4} ∨ s = {2, 3} ∨ s = {1, 2} ∨ s = {2, 5} then -2
  else if s = {0, 1} ∨ s = {0, 3} ∨ s = {0, 5} then 1
  else if s = {0, 2} ∨ s = {0, 4} ∨ s = {0, 6} then -1
  else 0

/-- Optimal dual flux for `gap1DComplex`: weight `1/2` forward along the 6 outer edges and the 3
diagonals, `1/4` forward along the 6 spokes, and `0` along non-edges. -/
def gap1DFlux (T : OrientedSimplex (Fin 7) 1) : ℚ :=
  ((if T.2 then gap1DFluxInt T.1.1 else -gap1DFluxInt T.1.1 : ℤ) : ℚ) / 4

theorem gap1DFlux_isValidFlux : IsValidFlux gap1DFlux := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, b⟩
    cases b <;> simp [OrientedSimplex.rev_def, gap1DFlux] <;> ring
  · rintro ⟨c, sgn⟩
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := exists_eq_mkCell2 c
    rw [outwardFlux_mkCell2]
    simp only [gap1DFlux, mkCell1_val, ↓reduceIte]
    rcases sgn with _ | _
    · have hz : -(gap1DFluxInt {b, d} - gap1DFluxInt {a, d} + gap1DFluxInt {a, b}) ≤ 4 := by
        fin_cases a <;> revert b d hab hbd <;> decide
      have hQ := (Int.cast_le (R := ℚ)).mpr hz
      push_cast at hQ
      change (-1 : ℚ) * _ ≤ 1
      linarith
    · have hz : gap1DFluxInt {b, d} - gap1DFluxInt {a, d} + gap1DFluxInt {a, b} ≤ 4 := by
        fin_cases a <;> revert b d hab hbd <;> decide
      have hQ := (Int.cast_le (R := ℚ)).mpr hz
      push_cast at hQ
      change (1 : ℚ) * _ ≤ 1
      linarith

theorem gap1DFlux_pairing :
    fluxPairing gap1DFlux (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain) = 6 := by
  dsimp [gap1DComplex]
  simp only [mapChain_add_ig, mapChain_single, map_one, map_neg, fluxPairing_add,
    fluxPairing_single, gap1DFlux, mkCell1_val, ↓reduceIte]
  have hint :
      gap1DFluxInt {1, 6} - gap1DFluxInt {5, 6} - gap1DFluxInt {4, 5} -
        gap1DFluxInt {3, 4} - gap1DFluxInt {2, 3} - gap1DFluxInt {1, 2} +
        gap1DFluxInt {0, 1} + gap1DFluxInt {0, 3} + gap1DFluxInt {0, 5} -
        gap1DFluxInt {0, 2} - gap1DFluxInt {0, 4} - gap1DFluxInt {0, 6} +
        gap1DFluxInt {1, 4} - gap1DFluxInt {2, 5} + gap1DFluxInt {3, 6} = 24 := by decide
  have hQ := congrArg (Int.cast : ℤ → ℚ) hint
  push_cast at hQ
  linarith

/-- **Section 8 (`main.tex` line 419)**: `V_ℚ(gap1DComplex) = 6`. -/
theorem gap1D_volQ_eq_six :
    volQ (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain) = 6 := by
  obtain ⟨α, hopt, _⟩ := gap1DComplex.exists_isOptimalQDecomp
  have hlb : 6 ≤ volQ (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain) := by
    rw [← gap1DFlux_pairing]
    exact flux_lb_lemma_rat ⟨α, hopt.1⟩ gap1DFlux_isValidFlux
  have hub : volQ (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain) ≤ 6 := by
    calc volQ (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain)
        ≤ l1Norm gap1DDecompQ6 := volQ_le_of_isOptimal_exists ⟨α, hopt⟩ gap1DDecompQ6_isDecomp
      _ = 6 := gap1DDecompQ6_l1Norm
  exact le_antisymm hub hlb

private def gap1DTightTriples : Finset (Fin 7 × Fin 7 × Fin 7) :=
  { (0, 1, 4), (0, 1, 6), (0, 2, 3), (0, 2, 5), (0, 3, 6), (0, 4, 5),
    (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 4), (1, 5, 6),
    (2, 3, 4), (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6) }

private noncomputable def gap1DParityPairing : VertexChain (Fin 7) ℤ 1 →ₗ[ℤ] ℤ :=
  Finsupp.lapply (mkCell1 (by decide : (0 : Fin 7) < 1)) +
    Finsupp.lapply (mkCell1 (by decide : (0 : Fin 7) < 3)) +
    Finsupp.lapply (mkCell1 (by decide : (0 : Fin 7) < 6)) +
    Finsupp.lapply (mkCell1 (by decide : (1 : Fin 7) < 3)) +
    Finsupp.lapply (mkCell1 (by decide : (1 : Fin 7) < 4)) +
    Finsupp.lapply (mkCell1 (by decide : (2 : Fin 7) < 3)) +
    Finsupp.lapply (mkCell1 (by decide : (2 : Fin 7) < 4))

-- Complementary-slackness and parity proof that any integral decomposition has norm ≥ 7.
private lemma gap1D_no_integral_decomp_le_six (α : VertexChain (Fin 7) ℤ 2)
    (hα : IsDecomp ℤ gap1DComplex.chain α) :
    7 ≤ l1Norm α := by
  by_contra hlt
  push Not at hlt
  let αℚ : VertexChain (Fin 7) ℚ 2 := mapChain (Fin 7) (Int.castRingHom ℚ) α
  have hαℚ : simplexBoundary (Fin 7) ℚ 1 αℚ =
      mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain := by
    rw [← mapChain_simplexBoundary, hα]
  have hpair :
      ∑ c : SimplexCell (Fin 7) 2, (α c : ℚ) * outwardFlux gap1DFlux (c, true) = 6 := by
    have h1 : fluxPairing gap1DFlux (simplexBoundary (Fin 7) ℚ 1 αℚ) = 6 := by
      rw [hαℚ, gap1DFlux_pairing]
    have hdecomp_α : αℚ = ∑ c : SimplexCell (Fin 7) 2, (α c : ℚ) • single c 1 := by
      ext c
      simp [αℚ, mapChain_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    symm
    rw [← h1]
    conv_lhs => rw [hdecomp_α, map_sum]
    rw [fluxPairing_sum_fintype_ig]
    simp only [Finsupp.finsetSum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [outwardFlux_def, OrientedSimplex.toChain_true, fluxPairing_sum_fintype_ig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hsum_abs : ∑ c : SimplexCell (Fin 7) 2, |(α c : ℚ)| ≤ 6 := by
    have hnorm := l1Norm_mapChain_int_rat_ig α
    rw [l1Norm_sum_fintype_ig] at hnorm
    simp only [mapChain_apply, Int.coe_castRingHom] at hnorm
    have hle6 : (l1Norm (R := ℤ) α : ℚ) ≤ 6 := by exact_mod_cast (show l1Norm α ≤ 6 by omega)
    linarith
  have hterm_le : ∀ c : SimplexCell (Fin 7) 2,
      (α c : ℚ) * outwardFlux gap1DFlux (c, true) ≤ |(α c : ℚ)| := by
    intro c
    have hb : |outwardFlux gap1DFlux (c, true)| ≤ 1 :=
      gap1DFlux_isValidFlux.abs_outwardFlux_le_one (c, true)
    calc (α c : ℚ) * outwardFlux gap1DFlux (c, true)
        ≤ |(α c : ℚ) * outwardFlux gap1DFlux (c, true)| := le_abs_self _
      _ = |(α c : ℚ)| * |outwardFlux gap1DFlux (c, true)| := abs_mul _ _
      _ ≤ |(α c : ℚ)| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |(α c : ℚ)| := mul_one _
  have htight : ∀ c : SimplexCell (Fin 7) 2,
      (α c : ℚ) * outwardFlux gap1DFlux (c, true) = |(α c : ℚ)| := by
    have heq_sum :
        ∑ c : SimplexCell (Fin 7) 2, (α c : ℚ) * outwardFlux gap1DFlux (c, true) =
        ∑ c : SimplexCell (Fin 7) 2, |(α c : ℚ)| :=
      le_antisymm (Finset.sum_le_sum fun c _ ↦ hterm_le c) (by linarith)
    intro c
    by_contra hne
    have hlt_c : (α c : ℚ) * outwardFlux gap1DFlux (c, true) < |(α c : ℚ)| :=
      lt_of_le_of_ne (hterm_le c) hne
    have hstrict := Finset.sum_lt_sum (fun x _ ↦ hterm_le x) ⟨c, Finset.mem_univ c, hlt_c⟩
    linarith
  have hzero_nontight : ∀ c : SimplexCell (Fin 7) 2,
      |outwardFlux gap1DFlux (c, true)| < 1 → α c = 0 := by
    intro c hlt1
    by_contra hnz
    have habs_pos : (0 : ℚ) < |(α c : ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hnz)
    have h1 := htight c
    have h2 : (α c : ℚ) * outwardFlux gap1DFlux (c, true) < |(α c : ℚ)| := by
      calc (α c : ℚ) * outwardFlux gap1DFlux (c, true)
          ≤ |(α c : ℚ) * outwardFlux gap1DFlux (c, true)| := le_abs_self _
        _ = |(α c : ℚ)| * |outwardFlux gap1DFlux (c, true)| := abs_mul _ _
        _ < |(α c : ℚ)| * 1 := mul_lt_mul_of_pos_left hlt1 habs_pos
        _ = |(α c : ℚ)| := mul_one _
    linarith
  have hall_nontight : ∀ (a b d : Fin 7) (hab : a < b) (hbd : b < d),
      (a, b, d) ∉ gap1DTightTriples →
      |outwardFlux gap1DFlux (mkCell2 hab hbd, true)| < 1 := by
    intro a b d hab hbd hnot
    rw [outwardFlux_mkCell2]
    simp only [gap1DFlux, mkCell1_val, ↓reduceIte, one_mul]
    have hz1 : -3 ≤ gap1DFluxInt {b, d} - gap1DFluxInt {a, d} + gap1DFluxInt {a, b} := by
      fin_cases a <;> revert b d hab hbd hnot <;> decide
    have hz2 : gap1DFluxInt {b, d} - gap1DFluxInt {a, d} + gap1DFluxInt {a, b} ≤ 3 := by
      fin_cases a <;> revert b d hab hbd hnot <;> decide
    have hQ1 := (Int.cast_le (R := ℚ)).mpr hz1
    have hQ2 := (Int.cast_le (R := ℚ)).mpr hz2
    push_cast at hQ1 hQ2
    rw [abs_lt]
    constructor <;> linarith
  have hdvd_tight : ∀ (a b d : Fin 7) (hab : a < b) (hbd : b < d),
      (a, b, d) ∈ gap1DTightTriples →
      (2 : ℤ) ∣ gap1DParityPairing (simplexBoundary (Fin 7) ℤ 1 (single (mkCell2 hab hbd) 1)) := by
    intro a b d hab hbd hmem
    rw [simplexBoundary_mkCell2_single]
    simp only [gap1DParityPairing, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, mkCell1_eq_iff]
    fin_cases a <;> revert b d hab hbd hmem <;> decide
  have hdvd_cell : ∀ c : SimplexCell (Fin 7) 2,
      (2 : ℤ) ∣ gap1DParityPairing (simplexBoundary (Fin 7) ℤ 1 (single c (α c))) := by
    intro c
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := exists_eq_mkCell2 c
    by_cases hmem : (a, b, d) ∈ gap1DTightTriples
    · have hsingle : single (mkCell2 hab hbd) (α (mkCell2 hab hbd)) =
          α (mkCell2 hab hbd) • single (mkCell2 hab hbd) 1 := by simp
      rw [hsingle, map_smul, map_smul, smul_eq_mul]
      exact dvd_mul_of_dvd_right (hdvd_tight a b d hab hbd hmem) _
    · have h0 : α (mkCell2 hab hbd) = 0 := hzero_nontight _ (hall_nontight a b d hab hbd hmem)
      rw [h0, Finsupp.single_zero, map_zero, map_zero]
      exact dvd_zero 2
  have hα_sum : α = ∑ c ∈ α.support, single c (α c) := (Finsupp.sum_single α).symm
  have hdvd_lhs : (2 : ℤ) ∣ gap1DParityPairing (simplexBoundary (Fin 7) ℤ 1 α) := by
    have hbd_sum : simplexBoundary (Fin 7) ℤ 1 α =
        ∑ c ∈ α.support, simplexBoundary (Fin 7) ℤ 1 (single c (α c)) := by
      conv_lhs => rw [hα_sum]
      exact map_sum _ _ _
    rw [hbd_sum, map_sum]
    exact Finset.dvd_sum fun c _ ↦ hdvd_cell c
  rw [isDecomp_def] at hα
  rw [hα] at hdvd_lhs
  have hrhs : gap1DParityPairing gap1DComplex.chain = 1 := by
    dsimp [gap1DComplex]
    simp only [gap1DParityPairing, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.add_apply, Finsupp.single_apply, mkCell1_eq_iff]
    decide
  rw [hrhs] at hdvd_lhs
  omega

/-- **Section 8 (`main.tex` line 419)**: `V_ℤ(gap1DComplex) = 7`. -/
theorem gap1D_volZ_eq_seven : volZ gap1DComplex.chain = 7 := by
  have hub : volZ gap1DComplex.chain ≤ 7 := by
    have hle := volZ_le_of_isDecomp gap1DDecomp7_isDecomp
    rw [gap1DDecomp7_l1Norm] at hle
    exact_mod_cast hle
  have hlb : 7 ≤ volZ gap1DComplex.chain :=
    le_volZ_of_forall_isDecomp gap1DComplex.exists_isDecomp_Z_all gap1D_no_integral_decomp_le_six
  omega

/-- **Section 8 (`main.tex` line 419)**: `gap1DComplex` has integrality gap
`V_ℤ - V_ℚ = 7 - 6 = 1`. -/
theorem gap1D_integrality_gap :
    (volZ gap1DComplex.chain : ℚ) -
      volQ (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain) = 1 := by
  rw [gap1D_volZ_eq_seven, gap1D_volQ_eq_six]
  norm_num

/-- `gap1DComplex` already violates `⌈V_ℚ⌉ = V_ℤ` in dimension `1` (`⌈6⌉ = 6 ≠ 7`). -/
theorem gap1D_not_ceil_eq_volZ :
    ⌈volQ (mapChain (Fin 7) (Int.castRingHom ℚ) gap1DComplex.chain)⌉ ≠
      (volZ gap1DComplex.chain : ℤ) := by
  rw [gap1D_volQ_eq_six, gap1D_volZ_eq_seven]
  norm_num

end Gap1D

/-! ### Section 9: 2-sphere triangulations, linear gap growth, and the greedy ceiling algorithm -/

section Gap2D

/-- The integrality gap `V_ℤ(K) - V_ℚ(K)` of an admissible `d`-complex `K`. -/
noncomputable def integralityGap {V : Type*} [LinearOrder V] {d : ℕ}
    (K : AdmissibleComplex V d) : ℚ :=
  (volZ K.chain : ℚ) - volQ (mapChain V (Int.castRingHom ℚ) K.chain)

/-- The 30 triangular facets of the 17-vertex 2-sphere triangulation decoded from the left
`plantri` string in Figure `fig:n17_gap_polys` (`main.tex` line 437):
`bcdefg aghic abid acijke adklf aelg aflmhb bgmnoi bhojdc diopk djpqle ekqmgf glqnh hmqpo hnpji
jonqk kpnml` (with `a = 0, b = 1, ..., q = 16`). -/
def sphere17LeftFacetSet : Finset (Finset (Fin 17)) :=
  { {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 6}, {0, 1, 6},
    {1, 6, 7}, {1, 7, 8}, {1, 2, 8}, {2, 3, 8}, {3, 8, 9}, {3, 9, 10},
    {3, 4, 10}, {4, 10, 11}, {4, 5, 11}, {5, 6, 11}, {6, 11, 12}, {6, 7, 12},
    {7, 12, 13}, {7, 13, 14}, {7, 8, 14}, {8, 9, 14}, {9, 14, 15}, {9, 10, 15},
    {10, 15, 16}, {10, 11, 16}, {11, 12, 16}, {12, 13, 16}, {13, 15, 16}, {13, 14, 15} }

/-- Oriented fundamental 2-cycle of the 17-vertex 2-sphere triangulation (`main.tex` line 437). -/
noncomputable def sphere17LeftChain : VertexChain (Fin 17) ℤ 2 :=
  single (mkCell2 (by decide : (0 : Fin 17) < 1) (by decide : (1 : Fin 17) < 2)) 1 +
    single (mkCell2 (by decide : (0 : Fin 17) < 2) (by decide : (2 : Fin 17) < 3)) 1 +
    single (mkCell2 (by decide : (0 : Fin 17) < 3) (by decide : (3 : Fin 17) < 4)) 1 +
    single (mkCell2 (by decide : (0 : Fin 17) < 4) (by decide : (4 : Fin 17) < 5)) 1 +
    single (mkCell2 (by decide : (0 : Fin 17) < 5) (by decide : (5 : Fin 17) < 6)) 1 +
    single (mkCell2 (by decide : (0 : Fin 17) < 1) (by decide : (1 : Fin 17) < 6)) (-1) +
    single (mkCell2 (by decide : (1 : Fin 17) < 6) (by decide : (6 : Fin 17) < 7)) 1 +
    single (mkCell2 (by decide : (1 : Fin 17) < 7) (by decide : (7 : Fin 17) < 8)) 1 +
    single (mkCell2 (by decide : (1 : Fin 17) < 2) (by decide : (2 : Fin 17) < 8)) (-1) +
    single (mkCell2 (by decide : (2 : Fin 17) < 3) (by decide : (3 : Fin 17) < 8)) (-1) +
    single (mkCell2 (by decide : (3 : Fin 17) < 8) (by decide : (8 : Fin 17) < 9)) 1 +
    single (mkCell2 (by decide : (3 : Fin 17) < 9) (by decide : (9 : Fin 17) < 10)) 1 +
    single (mkCell2 (by decide : (3 : Fin 17) < 4) (by decide : (4 : Fin 17) < 10)) (-1) +
    single (mkCell2 (by decide : (4 : Fin 17) < 10) (by decide : (10 : Fin 17) < 11)) 1 +
    single (mkCell2 (by decide : (4 : Fin 17) < 5) (by decide : (5 : Fin 17) < 11)) (-1) +
    single (mkCell2 (by decide : (5 : Fin 17) < 6) (by decide : (6 : Fin 17) < 11)) (-1) +
    single (mkCell2 (by decide : (6 : Fin 17) < 11) (by decide : (11 : Fin 17) < 12)) 1 +
    single (mkCell2 (by decide : (6 : Fin 17) < 7) (by decide : (7 : Fin 17) < 12)) (-1) +
    single (mkCell2 (by decide : (7 : Fin 17) < 12) (by decide : (12 : Fin 17) < 13)) 1 +
    single (mkCell2 (by decide : (7 : Fin 17) < 13) (by decide : (13 : Fin 17) < 14)) 1 +
    single (mkCell2 (by decide : (7 : Fin 17) < 8) (by decide : (8 : Fin 17) < 14)) (-1) +
    single (mkCell2 (by decide : (8 : Fin 17) < 9) (by decide : (9 : Fin 17) < 14)) (-1) +
    single (mkCell2 (by decide : (9 : Fin 17) < 14) (by decide : (14 : Fin 17) < 15)) 1 +
    single (mkCell2 (by decide : (9 : Fin 17) < 10) (by decide : (10 : Fin 17) < 15)) (-1) +
    single (mkCell2 (by decide : (10 : Fin 17) < 15) (by decide : (15 : Fin 17) < 16)) 1 +
    single (mkCell2 (by decide : (10 : Fin 17) < 11) (by decide : (11 : Fin 17) < 16)) (-1) +
    single (mkCell2 (by decide : (11 : Fin 17) < 12) (by decide : (12 : Fin 17) < 16)) (-1) +
    single (mkCell2 (by decide : (12 : Fin 17) < 13) (by decide : (13 : Fin 17) < 16)) (-1) +
    single (mkCell2 (by decide : (13 : Fin 17) < 15) (by decide : (15 : Fin 17) < 16)) (-1) +
    single (mkCell2 (by decide : (13 : Fin 17) < 14) (by decide : (14 : Fin 17) < 15)) (-1)

private lemma triple_eq_of_finset_eq {V : Type*} [LinearOrder V] {a b c x y z : V}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (h : ({a, b, c} : Finset V) = {x, y, z}) :
    a = x ∧ b = y ∧ c = z := by
  have hcell : mkCell2 hab hbc = mkCell2 hxy hyz := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    exact h
  exact (mkCell2_eq_iff hab hbc hxy hyz).mp hcell

/-- **Section 9 (`main.tex` line 437, Figure `fig:n17_gap_polys`)**: the 17-vertex, 30-facet
triangulation of the 2-sphere encoded by the left `plantri` string in Figure `fig:n17_gap_polys`. -/
noncomputable def sphere17LeftComplex : AdmissibleComplex (Fin 17) 2 where
  one_le_dim := by decide
  complex :=
    { faces := { s : Finset (Fin 17) | s.Nonempty ∧ ∃ f ∈ sphere17LeftFacetSet, s ⊆ f }
      isRelLowerSet_faces := by
        rintro s ⟨hσ, f, hf, hsf⟩
        exact ⟨hσ, fun t hts ht ↦ ⟨ht, f, hf, hts.trans hsf⟩⟩
      singleton_mem := by
        intro v
        fin_cases v
        · exact ⟨Finset.singleton_nonempty _, {0, 1, 2}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 1, 2}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 1, 2}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 2, 3}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 3, 4}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 4, 5}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 5, 6}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {1, 6, 7}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {1, 7, 8}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {3, 8, 9}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {3, 9, 10}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {4, 10, 11}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {6, 11, 12}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {7, 12, 13}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {7, 13, 14}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {9, 14, 15}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {10, 15, 16}, by decide, by decide⟩ }
  isPure := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    rintro s ⟨_, f, hf, hsf⟩
    refine ⟨f, ⟨?_, f, hf, Subset.rfl⟩, hsf, ?_⟩
    · fin_cases hf <;> decide
    · fin_cases hf <;> decide
  chain := sphere17LeftChain
  coeff_facet := by
    intro c hc
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := exists_eq_mkCell2 c
    rcases hc with ⟨_, f, hf, hsf⟩
    have hcf : f.card = 3 := by fin_cases hf <;> decide
    have hseq : ({a, b, d} : Finset (Fin 17)) = f :=
      Finset.eq_of_subset_of_card_le hsf (by rw [hcf]; exact (mkCell2 hab hbd).2.ge)
    have hmem : ({a, b, d} : Finset (Fin 17)) ∈ sphere17LeftFacetSet := hseq ▸ hf
    simp only [sphere17LeftFacetSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    (repeat' rcases hmem with hmem | hmem) <;>
      (rcases triple_eq_of_finset_eq hab hbd (by decide) (by decide) hmem with ⟨rfl, rfl, rfl⟩
       simp only [sphere17LeftChain, Finsupp.add_apply, Finsupp.single_apply, mkCell2_eq_iff]
       decide)
  coeff_outside := by
    intro c hc
    have hnot : c.1.1 ∉ sphere17LeftFacetSet := fun hmem ↦
      hc ⟨Finset.card_pos.mp (by have := c.2; omega), c.1.1, hmem, Subset.rfl⟩
    have hzero : ∀ {x y z : Fin 17} (hxy : x < y) (hyz : y < z) (r : ℤ),
        ({x, y, z} : Finset (Fin 17)) ∈ sphere17LeftFacetSet →
        single (mkCell2 hxy hyz) r c = 0 := by
      intro x y z hxy hyz r hm
      refine Finsupp.single_eq_of_ne fun heq ↦ hnot ?_
      rw [heq, mkCell2_val]
      exact hm
    unfold sphere17LeftChain
    simp only [Finsupp.add_apply]
    (repeat' (rw [hzero]; swap; decide))
    norm_num
  boundaryless := by
    rw [isBoundaryless_succ_iff]
    dsimp [sphere17LeftChain]
    have hneg : ∀ x : SimplexCell (Fin 17) 1, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [map_add, simplexBoundary_mkCell2_single, hneg]
    abel

@[simp]
theorem sphere17LeftComplex_chain : sphere17LeftComplex.chain = sphere17LeftChain := rfl

/-- Coning the 30-facet 17-vertex 2-sphere triangulation at vertex `0` (which has degree `6`)
yields an explicit 24-tetrahedron integral decomposition, proving `V_ℤ ≤ 24` (`main.tex:431`). -/
theorem sphere17Left_volZ_le_24 : volZ sphere17LeftComplex.chain ≤ 24 := by
  have hdec : IsDecomp ℤ sphere17LeftComplex.chain
      (coneChain ℤ (0 : Fin 17) 2 sphere17LeftComplex.chain) := by
    rw [isDecomp_def]
    have h := boundary_coneChain_add_coneChain_boundary ℤ (0 : Fin 17) 1 sphere17LeftComplex.chain
    have hbd0 : simplexBoundary (Fin 17) ℤ 1 sphere17LeftComplex.chain = 0 :=
      sphere17LeftComplex.simplexBoundary_chain
    rw [hbd0, map_zero, add_zero] at h
    exact h
  have h0 : ∀ {b c : Fin 17} (hab : (0 : Fin 17) < b) (hbc : b < c) (r : ℤ),
      coneChain ℤ (0 : Fin 17) 2 (single (mkCell2 hab hbc) r) = 0 := by
    intro b c hab hbc r
    rw [coneChain_single, coneCell_of_mem ℤ (0 : Fin 17) (mkCell2 hab hbc) (by simp), smul_zero]
  have hpos : ∀ {a b c : Fin 17} (hab : a < b) (hbc : b < c) (r : ℤ),
      (0 : Fin 17) < a → |r| = 1 →
      l1Norm (coneChain ℤ (0 : Fin 17) 2 (single (mkCell2 hab hbc) r)) ≤ 1 := by
    intro a b c hab hbc r ha hr
    have hnot0 : (0 : Fin 17) ∉ ({a, b, c} : Finset (Fin 17)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha.ne, (ha.trans hab).ne, ((ha.trans hab).trans hbc).ne⟩
    rw [coneChain_single, coneCell_of_notMem ℤ (0 : Fin 17) (mkCell2 hab hbc) hnot0,
      smul_smul, smul_single, smul_eq_mul, mul_one, l1Norm_single, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, mul_one, hr]
  have h4 : ∀ u₁ u₂ u₃ u₄ : VertexChain (Fin 17) ℤ 3,
      l1Norm u₁ ≤ 1 → l1Norm u₂ ≤ 1 → l1Norm u₃ ≤ 1 → l1Norm u₄ ≤ 1 →
      l1Norm (((u₁ + u₂) + u₃) + u₄) ≤ 4 := by
    intro u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄
    have a1 := l1Norm_add_le u₁ u₂
    have a2 := l1Norm_add_le (u₁ + u₂) u₃
    have a3 := l1Norm_add_le ((u₁ + u₂) + u₃) u₄
    linarith
  have hadd4 : ∀ (rest u₁ u₂ u₃ u₄ : VertexChain (Fin 17) ℤ 3) {m : ℤ},
      l1Norm rest ≤ m - 4 →
      l1Norm u₁ ≤ 1 → l1Norm u₂ ≤ 1 → l1Norm u₃ ≤ 1 → l1Norm u₄ ≤ 1 →
      l1Norm ((((rest + u₁) + u₂) + u₃) + u₄) ≤ m := by
    intro rest u₁ u₂ u₃ u₄ m hm h₁ h₂ h₃ h₄
    have a1 := l1Norm_add_le rest u₁
    have a2 := l1Norm_add_le (rest + u₁) u₂
    have a3 := l1Norm_add_le ((rest + u₁) + u₂) u₃
    have a4 := l1Norm_add_le (((rest + u₁) + u₂) + u₃) u₄
    linarith
  have hle := volZ_le_of_isDecomp hdec
  have hub : l1Norm (coneChain ℤ (0 : Fin 17) 2 sphere17LeftComplex.chain) ≤ 24 := by
    rw [sphere17LeftComplex_chain]
    unfold sphere17LeftChain
    simp only [map_add, h0, zero_add]
    refine hadd4 _ _ _ _ _ ?_
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
    refine hadd4 _ _ _ _ _ ?_
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
    refine hadd4 _ _ _ _ _ ?_
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
    refine hadd4 _ _ _ _ _ ?_
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
    refine hadd4 _ _ _ _ _ ?_
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
    exact (h4 _ _ _ _
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))
      (hpos _ _ _ (by decide) (by norm_num)) (hpos _ _ _ (by decide) (by norm_num))).trans
      (by norm_num)
  omega

/-- Disjoint union of two bundled admissible `d`-complexes. -/
noncomputable def BundledAdmissibleComplex.disjointUnion {d : ℕ}
    (A B : BundledAdmissibleComplex d) : BundledAdmissibleComplex d :=
  { V := A.V ⊕ₗ B.V
    admissible := A.admissible.disjointUnion B.admissible }

theorem BundledAdmissibleComplex.card_disjointUnion {d : ℕ}
    (A B : BundledAdmissibleComplex d) :
    Fintype.card (A.disjointUnion B).V = Fintype.card A.V + Fintype.card B.V :=
  Fintype.card_sum

theorem BundledAdmissibleComplex.volQ_disjointUnion {d : ℕ}
    (A B : BundledAdmissibleComplex d) :
    volQ (mapChain (A.disjointUnion B).V (Int.castRingHom ℚ)
      (A.disjointUnion B).admissible.chain) =
    volQ (mapChain A.V (Int.castRingHom ℚ) A.admissible.chain) +
      volQ (mapChain B.V (Int.castRingHom ℚ) B.admissible.chain) :=
  Papers.arxiv_2404_01279.volQ_disjointUnion A.admissible B.admissible

theorem BundledAdmissibleComplex.volZ_disjointUnion {d : ℕ}
    (A B : BundledAdmissibleComplex d) :
    volZ (A.disjointUnion B).admissible.chain =
      volZ A.admissible.chain + volZ B.admissible.chain :=
  Papers.arxiv_2404_01279.volZ_disjointUnion A.admissible B.admissible

/-- The `(m + 1)`-fold disjoint union `K ⊔ ⋯ ⊔ K` (`m + 1` copies of `K`). -/
noncomputable def iteratedDisjointUnion {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (K : AdmissibleComplex V d) : ℕ → BundledAdmissibleComplex d
  | 0 => { V := V, admissible := K }
  | m + 1 => (iteratedDisjointUnion K m).disjointUnion { V := V, admissible := K }

theorem card_iteratedDisjointUnion_vertices {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (K : AdmissibleComplex V d) :
    ∀ m : ℕ, Fintype.card (iteratedDisjointUnion K m).V = (m + 1) * Fintype.card V
  | 0 => by
    rw [Nat.zero_add, one_mul]
    rfl
  | m + 1 => by
    have hstep : iteratedDisjointUnion K (m + 1) =
        (iteratedDisjointUnion K m).disjointUnion { V := V, admissible := K } := rfl
    rw [hstep, BundledAdmissibleComplex.card_disjointUnion,
      card_iteratedDisjointUnion_vertices K m]
    change (m + 1) * Fintype.card V + Fintype.card V = (m + 1 + 1) * Fintype.card V
    ring

theorem volQ_iteratedDisjointUnion {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (K : AdmissibleComplex V d) :
    ∀ m : ℕ,
      volQ (mapChain (iteratedDisjointUnion K m).V (Int.castRingHom ℚ)
        (iteratedDisjointUnion K m).admissible.chain) =
      (m + 1 : ℚ) * volQ (mapChain V (Int.castRingHom ℚ) K.chain)
  | 0 => by
    rw [Nat.cast_zero, zero_add, one_mul]
    rfl
  | m + 1 => by
    have hstep : iteratedDisjointUnion K (m + 1) =
        (iteratedDisjointUnion K m).disjointUnion { V := V, admissible := K } := rfl
    rw [hstep, BundledAdmissibleComplex.volQ_disjointUnion, volQ_iteratedDisjointUnion K m]
    change ((m : ℚ) + 1) * volQ (mapChain V (Int.castRingHom ℚ) K.chain) +
        volQ (mapChain V (Int.castRingHom ℚ) K.chain) =
      ((m + 1 : ℕ) + 1 : ℚ) * volQ (mapChain V (Int.castRingHom ℚ) K.chain)
    push_cast
    ring

theorem volZ_iteratedDisjointUnion {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (K : AdmissibleComplex V d) :
    ∀ m : ℕ,
      volZ (iteratedDisjointUnion K m).admissible.chain = (m + 1) * volZ K.chain
  | 0 => by
    rw [Nat.zero_add, one_mul]
    rfl
  | m + 1 => by
    have hstep : iteratedDisjointUnion K (m + 1) =
        (iteratedDisjointUnion K m).disjointUnion { V := V, admissible := K } := rfl
    rw [hstep, BundledAdmissibleComplex.volZ_disjointUnion, volZ_iteratedDisjointUnion K m]
    change (m + 1) * volZ K.chain + volZ K.chain = (m + 1 + 1) * volZ K.chain
    ring

/-- **Section 9 (`main.tex` line 468)**: the `(m + 1)`-fold disjoint union scales both the vertex
count and the integrality gap linearly by `m + 1`. -/
theorem integralityGap_iteratedDisjointUnion {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (K : AdmissibleComplex V d) (m : ℕ) :
    Fintype.card (iteratedDisjointUnion K m).V = (m + 1) * Fintype.card V ∧
      integralityGap (iteratedDisjointUnion K m).admissible =
        (m + 1 : ℚ) * integralityGap K := by
  refine ⟨card_iteratedDisjointUnion_vertices K m, ?_⟩
  simp only [integralityGap, volZ_iteratedDisjointUnion, volQ_iteratedDisjointUnion]
  push_cast
  ring

/-- **Section 9 (`main.tex` line 468)**: connected sum along facets is additive on the
integrality gap: `integralityGap (K # K') = integralityGap K + integralityGap K'`. -/
theorem integralityGap_connectedSum
    {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] {d : ℕ}
    (K : AdmissibleComplex V d) (K' : AdmissibleComplex V' d)
    {F : SimplexCell V d} (hF : F.1.1 ∈ K.complex)
    {F' : SimplexCell V' d} (hF' : F'.1.1 ∈ K'.complex)
    (φ : F.1.1 ≃ F'.1.1)
    (hcancel :
      pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
        pushChain (csInr F F' φ) ℤ d (single F' (K'.chain F')) = 0) :
    integralityGap (K.connectedSum K' hF hF' φ hcancel) =
      integralityGap K + integralityGap K' := by
  simp only [integralityGap, volZ_connectedSum, volQ_connectedSum]
  push_cast
  ring

/-- **Section 9 (`main.tex` line 468)**: for any admissible `d`-complex `K` with
`V_ℚ(K) = 47 / 2` and `V_ℤ(K) = 24` (the parameters of the 17-vertex 2-sphere triangulations),
both `K ⊔ K` and any facet connected sum `K # K` have `V_ℚ = 47`, `V_ℤ = 48`, integrality gap `1`,
and strictly violate `⌈V_ℚ⌉ = V_ℤ`. -/
theorem two_copies_gap_half_refutes_ceiling
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (K : AdmissibleComplex V d)
    (hQ : volQ (mapChain V (Int.castRingHom ℚ) K.chain) = 47 / 2)
    (hZ : volZ K.chain = 24) :
    volQ (mapChain (V ⊕ₗ V) (Int.castRingHom ℚ) (K.disjointUnion K).chain) = 47 ∧
      volZ (K.disjointUnion K).chain = 48 ∧
      integralityGap (K.disjointUnion K) = 1 ∧
      ⌈volQ (mapChain (V ⊕ₗ V) (Int.castRingHom ℚ) (K.disjointUnion K).chain)⌉ ≠
        (volZ (K.disjointUnion K).chain : ℤ) ∧
      ∀ {F F' : SimplexCell V d} (hF : F.1.1 ∈ K.complex) (hF' : F'.1.1 ∈ K.complex)
        (φ : F.1.1 ≃ F'.1.1)
        (hcancel :
          pushChain (csInl F').toEmbedding ℤ d (single F (K.chain F)) +
            pushChain (csInr F F' φ) ℤ d (single F' (K.chain F')) = 0),
        volQ (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
          (K.connectedSum K hF hF' φ hcancel).chain) = 47 ∧
        volZ (K.connectedSum K hF hF' φ hcancel).chain = 48 ∧
        integralityGap (K.connectedSum K hF hF' φ hcancel) = 1 ∧
        ⌈volQ (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
          (K.connectedSum K hF hF' φ hcancel).chain)⌉ ≠
          (volZ (K.connectedSum K hF hF' φ hcancel).chain : ℤ) := by
  have hduQ : volQ (mapChain (V ⊕ₗ V) (Int.castRingHom ℚ) (K.disjointUnion K).chain) = 47 := by
    rw [volQ_disjointUnion, hQ]; norm_num
  have hduZ : volZ (K.disjointUnion K).chain = 48 := by
    rw [volZ_disjointUnion, hZ]
  refine ⟨hduQ, hduZ, ?_, ?_, fun {F} {F'} hF hF' φ hcancel ↦ ?_⟩
  · simp only [integralityGap, hduZ, hduQ]; norm_num
  · rw [hduQ, hduZ]; norm_num
  · have hcsQ : volQ (mapChain (ConnectedSumVertex V F') (Int.castRingHom ℚ)
        (K.connectedSum K hF hF' φ hcancel).chain) = 47 := by
      rw [volQ_connectedSum, hQ]; norm_num
    have hcsZ : volZ (K.connectedSum K hF hF' φ hcancel).chain = 48 := by
      rw [volZ_connectedSum, hZ]
    refine ⟨hcsQ, hcsZ, ?_, ?_⟩
    · simp only [integralityGap, hcsZ, hcsQ]; norm_num
    · rw [hcsQ, hcsZ]; norm_num

/-- **Section 9 (`main.tex` lines 455–467)**: predicate that an oriented `(d + 1)`-simplex `τ`
satisfies the greedy ceiling decrease condition `⌈V_ℚ(κ - ∂τ)⌉ + 1 = ⌈V_ℚ(κ)⌉`. -/
noncomputable def IsGreedyCeilingStep {V : Type*} [LinearOrder V] {d : ℕ}
    (κ : VertexChain V ℤ d) (τ : OrientedSimplex V (d + 1)) : Prop :=
  let κ' := κ - simplexBoundary V ℤ d (τ.toChain ℤ)
  ⌈volQ (mapChain V (Int.castRingHom ℚ) κ')⌉ + 1 =
    ⌈volQ (mapChain V (Int.castRingHom ℚ) κ)⌉

@[simp, grind =]
theorem isGreedyCeilingStep_iff {V : Type*} [LinearOrder V] {d : ℕ}
    {κ : VertexChain V ℤ d} {τ : OrientedSimplex V (d + 1)} :
    IsGreedyCeilingStep κ τ ↔
      ⌈volQ (mapChain V (Int.castRingHom ℚ)
        (κ - simplexBoundary V ℤ d (τ.toChain ℤ)))⌉ + 1 =
        ⌈volQ (mapChain V (Int.castRingHom ℚ) κ)⌉ := Iff.rfl

/-- **Section 9 (`main.tex` lines 456–467)**: if `κ` admits an integral decomposition with
`1 ≤ V_ℤ(κ)` and the ceiling equality `⌈V_ℚ(·)⌉ = V_ℤ(·)` holds on `κ` and all single-simplex
remainders `κ - ∂τ`, then at least one oriented `(d + 1)`-simplex `τ` passes the greedy test
`IsGreedyCeilingStep κ τ`. -/
theorem exists_isGreedyCeilingStep {V : Type*} [LinearOrder V] {d : ℕ}
    {κ : VertexChain V ℤ d}
    (hfeas : ∃ α : VertexChain V ℤ (d + 1), IsDecomp ℤ κ α)
    (hpos : 1 ≤ volZ κ)
    (hceil : ⌈volQ (mapChain V (Int.castRingHom ℚ) κ)⌉ = (volZ κ : ℤ))
    (hceil_step : ∀ τ : OrientedSimplex V (d + 1),
      ⌈volQ (mapChain V (Int.castRingHom ℚ) (κ - simplexBoundary V ℤ d (τ.toChain ℤ)))⌉ =
        (volZ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) : ℤ)) :
    ∃ τ : OrientedSimplex V (d + 1), IsGreedyCeilingStep κ τ := by
  classical
  obtain ⟨α, hα, hnorm⟩ := exists_isDecomp_volZ hfeas
  have hsupp_ne : α.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hα0 : α = 0 := Finsupp.support_eq_empty.mp hemp
    rw [hα0, l1Norm_zero] at hnorm
    omega
  obtain ⟨c, hc⟩ := hsupp_ne
  have hαc_ne : α c ≠ 0 := Finsupp.mem_support_iff.mp hc
  let b : Bool := decide (0 < α c)
  let τ : OrientedSimplex V (d + 1) := (c, b)
  refine ⟨τ, ?_⟩
  dsimp [IsGreedyCeilingStep]
  rw [hceil, hceil_step τ]
  let β : VertexChain V ℤ (d + 1) := α - τ.toChain ℤ
  have hβ_dec : IsDecomp ℤ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) β := by
    rw [isDecomp_def, map_sub, hα]
  have hnorm_τ : l1Norm (τ.toChain ℤ) = 1 := by
    dsimp [τ]
    rcases b with _ | _
    · rw [OrientedSimplex.toChain_false, ← Finsupp.single_neg, l1Norm_single]
      norm_num
    · rw [OrientedSimplex.toChain_true, l1Norm_single]
      norm_num
  have hnorm_β : l1Norm β = l1Norm α - 1 := by
    let S : Finset (SimplexCell V (d + 1)) := insert c (α.support ∪ β.support)
    have hc_S : c ∈ S := Finset.mem_insert_self c _
    have hsub_α : α.support ⊆ S :=
      Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
    have hsub_β : β.support ⊆ S :=
      Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)
    have hsum_α : l1Norm α = ∑ x ∈ S, |α x| := by
      rw [l1Norm_def]
      exact Finsupp.sum_of_support_subset _ hsub_α _ (fun _ _ ↦ abs_zero)
    have hsum_β : l1Norm β = ∑ x ∈ S, |β x| := by
      rw [l1Norm_def]
      exact Finsupp.sum_of_support_subset _ hsub_β _ (fun _ _ ↦ abs_zero)
    rw [hsum_β, hsum_α, ← Finset.sum_erase_add _ _ hc_S,
      ← Finset.sum_erase_add (f := fun x ↦ |α x|) _ hc_S]
    have heq_erase : ∑ x ∈ S.erase c, |β x| = ∑ x ∈ S.erase c, |α x| := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ c := (Finset.mem_erase.mp hx).1
      dsimp [β, τ]
      cases b <;> simp [OrientedSimplex.toChain_true, OrientedSimplex.toChain_false, hne]
    have hc_val : |β c| = |α c| - 1 := by
      dsimp [β, τ, b]
      rcases lt_or_gt_of_ne hαc_ne with hneg | hpos_c
      · have hnot : ¬ (0 < α c) := not_lt.mpr hneg.le
        rw [decide_eq_false hnot, OrientedSimplex.toChain_false,
          Finsupp.neg_apply, Finsupp.single_eq_same, abs_of_nonpos (by omega), abs_of_neg hneg]
        omega
      · rw [decide_eq_true hpos_c, OrientedSimplex.toChain_true,
          Finsupp.single_eq_same, abs_of_nonneg (by omega), abs_of_pos hpos_c]
    rw [heq_erase, hc_val]
    ring
  have hub : (volZ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) : ℤ) ≤ (volZ κ : ℤ) - 1 := by
    have h1 := volZ_le_of_isDecomp hβ_dec
    omega
  have hlb : (volZ κ : ℤ) ≤ (volZ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) : ℤ) + 1 := by
    obtain ⟨γ, hγ, hγ_norm⟩ := exists_isDecomp_volZ ⟨β, hβ_dec⟩
    have hγ_dec : IsDecomp ℤ κ (γ + τ.toChain ℤ) := by
      rw [isDecomp_def, map_add, hγ]
      abel
    have h1 := volZ_le_of_isDecomp hγ_dec
    have h2 := l1Norm_add_le γ (τ.toChain ℤ)
    rw [hnorm_τ, hγ_norm] at h2
    omega
  omega

/-- **Section 9 (`main.tex` lines 456–467)**: if `⌈V_ℚ(·)⌉ = V_ℤ(·)` holds on `κ` and
`κ' = κ - ∂τ`, then any `(d + 1)`-simplex `τ` satisfying the greedy test
`⌈V_ℚ(κ - ∂τ)⌉ + 1 = ⌈V_ℚ(κ)⌉` reduces `V_ℤ` by exactly `1` (`1 + V_ℤ(κ - ∂τ) = V_ℤ(κ)`). -/
theorem greedy_ceiling_step_optimal {V : Type*} [LinearOrder V] {d : ℕ}
    {κ : VertexChain V ℤ d} {τ : OrientedSimplex V (d + 1)}
    (hstep : IsGreedyCeilingStep κ τ)
    (hceil :
      ⌈volQ (mapChain V (Int.castRingHom ℚ) κ)⌉ = (volZ κ : ℤ))
    (hceil' :
      ⌈volQ (mapChain V (Int.castRingHom ℚ) (κ - simplexBoundary V ℤ d (τ.toChain ℤ)))⌉ =
        (volZ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) : ℤ)) :
    1 + volZ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) = volZ κ := by
  dsimp [IsGreedyCeilingStep] at hstep
  rw [hceil, hceil'] at hstep
  omega

/-- **Section 9 (`main.tex` lines 461–466)**: combining any greedy-step simplex `τ` with an
optimal integral decomposition `β` of `κ - ∂τ` yields an optimal integral decomposition
`τ.toChain ℤ + β` achieving `V_ℤ(κ)`. -/
theorem greedy_ceiling_decomp_optimal {V : Type*} [LinearOrder V] {d : ℕ}
    {κ : VertexChain V ℤ d} {τ : OrientedSimplex V (d + 1)} {β : VertexChain V ℤ (d + 1)}
    (hstep : IsGreedyCeilingStep κ τ)
    (hceil : ⌈volQ (mapChain V (Int.castRingHom ℚ) κ)⌉ = (volZ κ : ℤ))
    (hceil' :
      ⌈volQ (mapChain V (Int.castRingHom ℚ) (κ - simplexBoundary V ℤ d (τ.toChain ℤ)))⌉ =
        (volZ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) : ℤ))
    (hβ : IsDecomp ℤ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) β)
    (hβ_opt : l1Norm β = (volZ (κ - simplexBoundary V ℤ d (τ.toChain ℤ)) : ℤ)) :
    IsDecomp ℤ κ (τ.toChain ℤ + β) ∧ l1Norm (τ.toChain ℤ + β) = (volZ κ : ℤ) := by
  have hvol := greedy_ceiling_step_optimal hstep hceil hceil'
  have hdec : IsDecomp ℤ κ (τ.toChain ℤ + β) := by
    rw [isDecomp_def, map_add, hβ]
    abel
  have hnorm_τ : l1Norm (τ.toChain ℤ) = 1 := by
    rcases τ with ⟨c, b⟩
    rcases b with _ | _
    · rw [OrientedSimplex.toChain_false, ← Finsupp.single_neg, l1Norm_single]
      norm_num
    · rw [OrientedSimplex.toChain_true, l1Norm_single]
      norm_num
  have hub : l1Norm (τ.toChain ℤ + β) ≤ (volZ κ : ℤ) := by
    have h1 := l1Norm_add_le (τ.toChain ℤ) β
    rw [hnorm_τ, hβ_opt] at h1
    omega
  have hlb : (volZ κ : ℤ) ≤ l1Norm (τ.toChain ℤ + β) := volZ_le_of_isDecomp hdec
  exact ⟨hdec, le_antisymm hub hlb⟩

end Gap2D

end Papers.arxiv_2404_01279
