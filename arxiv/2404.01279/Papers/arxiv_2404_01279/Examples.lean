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

public import Papers.arxiv_2404_01279.LinearProgrammingDuality

/-!
# Worked Examples and Explicit LP/IP Tableaux (Sections 2 & 4)

Formalization of the two worked examples and the explicit linear/integer program tableaux from
Sections 2 and 4 of Matthew Ellison, *Lower bounds and integrality gaps in simplicial decomposition*
(`arXiv:2404.01279v1`):

1. **Section 2.1 (`main.tex` lines 62–73, Figure `fig:hexflux`) — Regular 6-cycle**:
   - `hexagonComplex : AdmissibleComplex (Fin 6) 1` (the counterclockwise 6-cycle
     `0 → 1 → 2 → 3 → 4 → 5 → 0`).
   - `hexagonDecomp4 : VertexChain (Fin 6) ℤ 2` (the 4-triangle fan decomposition from vertex `0`).
   - `hexagonFlux : OrientedSimplex (Fin 6) 1 → ℚ` (the flux assignment from Figure `fig:hexflux`
     scaled by `2/3`: flux `2/3` across outer edges, `1/3` across short chords, `0` across long
     diagonals, giving outward flux `≤ 1` on every triangle and `4` on the boundary).
   - `hexagon_volQ_eq_four` and `hexagon_volZ_eq_four` (`V_ℚ = V_ℤ = 4`).
2. **Section 2.2 & Section 4 (`main.tex` lines 74–85, 96–178, Figures `fig:bipyrflux` &
   `fig:bipyrlab`) — Triangular bipyramid**:
   - `bipyramidComplex : AdmissibleComplex (Fin 5) 2` on `Fin 5` (`A=0, B=1, C=2, D=3, E=4`) with
     facets `ABD, AEB, ADE, BCD, CED, CBE`.
   - `bipyramidDecomp2 : VertexChain (Fin 5) ℤ 3` (2-tetrahedron decomposition `DEBA + DBEC`) and
     `bipyramidDecomp3 : VertexChain (Fin 5) ℤ 3` (3-tetrahedron meridianal decomposition
     `DBAC + EDAC + BEAC`).
   - `bipyramidFlux : OrientedSimplex (Fin 5) 2 → ℚ` (flux `+1` outward across `AEB` and `CED`,
     `0` across the other 8 triangles).
   - `bipyramid_primal_lp_feasible`, `bipyramid_dual_lp_feasible`, `bipyramid_primal_lp_optimal`,
     and `bipyramid_dual_lp_optimal` verifying primal and dual LP feasibility and optimality in the
     explicit LP tableau (`lpMatrix`, `lpRhs`, `lpCost`).
   - `bipyramid_volQ_eq_two` and `bipyramid_volZ_eq_two` (`V_ℚ = V_ℤ = 2`).

## Main declarations

- `hexagonComplex`, `hexagonDecomp4`, `hexagonFlux`, `hexagon_volQ_eq_four`,
  `hexagon_volZ_eq_four`.
- `bipyramidComplex`, `bipyramidDecomp2`, `bipyramidDecomp3`, `bipyramidFlux`,
  `bipyramid_primal_lp_feasible`, `bipyramid_dual_lp_feasible`, `bipyramid_primal_lp_optimal`,
  `bipyramid_dual_lp_optimal`, `bipyramid_volQ_eq_two`, `bipyramid_volZ_eq_two`.

## Source correspondence

- Section 2.1 (`main.tex`, lines 62–73, `tikz_hexagon.tex`).
- Section 2.2 & Section 4 (`main.tex`, lines 74–85 & 96–178,
  `tikz_bipyramid_labelled.tex`, `tikz_bipyramid_flux.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Finsupp
open scoped Matrix

namespace Papers.arxiv_2404_01279

private lemma l1Norm_mapChain_int_rat_ex {V : Type*} {n : ℕ} (α : VertexChain V ℤ n) :
    l1Norm (mapChain V (Int.castRingHom ℚ) α) = (l1Norm (R := ℤ) α : ℚ) := by
  rw [l1Norm_def, mapChain_def, Finsupp.sum_mapRange_index (fun _ ↦ abs_zero),
    l1Norm_def, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

private lemma l1Norm_add_single_of_apply_zero {V : Type*} {R : Type*} [Ring R] [LinearOrder R]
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

private lemma mapChain_add_ex {V : Type*} {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (α β : VertexChain V R n) :
    mapChain V f (α + β) = mapChain V f α + mapChain V f β := by
  ext c; simp

section HexagonExample

/-- Facet set of the regular 6-cycle on `Fin 6`. -/
def hexFacetSet : Finset (Finset (Fin 6)) :=
  {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 5}}

/-- **Section 2.1 (`main.tex` lines 62–73)**: the regular 6-cycle `0 → 1 → 2 → 3 → 4 → 5 → 0`
as an admissible `1`-complex on `Fin 6`. -/
noncomputable def hexagonComplex : AdmissibleComplex (Fin 6) 1 where
  one_le_dim := by decide
  complex :=
    { faces := { s : Finset (Fin 6) | s.Nonempty ∧ ∃ f ∈ hexFacetSet, s ⊆ f }
      isRelLowerSet_faces := by
        rintro s ⟨hσ, f, hf, hsf⟩
        exact ⟨hσ, fun t hts ht ↦ ⟨ht, f, hf, hts.trans hsf⟩⟩
      singleton_mem := by
        intro v
        fin_cases v
        · exact ⟨Finset.singleton_nonempty _, {0, 1}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 1}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {1, 2}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {2, 3}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {3, 4}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {4, 5}, by decide, by decide⟩ }
  isPure := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    rintro s ⟨_, f, hf, hsf⟩
    refine ⟨f, ⟨?_, f, hf, Subset.rfl⟩, hsf, ?_⟩
    · fin_cases hf <;> decide
    · fin_cases hf <;> decide
  chain :=
    single (mkCell1 (by decide : (0 : Fin 6) < 1)) 1 +
      single (mkCell1 (by decide : (1 : Fin 6) < 2)) 1 +
      single (mkCell1 (by decide : (2 : Fin 6) < 3)) 1 +
      single (mkCell1 (by decide : (3 : Fin 6) < 4)) 1 +
      single (mkCell1 (by decide : (4 : Fin 6) < 5)) 1 +
      single (mkCell1 (by decide : (0 : Fin 6) < 5)) (-1)
  coeff_facet := by
    intro c hc
    obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkCell1 c
    have hmem : ({a, b} : Finset (Fin 6)) ∈ hexFacetSet := by
      rcases hc with ⟨_, f, hf, hsf⟩
      have hcf : f.card = 2 := by fin_cases hf <;> decide
      have hseq : ({a, b} : Finset (Fin 6)) = f :=
        Finset.eq_of_subset_of_card_le hsf (by rw [hcf, Finset.card_pair hab.ne])
      exact hseq ▸ hf
    clear hc
    simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell1_eq_iff]
    fin_cases a <;> revert b hab hmem <;> decide
  coeff_outside := by
    intro c hc
    obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkCell1 c
    have hnot : ({a, b} : Finset (Fin 6)) ∉ hexFacetSet := fun hm ↦
      hc ⟨Finset.insert_nonempty _ _, {a, b}, hm, Subset.rfl⟩
    clear hc
    simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell1_eq_iff]
    fin_cases a <;> revert b hab hnot <;> decide
  boundaryless := by
    rw [isBoundaryless_succ_iff]
    have hneg : ∀ x : SimplexCell (Fin 6) 0, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [map_add, simplexBoundary_mkCell1_single, hneg]
    abel

/-- Standard 4-triangle fan decomposition of the 6-cycle from vertex `0` (`main.tex:62`). -/
noncomputable def hexagonDecomp4 : VertexChain (Fin 6) ℤ 2 :=
  single (mkCell2 (by decide : (0 : Fin 6) < 1) (by decide : (1 : Fin 6) < 2)) 1 +
    single (mkCell2 (by decide : (0 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3)) 1 +
    single (mkCell2 (by decide : (0 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)) 1 +
    single (mkCell2 (by decide : (0 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5)) 1

theorem hexagonDecomp4_isDecomp : IsDecomp ℤ hexagonComplex.chain hexagonDecomp4 := by
  rw [isDecomp_def]
  dsimp [hexagonComplex, hexagonDecomp4]
  have hneg : ∀ x : SimplexCell (Fin 6) 1, single x (-1 : ℤ) = -single x 1 :=
    fun x ↦ Finsupp.single_neg x (1 : ℤ)
  simp only [map_add, simplexBoundary_mkCell2_single, hneg]
  abel

theorem hexagonDecomp4_l1Norm : l1Norm hexagonDecomp4 = 4 := by
  dsimp [hexagonDecomp4]
  rw [l1Norm_add_single_of_apply_zero _ _
      (by simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell2_eq_iff]; decide),
    l1Norm_add_single_of_apply_zero _ _
      (by simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell2_eq_iff]; decide),
    l1Norm_add_single_of_apply_zero _ _
      (by simp only [Finsupp.single_apply, mkCell2_eq_iff]; decide),
    l1Norm_single]
  norm_num

/-- Integer numerator of the scaled dual flux on `Fin 6` (`hexagonFlux = hexFluxInt / 3`). -/
def hexFluxInt (s : Finset (Fin 6)) : ℤ :=
  if s = {0, 1} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {3, 4} ∨ s = {4, 5} then 2
  else if s = {0, 5} then -2
  else if s = {0, 2} ∨ s = {1, 3} ∨ s = {2, 4} ∨ s = {3, 5} then 1
  else if s = {0, 4} ∨ s = {1, 5} then -1
  else 0

/-- Dual flux function from `tikz_hexagon.tex` (scaled by `2/3` so outward flux is `≤ 1` on every
triangle): weight `2/3` outward across the 6 outer edges, `1/3` outward across the 6 short
chords, and `0` across the 3 long diagonals. -/
def hexagonFlux (T : OrientedSimplex (Fin 6) 1) : ℚ :=
  ((if T.2 then hexFluxInt T.1.1 else -hexFluxInt T.1.1 : ℤ) : ℚ) / 3

theorem hexagonFlux_isValidFlux : IsValidFlux hexagonFlux := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, b⟩
    cases b <;> simp [OrientedSimplex.rev_def, hexagonFlux] <;> ring
  · rintro ⟨c, sgn⟩
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := exists_eq_mkCell2 c
    rw [outwardFlux_mkCell2]
    simp only [hexagonFlux, mkCell1_val, ↓reduceIte]
    rcases sgn with _ | _
    · have hz : -(hexFluxInt {b, d} - hexFluxInt {a, d} + hexFluxInt {a, b}) ≤ 3 := by
        fin_cases a <;> revert b d hab hbd <;> decide
      have hQ := (Int.cast_le (R := ℚ)).mpr hz
      push_cast at hQ
      change (-1 : ℚ) * _ ≤ 1
      linarith
    · have hz : hexFluxInt {b, d} - hexFluxInt {a, d} + hexFluxInt {a, b} ≤ 3 := by
        fin_cases a <;> revert b d hab hbd <;> decide
      have hQ := (Int.cast_le (R := ℚ)).mpr hz
      push_cast at hQ
      change (1 : ℚ) * _ ≤ 1
      linarith

theorem hexagonFlux_pairing :
    fluxPairing hexagonFlux (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonComplex.chain) = 4 := by
  dsimp [hexagonComplex]
  simp only [mapChain_add_ex, mapChain_single, map_one, map_neg, fluxPairing_add,
    fluxPairing_single, hexagonFlux, mkCell1_val, ↓reduceIte]
  have hint : hexFluxInt {0, 1} + hexFluxInt {1, 2} + hexFluxInt {2, 3} +
      hexFluxInt {3, 4} + hexFluxInt {4, 5} - hexFluxInt {0, 5} = 12 := by decide
  have hQ := congrArg (Int.cast : ℤ → ℚ) hint
  push_cast at hQ
  linarith

/-- **Section 2.1 (`main.tex` line 72)**: `V_ℚ(C_6) = 4`. -/
theorem hexagon_volQ_eq_four :
    volQ (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonComplex.chain) = 4 := by
  obtain ⟨α, hopt, _⟩ := hexagonComplex.exists_isOptimalQDecomp
  have hlb : 4 ≤ volQ (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonComplex.chain) := by
    rw [← hexagonFlux_pairing]
    exact flux_lb_lemma_rat ⟨α, hopt.1⟩ hexagonFlux_isValidFlux
  have hub : volQ (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonComplex.chain) ≤ 4 := by
    have hq : IsDecomp ℚ (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonComplex.chain)
        (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonDecomp4) := by
      rw [isDecomp_iff, ← mapChain_simplexBoundary, hexagonDecomp4_isDecomp]
    calc volQ (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonComplex.chain)
        ≤ l1Norm (mapChain (Fin 6) (Int.castRingHom ℚ) hexagonDecomp4) :=
          volQ_le_of_isOptimal_exists ⟨α, hopt⟩ hq
      _ = (l1Norm (R := ℤ) hexagonDecomp4 : ℚ) := l1Norm_mapChain_int_rat_ex _
      _ = 4 := by rw [hexagonDecomp4_l1Norm]; norm_num
  exact le_antisymm hub hlb

/-- **Section 2.1 (`main.tex` line 72)**: `V_ℤ(C_6) = 4`. -/
theorem hexagon_volZ_eq_four : volZ hexagonComplex.chain = 4 := by
  have hub : volZ hexagonComplex.chain ≤ 4 := by
    have hle := volZ_le_of_isDecomp hexagonDecomp4_isDecomp
    rw [hexagonDecomp4_l1Norm] at hle
    exact_mod_cast hle
  have hlb : (4 : ℚ) ≤ (volZ hexagonComplex.chain : ℚ) := by
    rw [← hexagon_volQ_eq_four]
    exact hexagonComplex.volQ_le_volZ
  have hlb_nat : 4 ≤ volZ hexagonComplex.chain := by exact_mod_cast hlb
  omega

end HexagonExample

section BipyramidExample

/-- Facet set of the triangular bipyramid on `Fin 5` (`A=0, B=1, C=2, D=3, E=4`). -/
def bipFacetSet : Finset (Finset (Fin 5)) :=
  {{0, 1, 3}, {0, 3, 4}, {0, 1, 4}, {1, 2, 3}, {2, 3, 4}, {1, 2, 4}}

/-- **Section 2.2 & Section 4 (`main.tex` lines 74–85, 96–104)**: the triangular bipyramid on
vertices `A = 0, B = 1, C = 2, D = 3, E = 4` with oriented facets `ABD, ADE, AEB, BCD, CED, CBE`. -/
noncomputable def bipyramidComplex : AdmissibleComplex (Fin 5) 2 where
  one_le_dim := by decide
  complex :=
    { faces := { s : Finset (Fin 5) | s.Nonempty ∧ ∃ f ∈ bipFacetSet, s ⊆ f }
      isRelLowerSet_faces := by
        rintro s ⟨hσ, f, hf, hsf⟩
        exact ⟨hσ, fun t hts ht ↦ ⟨ht, f, hf, hts.trans hsf⟩⟩
      singleton_mem := by
        intro v
        fin_cases v
        · exact ⟨Finset.singleton_nonempty _, {0, 1, 3}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 1, 3}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {1, 2, 3}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 1, 3}, by decide, by decide⟩
        · exact ⟨Finset.singleton_nonempty _, {0, 3, 4}, by decide, by decide⟩ }
  isPure := by
    rw [PreAbstractSimplicialComplex.isPure_iff]
    rintro s ⟨_, f, hf, hsf⟩
    refine ⟨f, ⟨?_, f, hf, Subset.rfl⟩, hsf, ?_⟩
    · fin_cases hf <;> decide
    · fin_cases hf <;> decide
  chain :=
    single (mkCell2 (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 3)) 1 +
      single (mkCell2 (by decide : (0 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4)) 1 +
      single (mkCell2 (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 4)) (-1) +
      single (mkCell2 (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)) 1 +
      single (mkCell2 (by decide : (2 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4)) (-1) +
      single (mkCell2 (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 4)) (-1)
  coeff_facet := by
    intro c hc
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := exists_eq_mkCell2 c
    have hmem : ({a, b, d} : Finset (Fin 5)) ∈ bipFacetSet := by
      rcases hc with ⟨_, f, hf, hsf⟩
      have hcf : f.card = 3 := by fin_cases hf <;> decide
      have hseq : ({a, b, d} : Finset (Fin 5)) = f :=
        Finset.eq_of_subset_of_card_le hsf (by rw [hcf]; exact (mkCell2 hab hbd).2.ge)
      exact hseq ▸ hf
    clear hc
    simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell2_eq_iff]
    fin_cases a <;> fin_cases b <;> revert d hab hbd hmem <;> decide
  coeff_outside := by
    intro c hc
    obtain ⟨a, b, d, hab, hbd, rfl⟩ := exists_eq_mkCell2 c
    have hnot : ({a, b, d} : Finset (Fin 5)) ∉ bipFacetSet := fun hm ↦
      hc ⟨Finset.insert_nonempty _ _, {a, b, d}, hm, Subset.rfl⟩
    clear hc
    simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell2_eq_iff]
    fin_cases a <;> fin_cases b <;> revert d hab hbd hnot <;> decide
  boundaryless := by
    rw [isBoundaryless_succ_iff]
    have hneg : ∀ x : SimplexCell (Fin 5) 1, single x (-1 : ℤ) = -single x 1 :=
      fun x ↦ Finsupp.single_neg x (1 : ℤ)
    simp only [map_add, simplexBoundary_mkCell2_single, hneg]
    abel

/-- Two-tetrahedron decomposition `DEBA + DBEC` of the triangular bipyramid (`main.tex:74, 106`). -/
noncomputable def bipyramidDecomp2 : VertexChain (Fin 5) ℤ 3 :=
  single (mkCell3 (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < 4)) (-1) +
    single (mkCell3 (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < 4)) (-1)

/-- Three-tetrahedron meridianal wedge decomposition `DBAC + EDAC + BEAC` of the triangular
bipyramid (`main.tex:74, 106`). -/
noncomputable def bipyramidDecomp3 : VertexChain (Fin 5) ℤ 3 :=
  single (mkCell3 (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 2)
      (by decide : (2 : Fin 5) < 3)) 1 +
    single (mkCell3 (by decide : (0 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < 4)) (-1) +
    single (mkCell3 (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 2)
      (by decide : (2 : Fin 5) < 4)) (-1)

theorem bipyramidDecomp2_isDecomp : IsDecomp ℤ bipyramidComplex.chain bipyramidDecomp2 := by
  rw [isDecomp_def]
  dsimp [bipyramidComplex, bipyramidDecomp2]
  have hneg : ∀ x : SimplexCell (Fin 5) 2, single x (-1 : ℤ) = -single x 1 :=
    fun x ↦ Finsupp.single_neg x (1 : ℤ)
  simp only [map_add, simplexBoundary_mkCell3_single, hneg]
  abel

theorem bipyramidDecomp3_isDecomp : IsDecomp ℤ bipyramidComplex.chain bipyramidDecomp3 := by
  rw [isDecomp_def]
  dsimp [bipyramidComplex, bipyramidDecomp3]
  have hneg : ∀ x : SimplexCell (Fin 5) 2, single x (-1 : ℤ) = -single x 1 :=
    fun x ↦ Finsupp.single_neg x (1 : ℤ)
  simp only [map_add, simplexBoundary_mkCell3_single, hneg]
  abel

theorem bipyramidDecomp2_l1Norm : l1Norm bipyramidDecomp2 = 2 := by
  dsimp [bipyramidDecomp2]
  rw [l1Norm_add_single_of_apply_zero _ _
      (by simp only [Finsupp.single_apply, mkCell3_eq_iff]; decide),
    l1Norm_single]
  norm_num

theorem bipyramidDecomp3_l1Norm : l1Norm bipyramidDecomp3 = 3 := by
  dsimp [bipyramidDecomp3]
  rw [l1Norm_add_single_of_apply_zero _ _
      (by simp only [Finsupp.add_apply, Finsupp.single_apply, mkCell3_eq_iff]; decide),
    l1Norm_add_single_of_apply_zero _ _
      (by simp only [Finsupp.single_apply, mkCell3_eq_iff]; decide),
    l1Norm_single]
  norm_num

/-- Integer dual flux on `Fin 5` for the triangular bipyramid. -/
def bipFluxInt (s : Finset (Fin 5)) : ℤ :=
  if s = {0, 1, 4} ∨ s = {2, 3, 4} then -1 else 0

/-- Dual flux function from `tikz_bipyramid_flux.tex` (`main.tex:84`): flux `+1` outward across
`AEB` and `CED`, and `0` across all 8 other triangles. -/
def bipyramidFlux (T : OrientedSimplex (Fin 5) 2) : ℚ :=
  ((if T.2 then bipFluxInt T.1.1 else -bipFluxInt T.1.1 : ℤ) : ℚ)

theorem bipyramidFlux_isValidFlux : IsValidFlux bipyramidFlux := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, b⟩
    cases b <;> simp [OrientedSimplex.rev_def, bipyramidFlux]
  · rintro ⟨c, sgn⟩
    obtain ⟨a, b, d, e, hab, hbd, hde, rfl⟩ := exists_eq_mkCell3 c
    rw [outwardFlux_mkCell3]
    simp only [bipyramidFlux, mkCell2_val, ↓reduceIte]
    rcases sgn with _ | _
    · have hz : -(bipFluxInt {b, d, e} - bipFluxInt {a, d, e} +
          bipFluxInt {a, b, e} - bipFluxInt {a, b, d}) ≤ 1 := by
        fin_cases a <;> fin_cases b <;> revert d e hab hbd hde <;> decide
      have hQ := (Int.cast_le (R := ℚ)).mpr hz
      push_cast at hQ
      change (-1 : ℚ) * _ ≤ 1
      linarith
    · have hz : bipFluxInt {b, d, e} - bipFluxInt {a, d, e} +
          bipFluxInt {a, b, e} - bipFluxInt {a, b, d} ≤ 1 := by
        fin_cases a <;> fin_cases b <;> revert d e hab hbd hde <;> decide
      have hQ := (Int.cast_le (R := ℚ)).mpr hz
      push_cast at hQ
      change (1 : ℚ) * _ ≤ 1
      linarith

theorem bipyramidFlux_pairing :
    fluxPairing bipyramidFlux
      (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain) = 2 := by
  dsimp [bipyramidComplex]
  simp only [mapChain_add_ex, mapChain_single, map_one, map_neg, fluxPairing_add,
    fluxPairing_single, bipyramidFlux, mkCell2_val, ↓reduceIte]
  have hint : bipFluxInt {0, 1, 3} + bipFluxInt {0, 3, 4} - bipFluxInt {0, 1, 4} +
      bipFluxInt {1, 2, 3} - bipFluxInt {2, 3, 4} - bipFluxInt {1, 2, 4} = 2 := by decide
  have hQ := congrArg (Int.cast : ℤ → ℚ) hint
  push_cast at hQ
  linarith

/-- Dual nonnegative LP vector `y_S = max(ϕ(S), 0)` associated with an antisymmetric flux `ϕ`. -/
def dualOfFlux {V : Type*} {d : ℕ} (ϕ : OrientedSimplex V d → ℚ)
    (S : OrientedSimplex V d) : ℚ :=
  max (ϕ S) 0

/-- **Section 4 (`main.tex` lines 105–157)**: primal LP feasibility of the 2-tetrahedron
decomposition `DEBA + DBEC` in the explicit tableau `lpMatrix (Fin 5) ℚ 2`. -/
theorem bipyramid_primal_lp_feasible :
    LinearProgramming.IsPrimalFeasible (lpMatrix (Fin 5) ℚ 2)
      (lpRhs (Fin 5) ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain))
      (primalOfChain (Fin 5) ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidDecomp2)) := by
  apply primalOfChain_isPrimalFeasible
  rw [isDecomp_iff, ← mapChain_simplexBoundary, bipyramidDecomp2_isDecomp]

/-- **Section 4 (`main.tex` lines 159–177)**: dual LP feasibility of `dualOfFlux bipyramidFlux`
in the transposed dual tableau. -/
theorem bipyramid_dual_lp_feasible :
    LinearProgramming.IsDualFeasible (lpMatrix (Fin 5) ℚ 2) (lpCost (Fin 5) ℚ 2)
      (dualOfFlux bipyramidFlux) := by
  intro T
  have hle := bipyramidFlux_isValidFlux.2 T
  rw [outwardFlux_def, fluxPairing_def,
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ zero_mul _)] at hle
  simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, lpCost_apply]
  have hsum :
      ∑ S : OrientedSimplex (Fin 5) 2,
        dualOfFlux bipyramidFlux S * (lpMatrix (Fin 5) ℚ 2 S T) =
      ∑ c : SimplexCell (Fin 5) 2,
        (simplexBoundary (Fin 5) ℚ 2 (T.toChain ℚ)) c * bipyramidFlux (c, true) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hprimal_T : primalOfChain (Fin 5) ℚ (T.toChain ℚ) =
        fun T' : OrientedSimplex (Fin 5) 3 ↦ if T' = T then (1 : ℚ) else 0 := by
      ext ⟨c', b'⟩
      rcases T with ⟨c₀, b₀⟩
      rw [primalOfChain_def]
      cases b₀ <;> cases b' <;>
        simp only [OrientedSimplex.toChain_true, OrientedSimplex.toChain_false, Finsupp.neg_apply,
          Finsupp.single_apply, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, and_false,
          eq_comm]
      all_goals (split_ifs <;> norm_num)
    have hrow_t : lpMatrix (Fin 5) ℚ 2 (c, true) T =
        (simplexBoundary (Fin 5) ℚ 2 (T.toChain ℚ)) c := by
      have h1 := lpMatrix_mulVec_apply (V := Fin 5) ℚ
        (primalOfChain (Fin 5) ℚ (T.toChain ℚ)) (c, true)
      rw [chainOfPrimal_primalOfChain, hprimal_T] at h1
      simpa [Matrix.mulVec, dotProduct] using h1
    have hrow_f : lpMatrix (Fin 5) ℚ 2 (c, false) T =
        -(simplexBoundary (Fin 5) ℚ 2 (T.toChain ℚ)) c := by
      have h1 := lpMatrix_mulVec_apply (V := Fin 5) ℚ
        (primalOfChain (Fin 5) ℚ (T.toChain ℚ)) (c, false)
      rw [chainOfPrimal_primalOfChain, hprimal_T] at h1
      simpa [Matrix.mulVec, dotProduct] using h1
    simp only [Fintype.sum_bool, hrow_t, hrow_f, dualOfFlux]
    have hanti : bipyramidFlux (c, false) = -bipyramidFlux (c, true) :=
      bipyramidFlux_isValidFlux.1 (c, true)
    rw [hanti]
    rcases le_total 0 (bipyramidFlux (c, true)) with hpos | hneg
    · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos)]; ring
    · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg)]; ring
  rwa [hsum]

private lemma bipyramid_dual_obj_eq_two :
    lpRhs (Fin 5) ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain) ⬝ᵥ
      dualOfFlux bipyramidFlux = 2 := by
  rw [← bipyramidFlux_pairing, fluxPairing_def,
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ zero_mul _),
    lpRhs_def, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Fintype.sum_bool, OrientedSimplex.sign_true, OrientedSimplex.sign_false,
    dualOfFlux, one_mul, neg_mul]
  have hanti : bipyramidFlux (c, false) = -bipyramidFlux (c, true) :=
    bipyramidFlux_isValidFlux.1 (c, true)
  rw [hanti]
  rcases le_total 0 (bipyramidFlux (c, true)) with hpos | hneg
  · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos)]; ring
  · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg)]; ring

private lemma bipyramid_primal_obj_eq_two :
    lpCost (Fin 5) ℚ 2 ⬝ᵥ
      primalOfChain (Fin 5) ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidDecomp2) = 2 := by
  rw [lpCost_dotProduct_primalOfChain, l1Norm_mapChain_int_rat_ex, bipyramidDecomp2_l1Norm]
  norm_num

/-- **Section 4 (`main.tex` line 157)**: primal LP optimality of `DEBA + DBEC` in the bipyramid
linear program. -/
theorem bipyramid_primal_lp_optimal :
    LinearProgramming.IsPrimalOptimal (lpMatrix (Fin 5) ℚ 2)
      (lpRhs (Fin 5) ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain))
      (lpCost (Fin 5) ℚ 2)
      (primalOfChain (Fin 5) ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidDecomp2)) := by
  refine ⟨bipyramid_primal_lp_feasible, fun x' hx' ↦ ?_⟩
  rw [bipyramid_primal_obj_eq_two, ← bipyramid_dual_obj_eq_two]
  exact LinearProgramming.weak_duality hx' bipyramid_dual_lp_feasible

/-- **Section 4 (`main.tex` line 177)**: dual LP optimality of `dualOfFlux bipyramidFlux` in the
bipyramid dual linear program. -/
theorem bipyramid_dual_lp_optimal :
    LinearProgramming.IsDualOptimal (lpMatrix (Fin 5) ℚ 2)
      (lpRhs (Fin 5) ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain))
      (lpCost (Fin 5) ℚ 2)
      (dualOfFlux bipyramidFlux) := by
  refine ⟨bipyramid_dual_lp_feasible, fun y' hy' ↦ ?_⟩
  rw [bipyramid_dual_obj_eq_two, ← bipyramid_primal_obj_eq_two]
  exact LinearProgramming.weak_duality bipyramid_primal_lp_feasible hy'

/-- **Section 2.2 & Section 4 (`main.tex` lines 84, 157, 177)**: `V_ℚ(bipyramid) = 2`. -/
theorem bipyramid_volQ_eq_two :
    volQ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain) = 2 := by
  obtain ⟨α, hopt, _⟩ := bipyramidComplex.exists_isOptimalQDecomp
  have hlb : 2 ≤ volQ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain) := by
    rw [← bipyramidFlux_pairing]
    exact flux_lb_lemma_rat ⟨α, hopt.1⟩ bipyramidFlux_isValidFlux
  have hub : volQ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain) ≤ 2 := by
    have hq : IsDecomp ℚ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain)
        (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidDecomp2) := by
      rw [isDecomp_iff, ← mapChain_simplexBoundary, bipyramidDecomp2_isDecomp]
    calc volQ (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidComplex.chain)
        ≤ l1Norm (mapChain (Fin 5) (Int.castRingHom ℚ) bipyramidDecomp2) :=
          volQ_le_of_isOptimal_exists ⟨α, hopt⟩ hq
      _ = (l1Norm (R := ℤ) bipyramidDecomp2 : ℚ) := l1Norm_mapChain_int_rat_ex _
      _ = 2 := by rw [bipyramidDecomp2_l1Norm]; norm_num
  exact le_antisymm hub hlb

/-- **Section 2.2 & Section 4 (`main.tex` lines 84, 157, 177)**: `V_ℤ(bipyramid) = 2`. -/
theorem bipyramid_volZ_eq_two : volZ bipyramidComplex.chain = 2 := by
  have hub : volZ bipyramidComplex.chain ≤ 2 := by
    have hle := volZ_le_of_isDecomp bipyramidDecomp2_isDecomp
    rw [bipyramidDecomp2_l1Norm] at hle
    exact_mod_cast hle
  have hlb : (2 : ℚ) ≤ (volZ bipyramidComplex.chain : ℚ) := by
    rw [← bipyramid_volQ_eq_two]
    exact bipyramidComplex.volQ_le_volZ
  have hlb_nat : 2 ≤ volZ bipyramidComplex.chain := by exact_mod_cast hlb
  omega

end BipyramidExample

end Papers.arxiv_2404_01279
