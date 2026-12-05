module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.Defs

/-!
# Worked Mesh-Pattern Examples and the Sharp Length-`8` Discovery Threshold

Formalization under standard Lean axioms of the concrete classical and mesh-pattern examples,
worked basis-learning examples, figure verifications, and the sharp all-`n` length-`8` threshold for
discovering allowed shadings in `\Av((12, {(0,0),(1,1),(2,2)}), (12, {(0,2),(1,1),(2,0)}))`.

## Main declarations

- **Concrete permutations and patterns**: `perm1`, `perm12`, `perm21`, `perm231`, `perm321`,
  `perm1243`, `perm1324`, `perm2341`, `perm3241`, `perm4123`, `perm4312`, `perm4321`, `perm34152`,
  `perm35241`, `perm47318265`, `perm35148627`, `westMesh3241`.
- **Section 1 & 2 worked examples**: `perm47318265_contains_231_avoids_4321`,
  `av231_4312_basis`, `isMeshBasis_av231_4312`, `av231_4312_len_four_missing`,
  `westMesh3241_example`, `subwords_perm1324_le_two_card`, `figMineEx_maxShading`,
  `figForbEx_consequence`.
- **Equation `\eqref{eq:av12}` and sharp length-`8` threshold**: `av12Forb1`, `av12Forb2`,
  `av12Basis`, `avoidsFinsetLe_av12Basis_four`, `av12_allowed_shadings_in_2341`,
  `perm231_avoids_20_and_contains_av12Forb1`, `av12Target`,
  `perm35148627_mem_av12_and_contains_target`, `len_ge_eight_of_mem_av12_of_contains_target`,
  `not_contains_av12Target_of_len_le_seven`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`):
- Section 1 (lines 161–166): `perm47318265_contains_231_avoids_4321`.
- Section 2 (`\label{sec:grim}`, lines 204–318): `av231_4312_basis`, `isMeshBasis_av231_4312`,
  `av231_4312_len_four_missing`, `westMesh3241_example`, `avoidsFinsetLe_av12Basis_four`,
  `av12_allowed_shadings_in_2341`, `perm231_avoids_20_and_contains_av12Forb1`.
- Section 2.1 (`\label{fig:mineEx}`, lines 356–367, 434–446, 494–501):
  `subwords_perm1324_le_two_card`, `figMineEx_maxShading`, `figForbEx_consequence`,
  `perm35148627_mem_av12_and_contains_target`, `len_ge_eight_of_mem_av12_of_contains_target`,
  `not_contains_av12Target_of_len_le_seven`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17778

/-! ### 1. Concrete Permutations and Length Lemmas -/

/-- The finite permutation `1`. -/
def perm1 : FinPerm := ofOneLine [1] (by decide) (by decide)
/-- The finite permutation `12`. -/
def perm12 : FinPerm := ofOneLine [1, 2] (by decide) (by decide)
/-- The finite permutation `21`. -/
def perm21 : FinPerm := ofOneLine [2, 1] (by decide) (by decide)
/-- The finite permutation `231`. -/
def perm231 : FinPerm := ofOneLine [2, 3, 1] (by decide) (by decide)
/-- The finite permutation `321`. -/
def perm321 : FinPerm := ofOneLine [3, 2, 1] (by decide) (by decide)
/-- The finite permutation `1234`. -/
def perm1234 : FinPerm := ofOneLine [1, 2, 3, 4] (by decide) (by decide)
/-- The finite permutation `1243`. -/
def perm1243 : FinPerm := ofOneLine [1, 2, 4, 3] (by decide) (by decide)
/-- The finite permutation `1324`. -/
def perm1324 : FinPerm := ofOneLine [1, 3, 2, 4] (by decide) (by decide)
/-- The finite permutation `2341`. -/
def perm2341 : FinPerm := ofOneLine [2, 3, 4, 1] (by decide) (by decide)
/-- The finite permutation `3241`. -/
def perm3241 : FinPerm := ofOneLine [3, 2, 4, 1] (by decide) (by decide)
/-- The finite permutation `4123`. -/
def perm4123 : FinPerm := ofOneLine [4, 1, 2, 3] (by decide) (by decide)
/-- The finite permutation `4312`. -/
def perm4312 : FinPerm := ofOneLine [4, 3, 1, 2] (by decide) (by decide)
/-- The finite permutation `4321`. -/
def perm4321 : FinPerm := ofOneLine [4, 3, 2, 1] (by decide) (by decide)
/-- The finite permutation `34152`. -/
def perm34152 : FinPerm := ofOneLine [3, 4, 1, 5, 2] (by decide) (by decide)
/-- The finite permutation `35241`. -/
def perm35241 : FinPerm := ofOneLine [3, 5, 2, 4, 1] (by decide) (by decide)
/-- The finite permutation `47318265`. -/
def perm47318265 : FinPerm := ofOneLine [4, 7, 3, 1, 8, 2, 6, 5] (by decide) (by decide)
/-- The finite permutation `35148627`. -/
def perm35148627 : FinPerm := ofOneLine [3, 5, 1, 4, 8, 6, 2, 7] (by decide) (by decide)

@[simp] theorem len_perm1 : perm1.len = 1 := rfl
@[simp] theorem len_perm12 : perm12.len = 2 := rfl
@[simp] theorem len_perm21 : perm21.len = 2 := rfl
@[simp] theorem len_perm231 : perm231.len = 3 := rfl
@[simp] theorem len_perm321 : perm321.len = 3 := rfl
@[simp] theorem len_perm1234 : perm1234.len = 4 := rfl
@[simp] theorem len_perm1243 : perm1243.len = 4 := rfl
@[simp] theorem len_perm1324 : perm1324.len = 4 := rfl
@[simp] theorem len_perm2341 : perm2341.len = 4 := rfl
@[simp] theorem len_perm3241 : perm3241.len = 4 := rfl
@[simp] theorem len_perm4123 : perm4123.len = 4 := rfl
@[simp] theorem len_perm4312 : perm4312.len = 4 := rfl
@[simp] theorem len_perm4321 : perm4321.len = 4 := rfl
@[simp] theorem len_perm34152 : perm34152.len = 5 := rfl
@[simp] theorem len_perm35241 : perm35241.len = 5 := rfl
@[simp] theorem len_perm47318265 : perm47318265.len = 8 := rfl
@[simp] theorem len_perm35148627 : perm35148627.len = 8 := rfl

/-! ### 2. Worked Examples from Sections 1, 2, and 2.1 -/

/-- `47318265` contains the classical pattern `231` and avoids `4321`. -/
theorem perm47318265_contains_231_avoids_4321 :
    ContainsClassical perm47318265 perm231 ∧ AvoidsClassical perm47318265 perm4321 := by decide

/-- Classical mesh basis `{231, 4312}` from the Section 2 classical pattern-learning example. -/
def av231_4312_basis : Finset MeshPattern := {classicalMesh perm231, classicalMesh perm4312}

/-- In `\Av(231, 4312)` up to length `4`, there are `21` nonempty permutations (`22` including
`epsilon`), `231` is the unique missing permutation of length at most `3`, and `4312` is the unique
missing permutation of length `4` that avoids `231`. -/
theorem av231_4312_len_four_missing :
    ((avoidsFinsetLe av231_4312_basis 4).filter (fun π ↦ 0 < π.len)).card = 21 ∧
      permsLe 3 \ avoidsFinsetLe av231_4312_basis 3 = {perm231} ∧
      (permsOfLen 4 \ avoidsFinsetLe av231_4312_basis 4).card = 11 ∧
      (permsOfLen 4 \ avoidsFinsetLe av231_4312_basis 4).filter
        (fun π ↦ AvoidsClassical π perm231) = {perm4312} := by decide

/-- `{classicalMesh perm231, classicalMesh perm4312}` is an irredundant mesh basis for its
avoidance class. -/
theorem isMeshBasis_av231_4312 :
    IsMeshBasis (av231_4312_basis : Set MeshPattern)
      (avoidsSet (av231_4312_basis : Set MeshPattern)) := by
  refine ⟨rfl, fun P' ⟨hsub, hne⟩ hEq ↦ ?_⟩
  by_cases h1 : classicalMesh perm231 ∈ P'
  · have h2 : classicalMesh perm4312 ∉ P' := fun h2 ↦ hne fun x hx ↦ by
      simp only [av231_4312_basis, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4312_P' : perm4312 ∈ avoidsSet P' := fun mp hmp ↦ by
      have hmem := hsub hmp
      simp only [av231_4312_basis, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · decide
      · exact absurd hmp h2
    have h4312_not : perm4312 ∉ avoidsSet (av231_4312_basis : Set MeshPattern) := fun h ↦
      h (classicalMesh perm4312) (by simp [av231_4312_basis]) (containsMesh_self _)
    exact h4312_not (hEq ▸ h4312_P')
  · have h231_P' : perm231 ∈ avoidsSet P' := fun mp hmp ↦ by
      have hmem := hsub hmp
      simp only [av231_4312_basis, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl
      · exact absurd hmp h1
      · decide
    have h231_not : perm231 ∉ avoidsSet (av231_4312_basis : Set MeshPattern) := fun h ↦
      h (classicalMesh perm231) (by simp [av231_4312_basis]) (containsMesh_self _)
    exact h231_not (hEq ▸ h231_P')

/-- West-`2`-stack-sortable mesh pattern `(3241, {(1, 4)})`. -/
def westMesh3241 : MeshPattern := mkMesh perm3241 [(1, 4)]

/-- `34152` contains `2341`, `3241` contains `westMesh3241`, and `35241` contains `3241` classically
while avoiding `westMesh3241` and `2341`. -/
theorem westMesh3241_example :
    ContainsClassical perm34152 perm2341 ∧ ContainsMesh perm3241 westMesh3241 ∧
      ContainsClassical perm35241 perm3241 ∧ AvoidsClassical perm35241 perm2341 ∧
      AvoidsMesh perm35241 westMesh3241 := by decide

/-- `1324` has `11` subwords of length at most `2` (`{13,12,14,32,34,24,1,3,2,4,ε}`). -/
theorem subwords_perm1324_le_two_card : (subwordIndicesLe 2 perm1324).card = 11 := by decide

/-- The occurrence `24` (0-based indices `2, 3`) inside `1324`. -/
def occ24In1324 : Fin 2 ↪o Fin perm1324.len :=
  OrderEmbedding.ofStrictMono (fun r : Fin 2 ↦ if r.val = 0 then (2 : Fin 4) else (3 : Fin 4))
    fun r₁ r₂ hr ↦ by fin_cases r₁ <;> fin_cases r₂ <;> simp_all

/-- Maximal shading of the occurrence `24` in `1324`: all boxes except
`(0, 0)` and `(0, 1)`. -/
theorem figMineEx_maxShading :
    perm1324.subpermAt occ24In1324 = perm12 ∧
      maxShading perm1324 occ24In1324 =
        (mkMesh perm12 [(0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]).shading :=
  ⟨by decide, by
    ext ⟨a, b⟩
    refine Iff.trans ?_ (mem_shading_mkMesh (p := perm12)
      (boxes := [(0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]) (box := (a, b))).symm
    revert a b; decide⟩

/-- `(12, {(0, 0), (2, 2)})` has `(1243, {(0, 0), (4, 3), (4, 4)})` as a mesh consequence. -/
theorem figForbEx_consequence :
    IsMeshConsequence (mkMesh perm12 [(0, 0), (2, 2)])
      (mkMesh perm1243 [(0, 0), (4, 3), (4, 4)]) := by decide

/-! ### 3. Equation `\eqref{eq:av12}` and the Sharp Length-`8` Threshold -/

/-- Diagonal mesh pattern `(12, {(0, 0), (1, 1), (2, 2)})`. -/
def av12Forb1 : MeshPattern := mkMesh perm12 [(0, 0), (1, 1), (2, 2)]
/-- Anti-diagonal mesh pattern `(12, {(0, 2), (1, 1), (2, 0)})`. -/
def av12Forb2 : MeshPattern := mkMesh perm12 [(0, 2), (1, 1), (2, 0)]
/-- Two-element mesh basis `{av12Forb1, av12Forb2}`. -/
def av12Basis : Finset MeshPattern := {av12Forb1, av12Forb2}

/-- Permutations of length at most `4` avoiding `av12Basis`. -/
theorem avoidsFinsetLe_av12Basis_four :
    avoidsFinsetLe av12Basis 4 =
      {epsilon, perm1, perm21, perm321, perm2341, perm4123, perm4321} := by decide
/-- Nonempty permutations of length at most `4` avoiding `av12Basis` (`\eqref{eq:difficult2}`). -/
theorem avoidsFinsetLe_av12Basis_four_nonempty :
    (avoidsFinsetLe av12Basis 4).filter (fun π ↦ 0 < π.len) =
      {perm1, perm21, perm321, perm2341, perm4123, perm4321} := by decide

/-- The three maximal shadings of `12` arising from occurrences in `2341`
(`\eqref{eq:length2allowed}`). -/
theorem av12_allowed_shadings_in_2341 :
    ((orderEmbeddings 2 perm2341.len).filter (fun e ↦ perm2341.subpermAt e = perm12)).image
      (maxShading perm2341) =
      {((mkMesh perm12 [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)]).shading :
          Finset (Fin 3 × Fin 3)),
       ((mkMesh perm12 [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 1), (2, 2)]).shading :
          Finset (Fin 3 × Fin 3)),
       ((mkMesh perm12 [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)]).shading :
          Finset (Fin 3 × Fin 3))} := by decide

/-- In Section 2 (lines 304–309), guessing `(12, {(2, 0)})` alone fails to exclude `231`, whereas
adding `av12Forb1 = (12, {(0, 0), (1, 1), (2, 2)})` excludes `231` while avoiding every input
permutation up to `2341`. -/
theorem perm231_avoids_20_and_contains_av12Forb1 :
    AvoidsMesh perm231 (mkMesh perm12 [(2, 0)]) ∧ ContainsMesh perm231 av12Forb1 ∧
      ∀ π ∈ ({epsilon, perm1, perm21, perm321, perm2341} : Finset FinPerm),
        AvoidsMesh π av12Forb1 := by decide

/-- Target mesh pattern `(12, {(0, 0), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)})`. -/
def av12Target : MeshPattern := mkMesh perm12 [(0, 0), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)]

/-- Explicit length-`8` witness: `35148627 ∈ avoidsSet av12Basis` and contains `av12Target`. -/
theorem perm35148627_mem_av12_and_contains_target :
    perm35148627 ∈ avoidsSet (av12Basis : Set MeshPattern) ∧
      ContainsMesh perm35148627 av12Target := by
  have h1 : AvoidsMesh perm35148627 av12Forb1 := by decide
  have h2 : AvoidsMesh perm35148627 av12Forb2 := by decide
  have ht : ContainsMesh perm35148627 av12Target := by decide
  refine ⟨fun mp hmp ↦ ?_, ht⟩
  simp only [av12Basis, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmp
  rcases hmp with rfl | rfl <;> assumption

private def pairEmb {n : ℕ} {x y : Fin n} (hxy : x < y) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r : Fin 2 ↦ if r.val = 0 then x else y) fun r₁ r₂ hr ↦ by
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all

private lemma subpermAt_pairEmb {π : FinPerm} {x y : Fin π.len} (hxy : x < y)
    (hv : π.perm x < π.perm y) : π.subpermAt (pairEmb hxy) = perm12 := by
  symm; refine flattenTuple_eq_of_isOrderIsomorphic
    (π.perm.injective.comp (pairEmb hxy).injective) rfl fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ hv, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (not_lt_of_gt hv)⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

private lemma card_fin2_filter (P : Fin 2 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.filter_insert, Finset.filter_singleton]; split_ifs <;> simp

private lemma fst_gridBox_pairEmb {π : FinPerm} {x y z : Fin π.len} (hxy : x < y) :
    (gridBox π (pairEmb hxy) z).1.val = (if x < z then 1 else 0) + (if y < z then 1 else 0) := by
  rw [gridBox_fst_val]
  simpa [pairEmb] using card_fin2_filter (fun r : Fin 2 ↦ pairEmb hxy r < z)

private lemma snd_gridBox_pairEmb {π : FinPerm} {x y z : Fin π.len} (hxy : x < y) :
    (gridBox π (pairEmb hxy) z).2.val =
      (if π.perm x < π.perm z then 1 else 0) + (if π.perm y < π.perm z then 1 else 0) := by
  rw [gridBox_snd_val]
  simpa [pairEmb] using card_fin2_filter (fun r : Fin 2 ↦ π.perm (pairEmb hxy r) < π.perm z)

private lemma avoids_mkMesh_perm12_elim {π : FinPerm} {boxes : List (ℕ × ℕ)}
    (hav : AvoidsMesh π (mkMesh perm12 boxes)) {x y : Fin π.len} (hxy : x < y)
    (hv : π.perm x < π.perm y) :
    ∃ z : Fin π.len, z ≠ x ∧ z ≠ y ∧
      ((if x < z then 1 else 0) + (if y < z then 1 else 0),
       (if π.perm x < π.perm z then 1 else 0) + (if π.perm y < π.perm z then 1 else 0)) ∈
        boxes := by
  by_contra hno; push Not at hno; apply hav
  refine ⟨pairEmb hxy, subpermAt_pairEmb hxy hv, fun z hz hmem ↦ ?_⟩
  have hzx : z ≠ x := fun h ↦ hz (0 : Fin 2) (by subst h; rfl)
  have hzy : z ≠ y := fun h ↦ hz (1 : Fin 2) (by subst h; rfl)
  have hmem' : ((gridBox π (k := 2) (pairEmb hxy) z).1.val,
      (gridBox π (k := 2) (pairEmb hxy) z).2.val) ∈ boxes :=
    (mem_shading_mkMesh (p := perm12) (boxes := boxes)).mp hmem
  rw [fst_gridBox_pairEmb hxy, snd_gridBox_pairEmb hxy] at hmem'; exact hno z hzx hzy hmem'

private lemma avoids_av12Forb1_elim {π : FinPerm} (hav : AvoidsMesh π av12Forb1)
    {x y : Fin π.len} (hxy : x < y) (hv : π.perm x < π.perm y) :
    ∃ z : Fin π.len, (z < x ∧ π.perm z < π.perm x) ∨
      (x < z ∧ z < y ∧ π.perm x < π.perm z ∧ π.perm z < π.perm y) ∨
      (y < z ∧ π.perm y < π.perm z) := by
  obtain ⟨z, hzx, hzy, hmem⟩ := avoids_mkMesh_perm12_elim hav hxy hv
  have := Fin.val_ne_of_ne fun h ↦ hzx (π.perm.injective h)
  have := Fin.val_ne_of_ne fun h ↦ hzy (π.perm.injective h)
  have := Fin.val_ne_of_ne hzx; have := Fin.val_ne_of_ne hzy; refine ⟨z, ?_⟩; split_ifs at hmem <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.lt_def] at * <;> omega

private lemma avoids_av12Forb2_elim {π : FinPerm} (hav : AvoidsMesh π av12Forb2)
    {x y : Fin π.len} (hxy : x < y) (hv : π.perm x < π.perm y) :
    ∃ z : Fin π.len, (z < x ∧ π.perm y < π.perm z) ∨
      (x < z ∧ z < y ∧ π.perm x < π.perm z ∧ π.perm z < π.perm y) ∨
      (y < z ∧ π.perm z < π.perm x) := by
  obtain ⟨z, hzx, hzy, hmem⟩ := avoids_mkMesh_perm12_elim hav hxy hv
  have := Fin.val_ne_of_ne fun h ↦ hzx (π.perm.injective h)
  have := Fin.val_ne_of_ne fun h ↦ hzy (π.perm.injective h)
  have := Fin.val_ne_of_ne hzx; have := Fin.val_ne_of_ne hzy; refine ⟨z, ?_⟩; split_ifs at hmem <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.lt_def] at * <;> omega

/-- Every permutation `π ∈ avoidsSet av12Basis` containing `av12Target` has length at least `8`. -/
theorem len_ge_eight_of_mem_av12_of_contains_target {π : FinPerm}
    (hav : π ∈ avoidsSet (av12Basis : Set MeshPattern)) (hc : ContainsMesh π av12Target) :
    8 ≤ π.len := by
  have hav1 : AvoidsMesh π av12Forb1 := hav av12Forb1 (by simp [av12Basis])
  have hav2 : AvoidsMesh π av12Forb2 := hav av12Forb2 (by simp [av12Basis])
  rcases hc with ⟨e, hsub, hocc⟩
  let i0 : Fin 2 := 0; let i1 : Fin 2 := 1
  obtain ⟨x, hx_eq⟩ : ∃ x : Fin π.len, x = e i0 := ⟨e i0, rfl⟩
  obtain ⟨y, hy_eq⟩ : ∃ y : Fin π.len, y = e i1 := ⟨e i1, rfl⟩
  have hxy : x < y := hx_eq ▸ hy_eq ▸ e.strictMono (by decide : i0 < i1)
  have hvxy : π.perm x < π.perm y :=
    hx_eq ▸ hy_eq ▸ (isOrderIsomorphic_of_subpermAt_eq e hsub i0 i1).mpr (by decide)
  have he_eq : e = pairEmb hxy :=
    DFunLike.ext _ _ fun r : Fin 2 ↦ by fin_cases r <;> [exact hx_eq.symm; exact hy_eq.symm]
  have hocc' : ∀ z : Fin π.len, z ≠ x → z ≠ y →
      ((if x < z then 1 else 0) + (if y < z then 1 else 0),
       (if π.perm x < π.perm z then 1 else 0) + (if π.perm y < π.perm z then 1 else 0)) ∉
        ([(0, 0), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)] : List (ℕ × ℕ)) :=
    fun z hzx hzy hmem ↦ by
      have hz : ∀ r : Fin 2, e r ≠ z := fun r ↦ by
        fin_cases r <;> [exact (hx_eq ▸ hzx).symm; exact (hy_eq ▸ hzy).symm]
      apply hocc z hz; change gridBox π e z ∈
        (mkMesh perm12 [(0, 0), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)]).shading
      rw [he_eq]; refine (mem_shading_mkMesh (p := perm12)
        (boxes := [(0, 0), (0, 2), (1, 0), (2, 0), (2, 1), (2, 2)])).mpr ?_
      change ((gridBox π (k := 2) (pairEmb hxy) z).1.val,
        (gridBox π (k := 2) (pairEmb hxy) z).2.val) ∈ _
      rwa [fst_gridBox_pairEmb hxy, snd_gridBox_pairEmb hxy]
  have hmin_val : ∀ z : Fin π.len, π.perm x ≤ π.perm z := fun z ↦ by
    by_contra hlt; rw [not_le] at hlt
    have h1 := hocc' z (fun h ↦ lt_irrefl _ (h ▸ hlt))
      (fun h ↦ lt_irrefl _ (hlt.trans (h ▸ hvxy)))
    simp only [not_lt_of_gt hlt, not_lt_of_gt (hlt.trans hvxy), ite_false, add_zero] at h1
    split_ifs at h1 <;> simp at h1
  have hmax_pos : ∀ z : Fin π.len, z ≤ y := fun z ↦ by
    by_contra hlt; rw [not_le] at hlt; have h1 := hocc' z (hxy.trans hlt).ne' hlt.ne'
    simp only [hxy.trans hlt, hlt, ite_true] at h1; split_ifs at h1 <;> simp at h1
  have hleft_val : ∀ z : Fin π.len, z < x → π.perm z < π.perm y := fun z hzx ↦ by
    by_contra hle; rw [not_lt] at hle; have hzy : z ≠ y := (hzx.trans hxy).ne
    have hvlt := lt_of_le_of_ne hle fun hEq ↦ hzy (π.perm.injective hEq.symm)
    have h1 := hocc' z hzx.ne hzy
    simp [not_lt_of_gt hzx, not_lt_of_gt (hzx.trans hxy), hvxy.trans hvlt, hvlt] at h1
  let S₁₁ :=
    Finset.univ.filter (fun z ↦ x < z ∧ z < y ∧ π.perm x < π.perm z ∧ π.perm z < π.perm y)
  have hS₁₁ : S₁₁.Nonempty := by
    obtain ⟨z, ⟨h1, h2⟩ | hz | ⟨h1, _⟩⟩ := avoids_av12Forb2_elim hav2 hxy hvxy
    · exact absurd h2 (not_lt_of_gt (hleft_val z h1))
    · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    · exact absurd h1 (not_lt_of_ge (hmax_pos z))
  obtain ⟨u₁, hu₁_eq⟩ : ∃ u₁ : Fin π.len, u₁ = S₁₁.min' hS₁₁ := ⟨_, rfl⟩
  have hu₁_mem : u₁ ∈ S₁₁ := hu₁_eq ▸ Finset.min'_mem S₁₁ hS₁₁
  have hu₁_le : ∀ z ∈ S₁₁, u₁ ≤ z := fun z hz ↦ hu₁_eq ▸ Finset.min'_le S₁₁ z hz
  rcases (Finset.mem_filter.mp hu₁_mem).2 with ⟨hxu₁, hu₁y, hvxu₁, hvu₁y⟩
  obtain ⟨a, ha_lt_x, hva⟩ : ∃ a : Fin π.len, a < x ∧ π.perm u₁ < π.perm a := by
    obtain ⟨z, ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨_, h2⟩⟩ := avoids_av12Forb2_elim hav2 hxu₁ hvxu₁
    · exact ⟨z, h1, h2⟩
    · exact absurd h2 (not_lt_of_ge (hu₁_le z
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2.trans hu₁y, h3, h4.trans hvu₁y⟩)))
    · exact absurd h2 (not_lt_of_ge (hmin_val z))
  let S₁₂ := Finset.univ.filter (fun z ↦ x < z ∧ z < y ∧ π.perm y < π.perm z)
  have mem_S₁₂_of_gt_y : ∀ z : Fin π.len, π.perm y < π.perm z → z ∈ S₁₂ := fun z hgt ↦ by
    have hxz : x < z := by
      rcases lt_trichotomy z x with h1 | rfl | h1
      · exact absurd hgt (not_lt_of_gt (hleft_val z h1))
      · exact absurd hgt (not_lt_of_gt hvxy)
      · exact h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz,
      lt_of_le_of_ne (hmax_pos z) fun hEq ↦ lt_irrefl _ (hEq ▸ hgt), hgt⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem S₁₁ hS₁₁)).2 with ⟨hxw, hwy, hvxw, hvwy⟩
  have hS₁₂ : S₁₂.Nonempty := by
    obtain ⟨z, ⟨_, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, _⟩⟩ := avoids_av12Forb2_elim hav2 hwy hvwy
    · exact ⟨z, mem_S₁₂_of_gt_y z h2⟩
    · exact absurd h1 (not_lt_of_ge (Finset.le_max' S₁₁ z
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw.trans h1, h2, hvxw.trans h3, h4⟩)))
    · exact absurd h1 (not_lt_of_ge (hmax_pos z))
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁ : Fin π.len, c₁ = S₁₂.min' hS₁₂ := ⟨_, rfl⟩
  have hc₁_le : ∀ z ∈ S₁₂, c₁ ≤ z := fun z hz ↦ hc₁_eq ▸ Finset.min'_le S₁₂ z hz
  rcases (Finset.mem_filter.mp (hc₁_eq ▸ Finset.min'_mem S₁₂ hS₁₂)).2 with ⟨hxc₁, hc₁y, hvc₁⟩
  let L := S₁₁.filter (· < c₁)
  have mem_S₁₁_of_lt_c₁ : ∀ z, x < z → z < c₁ → π.perm x < π.perm z → z ∈ S₁₁ :=
    fun z hxz hzc₁ hvxz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz, hzc₁.trans hc₁y, hvxz, by
      rcases lt_trichotomy (π.perm z) (π.perm y) with hlt | hEq | hgt
      · exact hlt
      · exact absurd (π.perm.injective hEq) (hzc₁.trans hc₁y).ne
      · exact absurd hzc₁ (not_lt_of_ge (hc₁_le z (mem_S₁₂_of_gt_y z hgt)))⟩
  have hu₁L : u₁ ∈ L := by
    obtain ⟨z, ⟨h1, h2⟩ | ⟨h1, h2, h3, _⟩ | ⟨_, h2⟩⟩ :=
      avoids_av12Forb2_elim hav2 hxc₁ (hvxy.trans hvc₁)
    · exact absurd (hleft_val z h1) (not_lt_of_gt (hvc₁.trans h2))
    · exact Finset.mem_filter.mpr
        ⟨hu₁_mem, (hu₁_le z (mem_S₁₁_of_lt_c₁ z h1 h2 h3)).trans_lt h2⟩
    · exact absurd h2 (not_lt_of_ge (hmin_val z))
  obtain ⟨u₂, hu₂L, hu₂_max⟩ := Finset.exists_max_image L π.perm ⟨u₁, hu₁L⟩
  have hu₂S : u₂ ∈ S₁₁ := (Finset.mem_filter.mp hu₂L).1
  have hu₂c₁ : u₂ < c₁ := (Finset.mem_filter.mp hu₂L).2
  rcases (Finset.mem_filter.mp hu₂S).2 with ⟨hxu₂, hu₂y, hvxu₂, hvu₂y⟩
  obtain ⟨v, hc₁v, hvy, hvv⟩ : ∃ v : Fin π.len, c₁ < v ∧ v < y ∧ π.perm v < π.perm u₂ := by
    obtain ⟨z, ⟨h1, h2⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2⟩⟩ :=
      avoids_av12Forb2_elim hav2 hu₂c₁ (hvu₂y.trans hvc₁)
    · exact absurd (h1.trans hu₂c₁) (not_lt_of_ge (hc₁_le z (mem_S₁₂_of_gt_y z (hvc₁.trans h2))))
    · exact absurd h3 (not_lt_of_ge (hu₂_max z (Finset.mem_filter.mpr
        ⟨mem_S₁₁_of_lt_c₁ z (hxu₂.trans h1) h2 (hvxu₂.trans h3), h2⟩)))
    · exact ⟨z, h1, lt_of_le_of_ne (hmax_pos z) fun hEq ↦ lt_irrefl _ (hEq ▸ h2.trans hvu₂y), h2⟩
  obtain ⟨v₂, hc₁v₂, hv₂y, hvv₂, hvv₂y⟩ :
      ∃ v₂ : Fin π.len, c₁ < v₂ ∧ v₂ < y ∧ π.perm u₂ < π.perm v₂ ∧ π.perm v₂ < π.perm y := by
    obtain ⟨z, ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, _⟩⟩ := avoids_av12Forb2_elim hav2 hu₂y hvu₂y
    · exact absurd (h1.trans hu₂c₁) (not_lt_of_ge (hc₁_le z (mem_S₁₂_of_gt_y z h2)))
    · have hc₁z : c₁ < z := by
        rcases lt_trichotomy z c₁ with hlt | rfl | hlt
        · exact absurd h3 (not_lt_of_ge (hu₂_max z (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu₂.trans h1, h2, hvxu₂.trans h3, h4⟩,
              hlt⟩)))
        · exact absurd h4 (not_lt_of_gt hvc₁)
        · exact hlt
      exact ⟨z, hc₁z, h2, h3, h4⟩
    · exact absurd h1 (not_lt_of_ge (hmax_pos z))
  have hvv₂_ne : v.val ≠ v₂.val := Fin.val_ne_of_ne fun hEq ↦ lt_asymm hvv (hEq ▸ hvv₂)
  have hy_lt : y.val < π.len := y.isLt
  by_cases ha_more : ∃ a' : Fin π.len, a' < x ∧ a' ≠ a
  · rcases ha_more with ⟨a', ha'x, ha'ne⟩; have ha'ne' := Fin.val_ne_of_ne ha'ne
    simp only [Fin.lt_def] at ha_lt_x ha'x hxu₂ hu₂c₁ hc₁v hc₁v₂ hvy hv₂y; omega
  · by_cases hc_more : ∃ d ∈ S₁₂, d ≠ c₁
    · rcases hc_more with ⟨d, hdS, hdne⟩; rcases (Finset.mem_filter.mp hdS).2 with ⟨_, hdy, hvd⟩
      have hc₁d : c₁ < d := lt_of_le_of_ne (hc₁_le d hdS) hdne.symm
      have hdv : d.val ≠ v.val := Fin.val_ne_of_ne fun hEq ↦ lt_asymm hvd (hEq ▸ hvv.trans hvu₂y)
      have hdv₂ : d.val ≠ v₂.val := Fin.val_ne_of_ne fun hEq ↦ lt_asymm hvd (hEq ▸ hvv₂y)
      simp only [Fin.lt_def] at ha_lt_x hxu₂ hu₂c₁ hc₁d hc₁v hc₁v₂ hdy hvy hv₂y; omega
    · push Not at ha_more hc_more
      have ha_zero : a.val = 0 := congrArg Fin.val
        (ha_more ⟨0, (Nat.zero_le _).trans_lt x.isLt⟩
          (Nat.lt_of_le_of_lt (Nat.zero_le _) ha_lt_x)).symm
      have hc₁_max_val : ∀ z : Fin π.len, π.perm z ≤ π.perm c₁ := fun z ↦ by
        rcases lt_trichotomy (π.perm z) (π.perm y) with hlt | hEq | hgt
        · exact (hlt.trans hvc₁).le
        · exact (hEq ▸ hvc₁).le
        · rw [hc_more z (mem_S₁₂_of_gt_y z hgt)]
      obtain ⟨b, hab, hbc₁, hvab, _⟩ :
          ∃ b : Fin π.len, a < b ∧ b < c₁ ∧ π.perm a < π.perm b ∧ π.perm b < π.perm c₁ := by
        obtain ⟨z, ⟨h1, _⟩ | hz | ⟨_, h2⟩⟩ := avoids_av12Forb1_elim hav1
          (ha_lt_x.trans hxc₁) ((hleft_val a ha_lt_x).trans hvc₁)
        · exact absurd h1 (by simp [Fin.lt_def, ha_zero])
        · exact ⟨z, hz⟩
        · exact absurd h2 (not_lt_of_ge (hc₁_max_val z))
      have hxb : x < b := by
        rcases lt_trichotomy b x with hlt | rfl | hlt
        · exact absurd (ha_more b hlt) hab.ne'
        · exact absurd hvab (not_lt_of_gt (hvxu₁.trans hva))
        · exact hlt
      have hbL : b ∈ L := Finset.mem_filter.mpr
        ⟨mem_S₁₁_of_lt_c₁ b hxb hbc₁ ((hvxu₁.trans hva).trans hvab), hbc₁⟩
      have hvu₁u₂ : π.perm u₁ < π.perm u₂ := (hva.trans hvab).trans_le (hu₂_max b hbL)
      have hu₁u₂ : u₁ < u₂ := lt_of_le_of_ne (hu₁_le u₂ hu₂S)
        (fun hEq ↦ lt_irrefl _ (hEq ▸ hvu₁u₂))
      simp only [Fin.lt_def] at ha_lt_x hxu₁ hu₁u₂ hu₂c₁ hc₁v hc₁v₂ hvy hv₂y; omega

/-- No permutation of length at most `7` in `avoidsSet av12Basis` contains `av12Target`. -/
theorem not_contains_av12Target_of_len_le_seven {π : FinPerm}
    (hav : π ∈ avoidsSet (av12Basis : Set MeshPattern)) (hlen : π.len ≤ 7) :
    AvoidsMesh π av12Target := fun hc ↦
  not_le_of_gt (Nat.lt_succ_of_le hlen) (len_ge_eight_of_mem_av12_of_contains_target hav hc)

end Papers.arxiv_2411_17778
