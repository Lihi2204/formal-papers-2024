module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Restricted van der Waerden
   Theorem for Nilprogressions", arXiv:2408.13974, https://arxiv.org/abs/2408.13974, DOI:
   https://doi.org/10.37236/13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13974.HigherRankGroups
public import Papers.arxiv_2408_13974.PolyShiftRamsey

import PaperLib.Combinatorics.Ramsey.BergelsonLeibman
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Rank Polynomial Nilprogression Theorem and Step-Three Restricted van der Waerden Theorem

This module completes the arbitrary-rank polynomial Ramsey theory of the $\binom{d}{2}$-pair
polynomial permutation groups `pairPolyShiftSubgroup d k` ($d \ge 2$) and proves the unconditional
step-three, length-three restricted van der Waerden theorem for nilprogressions of every rank
$d \ge 2$ for Sayan Goswami, *"Restricted van der Waerden theorem for nilprogressions"*
(`arXiv:2408.13974`), under standard Lean axioms:

1. **Pairwise translation lattice and ordered generator parameterizations**: We define the additive
   subgroup `pairTransAddSubgroup d k` of polynomial tuples `OrderedPair d → Polynomial ℤ` whose
   coordinatewise translations belong to `pairPolyShiftSubgroup d k`, together with ordered
   generator products (`pairGenProd`), strict-suffix generator products (`pairSuffixGenProd`), and
   their combined parameterization `pairShiftParam`. Because every coordinate `p : OrderedPair d`
   satisfies `p.1.1 < p.1.2`, the strict suffix product after `p.1.1` projects to
   `polyShift (m p.1.2)` while the strict suffix product after `p.1.2` projects to `1`.
2. **Suffix-conjugated steps and cross-term cancellation across all $\binom{d}{2}$ coordinates**:
   Conjugating `pairPolyShiftSubgroupGen d k r ^ n` by `(pairSuffixGenProd d k r m)⁻¹` yields
   `unconjPairStep d k m n r`, whose projection to every ordered pair `p` simultaneously matches
   `shiftedPolyPair k (m p.1.2) n` on `(p.1.1, p.1.2)` and `1` elsewhere. Left-multiplying
   `evalWord (unconjPairStep d k m n) w` by `pairShiftParam d k (q, m)` cancels `m p.1.2` across
   all $\binom{d}{2}$ coordinates simultaneously (`pairShiftParam_mul_evalWord_unconjPairStep`) and
   shifts `(q, m)` by `(pairDeltaTrans d k w n, fun r ↦ (w.count r : ℤ) * n)`.
3. **Arbitrary-rank unrestricted polynomial nilprogression theorem and unconditional
   `RestrictedNilprogressionVdW 3 3 d`**: Expanding `pairDeltaTrans d k w n` into iterated Newton
   forward differences along multiples of $(k + 1)!$ and applying the multidimensional
   Bergelson--Leibman polynomial van der Waerden theorem in additive commutative groups
   (`Combinatorics.exists_mono_poly_addCommGroup`), we prove that for all $d \ge 2$ and $k \ge 1$,
   every finite coloring or partition of `pairPolyShiftSubgroup d k` admits a monochromatic
   non-degenerate nilprogression of step $k + 1$, length $k$, and rank $d$, and at $k = 2$ also one
   of step $3$, length $3$, and rank $d$. Combining this with the universal step-$3$ length-$4$
   obstruction on $V = \top$ establishes `RestrictedNilprogressionVdW 3 3 d` unconditionally for
   every rank $d \ge 2$ (`restrictedNilprogressionVdW_three_three`,
   `exists_exact_class_three_restrictedNilprogressionVdW_three`).

## Main declarations

- `Papers.«arxiv-2408.13974».pairTransAddSubgroup`,
  `Papers.«arxiv-2408.13974».pairGenProd`,
  `Papers.«arxiv-2408.13974».pairSuffixGenProd`,
  `Papers.«arxiv-2408.13974».pairShiftParam`,
  `Papers.«arxiv-2408.13974».coe_pairCoordHom_pairShiftParam`.
- `Papers.«arxiv-2408.13974».unconjPairStep`,
  `Papers.«arxiv-2408.13974».coe_pairCoordHom_unconjPairStep`,
  `Papers.«arxiv-2408.13974».coe_pairCoordHom_evalWord_unconjPairStep`,
  `Papers.«arxiv-2408.13974».pairDeltaTrans`,
  `Papers.«arxiv-2408.13974».pairDeltaTrans_mem`,
  `Papers.«arxiv-2408.13974».pairShiftParam_mul_evalWord_unconjPairStep`.
- `Papers.«arxiv-2408.13974».exists_mono_nondegNilprogression_pairPolyShiftSubgroup_coloring`,
  `Papers.«arxiv-2408.13974».exists_mono_nondegNilprogression_pairPolyShiftSubgroup_partition`,
  `exists_mono_nondegNilprogression_pairPolyShiftSubgroup_two_three_coloring`,
  `exists_mono_nondegNilprogression_pairPolyShiftSubgroup_two_three_partition`.
- `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_three_three`,
  `Papers.«arxiv-2408.13974».exists_exact_class_three_restrictedNilprogressionVdW_three`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_three_three_rank_three`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_three_three_rank_four`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_three_three_rank_five`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.13974`, Sections 1--2):
- Conjecture 1.2 (`\label{c}`, lines 130--132) and Section 1, line 134 (higher-rank restricted van
  der Waerden theorem for nilprogressions):
  `exists_mono_nondegNilprogression_pairPolyShiftSubgroup_partition`,
  `restrictedNilprogressionVdW_three_three`,
  `exists_exact_class_three_restrictedNilprogressionVdW_three`.
- Section 2, lines 142--177 (lifting the rank-$2$ polynomial Ramsey argument to arbitrary rank
  $d \ge 2$, carried out on the $\binom{d}{2}$-pair group `pairPolyShiftSubgroup d k`):
  `pairShiftParam`, `unconjPairStep`, `pairDeltaTrans`,
  `pairShiftParam_mul_evalWord_unconjPairStep`.
-/

public section

namespace Papers.arxiv_2408_13974

/-! ### 1. Pairwise translation lattice and ordered generator products -/

section PairShiftParam

private lemma list_prod_map_eq_one {α M : Type*} [Monoid M] (l : List α) (f : α → M)
    (h1 : ∀ t ∈ l, f t = 1) : (l.map f).prod = 1 := by
  refine List.prod_eq_one fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  exact h1 t ht

private lemma list_prod_map_eq_single {α M : Type*} [Monoid M] {l : List α} (hl : l.Nodup)
    {j : α} (hj : j ∈ l) (f : α → M) (h1 : ∀ t ∈ l, t ≠ j → f t = 1) :
    (l.map f).prod = f j := by
  induction l with
  | nil => cases hj
  | cons a u ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨ha_not_mem, hu_nodup⟩
    rw [List.map_cons, List.prod_cons]
    by_cases haj : a = j
    · subst haj
      have htail : (u.map f).prod = 1 :=
        list_prod_map_eq_one u f fun t ht ↦
          h1 t (List.mem_cons_of_mem a ht) (fun hta ↦ ha_not_mem (hta ▸ ht))
      rw [htail, mul_one]
    · have hj_u : j ∈ u := (List.mem_cons.mp hj).resolve_left (Ne.symm haj)
      rw [h1 a List.mem_cons_self haj, one_mul]
      exact ih hu_nodup hj_u fun t ht htj ↦ h1 t (List.mem_cons_of_mem a ht) htj

private lemma list_prod_map_eq_mul_of_pairwise_lt {d : ℕ} {M : Type*} [Monoid M]
    {l : List (Fin d)} (hl : l.Pairwise (· < ·)) {i₁ i₂ : Fin d} (hi₁ : i₁ ∈ l) (hi₂ : i₂ ∈ l)
    (hlt : i₁ < i₂) (f : Fin d → M) (h1 : ∀ t ∈ l, t ≠ i₁ → t ≠ i₂ → f t = 1) :
    (l.map f).prod = f i₁ * f i₂ := by
  induction l with
  | nil => cases hi₁
  | cons a u ih =>
    rw [List.pairwise_cons] at hl
    rcases hl with ⟨ha_lt, hu_pw⟩
    rw [List.map_cons, List.prod_cons]
    by_cases ha₁ : a = i₁
    · subst ha₁
      have hi₂_u : i₂ ∈ u := (List.mem_cons.mp hi₂).resolve_left hlt.ne'
      have hu_nodup : u.Nodup := hu_pw.imp ne_of_lt
      have htail : (u.map f).prod = f i₂ :=
        list_prod_map_eq_single hu_nodup hi₂_u f fun t ht hti₂ ↦
          h1 t (List.mem_cons_of_mem a ht) (ha_lt t ht).ne' hti₂
      rw [htail]
    · by_cases ha₂ : a = i₂
      · subst ha₂
        have hi₁_u : i₁ ∈ u := (List.mem_cons.mp hi₁).resolve_left (Ne.symm ha₁)
        exact absurd hlt (lt_asymm (ha_lt i₁ hi₁_u))
      · have hi₁_u : i₁ ∈ u := (List.mem_cons.mp hi₁).resolve_left (Ne.symm ha₁)
        have hi₂_u : i₂ ∈ u := (List.mem_cons.mp hi₂).resolve_left (Ne.symm ha₂)
        rw [h1 a List.mem_cons_self ha₁ ha₂, one_mul]
        exact ih hu_pw hi₁_u hi₂_u fun t ht ht₁ ht₂ ↦
          h1 t (List.mem_cons_of_mem a ht) ht₁ ht₂

private lemma pairwise_lt_finRange (d : ℕ) : (List.finRange d).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

private lemma finRange_prod_map_eq_one {d : ℕ} {M : Type*} [Monoid M] (f : Fin d → M)
    (h1 : ∀ t : Fin d, f t = 1) :
    ((List.finRange d).map f).prod = 1 :=
  list_prod_map_eq_one (List.finRange d) f fun t _ ↦ h1 t

private lemma finRange_prod_map_eq_single {d : ℕ} {M : Type*} [Monoid M] (j : Fin d)
    (f : Fin d → M) (h1 : ∀ t : Fin d, t ≠ j → f t = 1) :
    ((List.finRange d).map f).prod = f j :=
  list_prod_map_eq_single (List.nodup_finRange d) (List.mem_finRange j) f fun t _ ↦ h1 t

private lemma finRange_prod_map_eq_mul {d : ℕ} {M : Type*} [Monoid M] {i₁ i₂ : Fin d}
    (hlt : i₁ < i₂) (f : Fin d → M) (h1 : ∀ t : Fin d, t ≠ i₁ → t ≠ i₂ → f t = 1) :
    ((List.finRange d).map f).prod = f i₁ * f i₂ :=
  list_prod_map_eq_mul_of_pairwise_lt (pairwise_lt_finRange d) (List.mem_finRange i₁)
    (List.mem_finRange i₂) hlt f fun t _ ↦ h1 t

/-- The additive subgroup of polynomial tuples `q : OrderedPair d → Polynomial ℤ` whose
coordinatewise translation `coordPolyTrans d q` belongs to `pairPolyShiftSubgroup d k`. -/
noncomputable def pairTransAddSubgroup (d k : ℕ) :
    AddSubgroup (OrderedPair d → Polynomial ℤ) where
  carrier := {q : OrderedPair d → Polynomial ℤ | coordPolyTrans d q ∈ pairPolyShiftSubgroup d k}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, coordPolyTrans_zero]
    exact (pairPolyShiftSubgroup d k).one_mem
  add_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
    rw [Set.mem_ofPred_eq, coordPolyTrans_add]
    exact (pairPolyShiftSubgroup d k).mul_mem h₁ h₂
  neg_mem' := fun {q} h ↦ by
    rw [Set.mem_ofPred_eq, coordPolyTrans_neg]
    exact (pairPolyShiftSubgroup d k).inv_mem h

/-- Membership characterization for `pairTransAddSubgroup`. -/
@[simp, grind =]
theorem mem_pairTransAddSubgroup {d k : ℕ} {q : OrderedPair d → Polynomial ℤ} :
    q ∈ pairTransAddSubgroup d k ↔ coordPolyTrans d q ∈ pairPolyShiftSubgroup d k :=
  Iff.rfl

/-- Carrier characterization of `pairTransAddSubgroup`. -/
theorem pairTransAddSubgroup_def (d k : ℕ) :
    (pairTransAddSubgroup d k : Set (OrderedPair d → Polynomial ℤ)) =
      {q | coordPolyTrans d q ∈ pairPolyShiftSubgroup d k} := by rfl

/-- Projecting a coordinatewise translation `⟨coordPolyTrans d q.1, _⟩` in
`pairPolyShiftSubgroup d k` to coordinate `p : OrderedPair d` yields `polyTrans (q.1 p)`. -/
theorem coe_pairCoordHom_coordPolyTrans (d k : ℕ) (p : OrderedPair d)
    (q : pairTransAddSubgroup d k) :
    ((pairCoordHom d k p ⟨coordPolyTrans d q.1, mem_pairTransAddSubgroup.mp q.2⟩ :
      polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ)) = polyTrans (q.1 p) :=
  coe_pairCoordHom_of_eq_coordPermHom
    (g := ⟨coordPolyTrans d q.1, mem_pairTransAddSubgroup.mp q.2⟩) (coordPolyTrans_def d q.1) p

/-- Ordered product `∏_{t = 0}^{d - 1} g_t^{m(t)}` of the canonical generators of
`pairPolyShiftSubgroup d k`. -/
noncomputable def pairGenProd (d k : ℕ) (m : Fin d → ℤ) : pairPolyShiftSubgroup d k :=
  ((List.finRange d).map (fun t ↦ pairPolyShiftSubgroupGen d k t ^ m t)).prod

/-- Definitional equality for `pairGenProd`. -/
theorem pairGenProd_def (d k : ℕ) (m : Fin d → ℤ) :
    pairGenProd d k m =
      ((List.finRange d).map (fun t ↦ pairPolyShiftSubgroupGen d k t ^ m t)).prod := by rfl

/-- Strict-suffix ordered generator product `∏_{t > r} g_t^{m(t)}` in
`pairPolyShiftSubgroup d k`. -/
noncomputable def pairSuffixGenProd (d k : ℕ) (r : Fin d) (m : Fin d → ℤ) :
    pairPolyShiftSubgroup d k :=
  ((List.finRange d).map
    (fun t ↦ if r < t then pairPolyShiftSubgroupGen d k t ^ m t else 1)).prod

/-- Definitional equality for `pairSuffixGenProd`. -/
theorem pairSuffixGenProd_def (d k : ℕ) (r : Fin d) (m : Fin d → ℤ) :
    pairSuffixGenProd d k r m =
      ((List.finRange d).map
        (fun t ↦ if r < t then pairPolyShiftSubgroupGen d k t ^ m t else 1)).prod := by rfl

private lemma pairCoordGen_fst_zpow (d k : ℕ) (p : OrderedPair d) (z : ℤ) :
    pairCoordGen d k p.1.1 p ^ z = polyTrans (z • Polynomial.X ^ k) := by
  rw [pairCoordGen_fst, polyAddXPow_def, polyTrans_zpow_eq]

private lemma pairCoordGen_snd_zpow (d k : ℕ) (p : OrderedPair d) (z : ℤ) :
    pairCoordGen d k p.1.2 p ^ z = polyShift z := by
  rw [pairCoordGen_snd, polyShiftOne_def, polyShift_zpow_eq, mul_one]

/-- Projecting `pairGenProd d k m` to coordinate `p : OrderedPair d` yields
`polyTrans (m p.1.1 • X ^ k) * polyShift (m p.1.2)`. -/
theorem coe_pairCoordHom_pairGenProd (d k : ℕ) (p : OrderedPair d) (m : Fin d → ℤ) :
    ((pairCoordHom d k p (pairGenProd d k m) : polyShiftSubgroup k) :
      Equiv.Perm (Polynomial ℤ)) =
      polyTrans (m p.1.1 • Polynomial.X ^ k) * polyShift (m p.1.2) := by
  let φ : pairPolyShiftSubgroup d k →* Equiv.Perm (Polynomial ℤ) :=
    (polyShiftSubgroup k).subtype.comp (pairCoordHom d k p)
  change φ (pairGenProd d k m) = _
  rw [pairGenProd_def, map_list_prod, List.map_map]
  have hcomp : (φ ∘ fun t ↦ pairPolyShiftSubgroupGen d k t ^ m t) =
      fun t ↦ pairCoordGen d k t p ^ m t := by
    funext t
    change φ (pairPolyShiftSubgroupGen d k t ^ m t) = _
    rw [map_zpow]
    exact congrArg (· ^ m t) (coe_pairCoordHom_gen d k p t)
  rw [hcomp, finRange_prod_map_eq_mul p.2]
  · rw [pairCoordGen_fst_zpow, pairCoordGen_snd_zpow]
  · intro t h1 h2
    rw [pairCoordGen_of_ne h1 h2, one_zpow]

/-- Projecting the strict suffix product `pairSuffixGenProd d k p.1.1 m` to coordinate
`p : OrderedPair d` isolates `polyShift (m p.1.2)`. -/
theorem coe_pairCoordHom_pairSuffixGenProd_fst (d k : ℕ) (p : OrderedPair d) (m : Fin d → ℤ) :
    ((pairCoordHom d k p (pairSuffixGenProd d k p.1.1 m) : polyShiftSubgroup k) :
      Equiv.Perm (Polynomial ℤ)) = polyShift (m p.1.2) := by
  let φ : pairPolyShiftSubgroup d k →* Equiv.Perm (Polynomial ℤ) :=
    (polyShiftSubgroup k).subtype.comp (pairCoordHom d k p)
  change φ (pairSuffixGenProd d k p.1.1 m) = _
  rw [pairSuffixGenProd_def, map_list_prod, List.map_map]
  have hcomp :
      (φ ∘ fun t ↦ if p.1.1 < t then pairPolyShiftSubgroupGen d k t ^ m t else 1) =
        fun t ↦ if p.1.1 < t then pairCoordGen d k t p ^ m t else 1 := by
    funext t
    change φ (if p.1.1 < t then pairPolyShiftSubgroupGen d k t ^ m t else 1) = _
    split_ifs
    · rw [map_zpow]
      exact congrArg (· ^ m t) (coe_pairCoordHom_gen d k p t)
    · exact map_one φ
  rw [hcomp, finRange_prod_map_eq_single p.1.2]
  · rw [ite_eq_left p.2, pairCoordGen_snd_zpow]
  · intro t ht2
    split_ifs with hlt
    · rw [pairCoordGen_of_ne hlt.ne' ht2, one_zpow]
    · rfl

/-- Projecting the strict suffix product `pairSuffixGenProd d k p.1.2 m` to coordinate
`p : OrderedPair d` yields `1`, since every index `t > p.1.2` also satisfies `t > p.1.1`. -/
theorem coe_pairCoordHom_pairSuffixGenProd_snd (d k : ℕ) (p : OrderedPair d) (m : Fin d → ℤ) :
    ((pairCoordHom d k p (pairSuffixGenProd d k p.1.2 m) : polyShiftSubgroup k) :
      Equiv.Perm (Polynomial ℤ)) = 1 := by
  let φ : pairPolyShiftSubgroup d k →* Equiv.Perm (Polynomial ℤ) :=
    (polyShiftSubgroup k).subtype.comp (pairCoordHom d k p)
  change φ (pairSuffixGenProd d k p.1.2 m) = _
  rw [pairSuffixGenProd_def, map_list_prod, List.map_map]
  refine finRange_prod_map_eq_one _ fun t ↦ ?_
  change φ (if p.1.2 < t then pairPolyShiftSubgroupGen d k t ^ m t else 1) = 1
  split_ifs with hlt
  · have ht : φ (pairPolyShiftSubgroupGen d k t) = pairCoordGen d k t p :=
      coe_pairCoordHom_gen d k p t
    rw [map_zpow, ht, pairCoordGen_of_ne (p.2.trans hlt).ne' hlt.ne', one_zpow]
  · exact map_one φ

/-- Parameterization of elements in `pairPolyShiftSubgroup d k` by an element of the pairwise
translation lattice `pairTransAddSubgroup d k` followed by `pairGenProd d k x.2`. -/
noncomputable def pairShiftParam (d k : ℕ)
    (x : pairTransAddSubgroup d k × (Fin d → ℤ)) : pairPolyShiftSubgroup d k :=
  ⟨coordPolyTrans d x.1.1, mem_pairTransAddSubgroup.mp x.1.2⟩ * pairGenProd d k x.2

/-- Definitional equality for `pairShiftParam`. -/
theorem pairShiftParam_def (d k : ℕ) (x : pairTransAddSubgroup d k × (Fin d → ℤ)) :
    pairShiftParam d k x =
      ⟨coordPolyTrans d x.1.1, mem_pairTransAddSubgroup.mp x.1.2⟩ * pairGenProd d k x.2 := by rfl

/-- Coordinate projection formula for `pairShiftParam`: at `p : OrderedPair d`,
`pairShiftParam d k x` acts as `polyTrans (x.1.1 p + x.2 p.1.1 • X ^ k) * polyShift (x.2 p.1.2)`. -/
theorem coe_pairCoordHom_pairShiftParam (d k : ℕ) (p : OrderedPair d)
    (x : pairTransAddSubgroup d k × (Fin d → ℤ)) :
    ((pairCoordHom d k p (pairShiftParam d k x) : polyShiftSubgroup k) :
      Equiv.Perm (Polynomial ℤ)) =
      polyTrans (x.1.1 p + x.2 p.1.1 • Polynomial.X ^ k) * polyShift (x.2 p.1.2) := by
  rw [pairShiftParam_def, map_mul, Subgroup.coe_mul, coe_pairCoordHom_coordPolyTrans,
    coe_pairCoordHom_pairGenProd, ← mul_assoc, ← polyTrans_add]

end PairShiftParam

/-! ### 2. Suffix-conjugated steps and cross-term cancellation across all $\binom{d}{2}$ pairs -/

section PairCrossTermCancellation

/-- Suffix-conjugated generator step
`(pairSuffixGenProd d k r m)⁻¹ * (pairPolyShiftSubgroupGen d k r ^ n) * pairSuffixGenProd d k r m`
in `pairPolyShiftSubgroup d k`. -/
noncomputable def unconjPairStep (d k : ℕ) (m : Fin d → ℤ) (n : ℤ) (r : Fin d) :
    pairPolyShiftSubgroup d k :=
  (pairSuffixGenProd d k r m)⁻¹ * (pairPolyShiftSubgroupGen d k r ^ n) *
    pairSuffixGenProd d k r m

/-- Definitional equality for `unconjPairStep`. -/
theorem unconjPairStep_def (d k : ℕ) (m : Fin d → ℤ) (n : ℤ) (r : Fin d) :
    unconjPairStep d k m n r =
      (pairSuffixGenProd d k r m)⁻¹ * (pairPolyShiftSubgroupGen d k r ^ n) *
        pairSuffixGenProd d k r m := by rfl

/-- Projecting `unconjPairStep d k m n r` to coordinate `p : OrderedPair d` yields
`shiftedPolyPair k (m p.1.2) n 0` when `r = p.1.1`, `shiftedPolyPair k (m p.1.2) n 1` when
`r = p.1.2`, and `1` otherwise. -/
theorem coe_pairCoordHom_unconjPairStep (d k : ℕ) (p : OrderedPair d) (m : Fin d → ℤ) (n : ℤ)
    (r : Fin d) :
    ((pairCoordHom d k p (unconjPairStep d k m n r) : polyShiftSubgroup k) :
      Equiv.Perm (Polynomial ℤ)) =
      if r = p.1.1 then shiftedPolyPair k (m p.1.2) n 0
      else if r = p.1.2 then shiftedPolyPair k (m p.1.2) n 1
      else 1 := by
  let φ : pairPolyShiftSubgroup d k →* Equiv.Perm (Polynomial ℤ) :=
    (polyShiftSubgroup k).subtype.comp (pairCoordHom d k p)
  change φ (unconjPairStep d k m n r) = _
  rw [unconjPairStep_def, map_mul, map_mul, map_inv, map_zpow]
  have hgen : φ (pairPolyShiftSubgroupGen d k r) = pairCoordGen d k r p :=
    coe_pairCoordHom_gen d k p r
  rw [hgen]
  by_cases h1 : r = p.1.1
  · subst h1
    rw [ite_eq_left rfl, shiftedPolyPair_zero, pairCoordGen_fst_zpow]
    have hsuf : φ (pairSuffixGenProd d k p.1.1 m) = polyShift (m p.1.2) :=
      coe_pairCoordHom_pairSuffixGenProd_fst d k p m
    rw [hsuf, ← polyShift_neg]
    have hinv : polyShift (m p.1.2) = (polyShift (-m p.1.2))⁻¹ := by
      rw [← polyShift_neg, neg_neg]
    rw [hinv, polyShift_mul_polyTrans_mul_inv]
    congr 1
    rw [zsmul_eq_mul, zsmul_eq_mul, Polynomial.mul_comp, Polynomial.intCast_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_neg, ← sub_eq_add_neg]
  · rw [ite_eq_right h1]
    by_cases h2 : r = p.1.2
    · subst h2
      rw [ite_eq_left rfl, shiftedPolyPair_one, pairCoordGen_snd_zpow]
      have hsuf : φ (pairSuffixGenProd d k p.1.2 m) = 1 :=
        coe_pairCoordHom_pairSuffixGenProd_snd d k p m
      rw [hsuf, inv_one, one_mul, mul_one]
    · rw [ite_eq_right h2, pairCoordGen_of_ne h1 h2, one_zpow, mul_one, inv_mul_cancel]

/-- Evaluating any word `w : List (Fin d)` at `unconjPairStep d k m n` projects at coordinate
`p : OrderedPair d` to `evalWord (shiftedPolyPair k (m p.1.2) n) (pairFilter p w)`. -/
theorem coe_pairCoordHom_evalWord_unconjPairStep (d k : ℕ) (p : OrderedPair d) (m : Fin d → ℤ)
    (n : ℤ) (w : List (Fin d)) :
    ((pairCoordHom d k p (evalWord (unconjPairStep d k m n) w) : polyShiftSubgroup k) :
      Equiv.Perm (Polynomial ℤ)) =
      evalWord (shiftedPolyPair k (m p.1.2) n) (pairFilter p w) := by
  let φ : pairPolyShiftSubgroup d k →* Equiv.Perm (Polynomial ℤ) :=
    (polyShiftSubgroup k).subtype.comp (pairCoordHom d k p)
  change φ (evalWord (unconjPairStep d k m n) w) = _
  rw [map_evalWord]
  have hcomp : (φ ∘ unconjPairStep d k m n) =
      fun r ↦ if r = p.1.1 then shiftedPolyPair k (m p.1.2) n 0
        else if r = p.1.2 then shiftedPolyPair k (m p.1.2) n 1 else 1 :=
    funext (coe_pairCoordHom_unconjPairStep d k p m n)
  rw [hcomp, evalWord_ite_pairFilter]

/-- Net polynomial translation increment across `OrderedPair d` accumulated when right-multiplying
`pairShiftParam` by `evalWord (unconjPairStep d k m n) w` and absorbing the generator shifts into
`pairGenProd`. -/
noncomputable def pairDeltaTrans (d k : ℕ) (w : List (Fin d)) (n : ℤ) :
    OrderedPair d → Polynomial ℤ :=
  fun p ↦
    ((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
      n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum -
      ((w.count p.1.1 : ℤ) * n) • Polynomial.X ^ k

/-- Definitional equality for `pairDeltaTrans`. -/
theorem pairDeltaTrans_def (d k : ℕ) (w : List (Fin d)) (n : ℤ) :
    pairDeltaTrans d k w n = fun p ↦
      ((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum -
        ((w.count p.1.1 : ℤ) * n) • Polynomial.X ^ k := by rfl

/-- Pointwise evaluation of `pairDeltaTrans`. -/
@[simp, grind =]
theorem pairDeltaTrans_apply (d k : ℕ) (w : List (Fin d)) (n : ℤ) (p : OrderedPair d) :
    pairDeltaTrans d k w n p =
      ((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum -
        ((w.count p.1.1 : ℤ) * n) • Polynomial.X ^ k := by rfl

/-- Every translation increment `pairDeltaTrans d k w n` lies in `pairTransAddSubgroup d k`. -/
theorem pairDeltaTrans_mem (d k : ℕ) (w : List (Fin d)) (n : ℤ) :
    pairDeltaTrans d k w n ∈ pairTransAddSubgroup d k := by
  rw [mem_pairTransAddSubgroup]
  let c : Fin d → ℤ := fun r ↦ (w.count r : ℤ) * n
  let g : pairPolyShiftSubgroup d k :=
    evalWord (unconjPairStep d k 0 n) w * (pairGenProd d k c)⁻¹
  have hg_eq : (g : Equiv.Perm (OrderedPair d → Polynomial ℤ)) =
      coordPolyTrans d (pairDeltaTrans d k w n) := by
    rw [coe_eq_coordPermHom_pairCoordHom d k g, coordPolyTrans_def]
    refine congrArg (coordPermHom (OrderedPair d) (Polynomial ℤ)) (funext fun p ↦ ?_)
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      coe_pairCoordHom_evalWord_unconjPairStep, coe_pairCoordHom_pairGenProd]
    simp only [Pi.zero_apply, evalWord_shiftedPolyPair, sub_zero, count_one_pairFilter,
      mul_inv_rev]
    calc
      polyTrans (((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
          n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) *
          polyShift (c p.1.2) *
          ((polyShift (c p.1.2))⁻¹ * (polyTrans (c p.1.1 • Polynomial.X ^ k))⁻¹)
          = polyTrans (((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
              n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) *
              (polyShift (c p.1.2) * (polyShift (c p.1.2))⁻¹) *
              (polyTrans (c p.1.1 • Polynomial.X ^ k))⁻¹ := by
            simp [c, mul_assoc]
      _ = polyTrans (((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
              n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) *
              polyTrans (-(c p.1.1 • Polynomial.X ^ k)) := by
            rw [mul_inv_cancel, mul_one, ← polyTrans_neg]
      _ = polyTrans (pairDeltaTrans d k w n p) := by
            rw [← polyTrans_add, ← sub_eq_add_neg, pairDeltaTrans_apply]
  rw [← hg_eq]
  exact g.2

/-- **Higher-Rank Cross-Term Cancellation Identity**: right-multiplying `pairShiftParam d k x` by
`evalWord (unconjPairStep d k x.2 n) w` cancels all basepoint cross-terms across every ordered pair
`p : OrderedPair d`, advancing `x.1` by `pairDeltaTrans d k w n` and `x.2` by
`fun r ↦ (w.count r : ℤ) * n`. -/
theorem pairShiftParam_mul_evalWord_unconjPairStep (d k : ℕ)
    (x : pairTransAddSubgroup d k × (Fin d → ℤ)) (n : ℤ) (w : List (Fin d)) :
    pairShiftParam d k x * evalWord (unconjPairStep d k x.2 n) w =
      pairShiftParam d k
        (x.1 + ⟨pairDeltaTrans d k w n, pairDeltaTrans_mem d k w n⟩,
          x.2 + fun r ↦ (w.count r : ℤ) * n) := by
  refine pairCoordHom_injective d k (funext fun p ↦ Subtype.ext ?_)
  dsimp only
  rw [map_mul, Subgroup.coe_mul, coe_pairCoordHom_pairShiftParam,
    coe_pairCoordHom_evalWord_unconjPairStep,
    polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair, count_one_pairFilter,
    coe_pairCoordHom_pairShiftParam]
  congr 2
  change (x.1.1 p + x.2 p.1.1 • Polynomial.X ^ k) +
      ((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum =
    (x.1.1 p + pairDeltaTrans d k w n p) +
      (x.2 p.1.1 + (w.count p.1.1 : ℤ) * n) • Polynomial.X ^ k
  rw [pairDeltaTrans_apply, add_smul]
  abel

private lemma coeff_list_sum_scaled_X_add_C_pow (L : List ℕ) (n : ℤ) (k i : ℕ) :
    (((L.map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum).coeff i) =
      n ^ (k - i + 1) *
        (((L.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff i) := by
  induction L with
  | nil => simp
  | cons s u ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, List.map_cons, List.sum_cons,
      Polynomial.coeff_add, mul_add]
    congr 1
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_X_add_C_pow,
      Polynomial.coeff_X_add_C_pow]
    ring

private lemma coeff_list_sum_X_add_C_pow_eq_zero_of_lt (L : List ℕ) {k j : ℕ} (hkj : k < j) :
    (((L.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff j) = 0 := by
  induction L with
  | nil => simp
  | cons s u ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, add_zero,
      Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero]

private noncomputable def pairWordPowerCoeff (d k : ℕ) (w : List (Fin d)) (m : ℕ) :
    OrderedPair d → Polynomial ℤ :=
  fun p ↦
    Polynomial.monomial (k + 1 - m)
      ((((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
        (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff (k + 1 - m)) -
      if m = 1 then (w.count p.1.1 : ℤ) • Polynomial.X ^ k else 0

private lemma pairDeltaTrans_eq_sum_zpow (d k : ℕ) (w : List (Fin d)) (n : ℤ) :
    pairDeltaTrans d k w n =
      ∑ m ∈ Finset.Icc 1 (k + 1), n ^ m • pairWordPowerCoeff d k w m := by
  funext p
  rw [pairDeltaTrans_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, pairWordPowerCoeff, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · let P_p : Polynomial ℤ :=
      ((rShiftList (pairFilter p w)).map (fun s : ℕ ↦
        (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum
    ext j
    rw [coeff_list_sum_scaled_X_add_C_pow, Polynomial.finsetSum_coeff]
    change n ^ (k - j + 1) * P_p.coeff j =
      ∑ m ∈ Finset.Icc 1 (k + 1),
        (n ^ m • Polynomial.monomial (k + 1 - m) (P_p.coeff (k + 1 - m))).coeff j
    by_cases hjk : j ≤ k
    · have hmem : k + 1 - j ∈ Finset.Icc 1 (k + 1) := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (k + 1 - j)]
      · have hsub : k + 1 - (k + 1 - j) = j := by omega
        have hexp : k + 1 - j = k - j + 1 := by omega
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, hsub,
          Finsupp.single_eq_same, smul_eq_mul, hexp]
      · intro m hm hm_ne
        rw [Finset.mem_Icc] at hm
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right (by omega), smul_zero]
      · intro hnot
        exact absurd hmem hnot
    · have hkj : k < j := by omega
      rw [show P_p.coeff j = 0 from
        coeff_list_sum_X_add_C_pow_eq_zero_of_lt (rShiftList (pairFilter p w)) hkj, mul_zero]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right (by omega), smul_zero]
  · have h1_mem : 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 k⟩
    rw [Finset.sum_eq_single 1]
    · rw [ite_eq_left rfl, pow_one, ← mul_smul, mul_comm]
    · intro m _ hm1
      rw [ite_eq_right hm1, smul_zero]
    · intro hnot
      exact absurd h1_mem hnot

end PairCrossTermCancellation

/-! ### 3. Arbitrary-rank polynomial nilprogression theorem and `RestrictedNilprogressionVdW 3 3 d`
-/

section HigherRankRamsey

private lemma eq_and_eq_of_polyTrans_mul_polyShift_eq {q₁ q₂ : Polynomial ℤ} {m₁ m₂ : ℤ}
    (h : polyTrans q₁ * polyShift m₁ = polyTrans q₂ * polyShift m₂) :
    q₁ = q₂ ∧ m₁ = m₂ := by
  have h0 := congrArg (fun f : Equiv.Perm (Polynomial ℤ) ↦ f 0) h
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, polyShift_apply, Polynomial.zero_comp,
    polyTrans_apply, zero_add] at h0
  subst h0
  have hm_perm : polyShift m₁ = polyShift m₂ := mul_left_cancel h
  have hX := congrArg (fun f : Equiv.Perm (Polynomial ℤ) ↦ (f Polynomial.X).coeff 0) hm_perm
  simpa [polyShift_apply, Polynomial.X_comp] using hX

private lemma evalWord_conj_mul {G : Type*} [Group G] {d : ℕ} (a : G) (y : Fin d → G)
    (w : List (Fin d)) :
    evalWord (fun i ↦ a * y i * a⁻¹) w * a = a * evalWord y w := by
  induction w with
  | nil => simp
  | cons i u ih =>
    calc
      evalWord (fun r ↦ a * y r * a⁻¹) (i :: u) * a
          = (a * y i * a⁻¹) * (evalWord (fun r ↦ a * y r * a⁻¹) u * a) := by
            rw [evalWord_cons, mul_assoc]
      _ = (a * y i * a⁻¹) * (a * evalWord y u) := by rw [ih]
      _ = a * (y i * evalWord y u) := by simp [mul_assoc]
      _ = a * evalWord y (i :: u) := by rw [evalWord_cons]

private lemma exists_mono_nondegNilprogression_pairPolyShiftSubgroup_of_scaled_inj {d k ℓ : ℕ}
    (hd : 2 ≤ d)
    (hinj_scaled : ∀ {n : ℤ}, n ≠ 0 →
      ∀ {u₁ u₂ : List (Fin 2)},
        u₁ ∈ boundedWords 2 (ℓ + 1) → u₂ ∈ boundedWords 2 (ℓ + 1) →
        (u₁.count 1 : ℤ) * n = (u₂.count 1 : ℤ) * n →
        ((rShiftList u₁).map (fun s : ℕ ↦
            n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum =
          ((rShiftList u₂).map (fun s : ℕ ↦
            n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum →
        u₁ = u₂)
    {κ : Type*} [Finite κ] (c : pairPolyShiftSubgroup d k → κ) :
    ∃ (col : κ) (A : Finset (pairPolyShiftSubgroup d k)),
      IsNondegNilprogression (k + 1) ℓ d (pairPolyShiftSubgroup d k) A ∧
        ∀ g ∈ A, c g = col := by
  classical
  let W : Finset (List (Fin d)) := boundedWords d (ℓ + 1)
  let J : Finset ℕ := Finset.Icc 1 (k + 1)
  let ι : Type := (↥W × ↥J) ⊕ Fin d
  let M : Type := pairTransAddSubgroup d k × (Fin d → ℤ)
  have hfH : ∀ (w : List (Fin d)) (n : ℤ),
      (∑ m ∈ J, n ^ m • pairWordPowerCoeff d k w m) ∈ pairTransAddSubgroup d k := fun w n ↦ by
    rw [← pairDeltaTrans_eq_sum_zpow]
    exact pairDeltaTrans_mem d k w n
  let deltaElem : List (Fin d) → ℕ → pairTransAddSubgroup d k := fun w j ↦
    ⟨iterFwdDiff j (fun n : ℤ ↦ ∑ m ∈ J, n ^ m • pairWordPowerCoeff d k w m) 0,
      iterFwdDiff_mem (pairTransAddSubgroup d k) (hfH w) j 0⟩
  let v : ι → M := fun
    | Sum.inl (w, j) => (deltaElem w.1 j.1, 0)
    | Sum.inr r => (0, Pi.single r ((k + 1).factorial : ℤ))
  let polyTuple : ↥W → ι → Polynomial ℤ := fun w i ↦
    match i with
    | Sum.inl (w', j) => if w' = w then scaledBinomPoly (k + 1) j.1 else 0
    | Sum.inr r => Polynomial.C (w.1.count r : ℤ) * Polynomial.X
  let F : Finset (ι → Polynomial ℤ) := Finset.univ.image polyTuple
  have hF : ∀ q ∈ F, ∀ i : ι, (q i).eval 0 = 0 := by
    intro q hq i
    rcases Finset.mem_image.mp hq with ⟨w, _, rfl⟩
    rcases i with ⟨w', j⟩ | r
    · dsimp only [polyTuple]
      split_ifs <;> simp
    · simp [polyTuple]
  obtain ⟨_, _, _, hRamsey⟩ := Combinatorics.exists_mono_poly_addCommGroup (κ := κ) F hF
  obtain ⟨u, step, col, _, hstep1, _, _, hmono⟩ :=
    hRamsey (0 : M) v (fun m ↦ c (pairShiftParam d k m))
  let base : M := ∑ i : ι, u i • v i
  let n : ℤ := ((k + 1).factorial : ℤ) * (step : ℤ)
  have hn_pos : 0 < n := by
    refine mul_pos (Int.natCast_pos.mpr (Nat.factorial_pos (k + 1))) ?_
    omega
  have hn : n ≠ 0 := ne_of_gt hn_pos
  have hzsmul : ∀ (z : ℤ) (q : pairTransAddSubgroup d k) (m : Fin d → ℤ),
      z • (q, m) = (z • q, z • m) := fun z q m ↦
    Prod.ext ((AddMonoidHom.fst (pairTransAddSubgroup d k) (Fin d → ℤ)).map_zsmul z (q, m))
      ((AddMonoidHom.snd (pairTransAddSubgroup d k) (Fin d → ℤ)).map_zsmul z (q, m))
  have hsum_eval : ∀ w : ↥W,
      ∑ i : ι, (polyTuple w i).eval (step : ℤ) • v i =
        (⟨pairDeltaTrans d k w.1 n, pairDeltaTrans_mem d k w.1 n⟩,
          fun r ↦ (w.1.count r : ℤ) * n) := by
    intro w
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hinl :
        (∑ w' : ↥W, ∑ j : ↥J,
            (polyTuple w (Sum.inl (w', j))).eval (step : ℤ) • v (Sum.inl (w', j))) =
          (⟨pairDeltaTrans d k w.1 n, pairDeltaTrans_mem d k w.1 n⟩, 0) := by
      rw [Finset.sum_eq_single w]
      · have hterm : ∀ j : ↥J,
            (polyTuple w (Sum.inl (w, j))).eval (step : ℤ) • v (Sum.inl (w, j)) =
              ((scaledBinomPoly (k + 1) j.1).eval (step : ℤ) • deltaElem w.1 j.1,
                (0 : Fin d → ℤ)) :=
          fun j ↦ by simp [polyTuple, v, hzsmul]
        simp_rw [hterm]
        have hj_sum :
            (∑ j : ↥J,
              ((scaledBinomPoly (k + 1) j.1).eval (step : ℤ) • deltaElem w.1 j.1,
                (0 : Fin d → ℤ))) =
              (∑ j ∈ J, (scaledBinomPoly (k + 1) j).eval (step : ℤ) • deltaElem w.1 j, 0) := by
          ext : 1
          · rw [Prod.fst_sum, Finset.univ_eq_attach]
            exact Finset.sum_attach J (fun j ↦
              (scaledBinomPoly (k + 1) j).eval (step : ℤ) • deltaElem w.1 j)
          · rw [Prod.snd_sum]
            simp
        rw [hj_sum]
        congr 1
        have hdecomp := zpow_sum_eq_sum_scaledBinomPoly_smul_addSubgroup
          (pairTransAddSubgroup d k) (k + 1) (pairWordPowerCoeff d k w.1) (hfH w.1) (step : ℤ)
        refine hdecomp.symm.trans ?_
        apply Subtype.ext
        exact (pairDeltaTrans_eq_sum_zpow d k w.1 n).symm
      · intro w' _ hw'
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [polyTuple, hw']
      · intro hnot
        exact absurd (Finset.mem_univ w) hnot
    have hinr :
        (∑ r : Fin d, (polyTuple w (Sum.inr r)).eval (step : ℤ) • v (Sum.inr r)) =
          (0, fun r ↦ (w.1.count r : ℤ) * n) := by
      ext : 1
      · rw [Prod.fst_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [polyTuple, v, hzsmul]
      · funext s
        rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single s]
        · simp only [polyTuple, v, hzsmul, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
          dsimp only [n]
          ring
        · intro r _ hrs
          simp [polyTuple, v, hzsmul, Pi.single_eq_of_ne (Ne.symm hrs)]
        · intro hnot
          exact absurd (Finset.mem_univ s) hnot
    rw [hinl, hinr, Prod.mk_add_mk, add_zero, zero_add]
  let a : pairPolyShiftSubgroup d k := pairShiftParam d k base
  let y : Fin d → pairPolyShiftSubgroup d k := unconjPairStep d k base.2 n
  let x : Fin d → pairPolyShiftSubgroup d k := fun r ↦ a * y r * a⁻¹
  have hword_eq_param : ∀ w : ↥W,
      evalWord x w.1 * a =
        pairShiftParam d k (base + ∑ i : ι, (polyTuple w i).eval (step : ℤ) • v i) := by
    intro w
    rw [evalWord_conj_mul, hsum_eval w]
    exact pairShiftParam_mul_evalWord_unconjPairStep d k base n w.1
  have hinj_x : Set.InjOn (evalWord x) (boundedWords d (ℓ + 1)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hmul : a * evalWord y w₁ = a * evalWord y w₂ := by
      have h := congrArg (· * a) heq
      rwa [evalWord_conj_mul, evalWord_conj_mul] at h
    refine eq_of_forall_pairFilter_eq hd fun p ↦ ?_
    have hp := congrArg
      (fun g : pairPolyShiftSubgroup d k ↦
        ((pairCoordHom d k p g : polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ))) hmul
    dsimp only [a, y] at hp
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_pairCoordHom_pairShiftParam,
      coe_pairCoordHom_evalWord_unconjPairStep, coe_pairCoordHom_evalWord_unconjPairStep,
      polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair,
      polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair] at hp
    obtain ⟨htrans, hshift⟩ := eq_and_eq_of_polyTrans_mul_polyShift_eq hp
    exact hinj_scaled hn (pairFilter_mem_boundedWords p hw₁) (pairFilter_mem_boundedWords p hw₂)
      (add_left_cancel hshift) (add_left_cancel htrans)
  refine ⟨col, nilprogression x a ℓ,
    isNondegNilprogression_of_injOn (isNilpotent_pairPolyShiftSubgroup d k)
      (nilpotencyClass_pairPolyShiftSubgroup hd k).le a hinj_x, ?_⟩
  intro g hg
  rcases mem_nilprogression.mp hg with ⟨w, hw, rfl⟩
  let wSub : ↥W := ⟨w, hw⟩
  have hp_mem : polyTuple wSub ∈ F := Finset.mem_image.mpr ⟨wSub, Finset.mem_univ wSub, rfl⟩
  have hcol := hmono (polyTuple wSub) hp_mem
  have hsplit : (0 : M) + ∑ i : ι, (u i + (polyTuple wSub i).eval (step : ℤ)) • v i =
      base + ∑ i : ι, (polyTuple wSub i).eval (step : ℤ) • v i := by
    rw [zero_add]
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib]
  rw [hword_eq_param wSub, ← hsplit]
  exact hcol

/-- **Arbitrary-Rank Unrestricted Polynomial Nilprogression Theorem (Coloring Form)**: for all
`2 ≤ d`, `1 ≤ k`, and finite color types `κ`, every coloring `c : pairPolyShiftSubgroup d k → κ`
admits a monochromatic non-degenerate nilprogression of step `k + 1`, length `k`, and rank `d`. -/
theorem exists_mono_nondegNilprogression_pairPolyShiftSubgroup_coloring {d k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) {κ : Type*} [Finite κ]
    (c : pairPolyShiftSubgroup d k → κ) :
    ∃ (col : κ) (A : Finset (pairPolyShiftSubgroup d k)),
      IsNondegNilprogression (k + 1) k d (pairPolyShiftSubgroup d k) A ∧
        ∀ g ∈ A, c g = col :=
  exists_mono_nondegNilprogression_pairPolyShiftSubgroup_of_scaled_inj hd
    (fun {_} hn {_ _} hw₁ hw₂ hcnt hsum ↦
      eq_of_count_and_scaled_sum_X_add_C_pow_eq hk hn hw₁ hw₂ hcnt hsum) c

/-- **Arbitrary-Rank Unrestricted Polynomial Nilprogression Theorem (Partition Form)**: for all
`2 ≤ d` and `1 ≤ k`, every finite disjoint partition `P` of `pairPolyShiftSubgroup d k` contains a
non-degenerate nilprogression of step `k + 1`, length `k`, and rank `d` in one of its classes. -/
theorem exists_mono_nondegNilprogression_pairPolyShiftSubgroup_partition {d k : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) {P : Finset (Set (pairPolyShiftSubgroup d k))}
    (hP : IsFinitePartition Set.univ P) :
    ∃ C ∈ P, ∃ A : Finset (pairPolyShiftSubgroup d k),
      (A : Set (pairPolyShiftSubgroup d k)) ⊆ C ∧
        IsNondegNilprogression (k + 1) k d (pairPolyShiftSubgroup d k) A := by
  have huniv : (Set.univ : Set (pairPolyShiftSubgroup d k)).Nonempty := ⟨1, trivial⟩
  refine (exists_finset_mono_of_isFinitePartition_iff_forall_coloring huniv
    (IsNondegNilprogression (k + 1) k d (pairPolyShiftSubgroup d k))).mpr (fun r _ c ↦ ?_) P hP
  obtain ⟨col, A, hA, hmono⟩ :=
    exists_mono_nondegNilprogression_pairPolyShiftSubgroup_coloring hd hk c
  exact ⟨col, A, Set.subset_univ _, hA, hmono⟩

/-- **Arbitrary-Rank Length-`3` Nilprogression Theorem on `pairPolyShiftSubgroup d 2`
(Coloring Form)**: for every `2 ≤ d` and finite color type `κ`, every coloring
`c : pairPolyShiftSubgroup d 2 → κ` admits a monochromatic non-degenerate nilprogression of step
`3`, length `3`, and rank `d`. -/
theorem exists_mono_nondegNilprogression_pairPolyShiftSubgroup_two_three_coloring {d : ℕ}
    (hd : 2 ≤ d) {κ : Type*} [Finite κ] (c : pairPolyShiftSubgroup d 2 → κ) :
    ∃ (col : κ) (A : Finset (pairPolyShiftSubgroup d 2)),
      IsNondegNilprogression 3 3 d (pairPolyShiftSubgroup d 2) A ∧
        ∀ g ∈ A, c g = col :=
  exists_mono_nondegNilprogression_pairPolyShiftSubgroup_of_scaled_inj hd
    (fun {_} hn {_ _} hw₁ hw₂ hcnt hsum ↦
      eq_of_count_and_scaled_sum_sq_eq_four hn hw₁ hw₂ hcnt hsum) c

/-- **Arbitrary-Rank Length-`3` Nilprogression Theorem on `pairPolyShiftSubgroup d 2`
(Partition Form)**: for every `2 ≤ d`, every finite disjoint partition `P` of
`pairPolyShiftSubgroup d 2` contains a non-degenerate nilprogression of step `3`, length `3`, and
rank `d` in one of its classes. -/
theorem exists_mono_nondegNilprogression_pairPolyShiftSubgroup_two_three_partition {d : ℕ}
    (hd : 2 ≤ d) {P : Finset (Set (pairPolyShiftSubgroup d 2))}
    (hP : IsFinitePartition Set.univ P) :
    ∃ C ∈ P, ∃ A : Finset (pairPolyShiftSubgroup d 2),
      (A : Set (pairPolyShiftSubgroup d 2)) ⊆ C ∧
        IsNondegNilprogression 3 3 d (pairPolyShiftSubgroup d 2) A := by
  have huniv : (Set.univ : Set (pairPolyShiftSubgroup d 2)).Nonempty := ⟨1, trivial⟩
  refine (exists_finset_mono_of_isFinitePartition_iff_forall_coloring huniv
    (IsNondegNilprogression 3 3 d (pairPolyShiftSubgroup d 2))).mpr (fun r _ c ↦ ?_) P hP
  obtain ⟨col, A, hA, hmono⟩ :=
    exists_mono_nondegNilprogression_pairPolyShiftSubgroup_two_three_coloring hd c
  exact ⟨col, A, Set.subset_univ _, hA, hmono⟩

/-- **Unconditional Step-`3`, Length-`3` Restricted van der Waerden Theorem for All Ranks
`2 ≤ d`**: `RestrictedNilprogressionVdW 3 3 d` holds unconditionally under standard Lean axioms
for every rank `2 ≤ d`, witnessed by `G = pairPolyShiftSubgroup d 2` and `V = Set.univ`. -/
theorem restrictedNilprogressionVdW_three_three {d : ℕ} (hd : 2 ≤ d) :
    RestrictedNilprogressionVdW 3 3 d :=
  restrictedNilprogressionVdW_iff.mpr
    ⟨pairPolyShiftSubgroup d 2, inferInstance, isNilpotent_pairPolyShiftSubgroup d 2,
      (nilpotencyClass_pairPolyShiftSubgroup hd 2).le,
      hasExactGenerators_pairPolyShiftSubgroup d 2, Set.univ,
      fun A _ ↦ not_isNondegNilprogression_step_three hd A,
      fun _ hP ↦ exists_mono_nondegNilprogression_pairPolyShiftSubgroup_two_three_partition hd hP⟩

/-- **Exact-Class Step-`3`, Length-`3` Restricted van der Waerden Theorem for All Ranks `2 ≤ d`**:
for every rank `2 ≤ d`, there exists a nilpotent group `G` of exact nilpotency class `3` with an
exact `d`-element generating set and a subset `V ⊆ G` avoiding all non-degenerate nilprogressions
of step `3`, length `4`, and rank `d`, such that every finite disjoint partition of `V` contains a
non-degenerate nilprogression of step `3`, length `3`, and rank `d` in one of its classes. -/
theorem exists_exact_class_three_restrictedNilprogressionVdW_three {d : ℕ} (hd : 2 ≤ d) :
    ∃ (G : Type) (_ : Group G),
      Group.IsNilpotent G ∧ Group.nilpotencyClass G = 3 ∧ HasExactGenerators d G ∧
        ∃ V : Set G,
          (∀ A : Finset G, (A : Set G) ⊆ V → ¬ IsNondegNilprogression 3 4 d G A) ∧
          (∀ P : Finset (Set G), IsFinitePartition V P →
            ∃ C ∈ P, ∃ A : Finset G,
              (A : Set G) ⊆ C ∧ IsNondegNilprogression 3 3 d G A) :=
  ⟨pairPolyShiftSubgroup d 2, inferInstance, isNilpotent_pairPolyShiftSubgroup d 2,
    nilpotencyClass_pairPolyShiftSubgroup hd 2, hasExactGenerators_pairPolyShiftSubgroup d 2,
    Set.univ,
    fun A _ ↦ not_isNondegNilprogression_step_three hd A,
    fun _ hP ↦ exists_mono_nondegNilprogression_pairPolyShiftSubgroup_two_three_partition hd hP⟩

/-- Concrete odd-rank specialization (`d = 3`) of `restrictedNilprogressionVdW_three_three`. -/
theorem restrictedNilprogressionVdW_three_three_rank_three :
    RestrictedNilprogressionVdW 3 3 3 :=
  restrictedNilprogressionVdW_three_three (by decide)

/-- Concrete even-rank specialization (`d = 4`) of `restrictedNilprogressionVdW_three_three`. -/
theorem restrictedNilprogressionVdW_three_three_rank_four :
    RestrictedNilprogressionVdW 3 3 4 :=
  restrictedNilprogressionVdW_three_three (by decide)

/-- Concrete odd-rank specialization (`d = 5`) of `restrictedNilprogressionVdW_three_three`. -/
theorem restrictedNilprogressionVdW_three_three_rank_five :
    RestrictedNilprogressionVdW 3 3 5 :=
  restrictedNilprogressionVdW_three_three (by decide)

end HigherRankRamsey

end Papers.arxiv_2408_13974
