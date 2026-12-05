module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Marín-Aragón, R. Tapia-Ramos,
   "C-semigroups with its induced order", arXiv:2409.02299 (v1),
   https://arxiv.org/abs/2409.02299.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2409_02299.FrobeniusInvariants

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weight Sets, Associated Weight Planes, and Quasi-Elasticity of $\mathcal{C}$-Semigroups

This module formalizes weight sets $w(A)$, coordinate weight planes $\Pi_t$, the associated weight
set $W(S)$ of a $\mathcal{C}$-semigroup $S$, and the quasi-elasticity invariant $\rho(S)$
measuring the ratio $\max w(\mathfrak{F}(S)) / \min w(\mathfrak{F}(S))$, together with the exact
dimension dichotomy for unboundedness of $\rho$ across all integer polyhedral cones, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2409_02299.weightSet`, `Papers.arxiv_2409_02299.weightPlane`,
  `Papers.arxiv_2409_02299.associatedWeightSet`: coordinate weight image $w(A)$, weight planes
  $\Pi_t = \{x \in \mathbb{N}^p \mid w(x) = t\}$ with finiteness (`finite_weightPlane`), and the
  associated set $W(S)$ with membership characterizations.
- `Papers.arxiv_2409_02299.inter_weightPlane_inter_frobeniusSet_eq_empty`,
  `Papers.arxiv_2409_02299.literalWeightSet_exampleOneSemigroup_eq_univ`: verification that the
  literal intersection $S \cap \Pi_t \cap \mathfrak{F}(S)$ is always empty and yields all of
  $\mathbb{N}$ on `exampleOneSemigroup`.
- `Papers.arxiv_2409_02299.zero_mem_associatedWeightSet`,
  `Papers.arxiv_2409_02299.not_bddAbove_associatedWeightSet`,
  `Papers.arxiv_2409_02299.finite_compl_associatedWeightSet_of_dim_eq`,
  `Papers.arxiv_2409_02299.associatedWeightSet_exampleOneSemigroup`,
  `Papers.arxiv_2409_02299.not_exists_numericalSemigroup_associatedWeightSet_exampleOne`:
  structural properties of $W(S)$ (containing $0$, unboundedness for $C \neq \perp$, finite
  complement when $\dim C = p \ge 1$) and the concrete witness $W = \mathbb{N} \setminus \{4\}$
  showing $W(S)$ need not be closed under addition.
- `Papers.arxiv_2409_02299.quasiElasticity`, `Papers.arxiv_2409_02299.one_le_quasiElasticity`,
  `Papers.arxiv_2409_02299.quasiElasticity_eq_max'_div_min'`,
  `Papers.arxiv_2409_02299.quasiElasticity_self`: quasi-elasticity $\rho(S)$, totalized
  nonemptiness/positivity guards for proper $\mathcal{C}$-semigroups, and $\rho(C) = 0$.
- `Papers.arxiv_2409_02299.quasiElasticity_eq_one_of_dim_le_one`,
  `Papers.arxiv_2409_02299.diagRayCone`, `Papers.arxiv_2409_02299.dim_diagRayCone`,
  `Papers.arxiv_2409_02299.bddAbove_quasiElasticity_top_fin_one`,
  `Papers.arxiv_2409_02299.bddAbove_quasiElasticity_diagRayCone`,
  `Papers.arxiv_2409_02299.infinite_compl_shiftedConeUnion_fin_two`: 1-dimensional rigidity
  showing $\rho(S) = 1$ for every proper $\mathcal{C}$-semigroup when $\dim C \le 1$, concrete
  1-dimensional cones $\mathbb{N}$ and $\mathbb{N}(1,1) \subseteq \mathbb{N}^2$, and infinite
  complement of the union formula in $\mathbb{N}^2$.
- `Papers.arxiv_2409_02299.twoRaySemigroup`,
  `Papers.arxiv_2409_02299.exists_seq_tendsto_quasiElasticity_atTop`,
  `Papers.arxiv_2409_02299.not_bddAbove_quasiElasticity_of_two_le_dim`,
  `Papers.arxiv_2409_02299.not_bddAbove_quasiElasticity_iff_two_le_dim`: explicit two-ray
  construction proving unboundedness of $\rho$ and $\lim_{k \to \infty} \rho(S_k) = \infty$
  precisely when $2 \le \dim C$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2409.02299v1`), Section 3
(`s:pesos`, lines 176--239):
- Weight sets, weight planes $\Pi_t$, and $W(S)$ (lines 183--199): `weightSet`, `weightPlane`,
  `associatedWeightSet`, `zero_mem_associatedWeightSet`, `not_bddAbove_associatedWeightSet`,
  `finite_compl_associatedWeightSet_of_dim_eq`.
- Example 3 (lines 200--204): `associatedWeightSet_exampleOneSemigroup`,
  `not_addClosed_associatedWeightSet_exampleOne`,
  `not_exists_numericalSemigroup_associatedWeightSet_exampleOne`.
- Quasi-elasticity $\rho(S)$, Proposition 4, and Corollary 1 (lines 206--238): `quasiElasticity`,
  `exists_seq_tendsto_quasiElasticity_atTop`, `not_bddAbove_quasiElasticity_of_two_le_dim`,
  `not_bddAbove_quasiElasticity_all_of_two_le_dim`,
  `not_bddAbove_quasiElasticity_iff_two_le_dim`.

## Formalization Notes

In `template.tex` (`arXiv:2409.02299v1`), Section 3 (`s:pesos`):
1. Line 190 defines $x \in W \iff S \cap \Pi_x \neq \emptyset \text{ \& }
   S \cap \Pi_x \cap \mathfrak{F} = \emptyset$.
   Because $\mathfrak{F}(S) \subseteq \mathcal{H}(S) = \mathcal{C} \setminus S$, the intersection
   $S \cap \Pi_x \cap \mathfrak{F}(S)$ is identically empty
   (`inter_weightPlane_inter_frobeniusSet_eq_empty`). On Example 3, the literal condition gives
   $\mathbb{N}$ (`literalWeightSet_exampleOneSemigroup_eq_univ`) rather than
   $\mathbb{N} \setminus \{4\}$, whereas replacing the second condition by
   $\Pi_x \cap \mathfrak{F}(S) = \emptyset$ matches the intended set `associatedWeightSet` and
   yields $\mathbb{N} \setminus \{4\}$ (`associatedWeightSet_exampleOneSemigroup`).
2. Proposition 4 and Corollary 1 (lines 212--238) omit the hypothesis $2 \le \dim \mathcal{C}$:
   whenever $\dim \mathcal{C} \le 1$, every proper $\mathcal{C}$-semigroup has a singleton
   Frobenius set and $\rho(S) = 1$ (`quasiElasticity_eq_one_of_dim_le_one`), so $\rho$ is bounded
   above by $1$ on both $\mathbb{N}$ (`bddAbove_quasiElasticity_top_fin_one`) and the diagonal ray
   in $\mathbb{N}^2$ (`bddAbove_quasiElasticity_diagRayCone`). The sharp necessary and sufficient
   condition for unboundedness of $\rho$ is $2 \le \dim \mathcal{C}$
   (`not_bddAbove_quasiElasticity_iff_two_le_dim`). In addition, the union
   $(\mathcal{C}_1 \setminus \{f_1\}) \cup (\mathcal{C}_3 \setminus \{f_3\})$ in line 219 omits
   $0$ and boundary rays and therefore has infinite complement in $\mathbb{N}^2$
   (`infinite_compl_shiftedConeUnion_fin_two`); the construction `twoRaySemigroup` perturbs along
   two distinct extremal rays of $\mathcal{C}$ to obtain genuine $\mathcal{C}$-semigroups with
   $\rho(S_k) \to \infty$.
-/

@[expose] public section

namespace Papers.arxiv_2409_02299

/-! ### Private Coordinate and Order Helpers -/

section Helpers

private lemma fin2_eq_iff {x : Fin 2 → ℕ} {c₀ c₁ : ℕ} :
    x = ![c₀, c₁] ↔ x 0 = c₀ ∧ x 1 = c₁ := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h₀, h₁⟩; ext i; fin_cases i <;> simp [h₀, h₁]

private lemma fin2_ne_iff {x : Fin 2 → ℕ} {c₀ c₁ : ℕ} :
    x ≠ ![c₀, c₁] ↔ ¬ (x 0 = c₀ ∧ x 1 = c₁) :=
  not_congr fin2_eq_iff

private lemma sSup_pair_nat (a b : ℕ) : sSup ({a, b} : Set ℕ) = max a b := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.insert_nonempty a {b}) fun x hx ↦ ?_
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · rw [Set.mem_singleton_iff.mp hx]
      exact le_max_right _ _
  · exact max_le
      (le_csSup (Set.Finite.bddAbove ((Set.finite_singleton b).insert a)) (Set.mem_insert a _))
      (le_csSup (Set.Finite.bddAbove ((Set.finite_singleton b).insert a))
        (Set.mem_insert_of_mem a rfl))

private lemma sInf_pair_nat (a b : ℕ) : sInf ({a, b} : Set ℕ) = min a b := by
  refine le_antisymm ?_ ?_
  · exact le_min (Nat.sInf_le (Set.mem_insert a _))
      (Nat.sInf_le (Set.mem_insert_of_mem a rfl))
  · refine le_csInf (Set.insert_nonempty a {b}) fun x hx ↦ ?_
    rcases hx with rfl | hx
    · exact min_le_left _ _
    · rw [Set.mem_singleton_iff.mp hx]
      exact min_le_right _ _

end Helpers

/-! ### Weight Sets, Weight Planes $\Pi_t$, and Associated Set $W(S)$ -/

section WeightSets

/-- The coordinate weight image $w(A) = \{w(a) \mid a \in A\} \subseteq \mathbb{N}$ of a subset
`A ⊆ Fin p → ℕ`. -/
def weightSet {p : ℕ} (A : Set (Fin p → ℕ)) : Set ℕ :=
  coordWeight '' A

lemma weightSet_def {p : ℕ} (A : Set (Fin p → ℕ)) : weightSet A = coordWeight '' A := rfl

@[simp, grind =]
lemma mem_weightSet_iff {p : ℕ} {A : Set (Fin p → ℕ)} {n : ℕ} :
    n ∈ weightSet A ↔ ∃ x ∈ A, coordWeight x = n := Iff.rfl

@[simp]
theorem weightSet_empty {p : ℕ} : weightSet (∅ : Set (Fin p → ℕ)) = ∅ :=
  Set.image_empty coordWeight

@[simp]
theorem weightSet_singleton {p : ℕ} (x : Fin p → ℕ) :
    weightSet ({x} : Set (Fin p → ℕ)) = {coordWeight x} :=
  Set.image_singleton

/-- Finiteness of `A` implies finiteness of its coordinate weight set `weightSet A`. -/
theorem finite_weightSet {p : ℕ} {A : Set (Fin p → ℕ)} (hA : A.Finite) : (weightSet A).Finite :=
  hA.image coordWeight

/-- Nonemptiness of `weightSet A` is equivalent to nonemptiness of `A`. -/
theorem nonempty_weightSet_iff {p : ℕ} {A : Set (Fin p → ℕ)} :
    (weightSet A).Nonempty ↔ A.Nonempty :=
  Set.image_nonempty

/-- The coordinate weight plane $\Pi_t = \{x \in \mathbb{N}^p \mid w(x) = t\}$. -/
def weightPlane (p t : ℕ) : Set (Fin p → ℕ) :=
  {x : Fin p → ℕ | coordWeight x = t}

lemma weightPlane_def (p t : ℕ) :
    weightPlane p t = {x : Fin p → ℕ | coordWeight x = t} := rfl

@[simp, grind =]
lemma mem_weightPlane_iff {p t : ℕ} {x : Fin p → ℕ} :
    x ∈ weightPlane p t ↔ coordWeight x = t := Iff.rfl

/-- Every coordinate weight plane `weightPlane p t` in `Fin p → ℕ` is finite. -/
theorem finite_weightPlane (p t : ℕ) : (weightPlane p t).Finite :=
  (finite_coordWeight_le p t).subset fun _ hx ↦ le_of_eq (mem_weightPlane_iff.mp hx)

/-- The associated weight set $W(S)$ of an additive submonoid `S` relative to an ambient cone `C`,
consisting of all weights `t : ℕ` for which `S` intersects `weightPlane p t` and `weightPlane p t`
is disjoint from `frobeniusSet C S`. -/
def associatedWeightSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set ℕ :=
  {t : ℕ | ((S : Set (Fin p → ℕ)) ∩ weightPlane p t).Nonempty ∧
    Disjoint (weightPlane p t) (frobeniusSet C S)}

lemma associatedWeightSet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    associatedWeightSet C S =
      {t : ℕ | ((S : Set (Fin p → ℕ)) ∩ weightPlane p t).Nonempty ∧
        Disjoint (weightPlane p t) (frobeniusSet C S)} := rfl

@[simp, grind =]
lemma mem_associatedWeightSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {t : ℕ} :
    t ∈ associatedWeightSet C S ↔
      ((S : Set (Fin p → ℕ)) ∩ weightPlane p t).Nonempty ∧
        Disjoint (weightPlane p t) (frobeniusSet C S) := Iff.rfl

/-- Set-intersection characterization of `associatedWeightSet C S`. -/
theorem mem_associatedWeightSet_iff_inter_eq_empty {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {t : ℕ} :
    t ∈ associatedWeightSet C S ↔
      (S : Set (Fin p → ℕ)) ∩ weightPlane p t ≠ ∅ ∧
        weightPlane p t ∩ frobeniusSet C S = ∅ := by
  rw [mem_associatedWeightSet_iff, Set.nonempty_iff_ne_empty, Set.disjoint_iff_inter_eq_empty]

/-- Weight-set characterization of `associatedWeightSet C S`: `t` lies in `associatedWeightSet C S`
if and only if `t` belongs to `weightSet S` and not to `weightSet (frobeniusSet C S)`. -/
theorem mem_associatedWeightSet_iff_mem_weightSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {t : ℕ} :
    t ∈ associatedWeightSet C S ↔
      t ∈ weightSet (S : Set (Fin p → ℕ)) ∧ t ∉ weightSet (frobeniusSet C S) := by
  rw [mem_associatedWeightSet_iff, Set.disjoint_left]
  constructor
  · rintro ⟨⟨x, hxS, hxt⟩, hdisj⟩
    refine ⟨⟨x, hxS, mem_weightPlane_iff.mp hxt⟩, ?_⟩
    rintro ⟨f, hf, rfl⟩
    exact hdisj (mem_weightPlane_iff.mpr rfl) hf
  · rintro ⟨⟨x, hxS, rfl⟩, hnot⟩
    refine ⟨⟨x, hxS, mem_weightPlane_iff.mpr rfl⟩, fun y hy hfy ↦ ?_⟩
    exact hnot ⟨y, hfy, mem_weightPlane_iff.mp hy⟩

/-- Because every Frobenius element lies in `gapSet C S`, the triple intersection
`S ∩ weightPlane p t ∩ frobeniusSet C S` is always empty. -/
theorem inter_weightPlane_inter_frobeniusSet_eq_empty {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (t : ℕ) : (S : Set (Fin p → ℕ)) ∩ weightPlane p t ∩ frobeniusSet C S = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hxS, -⟩ hxf
  exact (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet C S hxf)).2 hxS

/-- Under the literal triple-intersection condition `S ∩ Π_t ∩ F = ∅`, the weight set associated to
`exampleOneSemigroup` equals `Set.univ` rather than `{n : ℕ | n ≠ 4}`. -/
theorem literalWeightSet_exampleOneSemigroup_eq_univ :
    {t : ℕ | ((exampleOneSemigroup : Set (Fin 2 → ℕ)) ∩ weightPlane 2 t).Nonempty ∧
      (exampleOneSemigroup : Set (Fin 2 → ℕ)) ∩ weightPlane 2 t ∩
        frobeniusSet diagCone exampleOneSemigroup = ∅} = Set.univ := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨⟨![t, 0], ?_, ?_⟩, inter_weightPlane_inter_frobeniusSet_eq_empty _ _ t⟩
  · rw [SetLike.mem_coe, mem_exampleOneSemigroup_iff, mem_diagCone_iff, fin2_ne_iff, fin2_ne_iff]
    simp
  · rw [mem_weightPlane_iff, coordWeight_apply]
    simp

/-- Zero always belongs to `associatedWeightSet C S`. -/
theorem zero_mem_associatedWeightSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    0 ∈ associatedWeightSet C S := by
  rw [mem_associatedWeightSet_iff, Set.disjoint_left]
  refine ⟨⟨0, S.zero_mem, mem_weightPlane_iff.mpr (map_zero coordWeight)⟩, fun x hx hxf ↦ ?_⟩
  have hx0 : x = 0 := coordWeight_eq_zero_iff.mp (mem_weightPlane_iff.mp hx)
  exact (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet C S hxf)).2 (hx0 ▸ S.zero_mem)

/-- For every `C`-semigroup `S` in a nontrivial cone `C ≠ ⊥`, the associated weight set
`associatedWeightSet C S` is unbounded above. -/
theorem not_bddAbove_associatedWeightSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hC_ne : C ≠ ⊥) : ¬ BddAbove (associatedWeightSet C S) := by
  classical
  have hex_c : ∃ c ∈ C, c ≠ 0 := by
    by_contra! hall
    apply hC_ne
    rw [eq_bot_iff]
    intro c hc
    exact AddSubmonoid.mem_bot.mpr (hall c hc)
  obtain ⟨c, hcC, hc0⟩ := hex_c
  have hwc : 0 < coordWeight c := coordWeight_pos_iff.mpr hc0
  let M : ℕ := hS.finite_gapSet.toFinset.sup coordWeight
  intro ⟨B, hB⟩
  let k : ℕ := max M B + 1
  have hkc_mem : k • c ∈ C := C.nsmul_mem hcC k
  have hwt_kc : coordWeight (k • c) = k * coordWeight c := by
    rw [map_nsmul, smul_eq_mul]
  have hM_lt : M < k * coordWeight c := by
    have hk_gt : M < k := by omega
    have hmul : k ≤ k * coordWeight c := Nat.le_mul_of_pos_right k hwc
    omega
  have hkc_S : k • c ∈ S := by
    by_contra hkc_notS
    have hgap : k • c ∈ gapSet C S := mem_gapSet_iff.mpr ⟨hkc_mem, hkc_notS⟩
    have hle : coordWeight (k • c) ≤ M :=
      Finset.le_sup (f := coordWeight) (hS.finite_gapSet.mem_toFinset.mpr hgap)
    omega
  have hmem_W : k * coordWeight c ∈ associatedWeightSet C S := by
    rw [mem_associatedWeightSet_iff_mem_weightSet]
    refine ⟨⟨k • c, hkc_S, hwt_kc⟩, ?_⟩
    rintro ⟨f, hf, hwf⟩
    have hfgap : f ∈ gapSet C S := frobeniusSet_subset_gapSet C S hf
    have hle : coordWeight f ≤ M :=
      Finset.le_sup (f := coordWeight) (hS.finite_gapSet.mem_toFinset.mpr hfgap)
    omega
  have hle_B : k * coordWeight c ≤ B := hB hmem_W
  have hlt_B : B < k * coordWeight c :=
    lt_of_lt_of_le (by omega : B < k) (Nat.le_mul_of_pos_right k hwc)
  omega

private lemma span_natToRat_eq_top_of_dim_eq {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hdim : AffineAddMonoid.dim C = p) :
    Submodule.span ℚ (natToRat p '' (C : Set (Fin p → ℕ))) = ⊤ := by
  classical
  let _ : IsAffineAddMonoid C := hC.isAffineAddMonoid
  let W : Submodule ℚ (Fin p → ℚ) := Submodule.span ℚ (natToRat p '' (C : Set (Fin p → ℕ)))
  let φ : C →+ W :=
    { toFun := fun x ↦ ⟨natToRat p x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero (natToRat p))
      map_add' := fun a b ↦ Subtype.ext (map_add (natToRat p) a.1 b.1) }
  let ψ : Algebra.GrothendieckAddGroup C →ₗ[ℤ] W :=
    (Algebra.GrothendieckAddGroup.lift φ).toIntLinearMap
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_of_sub_of z
    have hfa : ψ (Algebra.GrothendieckAddGroup.of a) = φ a :=
      DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.left_inv φ) a
    have hfb : ψ (Algebra.GrothendieckAddGroup.of b) = φ b :=
      DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.left_inv φ) b
    rw [map_sub, hfa, hfb, sub_eq_zero] at hz
    have hab : a = b :=
      Subtype.ext (natToRat_injective p (congrArg Subtype.val hz))
    rw [hab, sub_self]
  let b : Module.Basis (Fin (AffineAddMonoid.dim C)) ℤ (Algebra.GrothendieckAddGroup C) :=
    Module.finBasis ℤ (Algebra.GrothendieckAddGroup C)
  let v : Fin (AffineAddMonoid.dim C) → W := fun i ↦ ψ (b i)
  have hv_indep : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let D : ℕ := ∏ j : Fin (AffineAddMonoid.dim C), (g j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (g j).den_pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let m : Fin (AffineAddMonoid.dim C) → ℕ := fun j ↦
      ∏ k ∈ Finset.univ.erase j, (g k).den
    let z : Fin (AffineAddMonoid.dim C) → ℤ := fun j ↦ (g j).num * (m j : ℤ)
    have hzg : ∀ j, (z j : ℚ) = (D : ℚ) * g j := fun j ↦ by
      have hm : m j * (g j).den = D :=
        Finset.prod_erase_mul Finset.univ (fun k ↦ (g k).den) (Finset.mem_univ j)
      have hD_eq : (D : ℚ) = (g j).den * (m j : ℚ) := by
        exact_mod_cast hm.symm.trans (mul_comm _ _)
      dsimp only [z]
      push_cast
      rw [hD_eq]
      calc
        ((g j).num : ℚ) * (m j : ℚ) = (g j * (g j).den) * (m j : ℚ) := by
          rw [Rat.mul_den_eq_num]
        _ = ((g j).den : ℚ) * (m j : ℚ) * g j := by ring
    have hsum_z : ψ (∑ j, z j • b j) = 0 := by
      have hmap : ψ (∑ j, z j • b j) = ∑ j, z j • v j := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact map_zsmul ψ (z j) (b j)
      rw [hmap]
      have hsmul : (∑ j, z j • v j) = (D : ℚ) • ∑ j, g j • v j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, ← hzg j, ← Int.cast_smul_eq_zsmul ℚ]
      rw [hsmul, hg, smul_zero]
    have hsum_b : ∑ j, z j • b j = 0 := hψ_inj (hsum_z.trans (map_zero ψ).symm)
    have hzi : z i = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) z hsum_b i
    have hmul0 : (D : ℚ) * g i = 0 := by rw [← hzg i, hzi, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
  have hle_rank : p ≤ Module.finrank ℚ W := by
    simpa [hdim] using hv_indep.fintype_card_le_finrank
  have hge_rank : Module.finrank ℚ W ≤ p :=
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun ℚ)
  have heq_rank : Module.finrank ℚ W = Module.finrank ℚ (Fin p → ℚ) := by
    rw [Module.finrank_fin_fun ℚ]
    exact le_antisymm hge_rank hle_rank
  exact Submodule.eq_top_of_finrank_eq heq_rank

private lemma mem_span_eq_sub_hull {V : Type*} [AddCommGroup V] [Module ℚ V] {s : Set V} {x : V}
    (hx : x ∈ Submodule.span ℚ s) :
    ∃ u ∈ PointedCone.hull ℚ s, ∃ v ∈ PointedCone.hull ℚ s, x = u - v := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨y, PointedCone.subset_hull hy, 0, Submodule.zero_mem _, (sub_zero y).symm⟩
  | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, (sub_zero 0).symm⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := ihx
    obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := ihy
    refine ⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂, v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, ?_⟩
    abel
  | smul c _ _ ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := ih
    rcases le_total 0 c with hc | hc
    · refine ⟨c • u, PointedCone.smul_mem _ hc hu, c • v, PointedCone.smul_mem _ hc hv, ?_⟩
      rw [smul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      refine ⟨(-c) • v, PointedCone.smul_mem _ hnc hv, (-c) • u, PointedCone.smul_mem _ hnc hu, ?_⟩
      rw [neg_smul, neg_smul, sub_neg_eq_add, smul_sub]
      abel

private lemma exists_nat_smul_eq_natToRat_of_mem_rationalCone {p : ℕ}
    {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerPolyhedralCone C) {u : Fin p → ℚ}
    (hu : u ∈ rationalCone C) :
    ∃ (D : ℕ) (x : Fin p → ℕ), 0 < D ∧ x ∈ C ∧ (D : ℚ) • u = natToRat p x := by
  have hnonneg : ∀ i, 0 ≤ u i := hC.nonneg_rationalCone u hu
  let D : ℕ := ∏ i : Fin p, (u i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (u i).den_pos
  choose m hm using fun i : Fin p ↦
    Finset.dvd_prod_of_mem (fun j ↦ (u j).den) (Finset.mem_univ i)
  let x : Fin p → ℕ := fun i ↦ (u i).num.toNat * m i
  have hDx : (D : ℚ) • u = natToRat p x := by
    ext i
    have hnum : ((u i).num.toNat : ℚ) = (u i).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hnonneg i))
    have hD_eq : (D : ℚ) = ((u i).den : ℚ) * (m i : ℚ) := by exact_mod_cast hm i
    change (D : ℚ) * u i = (((u i).num.toNat * m i : ℕ) : ℚ)
    calc
      (D : ℚ) * u i = (u i * (u i).den) * (m i : ℚ) := by rw [hD_eq]; ring
      _ = (u i).num * (m i : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((u i).num.toNat * m i : ℕ) : ℚ) := by rw [← hnum]; push_cast; rfl
  have hx_lat : x ∈ (rationalCone C).latticePoints (natToRat p) := by
    rw [PointedCone.mem_latticePoints, ← hDx]
    exact PointedCone.smul_mem _ (Nat.cast_nonneg D) hu
  have hxC : x ∈ C := by
    rwa [← (isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).2]
  exact ⟨D, x, hD, hxC, hDx⟩

/-- For a full-dimensional integer polyhedral cone (`1 ≤ p` and `AffineAddMonoid.dim C = p`), the
complement of `associatedWeightSet C S` in `ℕ` is finite for every `C`-semigroup `S`. -/
theorem finite_compl_associatedWeightSet_of_dim_eq {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hp : 1 ≤ p) (hS : IsCSemigroup C S) (hdim : AffineAddMonoid.dim C = p) :
    (associatedWeightSet C S)ᶜ.Finite := by
  classical
  have hC := hS.isIntegerPolyhedralCone
  let i₀ : Fin p := ⟨0, hp⟩
  let e₀ : Fin p → ℕ := Pi.single i₀ 1
  have he₀_rat : natToRat p e₀ = Pi.single i₀ (1 : ℚ) := by
    ext j
    simp [e₀, Pi.single_apply]
  have hspan : Submodule.span ℚ (natToRat p '' (C : Set (Fin p → ℕ))) = ⊤ :=
    span_natToRat_eq_top_of_dim_eq hC hdim
  have he₀_span : Pi.single i₀ (1 : ℚ) ∈ Submodule.span ℚ (natToRat p '' (C : Set (Fin p → ℕ))) :=
    hspan ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := mem_span_eq_sub_hull he₀_span
  have huC : u ∈ rationalCone C := by rwa [rationalCone_def]
  have hvC : v ∈ rationalCone C := by rwa [rationalCone_def]
  obtain ⟨D₁, x₁, hD₁, hx₁C, hDx₁⟩ := exists_nat_smul_eq_natToRat_of_mem_rationalCone hC huC
  obtain ⟨D₂, x₂, hD₂, hx₂C, hDx₂⟩ := exists_nat_smul_eq_natToRat_of_mem_rationalCone hC hvC
  let D : ℕ := D₁ * D₂
  have hD : 0 < D := Nat.mul_pos hD₁ hD₂
  let x : Fin p → ℕ := D₂ • x₁
  let y : Fin p → ℕ := D₁ • x₂
  have hxC : x ∈ C := C.nsmul_mem hx₁C D₂
  have hyC : y ∈ C := C.nsmul_mem hx₂C D₁
  have hx_eq : x = y + D • e₀ := by
    refine natToRat_injective p ?_
    have hx_rat : natToRat p x = (D : ℚ) • u := by
      dsimp only [x, D]
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← hDx₁, smul_smul, mul_comm (D₂ : ℚ) (D₁ : ℚ)]
      push_cast; rfl
    have hy_rat : natToRat p y = (D : ℚ) • v := by
      dsimp only [y, D]
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← hDx₂, smul_smul]
      push_cast; rfl
    have hu_eq : u = Pi.single i₀ (1 : ℚ) + v := eq_add_of_sub_eq huv.symm
    calc
      natToRat p x = (D : ℚ) • u := hx_rat
      _ = (D : ℚ) • (Pi.single i₀ (1 : ℚ) + v) := by rw [hu_eq]
      _ = (D : ℚ) • v + (D : ℚ) • Pi.single i₀ (1 : ℚ) := by rw [smul_add, add_comm]
      _ = natToRat p y + (D : ℚ) • natToRat p e₀ := by rw [hy_rat, he₀_rat]
      _ = natToRat p y + natToRat p (D • e₀) := by
        congr 1; rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
      _ = natToRat p (y + D • e₀) := (map_add _ _ _).symm
  let y' : Fin p → ℕ := y + e₀
  have hy'C : y' ∈ C := by
    have hy_split : D • y = (D - 1) • y + y := by
      rw [← succ_nsmul, Nat.sub_add_cancel hD]
    have hD_mul : D • y' = (D - 1) • y + x := by
      dsimp only [y']
      rw [smul_add, hx_eq, ← add_assoc, ← hy_split]
    have hD_mem : D • y' ∈ (rationalCone C).latticePoints (natToRat p) := by
      rw [(isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).2, hD_mul]
      exact C.add_mem (C.nsmul_mem hyC (D - 1)) hxC
    rw [← (isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).2]
    exact ((rationalCone C).nsmul_mem_latticePoints_iff (natToRat p) hD y').mp hD_mem
  have hwt_e₀ : coordWeight e₀ = 1 := by
    simp [e₀, coordWeight_apply]
  have hwt_y' : coordWeight y' = coordWeight y + 1 := by
    simp [y', map_add, hwt_e₀]
  let M : ℕ := hS.finite_gapSet.toFinset.sup coordWeight
  have hM_S : ∀ z ∈ C, M < coordWeight z → z ∈ S := fun z hzC hzM ↦ by
    by_contra hzS
    have hle : coordWeight z ≤ M :=
      Finset.le_sup (f := coordWeight) (hS.finite_gapSet.mem_toFinset.mpr ⟨hzC, hzS⟩)
    omega
  have hM_not_frob : ∀ n : ℕ, M < n → n ∉ weightSet (frobeniusSet C S) := by
    rintro n hn ⟨f, hf, rfl⟩
    have hle : coordWeight f ≤ M :=
      Finset.le_sup (f := coordWeight)
        (hS.finite_gapSet.mem_toFinset.mpr (frobeniusSet_subset_gapSet C S hf))
    omega
  let w : ℕ := coordWeight y
  have hwt_y'_w : coordWeight y' = w + 1 := hwt_y'
  by_cases hw0 : w = 0
  · refine (Set.finite_Iio (M + 1)).subset fun n hn ↦ ?_
    rw [Set.mem_compl_iff, mem_associatedWeightSet_iff_mem_weightSet] at hn
    rw [Set.mem_Iio]
    by_contra! hge
    apply hn
    refine ⟨⟨n • y', hM_S (n • y') (C.nsmul_mem hy'C n) ?_, ?_⟩, hM_not_frob n (by omega)⟩
    · rw [map_nsmul, smul_eq_mul, hwt_y'_w, hw0]; omega
    · rw [map_nsmul, smul_eq_mul, hwt_y'_w, hw0]; omega
  · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
    let Q : ℕ := max w (M + 1)
    refine (Set.finite_Iio (Q * w)).subset fun n hn ↦ ?_
    rw [Set.mem_compl_iff, mem_associatedWeightSet_iff_mem_weightSet] at hn
    rw [Set.mem_Iio]
    by_contra! hge
    let q : ℕ := n / w
    let r : ℕ := n % w
    have hr_lt : r < w := Nat.mod_lt n hw_pos
    have hqr : q * w + r = n := by
      dsimp only [q, r]
      rw [mul_comm, Nat.div_add_mod]
    have hQ_le_q : Q ≤ q := (Nat.le_div_iff_mul_le hw_pos).mpr hge
    have hr_le_q : r ≤ q := by omega
    have hM_lt_n : M < n := by
      have h1 : M + 1 ≤ q := le_trans (le_max_right w (M + 1)) hQ_le_q
      have h2 : q ≤ q * w := Nat.le_mul_of_pos_right q hw_pos
      omega
    let z : Fin p → ℕ := (q - r) • y + r • y'
    have hzC : z ∈ C := C.add_mem (C.nsmul_mem hyC (q - r)) (C.nsmul_mem hy'C r)
    have hwt_z : coordWeight z = n := by
      have hwt_y : coordWeight y = w := rfl
      have hsum_z : coordWeight z = (q - r) * w + r * (w + 1) := by
        calc
          coordWeight z = (q - r) * coordWeight y + r * coordWeight y' := by
            dsimp only [z]
            rw [map_add, map_nsmul coordWeight (q - r) y, map_nsmul coordWeight r y',
              smul_eq_mul, smul_eq_mul]
          _ = (q - r) * w + r * (w + 1) := by rw [hwt_y, hwt_y'_w]
      have hmul : (q - r) * w + r * w = q * w := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hr_le_q]
      linarith
    apply hn
    exact ⟨⟨z, hM_S z hzC (hwt_z ▸ hM_lt_n), hwt_z⟩, hM_not_frob n hM_lt_n⟩

/-- Exact evaluation of `associatedWeightSet` on `exampleOneSemigroup`:
`associatedWeightSet diagCone exampleOneSemigroup = {n : ℕ | n ≠ 4}`. -/
theorem associatedWeightSet_exampleOneSemigroup :
    associatedWeightSet diagCone exampleOneSemigroup = {n : ℕ | n ≠ 4} := by
  ext t
  rw [mem_associatedWeightSet_iff_mem_weightSet, frobeniusSet_exampleOneSemigroup,
    weightSet_singleton]
  have hwt22 : coordWeight (![2, 2] : Fin 2 → ℕ) = 4 := by simp [coordWeight_apply]
  rw [hwt22, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.2, fun ht4 ↦ ⟨⟨![t, 0], ?_, ?_⟩, ht4⟩⟩
  · rw [SetLike.mem_coe, mem_exampleOneSemigroup_iff, mem_diagCone_iff, fin2_ne_iff, fin2_ne_iff]
    simp
  · simp [coordWeight_apply]

/-- `associatedWeightSet diagCone exampleOneSemigroup` is not closed under addition: `2` belongs to
it, while `2 + 2 = 4` does not. -/
theorem not_addClosed_associatedWeightSet_exampleOne :
    2 ∈ associatedWeightSet diagCone exampleOneSemigroup ∧
      2 + 2 ∉ associatedWeightSet diagCone exampleOneSemigroup := by
  rw [associatedWeightSet_exampleOneSemigroup]
  norm_num

/-- In general, `associatedWeightSet C S` is not the carrier of any additive submonoid (in
particular, not a numerical semigroup), as witnessed by `exampleOneSemigroup`. -/
theorem not_exists_numericalSemigroup_associatedWeightSet_exampleOne :
    ¬ ∃ T : AddSubmonoid ℕ,
      (T : Set ℕ) = associatedWeightSet diagCone exampleOneSemigroup := by
  rintro ⟨T, hT⟩
  have h2 : 2 ∈ T := by
    rw [← SetLike.mem_coe, hT]
    exact not_addClosed_associatedWeightSet_exampleOne.1
  have h4 : 2 + 2 ∈ T := T.add_mem h2 h2
  rw [← SetLike.mem_coe, hT] at h4
  exact not_addClosed_associatedWeightSet_exampleOne.2 h4

end WeightSets

/-! ### Quasi-Elasticity $\rho(S)$ and Totalized-Value Guards -/

section QuasiElasticity

/-- The quasi-elasticity $\rho(S) = \max w(\mathfrak{F}(S)) / \min w(\mathfrak{F}(S))$ of an
additive submonoid `S` relative to an ambient cone `C`, returning `0` in `ℝ` when `S = C`. -/
noncomputable def quasiElasticity {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : ℝ :=
  ((sSup (weightSet (frobeniusSet C S)) : ℕ) : ℝ) /
    ((sInf (weightSet (frobeniusSet C S)) : ℕ) : ℝ)

lemma quasiElasticity_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    quasiElasticity C S =
      ((sSup (weightSet (frobeniusSet C S)) : ℕ) : ℝ) /
        ((sInf (weightSet (frobeniusSet C S)) : ℕ) : ℝ) :=
  rfl

/-- For every proper `C`-semigroup `S ≠ C`, the weight set `weightSet (frobeniusSet C S)` is
nonempty. -/
theorem nonempty_weightSet_frobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hne : S ≠ C) :
    (weightSet (frobeniusSet C S)).Nonempty :=
  nonempty_weightSet_iff.mpr (hS.frobeniusSet_nonempty_iff.mpr hne)

/-- For every `C`-semigroup `S`, the weight set `weightSet (frobeniusSet C S)` is finite. -/
theorem finite_weightSet_frobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) :
    (weightSet (frobeniusSet C S)).Finite :=
  finite_weightSet hS.finite_frobeniusSet

/-- For every proper `C`-semigroup `S ≠ C`, `sInf (weightSet (frobeniusSet C S))` belongs to
`weightSet (frobeniusSet C S)`. -/
theorem sInf_mem_weightSet_frobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hne : S ≠ C) :
    sInf (weightSet (frobeniusSet C S)) ∈ weightSet (frobeniusSet C S) :=
  Nat.sInf_mem (nonempty_weightSet_frobeniusSet hS hne)

/-- For every proper `C`-semigroup `S ≠ C`, `sSup (weightSet (frobeniusSet C S))` belongs to
`weightSet (frobeniusSet C S)`. -/
theorem sSup_mem_weightSet_frobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hne : S ≠ C) :
    sSup (weightSet (frobeniusSet C S)) ∈ weightSet (frobeniusSet C S) := by
  let T : Finset ℕ := (finite_weightSet_frobeniusSet hS).toFinset
  have hT : T.Nonempty :=
    (finite_weightSet_frobeniusSet hS).toFinset_nonempty.mpr
      (nonempty_weightSet_frobeniusSet hS hne)
  have hsup : sSup (weightSet (frobeniusSet C S)) = T.max' hT := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (nonempty_weightSet_frobeniusSet hS hne) fun x hx ↦ ?_
      exact Finset.le_max' T x ((finite_weightSet_frobeniusSet hS).mem_toFinset.mpr hx)
    · exact le_csSup (finite_weightSet_frobeniusSet hS).bddAbove
        ((finite_weightSet_frobeniusSet hS).mem_toFinset.mp (Finset.max'_mem T hT))
  rw [hsup]
  exact (finite_weightSet_frobeniusSet hS).mem_toFinset.mp (Finset.max'_mem T hT)

/-- For every proper `C`-semigroup `S ≠ C`, the minimum coordinate weight of `frobeniusSet C S` is
strictly positive. -/
theorem pos_sInf_weightSet_frobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hne : S ≠ C) :
    0 < sInf (weightSet (frobeniusSet C S)) := by
  obtain ⟨f, hf, hwf⟩ := (mem_weightSet_iff.mp (sInf_mem_weightSet_frobeniusSet hS hne))
  have hf0 : f ≠ 0 := fun h ↦
    (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet C S hf)).2 (h ▸ S.zero_mem)
  rw [← hwf]
  exact coordWeight_pos_iff.mpr hf0

/-- Explicit finite maximum/minimum expression for `quasiElasticity C S` on every proper
`C`-semigroup `S ≠ C`. -/
theorem quasiElasticity_eq_max'_div_min' {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hne : S ≠ C) :
    let T : Finset ℕ := (finite_weightSet_frobeniusSet hS).toFinset
    let hT : T.Nonempty :=
      (finite_weightSet_frobeniusSet hS).toFinset_nonempty.mpr
        (nonempty_weightSet_frobeniusSet hS hne)
    quasiElasticity C S = (T.max' hT : ℝ) / (T.min' hT : ℝ) := by
  intro T hT
  have hsup : sSup (weightSet (frobeniusSet C S)) = T.max' hT := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (nonempty_weightSet_frobeniusSet hS hne) fun x hx ↦ ?_
      exact Finset.le_max' T x ((finite_weightSet_frobeniusSet hS).mem_toFinset.mpr hx)
    · exact le_csSup (finite_weightSet_frobeniusSet hS).bddAbove
        ((finite_weightSet_frobeniusSet hS).mem_toFinset.mp (Finset.max'_mem T hT))
  have hinf : sInf (weightSet (frobeniusSet C S)) = T.min' hT := by
    refine le_antisymm ?_ ?_
    · exact Nat.sInf_le ((finite_weightSet_frobeniusSet hS).mem_toFinset.mp (Finset.min'_mem T hT))
    · refine le_csInf (nonempty_weightSet_frobeniusSet hS hne) fun x hx ↦ ?_
      exact Finset.min'_le T x ((finite_weightSet_frobeniusSet hS).mem_toFinset.mpr hx)
  rw [quasiElasticity_def, hsup, hinf]

/-- Every proper `C`-semigroup `S ≠ C` has quasi-elasticity at least `1`. -/
theorem one_le_quasiElasticity {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hne : S ≠ C) : 1 ≤ quasiElasticity C S := by
  have hinf_pos : 0 < sInf (weightSet (frobeniusSet C S)) := pos_sInf_weightSet_frobeniusSet hS hne
  have hinf_le_sup : sInf (weightSet (frobeniusSet C S)) ≤ sSup (weightSet (frobeniusSet C S)) :=
    le_csSup (finite_weightSet_frobeniusSet hS).bddAbove (sInf_mem_weightSet_frobeniusSet hS hne)
  rw [quasiElasticity_def]
  exact (one_le_div (Nat.cast_pos.mpr hinf_pos)).mpr (Nat.cast_le.mpr hinf_le_sup)

/-- Totalized value of `quasiElasticity` on the ambient cone itself: `quasiElasticity C C = 0`. -/
@[simp]
theorem quasiElasticity_self {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    quasiElasticity C C = 0 := by
  rw [quasiElasticity_def, frobeniusSet_self, weightSet_empty, csSup_empty, Nat.sInf_empty,
    bot_eq_zero]
  norm_num

/-- Concrete evaluation: `exampleOneSemigroup` has quasi-elasticity `1`. -/
theorem quasiElasticity_exampleOneSemigroup :
    quasiElasticity diagCone exampleOneSemigroup = 1 := by
  rw [quasiElasticity_def, frobeniusSet_exampleOneSemigroup, weightSet_singleton]
  have hwt : coordWeight (![2, 2] : Fin 2 → ℕ) = 4 := by simp [coordWeight_apply]
  rw [hwt, csSup_singleton, csInf_singleton]
  norm_num

end QuasiElasticity

/-! ### One-Dimensional Rigidity and Counterexamples -/

section OneDimensionalCones

private lemma hull_singleton_smul_eq_local {E : Type*} [AddCommGroup E] [Module ℚ E]
    {u : E} {r : ℚ} (hr : 0 < r) : (ℚ ∙₊ (r • u)) = (ℚ ∙₊ u) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ rfl
    exact PointedCone.mem_hull_singleton.mpr ⟨r, hr.le, rfl⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact PointedCone.mem_hull_singleton.mpr ⟨r⁻¹, inv_nonneg.mpr hr.le, inv_smul_smul₀ hr.ne' u⟩

private lemma exists_generator_of_dim_le_one {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hdim : AffineAddMonoid.dim C ≤ 1) :
    ∃ v ∈ C, ∀ x ∈ C, ∃ n : ℕ, x = n • v := by
  by_cases hex : ∃ τ, IsExtremalRay C τ
  · obtain ⟨τ₀, hτ₀⟩ := hex
    have huniq : ∀ τ, IsExtremalRay C τ → τ = τ₀ := by
      intro τ hτ
      by_contra hne
      have h2 : 2 ≤ AffineAddMonoid.dim C :=
        (two_le_dim_iff_exists_ne_extremalRay hC).mpr ⟨τ, τ₀, hτ, hτ₀, hne⟩
      omega
    have hset :
        {u : Fin p → ℚ |
          ∃ (τ : AddSubmonoid (Fin p → ℕ)) (hτ : IsExtremalRay C τ),
            u = natToRat p (rayGenerator hC hτ)} =
          {natToRat p (rayGenerator hC hτ₀)} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, fun hu ↦ ⟨τ₀, hτ₀, hu⟩⟩
      rintro ⟨τ, hτ, rfl⟩
      have heq := huniq τ hτ
      subst heq
      rfl
    have hcone : rationalCone C = (ℚ ∙₊ natToRat p (rayGenerator hC hτ₀)) := by
      rw [rationalCone_eq_hull_extremalRays hC, hset]
    obtain ⟨u, -, -, hτ₀_eq⟩ := isExtremalRay_def C τ₀ |>.mp hτ₀
    have hv_mem : natToRat p (rayGenerator hC hτ₀) ∈ ℚ ∙₊ u :=
      PointedCone.mem_latticePoints.mp (hτ₀_eq ▸ rayGenerator_mem hC hτ₀)
    obtain ⟨r, hr0, hru⟩ := PointedCone.mem_hull_singleton.mp hv_mem
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h ↦ rayGenerator_ne_zero hC hτ₀
      (natToRat_injective p (by rw [← hru, ← h, zero_smul, map_zero]))
    have hhull : (ℚ ∙₊ natToRat p (rayGenerator hC hτ₀)) = (ℚ ∙₊ u) := by
      rw [← hru]; exact hull_singleton_smul_eq_local hr_pos
    have hC_eq : C = τ₀ := by
      rw [← (isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).2, hcone, hhull, hτ₀_eq]
    refine ⟨rayGenerator hC hτ₀, rayGenerator_mem_cone hC hτ₀, fun x hx ↦ ?_⟩
    rw [hC_eq] at hx
    exact (mem_extremalRay_iff hC hτ₀).mp hx
  · push Not at hex
    have hset :
        {u : Fin p → ℚ |
          ∃ (τ : AddSubmonoid (Fin p → ℕ)) (hτ : IsExtremalRay C τ),
            u = natToRat p (rayGenerator hC hτ)} = ∅ := by
      ext u; simp [hex]
    have hcone : rationalCone C = ⊥ := by
      rw [rationalCone_eq_hull_extremalRays hC, hset]
      exact Submodule.span_empty
    refine ⟨0, C.zero_mem, fun x hx ↦ ⟨0, ?_⟩⟩
    have hx_rat : natToRat p x = 0 :=
      (Submodule.mem_bot (R := Nonneg ℚ)).mp (hcone ▸ mem_rationalCone_of_mem hx)
    rw [zero_nsmul]
    exact natToRat_injective p (hx_rat.trans (map_zero _).symm)

/-- When the ambient integer polyhedral cone has Grothendieck dimension at most `1`, the Frobenius
set of any `C`-semigroup is a subsingleton. -/
theorem subsingleton_frobeniusSet_of_dim_le_one {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hdim : AffineAddMonoid.dim C ≤ 1) :
    (frobeniusSet C S).Subsingleton := by
  obtain ⟨v, hvC, hv_gen⟩ := exists_generator_of_dim_le_one hS.isIntegerPolyhedralCone hdim
  intro f₁ hf₁ f₂ hf₂
  obtain ⟨n₁, rfl⟩ := hv_gen f₁ (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet C S hf₁)).1
  obtain ⟨n₂, rfl⟩ := hv_gen f₂ (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet C S hf₂)).1
  rcases le_total n₁ n₂ with hle | hle
  · have hsum : n₁ • v + (n₂ - n₁) • v = n₂ • v := by
      rw [← add_nsmul, Nat.add_sub_of_le hle]
    have hleC : SemigroupLE C (n₁ • v) (n₂ • v) :=
      semigroupLE_iff.mpr ⟨(n₂ - n₁) • v, C.nsmul_mem hvC _, hsum⟩
    exact ((mem_frobeniusSet_iff.mp hf₁).2 (n₂ • v)
      (frobeniusSet_subset_gapSet C S hf₂) hleC).symm
  · have hsum : n₂ • v + (n₁ - n₂) • v = n₁ • v := by
      rw [← add_nsmul, Nat.add_sub_of_le hle]
    have hleC : SemigroupLE C (n₂ • v) (n₁ • v) :=
      semigroupLE_iff.mpr ⟨(n₁ - n₂) • v, C.nsmul_mem hvC _, hsum⟩
    exact (mem_frobeniusSet_iff.mp hf₂).2 (n₁ • v)
      (frobeniusSet_subset_gapSet C S hf₁) hleC

/-- Every proper `C`-semigroup inside a cone of Grothendieck dimension at most `1` has
quasi-elasticity equal to `1`. -/
theorem quasiElasticity_eq_one_of_dim_le_one {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hdim : AffineAddMonoid.dim C ≤ 1) (hne : S ≠ C) :
    quasiElasticity C S = 1 := by
  obtain ⟨f, hf⟩ := hS.frobeniusSet_nonempty_iff.mpr hne
  have hsub := subsingleton_frobeniusSet_of_dim_le_one hS hdim
  have hfrob : frobeniusSet C S = {f} := Set.Subsingleton.eq_singleton_of_mem hsub hf
  have hwt_pos : 0 < coordWeight f := by
    have hf0 : f ≠ 0 := fun h ↦
      (mem_gapSet_iff.mp (frobeniusSet_subset_gapSet C S hf)).2 (h ▸ S.zero_mem)
    exact coordWeight_pos_iff.mpr hf0
  rw [quasiElasticity_def, hfrob, weightSet_singleton, csSup_singleton, csInf_singleton]
  exact div_self (Nat.cast_ne_zero.mpr hwt_pos.ne')

/-- Every `C`-semigroup inside a cone of Grothendieck dimension at most `1` has quasi-elasticity at
most `1`. -/
theorem quasiElasticity_le_one_of_dim_le_one {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hdim : AffineAddMonoid.dim C ≤ 1) :
    quasiElasticity C S ≤ 1 := by
  by_cases hne : S = C
  · subst hne; simp
  · rw [quasiElasticity_eq_one_of_dim_le_one hS hdim hne]

/-- For every cone of Grothendieck dimension at most `1`, the set of quasi-elasticities of its
`C`-semigroups is bounded above (by `1`). -/
theorem bddAbove_quasiElasticity_of_dim_le_one {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hdim : AffineAddMonoid.dim C ≤ 1) :
    BddAbove {r : ℝ | ∃ S, IsCSemigroup C S ∧ r = quasiElasticity C S} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact quasiElasticity_le_one_of_dim_le_one hS hdim

/-- On the 1-dimensional cone `⊤ : AddSubmonoid (Fin 1 → ℕ)`, the set of quasi-elasticities is
bounded above. -/
theorem bddAbove_quasiElasticity_top_fin_one :
    BddAbove {r : ℝ | ∃ S, IsCSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) S ∧
      r = quasiElasticity ⊤ S} :=
  bddAbove_quasiElasticity_of_dim_le_one (by rw [dim_top_pi_nat 1])

/-- No sequence of `⊤`-semigroups in `Fin 1 → ℕ` has quasi-elasticity tending to infinity. -/
theorem not_exists_seq_tendsto_quasiElasticity_top_fin_one :
    ¬ ∃ S : ℕ → AddSubmonoid (Fin 1 → ℕ),
      (∀ k, IsCSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) (S k)) ∧
        Filter.Tendsto (fun k ↦ quasiElasticity ⊤ (S k)) Filter.atTop Filter.atTop := by
  rintro ⟨S, hS, ht⟩
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ht 2).exists
  have hle : quasiElasticity ⊤ (S k) ≤ 1 :=
    quasiElasticity_le_one_of_dim_le_one (hS k) (by rw [dim_top_pi_nat 1])
  linarith

/-- The one-dimensional diagonal ray cone `{(n, n) | n ∈ ℕ}` inside `Fin 2 → ℕ`. -/
def diagRayCone : AddSubmonoid (Fin 2 → ℕ) :=
  (PointedCone.hull ℚ ({natToRat 2 ![1, 1]} : Set (Fin 2 → ℚ))).latticePoints (natToRat 2)

lemma diagRayCone_def :
    diagRayCone =
      (PointedCone.hull ℚ ({natToRat 2 ![1, 1]} : Set (Fin 2 → ℚ))).latticePoints (natToRat 2) :=
  rfl

@[simp, grind =]
lemma mem_diagRayCone_iff {x : Fin 2 → ℕ} : x ∈ diagRayCone ↔ x 0 = x 1 := by
  constructor
  · intro hx
    rw [diagRayCone_def, PointedCone.mem_latticePoints] at hx
    obtain ⟨q, -, hqx⟩ := PointedCone.mem_hull_singleton.mp hx
    have h0 : (x 0 : ℚ) = q * 1 := by simpa using (congrFun hqx 0).symm
    have h1 : (x 1 : ℚ) = q * 1 := by simpa using (congrFun hqx 1).symm
    have h01 : (x 0 : ℚ) = (x 1 : ℚ) := by linarith
    exact Nat.cast_injective h01
  · intro hx
    rw [diagRayCone_def, PointedCone.mem_latticePoints]
    refine PointedCone.mem_hull_singleton.mpr ⟨(x 0 : ℚ), Nat.cast_nonneg _, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
    · simp [hx]

/-- `diagRayCone` is an integer polyhedral cone in `Fin 2 → ℕ`. -/
theorem isIntegerPolyhedralCone_diagRayCone : IsIntegerPolyhedralCone diagRayCone := by
  classical
  let G : Finset (Fin 2 → ℕ) := {![1, 1]}
  have hset : (↑(G.image (natToRat 2)) : Set (Fin 2 → ℚ)) = {natToRat 2 ![1, 1]} := by
    simp [G]
  rw [diagRayCone_def, ← hset]
  exact isIntegerPolyhedralCone_of_hull_nat G

/-- `diagRayCone` has Grothendieck dimension `1`. -/
theorem dim_diagRayCone : AffineAddMonoid.dim diagRayCone = 1 := by
  let e : ℕ ≃+ diagRayCone :=
    { toFun := fun n ↦ ⟨![n, n], mem_diagRayCone_iff.mpr rfl⟩
      invFun := fun x ↦ x.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        have h : x 0 = x 1 := mem_diagRayCone_iff.mp hx
        ext i; fin_cases i <;> simp [h])
      map_add' := fun a b ↦ Subtype.ext (by
        ext i; fin_cases i <;> simp) }
  exact (AffineAddMonoid.dim_congr e.symm).trans AffineAddMonoid.dim_nat

/-- On the 1-dimensional ray cone `diagRayCone` in `Fin 2 → ℕ`, the set of quasi-elasticities is
bounded above. -/
theorem bddAbove_quasiElasticity_diagRayCone :
    BddAbove {r : ℝ | ∃ S, IsCSemigroup diagRayCone S ∧ r = quasiElasticity diagRayCone S} :=
  bddAbove_quasiElasticity_of_dim_le_one (by rw [dim_diagRayCone])

/-- No sequence of `diagRayCone`-semigroups in `Fin 2 → ℕ` has quasi-elasticity tending to
infinity. -/
theorem not_exists_seq_tendsto_quasiElasticity_diagRayCone :
    ¬ ∃ S : ℕ → AddSubmonoid (Fin 2 → ℕ),
      (∀ k, IsCSemigroup diagRayCone (S k)) ∧
        Filter.Tendsto (fun k ↦ quasiElasticity diagRayCone (S k)) Filter.atTop Filter.atTop := by
  rintro ⟨S, hS, ht⟩
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ht 2).exists
  have hle : quasiElasticity diagRayCone (S k) ≤ 1 :=
    quasiElasticity_le_one_of_dim_le_one (hS k) (by rw [dim_diagRayCone])
  linarith

/-- The shifted cone union `(f₁ + ℕ² \ {f₁}) ∪ (f₃ + ℕ² \ {f₃})` for `f₁ = (1, 2)` and
`f₃ = (2, 1)` omits `0` and the coordinate axes, hence has infinite complement in `Fin 2 → ℕ`. -/
theorem infinite_compl_shiftedConeUnion_fin_two :
    ({x : Fin 2 → ℕ |
        (SemigroupLE (⊤ : AddSubmonoid (Fin 2 → ℕ)) ![1, 2] x ∧ x ≠ ![1, 2]) ∨
          (SemigroupLE (⊤ : AddSubmonoid (Fin 2 → ℕ)) ![2, 1] x ∧ x ≠ ![2, 1])}ᶜ).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (fun a b hab ↦ congrFun hab 0 : Function.Injective (fun n : ℕ ↦ (![n, 0] : Fin 2 → ℕ))) ?_
  intro n hn
  rw [Set.mem_ofPred_eq] at hn
  rcases hn with ⟨h12, _⟩ | ⟨h21, _⟩
  · obtain ⟨c, -, hc⟩ := semigroupLE_iff.mp h12
    have h1 : 2 + c 1 = 0 := by simpa using congrFun hc 1
    omega
  · obtain ⟨c, -, hc⟩ := semigroupLE_iff.mp h21
    have h1 : 1 + c 1 = 0 := by simpa using congrFun hc 1
    omega

end OneDimensionalCones

/-! ### Two-Ray Construction, Proposition, and Corollary for $2 \le \dim \mathcal{C}$ -/

section UnboundedQuasiElasticity

private lemma twoRaySemigroup_zero_mem {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (k : ℕ) :
    (0 : Fin p → ℕ) ∈
      {x ∈ C | (x ∉ τ₁ ∧ x ∉ τ₂) ∨ (x ∈ τ₁ ∧ x ≠ rayGenerator hC hτ₁) ∨
        (x ∈ τ₂ ∧ ∃ m : ℕ, (2 ∣ m ∨ 2 * k + 1 < m) ∧ x = m • rayGenerator hC hτ₂)} :=
  ⟨C.zero_mem, Or.inr (Or.inl ⟨τ₁.zero_mem, (rayGenerator_ne_zero hC hτ₁).symm⟩)⟩

private lemma twoRaySemigroup_add_mem {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) (k : ℕ) {a b : Fin p → ℕ}
    (ha : a ∈
      {x ∈ C | (x ∉ τ₁ ∧ x ∉ τ₂) ∨ (x ∈ τ₁ ∧ x ≠ rayGenerator hC hτ₁) ∨
        (x ∈ τ₂ ∧ ∃ m : ℕ, (2 ∣ m ∨ 2 * k + 1 < m) ∧ x = m • rayGenerator hC hτ₂)})
    (hb : b ∈
      {x ∈ C | (x ∉ τ₁ ∧ x ∉ τ₂) ∨ (x ∈ τ₁ ∧ x ≠ rayGenerator hC hτ₁) ∨
        (x ∈ τ₂ ∧ ∃ m : ℕ, (2 ∣ m ∨ 2 * k + 1 < m) ∧ x = m • rayGenerator hC hτ₂)}) :
    a + b ∈
      {x ∈ C | (x ∉ τ₁ ∧ x ∉ τ₂) ∨ (x ∈ τ₁ ∧ x ≠ rayGenerator hC hτ₁) ∨
        (x ∈ τ₂ ∧ ∃ m : ℕ, (2 ∣ m ∨ 2 * k + 1 < m) ∧ x = m • rayGenerator hC hτ₂)} := by
  obtain ⟨haC, ha_cases⟩ := ha
  obtain ⟨hbC, hb_cases⟩ := hb
  refine ⟨C.add_mem haC hbC, ?_⟩
  by_cases h1 : a + b ∈ τ₁
  · obtain ⟨ha1, hb1⟩ := (add_mem_extremalRay_iff hC hτ₁ haC hbC).mp h1
    by_cases ha0 : a = 0
    · simpa [ha0] using hb_cases
    · by_cases hb0 : b = 0
      · simpa [hb0] using ha_cases
      · have ha_not2 : a ∉ τ₂ := fun ha2 ↦ by
          have ha_inf : a ∈ τ₁ ⊓ τ₂ := ⟨ha1, ha2⟩
          rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at ha_inf
          exact ha0 ha_inf
        have hb_not2 : b ∉ τ₂ := fun hb2 ↦ by
          have hb_inf : b ∈ τ₁ ⊓ τ₂ := ⟨hb1, hb2⟩
          rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at hb_inf
          exact hb0 hb_inf
        refine Or.inr (Or.inl ⟨h1, fun heq ↦ ?_⟩)
        have ha_pos : 0 < coordWeight a := coordWeight_pos_iff.mpr ha0
        have hb_pos : 0 < coordWeight b := coordWeight_pos_iff.mpr hb0
        have hwt_a : coordWeight (rayGenerator hC hτ₁) ≤ coordWeight a := by
          obtain ⟨m, rfl⟩ := (mem_extremalRay_iff hC hτ₁).mp ha1
          have hm0 : m ≠ 0 := fun h ↦ ha0 (by simp [h])
          rw [map_nsmul, smul_eq_mul]
          exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm0)
        have hwt_b : coordWeight (rayGenerator hC hτ₁) ≤ coordWeight b := by
          obtain ⟨m, rfl⟩ := (mem_extremalRay_iff hC hτ₁).mp hb1
          have hm0 : m ≠ 0 := fun h ↦ hb0 (by simp [h])
          rw [map_nsmul, smul_eq_mul]
          exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm0)
        have hwt_sum : coordWeight (a + b) = coordWeight (rayGenerator hC hτ₁) :=
          congrArg coordWeight heq
        rw [map_add] at hwt_sum
        omega
  · by_cases h2 : a + b ∈ τ₂
    · obtain ⟨ha2, hb2⟩ := (add_mem_extremalRay_iff hC hτ₂ haC hbC).mp h2
      by_cases ha0 : a = 0
      · simpa [ha0] using hb_cases
      · by_cases hb0 : b = 0
        · simpa [hb0] using ha_cases
        · have ha_not1 : a ∉ τ₁ := fun ha1 ↦ by
            have ha_inf : a ∈ τ₁ ⊓ τ₂ := ⟨ha1, ha2⟩
            rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at ha_inf
            exact ha0 ha_inf
          have hb_not1 : b ∉ τ₁ := fun hb1 ↦ by
            have hb_inf : b ∈ τ₁ ⊓ τ₂ := ⟨hb1, hb2⟩
            rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at hb_inf
            exact hb0 hb_inf
          rcases ha_cases with ⟨-, ha_n2⟩ | ⟨ha1, -⟩ | ⟨-, m₁, hm₁_cond, ha_eq⟩
          · exact (ha_n2 ha2).elim
          · exact (ha_not1 ha1).elim
          · rcases hb_cases with ⟨-, hb_n2⟩ | ⟨hb1, -⟩ | ⟨-, m₂, hm₂_cond, hb_eq⟩
            · exact (hb_n2 hb2).elim
            · exact (hb_not1 hb1).elim
            · have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h ↦ ha0 (by simp [ha_eq, h])
              have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ hb0 (by simp [hb_eq, h])
              refine Or.inr (Or.inr ⟨h2, m₁ + m₂, ?_, by rw [ha_eq, hb_eq, add_nsmul]⟩)
              rcases hm₁_cond with hd₁ | hgt₁
              · rcases hm₂_cond with hd₂ | hgt₂
                · exact Or.inl (dvd_add hd₁ hd₂)
                · exact Or.inr (by omega)
              · exact Or.inr (by omega)
    · exact Or.inl ⟨h1, h2⟩

/-- Given two distinct extremal rays `τ₁ ≠ τ₂` of an integer polyhedral cone `C` with primitive
generators `v₁` and `v₂`, the submonoid `twoRaySemigroup hC hτ₁ hτ₂ hne k` removes `v₁` along `τ₁`
and the odd multiples `v₂, 3 • v₂, ..., (2 * k + 1) • v₂` along `τ₂`. -/
noncomputable def twoRaySemigroup {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) (k : ℕ) : AddSubmonoid (Fin p → ℕ) where
  carrier :=
    {x ∈ C | (x ∉ τ₁ ∧ x ∉ τ₂) ∨ (x ∈ τ₁ ∧ x ≠ rayGenerator hC hτ₁) ∨
      (x ∈ τ₂ ∧ ∃ m : ℕ, (2 ∣ m ∨ 2 * k + 1 < m) ∧ x = m • rayGenerator hC hτ₂)}
  zero_mem' := by exact twoRaySemigroup_zero_mem hC hτ₁ hτ₂ k
  add_mem' ha hb := by exact twoRaySemigroup_add_mem hC hτ₁ hτ₂ hne k ha hb

lemma twoRaySemigroup_def {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) (k : ℕ) :
    twoRaySemigroup hC hτ₁ hτ₂ hne k =
      { carrier :=
          {x ∈ C | (x ∉ τ₁ ∧ x ∉ τ₂) ∨ (x ∈ τ₁ ∧ x ≠ rayGenerator hC hτ₁) ∨
            (x ∈ τ₂ ∧ ∃ m : ℕ, (2 ∣ m ∨ 2 * k + 1 < m) ∧ x = m • rayGenerator hC hτ₂)}
        zero_mem' := by exact twoRaySemigroup_zero_mem hC hτ₁ hτ₂ k
        add_mem' := fun ha hb ↦ by exact twoRaySemigroup_add_mem hC hτ₁ hτ₂ hne k ha hb } := rfl

@[simp, grind =]
lemma mem_twoRaySemigroup_iff {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    {hC : IsIntegerPolyhedralCone C} {hτ₁ : IsExtremalRay C τ₁} {hτ₂ : IsExtremalRay C τ₂}
    {hne : τ₁ ≠ τ₂} {k : ℕ} {x : Fin p → ℕ} :
    x ∈ twoRaySemigroup hC hτ₁ hτ₂ hne k ↔
      x ∈ C ∧ ((x ∉ τ₁ ∧ x ∉ τ₂) ∨ (x ∈ τ₁ ∧ x ≠ rayGenerator hC hτ₁) ∨
        (x ∈ τ₂ ∧ ∃ m : ℕ, (2 ∣ m ∨ 2 * k + 1 < m) ∧ x = m • rayGenerator hC hτ₂)) :=
  Iff.rfl

private lemma nsmul_rayGenerator_inj {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    Function.Injective (fun n : ℕ ↦ n • rayGenerator hC hτ) := by
  intro a b hab
  have hwt : a * coordWeight (rayGenerator hC hτ) = b * coordWeight (rayGenerator hC hτ) := by
    have h1 := congrArg coordWeight hab
    rwa [map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul] at h1
  exact Nat.eq_of_mul_eq_mul_right (coordWeight_pos_iff.mpr (rayGenerator_ne_zero hC hτ)) hwt

/-- Exact description of the gap set of `twoRaySemigroup hC hτ₁ hτ₂ hne k`: it consists of
`v₁ = rayGenerator hC hτ₁` together with the odd multiples `(2 * j + 1) • v₂` for `j ≤ k`. -/
theorem gapSet_twoRaySemigroup {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) (k : ℕ) :
    gapSet C (twoRaySemigroup hC hτ₁ hτ₂ hne k) =
      {x : Fin p → ℕ | x = rayGenerator hC hτ₁ ∨
        ∃ j ≤ k, x = (2 * j + 1) • rayGenerator hC hτ₂} := by
  ext x
  rw [mem_gapSet_iff, mem_twoRaySemigroup_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxC, hxS⟩
    by_cases hx1 : x ∈ τ₁
    · by_cases hx0 : x = 0
      · exact False.elim (hxS ⟨hxC, Or.inr (Or.inl ⟨hx1, fun h ↦
          rayGenerator_ne_zero hC hτ₁ (h.symm.trans hx0)⟩)⟩)
      · by_cases heq : x = rayGenerator hC hτ₁
        · exact Or.inl heq
        · exact False.elim (hxS ⟨hxC, Or.inr (Or.inl ⟨hx1, heq⟩)⟩)
    · by_cases hx2 : x ∈ τ₂
      · obtain ⟨m, rfl⟩ := (mem_extremalRay_iff hC hτ₂).mp hx2
        have hm_not : ¬ (2 ∣ m ∨ 2 * k + 1 < m) := fun hcond ↦
          hxS ⟨hxC, Or.inr (Or.inr ⟨hx2, m, hcond, rfl⟩)⟩
        push Not at hm_not
        obtain ⟨hnot2, hm_le⟩ := hm_not
        have hodd : m % 2 = 1 := Nat.mod_two_ne_zero.mp fun hmod ↦
          hnot2 (Nat.dvd_of_mod_eq_zero hmod)
        refine Or.inr ⟨m / 2, by omega, ?_⟩
        congr 1
        omega
      · exact False.elim (hxS ⟨hxC, Or.inl ⟨hx1, hx2⟩⟩)
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨rayGenerator_mem_cone hC hτ₁, ?_⟩
      rintro ⟨_, ⟨h1, _⟩ | ⟨_, hne1⟩ | ⟨h2, _⟩⟩
      · exact h1 (rayGenerator_mem hC hτ₁)
      · exact hne1 rfl
      · have hinf : rayGenerator hC hτ₁ ∈ τ₁ ⊓ τ₂ := ⟨rayGenerator_mem hC hτ₁, h2⟩
        rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at hinf
        exact rayGenerator_ne_zero hC hτ₁ hinf
    · refine ⟨C.nsmul_mem (rayGenerator_mem_cone hC hτ₂) _, ?_⟩
      have hne0 : (2 * j + 1) • rayGenerator hC hτ₂ ≠ 0 := by
        intro h0
        have heq := nsmul_rayGenerator_inj hC hτ₂ (h0.trans (zero_nsmul _).symm)
        omega
      have hmem2 : (2 * j + 1) • rayGenerator hC hτ₂ ∈ τ₂ :=
        (mem_extremalRay_iff hC hτ₂).mpr ⟨2 * j + 1, rfl⟩
      rintro ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, m, hm, hm_eq⟩⟩
      · exact h2 hmem2
      · have hinf : (2 * j + 1) • rayGenerator hC hτ₂ ∈ τ₁ ⊓ τ₂ := ⟨h1, hmem2⟩
        rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at hinf
        exact hne0 hinf
      · have hm_eq' : 2 * j + 1 = m := nsmul_rayGenerator_inj hC hτ₂ hm_eq
        subst hm_eq'
        rcases hm with hdiv | hgt <;> omega

/-- `twoRaySemigroup hC hτ₁ hτ₂ hne k` is a `C`-semigroup for every `k : ℕ`. -/
theorem isCSemigroup_twoRaySemigroup {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) (k : ℕ) :
    IsCSemigroup C (twoRaySemigroup hC hτ₁ hτ₂ hne k) := by
  refine isCSemigroup_of_finite_gapSet hC (fun _ hx ↦ (mem_twoRaySemigroup_iff.mp hx).1) ?_
  rw [gapSet_twoRaySemigroup]
  have hsub :
      {x : Fin p → ℕ | x = rayGenerator hC hτ₁ ∨
          ∃ j ≤ k, x = (2 * j + 1) • rayGenerator hC hτ₂} ⊆
        insert (rayGenerator hC hτ₁)
          ((fun j : ℕ ↦ (2 * j + 1) • rayGenerator hC hτ₂) '' Set.Iic k) := by
    rintro x (rfl | ⟨j, hj, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
  exact ((Set.finite_Iic k).image _).insert (rayGenerator hC hτ₁) |>.subset hsub

/-- `twoRaySemigroup hC hτ₁ hτ₂ hne k` is strictly contained in `C`. -/
theorem twoRaySemigroup_ne_cone {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) (k : ℕ) :
    twoRaySemigroup hC hτ₁ hτ₂ hne k ≠ C := by
  intro heq
  have hv₁ : rayGenerator hC hτ₁ ∈ gapSet C (twoRaySemigroup hC hτ₁ hτ₂ hne k) := by
    rw [gapSet_twoRaySemigroup]
    exact Or.inl rfl
  rw [heq, gapSet_self] at hv₁
  exact hv₁

/-- The Frobenius set of `twoRaySemigroup hC hτ₁ hτ₂ hne k` is exactly `{v₁, (2 * k + 1) • v₂}`. -/
theorem frobeniusSet_twoRaySemigroup {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) (k : ℕ) :
    frobeniusSet C (twoRaySemigroup hC hτ₁ hτ₂ hne k) =
      {rayGenerator hC hτ₁, (2 * k + 1) • rayGenerator hC hτ₂} := by
  ext x
  rw [mem_frobeniusSet_iff, gapSet_twoRaySemigroup]
  have hw₂_pos : 0 < coordWeight (rayGenerator hC hτ₂) :=
    coordWeight_pos_iff.mpr (rayGenerator_ne_zero hC hτ₂)
  constructor
  · rintro ⟨hxgap, hmax⟩
    rcases hxgap with rfl | ⟨j, hj, rfl⟩
    · exact Set.mem_insert _ _
    · right
      rw [Set.mem_singleton_iff]
      have hle : SemigroupLE C ((2 * j + 1) • rayGenerator hC hτ₂)
          ((2 * k + 1) • rayGenerator hC hτ₂) := by
        refine semigroupLE_iff.mpr ⟨(2 * (k - j)) • rayGenerator hC hτ₂,
          C.nsmul_mem (rayGenerator_mem_cone hC hτ₂) _, ?_⟩
        rw [← add_nsmul]
        congr 1
        omega
      have htop_gap : (2 * k + 1) • rayGenerator hC hτ₂ = rayGenerator hC hτ₁ ∨
          ∃ i ≤ k, (2 * k + 1) • rayGenerator hC hτ₂ = (2 * i + 1) • rayGenerator hC hτ₂ :=
        Or.inr ⟨k, le_rfl, rfl⟩
      exact (hmax _ htop_gap hle).symm
  · intro hx
    rcases hx with rfl | hxk
    · refine ⟨Or.inl rfl, fun y hy hle ↦ ?_⟩
      obtain ⟨c, hcC, hsum⟩ := semigroupLE_iff.mp hle
      rcases hy with rfl | ⟨j, _, rfl⟩
      · rfl
      · exfalso
        have hmem2 : rayGenerator hC hτ₁ + c ∈ τ₂ :=
          hsum ▸ (mem_extremalRay_iff hC hτ₂).mpr ⟨2 * j + 1, rfl⟩
        have hv₁_τ₂ : rayGenerator hC hτ₁ ∈ τ₂ :=
          ((add_mem_extremalRay_iff hC hτ₂ (rayGenerator_mem_cone hC hτ₁) hcC).mp hmem2).1
        have hinf : rayGenerator hC hτ₁ ∈ τ₁ ⊓ τ₂ := ⟨rayGenerator_mem hC hτ₁, hv₁_τ₂⟩
        rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at hinf
        exact rayGenerator_ne_zero hC hτ₁ hinf
    · rw [Set.mem_singleton_iff.mp hxk]
      refine ⟨Or.inr ⟨k, le_rfl, rfl⟩, fun y hy hle ↦ ?_⟩
      obtain ⟨c, hcC, hsum⟩ := semigroupLE_iff.mp hle
      rcases hy with rfl | ⟨j, hj, rfl⟩
      · exfalso
        have hmem1 : (2 * k + 1) • rayGenerator hC hτ₂ + c ∈ τ₁ :=
          hsum ▸ rayGenerator_mem hC hτ₁
        have hτ₁_mem : (2 * k + 1) • rayGenerator hC hτ₂ ∈ τ₁ :=
          ((add_mem_extremalRay_iff hC hτ₁
            (C.nsmul_mem (rayGenerator_mem_cone hC hτ₂) _) hcC).mp hmem1).1
        have hinf : (2 * k + 1) • rayGenerator hC hτ₂ ∈ τ₁ ⊓ τ₂ :=
          ⟨hτ₁_mem, (mem_extremalRay_iff hC hτ₂).mpr ⟨2 * k + 1, rfl⟩⟩
        rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at hinf
        have h0 := nsmul_rayGenerator_inj hC hτ₂ (hinf.trans (zero_nsmul _).symm)
        omega
      · have hwt_eq : (2 * k + 1) * coordWeight (rayGenerator hC hτ₂) + coordWeight c =
            (2 * j + 1) * coordWeight (rayGenerator hC hτ₂) := by
          have h1 := congrArg coordWeight hsum
          rwa [map_add, map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul] at h1
        have hjk : j = k := by nlinarith
        subst hjk
        rfl

/-- Asymptotic evaluation of `quasiElasticity C (twoRaySemigroup hC hτ₁ hτ₂ hne k)` once
`coordWeight (rayGenerator hC hτ₁) ≤ k`. -/
theorem quasiElasticity_twoRaySemigroup {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) {k : ℕ} (hk : coordWeight (rayGenerator hC hτ₁) ≤ k) :
    quasiElasticity C (twoRaySemigroup hC hτ₁ hτ₂ hne k) =
      (((2 * k + 1) * coordWeight (rayGenerator hC hτ₂) : ℕ) : ℝ) /
        (coordWeight (rayGenerator hC hτ₁) : ℝ) := by
  have hw₂_pos : 0 < coordWeight (rayGenerator hC hτ₂) :=
    coordWeight_pos_iff.mpr (rayGenerator_ne_zero hC hτ₂)
  have hwt_le :
      coordWeight (rayGenerator hC hτ₁) ≤ (2 * k + 1) * coordWeight (rayGenerator hC hτ₂) := by
    have h1 : 2 * k + 1 ≤ (2 * k + 1) * coordWeight (rayGenerator hC hτ₂) :=
      Nat.le_mul_of_pos_right _ hw₂_pos
    omega
  rw [quasiElasticity_def, frobeniusSet_twoRaySemigroup]
  have hws :
      weightSet {rayGenerator hC hτ₁, (2 * k + 1) • rayGenerator hC hτ₂} =
        {coordWeight (rayGenerator hC hτ₁),
          (2 * k + 1) * coordWeight (rayGenerator hC hτ₂)} := by
    ext n
    simp only [mem_weightSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · right; rw [map_nsmul, smul_eq_mul]
    · rintro (rfl | rfl)
      · exact ⟨rayGenerator hC hτ₁, Or.inl rfl, rfl⟩
      · exact ⟨(2 * k + 1) • rayGenerator hC hτ₂, Or.inr rfl, by rw [map_nsmul, smul_eq_mul]⟩
  rw [hws, sSup_pair_nat, sInf_pair_nat, max_eq_right hwt_le, min_eq_left hwt_le]

/-- For every integer polyhedral cone `C` of Grothendieck dimension at least `2`, there exists a
sequence `S : ℕ → AddSubmonoid (Fin p → ℕ)` of proper `C`-semigroups whose quasi-elasticities
tend to infinity. -/
theorem exists_seq_tendsto_quasiElasticity_atTop {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hdim : 2 ≤ AffineAddMonoid.dim C) :
    ∃ S : ℕ → AddSubmonoid (Fin p → ℕ),
      (∀ k, IsCSemigroup C (S k) ∧ S k ≠ C) ∧
        Filter.Tendsto (fun k ↦ quasiElasticity C (S k)) Filter.atTop Filter.atTop := by
  obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hne⟩ := (two_le_dim_iff_exists_ne_extremalRay hC).mp hdim
  refine ⟨fun k ↦ twoRaySemigroup hC hτ₁ hτ₂ hne k,
    fun k ↦ ⟨isCSemigroup_twoRaySemigroup hC hτ₁ hτ₂ hne k,
      twoRaySemigroup_ne_cone hC hτ₁ hτ₂ hne k⟩, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let w₁ : ℕ := coordWeight (rayGenerator hC hτ₁)
  let w₂ : ℕ := coordWeight (rayGenerator hC hτ₂)
  have hw₁_pos : 0 < w₁ := coordWeight_pos_iff.mpr (rayGenerator_ne_zero hC hτ₁)
  have hw₂_pos : 0 < w₂ := coordWeight_pos_iff.mpr (rayGenerator_ne_zero hC hτ₂)
  obtain ⟨K, hK⟩ := exists_nat_ge (B * (w₁ : ℝ))
  refine ⟨max w₁ K, fun k hk ↦ ?_⟩
  have hkw₁ : w₁ ≤ k := le_trans (le_max_left w₁ K) hk
  have hkK : K ≤ k := le_trans (le_max_right w₁ K) hk
  rw [quasiElasticity_twoRaySemigroup hC hτ₁ hτ₂ hne hkw₁]
  have hw₁_real : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁_pos
  rw [le_div_iff₀ hw₁_real]
  have hle_nat : K ≤ (2 * k + 1) * w₂ := by
    have hmul : 2 * k + 1 ≤ (2 * k + 1) * w₂ := Nat.le_mul_of_pos_right _ hw₂_pos
    omega
  have hle_real : (K : ℝ) ≤ (((2 * k + 1) * w₂ : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
  exact le_trans hK hle_real

/-- For every integer polyhedral cone `C` of Grothendieck dimension at least `2`, quasi-elasticity
is unbounded above on proper `C`-semigroups. -/
theorem not_bddAbove_quasiElasticity_of_two_le_dim {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hdim : 2 ≤ AffineAddMonoid.dim C) :
    ¬ BddAbove {r : ℝ | ∃ S, IsCSemigroup C S ∧ S ≠ C ∧ r = quasiElasticity C S} := by
  obtain ⟨S, hS, ht⟩ := exists_seq_tendsto_quasiElasticity_atTop hC hdim
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ht (B + 1)).exists
  have hle : quasiElasticity C (S k) ≤ B := hB ⟨S k, (hS k).1, (hS k).2, rfl⟩
  linarith

/-- For every integer polyhedral cone `C` of Grothendieck dimension at least `2`, quasi-elasticity
is unbounded above on all `C`-semigroups. -/
theorem not_bddAbove_quasiElasticity_all_of_two_le_dim {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hdim : 2 ≤ AffineAddMonoid.dim C) :
    ¬ BddAbove {r : ℝ | ∃ S, IsCSemigroup C S ∧ r = quasiElasticity C S} := by
  intro hbdd
  refine not_bddAbove_quasiElasticity_of_two_le_dim hC hdim (hbdd.mono ?_)
  rintro r ⟨S, hS, -, hr⟩
  exact ⟨S, hS, hr⟩

/-- Sharp characterization of unboundedness of quasi-elasticity for an integer polyhedral cone `C`:
`quasiElasticity C` is unbounded above if and only if `2 ≤ AffineAddMonoid.dim C`. -/
theorem not_bddAbove_quasiElasticity_iff_two_le_dim {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) :
    ¬ BddAbove {r : ℝ | ∃ S, IsCSemigroup C S ∧ r = quasiElasticity C S} ↔
      2 ≤ AffineAddMonoid.dim C := by
  constructor
  · intro hunbdd
    by_contra! hlt
    exact hunbdd (bddAbove_quasiElasticity_of_dim_le_one (Nat.lt_succ_iff.mp hlt))
  · exact not_bddAbove_quasiElasticity_all_of_two_le_dim hC

/-- Concrete two-dimensional witness: quasi-elasticity is unbounded above on `diagCone`. -/
theorem not_bddAbove_quasiElasticity_diagCone :
    ¬ BddAbove {r : ℝ | ∃ S, IsCSemigroup diagCone S ∧ r = quasiElasticity diagCone S} :=
  not_bddAbove_quasiElasticity_all_of_two_le_dim
    isIntegerPolyhedralCone_diagCone (by rw [dim_diagCone])

end UnboundedQuasiElasticity

end Papers.arxiv_2409_02299
