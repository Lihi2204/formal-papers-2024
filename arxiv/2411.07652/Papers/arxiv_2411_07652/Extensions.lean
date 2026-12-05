module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.RelIso.Set
public import Papers.arxiv_2411_07652.CombinatorialCI

/-!
# ABCI-Extensions and Solving Sets for Haar Objects

This module formalizes Section 3 ("ABCI-extensions") of Dobson and Robson ("On the BCI Problem",
arXiv:2411.07652v1) under standard Lean axioms, covering solving sets and ABCI-extensions at the
object, class, and group levels along with repaired statements and finite counterexamples.

## Main declarations

* `haarGraphClass`, `mem_haarGraphClass_iff_isHaarObject`: the class `Set.range (haarGraph G)`.
* `IsHaarSolvingSetObj`, `IsHaarGraphSolvingSet`, `IsABCIExtensionObj`, `IsABCIExtensionHaarGraph`,
  `IsABCIExtensionObjUniv`: object-level solving sets and ABCI-extensions, normalized existence
  `exists_isABCIExtensionObj_fixing_zero_one`, normalizer shift non-uniqueness
  `isABCIExtensionObj_insert_one_image_normalizer_mul`, equivalence
  `isHaarSolvingSetObj_iso_mul_iff_isABCIExtensionObj`, left-normalized solving sets
  `IsABCIExtensionObj.isHaarSolvingSetObj_leftNormalized_iso_mul`, and conjugacy criterion
  `isABCIObjectIn_iff_conj_in_aut`.
* `isoLeftRel`, `normalizerLeftRel`, `IsNormalizerLeftTransversal`: quotient transversals of solving
  sets (`isABCIExtensionObj_of_normalizerQuotientTransversal`,
  `exists_normalizerTransversal_isABCIExtensionObj`).
* `IsHaarSolvingSetClass`, `IsABCIExtensionClass`, `IsHaarSolvingSetGroup`, `IsABCIExtensionGroup`,
  `IsABCIObjectGroup`: class-level and group-level generalizations, equivalences, conjugacy
  criteria, and normalizer quotient transversals.

## Source correspondence

* Section 3, Definitions 3.1–3.2, Lemmas 3.3, 3.4, 3.6, Corollary 3.5 (object level).
* Section 3, Definitions 3.7–3.8, Lemmas 3.9, 3.11, Corollary 3.10 (class level).
* Section 3, Definitions 3.12–3.13, Lemmas 3.14, 3.16, Corollary 3.15 (group level).
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise Papers.arxiv_2411_07652

universe u

section Helpers

private lemma zmod2_dichotomy : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
private lemma zmod2_eq_one_of_ne_zero : ∀ i : ZMod 2, i ≠ 0 → i = 1 := by decide

private lemma mem_map_conj_inv_iff {M : Type*} [Group M] (H : Subgroup M) (c x : M) :
    x ∈ H.map (MulAut.conj c⁻¹).toMonoidHom ↔ c * x * c⁻¹ ∈ H := by
  rw [Subgroup.mem_map]
  refine ⟨by rintro ⟨n, hn, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hn, fun hx ↦
    ⟨c * x * c⁻¹, hx, by change c⁻¹ * (c * x * c⁻¹) * (c⁻¹)⁻¹ = x; group⟩⟩

private lemma map_conj_inv_eq_iff_mul_inv_mem_normalizer {M : Type*} [Group M] (H : Subgroup M)
    (a b : M) :
    H.map (MulAut.conj a⁻¹).toMonoidHom = H.map (MulAut.conj b⁻¹).toMonoidHom ↔
      a * b⁻¹ ∈ Subgroup.normalizer (H : Set M) := by
  rw [SetLike.ext_iff, Subgroup.mem_normalizer_iff]
  simp_rw [mem_map_conj_inv_iff]
  refine ⟨fun h n ↦ ?_, fun h x ↦ ?_⟩
  · have hn := h (b⁻¹ * n * b)
    have hlhs : a * (b⁻¹ * n * b) * a⁻¹ = (a * b⁻¹) * n * (a * b⁻¹)⁻¹ := by group
    have hrhs : b * (b⁻¹ * n * b) * b⁻¹ = n := by group
    rw [hlhs, hrhs] at hn; exact hn.symm
  · have hx := h (b * x * b⁻¹)
    have hrhs : (a * b⁻¹) * (b * x * b⁻¹) * (a * b⁻¹)⁻¹ = a * x * a⁻¹ := by group
    rw [hrhs] at hx; exact hx.symm

private lemma map_conj_one {M : Type*} [Group M] (H : Subgroup M) :
    H.map (MulAut.conj (1 : M)⁻¹).toMonoidHom = H := by ext x; simp

private lemma haarIsoSet_apply_zero_one_snd {G : Type*} [Group G] {ψ : Equiv.Perm (ZMod 2 × G)}
    (hψ : ψ ∈ haarIsoSet G) : (ψ (0, 1)).2 = 1 := by
  rcases hψ with ⟨i, α, g, rfl⟩
  rcases zmod2_dichotomy i with rfl | rfl
  · change (((if (0 : ZMod 2) = 0 then 1 else haarSwap G) *
      haarLiftAutHom G α * haarRightUpper g) (0, 1)).2 = 1; simp
  · change (((if (1 : ZMod 2) = 0 then 1 else haarSwap G) *
      haarLiftAutHom G α * haarRightUpper g) (0, 1)).2 = 1; simp [one_ne_zero]

/-- Every element of `haarIsoSet G` that maps `(0, 1)` into `haarPart G 0` fixes `(0, 1)`. -/
theorem haarIsoSet_apply_zero_one_mem_haarPart_zero {G : Type*} [Group G]
    {ψ : Equiv.Perm (ZMod 2 × G)} (hψ : ψ ∈ haarIsoSet G) (h0 : ψ (0, 1) ∈ haarPart G 0) :
    ψ (0, 1) = (0, 1) :=
  Prod.ext h0 (haarIsoSet_apply_zero_one_snd hψ)

private lemma normalizer_fst_eq_of_fix_zero_one {G : Type*} [Group G]
    {ν : Equiv.Perm (ZMod 2 × G)}
    (hν : ν ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))))
    (hfix : ν (0, 1) = (0, 1)) (p : ZMod 2 × G) : (ν p).1 = p.1 := by
  rcases (normalizer_haarLeftRegSubgroup G ν).mp hν with ⟨i, α, h, g, rfl⟩
  have hi0 : i = 0 := by
    by_contra hi
    have hi1 := zmod2_eq_one_of_ne_zero i hi; subst hi1
    have hfst := congrArg Prod.fst hfix
    change (((if (1 : ZMod 2) = 0 then 1 else haarSwap G) * haarLiftAutHom G α *
      haarRightLower h * haarRightUpper g) (0, 1)).1 = 0 at hfst
    simp [one_ne_zero] at hfst
  subst hi0; rcases p with ⟨j, x⟩
  change (((if (0 : ZMod 2) = 0 then 1 else haarSwap G) * haarLiftAutHom G α *
    haarRightLower h * haarRightUpper g) (j, x)).1 = j
  by_cases hj : j = 0 <;> simp [haarRightLower_def, haarRightUpper_def, hj]

private lemma haarLeftTrans_mul_normalizer_mem_haarIsoSet {G : Type*} [Group G]
    {γ : Equiv.Perm (ZMod 2 × G)}
    (hγ : γ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G)))) :
    ∃ k : G, haarLeftTrans k * γ ∈ haarIsoSet G := by
  rcases (normalizer_haarLeftRegSubgroup G γ).mp hγ with ⟨i, a, g, h, rfl⟩
  refine ⟨a g, i, MulAut.conj (a g) * a, g⁻¹ * h, ?_⟩
  have hbase : haarLeftTrans (a g) * (haarLiftAutHom G a * haarRightLower g * haarRightUpper h) =
      haarLiftAutHom G (MulAut.conj (a g) * a) * haarRightUpper (g⁻¹ * h) := by
    ext ⟨j, x⟩
    · by_cases hj : j = 0 <;> simp [haarRightLower_def, haarRightUpper_def, hj]
    · by_cases hj : j = 0
      · subst hj; change a g * a (x * g⁻¹) = (MulAut.conj (a g) * a) x
        simp [MulAut.conj_apply, mul_assoc]
      · have hu1 : haarRightUpper h (j, x) = (j, x * h⁻¹) := by simp [haarRightUpper_def, hj]
        have hl1 : haarRightLower g (j, x * h⁻¹) = (j, x * h⁻¹) := by simp [haarRightLower_def, hj]
        have hu2 : haarRightUpper (g⁻¹ * h) (j, x) = (j, x * (g⁻¹ * h)⁻¹) := by
          simp [haarRightUpper_def, hj, mul_assoc]
        change (haarLeftTrans (a g) (haarLiftAutHom G a
          (haarRightLower g (haarRightUpper h (j, x))))).2 =
          (haarLiftAutHom G (MulAut.conj (a g) * a) (haarRightUpper (g⁻¹ * h) (j, x))).2
        rw [hu1, hl1, hu2, haarLiftAutHom_apply, haarLeftTrans_apply, haarLiftAutHom_apply]
        change a g * a (x * h⁻¹) = (MulAut.conj (a g) * a) (x * (g⁻¹ * h)⁻¹)
        simp only [MulAut.mul_apply, MulAut.conj_apply, mul_inv_rev, inv_inv, map_mul, map_inv]
        group
  have hcomm : haarLeftTrans (a g) * (if i = 0 then 1 else haarSwap G) =
      (if i = 0 then 1 else haarSwap G) * haarLeftTrans (a g) := by
    split_ifs
    · simp
    · ext ⟨j, x⟩ <;> rfl
  calc haarLeftTrans (a g) * ((if i = 0 then 1 else haarSwap G) *
          haarLiftAutHom G a * haarRightLower g * haarRightUpper h)
      = (haarLeftTrans (a g) * (if i = 0 then 1 else haarSwap G)) *
          (haarLiftAutHom G a * haarRightLower g * haarRightUpper h) := by group
    _ = (if i = 0 then 1 else haarSwap G) * (haarLeftTrans (a g) *
          (haarLiftAutHom G a * haarRightLower g * haarRightUpper h)) := by rw [hcomm, mul_assoc]
    _ = (if i = 0 then 1 else haarSwap G) *
          haarLiftAutHom G (MulAut.conj (a g) * a) * haarRightUpper (g⁻¹ * h) := by
        rw [hbase]; group

private def normalizePermFixingZeroOne {G : Type*} [Group G]
    (σ : Equiv.Perm (ZMod 2 × G)) : Equiv.Perm (ZMod 2 × G) :=
  (haarLeftTrans (σ (0, 1)).2)⁻¹ * (if (σ (0, 1)).1 = 0 then 1 else haarSwap G) * σ

private lemma normalizePermFixingZeroOne_apply_zero_one {G : Type*} [Group G]
    (σ : Equiv.Perm (ZMod 2 × G)) : normalizePermFixingZeroOne σ (0, 1) = (0, 1) := by
  change (haarLeftTrans (σ (0, 1)).2)⁻¹
    ((if (σ (0, 1)).1 = 0 then 1 else haarSwap G) (σ (0, 1))) = (0, 1)
  rcases hσ : σ (0, 1) with ⟨i, g⟩
  rcases zmod2_dichotomy i with rfl | rfl
  · simp
  · simp [one_ne_zero, (by decide : (1 : ZMod 2) + 1 = 0)]

private lemma normalizePermFixingZeroOne_one (G : Type*) [Group G] :
    normalizePermFixingZeroOne (1 : Equiv.Perm (ZMod 2 × G)) = 1 := by
  ext ⟨i, x⟩ <;> simp [normalizePermFixingZeroOne]

private lemma map_conj_normalizePermFixingZeroOne {G : Type*} [Group G]
    (σ : Equiv.Perm (ZMod 2 × G)) :
    (haarLeftRegSubgroup G).map (MulAut.conj (normalizePermFixingZeroOne σ)⁻¹).toMonoidHom =
      (haarLeftRegSubgroup G).map (MulAut.conj σ⁻¹).toMonoidHom := by
  rw [map_conj_inv_eq_iff_mul_inv_mem_normalizer]
  have hmul : normalizePermFixingZeroOne σ * σ⁻¹ =
      (haarLeftTrans (σ (0, 1)).2)⁻¹ * (if (σ (0, 1)).1 = 0 then 1 else haarSwap G) := by
    dsimp [normalizePermFixingZeroOne]; group
  rw [hmul]
  refine mul_mem (inv_mem (Subgroup.le_normalizer ⟨(σ (0, 1)).2, rfl⟩)) ?_
  split_ifs
  · exact one_mem _
  · exact haarSwap_mem_normalizer

private lemma isHaarObject_smul_of_map_conj_le {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {X : Obj} {φ : Equiv.Perm (ZMod 2 × G)}
    (hsub : (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X) :
    IsHaarObject G (φ • X) := by
  rw [isHaarObject_def, objAutSubgroup_smul]
  exact fun σ hσ ↦ ⟨φ⁻¹ * σ * φ, hsub ⟨σ, hσ, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩

private lemma map_conj_le_of_isHaarObject_smul {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {X : Obj} {φ : Equiv.Perm (ZMod 2 × G)}
    (hHaar : IsHaarObject G (φ • X)) :
    (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X := by
  rintro _ ⟨σ, hσ, rfl⟩; rw [mem_objAutSubgroup_iff]
  have hσ' : σ • (φ • X) = φ • X := hHaar hσ
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_smul, inv_inv, hσ', inv_smul_smul]

end Helpers

/-! ### Object-Level Solving Sets and ABCI-Extensions -/

section ObjectLevel

/-- The class `{haarGraph G S | S : Set G}` of all Haar graphs of `G` on `ZMod 2 × G`. -/
def haarGraphClass (G : Type*) [Group G] : Set (SimpleGraph (ZMod 2 × G)) := Set.range (haarGraph G)

/-- Definitional unfolding of `haarGraphClass`. -/
lemma haarGraphClass_def (G : Type*) [Group G] : haarGraphClass G = Set.range (haarGraph G) := rfl

/-- Membership in `haarGraphClass G`. -/
@[simp, grind =]
theorem mem_haarGraphClass_iff {G : Type*} [Group G] {Γ : SimpleGraph (ZMod 2 × G)} :
    Γ ∈ haarGraphClass G ↔ ∃ S : Set G, haarGraph G S = Γ := Iff.rfl

/-- Intrinsic characterization of `haarGraphClass G` as Haar objects with no intra-part edges. -/
theorem mem_haarGraphClass_iff_isHaarObject {G : Type*} [Group G] {Γ : SimpleGraph (ZMod 2 × G)} :
    Γ ∈ haarGraphClass G ↔
      IsHaarObject G Γ ∧ ∀ (i : ZMod 2) (x y : G), ¬ Γ.Adj (i, x) (i, y) := by
  refine ⟨by rintro ⟨S, rfl⟩; exact ⟨isHaarObject_haarGraph G S, haarGraph_not_adj_same S⟩, ?_⟩
  rintro ⟨hHaar, hno⟩
  have hbip : Γ.IsBipartiteWith (haarPart G 0) (haarPart G 1) :=
    { disjoint := disjoint_haarPart_zero_one G
      mem_of_adj := by
        rintro ⟨i, x⟩ ⟨j, y⟩ hadj
        rcases zmod2_dichotomy i with rfl | rfl <;> rcases zmod2_dichotomy j with rfl | rfl
        · exact False.elim (hno 0 x y hadj)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hno 1 x y hadj) }
  exact ⟨{g : G | Γ.Adj (0, 1) (1, g)}, (eq_haarGraph_of_isHaarObject hbip hHaar).symm⟩

/-- Equivalence between `IsABCIGraph G S` and `IsABCIObjectIn G (haarGraphClass G)
(haarGraph G S)`. -/
theorem isABCIGraph_iff_isABCIObjectIn (G : Type*) [Group G] (S : Set G) :
    IsABCIGraph G S ↔ IsABCIObjectIn G (haarGraphClass G) (haarGraph G S) := by
  refine ⟨fun hABCI ↦ ⟨⟨S, rfl⟩, isHaarObject_haarGraph G S, ?_⟩, fun ⟨_, _, hABCI⟩ T ↦ ?_⟩
  · rintro _ ⟨T, rfl⟩ _; rw [arePermIso_simpleGraph_iff, hABCI T]; simp_rw [perm_smul_simpleGraph]
  · rw [← arePermIso_simpleGraph_iff,
      hABCI (haarGraph G T) ⟨T, rfl⟩ (isHaarObject_haarGraph G T)]
    simp_rw [perm_smul_simpleGraph]

/-- Equivalence between `IsABCIGraphGroup G` and `IsABCIGroupFor G (haarGraphClass G)`. -/
theorem isABCIGraphGroup_iff_isABCIGroupFor (G : Type*) [Group G] :
    IsABCIGraphGroup G ↔ IsABCIGroupFor G (haarGraphClass G) :=
  ⟨by rintro hG _ ⟨S, rfl⟩ _; exact (isABCIGraph_iff_isABCIObjectIn G S).mp (hG S),
    fun hG S ↦ (isABCIGraph_iff_isABCIObjectIn G S).mpr
      (hG (haarGraph G S) ⟨S, rfl⟩ (isHaarObject_haarGraph G S))⟩

/-- A subset `S : Set (Equiv.Perm (ZMod 2 × G))` is a **solving set** for a Haar object `X` in `K`
if it maps `X` onto every isomorphic Haar object in `K`, fixes `(0, 1)` whenever `(0, 1)` stays in
`haarPart G 0`, and contains `haarIsoSet G`. -/
def IsHaarSolvingSetObj (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj)
    (S : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  (∀ X' ∈ K, IsHaarObject G X' → ArePermIso (ZMod 2 × G) X X' → ∃ s ∈ S, s • X = X') ∧
    (∀ s ∈ S, s (0, 1) ∈ haarPart G 0 → s (0, 1) = (0, 1)) ∧ haarIsoSet G ⊆ S

/-- Definitional unfolding of `IsHaarSolvingSetObj`. -/
lemma isHaarSolvingSetObj_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj)
    (S : Set (Equiv.Perm (ZMod 2 × G))) :
    IsHaarSolvingSetObj G K X S =
      ((∀ X' ∈ K, IsHaarObject G X' → ArePermIso (ZMod 2 × G) X X' → ∃ s ∈ S, s • X = X') ∧
        (∀ s ∈ S, s (0, 1) ∈ haarPart G 0 → s (0, 1) = (0, 1)) ∧ haarIsoSet G ⊆ S) := rfl

/-- A solving set for the Haar graph `haarGraph G S` inside `haarGraphClass G`. -/
def IsHaarGraphSolvingSet (G : Type*) [Group G] (S : Set G)
    (Sol : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  IsHaarSolvingSetObj G (haarGraphClass G) (haarGraph G S) Sol

/-- Definitional unfolding of `IsHaarGraphSolvingSet`. -/
lemma isHaarGraphSolvingSet_def (G : Type*) [Group G] (S : Set G)
    (Sol : Set (Equiv.Perm (ZMod 2 × G))) :
    IsHaarGraphSolvingSet G S Sol =
      IsHaarSolvingSetObj G (haarGraphClass G) (haarGraph G S) Sol := rfl

/-- Direct connection-set characterization of `IsHaarGraphSolvingSet G S Sol`. -/
theorem isHaarGraphSolvingSet_iff (G : Type*) [Group G] (S : Set G)
    (Sol : Set (Equiv.Perm (ZMod 2 × G))) :
    IsHaarGraphSolvingSet G S Sol ↔
      (∀ T : Set G, Nonempty (haarGraph G S ≃g haarGraph G T) →
        ∃ s ∈ Sol, permMapGraph s (haarGraph G S) = haarGraph G T) ∧
      (∀ s ∈ Sol, s (0, 1) ∈ haarPart G 0 → s (0, 1) = (0, 1)) ∧ haarIsoSet G ⊆ Sol := by
  refine and_congr_left' ⟨fun h T hiso ↦ h (haarGraph G T) ⟨T, rfl⟩
    (isHaarObject_haarGraph G T) ((arePermIso_simpleGraph_iff _ _).mpr hiso), ?_⟩
  rintro h _ ⟨T, rfl⟩ _ hiso; exact h T ((arePermIso_simpleGraph_iff _ _).mp hiso)

/-- A Haar object `X ∈ K` is an ABCI-object in `K` iff `haarIsoSet G` solves `X` in `K`. -/
theorem isABCIObjectIn_iff_isHaarSolvingSetObj_haarIsoSet {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    (hXK : X ∈ K) (hX : IsHaarObject G X) :
    IsABCIObjectIn G K X ↔ IsHaarSolvingSetObj G K X (haarIsoSet G) :=
  ⟨fun ⟨_, _, hABCI⟩ ↦ ⟨fun X' hX'K hX' hiso ↦ (hABCI X' hX'K hX').mp hiso,
    fun _ hψ h0 ↦ haarIsoSet_apply_zero_one_mem_haarPart_zero hψ h0, Set.Subset.rfl⟩,
    fun ⟨hSol, _, _⟩ ↦ ⟨hXK, hX, fun X' hX'K hX' ↦
      ⟨hSol X' hX'K hX', by rintro ⟨ψ, _, rfl⟩; exact ⟨ψ, rfl⟩⟩⟩⟩

/-- `haarGraph G S` is an ABCI-graph of `G` iff `haarIsoSet G` is a Haar-graph solving set. -/
theorem isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet (G : Type*) [Group G] (S : Set G) :
    IsABCIGraph G S ↔ IsHaarGraphSolvingSet G S (haarIsoSet G) :=
  (isABCIGraph_iff_isABCIObjectIn G S).trans
    (isABCIObjectIn_iff_isHaarSolvingSetObj_haarIsoSet ⟨S, rfl⟩ (isHaarObject_haarGraph G S))

/-- An **ABCI-extension** `T` of `G` with respect to `X` in `K`. -/
def IsABCIExtensionObj (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
    ∀ φ : Equiv.Perm (ZMod 2 × G), φ • X ∈ K →
      (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
        ∃ v ∈ objAutSubgroup X, ∃ t ∈ T,
          (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
            (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom

/-- Definitional unfolding of `IsABCIExtensionObj`. -/
lemma isABCIExtensionObj_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionObj G K X T =
      (1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
        ∀ φ : Equiv.Perm (ZMod 2 × G), φ • X ∈ K →
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
            ∃ v ∈ objAutSubgroup X, ∃ t ∈ T,
              (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
                (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom) := rfl

/-- An ABCI-extension of `G` with respect to `haarGraph G S` inside `haarGraphClass G`. -/
def IsABCIExtensionHaarGraph (G : Type*) [Group G] (S : Set G)
    (T : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  IsABCIExtensionObj G (haarGraphClass G) (haarGraph G S) T

/-- Definitional unfolding of `IsABCIExtensionHaarGraph`. -/
lemma isABCIExtensionHaarGraph_def (G : Type*) [Group G] (S : Set G)
    (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionHaarGraph G S T =
      IsABCIExtensionObj G (haarGraphClass G) (haarGraph G S) T := rfl

/-- Unscoped ABCI-extension of `G` with respect to `X` inside `Set.univ`. -/
def IsABCIExtensionObjUniv (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (X : Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  IsABCIExtensionObj G Set.univ X T

/-- Definitional unfolding of `IsABCIExtensionObjUniv`. -/
lemma isABCIExtensionObjUniv_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (X : Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionObjUniv G X T = IsABCIExtensionObj G Set.univ X T := rfl

/-- Unfolded characterization of `IsABCIExtensionObjUniv G X T` without class-membership guards. -/
theorem isABCIExtensionObjUniv_iff (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (X : Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionObjUniv G X T ↔
      1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
        ∀ φ : Equiv.Perm (ZMod 2 × G),
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
            ∃ v ∈ objAutSubgroup X, ∃ t ∈ T,
              (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
                (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom := by
  simp [IsABCIExtensionObjUniv, IsABCIExtensionObj]

/-- Contravariant monotonicity of `IsABCIExtensionObj` in the ambient class `K`. -/
theorem IsABCIExtensionObj.mono_class {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K₁ K₂ : Set Obj} {X : Obj}
    {T : Set (Equiv.Perm (ZMod 2 × G))} (hK : K₁ ⊆ K₂)
    (hExt : IsABCIExtensionObj G K₂ X T) :
    IsABCIExtensionObj G K₁ X T :=
  ⟨hExt.1, hExt.2.1, fun φ hφK₁ hsub ↦ hExt.2.2 φ (hK hφK₁) hsub⟩

/-- Normalized existence of ABCI-extensions fixing `(0, 1)` on every element. -/
theorem exists_isABCIExtensionObj_fixing_zero_one (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)),
      IsABCIExtensionObj G K X T ∧ ∀ t ∈ T, t (0, 1) = (0, 1) := by
  refine ⟨Set.range (normalizePermFixingZeroOne (G := G)),
    ⟨⟨1, normalizePermFixingZeroOne_one G⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨σ, rfl⟩ _; exact normalizePermFixingZeroOne_apply_zero_one σ
  · intro φ _ _; refine ⟨1, one_mem _, normalizePermFixingZeroOne φ, ⟨φ, rfl⟩, ?_⟩
    rw [mul_one, map_conj_normalizePermFixingZeroOne]
  · rintro _ ⟨σ, rfl⟩; exact normalizePermFixingZeroOne_apply_zero_one σ

/-- Existence of an ABCI-extension for every group `G`, class `K`, and object `X`. -/
theorem exists_isABCIExtensionObj (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)), IsABCIExtensionObj G K X T :=
  let ⟨T, hT, _⟩ := exists_isABCIExtensionObj_fixing_zero_one G K X; ⟨T, hT⟩

/-- Non-uniqueness of ABCI-extensions under left multiplication by `ν ∈ N(\widehat{G}_L)` fixing
`(0, 1)`. -/
theorem isABCIExtensionObj_insert_one_image_normalizer_mul {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    {T : Set (Equiv.Perm (ZMod 2 × G))} (hExt : IsABCIExtensionObj G K X T)
    {ν : Equiv.Perm (ZMod 2 × G)}
    (hν : ν ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))))
    (hν0 : ν (0, 1) = (0, 1)) :
    IsABCIExtensionObj G K X ({1} ∪ ((ν * ·) '' T)) := by
  refine ⟨Or.inl rfl, ?_, fun φ hφK hsub ↦ ?_⟩
  · rintro s (rfl | ⟨t, ht, rfl⟩) hs0
    · rfl
    · have hfst := (normalizer_fst_eq_of_fix_zero_one hν hν0 (t (0, 1))).symm.trans hs0
      change ν (t (0, 1)) = (0, 1); rw [hExt.2.1 t ht hfst, hν0]
  · obtain ⟨v, hv, t, ht, heq⟩ := hExt.2.2 φ hφK hsub
    refine ⟨v, hv, ν * t, Or.inr ⟨t, ht, rfl⟩, ?_⟩
    rw [heq, map_conj_inv_eq_iff_mul_inv_mem_normalizer]
    have hcancel : t * (ν * t)⁻¹ = ν⁻¹ := by group
    exact hcancel ▸ inv_mem hν

/-- Forward implication from solving sets `haarIsoSet G * T` to ABCI-extensions. -/
theorem isABCIExtensionObj_of_isHaarSolvingSetObj_iso_mul {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    {T : Set (Equiv.Perm (ZMod 2 × G))} (h1T : 1 ∈ T)
    (hT0 : ∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1))
    (hSol : IsHaarSolvingSetObj G K X (haarIsoSet G * T)) :
    IsABCIExtensionObj G K X T := by
  refine ⟨h1T, hT0, fun φ hφK hsub ↦ ?_⟩
  obtain ⟨_, ⟨α, hα, t, ht, rfl⟩, hsX⟩ :=
    hSol.1 (φ • X) hφK (isHaarObject_smul_of_map_conj_le hsub) ⟨φ, rfl⟩
  refine ⟨φ⁻¹ * (α * t), by rw [mem_objAutSubgroup_iff, mul_smul, hsX, inv_smul_smul], t, ht, ?_⟩
  rw [map_conj_inv_eq_iff_mul_inv_mem_normalizer]
  have hmul : φ * (φ⁻¹ * (α * t)) * t⁻¹ = α := by group
  rw [hmul]; exact haarIsoSet_subset_normalizer G hα

/-- For any ABCI-extension `T` (without `t (0, 1) = (0, 1)`), `haarIsoSet G * T` satisfies
Conditions (1) and (3) of `IsHaarSolvingSetObj`. -/
theorem IsABCIExtensionObj.exists_iso_mul_smul_eq {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    {T : Set (Equiv.Perm (ZMod 2 × G))} (hExt : IsABCIExtensionObj G K X T) :
    (∀ X' ∈ K, IsHaarObject G X' → ArePermIso (ZMod 2 × G) X X' →
      ∃ s ∈ haarIsoSet G * T, s • X = X') ∧
    haarIsoSet G ⊆ haarIsoSet G * T := by
  refine ⟨?_, fun α hα ↦ ⟨α, hα, 1, hExt.1, mul_one α⟩⟩
  rintro X' hX'K hX'Haar ⟨φ, rfl⟩
  obtain ⟨v, hv, t, ht, heq⟩ := hExt.2.2 φ hX'K (map_conj_le_of_isHaarObject_smul hX'Haar)
  obtain ⟨k, hk_iso⟩ := haarLeftTrans_mul_normalizer_mem_haarIsoSet
    ((map_conj_inv_eq_iff_mul_inv_mem_normalizer _ _ _).mp heq)
  let α : Equiv.Perm (ZMod 2 × G) := haarLeftTrans k * (φ * v * t⁻¹)
  refine ⟨α * t, ⟨α, hk_iso, t, ht, rfl⟩, ?_⟩
  have hαt : α * t = haarLeftTrans k * (φ * v) := by dsimp [α]; group
  have hv' : v • X = X := hv
  have hk' : haarLeftTrans k • (φ • X) = φ • X := hX'Haar ⟨k, rfl⟩
  rw [hαt, mul_smul, mul_smul, hv', hk']

/-- Exact equivalence between `haarIsoSet G * T` being a solving set and `T` being an
ABCI-extension, under `1 ∈ T` and `∀ t ∈ T, t (0, 1) = (0, 1)`. -/
theorem isHaarSolvingSetObj_iso_mul_iff_isABCIExtensionObj {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj)
    {T : Set (Equiv.Perm (ZMod 2 × G))} (h1T : 1 ∈ T) (hTfix : ∀ t ∈ T, t (0, 1) = (0, 1)) :
    IsHaarSolvingSetObj G K X (haarIsoSet G * T) ↔ IsABCIExtensionObj G K X T := by
  refine ⟨isABCIExtensionObj_of_isHaarSolvingSetObj_iso_mul h1T (fun t ht _ ↦ hTfix t ht),
    fun hExt ↦ ?_⟩
  obtain ⟨hSol1, hSol3⟩ := hExt.exists_iso_mul_smul_eq
  refine ⟨hSol1, ?_, hSol3⟩
  rintro _ ⟨α, hα, t, ht, rfl⟩ hs0
  have hαt : (α * t) (0, 1) = α (0, 1) := by change α (t (0, 1)) = α (0, 1); rw [hTfix t ht]
  rw [hαt] at hs0 ⊢; exact haarIsoSet_apply_zero_one_mem_haarPart_zero hα hs0

/-- Haar-graph specialization of `isHaarSolvingSetObj_iso_mul_iff_isABCIExtensionObj`. -/
theorem isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph (G : Type*) [Group G]
    (S : Set G) {T : Set (Equiv.Perm (ZMod 2 × G))} (h1T : 1 ∈ T)
    (hTfix : ∀ t ∈ T, t (0, 1) = (0, 1)) :
    IsHaarGraphSolvingSet G S (haarIsoSet G * T) ↔ IsABCIExtensionHaarGraph G S T :=
  isHaarSolvingSetObj_iso_mul_iff_isABCIExtensionObj (haarGraphClass G) (haarGraph G S) h1T hTfix

/-- Left-normalizing `haarIsoSet G * T` on `haarPart G 0` yields a full solving set for any
`IsABCIExtensionObj G K X T`. -/
theorem IsABCIExtensionObj.isHaarSolvingSetObj_leftNormalized_iso_mul {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    {T : Set (Equiv.Perm (ZMod 2 × G))} (hExt : IsABCIExtensionObj G K X T) :
    IsHaarSolvingSetObj G K X
      {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
        s ∈ haarIsoSet G * T} := by
  obtain ⟨hSol1, hSol3⟩ := hExt.exists_iso_mul_smul_eq
  refine ⟨fun X' hX'K hX'Haar hiso ↦ ?_, ?_, fun ψ hψ ↦ ⟨ψ, hSol3 hψ, ?_⟩⟩
  · obtain ⟨s, hs, hsX⟩ := hSol1 X' hX'K hX'Haar hiso; refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    split_ifs with h0
    · have hk' : (haarLeftTrans (s (0, 1)).2)⁻¹ • X' = X' :=
        hX'Haar (inv_mem ⟨(s (0, 1)).2, rfl⟩)
      rw [mul_smul, hsX, hk']
    · exact hsX
  · rintro _ ⟨s, _, rfl⟩ hs'0; split_ifs at hs'0 ⊢ with h0
    · rcases hs : s (0, 1) with ⟨i, g⟩; have hi : i = 0 := by rw [hs] at h0; exact h0
      subst hi; change (haarLeftTrans g)⁻¹ (s (0, 1)) = (0, 1); rw [hs]; simp
    · exact False.elim (h0 hs'0)
  · split_ifs with h0
    · have hsnd : (ψ (0, 1)).2 = 1 := haarIsoSet_apply_zero_one_snd hψ
      have hlt1 : haarLeftTrans (1 : G) = 1 := map_one (haarLeftRegHom G)
      rw [hsnd, hlt1, inv_one, one_mul]
    · rfl

/-! ### Finite Counterexample to Unnormalized Converse of Solving-Set Equivalence -/

private abbrev GZ3 := Multiplicative (ZMod 3)
private def connSetC6 : Set GZ3 := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}

private lemma mem_connSetC6_iff (z : GZ3) : z ∈ connSetC6 ↔ z ≠ 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  change Multiplicative.ofAdd a ∈ ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} : Set GZ3) ↔
    Multiplicative.ofAdd a ≠ Multiplicative.ofAdd 0
  fin_cases a <;> decide

private lemma haarGraph_connSetC6_adj (p q : ZMod 2 × GZ3) :
    (haarGraph GZ3 connSetC6).Adj p q ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  rcases zmod2_dichotomy i with rfl | rfl <;> rcases zmod2_dichotomy j with rfl | rfl
  · exact ⟨fun h ↦ False.elim (haarGraph_not_adj_same connSetC6 0 x y h),
      fun ⟨h, _⟩ ↦ False.elim (h rfl)⟩
  · change (haarGraph GZ3 connSetC6).Adj (0, x) (1, y) ↔ ((0 : ZMod 2) ≠ 1 ∧ x ≠ y)
    rw [haarGraph_adj_zero_one, mem_connSetC6_iff]
    simp only [ne_eq, zero_ne_one, not_false_eq_true, true_and, inv_mul_eq_one]
  · change (haarGraph GZ3 connSetC6).Adj (1, x) (0, y) ↔ ((1 : ZMod 2) ≠ 0 ∧ x ≠ y)
    rw [haarGraph_adj_one_zero, mem_connSetC6_iff]
    simp only [ne_eq, inv_mul_eq_one]
    exact ⟨fun h ↦ ⟨one_ne_zero, fun hxy ↦ h hxy.symm⟩, fun h hxy ↦ h.2 hxy.symm⟩
  · exact ⟨fun h ↦ False.elim (haarGraph_not_adj_same connSetC6 1 x y h),
      fun ⟨h, _⟩ ↦ False.elim (h rfl)⟩

private lemma haarGraph_connSetC6_connected : (haarGraph GZ3 connSetC6).Connected := by
  refine SimpleGraph.Connected.mk ?_
  have hadj (i j : ZMod 2) (a b : ZMod 3) (hij : i ≠ j) (hab : a ≠ b) :
      (haarGraph GZ3 connSetC6).Reachable
        (i, Multiplicative.ofAdd a) (j, Multiplicative.ofAdd b) :=
    SimpleGraph.Adj.reachable <| (haarGraph_connSetC6_adj _ _).mpr
      ⟨hij, fun h ↦ hab (Multiplicative.ofAdd.injective h)⟩
  have h01 := hadj 0 1 0 1 (by decide) (by decide)
  have h12 := h01.trans (hadj 1 0 1 2 (by decide) (by decide))
  have h20 := h12.trans (hadj 0 1 2 0 (by decide) (by decide))
  have h01' := h20.trans (hadj 1 0 0 1 (by decide) (by decide))
  have h12' := h01'.trans (hadj 0 1 1 2 (by decide) (by decide))
  have hreach (p : ZMod 2 × GZ3) :
      (haarGraph GZ3 connSetC6).Reachable (0, Multiplicative.ofAdd 0) p := by
    rcases p with ⟨i, x⟩; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases i <;> fin_cases a
    · exact SimpleGraph.Reachable.refl _
    · exact h01'
    · exact h12
    · exact h20
    · exact h01
    · exact h12'
  exact fun u v ↦ (hreach u).symm.trans (hreach v)

private lemma zmod2_step : ∀ i j d s : ZMod 2, i ≠ j → i + d ≠ s → s = j + d := by decide
private lemma zmod2_three_add_eq_zero : ∀ d : ZMod 2, 0 + d + d + d = 0 → d = 0 := by decide
private lemma zmod3_trichotomy : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
private lemma zmod3_gen_of_ne_zero : ∀ b a : ZMod 3, b ≠ 0 → a = 0 ∨ a = b ∨ a = b + b := by decide
private lemma gz3_cube_eq_one : ∀ k : GZ3, k ^ 3 = 1 := by decide

private lemma zmod3_cube_perm_formula (a0 a1 a2 : ZMod 3)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hc0 : (let q := fun y : ZMod 3 ↦ if y = 0 then a0 else if y = 1 then a1 else a2;
      q (q (q 0)) = 0))
    (hc1 : (let q := fun y : ZMod 3 ↦ if y = 0 then a0 else if y = 1 then a1 else a2;
      q (q (q 1)) = 1))
    (hc2 : (let q := fun y : ZMod 3 ↦ if y = 0 then a0 else if y = 1 then a1 else a2;
      q (q (q 2)) = 2))
    (x : ZMod 3) : (if x = 0 then a0 else if x = 1 then a1 else a2) = a0 + x := by
  dsimp only at hc0 hc1 hc2
  rcases zmod3_trichotomy a0 with rfl | rfl | rfl <;>
    rcases zmod3_trichotomy a1 with rfl | rfl | rfl <;>
    rcases zmod3_trichotomy a2 with rfl | rfl | rfl <;>
    rcases zmod3_trichotomy x with rfl | rfl | rfl <;>
    revert h01 h02 h12 hc0 hc1 hc2 <;> decide

private lemma aut_connSetC6_cube_mem_haarLeftRegSubgroup {σ : Equiv.Perm (ZMod 2 × GZ3)}
    (hσ : σ ∈ objAutSubgroup (haarGraph GZ3 connSetC6)) (hσ3 : σ ^ 3 = 1) :
    σ ∈ haarLeftRegSubgroup GZ3 := by
  have hadj_iff (p q : ZMod 2 × GZ3) :
      (haarGraph GZ3 connSetC6).Adj (σ p) (σ q) ↔ (haarGraph GZ3 connSetC6).Adj p q := by
    have hmap : permMapGraph σ (haarGraph GZ3 connSetC6) = haarGraph GZ3 connSetC6 := hσ
    conv_lhs => rw [← hmap]
    exact permMapGraph_adj_apply σ (haarGraph GZ3 connSetC6) p q
  let d : ZMod 2 := (σ (0, Multiplicative.ofAdd 0)).1
  have hstep {p q : ZMod 2 × GZ3} (hpq : (haarGraph GZ3 connSetC6).Adj p q)
      (hp : (σ p).1 = p.1 + d) : (σ q).1 = q.1 + d :=
    zmod2_step p.1 q.1 d (σ q).1 ((haarGraph_connSetC6_adj _ _).mp hpq).1
      (hp ▸ ((haarGraph_connSetC6_adj _ _).mp ((hadj_iff p q).mpr hpq)).1)
  have hadj_mk (i j : ZMod 2) (a b : ZMod 3) (hij : i ≠ j) (hab : a ≠ b) :
      (haarGraph GZ3 connSetC6).Adj (i, Multiplicative.ofAdd a) (j, Multiplicative.ofAdd b) :=
    (haarGraph_connSetC6_adj _ _).mpr ⟨hij, fun h ↦ hab (Multiplicative.ofAdd.injective h)⟩
  have hf00 : (σ (0, Multiplicative.ofAdd 0)).1 = 0 + d := (zero_add d).symm
  have hf11 := hstep (hadj_mk 0 1 0 1 (by decide) (by decide)) hf00
  have hf02 := hstep (hadj_mk 1 0 1 2 (by decide) (by decide)) hf11
  have hf10 := hstep (hadj_mk 0 1 2 0 (by decide) (by decide)) hf02
  have hf01 := hstep (hadj_mk 1 0 0 1 (by decide) (by decide)) hf10
  have hf12 := hstep (hadj_mk 0 1 1 2 (by decide) (by decide)) hf01
  have hfst_d (p : ZMod 2 × GZ3) : (σ p).1 = p.1 + d := by
    rcases p with ⟨i, x⟩; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases zmod2_dichotomy i with rfl | rfl <;> rcases zmod3_trichotomy a with rfl | rfl | rfl
    · exact hf00
    · exact hf01
    · exact hf02
    · exact hf10
    · exact hf11
    · exact hf12
  have hd0 : d = 0 := by
    have hp3 : σ (σ (σ (0, Multiplicative.ofAdd 0))) = (0, Multiplicative.ofAdd 0) := by
      simpa [pow_succ, mul_assoc] using Equiv.congr_fun hσ3 (0, Multiplicative.ofAdd 0)
    have h1 := congrArg Prod.fst hp3; rw [hfst_d, hfst_d, hfst_d] at h1
    exact zmod2_three_add_eq_zero d h1
  have hfst (p : ZMod 2 × GZ3) : (σ p).1 = p.1 := by rw [hfst_d p, hd0, add_zero]
  have hsnd_eq (x : GZ3) : (σ (1, x)).2 = (σ (0, x)).2 := by
    by_contra hne
    have hadj_σ : (haarGraph GZ3 connSetC6).Adj (σ (0, x)) (σ (1, x)) := by
      rw [haarGraph_connSetC6_adj, hfst, hfst]; exact ⟨zero_ne_one, Ne.symm hne⟩
    exact ((haarGraph_connSetC6_adj _ _).mp ((hadj_iff (0, x) (1, x)).mp hadj_σ)).2 rfl
  let f : ZMod 3 → ZMod 3 := fun a ↦ Multiplicative.toAdd (σ (0, Multiplicative.ofAdd a)).2
  have hf_step (a : ZMod 3) : σ (0, Multiplicative.ofAdd a) = (0, Multiplicative.ofAdd (f a)) :=
    Prod.ext (hfst (0, Multiplicative.ofAdd a)) rfl
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hpair : σ (0, Multiplicative.ofAdd a) = σ (0, Multiplicative.ofAdd b) := by
      rw [hf_step, hf_step, hab]
    exact Multiplicative.ofAdd.injective (congrArg Prod.snd (σ.injective hpair))
  have hf3 (a : ZMod 3) : f (f (f a)) = a := by
    have hp3 : σ (σ (σ (0, Multiplicative.ofAdd a))) = (0, Multiplicative.ofAdd a) := by
      simpa [pow_succ, mul_assoc] using Equiv.congr_fun hσ3 (0, Multiplicative.ofAdd a)
    rw [hf_step, hf_step, hf_step] at hp3
    exact Multiplicative.ofAdd.injective (congrArg Prod.snd hp3)
  have hf_ite (y : ZMod 3) : (if y = 0 then f 0 else if y = 1 then f 1 else f 2) = f y := by
    rcases zmod3_trichotomy y with rfl | rfl | rfl
    · simp
    · simp [(by decide : (1 : ZMod 3) ≠ 0)]
    · simp [(by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1)]
  have hc (y : ZMod 3) :
      (let q := fun z : ZMod 3 ↦ if z = 0 then f 0 else if z = 1 then f 1 else f 2;
        q (q (q y)) = y) := by dsimp only; rw [hf_ite, hf_ite, hf_ite]; exact hf3 y
  have hf_add (a : ZMod 3) : f a = f 0 + a := by
    rw [← hf_ite a]
    exact zmod3_cube_perm_formula (f 0) (f 1) (f 2)
      (fun h ↦ (by decide : (0 : ZMod 3) ≠ 1) (hf_inj h))
      (fun h ↦ (by decide : (0 : ZMod 3) ≠ 2) (hf_inj h))
      (fun h ↦ (by decide : (1 : ZMod 3) ≠ 2) (hf_inj h)) (hc 0) (hc 1) (hc 2) a
  refine ⟨Multiplicative.ofAdd (f 0), ?_⟩
  ext ⟨i, x⟩
  · change (haarLeftTrans (Multiplicative.ofAdd (f 0)) (i, x)).1 = (σ (i, x)).1
    rw [haarLeftTrans_apply, hfst]
  · obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases zmod2_dichotomy i with rfl | rfl
    · change (haarLeftTrans (Multiplicative.ofAdd (f 0)) (0, Multiplicative.ofAdd a)).2 =
        (σ (0, Multiplicative.ofAdd a)).2; rw [haarLeftTrans_apply, hf_step, hf_add a, ofAdd_add]
    · change (haarLeftTrans (Multiplicative.ofAdd (f 0)) (1, Multiplicative.ofAdd a)).2 =
        (σ (1, Multiplicative.ofAdd a)).2
      rw [haarLeftTrans_apply, hsnd_eq, hf_step, hf_add a, ofAdd_add]

private lemma map_conj_eq_haarLeftRegSubgroup_connSetC6 (φ : Equiv.Perm (ZMod 2 × GZ3))
    (hsub : (haarLeftRegSubgroup GZ3).map (MulAut.conj φ⁻¹).toMonoidHom ≤
      objAutSubgroup (haarGraph GZ3 connSetC6)) :
    (haarLeftRegSubgroup GZ3).map (MulAut.conj φ⁻¹).toMonoidHom = haarLeftRegSubgroup GZ3 := by
  have hle : (haarLeftRegSubgroup GZ3).map (MulAut.conj φ⁻¹).toMonoidHom ≤
      haarLeftRegSubgroup GZ3 := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine aut_connSetC6_cube_mem_haarLeftRegSubgroup (hsub ⟨_, ⟨k, rfl⟩, rfl⟩) ?_
    rw [← map_pow, ← map_pow, gz3_cube_eq_one k, map_one, map_one]
  apply le_antisymm hle
  let σ₁ : Equiv.Perm (ZMod 2 × GZ3) :=
    (MulAut.conj φ⁻¹).toMonoidHom (haarLeftTrans (Multiplicative.ofAdd 1))
  have hσ₁_mem : σ₁ ∈ (haarLeftRegSubgroup GZ3).map (MulAut.conj φ⁻¹).toMonoidHom :=
    ⟨haarLeftTrans (Multiplicative.ofAdd 1), ⟨Multiplicative.ofAdd 1, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := hle hσ₁_mem; obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective c
  have hb0 : b ≠ 0 := fun hb ↦ by
    subst hb; have hlt := (MulAut.conj φ⁻¹).injective (show σ₁ = (MulAut.conj φ⁻¹).toMonoidHom 1 by
      rw [map_one]; exact hc.symm.trans (map_one (haarLeftRegHom GZ3)))
    have hsnd := congrArg Prod.snd (Equiv.congr_fun hlt (0, 1))
    simp only [haarLeftTrans_apply, mul_one, Equiv.Perm.one_apply] at hsnd
    exact (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective hsnd)
  rintro _ ⟨k, rfl⟩; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective k
  rcases zmod3_gen_of_ne_zero b a hb0 with rfl | rfl | rfl
  · change haarLeftRegHom GZ3 1 ∈ _; rw [map_one]; exact one_mem _
  · rwa [hc]
  · change haarLeftRegHom GZ3 (Multiplicative.ofAdd b * Multiplicative.ofAdd b) ∈ _
    rw [map_mul, hc]; exact mul_mem hσ₁_mem hσ₁_mem

/-- Counterexample on the connected 6-cycle `haarGraph (Multiplicative (ZMod 3))
{ofAdd 1, ofAdd 2}` showing that `∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)` does not
suffice for `haarIsoSet G * T` to satisfy Condition (2) of `IsHaarSolvingSetObj`. -/
theorem lemma_3_4_unnormalized_counterexample :
    let G := Multiplicative (ZMod 3)
    let S : Set G := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}
    let T : Set (Equiv.Perm (ZMod 2 × G)) := {1, haarSwap G}
    (haarGraph G S).Connected ∧ 1 ∈ T ∧
      (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
      IsABCIExtensionHaarGraph G S T ∧
      IsABCIExtensionObj G Set.univ (haarGraph G S) T ∧
      (haarSwap G * haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3))) * haarSwap G ∈
        haarIsoSet G * T ∧
      ((haarSwap G * haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3))) * haarSwap G) (0, 1) =
        (0, Multiplicative.ofAdd 2) ∧
      ¬ IsHaarGraphSolvingSet G S (haarIsoSet G * T) ∧
      ¬ IsHaarSolvingSetObj G Set.univ (haarGraph G S) (haarIsoSet G * T) := by
  dsimp only
  have h1T : (1 : Equiv.Perm (ZMod 2 × GZ3)) ∈ ({1, haarSwap GZ3} : Set _) := Set.mem_insert 1 _
  have hT0 : ∀ t ∈ ({1, haarSwap GZ3} : Set (Equiv.Perm (ZMod 2 × GZ3))),
      t (0, 1) ∈ haarPart GZ3 0 → t (0, 1) = (0, 1) := by
    rintro t (rfl | rfl) ht0
    · rfl
    · change (haarSwap GZ3 (0, 1)).1 = 0 at ht0
      simp only [haarSwap_apply, zero_add] at ht0; exact False.elim (one_ne_zero ht0)
  have hExtUniv : IsABCIExtensionObj GZ3 Set.univ (haarGraph GZ3 connSetC6)
      {1, haarSwap GZ3} := by
    refine ⟨h1T, hT0, fun φ _ hsub ↦ ⟨1, one_mem _, 1, h1T, ?_⟩⟩
    rw [mul_one, map_conj_one]; exact map_conj_eq_haarLeftRegSubgroup_connSetC6 φ hsub
  let s_bad : Equiv.Perm (ZMod 2 × GZ3) :=
    (haarSwap GZ3 * haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3))) * haarSwap GZ3
  have hs_mem : s_bad ∈ haarIsoSet GZ3 * ({1, haarSwap GZ3} : Set _) :=
    ⟨haarSwap GZ3 * haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3)),
      ⟨1, 1, Multiplicative.ofAdd (1 : ZMod 3), by simp [one_ne_zero]⟩,
      haarSwap GZ3, Set.mem_insert_of_mem 1 rfl, rfl⟩
  have hs_eval : s_bad (0, 1) = (0, Multiplicative.ofAdd 2) := by
    have h1 : haarSwap GZ3 (0, (1 : GZ3)) = (1, 1) := rfl
    have h2 : haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3)) (1, 1) =
        (1, Multiplicative.ofAdd 2) := by
      rw [haarRightUpper_apply_one, one_mul, (by decide :
        (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 2)]
    change haarSwap GZ3 (haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3))
      (haarSwap GZ3 (0, 1))) = _
    rw [h1, h2, haarSwap_apply]; exact Prod.ext (by decide) rfl
  have hnot_cond2 : ¬ ∀ s ∈ haarIsoSet GZ3 * ({1, haarSwap GZ3} : Set _),
      s (0, 1) ∈ haarPart GZ3 0 → s (0, 1) = (0, 1) := fun h2 ↦ by
    have heq := h2 s_bad hs_mem (by rw [mem_haarPart_iff, hs_eval]); rw [hs_eval] at heq
    exact (by decide : (2 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective (congrArg Prod.snd heq))
  exact ⟨haarGraph_connSetC6_connected, h1T, hT0, hExtUniv.mono_class (Set.subset_univ _),
    hExtUniv, hs_mem, hs_eval, fun hSol ↦ hnot_cond2 hSol.2.1, fun hSol ↦ hnot_cond2 hSol.2.1⟩

/-! ### Conjugacy Criterion for ABCI-Objects and Class-Membership Counterexample -/

/-- Repaired conjugacy criterion for ABCI-objects `X ∈ K` scoping `φ` to `φ • X ∈ K`. -/
theorem isABCIObjectIn_iff_conj_in_aut {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    (hXK : X ∈ K) (hX : IsHaarObject G X) :
    IsABCIObjectIn G K X ↔
      ∀ φ : Equiv.Perm (ZMod 2 × G), φ • X ∈ K →
        (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
          ∃ v ∈ objAutSubgroup X,
            (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
              haarLeftRegSubgroup G := by
  have hmul1 : haarIsoSet G * ({1} : Set (Equiv.Perm (ZMod 2 × G))) = haarIsoSet G := by simp
  rw [isABCIObjectIn_iff_isHaarSolvingSetObj_haarIsoSet hXK hX, ← hmul1,
    isHaarSolvingSetObj_iso_mul_iff_isABCIExtensionObj K X (Set.mem_singleton 1) (by simp),
    isABCIExtensionObj_def]
  refine ⟨fun ⟨_, _, h⟩ φ hφK hsub ↦ ?_, fun h ↦ ⟨Set.mem_singleton 1, by rintro _ rfl _; rfl, ?_⟩⟩
  · obtain ⟨v, hv, t, ht, heq⟩ := h φ hφK hsub; rw [Set.mem_singleton_iff] at ht; subst ht
    exact ⟨v, hv, heq.trans (map_conj_one _)⟩
  · intro φ hφK hsub; obtain ⟨v, hv, heq⟩ := h φ hφK hsub
    exact ⟨v, hv, 1, Set.mem_singleton 1, heq.trans (map_conj_one _).symm⟩

/-- Unscoped (`K = Set.univ`) specialization of `isABCIObjectIn_iff_conj_in_aut`. -/
theorem isABCIObjectIn_univ_iff_conj_in_aut {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {X : Obj} (hX : IsHaarObject G X) :
    IsABCIObjectIn G Set.univ X ↔
      ∀ φ : Equiv.Perm (ZMod 2 × G),
        (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
          ∃ v ∈ objAutSubgroup X,
            (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
              haarLeftRegSubgroup G := by
  simpa using isABCIObjectIn_iff_conj_in_aut (Set.mem_univ X) hX

/-- Haar-graph specialization of `isABCIObjectIn_iff_conj_in_aut`. -/
theorem isABCIGraph_iff_conj_in_aut (G : Type*) [Group G] (S : Set G) :
    IsABCIGraph G S ↔
      ∀ φ : Equiv.Perm (ZMod 2 × G),
        permMapGraph φ (haarGraph G S) ∈ haarGraphClass G →
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
            objAutSubgroup (haarGraph G S) →
          ∃ v ∈ objAutSubgroup (haarGraph G S),
            (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
              haarLeftRegSubgroup G := by
  rw [isABCIGraph_iff_isABCIObjectIn,
    isABCIObjectIn_iff_conj_in_aut (K := haarGraphClass G) ⟨S, rfl⟩ (isHaarObject_haarGraph G S)]
  simp_rw [perm_smul_simpleGraph]

private abbrev GZ2 := Multiplicative (ZMod 2)

private lemma gz2_dichotomy (x : GZ2) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective x
  rcases zmod2_dichotomy b with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma set_gz2_cases (S : Set GZ2) :
    S = ∅ ∨ S = {(1 : GZ2)} ∨ S = {Multiplicative.ofAdd 1} ∨ S = Set.univ := by
  have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : GZ2) :=
    fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
  by_cases h0 : (1 : GZ2) ∈ S <;> by_cases h1 : Multiplicative.ofAdd 1 ∈ S
  · refine Or.inr (Or.inr (Or.inr (Set.ext fun x ↦ ?_)))
    rcases gz2_dichotomy x with rfl | rfl <;> simp [h0, h1]
  · refine Or.inr (Or.inl (Set.ext fun x ↦ ?_))
    rcases gz2_dichotomy x with rfl | rfl <;> simp [h0, h1, h10]
  · refine Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_)))
    rcases gz2_dichotomy x with rfl | rfl <;> simp [h0, h1, h10.symm]
  · refine Or.inl (Set.ext fun x ↦ ?_)
    rcases gz2_dichotomy x with rfl | rfl <;> simp [h0, h1]

private lemma singleton_adj_unique_gz2 (c : GZ2) {p q₁ q₂ : ZMod 2 × GZ2}
    (h1 : (haarGraph GZ2 {c}).Adj p q₁) (h2 : (haarGraph GZ2 {c}).Adj p q₂) : q₁ = q₂ := by
  rcases p with ⟨i, x⟩; rcases q₁ with ⟨j₁, y₁⟩; rcases q₂ with ⟨j₂, y₂⟩
  rcases zmod2_dichotomy i with rfl | rfl <;> rcases zmod2_dichotomy j₁ with rfl | rfl <;>
    rcases zmod2_dichotomy j₂ with rfl | rfl
  · exact False.elim (haarGraph_not_adj_same {c} 0 x y₁ h1)
  · exact False.elim (haarGraph_not_adj_same {c} 0 x y₁ h1)
  · exact False.elim (haarGraph_not_adj_same {c} 0 x y₂ h2)
  · exact Prod.ext rfl (mul_left_cancel (((haarGraph_adj_zero_one {c} x y₁).mp h1).trans
      ((haarGraph_adj_zero_one {c} x y₂).mp h2).symm))
  · exact Prod.ext rfl (inv_inj.mp (mul_right_cancel
      (((haarGraph_adj_one_zero {c} x y₁).mp h1).trans
        ((haarGraph_adj_one_zero {c} x y₂).mp h2).symm)))
  · exact False.elim (haarGraph_not_adj_same {c} 1 x y₂ h2)
  · exact False.elim (haarGraph_not_adj_same {c} 1 x y₁ h1)
  · exact False.elim (haarGraph_not_adj_same {c} 1 x y₁ h1)

private lemma isABCIGraphGroup_gz2 : IsABCIGraphGroup GZ2 := by
  intro S T
  refine ⟨fun ⟨e⟩ ↦ ?_, by rintro ⟨ψ, _, hmap⟩; exact ⟨hmap ▸ isoPermMapGraph ψ (haarGraph GZ2 S)⟩⟩
  by_cases hST : S = T
  · subst hST; exact ⟨1, one_mem_haarIsoSet GZ2, permMapGraph_one _⟩
  have ha_inv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  have haa : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have ha_ne : (1 : GZ2) ≠ Multiplicative.ofAdd 1 := by decide
  have h_no_empty {U : Set GZ2} (hu : U.Nonempty) (f : haarGraph GZ2 ∅ ≃g haarGraph GZ2 U) :
      False := by
    rcases hu with ⟨c, hc⟩
    have hadj : (haarGraph GZ2 U).Adj (0, 1) (1, c) := by
      rw [haarGraph_adj_zero_one, inv_one, one_mul]; exact hc
    rcases (haarGraph_adj ∅ _ _).mp (f.symm.map_adj_iff.mpr hadj) with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      exact h
  have h_no_univ (c : GZ2) (f : haarGraph GZ2 Set.univ ≃g haarGraph GZ2 {c}) : False :=
    ha_ne (congrArg Prod.snd (f.injective (singleton_adj_unique_gz2 c
      (f.map_adj_iff.mpr ((haarGraph_adj_zero_one _ 1 1).mpr (Set.mem_univ _)))
      (f.map_adj_iff.mpr ((haarGraph_adj_zero_one _ 1 _).mpr (Set.mem_univ _))))))
  rcases set_gz2_cases S with rfl | rfl | rfl | rfl <;>
    rcases set_gz2_cases T with rfl | rfl | rfl | rfl
  · exact False.elim (hST rfl)
  · exact False.elim (h_no_empty ⟨1, rfl⟩ e)
  · exact False.elim (h_no_empty ⟨_, rfl⟩ e)
  · exact False.elim (h_no_empty ⟨1, trivial⟩ e)
  · exact False.elim (h_no_empty ⟨1, rfl⟩ e.symm)
  · exact False.elim (hST rfl)
  · refine ⟨haarRightUpper (Multiplicative.ofAdd (1 : ZMod 2)),
      ⟨0, 1, Multiplicative.ofAdd (1 : ZMod 2), by simp⟩, ?_⟩
    rw [permMapGraph_haarRightUpper, ha_inv]; congr 1; ext x; simp
  · exact False.elim (h_no_univ 1 e.symm)
  · exact False.elim (h_no_empty ⟨_, rfl⟩ e.symm)
  · refine ⟨haarRightUpper (Multiplicative.ofAdd (1 : ZMod 2)),
      ⟨0, 1, Multiplicative.ofAdd (1 : ZMod 2), by simp⟩, ?_⟩
    rw [permMapGraph_haarRightUpper, ha_inv]; congr 1; ext x; simp [haa]
  · exact False.elim (hST rfl)
  · exact False.elim (h_no_univ _ e.symm)
  · exact False.elim (h_no_empty ⟨1, trivial⟩ e.symm)
  · exact False.elim (h_no_univ 1 e)
  · exact False.elim (h_no_univ _ e)
  · exact False.elim (hST rfl)

/-- Counterexample on `G = Multiplicative (ZMod 2)` and `S = {1}` (`2 K_2`) showing that without
the class-membership guard `φ • X ∈ K`, a group can satisfy `IsABCIGraphGroup G` while admitting
`φ` with `φ⁻¹ \widehat{G}_L φ ≤ objAutSubgroup (haarGraph G S)` not conjugate to `\widehat{G}_L`
inside `objAutSubgroup (haarGraph G S)`. -/
theorem cor_3_5_and_3_15_missing_class_mem_counterexample :
    let G := Multiplicative (ZMod 2)
    let S : Set G := {(1 : G)}
    let φ : Equiv.Perm (ZMod 2 × G) := Equiv.swap (0, Multiplicative.ofAdd (1 : ZMod 2)) (1, 1)
    IsABCIGraphGroup G ∧ IsABCIGroupFor G (haarGraphClass G) ∧
      IsABCIObjectIn G (haarGraphClass G) (haarGraph G S) ∧
      permMapGraph φ (haarGraph G S) ∉ haarGraphClass G ∧
      (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
        objAutSubgroup (haarGraph G S) ∧
      ¬ ∃ v ∈ objAutSubgroup (haarGraph G S),
        (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
          haarLeftRegSubgroup G := by
  dsimp only
  let a : GZ2 := Multiplicative.ofAdd 1; let S : Set GZ2 := {(1 : GZ2)}
  let φ : Equiv.Perm (ZMod 2 × GZ2) := Equiv.swap (0, a) (1, 1)
  have ha_ne : a ≠ 1 := by decide
  have ha_inv : a⁻¹ = a := by decide
  have haa : a * a = 1 := by decide
  have hne01_0a : ((0 : ZMod 2), (1 : GZ2)) ≠ (0, a) := fun h ↦ ha_ne (congrArg Prod.snd h).symm
  have hne01_11 : ((0 : ZMod 2), (1 : GZ2)) ≠ (1, 1) := fun h ↦ zero_ne_one (congrArg Prod.fst h)
  have hne1a_0a : ((1 : ZMod 2), a) ≠ (0, a) := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hne1a_11 : ((1 : ZMod 2), a) ≠ (1, 1) := fun h ↦ ha_ne (congrArg Prod.snd h)
  have hnot_mem : permMapGraph φ (haarGraph GZ2 S) ∉ haarGraphClass GZ2 := fun hmem ↦ by
    refine ((mem_haarGraphClass_iff_isHaarObject).mp hmem).2 0 1 a ?_
    rw [permMapGraph_adj, Equiv.swap_inv]; change (haarGraph GZ2 S).Adj (φ (0, 1)) (φ (0, a))
    rw [Equiv.swap_apply_of_ne_of_ne hne01_0a hne01_11, Equiv.swap_apply_left,
      haarGraph_adj_zero_one, inv_one, one_mul]; exact Set.mem_singleton 1
  have hconj_a : φ⁻¹ * haarLeftTrans a * φ = haarInvSwap GZ2 := by
    rw [Equiv.swap_inv]; have h11_0 : (1 : ZMod 2) + 1 = 0 := by decide
    refine Equiv.ext fun ⟨i, x⟩ ↦ ?_
    change φ (haarLeftTrans a (φ (i, x))) = haarInvSwap GZ2 (i, x)
    rcases gz2_dichotomy x with rfl | rfl <;> rcases zmod2_dichotomy i with rfl | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hne01_0a hne01_11, haarLeftTrans_apply, mul_one,
        Equiv.swap_apply_left, haarInvSwap_apply, zero_add, inv_one]
    · rw [Equiv.swap_apply_right, haarLeftTrans_apply, haa,
        Equiv.swap_apply_of_ne_of_ne hne01_0a hne01_11, haarInvSwap_apply, h11_0, inv_one]
    · rw [Equiv.swap_apply_left, haarLeftTrans_apply, mul_one,
        Equiv.swap_apply_of_ne_of_ne hne1a_0a hne1a_11, haarInvSwap_apply, zero_add, ha_inv]
    · rw [Equiv.swap_apply_of_ne_of_ne hne1a_0a hne1a_11, haarLeftTrans_apply, haa,
        Equiv.swap_apply_right, haarInvSwap_apply, h11_0, ha_inv]
  have hsub : (haarLeftRegSubgroup GZ2).map (MulAut.conj φ⁻¹).toMonoidHom ≤
      objAutSubgroup (haarGraph GZ2 S) := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; rcases gz2_dichotomy g with rfl | rfl
    · rw [map_one, map_one]; exact one_mem _
    · change φ⁻¹ * haarLeftTrans a * (φ⁻¹)⁻¹ ∈ objAutSubgroup (haarGraph GZ2 S)
      rw [inv_inv, hconj_a, mem_objAutSubgroup_iff, perm_smul_simpleGraph]
      exact permMapGraph_haarInvSwap S
  have hnot_conj : ¬ ∃ v ∈ objAutSubgroup (haarGraph GZ2 S),
      (haarLeftRegSubgroup GZ2).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
        haarLeftRegSubgroup GZ2 := by
    rintro ⟨v, hv, heq⟩
    have hmem : (φ * v)⁻¹ * haarLeftTrans a * (φ * v) ∈ haarLeftRegSubgroup GZ2 := by
      rw [← heq]; exact ⟨haarLeftTrans a, ⟨a, rfl⟩, by simp [mul_assoc]⟩
    rcases hmem with ⟨g, hg⟩; change haarLeftTrans g = _ at hg
    have hgv : v * haarLeftTrans g = haarInvSwap GZ2 * v := by
      calc v * haarLeftTrans g = v * ((φ * v)⁻¹ * haarLeftTrans a * (φ * v)) := by rw [hg]
        _ = (φ⁻¹ * haarLeftTrans a * φ) * v := by group
        _ = haarInvSwap GZ2 * v := by rw [hconj_a]
    have hadj_swap (p : ZMod 2 × GZ2) : (haarGraph GZ2 S).Adj p (haarInvSwap GZ2 p) := by
      rcases p with ⟨i, x⟩
      have hx2 : x⁻¹ * x⁻¹ = 1 := by rcases gz2_dichotomy x with rfl | rfl <;> decide
      have hxx : x * x = 1 := by rcases gz2_dichotomy x with rfl | rfl <;> decide
      rcases zmod2_dichotomy i with rfl | rfl
      · exact (haarGraph_adj_zero_one S x x⁻¹).mpr (hx2 ▸ Set.mem_singleton 1)
      · exact (haarGraph_adj_one_zero S x x⁻¹).mpr ((inv_inv x).symm ▸ hxx ▸ Set.mem_singleton 1)
    have hv_map : permMapGraph v (haarGraph GZ2 S) = haarGraph GZ2 S := hv
    have hadj_v := (permMapGraph_adj_apply v (haarGraph GZ2 S) (0, 1) (haarLeftTrans g (0, 1))).mp
    rw [hv_map, show v (haarLeftTrans g (0, 1)) = haarInvSwap GZ2 (v (0, 1)) from
      Equiv.congr_fun hgv (0, 1)] at hadj_v
    have hlt_app : (0, g) = haarLeftTrans g (0, 1) := by simp [haarLeftTrans_apply]
    rw [← hlt_app] at hadj_v; exact haarGraph_not_adj_same S 0 1 g (hadj_v (hadj_swap (v (0, 1))))
  exact ⟨isABCIGraphGroup_gz2, (isABCIGraphGroup_iff_isABCIGroupFor GZ2).mp isABCIGraphGroup_gz2,
    (isABCIGraph_iff_isABCIObjectIn GZ2 S).mp (isABCIGraphGroup_gz2 S),
    hnot_mem, hsub, hnot_conj⟩

/-! ### Quotient Transversals of Solving Sets -/

/-- The unnormalized left-`haarIsoSet` relation `s₁ = ν * s₂` (`ν ∈ haarIsoSet G`). -/
def isoLeftRel (G : Type*) [Group G] (s₁ s₂ : Equiv.Perm (ZMod 2 × G)) : Prop :=
  ∃ ν ∈ haarIsoSet G, s₁ = ν * s₂

/-- Definitional unfolding of `isoLeftRel`. -/
lemma isoLeftRel_def (G : Type*) [Group G] (s₁ s₂ : Equiv.Perm (ZMod 2 × G)) :
    isoLeftRel G s₁ s₂ = ∃ ν ∈ haarIsoSet G, s₁ = ν * s₂ := rfl

/-- Counterexample showing that `isoLeftRel G` restricted to the Haar-graph solving set
`Sol = haarIsoSet G` of the connected 6-cycle on `Multiplicative (ZMod 3)` is neither symmetric nor
transitive (hence not an equivalence relation). -/
theorem lemma_3_6_isoRel_not_equiv_counterexample :
    let G := Multiplicative (ZMod 3)
    let S : Set G := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 2}
    let Sol : Set (Equiv.Perm (ZMod 2 × G)) := haarIsoSet G
    IsHaarGraphSolvingSet G S Sol ∧
      ¬ Std.Symm (Subrel (isoLeftRel G) (· ∈ Sol)) ∧
      ¬ IsTrans Sol (Subrel (isoLeftRel G) (· ∈ Sol)) ∧
      ¬ Equivalence (Subrel (isoLeftRel G) (· ∈ Sol)) := by
  dsimp only
  have hSol : IsHaarGraphSolvingSet GZ3 connSetC6 (haarIsoSet GZ3) :=
    (isABCIGraph_iff_isHaarGraphSolvingSet_haarIsoSet GZ3 connSetC6).mp <| by
      rw [isABCIGraph_iff_conj_in_aut]
      exact fun φ _ hsub ↦ ⟨1, one_mem _, by
        rw [mul_one]; exact map_conj_eq_haarLeftRegSubgroup_connSetC6 φ hsub⟩
  let x : haarIsoSet GZ3 :=
    ⟨haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3)),
      0, 1, Multiplicative.ofAdd (1 : ZMod 3), by simp⟩
  let y : haarIsoSet GZ3 := ⟨1, one_mem_haarIsoSet GZ3⟩
  let z : haarIsoSet GZ3 := ⟨haarSwap GZ3, 1, 1, 1, by simp [one_ne_zero]⟩
  have hnot_xz : ¬ Subrel (isoLeftRel GZ3) (· ∈ haarIsoSet GZ3) x z := by
    rintro ⟨ν, hν, heq⟩
    have hν_eq : ν = haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3)) * haarSwap GZ3 := by
      calc ν = (ν * haarSwap GZ3) * haarSwap GZ3 := by rw [mul_assoc, haarSwap_mul_self, mul_one]
        _ = haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3)) * haarSwap GZ3 := by rw [← heq]
    have hsnd := haarIsoSet_apply_zero_one_snd hν; rw [hν_eq] at hsnd
    change (haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3)) (haarSwap GZ3 (0, 1))).2 = 1 at hsnd
    rw [haarSwap_apply, zero_add, haarRightUpper_apply_one, one_mul] at hsnd
    exact (by decide : (-(1 : ZMod 3)) ≠ 0) (Multiplicative.ofAdd.injective hsnd)
  have hzx : Subrel (isoLeftRel GZ3) (· ∈ haarIsoSet GZ3) z x := by
    refine ⟨haarSwap GZ3 * haarRightUpper (Multiplicative.ofAdd (2 : ZMod 3)),
      ⟨1, 1, Multiplicative.ofAdd (2 : ZMod 3), by simp [one_ne_zero]⟩, ?_⟩
    change haarSwap GZ3 = haarSwap GZ3 * haarRightUpper (Multiplicative.ofAdd (2 : ZMod 3)) *
      haarRightUpper (Multiplicative.ofAdd (1 : ZMod 3))
    rw [mul_assoc, ← haarRightUpper_mul,
      (by decide : Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd 1 = 1),
      haarRightUpper_one, mul_one]
  exact ⟨hSol, fun hsymm ↦ hnot_xz (hsymm.symm z x hzx),
    fun htrans ↦ hnot_xz (htrans.trans x y z ⟨x.1, x.2, (mul_one x.1).symm⟩
      ⟨haarSwap GZ3, z.2, (haarSwap_mul_self GZ3).symm⟩), fun heqv ↦ hnot_xz (heqv.symm hzx)⟩

/-- Left-coset equivalence relation `s₁ = ν * s₂` (`ν ∈ N(\widehat{G}_L)`) modulo the full
normalizer of `haarLeftRegSubgroup G`. -/
def normalizerLeftRel (G : Type*) [Group G] (s₁ s₂ : Equiv.Perm (ZMod 2 × G)) : Prop :=
  ∃ ν ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))), s₁ = ν * s₂

/-- Definitional unfolding of `normalizerLeftRel`. -/
lemma normalizerLeftRel_def (G : Type*) [Group G] (s₁ s₂ : Equiv.Perm (ZMod 2 × G)) :
    normalizerLeftRel G s₁ s₂ =
      ∃ ν ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))),
        s₁ = ν * s₂ := rfl

/-- `normalizerLeftRel G` is a genuine equivalence relation on `Equiv.Perm (ZMod 2 × G)`. -/
theorem equivalence_normalizerLeftRel (G : Type*) [Group G] :
    Equivalence (normalizerLeftRel G) where
  refl s := ⟨1, one_mem _, (one_mul s).symm⟩
  symm := by rintro _ _ ⟨ν, hν, rfl⟩; exact ⟨ν⁻¹, inv_mem hν, by group⟩
  trans := by rintro _ _ _ ⟨ν₁, hν₁, rfl⟩ ⟨ν₂, hν₂, rfl⟩; exact ⟨ν₁ * ν₂, mul_mem hν₁ hν₂, by group⟩

/-- A normalizer left-coset transversal `T ⊆ Sol` containing `1`. -/
def IsNormalizerLeftTransversal (G : Type*) [Group G]
    (Sol T : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  T ⊆ Sol ∧ 1 ∈ T ∧ ∀ s ∈ Sol, ∃! t, t ∈ T ∧ normalizerLeftRel G t s

/-- Definitional unfolding of `IsNormalizerLeftTransversal`. -/
lemma isNormalizerLeftTransversal_def (G : Type*) [Group G]
    (Sol T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsNormalizerLeftTransversal G Sol T =
      (T ⊆ Sol ∧ 1 ∈ T ∧ ∀ s ∈ Sol, ∃! t, t ∈ T ∧ normalizerLeftRel G t s) := rfl

/-- In any `IsNormalizerLeftTransversal G Sol T`, `1` is the unique element normalizing
`haarLeftRegSubgroup G`. -/
theorem IsNormalizerLeftTransversal.inter_normalizer_eq_singleton_one {G : Type*} [Group G]
    {Sol T : Set (Equiv.Perm (ZMod 2 × G))} (hT : IsNormalizerLeftTransversal G Sol T) :
    T ∩ (Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) :
      Set (Equiv.Perm (ZMod 2 × G))) = {1} := by
  ext t; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨htT, htN⟩ ↦ ?_, by rintro rfl; exact ⟨hT.2.1, one_mem _⟩⟩
  obtain ⟨_, _, hu_uniq⟩ := hT.2.2 1 (hT.1 hT.2.1)
  exact (hu_uniq t ⟨htT, t, htN, (mul_one t).symm⟩).trans
    (hu_uniq 1 ⟨hT.2.1, (equivalence_normalizerLeftRel G).refl 1⟩).symm

/-- Every subset `Sol` containing `1` admits a normalizer left-coset transversal `T` with
`1 ∈ T`. -/
theorem exists_isNormalizerLeftTransversal (G : Type*) [Group G]
    {Sol : Set (Equiv.Perm (ZMod 2 × G))} (h1 : 1 ∈ Sol) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)), IsNormalizerLeftTransversal G Sol T := by
  classical
  let eqv := equivalence_normalizerLeftRel G
  let cls (s : Equiv.Perm (ZMod 2 × G)) : Set (Equiv.Perm (ZMod 2 × G)) :=
    {u ∈ Sol | normalizerLeftRel G u s}
  let fam : Set (Set (Equiv.Perm (ZMod 2 × G))) := {C | ∃ s ∈ Sol, cls s = C}
  have hcls_eq {s₁ s₂ : Equiv.Perm (ZMod 2 × G)} (hrel : normalizerLeftRel G s₁ s₂) :
      cls s₁ = cls s₂ := Set.ext fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hu₁ ↦ eqv.trans hu₁ hrel, fun hu₂ ↦ eqv.trans hu₂ (eqv.symm hrel)⟩
  have hne (C : fam) : C.1.Nonempty := by
    rcases C.2 with ⟨s, hs, hCs⟩; rw [← hCs]; exact ⟨s, hs, eqv.refl s⟩
  let rep (C : fam) : Equiv.Perm (ZMod 2 × G) := if C.1 = cls 1 then 1 else (hne C).some
  have hrep_mem (C : fam) : rep C ∈ C.1 := by
    dsimp [rep]
    split_ifs with hC1
    · rw [hC1]; exact ⟨h1, eqv.refl 1⟩
    · exact (hne C).some_mem
  refine ⟨Set.range rep, ?_, ⟨⟨cls 1, 1, h1, rfl⟩, by simp [rep]⟩, fun s hs ↦ ?_⟩
  · rintro _ ⟨C, rfl⟩; rcases C.2 with ⟨s, _, hCs⟩; exact (hCs ▸ hrep_mem C).1
  · let Cs : fam := ⟨cls s, s, hs, rfl⟩
    refine ⟨rep Cs, ⟨⟨Cs, rfl⟩, (hrep_mem Cs).2⟩, ?_⟩
    rintro _ ⟨⟨C', rfl⟩, hrel'⟩; rcases C'.2 with ⟨s', _, hC'⟩
    exact congrArg rep (Subtype.ext (hC'.symm.trans
      (hcls_eq (eqv.trans (eqv.symm (hC' ▸ hrep_mem C').2) hrel'))))

/-- Repaired quotient-transversal theorem: any normalizer left-coset transversal `T` (with `1 ∈ T`)
of a solving set `Sol` for `X` in `K` is an ABCI-extension of `G` with respect to `X` in `K`. -/
theorem isABCIExtensionObj_of_normalizerQuotientTransversal {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    {Sol T : Set (Equiv.Perm (ZMod 2 × G))}
    (hSol : IsHaarSolvingSetObj G K X Sol) (hT : IsNormalizerLeftTransversal G Sol T) :
    IsABCIExtensionObj G K X T := by
  refine ⟨hT.2.1, fun t ht ↦ hSol.2.1 t (hT.1 ht), fun φ hφK hsub ↦ ?_⟩
  obtain ⟨s, hs, hsX⟩ := hSol.1 (φ • X) hφK (isHaarObject_smul_of_map_conj_le hsub) ⟨φ, rfl⟩
  obtain ⟨t, ⟨htT, ν, hν, hts⟩, _⟩ := hT.2.2 s hs
  refine ⟨φ⁻¹ * s, by rw [mem_objAutSubgroup_iff, mul_smul, hsX, inv_smul_smul], t, htT, ?_⟩
  rw [map_conj_inv_eq_iff_mul_inv_mem_normalizer, hts]
  have hmul : φ * (φ⁻¹ * s) * (ν * s)⁻¹ = ν⁻¹ := by group
  rw [hmul]; exact inv_mem hν

/-- Every solving set `Sol` for `X` in `K` contains a normalizer left-coset transversal `T` that is
an ABCI-extension. -/
theorem exists_normalizerTransversal_isABCIExtensionObj {G : Type*} [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj} {X : Obj}
    {Sol : Set (Equiv.Perm (ZMod 2 × G))} (hSol : IsHaarSolvingSetObj G K X Sol) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)),
      IsNormalizerLeftTransversal G Sol T ∧ IsABCIExtensionObj G K X T :=
  let ⟨T, hT⟩ := exists_isNormalizerLeftTransversal G (hSol.2.2 (one_mem_haarIsoSet G))
  ⟨T, hT, isABCIExtensionObj_of_normalizerQuotientTransversal hSol hT⟩

end ObjectLevel

/-! ### Class-Level Solving Sets and ABCI-Extensions -/

section ClassLevel

/-- Class-level solving set for a class `K` of combinatorial objects on `ZMod 2 × G`. -/
def IsHaarSolvingSetClass (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj)
    (S : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  (∀ X ∈ K, IsHaarObject G X → ∀ X' ∈ K, IsHaarObject G X' →
    ArePermIso (ZMod 2 × G) X X' → ∃ s ∈ S, s • X = X') ∧
  (∀ s ∈ S, s (0, 1) ∈ haarPart G 0 → s (0, 1) = (0, 1)) ∧ haarIsoSet G ⊆ S

/-- Definitional unfolding of `IsHaarSolvingSetClass`. -/
lemma isHaarSolvingSetClass_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj)
    (S : Set (Equiv.Perm (ZMod 2 × G))) :
    IsHaarSolvingSetClass G K S =
      ((∀ X ∈ K, IsHaarObject G X → ∀ X' ∈ K, IsHaarObject G X' →
        ArePermIso (ZMod 2 × G) X X' → ∃ s ∈ S, s • X = X') ∧
      (∀ s ∈ S, s (0, 1) ∈ haarPart G 0 → s (0, 1) = (0, 1)) ∧ haarIsoSet G ⊆ S) := rfl

/-- Characterization of `IsHaarSolvingSetClass` via `IsHaarSolvingSetObj`. -/
theorem isHaarSolvingSetClass_iff_forall_obj (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj)
    (S : Set (Equiv.Perm (ZMod 2 × G))) :
    IsHaarSolvingSetClass G K S ↔
      (∀ s ∈ S, s (0, 1) ∈ haarPart G 0 → s (0, 1) = (0, 1)) ∧ haarIsoSet G ⊆ S ∧
        ∀ X ∈ K, IsHaarObject G X → IsHaarSolvingSetObj G K X S :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, fun X hXK hX ↦ ⟨h1 X hXK hX, h2, h3⟩⟩,
    fun ⟨h2, h3, hobj⟩ ↦ ⟨fun X hXK hX ↦ (hobj X hXK hX).1, h2, h3⟩⟩

/-- Class-level ABCI-extension of `G` with respect to a class `K`. -/
def IsABCIExtensionClass (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
    ∀ X ∈ K, IsHaarObject G X →
      ∀ φ : Equiv.Perm (ZMod 2 × G), φ • X ∈ K →
        (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
          ∃ v ∈ objAutSubgroup X, ∃ t ∈ T,
            (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
              (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom

/-- Definitional unfolding of `IsABCIExtensionClass`. -/
lemma isABCIExtensionClass_def (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionClass G K T =
      (1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
        ∀ X ∈ K, IsHaarObject G X →
          ∀ φ : Equiv.Perm (ZMod 2 × G), φ • X ∈ K →
            (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
              ∃ v ∈ objAutSubgroup X, ∃ t ∈ T,
                (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
                  (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom) := rfl

/-- Characterization of `IsABCIExtensionClass` via `IsABCIExtensionObj`. -/
theorem isABCIExtensionClass_iff_forall_obj (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj)
    (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionClass G K T ↔
      1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
        ∀ X ∈ K, IsHaarObject G X → IsABCIExtensionObj G K X T :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun X hXK hX ↦ ⟨h1, h2, h3 X hXK hX⟩⟩,
    fun ⟨h1, h2, hobj⟩ ↦ ⟨h1, h2, fun X hXK hX ↦ (hobj X hXK hX).2.2⟩⟩

/-- Normalized existence of class-level ABCI-extensions fixing `(0, 1)`. -/
theorem exists_isABCIExtensionClass_fixing_zero_one (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)),
      IsABCIExtensionClass G K T ∧ ∀ t ∈ T, t (0, 1) = (0, 1) := by
  refine ⟨Set.range (normalizePermFixingZeroOne (G := G)),
    ⟨⟨1, normalizePermFixingZeroOne_one G⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨σ, rfl⟩ _; exact normalizePermFixingZeroOne_apply_zero_one σ
  · intro _ _ _ φ _ _; refine ⟨1, one_mem _, normalizePermFixingZeroOne φ, ⟨φ, rfl⟩, ?_⟩
    rw [mul_one, map_conj_normalizePermFixingZeroOne]
  · rintro _ ⟨σ, rfl⟩; exact normalizePermFixingZeroOne_apply_zero_one σ

/-- Existence of a class-level ABCI-extension for every group `G` and class `K`. -/
theorem exists_isABCIExtensionClass (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)), IsABCIExtensionClass G K T :=
  let ⟨T, hT, _⟩ := exists_isABCIExtensionClass_fixing_zero_one G K; ⟨T, hT⟩

/-- Forward implication from class-level solving sets to class-level ABCI-extensions. -/
theorem isABCIExtensionClass_of_isHaarSolvingSetClass_iso_mul {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj}
    {T : Set (Equiv.Perm (ZMod 2 × G))} (h1T : 1 ∈ T)
    (hSol : IsHaarSolvingSetClass G K (haarIsoSet G * T)) : IsABCIExtensionClass G K T := by
  rw [isHaarSolvingSetClass_iff_forall_obj] at hSol
  have hT0 : ∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1) :=
    fun t ht ↦ hSol.1 t ⟨1, one_mem_haarIsoSet G, t, ht, one_mul t⟩
  rw [isABCIExtensionClass_iff_forall_obj]
  exact ⟨h1T, hT0, fun X hXK hX ↦
    isABCIExtensionObj_of_isHaarSolvingSetObj_iso_mul h1T hT0 (hSol.2.2 X hXK hX)⟩

/-- Repaired class-level equivalence between `haarIsoSet G * T` solving `K` and `T` being an
ABCI-extension for `K`, under `1 ∈ T` and `∀ t ∈ T, t (0, 1) = (0, 1)`. -/
theorem isHaarSolvingSetClass_iso_mul_iff_isABCIExtensionClass {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj)
    {T : Set (Equiv.Perm (ZMod 2 × G))} (h1T : 1 ∈ T) (hTfix : ∀ t ∈ T, t (0, 1) = (0, 1)) :
    IsHaarSolvingSetClass G K (haarIsoSet G * T) ↔ IsABCIExtensionClass G K T := by
  refine ⟨isABCIExtensionClass_of_isHaarSolvingSetClass_iso_mul h1T, fun hExt ↦ ?_⟩
  rw [isABCIExtensionClass_iff_forall_obj] at hExt; rw [isHaarSolvingSetClass_iff_forall_obj]
  refine ⟨?_, fun α hα ↦ ⟨α, hα, 1, h1T, mul_one α⟩, fun X hXK hX ↦
    (isHaarSolvingSetObj_iso_mul_iff_isABCIExtensionObj K X h1T hTfix).mpr (hExt.2.2 X hXK hX)⟩
  rintro _ ⟨α, hα, t, ht, rfl⟩ hs0
  have hαt : (α * t) (0, 1) = α (0, 1) := by change α (t (0, 1)) = α (0, 1); rw [hTfix t ht]
  rw [hαt] at hs0 ⊢; exact haarIsoSet_apply_zero_one_mem_haarPart_zero hα hs0

/-- Left-normalizing `haarIsoSet G * T` on `haarPart G 0` yields a class-level solving set. -/
theorem IsABCIExtensionClass.isHaarSolvingSetClass_leftNormalized_iso_mul {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj}
    {T : Set (Equiv.Perm (ZMod 2 × G))} (hExt : IsABCIExtensionClass G K T) :
    IsHaarSolvingSetClass G K
      {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
        s ∈ haarIsoSet G * T} := by
  rw [isABCIExtensionClass_iff_forall_obj] at hExt
  have h1_dummy : IsABCIExtensionObj G (∅ : Set (SimpleGraph (ZMod 2 × G))) ⊥ T :=
    ⟨hExt.1, hExt.2.1, fun _ h ↦ False.elim h⟩
  have hbase := h1_dummy.isHaarSolvingSetObj_leftNormalized_iso_mul
  rw [isHaarSolvingSetClass_iff_forall_obj]
  exact ⟨hbase.2.1, hbase.2.2, fun X hXK hX ↦
    (hExt.2.2 X hXK hX).isHaarSolvingSetObj_leftNormalized_iso_mul⟩

/-- Repaired class-level conjugacy criterion characterizing `IsABCIGroupFor G K`. -/
theorem isABCIGroupFor_iff_conj_in_aut (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) :
    IsABCIGroupFor G K ↔
      ∀ X ∈ K, IsHaarObject G X →
        ∀ φ : Equiv.Perm (ZMod 2 × G), φ • X ∈ K →
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
            ∃ v ∈ objAutSubgroup X,
              (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
                haarLeftRegSubgroup G :=
  ⟨fun hG X hXK hX ↦ (isABCIObjectIn_iff_conj_in_aut hXK hX).mp (hG X hXK hX),
    fun hconj X hXK hX ↦ (isABCIObjectIn_iff_conj_in_aut hXK hX).mpr (hconj X hXK hX)⟩

/-- Unscoped (`K = Set.univ`) specialization of `isABCIGroupFor_iff_conj_in_aut`. -/
theorem isABCIGroupFor_univ_iff_conj_in_aut (G : Type*) [Group G] {Obj : Type*}
    [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] :
    IsABCIGroupFor G (Set.univ : Set Obj) ↔
      ∀ X : Obj, IsHaarObject G X →
        ∀ φ : Equiv.Perm (ZMod 2 × G),
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
            ∃ v ∈ objAutSubgroup X,
              (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
                haarLeftRegSubgroup G := by
  simpa using isABCIGroupFor_iff_conj_in_aut G (Set.univ : Set Obj)

/-- Repaired class-level quotient-transversal theorem. -/
theorem isABCIExtensionClass_of_normalizerQuotientTransversal {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj}
    {Sol T : Set (Equiv.Perm (ZMod 2 × G))}
    (hSol : IsHaarSolvingSetClass G K Sol) (hT : IsNormalizerLeftTransversal G Sol T) :
    IsABCIExtensionClass G K T := by
  rw [isHaarSolvingSetClass_iff_forall_obj] at hSol; rw [isABCIExtensionClass_iff_forall_obj]
  exact ⟨hT.2.1, fun t ht ↦ hSol.1 t (hT.1 ht), fun X hXK hX ↦
    isABCIExtensionObj_of_normalizerQuotientTransversal (hSol.2.2 X hXK hX) hT⟩

/-- Existence of a normalizer transversal ABCI-extension inside every class-level solving set. -/
theorem exists_normalizerTransversal_isABCIExtensionClass {G : Type*} [Group G]
    {Obj : Type*} [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] {K : Set Obj}
    {Sol : Set (Equiv.Perm (ZMod 2 × G))} (hSol : IsHaarSolvingSetClass G K Sol) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)),
      IsNormalizerLeftTransversal G Sol T ∧ IsABCIExtensionClass G K T :=
  let ⟨T, hT⟩ := exists_isNormalizerLeftTransversal G (hSol.2.2 (one_mem_haarIsoSet G))
  ⟨T, hT, isABCIExtensionClass_of_normalizerQuotientTransversal hSol hT⟩

end ClassLevel

/-! ### Group-Level Solving Sets and ABCI-Extensions -/

section GroupLevel

/-- A group-level solving set for `haarLeftRegSubgroup G` across all `Obj : Type u`. -/
def IsHaarSolvingSetGroup (G : Type u) [Group G] (S : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  ∀ (Obj : Type u) [MulAction (Equiv.Perm (ZMod 2 × G)) Obj],
    IsHaarSolvingSetClass G (Set.univ : Set Obj) S

/-- Definitional unfolding of `IsHaarSolvingSetGroup`. -/
lemma isHaarSolvingSetGroup_def (G : Type u) [Group G] (S : Set (Equiv.Perm (ZMod 2 × G))) :
    IsHaarSolvingSetGroup G S =
      ∀ (Obj : Type u) [MulAction (Equiv.Perm (ZMod 2 × G)) Obj],
        IsHaarSolvingSetClass G (Set.univ : Set Obj) S := rfl

/-- A group-level ABCI-extension `ABCI(G)` of a group `G`. -/
def IsABCIExtensionGroup (G : Type*) [Group G] (T : Set (Equiv.Perm (ZMod 2 × G))) : Prop :=
  1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
    ∀ φ : Equiv.Perm (ZMod 2 × G), ∃ t ∈ T,
      ∃ v ∈ haarLeftRegSubgroup G ⊔
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom,
        (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
          (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom

/-- Definitional unfolding of `IsABCIExtensionGroup`. -/
lemma isABCIExtensionGroup_def (G : Type*) [Group G] (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionGroup G T =
      (1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
        ∀ φ : Equiv.Perm (ZMod 2 × G), ∃ t ∈ T,
          ∃ v ∈ haarLeftRegSubgroup G ⊔
              (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom,
            (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
              (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom) := rfl

/-- Equivalence between `IsABCIExtensionGroup G T` and quantifying over all Haar objects across
`Type u` (witnessed on `⊥ : SimpleGraph (ZMod 2 × G)`). -/
theorem isABCIExtensionGroup_iff_forall_haarObject (G : Type u) [Group G]
    (T : Set (Equiv.Perm (ZMod 2 × G))) :
    IsABCIExtensionGroup G T ↔
      1 ∈ T ∧ (∀ t ∈ T, t (0, 1) ∈ haarPart G 0 → t (0, 1) = (0, 1)) ∧
        ∀ (Obj : Type u) [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (K : Set Obj) (X : Obj),
          X ∈ K → IsHaarObject G X →
          ∀ φ : Equiv.Perm (ZMod 2 × G),
            (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
              ∃ t ∈ T, ∃ v ∈ haarLeftRegSubgroup G ⊔
                  (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom,
                (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
                  (haarLeftRegSubgroup G).map (MulAut.conj t⁻¹).toMonoidHom := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h _ _ _ _ _ _ φ _ ↦ h φ, fun h φ ↦ ?_⟩
  have hbot_aut : objAutSubgroup (V := ZMod 2 × G) (⊥ : SimpleGraph (ZMod 2 × G)) = ⊤ := by
    ext σ; simp only [mem_objAutSubgroup_iff, perm_smul_simpleGraph, Subgroup.mem_top, iff_true]
    ext u v; simp
  exact h (SimpleGraph (ZMod 2 × G)) Set.univ ⊥ (Set.mem_univ _)
    (by rw [isHaarObject_def, hbot_aut]; exact le_top) φ (by rw [hbot_aut]; exact le_top)

/-- Normalized existence of group-level ABCI-extensions fixing `(0, 1)`. -/
theorem exists_isABCIExtensionGroup_fixing_zero_one (G : Type*) [Group G] :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)),
      IsABCIExtensionGroup G T ∧ ∀ t ∈ T, t (0, 1) = (0, 1) := by
  refine ⟨Set.range (normalizePermFixingZeroOne (G := G)),
    ⟨⟨1, normalizePermFixingZeroOne_one G⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨σ, rfl⟩ _; exact normalizePermFixingZeroOne_apply_zero_one σ
  · intro φ; refine ⟨normalizePermFixingZeroOne φ, ⟨φ, rfl⟩, 1, one_mem _, ?_⟩
    rw [mul_one, map_conj_normalizePermFixingZeroOne]
  · rintro _ ⟨σ, rfl⟩; exact normalizePermFixingZeroOne_apply_zero_one σ

/-- Existence of a group-level ABCI-extension for every group `G`. -/
theorem exists_isABCIExtensionGroup (G : Type*) [Group G] :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)), IsABCIExtensionGroup G T :=
  let ⟨T, hT, _⟩ := exists_isABCIExtensionGroup_fixing_zero_one G; ⟨T, hT⟩

private lemma objAutSubgroup_coe_subgroup (G : Type u) (H : Subgroup (Equiv.Perm (ZMod 2 × G))) :
    objAutSubgroup (V := ZMod 2 × G) (H : Set (Equiv.Perm (ZMod 2 × G))) = H := by
  ext σ; rw [mem_objAutSubgroup_iff]
  refine ⟨fun h ↦ ?_, fun hσ ↦ Set.ext fun y ↦ ?_⟩
  · have hmem : σ * 1 ∈ σ • (H : Set (Equiv.Perm (ZMod 2 × G))) :=
      Set.smul_mem_smul_set H.one_mem; rwa [h, mul_one] at hmem
  · rw [Set.mem_smul_set]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact H.mul_mem hσ hx,
      fun hy ↦ ⟨σ⁻¹ * y, H.mul_mem (H.inv_mem hσ) hy, mul_inv_cancel_left σ y⟩⟩

private lemma exists_inv_mul_mem_sup_of_solvingSetGroup {G : Type u} [Group G]
    {Sol : Set (Equiv.Perm (ZMod 2 × G))} (hSol : IsHaarSolvingSetGroup G Sol)
    (φ : Equiv.Perm (ZMod 2 × G)) :
    ∃ s ∈ Sol, φ⁻¹ * s ∈ haarLeftRegSubgroup G ⊔
      (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom := by
  let H : Subgroup (Equiv.Perm (ZMod 2 × G)) :=
    haarLeftRegSubgroup G ⊔ (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom
  let X₀ : Set (Equiv.Perm (ZMod 2 × G)) := (H : Set (Equiv.Perm (ZMod 2 × G)))
  have haut : objAutSubgroup (V := ZMod 2 × G) X₀ = H := objAutSubgroup_coe_subgroup G H
  obtain ⟨s, hs, hsX⟩ := (hSol (Set (Equiv.Perm (ZMod 2 × G)))).1
    X₀ (Set.mem_univ _) (by rw [isHaarObject_def, haut]; exact le_sup_left)
    (φ • X₀) (Set.mem_univ _)
    (isHaarObject_smul_of_map_conj_le (by rw [haut]; exact le_sup_right)) ⟨φ, rfl⟩
  have hv_aut : φ⁻¹ * s ∈ objAutSubgroup (V := ZMod 2 × G) X₀ := by
    rw [mem_objAutSubgroup_iff, mul_smul, hsX, inv_smul_smul]
  rw [haut] at hv_aut; exact ⟨s, hs, hv_aut⟩

/-- Forward implication from group-level solving sets to group-level ABCI-extensions. -/
theorem isABCIExtensionGroup_of_isHaarSolvingSetGroup_iso_mul {G : Type u} [Group G]
    {T : Set (Equiv.Perm (ZMod 2 × G))} (h1T : 1 ∈ T)
    (hSol : IsHaarSolvingSetGroup G (haarIsoSet G * T)) : IsABCIExtensionGroup G T := by
  refine ⟨h1T, fun t ht ↦
    (hSol (SimpleGraph (ZMod 2 × G))).2.1 t ⟨1, one_mem_haarIsoSet G, t, ht, one_mul t⟩,
    fun φ ↦ ?_⟩
  obtain ⟨_, ⟨α, hα, t, ht, rfl⟩, hv⟩ := exists_inv_mul_mem_sup_of_solvingSetGroup hSol φ
  refine ⟨t, ht, φ⁻¹ * (α * t), hv, ?_⟩
  rw [map_conj_inv_eq_iff_mul_inv_mem_normalizer]
  have hmul : φ * (φ⁻¹ * (α * t)) * t⁻¹ = α := by group
  rw [hmul]; exact haarIsoSet_subset_normalizer G hα

/-- Repaired group-level equivalence between `haarIsoSet G * T` being a group-level solving set
and `T` being an `IsABCIExtensionGroup G T`, under `1 ∈ T` and `∀ t ∈ T, t (0, 1) = (0, 1)`. -/
theorem isHaarSolvingSetGroup_iso_mul_iff_isABCIExtensionGroup (G : Type u) [Group G]
    {T : Set (Equiv.Perm (ZMod 2 × G))} (h1T : 1 ∈ T) (hTfix : ∀ t ∈ T, t (0, 1) = (0, 1)) :
    IsHaarSolvingSetGroup G (haarIsoSet G * T) ↔ IsABCIExtensionGroup G T := by
  refine ⟨isABCIExtensionGroup_of_isHaarSolvingSetGroup_iso_mul h1T, fun hExt Obj _ ↦ ?_⟩
  rw [isHaarSolvingSetClass_iso_mul_iff_isABCIExtensionClass Set.univ h1T hTfix]
  refine ⟨h1T, hExt.2.1, fun X _ hX φ _ hsub ↦ ?_⟩
  obtain ⟨t, ht, v, hv_sup, heq⟩ := hExt.2.2 φ; exact ⟨v, sup_le hX hsub hv_sup, t, ht, heq⟩

/-- Left-normalizing `haarIsoSet G * T` on `haarPart G 0` yields a group-level solving set. -/
theorem IsABCIExtensionGroup.isHaarSolvingSetGroup_leftNormalized_iso_mul {G : Type u} [Group G]
    {T : Set (Equiv.Perm (ZMod 2 × G))} (hExt : IsABCIExtensionGroup G T) :
    IsHaarSolvingSetGroup G
      {if (s (0, 1)).1 = 0 then (haarLeftTrans (s (0, 1)).2)⁻¹ * s else s |
        s ∈ haarIsoSet G * T} := fun _ _ ↦
  IsABCIExtensionClass.isHaarSolvingSetClass_leftNormalized_iso_mul
    ⟨hExt.1, hExt.2.1, fun _ _ hX φ _ hsub ↦
      let ⟨t, ht, v, hv, heq⟩ := hExt.2.2 φ; ⟨v, sup_le hX hsub hv, t, ht, heq⟩⟩

/-- Universal ABCI-object group property across all combinatorial object types `Obj : Type u`. -/
def IsABCIObjectGroup (G : Type u) [Group G] : Prop :=
  ∀ (Obj : Type u) [MulAction (Equiv.Perm (ZMod 2 × G)) Obj], IsABCIGroupFor G (Set.univ : Set Obj)

/-- Definitional unfolding of `IsABCIObjectGroup`. -/
lemma isABCIObjectGroup_def (G : Type u) [Group G] :
    IsABCIObjectGroup G =
      ∀ (Obj : Type u) [MulAction (Equiv.Perm (ZMod 2 × G)) Obj],
        IsABCIGroupFor G (Set.univ : Set Obj) := rfl

/-- Equivalence between `IsABCIObjectGroup G` and conjugacy inside `objAutSubgroup X` across
`Type u`. -/
theorem isABCIObjectGroup_iff_conj_in_aut (G : Type u) [Group G] :
    IsABCIObjectGroup G ↔
      ∀ (Obj : Type u) [MulAction (Equiv.Perm (ZMod 2 × G)) Obj] (X : Obj),
        IsHaarObject G X →
        ∀ φ : Equiv.Perm (ZMod 2 × G),
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤ objAutSubgroup X →
            ∃ v ∈ objAutSubgroup X,
              (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
                haarLeftRegSubgroup G :=
  ⟨fun hG Obj _ ↦ (isABCIGroupFor_univ_iff_conj_in_aut G).mp (hG Obj),
    fun hconj Obj _ ↦ (isABCIGroupFor_univ_iff_conj_in_aut G).mpr (hconj Obj)⟩

/-- Equivalence between `IsABCIObjectGroup G` and `IsABCIExtensionGroup G {1}`. -/
theorem isABCIObjectGroup_iff_isABCIExtensionGroup_singleton_one (G : Type u) [Group G] :
    IsABCIObjectGroup G ↔ IsABCIExtensionGroup G {1} := by
  have hmul1 : haarIsoSet G * ({1} : Set (Equiv.Perm (ZMod 2 × G))) = haarIsoSet G := by simp
  rw [← isHaarSolvingSetGroup_iso_mul_iff_isABCIExtensionGroup G (Set.mem_singleton 1) (by simp),
    hmul1]
  refine ⟨fun hG Obj _ ↦ ?_, fun hSol Obj _ X hXK hX ↦ ?_⟩
  · rw [isHaarSolvingSetClass_iff_forall_obj]
    exact ⟨fun _ hψ h0 ↦ haarIsoSet_apply_zero_one_mem_haarPart_zero hψ h0, Set.Subset.rfl,
      fun X hXK hX ↦ (isABCIObjectIn_iff_isHaarSolvingSetObj_haarIsoSet hXK hX).mp
        (hG Obj X hXK hX)⟩
  · rw [isABCIObjectIn_iff_isHaarSolvingSetObj_haarIsoSet hXK hX]
    exact ((isHaarSolvingSetClass_iff_forall_obj G (Set.univ : Set Obj) (haarIsoSet G)).mp
      (hSol Obj)).2.2 X hXK hX

/-- Intrinsic subgroup-join characterization of `IsABCIObjectGroup G`. -/
theorem isABCIObjectGroup_iff_conj_in_sup (G : Type u) [Group G] :
    IsABCIObjectGroup G ↔
      ∀ φ : Equiv.Perm (ZMod 2 × G),
        ∃ v ∈ haarLeftRegSubgroup G ⊔
            (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom,
          (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
            haarLeftRegSubgroup G := by
  rw [isABCIObjectGroup_iff_isABCIExtensionGroup_singleton_one, isABCIExtensionGroup_def]
  refine ⟨fun ⟨_, _, h⟩ φ ↦ ?_, fun h ↦
    ⟨Set.mem_singleton 1, by rintro _ rfl _; rfl, fun φ ↦ ?_⟩⟩
  · obtain ⟨t, ht, v, hv, heq⟩ := h φ; rw [Set.mem_singleton_iff] at ht; subst ht
    exact ⟨v, hv, heq.trans (map_conj_one _)⟩
  · obtain ⟨v, hv, heq⟩ := h φ
    exact ⟨1, Set.mem_singleton 1, v, hv, heq.trans (map_conj_one _).symm⟩

/-- Repaired Haar-graph group conjugacy criterion characterizing `IsABCIGraphGroup G`. -/
theorem isABCIGraphGroup_iff_conj_in_aut (G : Type*) [Group G] :
    IsABCIGraphGroup G ↔
      ∀ (S : Set G) (φ : Equiv.Perm (ZMod 2 × G)),
        permMapGraph φ (haarGraph G S) ∈ haarGraphClass G →
          (haarLeftRegSubgroup G).map (MulAut.conj φ⁻¹).toMonoidHom ≤
            objAutSubgroup (haarGraph G S) →
          ∃ v ∈ objAutSubgroup (haarGraph G S),
            (haarLeftRegSubgroup G).map (MulAut.conj (φ * v)⁻¹).toMonoidHom =
              haarLeftRegSubgroup G := by
  rw [isABCIGraphGroup_def]; simp_rw [isABCIGraph_iff_conj_in_aut]

/-- Repaired group-level quotient-transversal theorem. -/
theorem isABCIExtensionGroup_of_normalizerQuotientTransversal {G : Type u} [Group G]
    {Sol T : Set (Equiv.Perm (ZMod 2 × G))}
    (hSol : IsHaarSolvingSetGroup G Sol) (hT : IsNormalizerLeftTransversal G Sol T) :
    IsABCIExtensionGroup G T := by
  refine ⟨hT.2.1, fun t ht ↦ (hSol (SimpleGraph (ZMod 2 × G))).2.1 t (hT.1 ht), fun φ ↦ ?_⟩
  obtain ⟨s, hs, hv⟩ := exists_inv_mul_mem_sup_of_solvingSetGroup hSol φ
  obtain ⟨t, ⟨htT, ν, hν, hts⟩, _⟩ := hT.2.2 s hs; refine ⟨t, htT, φ⁻¹ * s, hv, ?_⟩
  rw [map_conj_inv_eq_iff_mul_inv_mem_normalizer, hts]
  have hmul : φ * (φ⁻¹ * s) * (ν * s)⁻¹ = ν⁻¹ := by group
  rw [hmul]; exact inv_mem hν

/-- Existence of a normalizer transversal ABCI-extension inside every group-level solving set. -/
theorem exists_normalizerTransversal_isABCIExtensionGroup {G : Type u} [Group G]
    {Sol : Set (Equiv.Perm (ZMod 2 × G))} (hSol : IsHaarSolvingSetGroup G Sol) :
    ∃ T : Set (Equiv.Perm (ZMod 2 × G)),
      IsNormalizerLeftTransversal G Sol T ∧ IsABCIExtensionGroup G T :=
  let ⟨T, hT⟩ := exists_isNormalizerLeftTransversal G
    ((hSol (SimpleGraph (ZMod 2 × G))).2.2 (one_mem_haarIsoSet G))
  ⟨T, hT, isABCIExtensionGroup_of_normalizerQuotientTransversal hSol hT⟩

end GroupLevel
end Papers.arxiv_2411_07652
