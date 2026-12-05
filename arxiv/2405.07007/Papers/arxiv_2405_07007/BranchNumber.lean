module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. R. Mishra, Yogesh Kumar, Susanta
   Samanta, Atul Gaur, "A New Algorithm for Computing Branch Number of Non-Singular Matrices
   over Finite Fields", arXiv:2405.07007, https://arxiv.org/abs/2405.07007, DOI:
   https://doi.org/10.1007/978-3-031-71073-5_9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07007.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import TauCeti.InformationTheory.Hamming

/-!
# Half-Weight Reduction, Scalar Equivalence Representatives, and Algorithm 1

Formalization of Section 3 (`sec:proposed_algorithm`) of Mishra–Kumar–Samanta–Gaur
(`arXiv:2405.07007`), including Theorem 1, Lemma 1, Theorem 2, Remark 3, Algorithm 1,
and Remark 4.

## Main definitions

- `Papers.arxiv_2405_07007.scalarRel` and `scalarClass`: projective scalar equivalence `a ~ b`
  (`∃ c ≠ 0, a = c • b`) and equivalence class `\bar{a}`.
- `Papers.arxiv_2405_07007.weightSet` (`U_k`) and `repSet` (`S_k`), plus `repSetWith` for
  Remark 3 and finite versions `weightFinset`, `repFinset`.
- `Papers.arxiv_2405_07007.algStep`, `getBranchNumberLoop`, `getBranchNumberWith`,
  `getBranchNumber`: Algorithm 1 (`Algorithm1`) with the early-stopping class-filtering update
  (`reduce_classes_1`, `reduce_classes_2`).

## Main results

- `diffBranchNumber_eq_sInf_half_weight`: Theorem 1 (`Thm_The_Branch_Number_nonsingular_matrix`).
- `repSet_class_inj` and `weightSet_eq_biUnion_repSet`: Lemma 1 (`lem_representative_elements`).
- `card_repFinset`: `|S_k| = n.choose k * (q - 1) ^ (k - 1)` for `1 ≤ k`.
- `diffBranchNumber_eq_sInf_repSet`: Theorem 2 (`thm_branch_no`), plus linear-branch-number and
  arbitrary-leading-scalar counterparts.
- `filtering_step_sound`: Remark 4 (`Remark_Filtering_classes`).
- `getBranchNumber_eq_diffBranchNumber` and `getBranchNumber_transpose_eq_linBranchNumber`:
  full correctness of Algorithm 1 for differential and linear branch numbers.
-/

public section

namespace Papers.arxiv_2405_07007

open Matrix

section TheoremOne

variable {F : Type*} [Field F] [DecidableEq F]

private lemma hammingNorm_single_one {n : ℕ} (i₀ : Fin n) :
    hammingNorm (Pi.single i₀ (1 : F) : Fin n → F) = 1 := by
  have hfilt :
      Finset.univ.filter (fun i : Fin n ↦ (Pi.single i₀ (1 : F) : Fin n → F) i ≠ 0) = {i₀} := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi]
  simpa [hammingNorm] using congr_arg Finset.card hfilt

/-- Theorem 1 (`Thm_The_Branch_Number_nonsingular_matrix`): the differential branch number of an
invertible matrix `M ∈ M_n(F)` (`n ≥ 1`) equals the minimum of `min (h(M, x)) (h(M⁻¹, x))` over
all vectors `x ∈ F^n` with `1 ≤ w_h(x) ≤ ⌊(n + 1) / 2⌋`. -/
theorem diffBranchNumber_eq_sInf_half_weight {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : IsUnit M) :
    diffBranchNumber M =
      sInf { d : ℕ | ∃ x : Fin n → F,
        1 ≤ hammingNorm x ∧ hammingNorm x ≤ (n + 1) / 2 ∧
        min (weightSum M x) (weightSum M⁻¹ x) = d } := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set S : Set ℕ :=
    { d : ℕ | ∃ x : Fin n → F,
      1 ≤ hammingNorm x ∧ hammingNorm x ≤ (n + 1) / 2 ∧
      min (weightSum M x) (weightSum M⁻¹ x) = d }
  have hS_ne : S.Nonempty := by
    let e : Fin n → F := Pi.single ⟨0, hn⟩ 1
    have hwe : hammingNorm e = 1 := hammingNorm_single_one ⟨0, hn⟩
    refine ⟨min (weightSum M e) (weightSum M⁻¹ e), e, ?_, ?_, rfl⟩
    · omega
    · omega
  apply le_antisymm
  · apply le_csInf hS_ne
    rintro d ⟨x, hx1, _, rfl⟩
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hx1
      omega
    have h1 : diffBranchNumber M ≤ weightSum M x := diffBranchNumber_le hx0
    have h2 : diffBranchNumber M ≤ weightSum M⁻¹ x := by
      rw [← diffBranchNumber_inv hM]
      exact diffBranchNumber_le hx0
    exact le_min h1 h2
  · obtain ⟨x, hx0, hxe⟩ := exists_weightSum_eq_diffBranchNumber M
    have hx1 : 1 ≤ hammingNorm x :=
      Nat.one_le_iff_ne_zero.mpr (mt hammingNorm_eq_zero.mp hx0)
    have hbound : hammingNorm x + hammingNorm (M *ᵥ x) ≤ n + 1 := by
      rw [← weightSum_eq, hxe]
      simpa using diffBranchNumber_le_card_add_one M
    by_cases hle : hammingNorm x ≤ (n + 1) / 2
    · have hmem : min (weightSum M x) (weightSum M⁻¹ x) ∈ S := ⟨x, hx1, hle, rfl⟩
      calc sInf S ≤ min (weightSum M x) (weightSum M⁻¹ x) := Nat.sInf_le hmem
        _ ≤ weightSum M x := min_le_left _ _
        _ = diffBranchNumber M := hxe
    · have hMx_le : hammingNorm (M *ᵥ x) ≤ (n + 1) / 2 := by omega
      have hMx0 : M *ᵥ x ≠ 0 := fun h0 ↦ hx0 (eq_zero_of_mulVec_eq_zero_of_isUnit hM h0)
      have hMx1 : 1 ≤ hammingNorm (M *ᵥ x) :=
        Nat.one_le_iff_ne_zero.mpr (mt hammingNorm_eq_zero.mp hMx0)
      have hmem : min (weightSum M (M *ᵥ x)) (weightSum M⁻¹ (M *ᵥ x)) ∈ S :=
        ⟨M *ᵥ x, hMx1, hMx_le, rfl⟩
      calc sInf S ≤ min (weightSum M (M *ᵥ x)) (weightSum M⁻¹ (M *ᵥ x)) := Nat.sInf_le hmem
        _ ≤ weightSum M⁻¹ (M *ᵥ x) := min_le_right _ _
        _ = weightSum M x := weightSum_inv_mulVec hM x
        _ = diffBranchNumber M := hxe

/-- Linear branch number counterpart of Theorem 1 (`Thm_The_Branch_Number_nonsingular_matrix`,
Remark 6). -/
theorem linBranchNumber_eq_sInf_half_weight {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : IsUnit M) :
    linBranchNumber M =
      sInf { d : ℕ | ∃ x : Fin n → F,
        1 ≤ hammingNorm x ∧ hammingNorm x ≤ (n + 1) / 2 ∧
        min (weightSum Mᵀ x) (weightSum Mᵀ⁻¹ x) = d } := by
  have hMT : IsUnit Mᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
    exact Matrix.isUnit_det_transpose M hM
  rw [linBranchNumber_eq_diffBranchNumber_transpose]
  exact diffBranchNumber_eq_sInf_half_weight hn hMT

end TheoremOne

section EquivalenceClasses

variable {n : ℕ} {F : Type*} [Field F]

/-- Projective scalar equivalence relation `a ~ b` on `F^n`: `a = c • b` for some nonzero
`c ∈ F`. -/
def scalarRel (a b : Fin n → F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ a = c • b

/-- `scalarRel` is an equivalence relation on `F^n`. -/
theorem equivalence_scalarRel : Equivalence (scalarRel (n := n) (F := F)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact ⟨1, one_ne_zero, (one_smul F a).symm⟩
  · rintro a b ⟨c, hc, rfl⟩
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  · rintro a b d ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [mul_smul]⟩

/-- The scalar equivalence class `\bar{a} = { b | b ~ a }` of a vector `a ∈ F^n`. -/
def scalarClass (a : Fin n → F) : Set (Fin n → F) :=
  { b : Fin n → F | scalarRel b a }

/-- Membership in `scalarClass a` is equivalent to `scalarRel b a`. -/
theorem mem_scalarClass_iff {a b : Fin n → F} : b ∈ scalarClass a ↔ scalarRel b a :=
  Iff.rfl

/-- Every vector belongs to its own scalar equivalence class. -/
theorem mem_scalarClass_self (a : Fin n → F) : a ∈ scalarClass a :=
  equivalence_scalarRel.refl a

/-- Two scalar equivalence classes are equal if and only if their generators are scalar-equivalent.
-/
theorem scalarClass_eq_iff {a b : Fin n → F} :
    scalarClass a = scalarClass b ↔ scalarRel a b := by
  constructor
  · intro h
    have ha : a ∈ scalarClass b := h ▸ mem_scalarClass_self a
    exact ha
  · intro hab
    ext x
    constructor
    · intro hxa
      exact equivalence_scalarRel.trans hxa hab
    · intro hxb
      exact equivalence_scalarRel.trans hxb (equivalence_scalarRel.symm hab)

private lemma first_nonzero_unique {a : F} (ha : a ≠ 0) {x y : Fin n → F}
    {ix iy : Fin n} (hx : x ix = a) (hxlt : ∀ j < ix, x j = 0)
    (hy : y iy = a) (hylt : ∀ j < iy, y j = 0) {c : F} (hc : c ≠ 0) (hxy : x = c • y) :
    ix = iy ∧ c = 1 := by
  have hle₁ : ix ≤ iy := by
    by_contra hlt
    push Not at hlt
    have hx0 : x iy = 0 := hxlt iy hlt
    have hy0 : c * y iy = 0 := by
      have := congr_fun hxy iy
      simpa [hx0] using this.symm
    have : y iy = 0 := (mul_eq_zero.mp hy0).resolve_left hc
    exact ha (hy.symm.trans this)
  have hle₂ : iy ≤ ix := by
    by_contra hlt
    push Not at hlt
    have hy0 : y ix = 0 := hylt ix hlt
    have hx0 : x ix = 0 := by
      have := congr_fun hxy ix
      simpa [hy0] using this
    exact ha (hx.symm.trans hx0)
  have heq : ix = iy := le_antisymm hle₁ hle₂
  subst heq
  have h1 : a = c * a := by
    have := congr_fun hxy ix
    simpa [hx, hy] using this
  have hc1 : c = 1 := by
    have : (1 : F) * a = c * a := by simpa using h1
    exact (mul_right_cancel₀ ha this).symm
  exact ⟨rfl, hc1⟩

end EquivalenceClasses

section RepresentativeDefs

/-- The set `U_k = { x ∈ F^n | w_h(x) = k }` of all vectors of Hamming weight `k`. -/
def weightSet (n : ℕ) (F : Type*) [Zero F] [DecidableEq F] (k : ℕ) : Set (Fin n → F) :=
  { x : Fin n → F | hammingNorm x = k }

/-- The set of representatives of weight `k` whose first nonzero coordinate equals a fixed nonzero
scalar `a` (Remark 3). -/
def repSetWith (n : ℕ) {F : Type*} [Zero F] [DecidableEq F] (a : F) (k : ℕ) : Set (Fin n → F) :=
  { x : Fin n → F | hammingNorm x = k ∧ ∃ i : Fin n, x i = a ∧ ∀ j : Fin n, j < i → x j = 0 }

/-- The canonical set of representatives `S_k` of weight `k` whose first nonzero coordinate is `1`.
-/
def repSet (n : ℕ) (F : Type*) [Zero F] [One F] [DecidableEq F] (k : ℕ) : Set (Fin n → F) :=
  repSetWith n (1 : F) k

/-- Finite set `U_k` of all vectors of Hamming weight `k` over a finite field. -/
def weightFinset (n : ℕ) (F : Type*) [Fintype F] [Zero F] [DecidableEq F] (k : ℕ) :
    Finset (Fin n → F) :=
  Finset.univ.filter (fun x ↦ hammingNorm x = k)

/-- Finite set `S_k` of canonical representatives of Hamming weight `k` over a finite field. -/
def repFinset (n : ℕ) (F : Type*) [Fintype F] [Zero F] [One F] [DecidableEq F] (k : ℕ) :
    Finset (Fin n → F) :=
  Finset.univ.filter (fun x ↦
    hammingNorm x = k ∧ ∃ i : Fin n, x i = 1 ∧ ∀ j : Fin n, j < i → x j = 0)

end RepresentativeDefs

section RepresentativeLemmas

variable {n : ℕ} {F : Type*} [Field F] [DecidableEq F]

/-- Membership characterization for `repSet n F k`. -/
theorem mem_repSet_iff {k : ℕ} {x : Fin n → F} :
    x ∈ repSet n F k ↔
      hammingNorm x = k ∧ ∃ i : Fin n, x i = 1 ∧ ∀ j : Fin n, j < i → x j = 0 := by
  rfl

/-- Generalized Lemma 1(i) (Remark 3): distinct elements of `repSetWith n a k` (for `a ≠ 0`) lie
in distinct scalar equivalence classes. -/
theorem repSetWith_class_inj {a : F} (ha : a ≠ 0) {k : ℕ} {x y : Fin n → F}
    (hx : x ∈ repSetWith n a k) (hy : y ∈ repSetWith n a k)
    (hcls : scalarClass x = scalarClass y) : x = y := by
  obtain ⟨_, ix, hxi, hxlt⟩ := hx
  obtain ⟨_, iy, hyi, hylt⟩ := hy
  obtain ⟨c, hc, hxy⟩ := scalarClass_eq_iff.mp hcls
  have ⟨_, hc1⟩ := first_nonzero_unique ha hxi hxlt hyi hylt hc hxy
  rw [hxy, hc1, one_smul]

/-- Lemma 1(i) (`lem_representative_elements`): distinct elements of `S_k` belong to distinct
scalar equivalence classes. -/
theorem repSet_class_inj {k : ℕ} {x y : Fin n → F}
    (hx : x ∈ repSet n F k) (hy : y ∈ repSet n F k)
    (hcls : scalarClass x = scalarClass y) : x = y :=
  repSetWith_class_inj one_ne_zero hx hy hcls

/-- Generalized Lemma 1(ii) (Remark 3): for `k ≥ 1` and `a ≠ 0`, `U_k` is the union of the scalar
equivalence classes of elements in `repSetWith n a k`. -/
theorem weightSet_eq_biUnion_repSetWith {a : F} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    weightSet n F k = ⋃ x ∈ repSetWith n a k, scalarClass x := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hz
    have hzk : hammingNorm z = k := hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hzk
      omega
    let supp : Finset (Fin n) := Finset.univ.filter (fun i ↦ z i ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hz0
      ext i
      by_contra hzi
      have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    let i₀ : Fin n := supp.min' hsupp_ne
    have hi₀_mem : i₀ ∈ supp := Finset.min'_mem supp hsupp_ne
    have hzi₀ : z i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    let c : F := a * (z i₀)⁻¹
    have hc : c ≠ 0 := mul_ne_zero ha (inv_ne_zero hzi₀)
    let y : Fin n → F := c • z
    have hwy : hammingNorm y = k := by
      have hreg : ∀ _ : Fin n, IsSMulRegular F c := fun _ _ _ h ↦ mul_left_cancel₀ hc h
      rw [hammingNorm_smul hreg, hzk]
    have hy_mem : y ∈ repSetWith n a k := by
      refine ⟨hwy, i₀, ?_, ?_⟩
      · simp [y, c, mul_assoc, inv_mul_cancel₀ hzi₀]
      · intro j hj
        have hnot : j ∉ supp := fun hjm ↦ not_le_of_gt hj (Finset.min'_le supp j hjm)
        have hzj : z j = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [y, hzj]
    refine ⟨y, hy_mem, ?_⟩
    exact ⟨c⁻¹, inv_ne_zero hc, by simp [y, smul_smul, inv_mul_cancel₀ hc]⟩
  · rintro ⟨x, hx, c, hc, rfl⟩
    have hreg : ∀ _ : Fin n, IsSMulRegular F c := fun _ _ _ h ↦ mul_left_cancel₀ hc h
    change hammingNorm (c • x) = k
    rw [hammingNorm_smul hreg]
    exact hx.1

/-- Lemma 1(ii) (`lem_representative_elements`): for `k ≥ 1`, `U_k = ⋃_{x ∈ S_k} \bar{x}`. -/
theorem weightSet_eq_biUnion_repSet {k : ℕ} (hk : 1 ≤ k) :
    weightSet n F k = ⋃ x ∈ repSet n F k, scalarClass x :=
  weightSet_eq_biUnion_repSetWith one_ne_zero hk

/-- Every vector in `repSet n F k` has Hamming weight `k` and is nonzero when `1 ≤ k`. -/
theorem ne_zero_of_mem_repSet {k : ℕ} (hk : 1 ≤ k) {x : Fin n → F} (hx : x ∈ repSet n F k) :
    x ≠ 0 := by
  intro h0
  have hwk : hammingNorm x = k := hx.1
  rw [h0, hammingNorm_zero] at hwk
  omega

/-- Membership in `weightFinset` matches `weightSet`. -/
theorem mem_weightFinset_iff [Fintype F] {k : ℕ} {x : Fin n → F} :
    x ∈ weightFinset n F k ↔ x ∈ weightSet n F k := by
  simp [weightFinset, weightSet]

/-- Membership in `repFinset` matches `repSet`. -/
theorem mem_repFinset_iff [Fintype F] {k : ℕ} {x : Fin n → F} :
    x ∈ repFinset n F k ↔ x ∈ repSet n F k := by
  simp [repFinset, repSet, repSetWith]

private lemma card_fiber_support [Fintype F] (n : ℕ) (s : Finset (Fin n)) :
    (Finset.univ.filter (fun x : Fin n → F ↦ Finset.univ.filter (fun i ↦ x i ≠ 0) = s)).card =
      (Fintype.card F - 1) ^ s.card := by
  let fiber : Finset (Fin n → F) :=
    Finset.univ.filter (fun x : Fin n → F ↦ Finset.univ.filter (fun i ↦ x i ≠ 0) = s)
  let toFun : { x // x ∈ fiber } → (s → { c : F // c ≠ 0 }) := fun x i ↦
    ⟨x.1 i.1, by
      have hs : Finset.univ.filter (fun j ↦ x.1 j ≠ 0) = s := (Finset.mem_filter.mp x.2).2
      have hi : i.1 ∈ Finset.univ.filter (fun j ↦ x.1 j ≠ 0) := by rw [hs]; exact i.2
      exact (Finset.mem_filter.mp hi).2⟩
  let invFun : (s → { c : F // c ≠ 0 }) → { x // x ∈ fiber } := fun f ↦
    ⟨fun i ↦ if h : i ∈ s then (f ⟨i, h⟩).1 else 0, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext i
      by_cases h : i ∈ s
      · simp [h, (f ⟨i, h⟩).2]
      · simp [h]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨x, hx⟩
    have hs : Finset.univ.filter (fun j ↦ x j ≠ 0) = s := (Finset.mem_filter.mp hx).2
    apply Subtype.ext
    ext i
    by_cases h : i ∈ s
    · simp [toFun, invFun, h]
    · simp only [toFun, invFun, h, dite_false]
      by_contra hne
      have : i ∈ s := by
        rw [← hs]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
      exact h this
  have hright : Function.RightInverse invFun toFun := by
    intro f
    ext ⟨i, hi⟩
    simp [toFun, invFun, hi]
  have hcard : Fintype.card { x // x ∈ fiber } = Fintype.card (s → { c : F // c ≠ 0 }) :=
    Fintype.card_congr ⟨toFun, invFun, hleft, hright⟩
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard
  exact hcard

/-- Cardinality of `U_k`: `|U_k| = n.choose k * (q - 1) ^ k`. -/
theorem card_weightFinset [Fintype F] (n k : ℕ) :
    (weightFinset n F k).card = n.choose k * (Fintype.card F - 1) ^ k := by
  let supp : (Fin n → F) → Finset (Fin n) := fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hmaps : ∀ x ∈ weightFinset n F k,
      supp x ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro x hx
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hwk : hammingNorm x = k := (Finset.mem_filter.mp hx).2
    simpa [hammingNorm, supp] using hwk
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsum :
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (Finset.filter (fun x ↦ supp x = s) (weightFinset n F k)).card =
      ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (Fintype.card F - 1) ^ k := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hfilt :
        Finset.filter (fun x ↦ supp x = s) (weightFinset n F k) =
          Finset.univ.filter (fun x : Fin n → F ↦ supp x = s) := by
      ext x
      simp only [weightFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hxs
        refine ⟨?_, hxs⟩
        simpa [hammingNorm, supp, hxs] using hscard
    rw [hfilt, card_fiber_support, hscard]
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Cardinality of `S_k` (Section 4, Equation `complexity_eqn`, and Examples 1–2):
for `1 ≤ k`, `|S_k| = n.choose k * (q - 1) ^ (k - 1)`. -/
theorem card_repFinset [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    (repFinset n F k).card = n.choose k * (Fintype.card F - 1) ^ (k - 1) := by
  let φ : { x : Fin n → F // x ∈ repFinset n F k } × { c : F // c ≠ 0 } →
      { y : Fin n → F // y ∈ weightFinset n F k } := fun ⟨x, c⟩ ↦
    ⟨c.1 • x.1, by
      rw [mem_weightFinset_iff]
      have hx : x.1 ∈ repSet n F k := mem_repFinset_iff.mp x.2
      have hreg : ∀ _ : Fin n, IsSMulRegular F c.1 := fun _ _ _ h ↦ mul_left_cancel₀ c.2 h
      change hammingNorm (c.1 • x.1) = k
      rw [hammingNorm_smul hreg]
      exact hx.1⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨x₁, hx₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨c₂, hc₂⟩⟩ h
      have heq : c₁ • x₁ = c₂ • x₂ := congr_arg Subtype.val h
      have hrel : scalarRel x₁ x₂ :=
        ⟨c₁⁻¹ * c₂, mul_ne_zero (inv_ne_zero hc₁) hc₂, by
          rw [mul_smul, ← heq, smul_smul, inv_mul_cancel₀ hc₁, one_smul]⟩
      have hx_eq : x₁ = x₂ :=
        repSet_class_inj (mem_repFinset_iff.mp hx₁) (mem_repFinset_iff.mp hx₂)
          (scalarClass_eq_iff.mpr hrel)
      subst hx_eq
      have hx0 : x₁ ≠ 0 := ne_zero_of_mem_repSet hk (mem_repFinset_iff.mp hx₁)
      have hc_eq : c₁ = c₂ := by
        obtain ⟨i, hi⟩ : ∃ i, x₁ i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hx0 (funext hall)
        have hci : c₁ * x₁ i = c₂ * x₁ i := congr_fun heq i
        exact mul_right_cancel₀ hi hci
      subst hc_eq
      rfl
    · rintro ⟨y, hy⟩
      have hyU : y ∈ weightSet n F k := mem_weightFinset_iff.mp hy
      rw [weightSet_eq_biUnion_repSet hk] at hyU
      simp only [Set.mem_iUnion, exists_prop] at hyU
      obtain ⟨x, hx, c, hc, rfl⟩ := hyU
      exact ⟨⟨⟨x, mem_repFinset_iff.mpr hx⟩, ⟨c, hc⟩⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_weightFinset] at hcard
  have hq : 1 ≤ Fintype.card F - 1 := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hpow : (Fintype.card F - 1) ^ k = (Fintype.card F - 1) ^ (k - 1) * (Fintype.card F - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow, ← mul_assoc] at hcard
  exact Nat.eq_of_mul_eq_mul_right hq hcard

end RepresentativeLemmas

section TheoremTwo

variable {F : Type*} [Field F] [DecidableEq F]

/-- Generalized Theorem 2 (Remark 3): the differential branch number of an invertible matrix
`M ∈ M_n(F)` (`n ≥ 1`) equals the minimum of `min (h(M, x)) (h(M⁻¹, x))` over representatives
`x ∈ repSetWith n a k` (`1 ≤ k ≤ ⌊(n + 1) / 2⌋`) for any fixed nonzero scalar `a ∈ F`. -/
theorem diffBranchNumber_eq_sInf_repSetWith {n : ℕ} (hn : 1 ≤ n) {a : F} (ha : a ≠ 0)
    {M : Matrix (Fin n) (Fin n) F} (hM : IsUnit M) :
    diffBranchNumber M =
      sInf { d : ℕ | ∃ k, 1 ≤ k ∧ k ≤ (n + 1) / 2 ∧
        ∃ x ∈ repSetWith n a k, min (weightSum M x) (weightSum M⁻¹ x) = d } := by
  rw [diffBranchNumber_eq_sInf_half_weight hn hM]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx1, hxle, rfl⟩
    set k := hammingNorm x
    have hxU : x ∈ weightSet n F k := rfl
    rw [weightSet_eq_biUnion_repSetWith ha hx1] at hxU
    simp only [Set.mem_iUnion, exists_prop] at hxU
    obtain ⟨y, hy, c, hc, rfl⟩ := hxU
    refine ⟨k, hx1, hxle, y, hy, ?_⟩
    rw [weightSum_smul M hc, weightSum_smul M⁻¹ hc]
  · rintro ⟨k, hk1, hkle, x, hx, rfl⟩
    exact ⟨x, hx.1 ▸ hk1, hx.1 ▸ hkle, rfl⟩

/-- Theorem 2 (`thm_branch_no`): the differential branch number of an invertible matrix
`M ∈ M_n(F)` (`n ≥ 1`) equals the minimum of `min (h(M, x)) (h(M⁻¹, x))` over canonical
representatives `x ∈ S_k` for `k = 1, …, ⌊(n + 1) / 2⌋`. -/
theorem diffBranchNumber_eq_sInf_repSet {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : IsUnit M) :
    diffBranchNumber M =
      sInf { d : ℕ | ∃ k, 1 ≤ k ∧ k ≤ (n + 1) / 2 ∧
        ∃ x ∈ repSet n F k, min (weightSum M x) (weightSum M⁻¹ x) = d } :=
  diffBranchNumber_eq_sInf_repSetWith hn one_ne_zero hM

/-- Linear branch number counterpart of Theorem 2 (`thm_branch_no`, Remark 6). -/
theorem linBranchNumber_eq_sInf_repSet {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) F}
    (hM : IsUnit M) :
    linBranchNumber M =
      sInf { d : ℕ | ∃ k, 1 ≤ k ∧ k ≤ (n + 1) / 2 ∧
        ∃ x ∈ repSet n F k, min (weightSum Mᵀ x) (weightSum Mᵀ⁻¹ x) = d } := by
  have hMT : IsUnit Mᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
    exact Matrix.isUnit_det_transpose M hM
  rw [linBranchNumber_eq_diffBranchNumber_transpose]
  exact diffBranchNumber_eq_sInf_repSet hn hMT

end TheoremTwo

section AlgorithmOne

variable {F : Type*} [Field F] [DecidableEq F]

/-- Remark 4 (`Remark_Filtering_classes`): if `M` is invertible and `z ∈ S_k` with `k ≥ b`, then
`min (h(M, z)) (h(M⁻¹, z)) ≥ b + 1 > b`, so once an upper bound `b` on the branch number is known,
all classes `S_k` with `k ≥ b` may be skipped without altering the minimum. -/
theorem filtering_step_sound {n b k : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsUnit M)
    (hk1 : 1 ≤ k) (hkb : b ≤ k) {z : Fin n → F} (hz : z ∈ repSet n F k) :
    b + 1 ≤ min (weightSum M z) (weightSum M⁻¹ z) := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_repSet hk1 hz
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMz0 : M *ᵥ z ≠ 0 := fun h0 ↦ hz0 (eq_zero_of_mulVec_eq_zero_of_isUnit hM h0)
  have hMzi0 : M⁻¹ *ᵥ z ≠ 0 := by
    intro h0
    apply hz0
    have := congr_arg (M *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  have hw1 : 1 ≤ hammingNorm (M *ᵥ z) :=
    Nat.one_le_iff_ne_zero.mpr (mt hammingNorm_eq_zero.mp hMz0)
  have hw2 : 1 ≤ hammingNorm (M⁻¹ *ᵥ z) :=
    Nat.one_le_iff_ne_zero.mpr (mt hammingNorm_eq_zero.mp hMzi0)
  have hwk : hammingNorm z = k := hz.1
  rw [weightSum_eq, weightSum_eq]
  omega

/-- Single inner-loop step of Algorithm 1 (`Algorithm1`, lines 366–375) processing a representative
`z ∈ S_k` from current `(B, r)` state, given `M` and its precomputed inverse `Minv`. -/
def algStep {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F) (k : ℕ) (state : ℕ × ℕ)
    (z : Fin n → F) : ℕ × ℕ :=
  let w := hammingNorm (M *ᵥ z)
  let w' := hammingNorm (Minv *ᵥ z)
  let wmin := if w > w' then w' else w
  let b := if wmin + k < state.1 then wmin + k else state.1
  let r := if b ≤ state.2 then b - 1 else state.2
  (b, r)

/-- Closed-form min characterization of one inner-loop step `algStep`. -/
theorem algStep_eq {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F) (k : ℕ) (b r : ℕ)
    (z : Fin n → F) :
    algStep M Minv k (b, r) z =
      (min b (min (hammingNorm (M *ᵥ z)) (hammingNorm (Minv *ᵥ z)) + k),
       min r (min b (min (hammingNorm (M *ᵥ z)) (hammingNorm (Minv *ᵥ z)) + k) - 1)) := by
  unfold algStep
  ext <;> dsimp <;> split_ifs <;> omega

/-- `algStep` is left-commutative, so processing a weight class `S_k` is independent of the order
in which representatives `z ∈ S_k` are chosen. -/
theorem algStep_left_comm {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F) (k : ℕ) (state : ℕ × ℕ)
    (z₁ z₂ : Fin n → F) :
    algStep M Minv k (algStep M Minv k state z₁) z₂ =
      algStep M Minv k (algStep M Minv k state z₂) z₁ := by
  rcases state with ⟨b, r⟩
  simp only [algStep_eq]
  ext <;> dsimp <;> omega

/-- Outer `for k := 1 to r` loop of Algorithm 1 (`Algorithm1`), given `M`, its inverse `Minv`, and
an enumeration `enum k` of each representative set `S_k`, terminating early once `k > r`. -/
def getBranchNumberLoop {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F)
    (enum : ℕ → List (Fin n → F)) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | _, 0, state => state
  | k, fuel + 1, state =>
      if k ≤ state.2 then
        let state' := (enum k).foldl (algStep M Minv k) state
        getBranchNumberLoop M Minv enum (k + 1) fuel state'
      else
        state

/-- Zero-fuel equation for `getBranchNumberLoop`. -/
@[simp]
theorem getBranchNumberLoop_zero {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F)
    (enum : ℕ → List (Fin n → F)) (k : ℕ) (state : ℕ × ℕ) :
    getBranchNumberLoop M Minv enum k 0 state = state := by
  rfl

/-- Successor-fuel equation for `getBranchNumberLoop`. -/
theorem getBranchNumberLoop_succ {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F)
    (enum : ℕ → List (Fin n → F)) (k fuel : ℕ) (state : ℕ × ℕ) :
    getBranchNumberLoop M Minv enum k (fuel + 1) state =
      if k ≤ state.2 then
        getBranchNumberLoop M Minv enum (k + 1) fuel ((enum k).foldl (algStep M Minv k) state)
      else
        state := by
  rfl

/-- Computable Algorithm 1 (`Algorithm1`) given `M`, its precomputed inverse `Minv`, and an
enumeration `enum` of the representative sets `S_k`. -/
def getBranchNumberWith {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F)
    (enum : ℕ → List (Fin n → F)) : ℕ :=
  (getBranchNumberLoop M Minv enum 1 ((n + 1) / 2) (n + 1, (n + 1) / 2)).1

/-- Loop characterization of `getBranchNumberWith`. -/
theorem getBranchNumberWith_eq {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) F)
    (enum : ℕ → List (Fin n → F)) :
    getBranchNumberWith M Minv enum =
      (getBranchNumberLoop M Minv enum 1 ((n + 1) / 2) (n + 1, (n + 1) / 2)).1 := by
  rfl

/-- Algorithm 1 (`Algorithm1`) over a finite field, instantiating `Minv = M⁻¹` and the
representative classes via `(repFinset n F k).toList`. -/
noncomputable def getBranchNumber [Fintype F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : ℕ :=
  getBranchNumberWith M M⁻¹ (fun k ↦ (repFinset n F k).toList)

/-- Expansion of `getBranchNumber` in terms of `getBranchNumberWith`. -/
theorem getBranchNumber_eq_getBranchNumberWith [Fintype F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    getBranchNumber M = getBranchNumberWith M M⁻¹ (fun k ↦ (repFinset n F k).toList) := by
  rfl

private lemma foldl_algStep_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (k : ℕ)
    (hM : IsUnit M) (hk1 : 1 ≤ k) (zs : List (Fin n → F))
    (hzs : ∀ z ∈ zs, z ∈ repSet n F k) (b r : ℕ)
    (hdb : diffBranchNumber M ≤ b)
    (hr : r = min ((n + 1) / 2) (b - 1)) :
    let res := zs.foldl (algStep M M⁻¹ k) (b, r)
    diffBranchNumber M ≤ res.1 ∧
    res.1 ≤ b ∧
    res.2 = min ((n + 1) / 2) (res.1 - 1) ∧
    (∀ z ∈ zs, res.1 ≤ min (weightSum M z) (weightSum M⁻¹ z)) := by
  induction zs generalizing b r with
  | nil =>
    exact ⟨hdb, le_rfl, hr, by simp⟩
  | cons z tl ih =>
    have hz : z ∈ repSet n F k := hzs z List.mem_cons_self
    have htl : ∀ w ∈ tl, w ∈ repSet n F k := fun w hw ↦ hzs w (List.mem_cons_of_mem z hw)
    have hwk : hammingNorm z = k := hz.1
    have hz0 : z ≠ 0 := ne_zero_of_mem_repSet hk1 hz
    have hval_eq :
        min (hammingNorm (M *ᵥ z)) (hammingNorm (M⁻¹ *ᵥ z)) + k =
          min (weightSum M z) (weightSum M⁻¹ z) := by
      rw [weightSum_eq, weightSum_eq]
      omega
    have hdb_z : diffBranchNumber M ≤ min (weightSum M z) (weightSum M⁻¹ z) := by
      refine le_min (diffBranchNumber_le hz0) ?_
      rw [← diffBranchNumber_inv hM]
      exact diffBranchNumber_le hz0
    set b' := min b (min (hammingNorm (M *ᵥ z)) (hammingNorm (M⁻¹ *ᵥ z)) + k)
    set r' := min r (b' - 1)
    have hstep : algStep M M⁻¹ k (b, r) z = (b', r') := algStep_eq M M⁻¹ k b r z
    have hdb' : diffBranchNumber M ≤ b' := by
      dsimp [b']
      rw [hval_eq]
      exact le_min hdb hdb_z
    have hr' : r' = min ((n + 1) / 2) (b' - 1) := by
      have hb'le : b' ≤ b := min_le_left _ _
      dsimp [r']
      rw [hr]
      omega
    have ih_res := ih htl b' r' hdb' hr'
    simp only [List.foldl_cons, hstep]
    refine ⟨ih_res.1, ih_res.2.1.trans (min_le_left _ _), ih_res.2.2.1, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwtl
    · calc (tl.foldl (algStep M M⁻¹ k) (b', r')).1 ≤ b' := ih_res.2.1
        _ ≤ min (hammingNorm (M *ᵥ w)) (hammingNorm (M⁻¹ *ᵥ w)) + k := min_le_right _ _
        _ = min (weightSum M w) (weightSum M⁻¹ w) := hval_eq
    · exact ih_res.2.2.2 w hwtl

private lemma getBranchNumberLoop_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hM : IsUnit M) (enum : ℕ → List (Fin n → F))
    (henum : ∀ k, 1 ≤ k → k ≤ (n + 1) / 2 → ∀ z, z ∈ enum k ↔ z ∈ repSet n F k)
    (k fuel b r : ℕ) (hk1 : 1 ≤ k) (hreach : (n + 1) / 2 < k + fuel)
    (hdb : diffBranchNumber M ≤ b) (hr : r = min ((n + 1) / 2) (b - 1))
    (hprev : ∀ j, 1 ≤ j → j < k → ∀ z ∈ repSet n F j,
      b ≤ min (weightSum M z) (weightSum M⁻¹ z)) :
    let res := getBranchNumberLoop M M⁻¹ enum k fuel (b, r)
    diffBranchNumber M ≤ res.1 ∧
    (∀ j, 1 ≤ j → j ≤ (n + 1) / 2 → ∀ z ∈ repSet n F j,
      res.1 ≤ min (weightSum M z) (weightSum M⁻¹ z)) := by
  induction fuel generalizing k b r with
  | zero =>
    have hgt : r < k := by omega
    refine ⟨hdb, ?_⟩
    intro j hj1 hjle z hz
    by_cases hjk : j < k
    · exact hprev j hj1 hjk z hz
    · have hjr : r < j := by omega
      have hjb : b ≤ j := by omega
      have hfilt := filtering_step_sound hM hj1 hjb hz
      omega
  | succ fuel ih =>
    unfold getBranchNumberLoop
    split_ifs with hkr
    · have hkle : k ≤ (n + 1) / 2 := by omega
      have hzs : ∀ z ∈ enum k, z ∈ repSet n F k := fun z hz ↦ (henum k hk1 hkle z).mp hz
      have hfold := foldl_algStep_spec M k hM hk1 (enum k) hzs b r hdb hr
      set st' := (enum k).foldl (algStep M M⁻¹ k) (b, r)
      have hprev' : ∀ j, 1 ≤ j → j < k + 1 → ∀ z ∈ repSet n F j,
          st'.1 ≤ min (weightSum M z) (weightSum M⁻¹ z) := by
        intro j hj1 hjlt z hz
        by_cases hjk : j < k
        · exact hfold.2.1.trans (hprev j hj1 hjk z hz)
        · have heq : j = k := by omega
          subst heq
          exact hfold.2.2.2 z ((henum j hk1 hkle z).mpr hz)
      exact ih (k + 1) st'.1 st'.2 (by omega) (by omega) hfold.1 hfold.2.2.1 hprev'
    · refine ⟨hdb, ?_⟩
      intro j hj1 hjle z hz
      by_cases hjk : j < k
      · exact hprev j hj1 hjk z hz
      · have hjr : r < j := by omega
        have hjb : b ≤ j := by omega
        have hfilt := filtering_step_sound hM hj1 hjb hz
        omega

/-- Full correctness of Algorithm 1 (`Algorithm1`) for any valid inverse `Minv` (`M * Minv = 1`)
and any valid enumeration `enum` of the representative classes `S_k` (`1 ≤ k ≤ ⌊(n + 1) / 2⌋`). -/
theorem getBranchNumberWith_eq_diffBranchNumber {n : ℕ} (hn : 1 ≤ n)
    {M Minv : Matrix (Fin n) (Fin n) F} (hinv : M * Minv = 1) (enum : ℕ → List (Fin n → F))
    (henum : ∀ k, 1 ≤ k → k ≤ (n + 1) / 2 → ∀ z, z ∈ enum k ↔ z ∈ repSet n F k) :
    getBranchNumberWith M Minv enum = diffBranchNumber M := by
  have hdet : IsUnit M.det := Matrix.isUnit_det_of_right_inverse hinv
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet
  have hMinv : Minv = M⁻¹ :=
    Matrix.right_inv_eq_right_inv hinv (Matrix.mul_nonsing_inv M hdet)
  subst hMinv
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdb : diffBranchNumber M ≤ n + 1 := by
    simpa using diffBranchNumber_le_card_add_one M
  have hr : (n + 1) / 2 = min ((n + 1) / 2) ((n + 1) - 1) := by omega
  have hspec := getBranchNumberLoop_spec hM enum henum 1 ((n + 1) / 2) (n + 1) ((n + 1) / 2)
    le_rfl (by omega) hdb hr (fun j hj1 hjlt ↦ by omega)
  apply le_antisymm
  · rw [diffBranchNumber_eq_sInf_repSet hn hM]
    apply le_csInf
    · let e : Fin n → F := Pi.single ⟨0, hn⟩ 1
      have he : e ∈ repSet n F 1 := by
        refine ⟨hammingNorm_single_one ⟨0, hn⟩, ⟨0, hn⟩, by simp [e], ?_⟩
        intro j hj
        exact absurd hj (Nat.not_lt_zero _)
      exact ⟨min (weightSum M e) (weightSum M⁻¹ e), 1, le_rfl, by omega, e, he, rfl⟩
    · rintro d ⟨k, hk1, hkle, z, hz, rfl⟩
      exact hspec.2 k hk1 hkle z hz
  · exact hspec.1

/-- Full correctness of Algorithm 1 (`Algorithm1`) over any finite field `F`: for every invertible
matrix `M ∈ M_n(F)` (`n ≥ 1`), `getBranchNumber M = diffBranchNumber M`. -/
theorem getBranchNumber_eq_diffBranchNumber [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : IsUnit M) :
    getBranchNumber M = diffBranchNumber M :=
  getBranchNumberWith_eq_diffBranchNumber hn
    (Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM))
    (fun k ↦ (repFinset n F k).toList)
    (fun k _ _ z ↦ by rw [Finset.mem_toList, mem_repFinset_iff])

/-- Algorithm 1 applied to `Mᵀ` computes the linear branch number `\mathcal{B}_l(M)` (Remark 6). -/
theorem getBranchNumber_transpose_eq_linBranchNumber [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : IsUnit M) :
    getBranchNumber Mᵀ = linBranchNumber M := by
  have hMT : IsUnit Mᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
    exact Matrix.isUnit_det_transpose M hM
  rw [linBranchNumber_eq_diffBranchNumber_transpose]
  exact getBranchNumber_eq_diffBranchNumber hn hMT

end AlgorithmOne

end Papers.arxiv_2405_07007
