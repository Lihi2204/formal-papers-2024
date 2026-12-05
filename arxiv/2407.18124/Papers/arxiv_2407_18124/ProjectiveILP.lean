module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk D. L. Hollmann, Martin Puškin,
   Ago-Erik Riet, "PIR Codes, Unequal-Data-Demand Codes, and the Griesmer Bound",
   arXiv:2407.18124 (v1), https://arxiv.org/abs/2407.18124. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Projective Hyperplane Representatives and the PIR Integer Linear Program

Projective hyperplane representatives, incidence counts, and the integer linear program `ILP(T)`
for unequal-data-demand PIR codes over finite fields under standard Lean axioms.

## Main definitions and results

* `IsNormRep`, `NormRep`, `leadIdx`, `normRepOfNeZero`: normalized hyperplane representatives
  `𝒫_k` in `Fin k → F`, leading nonzero coordinate `ν(h)`, and vector normalization.
* `normRepEquivProjectivization`, `normRepEquivHyperplane`: explicit bijections between
  `NormRep F k`, `Projectivization F (Fin k → F)`, and hyperplanes `orthHyperplane v`.
* `card_normRep_filter_leadIdx`, `card_normRep`, `card_normRep_dotProduct_ne_zero`: exact
  cardinalities of `NormRep F k`, its `leadIdx` fibers, and non-orthogonal hyperplane counts.
* `colMult`, `IsILPFeasible`, `ilpObj`, `ilpOpt`: generator-matrix column multiplicities and
  `ILP(T)` with attained optimum `μ(T)`.
* `isILPFeasible_zmod_two_fin_two_iff`, `ilpOpt_zmod_two_fin_two`, `sum_div_pow_le_ilpOpt`:
  explicit `q = 2, k = 2` optimum `T 0 + (T 1 + 1) / 2` and fractional lower bound.

## Source correspondence

* `arXiv:2407.18124v1`, Section 7: `𝒫_k`, `ν(h)`, projective and hyperplane bijections,
  `ILP(T)` (Equation (5)), Example 7.2 (Equations (6)–(8)), and Proposition 7.3.
-/

public section

namespace Papers.arxiv_2407_18124

open scoped Matrix

/-! ### Normalized hyperplane representatives and leading index -/

/-- A vector `h : Fin k → F` is normalized if its first nonzero coordinate equals `1`. -/
def IsNormRep {k : ℕ} {F : Type*} [Zero F] [One F] (h : Fin k → F) : Prop :=
  ∃ j : Fin k, h j = 1 ∧ ∀ i < j, h i = 0
/-- Definitional expansion of `IsNormRep`. -/
theorem isNormRep_def {k : ℕ} {F : Type*} [Zero F] [One F] (h : Fin k → F) :
    IsNormRep h = (∃ j : Fin k, h j = 1 ∧ ∀ i < j, h i = 0) := by rfl
/-- Characterization of `IsNormRep` via the first nonzero coordinate. -/
@[simp] theorem isNormRep_iff {k : ℕ} {F : Type*} [Zero F] [One F] {h : Fin k → F} :
    IsNormRep h ↔ ∃ j : Fin k, h j = 1 ∧ ∀ i < j, h i = 0 := Iff.rfl
/-- Decidability of `IsNormRep` when equality on `F` is decidable. -/
instance instDecidableIsNormRep {k : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F]
    (h : Fin k → F) : Decidable (IsNormRep h) := decidable_of_iff' _ isNormRep_iff

/-- Any normalized representative lives in positive ambient dimension. -/
theorem IsNormRep.pos {k : ℕ} {F : Type*} [Zero F] [One F] {h : Fin k → F}
    (hh : IsNormRep h) : 0 < k := by obtain ⟨j, _, _⟩ := hh; exact j.pos

/-- When `1 ≠ 0` in `F`, every normalized representative is nonzero. -/
theorem IsNormRep.ne_zero {k : ℕ} {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {h : Fin k → F} (hh : IsNormRep h) : h ≠ 0 := by
  obtain ⟨j, hj, _⟩ := hh; exact fun h0 ↦ one_ne_zero (hj.symm.trans (by simp [h0]))

/-- Uniqueness of the leading coordinate index of a normalized representative. -/
theorem IsNormRep.witness_unique {k : ℕ} {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    {h : Fin k → F} {j₁ j₂ : Fin k}
    (hj₁ : h j₁ = 1 ∧ ∀ i < j₁, h i = 0) (hj₂ : h j₂ = 1 ∧ ∀ i < j₂, h i = 0) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact False.elim (one_ne_zero (hj₁.1.symm.trans (hj₂.2 j₁ hlt)))
  · rfl
  · exact False.elim (one_ne_zero (hj₂.1.symm.trans (hj₁.2 j₂ hgt)))

/-- Scalar-related normalized representatives over a nontrivial semiring satisfy `c = 1`. -/
theorem IsNormRep.eq_one_of_smul_eq {k : ℕ} {F : Type*} [Semiring F] [Nontrivial F]
    {h₁ h₂ : Fin k → F} (hh₁ : IsNormRep h₁) (hh₂ : IsNormRep h₂) {c : F}
    (hsmul : c • h₁ = h₂) : c = 1 := by
  obtain ⟨j₁, hj₁, hlt₁⟩ := hh₁; obtain ⟨j₂, hj₂, hlt₂⟩ := hh₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hc0 : c = 0 := by simpa [Pi.smul_apply, hj₁, hlt₂ j₁ hlt] using congr_fun hsmul j₁
    have hval₂ := congr_fun hsmul j₂
    rw [Pi.smul_apply, hc0, zero_smul, hj₂] at hval₂; exact False.elim (zero_ne_one hval₂)
  · simpa [Pi.smul_apply, hj₁, hj₂] using congr_fun hsmul j₁
  · have hval := congr_fun hsmul j₂
    rw [Pi.smul_apply, hlt₁ j₂ hgt, smul_zero, hj₂] at hval; exact False.elim (zero_ne_one hval)

/-- Two normalized representatives that are scalar multiples of one another are equal. -/
theorem IsNormRep.eq_of_smul_eq {k : ℕ} {F : Type*} [Semiring F] [Nontrivial F]
    {h₁ h₂ : Fin k → F} (hh₁ : IsNormRep h₁) (hh₂ : IsNormRep h₂) {c : F}
    (hsmul : c • h₁ = h₂) : h₁ = h₂ := by simpa [hh₁.eq_one_of_smul_eq hh₂ hsmul] using hsmul

/-- The subtype `𝒫_k` of normalized hyperplane representatives in `Fin k → F`. -/
abbrev NormRep (F : Type*) [Zero F] [One F] (k : ℕ) := {h : Fin k → F // IsNormRep h}

/-- Nonemptiness of the nonzero coordinate support of a normalized representative. -/
theorem NormRep.support_nonempty {F : Type*} [Zero F] [One F] [NeZero (1 : F)] [DecidableEq F]
    {k : ℕ} (h : NormRep F k) : (Finset.univ.filter (fun j : Fin k ↦ h.1 j ≠ 0)).Nonempty := by
  obtain ⟨j, hj, _⟩ := h.2
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj ▸ one_ne_zero⟩⟩

/-- Prepending `0` to `h' : NormRep F k` gives a normalized representative in `Fin (k + 1)`. -/
def NormRep.consZero {F : Type*} [Zero F] [One F] {k : ℕ} (h' : NormRep F k) :
    NormRep F (k + 1) :=
  ⟨Fin.cons 0 h'.1, by
    obtain ⟨j, hj, hlt⟩ := h'.2; refine ⟨j.succ, by simpa using hj, fun i hi ↦ ?_⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i' => exact hlt i' (Fin.succ_lt_succ_iff.mp hi)⟩
/-- Underlying vector of `NormRep.consZero`. -/
@[simp] theorem NormRep.val_consZero {F : Type*} [Zero F] [One F] {k : ℕ} (h' : NormRep F k) :
    (NormRep.consZero h').1 = Fin.cons 0 h'.1 := by rfl

section NormRepField

variable {F : Type*} [Field F] {k : ℕ}

/-- The minimum nonzero coordinate index `ν(h)` of `h : NormRep F k`, defined without a
`[DecidableEq F]` parameter. -/
noncomputable def leadIdx (h : NormRep F k) : Fin k :=
  let _ := Classical.decEq F
  (Finset.univ.filter (fun j : Fin k ↦ h.1 j ≠ 0)).min' (NormRep.support_nonempty h)
/-- Expression of `leadIdx` as `Finset.min'` of the nonzero support of `h`. -/
theorem leadIdx_def [DecidableEq F] (h : NormRep F k) :
    leadIdx h =
      (Finset.univ.filter (fun j : Fin k ↦ h.1 j ≠ 0)).min' (NormRep.support_nonempty h) := by
  unfold leadIdx; convert rfl

/-- Every coordinate before `leadIdx h` vanishes. -/
theorem val_apply_eq_zero_of_lt_leadIdx (h : NormRep F k) {i : Fin k} (hi : i < leadIdx h) :
    h.1 i = 0 := by
  classical
  by_contra hne
  exact not_lt_of_ge (leadIdx_def h ▸
    Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)) hi

/-- Any nonzero coordinate of `h` has index at least `leadIdx h`. -/
theorem leadIdx_le_of_ne_zero (h : NormRep F k) {j : Fin k} (hj : h.1 j ≠ 0) : leadIdx h ≤ j :=
  by_contra fun hlt ↦ hj (val_apply_eq_zero_of_lt_leadIdx h (lt_of_not_ge hlt))

/-- The entry of a normalized representative `h` at `leadIdx h` equals `1`. -/
@[simp] theorem val_apply_leadIdx (h : NormRep F k) : h.1 (leadIdx h) = 1 := by
  classical
  have hmem : leadIdx h ∈ Finset.univ.filter (fun j : Fin k ↦ h.1 j ≠ 0) := by
    rw [leadIdx_def h]; exact Finset.min'_mem _ _
  have hne : h.1 (leadIdx h) ≠ 0 := (Finset.mem_filter.mp hmem).2
  obtain ⟨j, hj, hlt⟩ := h.2
  have hjle : leadIdx h ≤ j := leadIdx_le_of_ne_zero h (hj ▸ one_ne_zero)
  have hle_j : j ≤ leadIdx h := by_contra fun hlt' ↦ hne (hlt _ (lt_of_not_ge hlt'))
  rwa [le_antisymm hjle hle_j]

/-- Characterization of `leadIdx h = j` by the leading-one condition at `j`. -/
theorem leadIdx_eq_iff (h : NormRep F k) (j : Fin k) :
    leadIdx h = j ↔ h.1 j = 1 ∧ ∀ i < j, h.1 i = 0 :=
  ⟨fun heq ↦ heq ▸ ⟨val_apply_leadIdx h, fun _ hi ↦ val_apply_eq_zero_of_lt_leadIdx h hi⟩,
    IsNormRep.witness_unique ⟨val_apply_leadIdx h,
      fun _ hi ↦ val_apply_eq_zero_of_lt_leadIdx h hi⟩⟩

/-- On `Fin (k + 1)`, `leadIdx h = 0` holds if and only if `h.1 0 = 1`. -/
@[simp] theorem leadIdx_eq_zero_iff (h : NormRep F (k + 1)) : leadIdx h = 0 ↔ h.1 0 = 1 := by
  rw [leadIdx_eq_iff]; simp

/-- Leading index of `NormRep.consZero h'` shifts by `1`. -/
@[simp] theorem leadIdx_consZero (h' : NormRep F k) :
    leadIdx (NormRep.consZero h') = (leadIdx h').succ := by
  rw [leadIdx_eq_iff]; refine ⟨by simp, fun i hi ↦ ?_⟩
  induction i using Fin.cases with
  | zero => rfl
  | succ i' => exact val_apply_eq_zero_of_lt_leadIdx h' (Fin.succ_lt_succ_iff.mp hi)

/-- Perturbing `b : NormRep F (k + 1)` with `leadIdx b = 0` by `c • h` (`0 < leadIdx h`)
preserves normalization and leading index `0`. -/
def NormRep.addSmul {b h : NormRep F (k + 1)} (hb : leadIdx b = 0) (hh : 0 < leadIdx h)
    (c : F) : NormRep F (k + 1) :=
  ⟨b.1 + c • h.1, ⟨0, by
    simp [(leadIdx_eq_zero_iff b).mp hb, val_apply_eq_zero_of_lt_leadIdx h hh],
    fun i hi ↦ (Fin.not_lt_zero i hi).elim⟩⟩
/-- Underlying vector of `NormRep.addSmul`. -/
@[simp] theorem NormRep.val_addSmul {b h : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hh : 0 < leadIdx h) (c : F) : (NormRep.addSmul hb hh c).1 = b.1 + c • h.1 := by rfl
/-- Leading index of `NormRep.addSmul` is `0`. -/
@[simp] theorem leadIdx_addSmul {b h : NormRep F (k + 1)} (hb : leadIdx b = 0)
    (hh : 0 < leadIdx h) (c : F) : leadIdx (NormRep.addSmul hb hh c) = 0 := by
  rw [leadIdx_eq_zero_iff, NormRep.val_addSmul]
  simp [(leadIdx_eq_zero_iff b).mp hb, val_apply_eq_zero_of_lt_leadIdx h hh]

/-! ### Normalization of nonzero vectors -/

private lemma vec_support_nonempty [DecidableEq F] {v : Fin k → F} (hv : v ≠ 0) :
    (Finset.univ.filter (fun j : Fin k ↦ v j ≠ 0)).Nonempty :=
  let ⟨j, hj⟩ := Function.ne_iff.mp hv
  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private noncomputable def minSuppIdx {v : Fin k → F} (hv : v ≠ 0) : Fin k :=
  let _ := Classical.decEq F
  (Finset.univ.filter (fun j : Fin k ↦ v j ≠ 0)).min' (vec_support_nonempty hv)

private lemma apply_minSuppIdx_ne_zero {v : Fin k → F} (hv : v ≠ 0) :
    v (minSuppIdx hv) ≠ 0 := by
  classical
  have hmem : minSuppIdx hv ∈ Finset.univ.filter (fun j : Fin k ↦ v j ≠ 0) := by
    unfold minSuppIdx; convert Finset.min'_mem _ (vec_support_nonempty hv)
  exact (Finset.mem_filter.mp hmem).2

private lemma apply_eq_zero_of_lt_minSuppIdx {v : Fin k → F} (hv : v ≠ 0) {i : Fin k}
    (hi : i < minSuppIdx hv) : v i = 0 := by
  classical
  by_contra hne
  have hle : minSuppIdx hv ≤ i := by
    have heq : minSuppIdx hv =
        (Finset.univ.filter (fun j : Fin k ↦ v j ≠ 0)).min' (vec_support_nonempty hv) := by
      unfold minSuppIdx; convert rfl
    rw [heq]; exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  exact not_lt_of_ge hle hi

/-- Normalize a nonzero vector `v : Fin k → F` by scaling its first nonzero entry to `1`. -/
noncomputable def normRepOfNeZero {v : Fin k → F} (hv : v ≠ 0) : NormRep F k :=
  ⟨(v (minSuppIdx hv))⁻¹ • v, ⟨minSuppIdx hv,
    by simp [inv_mul_cancel₀ (apply_minSuppIdx_ne_zero hv)],
    fun _ hi ↦ by simp [apply_eq_zero_of_lt_minSuppIdx hv hi]⟩⟩

private lemma leadIdx_normRepOfNeZero {v : Fin k → F} (hv : v ≠ 0) :
    leadIdx (normRepOfNeZero hv) = minSuppIdx hv :=
  (leadIdx_eq_iff _ _).mpr
    ⟨by simp [normRepOfNeZero, inv_mul_cancel₀ (apply_minSuppIdx_ne_zero hv)],
      fun _ hi ↦ by simp [normRepOfNeZero, apply_eq_zero_of_lt_minSuppIdx hv hi]⟩

/-- At `leadIdx (normRepOfNeZero hv)`, the original vector `v` is nonzero. -/
theorem apply_leadIdx_normRepOfNeZero_ne_zero {v : Fin k → F} (hv : v ≠ 0) :
    v (leadIdx (normRepOfNeZero hv)) ≠ 0 := by
  rw [leadIdx_normRepOfNeZero hv]; exact apply_minSuppIdx_ne_zero hv

/-- Explicit formula for the underlying vector of `normRepOfNeZero hv`. -/
theorem normRepOfNeZero_def {v : Fin k → F} (hv : v ≠ 0) :
    (normRepOfNeZero hv).1 = (v (leadIdx (normRepOfNeZero hv)))⁻¹ • v := by
  rw [leadIdx_normRepOfNeZero hv]; rfl

/-- `normRepOfNeZero hv` is a nonzero-unit scalar multiple of `v`. -/
theorem normRepOfNeZero_val_eq_smul {v : Fin k → F} (hv : v ≠ 0) :
    ∃ c : Fˣ, (normRepOfNeZero hv).1 = (c : F) • v :=
  ⟨Units.mk0 (v (leadIdx (normRepOfNeZero hv)))⁻¹
    (inv_ne_zero (apply_leadIdx_normRepOfNeZero_ne_zero hv)), normRepOfNeZero_def hv⟩

/-- Any nonzero coordinate of `v` is at least `leadIdx (normRepOfNeZero hv)`. -/
theorem leadIdx_normRepOfNeZero_le_of_ne_zero {v : Fin k → F} (hv : v ≠ 0) {j : Fin k}
    (hj : v j ≠ 0) : leadIdx (normRepOfNeZero hv) ≤ j :=
  leadIdx_le_of_ne_zero _ (by
    rw [normRepOfNeZero_def, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (apply_leadIdx_normRepOfNeZero_ne_zero hv)) hj)

/-- Orthogonality to `(normRepOfNeZero hv).1` is equivalent to orthogonality to `v`. -/
@[simp] theorem dotProduct_normRepOfNeZero_eq_zero_iff (u : Fin k → F) {v : Fin k → F}
    (hv : v ≠ 0) : dotProduct u (normRepOfNeZero hv).1 = 0 ↔ dotProduct u v = 0 := by
  obtain ⟨c, hc⟩ := normRepOfNeZero_val_eq_smul hv
  rw [hc, dotProduct_smul, smul_eq_mul, mul_eq_zero]; simp [c.ne_zero]

/-- Normalizing an already normalized representative returns it unchanged. -/
@[simp] theorem normRepOfNeZero_val (h : NormRep F k) : normRepOfNeZero h.2.ne_zero = h := by
  obtain ⟨c, hc⟩ := normRepOfNeZero_val_eq_smul h.2.ne_zero
  exact Subtype.ext (h.2.eq_of_smul_eq (normRepOfNeZero h.2.ne_zero).2 hc.symm).symm

/-- `normRepOfNeZero` is invariant under nonzero scalar multiplication. -/
theorem normRepOfNeZero_smul {v : Fin k → F} (hv : v ≠ 0) {a : F} (ha : a ≠ 0) :
    normRepOfNeZero (smul_ne_zero ha hv) = normRepOfNeZero hv := by
  obtain ⟨c₁, hc₁⟩ := normRepOfNeZero_val_eq_smul (smul_ne_zero ha hv)
  obtain ⟨c₂, hc₂⟩ := normRepOfNeZero_val_eq_smul hv
  have hsmul : ((c₁ : F) * a * (c₂ : F)⁻¹) • (normRepOfNeZero hv).1 =
      (normRepOfNeZero (smul_ne_zero ha hv)).1 := by
    rw [hc₁, hc₂, smul_smul, smul_smul]; congr 1; field_simp [c₂.ne_zero]
  exact Subtype.ext ((normRepOfNeZero hv).2.eq_of_smul_eq
    (normRepOfNeZero (smul_ne_zero ha hv)).2 hsmul).symm

end NormRepField

/-! ### Equivalences with projective space and hyperplanes -/

/-- Explicit equivalence between `NormRep F k` and `Projectivization F (Fin k → F)`. -/
noncomputable def normRepEquivProjectivization (F : Type*) [Field F] (k : ℕ) :
    NormRep F k ≃ Projectivization F (Fin k → F) where
  toFun h := Projectivization.mk F h.1 h.2.ne_zero
  invFun p := normRepOfNeZero p.rep_ne_zero
  left_inv h := by
    let p := Projectivization.mk F h.1 h.2.ne_zero
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F h.1 h.2.ne_zero
    obtain ⟨c, hc⟩ := normRepOfNeZero_val_eq_smul p.rep_ne_zero
    have hsmul : ((c : F) * (a : F)) • h.1 = (normRepOfNeZero p.rep_ne_zero).1 := by
      rw [hc, ← ha, Units.smul_def, smul_smul]
    exact Subtype.ext (h.2.eq_of_smul_eq (normRepOfNeZero p.rep_ne_zero).2 hsmul).symm
  right_inv p := by
    obtain ⟨c, hc⟩ := normRepOfNeZero_val_eq_smul p.rep_ne_zero
    exact ((Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨c, hc.symm⟩).trans
      (Projectivization.mk_rep p)
/-- Forward evaluation of `normRepEquivProjectivization`. -/
@[simp] theorem normRepEquivProjectivization_apply (F : Type*) [Field F] (k : ℕ)
    (h : NormRep F k) :
    normRepEquivProjectivization F k h = Projectivization.mk F h.1 h.2.ne_zero := by rfl
/-- Inverse evaluation of `normRepEquivProjectivization`. -/
@[simp] theorem normRepEquivProjectivization_symm_apply (F : Type*) [Field F] (k : ℕ)
    (p : Projectivization F (Fin k → F)) :
    (normRepEquivProjectivization F k).symm p = normRepOfNeZero p.rep_ne_zero := by rfl

private lemma orthHyperplane_eq_euclideanDual_span {F : Type*} [Field F] {k : ℕ}
    (v : Fin k → F) :
    TauCeti.orthHyperplane v =
      Submodule.euclideanDual (Submodule.span F ({v} : Set (Fin k → F))) := by
  ext x; simp [Submodule.mem_euclideanDual_span]

/-- Explicit equivalence between `NormRep F k` and hyperplanes `orthHyperplane v` (`v ≠ 0`) in
`Fin k → F`. -/
noncomputable def normRepEquivHyperplane (F : Type*) [Field F] (k : ℕ) :
    NormRep F k ≃
      {H : Submodule F (Fin k → F) // ∃ v : Fin k → F, v ≠ 0 ∧ H = TauCeti.orthHyperplane v} :=
  Equiv.ofBijective (fun h ↦ ⟨TauCeti.orthHyperplane h.1, h.1, h.2.ne_zero, rfl⟩)
    ⟨fun h₁ h₂ heq ↦ by
      have hH : TauCeti.orthHyperplane h₁.1 = TauCeti.orthHyperplane h₂.1 :=
        congr_arg Subtype.val heq
      rw [orthHyperplane_eq_euclideanDual_span, orthHyperplane_eq_euclideanDual_span] at hH
      have hmem : h₁.1 ∈ Submodule.span F ({h₂.1} : Set (Fin k → F)) :=
        Submodule.euclideanDual_injective hH ▸ Submodule.mem_span_singleton_self h₁.1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact Subtype.ext (h₂.2.eq_of_smul_eq h₁.2 hc).symm,
    fun ⟨H, v, hv, hHv⟩ ↦ ⟨normRepOfNeZero hv, Subtype.ext (by
      dsimp only; rw [hHv]; ext x
      simp [TauCeti.mem_orthHyperplane, dotProduct_comm _ x,
        dotProduct_normRepOfNeZero_eq_zero_iff x hv])⟩⟩
/-- Forward evaluation of `normRepEquivHyperplane`. -/
@[simp] theorem normRepEquivHyperplane_apply (F : Type*) [Field F] (k : ℕ) (h : NormRep F k) :
    normRepEquivHyperplane F k h = ⟨TauCeti.orthHyperplane h.1, h.1, h.2.ne_zero, rfl⟩ := by rfl

/-! ### Cardinalities of `NormRep` and hyperplane incidence counts -/

/-- The subtype `𝔽_q^k \ {0}` of nonzero vectors of length `k` over `F`. -/
abbrev NonzeroVec (F : Type*) [Zero F] (k : ℕ) := {v : Fin k → F // v ≠ 0}

private noncomputable def unitsProdNormRepEquivNonzeroVec (F : Type*) [Field F] (k : ℕ) :
    Fˣ × NormRep F k ≃ NonzeroVec F k where
  toFun p := ⟨(p.1 : F) • p.2.1, smul_ne_zero p.1.ne_zero p.2.2.ne_zero⟩
  invFun v := ⟨Units.mk0 (v.1 (leadIdx (normRepOfNeZero v.2)))
    (apply_leadIdx_normRepOfNeZero_ne_zero v.2), normRepOfNeZero v.2⟩
  left_inv := fun ⟨c, h⟩ ↦ by
    have hnorm := (normRepOfNeZero_smul h.2.ne_zero c.ne_zero).trans (normRepOfNeZero_val h)
    exact Prod.ext (Units.ext (by dsimp only; simp [hnorm])) hnorm
  right_inv v := Subtype.ext (by
    dsimp only [Units.val_mk0]
    rw [normRepOfNeZero_def v.2, smul_smul,
      mul_inv_cancel₀ (apply_leadIdx_normRepOfNeZero_ne_zero v.2), one_smul])

section Cardinalities

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of `h : NormRep F k` with `leadIdx h = j` equals `|F| ^ (k - 1 - j)`. -/
theorem card_normRep_filter_leadIdx (k : ℕ) (j : Fin k) :
    (Finset.univ.filter (fun h : NormRep F k ↦ leadIdx h = j)).card =
      Fintype.card F ^ (k - 1 - (j : ℕ)) := by
  rw [← Fintype.card_subtype]
  let e₁ : {h : NormRep F k // leadIdx h = j} ≃ ({i : Fin k // j < i} → F) :=
    { toFun := fun h i ↦ h.1.1 i.1
      invFun := fun g ↦
        ⟨⟨fun i ↦ if hji : j < i then g ⟨i, hji⟩ else if i = j then 1 else 0,
          ⟨j, by simp, fun i hi ↦ by simp [not_lt_of_gt hi, ne_of_lt hi]⟩⟩,
          (leadIdx_eq_iff _ _).mpr ⟨by simp, fun i hi ↦ by simp [not_lt_of_gt hi, ne_of_lt hi]⟩⟩
      left_inv := fun ⟨h, hh⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ by
        dsimp only; split_ifs with hji hij
        · rfl
        · subst hij; rw [← hh, val_apply_leadIdx]
        · exact (val_apply_eq_zero_of_lt_leadIdx h
            (hh ▸ (lt_trichotomy i j).resolve_right fun hge ↦ hge.elim hij hji)).symm
      right_inv := fun g ↦ by ext ⟨i, hi⟩; simp [hi] }
  let e₂ : {i : Fin k // j < i} ≃ Fin (k - 1 - (j : ℕ)) :=
    { toFun := fun i ↦ ⟨(i.1 : ℕ) - ((j : ℕ) + 1), by have := i.1.isLt; have := i.2; omega⟩
      invFun := fun m ↦ ⟨⟨(j : ℕ) + 1 + (m : ℕ), by have := j.isLt; have := m.isLt; omega⟩,
        by change (j : ℕ) < (j : ℕ) + 1 + (m : ℕ); omega⟩
      left_inv := fun ⟨⟨i, _⟩, hji⟩ ↦ by
        ext; change (j : ℕ) + 1 + (i - ((j : ℕ) + 1)) = i; have : (j : ℕ) < i := hji; omega
      right_inv := fun _ ↦ by ext; dsimp only; omega }
  rw [Fintype.card_congr e₁, Fintype.card_fun, Fintype.card_congr e₂, Fintype.card_fin]

/-- Clearing-denominator identity `|NormRep F k| * (|F| - 1) = |F| ^ k - 1`. -/
theorem card_normRep_mul_pred (k : ℕ) :
    Fintype.card (NormRep F k) * (Fintype.card F - 1) = Fintype.card F ^ k - 1 := by
  have hcard := Fintype.card_congr (unitsProdNormRepEquivNonzeroVec F k)
  rw [Fintype.card_prod, Fintype.card_units, mul_comm] at hcard
  have h0 : Fintype.card {x : Fin k → F // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun y ↦ Subtype.ext y.2⟩
  have hc := Fintype.card_subtype_compl (fun x : Fin k → F ↦ x = 0)
  rw [Fintype.card_fun, Fintype.card_fin, h0] at hc; exact hcard.trans hc

/-- Cardinality `|NormRep F k| = (|F| ^ k - 1) / (|F| - 1)`. -/
theorem card_normRep (k : ℕ) :
    Fintype.card (NormRep F k) = (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
  have hpos : 0 < Fintype.card F - 1 := by have := Fintype.one_lt_card (α := F); omega
  rw [← card_normRep_mul_pred (F := F) k, Nat.mul_div_cancel _ hpos]

/-- For nonzero `v : Fin k → F`, exactly `|F| ^ (k - 1)` elements `h : NormRep F k` satisfy
`dotProduct v h.1 ≠ 0`. -/
theorem card_normRep_dotProduct_ne_zero {k : ℕ} {v : Fin k → F} (hv : v ≠ 0) :
    (Finset.univ.filter (fun h : NormRep F k ↦ dotProduct v h.1 ≠ 0)).card =
      Fintype.card F ^ (k - 1) := by
  rw [← Fintype.card_subtype]
  let e : Fˣ × {h : NormRep F k // dotProduct v h.1 ≠ 0} ≃
      {x : Fin k → F // dotProduct v x ≠ 0} :=
    { toFun := fun p ↦ ⟨(p.1 : F) • p.2.1.1, by
        rw [dotProduct_smul, smul_eq_mul]; exact mul_ne_zero p.1.ne_zero p.2.2⟩
      invFun := fun x ↦
        have hx0 : x.1 ≠ 0 := fun h0 ↦ x.2 (by simp [h0])
        let p := (unitsProdNormRepEquivNonzeroVec F k).symm ⟨x.1, hx0⟩
        ⟨p.1, ⟨p.2, mt (dotProduct_normRepOfNeZero_eq_zero_iff v hx0).mp x.2⟩⟩
      left_inv := fun ⟨c, h, _⟩ ↦
        let hpair := (unitsProdNormRepEquivNonzeroVec F k).left_inv (c, h)
        Prod.ext (congr_arg (Prod.fst : Fˣ × NormRep F k → Fˣ) hpair)
          (Subtype.ext (congr_arg (Prod.snd : Fˣ × NormRep F k → NormRep F k) hpair))
      right_inv := fun ⟨x, hx⟩ ↦
        let hpair := (unitsProdNormRepEquivNonzeroVec F k).right_inv
          ⟨x, fun h0 ↦ hx (by simp [h0])⟩
        Subtype.ext (congr_arg (Subtype.val : NonzeroVec F k → Fin k → F) hpair) }
  have hprod := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_units] at hprod
  let _ : DecidablePred (· ∈ TauCeti.orthHyperplane v) := fun x ↦
    decidable_of_iff (v ⬝ᵥ x = 0) TauCeti.mem_orthHyperplane.symm
  have hfr := TauCeti.finrank_orthHyperplane_add_one hv
  have horth : Fintype.card (TauCeti.orthHyperplane v) = Fintype.card F ^ (k - 1) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := TauCeti.orthHyperplane v),
      show Module.finrank F (TauCeti.orthHyperplane v) = k - 1 by omega]
  let eOrth : {x : Fin k → F // dotProduct v x = 0} ≃ TauCeti.orthHyperplane v :=
    ⟨fun x ↦ ⟨x.1, TauCeti.mem_orthHyperplane.mpr x.2⟩,
      fun y ↦ ⟨y.1, TauCeti.mem_orthHyperplane.mp y.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hadd := Fintype.card_subtype_compl (fun x : Fin k → F ↦ dotProduct v x = 0)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr eOrth, horth] at hadd
  have hfactor : Fintype.card F ^ k - Fintype.card F ^ (k - 1) =
      (Fintype.card F - 1) * Fintype.card F ^ (k - 1) := by
    calc Fintype.card F ^ k - Fintype.card F ^ (k - 1)
        = Fintype.card F ^ ((k - 1) + 1) - Fintype.card F ^ (k - 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = (Fintype.card F - 1) * Fintype.card F ^ (k - 1) := by
            rw [pow_succ, mul_comm, Nat.sub_one_mul]
  have hpos : 0 < Fintype.card F - 1 := by have := Fintype.one_lt_card (α := F); omega
  exact Nat.eq_of_mul_eq_mul_left hpos (hprod.trans (hadd.trans hfactor))

end Cardinalities

/-! ### Column multiplicities and the PIR integer linear program -/

/-- Multiplicity `n_v` of `v : Fin k → F` among the columns of `G : Matrix (Fin k) ι F`. -/
def colMult {k : ℕ} {ι F : Type*} [Fintype ι] [DecidableEq F]
    (G : Matrix (Fin k) ι F) (v : Fin k → F) : ℕ :=
  (Finset.univ.filter (fun l : ι ↦ G.col l = v)).card
/-- Unapplied definitional form of `colMult`. -/
theorem colMult_def {k : ℕ} {ι F : Type*} [Fintype ι] [DecidableEq F] (G : Matrix (Fin k) ι F) :
    colMult G = fun v ↦ (Finset.univ.filter (fun l : ι ↦ G.col l = v)).card := by rfl
/-- Applied definitional form of `colMult`. -/
@[simp] theorem colMult_apply {k : ℕ} {ι F : Type*} [Fintype ι] [DecidableEq F]
    (G : Matrix (Fin k) ι F) (v : Fin k → F) :
    colMult G v = (Finset.univ.filter (fun l : ι ↦ G.col l = v)).card := by rfl

/-- Summing column multiplicities over all `v : Fin k → F` equals the column count `|ι|`. -/
theorem sum_colMult_eq_card {k : ℕ} {ι F : Type*} [Fintype ι] [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) ι F) : ∑ v : Fin k → F, colMult G v = Fintype.card ι := by
  simp only [colMult_apply]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := G.col) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm.trans
    Finset.card_univ

/-- Summing nonzero column multiplicities plus `colMult G 0` equals `|ι|`. -/
theorem sum_colMult_nonzero_add_zero {k : ℕ} {ι F : Type*} [Zero F] [Fintype ι] [Fintype F]
    [DecidableEq F] (G : Matrix (Fin k) ι F) :
    (∑ v : NonzeroVec F k, colMult G v.1) + colMult G 0 = Fintype.card ι := by
  have hsub : (∑ v : NonzeroVec F k, colMult G v.1) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → F ↦ v ≠ 0), colMult G v :=
    (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun v ↦ colMult G v)).symm
  have hflt : Finset.univ.filter (fun v : Fin k → F ↦ ¬ v ≠ 0) = {0} := by ext v; simp
  rw [hsub, ← Finset.sum_singleton (f := colMult G) (a := 0), ← hflt,
    Finset.sum_filter_add_sum_filter_not, sum_colMult_eq_card]

/-- Summing `colMult G v` over `v` with `dotProduct v h ≠ 0` counts columns outside `h⊥`. -/
theorem sum_colMult_dotProduct_ne_zero_eq_card_filter {k : ℕ} {ι F : Type*} [Semiring F]
    [Fintype ι] [Fintype F] [DecidableEq F] (G : Matrix (Fin k) ι F) (h : Fin k → F) :
    (∑ v : NonzeroVec F k with dotProduct v.1 h ≠ 0, colMult G v.1) =
      (Finset.univ.filter (fun l : ι ↦ dotProduct (G.col l) h ≠ 0)).card := by
  have hsub : (∑ v : NonzeroVec F k with dotProduct v.1 h ≠ 0, colMult G v.1) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → F ↦ dotProduct v h ≠ 0), colMult G v :=
    Finset.sum_bij (fun v _ ↦ v.1)
      (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun v hv ↦ ⟨⟨v, fun h0 ↦ (Finset.mem_filter.mp hv).2 (by simp [h0])⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]; simp only [colMult_apply]
  rw [Finset.card_eq_sum_card_fiberwise (f := G.col)
    (s := Finset.univ.filter (fun l : ι ↦ dotProduct (G.col l) h ≠ 0))
    (t := Finset.univ.filter (fun v : Fin k → F ↦ dotProduct v h ≠ 0))
    (fun _ hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)]
  refine Finset.sum_congr rfl fun v hv ↦ congr_arg Finset.card ?_
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hl ↦ ⟨hl.symm ▸ (Finset.mem_filter.mp hv).2, hl⟩, fun hl ↦ hl.2⟩

/-- Summing `colMult G v` over `dotProduct v h ≠ 0` equals `hammingNorm (h ᵥ* G)`. -/
theorem sum_colMult_dotProduct_ne_zero_eq_hammingNorm_vecMul {k : ℕ} {ι F : Type*}
    [CommSemiring F] [Fintype ι] [Fintype F] [DecidableEq F]
    (G : Matrix (Fin k) ι F) (h : Fin k → F) :
    (∑ v : NonzeroVec F k with dotProduct v.1 h ≠ 0, colMult G v.1) = hammingNorm (h ᵥ* G) := by
  rw [sum_colMult_dotProduct_ne_zero_eq_card_filter]
  change _ = (Finset.univ.filter (fun l : ι ↦ (h ᵥ* G) l ≠ 0)).card
  congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change dotProduct (G.col l) h ≠ 0 ↔ dotProduct h (G.col l) ≠ 0; rw [dotProduct_comm]

/-- Feasibility of a column-multiplicity assignment `m : NonzeroVec F k → ℕ` for `ILP(T)`. -/
def IsILPFeasible (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) (m : NonzeroVec F k → ℕ) : Prop :=
  ∀ h : NormRep F k, T (leadIdx h) ≤ ∑ v : NonzeroVec F k with dotProduct v.1 h.1 ≠ 0, m v
/-- Definitional expansion of `IsILPFeasible`. -/
theorem isILPFeasible_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) (m : NonzeroVec F k → ℕ) :
    IsILPFeasible F T m =
      (∀ h : NormRep F k,
        T (leadIdx h) ≤ ∑ v : NonzeroVec F k with dotProduct v.1 h.1 ≠ 0, m v) := by rfl
/-- Characterization of `IsILPFeasible` via hyperplane constraints. -/
@[simp] theorem isILPFeasible_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin k → ℕ} {m : NonzeroVec F k → ℕ} :
    IsILPFeasible F T m ↔
      ∀ h : NormRep F k,
        T (leadIdx h) ≤ ∑ v : NonzeroVec F k with dotProduct v.1 h.1 ≠ 0, m v := Iff.rfl

/-- Every demand vector `T` admits a feasible multiplicity assignment for `ILP(T)`. -/
theorem exists_isILPFeasible (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) : ∃ m : NonzeroVec F k → ℕ, IsILPFeasible F T m := by
  refine ⟨fun _ ↦ ∑ j : Fin k, T j, fun h ↦ ?_⟩
  let e : NonzeroVec F k := ⟨Pi.single (leadIdx h) (1 : F),
    fun h0 ↦ one_ne_zero (α := F) (by simpa using congr_fun h0 (leadIdx h))⟩
  have he : e ∈ Finset.univ.filter (fun v : NonzeroVec F k ↦ dotProduct v.1 h.1 ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [e]⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (leadIdx h))).trans
    (Finset.single_le_sum (f := fun _ : NonzeroVec F k ↦ ∑ j : Fin k, T j)
      (fun _ _ ↦ Nat.zero_le _) he)

/-- Objective function `∑_{v ≠ 0} m(v)` of `ILP(T)`. -/
def ilpObj {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) : ℕ := ∑ v : NonzeroVec F k, m v
/-- Unapplied definitional form of `ilpObj`. -/
theorem ilpObj_def {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ} :
    ilpObj (F := F) (k := k) = fun m ↦ ∑ v : NonzeroVec F k, m v := by rfl
/-- Applied definitional form of `ilpObj`. -/
@[simp] theorem ilpObj_apply {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {k : ℕ}
    (m : NonzeroVec F k → ℕ) : ilpObj m = ∑ v : NonzeroVec F k, m v := by rfl

/-- Optimal objective value `μ(T)` of the integer linear program `ILP(T)`. -/
noncomputable def ilpOpt (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) : ℕ := sInf (ilpObj '' {m : NonzeroVec F k → ℕ | IsILPFeasible F T m})
/-- Definitional form of `ilpOpt`. -/
theorem ilpOpt_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ} (T : Fin k → ℕ) :
    ilpOpt F T = sInf (ilpObj '' {m : NonzeroVec F k → ℕ | IsILPFeasible F T m}) := by rfl

/-- Every feasible assignment upper-bounds `ilpOpt F T`. -/
theorem ilpOpt_le_of_isILPFeasible {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin k → ℕ} {m : NonzeroVec F k → ℕ} (hm : IsILPFeasible F T m) :
    ilpOpt F T ≤ ilpObj m := Nat.sInf_le ⟨m, hm, rfl⟩

/-- The minimum `ilpOpt F T` is attained by an explicit feasible multiplicity assignment. -/
theorem exists_isILPFeasible_ilpObj_eq_ilpOpt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (T : Fin k → ℕ) :
    ∃ m : NonzeroVec F k → ℕ, IsILPFeasible F T m ∧ ilpObj m = ilpOpt F T := by
  obtain ⟨m₀, hm₀⟩ := exists_isILPFeasible F T
  obtain ⟨m, hm, hobj⟩ := Nat.sInf_mem (⟨ilpObj m₀, m₀, hm₀, rfl⟩ :
    (ilpObj '' {m : NonzeroVec F k → ℕ | IsILPFeasible F T m}).Nonempty)
  exact ⟨m, hm, hobj⟩

/-- `n ≤ ilpOpt F T` holds if and only if `n ≤ ilpObj m` for every feasible `m`. -/
theorem le_ilpOpt_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T : Fin k → ℕ} {n : ℕ} :
    n ≤ ilpOpt F T ↔ ∀ m : NonzeroVec F k → ℕ, IsILPFeasible F T m → n ≤ ilpObj m := by
  refine ⟨fun hn _ hm ↦ hn.trans (ilpOpt_le_of_isILPFeasible hm), fun hall ↦ ?_⟩
  obtain ⟨m, hm, hobj⟩ := exists_isILPFeasible_ilpObj_eq_ilpOpt F T
  exact hobj ▸ hall m hm

/-- `ilpOpt F T` is monotone with respect to pointwise order on `T`. -/
theorem ilpOpt_mono {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {T₁ T₂ : Fin k → ℕ} (hT : T₁ ≤ T₂) : ilpOpt F T₁ ≤ ilpOpt F T₂ :=
  le_ilpOpt_iff.mpr fun _ hm ↦ ilpOpt_le_of_isILPFeasible fun h ↦ (hT (leadIdx h)).trans (hm h)

/-- In dimension `1`, `ilpOpt F T = T 0`. -/
@[simp] theorem ilpOpt_fin_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (T : Fin 1 → ℕ) : ilpOpt F T = T 0 := by
  apply le_antisymm
  · let e : NonzeroVec F 1 := ⟨![1], by simp⟩
    have hfeas : IsILPFeasible F T (Pi.single e (T 0)) := fun h ↦ by
      have h0 : leadIdx h = 0 := Subsingleton.elim _ _
      have hh0 : h.1 0 = 1 := h0 ▸ val_apply_leadIdx h
      have he : e ∈ Finset.univ.filter (fun v : NonzeroVec F 1 ↦ dotProduct v.1 h.1 ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [e, dotProduct, hh0]⟩
      rw [h0]
      simpa [e] using Finset.single_le_sum (f := Pi.single e (T 0)) (fun _ _ ↦ Nat.zero_le _) he
    simpa [ilpObj_apply] using ilpOpt_le_of_isILPFeasible hfeas
  · rw [le_ilpOpt_iff]; intro m hm
    let h₀ : NormRep F 1 := ⟨![1], ⟨0, rfl, fun i hi ↦ (Fin.not_lt_zero i hi).elim⟩⟩
    have hle := hm h₀; rw [Subsingleton.elim (leadIdx h₀) 0] at hle
    exact hle.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)

/-! ### Explicit binary two-dimensional ILP (`q = 2`, `k = 2`) -/

/-- The nonzero binary vector `(1, 0)` in `NonzeroVec (ZMod 2) 2`. -/
def nonzeroVec10 : NonzeroVec (ZMod 2) 2 := ⟨![1, 0], by decide⟩
/-- The nonzero binary vector `(0, 1)` in `NonzeroVec (ZMod 2) 2`. -/
def nonzeroVec01 : NonzeroVec (ZMod 2) 2 := ⟨![0, 1], by decide⟩
/-- The nonzero binary vector `(1, 1)` in `NonzeroVec (ZMod 2) 2`. -/
def nonzeroVec11 : NonzeroVec (ZMod 2) 2 := ⟨![1, 1], by decide⟩
/-- Underlying vector of `nonzeroVec10`. -/
@[simp] theorem val_nonzeroVec10 : nonzeroVec10.1 = ![1, 0] := by rfl
/-- Underlying vector of `nonzeroVec01`. -/
@[simp] theorem val_nonzeroVec01 : nonzeroVec01.1 = ![0, 1] := by rfl
/-- Underlying vector of `nonzeroVec11`. -/
@[simp] theorem val_nonzeroVec11 : nonzeroVec11.1 = ![1, 1] := by rfl

private lemma ilpObj_zmod_two_fin_two (m : NonzeroVec (ZMod 2) 2 → ℕ) :
    ilpObj m = m nonzeroVec10 + m nonzeroVec01 + m nonzeroVec11 := by
  rw [ilpObj_apply, (by decide : (Finset.univ : Finset (NonzeroVec (ZMod 2) 2)) =
    {nonzeroVec10, nonzeroVec01, nonzeroVec11}), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Explicit characterization of `IsILPFeasible (ZMod 2) T m` for `k = 2` via the three
hyperplanes `(1, 0)⊥`, `(0, 1)⊥`, and `(1, 1)⊥`. -/
theorem isILPFeasible_zmod_two_fin_two_iff (T : Fin 2 → ℕ) (m : NonzeroVec (ZMod 2) 2 → ℕ) :
    IsILPFeasible (ZMod 2) T m ↔
      T 0 ≤ m nonzeroVec10 + m nonzeroVec11 ∧
      T 1 ≤ m nonzeroVec01 + m nonzeroVec11 ∧
      T 0 ≤ m nonzeroVec10 + m nonzeroVec01 := by
  let h₁₀ : NormRep (ZMod 2) 2 := ⟨![1, 0], by decide⟩
  let h₀₁ : NormRep (ZMod 2) 2 := ⟨![0, 1], by decide⟩
  let h₁₁ : NormRep (ZMod 2) 2 := ⟨![1, 1], by decide⟩
  have hl₁₀ : leadIdx h₁₀ = 0 := (leadIdx_eq_iff _ _).mpr (by decide)
  have hl₀₁ : leadIdx h₀₁ = 1 := (leadIdx_eq_iff _ _).mpr (by decide)
  have hl₁₁ : leadIdx h₁₁ = 0 := (leadIdx_eq_iff _ _).mpr (by decide)
  have hf₁₀ : Finset.univ.filter (fun v : NonzeroVec (ZMod 2) 2 ↦ dotProduct v.1 h₁₀.1 ≠ 0) =
      {nonzeroVec10, nonzeroVec11} := by decide
  have hf₀₁ : Finset.univ.filter (fun v : NonzeroVec (ZMod 2) 2 ↦ dotProduct v.1 h₀₁.1 ≠ 0) =
      {nonzeroVec01, nonzeroVec11} := by decide
  have hf₁₁ : Finset.univ.filter (fun v : NonzeroVec (ZMod 2) 2 ↦ dotProduct v.1 h₁₁.1 ≠ 0) =
      {nonzeroVec10, nonzeroVec01} := by decide
  refine ⟨fun hm ↦ ?_, fun ⟨c1, c2, c3⟩ h ↦ ?_⟩
  · have c1 := hm h₁₀; rw [hl₁₀, hf₁₀, Finset.sum_pair (by decide)] at c1
    have c2 := hm h₀₁; rw [hl₀₁, hf₀₁, Finset.sum_pair (by decide)] at c2
    have c3 := hm h₁₁; rw [hl₁₁, hf₁₁, Finset.sum_pair (by decide)] at c3
    exact ⟨c1, c2, c3⟩
  · rcases (by revert h; decide : h = h₁₀ ∨ h = h₀₁ ∨ h = h₁₁) with rfl | rfl | rfl
    · rwa [hl₁₀, hf₁₀, Finset.sum_pair (by decide)]
    · rwa [hl₀₁, hf₀₁, Finset.sum_pair (by decide)]
    · rwa [hl₁₁, hf₁₁, Finset.sum_pair (by decide)]

/-- For `q = 2` and `k = 2` with `T 0 ≥ T 1`, `ilpOpt (ZMod 2) T = T 0 + (T 1 + 1) / 2`. -/
theorem ilpOpt_zmod_two_fin_two {T : Fin 2 → ℕ} (hT : Antitone T) :
    ilpOpt (ZMod 2) T = T 0 + (T 1 + 1) / 2 := by
  have hT01 : T 1 ≤ T 0 := hT (by decide : (0 : Fin 2) ≤ 1)
  apply le_antisymm
  · let m : NonzeroVec (ZMod 2) 2 → ℕ := fun v ↦
      if v = nonzeroVec10 then T 0 - T 1 / 2
      else if v = nonzeroVec01 then (T 1 + 1) / 2 else T 1 / 2
    have hm10 : m nonzeroVec10 = T 0 - T 1 / 2 := by simp [m]
    have hm01 : m nonzeroVec01 = (T 1 + 1) / 2 := by
      simp [m, (by decide : nonzeroVec01 ≠ nonzeroVec10)]
    have hm11 : m nonzeroVec11 = T 1 / 2 := by
      simp [m, (by decide : nonzeroVec11 ≠ nonzeroVec10),
        (by decide : nonzeroVec11 ≠ nonzeroVec01)]
    have hfeas : IsILPFeasible (ZMod 2) T m := by
      rw [isILPFeasible_zmod_two_fin_two_iff, hm10, hm01, hm11]; omega
    have hle := ilpOpt_le_of_isILPFeasible hfeas
    rw [ilpObj_zmod_two_fin_two, hm10, hm01, hm11] at hle; omega
  · rw [le_ilpOpt_iff]; intro m hm
    rw [isILPFeasible_zmod_two_fin_two_iff] at hm; rw [ilpObj_zmod_two_fin_two]; omega

/-! ### Fractional averaging lower bound for `ilpOpt` -/

/-- Polynomial-cleared averaging bound over all hyperplanes:
`∑ j, T j * |F| ^ (k - 1 - j) ≤ |F| ^ (k - 1) * ilpObj m` for every feasible `m`. -/
theorem sum_mul_pow_le_pow_mul_ilpObj (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {T : Fin k → ℕ} {m : NonzeroVec F k → ℕ} (hm : IsILPFeasible F T m) :
    ∑ j : Fin k, T j * Fintype.card F ^ (k - 1 - (j : ℕ)) ≤
      Fintype.card F ^ (k - 1) * ilpObj m := by
  have hLHS : ∑ j : Fin k, T j * Fintype.card F ^ (k - 1 - (j : ℕ)) =
      ∑ h : NormRep F k, T (leadIdx h) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := leadIdx) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2]),
      Finset.sum_const, smul_eq_mul, card_normRep_filter_leadIdx, mul_comm]
  have hRHS : (∑ h : NormRep F k, ∑ v : NonzeroVec F k with dotProduct v.1 h.1 ≠ 0, m v) =
      Fintype.card F ^ (k - 1) * ilpObj m := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have hinner : ∀ v : NonzeroVec F k,
        (∑ h : NormRep F k, if dotProduct v.1 h.1 ≠ 0 then m v else 0) =
          Fintype.card F ^ (k - 1) * m v := fun v ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        card_normRep_dotProduct_ne_zero v.2]
    simp_rw [hinner]; rw [← Finset.mul_sum, ilpObj_apply]
  exact (hLHS.trans_le (Finset.sum_le_sum fun h _ ↦ hm h)).trans_eq hRHS

/-- Fractional averaging lower bound `∑ j, T j / |F| ^ j ≤ μ(T)` for `ilpOpt F T`. -/
theorem sum_div_pow_le_ilpOpt (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (T : Fin k → ℕ) :
    (∑ j : Fin k, (T j : ℚ) / (Fintype.card F : ℚ) ^ (j : ℕ)) ≤ (ilpOpt F T : ℚ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨m, hm, hobj⟩ := exists_isILPFeasible_ilpObj_eq_ilpOpt F T
    have hrat : (∑ j : Fin k, (T j : ℚ) * (Fintype.card F : ℚ) ^ (k - 1 - (j : ℕ))) ≤
        (Fintype.card F : ℚ) ^ (k - 1) * (ilpOpt F T : ℚ) := by
      exact_mod_cast hobj ▸ sum_mul_pow_le_pow_mul_ilpObj F hm
    have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos (α := F)
    have hmul : (∑ j : Fin k, (T j : ℚ) / (Fintype.card F : ℚ) ^ (j : ℕ)) *
        (Fintype.card F : ℚ) ^ (k - 1) =
        ∑ j : Fin k, (T j : ℚ) * (Fintype.card F : ℚ) ^ (k - 1 - (j : ℕ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (Fintype.card F : ℚ) ^ (k - 1) =
          (Fintype.card F : ℚ) ^ (j : ℕ) * (Fintype.card F : ℚ) ^ (k - 1 - (j : ℕ)) := by
        rw [← pow_add, show (j : ℕ) + (k - 1 - (j : ℕ)) = k - 1 by have := j.isLt; omega]
      rw [hpow, div_mul_eq_mul_div, ← mul_assoc, mul_comm (T j : ℚ), mul_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hq_pos.ne')]
    exact le_of_mul_le_mul_right (hmul.trans_le (hrat.trans_eq (mul_comm _ _)))
      (pow_pos hq_pos _)

end Papers.arxiv_2407_18124
