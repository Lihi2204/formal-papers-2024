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

public import PaperLib.InformationTheory.Coding.ServiceRate.Region
public import PaperLib.InformationTheory.Coding.UnequalErrorProtection
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases

/-!
# PIR Codes, Unequal Error Protection, and Unequal-Data-Demand PIR Codes

Linear encoders, private information retrieval (PIR) codes, unequal error protection (UEP)
separation examples, unequal-data-demand (UDD) `T`-PIR codes, the coordinatewise separation
distance bound, and the UEP-based Griesmer bound for linear UDD PIR codes under standard Lean
axioms.

## Main definitions and results

* `injective_vecMul_iff_linearIndependent_row`, `range_vecMul_eq_iff_isGeneratorMatrix`,
  `exists_isGeneratorMatrix_of_linearEncoder`: generator matrices and linear encoders `· ᵥ* G`.
* `IsEncoderRecoverySet`, `IsPIRCode`, `IsLinearPIR`,
  `isEncoderRecoverySet_vecMul_iff_isRecoverySet`, `isLinearPIR_iff_isRecoverySet`: encoder
  recovery sets, `t`-PIR codes, and Lipmaa–Skachek equivalence with `TauCeti.IsRecoverySet`.
* `exampleGenMatrix`, `isLinearPIR_exampleGenMatrix_two`,
  `not_isLinearPIR_exampleGenMatrix_three`, `repEncoder`, `matrixSepVec_exampleGenMatrix`,
  `five_le_card_of_sepVec_three_two`, `exampleCode`, `greedyAscendingExampleMatrix`,
  `not_exampleGenMatrix_sepVec_le_greedyAscending`,
  `not_exists_unconditional_optimal_isGeneratorMatrix_exampleCode`,
  `matrixSepVec_le_exampleGenMatrix_of_antitone`: the `[4, 2, 2]_2` example, length-`5`
  concatenation bound, and Dunning–Robbins row-ordering analysis with antitone repair.
* `IsUDDPIRCode`, `IsLinearUDDPIR`, `isUDDPIRCode_concatEncoder`,
  `isLinearUDDPIR_exampleGenMatrix`, `five_le_card_of_isPIRCode_three_two`, `udd_pir_le_sepVec`,
  `udd_pir_le_sepVec_of_antitone`, `pir_le_hammingMinDist`, `udd_pir_griesmer_via_uep`,
  `udd_pir_griesmer_general`: UDD `T`-PIR codes, separation bound, and UEP-based Griesmer bound.

## Source correspondence

* `arXiv:2407.18124v1`, Sections 2–3: linear encoders, Definition 3.1, Lipmaa–Skachek
  column-span equivalence, Example 3.2 (Equation (1)).
* `arXiv:2407.18124v1`, Sections 4–6: Equation (2), Example 4.1, Section 4 optimal-basis
  row-ordering analysis, Definition 5.1, Example 5.2, Theorem 6.1, Theorem 6.2 (Equation (3)).
-/

public section

namespace Papers.arxiv_2407_18124

open Function TauCeti
open PaperLib.CodingTheory
open scoped Matrix

/-! ### Linear encoders and generator matrices -/

private lemma vecMul_eq_sum_row {κ ι F : Type*} [Semiring F] [Fintype κ]
    (a : κ → F) (G : Matrix κ ι F) : a ᵥ* G = ∑ j : κ, a j • G.row j := by
  ext i; simp [Matrix.vecMul, dotProduct, Matrix.row_apply]

/-- `a ↦ a ᵥ* G` is injective if and only if the rows of `G` are linearly independent. -/
theorem injective_vecMul_iff_linearIndependent_row {κ ι F : Type*} [Ring F] [Fintype κ]
    (G : Matrix κ ι F) :
    Function.Injective (fun a : κ → F ↦ a ᵥ* G) ↔ LinearIndependent F G.row := by
  rw [Fintype.linearIndependent_iff]; refine ⟨fun hinj g hg ↦ ?_, fun hli a b hab ↦ ?_⟩
  · have h0 : g ᵥ* G = (0 : κ → F) ᵥ* G := by rw [vecMul_eq_sum_row, hg, Matrix.zero_vecMul]
    exact fun j ↦ congrFun (hinj h0) j
  · dsimp only at hab
    have hsub : ∑ j : κ, (a - b) j • G.row j = 0 := by
      rw [← vecMul_eq_sum_row, Matrix.sub_vecMul, hab, sub_self]
    ext j; exact sub_eq_zero.mp (hli (a - b) hsub j)

/-- `Set.range (· ᵥ* G) = C` holds if and only if `G` is a generator matrix for `C`. -/
theorem range_vecMul_eq_iff_isGeneratorMatrix {κ ι F : Type*} [Field F] [Fintype κ]
    (C : LinearCode F ι) (G : Matrix κ ι F) :
    Set.range (fun a : κ → F ↦ a ᵥ* G) = (C : Set (ι → F)) ↔ C.IsGeneratorMatrix G := by
  rw [LinearCode.isGeneratorMatrix_def, ← SetLike.coe_set_eq (p := G.generatedBy) (q := C)]
  suffices Set.range (fun a : κ → F ↦ a ᵥ* G) = (G.generatedBy : Set (ι → F)) by rw [this]
  ext x; exact Matrix.mem_generatedBy_iff.symm

/-- Every injective linear encoder `(κ → F) →ₗ[F] (ι → F)` onto `C` is `· ᵥ* G` for a
full-row-rank generator matrix `G` of `C`. -/
theorem exists_isGeneratorMatrix_of_linearEncoder {κ ι F : Type*} [Field F] [Fintype κ]
    (C : LinearCode F ι) (ε : (κ → F) →ₗ[F] (ι → F)) (hinj : Function.Injective ε)
    (hrange : Set.range ε = (C : Set (ι → F))) :
    ∃ G : Matrix κ ι F, C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
      ∀ a : κ → F, ε a = a ᵥ* G := by
  classical
  let G : Matrix κ ι F := Matrix.of fun j ↦ ε (Pi.single j 1)
  have hmul : ∀ a : κ → F, ε a = a ᵥ* G := fun a ↦ by
    have ha : a = ∑ j : κ, a j • Pi.single j (1 : F) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [ha]
    rw [map_sum, vecMul_eq_sum_row]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
  have hfun : (ε : (κ → F) → (ι → F)) = fun a ↦ a ᵥ* G := funext hmul
  exact ⟨G, (range_vecMul_eq_iff_isGeneratorMatrix C G).mp (hfun ▸ hrange),
    (injective_vecMul_iff_linearIndependent_row G).mp (hfun ▸ hinj), hmul⟩

/-! ### PIR codes and the Lipmaa–Skachek column-span equivalence -/

section PIR

variable {κ ι α : Type*}

/-- `I : Finset ι` recovers symbol `j` under `ε` if `ε a` on `I` uniquely determines `a j`. -/
def IsEncoderRecoverySet (ε : (κ → α) → (ι → α)) (j : κ) (I : Finset ι) : Prop :=
  ∀ a a' : κ → α, (∀ i ∈ I, ε a i = ε a' i) → a j = a' j
/-- Unapplied definition of `IsEncoderRecoverySet`. -/
theorem isEncoderRecoverySet_def (ε : (κ → α) → (ι → α)) (j : κ) (I : Finset ι) :
    IsEncoderRecoverySet ε j I = (∀ a a' : κ → α, (∀ i ∈ I, ε a i = ε a' i) → a j = a' j) :=
  by rfl
/-- Characterization of `IsEncoderRecoverySet` via unique symbol determination from `I`. -/
@[simp] theorem isEncoderRecoverySet_iff {ε : (κ → α) → (ι → α)} {j : κ} {I : Finset ι} :
    IsEncoderRecoverySet ε j I ↔ ∀ a a' : κ → α, (∀ i ∈ I, ε a i = ε a' i) → a j = a' j :=
  by rfl
/-- Encoder recovery sets are upward-closed under subset inclusion. -/
theorem IsEncoderRecoverySet.mono {ε : (κ → α) → (ι → α)} {j : κ} {I₁ I₂ : Finset ι}
    (hsub : I₁ ⊆ I₂) (hI₁ : IsEncoderRecoverySet ε j I₁) : IsEncoderRecoverySet ε j I₂ :=
  fun a a' h ↦ hI₁ a a' fun i hi ↦ h i (hsub hi)
/-- Over a nontrivial alphabet, every encoder recovery set is nonempty. -/
theorem IsEncoderRecoverySet.nonempty [Nontrivial α] {ε : (κ → α) → (ι → α)} {j : κ}
    {I : Finset ι} (hI : IsEncoderRecoverySet ε j I) : I.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨b, b', hbb'⟩ := exists_pair_ne α
  exact hbb' (hI (fun _ ↦ b) (fun _ ↦ b') (by simp [h]))

private lemma card_le_of_disjoint_recovery [Fintype ι] [Nontrivial α] {ε : (κ → α) → (ι → α)}
    {j : κ} {m : ℕ} {R : Fin m → Finset ι} (hdisj : Pairwise (Function.onFun Disjoint R))
    (hR : ∀ r : Fin m, IsEncoderRecoverySet ε j (R r)) : m ≤ Fintype.card ι := by
  classical
  calc m = ∑ _r : Fin m, 1 := by simp
    _ ≤ ∑ r : Fin m, (R r).card :=
        Finset.sum_le_sum fun r _ ↦ Finset.card_pos.mpr (hR r).nonempty
    _ = (Finset.univ.biUnion R).card := (Finset.card_biUnion fun _ _ _ _ hne ↦ hdisj hne).symm
    _ ≤ Fintype.card ι := Finset.card_le_univ _

/-- Over a nonempty alphabet, `IsEncoderRecoverySet ε j I` holds iff a decoder `(I → α) → α`
recovers `a j` from the restriction of `ε a` to `I`. -/
theorem isEncoderRecoverySet_iff_exists_decoder [Nonempty α] {ε : (κ → α) → (ι → α)} {j : κ}
    {I : Finset ι} : IsEncoderRecoverySet ε j I ↔
      ∃ dec : (I → α) → α, ∀ a : κ → α, dec (fun i : I ↦ ε a i.1) = a j := by
  classical
  refine ⟨fun hI ↦ ⟨fun y ↦ if hy : ∃ a : κ → α, (fun i : I ↦ ε a i.1) = y then hy.choose j
      else Classical.arbitrary α, fun a ↦ ?_⟩, fun ⟨dec, hdec⟩ a a' h ↦ ?_⟩
  · dsimp only; split_ifs with hex
    · exact hI hex.choose a fun i hi ↦ congrFun hex.choose_spec ⟨i, hi⟩
    · exact False.elim (hex ⟨a, rfl⟩)
  · rw [← hdec a, ← hdec a']; congr 1; ext ⟨i, hi⟩; exact h i hi

/-- `ε` is a `t`-PIR code if every symbol `j : κ` admits `t` pairwise disjoint recovery sets. -/
def IsPIRCode (ε : (κ → α) → (ι → α)) (t : ℕ) : Prop :=
  ∀ j : κ, ∃ R : Fin t → Finset ι, Pairwise (Function.onFun Disjoint R) ∧
    ∀ r : Fin t, IsEncoderRecoverySet ε j (R r)
/-- Unapplied definition of `IsPIRCode`. -/
theorem isPIRCode_def (ε : (κ → α) → (ι → α)) (t : ℕ) : IsPIRCode ε t =
    (∀ j : κ, ∃ R : Fin t → Finset ι, Pairwise (Function.onFun Disjoint R) ∧
      ∀ r : Fin t, IsEncoderRecoverySet ε j (R r)) := by rfl
/-- Characterization of `IsPIRCode`. -/
@[simp] theorem isPIRCode_iff {ε : (κ → α) → (ι → α)} {t : ℕ} : IsPIRCode ε t ↔
    ∀ j : κ, ∃ R : Fin t → Finset ι, Pairwise (Function.onFun Disjoint R) ∧
      ∀ r : Fin t, IsEncoderRecoverySet ε j (R r) := by rfl
/-- Every `t`-PIR encoder with `1 ≤ t` is injective. -/
theorem IsPIRCode.injective {ε : (κ → α) → (ι → α)} {t : ℕ} (ht : 1 ≤ t)
    (hpir : IsPIRCode ε t) : Function.Injective ε := fun a a' h ↦ by
  ext j; obtain ⟨R, -, hR⟩ := hpir j; exact hR ⟨0, ht⟩ a a' fun i _ ↦ congrFun h i
/-- Antitonicity of `IsPIRCode` in the demand multiplicity `t`. -/
theorem IsPIRCode.anti {ε : (κ → α) → (ι → α)} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hpir : IsPIRCode ε t₂) : IsPIRCode ε t₁ := fun j ↦ by
  obtain ⟨R, hdisj, hR⟩ := hpir j
  exact ⟨fun r ↦ R (Fin.castLE ht r), fun _ _ hne ↦ hdisj ((Fin.castLE_injective ht).ne hne),
    fun r ↦ hR (Fin.castLE ht r)⟩
/-- Over a nontrivial alphabet and nonempty message set, `t ≤ |ι|` for any `t`-PIR code. -/
theorem card_le_of_isPIRCode [Nonempty κ] [Fintype ι] [Nontrivial α] {ε : (κ → α) → (ι → α)}
    {t : ℕ} (hpir : IsPIRCode ε t) : t ≤ Fintype.card ι := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›; obtain ⟨R, hdisj, hR⟩ := hpir j₀
  exact card_le_of_disjoint_recovery hdisj hR

end PIR

/-- `G : Matrix κ ι F` generates a linear `t`-PIR code if `a ↦ a ᵥ* G` is `t`-PIR. -/
def IsLinearPIR {κ ι F : Type*} [Semiring F] [Fintype κ] (G : Matrix κ ι F) (t : ℕ) : Prop :=
  IsPIRCode (fun a : κ → F ↦ a ᵥ* G) t
/-- Unapplied definition of `IsLinearPIR`. -/
theorem isLinearPIR_def {κ ι F : Type*} [Semiring F] [Fintype κ] (G : Matrix κ ι F) (t : ℕ) :
    IsLinearPIR G t = IsPIRCode (fun a : κ → F ↦ a ᵥ* G) t := by rfl
/-- `IsLinearPIR G t` unfolds to `IsPIRCode (fun a ↦ a ᵥ* G) t`. -/
@[simp] theorem isLinearPIR_iff_isPIRCode {κ ι F : Type*} [Semiring F] [Fintype κ]
    {G : Matrix κ ι F} {t : ℕ} :
    IsLinearPIR G t ↔ IsPIRCode (fun a : κ → F ↦ a ᵥ* G) t := by rfl

/-- Lipmaa–Skachek equivalence: for `a ↦ a ᵥ* G` over a field `F`, `I` recovers symbol `j` if
and only if `IsRecoverySet G j I` holds. -/
theorem isEncoderRecoverySet_vecMul_iff_isRecoverySet {κ ι F : Type*} [Field F] [Fintype κ]
    (G : Matrix κ ι F) (j : κ) (I : Finset ι) :
    IsEncoderRecoverySet (fun a : κ → F ↦ a ᵥ* G) j I ↔ IsRecoverySet G j I := by
  classical
  refine ⟨fun hrec ↦ ?_, fun hspan a a' hI ↦ ?_⟩
  · by_contra hnot; rw [isRecoverySet_iff] at hnot
    let W : Submodule F (κ → F) := Submodule.span F (G.col '' (I : Set ι))
    have hq_ne : W.mkQ (Pi.single j 1) ≠ 0 := by
      rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let B := Module.Basis.ofVectorSpace F ((κ → F) ⧸ W)
    obtain ⟨b, hb⟩ := Finsupp.ne_iff.mp (B.repr.map_ne_zero_iff.mpr hq_ne)
    let φ : (κ → F) →ₗ[F] F := ((Finsupp.lapply b).comp B.repr.toLinearMap).comp W.mkQ
    let a : κ → F := fun r ↦ φ (Pi.single r 1)
    have hdot : ∀ v : κ → F, a ⬝ᵥ v = φ v := fun v ↦ by
      have hv : v = ∑ r : κ, v r • Pi.single r (1 : F) := by ext r; simp [Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum, dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have haI : ∀ i ∈ I, (a ᵥ* G) i = ((0 : κ → F) ᵥ* G) i := fun i hi ↦ by
      have hmk0 : W.mkQ (G.col i) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr
        (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
      change a ⬝ᵥ G.col i = ((0 : κ → F) ᵥ* G) i
      rw [hdot, Matrix.zero_vecMul, Pi.zero_apply]; simp [φ, hmk0]
    exact hb (by simpa [a, φ] using hrec a 0 haI)
  · obtain ⟨c, hc⟩ := isRecoverySet_iff_exists_sum_smul.mp hspan
    have hproj : ∀ b : κ → F, b j = ∑ i ∈ I, c i * (b ᵥ* G) i := fun b ↦ by
      calc b j = b ⬝ᵥ Pi.single j (1 : F) := by simp
        _ = b ⬝ᵥ ∑ i ∈ I, c i • G.col i := by rw [hc]
        _ = ∑ i ∈ I, c i * (b ᵥ* G) i := by
            rw [dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
              Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hproj a, hproj a']
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hi' : (a ᵥ* G) i = (a' ᵥ* G) i := hI i hi; rw [hi']

/-- Column-span characterization of `IsLinearPIR` over a field via `IsRecoverySet`. -/
theorem isLinearPIR_iff_isRecoverySet {κ ι F : Type*} [Field F] [Fintype κ] {G : Matrix κ ι F}
    {t : ℕ} : IsLinearPIR G t ↔ ∀ j : κ, ∃ R : Fin t → Finset ι,
      Pairwise (Function.onFun Disjoint R) ∧
      ∀ r : Fin t, IsRecoverySet G j (R r) := by
  simp_rw [isLinearPIR_iff_isPIRCode, isPIRCode_iff,
    isEncoderRecoverySet_vecMul_iff_isRecoverySet]

/-- Any matrix generating a linear `t`-PIR code with `1 ≤ t` has linearly independent rows. -/
theorem linearIndependent_row_of_isLinearPIR {κ ι F : Type*} [Ring F] [Fintype κ]
    {G : Matrix κ ι F} {t : ℕ} (ht : 1 ≤ t) (hpir : IsLinearPIR G t) :
    LinearIndependent F G.row :=
  (injective_vecMul_iff_linearIndependent_row G).mp (hpir.injective ht)

/-! ### The `[4, 2, 2]_2` binary linear PIR example -/

/-- Binary `2 × 4` generator matrix with rows `(1, 0, 1, 1)` and `(0, 1, 1, 0)`. -/
def exampleGenMatrix : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 0]]
/-- Unapplied definition of `exampleGenMatrix`. -/
theorem exampleGenMatrix_def :
    exampleGenMatrix = Matrix.of ![![(1 : ZMod 2), 0, 1, 1], ![0, 1, 1, 0]] := by rfl
/-- The rows of `exampleGenMatrix` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_row_exampleGenMatrix :
    LinearIndependent (ZMod 2) exampleGenMatrix.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg j; rw [exampleGenMatrix_def] at hg
  fin_cases g <;> first | (fin_cases j <;> rfl) | (exfalso; revert hg; decide)
/-- Explicit recovery `(a ᵥ* exampleGenMatrix) 1 + (a ᵥ* exampleGenMatrix) 2 = a 0` via
`col 1 + col 2 = Pi.single 0 1`. -/
theorem vecMul_exampleGenMatrix_recover_zero (a : Fin 2 → ZMod 2) :
    (a ᵥ* exampleGenMatrix) 1 + (a ᵥ* exampleGenMatrix) 2 = a 0 ∧
      exampleGenMatrix.col 1 + exampleGenMatrix.col 2 = Pi.single 0 1 :=
  ⟨by rw [exampleGenMatrix_def]; fin_cases a <;> decide, by rw [exampleGenMatrix_def]; decide⟩
/-- Explicit recovery sets `{0}`, `{1, 2}`, and `{3}` for symbol `0` of `exampleGenMatrix`. -/
theorem isRecoverySet_exampleGenMatrix_zero :
    IsRecoverySet exampleGenMatrix 0 {0} ∧ IsRecoverySet exampleGenMatrix 0 {1, 2} ∧
      IsRecoverySet exampleGenMatrix 0 {3} := by
  refine ⟨isRecoverySet_of_sum_col_eq ?_, isRecoverySet_of_sum_col_eq ?_,
    isRecoverySet_of_sum_col_eq ?_⟩ <;> (rw [exampleGenMatrix_def]; decide)
/-- Explicit recovery sets `{1}` and `{0, 2}` for symbol `1` of `exampleGenMatrix`. -/
theorem isRecoverySet_exampleGenMatrix_one :
    IsRecoverySet exampleGenMatrix 1 {1} ∧ IsRecoverySet exampleGenMatrix 1 {0, 2} := by
  refine ⟨isRecoverySet_of_sum_col_eq ?_, isRecoverySet_of_sum_col_eq ?_⟩ <;>
    (rw [exampleGenMatrix_def]; decide)

/-- `exampleGenMatrix` generates a linear `2`-PIR code of length `4`. -/
theorem isLinearPIR_exampleGenMatrix_two : IsLinearPIR exampleGenMatrix 2 := by
  rw [isLinearPIR_iff_isRecoverySet]; intro j; fin_cases j
  · refine ⟨![{0}, {1, 2}], fun r₁ r₂ _ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> first | contradiction | decide, fun r ↦ ?_⟩
    fin_cases r <;> [exact isRecoverySet_exampleGenMatrix_zero.1;
      exact isRecoverySet_exampleGenMatrix_zero.2.1]
  · refine ⟨![{1}, {0, 2}], fun r₁ r₂ _ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> first | contradiction | decide, fun r ↦ ?_⟩
    fin_cases r <;> [exact isRecoverySet_exampleGenMatrix_one.1;
      exact isRecoverySet_exampleGenMatrix_one.2]

/-- Every recovery set for symbol `1` of `exampleGenMatrix` other than `{1}` has size `≥ 2`. -/
theorem two_le_card_of_isRecoverySet_exampleGenMatrix_one {I : Finset (Fin 4)}
    (hI : IsRecoverySet exampleGenMatrix 1 I) (hne : I ≠ {1}) : 2 ≤ I.card := by
  by_contra hlt; have hpos : 1 ≤ I.card := Finset.card_pos.mpr hI.nonempty
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
  obtain ⟨R', hsub, hsum⟩ := isRecoverySet_iff_exists_subset_sum_col_eq_zmod_two.mp hI
  rw [exampleGenMatrix_def] at hsum; clear hI hlt hpos; revert hne hsub hsum R' i; decide

/-- `exampleGenMatrix` does not generate a `3`-PIR code. -/
theorem not_isLinearPIR_exampleGenMatrix_three : ¬ IsLinearPIR exampleGenMatrix 3 := by
  intro hpir; obtain ⟨R, hdisj, hR⟩ := isLinearPIR_iff_isRecoverySet.mp hpir 1
  have hsum_le : ∑ r : Fin 3, (R r).card ≤ 4 :=
    (Finset.card_biUnion fun _ _ _ _ hne ↦ hdisj hne).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 4))
  have hnb : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → R r₁ = {1} → R r₂ ≠ {1} := fun r₁ r₂ hne h₁ h₂ ↦ by
    have hd : Disjoint (R r₁) (R r₂) := hdisj hne; rw [h₁, h₂] at hd
    exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self 1) (Finset.mem_singleton_self 1)
  have hc0 := Finset.card_pos.mpr (hR 0).nonempty
  have hc1 := Finset.card_pos.mpr (hR 1).nonempty
  have hc2 := Finset.card_pos.mpr (hR 2).nonempty
  rw [Fin.sum_univ_three] at hsum_le
  by_cases h0 : R 0 = {1}
  · have := two_le_card_of_isRecoverySet_exampleGenMatrix_one (hR 1) (hnb 0 1 (by decide) h0)
    have := two_le_card_of_isRecoverySet_exampleGenMatrix_one (hR 2) (hnb 0 2 (by decide) h0)
    omega
  · have := two_le_card_of_isRecoverySet_exampleGenMatrix_one (hR 0) h0
    by_cases h1 : R 1 = {1}
    · have := two_le_card_of_isRecoverySet_exampleGenMatrix_one (hR 2) (hnb 1 2 (by decide) h1)
      omega
    · have := two_le_card_of_isRecoverySet_exampleGenMatrix_one (hR 1) h1; omega

/-! ### UEP concatenation, repetition encoders, and Dunning–Robbins analysis -/

/-- Blockwise separation of `concatEncoder ε₁ ε₂` is bounded below by the component code
minimum distances `(Set.range ε₁).hammingMinDist` and `(Set.range ε₂).hammingMinDist`. -/
theorem hammingMinDist_le_sepVec_concatEncoder {κ₁ κ₂ ι₁ ι₂ α : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq α] [Nontrivial α]
    {ε₁ : (κ₁ → α) → (ι₁ → α)} {ε₂ : (κ₂ → α) → (ι₂ → α)}
    (hε₁ : Function.Injective ε₁) (hε₂ : Function.Injective ε₂) :
    (∀ j₁ : κ₁, (Set.range ε₁).hammingMinDist ≤ sepVec (concatEncoder ε₁ ε₂) (Sum.inl j₁)) ∧
      (∀ j₂ : κ₂, (Set.range ε₂).hammingMinDist ≤ sepVec (concatEncoder ε₁ ε₂) (Sum.inr j₂)) :=
  ⟨fun j₁ ↦ by rw [sepVec_concatEncoder_inl]; exact hammingMinDist_range_le_sepVec hε₁ j₁,
   fun j₂ ↦ by rw [sepVec_concatEncoder_inr]; exact hammingMinDist_range_le_sepVec hε₂ j₂⟩

/-- Canonical `1`-symbol repetition encoder copying `a 0` across every coordinate in `ι`. -/
def repEncoder (ι α : Type*) : (Fin 1 → α) → (ι → α) := fun a ↦ Function.const ι (a 0)
/-- Unapplied definition of `repEncoder`. -/
theorem repEncoder_def (ι α : Type*) :
    repEncoder ι α = fun a : Fin 1 → α ↦ Function.const ι (a 0) := by rfl
/-- Evaluation of `repEncoder` at coordinate `i : ι`. -/
@[simp] theorem repEncoder_apply (ι α : Type*) (a : Fin 1 → α) (i : ι) :
    repEncoder ι α a i = a 0 := by rfl
/-- On a nonempty index type `ι`, `repEncoder ι α` is injective. -/
theorem injective_repEncoder (ι α : Type*) [Nonempty ι] :
    Function.Injective (repEncoder ι α) := fun a a' h ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; ext j; fin_cases j; exact congrFun h i₀
/-- Over a semiring `R`, the range of `repEncoder ι R` equals `repetitionCode R ι`. -/
theorem range_repEncoder_eq_repetitionCode (ι R : Type*) [Semiring R] :
    Set.range (repEncoder ι R) = (repetitionCode R ι : Set (ι → R)) := by
  ext x; simp only [Set.mem_range, SetLike.mem_coe, mem_repetitionCode, repEncoder_def]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, ha⟩, fun ⟨b, hb⟩ ↦ ⟨fun _ ↦ b, hb⟩⟩
/-- Over a nontrivial alphabet, the separation of `repEncoder ι α` equals `Fintype.card ι`. -/
@[simp] theorem sepVec_repEncoder (ι α : Type*) [Fintype ι] [DecidableEq α] [Nontrivial α] :
    sepVec (repEncoder ι α) 0 = Fintype.card ι := by
  refine le_antisymm (sepVec_le_card _ _) (le_sepVec_iff.mpr fun a a' hne ↦ ?_)
  exact (by simp [hammingDist, hne] : hammingDist (repEncoder ι α a) (repEncoder ι α a') = _).ge
/-- On a finite coordinate set `ι`, `repEncoder ι α` is a `Fintype.card ι`-PIR code. -/
theorem isPIRCode_repEncoder (ι α : Type*) [Fintype ι] :
    IsPIRCode (repEncoder ι α) (Fintype.card ι) := fun j ↦ by
  fin_cases j; let e := (Fintype.equivFin ι).symm
  refine ⟨fun r ↦ {e r}, fun _ _ hne ↦ by simp [e.injective.ne hne], fun r _ _ h ↦ ?_⟩
  simpa using h (e r) (Finset.mem_singleton_self _)

/-- Concatenating length-`3` and length-`2` binary repetition encoders has length `5` and
separation `(3, 2)`. -/
theorem sepVec_concatEncoder_repEncoder_three_two :
    Fintype.card (Fin 3 ⊕ Fin 2) = 5 ∧
      sepVec (concatEncoder (repEncoder (Fin 3) (ZMod 2)) (repEncoder (Fin 2) (ZMod 2)))
        (Sum.inl 0) = 3 ∧
      sepVec (concatEncoder (repEncoder (Fin 3) (ZMod 2)) (repEncoder (Fin 2) (ZMod 2)))
        (Sum.inr 0) = 2 := by simp

/-- Any concatenation of two `1`-symbol encoders over a nontrivial alphabet realizing separation
at least `(3, 2)` requires blocklength at least `5`. -/
theorem five_le_card_of_sepVec_three_two {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq α] [Nontrivial α] {ε₁ : (Fin 1 → α) → (ι₁ → α)} {ε₂ : (Fin 1 → α) → (ι₂ → α)}
    (h₁ : 3 ≤ sepVec (concatEncoder ε₁ ε₂) (Sum.inl 0))
    (h₂ : 2 ≤ sepVec (concatEncoder ε₁ ε₂) (Sum.inr 0)) : 5 ≤ Fintype.card (ι₁ ⊕ ι₂) := by
  rw [sepVec_concatEncoder_inl] at h₁; rw [sepVec_concatEncoder_inr] at h₂
  rw [Fintype.card_sum]
  exact add_le_add (h₁.trans (sepVec_le_card ε₁ 0)) (h₂.trans (sepVec_le_card ε₂ 0))

/-- `exampleGenMatrix` realizes separation vector `![3, 2]` with blocklength `4`. -/
theorem matrixSepVec_exampleGenMatrix : matrixSepVec exampleGenMatrix = ![3, 2] := by
  ext j; fin_cases j
  · refine le_antisymm ((matrixSepVec_le_hammingNorm (G := exampleGenMatrix) (j := 0)
      (h := ![1, 0]) (by decide)).trans (by rw [exampleGenMatrix_def]; decide)) ?_
    rw [le_matrixSepVec_iff]; intro h hh; rw [exampleGenMatrix_def]
    fin_cases h <;> first | exact absurd rfl hh | decide
  · refine le_antisymm ((matrixSepVec_le_hammingNorm (G := exampleGenMatrix) (j := 1)
      (h := ![0, 1]) (by decide)).trans (by rw [exampleGenMatrix_def]; decide)) ?_
    rw [le_matrixSepVec_iff]; intro h hh; rw [exampleGenMatrix_def]
    fin_cases h <;> first | exact absurd rfl hh | decide

/-- The binary `[4, 2, 2]_2` linear code generated by `exampleGenMatrix`. -/
def exampleCode : LinearCode (ZMod 2) (Fin 4) := exampleGenMatrix.generatedBy
/-- Unapplied definition of `exampleCode`. -/
theorem exampleCode_def : exampleCode = exampleGenMatrix.generatedBy := by rfl

/-- Generator matrix of `exampleCode` constructed greedily in ascending weight order. -/
def greedyAscendingExampleMatrix : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0], ![1, 0, 1, 1]]
/-- Unapplied definition of `greedyAscendingExampleMatrix`. -/
theorem greedyAscendingExampleMatrix_def :
    greedyAscendingExampleMatrix = Matrix.of ![![(0 : ZMod 2), 1, 1, 0], ![1, 0, 1, 1]] :=
  by rfl
/-- `exampleGenMatrix` is obtained from `greedyAscendingExampleMatrix` by reversing rows. -/
theorem exampleGenMatrix_eq_submatrix_revPerm :
    exampleGenMatrix = greedyAscendingExampleMatrix.submatrix Fin.revPerm id := by
  rw [exampleGenMatrix_def, greedyAscendingExampleMatrix_def]; decide
/-- `greedyAscendingExampleMatrix` is a generator matrix for `exampleCode`. -/
theorem isGeneratorMatrix_greedyAscendingExampleMatrix :
    exampleCode.IsGeneratorMatrix greedyAscendingExampleMatrix := by
  rw [LinearCode.isGeneratorMatrix_def, exampleCode_def,
    Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]
  congr 1; ext x; refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, ?_⟩⟩ <;>
    (rw [← hj, exampleGenMatrix_eq_submatrix_revPerm]; ext i; fin_cases j <;> rfl)
/-- The rows of `greedyAscendingExampleMatrix` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_row_greedyAscendingExampleMatrix :
    LinearIndependent (ZMod 2) greedyAscendingExampleMatrix.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg j; rw [greedyAscendingExampleMatrix_def] at hg
  fin_cases g <;> first | (fin_cases j <;> rfl) | (exfalso; revert hg; decide)

/-- `greedyAscendingExampleMatrix` satisfies the ascending-weight greedy basis prescription on
`exampleCode`. -/
theorem greedyAscendingExampleMatrix_min_weight :
    (∀ c ∈ exampleCode, c ≠ 0 →
      hammingNorm (greedyAscendingExampleMatrix.row 0) ≤ hammingNorm c) ∧
    greedyAscendingExampleMatrix.row 1 ∉
      Submodule.span (ZMod 2) {greedyAscendingExampleMatrix.row 0} ∧
    (∀ c ∈ exampleCode, c ∉ Submodule.span (ZMod 2) {greedyAscendingExampleMatrix.row 0} →
      hammingNorm (greedyAscendingExampleMatrix.row 1) ≤ hammingNorm c) := by
  refine ⟨?_, by rw [Submodule.mem_span_singleton, greedyAscendingExampleMatrix_def]; decide,
    ?_⟩
  · intro c hc hne; rw [exampleCode_def, Matrix.mem_generatedBy_iff] at hc
    obtain ⟨a, rfl⟩ := hc; revert hne
    rw [exampleGenMatrix_def, greedyAscendingExampleMatrix_def]; revert a; decide
  · intro c hc hnot; rw [exampleCode_def, Matrix.mem_generatedBy_iff] at hc
    obtain ⟨a, rfl⟩ := hc; revert hnot
    rw [Submodule.mem_span_singleton, exampleGenMatrix_def, greedyAscendingExampleMatrix_def]
    revert a; decide

/-- `greedyAscendingExampleMatrix` has ascending separation vector `![2, 3]`. -/
theorem matrixSepVec_greedyAscendingExampleMatrix :
    matrixSepVec greedyAscendingExampleMatrix = ![2, 3] := by
  ext j; have hrev := matrixSepVec_submatrix_row_equiv
    greedyAscendingExampleMatrix Fin.revPerm j.rev
  rw [← exampleGenMatrix_eq_submatrix_revPerm, matrixSepVec_exampleGenMatrix] at hrev
  fin_cases j <;> simpa using hrev.symm
/-- `greedyAscendingExampleMatrix` fails to dominate `exampleGenMatrix` at coordinate `0`. -/
theorem not_exampleGenMatrix_sepVec_le_greedyAscending :
    ¬ (matrixSepVec exampleGenMatrix 0 ≤ matrixSepVec greedyAscendingExampleMatrix 0) := by
  rw [matrixSepVec_exampleGenMatrix, matrixSepVec_greedyAscendingExampleMatrix]; decide

/-- Counterexample to unordered optimal generator-matrix dominance on `exampleCode`. -/
theorem not_exists_unconditional_optimal_isGeneratorMatrix_exampleCode :
    ¬ ∃ G₀ : Matrix (Fin 2) (Fin 4) (ZMod 2),
        exampleCode.IsGeneratorMatrix G₀ ∧ LinearIndependent (ZMod 2) G₀.row ∧
        ∀ G : Matrix (Fin 2) (Fin 4) (ZMod 2),
          exampleCode.IsGeneratorMatrix G → LinearIndependent (ZMod 2) G.row →
          ∀ j : Fin 2, matrixSepVec G j ≤ matrixSepVec G₀ j := by
  rintro ⟨G₀, hG₀, -, hdom⟩
  have hgen_ex : exampleCode.IsGeneratorMatrix exampleGenMatrix := by
    rw [exampleCode_def]; exact Matrix.isGeneratorMatrix_generatedBy _
  have h0 : 3 ≤ matrixSepVec G₀ 0 := by
    have := hdom exampleGenMatrix hgen_ex linearIndependent_row_exampleGenMatrix 0
    rwa [matrixSepVec_exampleGenMatrix] at this
  have h1 : 3 ≤ matrixSepVec G₀ 1 := by
    have := hdom greedyAscendingExampleMatrix isGeneratorMatrix_greedyAscendingExampleMatrix
      linearIndependent_row_greedyAscendingExampleMatrix 1
    rwa [matrixSepVec_greedyAscendingExampleMatrix] at this
  have hmem : (![0, 1, 1, 0] : Fin 4 → ZMod 2) ∈ G₀.generatedBy := by
    rw [(LinearCode.isGeneratorMatrix_def _ _).mp hG₀, exampleCode_def,
      Matrix.mem_generatedBy_iff]
    exact ⟨![0, 1], by rw [exampleGenMatrix_def]; decide⟩
  obtain ⟨h, hh⟩ := Matrix.mem_generatedBy_iff.mp hmem
  have hwt : hammingNorm (h ᵥ* G₀) = 2 := by rw [hh]; decide
  by_cases hh0 : h 0 = 0
  · have hh1 : h 1 ≠ 0 := fun hh1 ↦ by
      have hzero : h = 0 := by ext j; fin_cases j <;> assumption
      rw [hzero, Matrix.zero_vecMul] at hh; exact absurd hh.symm (by decide)
    have := h1.trans (matrixSepVec_le_hammingNorm hh1); omega
  · have := h0.trans (matrixSepVec_le_hammingNorm hh0); omega

/-- `matrixSepVec exampleGenMatrix` is antitone. -/
theorem antitone_matrixSepVec_exampleGenMatrix : Antitone (matrixSepVec exampleGenMatrix) := by
  rw [matrixSepVec_exampleGenMatrix]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Sharp repair on `exampleCode`: `exampleGenMatrix` dominates `matrixSepVec G` coordinatewise
for every generator matrix `G` of `exampleCode` with antitone separation vector. -/
theorem matrixSepVec_le_exampleGenMatrix_of_antitone {G : Matrix (Fin 2) (Fin 4) (ZMod 2)}
    (hG : exampleCode.IsGeneratorMatrix G) (hant : Antitone (matrixSepVec G)) (j : Fin 2) :
    matrixSepVec G j ≤ matrixSepVec exampleGenMatrix j := by
  rw [matrixSepVec_exampleGenMatrix]
  have hgen : G.generatedBy = exampleCode := (LinearCode.isGeneratorMatrix_def _ _).mp hG
  fin_cases j
  · have hmem : (![1, 0] ᵥ* G) ∈ exampleCode :=
      hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨![1, 0], rfl⟩
    rw [exampleCode_def, Matrix.mem_generatedBy_iff] at hmem; obtain ⟨a, ha⟩ := hmem
    have hle3 : hammingNorm (![1, 0] ᵥ* G) ≤ 3 := by
      rw [← ha, exampleGenMatrix_def]; fin_cases a <;> decide
    exact (matrixSepVec_le_hammingNorm (G := G) (j := 0) (h := ![1, 0]) (by decide)).trans hle3
  · have hmem : (![0, 1, 1, 0] : Fin 4 → ZMod 2) ∈ G.generatedBy := by
      rw [hgen, exampleCode_def, Matrix.mem_generatedBy_iff]
      exact ⟨![0, 1], by rw [exampleGenMatrix_def]; decide⟩
    obtain ⟨h, hh⟩ := Matrix.mem_generatedBy_iff.mp hmem
    have hwt : hammingNorm (h ᵥ* G) = 2 := by rw [hh]; decide
    by_cases hh1 : h 1 = 0
    · have hh0 : h 0 ≠ 0 := fun hh0 ↦ by
        have hzero : h = 0 := by ext i; fin_cases i <;> assumption
        rw [hzero, Matrix.zero_vecMul] at hh; exact absurd hh.symm (by decide)
      exact (hant (by decide : (0 : Fin 2) ≤ 1)).trans
        ((matrixSepVec_le_hammingNorm hh0).trans hwt.le)
    · exact (matrixSepVec_le_hammingNorm hh1).trans hwt.le

/-! ### Unequal-Data-Demand `T`-PIR codes -/

section UDD

variable {κ ι α : Type*}

/-- `ε` is an unequal-data-demand (UDD) `T`-PIR code if symbol `j` has `T j` disjoint recovery
sets. -/
def IsUDDPIRCode (ε : (κ → α) → (ι → α)) (T : κ → ℕ) : Prop :=
  ∀ j : κ, ∃ R : Fin (T j) → Finset ι, Pairwise (Function.onFun Disjoint R) ∧
    ∀ r : Fin (T j), IsEncoderRecoverySet ε j (R r)
/-- Unapplied definition of `IsUDDPIRCode`. -/
theorem isUDDPIRCode_def (ε : (κ → α) → (ι → α)) (T : κ → ℕ) : IsUDDPIRCode ε T =
    (∀ j : κ, ∃ R : Fin (T j) → Finset ι, Pairwise (Function.onFun Disjoint R) ∧
      ∀ r : Fin (T j), IsEncoderRecoverySet ε j (R r)) := by rfl
/-- Characterization of `IsUDDPIRCode`. -/
@[simp] theorem isUDDPIRCode_iff {ε : (κ → α) → (ι → α)} {T : κ → ℕ} : IsUDDPIRCode ε T ↔
    ∀ j : κ, ∃ R : Fin (T j) → Finset ι, Pairwise (Function.onFun Disjoint R) ∧
      ∀ r : Fin (T j), IsEncoderRecoverySet ε j (R r) := by rfl
/-- For a constant demand profile `fun _ ↦ t`, `IsUDDPIRCode` reduces to `IsPIRCode`. -/
theorem isUDDPIRCode_const_iff {ε : (κ → α) → (ι → α)} {t : ℕ} :
    IsUDDPIRCode ε (fun _ ↦ t) ↔ IsPIRCode ε t := by rfl
/-- Every UDD `T`-PIR encoder with `1 ≤ T j` at every coordinate `j` is injective. -/
theorem IsUDDPIRCode.injective {ε : (κ → α) → (ι → α)} {T : κ → ℕ} (hT : ∀ j, 1 ≤ T j)
    (hpir : IsUDDPIRCode ε T) : Function.Injective ε := fun a a' h ↦ by
  ext j; obtain ⟨R, -, hR⟩ := hpir j; exact hR ⟨0, hT j⟩ a a' fun i _ ↦ congrFun h i
/-- Antitonicity of `IsUDDPIRCode` coordinatewise in the demand profile `T`. -/
theorem IsUDDPIRCode.anti {ε : (κ → α) → (ι → α)} {T₁ T₂ : κ → ℕ} (hT : ∀ j, T₁ j ≤ T₂ j)
    (hpir : IsUDDPIRCode ε T₂) : IsUDDPIRCode ε T₁ := fun j ↦ by
  obtain ⟨R, hdisj, hR⟩ := hpir j
  exact ⟨fun r ↦ R (Fin.castLE (hT j) r),
    fun _ _ hne ↦ hdisj ((Fin.castLE_injective (hT j)).ne hne),
    fun r ↦ hR (Fin.castLE (hT j) r)⟩
/-- Over a nontrivial alphabet, every demand `T j` of a UDD `T`-PIR code is at most `|ι|`. -/
theorem card_le_of_isUDDPIRCode [Fintype ι] [Nontrivial α] {ε : (κ → α) → (ι → α)} {T : κ → ℕ}
    (hpir : IsUDDPIRCode ε T) (j : κ) : T j ≤ Fintype.card ι := by
  obtain ⟨R, hdisj, hR⟩ := hpir j; exact card_le_of_disjoint_recovery hdisj hR

end UDD

/-- Lifting a recovery set of `ε₁` into the left block of `concatEncoder ε₁ ε₂`. -/
theorem IsEncoderRecoverySet.concatEncoder_inl {κ₁ κ₂ ι₁ ι₂ α : Type*}
    {ε₁ : (κ₁ → α) → (ι₁ → α)} (ε₂ : (κ₂ → α) → (ι₂ → α)) {j₁ : κ₁} {I₁ : Finset ι₁}
    (hI₁ : IsEncoderRecoverySet ε₁ j₁ I₁) :
    IsEncoderRecoverySet (concatEncoder ε₁ ε₂) (Sum.inl j₁)
      (I₁.map ⟨Sum.inl, Sum.inl_injective⟩) :=
  fun a a' h ↦ hI₁ (a ∘ Sum.inl) (a' ∘ Sum.inl) fun i₁ hi₁ ↦ by
    simpa using h (Sum.inl i₁) (Finset.mem_map.mpr ⟨i₁, hi₁, rfl⟩)
/-- Lifting a recovery set of `ε₂` into the right block of `concatEncoder ε₁ ε₂`. -/
theorem IsEncoderRecoverySet.concatEncoder_inr {κ₁ κ₂ ι₁ ι₂ α : Type*}
    (ε₁ : (κ₁ → α) → (ι₁ → α)) {ε₂ : (κ₂ → α) → (ι₂ → α)} {j₂ : κ₂} {I₂ : Finset ι₂}
    (hI₂ : IsEncoderRecoverySet ε₂ j₂ I₂) :
    IsEncoderRecoverySet (concatEncoder ε₁ ε₂) (Sum.inr j₂)
      (I₂.map ⟨Sum.inr, Sum.inr_injective⟩) :=
  fun a a' h ↦ hI₂ (a ∘ Sum.inr) (a' ∘ Sum.inr) fun i₂ hi₂ ↦ by
    simpa using h (Sum.inr i₂) (Finset.mem_map.mpr ⟨i₂, hi₂, rfl⟩)

/-- Concatenating a `T₁`-PIR encoder `ε₁` and a `T₂`-PIR encoder `ε₂` yields a
`(Sum.elim T₁ T₂)`-PIR encoder. -/
theorem isUDDPIRCode_concatEncoder {κ₁ κ₂ ι₁ ι₂ α : Type*} {ε₁ : (κ₁ → α) → (ι₁ → α)}
    {ε₂ : (κ₂ → α) → (ι₂ → α)} {T₁ : κ₁ → ℕ} {T₂ : κ₂ → ℕ} (h₁ : IsUDDPIRCode ε₁ T₁)
    (h₂ : IsUDDPIRCode ε₂ T₂) : IsUDDPIRCode (concatEncoder ε₁ ε₂) (Sum.elim T₁ T₂) := by
  rintro (j₁ | j₂)
  · obtain ⟨R, hdisj, hR⟩ := h₁ j₁
    refine ⟨fun r ↦ (R r).map ⟨Sum.inl, Sum.inl_injective⟩, fun _ _ hne ↦
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_, fun r ↦ (hR r).concatEncoder_inl ε₂⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx₁; obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hx₂
    exact Finset.disjoint_left.mp (hdisj hne) ha (Sum.inl_injective hab ▸ hb)
  · obtain ⟨R, hdisj, hR⟩ := h₂ j₂
    refine ⟨fun r ↦ (R r).map ⟨Sum.inr, Sum.inr_injective⟩, fun _ _ hne ↦
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_, fun r ↦ (hR r).concatEncoder_inr ε₁⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx₁; obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hx₂
    exact Finset.disjoint_left.mp (hdisj hne) ha (Sum.inr_injective hab ▸ hb)

/-- `G : Matrix κ ι F` generates a linear UDD `T`-PIR code if `a ↦ a ᵥ* G` is `T`-PIR. -/
def IsLinearUDDPIR {κ ι F : Type*} [Semiring F] [Fintype κ] (G : Matrix κ ι F)
    (T : κ → ℕ) : Prop := IsUDDPIRCode (fun a : κ → F ↦ a ᵥ* G) T
/-- Unapplied definition of `IsLinearUDDPIR`. -/
theorem isLinearUDDPIR_def {κ ι F : Type*} [Semiring F] [Fintype κ] (G : Matrix κ ι F)
    (T : κ → ℕ) : IsLinearUDDPIR G T = IsUDDPIRCode (fun a : κ → F ↦ a ᵥ* G) T := by rfl
/-- `IsLinearUDDPIR G T` unfolds to `IsUDDPIRCode (fun a ↦ a ᵥ* G) T`. -/
@[simp] theorem isLinearUDDPIR_iff_isUDDPIRCode {κ ι F : Type*} [Semiring F] [Fintype κ]
    {G : Matrix κ ι F} {T : κ → ℕ} :
    IsLinearUDDPIR G T ↔ IsUDDPIRCode (fun a : κ → F ↦ a ᵥ* G) T := by rfl
/-- For a constant demand profile `fun _ ↦ t`, `IsLinearUDDPIR` reduces to `IsLinearPIR`. -/
theorem isLinearUDDPIR_const_iff {κ ι F : Type*} [Semiring F] [Fintype κ]
    {G : Matrix κ ι F} {t : ℕ} : IsLinearUDDPIR G (fun _ ↦ t) ↔ IsLinearPIR G t := by rfl
/-- Column-span characterization of `IsLinearUDDPIR` over a field via `IsRecoverySet`. -/
theorem isLinearUDDPIR_iff_isRecoverySet {κ ι F : Type*} [Field F] [Fintype κ]
    {G : Matrix κ ι F} {T : κ → ℕ} :
    IsLinearUDDPIR G T ↔ ∀ j : κ, ∃ R : Fin (T j) → Finset ι,
      Pairwise (Function.onFun Disjoint R) ∧
      ∀ r : Fin (T j), IsRecoverySet G j (R r) := by
  simp_rw [isLinearUDDPIR_iff_isUDDPIRCode, isUDDPIRCode_iff,
    isEncoderRecoverySet_vecMul_iff_isRecoverySet]
/-- Any matrix `G` generating a linear UDD `T`-PIR code with `∀ j, 1 ≤ T j` has linearly
independent rows. -/
theorem linearIndependent_row_of_isLinearUDDPIR {κ ι F : Type*} [Ring F] [Fintype κ]
    {G : Matrix κ ι F} {T : κ → ℕ} (hT : ∀ j, 1 ≤ T j) (hpir : IsLinearUDDPIR G T) :
    LinearIndependent F G.row :=
  (injective_vecMul_iff_linearIndependent_row G).mp (hpir.injective hT)

/-- `exampleGenMatrix` generates a linear `(3, 2)`-PIR code of length `4`. -/
theorem isLinearUDDPIR_exampleGenMatrix : IsLinearUDDPIR exampleGenMatrix ![3, 2] := by
  rw [isLinearUDDPIR_iff_isRecoverySet]; intro j; fin_cases j
  · refine ⟨![{0}, {1, 2}, {3}], fun r₁ r₂ _ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> first | contradiction | decide, fun r ↦ ?_⟩
    fin_cases r <;> [exact isRecoverySet_exampleGenMatrix_zero.1;
      exact isRecoverySet_exampleGenMatrix_zero.2.1;
      exact isRecoverySet_exampleGenMatrix_zero.2.2]
  · refine ⟨![{1}, {0, 2}], fun r₁ r₂ _ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> first | contradiction | decide, fun r ↦ ?_⟩
    fin_cases r <;> [exact isRecoverySet_exampleGenMatrix_one.1;
      exact isRecoverySet_exampleGenMatrix_one.2]

/-- Concatenating length-`3` and length-`2` binary repetition encoders yields a `(3, 2)`-PIR
code of blocklength `5`. -/
theorem isUDDPIRCode_concatEncoder_repEncoder_three_two :
    IsUDDPIRCode (concatEncoder (repEncoder (Fin 3) (ZMod 2)) (repEncoder (Fin 2) (ZMod 2)))
      (Sum.elim ![3] ![2]) := by
  have h₃ : (fun _ : Fin 1 ↦ 3) = ![3] := by ext i; fin_cases i; rfl
  have h₂ : (fun _ : Fin 1 ↦ 2) = ![2] := by ext i; fin_cases i; rfl
  exact isUDDPIRCode_concatEncoder
    (h₃ ▸ isUDDPIRCode_const_iff.mpr (isPIRCode_repEncoder (Fin 3) (ZMod 2)))
    (h₂ ▸ isUDDPIRCode_const_iff.mpr (isPIRCode_repEncoder (Fin 2) (ZMod 2)))

/-- Any concatenation of a `1`-symbol `3`-PIR encoder and a `1`-symbol `2`-PIR encoder over a
nontrivial alphabet has blocklength at least `5`. -/
theorem five_le_card_of_isPIRCode_three_two {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nontrivial α] {ε₁ : (Fin 1 → α) → (ι₁ → α)} {ε₂ : (Fin 1 → α) → (ι₂ → α)}
    (h₁ : IsPIRCode ε₁ 3) (h₂ : IsPIRCode ε₂ 2) : 5 ≤ Fintype.card (ι₁ ⊕ ι₂) := by
  rw [Fintype.card_sum]; exact add_le_add (card_le_of_isPIRCode h₁) (card_le_of_isPIRCode h₂)

/-! ### Separation-vector distance bound and UDD PIR Griesmer bound -/

/-- Every UDD `T`-PIR encoder over a nontrivial alphabet satisfies `T j ≤ sepVec ε j` at every
message coordinate `j`. -/
theorem udd_pir_le_sepVec {κ ι α : Type*} [Fintype ι] [DecidableEq α] [Nontrivial α]
    {ε : (κ → α) → (ι → α)} {T : κ → ℕ} (hpir : IsUDDPIRCode ε T) (j : κ) :
    T j ≤ sepVec ε j := by
  classical
  rw [le_sepVec_iff]; intro a a' hne; obtain ⟨R, hdisj, hR⟩ := hpir j
  let D : Fin (T j) → Finset ι := fun r ↦ (R r).filter fun i ↦ ε a i ≠ ε a' i
  have hD_pos : ∀ r : Fin (T j), 1 ≤ (D r).card := fun r ↦ by
    refine Finset.card_pos.mpr ?_; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hne (hR r a a' fun i hi ↦ not_ne_iff.mp fun hneq ↦ ?_)
    have : i ∈ D r := Finset.mem_filter.mpr ⟨hi, hneq⟩; simp [hemp] at this
  have hD_disj : Pairwise (Function.onFun Disjoint D) := fun r₁ r₂ hr ↦
    (hdisj hr).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsub : Finset.univ.biUnion D ⊆ Finset.univ.filter fun i : ι ↦ ε a i ≠ ε a' i :=
    fun i hi ↦ by
      obtain ⟨r, -, hir⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hir).2⟩
  calc T j = ∑ _r : Fin (T j), 1 := by simp
    _ ≤ ∑ r : Fin (T j), (D r).card := Finset.sum_le_sum fun r _ ↦ hD_pos r
    _ = (Finset.univ.biUnion D).card := (Finset.card_biUnion fun _ _ _ _ hr ↦ hD_disj hr).symm
    _ ≤ (Finset.univ.filter fun i : ι ↦ ε a i ≠ ε a' i).card := Finset.card_le_card hsub
    _ = hammingDist (ε a) (ε a') := rfl

private lemma le_comp_perm_of_antitone {k : ℕ} {T s : Fin k → ℕ} (hT : Antitone T)
    (hs : ∀ i : Fin k, T i ≤ s i) {σ : Equiv.Perm (Fin k)} (hσ : Antitone (s ∘ σ))
    (j : Fin k) : T j ≤ s (σ j) := by
  by_contra! hlt
  let A : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ T j ≤ s i
  let A' : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ T j ≤ s (σ r)
  have hIic : Finset.Iic j ⊆ A := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hT (Finset.mem_Iic.mp hi)).trans (hs i)⟩
  have hcardA : (j : ℕ) + 1 ≤ A.card := by simpa [Fin.card_Iic] using Finset.card_le_card hIic
  have hmap : A'.map σ.toEmbedding = A := by ext x; simp [A, A', Finset.mem_map_equiv]
  have hIio : A' ⊆ Finset.Iio j := fun r hr ↦ by
    rw [Finset.mem_Iio]; by_contra! hle
    have h1 : s (σ r) ≤ s (σ j) := hσ hle
    have h2 : T j ≤ s (σ r) := (Finset.mem_filter.mp hr).2; omega
  have hcardA' : A.card ≤ (j : ℕ) := by
    rw [← hmap, Finset.card_map]; exact (Finset.card_le_card hIio).trans_eq (Fin.card_Iio j)
  omega

/-- For antitone `T : Fin k → ℕ` and any `σ` sorting `sepVec ε` antitonically,
`T j ≤ sepVec ε (σ j)` for all `j`. -/
theorem udd_pir_le_sepVec_of_antitone {ι α : Type*} [Fintype ι] [DecidableEq α] [Nontrivial α]
    {k : ℕ} {ε : (Fin k → α) → (ι → α)} {T : Fin k → ℕ} (hT : Antitone T)
    (hpir : IsUDDPIRCode ε T) {σ : Equiv.Perm (Fin k)} (hσ : Antitone (sepVec ε ∘ σ))
    (j : Fin k) : T j ≤ sepVec ε (σ j) :=
  le_comp_perm_of_antitone hT (udd_pir_le_sepVec hpir) hσ j

/-- Classical PIR minimum-distance bound `t ≤ (Set.range ε).hammingMinDist`. -/
theorem pir_le_hammingMinDist {κ ι α : Type*} [Finite κ] [Nonempty κ] [Fintype ι]
    [DecidableEq α] [Nontrivial α] {ε : (κ → α) → (ι → α)} {t : ℕ}
    (hε : Function.Injective ε) (hpir : IsPIRCode ε t) : t ≤ (Set.range ε).hammingMinDist := by
  cases nonempty_fintype κ; rw [hammingMinDist_range_eq_inf_sepVec hε, Finset.le_inf'_iff]
  exact fun j _ ↦ udd_pir_le_sepVec (isUDDPIRCode_const_iff.mpr hpir) j

/-- Minimum-distance bound `t ≤ (G.generatedBy : Set (ι → F)).hammingMinDist` for linear `t`-PIR
codes with `1 ≤ t`. -/
theorem linear_pir_le_hammingMinDist {κ ι F : Type*} [Field F] [DecidableEq F] [Fintype κ]
    [Nonempty κ] [Fintype ι] {G : Matrix κ ι F} {t : ℕ} (ht : 1 ≤ t) (hG : IsLinearPIR G t) :
    t ≤ (G.generatedBy : Set (ι → F)).hammingMinDist := by
  have hrange := ((range_vecMul_eq_iff_isGeneratorMatrix G.generatedBy G).mpr
    (Matrix.isGeneratorMatrix_generatedBy G)).symm
  rw [hrange]; exact pir_le_hammingMinDist (hG.injective ht) hG

/-- Griesmer bound for linear UDD `T`-PIR codes proved via the sorted UEP Griesmer bound. -/
theorem udd_pir_griesmer_via_uep {ι F : Type*} [Field F] [Fintype F] [Fintype ι] {k : ℕ}
    {G : Matrix (Fin k) ι F} {T : Fin k → ℕ} (hT : Antitone T) (hG : IsLinearUDDPIR G T) :
    uepGriesmerBound (Fintype.card F) T ≤ Fintype.card ι := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_matrixSepVec G
  have hσ' : Antitone (sepVec (fun a : Fin k → F ↦ a ᵥ* G) ∘ σ) := by rwa [← matrixSepVec_def]
  have hdom : ∀ j : Fin k, T j ≤ (matrixSepVec G ∘ σ) j := fun j ↦ by
    simp only [Function.comp_apply, matrixSepVec_apply]
    exact udd_pir_le_sepVec_of_antitone hT hG hσ' j
  exact (uepGriesmerBound_mono _ hdom).trans (uepGriesmerBound_comp_perm_le_card G σ)

/-- Unordered UDD PIR Griesmer bound without requiring `Antitone T`. -/
theorem udd_pir_griesmer_general {ι F : Type*} [Field F] [Fintype F] [Fintype ι] {k : ℕ}
    {G : Matrix (Fin k) ι F} {T : Fin k → ℕ} (hG : IsLinearUDDPIR G T) :
    uepGriesmerBound (Fintype.card F) T ≤ Fintype.card ι := by
  classical
  have hdom : ∀ j : Fin k, T j ≤ matrixSepVec G j := fun j ↦ by
    rw [matrixSepVec_apply]; exact udd_pir_le_sepVec hG j
  exact (uepGriesmerBound_mono _ hdom).trans (uepGriesmerBound_le_card G)

/-- Specialization of `udd_pir_griesmer_via_uep` to uniform `t`-PIR linear codes. -/
theorem linear_pir_griesmer {ι F : Type*} [Field F] [Fintype F] [Fintype ι] {k t : ℕ}
    {G : Matrix (Fin k) ι F} (hG : IsLinearPIR G t) :
    griesmerBound (Fintype.card F) k t ≤ Fintype.card ι := by
  rw [← uepGriesmerBound_const]
  exact udd_pir_griesmer_via_uep antitone_const (isLinearUDDPIR_const_iff.mpr hG)

/-- Joint non-vacuity and sharpness of the UDD PIR separation and Griesmer bounds on
`exampleGenMatrix` (`q = 2`, `k = 2`, `n = 4`, `T = ![3, 2]`). -/
theorem udd_pir_griesmer_eq_exampleGenMatrix :
    Antitone (![3, 2] : Fin 2 → ℕ) ∧ IsLinearUDDPIR exampleGenMatrix ![3, 2] ∧
      matrixSepVec exampleGenMatrix = ![3, 2] ∧
      uepGriesmerBound (Fintype.card (ZMod 2)) ![3, 2] = Fintype.card (Fin 4) := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    isLinearUDDPIR_exampleGenMatrix, matrixSepVec_exampleGenMatrix, ?_⟩
  rw [ZMod.card, uepGriesmerBound_def]; decide

end Papers.arxiv_2407_18124
