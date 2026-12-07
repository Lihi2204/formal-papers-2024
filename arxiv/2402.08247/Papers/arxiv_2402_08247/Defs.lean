module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.TuringDegree.Enumeration.HyperEnumeration

/-!
# Core Definitions for Introenumerability, Autoreducibility, and Randomness

Foundational definitions for Ang Li, *Introenumerability, Autoreducibility, and Randomness*
(`arXiv:2402.08247v1`), formulated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Set ℕ`, `ℕ → Bool`, `TauCeti.Enumeration`, `Computability.IsTotalSet`,
`Computability.IsCototal`, `Computability.HasCototalEDegree`,
`Computability.IsUniformlyIntroenumerable`, `Computability.HasUniformlyIntroenumerableEDegree`,
`Computability.IsIntroenumerable`, `Computability.HasIntroenumerableEDegree`,
`Computability.hyperEnumOp`, `Computability.ceHyperEnumOp`,
`Computability.HyperEnumerationReducible`, `Computability.HyperEnumerationEquiv`,
`Computability.IsHyperCototal`, `Computability.HasHyperCototalEDegree`,
`PiNat.wordCylinder`, `PiNat.flipAt`, `Computability.prefixWord`,
`Computability.fairCoinMeasure`, and `Computability.IsMartinLofRandom`).

## Main declarations

- `Papers.arxiv_2402_08247.setToSeq`, `Papers.arxiv_2402_08247.seqToSet`,
  `Papers.arxiv_2402_08247.setToSeqEquiv`, `Papers.arxiv_2402_08247.setMeasure`,
  `Papers.arxiv_2402_08247.clearBit`,
  `Papers.arxiv_2402_08247.wordSpliceSet`: canonical identification between subsets of `ℕ` and
  Cantor space `ℕ → Bool` together with bit-clearing and string-splicing operations.
- `Papers.arxiv_2402_08247.IsPsiAutoreducible`,
  `Papers.arxiv_2402_08247.IsPsiAutoreducibleSet`: $\Psi$-autoreducible sets for an
  autoreduction procedure $\Psi : \mathbb{N} \times 2^{\mathbb{N}} \to \{0, 1\}$.
- `Papers.arxiv_2402_08247.IsUniformLightfaceSigma0`,
  `Papers.arxiv_2402_08247.IsUniformLightfacePi0`,
  `Papers.arxiv_2402_08247.IsLightfaceSigma0`, `Papers.arxiv_2402_08247.IsLightfacePi0`,
  `Papers.arxiv_2402_08247.IsWeaklyNRandom`, `Papers.arxiv_2402_08247.IsNRandom`:
  lightface arithmetical classes in Cantor space, weak $n$-randomness, and $n$-randomness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`):
- Section 1 (lines 116–153, including Definition 1.4): `setToSeq`, `seqToSet`, `setMeasure`
  here, together with `Computability.{IsTotalSet, IsCototal, HasCototalEDegree,
  IsUniformlyIntroenumerable, HasUniformlyIntroenumerableEDegree, IsIntroenumerable,
  HasIntroenumerableEDegree, hyperEnumOp, ceHyperEnumOp, HyperEnumerationReducible,
  HyperEnumerationEquiv, IsHyperCototal, HasHyperCototalEDegree}` imported from
  `PaperLib.Computability.TuringDegree.Enumeration.HyperEnumeration`.
- Section 2 (lines 170–172): `IsPsiAutoreducible`, `IsPsiAutoreducibleSet`.
- Section 1 & Section 3 (line 120, lines 222–260): `IsUniformLightfaceSigma0`,
  `IsUniformLightfacePi0`, `IsLightfaceSigma0`, `IsLightfacePi0`, `IsWeaklyNRandom`, `IsNRandom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08247

open Computability
open scoped ENNReal

/-! ### Cantor space and subset identification -/

/-- The characteristic sequence `ℕ → Bool` associated with a subset `A : Set ℕ`. -/
@[expose] noncomputable def setToSeq (A : Set ℕ) : ℕ → Bool := by
  classical
  exact fun n ↦ decide (n ∈ A)

/-- Definitional unfolding of `setToSeq`. -/
theorem setToSeq_def (A : Set ℕ) :
    setToSeq A = @fun n ↦ @decide (n ∈ A) (Classical.propDecidable _) :=
  rfl

/-- Evaluation of `setToSeq A` at `n : ℕ`. -/
@[simp, grind =]
theorem setToSeq_apply (A : Set ℕ) (n : ℕ) : setToSeq A n = true ↔ n ∈ A := by
  classical
  simp [setToSeq]

/-- Evaluation of `setToSeq A` equal to `false` at `n : ℕ`. -/
@[simp, grind =]
theorem setToSeq_apply_eq_false (A : Set ℕ) (n : ℕ) : setToSeq A n = false ↔ n ∉ A := by
  classical
  simp [setToSeq]

/-- The subset `{n : ℕ | X n = true}` associated with an infinite binary sequence `X : ℕ → Bool`. -/
@[expose] def seqToSet (X : ℕ → Bool) : Set ℕ := {n | X n = true}

/-- Definitional unfolding of `seqToSet`. -/
theorem seqToSet_def (X : ℕ → Bool) : seqToSet X = {n | X n = true} := rfl

/-- Membership characterization for `seqToSet`. -/
@[simp, grind =]
theorem mem_seqToSet {X : ℕ → Bool} {n : ℕ} : n ∈ seqToSet X ↔ X n = true := Iff.rfl

/-- Non-membership characterization for `seqToSet`. -/
theorem notMem_seqToSet {X : ℕ → Bool} {n : ℕ} : n ∉ seqToSet X ↔ X n = false := by
  simp [seqToSet]

/-- Left inverse `seqToSet (setToSeq A) = A`. -/
@[simp, grind =]
theorem seqToSet_setToSeq (A : Set ℕ) : seqToSet (setToSeq A) = A := by
  ext n; simp

/-- Right inverse `setToSeq (seqToSet X) = X`. -/
@[simp, grind =]
theorem setToSeq_seqToSet (X : ℕ → Bool) : setToSeq (seqToSet X) = X := by
  ext n; cases h : X n <;> simp [h]

/-- Canonical equivalence `Set ℕ ≃ (ℕ → Bool)`. -/
@[expose] noncomputable def setToSeqEquiv : Set ℕ ≃ (ℕ → Bool) where
  toFun := setToSeq
  invFun := seqToSet
  left_inv := seqToSet_setToSeq
  right_inv := setToSeq_seqToSet

/-- Forward application of `setToSeqEquiv`. -/
@[simp, grind =]
theorem setToSeqEquiv_apply (A : Set ℕ) : setToSeqEquiv A = setToSeq A := rfl

/-- Inverse application of `setToSeqEquiv`. -/
@[simp, grind =]
theorem setToSeqEquiv_symm_apply (X : ℕ → Bool) : setToSeqEquiv.symm X = seqToSet X := rfl

/-- Complementation in `Set ℕ` corresponds to bitwise negation in `ℕ → Bool`. -/
@[simp, grind =]
theorem setToSeq_compl (A : Set ℕ) : setToSeq Aᶜ = fun n ↦ !(setToSeq A n) := by
  ext n
  by_cases h : n ∈ A
  · have ht : setToSeq A n = true := (setToSeq_apply A n).mpr h
    have hf : setToSeq Aᶜ n = false := (setToSeq_apply_eq_false Aᶜ n).mpr (by simp [h])
    simp [ht, hf]
  · have hf : setToSeq A n = false := (setToSeq_apply_eq_false A n).mpr h
    have ht : setToSeq Aᶜ n = true := (setToSeq_apply Aᶜ n).mpr h
    simp [ht, hf]

/-- Bitwise negation in `ℕ → Bool` corresponds to complementation in `Set ℕ`. -/
theorem seqToSet_not (X : ℕ → Bool) : seqToSet (fun n ↦ !X n) = (seqToSet X)ᶜ := by
  ext n; cases h : X n <;> simp [seqToSet, h]

/-- Fair-coin Cantor measure pulled back to families of subsets `S : Set (Set ℕ)`. -/
@[expose] noncomputable def setMeasure (S : Set (Set ℕ)) : ℝ≥0∞ :=
  fairCoinMeasure (setToSeq '' S)

/-- Definitional unfolding of `setMeasure`. -/
theorem setMeasure_def (S : Set (Set ℕ)) :
    setMeasure S = fairCoinMeasure (setToSeq '' S) := rfl

/-- `setToSeq '' S` equals `seqToSet ⁻¹' S`. -/
theorem image_setToSeq_eq_preimage_seqToSet (S : Set (Set ℕ)) :
    setToSeq '' S = seqToSet ⁻¹' S := by
  ext X
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨A, hA, hAX⟩ ↦ by subst hAX; simpa using hA,
    fun hX ↦ ⟨seqToSet X, hX, setToSeq_seqToSet X⟩⟩

/-- Setting coordinate `n` of `X : ℕ → Bool` to `false` (corresponding to `A \ {n}`). -/
@[expose] def clearBit (X : ℕ → Bool) (n : ℕ) : ℕ → Bool := Function.update X n false

/-- Definitional unfolding of `clearBit`. -/
theorem clearBit_def (X : ℕ → Bool) (n : ℕ) : clearBit X n = Function.update X n false := rfl

/-- Evaluation of `clearBit X n`. -/
@[simp, grind =]
theorem clearBit_apply (X : ℕ → Bool) (n i : ℕ) :
    clearBit X n i = if i = n then false else X i := by
  simp [clearBit, Function.update_apply]

/-- `seqToSet (clearBit X n)` equals `seqToSet X \ {n}`. -/
@[simp, grind =]
theorem seqToSet_clearBit (X : ℕ → Bool) (n : ℕ) :
    seqToSet (clearBit X n) = seqToSet X \ {n} := by
  ext i
  by_cases hi : i = n <;> simp [hi]

/-- `setToSeq (A \ {n})` equals `clearBit (setToSeq A) n`. -/
@[simp, grind =]
theorem setToSeq_diff_singleton (A : Set ℕ) (n : ℕ) :
    setToSeq (A \ {n}) = clearBit (setToSeq A) n := by
  ext i
  by_cases hi : i = n
  · simp [hi]
  · simp only [clearBit_apply, hi, ↓reduceIte]
    cases h : setToSeq A i
    · have hni : i ∉ A := (setToSeq_apply_eq_false A i).mp h
      exact (setToSeq_apply_eq_false (A \ {n}) i).mpr (fun hmem ↦ hni hmem.1)
    · have hiA : i ∈ A := (setToSeq_apply A i).mp h
      exact (setToSeq_apply (A \ {n}) i).mpr ⟨hiA, hi⟩

/-- `clearBit` is invariant under `PiNat.flipAt` at the same coordinate. -/
@[simp, grind =]
theorem clearBit_flipAt (X : ℕ → Bool) (n : ℕ) :
    clearBit (PiNat.flipAt n X) n = clearBit X n := by
  ext i; by_cases hi : i = n <;> simp [hi]

/-- Splicing a finite binary string `σ : List Bool` onto `A : Set ℕ` above `σ.length`,
representing `σ A ↾ [|σ|, ∞)`. -/
@[expose] def wordSpliceSet (σ : List Bool) (A : Set ℕ) : Set ℕ :=
  {x | ∃ h : x < σ.length, σ[x] = true} ∪ {x | σ.length ≤ x ∧ x ∈ A}

/-- Definitional unfolding of `wordSpliceSet`. -/
theorem wordSpliceSet_def (σ : List Bool) (A : Set ℕ) :
    wordSpliceSet σ A = {x | ∃ h : x < σ.length, σ[x] = true} ∪ {x | σ.length ≤ x ∧ x ∈ A} := rfl

/-- Membership in `wordSpliceSet σ A` below `σ.length`. -/
@[simp, grind =]
theorem mem_wordSpliceSet_of_lt {σ : List Bool} {A : Set ℕ} {x : ℕ} (hx : x < σ.length) :
    x ∈ wordSpliceSet σ A ↔ σ[x] = true := by
  simp [wordSpliceSet, hx, not_le.mpr hx]

/-- Membership in `wordSpliceSet σ A` at or above `σ.length`. -/
@[simp, grind =]
theorem mem_wordSpliceSet_of_le {σ : List Bool} {A : Set ℕ} {x : ℕ} (hx : σ.length ≤ x) :
    x ∈ wordSpliceSet σ A ↔ x ∈ A := by
  simp [wordSpliceSet, hx, not_lt.mpr hx]

/-- Splicing the empty string `[]` leaves `A` unchanged. -/
@[simp, grind =]
theorem wordSpliceSet_nil (A : Set ℕ) : wordSpliceSet [] A = A := by
  ext x; simp

/-- `wordSpliceSet σ` is monotone in `A`. -/
theorem wordSpliceSet_mono (σ : List Bool) {A B : Set ℕ} (hAB : A ⊆ B) :
    wordSpliceSet σ A ⊆ wordSpliceSet σ B := by
  intro x hx
  by_cases hlt : x < σ.length
  · rw [mem_wordSpliceSet_of_lt hlt] at hx ⊢
    exact hx
  · have hle : σ.length ≤ x := not_lt.mp hlt
    rw [mem_wordSpliceSet_of_le hle] at hx ⊢
    exact hAB hx

/-! ### $\Psi$-autoreducibility -/

/-- For an autoreduction procedure `Ψ : ℕ → (ℕ → Bool) → Bool`, a binary sequence `X : ℕ → Bool`
is *`Ψ`-autoreducible* if `X n = Ψ n (clearBit X n)` for every `n : ℕ`. -/
@[expose] def IsPsiAutoreducible (Ψ : ℕ → (ℕ → Bool) → Bool) (X : ℕ → Bool) : Prop :=
  ∀ n : ℕ, X n = Ψ n (clearBit X n)

/-- Definitional unfolding of `IsPsiAutoreducible`. -/
theorem isPsiAutoreducible_def (Ψ : ℕ → (ℕ → Bool) → Bool) (X : ℕ → Bool) :
    IsPsiAutoreducible Ψ X = (∀ n : ℕ, X n = Ψ n (clearBit X n)) := rfl

/-- Characterization of `IsPsiAutoreducible`. -/
@[simp, grind =]
theorem isPsiAutoreducible_iff {Ψ : ℕ → (ℕ → Bool) → Bool} {X : ℕ → Bool} :
    IsPsiAutoreducible Ψ X ↔ ∀ n : ℕ, X n = Ψ n (clearBit X n) := Iff.rfl

/-- Set-theoretic form of `Ψ`-autoreducibility for `Ψ : ℕ → Set ℕ → Bool` and `A : Set ℕ`. -/
@[expose] noncomputable def IsPsiAutoreducibleSet (Ψ : ℕ → Set ℕ → Bool) (A : Set ℕ) : Prop := by
  classical
  exact ∀ n : ℕ, decide (n ∈ A) = Ψ n (A \ {n})

/-- Equivalence between `IsPsiAutoreducibleSet` and `IsPsiAutoreducible`. -/
theorem isPsiAutoreducibleSet_iff_isPsiAutoreducible {Ψ : ℕ → Set ℕ → Bool} {A : Set ℕ} :
    IsPsiAutoreducibleSet Ψ A ↔
      IsPsiAutoreducible (fun n Z ↦ Ψ n (seqToSet Z)) (setToSeq A) := by
  classical
  refine forall_congr' fun n ↦ ?_
  dsimp only
  rw [← setToSeq_diff_singleton, seqToSet_setToSeq]
  rfl

/-! ### Lightface arithmetical classes in Cantor space and weak $n$-randomness -/

/-- Uniform lightface $\Sigma^0_n$ families of subsets of Cantor space `ℕ → Bool` indexed by a
primitive-codable type `α`. At level `0`, each member is computably clopen at a computable prefix
length; at level `1`, each member is a uniformly c.e. union of prefix cylinders; at level `n + 2`,
each member is a countable union of a uniform lightface $\Pi^0_{n + 1}$ family. -/
@[expose] def IsUniformLightfaceSigma0 : (n : ℕ) → {α : Type*} → [Primcodable α] →
    (α → Set (ℕ → Bool)) → Prop
  | 0, α, _, F =>
    ∃ (len : α → ℕ) (R : α × List Bool → Bool),
      Computable len ∧ Computable R ∧
        ∀ (a : α) (X : ℕ → Bool), X ∈ F a ↔ R (a, prefixWord X (len a)) = true
  | 1, α, _, F =>
    ∃ W : Set (α × List Bool), REPred (· ∈ W) ∧
      ∀ a : α, F a = ⋃ σ ∈ {σ : List Bool | (a, σ) ∈ W}, PiNat.wordCylinder σ
  | n + 2, α, _, F =>
    ∃ G : α × ℕ → Set (ℕ → Bool),
      IsUniformLightfaceSigma0 (n + 1) (fun p : α × ℕ ↦ (G p)ᶜ) ∧
        ∀ a : α, F a = ⋃ k : ℕ, G (a, k)

/-- Level-0 characterization of `IsUniformLightfaceSigma0`. -/
theorem isUniformLightfaceSigma0_zero_iff {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} :
    IsUniformLightfaceSigma0 0 F ↔
      ∃ (len : α → ℕ) (R : α × List Bool → Bool),
        Computable len ∧ Computable R ∧
          ∀ (a : α) (X : ℕ → Bool), X ∈ F a ↔ R (a, prefixWord X (len a)) = true :=
  Iff.rfl

/-- Level-1 characterization of `IsUniformLightfaceSigma0`. -/
theorem isUniformLightfaceSigma0_one_iff {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} :
    IsUniformLightfaceSigma0 1 F ↔
      ∃ W : Set (α × List Bool), REPred (· ∈ W) ∧
        ∀ a : α, F a = ⋃ σ ∈ {σ : List Bool | (a, σ) ∈ W}, PiNat.wordCylinder σ :=
  Iff.rfl

/-- Inductive-step characterization of `IsUniformLightfaceSigma0` at level `n + 2`. -/
theorem isUniformLightfaceSigma0_succ_succ_iff {n : ℕ} {α : Type*} [Primcodable α]
    {F : α → Set (ℕ → Bool)} :
    IsUniformLightfaceSigma0 (n + 2) F ↔
      ∃ G : α × ℕ → Set (ℕ → Bool),
        IsUniformLightfaceSigma0 (n + 1) (fun p : α × ℕ ↦ (G p)ᶜ) ∧
          ∀ a : α, F a = ⋃ k : ℕ, G (a, k) :=
  Iff.rfl

/-- Uniform lightface $\Pi^0_n$ families of subsets of Cantor space `ℕ → Bool`. -/
@[expose] def IsUniformLightfacePi0 (n : ℕ) {α : Type*} [Primcodable α]
    (F : α → Set (ℕ → Bool)) : Prop :=
  IsUniformLightfaceSigma0 n (fun a ↦ (F a)ᶜ)

/-- A subset `S : Set (ℕ → Bool)` is a *lightface $\Sigma^0_n$ class*. -/
@[expose] def IsLightfaceSigma0 (n : ℕ) (S : Set (ℕ → Bool)) : Prop :=
  IsUniformLightfaceSigma0 n (fun _ : Unit ↦ S)

/-- A subset `S : Set (ℕ → Bool)` is a *lightface $\Pi^0_n$ class*. -/
@[expose] def IsLightfacePi0 (n : ℕ) (S : Set (ℕ → Bool)) : Prop :=
  IsLightfaceSigma0 n Sᶜ

/-- Definitional unfolding of `IsUniformLightfacePi0`. -/
theorem isUniformLightfacePi0_def (n : ℕ) {α : Type*} [Primcodable α] (F : α → Set (ℕ → Bool)) :
    IsUniformLightfacePi0 n F = IsUniformLightfaceSigma0 n (fun a ↦ (F a)ᶜ) := rfl

/-- Definitional unfolding of `IsLightfaceSigma0`. -/
theorem isLightfaceSigma0_def (n : ℕ) (S : Set (ℕ → Bool)) :
    IsLightfaceSigma0 n S = IsUniformLightfaceSigma0 n (fun _ : Unit ↦ S) := rfl

/-- Definitional unfolding of `IsLightfacePi0`. -/
theorem isLightfacePi0_def (n : ℕ) (S : Set (ℕ → Bool)) :
    IsLightfacePi0 n S = IsLightfaceSigma0 n Sᶜ := rfl

/-- Complementation characterizes `IsLightfacePi0`. -/
@[simp, grind =]
theorem isLightfacePi0_iff {n : ℕ} {S : Set (ℕ → Bool)} :
    IsLightfacePi0 n S ↔ IsLightfaceSigma0 n Sᶜ := Iff.rfl

/-- Complementation exchanges `IsLightfaceSigma0` and `IsLightfacePi0`. -/
theorem isLightfacePi0_compl_iff {n : ℕ} {S : Set (ℕ → Bool)} :
    IsLightfacePi0 n Sᶜ ↔ IsLightfaceSigma0 n S := by
  simp [IsLightfacePi0]

/-- Level-1 uniform lightface $\Sigma^0_1$ families on `ℕ` coincide with `IsUniformCEOpenSeq`. -/
theorem isUniformLightfaceSigma0_one_nat_iff_isUniformCEOpenSeq {F : ℕ → Set (ℕ → Bool)} :
    IsUniformLightfaceSigma0 1 F ↔ IsUniformCEOpenSeq F := by
  constructor
  · rintro ⟨W, hW, hF⟩
    exact ⟨fun p ↦ p ∈ W, hW, fun m ↦ hF m⟩
  · rintro ⟨R, hR, hF⟩
    exact ⟨{p | R p}, hR, fun m ↦ hF m⟩

/-- A sequence `X : ℕ → Bool` is *weakly `n`-random* if it avoids every null lightface $\Pi^0_n$
class in Cantor space. -/
@[expose] def IsWeaklyNRandom (n : ℕ) (X : ℕ → Bool) : Prop :=
  ∀ S : Set (ℕ → Bool), IsLightfacePi0 n S → fairCoinMeasure S = 0 → X ∉ S

/-- Definitional unfolding of `IsWeaklyNRandom`. -/
theorem isWeaklyNRandom_def (n : ℕ) (X : ℕ → Bool) :
    IsWeaklyNRandom n X =
      (∀ S : Set (ℕ → Bool), IsLightfacePi0 n S → fairCoinMeasure S = 0 → X ∉ S) := rfl

/-- Characterization of `IsWeaklyNRandom`. -/
@[simp, grind =]
theorem isWeaklyNRandom_iff {n : ℕ} {X : ℕ → Bool} :
    IsWeaklyNRandom n X ↔
      ∀ S : Set (ℕ → Bool), IsLightfacePi0 n S → fairCoinMeasure S = 0 → X ∉ S := Iff.rfl

/-- A sequence `X : ℕ → Bool` is *`n`-random* (Martin-Löf random relative to $\emptyset^{(n-1)}$)
if it avoids the intersection of every uniform lightface $\Sigma^0_n$ test `{G_m}_{m ∈ ℕ}` with
`fairCoinMeasure (G m) ≤ 2⁻¹ ^ m`. -/
@[expose] def IsNRandom (n : ℕ) (X : ℕ → Bool) : Prop :=
  ∀ G : ℕ → Set (ℕ → Bool),
    IsUniformLightfaceSigma0 n G →
      (∀ m : ℕ, fairCoinMeasure (G m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) →
        X ∉ ⋂ m : ℕ, G m

/-- Definitional unfolding of `IsNRandom`. -/
theorem isNRandom_def (n : ℕ) (X : ℕ → Bool) :
    IsNRandom n X =
      (∀ G : ℕ → Set (ℕ → Bool),
        IsUniformLightfaceSigma0 n G →
          (∀ m : ℕ, fairCoinMeasure (G m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) →
            X ∉ ⋂ m : ℕ, G m) := rfl

/-- Characterization of `IsNRandom`. -/
@[simp, grind =]
theorem isNRandom_iff {n : ℕ} {X : ℕ → Bool} :
    IsNRandom n X ↔
      ∀ G : ℕ → Set (ℕ → Bool),
        IsUniformLightfaceSigma0 n G →
          (∀ m : ℕ, fairCoinMeasure (G m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) →
            X ∉ ⋂ m : ℕ, G m := Iff.rfl

/-- `1`-randomness (`IsNRandom 1`) coincides with `Computability.IsMartinLofRandom`. -/
theorem isNRandom_one_iff_isMartinLofRandom {X : ℕ → Bool} :
    IsNRandom 1 X ↔ IsMartinLofRandom X := by
  constructor
  · intro h1 V hV
    exact h1 V (isUniformLightfaceSigma0_one_nat_iff_isUniformCEOpenSeq.mpr hV.1) hV.2
  · intro hml G hG hmeas
    exact hml G ⟨isUniformLightfaceSigma0_one_nat_iff_isUniformCEOpenSeq.mp hG, hmeas⟩

/-- Predicate stating that every introenumerable enumeration degree is hyper-cototal
(Goh–Jacobsen-Grocott–Miller–Soskova). -/
@[expose] def IntroenumerableToHyperCototalHypothesis : Prop :=
  ∀ A : Set ℕ,
    PaperLib.Computability.HasIntroenumerableEDegree A →
      PaperLib.Computability.HasHyperCototalEDegree A

/-- Characterization of `IntroenumerableToHyperCototalHypothesis`. -/
theorem introenumerableToHyperCototalHypothesis_iff :
    IntroenumerableToHyperCototalHypothesis ↔
      ∀ A : Set ℕ,
        PaperLib.Computability.HasIntroenumerableEDegree A →
          PaperLib.Computability.HasHyperCototalEDegree A :=
  Iff.rfl

end Papers.arxiv_2402_08247
