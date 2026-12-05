module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Ziling Heng, Chengju Li,
   Cunsheng Ding, "More MDS codes of non-Reed-Solomon type", arXiv:2401.03391 (v1),
   https://arxiv.org/abs/2401.03391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03391.MDSCharacterization
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Covering Radii of Dual Roth–Lempel Codes and (Almost) Optimally Extendable Codes

This module formalizes Section VI of Yansheng Wu, Ziling Heng, Chengju Li, and Cunsheng Ding,
*"More MDS codes of non-Reed-Solomon type"* (`arXiv:2401.03391v1`), under standard Lean axioms:
* Section VI.A (Theorem 12): exact covering radius
  $\rho(RL(\boldsymbol{\alpha}, \delta, k, n + 2)^\perp) = k$ and the deep-hole property of the
  extension vector `c2ExtensionVec α δ τ π k`
  (`coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode`,
  `coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode_of_isC2MDSCondition`).
* Section VI.B (Definition 4 `\label{defi33}` and Theorem 13 `\label{thm:extcode}`):
  identity-extended generator matrices and codes (`identityExtendMatrix`, `identityExtendCode`),
  $t$-extendable, optimally extendable, and almost optimally extendable generator matrices
  (`IsExtendableAt`, `IsOptimallyExtendable`, `IsAlmostOptimallyExtendable`), permutation
  equivalence of `identityExtendCode (grsVandermonde α 1 3)` with `c2Code α 0 0 0 3`, and the
  complete characterizations in Theorem 13 (`isOptimallyExtendable_grsVandermonde_three_iff`,
  `isAlmostOptimallyExtendable_grsVandermonde_three_iff`,
  `hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three_eq_two_of_exists_zero`).

## Source correspondence

* `main.tex`: Section VI (lines 794–896), Theorem 12, Definition 4, and Theorem 13.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_03391

open Finset Function Matrix Polynomial TauCeti
open scoped Matrix

/-! ### 1. Section VI.A: Covering radii and deep holes of duals of Roth–Lempel codes -/

section CoveringRadiusAndDeepHole

/-- **Covering radius and deep hole of the dual Roth–Lempel code (Theorem 12 `\label{thm:cov}`)**:
when the four MDS conditions of Theorem 7 hold for $3 \le k \le n$ and injective
$\boldsymbol{\alpha}$, the Euclidean dual of $RL(\boldsymbol{\alpha}, \delta, k, n+2)$ has covering
radius $k$, and `c2ExtensionVec α δ τ π k` is a deep hole. -/
theorem coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (h1 : IsSumAvoidingSet α (k - 1) δ) (h2 : IsSumAvoidingSet α (k - 2) τ)
    (h3 : ∀ I : Finset (Fin n), I.card = k - 1 → subsetPairProdSum α I + π ≠ τ * subsetSum α I)
    (h4 : ∀ I : Finset (Fin n), I.card = k - 2 →
      π + δ * subsetSum α I ≠ τ * δ + subsetSqSum α I + subsetPairProdSum α I) :
    coveringRadius (Submodule.euclideanDual (rothLempelCode α δ k) : Set (Fin (n + 2) → F)) = k ∧
      IsDeepHole (Submodule.euclideanDual (rothLempelCode α δ k) : Set (Fin (n + 2) → F))
        (c2ExtensionVec α δ τ π k) := by
  have hRL : IsMDS (rothLempelCode α δ k) := (isMDS_rothLempelCode_iff hα δ hk3 hkn).mpr h1
  have hC2 : IsMDS (c2Code α δ τ π k) := (isMDS_c2Code_iff hα δ τ π hk3 hkn).mpr ⟨h1, h2, h3, h4⟩
  rw [c2Code_eq_extendCode_rothLempelCode hα δ τ π hk3 (by omega),
    isMDS_extendCode_iff_coveringRadius_and_isDeepHole hRL,
    finrank_rothLempelCode hα δ (by omega)] at hC2; exact hC2

/-- Bundled version of `coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode` taking
`IsC2MDSCondition α δ τ π k`. -/
theorem coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode_of_isC2MDSCondition
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) (h : IsC2MDSCondition α δ τ π k) :
    coveringRadius (Submodule.euclideanDual (rothLempelCode α δ k) : Set (Fin (n + 2) → F)) = k ∧
      IsDeepHole (Submodule.euclideanDual (rothLempelCode α δ k) : Set (Fin (n + 2) → F))
        (c2ExtensionVec α δ τ π k) := by
  obtain ⟨h1, h2, h3, h4⟩ := isC2MDSCondition_iff.mp h
  exact coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode hα δ τ π hk3 hkn h1 h2 h3 h4

end CoveringRadiusAndDeepHole

/-! ### 2. Section VI.B: (Almost) Optimally extendable linear codes -/

section OptimallyExtendable

/-- The identity-appended generator matrix $[G : I_k]$ (Definition 4 `\label{defi33}`). -/
def identityExtendMatrix {F : Type*} [Zero F] [One F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Matrix (Fin k) (Fin n ⊕ Fin k) F :=
  Matrix.fromCols G (1 : Matrix (Fin k) (Fin k) F)

/-- Defining equation for `identityExtendMatrix`. -/
theorem identityExtendMatrix_def {F : Type*} [Zero F] [One F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    identityExtendMatrix G = Matrix.fromCols G (1 : Matrix (Fin k) (Fin k) F) := by rfl

/-- Evaluation of `identityExtendMatrix G` on left columns `Sum.inl i`. -/
@[simp, grind =] theorem identityExtendMatrix_inl {F : Type*} [Zero F] [One F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (r : Fin k) (i : Fin n) :
    identityExtendMatrix G r (Sum.inl i) = G r i := by rfl

/-- Evaluation of `identityExtendMatrix G` on right identity columns `Sum.inr j`. -/
@[simp, grind =] theorem identityExtendMatrix_inr {F : Type*} [Zero F] [One F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (r j : Fin k) :
    identityExtendMatrix G r (Sum.inr j) = (1 : Matrix (Fin k) (Fin k) F) r j := by rfl

/-- The $[n + k, k]$ linear code $\mathcal{D}'$ generated by `identityExtendMatrix G`. -/
def identityExtendCode {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : LinearCode F (Fin n ⊕ Fin k) :=
  (identityExtendMatrix G).generatedBy

/-- Defining equation for `identityExtendCode`. -/
theorem identityExtendCode_def {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    identityExtendCode G = (identityExtendMatrix G).generatedBy := by rfl

/-- A generator matrix $G \in F^{\mathrm{Fin}\, k \times \mathrm{Fin}\, n}$ is **$t$-extendable**
(`IsExtendableAt G t`, Definition 4 `\label{defi33}`). -/
def IsExtendableAt {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist ∧
    t ≤ (Submodule.euclideanDual (identityExtendCode G) : Set (Fin n ⊕ Fin k → F)).hammingMinDist

/-- Defining equivalence for `IsExtendableAt`. -/
theorem isExtendableAt_def {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (t : ℕ) : IsExtendableAt G t ↔
      1 ≤ t ∧ t ≤ (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist ∧
        t ≤ (Submodule.euclideanDual (identityExtendCode G) :
          Set (Fin n ⊕ Fin k → F)).hammingMinDist := by rfl

/-- Characterization of `IsExtendableAt G t` by lower bounds on dual minimum Hamming distances. -/
@[simp, grind =] theorem isExtendableAt_iff {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {t : ℕ} : IsExtendableAt G t ↔
      1 ≤ t ∧ t ≤ (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist ∧
        t ≤ (Submodule.euclideanDual (identityExtendCode G) :
          Set (Fin n ⊕ Fin k → F)).hammingMinDist := by rfl

/-- A generator matrix $G \in F^{\mathrm{Fin}\, k \times \mathrm{Fin}\, n}$ is **optimally
extendable** (`IsOptimallyExtendable G`, Definition 4 `\label{defi33}`). -/
def IsOptimallyExtendable {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  (Submodule.euclideanDual (identityExtendCode G) : Set (Fin n ⊕ Fin k → F)).hammingMinDist =
    (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist

/-- Defining equivalence for `IsOptimallyExtendable`. -/
theorem isOptimallyExtendable_def {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : IsOptimallyExtendable G ↔
      (Submodule.euclideanDual (identityExtendCode G) : Set (Fin n ⊕ Fin k → F)).hammingMinDist =
        (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist := by rfl

/-- Characterization of `IsOptimallyExtendable G` by equality of dual minimum distances. -/
@[simp, grind =] theorem isOptimallyExtendable_iff {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} : IsOptimallyExtendable G ↔
      (Submodule.euclideanDual (identityExtendCode G) : Set (Fin n ⊕ Fin k → F)).hammingMinDist =
        (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist := by rfl

/-- A generator matrix $G \in F^{\mathrm{Fin}\, k \times \mathrm{Fin}\, n}$ is **almost optimally
extendable** (`IsAlmostOptimallyExtendable G`, Definition 4 `\label{defi33}`). -/
def IsAlmostOptimallyExtendable {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  (Submodule.euclideanDual (identityExtendCode G) : Set (Fin n ⊕ Fin k → F)).hammingMinDist + 1 =
    (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist

/-- Defining equivalence for `IsAlmostOptimallyExtendable`. -/
theorem isAlmostOptimallyExtendable_def {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : IsAlmostOptimallyExtendable G ↔
      (Submodule.euclideanDual (identityExtendCode G) :
        Set (Fin n ⊕ Fin k → F)).hammingMinDist + 1 =
        (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist := by rfl

/-- Characterization of `IsAlmostOptimallyExtendable G` by dual minimum distance drop of $1$. -/
@[simp, grind =] theorem isAlmostOptimallyExtendable_iff {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} {G : Matrix (Fin k) (Fin n) F} : IsAlmostOptimallyExtendable G ↔
      (Submodule.euclideanDual (identityExtendCode G) :
        Set (Fin n ⊕ Fin k → F)).hammingMinDist + 1 =
        (Submodule.euclideanDual G.generatedBy : Set (Fin n → F)).hammingMinDist := by rfl

/-- Coordinate equivalence $\mathrm{Fin}\, n \oplus \mathrm{Fin}\, 3 \simeq \mathrm{Fin}\,(n + 3)$
reversing the last three identity columns. -/
def c2IdentityExtendEquiv (n : ℕ) : Fin n ⊕ Fin 3 ≃ Fin (n + 3) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) Fin.revPerm).trans finSumFinEquiv

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨_ | _ | _ | j, hj⟩; · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

/-- The identity-extended generator matrix `identityExtendMatrix (grsVandermonde α 1 3)` is
obtained from `c2Matrix α 0 0 0 3` by permuting columns along `c2IdentityExtendEquiv n`. -/
theorem identityExtendMatrix_grsVandermonde_three {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) :
    identityExtendMatrix (grsVandermonde α 1 3) =
      (c2Matrix α 0 0 0 3).submatrix id (c2IdentityExtendEquiv n) := by
  have h0 : c2IdentityExtendEquiv n (Sum.inr 0) = Fin.last (n + 2) := by
    ext; simp [c2IdentityExtendEquiv]
  have h1 : c2IdentityExtendEquiv n (Sum.inr 1) = (Fin.last (n + 1)).castSucc := by
    ext; simp [c2IdentityExtendEquiv]
  have h2 : c2IdentityExtendEquiv n (Sum.inr 2) = (Fin.last n).castSucc.castSucc := by
    ext; simp [c2IdentityExtendEquiv]
  ext r c; cases c with
  | inl i =>
    have hidx : c2IdentityExtendEquiv n (Sum.inl i) = i.castSucc.castSucc.castSucc := by
      ext; simp [c2IdentityExtendEquiv]
    simp [hidx]
  | inr j =>
    rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases r with rfl | rfl | rfl <;>
      simp [h0, h1, h2]

/-- The identity-extended code `identityExtendCode (grsVandermonde α 1 3)` equals
`reindex (c2Code α 0 0 0 3) (c2IdentityExtendEquiv n)`. -/
theorem identityExtendCode_grsVandermonde_three {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) :
    identityExtendCode (grsVandermonde α 1 3) =
      reindex (c2Code α 0 0 0 3) (c2IdentityExtendEquiv n) := by
  ext y; rw [identityExtendCode_def, identityExtendMatrix_grsVandermonde_three,
    Matrix.mem_generatedBy_iff, mem_reindex, c2Code_def]
  refine ⟨fun ⟨a, h⟩ ↦ ⟨a ᵥ* c2Matrix α 0 0 0 3, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
    fun c ↦ by subst h; simp [Matrix.vecMul_apply, dotProduct]⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  exact ⟨a, funext fun c ↦ by rw [← hxy c]; simp [Matrix.vecMul_apply, dotProduct]⟩

/-- **Permutation equivalence of `identityExtendCode (grsVandermonde α 1 3)` and
`c2Code α 0 0 0 3`**. -/
theorem isPermutationEquivalent_identityExtendCode_grsVandermonde_three
    {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) :
    IsPermutationEquivalent (identityExtendCode (grsVandermonde α 1 3)) (c2Code α 0 0 0 3) := by
  rw [identityExtendCode_grsVandermonde_three]
  exact isPermutationEquivalent_reindex (c2Code α 0 0 0 3) (c2IdentityExtendEquiv n)

/-- The Euclidean dual of `identityExtendCode (grsVandermonde α 1 3)` has the same minimum Hamming
distance as the Euclidean dual of `c2Code α 0 0 0 3`. -/
theorem hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (α : Fin n → F) :
    (Submodule.euclideanDual (identityExtendCode (grsVandermonde α 1 3)) :
      Set (Fin n ⊕ Fin 3 → F)).hammingMinDist =
      (Submodule.euclideanDual (c2Code α 0 0 0 3) : Set (Fin (n + 3) → F)).hammingMinDist := by
  rw [identityExtendCode_grsVandermonde_three, euclideanDual_reindex, hammingMinDist_reindex]

/-- For $4 \le n$ and injective $\boldsymbol{\alpha}$, the Euclidean dual of
$GRS_3(\boldsymbol{\alpha}, \mathbf{1})$ has minimum Hamming distance $4$. -/
theorem hammingMinDist_euclideanDual_grsVandermonde_three
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) :
    (Submodule.euclideanDual (grsVandermonde α 1 3).generatedBy :
      Set (Fin n → F)).hammingMinDist = 4 := by
  rw [generatedBy_grsVandermonde, euclideanDual_grsCode hα 1 (by simp; omega),
    hammingMinDist_grsCode hα _ (by simp; omega) (by simp)]; simp; omega

private lemma finrank_and_ne_bot_euclideanDual_c2Code_zero_three
    {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n) {α : Fin n → F} (hα : Function.Injective α) :
    Module.finrank F (Submodule.euclideanDual (c2Code α 0 0 0 3)) = n ∧
      Submodule.euclideanDual (c2Code α 0 0 0 3) ≠ ⊥ := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual (c2Code α 0 0 0 3)
  rw [finrank_c2Code hα 0 0 0 (by omega), Fintype.card_fin] at h1
  have hdim : Module.finrank F (Submodule.euclideanDual (c2Code α 0 0 0 3)) = n := by omega
  refine ⟨hdim, fun h ↦ ?_⟩; rw [h, finrank_bot] at hdim; omega

/-- Specialization of Theorem 7 to $k = 3$ and $\delta = \tau = \pi = 0$. -/
theorem isMDS_c2Code_zero_three_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (hn : 3 ≤ n) {α : Fin n → F} (hα : Function.Injective α) :
    IsMDS (c2Code α 0 0 0 3) ↔
      (∀ i : Fin n, α i ≠ 0) ∧ (∀ i j : Fin n, i < j → α i + α j ≠ 0) := by
  rw [isMDS_c2Code_iff hα 0 0 0 le_rfl hn, isSumAvoidingSet_iff, isSumAvoidingSet_iff]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    refine ⟨fun i ↦ by simpa using h2 {i} (Finset.card_singleton i), fun i j hij ↦ ?_⟩
    have hne : i ≠ j := ne_of_lt hij
    have hsum : subsetSum α {i, j} = α i + α j := by rw [subsetSum_def, Finset.sum_pair hne]
    exact hsum ▸ h1 {i, j} (Finset.card_pair hne)
  · rintro ⟨hα0, hsum2⟩
    refine ⟨fun I hIcard ↦ ?_, fun I hIcard ↦ ?_, fun I hIcard ↦ ?_, fun I hIcard ↦ ?_⟩
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hIcard
      rw [subsetSum_def, Finset.sum_pair hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt; · exact hsum2 i j hlt
      · rw [add_comm]; exact hsum2 j i hgt
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hIcard; simpa using hα0 i
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hIcard; rw [add_zero, zero_mul]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hpair : ({i, j} : Finset (Fin n)) = insert j {i} := by
          rw [Finset.insert_eq, Finset.union_comm, ← Finset.insert_eq]
        rw [hpair, subsetPairProdSum_insert_of_lt α (by simp [hlt])]; simp [hα0 i, hα0 j]
      · rw [subsetPairProdSum_insert_of_lt α (by simp [hgt])]; simp [hα0 i, hα0 j]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hIcard; simp [Ne.symm (pow_ne_zero 2 (hα0 i))]

/-- **Theorem 13(1)**: for $4 \le n$ and injective $\boldsymbol{\alpha}$,
`grsVandermonde α 1 3` is optimally extendable iff $\alpha_i \ne 0$ and $\alpha_i + \alpha_j \ne 0$
for all $i < j$. -/
theorem isOptimallyExtendable_grsVandermonde_three_iff
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) :
    IsOptimallyExtendable (grsVandermonde α 1 3) ↔
      (∀ i : Fin n, α i ≠ 0) ∧ (∀ i j : Fin n, i < j → α i + α j ≠ 0) := by
  rw [isOptimallyExtendable_iff,
    hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three,
    hammingMinDist_euclideanDual_grsVandermonde_three hn hα,
    ← isMDS_c2Code_zero_three_iff (by omega) hα]
  have hdim : Module.finrank F (c2Code α 0 0 0 3) = 3 := finrank_c2Code hα 0 0 0 (by omega)
  have hbot : c2Code α 0 0 0 3 ≠ ⊥ := c2Code_ne_bot hα 0 0 0 (by omega) (by omega)
  have htop : c2Code α 0 0 0 3 ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim; omega
  have ⟨hdual_dim, hdual_bot⟩ := finrank_and_ne_bot_euclideanDual_c2Code_zero_three (by omega) hα
  rw [isMDS_iff_isMDS_euclideanDual hbot htop, isMDS_iff_of_ne_bot hdual_bot,
    hdual_dim, Fintype.card_fin]; omega

private lemma three_le_hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three_iff
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) :
    3 ≤ (Submodule.euclideanDual (identityExtendCode (grsVandermonde α 1 3)) :
      Set (Fin n ⊕ Fin 3 → F)).hammingMinDist ↔ ∀ i : Fin n, α i ≠ 0 := by
  let G := grsVandermonde α 1 3; let H := identityExtendMatrix G
  let D : LinearCode F (Fin n ⊕ Fin 3) := Submodule.euclideanDual (identityExtendCode G)
  have ⟨hdual_dim, _⟩ := finrank_and_ne_bot_euclideanDual_c2Code_zero_three (by omega) hα
  have hD_dim : Module.finrank F D = n := by
    change Module.finrank F (Submodule.euclideanDual (identityExtendCode G)) = n
    rw [identityExtendCode_grsVandermonde_three, euclideanDual_reindex, finrank_reindex, hdual_dim]
  have hD_bot : D ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hD_dim; omega
  have hDH : LinearCode.IsParityCheckMatrix D H := by
    rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
      Submodule.euclideanDual_euclideanDual, LinearCode.isGeneratorMatrix_def,
      identityExtendCode_def]
  rw [LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hD_bot hDH]
  constructor
  · rintro ⟨-, hnp⟩ i hai; refine hnp (Sum.inl i) (Sum.inr 0) (by simp) ⟨1, ?_⟩
    ext r; rcases fin3_cases r with rfl | rfl | rfl <;> simp [H, G, hai]
  · intro hα0; refine ⟨fun c ↦ ?_, fun c₁ c₂ hc₁₂ ⟨a, ha⟩ ↦ ?_⟩
    · cases c with
      | inl i => intro h0; have := congrFun h0 0; simp [H, G] at this
      | inr j => intro h0; have := congrFun h0 j; simp [H] at this
    · cases c₁ with
      | inl i =>
        cases c₂ with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hc₁₂ (congrArg Sum.inl h)
          have h0 : a = 1 := by simpa [H, G] using congrFun ha 0
          have h1 : a * α i = α j := by simpa [H, G] using congrFun ha 1
          rw [h0, one_mul] at h1; exact hij (hα h1)
        | inr j =>
          have h0 := congrFun ha 0; have h1 := congrFun ha 1; have hj := congrFun ha j
          rcases fin3_cases j with rfl | rfl | rfl
          · have h0' : a = 1 := by simpa [H, G] using h0
            have h1' : a * α i = 0 := by simpa [H, G] using h1
            rw [h0', one_mul] at h1'; exact hα0 i h1'
          · have h0' : a = 0 := by simpa [H, G] using h0
            have hj' : a * α i = 1 := by simpa [H, G] using hj
            rw [h0', zero_mul] at hj'; exact zero_ne_one' F hj'
          · have h0' : a = 0 := by simpa [H, G] using h0
            have hj' : a * α i ^ 2 = 1 := by simpa [H, G] using hj
            rw [h0', zero_mul] at hj'; exact zero_ne_one' F hj'
      | inr j =>
        cases c₂ with
        | inl i =>
          have h0 := congrFun ha 0; have h1 := congrFun ha 1
          rcases fin3_cases j with rfl | rfl | rfl; · exact hα0 i (by simpa [H, G] using h1.symm)
          · simp [H, G] at h0
          · simp [H, G] at h0
        | inr j₂ =>
          have hj₁₂ : j ≠ j₂ := fun h ↦ hc₁₂ (congrArg Sum.inr h)
          have hj₂ := congrFun ha j₂; simp [H, hj₁₂.symm] at hj₂

/-- **Theorem 13(2)**: for $4 \le n$ and injective $\boldsymbol{\alpha}$,
`grsVandermonde α 1 3` is almost optimally extendable iff $\alpha_i \ne 0$ for all $i$ and
$\alpha_i + \alpha_j = 0$ for some $i < j$. -/
theorem isAlmostOptimallyExtendable_grsVandermonde_three_iff
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) :
    IsAlmostOptimallyExtendable (grsVandermonde α 1 3) ↔
      (∀ i : Fin n, α i ≠ 0) ∧ (∃ i j : Fin n, i < j ∧ α i + α j = 0) := by
  have hopt := isOptimallyExtendable_grsVandermonde_three_iff hn hα
  rw [isOptimallyExtendable_iff, hammingMinDist_euclideanDual_grsVandermonde_three hn hα] at hopt
  have h3 :=
    three_le_hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three_iff hn hα
  rw [isAlmostOptimallyExtendable_iff, hammingMinDist_euclideanDual_grsVandermonde_three hn hα]
  have ⟨hdual_dim, hdual_bot⟩ := finrank_and_ne_bot_euclideanDual_c2Code_zero_three (by omega) hα
  have hub : (Submodule.euclideanDual (identityExtendCode (grsVandermonde α 1 3)) :
      Set (Fin n ⊕ Fin 3 → F)).hammingMinDist ≤ 4 := by
    rw [hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three]
    have hsb := finrank_add_hammingMinDist_le_card_add_one hdual_bot
    rw [hdual_dim, Fintype.card_fin] at hsb; omega
  have hiff3 : ((Submodule.euclideanDual (identityExtendCode (grsVandermonde α 1 3)) :
      Set (Fin n ⊕ Fin 3 → F)).hammingMinDist + 1 = 4) ↔
      3 ≤ (Submodule.euclideanDual (identityExtendCode (grsVandermonde α 1 3)) :
        Set (Fin n ⊕ Fin 3 → F)).hammingMinDist ∧
        (Submodule.euclideanDual (identityExtendCode (grsVandermonde α 1 3)) :
          Set (Fin n ⊕ Fin 3 → F)).hammingMinDist ≠ 4 := by omega
  rw [hiff3, h3, ne_eq, hopt]
  refine ⟨fun ⟨hα0, hnot⟩ ↦ ⟨hα0, by by_contra hnone; push Not at hnone; exact hnot ⟨hα0, hnone⟩⟩,
    fun ⟨hα0, i, j, hij, hsum⟩ ↦ ⟨hα0, fun ⟨_, hall⟩ ↦ hall i j hij hsum⟩⟩

/-- **Remark in the proof of Theorem 13**: if $\alpha_i = 0$ for some $i$,
then the Euclidean dual of `identityExtendCode (grsVandermonde α 1 3)` has minimum Hamming distance
exactly $2$. -/
theorem hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three_eq_two_of_exists_zero
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 4 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) (hzero : ∃ i : Fin n, α i = 0) :
    (Submodule.euclideanDual (identityExtendCode (grsVandermonde α 1 3)) :
      Set (Fin n ⊕ Fin 3 → F)).hammingMinDist = 2 := by
  let G := grsVandermonde α 1 3; let H := identityExtendMatrix G
  let D : LinearCode F (Fin n ⊕ Fin 3) := Submodule.euclideanDual (identityExtendCode G)
  have ⟨hdual_dim, _⟩ := finrank_and_ne_bot_euclideanDual_c2Code_zero_three (by omega) hα
  have hD_dim : Module.finrank F D = n := by
    change Module.finrank F (Submodule.euclideanDual (identityExtendCode G)) = n
    rw [identityExtendCode_grsVandermonde_three, euclideanDual_reindex, finrank_reindex, hdual_dim]
  have hD_bot : D ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hD_dim; omega
  have hDH : LinearCode.IsParityCheckMatrix D H := by
    rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
      Submodule.euclideanDual_euclideanDual, LinearCode.isGeneratorMatrix_def,
      identityExtendCode_def]
  have h2 : 2 ≤ (D : Set (Fin n ⊕ Fin 3 → F)).hammingMinDist := by
    rw [LinearCode.two_le_hammingMinDist_iff_col_ne_zero hD_bot hDH]
    intro c
    cases c with
    | inl i => intro h0; have := congrFun h0 0; simp [H, G] at this
    | inr j => intro h0; have := congrFun h0 j; simp [H] at this
  have hnot3 : ¬ 3 ≤ (D : Set (Fin n ⊕ Fin 3 → F)).hammingMinDist := by
    rw [three_le_hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three_iff hn hα]
    obtain ⟨i, hi⟩ := hzero
    exact fun hall ↦ hall i hi
  dsimp only [D, G] at h2 hnot3
  omega

end OptimallyExtendable

end Papers.arxiv_2401_03391
