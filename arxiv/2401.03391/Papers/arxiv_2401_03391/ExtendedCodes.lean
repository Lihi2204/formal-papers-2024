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

public import PaperLib.InformationTheory.Coding.AlmostMDS
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SchurProduct
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.ParityExtension
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Linearly Dependent Extended Codes and Deep Holes

This module formalizes Section II.C of Yansheng Wu, Ziling Heng, Chengju Li, and Cunsheng Ding,
*"More MDS codes of non-Reed-Solomon type"* (`arXiv:2401.03391v1`), under standard Lean axioms:
deep holes (`IsDeepHole`), pullbacks and length obstructions for codes monomially equivalent to
Reed–Solomon codes (`map_funLeft_grsCode`, `not_isEquivalentReedSolomon_of_card_lt`), linearly
dependent coordinate extensions $\overline{\mathcal{C}}(\mathbf{u})$ (`extendLinearMap`,
`extendCode`, `extendCode_neg_one_eq_reindex_parityExtension`, `extendGeneratorMatrix`,
`extendParityCheckMatrix`, `hammingMinDist_extendCode_eq_or_succ`), the covering-radius and
deep-hole MDS criterion (`isMDS_extendCode_iff_coveringRadius_and_isDeepHole`), and descent of
Reed–Solomon equivalence (`isEquivalentReedSolomon_of_extendCode`).

## Source correspondence

* `main.tex`: Section II.C (lines 297–350), including the
  definition of $\overline{\mathcal{C}}(\mathbf{u})$, its identification with the classical
  extended code at $\mathbf{u} = -\mathbf{1}$, its minimum distance dichotomy
  $\overline{d} \in \{d, d + 1\}$, and Lemmas 3, 4, and 5.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_03391

open Finset Function Matrix Polynomial TauCeti CodingTheory
open scoped Matrix

/-! ### 1. Deep holes and Reed–Solomon equivalence helpers -/

section DeepHoleAndReedSolomon

/-- A word `u : ι → α` is a **deep hole** (`IsDeepHole C u`) of a code `C ⊆ ι → α` if its
point-to-code Hamming distance `hammingDistInf u C` attains `coveringRadius C`. -/
def IsDeepHole {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) (u : ι → α) : Prop :=
  hammingDistInf u C = coveringRadius C

/-- Defining equality for `IsDeepHole`. -/
theorem isDeepHole_def {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) (u : ι → α) :
    IsDeepHole C u ↔ hammingDistInf u C = coveringRadius C := by rfl

/-- Characterization of `IsDeepHole C u` by `hammingDistInf u C = coveringRadius C`. -/
@[simp, grind =] theorem isDeepHole_iff {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {u : ι → α} :
    IsDeepHole C u ↔ hammingDistInf u C = coveringRadius C := by rfl

/-- Pullback of `grsCode β v k` along `g : κ → ι` is `grsCode (β ∘ g) (v ∘ g) k`. -/
theorem map_funLeft_grsCode {F ι κ : Type*} [Field F]
    (β : ι → F) (v : ι → Fˣ) (k : ℕ) (g : κ → ι) :
    (grsCode β v k).map (LinearMap.funLeft F F g) = grsCode (β ∘ g) (v ∘ g) k := by
  ext x; rw [Submodule.mem_map, mem_grsCode]
  refine ⟨fun ⟨y, hy, hx⟩ ↦ ?_, fun ⟨f, hf, hfx⟩ ↦ ?_⟩
  · subst hx; obtain ⟨f, hf, hfy⟩ := mem_grsCode.mp hy; exact ⟨f, hf, fun j ↦ hfy (g j)⟩
  · refine ⟨grsEvalLinearMap β v k ⟨f, hf⟩,
      by rw [grsCode_def]; exact LinearMap.mem_range_self _ _, ?_⟩
    ext j; simpa [LinearMap.funLeft_apply, grsEvalLinearMap_apply] using hfx j

/-- When `Fintype.card F < Fintype.card ι`, no code `C ≤ ι → F` is monomially equivalent to a
Reed–Solomon code. -/
theorem not_isEquivalentReedSolomon_of_card_lt {F ι : Type*} [Field F] [Fintype ι] [Fintype F]
    (C : LinearCode F ι) (hcard : Fintype.card F < Fintype.card ι) :
    ¬ IsEquivalentReedSolomon C := by
  rw [isEquivalentReedSolomon_def]
  rintro ⟨β, hβ, _⟩
  exact not_le_of_gt hcard (Fintype.card_le_of_injective β hβ)

end DeepHoleAndReedSolomon

/-! ### 2. Linearly dependent extended codes $\overline{\mathcal{C}}(\mathbf{u})$ -/

section ExtendedLinearCodes

/-- The coordinate extension linear map `(Fin m → F) →ₗ[F] (Fin (m + 1) → F)` sending `c` to
`(c₁, …, cₘ, ∑ i, u i * c i)`. -/
def extendLinearMap {F : Type*} [CommSemiring F] {m : ℕ}
    (u : Fin m → F) : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) where
  toFun c := Fin.snoc c (∑ i : Fin m, u i * c i)
  map_add' c₁ c₂ := by
    ext j; induction j using Fin.lastCases <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j; induction j using Fin.lastCases with
    | last =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.snoc_last, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    | cast i => simp

/-- Defining equation for `extendLinearMap`. -/
theorem extendLinearMap_def {F : Type*} [CommSemiring F] {m : ℕ} (u : Fin m → F) :
    extendLinearMap u =
      { toFun := fun c ↦ Fin.snoc c (∑ i : Fin m, u i * c i)
        map_add' := fun c₁ c₂ ↦ by
          ext j; induction j using Fin.lastCases <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by
          ext j; induction j using Fin.lastCases with
          | last =>
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.snoc_last,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          | cast i => simp } := by rfl

/-- Evaluation of `extendLinearMap u` on a word `c`. -/
theorem extendLinearMap_apply {F : Type*} [CommSemiring F] {m : ℕ}
    (u : Fin m → F) (c : Fin m → F) :
    extendLinearMap u c = Fin.snoc c (∑ i : Fin m, u i * c i) := by rfl

/-- On the first `m` coordinates, `extendLinearMap u c` agrees with `c`. -/
@[simp, grind =] theorem extendLinearMap_castSucc {F : Type*} [CommSemiring F] {m : ℕ}
    (u : Fin m → F) (c : Fin m → F) (i : Fin m) :
    extendLinearMap u c i.castSucc = c i := by simp [extendLinearMap_apply]

/-- On the last coordinate, `extendLinearMap u c` equals `∑ i, u i * c i`. -/
@[simp, grind =] theorem extendLinearMap_last {F : Type*} [CommSemiring F] {m : ℕ}
    (u : Fin m → F) (c : Fin m → F) :
    extendLinearMap u c (Fin.last m) = ∑ i : Fin m, u i * c i := by simp [extendLinearMap_apply]

/-- Restricting `extendLinearMap u c` to the first `m` coordinates recovers `c`. -/
@[simp] theorem comp_castSucc_extendLinearMap {F : Type*} [CommSemiring F] {m : ℕ}
    (u : Fin m → F) (c : Fin m → F) :
    extendLinearMap u c ∘ Fin.castSucc = c := by ext i; simp

/-- `extendLinearMap u` is injective because it preserves the first `m` coordinates. -/
theorem injective_extendLinearMap {F : Type*} [CommSemiring F] {m : ℕ}
    (u : Fin m → F) : Function.Injective (extendLinearMap u) := fun _ _ h ↦
  funext fun i ↦ by simpa using congrFun h i.castSucc

/-- The **extended linear code** $\overline{\mathcal{C}}(\mathbf{u}) \le \mathrm{Fin}\,(m + 1)
\to F$ defined as `C.map (extendLinearMap u)`. -/
def extendCode {F : Type*} [CommSemiring F] {m : ℕ}
    (C : LinearCode F (Fin m)) (u : Fin m → F) : LinearCode F (Fin (m + 1)) :=
  C.map (extendLinearMap u)

/-- Defining equation for `extendCode`. -/
theorem extendCode_def {F : Type*} [CommSemiring F] {m : ℕ}
    (C : LinearCode F (Fin m)) (u : Fin m → F) :
    extendCode C u = C.map (extendLinearMap u) := by rfl

/-- Membership characterization for `extendCode C u`. -/
@[simp, grind =] theorem mem_extendCode {F : Type*} [CommSemiring F] {m : ℕ}
    {C : LinearCode F (Fin m)} {u : Fin m → F} {x : Fin (m + 1) → F} :
    x ∈ extendCode C u ↔
      (x ∘ Fin.castSucc) ∈ C ∧ x (Fin.last m) = ∑ i : Fin m, u i * x i.castSucc := by
  rw [extendCode_def, Submodule.mem_map]
  refine ⟨by rintro ⟨c, hc, rfl⟩; simp [hc], fun ⟨hxC, hlast⟩ ↦ ⟨x ∘ Fin.castSucc, hxC, ?_⟩⟩
  ext j; induction j using Fin.lastCases with | last => simp [hlast] | cast i => simp

/-- Projecting `extendCode C u` onto the first `m` coordinates along `Fin.castSucc` recovers
`C`. -/
@[simp] theorem map_castSucc_extendCode {F : Type*} [CommSemiring F] {m : ℕ}
    (C : LinearCode F (Fin m)) (u : Fin m → F) :
    (extendCode C u).map (LinearMap.funLeft F F Fin.castSucc) = C := by
  have hcomp : (LinearMap.funLeft F F Fin.castSucc).comp (extendLinearMap u) = LinearMap.id := by
    ext c i; simp
  rw [extendCode_def, ← Submodule.map_comp, hcomp, Submodule.map_id]

/-- Extending a linear code preserves its non-triviality (`extendCode C u = ⊥ ↔ C = ⊥`). -/
@[simp] theorem extendCode_eq_bot_iff {F : Type*} [CommSemiring F] {m : ℕ}
    {C : LinearCode F (Fin m)} {u : Fin m → F} : extendCode C u = ⊥ ↔ C = ⊥ := by
  rw [extendCode_def]
  refine ⟨fun h ↦ (Submodule.eq_bot_iff C).mpr fun c hc ↦ injective_extendLinearMap u ?_,
    fun h ↦ by simp [h]⟩
  rw [map_zero]; exact (Submodule.eq_bot_iff _).mp h _ (Submodule.mem_map_of_mem hc)

/-- Linear equivalence `C ≃ₗ[F] extendCode C u` induced by `extendLinearMap u`. -/
def extendCodeEquiv {F : Type*} [CommSemiring F] {m : ℕ}
    (C : LinearCode F (Fin m)) (u : Fin m → F) : C ≃ₗ[F] extendCode C u :=
  Submodule.equivMapOfInjective (extendLinearMap u) (injective_extendLinearMap u) C

/-- Extending a linear code by a dependent coordinate preserves its dimension. -/
@[simp] theorem finrank_extendCode {F : Type*} [Field F] {m : ℕ}
    (C : LinearCode F (Fin m)) (u : Fin m → F) :
    Module.finrank F (extendCode C u) = Module.finrank F C :=
  (extendCodeEquiv C u).finrank_eq.symm

/-- At `u = -1`, the linearly dependent extended code `extendCode C (-1)` coincides with the
classical parity-check extension `parityExtension C` reindexed via `finSuccEquivLast`. -/
theorem extendCode_neg_one_eq_reindex_parityExtension {F : Type*} [Field F] {m : ℕ}
    (C : LinearCode F (Fin m)) :
    extendCode C (-1) = reindex (parityExtension C) finSuccEquivLast := by
  ext y; rw [mem_extendCode, mem_reindex]
  constructor
  · rintro ⟨hyC, hlast⟩
    refine ⟨y ∘ finSuccEquivLast.symm, ?_, fun j ↦ by simp⟩
    rw [mem_parityExtension]
    refine ⟨?_, ?_⟩
    · have hcomp : (y ∘ finSuccEquivLast.symm) ∘ some = y ∘ Fin.castSucc := by
        ext i; simp [finSuccEquivLast_symm_some]
      rwa [hcomp]
    · rw [Fintype.sum_option]
      simp only [Function.comp_apply, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some]
      simp only [Pi.neg_apply, Pi.one_apply, neg_one_mul, Finset.sum_neg_distrib] at hlast
      rw [hlast, neg_add_cancel]
  · rintro ⟨x, hx, hxy⟩; rw [mem_parityExtension] at hx; rcases hx with ⟨hxC, hsum⟩
    have hcomp : y ∘ Fin.castSucc = x ∘ some := by
      ext i
      rw [Function.comp_apply, Function.comp_apply, ← hxy i.castSucc, finSuccEquivLast_castSucc]
    refine ⟨hcomp ▸ hxC, ?_⟩
    rw [Fintype.sum_option] at hsum
    have hlast_eq : y (Fin.last m) = x none := by
      rw [← hxy (Fin.last m), finSuccEquivLast_last]
    rw [hlast_eq, eq_neg_of_add_eq_zero_left hsum]
    simp only [Pi.neg_apply, Pi.one_apply, neg_one_mul, Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (congrFun hcomp i).symm

/-- The extended generator matrix $(G \mid G \mathbf{u}^T) \in F^{\kappa \times
\mathrm{Fin}\,(m + 1)}$. -/
def extendGeneratorMatrix {F κ : Type*} [CommSemiring F] {m : ℕ}
    (G : Matrix κ (Fin m) F) (u : Fin m → F) : Matrix κ (Fin (m + 1)) F :=
  Matrix.of fun r j ↦ Fin.lastCases ((G *ᵥ u) r) (fun i ↦ G r i) j

/-- Defining equation for `extendGeneratorMatrix`. -/
theorem extendGeneratorMatrix_def {F κ : Type*} [CommSemiring F] {m : ℕ}
    (G : Matrix κ (Fin m) F) (u : Fin m → F) :
    extendGeneratorMatrix G u =
      Matrix.of fun r j ↦ Fin.lastCases ((G *ᵥ u) r) (fun i ↦ G r i) j := by rfl

/-- On the first `m` columns, `extendGeneratorMatrix G u` agrees with `G`. -/
@[simp, grind =] theorem extendGeneratorMatrix_castSucc {F κ : Type*} [CommSemiring F] {m : ℕ}
    (G : Matrix κ (Fin m) F) (u : Fin m → F) (r : κ) (i : Fin m) :
    extendGeneratorMatrix G u r i.castSucc = G r i := by simp [extendGeneratorMatrix_def]

/-- On the last column, `extendGeneratorMatrix G u` equals `G *ᵥ u`. -/
@[simp, grind =] theorem extendGeneratorMatrix_last {F κ : Type*} [CommSemiring F] {m : ℕ}
    (G : Matrix κ (Fin m) F) (u : Fin m → F) (r : κ) :
    extendGeneratorMatrix G u r (Fin.last m) = (G *ᵥ u) r := by simp [extendGeneratorMatrix_def]

/-- Vector-matrix multiplication against `extendGeneratorMatrix G u` commutes with
`extendLinearMap u`. -/
theorem vecMul_extendGeneratorMatrix {F κ : Type*} [CommSemiring F] [Fintype κ] {m : ℕ}
    (a : κ → F) (G : Matrix κ (Fin m) F) (u : Fin m → F) :
    a ᵥ* extendGeneratorMatrix G u = extendLinearMap u (a ᵥ* G) := by
  ext j; induction j using Fin.lastCases with
  | last =>
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, extendGeneratorMatrix_last,
      Matrix.mulVec_apply, Matrix.row_apply, extendLinearMap_last, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  | cast i => simp [Matrix.vecMul_apply, dotProduct]

/-- **Generator matrix presentation of $\overline{\mathcal{C}}(\mathbf{u})$**: the row space of
`extendGeneratorMatrix G u` equals `extendCode G.generatedBy u`. -/
@[simp] theorem generatedBy_extendGeneratorMatrix {F κ : Type*} [Field F] [Fintype κ] {m : ℕ}
    (G : Matrix κ (Fin m) F) (u : Fin m → F) :
    (extendGeneratorMatrix G u).generatedBy = extendCode G.generatedBy u := by
  ext x; rw [Matrix.mem_generatedBy_iff, extendCode_def, Submodule.mem_map]
  refine ⟨by rintro ⟨a, rfl⟩; exact ⟨a ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
    (vecMul_extendGeneratorMatrix a G u).symm⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
  exact ⟨a, vecMul_extendGeneratorMatrix a G u⟩

/-- If `G` is a generator matrix for `C`, then `extendGeneratorMatrix G u` is a generator matrix
for `extendCode C u`. -/
theorem isGeneratorMatrix_extendGeneratorMatrix {F κ : Type*} [Field F] [Fintype κ] {m : ℕ}
    {C : LinearCode F (Fin m)} {G : Matrix κ (Fin m) F}
    (hG : C.IsGeneratorMatrix G) (u : Fin m → F) :
    (extendCode C u).IsGeneratorMatrix (extendGeneratorMatrix G u) := by
  rw [LinearCode.isGeneratorMatrix_def] at hG ⊢; rw [generatedBy_extendGeneratorMatrix, hG]

/-- The extended parity-check matrix $\begin{pmatrix} H & \mathbf{0}^T \\ \mathbf{u} & -1
\end{pmatrix} \in F^{\mathrm{Option}\,\rho \times \mathrm{Fin}\,(m + 1)}$. -/
def extendParityCheckMatrix {F ρ : Type*} [CommRing F] {m : ℕ}
    (H : Matrix ρ (Fin m) F) (u : Fin m → F) : Matrix (Option ρ) (Fin (m + 1)) F :=
  Matrix.of fun r j ↦ Option.casesOn r (Fin.lastCases (-1) (fun i ↦ u i) j)
    (fun r₀ ↦ Fin.lastCases 0 (fun i ↦ H r₀ i) j)

/-- Defining equation for `extendParityCheckMatrix`. -/
theorem extendParityCheckMatrix_def {F ρ : Type*} [CommRing F] {m : ℕ}
    (H : Matrix ρ (Fin m) F) (u : Fin m → F) :
    extendParityCheckMatrix H u = Matrix.of fun r j ↦ Option.casesOn r
      (Fin.lastCases (-1) (fun i ↦ u i) j)
      (fun r₀ ↦ Fin.lastCases 0 (fun i ↦ H r₀ i) j) := by rfl

/-- On row `none` and the first `m` columns, `extendParityCheckMatrix H u` equals `u`. -/
@[simp, grind =] theorem extendParityCheckMatrix_none_castSucc {F ρ : Type*} [CommRing F] {m : ℕ}
    (H : Matrix ρ (Fin m) F) (u : Fin m → F) (i : Fin m) :
    extendParityCheckMatrix H u none i.castSucc = u i := by simp [extendParityCheckMatrix_def]

/-- On row `none` and the last column, `extendParityCheckMatrix H u` equals `-1`. -/
@[simp, grind =] theorem extendParityCheckMatrix_none_last {F ρ : Type*} [CommRing F] {m : ℕ}
    (H : Matrix ρ (Fin m) F) (u : Fin m → F) :
    extendParityCheckMatrix H u none (Fin.last m) = -1 := by simp [extendParityCheckMatrix_def]

/-- On row `some r₀` and the first `m` columns, `extendParityCheckMatrix H u` agrees with `H`. -/
@[simp, grind =] theorem extendParityCheckMatrix_some_castSucc {F ρ : Type*} [CommRing F] {m : ℕ}
    (H : Matrix ρ (Fin m) F) (u : Fin m → F) (r₀ : ρ) (i : Fin m) :
    extendParityCheckMatrix H u (some r₀) i.castSucc = H r₀ i := by
  simp [extendParityCheckMatrix_def]

/-- On row `some r₀` and the last column, `extendParityCheckMatrix H u` equals `0`. -/
@[simp, grind =] theorem extendParityCheckMatrix_some_last {F ρ : Type*} [CommRing F] {m : ℕ}
    (H : Matrix ρ (Fin m) F) (u : Fin m → F) (r₀ : ρ) :
    extendParityCheckMatrix H u (some r₀) (Fin.last m) = 0 := by
  simp [extendParityCheckMatrix_def]

/-- **Parity-check matrix presentation of $\overline{\mathcal{C}}(\mathbf{u})$**: the kernel code
checked by `extendParityCheckMatrix H u` equals `extendCode H.checkedBy u`. -/
@[simp] theorem checkedBy_extendParityCheckMatrix {F ρ : Type*} [Field F] {m : ℕ}
    (H : Matrix ρ (Fin m) F) (u : Fin m → F) :
    (extendParityCheckMatrix H u).checkedBy = extendCode H.checkedBy u := by
  ext x; rw [Matrix.mem_checkedBy_iff, mem_extendCode, Matrix.mem_checkedBy_iff]
  constructor
  · intro hx; refine ⟨funext fun r₀ ↦ ?_, ?_⟩
    · have hr := congrFun hx (some r₀)
      rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_castSucc] at hr
      simpa [Matrix.mulVec_apply, dotProduct] using hr
    · have hnone := congrFun hx none
      rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_castSucc] at hnone
      simp only [Matrix.row_apply, extendParityCheckMatrix_none_castSucc,
        extendParityCheckMatrix_none_last, neg_one_mul, Pi.zero_apply] at hnone
      exact (sub_eq_zero.mp (by ring_nf at hnone ⊢; exact hnone)).symm
  · rintro ⟨hxH, hlast⟩; ext r; cases r with
    | none => rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_castSucc]; simp [hlast]
    | some r₀ =>
      have hr := congrFun hxH r₀
      rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_castSucc]
      simpa [Matrix.mulVec_apply, dotProduct] using hr

/-- If `H` is a parity-check matrix for `C`, then `extendParityCheckMatrix H u` is a parity-check
matrix for `extendCode C u`. -/
theorem isParityCheckMatrix_extendParityCheckMatrix {F ρ : Type*} [Field F] {m : ℕ}
    {C : LinearCode F (Fin m)} {H : Matrix ρ (Fin m) F}
    (hH : C.IsParityCheckMatrix H) (u : Fin m → F) :
    (extendCode C u).IsParityCheckMatrix (extendParityCheckMatrix H u) := by
  rw [LinearCode.isParityCheckMatrix_def] at hH ⊢; rw [checkedBy_extendParityCheckMatrix, hH]

/-- If the rows of `H` are linearly independent, then the rows of `extendParityCheckMatrix H u`
remain linearly independent (full row rank). -/
theorem linearIndependent_row_extendParityCheckMatrix {F ρ : Type*} [CommRing F] {m : ℕ}
    {H : Matrix ρ (Fin m) F} (hH : LinearIndependent F H.row) (u : Fin m → F) :
    LinearIndependent F (extendParityCheckMatrix H u).row := by
  rw [linearIndependent_iff] at hH ⊢; intro l hl
  have hlast : l none = 0 := by
    have h0 := congrFun hl (Fin.last m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at h0
    have hsum : ∑ r ∈ l.support, (l r • (extendParityCheckMatrix H u).row r) (Fin.last m) =
        -l none := by
      by_cases hmem : none ∈ l.support
      · rw [Finset.sum_eq_single none]
        · simp [Matrix.row_apply]
        · intro r _ hr; cases r with
          | none => exact absurd rfl hr | some r₀ => simp [Matrix.row_apply]
        · exact fun h ↦ absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem, neg_zero]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        cases r with | none => exact absurd hr hmem | some r₀ => simp [Matrix.row_apply]
    rw [hsum, neg_eq_zero] at h0; exact h0
  let l' : ρ →₀ F := l.comapDomain some (Option.some_injective ρ).injOn
  have hl' : Finsupp.linearCombination F H.row l' = 0 := by
    ext i; have hi := congrFun hl i.castSucc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at hi ⊢
    have hsupp : l.support = l'.support.map ⟨some, Option.some_injective ρ⟩ := by
      ext r; cases r with | none => simp [hlast] | some r₀ => simp [l']
    rw [hsupp, Finset.sum_map] at hi
    simpa [l', Finsupp.comapDomain_apply, Matrix.row_apply] using hi
  have hl'0 : l' = 0 := hH l' hl'
  ext r; cases r with
  | none => exact hlast
  | some r₀ =>
    simpa [l', Finsupp.comapDomain_apply] using congrFun (congrArg DFunLike.coe hl'0) r₀

/-- Exact Hamming weight formula for an extended word `extendLinearMap u c`. -/
theorem hammingNorm_extendLinearMap {F : Type*} [CommSemiring F] [DecidableEq F] {m : ℕ}
    (u : Fin m → F) (c : Fin m → F) :
    hammingNorm (extendLinearMap u c) =
      hammingNorm c + if ∑ i : Fin m, u i * c i = 0 then 0 else 1 := by
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [extendLinearMap_castSucc, extendLinearMap_last, ne_eq]; split_ifs <;> simp

/-- For any nonzero linear code `C ≤ Fin m → F` and extension vector `u : Fin m → F`, the minimum
distance of `extendCode C u` is either `d(C)` or `d(C) + 1`. -/
theorem hammingMinDist_extendCode_eq_or_succ {F : Type*} [CommRing F] [DecidableEq F] {m : ℕ}
    {C : LinearCode F (Fin m)} (hC : C ≠ ⊥) (u : Fin m → F) :
    (extendCode C u : Set (Fin (m + 1) → F)).hammingMinDist =
        (C : Set (Fin m → F)).hammingMinDist ∨
      (extendCode C u : Set (Fin (m + 1) → F)).hammingMinDist =
        (C : Set (Fin m → F)).hammingMinDist + 1 := by
  have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC <|
    (Submodule.eq_bot_iff C).mpr fun c hc ↦ (AddSubgroup.eq_bot_iff_forall _).mp h c hc
  have hext_add : (extendCode C u).toAddSubgroup ≠ ⊥ := fun h ↦
    (extendCode_eq_bot_iff.not.mpr hC) <|
      (Submodule.eq_bot_iff _).mpr fun x hx ↦ (AddSubgroup.eq_bot_iff_forall _).mp h x hx
  have hle : (C : Set (Fin m → F)).hammingMinDist ≤
      (extendCode C u : Set (Fin (m + 1) → F)).hammingMinDist := by
    change (C : Set (Fin m → F)).hammingMinDist ≤
      ((extendCode C u).toAddSubgroup : Set (Fin (m + 1) → F)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hext_add]
    intro x hx hx0; change x ∈ extendCode C u at hx
    rw [extendCode_def, Submodule.mem_map] at hx; obtain ⟨c, hc, rfl⟩ := hx
    have hc0 : c ≠ 0 := fun h ↦ hx0 (by rw [h, map_zero])
    have hd := Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0
    rw [hammingNorm_extendLinearMap]; omega
  have hge : (extendCode C u : Set (Fin (m + 1) → F)).hammingMinDist ≤
      (C : Set (Fin m → F)).hammingMinDist + 1 := by
    obtain ⟨c, hc, hc0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC_add
    change c ∈ C at hc
    have hx_mem : extendLinearMap u c ∈ extendCode C u := by
      rw [extendCode_def]; exact Submodule.mem_map_of_mem hc
    have hx0 : extendLinearMap u c ≠ 0 := fun h ↦
      hc0 (injective_extendLinearMap u (h.trans (map_zero _).symm))
    have hd' := Set.hammingMinDist_le_hammingNorm (extendCode C u).zero_mem hx_mem hx0
    rw [hammingNorm_extendLinearMap, hwt] at hd'
    change (extendCode C u : Set (Fin (m + 1) → F)).hammingMinDist ≤
      (C : Set (Fin m → F)).hammingMinDist +
        if ∑ i : Fin m, u i * c i = 0 then 0 else 1 at hd'
    split_ifs at hd' <;> omega
  omega

/-- For an MDS code `C ≤ Fin m → F`, `extendCode C u` is MDS iff
`Module.finrank F C ≤ hammingDistInf u (Submodule.euclideanDual C)`. -/
theorem isMDS_extendCode_iff_finrank_le_hammingDistInf {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} {C : LinearCode F (Fin m)} (hC : IsMDS C) (u : Fin m → F) :
    IsMDS (extendCode C u) ↔
      Module.finrank F C ≤ hammingDistInf u (Submodule.euclideanDual C : Set (Fin m → F)) := by
  classical
  have hbot : C ≠ ⊥ := hC.ne_bot
  have hext_bot : extendCode C u ≠ ⊥ := extendCode_eq_bot_iff.not.mpr hbot
  set k := Module.finrank F C
  have hk_pos : 0 < k := by
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hbot; exact Module.finrank_pos
  have hk_le : k ≤ m := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  have hdual_ne : (Submodule.euclideanDual C : Set (Fin m → F)).Nonempty :=
    ⟨0, C.euclideanDual.zero_mem⟩
  rw [isMDS_iff_forall_ncard_support_gt hext_bot, finrank_extendCode, Fintype.card_fin]
  constructor
  · intro hext; by_contra hlt; push Not at hlt
    have hle : hammingDistInf u (Submodule.euclideanDual C : Set (Fin m → F)) ≤ k - 1 := by omega
    obtain ⟨y, hy, hdist⟩ := (hammingDistInf_le_iff hdual_ne).mp hle
    rw [hammingDist_eq_hammingNorm_sub] at hdist
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ (u - y) i ≠ 0
    have hScard : S.card ≤ k - 1 := hdist
    obtain ⟨I, hSI, hIcard⟩ := Finset.exists_superset_card_eq hScard (by simp; omega)
    have hI_lt : I.card < (Finset.univ : Finset (Fin m)).card := by
      rw [hIcard, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i₀, _, hi₀I⟩ := Finset.exists_mem_notMem_of_card_lt_card hI_lt
    let T : Finset (Fin m) := insert i₀ I
    have hTcard : (T : Set (Fin m)).ncard = k := by
      rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hi₀I, hIcard]; omega
    have hTinfo := (isMDS_iff_forall_isInformationSet hbot).mp hC (T : Set (Fin m)) hTcard
    have hi₀T : i₀ ∈ (T : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_insert_self i₀ I)
    let cSub := hTinfo.equiv.symm (Pi.single ⟨i₀, hi₀T⟩ (1 : F))
    let c : Fin m → F := cSub.1; have hcC : c ∈ C := cSub.2
    have hci₀ : c i₀ = 1 := by
      simpa [c, cSub] using hTinfo.equiv_symm_apply (Pi.single ⟨i₀, hi₀T⟩ (1 : F)) ⟨i₀, hi₀T⟩
    have hc0 : c ≠ 0 := fun h ↦ zero_ne_one' F (by simpa [h] using hci₀.symm)
    have hcI : ∀ i ∈ I, c i = 0 := fun i hi ↦ by
      have hiT : i ∈ (T : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)
      have hne : (⟨i, hiT⟩ : (T : Set (Fin m))) ≠ ⟨i₀, hi₀T⟩ :=
        fun h ↦ hi₀I (Subtype.mk.inj h ▸ hi)
      simpa [c, cSub, Pi.single_eq_of_ne hne] using
        hTinfo.equiv_symm_apply (Pi.single ⟨i₀, hi₀T⟩ (1 : F)) ⟨i, hiT⟩
    have hsum_uy : ∑ i : Fin m, (u i - y i) * c i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases hiI : i ∈ I
      · simp [hcI i hiI]
      · have huy0 : u i - y i = 0 := by simpa [S] using fun h ↦ hiI (hSI h)
        simp [huy0]
    have hsum_yc : ∑ i : Fin m, y i * c i = 0 := by
      simpa [dotProduct, mul_comm] using (Submodule.mem_euclideanDual.mp hy) c hcC
    have hsum_uc : ∑ i : Fin m, u i * c i = 0 := by
      calc ∑ i : Fin m, u i * c i
          = ∑ i : Fin m, ((u i - y i) * c i + y i * c i) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin m, (u i - y i) * c i) + ∑ i : Fin m, y i * c i := Finset.sum_add_distrib
        _ = 0 := by rw [hsum_uy, hsum_yc, add_zero]
    have hsupp_sub : (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0) ⊆ Finset.univ \ I :=
      fun i hi ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, fun h ↦ (Finset.mem_filter.mp hi).2 (hcI i h)⟩
    have hwt_c : hammingNorm c ≤ m - k + 1 := by
      have hcard_le := Finset.card_le_card hsupp_sub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
        hIcard] at hcard_le
      change hammingNorm c ≤ m - (k - 1) at hcard_le; omega
    have hwt_ext : (Function.support (extendLinearMap u c)).ncard ≤ m - k + 1 := by
      rw [← hammingNorm_eq_ncard_support, hammingNorm_extendLinearMap,
        ite_eq_left_iff.mpr fun h ↦ absurd hsum_uc h, add_zero]
      exact hwt_c
    have hgt := hext (extendLinearMap u c)
      (by rw [extendCode_def]; exact Submodule.mem_map_of_mem hcC)
      (fun h ↦ hc0 (injective_extendLinearMap u (h.trans (map_zero _).symm)))
    omega
  · intro hdist x hx hx0
    rw [extendCode_def, Submodule.mem_map] at hx; obtain ⟨c, hcC, rfl⟩ := hx
    have hc0 : c ≠ 0 := fun h ↦ hx0 (by rw [h, map_zero])
    have hc_gt : m - k < (Function.support c).ncard := by
      simpa [Fintype.card_fin, k] using (isMDS_iff_forall_ncard_support_gt hbot).mp hC c hcC hc0
    rw [← hammingNorm_eq_ncard_support] at hc_gt ⊢; rw [hammingNorm_extendLinearMap]
    by_cases hsum : ∑ i : Fin m, u i * c i = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h, add_zero]; by_contra hnot
      let K : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
      have hKcard : K.card = m - k + 1 := by change hammingNorm c = m - k + 1; omega
      obtain ⟨i₀, hi₀K⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀K).2
      let J : Finset (Fin m) := K.erase i₀
      have hJcard : J.card = m - k := by rw [Finset.card_erase_of_mem hi₀K, hKcard]; omega
      have hy_exists : ∃ y ∈ C.euclideanDual, ∀ i ∈ J, y i = u i := by
        by_cases htop : C = ⊤
        · have hk_eq : k = m := by
            change Module.finrank F C = m
            rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          have hJempty : J = ∅ := Finset.card_eq_zero.mp (by omega)
          exact ⟨0, C.euclideanDual.zero_mem, by simp [hJempty]⟩
        · have hdual_mds : IsMDS C.euclideanDual := hC.euclideanDual htop
          have hJ_ncard : (J : Set (Fin m)).ncard = Module.finrank F C.euclideanDual := by
            have := Submodule.finrank_add_finrank_euclideanDual C
            rw [Set.ncard_coe_finset, hJcard]; rw [Fintype.card_fin] at this; omega
          have hJinfo := (isMDS_iff_forall_isInformationSet hdual_mds.ne_bot).mp
            hdual_mds (J : Set (Fin m)) hJ_ncard
          let ySub := hJinfo.equiv.symm (fun i : (J : Set (Fin m)) ↦ u i.1)
          refine ⟨ySub.1, ySub.2, fun i hi ↦ ?_⟩
          simpa [ySub] using
            hJinfo.equiv_symm_apply (fun j : (J : Set (Fin m)) ↦ u j.1)
              ⟨i, Finset.mem_coe.mpr hi⟩
      obtain ⟨y, hy, hyJ⟩ := hy_exists
      have hsum_yc : ∑ i : Fin m, y i * c i = 0 := by
        simpa [dotProduct, mul_comm] using (Submodule.mem_euclideanDual.mp hy) c hcC
      have hsum_uy : ∑ i : Fin m, (u i - y i) * c i = 0 := by
        calc ∑ i : Fin m, (u i - y i) * c i
            = (∑ i : Fin m, u i * c i) - ∑ i : Fin m, y i * c i := by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 0 := by rw [hsum, hsum_yc, sub_zero]
      have hsingle : ∑ i : Fin m, (u i - y i) * c i = (u i₀ - y i₀) * c i₀ := by
        refine Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ?_) (by simp)
        by_cases hiK : i ∈ K
        · simp [hyJ i (Finset.mem_erase.mpr ⟨hii₀, hiK⟩)]
        · have hci0 : c i = 0 := by simpa [K] using hiK
          simp [hci0]
      rw [hsingle, mul_eq_zero] at hsum_uy
      have hyi₀ : y i₀ = u i₀ := (sub_eq_zero.mp (hsum_uy.resolve_right hci₀)).symm
      have hsupp_sub : (Finset.univ.filter fun i : Fin m ↦ (u - y) i ≠ 0) ⊆ Finset.univ \ K := by
        intro i hi; rw [Finset.mem_filter] at hi
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiK ↦ hi.2 ?_⟩
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [hyi₀]
        · simp [hyJ i (Finset.mem_erase.mpr ⟨hii₀, hiK⟩)]
      have hwt_uy : hammingDist u y ≤ k - 1 := by
        rw [hammingDist_eq_hammingNorm_sub]; have hcard_le := Finset.card_le_card hsupp_sub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin,
          hKcard] at hcard_le
        change hammingNorm (u - y) ≤ m - (m - k + 1) at hcard_le; omega
      have hinf_le := (hammingDistInf_le hy).trans hwt_uy; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]; omega

/-- **Deep-hole and covering-radius criterion for an extended MDS code**: for an MDS code
`C ≤ Fin m → F`, `extendCode C u` is MDS iff the covering radius of `C.euclideanDual` equals
`Module.finrank F C` and `u` is a deep hole of `C.euclideanDual`. -/
theorem isMDS_extendCode_iff_coveringRadius_and_isDeepHole
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {C : LinearCode F (Fin m)} (hC : IsMDS C) (u : Fin m → F) :
    IsMDS (extendCode C u) ↔
      coveringRadius (Submodule.euclideanDual C : Set (Fin m → F)) = Module.finrank F C ∧
        IsDeepHole (Submodule.euclideanDual C : Set (Fin m → F)) u := by
  rw [isMDS_extendCode_iff_finrank_le_hammingDistInf hC u, isDeepHole_iff]
  have hdual_ne : (Submodule.euclideanDual C : Set (Fin m → F)).Nonempty :=
    ⟨0, C.euclideanDual.zero_mem⟩
  have h1 := hammingDistInf_le_coveringRadius hdual_ne u
  have hcov := LinearCode.coveringRadius_le_card_sub_finrank C.euclideanDual
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hcov hdim; omega

/-- **Descent of Reed–Solomon equivalence under coordinate extension**: if `extendCode C u` is
monomially equivalent to a Reed–Solomon code, then `C` is monomially equivalent to a Reed–Solomon
code. -/
theorem isEquivalentReedSolomon_of_extendCode {F : Type*} [Field F] {m : ℕ}
    {C : LinearCode F (Fin m)} {u : Fin m → F}
    (h : IsEquivalentReedSolomon (extendCode C u)) : IsEquivalentReedSolomon C := by
  rw [isEquivalentReedSolomon_iff_exists_grsCode] at h ⊢
  obtain ⟨β, v, hβ, heq⟩ := h; rw [finrank_extendCode] at heq
  refine ⟨β ∘ Fin.castSucc, v ∘ Fin.castSucc, hβ.comp (Fin.castSucc_injective m), ?_⟩
  have hmap := congrArg (fun D : LinearCode F (Fin (m + 1)) ↦
    D.map (LinearMap.funLeft F F Fin.castSucc)) heq
  rwa [map_castSucc_extendCode, map_funLeft_grsCode] at hmap

end ExtendedLinearCodes

end Papers.arxiv_2401_03391
