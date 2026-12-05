module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, Rubén
   Rodríguez-Ballesteros, "Linear codes in the folded Hamming distance and the quasi MDS
   property", arXiv:2406.13355 (v1), https://arxiv.org/abs/2406.13355. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.13355/README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Folded Hamming Metric, Duality, Isometries, and Quasi MDS Codes

This module lays the foundations for linear codes in the folded Hamming distance over an
arbitrary field `F`, modeling codewords of length `n` and folding parameter `r` on the canonical
array-code carrier `Fin n → (Fin r → F)` (`TauCeti.LinearArrayCode F (Fin n) (Fin r)`).

## Main declarations

* `foldedWeight`, `foldedDist`, `foldedMinDist`, `flattenCode`: folded Hamming weight, distance,
  minimum distance, and flattening to `TauCeti.LinearCode F (Fin n × Fin r)`.
* `foldedDual`, `mem_foldedDual`, `foldedDual_foldedDual`, `finrank_add_finrank_foldedDual`:
  the Euclidean dual of a linear code in the folded Hamming space.
* `basisExpansion`, `hammingDist_basisExpansion`, `map_basisExpansion_euclideanDual`:
  coordinate-expansion linear isometry from `Fin n → L` to `Fin n → (Fin r → K)` and trace-dual
  basis compatibility (`\label{sec block distance}`).
* `IsFoldedLinearIsometry`, `blockMulPermEquiv`, `isFoldedLinearIsometry_iff_exists_perm_gl`:
  characterization of linear folded-Hamming isometries via block permutations and invertible
  `r × r` block matrices (`\label{prop isometries}`).
* `IsFoldedEquivalent`, `isFoldedEquivalent_foldedDual_iff`: folded code equivalence and duality
  preservation (`\label{def equivalence}`, `\label{cor dual equivalence}`).
* `folded_singleton_bound_finrank`, `folded_singleton_bound_dist`,
  `folded_singleton_bound_dual_dist`: the three Singleton-type bounds (`\label{singleton}`).
* `IsQMDS`, `IsFoldedMDS`, `IsDuallyQMDS`, `IsFoldedEquivalent.isQMDS`,
  `IsFoldedEquivalent.isDuallyQMDS`, `pred_div_eq_div_iff_not_dvd`: quasi MDS, MDS, and dually quasi
  MDS codes and their equivalence invariance (`\label{sec qmds codes}`).

## Source correspondence

* `main.tex` (`arXiv:2406.13355v1`), Sections 2–3:
  * Section 2 (`\label{sec block distance}`): Definition 1, Definition 2, Proposition 3,
    Proposition 4 (`\label{prop isometries}`), Definition 5 (`\label{def equivalence}`),
    Corollary 6 (`\label{cor dual equivalence}`).
  * Section 3 (`\label{sec qmds codes}`): Proposition 7 (`\label{singleton}`), Definition 8,
    Definition 11, Proposition 13.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

/-! ### 1. Folded Hamming weight, distance, minimum distance, and flattening -/

section FoldedMetric

variable {F : Type*} [Field F] {n r : ℕ}

/-- The folded Hamming weight `w_F(c) = |{i : Fin n | c i ≠ 0}|` of a block vector
`c : Fin n → (Fin r → F)`, coinciding with `hammingNorm c` on the block coordinate type. -/
noncomputable def foldedWeight (c : Fin n → (Fin r → F)) : ℕ :=
  by classical exact hammingNorm c

/-- Defining equation for `foldedWeight`. -/
theorem foldedWeight_eq_hammingNorm [DecidableEq F] (c : Fin n → (Fin r → F)) :
    foldedWeight c = hammingNorm c := by
  unfold foldedWeight
  congr

/-- Explicit Finset-cardinality formula for `foldedWeight`. -/
theorem foldedWeight_eq_card_filter [DecidableEq F] (c : Fin n → (Fin r → F)) :
    foldedWeight c = (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0).card := by
  rw [foldedWeight_eq_hammingNorm, hammingNorm]

/-- Folded Hamming weight of `0` is `0`. -/
@[simp]
theorem foldedWeight_zero : foldedWeight (0 : Fin n → (Fin r → F)) = 0 := by
  classical
  rw [foldedWeight_eq_hammingNorm, hammingNorm_zero]

/-- Folded Hamming weight vanishes iff the block vector is `0`. -/
@[simp]
theorem foldedWeight_eq_zero_iff {c : Fin n → (Fin r → F)} :
    foldedWeight c = 0 ↔ c = 0 := by
  classical
  rw [foldedWeight_eq_hammingNorm, hammingNorm_eq_zero]

/-- The folded Hamming distance `d_F(c, d) = w_F(c - d)` between block vectors in
`Fin n → (Fin r → F)`. -/
noncomputable def foldedDist (c d : Fin n → (Fin r → F)) : ℕ :=
  foldedWeight (c - d)

/-- Definitional equation for `foldedDist`. -/
theorem foldedDist_def (c d : Fin n → (Fin r → F)) :
    foldedDist c d = foldedWeight (c - d) := rfl

/-- Bridge from `foldedDist` to Mathlib's `hammingDist`. -/
theorem foldedDist_eq_hammingDist [DecidableEq F] (c d : Fin n → (Fin r → F)) :
    foldedDist c d = hammingDist c d := by
  rw [foldedDist_def, foldedWeight_eq_card_filter, hammingDist]
  congr 1
  ext i
  simp [sub_eq_zero]

/-- The minimum folded Hamming distance `d(C)` of a code `C : LinearArrayCode F (Fin n) (Fin r)`. -/
noncomputable def foldedMinDist (C : LinearArrayCode F (Fin n) (Fin r)) : ℕ :=
  by classical exact Set.hammingMinDist (C : Set (Fin n → (Fin r → F)))

/-- Bridge from `foldedMinDist` to `Set.hammingMinDist`. -/
theorem foldedMinDist_eq_hammingMinDist [DecidableEq F]
    (C : LinearArrayCode F (Fin n) (Fin r)) :
    foldedMinDist C = Set.hammingMinDist (C : Set (Fin n → (Fin r → F))) := by
  unfold foldedMinDist
  congr

/-- Flattening of a folded linear code `C ≤ Fin n → (Fin r → F)` to an ordinary linear code
in `Fin n × Fin r → F` via `TauCeti.arrayFlattenLinearEquiv`. -/
noncomputable def flattenCode (C : LinearArrayCode F (Fin n) (Fin r)) :
    LinearCode F (Fin n × Fin r) :=
  C.map (arrayFlattenLinearEquiv F (Fin n) (Fin r)).toLinearMap

/-- Definitional equation for `flattenCode`. -/
theorem flattenCode_def (C : LinearArrayCode F (Fin n) (Fin r)) :
    flattenCode C = C.map (arrayFlattenLinearEquiv F (Fin n) (Fin r)).toLinearMap := rfl

/-- Membership characterization for `flattenCode`. -/
theorem mem_flattenCode {C : LinearArrayCode F (Fin n) (Fin r)} {x : Fin n × Fin r → F} :
    x ∈ flattenCode C ↔ (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm x ∈ C := by
  rw [flattenCode_def, Submodule.mem_map_equiv]

/-- Flattening preserves `F`-dimension. -/
@[simp]
theorem finrank_flattenCode (C : LinearArrayCode F (Fin n) (Fin r)) :
    Module.finrank F (flattenCode C) = Module.finrank F C :=
  LinearEquiv.finrank_map_eq (arrayFlattenLinearEquiv F (Fin n) (Fin r)) C

/-- Dimension of any folded linear code in `Fin n → (Fin r → F)` is at most `r * n`. -/
theorem finrank_le_mul (C : LinearArrayCode F (Fin n) (Fin r)) :
    Module.finrank F C ≤ r * n := by
  have hle : Module.finrank F C ≤ Module.finrank F (Fin n → (Fin r → F)) :=
    Submodule.finrank_le C
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_comm] at hle
  exact hle

/-- Cardinality of a folded linear code over a finite field `F` is `(Fintype.card F) ^ finrank`. -/
theorem natCard_foldedCode [Fintype F] (C : LinearArrayCode F (Fin n) (Fin r)) :
    Nat.card C = Fintype.card F ^ Module.finrank F C := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := C), Nat.card_eq_fintype_card]

private lemma set_nontrivial_iff_ne_bot (C : LinearArrayCode F (Fin n) (Fin r)) :
    (C : Set (Fin n → (Fin r → F))).Nontrivial ↔ C ≠ ⊥ := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩ hbot
    rw [hbot] at hx hy
    exact hxy (hx.trans hy.symm)
  · intro hne
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff C).mp hne
    exact ⟨x, hx, 0, C.zero_mem, hx0⟩

/-- A folded linear code is nontrivial as a set iff its dimension is positive. -/
theorem nontrivial_iff_finrank_pos (C : LinearArrayCode F (Fin n) (Fin r)) :
    (C : Set (Fin n → (Fin r → F))).Nontrivial ↔ 0 < Module.finrank F C := by
  rw [set_nontrivial_iff_ne_bot]
  constructor
  · intro hne
    have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact Module.finrank_pos
  · intro hpos hbot
    subst hbot
    simp at hpos

/-- Minimum folded Hamming distance of a nonzero linear code is at least `d` iff every nonzero
codeword has folded weight at least `d`. -/
theorem le_foldedMinDist_iff {C : LinearArrayCode F (Fin n) (Fin r)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ foldedMinDist C ↔ ∀ c ∈ C, c ≠ 0 → d ≤ foldedWeight c := by
  classical
  rw [foldedMinDist_eq_hammingMinDist]
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  simp only [foldedWeight_eq_hammingNorm]
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hC' (d := d)

/-- Every nonzero codeword of `C` has folded weight at least `foldedMinDist C`. -/
theorem foldedMinDist_le_foldedWeight {C : LinearArrayCode F (Fin n) (Fin r)}
    {c : Fin n → (Fin r → F)} (hc : c ∈ C) (hc0 : c ≠ 0) :
    foldedMinDist C ≤ foldedWeight c := by
  classical
  rw [foldedMinDist_eq_hammingMinDist, foldedWeight_eq_hammingNorm]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0

/-- There exists a nonzero codeword attaining `foldedMinDist C` when `C ≠ ⊥`. -/
theorem exists_foldedWeight_eq_foldedMinDist {C : LinearArrayCode F (Fin n) (Fin r)} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ foldedWeight c = foldedMinDist C := by
  classical
  rw [foldedMinDist_eq_hammingMinDist]
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  simp only [foldedWeight_eq_hammingNorm]
  simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
    Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC'

/-- Minimum folded Hamming distance never exceeds the block length `n`. -/
theorem foldedMinDist_le_length (C : LinearArrayCode F (Fin n) (Fin r)) :
    foldedMinDist C ≤ n := by
  classical
  rw [foldedMinDist_eq_hammingMinDist]
  simpa using Set.hammingMinDist_le_card (C := (C : Set (Fin n → (Fin r → F))))

/-- Minimum folded Hamming distance is positive iff `C ≠ ⊥`. -/
@[simp]
theorem foldedMinDist_pos_iff {C : LinearArrayCode F (Fin n) (Fin r)} :
    0 < foldedMinDist C ↔ C ≠ ⊥ := by
  classical
  rw [foldedMinDist_eq_hammingMinDist, Set.hammingMinDist_pos_iff, set_nontrivial_iff_ne_bot]

end FoldedMetric

/-! ### 2. Euclidean duality in the folded Hamming space -/

section FoldedDuality

variable {F : Type*} [Field F] {n r : ℕ}

/-- The Euclidean dual `C^⊥` of a folded linear code `C ≤ Fin n → (Fin r → F)` with respect to the
standard inner product `∑ i, c i ⬝ᵥ d i` on `F^(rn)`. -/
noncomputable def foldedDual (C : LinearArrayCode F (Fin n) (Fin r)) :
    LinearArrayCode F (Fin n) (Fin r) :=
  (flattenCode C).euclideanDual.comap (arrayFlattenLinearEquiv F (Fin n) (Fin r)).toLinearMap

/-- Definitional equation for `foldedDual`. -/
theorem foldedDual_def (C : LinearArrayCode F (Fin n) (Fin r)) :
    foldedDual C =
      (flattenCode C).euclideanDual.comap (arrayFlattenLinearEquiv F (Fin n) (Fin r)).toLinearMap :=
  rfl

/-- Membership in `foldedDual C` holds iff `∑ i, c i ⬝ᵥ d i = 0` for all `c ∈ C`. -/
@[simp, grind =]
theorem mem_foldedDual {C : LinearArrayCode F (Fin n) (Fin r)} {d : Fin n → (Fin r → F)} :
    d ∈ foldedDual C ↔ ∀ c ∈ C, ∑ i : Fin n, c i ⬝ᵥ d i = 0 := by
  rw [foldedDual_def, Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_euclideanDual]
  constructor
  · intro h c hc
    have hflat : arrayFlattenLinearEquiv F (Fin n) (Fin r) c ∈ flattenCode C := by
      rw [mem_flattenCode, LinearEquiv.symm_apply_apply]
      exact hc
    simpa [dotProduct, Fintype.sum_prod_type] using h _ hflat
  · intro h x hx
    rw [mem_flattenCode] at hx
    simpa [dotProduct, Fintype.sum_prod_type] using h _ hx

/-- Flattening commutes with Euclidean duality. -/
@[simp]
theorem flattenCode_foldedDual (C : LinearArrayCode F (Fin n) (Fin r)) :
    flattenCode (foldedDual C) = (flattenCode C).euclideanDual := by
  rw [flattenCode_def, foldedDual_def,
    Submodule.map_comap_eq_of_surjective (arrayFlattenLinearEquiv F (Fin n) (Fin r)).surjective]

/-- Double Euclidean dual recovers the original folded linear code. -/
@[simp]
theorem foldedDual_foldedDual (C : LinearArrayCode F (Fin n) (Fin r)) :
    foldedDual (foldedDual C) = C := by
  ext c
  have h1 : arrayFlattenLinearEquiv F (Fin n) (Fin r) c ∈ flattenCode (foldedDual (foldedDual C)) ↔
      c ∈ foldedDual (foldedDual C) := by
    rw [mem_flattenCode, LinearEquiv.symm_apply_apply]
  rw [← h1, flattenCode_foldedDual, flattenCode_foldedDual,
    Submodule.euclideanDual_euclideanDual, mem_flattenCode, LinearEquiv.symm_apply_apply]

/-- Euclidean duality is injective on folded linear codes. -/
theorem foldedDual_injective :
    Function.Injective (foldedDual (F := F) (n := n) (r := r)) := by
  intro C D h
  simpa only [foldedDual_foldedDual] using congrArg foldedDual h

/-- The dimensions of a folded linear code and its Euclidean dual sum to `r * n`. -/
theorem finrank_add_finrank_foldedDual (C : LinearArrayCode F (Fin n) (Fin r)) :
    Module.finrank F C + Module.finrank F (foldedDual C) = r * n := by
  have h := Submodule.finrank_add_finrank_euclideanDual (flattenCode C)
  rw [finrank_flattenCode, ← flattenCode_foldedDual, finrank_flattenCode,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h
  exact h

/-- Dimension of the Euclidean dual of `C`. -/
theorem finrank_foldedDual (C : LinearArrayCode F (Fin n) (Fin r)) :
    Module.finrank F (foldedDual C) = r * n - Module.finrank F C := by
  have h := finrank_add_finrank_foldedDual C
  omega

/-- Over a finite field `F`, `Nat.card C * Nat.card (foldedDual C) = (Fintype.card F) ^ (r * n)`. -/
theorem natCard_mul_natCard_foldedDual [Fintype F] (C : LinearArrayCode F (Fin n) (Fin r)) :
    Nat.card C * Nat.card (foldedDual C) = Fintype.card F ^ (r * n) := by
  rw [natCard_foldedCode, natCard_foldedCode, ← pow_add, finrank_add_finrank_foldedDual]

/-- The dual of `⊥` is `⊤`. -/
@[simp]
theorem foldedDual_bot :
    foldedDual (⊥ : LinearArrayCode F (Fin n) (Fin r)) = ⊤ := by
  ext d
  simp

/-- The dual of `⊤` is `⊥`. -/
@[simp]
theorem foldedDual_top :
    foldedDual (⊤ : LinearArrayCode F (Fin n) (Fin r)) = ⊥ := by
  apply foldedDual_injective
  simp

end FoldedDuality

/-! ### 3. Basis expansion isometry and trace-dual basis compatibility (Proposition 3) -/

section BasisExpansion

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n r : ℕ}

/-- Componentwise basis expansion `ε_β : (Fin n → L) ≃ₗ[K] (Fin n → (Fin r → K))` induced by an
ordered `K`-basis `b : Module.Basis (Fin r) K L`. -/
noncomputable def basisExpansion (n : ℕ) (b : Module.Basis (Fin r) K L) :
    (Fin n → L) ≃ₗ[K] (Fin n → (Fin r → K)) :=
  LinearEquiv.piCongrRight fun _ ↦
    b.repr.trans (Finsupp.linearEquivFunOnFinite K K (Fin r))

/-- Forward evaluation of `basisExpansion`. -/
@[simp, grind =]
theorem basisExpansion_apply (b : Module.Basis (Fin r) K L) (c : Fin n → L) (i : Fin n)
    (j : Fin r) :
    basisExpansion n b c i j = b.repr (c i) j := rfl

/-- `basisExpansion` preserves Hamming weight as folded Hamming weight. -/
@[simp]
theorem hammingNorm_basisExpansion [DecidableEq L]
    (b : Module.Basis (Fin r) K L) (c : Fin n → L) :
    foldedWeight (basisExpansion n b c) = hammingNorm c := by
  classical
  rw [foldedWeight_eq_hammingNorm]
  simp only [hammingNorm]
  congr 1
  ext i
  simp [basisExpansion]

/-- `basisExpansion` is an isometry from classical Hamming distance on `Fin n → L` to folded
Hamming distance on `Fin n → (Fin r → K)`. -/
@[simp]
theorem hammingDist_basisExpansion [DecidableEq L]
    (b : Module.Basis (Fin r) K L) (c d : Fin n → L) :
    foldedDist (basisExpansion n b c) (basisExpansion n b d) = hammingDist c d := by
  classical
  rw [foldedDist_eq_hammingDist, hammingDist, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_iff_not]
  let e := b.repr.trans (Finsupp.linearEquivFunOnFinite K K (Fin r))
  exact ⟨fun h ↦ e.injective h, fun h ↦ congrArg e h⟩

/-- Mapping an `L`-linear code `C ≤ Fin n → L` along `basisExpansion n b` preserves minimum
distance. -/
theorem hammingMinDist_map_basisExpansion [DecidableEq L]
    (b : Module.Basis (Fin r) K L) (C : LinearCode L (Fin n)) :
    foldedMinDist ((C.restrictScalars K).map (basisExpansion n b).toLinearMap) =
      (C : Set (Fin n → L)).hammingMinDist := by
  classical
  have hinj : Function.Injective (basisExpansion n b) := (basisExpansion n b).injective
  have hset : (((C.restrictScalars K).map (basisExpansion n b).toLinearMap :
      LinearArrayCode K (Fin n) (Fin r)) : Set (Fin n → (Fin r → K))) =
      (basisExpansion n b) '' (C : Set (Fin n → L)) := by
    ext x
    simp
  rw [foldedMinDist_eq_hammingMinDist, hset, Set.hammingMinDist_def, Set.hammingMinDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  have hdist : ∀ c₁ c₂ : Fin n → L,
      hammingDist (basisExpansion n b c₁) (basisExpansion n b c₂) = hammingDist c₁ c₂ := by
    intro c₁ c₂
    rw [← foldedDist_eq_hammingDist, hammingDist_basisExpansion]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, hne, heq⟩
    exact ⟨c₁, hc₁, c₂, hc₂, fun h ↦ hne (congrArg _ h), (hdist c₁ c₂).symm.trans heq⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, heq⟩
    exact ⟨basisExpansion n b c₁, ⟨c₁, hc₁, rfl⟩, basisExpansion n b c₂, ⟨c₂, hc₂, rfl⟩,
      fun h ↦ hne (hinj h), (hdist c₁ c₂).trans heq⟩

/-- **Trace-dual basis compatibility**: for a finite separable extension `L / K` (in particular any
finite field extension `𝔽_{q^r} / 𝔽_q`), expanding `C^⊥` with respect to a basis `b` equals the
folded Euclidean dual of the expansion of `C` with respect to the trace-dual basis `b.traceDual`. -/
theorem map_basisExpansion_euclideanDual [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (b : Module.Basis (Fin r) K L) (C : LinearCode L (Fin n)) :
    (C.euclideanDual.restrictScalars K).map (basisExpansion n b).toLinearMap =
      foldedDual ((C.restrictScalars K).map (basisExpansion n b.traceDual).toLinearMap) := by
  classical
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨d, hd, rfl⟩
    rw [mem_foldedDual]
    rintro _ ⟨c, hc, rfl⟩
    change d ∈ Submodule.euclideanDual C at hd
    rw [Submodule.mem_euclideanDual] at hd
    have htr0 : Algebra.trace K L (c ⬝ᵥ d) = 0 := by
      rw [hd c hc, map_zero]
    have hsum : Algebra.trace K L (c ⬝ᵥ d) =
        ∑ i : Fin n, basisExpansion n b.traceDual c i ⬝ᵥ basisExpansion n b d i := by
      simp only [dotProduct, map_sum, basisExpansion_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hci : c i = ∑ j : Fin r, (b.traceDual.repr (c i) j) • b.traceDual j :=
        (b.traceDual.sum_repr (c i)).symm
      have hdi : d i = ∑ k : Fin r, (b.repr (d i) k) • b k :=
        (b.sum_repr (d i)).symm
      conv_lhs => rw [hci, hdi]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        map_sum, LinearMap.map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Finset.sum_ite_eq', mul_comm]
    change ∑ i : Fin n, basisExpansion n b.traceDual c i ⬝ᵥ basisExpansion n b d i = 0
    rw [← hsum]
    exact htr0
  · have hres1 : Module.finrank K (C.euclideanDual.restrictScalars K) =
        Module.finrank K C.euclideanDual := rfl
    have hres2 : Module.finrank K (C.restrictScalars K) = Module.finrank K C := rfl
    have hfin_b : Module.finrank K
        ((C.euclideanDual.restrictScalars K).map (basisExpansion n b).toLinearMap) =
        r * Module.finrank L C.euclideanDual := by
      rw [LinearEquiv.finrank_map_eq, hres1, ← Module.finrank_mul_finrank K L C.euclideanDual,
        Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hfin_a : Module.finrank K
        ((C.restrictScalars K).map (basisExpansion n b.traceDual).toLinearMap) =
        r * Module.finrank L C := by
      rw [LinearEquiv.finrank_map_eq, hres2, ← Module.finrank_mul_finrank K L C,
        Module.finrank_eq_card_basis b.traceDual, Fintype.card_fin]
    have hdim_dual := Submodule.finrank_add_finrank_euclideanDual C
    rw [Fintype.card_fin] at hdim_dual
    rw [hfin_b, finrank_foldedDual, hfin_a]
    have hmul : r * Module.finrank L C.euclideanDual + r * Module.finrank L C = r * n := by
      rw [← mul_add, add_comm, hdim_dual]
    omega

end BasisExpansion

/-! ### 4. Folded linear isometries and code equivalence (Proposition 4, Definition 5, Cor. 6) -/

section FoldedIsometries

variable {F : Type*} [Field F] {n r : ℕ}

/-- A linear equivalence `φ : (Fin n → (Fin r → F)) ≃ₗ[F] (Fin n → (Fin r → F))` is a
**folded Hamming linear isometry** if `foldedWeight (φ c) = foldedWeight c` for all `c`. -/
def IsFoldedLinearIsometry
    (φ : (Fin n → (Fin r → F)) ≃ₗ[F] (Fin n → (Fin r → F))) : Prop :=
  ∀ c : Fin n → (Fin r → F), foldedWeight (φ c) = foldedWeight c

/-- The linear equivalence `(Fin n → (Fin r → F)) ≃ₗ[F] (Fin n → (Fin r → F))` sending
`(c_1, ..., c_n)` to `(c_{σ(1)} A_1, ..., c_{σ(n)} A_n)` for `σ : Equiv.Perm (Fin n)` and
`A : Fin n → Matrix.GeneralLinearGroup (Fin r) F`. -/
noncomputable def blockMulPermEquiv (σ : Equiv.Perm (Fin n))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) F) :
    (Fin n → (Fin r → F)) ≃ₗ[F] (Fin n → (Fin r → F)) where
  toFun c i := c (σ i) ᵥ* (A i).1
  invFun d i := d (σ.symm i) ᵥ* (A (σ.symm i))⁻¹.1
  left_inv c := by
    ext i j
    simp [Matrix.vecMul_vecMul]
  right_inv d := by
    ext i j
    simp [Matrix.vecMul_vecMul]
  map_add' c d := by
    ext i j
    simp [Matrix.add_vecMul]
  map_smul' a c := by
    ext i j
    simp [Matrix.smul_vecMul]

/-- Forward evaluation of `blockMulPermEquiv`. -/
@[simp, grind =]
theorem blockMulPermEquiv_apply (σ : Equiv.Perm (Fin n))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) F) (c : Fin n → (Fin r → F)) (i : Fin n) :
    blockMulPermEquiv σ A c i = c (σ i) ᵥ* (A i).1 := rfl

private lemma vecMul_gl_eq_zero_iff (M : Matrix.GeneralLinearGroup (Fin r) F) (v : Fin r → F) :
    v ᵥ* M.1 = 0 ↔ v = 0 := by
  constructor
  · intro h
    calc v = v ᵥ* (M.1 * M⁻¹.1) := by simp
      _ = (v ᵥ* M.1) ᵥ* M⁻¹.1 := (Matrix.vecMul_vecMul v M.1 M⁻¹.1).symm
      _ = 0 := by rw [h, Matrix.zero_vecMul]
  · rintro rfl
    exact Matrix.zero_vecMul _

/-- Every `blockMulPermEquiv σ A` is a folded Hamming linear isometry. -/
theorem isFoldedLinearIsometry_blockMulPermEquiv (σ : Equiv.Perm (Fin n))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) F) :
    IsFoldedLinearIsometry (blockMulPermEquiv σ A) := by
  classical
  intro c
  simp only [foldedWeight_eq_card_filter, blockMulPermEquiv_apply, ne_eq, vecMul_gl_eq_zero_iff]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ σ.injective h)
    (fun j hj ↦ ?_)
  · simpa using hi
  · refine ⟨σ.symm j, ?_, by simp⟩
    simpa using hj

private noncomputable def blockEmbed (n r : ℕ) (j : Fin n) :
    (Fin r → F) →ₗ[F] (Fin n → (Fin r → F)) where
  toFun v := Pi.single j v
  map_add' u v := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  map_smul' a v := by
    ext k
    by_cases hk : k = j <;> simp [hk]

private lemma blockEmbed_injective {j : Fin n} :
    Function.Injective (blockEmbed n r j (F := F)) := by
  intro u v huv
  have := congrFun huv j
  simpa [blockEmbed] using this

private lemma foldedWeight_blockEmbed {j : Fin n} {v : Fin r → F} (hv : v ≠ 0) :
    foldedWeight (blockEmbed n r j v) = 1 := by
  classical
  have hflt : (Finset.univ.filter fun i : Fin n ↦ blockEmbed n r j v i ≠ 0) = {j} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    by_cases hi : i = j <;> simp [blockEmbed, hi, hv]
  rw [foldedWeight_eq_card_filter, hflt, Finset.card_singleton]

private lemma exists_unique_nonzero_block_of_foldedWeight_eq_one {w : Fin n → (Fin r → F)}
    (hw : foldedWeight w = 1) : ∃! i : Fin n, w i ≠ 0 := by
  classical
  rw [foldedWeight_eq_card_filter, Finset.card_eq_one] at hw
  obtain ⟨i, hi⟩ := hw
  refine ⟨i, ?_, fun k hk ↦ ?_⟩
  · have : i ∈ Finset.univ.filter fun x ↦ w x ≠ 0 := by rw [hi]; exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp this).2
  · have : k ∈ Finset.univ.filter fun x ↦ w x ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hi, Finset.mem_singleton] at this
    exact this

private lemma foldedWeight_add_eq_two_of_ne {w₁ w₂ : Fin n → (Fin r → F)}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (h1 : ∀ i, w₁ i ≠ 0 ↔ i = i₁) (h2 : ∀ i, w₂ i ≠ 0 ↔ i = i₂) :
    foldedWeight (w₁ + w₂) = 2 := by
  classical
  have hflt : (Finset.univ.filter fun i : Fin n ↦ (w₁ + w₂) i ≠ 0) = {i₁, i₂} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Pi.add_apply]
    by_cases hi1 : i = i₁
    · subst hi1
      have hw1 : w₁ i ≠ 0 := (h1 i).mpr rfl
      have hw2 : w₂ i = 0 := not_not.mp fun h ↦ hne ((h2 i).mp h)
      simp [hw1, hw2]
    · by_cases hi2 : i = i₂
      · subst hi2
        have hw1 : w₁ i = 0 := not_not.mp fun h ↦ hi1 ((h1 i).mp h)
        have hw2 : w₂ i ≠ 0 := (h2 i).mpr rfl
        simp [hw1, hw2]
      · have hw1 : w₁ i = 0 := not_not.mp fun h ↦ hi1 ((h1 i).mp h)
        have hw2 : w₂ i = 0 := not_not.mp fun h ↦ hi2 ((h2 i).mp h)
        simp [hw1, hw2, hi1, hi2]
  rw [foldedWeight_eq_card_filter, hflt, Finset.card_pair hne]

/-- **Characterization of folded Hamming linear isometries**: a linear automorphism `φ` of
`Fin n → (Fin r → F)` preserves folded Hamming weight iff it acts by a block permutation `σ`
followed by right multiplication by invertible `r × r` matrices `A_1, ..., A_n ∈ GL_r(F)`. -/
theorem isFoldedLinearIsometry_iff_exists_perm_gl
    (φ : (Fin n → (Fin r → F)) ≃ₗ[F] (Fin n → (Fin r → F))) :
    IsFoldedLinearIsometry φ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (A : Fin n → Matrix.GeneralLinearGroup (Fin r) F),
        φ = blockMulPermEquiv σ A := by
  classical
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · by_cases hr : r = 0
    · subst hr
      refine ⟨Equiv.refl _, fun _ ↦ 1, ?_⟩
      ext c i j
      exact Fin.elim0 j
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      let e0 : Fin r := ⟨0, hr_pos⟩
      have hblock : ∀ j : Fin n, ∃ τj : Fin n, ∀ v : Fin r → F, ∀ i : Fin n,
          i ≠ τj → φ (blockEmbed n r j v) i = 0 := by
        intro j
        have hv0 : (Pi.single e0 (1 : F) : Fin r → F) ≠ 0 := by
          intro h
          simpa [e0] using congrFun h e0
        have hw1 : foldedWeight (φ (blockEmbed n r j (Pi.single e0 1))) = 1 := by
          rw [hφ, foldedWeight_blockEmbed hv0]
        obtain ⟨τj, hτj_ne, hτj_uniq⟩ := exists_unique_nonzero_block_of_foldedWeight_eq_one hw1
        refine ⟨τj, fun v i hi ↦ ?_⟩
        by_cases hv : v = 0
        · subst hv; simp [blockEmbed]
        · have hwv : foldedWeight (φ (blockEmbed n r j v)) = 1 := by
            rw [hφ, foldedWeight_blockEmbed hv]
          obtain ⟨k, hk_ne, hk_uniq⟩ := exists_unique_nonzero_block_of_foldedWeight_eq_one hwv
          have hk_eq : k = τj := by
            by_contra hkτ
            have h1_supp : ∀ x, φ (blockEmbed n r j (Pi.single e0 1)) x ≠ 0 ↔ x = τj :=
              fun x ↦ ⟨fun hx ↦ hτj_uniq x hx, fun hx ↦ hx ▸ hτj_ne⟩
            have h2_supp : ∀ x, φ (blockEmbed n r j v) x ≠ 0 ↔ x = k :=
              fun x ↦ ⟨fun hx ↦ hk_uniq x hx, fun hx ↦ hx ▸ hk_ne⟩
            have hsum_wt : foldedWeight
                (φ (blockEmbed n r j (Pi.single e0 1)) + φ (blockEmbed n r j v)) = 2 :=
              foldedWeight_add_eq_two_of_ne (Ne.symm hkτ) h1_supp h2_supp
            rw [← map_add, ← map_add, hφ] at hsum_wt
            by_cases hsum_v : (Pi.single e0 (1 : F) : Fin r → F) + v = 0
            · have : blockEmbed n r j (Pi.single e0 1 + v) = 0 := by rw [hsum_v, map_zero]
              rw [this, foldedWeight_zero] at hsum_wt
              omega
            · rw [foldedWeight_blockEmbed hsum_v] at hsum_wt
              omega
          subst hk_eq
          by_contra hne0
          exact hi (hk_uniq i hne0)
      choose τ hτ using hblock
      have hτ_inj : Function.Injective τ := by
        intro j₁ j₂ h12
        by_contra hne
        let f₁ : (Fin r → F) →ₗ[F] (Fin r → F) :=
          (LinearMap.proj (τ j₁)).comp (φ.toLinearMap.comp (blockEmbed n r j₁))
        let f₂ : (Fin r → F) →ₗ[F] (Fin r → F) :=
          (LinearMap.proj (τ j₁)).comp (φ.toLinearMap.comp (blockEmbed n r j₂))
        have hf₁_inj : Function.Injective f₁ := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have h0 : φ (blockEmbed n r j₁ v) = φ (blockEmbed n r j₁ 0) := by
            rw [map_zero, map_zero]
            ext i a
            by_cases hi : i = τ j₁
            · subst hi; exact congrFun hv a
            · exact congrFun (hτ j₁ v i hi) a
          exact blockEmbed_injective (φ.injective h0)
        have hf₂_inj : Function.Injective f₂ := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have h0 : φ (blockEmbed n r j₂ v) = φ (blockEmbed n r j₂ 0) := by
            rw [map_zero, map_zero]
            ext i a
            by_cases hi : i = τ j₂
            · subst hi; rw [← h12]; exact congrFun hv a
            · exact congrFun (hτ j₂ v i hi) a
          exact blockEmbed_injective (φ.injective h0)
        have hf₁_surj : Function.Surjective f₁ :=
          (LinearMap.injective_iff_surjective).mp hf₁_inj
        let v₂ : Fin r → F := Pi.single e0 1
        obtain ⟨v₁, hv₁⟩ := hf₁_surj (f₂ v₂)
        have hdiff_zero : φ (blockEmbed n r j₁ v₁ - blockEmbed n r j₂ v₂) = 0 := by
          ext i a
          rw [map_sub]
          simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
          by_cases hi : i = τ j₁
          · subst hi; exact congrFun hv₁ a
          · have hi2 : i ≠ τ j₂ := fun h ↦ hi (h.trans h12.symm)
            rw [hτ j₁ v₁ i hi, hτ j₂ v₂ i hi2]
        have hblk_zero : blockEmbed n r j₁ v₁ - blockEmbed n r j₂ v₂ = 0 :=
          φ.injective (hdiff_zero.trans (map_zero φ).symm)
        have hv₂_zero : v₂ = 0 := by
          have h0 : (blockEmbed n r j₁ v₁ - blockEmbed n r j₂ v₂) j₂ = 0 :=
            congrFun hblk_zero j₂
          simp only [Pi.sub_apply, blockEmbed, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.single_eq_of_ne (Ne.symm hne), Pi.single_eq_same, zero_sub, neg_eq_zero] at h0
          exact h0
        simpa [v₂, e0] using congrFun hv₂_zero e0
      let τPerm : Equiv.Perm (Fin n) := Equiv.ofBijective τ
        ((Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩)
      let σ : Equiv.Perm (Fin n) := τPerm.symm
      let hlin_iso (i : Fin n) : (Fin r → F) ≃ₗ[F] (Fin r → F) :=
        let g : (Fin r → F) →ₗ[F] (Fin r → F) :=
          (LinearMap.proj i).comp (φ.toLinearMap.comp (blockEmbed n r (σ i)))
        have hg_inj : Function.Injective g := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have h0 : φ (blockEmbed n r (σ i) v) = φ (blockEmbed n r (σ i) 0) := by
            rw [map_zero, map_zero]
            ext k a
            by_cases hk : k = i
            · subst hk; exact congrFun hv a
            · have hkτ : k ≠ τ (σ i) := by
                have : τ (σ i) = i := τPerm.apply_symm_apply i
                rwa [this]
              exact congrFun (hτ (σ i) v k hkτ) a
          exact blockEmbed_injective (φ.injective h0)
        LinearEquiv.ofBijective g ⟨hg_inj, (LinearMap.injective_iff_surjective).mp hg_inj⟩
      let toGL (e : (Fin r → F) ≃ₗ[F] (Fin r → F)) : Matrix.GeneralLinearGroup (Fin r) F :=
        { val := Matrix.of fun a b ↦ e (Pi.single a 1) b
          inv := Matrix.of fun a b ↦ e.symm (Pi.single a 1) b
          val_inv := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
            have hlin : (∑ c : Fin r, e (Pi.single a 1) c * e.symm (Pi.single c 1) b) =
                e.symm (∑ c : Fin r, e (Pi.single a 1) c • Pi.single c 1) b := by
              rw [map_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
            have hdecomp : (∑ c : Fin r, e (Pi.single a 1) c • Pi.single c 1) =
                e (Pi.single a 1) := by
              ext d
              simp [Pi.single_apply]
            rw [hlin, hdecomp, LinearEquiv.symm_apply_apply, Pi.single_apply]
            by_cases hab : a = b <;> simp [hab, eq_comm]
          inv_val := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
            have hlin : (∑ c : Fin r, e.symm (Pi.single a 1) c * e (Pi.single c 1) b) =
                e (∑ c : Fin r, e.symm (Pi.single a 1) c • Pi.single c 1) b := by
              rw [map_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
            have hdecomp : (∑ c : Fin r, e.symm (Pi.single a 1) c • Pi.single c 1) =
                e.symm (Pi.single a 1) := by
              ext d
              simp [Pi.single_apply]
            rw [hlin, hdecomp, LinearEquiv.apply_symm_apply, Pi.single_apply]
            by_cases hab : a = b <;> simp [hab, eq_comm] }
      let A : Fin n → Matrix.GeneralLinearGroup (Fin r) F := fun i ↦ toGL (hlin_iso i)
      refine ⟨σ, A, ?_⟩
      ext c i a
      have hc_sum : c = ∑ j : Fin n, blockEmbed n r j (c j) := by
        ext k b
        rw [Finset.sum_apply, Finset.sum_apply,
          Finset.sum_eq_single k (fun j _ hj ↦ by simp [blockEmbed, hj])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp [blockEmbed]
      conv_lhs => rw [hc_sum, map_sum]
      rw [Finset.sum_apply, Finset.sum_apply]
      have hterm : ∀ j : Fin n, j ≠ σ i → φ (blockEmbed n r j (c j)) i a = 0 := by
        intro j hj
        have hiτ : i ≠ τ j := by
          intro h
          apply hj
          exact (Equiv.eq_symm_apply τPerm).mpr h.symm
        exact congrFun (hτ j (c j) i hiτ) a
      rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ hterm j hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [blockMulPermEquiv_apply, Matrix.vecMul]
      have hmat : (c (σ i) ⬝ᵥ fun b ↦ (A i).1 b a) =
          φ (blockEmbed n r (σ i) (c (σ i))) i a := by
        simp only [dotProduct, A, toGL, Matrix.of_apply]
        have hlin : (∑ b : Fin r, c (σ i) b * hlin_iso i (Pi.single b 1) a) =
            hlin_iso i (∑ b : Fin r, c (σ i) b • Pi.single b 1) a := by
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
        have hdecomp : (∑ b : Fin r, c (σ i) b • Pi.single b 1) = c (σ i) := by
          ext d
          simp [Pi.single_apply]
        rw [hlin, hdecomp]
        rfl
      exact hmat.symm
  · rintro ⟨σ, A, rfl⟩
    exact isFoldedLinearIsometry_blockMulPermEquiv σ A

/-- **Folded code equivalence** (Definition 5): two folded linear codes `C, C'` are equivalent if
there exists a folded Hamming linear isometry `φ` mapping `C` onto `C'`. -/
def IsFoldedEquivalent (C C' : LinearArrayCode F (Fin n) (Fin r)) : Prop :=
  ∃ φ : (Fin n → (Fin r → F)) ≃ₗ[F] (Fin n → (Fin r → F)),
    IsFoldedLinearIsometry φ ∧ C.map φ.toLinearMap = C'

/-- Definitional equation for `IsFoldedEquivalent`. -/
theorem isFoldedEquivalent_def (C C' : LinearArrayCode F (Fin n) (Fin r)) :
    IsFoldedEquivalent C C' ↔
      ∃ φ : (Fin n → (Fin r → F)) ≃ₗ[F] (Fin n → (Fin r → F)),
        IsFoldedLinearIsometry φ ∧ C.map φ.toLinearMap = C' := Iff.rfl

/-- Folded code equivalence is reflexive. -/
theorem IsFoldedEquivalent.refl (C : LinearArrayCode F (Fin n) (Fin r)) :
    IsFoldedEquivalent C C :=
  ⟨LinearEquiv.refl F _, fun _ ↦ rfl, Submodule.map_id C⟩

/-- Folded code equivalence is symmetric. -/
theorem IsFoldedEquivalent.symm {C C' : LinearArrayCode F (Fin n) (Fin r)}
    (h : IsFoldedEquivalent C C') : IsFoldedEquivalent C' C := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨φ.symm, fun d ↦ ?_, ?_⟩
  · simpa using (hφ (φ.symm d)).symm
  · ext c
    simp

/-- Folded code equivalence is transitive. -/
theorem IsFoldedEquivalent.trans {C₁ C₂ C₃ : LinearArrayCode F (Fin n) (Fin r)}
    (h12 : IsFoldedEquivalent C₁ C₂) (h23 : IsFoldedEquivalent C₂ C₃) :
    IsFoldedEquivalent C₁ C₃ := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h12
  obtain ⟨φ₂, hφ₂, rfl⟩ := h23
  refine ⟨φ₁.trans φ₂, fun c ↦ ?_, ?_⟩
  · change foldedWeight (φ₂ (φ₁ c)) = foldedWeight c
    rw [hφ₂, hφ₁]
  · rw [← Submodule.map_comp]
    rfl

end FoldedIsometries

section FoldedEquivSetoid

/-- Setoid of folded code equivalence on `LinearArrayCode F (Fin n) (Fin r)`. -/
def foldedEquivSetoid (F : Type*) [Field F] (n r : ℕ) :
    Setoid (LinearArrayCode F (Fin n) (Fin r)) where
  r := IsFoldedEquivalent
  iseqv := ⟨IsFoldedEquivalent.refl, IsFoldedEquivalent.symm, IsFoldedEquivalent.trans⟩

end FoldedEquivSetoid

section FoldedIsometries

variable {F : Type*} [Field F] {n r : ℕ}

/-- Equivalent folded linear codes have equal dimension. -/
theorem IsFoldedEquivalent.finrank_eq {C C' : LinearArrayCode F (Fin n) (Fin r)}
    (h : IsFoldedEquivalent C C') :
    Module.finrank F C' = Module.finrank F C := by
  obtain ⟨φ, -, rfl⟩ := h
  exact LinearEquiv.finrank_map_eq φ C

/-- Equivalent folded linear codes have equal minimum folded Hamming distance. -/
theorem IsFoldedEquivalent.foldedMinDist_eq {C C' : LinearArrayCode F (Fin n) (Fin r)}
    (h : IsFoldedEquivalent C C') :
    foldedMinDist C' = foldedMinDist C := by
  classical
  obtain ⟨φ, hφ, rfl⟩ := h
  have hset : ((C.map φ.toLinearMap : LinearArrayCode F (Fin n) (Fin r)) :
      Set (Fin n → (Fin r → F))) = φ '' (C : Set (Fin n → (Fin r → F))) := by
    ext x; simp
  rw [foldedMinDist_eq_hammingMinDist, foldedMinDist_eq_hammingMinDist, hset,
    Set.hammingMinDist_def, Set.hammingMinDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  have hdist : ∀ c₁ c₂ : Fin n → (Fin r → F), hammingDist (φ c₁) (φ c₂) = hammingDist c₁ c₂ := by
    intro c₁ c₂
    rw [← foldedDist_eq_hammingDist, ← foldedDist_eq_hammingDist, foldedDist_def,
      ← map_sub, hφ, foldedDist_def]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, hne, heq⟩
    exact ⟨c₁, hc₁, c₂, hc₂, fun h ↦ hne (congrArg φ h), (hdist c₁ c₂).symm.trans heq⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, heq⟩
    exact ⟨φ c₁, ⟨c₁, hc₁, rfl⟩, φ c₂, ⟨c₂, hc₂, rfl⟩, fun h ↦ hne (φ.injective h),
      (hdist c₁ c₂).trans heq⟩

private def glInvTranspose (M : Matrix.GeneralLinearGroup (Fin r) F) :
    Matrix.GeneralLinearGroup (Fin r) F where
  val := (M⁻¹.1)ᵀ
  inv := (M.1)ᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]

private lemma blockMulPermEquiv_dotProduct (σ : Equiv.Perm (Fin n))
    (A : Fin n → Matrix.GeneralLinearGroup (Fin r) F)
    (c d : Fin n → (Fin r → F)) :
    ∑ i : Fin n, blockMulPermEquiv σ A c i ⬝ᵥ
      blockMulPermEquiv σ (fun i ↦ glInvTranspose (A i)) d i =
    ∑ i : Fin n, c i ⬝ᵥ d i := by
  simp only [blockMulPermEquiv_apply]
  have hterm : ∀ i : Fin n,
      (c (σ i) ᵥ* (A i).1) ⬝ᵥ (d (σ i) ᵥ* (glInvTranspose (A i)).1) = c (σ i) ⬝ᵥ d (σ i) := by
    intro i
    have h1 : (c (σ i) ᵥ* (A i).1) ⬝ᵥ (d (σ i) ᵥ* (glInvTranspose (A i)).1) =
        c (σ i) ⬝ᵥ ((A i).1 *ᵥ (d (σ i) ᵥ* (glInvTranspose (A i)).1)) :=
      (Matrix.dotProduct_mulVec (c (σ i)) (A i).1 _).symm
    have h2 : (A i).1 *ᵥ (d (σ i) ᵥ* (glInvTranspose (A i)).1) =
        (A i).1 *ᵥ ((A i)⁻¹.1 *ᵥ d (σ i)) := by
      congr 1
      exact Matrix.vecMul_transpose (A i)⁻¹.1 (d (σ i))
    rw [h1, h2, Matrix.mulVec_mulVec]
    simp
  simp_rw [hterm]
  exact Equiv.sum_comp σ fun i ↦ c i ⬝ᵥ d i

/-- **Corollary 6 (`\label{cor dual equivalence}`)**: two folded linear codes are equivalent iff
their Euclidean duals are equivalent. -/
theorem isFoldedEquivalent_foldedDual_iff {C C' : LinearArrayCode F (Fin n) (Fin r)} :
    IsFoldedEquivalent C C' ↔ IsFoldedEquivalent (foldedDual C) (foldedDual C') := by
  have hfwd : ∀ D D' : LinearArrayCode F (Fin n) (Fin r),
      IsFoldedEquivalent D D' → IsFoldedEquivalent (foldedDual D) (foldedDual D') := by
    rintro D D' ⟨φ, hφ, rfl⟩
    obtain ⟨σ, A, rfl⟩ := (isFoldedLinearIsometry_iff_exists_perm_gl φ).mp hφ
    let A' : Fin n → Matrix.GeneralLinearGroup (Fin r) F := fun i ↦ glInvTranspose (A i)
    refine ⟨blockMulPermEquiv σ A', isFoldedLinearIsometry_blockMulPermEquiv σ A', ?_⟩
    ext y
    obtain ⟨z, rfl⟩ := (blockMulPermEquiv σ A').surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_foldedDual, mem_foldedDual]
    constructor
    · intro hz x hx
      obtain ⟨c, hc, rfl⟩ := hx
      change ∑ i : Fin n, blockMulPermEquiv σ A c i ⬝ᵥ blockMulPermEquiv σ A' z i = 0
      rw [blockMulPermEquiv_dotProduct]
      exact hz c hc
    · intro h c hc
      rw [← blockMulPermEquiv_dotProduct σ A c z]
      exact h _ (Submodule.mem_map_of_mem hc)
  exact ⟨hfwd C C', fun h ↦ by
    simpa only [foldedDual_foldedDual] using hfwd (foldedDual C) (foldedDual C') h⟩

end FoldedIsometries

/-! ### 5. Singleton bounds, QMDS, MDS, and dually QMDS codes (Section 3) -/

section QMDSDefinitions

variable {F : Type*} [Field F] {n r : ℕ}

private lemma finrank_pos_of_ne_bot {C : LinearArrayCode F (Fin n) (Fin r)} (hC : C ≠ ⊥) :
    0 < Module.finrank F C := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  exact Module.finrank_pos

private lemma sub_pred_div_eq_sub_div {n k r : ℕ} (hr : 1 ≤ r) (hk : k < r * n) :
    (r * n - k - 1) / r = n - 1 - k / r := by
  have hmod : k = r * (k / r) + k % r := (Nat.div_add_mod k r).symm
  have hrem : k % r < r := Nat.mod_lt k hr
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  have hq_lt : k / r < n := by
    rw [Nat.div_lt_iff_lt_mul hr]
    omega
  have hnum : r * n - k - 1 = (r - 1 - k % r) + (n - 1 - k / r) * r := by
    have hsum_n : k / r + 1 + (n - 1 - k / r) = n := by omega
    have hrn : r * n = r * (k / r + 1 + (n - 1 - k / r)) := congrArg (r * ·) hsum_n.symm
    rw [hrn, mul_add, mul_add, mul_one, mul_comm r (n - 1 - k / r)]
    omega
  rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]

/-- **Singleton bound (Proposition 7, Item 1, `\label{singleton}`)**: every nonzero folded linear
code `C` of type `[n, r, k, d]` satisfies `k ≤ r * (n - d + 1)`. -/
theorem folded_singleton_bound_finrank {C : LinearArrayCode F (Fin n) (Fin r)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ r * (n - foldedMinDist C + 1) := by
  classical
  have hd_pos : 0 < foldedMinDist C := foldedMinDist_pos_iff.mpr hC
  have hd_le : foldedMinDist C ≤ n := foldedMinDist_le_length C
  have hk_le : n - foldedMinDist C + 1 ≤ (Set.univ : Set (Fin n)).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  obtain ⟨s, -, hs_card⟩ := Set.exists_subset_card_eq hk_le
  have hsc : sᶜ.ncard < (C : Set (Fin n → (Fin r → F))).hammingMinDist := by
    rw [← foldedMinDist_eq_hammingMinDist]
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hs_card] at hsum
    omega
  have hinj_set := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
  let f : C →ₗ[F] (s → (Fin r → F)) :=
    (LinearMap.funLeft F (Fin r → F) (Subtype.val : s → Fin n)).domRestrict C
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (congrArg Subtype.val (hinj_set hxy))
  have hfin_le : Module.finrank F C ≤ Module.finrank F (s → (Fin r → F)) :=
    LinearMap.finrank_le_finrank_of_injective hf_inj
  let _ := Fintype.ofFinite s
  have hs_fin : Fintype.card s = n - foldedMinDist C + 1 := by
    rw [Set.fintypeCard_eq_ncard, hs_card]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hs_fin, mul_comm] at hfin_le
  exact hfin_le

/-- **Relaxed Singleton bound (Proposition 7, Item 2, `\label{singleton}`)**: for `1 ≤ r` and a
nonzero folded linear code `C` of type `[n, r, k, d]`,
`d ≤ n - ⌈k / r⌉ + 1 = n - (k - 1) / r`. -/
theorem folded_singleton_bound_dist {C : LinearArrayCode F (Fin n) (Fin r)} (hC : C ≠ ⊥)
    (hr : 1 ≤ r) :
    foldedMinDist C ≤ n - (Module.finrank F C - 1) / r := by
  have hk_pos : 0 < Module.finrank F C := finrank_pos_of_ne_bot hC
  have h1 := folded_singleton_bound_finrank hC
  have hd_pos : 0 < foldedMinDist C := foldedMinDist_pos_iff.mpr hC
  have hd_le : foldedMinDist C ≤ n := foldedMinDist_le_length C
  have hmul : r * (n - foldedMinDist C + 1) = (n - foldedMinDist C) * r + r := by
    rw [mul_add, mul_one, mul_comm]
  have hcomm : (n - foldedMinDist C) * r = r * (n - foldedMinDist C) := Nat.mul_comm _ _
  have hdiv : (Module.finrank F C - 1) / r ≤ n - foldedMinDist C := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]
    omega
  omega

/-- Ceiling-division form of `folded_singleton_bound_dist`:
`d ≤ n - (k + r - 1) / r + 1`. -/
theorem folded_singleton_bound_dist_ceil {C : LinearArrayCode F (Fin n) (Fin r)} (hC : C ≠ ⊥)
    (hr : 1 ≤ r) :
    foldedMinDist C ≤ n - (Module.finrank F C + r - 1) / r + 1 := by
  have hk_pos : 0 < Module.finrank F C := finrank_pos_of_ne_bot hC
  have hceil : (Module.finrank F C + r - 1) / r = (Module.finrank F C - 1) / r + 1 := by
    have : Module.finrank F C + r - 1 = (Module.finrank F C - 1) + 1 * r := by omega
    rw [this, Nat.add_mul_div_right _ _ hr]
  have hceil_le_n : (Module.finrank F C + r - 1) / r ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]
    have := finrank_le_mul C
    have : n * r = r * n := Nat.mul_comm n r
    omega
  have h := folded_singleton_bound_dist hC hr
  omega

/-- **Dual Singleton bound (Proposition 7, Item 3, `\label{singleton}`)**: for `1 ≤ r` and a
proper folded linear code `C` (`foldedDual C ≠ ⊥`, i.e. `finrank F C < r * n`),
`d(C^⊥) ≤ ⌊k / r⌋ + 1 = (k + r) / r`. -/
theorem folded_singleton_bound_dual_dist {C : LinearArrayCode F (Fin n) (Fin r)}
    (hCdual : foldedDual C ≠ ⊥) (hr : 1 ≤ r) :
    foldedMinDist (foldedDual C) ≤ Module.finrank F C / r + 1 := by
  have h := folded_singleton_bound_dist hCdual hr
  have hdim_dual := finrank_foldedDual C
  have hdim_le := finrank_le_mul C
  have hk_lt : Module.finrank F C < r * n := by
    by_contra hge
    have h0 : Module.finrank F (foldedDual C) = 0 := by omega
    exact hCdual (Submodule.finrank_eq_zero.mp h0)
  have hsub : (r * n - Module.finrank F C - 1) / r = n - 1 - Module.finrank F C / r :=
    sub_pred_div_eq_sub_div hr hk_lt
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  have hq_lt : Module.finrank F C / r < n := by
    rw [Nat.div_lt_iff_lt_mul hr]
    omega
  rw [hdim_dual, hsub] at h
  generalize Module.finrank F C / r = q at hq_lt h ⊢
  omega

/-- **Quasi-MDS (QMDS) code (Definition 8)**: a nonzero linear code `C` of type `[n, r, k, d]`
is QMDS if `1 ≤ r` and `d = n - ⌈k / r⌉ + 1 = n - (k - 1) / r`. -/
def IsQMDS (C : LinearArrayCode F (Fin n) (Fin r)) : Prop :=
  1 ≤ r ∧ C ≠ ⊥ ∧ foldedMinDist C = n - (Module.finrank F C - 1) / r

/-- Definitional characterization of `IsQMDS`. -/
theorem isQMDS_def (C : LinearArrayCode F (Fin n) (Fin r)) :
    IsQMDS C ↔ 1 ≤ r ∧ C ≠ ⊥ ∧ foldedMinDist C = n - (Module.finrank F C - 1) / r :=
  Iff.rfl

/-- **Linear MDS code in the folded Hamming distance (Definition 8)**: a QMDS code such that
`r ∣ dim(C)` (equivalently `dim(C) = r * (n - d + 1)`). -/
def IsFoldedMDS (C : LinearArrayCode F (Fin n) (Fin r)) : Prop :=
  IsQMDS C ∧ r ∣ Module.finrank F C

/-- **Dually QMDS code (Definition 11)**: both `C` and its Euclidean dual `C^⊥` are QMDS. -/
def IsDuallyQMDS (C : LinearArrayCode F (Fin n) (Fin r)) : Prop :=
  IsQMDS C ∧ IsQMDS (foldedDual C)

/-- Definitional characterization of `IsDuallyQMDS`. -/
theorem isDuallyQMDS_def (C : LinearArrayCode F (Fin n) (Fin r)) :
    IsDuallyQMDS C ↔ IsQMDS C ∧ IsQMDS (foldedDual C) :=
  Iff.rfl

/-- A linear MDS code has `dim(C) = r * (n - d + 1)`. -/
theorem IsFoldedMDS.finrank_eq {C : LinearArrayCode F (Fin n) (Fin r)} (h : IsFoldedMDS C) :
    Module.finrank F C = r * (n - foldedMinDist C + 1) := by
  rcases h with ⟨⟨hr, hC, hd⟩, hdvd⟩
  have hk_pos : 0 < Module.finrank F C := finrank_pos_of_ne_bot hC
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    rcases m with _ | m
    · simp [hm] at hk_pos
    · omega
  have hdiv : (Module.finrank F C - 1) / r = m - 1 := by
    rw [hm]
    have hnum : r * m - 1 = (r - 1) + (m - 1) * r := by
      have hm_s : m - 1 + 1 = m := by omega
      conv_lhs => rw [← hm_s, mul_add, mul_one, mul_comm r (m - 1)]
      omega
    rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
  have hm_le : m ≤ n := by
    have := finrank_le_mul C
    rw [hm] at this
    exact Nat.le_of_mul_le_mul_left this hr
  have hm_eq : n - (n - (m - 1)) + 1 = m := by omega
  rw [hd, hdiv, hm_eq, hm]

/-- **Proposition 13 (equivalence invariance of QMDS)**: a code equivalent to a QMDS code is
QMDS. -/
theorem IsFoldedEquivalent.isQMDS {C C' : LinearArrayCode F (Fin n) (Fin r)}
    (heq : IsFoldedEquivalent C C') (hC : IsQMDS C) : IsQMDS C' := by
  rcases hC with ⟨hr, hne, hd⟩
  have hfin := heq.finrank_eq
  have hdist := heq.foldedMinDist_eq
  refine ⟨hr, ?_, ?_⟩
  · intro hbot
    have h0 : Module.finrank F C' = 0 := by subst hbot; simp
    have hpos : 0 < Module.finrank F C := finrank_pos_of_ne_bot hne
    omega
  · rw [hdist, hfin, hd]

/-- **Proposition 13 (equivalence invariance of dually QMDS)**: a code equivalent to a dually
QMDS code is dually QMDS. -/
theorem IsFoldedEquivalent.isDuallyQMDS {C C' : LinearArrayCode F (Fin n) (Fin r)}
    (heq : IsFoldedEquivalent C C') (hC : IsDuallyQMDS C) : IsDuallyQMDS C' :=
  ⟨heq.isQMDS hC.1, (isFoldedEquivalent_foldedDual_iff.mp heq).isQMDS hC.2⟩

/-- For `1 ≤ r` and `0 < k`, `(k - 1) / r = k / r` iff `¬ (r ∣ k)`. -/
lemma pred_div_eq_div_iff_not_dvd {k r : ℕ} (hr : 1 ≤ r) (hk : 0 < k) :
    (k - 1) / r = k / r ↔ ¬ r ∣ k := by
  have hmod : k = r * (k / r) + k % r := (Nat.div_add_mod k r).symm
  have hrem : k % r < r := Nat.mod_lt k hr
  rw [Nat.dvd_iff_mod_eq_zero]
  by_cases h0 : k % r = 0
  · simp only [h0, not_true_eq_false, iff_false]
    have hq_pos : 1 ≤ k / r := by
      rcases hq : k / r with _ | q
      · simp [hq, h0] at hmod; omega
      · omega
    have hnum : k - 1 = (r - 1) + (k / r - 1) * r := by
      have hq_s : k / r - 1 + 1 = k / r := by omega
      have hk_eq : k = r * (k / r - 1 + 1) := by
        rw [hq_s]
        rw [h0, add_zero] at hmod
        exact hmod
      conv_lhs => rw [hk_eq]
      rw [mul_add, mul_one, mul_comm r (k / r - 1)]
      omega
    rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
    generalize k / r = q at hq_pos ⊢
    omega
  · simp only [h0, not_false_eq_true, iff_true]
    have hnum : k - 1 = (k % r - 1) + (k / r) * r := by
      rw [mul_comm (k / r) r]; omega
    rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]

end QMDSDefinitions

end Papers.arxiv_2406_13355
