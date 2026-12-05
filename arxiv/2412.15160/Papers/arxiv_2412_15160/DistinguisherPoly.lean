module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.QuasiGRS

/-!
# Empty-Set Shortening and Maximal Polynomial Degree for Quasi-GRS Codes

Empty-set shortening dimension invariance and maximal polynomial degree `polyMaxDeg` API
for Section 4 of `arXiv:2412.15160v2` (`One_file.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open TauCeti CodingTheory Polynomial

/-! ### Empty-set shortening -/

section EmptyShortening

private def shortenEmptyLinearEquiv (F ι : Type*) [Field F] :
    (ι → F) ≃ₗ[F] ({x : ι | x ∉ (∅ : Finset ι)} : Set ι) → F where
  toFun x j := x j.1
  invFun y i := y ⟨i, Finset.notMem_empty i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem map_shortenEmptyLinearEquiv_eq {F ι : Type*} [Field F] (C : LinearCode F ι) :
    C.map (shortenEmptyLinearEquiv F ι).toLinearMap =
      shorten C {x | x ∉ (∅ : Finset ι)} := by
  ext y
  rw [Submodule.mem_map, mem_shorten]
  constructor
  · rintro ⟨x, hxC, rfl⟩
    exact ⟨x, hxC, fun i hi ↦ False.elim (hi (Finset.notMem_empty i)), fun _ ↦ rfl⟩
  · rintro ⟨x, hxC, _, hxy⟩
    exact ⟨x, hxC, funext fun j ↦ hxy j⟩

/-- Shortening a linear code at the empty finset `∅` preserves its dimension. -/
theorem finrank_shorten_empty {F ι : Type*} [Field F] (C : LinearCode F ι) :
    Module.finrank F (shorten C {x | x ∉ (∅ : Finset ι)}) = Module.finrank F C := by
  rw [← map_shortenEmptyLinearEquiv_eq]
  exact (shortenEmptyLinearEquiv F ι).finrank_map_eq C

/-- Shortening a linear code at `∅` preserves the dimension of its Schur square. -/
theorem finrank_schurSquare_shorten_empty {F ι : Type*} [Field F] (C : LinearCode F ι) :
    Module.finrank F (schurSquare (shorten C {x | x ∉ (∅ : Finset ι)})) =
      Module.finrank F (schurSquare C) := by
  rw [← map_shortenEmptyLinearEquiv_eq]
  have hsq :
      schurSquare (C.map (shortenEmptyLinearEquiv F ι).toLinearMap) =
        (schurSquare C).map (shortenEmptyLinearEquiv F ι).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [schurSquare_def, schurCode_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a * b, mul_mem_schurSquare ha hb, ?_⟩
      ext j
      rfl
    · rw [Submodule.map_le_iff_le_comap, schurSquare_def, schurCode_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change (shortenEmptyLinearEquiv F ι) (a * b) ∈
        schurSquare (C.map (shortenEmptyLinearEquiv F ι).toLinearMap)
      have hmul : (shortenEmptyLinearEquiv F ι) (a * b) =
          (shortenEmptyLinearEquiv F ι) a * (shortenEmptyLinearEquiv F ι) b := rfl
      rw [hmul]
      exact mul_mem_schurSquare (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)
  rw [hsq]
  exact (shortenEmptyLinearEquiv F ι).finrank_map_eq (schurSquare C)

end EmptyShortening

/-! ### Maximal polynomial degree `polyMaxDeg` -/

section PolyMaxDeg

/-- Maximal natural degree of nonzero polynomials in a polynomial subspace `P ≤ R[X]`,
defined as `sSup (Polynomial.natDegree '' {f : R[X] | f ∈ P ∧ f ≠ 0})` (evaluating to `0` when
`P = ⊥` or when degrees are unbounded). -/
def polyMaxDeg {R : Type*} [Semiring R] (P : Submodule R R[X]) : ℕ :=
  sSup (Polynomial.natDegree '' {f : R[X] | f ∈ P ∧ f ≠ 0})

/-- Defining `sSup` formula for `polyMaxDeg P`. -/
theorem polyMaxDeg_def {R : Type*} [Semiring R] (P : Submodule R R[X]) :
    polyMaxDeg P = sSup (Polynomial.natDegree '' {f : R[X] | f ∈ P ∧ f ≠ 0}) := (rfl)

private theorem bddAbove_natDegree_of_finiteDimensional {F : Type*} [Field F]
    (P : Submodule F F[X]) [FiniteDimensional F P] :
    BddAbove (Polynomial.natDegree '' {f : F[X] | f ∈ P ∧ f ≠ 0}) := by
  let b := Module.finBasis F P
  refine ⟨Finset.univ.sup fun i ↦ (b i : F[X]).natDegree, ?_⟩
  rintro _ ⟨f, ⟨hfP, _⟩, rfl⟩
  have hsum : f = ∑ i, b.repr ⟨f, hfP⟩ i • (b i : F[X]) := by
    simpa only [map_sum, map_smul, Submodule.coe_subtype] using
      congrArg P.subtype (b.sum_repr ⟨f, hfP⟩).symm
  rw [hsum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  exact (Polynomial.natDegree_smul_le _ _).trans
    (Finset.le_sup (f := fun i ↦ (b i : F[X]).natDegree) (Finset.mem_univ i))

/-- Every nonzero polynomial `f ∈ P` in a finite-dimensional subspace `P ≤ F[X]` satisfies
`f.natDegree ≤ polyMaxDeg P`. -/
theorem natDegree_le_polyMaxDeg {F : Type*} [Field F] {P : Submodule F F[X]}
    [FiniteDimensional F P] {f : F[X]} (hf : f ∈ P) (hf0 : f ≠ 0) :
    f.natDegree ≤ polyMaxDeg P :=
  le_csSup (bddAbove_natDegree_of_finiteDimensional P) ⟨f, ⟨hf, hf0⟩, rfl⟩

/-- Any finite-dimensional polynomial subspace `P ≤ F[X]` is contained in
`Polynomial.degreeLT F (polyMaxDeg P + 1)`. -/
theorem le_degreeLT_polyMaxDeg_add_one {F : Type*} [Field F] (P : Submodule F F[X])
    [FiniteDimensional F P] :
    P ≤ Polynomial.degreeLT F (polyMaxDeg P + 1) := by
  intro f hf
  by_cases hf0 : f = 0
  · subst hf0
    exact Submodule.zero_mem _
  · rw [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hf0]
    exact Nat.lt_succ_of_le (natDegree_le_polyMaxDeg hf hf0)

/-- When `P ≤ Polynomial.degreeLT F n`, `P` is contained in
`Polynomial.degreeLT F (polyMaxDeg P + 1)`. -/
theorem le_degreeLT_polyMaxDeg_add_one_of_le_degreeLT {F : Type*} [Field F]
    {P : Submodule F F[X]} {n : ℕ} (hP : P ≤ Polynomial.degreeLT F n) :
    P ≤ Polynomial.degreeLT F (polyMaxDeg P + 1) := by
  have := Submodule.finiteDimensional_of_le hP
  exact le_degreeLT_polyMaxDeg_add_one P

/-- If `P ≤ Polynomial.degreeLT F n`, then `polyMaxDeg P ≤ n - 1`. -/
theorem polyMaxDeg_le_of_le_degreeLT {F : Type*} [Field F] {P : Submodule F F[X]} {n : ℕ}
    (hP : P ≤ Polynomial.degreeLT F n) :
    polyMaxDeg P ≤ n - 1 := by
  rw [polyMaxDeg_def]
  rcases Set.eq_empty_or_nonempty (Polynomial.natDegree '' {f : F[X] | f ∈ P ∧ f ≠ 0}) with
    he | hne
  · rw [he]
    simp
  · refine csSup_le hne ?_
    rintro _ ⟨f, ⟨hfP, hf0⟩, rfl⟩
    have hlt : f.natDegree < n :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp (hP hfP))
    omega

/-- A nonzero finite-dimensional polynomial subspace `P ≤ F[X]` contains a nonzero polynomial of
degree equal to `polyMaxDeg P`. -/
theorem exists_natDegree_eq_polyMaxDeg {F : Type*} [Field F] {P : Submodule F F[X]}
    [FiniteDimensional F P] (hP : P ≠ ⊥) :
    ∃ f ∈ P, f ≠ 0 ∧ f.natDegree = polyMaxDeg P := by
  obtain ⟨g, hgP, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hne : (Polynomial.natDegree '' {f : F[X] | f ∈ P ∧ f ≠ 0}).Nonempty :=
    ⟨g.natDegree, g, ⟨hgP, hg0⟩, rfl⟩
  have hmem := Nat.sSup_mem hne (bddAbove_natDegree_of_finiteDimensional P)
  obtain ⟨f, ⟨hfP, hf0⟩, hfdeg⟩ := hmem
  exact ⟨f, hfP, hf0, hfdeg⟩

/-- The maximal degree of `Polynomial.degreeLT F k` is `k - 1`. -/
@[simp]
theorem polyMaxDeg_degreeLT {F : Type*} [Field F] (k : ℕ) :
    polyMaxDeg (Polynomial.degreeLT F k) = k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hbot : Polynomial.degreeLT F 0 = ⊥ :=
      Submodule.finrank_eq_zero.mp (Polynomial.finrank_degreeLT 0)
    rw [hbot, polyMaxDeg_def]
    simp
  · refine le_antisymm (polyMaxDeg_le_of_le_degreeLT le_rfl) ?_
    have hX : (X : F[X]) ^ (k - 1) ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr (by omega)
    have hle := natDegree_le_polyMaxDeg hX (pow_ne_zero (k - 1) Polynomial.X_ne_zero)
    simpa [Polynomial.natDegree_X_pow] using hle

/-- In any polynomial `ℓ`-quasi-GRS subspace `P` of parameter `k` with `1 ≤ ℓ`, the maximal
degree satisfies `k ≤ polyMaxDeg P`. -/
theorem le_polyMaxDeg_of_isPolyQuasiGRS {F : Type*} [Field F] {k ℓ : ℕ} {P : Submodule F F[X]}
    (hP : IsPolyQuasiGRS k ℓ P) (hℓ : 1 ≤ ℓ) :
    k ≤ polyMaxDeg P := by
  have := hP.finiteDimensional
  rw [isPolyQuasiGRS_def] at hP
  obtain ⟨_, P₁, hsum, _, _, hfin₁, hdim₁, hinf⟩ := hP
  have hP₁ne : P₁ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim₁
    omega
  obtain ⟨f, hf₁, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₁ne
  have hfP : f ∈ P := (hsum ▸ le_sup_right) hf₁
  have hfnot : f ∉ Polynomial.degreeLT F k := by
    intro hfdeg
    have hbot : f ∈ (⊥ : Submodule F F[X]) := hinf ▸ Submodule.mem_inf.mpr ⟨hf₁, hfdeg⟩
    exact hf0 ((Submodule.mem_bot F).mp hbot)
  have hkdeg : k ≤ f.natDegree := by
    rw [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hf0] at hfnot
    exact Nat.le_of_not_lt hfnot
  exact hkdeg.trans (natDegree_le_polyMaxDeg hfP hf0)

/-- In a polynomial `0`-quasi-GRS subspace `P` of parameter `k`, the maximal degree equals
`k - 1`. -/
theorem polyMaxDeg_eq_of_isPolyQuasiGRS_zero {F : Type*} [Field F] {k : ℕ}
    {P : Submodule F F[X]} (hP : IsPolyQuasiGRS k 0 P) :
    polyMaxDeg P = k - 1 := by
  rw [isPolyQuasiGRS_zero_iff.mp hP, polyMaxDeg_degreeLT]

/-- Any polynomial `ℓ`-quasi-GRS subspace `P` of parameter `k ≥ 1` is nontrivial. -/
theorem IsPolyQuasiGRS.ne_bot {F : Type*} [Field F] {k ℓ : ℕ} {P : Submodule F F[X]}
    (hP : IsPolyQuasiGRS k ℓ P) (hk : 1 ≤ k) : P ≠ ⊥ := by
  intro hbot
  have h := hP.finrank_eq
  rw [hbot, finrank_bot] at h
  omega

/-- Every polynomial `ℓ`-quasi-GRS subspace `P` of parameter `k ≥ 1` contains a nonzero
polynomial attaining `polyMaxDeg P`. -/
theorem exists_natDegree_eq_polyMaxDeg_of_isPolyQuasiGRS {F : Type*} [Field F] {k ℓ : ℕ}
    {P : Submodule F F[X]} (hP : IsPolyQuasiGRS k ℓ P) (hk : 1 ≤ k) :
    ∃ f ∈ P, f ≠ 0 ∧ f.natDegree = polyMaxDeg P := by
  have := hP.finiteDimensional
  exact exists_natDegree_eq_polyMaxDeg (hP.ne_bot hk)

end PolyMaxDeg


end Papers.arxiv_2412_15160
