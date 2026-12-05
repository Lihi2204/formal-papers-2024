module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edison Alberto Fernández-Culma, "Extended
   derivations of algebras", arXiv:2402.06924, https://arxiv.org/abs/2402.06924, DOI:
   https://doi.org/10.1080/00927872.2024.2414393. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06924.Degenerations
public import Papers.arxiv_2402_06924.EmbeddingsAndPerfect
public import Papers.arxiv_2402_06924.Example7DimBasic

/-!
# Non-Vacuity Witnesses and Counterexamples for Extended Derivations

This module provides unconditional, non-degenerate joint-hypothesis witness theorems for the
headline results in `Papers/arxiv_2402_06924/` (`arXiv:2402.06924`):

* **3-dimensional simple Lie algebra $\mathfrak{so}_3(\mathbb{Q}) = (\mathbb{Q}^3, \times)$**:
  `crossProdRat` and `nonvacuity_so3_rat`, proving $\mu \neq 0$, anti-commutativity,
  perfectness, centerlessness, $\mathrm{QC} = \mathrm{C}$, and $\dim \mathrm{C} = 1$.
* **2-dimensional commutative algebra $\mathbb{Q} \times \mathbb{Q}$**: `prodMulRat` and
  `nonvacuity_prodMul_rat`, proving $\mu \neq 0$, commutativity, perfectness, centerlessness,
  $\mathrm{QC} = \mathrm{C}$, $\mathrm{QDer} = \mathrm{Der} \sqcup \mathrm{C}$, and
  $\dim \mathrm{C} = 2$.
* **Failure of Theorem 2.4 at $t = -1/2$ (`main.tex:480`)**: `theoremABCs_fails_at_neg_half`,
  showing via dimension count ($\dim \mathrm{LHS} = 2 \neq 4 = \dim \mathrm{RHS}$) on
  $\mathbb{Q} \times \mathbb{Q}$ that no linear isomorphism exists at $t = -1/2$.
* **Non-trivial degeneration**: `nonvacuity_degeneratesTo_noniso`, proving that
  $(\mathbb{C}^7, \mathfrak{g}_I(1))$ degenerates to the zero algebra without being isomorphic
  to it.
-/

public section

namespace Papers.arxiv_2402_06924

section CrossProdWitness

/-- The standard 3-dimensional cross product on $\mathbb{Q}^3$, realizing
$\mathfrak{so}_3(\mathbb{Q})$. -/
def crossProdRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp]
theorem crossProdRat_apply (x y : Fin 3 → ℚ) :
    crossProdRat x y =
      ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := by rfl

private theorem crossProdRat_ne_zero : crossProdRat ≠ 0 := by
  intro h
  have h01 : crossProdRat (Pi.single 0 1) (Pi.single 1 1) 2 = 0 := by
    rw [h]
    rfl
  simp at h01

private theorem isAnticommutative_crossProdRat : IsAnticommutative crossProdRat :=
  isAnticommutative_iff.mpr fun x y ↦ by ext i; fin_cases i <;> simp <;> ring

private theorem isPerfect_crossProdRat : IsPerfect crossProdRat := by
  rw [isPerfect_iff, eq_top_iff]
  intro v _
  have h12 : crossProdRat (Pi.single 1 1) (Pi.single 2 1) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp
  have h20 : crossProdRat (Pi.single 2 1) (Pi.single 0 1) = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h01 : crossProdRat (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  have hv : v = v 0 • crossProdRat (Pi.single 1 1) (Pi.single 2 1) +
      v 1 • crossProdRat (Pi.single 2 1) (Pi.single 0 1) +
      v 2 • crossProdRat (Pi.single 0 1) (Pi.single 1 1) := by
    rw [h12, h20, h01]
    ext i; fin_cases i <;> simp
  rw [hv]
  exact (derivedSubmodule crossProdRat).add_mem
    ((derivedSubmodule crossProdRat).add_mem
      ((derivedSubmodule crossProdRat).smul_mem _ (apply_mem_derivedSubmodule _ _ _))
      ((derivedSubmodule crossProdRat).smul_mem _ (apply_mem_derivedSubmodule _ _ _)))
    ((derivedSubmodule crossProdRat).smul_mem _ (apply_mem_derivedSubmodule _ _ _))

private theorem isCenterless_crossProdRat : IsCenterless crossProdRat := by
  rw [isCenterless_iff, Submodule.eq_bot_iff]
  intro z hz
  have h0 := (mem_algebraCenter_iff.mp hz (Pi.single 0 1)).1
  have h1 := (mem_algebraCenter_iff.mp hz (Pi.single 1 1)).1
  have hz0 : z 0 = 0 := by simpa using congr_fun h1 2
  have hz1 : z 1 = 0 := by simpa using congr_fun h0 2
  have hz2 : z 2 = 0 := by simpa using congr_fun h0 1
  ext i; fin_cases i <;> simp [hz0, hz1, hz2]

private theorem eq_smul_id_of_mem_quasiCentroid_crossProdRat {R : Module.End ℚ (Fin 3 → ℚ)}
    (hR : R ∈ quasiCentroidSubmodule crossProdRat) :
    ∃ c : ℚ, R = c • LinearMap.id := by
  let e₀ : Fin 3 → ℚ := Pi.single 0 1
  let e₁ : Fin 3 → ℚ := Pi.single 1 1
  let e₂ : Fin 3 → ℚ := Pi.single 2 1
  let c : ℚ := R e₀ 0
  have h := mem_quasiCentroidSubmodule_iff.mp hR
  have h00_1 := congr_fun (h e₀ e₀) 1
  have h00_2 := congr_fun (h e₀ e₀) 2
  have h11_2 := congr_fun (h e₁ e₁) 2
  have h22_1 := congr_fun (h e₂ e₂) 1
  have h01_1 := congr_fun (h e₀ e₁) 1
  have h01_2 := congr_fun (h e₀ e₁) 2
  have h02_1 := congr_fun (h e₀ e₂) 1
  have h02_2 := congr_fun (h e₀ e₂) 2
  simp only [e₀, e₁, e₂, crossProdRat_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.single_apply] at *
  norm_num at h00_1 h00_2 h11_2 h22_1 h01_1 h01_2 h02_1 h02_2
  have hr01 : R (Pi.single 0 1) 1 = 0 := by linarith
  have hr02 : R (Pi.single 0 1) 2 = 0 := by linarith
  have hr10 : R (Pi.single 1 1) 0 = 0 := by linarith
  have hr11 : R (Pi.single 1 1) 1 = R (Pi.single 0 1) 0 := by linarith
  have hr12 : R (Pi.single 1 1) 2 = 0 := by linarith
  have hr20 : R (Pi.single 2 1) 0 = 0 := by linarith
  have hr21 : R (Pi.single 2 1) 1 = 0 := by linarith
  have hr22 : R (Pi.single 2 1) 2 = R (Pi.single 0 1) 0 := by linarith
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro x
  have hx : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hRe0 : R e₀ = c • e₀ := by
    ext i; fin_cases i <;> simp [c, e₀, hr01, hr02]
  have hRe1 : R e₁ = c • e₁ := by
    ext i; fin_cases i <;> simp [c, e₀, e₁, hr10, hr11, hr12]
  have hRe2 : R e₂ = c • e₂ := by
    ext i; fin_cases i <;> simp [c, e₀, e₂, hr20, hr21, hr22]
  conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul, hRe0, hRe1, hRe2]
  ext i; fin_cases i <;> simp [e₀, e₁, e₂, mul_comm]

private theorem quasiCentroid_eq_centroid_crossProdRat :
    quasiCentroidSubmodule crossProdRat = centroidSubmodule crossProdRat := by
  apply le_antisymm
  · intro R hR
    rcases eq_smul_id_of_mem_quasiCentroid_crossProdRat hR with ⟨c, rfl⟩
    exact mem_centroidSubmodule_iff.mpr fun x y ↦ by simp
  · exact isAnticommutative_crossProdRat.isSymmOrSkew.centroidSubmodule_le_quasiCentroidSubmodule

private theorem finrank_centroid_crossProdRat :
    Module.finrank ℚ (centroidSubmodule crossProdRat) = 1 := by
  let e : centroidSubmodule crossProdRat ≃ₗ[ℚ] ℚ :=
    { toFun := fun M ↦ M.1 (Pi.single 0 1) 0
      invFun := fun c ↦ ⟨c • LinearMap.id, mem_centroidSubmodule_iff.mpr fun x y ↦ by simp⟩
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun M ↦ by
        have hM : M.1 ∈ quasiCentroidSubmodule crossProdRat :=
          isAnticommutative_crossProdRat.isSymmOrSkew.centroidSubmodule_le_quasiCentroidSubmodule
            M.2
        rcases eq_smul_id_of_mem_quasiCentroid_crossProdRat hM with ⟨c, hc⟩
        apply Subtype.ext
        change (M.1 (Pi.single 0 1) 0) • LinearMap.id = M.1
        rw [hc]
        simp
      right_inv := fun c ↦ by simp }
  rw [e.finrank_eq, Module.finrank_self]

/-- Unconditional non-vacuity witness for $\mathfrak{so}_3(\mathbb{Q}) = (\mathbb{Q}^3, \times)$:
$\mu \neq 0$, anti-commutative, symmetric-or-skew, perfect, centerless, with
$\mathrm{QC} = \mathrm{C}$ and $\dim_{\mathbb{Q}} \mathrm{C} = 1$. -/
theorem nonvacuity_so3_rat :
    crossProdRat ≠ 0 ∧
    IsAnticommutative crossProdRat ∧
    IsSymmOrSkew crossProdRat ∧
    IsPerfect crossProdRat ∧
    IsCenterless crossProdRat ∧
    quasiCentroidSubmodule crossProdRat = centroidSubmodule crossProdRat ∧
    Module.finrank ℚ (centroidSubmodule crossProdRat) = 1 :=
  ⟨crossProdRat_ne_zero, isAnticommutative_crossProdRat,
    isAnticommutative_crossProdRat.isSymmOrSkew, isPerfect_crossProdRat,
    isCenterless_crossProdRat, quasiCentroid_eq_centroid_crossProdRat,
    finrank_centroid_crossProdRat⟩

end CrossProdWitness

section ProdMulWitness

/-- Componentwise multiplication on $\mathbb{Q}^2$, realizing the 2-dimensional commutative
algebra $\mathbb{Q} \times \mathbb{Q}$. -/
def prodMulRat : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ ![x 0 * y 0, x 1 * y 1])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

@[simp]
theorem prodMulRat_apply (x y : Fin 2 → ℚ) :
    prodMulRat x y = ![x 0 * y 0, x 1 * y 1] := by rfl

private def diagEnd2 (a b : ℚ) : Module.End ℚ (Fin 2 → ℚ) where
  toFun x := ![a * x 0, b * x 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp]
private theorem diagEnd2_apply (a b : ℚ) (x : Fin 2 → ℚ) :
    diagEnd2 a b x = ![a * x 0, b * x 1] := by rfl

private theorem diagEnd2_mem_centroid (a b : ℚ) :
    diagEnd2 a b ∈ centroidSubmodule prodMulRat := by
  rw [mem_centroidSubmodule_iff]
  intro x y
  ext i; fin_cases i <;> simp <;> ring

private theorem prodMulRat_ne_zero : prodMulRat ≠ 0 := by
  intro h
  have h00 : prodMulRat (Pi.single 0 1) (Pi.single 0 1) 0 = 0 := by
    rw [h]
    rfl
  simp at h00

private theorem isCommutative_prodMulRat : IsCommutative prodMulRat :=
  isCommutative_iff.mpr fun x y ↦ by ext i; fin_cases i <;> simp [mul_comm]

private theorem isPerfect_prodMulRat : IsPerfect prodMulRat := by
  rw [isPerfect_iff, eq_top_iff]
  intro v _
  have h00 : prodMulRat (Pi.single 0 1) (Pi.single 0 1) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp
  have h11 : prodMulRat (Pi.single 1 1) (Pi.single 1 1) = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hv : v = v 0 • prodMulRat (Pi.single 0 1) (Pi.single 0 1) +
      v 1 • prodMulRat (Pi.single 1 1) (Pi.single 1 1) := by
    rw [h00, h11]
    ext i; fin_cases i <;> simp
  rw [hv]
  exact (derivedSubmodule prodMulRat).add_mem
    ((derivedSubmodule prodMulRat).smul_mem _ (apply_mem_derivedSubmodule _ _ _))
    ((derivedSubmodule prodMulRat).smul_mem _ (apply_mem_derivedSubmodule _ _ _))

private theorem isCenterless_prodMulRat : IsCenterless prodMulRat := by
  rw [isCenterless_iff, Submodule.eq_bot_iff]
  intro z hz
  have h0 := (mem_algebraCenter_iff.mp hz (Pi.single 0 1)).1
  have h1 := (mem_algebraCenter_iff.mp hz (Pi.single 1 1)).1
  have hz0 : z 0 = 0 := by simpa using congr_fun h0 0
  have hz1 : z 1 = 0 := by simpa using congr_fun h1 1
  ext i; fin_cases i <;> simp [hz0, hz1]

private theorem eq_diagEnd2_of_offDiag_zero (Q : Module.End ℚ (Fin 2 → ℚ))
    (h01 : Q (Pi.single 0 1) 1 = 0) (h10 : Q (Pi.single 1 1) 0 = 0) :
    Q = diagEnd2 (Q (Pi.single 0 1) 0) (Q (Pi.single 1 1) 1) := by
  apply LinearMap.ext
  intro x
  let e₀ : Fin 2 → ℚ := Pi.single 0 1
  let e₁ : Fin 2 → ℚ := Pi.single 1 1
  have hx : x = x 0 • e₀ + x 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hQe0 : Q e₀ = ![Q e₀ 0, 0] := by
    ext i; fin_cases i <;> simp [e₀, h01]
  have hQe1 : Q e₁ = ![0, Q e₁ 1] := by
    ext i; fin_cases i <;> simp [e₁, h10]
  conv_lhs => rw [hx, map_add, map_smul, map_smul, hQe0, hQe1]
  ext i; fin_cases i <;> simp [e₀, e₁, mul_comm]

private theorem eq_diagEnd2_of_mem_quasiCentroid {R : Module.End ℚ (Fin 2 → ℚ)}
    (hR : R ∈ quasiCentroidSubmodule prodMulRat) :
    R = diagEnd2 (R (Pi.single 0 1) 0) (R (Pi.single 1 1) 1) := by
  have h := mem_quasiCentroidSubmodule_iff.mp hR (Pi.single 0 1) (Pi.single 1 1)
  have h0 : R (Pi.single 1 1) 0 = 0 := by simpa using (congr_fun h 0).symm
  have h1 : R (Pi.single 0 1) 1 = 0 := by simpa using congr_fun h 1
  exact eq_diagEnd2_of_offDiag_zero R h1 h0

private theorem quasiCentroid_eq_centroid_prodMulRat :
    quasiCentroidSubmodule prodMulRat = centroidSubmodule prodMulRat := by
  apply le_antisymm
  · intro R hR
    rw [eq_diagEnd2_of_mem_quasiCentroid hR]
    exact diagEnd2_mem_centroid _ _
  · exact isCommutative_prodMulRat.isSymmOrSkew.centroidSubmodule_le_quasiCentroidSubmodule

private theorem quasiDerivation_eq_der_sup_centroid_prodMulRat :
    quasiDerivationSubmodule prodMulRat =
      derivationSubmodule prodMulRat ⊔ centroidSubmodule prodMulRat := by
  apply le_antisymm
  · intro Q hQ
    rcases mem_quasiDerivationSubmodule_iff.mp hQ with ⟨P, hPQ⟩
    have h01 := mem_nearlyDerivationSubmodule_iff.mp hPQ (Pi.single 0 1) (Pi.single 1 1)
    have hmul0 : prodMulRat (Pi.single 0 1) (Pi.single 1 1) = 0 := by
      ext i; fin_cases i <;> simp
    rw [hmul0, map_zero] at h01
    have h10 : Q (Pi.single 1 1) 0 = 0 := by simpa using (congr_fun h01 0).symm
    have h01' : Q (Pi.single 0 1) 1 = 0 := by simpa using (congr_fun h01 1).symm
    have hQC : Q ∈ centroidSubmodule prodMulRat := by
      rw [eq_diagEnd2_of_offDiag_zero Q h01' h10]
      exact diagEnd2_mem_centroid _ _
    exact le_sup_right (a := derivationSubmodule prodMulRat) hQC
  · refine sup_le ?_ ?_
    · intro D hD
      exact mem_quasiDerivationSubmodule_iff.mpr
        ⟨D, mem_nearlyDerivationSubmodule_iff.mpr (mem_derivationSubmodule_iff.mp hD)⟩
    · intro M hM
      refine mem_quasiDerivationSubmodule_iff.mpr ⟨(2 : ℚ) • M, ?_⟩
      rw [mem_nearlyDerivationSubmodule_iff]
      intro x y
      have hL := mem_centroidSubmodule_iff.mp hM x y
      have hR : M (prodMulRat x y) = prodMulRat x (M y) := by
        rw [isCommutative_iff.mp isCommutative_prodMulRat x y,
          mem_centroidSubmodule_iff.mp hM y x,
          isCommutative_iff.mp isCommutative_prodMulRat (M y) x]
      dsimp only
      rw [LinearMap.smul_apply, two_smul]
      nth_rw 1 [hL]
      nth_rw 1 [hR]

private theorem finrank_centroid_prodMulRat :
    Module.finrank ℚ (centroidSubmodule prodMulRat) = 2 := by
  let e : centroidSubmodule prodMulRat ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun M ↦ ![M.1 (Pi.single 0 1) 0, M.1 (Pi.single 1 1) 1]
      invFun := fun v ↦ ⟨diagEnd2 (v 0) (v 1), diagEnd2_mem_centroid (v 0) (v 1)⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun M ↦ by
        have hM : M.1 ∈ quasiCentroidSubmodule prodMulRat :=
          isCommutative_prodMulRat.isSymmOrSkew.centroidSubmodule_le_quasiCentroidSubmodule M.2
        exact Subtype.ext (eq_diagEnd2_of_mem_quasiCentroid hM).symm
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Unconditional non-vacuity witness for $\mathbb{Q} \times \mathbb{Q}$: $\mu \neq 0$,
commutative, symmetric-or-skew, perfect, centerless, with $\mathrm{QC} = \mathrm{C}$,
$\mathrm{QDer} = \mathrm{Der} \sqcup \mathrm{C}$, and $\dim_{\mathbb{Q}} \mathrm{C} = 2$. -/
theorem nonvacuity_prodMul_rat :
    prodMulRat ≠ 0 ∧
    IsCommutative prodMulRat ∧
    IsSymmOrSkew prodMulRat ∧
    IsPerfect prodMulRat ∧
    IsCenterless prodMulRat ∧
    quasiCentroidSubmodule prodMulRat = centroidSubmodule prodMulRat ∧
    quasiDerivationSubmodule prodMulRat =
      derivationSubmodule prodMulRat ⊔ centroidSubmodule prodMulRat ∧
    Module.finrank ℚ (centroidSubmodule prodMulRat) = 2 :=
  ⟨prodMulRat_ne_zero, isCommutative_prodMulRat, isCommutative_prodMulRat.isSymmOrSkew,
    isPerfect_prodMulRat, isCenterless_prodMulRat, quasiCentroid_eq_centroid_prodMulRat,
    quasiDerivation_eq_der_sup_centroid_prodMulRat, finrank_centroid_prodMulRat⟩

end ProdMulWitness

section Theorem24BoundaryAndDegeneration

/-- **Failure of Theorem 2.4 at $t = -1/2$ (`main.tex:480`)**: On $\mathbb{Q} \times \mathbb{Q}$,
$\mathcal{T}(-1/2)$ has dimension $2$ (Proposition 2.7), whereas
$\mathcal{D}(2, 1, 1) \times \mathrm{C}$ has dimension $2 + 2 = 4$ (Proposition 2.5), so no linear
isomorphism exists between them. -/
theorem theoremABCs_fails_at_neg_half :
    IsEmpty (tDerivationSubmodule prodMulRat (-(2⁻¹ : ℚ)) ≃ₗ[ℚ]
      alphaBetaGammaDerivationSubmodule prodMulRat (1 - 2 * -(2⁻¹ : ℚ)) 1 1 ×
        centroidSubmodule prodMulRat) := by
  refine ⟨fun e ↦ ?_⟩
  rcases nonvacuity_prodMul_rat with ⟨_, _, hSymm, hPerf, _, hQC, hQDer, hFin⟩
  have hL : Module.finrank ℚ (tDerivationSubmodule prodMulRat (-(2⁻¹ : ℚ))) = 2 := by
    rw [(prop2_7_tDerivationNegHalfEquivCentroid hSymm hPerf hQC hQDer).finrank_eq, hFin]
  have htwo : (1 - 2 * -(2⁻¹ : ℚ) : ℚ) = 2 := by norm_num
  have hR : Module.finrank ℚ
      (alphaBetaGammaDerivationSubmodule prodMulRat (1 - 2 * -(2⁻¹ : ℚ)) 1 1 ×
        centroidSubmodule prodMulRat) = 4 := by
    rw [htwo, prop2_5_alphaBetaGamma_two_eq_centroid hSymm hPerf hQDer, Module.finrank_prod, hFin]
  have heq : (2 : ℕ) = 4 := by
    rw [← hL, ← hR]
    exact e.finrank_eq
  omega

/-- **Non-trivial degeneration witness**: Over $\mathbb{C}$, the 7-dimensional Lie algebra
$\mathfrak{g}_I(1)$ degenerates to the zero algebra $(0 : \mathrm{BilinSpace}\ \mathbb{C}\ 7)$
via $g_k = (k + 1) I \in \mathrm{GL}_7(\mathbb{C})$, while the two algebras are not isomorphic. -/
theorem nonvacuity_degeneratesTo_noniso :
    DegeneratesTo (gI (1 : ℂ)) (0 : BilinSpace ℂ 7) ∧
    ¬ AreIsomorphic (gI (1 : ℂ)) (0 : BilinSpace ℂ 7) := by
  refine ⟨?_, ?_⟩
  · let T (k : ℕ) : (Fin 7 → ℂ) ≃ₗ[ℂ] (Fin 7 → ℂ) :=
      { toFun := fun x ↦ ((k : ℂ) + 1) • x
        invFun := fun x ↦ ((k : ℂ) + 1)⁻¹ • x
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun a x ↦ smul_comm _ a x
        left_inv := fun x ↦ by
          dsimp only
          rw [smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k), one_smul]
        right_inv := fun x ↦ by
          dsimp only
          rw [smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), one_smul] }
    let g (k : ℕ) : LinearMap.GeneralLinearGroup ℂ (Fin 7 → ℂ) :=
      LinearMap.GeneralLinearGroup.ofLinearEquiv (T k)
    have hact (k : ℕ) :
        bilinToContMultilinear (glActBilin (g k) (gI (1 : ℂ))) =
          ((k : ℂ) + 1)⁻¹ • bilinToContMultilinear (gI (1 : ℂ)) := by
      ext v i
      have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      simp only [bilinToContMultilinear_apply, glActBilin_apply,
        smul_apply, Pi.smul_apply, smul_eq_mul]
      change ((k : ℂ) + 1) *
          gI (1 : ℂ) (((k : ℂ) + 1)⁻¹ • v 0) (((k : ℂ) + 1)⁻¹ • v 1) i =
        ((k : ℂ) + 1)⁻¹ * gI (1 : ℂ) (v 0) (v 1) i
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hk]
    have htendReal : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have htendC : Filter.Tendsto (fun k : ℕ ↦ ((k : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have hcomp : (fun k : ℕ ↦ ((k : ℂ) + 1)⁻¹) =
          fun k : ℕ ↦ Complex.ofReal (((k : ℝ) + 1)⁻¹) := by
        ext k; simp
      rw [hcomp]
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp htendReal
    have htend : Filter.Tendsto
        (fun k : ℕ ↦ bilinToContMultilinear (glActBilin (g k) (gI (1 : ℂ))))
        Filter.atTop (nhds (bilinToContMultilinear (0 : BilinSpace ℂ 7))) := by
      have heq : (fun k : ℕ ↦ bilinToContMultilinear (glActBilin (g k) (gI (1 : ℂ)))) =
          fun k : ℕ ↦ ((k : ℂ) + 1)⁻¹ • bilinToContMultilinear (gI (1 : ℂ)) :=
        funext hact
      have h0 : (0 : ℂ) • bilinToContMultilinear (gI (1 : ℂ)) =
          bilinToContMultilinear (0 : BilinSpace ℂ 7) := by
        ext v i; simp
      rw [heq, ← h0]
      exact htendC.smul_const (bilinToContMultilinear (gI (1 : ℂ)))
    exact degeneratesTo_iff.mpr (mem_closure_of_tendsto htend
      (Filter.Eventually.of_forall fun k ↦ mem_glOrbit_iff.mpr ⟨g k, rfl⟩))
  · intro h
    rcases areIsomorphic_iff.mp h with ⟨T, hT⟩
    have h01 := (isAlgebraIso_iff.mp hT) (Pi.single 0 1) (Pi.single 1 1)
    rw [(gI_basis_brackets (1 : ℂ)).1] at h01
    have hzero : (0 : BilinSpace ℂ 7) (T (Pi.single 0 1)) (T (Pi.single 1 1)) = 0 := rfl
    rw [hzero, ← map_zero T] at h01
    have hinj := congr_fun (T.injective h01) 2
    simp at hinj

end Theorem24BoundaryAndDegeneration

end Papers.arxiv_2402_06924

end
