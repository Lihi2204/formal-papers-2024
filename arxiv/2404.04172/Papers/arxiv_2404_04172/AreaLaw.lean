module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.LatticeSum

import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Bipartite Gibbs Variational Bound and Conditional Thermal Area Law

This module proves the conditional thermal area law for long-range $k$-local quantum spin
systems (Theorem 1 and Supplementary Material Section II of Kim–Kuwahara–Saito, *Thermal Area Law
in Long-Range Interacting Systems*, `arXiv:2404.04172v3`, PRL 134, 020402 (2025)), using only
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».partialTraceRight_posDef`, `partialTraceLeft_posDef`,
  `isDensityMatrix_kronecker`, `vonNeumannEntropy_kronecker_posDef`: positive-definite partial
  traces and entropy additivity $S(\rho_A \otimes \rho_B) = S(\rho_A) + S(\rho_B)$.
- `Papers.«arxiv-2404.04172».bipartiteDensity_gibbsDensity`, `bipartiteMutualInfo_gibbsDensity_le`:
  Gibbs variational bound canceling internal terms $H_A, H_B$.
- `Papers.«arxiv-2404.04172».leftFactor`, `rightFactor`, `l2_opNorm_inclusion_le`,
  `l2_opNorm_inclusion_eq`, `trace_kron_sub_bipartiteDensity_mul_kronecker`: canonical matrix-unit
  block tensor-product decomposition and correlation-function bridge.
- `Papers.«arxiv-2404.04172».thermalAreaLaw_twoLocal`, `thermalAreaLaw_twoLocal_pow_four`:
  $2$-local thermal area law under single-site clustering.
- `Papers.«arxiv-2404.04172».thermalAreaLaw_kLocal`, `thermalAreaLaw_kLocal_of_unrestricted`:
  general $k$-local thermal area law under multi-site clustering.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Theorem 1 (`clustering`, `main_thm`) and main-text proof outline (`boundary_int_ineq`,
  `derivation_1`–`derivation_3`): `thermalAreaLaw_twoLocal`, `thermalAreaLaw_twoLocal_pow_four`.
- SM Section II Theorem (`main_thm_2`, `supp_main_thm`; Gibbs variational bound
  `supp_derivation_2`–`supp_derivation_6`): `bipartiteMutualInfo_gibbsDensity_le`, `leftFactor`,
  `rightFactor`, `thermalAreaLaw_kLocal`, `thermalAreaLaw_kLocal_of_unrestricted`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Positive-Definite Partial Traces and Product-State Entropy -/

section ProductEntropy

/-- Tracing out the right subsystem preserves strict positive definiteness when the traced
subsystem is nonempty. -/
theorem partialTraceRight_posDef {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [Nonempty n]
    {M : Matrix (m × n) (m × n) 𝕜} (hM : M.PosDef) :
    M.partialTraceRight.PosDef := by
  have hHerm : M.partialTraceRight.IsHermitian := by
    rw [IsHermitian, ← partialTraceRight_conjTranspose, hM.isHermitian.eq]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  have hblock (k : n) :
      0 < x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M (i, k) (j, k) * xj :=
    (hM.submatrix (e := fun i : m ↦ (i, k)) fun a b hab ↦ (Prod.ext_iff.mp hab).1).2 hx
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M.partialTraceRight i j * xj) =
        ∑ k : n, x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M (i, k) (j, k) * xj := by
    simp only [partialTraceRight_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hsum]
  exact Finset.sum_pos (fun k _ ↦ hblock k) Finset.univ_nonempty

/-- Tracing out the left subsystem preserves strict positive definiteness when the traced
subsystem is nonempty. -/
theorem partialTraceLeft_posDef {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Nonempty m]
    {M : Matrix (m × n) (m × n) 𝕜} (hM : M.PosDef) :
    M.partialTraceLeft.PosDef := by
  have hHerm : M.partialTraceLeft.IsHermitian := by
    rw [IsHermitian, ← partialTraceLeft_conjTranspose, hM.isHermitian.eq]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  have hblock (k : m) :
      0 < x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M (k, i) (k, j) * xj :=
    (hM.submatrix (e := fun i : n ↦ (k, i)) fun a b hab ↦ (Prod.ext_iff.mp hab).2).2 hx
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M.partialTraceLeft i j * xj) =
        ∑ k : m, x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M (k, i) (k, j) * xj := by
    simp only [partialTraceLeft_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hsum]
  exact Finset.sum_pos (fun k _ ↦ hblock k) Finset.univ_nonempty

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {ρA : Matrix m m 𝕜} {ρB : Matrix n n 𝕜}
    (hρA : ρA.IsDensityMatrix) (hρB : ρB.IsDensityMatrix) :
    (ρA ⊗ₖ ρB).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨hρA.posSemidef.kronecker hρB.posSemidef, ?_⟩
  rw [trace_kronecker, hρA.trace, hρB.trace, mul_one]

/-- Additivity of von Neumann entropy on product states `ρA ⊗ₖ ρB` of positive definite density
matrices: `S(ρA ⊗ₖ ρB) = S(ρA) + S(ρB)`. -/
theorem vonNeumannEntropy_kronecker_posDef {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρA : Matrix m m 𝕜} {ρB : Matrix n n 𝕜}
    (hρA_pos : ρA.PosDef) (hρA : ρA.IsDensityMatrix)
    (hρB_pos : ρB.PosDef) (hρB : ρB.IsDensityMatrix) :
    (ρA ⊗ₖ ρB).vonNeumannEntropy = ρA.vonNeumannEntropy + ρB.vonNeumannEntropy := by
  have hAB_pos : (ρA ⊗ₖ ρB).PosDef := hρA_pos.kronecker hρB_pos
  rw [hAB_pos.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hρA_pos.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hρB_pos.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hρA_pos.cfc_log_kronecker hρB_pos, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, trace_add, trace_kronecker, trace_kronecker,
    hρA.trace, hρB.trace, mul_one, one_mul, map_add]
  ring

end ProductEntropy

/-! ### Section 2: Bipartite Gibbs Density and Variational Mutual-Information Bound -/

section GibbsVariationalBound

private lemma submatrix_sum {R m n m' n' ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix m n R) (e₁ : m' → m) (e₂ : n' → n) :
    (∑ i ∈ s, f i).submatrix e₁ e₂ = ∑ i ∈ s, (f i).submatrix e₁ e₂ := by
  ext; simp [Matrix.sum_apply]

private lemma exp_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : n ≃ m) (X : Matrix m m 𝕜) :
    NormedSpace.exp (X.submatrix e e) = (NormedSpace.exp X).submatrix e e := by
  ext p q
  refine exp_apply_eq_of_forall_pow_apply_eq (X.submatrix e e) X p q (e p) (e q) fun k ↦ ?_
  have hpow : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
    induction k with
    | zero => ext a b; simp [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext a b
      simp only [submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e fun j ↦ (X ^ k) (e a) j * X j (e b)
  rw [hpow, submatrix_apply]

private lemma trace_submatrix_equiv {R m n : Type*} [AddCommMonoid R] [Fintype m] [Fintype n]
    (e : n ≃ m) (X : Matrix m m R) : (X.submatrix e e).trace = X.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ X i i

/-- Reindexing `Matrix.gibbsDensity H ε` along `bipartiteEquiv` equals the Gibbs density of
the reindexed Hamiltonian `bipartiteDensity hAB hUnion H`. -/
theorem bipartiteDensity_gibbsDensity {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (H : Matrix (Λ → S) (Λ → S) ℂ) (ε : ℝ) :
    bipartiteDensity hAB hUnion (Matrix.gibbsDensity H ε) =
      Matrix.gibbsDensity (bipartiteDensity hAB hUnion H) ε := by
  let e := bipartiteEquiv (S := S) hAB hUnion
  rw [bipartiteDensity_def, gibbsDensity_def, gibbsDensity_def, bipartiteDensity_def]
  have harg : (-(ε⁻¹ • H)).submatrix e.symm e.symm = -(ε⁻¹ • H.submatrix e.symm e.symm) := by
    ext p q; simp
  have hexp : (NormedSpace.exp (-(ε⁻¹ • H))).submatrix e.symm e.symm =
      NormedSpace.exp (-(ε⁻¹ • H.submatrix e.symm e.symm)) := by
    rw [← harg, exp_submatrix_equiv]
  have htr : (NormedSpace.exp (-(ε⁻¹ • H))).trace =
      (NormedSpace.exp (-(ε⁻¹ • H.submatrix e.symm e.symm))).trace := by
    rw [← hexp, trace_submatrix_equiv]
  change ((RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace)⁻¹ •
      NormedSpace.exp (-(ε⁻¹ • H))).submatrix e.symm e.symm =
    (RCLike.re (NormedSpace.exp (-(ε⁻¹ • H.submatrix e.symm e.symm))).trace)⁻¹ •
      NormedSpace.exp (-(ε⁻¹ • H.submatrix e.symm e.symm))
  rw [htr, ← hexp]; rfl

/-- Under `bipartiteEquiv`, the local inclusion of an operator supported on `A` becomes `x ⊗ₖ 1`.
-/
theorem submatrix_bipartiteEquiv_inclusion_left {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (x : Matrix (A → S) (A → S) ℂ) :
    (TauCeti.QuantumSpin.inclusion (hUnion ▸ Finset.subset_union_left) x).submatrix
        (bipartiteEquiv hAB hUnion).symm (bipartiteEquiv hAB hUnion).symm =
      x ⊗ₖ (1 : Matrix (B → S) (B → S) ℂ) := by
  let hAΛ : A ⊆ Λ := hUnion ▸ Finset.subset_union_left
  let hBΛ : B ⊆ Λ := hUnion ▸ Finset.subset_union_right
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [submatrix_apply, TauCeti.QuantumSpin.inclusion_apply, kroneckerMap_apply,
    Matrix.one_apply]
  have hres (r : (A → S) × (B → S)) :
      Finset.restrict₂ (π := fun _ ↦ S) hAΛ ((bipartiteEquiv hAB hUnion).symm r) = r.1 :=
    funext fun a ↦ bipartiteEquiv_symm_apply_of_mem_left hAB hUnion r a.2
  have hcond : (∀ i : Λ, (i : L) ∉ A →
      (bipartiteEquiv hAB hUnion).symm (p₁, p₂) i =
        (bipartiteEquiv hAB hUnion).symm (q₁, q₂) i) ↔ p₂ = q₂ := by
    refine ⟨fun h ↦ funext fun b ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi : (b : L) ∉ A := Finset.disjoint_right.mp hAB b.2
      have heq := h ⟨b.1, hBΛ b.2⟩ hi
      rw [bipartiteEquiv_symm_apply_of_mem_right hAB hUnion _ b.2,
        bipartiteEquiv_symm_apply_of_mem_right hAB hUnion _ b.2] at heq
      exact heq
    · have hiB : (i : L) ∈ B := (Finset.mem_union.mp (hUnion.symm ▸ i.2)).resolve_left hi
      rw [bipartiteEquiv_symm_apply_of_mem_right hAB hUnion _ hiB,
        bipartiteEquiv_symm_apply_of_mem_right hAB hUnion _ hiB, h]
  rw [hres, hres, if_congr hcond rfl rfl]
  by_cases hpq : p₂ = q₂ <;> simp [hpq]

/-- Under `bipartiteEquiv`, the local inclusion of an operator supported on `B` becomes `1 ⊗ₖ y`.
-/
theorem submatrix_bipartiteEquiv_inclusion_right {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (y : Matrix (B → S) (B → S) ℂ) :
    (TauCeti.QuantumSpin.inclusion (hUnion ▸ Finset.subset_union_right) y).submatrix
        (bipartiteEquiv hAB hUnion).symm (bipartiteEquiv hAB hUnion).symm =
      (1 : Matrix (A → S) (A → S) ℂ) ⊗ₖ y := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [submatrix_apply, TauCeti.QuantumSpin.inclusion_apply, kroneckerMap_apply,
    Matrix.one_apply]
  have hres (r : (A → S) × (B → S)) :
      Finset.restrict₂ (π := fun _ ↦ S) (hUnion ▸ Finset.subset_union_right)
        ((bipartiteEquiv hAB hUnion).symm r) = r.2 :=
    funext fun b ↦ bipartiteEquiv_symm_apply_of_mem_right hAB hUnion r b.2
  have hcond : (∀ i : Λ, (i : L) ∉ B →
      (bipartiteEquiv hAB hUnion).symm (p₁, p₂) i =
        (bipartiteEquiv hAB hUnion).symm (q₁, q₂) i) ↔ p₁ = q₁ := by
    refine ⟨fun h ↦ funext fun a ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi : (a : L) ∉ B := Finset.disjoint_left.mp hAB a.2
      have heq := h ⟨a.1, (hUnion ▸ Finset.mem_union_left B a.2)⟩ hi
      rw [bipartiteEquiv_symm_apply_of_mem_left hAB hUnion _ a.2,
        bipartiteEquiv_symm_apply_of_mem_left hAB hUnion _ a.2] at heq
      exact heq
    · have hiA : (i : L) ∈ A := (Finset.mem_union.mp (hUnion.symm ▸ i.2)).resolve_right hi
      rw [bipartiteEquiv_symm_apply_of_mem_left hAB hUnion _ hiA,
        bipartiteEquiv_symm_apply_of_mem_left hAB hUnion _ hiA, h]
  rw [hres, hres, if_congr hcond rfl rfl]
  by_cases hpq : p₁ = q₁ <;> simp [hpq]

/-- Under `bipartiteEquiv`, the product of two observables supported in `A` and `B` respectively
becomes the Kronecker product of their `A`- and `B`-inclusions. -/
theorem submatrix_bipartiteEquiv_inclusion_mul_inclusion {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ A B X Y : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    (TauCeti.QuantumSpin.inclusion (hXA.trans (hUnion ▸ Finset.subset_union_left)) OX *
        TauCeti.QuantumSpin.inclusion (hYB.trans (hUnion ▸ Finset.subset_union_right)) OY).submatrix
        (bipartiteEquiv hAB hUnion).symm (bipartiteEquiv hAB hUnion).symm =
      TauCeti.QuantumSpin.inclusion hXA OX ⊗ₖ TauCeti.QuantumSpin.inclusion hYB OY := by
  let e := bipartiteEquiv (S := S) hAB hUnion
  rw [← TauCeti.QuantumSpin.inclusion_inclusion hXA (hUnion ▸ Finset.subset_union_left),
    ← TauCeti.QuantumSpin.inclusion_inclusion hYB (hUnion ▸ Finset.subset_union_right),
    ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,
    submatrix_bipartiteEquiv_inclusion_left, submatrix_bipartiteEquiv_inclusion_right,
    ← mul_kronecker_mul, mul_one, one_mul]

private lemma trace_kron_sub_mul_kronecker_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (htrB : ρ.partialTraceLeft.trace = 1) (x : Matrix m m ℂ) :
    ((ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft - ρ) * (x ⊗ₖ (1 : Matrix n n ℂ))).trace = 0 := by
  rw [sub_mul, trace_sub, ← mul_kronecker_mul, mul_one, trace_kronecker, htrB, mul_one,
    ← trace_partialTraceRight (ρ * (x ⊗ₖ 1)), partialTraceRight_mul_kronecker_one, sub_self]

private lemma trace_kron_sub_mul_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {ρ : Matrix (m × n) (m × n) ℂ}
    (htrA : ρ.partialTraceRight.trace = 1) (y : Matrix n n ℂ) :
    ((ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft - ρ) * ((1 : Matrix m m ℂ) ⊗ₖ y)).trace = 0 := by
  rw [sub_mul, trace_sub, ← mul_kronecker_mul, mul_one, trace_kronecker, htrA, one_mul,
    ← trace_partialTraceLeft (ρ * (1 ⊗ₖ y)), partialTraceLeft_mul_one_kronecker, sub_self]

/-- **Gibbs variational mutual-information bound**: for `β > 0`,
`I_{ρ_β}(A : B) ≤ β ∑_{Z ⊆ Λ : Z ∩ A ≠ ∅, Z ∩ B ≠ ∅} Re Tr ((ρ_A ⊗ ρ_B - ρ_AB) h_Z)`.
Internal terms supported solely in `A` (`Z ∩ B = ∅`) or solely in `B` (`Z ∩ A = ∅`) cancel
identically. -/
theorem bipartiteMutualInfo_gibbsDensity_le {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {Λ A B : Finset L} (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) {β : ℝ} (hβ : 0 < β) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ∑ Z ∈ Λ.powerset.attach.filter (fun Z : Λ.powerset ↦
          ((Z : Finset L) ∩ A).Nonempty ∧ ((Z : Finset L) ∩ B).Nonempty),
        Complex.re
          ((((bipartiteDensity hAB hUnion
              (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)).partialTraceRight ⊗ₖ
            (bipartiteDensity hAB hUnion
              (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)).partialTraceLeft -
            bipartiteDensity hAB hUnion
              (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)) *
            (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2) (Φ Z)).submatrix
              (bipartiteEquiv hAB hUnion).symm
              (bipartiteEquiv hAB hUnion).symm).trace) := by
  let e := bipartiteEquiv (S := S) hAB hUnion
  set H := Φ.localHamiltonian Λ
  set Hbp := bipartiteDensity hAB hUnion H
  set ρ := Matrix.gibbsDensity H β⁻¹
  set ρbp := bipartiteDensity hAB hUnion ρ
  set ρA := ρbp.partialTraceRight
  set ρB := ρbp.partialTraceLeft
  have hH : H.IsHermitian := Φ.isHermitian_localHamiltonian Λ
  have hHbp : Hbp.IsHermitian := by
    rw [IsHermitian]; ext p q
    simpa [Hbp, bipartiteDensity_def, conjTranspose_apply, submatrix_apply] using
      congr_fun₂ hH.eq (e.symm p) (e.symm q)
  have hρbp_eq : ρbp = Matrix.gibbsDensity Hbp β⁻¹ := bipartiteDensity_gibbsDensity hAB hUnion H β⁻¹
  have hρbp_pos : ρbp.PosDef := hρbp_eq ▸ hHbp.posDef_gibbsDensity β⁻¹
  have hρbp_dm : ρbp.IsDensityMatrix := hρbp_eq ▸ hHbp.isDensityMatrix_gibbsDensity β⁻¹
  have hρA_dm : ρA.IsDensityMatrix := hρbp_dm.partialTraceRight
  have hρB_dm : ρB.IsDensityMatrix := hρbp_dm.partialTraceLeft
  have hβinv : 0 < β⁻¹ := inv_pos.mpr hβ
  have hgibbs_le := hHbp.gibbsFreeEnergy_le hβinv (isDensityMatrix_kronecker hρA_dm hρB_dm)
  have hgibbs_eq := hHbp.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy hβinv
  rw [← hρbp_eq] at hgibbs_eq
  simp only [RCLike.re_eq_complex_re] at hgibbs_le hgibbs_eq
  have hent_prod : (ρA ⊗ₖ ρB).vonNeumannEntropy = ρA.vonNeumannEntropy + ρB.vonNeumannEntropy :=
    vonNeumannEntropy_kronecker_posDef
      (partialTraceRight_posDef hρbp_pos) hρA_dm (partialTraceLeft_posDef hρbp_pos) hρB_dm
  have hI_le : bipartiteMutualInfo hAB hUnion ρ ≤
      β * Complex.re (((ρA ⊗ₖ ρB - ρbp) * Hbp).trace) := by
    have h1 : β⁻¹ * bipartiteMutualInfo hAB hUnion ρ ≤
        Complex.re (Hbp * (ρA ⊗ₖ ρB)).trace - Complex.re (Hbp * ρbp).trace := by
      rw [bipartiteMutualInfo_def]; change β⁻¹ * ρbp.quantumMutualInfo ≤ _
      rw [Matrix.quantumMutualInfo_def]
      change β⁻¹ * (ρA.vonNeumannEntropy + ρB.vonNeumannEntropy - ρbp.vonNeumannEntropy) ≤ _
      rw [← hent_prod, mul_sub]
      linarith
    have h2 : Complex.re (Hbp * (ρA ⊗ₖ ρB)).trace - Complex.re (Hbp * ρbp).trace =
        Complex.re (((ρA ⊗ₖ ρB - ρbp) * Hbp).trace) := by
      rw [← Complex.sub_re, ← trace_sub, ← mul_sub, trace_mul_comm]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hβ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at hmul
  have hHbp_sum : Hbp = ∑ Z ∈ Λ.powerset.attach,
      (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2) (Φ Z)).submatrix
        e.symm e.symm := by
    dsimp only [Hbp, H]; rw [bipartiteDensity_def, Φ.localHamiltonian_def, submatrix_sum]
  have hsum_eq :
      Complex.re (((ρA ⊗ₖ ρB - ρbp) * Hbp).trace) =
        ∑ Z ∈ Λ.powerset.attach.filter (fun Z : Λ.powerset ↦
            ((Z : Finset L) ∩ A).Nonempty ∧ ((Z : Finset L) ∩ B).Nonempty),
          Complex.re (((ρA ⊗ₖ ρB - ρbp) *
            (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2) (Φ Z)).submatrix
              e.symm e.symm).trace) := by
    rw [hHbp_sum, Finset.mul_sum, trace_sum, Complex.re_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun Z : Λ.powerset ↦
        ((Z : Finset L) ∩ A).Nonempty ∧ ((Z : Finset L) ∩ B).Nonempty)]
    suffices hzero : ∑ Z ∈ Λ.powerset.attach.filter (fun Z : Λ.powerset ↦
        ¬(((Z : Finset L) ∩ A).Nonempty ∧ ((Z : Finset L) ∩ B).Nonempty)),
          Complex.re (((ρA ⊗ₖ ρB - ρbp) *
            (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2) (Φ Z)).submatrix
              e.symm e.symm).trace) = 0 by rw [hzero, add_zero]
    refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    have hZΛ : (Z : Finset L) ⊆ Λ := Finset.mem_powerset.1 Z.2
    rcases not_and_or.mp (Finset.mem_filter.1 hZ).2 with hA_empty | hB_empty
    · rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
      have hZB : (Z : Finset L) ⊆ B := fun x hx ↦
        (Finset.mem_union.mp (hUnion.symm ▸ hZΛ hx)).resolve_left fun hxA ↦
          absurd (Finset.mem_inter.mpr ⟨hx, hxA⟩) (by simp [hA_empty])
      rw [← TauCeti.QuantumSpin.inclusion_inclusion hZB (hUnion ▸ Finset.subset_union_right),
        submatrix_bipartiteEquiv_inclusion_right hAB hUnion,
        trace_kron_sub_mul_one_kronecker hρA_dm.trace, Complex.zero_re]
    · rw [Finset.not_nonempty_iff_eq_empty] at hB_empty
      have hZA : (Z : Finset L) ⊆ A := fun x hx ↦
        (Finset.mem_union.mp (hUnion.symm ▸ hZΛ hx)).resolve_right fun hxB ↦
          absurd (Finset.mem_inter.mpr ⟨hx, hxB⟩) (by simp [hB_empty])
      rw [← TauCeti.QuantumSpin.inclusion_inclusion hZA (hUnion ▸ Finset.subset_union_left),
        submatrix_bipartiteEquiv_inclusion_left hAB hUnion,
        trace_kron_sub_mul_kronecker_one hρB_dm.trace, Complex.zero_re]
  exact hI_le.trans_eq (congrArg (β * ·) hsum_eq)

end GibbsVariationalBound

/-! ### Section 3: Canonical Matrix-Unit Block Decomposition and Norm Bounds -/

section MatrixUnitDecomposition

/-- Left matrix-unit factor $E_{\sigma_A, \tau_A} = |\sigma_A\rangle\langle\tau_A|$ on subsystem
`X`. -/
def leftFactor {L S : Type*} [DecidableEq S] (X : Finset L)
    (s : (X → S) × (X → S)) : Matrix (X → S) (X → S) ℂ :=
  Matrix.single s.1 s.2 (1 : ℂ)

theorem leftFactor_def {L S : Type*} [DecidableEq S] (X : Finset L)
    (s : (X → S) × (X → S)) :
    leftFactor X s = Matrix.single s.1 s.2 (1 : ℂ) := by rfl

@[simp]
theorem leftFactor_apply {L S : Type*} [DecidableEq S] (X : Finset L)
    (s : (X → S) × (X → S)) (σ τ : X → S) :
    leftFactor X s σ τ = if s.1 = σ ∧ s.2 = τ then 1 else 0 := by
  simp [leftFactor_def, Matrix.single_apply]

/-- Right block factor obtained by fixing row/column configurations `s.1, s.2 : X → S` in a matrix
`M` on `Z = X ⊔ Y`. -/
def rightFactor {L S : Type*} [DecidableEq L] {X Y Z : Finset L}
    (hXY : Disjoint X Y) (hUnionZ : X ∪ Y = Z) (M : Matrix (Z → S) (Z → S) ℂ)
    (s : (X → S) × (X → S)) : Matrix (Y → S) (Y → S) ℂ :=
  Matrix.of fun σB τB ↦
    M ((bipartiteEquiv (S := S) hXY hUnionZ).symm (s.1, σB))
      ((bipartiteEquiv (S := S) hXY hUnionZ).symm (s.2, τB))

theorem rightFactor_def {L S : Type*} [DecidableEq L] {X Y Z : Finset L}
    (hXY : Disjoint X Y) (hUnionZ : X ∪ Y = Z) (M : Matrix (Z → S) (Z → S) ℂ)
    (s : (X → S) × (X → S)) :
    rightFactor hXY hUnionZ M s = Matrix.of fun σB τB ↦
      M ((bipartiteEquiv (S := S) hXY hUnionZ).symm (s.1, σB))
        ((bipartiteEquiv (S := S) hXY hUnionZ).symm (s.2, τB)) := by rfl

@[simp]
theorem rightFactor_apply {L S : Type*} [DecidableEq L] {X Y Z : Finset L}
    (hXY : Disjoint X Y) (hUnionZ : X ∪ Y = Z) (M : Matrix (Z → S) (Z → S) ℂ)
    (s : (X → S) × (X → S)) (σB τB : Y → S) :
    rightFactor hXY hUnionZ M s σB τB =
      M ((bipartiteEquiv (S := S) hXY hUnionZ).symm (s.1, σB))
        ((bipartiteEquiv (S := S) hXY hUnionZ).symm (s.2, τB)) := by rfl

private lemma card_leftFactor_index {L S : Type*} [DecidableEq L] [Fintype S] (X : Finset L) :
    Fintype.card ((X → S) × (X → S)) = Fintype.card S ^ (2 * X.card) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ← pow_add, two_mul]

/-- Canonical matrix-unit block tensor-product decomposition under `bipartiteEquiv`. -/
theorem submatrix_bipartiteEquiv_eq_sum_leftFactor_kronecker_rightFactor
    {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {X Y Z : Finset L} (hXY : Disjoint X Y) (hUnionZ : X ∪ Y = Z)
    (M : Matrix (Z → S) (Z → S) ℂ) :
    M.submatrix (bipartiteEquiv (S := S) hXY hUnionZ).symm
        (bipartiteEquiv (S := S) hXY hUnionZ).symm =
      ∑ s : (X → S) × (X → S), leftFactor X s ⊗ₖ rightFactor hXY hUnionZ M s := by
  ext ⟨σA, σB⟩ ⟨τA, τB⟩
  simp only [submatrix_apply, Matrix.sum_apply, kroneckerMap_apply, leftFactor_apply,
    rightFactor_apply]
  rw [Finset.sum_eq_single (σA, τA)]
  · simp
  · intro s _ hs
    have hcond : ¬(s.1 = σA ∧ s.2 = τA) := fun h ↦ hs (Prod.ext h.1 h.2)
    simp [hcond]
  · intro hmem
    exact absurd (Finset.mem_univ (σA, τA)) hmem

/-- Lifting the canonical matrix-unit decomposition to `Λ` when `X ⊆ A` and `Y ⊆ B`. -/
theorem submatrix_bipartiteEquiv_inclusion_eq_sum_kronecker {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A B X Y Z : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (hXY : Disjoint X Y) (hUnionZ : X ∪ Y = Z) (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hZΛ : Z ⊆ Λ) (M : Matrix (Z → S) (Z → S) ℂ) :
    (TauCeti.QuantumSpin.inclusion hZΛ M).submatrix
        (bipartiteEquiv hAB hUnion).symm (bipartiteEquiv hAB hUnion).symm =
      ∑ s : (X → S) × (X → S),
        TauCeti.QuantumSpin.inclusion hXA (leftFactor X s) ⊗ₖ
          TauCeti.QuantumSpin.inclusion hYB (rightFactor hXY hUnionZ M s) := by
  let hXZ : X ⊆ Z := hUnionZ ▸ Finset.subset_union_left
  let hYZ : Y ⊆ Z := hUnionZ ▸ Finset.subset_union_right
  let eZ := bipartiteEquiv (S := S) hXY hUnionZ
  have hM : M = ∑ s : (X → S) × (X → S),
      TauCeti.QuantumSpin.inclusion hXZ (leftFactor X s) *
        TauCeti.QuantumSpin.inclusion hYZ (rightFactor hXY hUnionZ M s) := by
    apply submatrix_injective eZ.symm.surjective eZ.symm.surjective
    dsimp only
    rw [submatrix_sum, submatrix_bipartiteEquiv_eq_sum_leftFactor_kronecker_rightFactor]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Matrix.submatrix_mul_equiv _ _ eZ.symm eZ.symm eZ.symm,
      submatrix_bipartiteEquiv_inclusion_left hXY hUnionZ,
      submatrix_bipartiteEquiv_inclusion_right hXY hUnionZ, ← mul_kronecker_mul, mul_one, one_mul]
  have hinc : TauCeti.QuantumSpin.inclusion hZΛ M =
      ∑ s : (X → S) × (X → S),
        TauCeti.QuantumSpin.inclusion (hXA.trans (hUnion ▸ Finset.subset_union_left))
          (leftFactor X s) *
        TauCeti.QuantumSpin.inclusion (hYB.trans (hUnion ▸ Finset.subset_union_right))
          (rightFactor hXY hUnionZ M s) := by
    conv_lhs => rw [hM]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, TauCeti.QuantumSpin.inclusion_inclusion,
      TauCeti.QuantumSpin.inclusion_inclusion]
  rw [hinc, submatrix_sum]
  exact Finset.sum_congr rfl fun s _ ↦ submatrix_bipartiteEquiv_inclusion_mul_inclusion hAB hUnion
    hXA hYB (leftFactor X s) (rightFactor hXY hUnionZ M s)

/-- The local-algebra inclusion `TauCeti.QuantumSpin.inclusion` is a contraction in the `ℓ²`
operator norm: `‖inclusion h x‖ ≤ ‖x‖`. -/
theorem l2_opNorm_inclusion_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖TauCeti.QuantumSpin.inclusion h x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (TauCeti.QuantumSpin.inclusion h) x

private lemma l2_opNorm_submatrix_le {m n m' n' : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n'] (A : Matrix m n ℂ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  set T := (toEuclideanLin (𝕜 := ℂ) (m := m') (n := n')).trans
    LinearMap.toContinuousLinearMap (A.submatrix f g)
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg A) fun v ↦ ?_
  let w : EuclideanSpace ℂ n :=
    WithLp.toLp 2 fun j ↦ if h : ∃ j', g j' = j then v.ofLp h.choose else 0
  have hw_apply (j' : n') : w.ofLp (g j') = v.ofLp j' := by
    have h : ∃ k, g k = g j' := ⟨j', rfl⟩
    change (if h : ∃ k, g k = g j' then v.ofLp h.choose else 0) = v.ofLp j'
    rw [dite_eq_left_of_eq_true (eq_true h), hg h.choose_spec]
  have hw_off {j : n} (hj : j ∉ Set.range g) : w.ofLp j = 0 := by
    change (if h : ∃ j', g j' = j then v.ofLp h.choose else 0) = 0
    exact dite_eq_right_of_eq_false (eq_false fun ⟨j', hj'⟩ ↦ hj ⟨j', hj'⟩)
  have hw_norm : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    symm
    exact Fintype.sum_of_injective g hg _ _
      (fun j hj ↦ by rw [hw_off hj, norm_zero, sq, mul_zero]) (fun j' ↦ by rw [hw_apply])
  have hmul_apply (i' : m') : (A.submatrix f g *ᵥ v.ofLp) i' = (A *ᵥ w.ofLp) (f i') := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact Fintype.sum_of_injective g hg _ _
      (fun j hj ↦ by rw [hw_off hj, mul_zero]) (fun j' ↦ by rw [hw_apply, submatrix_apply])
  have hTv : ‖T v‖ ≤ ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ w.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i' : m', ‖(T v).ofLp i'‖ ^ 2
        = ∑ i' : m', ‖(A *ᵥ w.ofLp) (f i')‖ ^ 2 :=
          Finset.sum_congr rfl fun i' _ ↦ by
            change ‖(A.submatrix f g *ᵥ v.ofLp) i'‖ ^ 2 = _; rw [hmul_apply]
      _ = ∑ i : m, if i ∈ Set.range f then ‖(A *ᵥ w.ofLp) i‖ ^ 2 else 0 :=
          Fintype.sum_of_injective f hf _ _
            (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi)
            (fun i' ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ⟨i', rfl⟩ h).symm)
      _ ≤ ∑ i : m, ‖((EuclideanSpace.equiv m ℂ).symm (A *ᵥ w.ofLp)).ofLp i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            split_ifs
            · exact le_rfl
            · positivity
  exact hTv.trans ((A.l2_opNorm_mulVec w).trans_eq (by rw [hw_norm]))

/-- When `[Nonempty S]`, `TauCeti.QuantumSpin.inclusion` is an `ℓ²`-operator-norm isometry:
`‖inclusion h x‖ = ‖x‖`. -/
theorem l2_opNorm_inclusion_eq {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ Λ' : Finset L} (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖TauCeti.QuantumSpin.inclusion h x‖ = ‖x‖ := by
  refine le_antisymm (l2_opNorm_inclusion_le h x) ?_
  let ζ₀ : {i : Λ' // (i : L) ∉ Λ} → S := fun _ ↦ Classical.arbitrary S
  let f : (Λ → S) → Λ' → S := fun σ ↦ (TauCeti.QuantumSpin.configurationEquiv h).symm (σ, ζ₀)
  have hf : Function.Injective f := fun σ₁ σ₂ heq ↦ by
    have hprod := congrArg (TauCeti.QuantumSpin.configurationEquiv h) heq
    simp only [f, Equiv.apply_symm_apply, Prod.mk.injEq] at hprod
    exact hprod.1
  have hsub : (TauCeti.QuantumSpin.inclusion h x).submatrix f f = x := by
    ext σ τ
    have hagree : ∀ i : Λ', (i : L) ∉ Λ → f σ i = f τ i := fun i hi ↦ by
      simp [f, TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hi]
    have hr1 : Finset.restrict₂ (π := fun _ ↦ S) h (f σ) = σ :=
      funext fun i ↦ TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h (σ, ζ₀) i.2
    have hr2 : Finset.restrict₂ (π := fun _ ↦ S) h (f τ) = τ :=
      funext fun i ↦ TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h (τ, ζ₀) i.2
    rw [submatrix_apply, TauCeti.QuantumSpin.inclusion_apply,
      ite_eq_left_iff.mpr (fun hn ↦ absurd hagree hn), hr1, hr2]
  conv_lhs => rw [← hsub]
  exact l2_opNorm_submatrix_le (TauCeti.QuantumSpin.inclusion h x) hf hf

/-- Every rank-1 matrix unit `leftFactor X s` has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_leftFactor_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    (X : Finset L) (s : (X → S) × (X → S)) :
    ‖leftFactor X s‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  set T := (toEuclideanLin (𝕜 := ℂ) (m := X → S) (n := X → S)).trans
    LinearMap.toContinuousLinearMap (leftFactor X s)
  refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hvec : T v = EuclideanSpace.single s.1 (v.ofLp s.2) := by
    ext σ
    change (leftFactor X s *ᵥ v.ofLp) σ = (EuclideanSpace.single s.1 (v.ofLp s.2)).ofLp σ
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single,
      Finset.sum_eq_single s.2]
    · by_cases hσ : s.1 = σ
      · subst hσ; simp [leftFactor_apply]
      · simp [leftFactor_apply, hσ, Ne.symm hσ]
    · intro τ _ hτ; simp [leftFactor_apply, hτ.symm]
    · intro hmem; exact absurd (Finset.mem_univ s.2) hmem
  rw [hvec, EuclideanSpace.single, PiLp.norm_single]
  exact PiLp.norm_apply_le v s.2

/-- Each block `rightFactor hXY hUnionZ M s` has `ℓ²` operator norm at most `‖M‖`. -/
theorem l2_opNorm_rightFactor_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {X Y Z : Finset L} (hXY : Disjoint X Y) (hUnionZ : X ∪ Y = Z)
    (M : Matrix (Z → S) (Z → S) ℂ) (s : (X → S) × (X → S)) :
    ‖rightFactor hXY hUnionZ M s‖ ≤ ‖M‖ := by
  let eZ := bipartiteEquiv (S := S) hXY hUnionZ
  change ‖M.submatrix (fun σB ↦ eZ.symm (s.1, σB)) (fun τB ↦ eZ.symm (s.2, τB))‖ ≤ ‖M‖
  exact l2_opNorm_submatrix_le M
    (fun _ _ h ↦ (Prod.ext_iff.mp (eZ.symm.injective h)).2)
    (fun _ _ h ↦ (Prod.ext_iff.mp (eZ.symm.injective h)).2)

/-- Combined operator-norm bound for the included canonical tensor-product factors:
`‖inclusion _ (leftFactor X s)‖ * ‖inclusion _ (rightFactor hXY hUnionZ M s)‖ ≤ ‖M‖`. -/
theorem l2_opNorm_inclusion_leftFactor_mul_rightFactor_le {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ X Y Z : Finset L} (hXY : Disjoint X Y)
    (hUnionZ : X ∪ Y = Z) (hZΛ : Z ⊆ Λ) (M : Matrix (Z → S) (Z → S) ℂ)
    (s : (X → S) × (X → S)) :
    ‖TauCeti.QuantumSpin.inclusion ((hUnionZ ▸ Finset.subset_union_left).trans hZΛ)
        (leftFactor X s)‖ *
      ‖TauCeti.QuantumSpin.inclusion ((hUnionZ ▸ Finset.subset_union_right).trans hZΛ)
        (rightFactor hXY hUnionZ M s)‖ ≤ ‖M‖ := by
  have hL := (l2_opNorm_inclusion_le ((hUnionZ ▸ Finset.subset_union_left).trans hZΛ)
    (leftFactor X s)).trans (l2_opNorm_leftFactor_le X s)
  have hR := (l2_opNorm_inclusion_le ((hUnionZ ▸ Finset.subset_union_right).trans hZΛ)
    (rightFactor hXY hUnionZ M s)).trans (l2_opNorm_rightFactor_le hXY hUnionZ M s)
  exact (mul_le_mul hL hR (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Exact bridge between the variational boundary trace term on `(ρ_A ⊗ ρ_B - ρ_AB)` and the
negative correlation function `-corFun Λ ρ (inclusion _ OX) (inclusion _ OY)`. -/
theorem trace_kron_sub_bipartiteDensity_mul_kronecker {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {Λ A B X Y : Finset L} (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (ρ : Matrix (Λ → S) (Λ → S) ℂ)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    (((bipartiteDensity hAB hUnion ρ).partialTraceRight ⊗ₖ
        (bipartiteDensity hAB hUnion ρ).partialTraceLeft -
      bipartiteDensity hAB hUnion ρ) *
      (TauCeti.QuantumSpin.inclusion hXA OX ⊗ₖ TauCeti.QuantumSpin.inclusion hYB OY)).trace =
      -corFun Λ ρ
        (TauCeti.QuantumSpin.inclusion (hXA.trans (hUnion ▸ Finset.subset_union_left)) OX)
        (TauCeti.QuantumSpin.inclusion (hYB.trans (hUnion ▸ Finset.subset_union_right)) OY) := by
  let e := bipartiteEquiv (S := S) hAB hUnion
  set ρbp := bipartiteDensity hAB hUnion ρ
  set OX_A := TauCeti.QuantumSpin.inclusion hXA OX
  set OY_B := TauCeti.QuantumSpin.inclusion hYB OY
  set OX_Λ := TauCeti.QuantumSpin.inclusion (hXA.trans (hUnion ▸ Finset.subset_union_left)) OX
  set OY_Λ := TauCeti.QuantumSpin.inclusion (hYB.trans (hUnion ▸ Finset.subset_union_right)) OY
  have hincX : OX_Λ.submatrix e.symm e.symm = OX_A ⊗ₖ (1 : Matrix (B → S) (B → S) ℂ) := by
    dsimp only [OX_Λ, OX_A]
    rw [← TauCeti.QuantumSpin.inclusion_inclusion hXA (hUnion ▸ Finset.subset_union_left)]
    exact submatrix_bipartiteEquiv_inclusion_left hAB hUnion _
  have hincY : OY_Λ.submatrix e.symm e.symm = (1 : Matrix (A → S) (A → S) ℂ) ⊗ₖ OY_B := by
    dsimp only [OY_Λ, OY_B]
    rw [← TauCeti.QuantumSpin.inclusion_inclusion hYB (hUnion ▸ Finset.subset_union_right)]
    exact submatrix_bipartiteEquiv_inclusion_right hAB hUnion _
  have hincXY : (OX_Λ * OY_Λ).submatrix e.symm e.symm = OX_A ⊗ₖ OY_B :=
    submatrix_bipartiteEquiv_inclusion_mul_inclusion hAB hUnion hXA hYB OX OY
  have htrX : (ρbp.partialTraceRight * OX_A).trace = (ρ * OX_Λ).trace := by
    rw [← partialTraceRight_mul_kronecker_one, trace_partialTraceRight, ← hincX]
    dsimp only [ρbp]; rw [bipartiteDensity_def, Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
  have htrY : (ρbp.partialTraceLeft * OY_B).trace = (ρ * OY_Λ).trace := by
    rw [← partialTraceLeft_mul_one_kronecker, trace_partialTraceLeft, ← hincY]
    dsimp only [ρbp]; rw [bipartiteDensity_def, Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
  have htrXY : (ρbp * (OX_A ⊗ₖ OY_B)).trace = (ρ * OX_Λ * OY_Λ).trace := by
    rw [← hincXY]; dsimp only [ρbp]
    rw [bipartiteDensity_def, Matrix.submatrix_mul_equiv, trace_submatrix_equiv, Matrix.mul_assoc]
  rw [sub_mul, trace_sub, ← mul_kronecker_mul, trace_kronecker, htrX, htrY, htrXY, corFun_def,
    neg_sub]

end MatrixUnitDecomposition

/-! ### Section 4: Conditional Thermal Area Laws (Theorem 1 and SM Theorem) -/

section AreaLaws

private def gibbsBoundaryTerm {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ A B : Finset L} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) (β : ℝ) (Z : Λ.powerset) : ℝ :=
  let ρbp := bipartiteDensity hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
  Complex.re
    (((ρbp.partialTraceRight ⊗ₖ ρbp.partialTraceLeft - ρbp) *
      (TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2) (Φ Z)).submatrix
        (bipartiteEquiv hAB hUnion).symm (bipartiteEquiv hAB hUnion).symm).trace)

private lemma thermalAreaLaw_of_boundary_bound {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {m₁ : ℕ}
    {g α β C : ℝ} (hg : 0 ≤ g) (hα : ((D : ℝ) + 1) / 2 < α) (hβ : 0 < β) (hC : 0 ≤ C)
    (hDecay : HasOffDiagPowerLawDecay Φ Λ g α)
    (hBoundary : ∀ Z ∈ Λ.powerset.attach.filter (fun Z : Λ.powerset ↦
        ((Z : Finset (Site D)) ∩ A).Nonempty ∧ ((Z : Finset (Site D)) ∩ B).Nonempty),
      gibbsBoundaryTerm hAB hUnion Φ β Z ≤
        (Fintype.card S : ℝ) ^ (2 * m₁) * C *
          (setDist ((Z : Finset (Site D)) ∩ A) ((Z : Finset (Site D)) ∩ B) : ℝ) ^ (-α) *
          ‖Φ Z‖) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ (2 * m₁) * g * C * latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) := by
  let F := Λ.powerset.attach.filter (fun Z : Λ.powerset ↦
    ((Z : Finset (Site D)) ∩ A).Nonempty ∧ ((Z : Finset (Site D)) ∩ B).Nonempty)
  have hSum1 : ∑ Z ∈ F, gibbsBoundaryTerm hAB hUnion Φ β Z ≤
      (Fintype.card S : ℝ) ^ (2 * m₁) * C *
        ∑ Z ∈ F, (setDist ((Z : Finset (Site D)) ∩ A) ((Z : Finset (Site D)) ∩ B) : ℝ) ^ (-α) *
          ‖Φ Z‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Z hZ ↦ (hBoundary Z hZ).trans_eq (by ring)
  have hSum2 : ∑ Z ∈ F,
      (setDist ((Z : Finset (Site D)) ∩ A) ((Z : Finset (Site D)) ∩ B) : ℝ) ^ (-α) * ‖Φ Z‖ ≤
      ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-α) * pairCoupling Φ Λ i j := by
    have hterm : ∀ Z ∈ F,
        (setDist ((Z : Finset (Site D)) ∩ A) ((Z : Finset (Site D)) ∩ B) : ℝ) ^ (-α) * ‖Φ Z‖ ≤
          ∑ i ∈ A, ∑ j ∈ B,
            if i ∈ (Z : Finset (Site D)) ∧ j ∈ (Z : Finset (Site D)) then
              (manhattanDist i j : ℝ) ^ (-α) * ‖Φ Z‖
            else 0 := by
      intro Z hZ
      obtain ⟨_, hZA_ne, hZB_ne⟩ := Finset.mem_filter.mp hZ
      obtain ⟨i₀, hi₀_ZA, j₀, hj₀_ZB, hij_eq⟩ := exists_mem_eq_setDist hZA_ne hZB_ne
      let gTerm : Site D → Site D → ℝ := fun i j ↦
        if i ∈ (Z : Finset (Site D)) ∧ j ∈ (Z : Finset (Site D)) then
          (manhattanDist i j : ℝ) ^ (-α) * ‖Φ Z‖ else 0
      have hsingle : gTerm i₀ j₀ ≤ ∑ j ∈ B, gTerm i₀ j :=
        Finset.single_le_sum (fun _ _ ↦ by dsimp [gTerm]; split_ifs <;> positivity)
          (Finset.mem_inter.mp hj₀_ZB).2
      have houter : (∑ j ∈ B, gTerm i₀ j) ≤ ∑ i ∈ A, ∑ j ∈ B, gTerm i j :=
        Finset.single_le_sum
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [gTerm]; split_ifs <;> positivity)
          (Finset.mem_inter.mp hi₀_ZA).2
      have hEq : gTerm i₀ j₀ = (manhattanDist i₀ j₀ : ℝ) ^ (-α) * ‖Φ Z‖ := by
        simp [gTerm, (Finset.mem_inter.mp hi₀_ZA).1, (Finset.mem_inter.mp hj₀_ZB).1]
      rw [← hij_eq, ← hEq]
      exact hsingle.trans houter
    calc ∑ Z ∈ F, _
        ≤ ∑ Z ∈ F, ∑ i ∈ A, ∑ j ∈ B, _ := Finset.sum_le_sum hterm
      _ = ∑ i ∈ A, ∑ j ∈ B, ∑ Z ∈ F, _ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-α) * pairCoupling Φ Λ i j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [pairCoupling_def]
          have hsub : (∑ Z ∈ F.filter (fun Z : Λ.powerset ↦
                i ∈ (Z : Finset (Site D)) ∧ j ∈ (Z : Finset (Site D))), ‖Φ Z‖) ≤
              ∑ Z ∈ Λ.powerset.attach.filter (fun Z : Λ.powerset ↦
                i ∈ (Z : Finset (Site D)) ∧ j ∈ (Z : Finset (Site D))), ‖Φ Z‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun Z hZ ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hZ).1).1,
                  (Finset.mem_filter.mp hZ).2⟩)
              (fun _ _ _ ↦ norm_nonneg _)
          refine hsub.trans_eq (Finset.sum_bij (fun Z _ ↦ (Z : Finset (Site D)))
            (fun Z hZ ↦ Finset.mem_filter.mpr ⟨Z.2, (Finset.mem_filter.mp hZ).2⟩)
            (fun _ _ _ _ heq ↦ Subtype.ext heq)
            (fun Z hZ ↦ ⟨⟨Z, (Finset.mem_filter.mp hZ).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hZ).2⟩, rfl⟩)
            fun _ _ ↦ rfl)
  have hSum3 : ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-α) * pairCoupling Φ Λ i j ≤
      g * ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-2 * α) := by
    rw [hasOffDiagPowerLawDecay_def] at hDecay
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hiA ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hjB ↦ ?_
    have hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hAB hiA (heq ▸ hjB)
    have hdpos : (0 : ℝ) < manhattanDist i j := by
      exact_mod_cast (manhattanDist_pos_iff i j).mpr hij
    have hdec : pairCoupling Φ Λ i j ≤ g * (manhattanDist i j : ℝ) ^ (-α) :=
      (hDecay i (hUnion ▸ Finset.mem_union_left B hiA)
        j (hUnion ▸ Finset.mem_union_right A hjB) hij).trans_eq
        (by rw [div_eq_mul_inv, Real.rpow_neg hdpos.le])
    calc _ ≤ (manhattanDist i j : ℝ) ^ (-α) * (g * (manhattanDist i j : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = g * ((manhattanDist i j : ℝ) ^ (-α) * (manhattanDist i j : ℝ) ^ (-α)) := by ring
      _ = g * (manhattanDist i j : ℝ) ^ (-2 * α) := by rw [← Real.rpow_add hdpos]; congr 2; ring
  have hBdry := sum_boundary_inv_pow_le hBox hAB hUnion hα
  have hConst : 0 ≤ (Fintype.card S : ℝ) ^ (2 * m₁) * C := by positivity
  calc bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
      ≤ β * ∑ Z ∈ F, gibbsBoundaryTerm hAB hUnion Φ β Z :=
        bipartiteMutualInfo_gibbsDensity_le hAB hUnion Φ hβ
    _ ≤ β * ((Fintype.card S : ℝ) ^ (2 * m₁) * C * ∑ Z ∈ F,
          (setDist ((Z : Finset (Site D)) ∩ A) ((Z : Finset (Site D)) ∩ B) : ℝ) ^ (-α) * ‖Φ Z‖) :=
        mul_le_mul_of_nonneg_left hSum1 hβ.le
    _ ≤ β * ((Fintype.card S : ℝ) ^ (2 * m₁) * C *
          ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-α) * pairCoupling Φ Λ i j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum2 hConst) hβ.le
    _ ≤ β * ((Fintype.card S : ℝ) ^ (2 * m₁) * C *
          (g * ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-2 * α))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum3 hConst) hβ.le
    _ ≤ β * ((Fintype.card S : ℝ) ^ (2 * m₁) * C *
          (g * (latticeInvPowSum D (2 * α - 1) * ((boundary Λ A).card : ℝ)))) := by gcongr
    _ = _ := by ring

private lemma boundary_term_le_of_clustering {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ A B X Y : Finset (Site D)} (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {m₁ : ℕ} {α β C : ℝ}
    (hC : 0 ≤ C) (Z : Λ.powerset) (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hUnionZ : X ∪ Y = (Z : Finset (Site D)))
    (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hX_le : X.card ≤ m₁)
    (hClustZ : ∀ (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ),
      ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
          (TauCeti.QuantumSpin.inclusion (hXA.trans (hUnion ▸ Finset.subset_union_left)) OX)
          (TauCeti.QuantumSpin.inclusion (hYB.trans (hUnion ▸ Finset.subset_union_right)) OY)‖ ≤
        C / (setDist X Y : ℝ) ^ α *
          ‖TauCeti.QuantumSpin.inclusion (hXA.trans (hUnion ▸ Finset.subset_union_left)) OX‖ *
          ‖TauCeti.QuantumSpin.inclusion (hYB.trans (hUnion ▸ Finset.subset_union_right)) OY‖) :
    gibbsBoundaryTerm hAB hUnion Φ β Z ≤
      (Fintype.card S : ℝ) ^ (2 * m₁) * C * (setDist X Y : ℝ) ^ (-α) * ‖Φ Z‖ := by
  have hZΛ : (Z : Finset (Site D)) ⊆ Λ := Finset.mem_powerset.1 Z.2
  have hXY : Disjoint X Y := hAB.mono hXA hYB
  have hd_pos : (0 : ℝ) < setDist X Y := by
    exact_mod_cast setDist_pos_of_disjoint hX_ne hY_ne hXY
  let ρ := Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹
  let ρbp := bipartiteDensity hAB hUnion ρ
  have hterm : ∀ s : (X → S) × (X → S),
      Complex.re (((ρbp.partialTraceRight ⊗ₖ ρbp.partialTraceLeft - ρbp) *
          (TauCeti.QuantumSpin.inclusion hXA (leftFactor X s) ⊗ₖ
            TauCeti.QuantumSpin.inclusion hYB (rightFactor hXY hUnionZ (Φ Z) s))).trace) ≤
        C * (setDist X Y : ℝ) ^ (-α) * ‖Φ Z‖ := fun s ↦ by
    let OX_Λ := TauCeti.QuantumSpin.inclusion
      (hXA.trans (hUnion ▸ Finset.subset_union_left)) (leftFactor X s)
    let OY_Λ := TauCeti.QuantumSpin.inclusion
      (hYB.trans (hUnion ▸ Finset.subset_union_right)) (rightFactor hXY hUnionZ (Φ Z) s)
    rw [trace_kron_sub_bipartiteDensity_mul_kronecker hAB hUnion hXA hYB ρ
      (leftFactor X s) (rightFactor hXY hUnionZ (Φ Z) s), Complex.neg_re]
    calc -Complex.re (corFun Λ ρ OX_Λ OY_Λ)
        ≤ ‖corFun Λ ρ OX_Λ OY_Λ‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ C / (setDist X Y : ℝ) ^ α * ‖OX_Λ‖ * ‖OY_Λ‖ :=
          hClustZ (leftFactor X s) (rightFactor hXY hUnionZ (Φ Z) s)
      _ = C * (setDist X Y : ℝ) ^ (-α) * (‖OX_Λ‖ * ‖OY_Λ‖) := by
          rw [div_eq_mul_inv, Real.rpow_neg hd_pos.le]; ring
      _ ≤ C * (setDist X Y : ℝ) ^ (-α) * ‖Φ Z‖ :=
          mul_le_mul_of_nonneg_left
            (l2_opNorm_inclusion_leftFactor_mul_rightFactor_le hXY hUnionZ hZΛ (Φ Z) s)
            (mul_nonneg hC (by positivity))
  have hS_pos : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hpow : (Fintype.card S : ℝ) ^ (2 * X.card) ≤ (Fintype.card S : ℝ) ^ (2 * m₁) :=
    pow_le_pow_right₀ hS_pos (by omega)
  dsimp only [gibbsBoundaryTerm]
  rw [submatrix_bipartiteEquiv_inclusion_eq_sum_kronecker hAB hUnion hXY hUnionZ hXA hYB
    hZΛ (Φ Z), Finset.mul_sum, trace_sum, Complex.re_sum]
  calc ∑ s : (X → S) × (X → S), Complex.re _
      ≤ ∑ _ : (X → S) × (X → S), C * (setDist X Y : ℝ) ^ (-α) * ‖Φ Z‖ :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (Fintype.card S : ℝ) ^ (2 * X.card) * (C * (setDist X Y : ℝ) ^ (-α) * ‖Φ Z‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_leftFactor_index]; push_cast; rfl
    _ ≤ (Fintype.card S : ℝ) ^ (2 * m₁) * (C * (setDist X Y : ℝ) ^ (-α) * ‖Φ Z‖) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

private lemma union_inter_eq_self {L : Type*} [DecidableEq L] {Λ A B Z : Finset L}
    (hUnion : A ∪ B = Λ) (hZΛ : Z ⊆ Λ) : (Z ∩ A) ∪ (Z ∩ B) = Z := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter]
  refine ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
  rcases Finset.mem_union.mp (hUnion.symm ▸ hZΛ hx) with hxA | hxB
  · exact Or.inl ⟨hx, hxA⟩
  · exact Or.inr ⟨hx, hxB⟩

/-- Off-diagonal decay form of the conditional thermal area law for a $2$-local long-range
Hamiltonian on a finite lattice box $\Lambda = A \sqcup B$ with $\alpha > (D + 1) / 2$ and
single-site clustering, requiring only the off-diagonal pair-coupling bound
$J_{i,j} \le g / d_{i,j}^\alpha$ for $i \neq j$ (covering unrescaled models in the
nonextensive regime $(D + 1) / 2 < \alpha \le D$). -/
theorem thermalAreaLaw_twoLocal_of_offDiag {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S}
    (hTwo : IsKLocal Φ 2) {g α β C : ℝ} (hg : 0 ≤ g) (hα : ((D : ℝ) + 1) / 2 < α)
    (hβ : 0 < β) (hC : 0 ≤ C) (hDecay : HasOffDiagPowerLawDecay Φ Λ g α)
    (hCluster : ∀ ⦃i j : Site D⦄ (hi : i ∈ Λ) (hj : j ∈ Λ), i ≠ j →
      ∀ (Oi : Matrix (({i} : Finset (Site D)) → S) (({i} : Finset (Site D)) → S) ℂ)
        (Oj : Matrix (({j} : Finset (Site D)) → S) (({j} : Finset (Site D)) → S) ℂ),
      ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
          (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi)
          (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj)‖ ≤
        C / (manhattanDist i j : ℝ) ^ α *
          ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi‖ *
          ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj‖) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ 2 * g * C * latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) := by
  refine (thermalAreaLaw_of_boundary_bound hBox hAB hUnion hg hα hβ hC hDecay
    (m₁ := 1) fun Z hZ ↦ ?_).trans_eq (by ring)
  obtain ⟨_, hZA_ne, hZB_ne⟩ := Finset.mem_filter.mp hZ
  by_cases hgt : 2 < (Z : Finset (Site D)).card
  · simp [gibbsBoundaryTerm, hTwo.apply_eq_zero hgt]
  have hZle : (Z : Finset (Site D)).card ≤ 2 := Nat.le_of_not_lt hgt
  have hZΛ : (Z : Finset (Site D)) ⊆ Λ := Finset.mem_powerset.1 Z.2
  have hZ_disj := hAB.mono (Finset.inter_subset_right (s₁ := (Z : Finset (Site D))))
    (Finset.inter_subset_right (s₁ := (Z : Finset (Site D))))
  have hZ_union := union_inter_eq_self hUnion hZΛ
  have hcard_sum : ((Z : Finset (Site D)) ∩ A).card + ((Z : Finset (Site D)) ∩ B).card =
      (Z : Finset (Site D)).card := by rw [← Finset.card_union_of_disjoint hZ_disj, hZ_union]
  have hZA_pos : 1 ≤ ((Z : Finset (Site D)) ∩ A).card := Finset.card_pos.mpr hZA_ne
  have hZB_pos : 1 ≤ ((Z : Finset (Site D)) ∩ B).card := Finset.card_pos.mpr hZB_ne
  have hZA_one : ((Z : Finset (Site D)) ∩ A).card = 1 := by omega
  have hZB_one : ((Z : Finset (Site D)) ∩ B).card = 1 := by omega
  obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hZA_one
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hZB_one
  have hiA : i ∈ A := (Finset.mem_inter.mp (hi_eq ▸ Finset.mem_singleton_self i)).2
  have hjB : j ∈ B := (Finset.mem_inter.mp (hj_eq ▸ Finset.mem_singleton_self j)).2
  have hbd := boundary_term_le_of_clustering hAB hUnion hC Z
    (Finset.singleton_subset_iff.mpr hiA) (Finset.singleton_subset_iff.mpr hjB)
    (by rw [← hi_eq, ← hj_eq, hZ_union]) (Finset.singleton_nonempty i)
    (Finset.singleton_nonempty j) (m₁ := 1) (by simp) fun Oi Oj ↦ by
      simpa only [setDist_singleton] using hCluster (hUnion ▸ Finset.mem_union_left B hiA)
        (hUnion ▸ Finset.mem_union_right A hjB)
        (fun heq : i = j ↦ Finset.disjoint_left.mp hAB hiA (heq ▸ hjB)) Oi Oj
  simpa only [← hi_eq, ← hj_eq] using hbd

/-- Conditional thermal area law for a $2$-local long-range Hamiltonian on a finite lattice box
$\Lambda = A \sqcup B$ with power-law decay exponent $\alpha > (D + 1) / 2$ and single-site
clustering: the Gibbs mutual information at inverse temperature $\beta > 0$ obeys
$\mathcal{I}_{\rho_\beta}(A : B) \le \beta\, |\mathrm{S}|^2 g C C(\alpha, D)\, |\partial A|$.
-/
theorem thermalAreaLaw_twoLocal {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S}
    (hTwo : IsKLocal Φ 2) {g α β C : ℝ} (hg : 0 ≤ g) (hα : ((D : ℝ) + 1) / 2 < α)
    (hβ : 0 < β) (hC : 0 ≤ C) (hDecay : HasPowerLawDecay Φ Λ g α)
    (hCluster : ∀ ⦃i j : Site D⦄ (hi : i ∈ Λ) (hj : j ∈ Λ), i ≠ j →
      ∀ (Oi : Matrix (({i} : Finset (Site D)) → S) (({i} : Finset (Site D)) → S) ℂ)
        (Oj : Matrix (({j} : Finset (Site D)) → S) (({j} : Finset (Site D)) → S) ℂ),
      ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
          (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi)
          (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj)‖ ≤
        C / (manhattanDist i j : ℝ) ^ α *
          ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi‖ *
          ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj‖) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ 2 * g * C * latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) :=
  have hα_nn : 0 ≤ α := by linarith [Nat.cast_nonneg (α := ℝ) D]
  thermalAreaLaw_twoLocal_of_offDiag hBox hAB hUnion hTwo hg hα hβ hC
    (hDecay.offDiag hg hα_nn) hCluster

/-- Coarse local-dimension form of `thermalAreaLaw_twoLocal` with prefactor
`(Fintype.card S : ℝ) ^ 4`, obtained since `1 ≤ Fintype.card S` implies
`(Fintype.card S : ℝ) ^ 2 ≤ (Fintype.card S : ℝ) ^ 4`. -/
theorem thermalAreaLaw_twoLocal_pow_four {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S}
    (hTwo : IsKLocal Φ 2) {g α β C : ℝ} (hg : 0 ≤ g) (hα : ((D : ℝ) + 1) / 2 < α)
    (hβ : 0 < β) (hC : 0 ≤ C) (hDecay : HasPowerLawDecay Φ Λ g α)
    (hCluster : ∀ ⦃i j : Site D⦄ (hi : i ∈ Λ) (hj : j ∈ Λ), i ≠ j →
      ∀ (Oi : Matrix (({i} : Finset (Site D)) → S) (({i} : Finset (Site D)) → S) ℂ)
        (Oj : Matrix (({j} : Finset (Site D)) → S) (({j} : Finset (Site D)) → S) ℂ),
      ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
          (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi)
          (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj)‖ ≤
        C / (manhattanDist i j : ℝ) ^ α *
          ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi‖ *
          ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj‖) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ 4 * g * C * latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) := by
  have hS : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hpow : (Fintype.card S : ℝ) ^ 2 ≤ (Fintype.card S : ℝ) ^ 4 :=
    pow_le_pow_right₀ hS (by norm_num)
  have hlatt : 0 ≤ latticeInvPowSum D (2 * α - 1) := latticeInvPowSum_nonneg D (2 * α - 1)
  refine (thermalAreaLaw_twoLocal hBox hAB hUnion hTwo hg hα hβ hC hDecay hCluster).trans ?_
  gcongr

/-- Off-diagonal decay form of the conditional thermal area law for a general $k$-local
long-range Hamiltonian on a finite lattice box $\Lambda = A \sqcup B$ with
$\alpha > (D + 1) / 2$ and power-law clustering on disjoint nonempty subsets of size at most
$k$. -/
theorem thermalAreaLaw_kLocal_of_offDiag {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ}
    (hk : IsKLocal Φ k) {g α β C : ℝ} (hg : 0 ≤ g) (hα : ((D : ℝ) + 1) / 2 < α)
    (hβ : 0 < β) (hC : 0 ≤ C) (hDecay : HasOffDiagPowerLawDecay Φ Λ g α)
    (hCluster : ∀ ⦃X Y : Finset (Site D)⦄ (hXΛ : X ⊆ Λ) (hYΛ : Y ⊆ Λ),
      Disjoint X Y → X.Nonempty → Y.Nonempty → X.card ≤ k → Y.card ≤ k →
      ∀ (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ),
      ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
          (TauCeti.QuantumSpin.inclusion hXΛ OX)
          (TauCeti.QuantumSpin.inclusion hYΛ OY)‖ ≤
        C / (setDist X Y : ℝ) ^ α *
          ‖TauCeti.QuantumSpin.inclusion hXΛ OX‖ *
          ‖TauCeti.QuantumSpin.inclusion hYΛ OY‖) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ (2 * k) * g * C * latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) := by
  refine thermalAreaLaw_of_boundary_bound hBox hAB hUnion hg hα hβ hC hDecay (m₁ := k) fun Z hZ ↦ ?_
  obtain ⟨_, hZA_ne, hZB_ne⟩ := Finset.mem_filter.mp hZ
  by_cases hgt : k < (Z : Finset (Site D)).card
  · simp [gibbsBoundaryTerm, hk.apply_eq_zero hgt]
  have hZle : (Z : Finset (Site D)).card ≤ k := Nat.le_of_not_lt hgt
  have hZA_le : ((Z : Finset (Site D)) ∩ A).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans hZle
  have hZB_le : ((Z : Finset (Site D)) ∩ B).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans hZle
  have hZ_disj := hAB.mono (Finset.inter_subset_right (s₁ := (Z : Finset (Site D))))
    (Finset.inter_subset_right (s₁ := (Z : Finset (Site D))))
  exact boundary_term_le_of_clustering hAB hUnion hC Z Finset.inter_subset_right
    Finset.inter_subset_right (union_inter_eq_self hUnion (Finset.mem_powerset.1 Z.2))
    hZA_ne hZB_ne hZA_le fun OX OY ↦ hCluster _ _ hZ_disj hZA_ne hZB_ne hZA_le hZB_le OX OY

/-- Conditional thermal area law for a general $k$-local long-range Hamiltonian on a finite
lattice box $\Lambda = A \sqcup B$ with power-law decay exponent $\alpha > (D + 1) / 2$ and
power-law clustering on disjoint nonempty subsets $X, Y \subseteq \Lambda$ of size at most
$k$: $\mathcal{I}_{\rho_\beta}(A : B) \le \beta\, |\mathrm{S}|^{2k} g C C(\alpha, D)\,
|\partial A|$. -/
theorem thermalAreaLaw_kLocal {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ}
    (hk : IsKLocal Φ k) {g α β C : ℝ} (hg : 0 ≤ g) (hα : ((D : ℝ) + 1) / 2 < α)
    (hβ : 0 < β) (hC : 0 ≤ C) (hDecay : HasPowerLawDecay Φ Λ g α)
    (hCluster : ∀ ⦃X Y : Finset (Site D)⦄ (hXΛ : X ⊆ Λ) (hYΛ : Y ⊆ Λ),
      Disjoint X Y → X.Nonempty → Y.Nonempty → X.card ≤ k → Y.card ≤ k →
      ∀ (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ),
      ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
          (TauCeti.QuantumSpin.inclusion hXΛ OX)
          (TauCeti.QuantumSpin.inclusion hYΛ OY)‖ ≤
        C / (setDist X Y : ℝ) ^ α *
          ‖TauCeti.QuantumSpin.inclusion hXΛ OX‖ *
          ‖TauCeti.QuantumSpin.inclusion hYΛ OY‖) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ (2 * k) * g * C * latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) :=
  have hα_nn : 0 ≤ α := by linarith [Nat.cast_nonneg (α := ℝ) D]
  thermalAreaLaw_kLocal_of_offDiag hBox hAB hUnion hk hg hα hβ hC
    (hDecay.offDiag hg hα_nn) hCluster

/-- Unrestricted-support corollary of `thermalAreaLaw_kLocal`: assuming power-law clustering for
all disjoint nonempty subsets $X, Y \subseteq \Lambda$ without support-cardinality restriction.
-/
theorem thermalAreaLaw_kLocal_of_unrestricted {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ}
    (hk : IsKLocal Φ k) {g α β C : ℝ} (hg : 0 ≤ g) (hα : ((D : ℝ) + 1) / 2 < α)
    (hβ : 0 < β) (hC : 0 ≤ C) (hDecay : HasPowerLawDecay Φ Λ g α)
    (hCluster : ∀ ⦃X Y : Finset (Site D)⦄ (hXΛ : X ⊆ Λ) (hYΛ : Y ⊆ Λ),
      Disjoint X Y → X.Nonempty → Y.Nonempty →
      ∀ (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ),
      ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
          (TauCeti.QuantumSpin.inclusion hXΛ OX)
          (TauCeti.QuantumSpin.inclusion hYΛ OY)‖ ≤
        C / (setDist X Y : ℝ) ^ α *
          ‖TauCeti.QuantumSpin.inclusion hXΛ OX‖ *
          ‖TauCeti.QuantumSpin.inclusion hYΛ OY‖) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ (2 * k) * g * C * latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) :=
  thermalAreaLaw_kLocal hBox hAB hUnion hk hg hα hβ hC hDecay
    fun _ _ hXΛ hYΛ hXY hXne hYne _ _ OX OY ↦ hCluster hXΛ hYΛ hXY hXne hYne OX OY

end AreaLaws

end Papers.arxiv_2404_04172
